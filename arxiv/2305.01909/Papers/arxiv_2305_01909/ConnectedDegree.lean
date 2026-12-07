module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Sun, "Some Ramsey-type results",
   arXiv:2305.01909 (v2), https://arxiv.org/abs/2305.01909. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01909.ForbiddenFamilies

/-!
# Bipartite Induced Matchings and Connected Graphs with Bounded Degree-$\ge 2$ Vertices

Formalizes the bipartite induced-matching lower bound and its tightness construction, together
with the forbidden-subgraph characterization of finite graph families $\mathcal{H}$ for which
every connected $\mathcal{H}$-free graph has uniformly bounded count of vertices of degree at
least $2$, from Jin Sun, *"Some Ramsey-type results"* (`arXiv:2305.01909v2`).

## Main declarations

- **Bipartite induced-matching bound and tightness**:
  `bipartite_induced_matching_ge`, `bipartite_induced_matching_tight`.
- **Bounded count of degree-$\ge 2$ vertices in connected graphs**:
  `bounded_connected_deg_ge_two_iff`.
- **Intended-domain non-vacuity witness**:
  `connected_deg_ge_two_cycleGraph_four_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.01909v2`):
- `main.tex:264-273`: bipartite induced matching lower bound
  (`bipartite_induced_matching_ge`) and tightness on `(p - 1) K_{1,n}`
  (`bipartite_induced_matching_tight`).
- `main.tex:187-192, 275-293`: characterization of families $\mathcal{H}$ with
  uniformly bounded $\#\{v \in V(G) : \deg(v) \ge 2\}$ across connected $\mathcal{H}$-free graphs
  (`bounded_connected_deg_ge_two_iff`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01909

open SimpleGraph

/-! ### 1. Bipartite Induced Matching Lower Bound and Tightness -/

/-- In a finite bipartite graph `B : BipartiteGraph X Y`, if every vertex in `X` has at least one
neighbor in `Y`, every vertex in `Y` has at most `n` neighbors in `X`, and
`n * (p - 1) + 1 ≤ Nat.card X`, then `B` contains an induced matching of size `p`, both as a
part-preserving induced bipartite subgraph `BipartiteGraph.matching p` and as an induced matching
finset of cardinality `p` in `B.toSimpleGraph`. -/
theorem bipartite_induced_matching_ge {X Y : Type*} [Finite X] [Finite Y]
    (B : BipartiteGraph X Y) {n p : ℕ}
    (hX : ∀ x : X, ∃ y : Y, B.Adj x y)
    (hY : ∀ y : Y, (B.botNeighborSet y).ncard ≤ n)
    (hcard : n * (p - 1) + 1 ≤ Nat.card X) :
    (BipartiteGraph.matching p).IsInducedSubgraph B ∧
      ∃ M : Finset (Sym2 (X ⊕ Y)),
        M.card = p ∧ B.toSimpleGraph.IsInducedMatching (M : Set (Sym2 (X ⊕ Y))) :=
  ⟨B.matching_isInducedSubgraph_of_botNeighborSet_ncard_le hX hY hcard,
   B.exists_isInducedMatching_toSimpleGraph_of_botNeighborSet_ncard_le hX hY hcard⟩

/-- Tightness of the bipartite induced matching bound: for `1 ≤ p` and `1 ≤ n`, the disjoint star
construction `BipartiteGraph.tightMatchingBipartite p n` satisfies minimum `X`-degree at least
`1`, maximum `Y`-degree at most `n`, and top-part size `n * (p - 1)`, achieves an induced
matching of size `p - 1`, and admits no induced matching of size `p`. -/
theorem bipartite_induced_matching_tight {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (∀ x : Fin (p - 1) × Fin n, ∃ y : Fin (p - 1),
        (BipartiteGraph.tightMatchingBipartite p n).Adj x y) ∧
      (∀ y : Fin (p - 1),
        ((BipartiteGraph.tightMatchingBipartite p n).botNeighborSet y).ncard ≤ n) ∧
      Nat.card (Fin (p - 1) × Fin n) = n * (p - 1) ∧
      (∃ M₀ : Finset (Sym2 ((Fin (p - 1) × Fin n) ⊕ Fin (p - 1))),
        M₀.card = p - 1 ∧
          (BipartiteGraph.tightMatchingBipartite p n).toSimpleGraph.IsInducedMatching
            (M₀ : Set _)) ∧
      ¬ ∃ M : Finset (Sym2 ((Fin (p - 1) × Fin n) ⊕ Fin (p - 1))),
        M.card = p ∧
          (BipartiteGraph.tightMatchingBipartite p n).toSimpleGraph.IsInducedMatching
            (M : Set _) := by
  let B := BipartiteGraph.tightMatchingBipartite p n
  refine ⟨BipartiteGraph.tightMatchingBipartite_exists_adj p n,
    fun y ↦ (BipartiteGraph.tightMatchingBipartite_ncard_botNeighborSet p n y).le,
    BipartiteGraph.tightMatchingBipartite_natCard_top p n, ?_,
    BipartiteGraph.not_exists_isInducedMatching_toSimpleGraph_tightMatchingBipartite hp⟩
  rcases eq_or_lt_of_le hp with rfl | hp2
  · exact ⟨∅, rfl, by simp⟩
  · obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    refine B.exists_isInducedMatching_toSimpleGraph_of_botNeighborSet_ncard_le
      (BipartiteGraph.tightMatchingBipartite_exists_adj _ n)
      (fun y ↦ (BipartiteGraph.tightMatchingBipartite_ncard_botNeighborSet _ n y).le) ?_
    rw [BipartiteGraph.tightMatchingBipartite_natCard_top]
    change n * k + 1 ≤ n * (k + 1)
    rw [mul_add, mul_one]; omega

/-! ### 2. Degree-$\ge 2$ Counts of the Forbidden Connected Graphs -/

private lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

private lemma fin2_ne_one_sub (b : Fin 2) : b ≠ 1 - b := by fin_cases b <;> decide

private lemma sum_elim_injective {A B V : Type*} {f : A → V} {g : B → V}
    (hf : Function.Injective f) (hg : Function.Injective g) (hdisj : ∀ a b, f a ≠ g b) :
    Function.Injective (Sum.elim f g) := fun z₁ z₂ h ↦ by
  rcases z₁ with a₁ | b₁ <;> rcases z₂ with a₂ | b₂
  · exact congrArg Sum.inl (hf h)
  · exact absurd h (hdisj a₁ b₂)
  · exact absurd h.symm (hdisj a₂ b₁)
  · exact congrArg Sum.inr (hg h)

private lemma fin2_pair_injective {V : Type*} {s b : V} (hsb : s ≠ b) :
    Function.Injective (fun a : Fin 2 ↦ if a = 0 then s else b) := fun a₁ a₂ h ↦ by
  fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | exact absurd h hsb | exact absurd h.symm hsb

private lemma two_le_degree_of_two_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u₁ u₂ : V} (hu : u₁ ≠ u₂) (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂) :
    2 ≤ G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree]
  exact Finset.one_lt_card.mpr
    ⟨u₁, (mem_neighborFinset G v u₁).mpr h₁, u₂, (mem_neighborFinset G v u₂).mpr h₂, hu⟩

private lemma degree_le_one_of_forall_adj_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u : V} (h : ∀ w : V, G.Adj v w → w = u) :
    G.degree v ≤ 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset v ⊆ {u} := fun w hw ↦
    Finset.mem_singleton.mpr (h w ((mem_neighborFinset G v w).mp hw))
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma connected_join_of_nonempty {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [Nonempty W] : (G.join H).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
  have hreach : ∀ z : V ⊕ W, (G.join H).Reachable (Sum.inl v₀) z := by
    rintro (v | w)
    · exact (Adj.reachable (join_adj_inl_inr v₀ w₀)).trans (Adj.reachable (join_adj_inr_inl w₀ v))
    · exact Adj.reachable (join_adj_inl_inr v₀ w)
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl v₀⟩ }

private lemma connected_completeBipartiteGraph_of_nonempty {V W : Type*} [Nonempty V]
    [Nonempty W] : (completeBipartiteGraph V W).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
  have hreach : ∀ z : V ⊕ W, (completeBipartiteGraph V W).Reachable (Sum.inl v₀) z := by
    rintro (v | w)
    · exact (Adj.reachable (by simp : (completeBipartiteGraph V W).Adj (.inl v₀) (.inr w₀))).trans
        (Adj.reachable (by simp))
    · exact Adj.reachable (by simp)
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl v₀⟩ }

private lemma ncard_setOf_eq_card_of_forall {W : Type*} [Fintype W] {P : W → Prop}
    (h : ∀ w : W, P w) : {w : W | P w}.ncard = Fintype.card W := by
  rw [Set.eq_univ_of_forall h, Set.ncard_univ, Nat.card_eq_fintype_card]

private lemma ncard_deg_ge_two_top {n : ℕ} (hn : 3 ≤ n) :
    {v : Fin n | 2 ≤ (⊤ : SimpleGraph (Fin n)).degree v}.ncard = n := by
  rw [ncard_setOf_eq_card_of_forall, Fintype.card_fin]
  intro v
  have hne : ∀ {a b : Fin n}, a.val ≠ b.val → a ≠ b := fun h heq ↦ h (congrArg Fin.val heq)
  by_cases hv0 : v.val = 0
  · exact two_le_degree_of_two_adj (u₁ := ⟨1, by omega⟩) (u₂ := ⟨2, by omega⟩)
      (hne (by dsimp; omega)) (hne (by dsimp; omega)) (hne (by dsimp; omega))
  · by_cases hv1 : v.val = 1
    · exact two_le_degree_of_two_adj (u₁ := ⟨0, by omega⟩) (u₂ := ⟨2, by omega⟩)
        (hne (by dsimp; omega)) (hne (by dsimp; omega)) (hne (by dsimp; omega))
    · exact two_le_degree_of_two_adj (u₁ := ⟨0, by omega⟩) (u₂ := ⟨1, by omega⟩)
        (hne (by dsimp; omega)) (hne (by dsimp; omega)) (hne (by dsimp; omega))

private lemma ncard_deg_ge_two_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    {v : Fin n | 2 ≤ (pathGraph n).degree v}.ncard = n - 2 := by
  have hset : {v : Fin n | 2 ≤ (pathGraph n).degree v} =
      Set.range (fun k : Fin (n - 2) ↦ (⟨k.val + 1, by omega⟩ : Fin n)) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_range]; constructor
    · intro hdeg
      by_cases hv0 : v.val = 0
      · have hle := degree_le_one_of_forall_adj_eq (G := pathGraph n) (v := v)
          (u := ⟨1, by omega⟩) fun w hw ↦ by
            rw [pathGraph_adj] at hw; exact Fin.ext (by dsimp; omega)
        omega
      · by_cases hvn : v.val = n - 1
        · have hle := degree_le_one_of_forall_adj_eq (G := pathGraph n) (v := v)
            (u := ⟨n - 2, by omega⟩) fun w hw ↦ by
              rw [pathGraph_adj] at hw; exact Fin.ext (by dsimp; omega)
          omega
        · exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨k, rfl⟩
      exact two_le_degree_of_two_adj (u₁ := ⟨k.val, by omega⟩) (u₂ := ⟨k.val + 2, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (by rw [pathGraph_adj]; dsimp; omega) (by rw [pathGraph_adj]; dsimp; omega)
  rw [hset, Set.ncard_range_of_injective (fun a b h ↦ by
    have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))]
  simp

private lemma ncard_deg_ge_two_pendantStarGraph {n : ℕ} (hn : 2 ≤ n) :
    {v : Unit ⊕ Fin n ⊕ Fin n | 2 ≤ (pendantStarGraph n).degree v}.ncard = n + 1 := by
  let f : Unit ⊕ Fin n → Unit ⊕ Fin n ⊕ Fin n :=
    Sum.elim (fun u ↦ Sum.inl u) (fun i ↦ Sum.inr (Sum.inl i))
  have hf_inj : Function.Injective f := sum_elim_injective (fun _ _ h ↦ Sum.inl.inj h)
    (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)) (fun _ _ h ↦ nomatch h)
  have hset : {v : Unit ⊕ Fin n ⊕ Fin n | 2 ≤ (pendantStarGraph n).degree v} = Set.range f := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]
    rcases x with u | (i | i)
    · exact ⟨fun _ ↦ ⟨Sum.inl u, rfl⟩, fun _ ↦
        two_le_degree_of_two_adj (u₁ := Sum.inr (Sum.inl ⟨0, by omega⟩))
          (u₂ := Sum.inr (Sum.inl ⟨1, by omega⟩))
          (fun h ↦ by
            have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h)); dsimp at this; omega)
          (pendantStarGraph_adj_inl_inr_inl n u _) (pendantStarGraph_adj_inl_inr_inl n u _)⟩
    · exact ⟨fun _ ↦ ⟨Sum.inr i, rfl⟩, fun _ ↦
        two_le_degree_of_two_adj (u₁ := Sum.inl ()) (u₂ := Sum.inr (Sum.inr i))
          (by simp) (pendantStarGraph_adj_inr_inl_inl n i ())
          ((pendantStarGraph_adj_inr_inl_inr_inr n i i).mpr rfl)⟩
    · refine ⟨fun hdeg ↦ ?_, fun ⟨a, ha⟩ ↦ by rcases a with _ | _ <;> exact nomatch ha⟩
      have hle : (pendantStarGraph n).degree (Sum.inr (Sum.inr i)) ≤ 1 :=
        degree_le_one_of_forall_adj_eq (u := Sum.inr (Sum.inl i)) fun w hw ↦ by
          rcases w with _ | (j | j)
          · simp at hw
          · simp only [pendantStarGraph_adj_inr_inr_inr_inl] at hw; rw [hw]
          · simp at hw
      omega
  rw [hset, Set.ncard_range_of_injective hf_inj]
  simp [Nat.add_comm]

private lemma ncard_deg_ge_two_completeBipartite_two {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin n)).Adj] :
    {v : Fin 2 ⊕ Fin n | 2 ≤ (completeBipartiteGraph (Fin 2) (Fin n)).degree v}.ncard =
      n + 2 := by
  rw [ncard_setOf_eq_card_of_forall]
  · simp [Nat.add_comm]
  · rintro (a | i)
    · exact two_le_degree_of_two_adj (u₁ := (Sum.inr ⟨0, by omega⟩ : Fin 2 ⊕ Fin n))
        (u₂ := (Sum.inr ⟨1, by omega⟩ : Fin 2 ⊕ Fin n))
        (fun h ↦ by have := congrArg Fin.val (Sum.inr.inj h); dsimp at this; omega)
        (by simp) (by simp)
    · exact two_le_degree_of_two_adj (u₁ := (Sum.inl 0 : Fin 2 ⊕ Fin n))
        (u₂ := (Sum.inl 1 : Fin 2 ⊕ Fin n))
        (fun h ↦ fin2_zero_ne_one (Sum.inl.inj h)) (by simp) (by simp)

private lemma ncard_deg_ge_two_join_k2_nk1 {n : ℕ} (hn : 1 ≤ n) :
    {v : Fin 2 ⊕ (Fin n × Fin 1) |
      2 ≤ (((⊤ : SimpleGraph (Fin 2)).join
        ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 1))))).degree v}.ncard = n + 2 := by
  rw [ncard_setOf_eq_card_of_forall]
  · simp [Nat.add_comm]
  · rintro (a | w)
    · exact two_le_degree_of_two_adj (u₁ := Sum.inl (1 - a)) (u₂ := Sum.inr (⟨0, hn⟩, 0))
        (by simp) (join_adj_inl.mpr (fin2_ne_one_sub a)) (join_adj_inl_inr _ _)
    · exact two_le_degree_of_two_adj (u₁ := Sum.inl 0) (u₂ := Sum.inl 1)
        (fun h ↦ fin2_zero_ne_one (Sum.inl.inj h)) (join_adj_inr_inl w 0) (join_adj_inr_inl w 1)

private lemma ncard_deg_ge_two_join_k1_nk2 {n : ℕ} (hn : 1 ≤ n) :
    {v : Fin 1 ⊕ (Fin n × Fin 2) |
      2 ≤ (((⊤ : SimpleGraph (Fin 1)).join
        ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))))).degree v}.ncard =
      2 * n + 1 := by
  rw [ncard_setOf_eq_card_of_forall]
  · simp [Nat.mul_comm, Nat.add_comm]
  · rintro (a | ⟨i, b⟩)
    · exact two_le_degree_of_two_adj (u₁ := Sum.inr (⟨0, hn⟩, 0))
        (u₂ := Sum.inr (⟨0, hn⟩, 1))
        (fun h ↦ fin2_zero_ne_one (congrArg Prod.snd (Sum.inr.inj h)))
        (join_adj_inl_inr a _) (join_adj_inl_inr a _)
    · refine two_le_degree_of_two_adj (u₁ := Sum.inl 0) (u₂ := Sum.inr (i, 1 - b))
        (by simp) (join_adj_inr_inl _ 0) (join_adj_inr.mpr ?_)
      rw [boxProd_adj]; exact Or.inr ⟨fin2_ne_one_sub b, rfl⟩

private lemma exists_mem_isIndContained_of_connected_deg_gt.{u} {ℋ : FinGraphFamily} {c : ℕ}
    (hc : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → IsFamilyFree ℋ G → {v : V | 2 ≤ G.degree v}.ncard ≤ c)
    {W : Type} [Fintype W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hconn : F.Connected) (hgt : c < {w : W | 2 ≤ F.degree w}.ncard) :
    ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph F).2 := by
  refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
  let G := uliftGraph.{u} F
  let e : G ≃g F := uliftGraphIso.{u} F
  have hle := hc G (e.connected_iff.mpr hconn) ((isFamilyFree_congr e).mpr hfree)
  have heq : {w : W | 2 ≤ F.degree w}.ncard = {v : ULift.{u} W | 2 ≤ G.degree v}.ncard :=
    ncard_setOf_le_congr e.toEquiv (fun v ↦ e.degree_eq v) 2
  omega

/-! ### 3. Induced-Subgraph Extraction Helpers for the Star Case -/

private noncomputable def finEmbOfCardLe {α : Type*} {S : Finset α} {m : ℕ}
    (hm : m ≤ S.card) : Fin m ↪ α :=
  (Fin.castLEEmb hm).trans
    ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.toEmbedding.trans
      (Function.Embedding.subtype _))

private lemma finEmbOfCardLe_mem {α : Type*} {S : Finset α} {m : ℕ}
    (hm : m ≤ S.card) (k : Fin m) : finEmbOfCardLe hm k ∈ S :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm (Fin.castLEEmb hm k)).2

private lemma isIndContained_join_or_biclique_of_common_neighbors {V : Type*}
    {G : SimpleGraph V} {n : ℕ} {s b : V} {eX : Fin n ↪ V} (hsb_ne : s ≠ b)
    (hs_ne : ∀ k, eX k ≠ s) (hb_ne : ∀ k, eX k ≠ b)
    (hs_adj : ∀ k, G.Adj s (eX k)) (hb_adj : ∀ k, G.Adj b (eX k))
    (hX_indep : ∀ k₁ k₂, ¬ G.Adj (eX k₁) (eX k₂)) :
    ((⊤ : SimpleGraph (Fin 2)).join
      ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 1)))) ⊴ G ∨
      completeBipartiteGraph (Fin 2) (Fin n) ⊴ G := by
  have hdisj : ∀ (a : Fin 2) (k : Fin n), (if a = 0 then s else b) ≠ eX k := fun a k ↦ by
    fin_cases a <;> [exact (hs_ne k).symm; exact (hb_ne k).symm]
  by_cases hsb_adj : G.Adj s b
  · left
    let φ : Fin 2 ⊕ (Fin n × Fin 1) → V :=
      Sum.elim (fun a ↦ if a = 0 then s else b) (fun p ↦ eX p.1)
    refine ⟨{ toFun := φ
              inj' := sum_elim_injective (fin2_pair_injective hsb_ne)
                (fun p₁ p₂ h ↦ Prod.ext (eX.injective h) (Subsingleton.elim p₁.2 p₂.2))
                (fun a p ↦ hdisj a p.1)
              map_rel_iff' := fun {z₁ z₂} ↦ ?_ }⟩
    change G.Adj (φ z₁) (φ z₂) ↔ _
    rcases z₁ with a₁ | ⟨k₁, u₁⟩ <;> rcases z₂ with a₂ | ⟨k₂, u₂⟩
    · fin_cases a₁ <;> fin_cases a₂ <;> simp [φ, hsb_adj, hsb_adj.symm]
    · fin_cases a₁ <;> simp [φ, hs_adj, hb_adj]
    · fin_cases a₂ <;> simp [φ, (hs_adj k₁).symm, (hb_adj k₁).symm]
    · simp [φ, boxProd_adj, hX_indep, Subsingleton.elim u₁ u₂]
  · right
    let φ : Fin 2 ⊕ Fin n → V := Sum.elim (fun a ↦ if a = 0 then s else b) eX
    refine ⟨{ toFun := φ
              inj' := sum_elim_injective (fin2_pair_injective hsb_ne) eX.injective hdisj
              map_rel_iff' := fun {z₁ z₂} ↦ ?_ }⟩
    change G.Adj (φ z₁) (φ z₂) ↔ _
    rcases z₁ with a₁ | k₁ <;> rcases z₂ with a₂ | k₂
    · fin_cases a₁ <;> fin_cases a₂ <;> simp [φ, adj_comm, hsb_adj]
    · fin_cases a₁ <;> simp [φ, hs_adj, hb_adj]
    · fin_cases a₂ <;> simp [φ, (hs_adj k₁).symm, (hb_adj k₁).symm]
    · simp [φ, hX_indep]

private lemma isIndContained_join_or_pendantStar_of_matching {V : Type*} {G : SimpleGraph V}
    {n R : ℕ} {s : V} {x' y' : Fin R → V} (hx'_inj : Function.Injective x')
    (hy'_inj : Function.Injective y') (hxy'_ne : ∀ i j, x' i ≠ y' j)
    (hs_ne_x : ∀ i, x' i ≠ s) (hs_ne_y : ∀ i, y' i ≠ s) (hs_adj_x : ∀ i, G.Adj s (x' i))
    (hx'_indep : ∀ i j, ¬ G.Adj (x' i) (x' j))
    (hxy'_adj : ∀ i j, G.Adj (x' i) (y' j) ↔ i = j)
    {g : Fin (2 * n - 1) ↪ Fin R}
    (hy'g_indep : ∀ t₁ t₂, ¬ G.Adj (y' (g t₁)) (y' (g t₂))) :
    ((⊤ : SimpleGraph (Fin 1)).join
      ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2)))) ⊴ G ∨
      pendantStarGraph n ⊴ G := by
  classical
  let A : Finset (Fin (2 * n - 1)) := Finset.univ.filter fun t ↦ G.Adj s (y' (g t))
  let B : Finset (Fin (2 * n - 1)) := Finset.univ.filter fun t ↦ ¬ G.Adj s (y' (g t))
  have hAB_sum : A.card + B.card = 2 * n - 1 := by
    simpa [A, B] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * n - 1)))) (fun t ↦ G.Adj s (y' (g t)))
  by_cases hA_ge : n ≤ A.card
  · left
    let eA : Fin n ↪ Fin (2 * n - 1) := finEmbOfCardLe hA_ge
    let idx : Fin n ↪ Fin R := eA.trans g
    let u : Fin n → V := fun k ↦ x' (idx k)
    let v : Fin n → V := fun k ↦ y' (idx k)
    have hs_adj_v : ∀ k, G.Adj s (v k) := fun k ↦
      (Finset.mem_filter.mp (finEmbOfCardLe_mem hA_ge k)).2
    let φ : Fin 1 ⊕ (Fin n × Fin 2) → V :=
      Sum.elim (fun _ ↦ s) (fun p ↦ if p.2 = 0 then u p.1 else v p.1)
    have hpair_inj : Function.Injective (fun p : Fin n × Fin 2 ↦
        if p.2 = 0 then u p.1 else v p.1) := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦ by
      fin_cases b₁ <;> fin_cases b₂
      · exact Prod.ext (idx.injective (hx'_inj h)) rfl
      · exact absurd h (hxy'_ne (idx i₁) (idx i₂))
      · exact absurd h.symm (hxy'_ne (idx i₂) (idx i₁))
      · exact Prod.ext (idx.injective (hy'_inj h)) rfl
    refine ⟨{ toFun := φ
              inj' := sum_elim_injective (Function.injective_of_subsingleton _) hpair_inj
                (fun _ ⟨i, b⟩ ↦ by
                  fin_cases b <;> [exact (hs_ne_x (idx i)).symm; exact (hs_ne_y (idx i)).symm])
              map_rel_iff' := fun {z₁ z₂} ↦ ?_ }⟩
    change G.Adj (φ z₁) (φ z₂) ↔ _
    rcases z₁ with a₁ | ⟨i₁, b₁⟩ <;> rcases z₂ with a₂ | ⟨i₂, b₂⟩
    · simp [φ, Subsingleton.elim a₁ a₂]
    · fin_cases b₂ <;> simp [φ, u, hs_adj_x, hs_adj_v]
    · fin_cases b₁ <;> simp [φ, u, (hs_adj_x (idx i₁)).symm, (hs_adj_v i₁).symm]
    · fin_cases b₁ <;> fin_cases b₂
      · simp [φ, u, boxProd_adj, hx'_indep]
      · simp [φ, u, v, boxProd_adj, hxy'_adj, idx.injective.eq_iff]
      · simp only [φ, Sum.elim_inr, Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.zero_eta]
        rw [G.adj_comm]; simp [u, v, boxProd_adj, hxy'_adj, idx.injective.eq_iff, eq_comm]
      · simp [φ, v, idx, boxProd_adj, hy'g_indep]
  · right
    have hB_ge : n ≤ B.card := by omega
    let eB : Fin n ↪ Fin (2 * n - 1) := finEmbOfCardLe hB_ge
    let idx : Fin n ↪ Fin R := eB.trans g
    let u : Fin n → V := fun k ↦ x' (idx k)
    let v : Fin n → V := fun k ↦ y' (idx k)
    have hs_nadj_v : ∀ k, ¬ G.Adj s (v k) := fun k ↦
      (Finset.mem_filter.mp (finEmbOfCardLe_mem hB_ge k)).2
    let φ : Unit ⊕ Fin n ⊕ Fin n → V := Sum.elim (fun _ ↦ s) (Sum.elim u v)
    have huv_inj : Function.Injective (Sum.elim u v) :=
      sum_elim_injective (hx'_inj.comp idx.injective) (hy'_inj.comp idx.injective)
        (fun i j ↦ hxy'_ne (idx i) (idx j))
    refine ⟨{ toFun := φ
              inj' := sum_elim_injective (Function.injective_of_subsingleton _) huv_inj
                (fun _ z ↦ by rcases z with i | i <;>
                  [exact (hs_ne_x (idx i)).symm; exact (hs_ne_y (idx i)).symm])
              map_rel_iff' := fun {z₁ z₂} ↦ ?_ }⟩
    change G.Adj (φ z₁) (φ z₂) ↔ _
    rcases z₁ with a₁ | (i₁ | i₁) <;> rcases z₂ with a₂ | (i₂ | i₂)
    · simp [φ]
    · simp [φ, u, hs_adj_x]
    · simp [φ, hs_nadj_v]
    · simp [φ, u, (hs_adj_x (idx i₁)).symm]
    · simp [φ, u, hx'_indep]
    · simp [φ, u, v, hxy'_adj, idx.injective.eq_iff]
    · simp [φ, adj_comm, hs_nadj_v]
    · simp only [φ, Sum.elim_inr]; rw [G.adj_comm]
      simp [u, v, hxy'_adj, idx.injective.eq_iff, eq_comm]
    · simp [φ, v, idx, hy'g_indep]

/-! ### 4. Characterization of Bounded Degree-$\ge 2$ Count in Connected Graphs -/

/-- A graph family $\mathcal{H}$ has uniformly bounded count of degree-$\ge 2$ vertices across all
finite connected $\mathcal{H}$-free graphs if and only if
$\mathcal{H} \le \{K_n, P_n, K_{1,n}^*, K_{2,n}, K_2 + nK_1, K_1 + nK_2\}$ for some positive
integer `n`. -/
theorem bounded_connected_deg_ge_two_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → IsFamilyFree ℋ G → {v : V | 2 ≤ G.degree v}.ncard ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (connectedDegTwoForbiddenFamily n) := by
  constructor
  · rintro ⟨c, hc⟩
    classical
    let n := c + 3
    have hn3 : 3 ≤ n := by omega
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have _ : Nonempty (Fin n × Fin 1) := ⟨(⟨0, by omega⟩, 0)⟩
    have _ : Nonempty (Fin n × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
    refine ⟨n, by omega, ?_⟩
    rw [connectedDegTwoForbiddenFamily_def]
    simp only [familyLe_insert_right, familyLe_singleton_right]
    exact ⟨exists_mem_isIndContained_of_connected_deg_gt hc (⊤ : SimpleGraph (Fin n))
        connected_top (by rw [ncard_deg_ge_two_top hn3]; omega),
      exists_mem_isIndContained_of_connected_deg_gt hc (pathGraph n)
        (connected_pathGraph.mpr (by omega)) (by rw [ncard_deg_ge_two_pathGraph hn3]; omega),
      exists_mem_isIndContained_of_connected_deg_gt hc (pendantStarGraph n)
        (connected_pendantStarGraph n)
        (by rw [ncard_deg_ge_two_pendantStarGraph (by omega)]; omega),
      exists_mem_isIndContained_of_connected_deg_gt hc (completeBipartiteGraph (Fin 2) (Fin n))
        connected_completeBipartiteGraph_of_nonempty
        (by rw [ncard_deg_ge_two_completeBipartite_two (by omega)]; omega),
      exists_mem_isIndContained_of_connected_deg_gt hc
        ((⊤ : SimpleGraph (Fin 2)).join ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 1))))
        (connected_join_of_nonempty _ _)
        (by rw [ncard_deg_ge_two_join_k2_nk1 (by omega)]; omega),
      exists_mem_isIndContained_of_connected_deg_gt hc
        ((⊤ : SimpleGraph (Fin 1)).join ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))))
        (connected_join_of_nonempty _ _)
        (by rw [ncard_deg_ge_two_join_k1_nk2 (by omega)]; omega)⟩
  · rintro ⟨n, hn, hle⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨0, fun {V} _ G _ hConn hfree ↦ ?_⟩
      have hK1 : G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 1)) :=
        (hle.isFamilyFree hfree).free_of_mem_pack (by simp [connectedDegTwoForbiddenFamily_def])
      obtain ⟨v₀⟩ := hConn.nonempty
      exact False.elim (hK1 ⟨{
        toFun := fun _ ↦ v₀
        inj' := Function.injective_of_subsingleton _
        map_rel_iff' := by simp }⟩)
    · let R := cliqueRamsey n (2 * n - 1)
      let N₁ := max n ((n - 1) * (R - 1) + 1)
      have hN₁_pos : 1 ≤ N₁ := le_trans (by omega : 1 ≤ n) (le_max_left _ _)
      obtain ⟨N₀, hN₀_pos, hDiestel⟩ := diestel_connected_ramsey.{u} hN₁_pos
      refine ⟨N₀, fun {V} _ G _ hConn hfree ↦ ?_⟩
      classical
      have hfreeF := hle.isFamilyFree hfree
      have hFreeK : G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin n)) :=
        hfreeF.free_of_mem_pack (by simp [connectedDegTwoForbiddenFamily_def])
      have hFreeP : G.IsInducedSubgraphFree (pathGraph n) :=
        hfreeF.free_of_mem_pack (by simp [connectedDegTwoForbiddenFamily_def])
      have hFreePS : G.IsInducedSubgraphFree (pendantStarGraph n) :=
        hfreeF.free_of_mem_pack (by simp [connectedDegTwoForbiddenFamily_def])
      have hFreeBip : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin n)) :=
        hfreeF.free_of_mem_pack (by simp [connectedDegTwoForbiddenFamily_def])
      have hFreeK2nK1 : G.IsInducedSubgraphFree
          ((⊤ : SimpleGraph (Fin 2)).join
            ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 1)))) :=
        hfreeF.free_of_mem_pack (by simp [connectedDegTwoForbiddenFamily_def])
      have hFreeK1nK2 : G.IsInducedSubgraphFree
          ((⊤ : SimpleGraph (Fin 1)).join
            ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2)))) :=
        hfreeF.free_of_mem_pack (by simp [connectedDegTwoForbiddenFamily_def])
      let S : Set V := {v : V | 2 ≤ G.degree v}
      change S.ncard ≤ N₀
      by_contra hgt
      push Not at hgt
      have hS_ne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      have hS_pre : (G.induce S).Preconnected :=
        hConn.preconnected.induce_of_forall_degree_le_one fun v hv ↦ by
          simp only [S, Set.mem_ofPred_eq, not_le] at hv; omega
      have hS_conn : (G.induce S).Connected :=
        { preconnected := hS_pre, nonempty := hS_ne.to_subtype }
      have hS_card : N₀ ≤ Fintype.card S := by
        have heq : S.ncard = Fintype.card S := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        omega
      let embS : G.induce S ↪g G := Embedding.induce S
      rcases hDiestel (G.induce S) hS_conn hS_card with hP | hK | hStar
      · exact hFreeP ((pathGraph_isIndContained_of_le (le_max_left _ _)).trans (hP.trans ⟨embS⟩))
      · exact hFreeK ((top_fin_mono (le_max_left _ _)).trans (hK.trans ⟨embS⟩))
      · obtain ⟨embStar⟩ := hStar
        let ψ : completeBipartiteGraph (Fin 1) (Fin N₁) ↪g G := embS.comp embStar
        let s : V := ψ (Sum.inl 0)
        let x : Fin N₁ → V := fun i ↦ ψ (Sum.inr i)
        have hx_inj : Function.Injective x := fun i j h ↦ Sum.inr.inj (ψ.injective h)
        have hs_ne_x : ∀ i, s ≠ x i := fun i h ↦ nomatch (ψ.injective h)
        have hsx_adj : ∀ i, G.Adj s (x i) := fun i ↦ ψ.map_rel_iff.mpr (by simp)
        have hx_indep : ∀ i j, ¬ G.Adj (x i) (x j) := fun i j hadj ↦ by
          have hrel := ψ.map_rel_iff.mp hadj; simp at hrel
        have hex_y : ∀ i : Fin N₁, ∃ y : V, y ≠ s ∧ G.Adj (x i) y := fun i ↦ by
          have hs_mem : s ∈ G.neighborFinset (x i) :=
            (mem_neighborFinset G (x i) s).mpr (hsx_adj i).symm
          have hcard_er : 1 ≤ ((G.neighborFinset (x i)).erase s).card := by
            rw [Finset.card_erase_of_mem hs_mem, card_neighborFinset_eq_degree]
            have : 2 ≤ G.degree (x i) := (embStar (Sum.inr i)).2
            omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_er
          exact ⟨y, (Finset.mem_erase.mp hy).1,
            (mem_neighborFinset G (x i) y).mp (Finset.mem_erase.mp hy).2⟩
        choose yOf hyOf_ne_s hyOf_adj using hex_y
        let X : Finset V := Finset.univ.map ⟨x, hx_inj⟩
        let Y : Finset V := Finset.univ.image yOf
        have hX_card : X.card = N₁ := by simp [X]
        have hs_not_X : s ∉ X := by
          simp only [X, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          rintro ⟨i, hi⟩; exact hs_ne_x i hi.symm
        have hs_not_Y : s ∉ Y := by
          simp only [Y, Finset.mem_image, Finset.mem_univ, true_and]
          rintro ⟨i, hi⟩; exact hyOf_ne_s i hi
        have hX_adj_s : ∀ a ∈ X, G.Adj s a := by
          intro a ha; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha; exact hsx_adj i
        have hX_indep_set : ∀ a₁ ∈ X, ∀ a₂ ∈ X, ¬ G.Adj a₁ a₂ := by
          intro a₁ ha₁ a₂ ha₂
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp ha₁
          obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp ha₂
          exact hx_indep i₁ i₂
        have hXY_disj : Disjoint X Y := Finset.disjoint_left.mpr fun z hzX hzY ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hzX
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hzY
          have hjx : x j = z := hj
          exact hx_indep i j (by rw [hjx, ← hi]; exact hyOf_adj i)
        have hX_dom : ∀ a ∈ X, ∃ b ∈ Y, G.Adj a b := by
          intro a ha; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
          exact ⟨yOf i, Finset.mem_image_of_mem yOf (Finset.mem_univ i), hyOf_adj i⟩
        by_cases hBigY : ∃ b ∈ Y, n ≤ (X.filter fun a ↦ G.Adj a b).card
        · obtain ⟨b, hbY, hb_card⟩ := hBigY
          let eX : Fin n ↪ V := finEmbOfCardLe hb_card
          have heX_mem : ∀ k, eX k ∈ X.filter fun a ↦ G.Adj a b := finEmbOfCardLe_mem hb_card
          have heX_X : ∀ k, eX k ∈ X := fun k ↦ (Finset.mem_filter.mp (heX_mem k)).1
          rcases isIndContained_join_or_biclique_of_common_neighbors (s := s) (b := b)
              (fun h ↦ hs_not_Y (by simpa [h] using hbY))
              (fun k h ↦ hs_not_X (by simpa [h] using heX_X k))
              (fun k h ↦ Finset.disjoint_left.mp hXY_disj (heX_X k) (by simpa [h] using hbY))
              (fun k ↦ hX_adj_s _ (heX_X k))
              (fun k ↦ ((Finset.mem_filter.mp (heX_mem k)).2).symm)
              (fun k₁ k₂ ↦ hX_indep_set _ (heX_X k₁) _ (heX_X k₂)) with hSub | hSub
          · exact hFreeK2nK1 hSub
          · exact hFreeBip hSub
        · push Not at hBigY
          have hY_deg : ∀ b ∈ Y, (X.filter fun a ↦ G.Adj a b).card ≤ n - 1 := fun b hb ↦ by
            have := hBigY b hb; omega
          obtain ⟨x', y', hx'X, hy'Y, hx'_inj, hy'_inj, hxy'_ne, hxy'_adj⟩ :=
            G.exists_inducedMatching_between_disjoint_finsets hXY_disj hX_dom hY_deg
              (by rw [hX_card]; exact le_max_right _ _)
          rcases exists_clique_or_indep_of_cliqueRamsey G n (2 * n - 1) ⟨y', hy'_inj⟩ with
            ⟨f, hf⟩ | ⟨g, hg⟩
          · refine hFreeK ⟨{
              toFun := fun k ↦ y' (f k)
              inj' := fun k₁ k₂ h ↦ f.injective (hy'_inj h)
              map_rel_iff' := fun {k₁ k₂} ↦
                ⟨fun hadj heq ↦ G.ne_of_adj hadj (congrArg (fun t ↦ y' (f t)) heq),
                 fun hne ↦ hf k₁ k₂ hne⟩ }⟩
          · have hy'g_indep : ∀ t₁ t₂ : Fin (2 * n - 1),
                ¬ G.Adj (y' (g t₁)) (y' (g t₂)) := fun t₁ t₂ hadj ↦ by
              by_cases ht : t₁ = t₂
              · subst ht; exact G.loopless.irrefl _ hadj
              · exact hg t₁ t₂ ht hadj
            rcases isIndContained_join_or_pendantStar_of_matching hx'_inj hy'_inj hxy'_ne
                (fun i h ↦ hs_not_X (by simpa [h] using hx'X i))
                (fun i h ↦ hs_not_Y (by simpa [h] using hy'Y i))
                (fun i ↦ hX_adj_s _ (hx'X i))
                (fun i j ↦ hX_indep_set _ (hx'X i) _ (hx'X j))
                hxy'_adj hy'g_indep with hSub | hSub
            · exact hFreeK1nK2 hSub
            · exact hFreePS hSub

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

private lemma isInducedSubgraphFree_of_card_lt {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hlt : Fintype.card V < Fintype.card W) :
    G.IsInducedSubgraphFree H := by
  rintro ⟨f⟩
  have hle := Fintype.card_le_of_injective f f.injective
  omega

/-- Concrete non-vacuity witness on `cycleGraph 4`: `connectedDegTwoForbiddenFamily 4` admits a
uniform bound on `{v | 2 ≤ G.degree v}.ncard` across all finite connected
`connectedDegTwoForbiddenFamily 4`-free graphs, while `cycleGraph 4` on `Fin 4` is nontrivial,
connected, `connectedDegTwoForbiddenFamily 4`-free, and has all `4` vertices of degree at least
`2`. -/
theorem connected_deg_ge_two_cycleGraph_four_witness.{u} :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → IsFamilyFree (connectedDegTwoForbiddenFamily 4) G →
        {v : V | 2 ≤ G.degree v}.ncard ≤ c) ∧
      Nontrivial (Fin 4) ∧
      (cycleGraph 4).Connected ∧
      IsFamilyFree (connectedDegTwoForbiddenFamily 4) (cycleGraph 4) ∧
      {v : Fin 4 | 2 ≤ (cycleGraph 4).degree v}.ncard = 4 := by
  refine ⟨(bounded_connected_deg_ge_two_iff.{u} (connectedDegTwoForbiddenFamily 4)).mpr
      ⟨4, by decide, FamilyLe.refl _⟩,
    inferInstance,
    { preconnected := preconnected_cycleGraph, nonempty := ⟨0⟩ }, ?_, ?_⟩
  · rw [connectedDegTwoForbiddenFamily_def]
    simp only [isFamilyFree_insert, isFamilyFree_singleton, isInducedSubgraphFree_packFinGraph]
    refine ⟨?_, ?_, isInducedSubgraphFree_of_card_lt _ _ (by decide),
      isInducedSubgraphFree_of_card_lt _ _ (by decide),
      isInducedSubgraphFree_of_card_lt _ _ (by decide),
      isInducedSubgraphFree_of_card_lt _ _ (by decide)⟩
    · rintro ⟨f⟩
      have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp f.injective
      obtain ⟨i, hi⟩ := hbij.2 0
      obtain ⟨j, hj⟩ := hbij.2 2
      have hij : i ≠ j := fun h ↦ by
        have : (0 : Fin 4) = 2 := hi.symm.trans ((congrArg f h).trans hj)
        exact absurd this (by decide)
      have hadj : (cycleGraph 4).Adj 0 2 := hi ▸ hj ▸ f.map_rel_iff.mpr hij
      exact absurd hadj (by decide)
    · rintro ⟨f⟩
      let e : pathGraph 4 ≃g cycleGraph 4 :=
        { toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
          map_rel_iff' := f.map_rel_iff }
      have hdeg := e.degree_eq 0
      have h0 : (pathGraph 4).degree 0 = 1 := by decide
      have hc : (cycleGraph 4).degree (e 0) = 2 := cycleGraph_degree_three_le
      omega
  · rw [ncard_setOf_eq_card_of_forall fun v ↦ ?_, Fintype.card_fin]
    have hdeg : (cycleGraph 4).degree v = 2 := cycleGraph_degree_three_le
    omega

end Papers.arxiv_2305_01909
