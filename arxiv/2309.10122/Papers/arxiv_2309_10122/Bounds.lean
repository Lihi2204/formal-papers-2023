module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik D. Demaine, Yael Kirkpatrick, Rebecca
   Lin, "Graph Threading", arXiv:2309.10122, https://arxiv.org/abs/2309.10122, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.38. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10122.LocalToGlobal
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.TFAE
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Threading: Total-Length Bounds

Formalization of Section 3.1 of *Graph Threading*
(Demaine, Kirkpatrick, and Lin, `arXiv:2309.10122`):

- **Double threading upper bound** (`isLocalThreading_const_two`, `exists_isOptimalLocalThreading`,
  `exists_isWeightedOptimalLocalThreading`): every graph with `δ(G) ≥ 2` admits a local threading
  of length `2m`, hence an optimal unweighted and weighted threading.
- **Lemma 3.1 (`lm:perfectlowerbound`)**: every threading has length at least `2m - n`.
- **Lemma 3.3 (`lm:perfect`)** (`isPerfectLocalThreading_iff_satisfiesC4Star`,
  `isPerfectThreading_tfae`): equivalence of perfect threading, tree junction graphs
  (`d(v) - 1` edges at every vertex `v`), and equality in `(C4)`.
- **Bridges and London vertices** (`even_of_isBridge_of_isLocalThreading`,
  `two_le_of_isBridge_of_isLocalThreading`, `localLength_ge_london_bound`): every bridge is
  traversed an even number of times (hence at least twice), giving the tighter lower bound
  `2m - n + |L|` where `L` is the set of London vertices.
- **Lemma 3.4 (`lemma:cycle-bound`)** (`exists_doubleLocalThreading_of_vertexDisjointCycles`,
  `optimal_localLength_le_of_vertexDisjointCycles`, `optimal_localLength_lt_two_mul_edges`):
  a family `C` of vertex-disjoint simple cycles yields a double threading of length `2m - |C|`;
  in particular an optimal threading always has length strictly less than `2m`.
-/

public section

namespace Papers.arxiv_2309_10122

section TotalLengthBounds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The constant-`2` assignment is always a valid double local threading whenever `δ(G) ≥ 2`
(Section 3.1). -/
theorem isLocalThreading_const_two (hmin : ∀ v : V, 2 ≤ G.degree v) :
    IsLocalThreading G (fun _ ↦ 2) where
  c1 _ _ _ := by omega
  c2 v := by
    simp only [Finset.sum_const, smul_eq_mul]
    exact ⟨G.degree v, by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega⟩
  c3 u v huv := by
    have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 huv.symm
    have hcard : ((G.neighborFinset v).erase u).card = G.degree v - 1 := by
      rw [Finset.card_erase_of_mem hu, SimpleGraph.card_neighborFinset_eq_degree]
    simp only [Finset.sum_const, smul_eq_mul, hcard]
    have hd := hmin v
    omega
  c4 v := by
    simp only [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have hd := hmin v
    omega

/-- The constant-`2` local threading is a double local threading of length `2|E(G)|`. -/
theorem isDoubleLocalThreading_const_two (hmin : ∀ v : V, 2 ≤ G.degree v) :
    IsDoubleLocalThreading G (fun _ ↦ 2) :=
  (isDoubleLocalThreading_iff G _).2 ⟨isLocalThreading_const_two G hmin, fun _ _ ↦ le_rfl⟩

omit [DecidableEq V] in
/-- The constant-`2` local threading has length `2|E(G)|`. -/
theorem localLength_const_two : localLength G (fun _ ↦ 2) = 2 * G.edgeFinset.card := by
  rw [localLength_eq]
  simp [mul_comm]

/-- Existence of an optimal unweighted local threading when `δ(G) ≥ 2`, with length at most `2m`. -/
theorem exists_isOptimalLocalThreading (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ∃ x : Sym2 V → ℕ, IsOptimalLocalThreading G x ∧ localLength G x ≤ 2 * G.edgeFinset.card := by
  classical
  have hex : ∃ n : ℕ, ∃ x : Sym2 V → ℕ, IsLocalThreading G x ∧ localLength G x = n :=
    ⟨localLength G (fun _ ↦ 2), fun _ ↦ 2, isLocalThreading_const_two G hmin, rfl⟩
  obtain ⟨x, hx, hlen⟩ := Nat.find_spec hex
  refine ⟨x, (isOptimalLocalThreading_iff G x).2 ⟨hx, fun y hy ↦ ?_⟩, ?_⟩
  · rw [hlen]
    exact Nat.find_min' hex ⟨y, hy, rfl⟩
  · rw [hlen, ← localLength_const_two G]
    exact Nat.find_min' hex ⟨fun _ ↦ 2, isLocalThreading_const_two G hmin, rfl⟩

/-- Existence of an optimal weighted local threading for any positive edge-weight function `ℓ`
when `δ(G) ≥ 2`. -/
theorem exists_isWeightedOptimalLocalThreading (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ℓ : Sym2 V → ℝ) (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e) :
    ∃ x : Sym2 V → ℕ, IsWeightedOptimalLocalThreading G ℓ x := by
  classical
  let x₂ : Sym2 V → ℕ := fun _ ↦ 2
  have hx₂ : IsLocalThreading G x₂ := isLocalThreading_const_two G hmin
  let B : ℝ := weightedLocalLength G ℓ x₂
  -- Every local threading with weighted length `≤ B` is bounded pointwise on `G.edgeFinset`.
  have hbound : ∃ M : ℕ, ∀ x : Sym2 V → ℕ, IsLocalThreading G x →
      weightedLocalLength G ℓ x ≤ B → ∀ e ∈ G.edgeFinset, x e ≤ M := by
    by_cases hempty : G.edgeFinset = ∅
    · exact ⟨0, fun _ _ _ e he ↦ by simp [hempty] at he⟩
    · have hne : G.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.2 hempty
      obtain ⟨eMin, heMin_mem, heMin_le⟩ := Finset.exists_min_image G.edgeFinset ℓ hne
      have hmin_pos : 0 < ℓ eMin := hℓ eMin ((SimpleGraph.mem_edgeFinset).1 heMin_mem)
      obtain ⟨M, hM⟩ := exists_nat_gt (B / ℓ eMin)
      refine ⟨M, fun x _ hle e he ↦ ?_⟩
      have hterm : ℓ e * (x e : ℝ) ≤ weightedLocalLength G ℓ x := by
        rw [weightedLocalLength_eq]
        refine Finset.single_le_sum (f := fun e' ↦ ℓ e' * (x e' : ℝ)) (fun e' he' ↦ ?_) he
        exact mul_nonneg (hℓ e' ((SimpleGraph.mem_edgeFinset).1 he')).le (Nat.cast_nonneg _)
      have he_pos : 0 < ℓ e := hℓ e ((SimpleGraph.mem_edgeFinset).1 he)
      have hmin_le : ℓ eMin ≤ ℓ e := heMin_le e he
      have hx_le : (x e : ℝ) ≤ B / ℓ eMin := by
        rw [le_div_iff₀ hmin_pos]
        calc
          (x e : ℝ) * ℓ eMin ≤ (x e : ℝ) * ℓ e :=
            mul_le_mul_of_nonneg_left hmin_le (Nat.cast_nonneg _)
          _ = ℓ e * (x e : ℝ) := mul_comm _ _
          _ ≤ B := hterm.trans hle
      have hlt : (x e : ℝ) < (M : ℝ) := hx_le.trans_lt hM
      exact (Nat.cast_lt (α := ℝ)).1 hlt |> Nat.le_of_lt
  obtain ⟨M, hM⟩ := hbound
  -- Restrict to the finite set of bounded functions `f : G.edgeFinset → Fin (M + 1)`.
  let lift (f : G.edgeFinset → Fin (M + 1)) : Sym2 V → ℕ :=
    fun e ↦ if he : e ∈ G.edgeFinset then (f ⟨e, he⟩).val else 0
  let S : Finset (G.edgeFinset → Fin (M + 1)) :=
    Finset.univ.filter (fun f ↦ IsLocalThreading G (lift f))
  have hS_ne : S.Nonempty := by
    have h2le : ∀ e ∈ G.edgeFinset, x₂ e ≤ M := hM x₂ hx₂ le_rfl
    let f₂ : G.edgeFinset → Fin (M + 1) :=
      fun e ↦ ⟨x₂ e.1, Nat.lt_succ_of_le (h2le e.1 e.2)⟩
    refine ⟨f₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have hEq : ∀ e ∈ G.edgeSet, lift f₂ e = x₂ e := fun e he ↦ by
      dsimp only [lift, f₂]
      split_ifs with h
      · rfl
      · exact absurd ((SimpleGraph.mem_edgeFinset).2 he) h
    exact
      { c1 := fun u v huv ↦ hEq s(u, v) huv ▸ hx₂.c1 u v huv
        c2 := fun v ↦ by
          have hs : ∑ u ∈ G.neighborFinset v, lift f₂ s(u, v) =
              ∑ u ∈ G.neighborFinset v, x₂ s(u, v) :=
            Finset.sum_congr rfl fun u hu ↦
              hEq s(u, v) ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
          rw [hs]; exact hx₂.c2 v
        c3 := fun u v huv ↦ by
          have hs : ∑ w ∈ (G.neighborFinset v).erase u, lift f₂ s(w, v) =
              ∑ w ∈ (G.neighborFinset v).erase u, x₂ s(w, v) :=
            Finset.sum_congr rfl fun w hw ↦
              hEq s(w, v)
                ((SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_of_mem_erase hw)).symm
          rw [hs, hEq s(u, v) huv]; exact hx₂.c3 u v huv
        c4 := fun v ↦ by
          have hs : ∑ u ∈ G.neighborFinset v, lift f₂ s(u, v) =
              ∑ u ∈ G.neighborFinset v, x₂ s(u, v) :=
            Finset.sum_congr rfl fun u hu ↦
              hEq s(u, v) ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
          rw [hs]; exact hx₂.c4 v }
  obtain ⟨fOpt, hfOpt_mem, hfOpt_min⟩ :=
    Finset.exists_min_image S (fun f ↦ weightedLocalLength G ℓ (lift f)) hS_ne
  refine ⟨lift fOpt, (isWeightedOptimalLocalThreading_iff G ℓ _).2
    ⟨(Finset.mem_filter.1 hfOpt_mem).2, fun y hy ↦ ?_⟩⟩
  by_cases hyB : weightedLocalLength G ℓ y ≤ B
  · have hyle : ∀ e ∈ G.edgeFinset, y e ≤ M := hM y hy hyB
    let fy : G.edgeFinset → Fin (M + 1) :=
      fun e ↦ ⟨y e.1, Nat.lt_succ_of_le (hyle e.1 e.2)⟩
    have hEq : ∀ e ∈ G.edgeSet, lift fy e = y e := fun e he ↦ by
      dsimp only [lift, fy]
      split_ifs with h
      · rfl
      · exact absurd ((SimpleGraph.mem_edgeFinset).2 he) h
    have hfy_mem : fy ∈ S := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact
        { c1 := fun u v huv ↦ hEq s(u, v) huv ▸ hy.c1 u v huv
          c2 := fun v ↦ by
            have hs : ∑ u ∈ G.neighborFinset v, lift fy s(u, v) =
                ∑ u ∈ G.neighborFinset v, y s(u, v) :=
              Finset.sum_congr rfl fun u hu ↦
                hEq s(u, v) ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
            rw [hs]; exact hy.c2 v
          c3 := fun u v huv ↦ by
            have hs : ∑ w ∈ (G.neighborFinset v).erase u, lift fy s(w, v) =
                ∑ w ∈ (G.neighborFinset v).erase u, y s(w, v) :=
              Finset.sum_congr rfl fun w hw ↦
                hEq s(w, v)
                  ((SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_of_mem_erase hw)).symm
            rw [hs, hEq s(u, v) huv]; exact hy.c3 u v huv
          c4 := fun v ↦ by
            have hs : ∑ u ∈ G.neighborFinset v, lift fy s(u, v) =
                ∑ u ∈ G.neighborFinset v, y s(u, v) :=
              Finset.sum_congr rfl fun u hu ↦
                hEq s(u, v) ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
            rw [hs]; exact hy.c4 v }
    have hlen_eq : weightedLocalLength G ℓ (lift fy) = weightedLocalLength G ℓ y := by
      rw [weightedLocalLength_eq, weightedLocalLength_eq]
      exact Finset.sum_congr rfl fun e he ↦ by rw [hEq e ((SimpleGraph.mem_edgeFinset).1 he)]
    rw [← hlen_eq]
    exact hfOpt_min fy hfy_mem
  · have h2le : ∀ e ∈ G.edgeFinset, x₂ e ≤ M := hM x₂ hx₂ le_rfl
    let f₂ : G.edgeFinset → Fin (M + 1) :=
      fun e ↦ ⟨x₂ e.1, Nat.lt_succ_of_le (h2le e.1 e.2)⟩
    have hf₂_mem : f₂ ∈ S := by
      have hEq : ∀ e ∈ G.edgeSet, lift f₂ e = x₂ e := fun e he ↦ by
        dsimp only [lift, f₂]
        split_ifs with h
        · rfl
        · exact absurd ((SimpleGraph.mem_edgeFinset).2 he) h
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact
        { c1 := fun u v huv ↦ hEq s(u, v) huv ▸ hx₂.c1 u v huv
          c2 := fun v ↦ by
            have hs : ∑ u ∈ G.neighborFinset v, lift f₂ s(u, v) =
                ∑ u ∈ G.neighborFinset v, x₂ s(u, v) :=
              Finset.sum_congr rfl fun u hu ↦
                hEq s(u, v) ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
            rw [hs]; exact hx₂.c2 v
          c3 := fun u v huv ↦ by
            have hs : ∑ w ∈ (G.neighborFinset v).erase u, lift f₂ s(w, v) =
                ∑ w ∈ (G.neighborFinset v).erase u, x₂ s(w, v) :=
              Finset.sum_congr rfl fun w hw ↦
                hEq s(w, v)
                  ((SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_of_mem_erase hw)).symm
            rw [hs, hEq s(u, v) huv]; exact hx₂.c3 u v huv
          c4 := fun v ↦ by
            have hs : ∑ u ∈ G.neighborFinset v, lift f₂ s(u, v) =
                ∑ u ∈ G.neighborFinset v, x₂ s(u, v) :=
              Finset.sum_congr rfl fun u hu ↦
                hEq s(u, v) ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
            rw [hs]; exact hx₂.c4 v }
    have hlen_f₂ : weightedLocalLength G ℓ (lift f₂) = B := by
      dsimp only [B]
      rw [weightedLocalLength_eq, weightedLocalLength_eq]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      dsimp only [lift, f₂]
      split_ifs
      rfl
    linarith [hfOpt_min f₂ hf₂_mem]

omit [DecidableEq V] in
private lemma sum_two_mul_degree_sub_one_add (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ∑ v : V, 2 * (G.degree v - 1) + 2 * Fintype.card V = 4 * G.edgeFinset.card := by
  have h1 : ∑ v : V, (2 * (G.degree v - 1) + 2) = ∑ v : V, 2 * G.degree v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hd := hmin v
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum (a := 2) (f := fun v ↦ G.degree v),
    SimpleGraph.sum_degrees_eq_twice_card_edges] at h1
  omega

/-- **Lemma 3.1 (`lm:perfectlowerbound`)**: Every local threading of `G` (with `δ(G) ≥ 2`) has
length at least `2m - n`. -/
theorem localLength_ge_two_mul_edges_sub_verts (hmin : ∀ v : V, 2 ≤ G.degree v)
    (x : Sym2 V → ℕ) (hx : IsLocalThreading G x) :
    2 * G.edgeFinset.card - Fintype.card V ≤ localLength G x := by
  have hsum : ∑ v : V, 2 * (G.degree v - 1) ≤ ∑ v : V, ∑ u ∈ G.neighborFinset v, x s(u, v) :=
    Finset.sum_le_sum fun v _ ↦ hx.c4 v
  rw [sum_neighborFinset_eq_two_mul_localLength G x] at hsum
  have hlhs := sum_two_mul_degree_sub_one_add G hmin
  have hvn := card_verts_le_card_edges_of_minDegree_two G hmin
  omega

omit [DecidableEq V] in
/-- **Lemma 3.1 (`lm:perfectlowerbound`)** for global graph threadings: every global threading `T`
of `G` (with `δ(G) ≥ 2`) has length at least `2m - n`. -/
theorem graphThreading_length_ge_two_mul_edges_sub_verts (hmin : ∀ v : V, 2 ≤ G.degree v)
    (T : GraphThreading G) :
    2 * G.edgeFinset.card - Fintype.card V ≤ T.walk.length := by
  classical
  rw [← T.localLength_walkEdgeCount G]
  exact localLength_ge_two_mul_edges_sub_verts G hmin _ (T.isLocalThreading G)

/-- **Lemma 3.3 (`lm:perfect`)**, local form: a local threading is perfect iff `(C4)` holds with
equality at every vertex (`SatisfiesC4Star`). -/
theorem isPerfectLocalThreading_iff_satisfiesC4Star (hmin : ∀ v : V, 2 ≤ G.degree v)
    (x : Sym2 V → ℕ) (hx : IsLocalThreading G x) :
    IsPerfectLocalThreading G x ↔ SatisfiesC4Star G x := by
  rw [isPerfectLocalThreading_iff, satisfiesC4Star_iff]
  have hvn := card_verts_le_card_edges_of_minDegree_two G hmin
  have hlhs : ∑ v : V, 2 * (G.degree v - 1) = 2 * (2 * G.edgeFinset.card - Fintype.card V) := by
    have := sum_two_mul_degree_sub_one_add G hmin
    omega
  constructor
  · rintro ⟨_, hlen⟩
    have hsum_eq : ∑ v : V, ∑ u ∈ G.neighborFinset v, x s(u, v) =
        ∑ v : V, 2 * (G.degree v - 1) := by
      rw [sum_neighborFinset_eq_two_mul_localLength G x, hlen, hlhs]
    intro v
    exact ((Finset.sum_eq_sum_iff_of_le (fun w _ ↦ hx.c4 w)).1 hsum_eq.symm
      v (Finset.mem_univ v)).symm
  · intro hc4s
    refine ⟨hx, ?_⟩
    have hsum_eq : 2 * localLength G x = 2 * (2 * G.edgeFinset.card - Fintype.card V) := by
      rw [← sum_neighborFinset_eq_two_mul_localLength G x, ← hlhs]
      exact Finset.sum_congr rfl fun v _ ↦ hc4s v
    omega

/-- **Lemma 3.3 (`lm:perfect`)**: For any global graph threading `T` of `G` (with `δ(G) ≥ 2`),
the following four statements are equivalent:
1. `T` is a perfect threading (`T.walk.length = 2m - n`);
2. Every junction graph `J(v)` is a simple tree (`IsSimpleMultigraph ∧ toSimpleGraph.IsTree`);
3. Every junction graph `J(v)` has exactly `d(v) - 1` edges;
4. Constraint `(C4)` holds with equality at every vertex (`SatisfiesC4Star`). -/
theorem isPerfectThreading_tfae (hmin : ∀ v : V, 2 ≤ G.degree v) (T : GraphThreading G) :
    List.TFAE
      [ IsPerfectThreading G T,
        ∀ v : V, (junctionGraph T.walk v).IsSimpleMultigraph ∧
          (junctionGraph T.walk v).toSimpleGraph.IsTree,
        ∀ v : V, Fintype.card (JunctionEdge T.walk v) = G.degree v - 1,
        SatisfiesC4Star G (walkEdgeCount T.walk) ] := by
  classical
  have h14 : IsPerfectThreading G T ↔ SatisfiesC4Star G (walkEdgeCount T.walk) := by
    rw [isPerfectThreading_iff, ← T.localLength_walkEdgeCount G]
    have h := isPerfectLocalThreading_iff_satisfiesC4Star G hmin _ (T.isLocalThreading G)
    rw [isPerfectLocalThreading_iff] at h
    exact ⟨fun hlen ↦ h.1 ⟨T.isLocalThreading G, hlen⟩, fun hc ↦ (h.2 hc).2⟩
  have h34 : (∀ v : V, Fintype.card (JunctionEdge T.walk v) = G.degree v - 1) ↔
      SatisfiesC4Star G (walkEdgeCount T.walk) := by
    rw [satisfiesC4Star_iff]
    refine forall_congr' fun v ↦ ?_
    have hsum : ∑ u ∈ G.neighborFinset v, walkEdgeCount T.walk s(u, v) =
        2 * Fintype.card (JunctionEdge T.walk v) := by
      have h1 : ∑ u ∈ G.neighborFinset v, walkEdgeCount T.walk s(u, v) =
          ∑ u : G.neighborSet v, (junctionGraph T.walk v).vertexDegree u := by
        refine Finset.sum_bij (fun u hu ↦ ⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun u _ ↦ ⟨u.1, (SimpleGraph.mem_neighborFinset G v u.1).2 u.2, rfl⟩)
          (fun u hu ↦ (junctionGraph_vertexDegree_eq_walkEdgeCount T.walk v
            ⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩).symm)
      rw [h1, (junctionGraph T.walk v).handshaking_sum_degree]
    rw [hsum]
    omega
  have h23 : (∀ v : V, (junctionGraph T.walk v).IsSimpleMultigraph ∧
      (junctionGraph T.walk v).toSimpleGraph.IsTree) ↔
      (∀ v : V, Fintype.card (JunctionEdge T.walk v) = G.degree v - 1) := by
    refine forall_congr' fun v ↦ ?_
    let J := junctionGraph T.walk v
    have hconn : J.toSimpleGraph.Connected := T.junction_connected v
    have hloop : J.IsLoopless := T.junctionGraph_isLoopless v
    have hcardV : Fintype.card (G.neighborSet v) = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Set.toFinset_card (G.neighborSet v)).symm
    have hdv : 2 ≤ G.degree v := hmin v
    have hmap_surj :
        ∀ e ∈ J.toSimpleGraph.edgeFinset, ∃ f : JunctionEdge T.walk v, J.ends f = e := by
      intro e he
      rcases e with ⟨a, b⟩
      have hadj : J.Adj a b := (J.toSimpleGraph_adj).1 ((SimpleGraph.mem_edgeFinset).1 he)
      exact ((J.adj_iff).1 hadj).2
    have hmap_mem : ∀ f : JunctionEdge T.walk v, J.ends f ∈ J.toSimpleGraph.edgeFinset := by
      intro f
      rcases hlink : J.ends f with ⟨a, b⟩
      rw [SimpleGraph.mem_edgeFinset]
      change J.toSimpleGraph.Adj a b
      rw [J.toSimpleGraph_adj, J.adj_iff]
      have hne : a ≠ b := by
        intro hab
        subst hab
        exact (J.isLoopless_iff).1 hloop f (hlink ▸ Sym2.mk_isDiag_iff.2 rfl)
      exact ⟨hne, f, hlink⟩
    constructor
    · rintro ⟨hsimp, htree⟩
      have hcard_tree : Nat.card J.toSimpleGraph.edgeSet + 1 = Nat.card (G.neighborSet v) :=
        (SimpleGraph.isTree_iff_connected_and_card.1 htree).2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
        hcardV] at hcard_tree
      have hbij : Fintype.card (JunctionEdge T.walk v) = J.toSimpleGraph.edgeFinset.card := by
        refine Finset.card_bij (fun f _ ↦ J.ends f) (fun f _ ↦ hmap_mem f)
          (fun _ _ _ _ h ↦ hsimp.injective_ends h)
          (fun e he ↦ let ⟨f, hf⟩ := hmap_surj e he; ⟨f, Finset.mem_univ _, hf⟩)
      omega
    · intro hcardE
      have hle_simp : J.toSimpleGraph.edgeFinset.card ≤ Fintype.card (JunctionEdge T.walk v) := by
        choose g hg using hmap_surj
        calc
          J.toSimpleGraph.edgeFinset.card = J.toSimpleGraph.edgeFinset.attach.card :=
            (Finset.card_attach).symm
          _ ≤ (Finset.univ : Finset (JunctionEdge T.walk v)).card :=
            Finset.card_le_card_of_injOn (fun x ↦ g x.1 x.2) (fun _ _ ↦ Finset.mem_univ _)
              (fun x _ y _ hxy ↦ by
                dsimp only at hxy
                exact Subtype.ext (by rw [← hg x.1 x.2, ← hg y.1 y.2, hxy]))
          _ = Fintype.card (JunctionEdge T.walk v) := Finset.card_univ
      have hge_conn : Nat.card (G.neighborSet v) ≤ Nat.card J.toSimpleGraph.edgeSet + 1 :=
        hconn.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
        hcardV] at hge_conn
      have hcard_eq : J.toSimpleGraph.edgeFinset.card = G.degree v - 1 := by omega
      refine ⟨?_, ?_⟩
      · rw [J.isSimpleMultigraph_iff]
        refine ⟨hloop, ?_⟩
        let φ : JunctionEdge T.walk v → J.toSimpleGraph.edgeFinset := fun f ↦ ⟨J.ends f, hmap_mem f⟩
        have hsurj : Function.Surjective φ := by
          rintro ⟨e, he⟩
          obtain ⟨f, hf⟩ := hmap_surj e he
          exact ⟨f, Subtype.ext hf⟩
        have hcard_eq' : Fintype.card (JunctionEdge T.walk v) =
            Fintype.card J.toSimpleGraph.edgeFinset := by
          rw [Fintype.card_coe, hcard_eq, hcardE]
        have hinj : Function.Injective φ :=
          (Fintype.bijective_iff_surjective_and_card φ).2 ⟨hsurj, hcard_eq'⟩ |>.1
        intro f₁ f₂ hEq
        exact hinj (Subtype.ext hEq)
      · rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hconn, ?_⟩
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, hcardV,
          hcard_eq]
        omega
  tfae_have 1 ↔ 4 := h14
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

end TotalLengthBounds

section BridgesAndLondon

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every bridge `uv` of `G` has an even visit count `x_{uv}` in every local threading `x`
(Section 3.1). -/
theorem even_of_isBridge_of_isLocalThreading (x : Sym2 V → ℕ) (hx : IsLocalThreading G x)
    {u v : V} (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    Even (x s(u, v)) := by
  classical
  let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
  let A : Finset V := Finset.univ.filter (fun w : V ↦ G'.Reachable u w)
  have huA : u ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩
  have hvA : v ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (SimpleGraph.isBridge_iff.1 hbr)
  have hcut_unique : ∀ a ∈ A, ∀ w ∈ G.neighborFinset a, w ∉ A → a = u ∧ w = v := by
    intro a ha w hw hwA
    have haw : G.Adj a w := (SimpleGraph.mem_neighborFinset G a w).1 hw
    have hau : G'.Reachable u a := (Finset.mem_filter.1 ha).2
    have hnotG' : ¬ G'.Adj a w := fun hadj ↦
      hwA (Finset.mem_filter.2 ⟨Finset.mem_univ _, hau.trans hadj.reachable⟩)
    have heq : s(a, w) = s(u, v) := by
      by_contra hne
      exact hnotG' ((SimpleGraph.deleteEdges_adj ..).2 ⟨haw, hne⟩)
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd ha hvA
  have hsum_even : Even (∑ a ∈ A, ∑ w ∈ G.neighborFinset a, x s(w, a)) :=
    Finset.sum_induction (fun a ↦ ∑ w ∈ G.neighborFinset a, x s(w, a)) Even
      (fun _ _ ha hb ↦ Even.add ha hb) Even.zero (fun a _ ↦ hx.c2 a)
  have hsplit : ∑ a ∈ A, ∑ w ∈ G.neighborFinset a, x s(w, a) =
      (∑ a ∈ A, ∑ w ∈ (G.neighborFinset a).filter (· ∈ A), x s(w, a)) +
        ∑ a ∈ A, ∑ w ∈ (G.neighborFinset a).filter (· ∉ A), x s(w, a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact (Finset.sum_filter_add_sum_filter_not (G.neighborFinset a) (· ∈ A) _).symm
  have hcross : ∑ a ∈ A, ∑ w ∈ (G.neighborFinset a).filter (· ∉ A), x s(w, a) = x s(u, v) := by
    have h1 : ∑ a ∈ A, ∑ w ∈ (G.neighborFinset a).filter (· ∉ A), x s(w, a) =
        ∑ w ∈ (G.neighborFinset u).filter (· ∉ A), x s(w, u) := by
      refine Finset.sum_eq_single u ?_ (fun h ↦ absurd huA h)
      intro a ha hau
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hw' := Finset.mem_filter.1 hw
      exact absurd (hcut_unique a ha w hw'.1 hw'.2).1 hau
    rw [h1]
    have h2 : (G.neighborFinset u).filter (· ∉ A) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwA⟩
        exact (hcut_unique u huA w hw hwA).2
      · intro hw
        rw [hw]
        exact ⟨(SimpleGraph.mem_neighborFinset G u v).2 huv, hvA⟩
    rw [h2, Finset.sum_singleton, Sym2.eq_swap]
  have hint_even : Even (∑ a ∈ A, ∑ w ∈ (G.neighborFinset a).filter (· ∈ A), x s(w, a)) := by
    let GA : SimpleGraph A := G.induce (A : Set V)
    have hEq : ∑ a ∈ A, ∑ w ∈ (G.neighborFinset a).filter (· ∈ A), x s(w, a) =
        ∑ a : A, ∑ w ∈ GA.neighborFinset a, x s(w.1, a.1) := by
      rw [← Finset.sum_attach A]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.1 hw).2⟩)
        (fun w hw ↦ (SimpleGraph.mem_neighborFinset GA a ⟨w, (Finset.mem_filter.1 hw).2⟩).2
          ((SimpleGraph.mem_neighborFinset G a.1 w).1 (Finset.mem_filter.1 hw).1))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w hw ↦ ⟨w.1, Finset.mem_filter.2
          ⟨(SimpleGraph.mem_neighborFinset G a.1 w.1).2
            ((SimpleGraph.mem_neighborFinset GA a w).1 hw), w.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hGA : ∑ a : A, ∑ w ∈ GA.neighborFinset a, x s(w.1, a.1) =
        2 * localLength GA (fun e ↦ x (Sym2.map Subtype.val e)) :=
      sum_neighborFinset_eq_two_mul_localLength GA (fun e ↦ x (Sym2.map Subtype.val e))
    rw [hEq, hGA]
    exact even_two_mul _
  rw [hsplit, hcross] at hsum_even
  exact (Nat.even_add.1 hsum_even).1 hint_even

/-- Every bridge `uv` of `G` must be threaded at least twice in every local threading `x`
(Section 3.1). -/
theorem two_le_of_isBridge_of_isLocalThreading (x : Sym2 V → ℕ) (hx : IsLocalThreading G x)
    {u v : V} (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    2 ≤ x s(u, v) := by
  have hev := even_of_isBridge_of_isLocalThreading G x hx huv hbr
  have h1 := hx.c1 u v huv
  rcases hev with ⟨k, hk⟩
  omega

/-- Tighter London-vertex lower bound (Section 3.1): any local threading of `G` (with `δ(G) ≥ 2`)
has length at least `2m - n + |L|`, where `L` is the set of London vertices in `G`. -/
theorem localLength_ge_london_bound (hmin : ∀ v : V, 2 ≤ G.degree v)
    (x : Sym2 V → ℕ) (hx : IsLocalThreading G x) :
    2 * G.edgeFinset.card - Fintype.card V +
        ({v : V | IsLondonVertex G v}).ncard ≤ localLength G x := by
  classical
  have hvertex : ∀ v : V,
      2 * (G.degree v - 1) + (if IsLondonVertex G v then 2 else 0) ≤
        ∑ u ∈ G.neighborFinset v, x s(u, v) := by
    intro v
    split_ifs with hL
    · have hge2 : ∀ u ∈ G.neighborFinset v, 2 ≤ x s(u, v) := fun u hu ↦ by
        have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).1 hu
        have hbr : G.IsBridge s(v, u) := (isLondonVertex_iff G v).1 hL u hvu
        rw [Sym2.eq_swap]
        exact two_le_of_isBridge_of_isLocalThreading G x hx hvu hbr
      calc
        2 * (G.degree v - 1) + 2 = 2 * G.degree v := by have := hmin v; omega
        _ = ∑ _u ∈ G.neighborFinset v, 2 := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ G.neighborFinset v, x s(u, v) := Finset.sum_le_sum hge2
    · simpa using hx.c4 v
  have hsum : ∑ v : V, (2 * (G.degree v - 1) + if IsLondonVertex G v then 2 else 0) ≤
      ∑ v : V, ∑ u ∈ G.neighborFinset v, x s(u, v) :=
    Finset.sum_le_sum fun v _ ↦ hvertex v
  rw [Finset.sum_add_distrib, sum_neighborFinset_eq_two_mul_localLength G x] at hsum
  have hlhs1 := sum_two_mul_degree_sub_one_add G hmin
  have hlhs2 : ∑ v : V, (if IsLondonVertex G v then 2 else 0) =
      2 * ({v : V | IsLondonVertex G v}).ncard := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  have hvn := card_verts_le_card_edges_of_minDegree_two G hmin
  omega

/-- A graph with a London vertex has no perfect local threading (Section 3.1). -/
theorem not_isPerfectLocalThreading_of_exists_londonVertex (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hL : ∃ v : V, IsLondonVertex G v) (x : Sym2 V → ℕ) :
    ¬ IsPerfectLocalThreading G x := by
  classical
  rw [isPerfectLocalThreading_iff]
  rintro ⟨hx, hlen⟩
  have hlb := localLength_ge_london_bound G hmin x hx
  rcases hL with ⟨v, hv⟩
  have hpos : 0 < ({w : V | IsLondonVertex G w}).ncard :=
    Set.ncard_pos (Set.toFinite _) |>.2 ⟨v, hv⟩
  omega

end BridgesAndLondon

section CycleBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a simple cycle `p` of `G`, every vertex in `p.support` has exactly `2` incident edges in
`p.edges.toFinset`, and every vertex outside `p.support` has `0`. -/
theorem card_incident_edges_isCycle {v₀ : V} (p : G.Walk v₀ v₀) (hp : p.IsCycle) (v : V) :
    (G.neighborFinset v |>.filter (fun u ↦ s(u, v) ∈ p.edges)).card =
      if v ∈ p.support then 2 else 0 := by
  classical
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hnodup_e : p.edges.Nodup := hp.isTrail.edges_nodup
  have hnodup_tail : p.support.tail.Nodup := hp.support_nodup
  have hlen_p : 0 < p.length := by omega
  have hget_inj : ∀ i j : Fin p.length, p.getVert i.val = p.getVert j.val → i = j := by
    intro i j hEq
    -- Map `i : Fin p.length` into `p.support.tail` via `nextIdx i` (indices `1..p.length`).
    have htail_len : p.support.tail.length = p.length := by
      simp [SimpleGraph.Walk.length_support]
    have htail_get : ∀ k : Fin p.length,
        p.support.tail[k.val]'(by have := k.isLt; omega) = p.getVert (nextIdx k).val := by
      intro k
      rw [getVert_nextIdx p k]
      have h1 : p.support[k.val + 1]'(by simp [SimpleGraph.Walk.length_support, k.isLt]) =
          p.getVert (k.val + 1) := by
        have hk1 : k.val + 1 ≤ p.length := by have := k.isLt; omega
        exact (SimpleGraph.Walk.getVert_eq_support_getElem p hk1).symm
      rw [← h1, List.getElem_tail]
    have hpre_eq : p.support.tail[(prevIdx i).val]'(by have := (prevIdx i).isLt; omega) =
        p.support.tail[(prevIdx j).val]'(by have := (prevIdx j).isLt; omega) := by
      rw [htail_get (prevIdx i), htail_get (prevIdx j), nextIdx_prevIdx, nextIdx_prevIdx]
      exact hEq
    have hval_eq : (prevIdx i).val = (prevIdx j).val :=
      (List.Nodup.getElem_inj_iff hnodup_tail).1 hpre_eq
    have hpre_fin : prevIdx i = prevIdx j := Fin.ext hval_eq
    simpa [nextIdx_prevIdx] using congrArg nextIdx hpre_fin
  split_ifs with hv
  · have hex_i : ∃ i : Fin p.length, p.getVert i.val = v := by
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hv
      have hk_le : k ≤ p.length := by
        have := p.length_support; omega
      have hgv : p.getVert k = v := by
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p hk_le]; exact hget
      by_cases hlast : k = p.length
      · refine ⟨⟨0, hlen_p⟩, ?_⟩
        rw [SimpleGraph.Walk.getVert_zero, ← SimpleGraph.Walk.getVert_length p, ← hlast, hgv]
      · exact ⟨⟨k, by omega⟩, hgv⟩
    obtain ⟨i, rfl⟩ := hex_i
    let u₁ := p.getVert (prevIdx i).val
    let u₂ := p.getVert (nextIdx i).val
    have hne_idx : prevIdx i ≠ nextIdx i := by
      intro heq
      have h1 : (prevIdx i).val = (nextIdx i).val := congrArg Fin.val heq
      rw [prevIdx_val, nextIdx_val] at h1
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0] at h1
        simp only [zero_add, Nat.mod_eq_of_lt (by omega : p.length - 1 < p.length),
          Nat.mod_eq_of_lt (by omega : 1 < p.length)] at h1
        omega
      · by_cases hlast : i.val + 1 = p.length
        · have hp1 : (i.val + p.length - 1) % p.length = i.val - 1 := by
            have : i.val + p.length - 1 = (i.val - 1) + p.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hp1, hlast, Nat.mod_self] at h1
          omega
        · have hp1 : (i.val + p.length - 1) % p.length = i.val - 1 := by
            have : i.val + p.length - 1 = (i.val - 1) + p.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hp1, Nat.mod_eq_of_lt (by omega : i.val + 1 < p.length)] at h1
          omega
    have hu12 : u₁ ≠ u₂ := fun h ↦ hne_idx (hget_inj _ _ h)
    have hfilt :
        (G.neighborFinset (p.getVert i.val)).filter (fun u ↦ s(u, p.getVert i.val) ∈ p.edges) =
          {u₁, u₂} := by
      ext u
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hmem⟩
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
        have hk' : k < p.length := by rwa [p.length_edges] at hk
        have hstep := walk_edges_getElem_eq p ⟨k, hk'⟩
        rw [hget] at hstep
        rcases Sym2.eq_iff.1 hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hkj : nextIdx ⟨k, hk'⟩ = i := hget_inj _ _ h2.symm
          left
          change u = p.getVert (prevIdx i).val
          have : (⟨k, hk'⟩ : Fin p.length) = prevIdx i := by
            rw [← hkj, prevIdx_nextIdx]
          rw [h1, this]
        · have hkj : (⟨k, hk'⟩ : Fin p.length) = i := hget_inj _ _ h2.symm
          right
          change u = p.getVert (nextIdx i).val
          rw [h1, hkj]
      · rintro (rfl | rfl)
        · refine ⟨?_, ?_⟩
          · have hadj := adj_getVert_nextIdx p (prevIdx i)
            rw [nextIdx_prevIdx] at hadj
            exact hadj.symm
          · have hstep := walk_edges_getElem_eq p (prevIdx i)
            rw [nextIdx_prevIdx] at hstep
            rw [← hstep]
            exact List.getElem_mem _
        · refine ⟨adj_getVert_nextIdx p i, ?_⟩
          have hstep := walk_edges_getElem_eq p i
          rw [Sym2.eq_swap, ← hstep]
          exact List.getElem_mem _
    rw [hfilt, Finset.card_pair hu12]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hmem
    exact hv (p.snd_mem_support_of_mem_edges hmem)

/-- **Lemma 3.4 (`lemma:cycle-bound`)**, constructive version: any finite family of pairwise
vertex-disjoint simple cycles in `G` (with `δ(G) ≥ 2`) induces a double local threading of length
`2m - |C|`, where `|C|` is the total number of edges in the cycles. -/
theorem exists_doubleLocalThreading_of_vertexDisjointCycles {ι : Type*} [Fintype ι]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (start : ι → V) (cyc : (i : ι) → G.Walk (start i) (start i))
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hdisj : Pairwise fun i j ↦ Disjoint (cyc i).support.toFinset (cyc j).support.toFinset) :
    ∃ x : Sym2 V → ℕ,
      IsDoubleLocalThreading G x ∧
      localLength G x = 2 * G.edgeFinset.card - ∑ i : ι, (cyc i).length := by
  classical
  let C : Finset (Sym2 V) := Finset.univ.biUnion fun i : ι ↦ (cyc i).edges.toFinset
  let x : Sym2 V → ℕ := fun e ↦ if e ∈ C then 1 else 2
  have hC_sub : C ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.1 he with ⟨i, _, hi⟩
    exact (SimpleGraph.mem_edgeFinset).2 ((cyc i).edges_subset_edgeSet (List.mem_toFinset.1 hi))
  have hC_disj : Pairwise fun i j : ι ↦ Disjoint (cyc i).edges.toFinset (cyc j).edges.toFinset := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    rcases e with ⟨a, b⟩
    have ha1 : a ∈ (cyc i).support.toFinset :=
      List.mem_toFinset.2 ((cyc i).fst_mem_support_of_mem_edges (List.mem_toFinset.1 hei))
    have ha2 : a ∈ (cyc j).support.toFinset :=
      List.mem_toFinset.2 ((cyc j).fst_mem_support_of_mem_edges (List.mem_toFinset.1 hej))
    exact Finset.disjoint_left.1 (hdisj hij) ha1 ha2
  have hC_card : C.card = ∑ i : ι, (cyc i).length := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hC_disj hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.toFinset_card_of_nodup (hcyc i).isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
  have hinc_card : ∀ v : V,
      ((G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ C)).card = 0 ∨
      ((G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ C)).card = 2 := by
    intro v
    by_cases hv : ∃ i : ι, v ∈ (cyc i).support
    · rcases hv with ⟨i, hvi⟩
      right
      have huniq : ∀ j : ι, v ∈ (cyc j).support → j = i := by
        intro j hvj
        by_contra hji
        exact Finset.disjoint_left.1 (hdisj hji) (List.mem_toFinset.2 hvj) (List.mem_toFinset.2 hvi)
      have hfilt : (G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ C) =
          (G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ (cyc i).edges) := by
        ext u
        simp only [Finset.mem_filter, C, Finset.mem_biUnion, Finset.mem_univ, true_and,
          List.mem_toFinset]
        constructor
        · rintro ⟨hu, j, hj⟩
          have hvj : v ∈ (cyc j).support := (cyc j).snd_mem_support_of_mem_edges hj
          rw [huniq j hvj] at hj
          exact ⟨hu, hj⟩
        · rintro ⟨hu, hi⟩
          exact ⟨hu, i, hi⟩
      rw [hfilt, card_incident_edges_isCycle G (cyc i) (hcyc i) v]
      simp [hvi]
    · push Not at hv
      left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hmem
      rcases Finset.mem_biUnion.1 hmem with ⟨i, _, hi⟩
      exact hv i ((cyc i).snd_mem_support_of_mem_edges (List.mem_toFinset.1 hi))
  have hsum_v : ∀ v : V, ∑ u ∈ G.neighborFinset v, x s(u, v) +
      ((G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ C)).card = 2 * G.degree v := by
    intro v
    have hsplit := (Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
      (fun u ↦ s(u, v) ∈ C) (fun u ↦ x s(u, v))).symm
    have h1 : ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ C), x s(u, v) =
        ((G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ C)).card := by
      have : ∀ u ∈ (G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ C), x s(u, v) = 1 :=
        fun u hu ↦ by simp [x, (Finset.mem_filter.1 hu).2]
      rw [Finset.sum_congr rfl this]; simp
    have h2 : ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ s(u, v) ∉ C), x s(u, v) =
        2 * ((G.neighborFinset v).filter (fun u ↦ s(u, v) ∉ C)).card := by
      have : ∀ u ∈ (G.neighborFinset v).filter (fun u ↦ s(u, v) ∉ C), x s(u, v) = 2 :=
        fun u hu ↦ by simp [x, (Finset.mem_filter.1 hu).2]
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    have hcard_tot : ((G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ C)).card +
        ((G.neighborFinset v).filter (fun u ↦ s(u, v) ∉ C)).card = G.degree v := by
      have h := Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
        (fun u ↦ s(u, v) ∈ C) (fun _ ↦ (1 : ℕ))
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using h
    rw [hsplit, h1, h2]
    omega
  have hx_loc : IsLocalThreading G x :=
    { c1 := fun u v _ ↦ by dsimp [x]; split_ifs <;> omega
      c2 := fun v ↦ by
        have hsv := hsum_v v
        rcases hinc_card v with h0 | h2
        · exact ⟨G.degree v, by omega⟩
        · exact ⟨G.degree v - 1, by have := hmin v; omega⟩
      c3 := fun u v huv ↦ by
        have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 huv.symm
        have htot : x s(u, v) + ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) =
            ∑ w ∈ G.neighborFinset v, x s(w, v) :=
          Finset.add_sum_erase (G.neighborFinset v) (fun w ↦ x s(w, v)) hu
        have hsv := hsum_v v
        have hdv := hmin v
        rcases hinc_card v with h0 | h2
        · have hxle : x s(u, v) ≤ 2 := by dsimp [x]; split_ifs <;> omega
          omega
        · by_cases hmem : s(u, v) ∈ C
          · have hxu : x s(u, v) = 1 := by simp [x, hmem]
            omega
          · have hxu : x s(u, v) = 2 := by simp [x, hmem]
            have hd3 : 3 ≤ G.degree v := by
              have hcard_pos : 2 < (G.neighborFinset v).card := by
                have hss : (G.neighborFinset v).filter (fun w ↦ s(w, v) ∈ C) ⊂ G.neighborFinset v :=
                  Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun hEq ↦ by
                    have : u ∈ (G.neighborFinset v).filter (fun w ↦ s(w, v) ∈ C) := hEq.symm ▸ hu
                    exact hmem (Finset.mem_filter.1 this).2⟩
                have := Finset.card_lt_card hss
                omega
              rwa [SimpleGraph.card_neighborFinset_eq_degree] at hcard_pos
            omega
      c4 := fun v ↦ by
        have hsv := hsum_v v
        have hdv := hmin v
        rcases hinc_card v with h0 | h2 <;> omega }
  refine ⟨x, (isDoubleLocalThreading_iff G x).2
    ⟨hx_loc, fun e _ ↦ by dsimp [x]; split_ifs <;> omega⟩, ?_⟩
  rw [localLength_eq]
  have hsplit := (Finset.sum_filter_add_sum_filter_not G.edgeFinset (· ∈ C) x).symm
  have hfilt_eq : G.edgeFinset.filter (· ∈ C) = C := by
    ext e
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h ↦ hC_sub h
  have h1 : ∑ e ∈ G.edgeFinset.filter (· ∈ C), x e = C.card := by
    have : ∀ e ∈ G.edgeFinset.filter (· ∈ C), x e = 1 :=
      fun e he ↦ by simp [x, (Finset.mem_filter.1 he).2]
    rw [Finset.sum_congr rfl this, hfilt_eq]; simp
  have h2 : ∑ e ∈ G.edgeFinset.filter (· ∉ C), x e = 2 * (G.edgeFinset.filter (· ∉ C)).card := by
    have : ∀ e ∈ G.edgeFinset.filter (· ∉ C), x e = 2 :=
      fun e he ↦ by simp [x, (Finset.mem_filter.1 he).2]
    rw [Finset.sum_congr rfl this]; simp [mul_comm]
  have hcard_tot : C.card + (G.edgeFinset.filter (· ∉ C)).card = G.edgeFinset.card := by
    have h := Finset.sum_filter_add_sum_filter_not G.edgeFinset (· ∈ C) (fun _ ↦ (1 : ℕ))
    simpa [hfilt_eq] using h
  rw [hsplit, h1, h2, ← hC_card]
  omega

/-- **Lemma 3.4 (`lemma:cycle-bound`)**: In any optimal local threading of `G` (with `δ(G) ≥ 2`),
at most `2m - |C|` edge visits are needed for any family `C` of vertex-disjoint simple cycles. -/
theorem optimal_localLength_le_of_vertexDisjointCycles {ι : Type*} [Fintype ι]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (start : ι → V) (cyc : (i : ι) → G.Walk (start i) (start i))
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hdisj : Pairwise fun i j ↦ Disjoint (cyc i).support.toFinset (cyc j).support.toFinset)
    (xOpt : Sym2 V → ℕ) (hOpt : IsOptimalLocalThreading G xOpt) :
    localLength G xOpt ≤ 2 * G.edgeFinset.card - ∑ i : ι, (cyc i).length := by
  obtain ⟨x, hxD, hlen⟩ :=
    exists_doubleLocalThreading_of_vertexDisjointCycles G hmin start cyc hcyc hdisj
  rw [← hlen]
  exact ((isOptimalLocalThreading_iff G xOpt).1 hOpt).2 x ((isDoubleLocalThreading_iff G x).1 hxD).1

omit [DecidableEq V] in
/-- Every finite nonempty simple graph with minimum degree at least `2` contains a simple cycle. -/
theorem exists_isCycle_of_minDegree_two [Nonempty V] (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
  classical
  by_contra hno
  push Not at hno
  have hacyc : G.IsAcyclic := fun v p hp ↦ hno v p hp
  have hle : G.edgeSet.ncard + 1 ≤ Nat.card V := hacyc.ncard_edgeSet_add_one_le_card
  have hcardE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hvn := card_verts_le_card_edges_of_minDegree_two G hmin
  omega

/-- Strict upper bound (Section 1 & Section 3.1): every optimal threading of a nonempty graph with
`δ(G) ≥ 2` has length at most `2m - 3 < 2m`. -/
theorem optimal_localLength_lt_two_mul_edges [Nonempty V] (hmin : ∀ v : V, 2 ≤ G.degree v)
    (xOpt : Sym2 V → ℕ) (hOpt : IsOptimalLocalThreading G xOpt) :
    localLength G xOpt < 2 * G.edgeFinset.card := by
  obtain ⟨v, p, hp⟩ := exists_isCycle_of_minDegree_two G hmin
  have hle := optimal_localLength_le_of_vertexDisjointCycles G hmin (ι := Unit) (fun _ ↦ v)
    (fun _ ↦ p) (fun _ ↦ hp) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) xOpt hOpt
  have hp3 : 3 ≤ p.length := hp.three_le_length
  have hm : 3 ≤ G.edgeFinset.card := by
    have hsub : p.edges.toFinset ⊆ G.edgeFinset := fun e he ↦
      (SimpleGraph.mem_edgeFinset).2 (p.edges_subset_edgeSet (List.mem_toFinset.1 he))
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, SimpleGraph.Walk.length_edges] at hc
    omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul] at hle
  omega

end CycleBound


end Papers.arxiv_2309_10122
