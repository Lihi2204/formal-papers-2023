module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.VertexCoverCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Degeneracy Core Lemmas (Alon–Gutner Lemma 5, Lemma 6, Lemma 7)

This module proves the combinatorial core of Section 3:
* `restrictToVC`: polynomial-time edge pruning that retains all edges incident to a set `X`; when
  `smallerSideUnion G.induced i j ⊆ X`, this preserves all `K_{i, j}` bicliques (and hence BFVD
  solutions) while turning `X` into a vertex cover.
* **Lemma 5 (`\label{lemma:not-many-hit-many}`, Alon–Gutner 2009)**: in a `d`-degenerate graph,
  for any set `X` of at least `(4d + 2)k` vertices (`k ≥ 1`), at most `(4d + 2)k` vertices have at
  least `|X| / k` neighbors in `X`.
* **Lemma 6 (`\label{lemma:must-hit-many}`)**: for a nonempty union `X` of smaller sides of
  bicliques, any BFVD solution `V'` disjoint from `X` contains a vertex with at least `|X| / k`
  neighbors in `X`.
* **Lemma 7 (`\label{lemma:branches}`)**: when `sside(G) > (4d + 2)k`, `dkBranchSet` produces a
  duplicate-free set `W` of at most `(8d + 4)k + i` vertices intersecting every BFVD solution.

## Main definitions

* `Papers.«arxiv-2308.00501».restrictToVC`: keep edges incident to `X`.
* `Papers.«arxiv-2308.00501».heavyNeighbors`, `dkBranchSet`: Section 3 branching set `W = X ∪ U`.

## Main results

* `Papers.«arxiv-2308.00501».hasBFVDSolution_restrictToVC_iff`: BFVD invariance under
  `restrictToVC`.
* `Papers.«arxiv-2308.00501».lemma_not_many_hit_many`: Lemma 5 (Alon–Gutner 2009).
* `Papers.«arxiv-2308.00501».lemma_must_hit_many`: Lemma 6.
* `Papers.«arxiv-2308.00501».lemma_branches`: Lemma 7.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Edge restriction to a superset of `smallerSideUnion` -/

/-- Keep only edges of `G` having at least one endpoint in `X` (and deduplicate `vertices`). -/
def restrictToVC (G : Graph) (X : List ℕ) : Graph :=
  ⟨G.distinctVertices, G.edges.filter (fun e => X.any (· == e.1) || X.any (· == e.2))⟩

/-- Membership in `(restrictToVC G X).vertices`. -/
theorem mem_restrictToVC_vertices {G : Graph} {X : List ℕ} {v : ℕ} :
    v ∈ (restrictToVC G X).vertices ↔ v ∈ G.vertices := by
  simp [restrictToVC, Graph.mem_distinctVertices]

/-- Adjacency in `(restrictToVC G X).induced`. -/
theorem restrictToVC_induced_adj_iff {G : Graph} {X : List ℕ}
    (u v : { w // w ∈ (restrictToVC G X).vertices }) :
    (restrictToVC G X).induced.Adj u v ↔
      G.induced.Adj ⟨u.1, mem_restrictToVC_vertices.mp u.2⟩
        ⟨v.1, mem_restrictToVC_vertices.mp v.2⟩ ∧ (u.1 ∈ X ∨ v.1 ∈ X) := by
  rw [Graph.induced_adj, Graph.induced_adj]
  simp only [restrictToVC, Graph.toSimpleGraph, List.mem_filter,
    Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hne, (⟨he, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩⟩ | ⟨he, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩⟩)⟩
    · exact ⟨⟨hne, Or.inl he⟩, Or.inl hw⟩
    · exact ⟨⟨hne, Or.inl he⟩, Or.inr hw⟩
    · exact ⟨⟨hne, Or.inr he⟩, Or.inr hw⟩
    · exact ⟨⟨hne, Or.inr he⟩, Or.inl hw⟩
  · rintro ⟨⟨hne, he | he⟩, hu | hv⟩
    · exact ⟨hne, Or.inl ⟨he, Or.inl ⟨u.1, hu, rfl⟩⟩⟩
    · exact ⟨hne, Or.inl ⟨he, Or.inr ⟨v.1, hv, rfl⟩⟩⟩
    · exact ⟨hne, Or.inr ⟨he, Or.inr ⟨u.1, hu, rfl⟩⟩⟩
    · exact ⟨hne, Or.inr ⟨he, Or.inl ⟨v.1, hv, rfl⟩⟩⟩

/-- `X` is a vertex cover of `(restrictToVC G X).induced`. -/
theorem isVertexCover_restrictToVC (G : Graph) (X : List ℕ) :
    (restrictToVC G X).induced.IsVertexCover
      { v : { u // u ∈ (restrictToVC G X).vertices } | v.1 ∈ X } := fun u v hadj =>
  ((restrictToVC_induced_adj_iff u v).mp hadj).2

/-- When `X` contains every vertex in `smallerSideUnion G.induced i j`, `restrictToVC G X` has the
exact same `BFVD` solvability as `G`. -/
theorem hasBFVDSolution_restrictToVC_iff {G : Graph} {X : List ℕ} {i j k : ℕ}
    (hX : ∀ v : { u // u ∈ G.vertices }, v ∈ smallerSideUnion G.induced i j → v.1 ∈ X) :
    HasBFVDSolution (restrictToVC G X).induced i j k ↔ HasBFVDSolution G.induced i j k := by
  classical
  let eV : { u // u ∈ (restrictToVC G X).vertices } ≃ { u // u ∈ G.vertices } :=
    { toFun := fun v => ⟨v.1, mem_restrictToVC_vertices.mp v.2⟩
      invFun := fun v => ⟨v.1, mem_restrictToVC_vertices.mpr v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hasBFVDSolution_iff, hasBFVDSolution_iff]
  constructor
  · rintro ⟨D, hDsol⟩
    obtain ⟨hDcard, hDfree⟩ := isBFVDSolution_iff.mp hDsol
    refine ⟨D.map eV.toEmbedding, isBFVDSolution_iff.mpr ⟨by simpa using hDcard, ?_⟩⟩
    rw [isBicliqueFree_iff, hasBiclique_iff] at hDfree ⊢
    rintro ⟨S, T, hST⟩
    obtain ⟨hdisj, hSc, hTc, hadjST⟩ := isBiclique_iff.mp hST
    -- Every `s ∈ S` is in `smallerSideUnion G.induced i j`, hence `s.1.1 ∈ X`
    have hSX : ∀ s ∈ S, s.1.1 ∈ X := by
      intro s hs
      let S₀ : Finset { u // u ∈ G.vertices } := S.image Subtype.val
      let T₀ : Finset { u // u ∈ G.vertices } := T.image Subtype.val
      have hST₀ : IsBiclique G.induced i j S₀ T₀ := by
        rw [isBiclique_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hxS hxT
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxS
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hxT
          exact Finset.disjoint_left.mp hdisj ha (Subtype.ext hba ▸ hb)
        · rw [Finset.card_image_of_injective _ Subtype.val_injective, hSc]
        · rw [Finset.card_image_of_injective _ Subtype.val_injective, hTc]
        · intro a ha b hb
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
          exact hadjST a' ha' b' hb'
      exact hX s.1 (mem_smallerSideUnion_iff.mpr ⟨S₀, T₀, hST₀, Finset.mem_image_of_mem _ hs⟩)
    let lift (v : { u : { w // w ∈ G.vertices } // u ∉ D.map eV.toEmbedding }) :
        { u : { w // w ∈ (restrictToVC G X).vertices } // u ∉ D } :=
      ⟨eV.symm v.1, fun hmem => v.2 (Finset.mem_map.mpr ⟨eV.symm v.1, hmem, eV.apply_symm_apply _⟩)⟩
    have hlift_inj : Function.Injective lift := fun a b hab => by
      have : eV.symm a.1 = eV.symm b.1 := congrArg Subtype.val hab
      exact Subtype.ext (eV.symm.injective this)
    refine hDfree ⟨S.image lift, T.image lift, ?_⟩
    rw [isBiclique_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hxT
      exact Finset.disjoint_left.mp hdisj ha (hlift_inj hba ▸ hb)
    · rw [Finset.card_image_of_injective _ hlift_inj, hSc]
    · rw [Finset.card_image_of_injective _ hlift_inj, hTc]
    · intro x hxS y hyT
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyT
      exact (restrictToVC_induced_adj_iff (eV.symm a.1) (eV.symm b.1)).mpr
        ⟨hadjST a ha b hb, Or.inl (hSX a ha)⟩
  · rintro ⟨D, hDsol⟩
    obtain ⟨hDcard, hDfree⟩ := isBFVDSolution_iff.mp hDsol
    refine ⟨D.map eV.symm.toEmbedding, isBFVDSolution_iff.mpr ⟨by simpa using hDcard, ?_⟩⟩
    rw [isBicliqueFree_iff, hasBiclique_iff] at hDfree ⊢
    rintro ⟨S, T, hST⟩
    obtain ⟨hdisj, hSc, hTc, hadjST⟩ := isBiclique_iff.mp hST
    let drop
        (v : { u : { w // w ∈ (restrictToVC G X).vertices } // u ∉ D.map eV.symm.toEmbedding }) :
        { u : { w // w ∈ G.vertices } // u ∉ D } :=
      ⟨eV v.1, fun hmem => v.2 (Finset.mem_map.mpr ⟨eV v.1, hmem, eV.symm_apply_apply _⟩)⟩
    have hdrop_inj : Function.Injective drop := fun a b hab => by
      have : eV a.1 = eV b.1 := congrArg Subtype.val hab
      exact Subtype.ext (eV.injective this)
    refine hDfree ⟨S.image drop, T.image drop, ?_⟩
    rw [isBiclique_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hxT
      exact Finset.disjoint_left.mp hdisj ha (hdrop_inj hba ▸ hb)
    · rw [Finset.card_image_of_injective _ hdrop_inj, hSc]
    · rw [Finset.card_image_of_injective _ hdrop_inj, hTc]
    · intro x hxS y hyT
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyT
      exact ((restrictToVC_induced_adj_iff a.1 b.1).mp (hadjST a ha b hb)).1

/-- Encoded length of `restrictToVC G X` is bounded linearly in `(encGraph G).length`. -/
theorem length_encGraph_restrictToVC_le (G : Graph) (X : List ℕ) :
    (encGraph (restrictToVC G X)).length ≤ 5 * (encGraph G).length + 10 := by
  have hv : (encList encNat G.distinctVertices).length ≤ (encGraph G).length :=
    length_encList_nodup_subset_vertices_le (Graph.nodup_distinctVertices G)
      (fun _ hv => Graph.mem_distinctVertices.mp hv)
  have he : (encList (encPair encNat encNat)
      (G.edges.filter (fun e => X.any (· == e.1) || X.any (· == e.2)))).length ≤
      (encGraph G).length := by
    have hsub : ∀ {α : Type} {encA : α ↪ List Bool} (p : α → Bool) (l : List α),
        (encList encA (l.filter p)).length ≤ (encList encA l).length := by
      intro α encA p l
      induction l with
      | nil => simp [encList_nil]
      | cons a l ih =>
        rw [List.filter_cons, encList_cons, List.length_append]
        split_ifs
        · rw [encList_cons, List.length_append]; omega
        · omega
    exact (hsub _ G.edges).trans (by enc_len [encGraph_apply])
  rw [encGraph_apply, length_encPair]
  dsimp only [restrictToVC]
  omega

/-- `restrictToVC` is computable in polynomial time. -/
theorem computableInPolyTime_restrictToVC :
    ComputableInPolyTime (fun p : Graph × List ℕ => restrictToVC p.1 p.2)
      (encPair encGraph (encList encNat)) encGraph := by
  let encIn := encPair encGraph (encList encNat)
  have hG : ComputableInPolyTime (fun p : Graph × List ℕ => p.1) encIn encGraph :=
    fst encGraph (encList encNat)
  have hX : ComputableInPolyTime (fun p : Graph × List ℕ => p.2) encIn (encList encNat) :=
    snd encGraph (encList encNat)
  have hdv : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.distinctVertices)
      encIn (encList encNat) :=
    ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp
      hG).of_enc_eq fun _ => rfl
  have hedges : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.edges)
      encIn (encList (encPair encNat encNat)) :=
    ((by fun_prop : ComputableInPolyTime Graph.edges encGraph
      (encList (encPair encNat encNat))).comp hG).of_enc_eq fun _ => rfl
  have hfilt : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        p.1.edges.filter (fun e => p.2.any (· == e.1) || p.2.any (· == e.2)))
      encIn (encList (encPair encNat encNat)) := by
    refine filterWithInput (test := fun p e => p.2.any (· == e.1) || p.2.any (· == e.2)) hedges ?_
    let encE := encPair encNat encNat
    have hX' := hX.comp (fst encIn encE)
    have he1 := (fst encNat encNat).comp (snd encIn encE)
    have he2 := (snd encNat encNat).comp (snd encIn encE)
    have h1 := (anyWithInput (test := fun q x => x == q.2.1) hX'
      (ComputableInPolyTime.beq (snd _ encNat) (he1.comp (fst _ encNat)))).of_enc_eq fun _ => rfl
    have h2 := (anyWithInput (test := fun q x => x == q.2.2) hX'
      (ComputableInPolyTime.beq (snd _ encNat) (he2.comp (fst _ encNat)))).of_enc_eq fun _ => rfl
    exact (bool_or.comp (h1.prod h2)).of_enc_eq fun _ => rfl
  unfold restrictToVC
  exact (hdv.prod hfilt).of_enc_eq fun p => by
    rw [encGraph_apply]

/-! ### Lemma 5 (`lemma:not-many-hit-many`, Alon–Gutner 2009) -/

/-- In any finite graph `G`, the number of directed edges inside any vertex subset `S` is at most
`2 * G.degeneracy * S.card`. -/
theorem sum_deg_le_two_mul_degeneracy {V : Type*} [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ 2 * G.degeneracy * S.card := by
  classical
  have hdeg := SimpleGraph.isSubgraphDegenerate_iff.mp
    (SimpleGraph.isSubgraphDegenerate_degeneracy_of_finite G)
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hS : S = ∅
    · subst hS; simp
    · have hSne : (S : Set V).Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      obtain ⟨v, hvS, hvdeg⟩ := hdeg (S : Set V) (Set.toFinite _) hSne
      have hv_card : (S.filter (fun w => G.Adj v w)).card ≤ G.degeneracy := by
        have heq : { w ∈ (S : Set V) | G.Adj v w } =
            ((S.filter (fun w => G.Adj v w) : Finset V) : Set V) := by
          ext w; simp
        rwa [heq, Set.ncard_coe_finset] at hvdeg
      let S' := S.erase v
      have hS'_card : S'.card = m - 1 := by
        rw [Finset.card_erase_of_mem hvS, hcard]
      have hm_pos : 1 ≤ m := by
        have := Finset.card_pos.mpr ⟨v, hvS⟩; omega
      have hrec := ih S'.card (by omega) S' rfl
      have hsplit : ∑ u ∈ S, (S.filter (fun w => G.Adj u w)).card =
          (S.filter (fun w => G.Adj v w)).card +
          ∑ u ∈ S', (S.filter (fun w => G.Adj u w)).card := by
        rw [← Finset.add_sum_erase S (fun u => (S.filter (fun w => G.Adj u w)).card) hvS]
      have hS'_sum : ∑ u ∈ S', (S.filter (fun w => G.Adj u w)).card =
          ∑ u ∈ S', (S'.filter (fun w => G.Adj u w)).card +
          (S'.filter (fun u => G.Adj u v)).card := by
        have hterm : ∀ u ∈ S',
            (S.filter (fun w => G.Adj u w)).card =
            (S'.filter (fun w => G.Adj u w)).card + (if G.Adj u v then 1 else 0) := by
          intro u _
          have hinsert : S = insert v S' := (Finset.insert_erase hvS).symm
          have hv_not : v ∉ S' := Finset.notMem_erase v S
          conv_lhs => rw [hinsert]
          rw [Finset.filter_insert]
          split_ifs with hadj
          · rw [Finset.card_insert_of_notMem (fun h => hv_not (Finset.mem_filter.mp h).1)]
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      have hsymm :
          (S'.filter (fun u => G.Adj u v)).card ≤ (S.filter (fun w => G.Adj v w)).card := by
        refine Finset.card_le_card fun u hu => ?_
        obtain ⟨huS', hadj⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase huS', hadj.symm⟩
      rw [hsplit, hS'_sum]
      have hmul : 2 * G.degeneracy * S'.card + 2 * G.degeneracy = 2 * G.degeneracy * m := by
        rw [hS'_card]
        cases m with
        | zero => omega
        | succ m' => simp only [Nat.add_sub_cancel]; ring
      omega

/-- **Lemma 5 (`\label{lemma:not-many-hit-many}`, Alon–Gutner 2009)**: in a `d`-degenerate graph,
for any set `X` of at least `(4d + 2)k` vertices (`k ≥ 1`), at most `(4d + 2)k` vertices have at
least `|X| / k` neighbors in `X`. -/
theorem lemma_not_many_hit_many {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ}
    (hd : G.degeneracy ≤ d) (hk : 1 ≤ k) {X : Finset V}
    (hX : (4 * d + 2) * k ≤ X.card) :
    (Finset.univ.filter (fun v : V => X.card ≤ k * (X.filter (fun x => G.Adj v x)).card)).card ≤
      (4 * d + 2) * k := by
  classical
  set U := Finset.univ.filter (fun v : V => X.card ≤ k * (X.filter (fun x => G.Adj v x)).card)
  by_contra hgt
  have hge : (4 * d + 2) * k + 1 ≤ U.card := by omega
  obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq hge
  -- Double-count directed edges from `U'` to `X` inside `S := X ∪ U'`
  set S := X ∪ U'
  have hlow : U'.card * X.card ≤ k * ∑ u ∈ U', (X.filter (fun x => G.Adj u x)).card := by
    rw [Finset.mul_sum]
    calc U'.card * X.card = ∑ _u ∈ U', X.card := by simp
      _ ≤ ∑ u ∈ U', k * (X.filter (fun x => G.Adj u x)).card := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact (Finset.mem_filter.mp (hU'sub hu)).2
  have hup_sum : ∑ u ∈ U', (X.filter (fun x => G.Adj u x)).card ≤
      ∑ u ∈ S, (S.filter (fun x => G.Adj u x)).card := by
    calc ∑ u ∈ U', (X.filter (fun x => G.Adj u x)).card
        ≤ ∑ u ∈ U', (S.filter (fun x => G.Adj u x)).card := by
          refine Finset.sum_le_sum fun u _ => Finset.card_le_card fun x hx => ?_
          obtain ⟨hxX, hadj⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left U' hxX, hadj⟩
      _ ≤ ∑ u ∈ S, (S.filter (fun x => G.Adj u x)).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_union_right)
  have hdeg : ∑ u ∈ S, (S.filter (fun x => G.Adj u x)).card ≤ 2 * d * S.card :=
    (sum_deg_le_two_mul_degeneracy G S).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd))
  have hScard : S.card ≤ X.card + U'.card := Finset.card_union_le X U'
  have hup : k * ∑ u ∈ U', (X.filter (fun x => G.Adj u x)).card ≤
      2 * d * k * (X.card + U'.card) := by
    calc k * ∑ u ∈ U', (X.filter (fun x => G.Adj u x)).card
        ≤ k * (2 * d * S.card) := Nat.mul_le_mul_left k (hup_sum.trans hdeg)
      _ = 2 * d * k * S.card := by ring
      _ ≤ 2 * d * k * (X.card + U'.card) := Nat.mul_le_mul_left _ hScard
  have hcomb : U'.card * X.card ≤ 2 * d * k * (X.card + U'.card) := hlow.trans hup
  rw [hU'card] at hcomb
  nlinarith

/-- Real-division formulation of **Lemma 5 (`\label{lemma:not-many-hit-many}`)**: at most
`(4d + 2)k` vertices have at least `|X| / k` neighbors in `X`. -/
theorem lemma_not_many_hit_many_real {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ}
    (hd : G.degeneracy ≤ d) (hk : 1 ≤ k) {X : Finset V}
    (hX : (4 * d + 2) * k ≤ X.card) :
    (Finset.univ.filter (fun v : V =>
      (X.card : ℝ) / (k : ℝ) ≤ ((X.filter (fun x => G.Adj v x)).card : ℝ))).card ≤
      (4 * d + 2) * k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have heq : Finset.univ.filter (fun v : V =>
      (X.card : ℝ) / (k : ℝ) ≤ ((X.filter (fun x => G.Adj v x)).card : ℝ)) =
      Finset.univ.filter (fun v : V => X.card ≤ k * (X.filter (fun x => G.Adj v x)).card) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, div_le_iff₀ hkpos]
    constructor <;> intro h
    · exact_mod_cast
        (by linarith : (X.card : ℝ) ≤ (k : ℝ) * ((X.filter (fun x => G.Adj v x)).card : ℝ))
    · have : (X.card : ℝ) ≤ ((k * (X.filter (fun x => G.Adj v x)).card : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at this
      linarith
  rw [heq]
  exact lemma_not_many_hit_many G hd hk hX

/-! ### Lemma 6 (`lemma:must-hit-many`) -/

/-- **Lemma 6 (`\label{lemma:must-hit-many}`)**: if `X` is a nonempty union of smaller sides of
`K_{i, j}` bicliques in `G` and `V'` is a BFVD solution disjoint from `X`, then some `v ∈ V'`
has at least `|X| / k` neighbors in `X` (written exact in `ℕ` as `|X| ≤ k * |N(v) ∩ X|`). -/
theorem lemma_must_hit_many {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k : ℕ}
    {X : Finset V} (hXne : X.Nonempty)
    (hX_sides : ∀ u ∈ X, ∃ S T : Finset V, IsBiclique G i j S T ∧ u ∈ S ∧ S ⊆ X)
    {V' : Finset V} (hsol : IsBFVDSolution G i j k V') (hdisj : Disjoint V' X) :
    ∃ v ∈ V', X.card ≤ k * (X.filter (fun x => G.Adj v x)).card := by
  classical
  obtain ⟨hVcard, hVfree⟩ := isBFVDSolution_iff.mp hsol
  by_contra hno
  push Not at hno
  -- Show there exists `u ∈ X` with no neighbor in `V'`
  have hex_u : ∃ u ∈ X, ∀ v ∈ V', ¬ G.Adj v u := by
    let hit := X.filter (fun x => ∃ v ∈ V', G.Adj v x)
    have hlt : hit.card < X.card := by
      by_cases hVne : V'.Nonempty
      · have hcov : hit ⊆ V'.biUnion (fun v => X.filter (fun x => G.Adj v x)) := by
          intro x hx
          obtain ⟨hxX, v, hv, hadj⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hxX, hadj⟩⟩
        have hsum_lt : k * hit.card < k * X.card := by
          calc k * hit.card
              ≤ k * (V'.biUnion (fun v => X.filter (fun x => G.Adj v x))).card :=
                Nat.mul_le_mul_left k (Finset.card_le_card hcov)
            _ ≤ k * ∑ v ∈ V', (X.filter (fun x => G.Adj v x)).card :=
                Nat.mul_le_mul_left k Finset.card_biUnion_le
            _ = ∑ v ∈ V', k * (X.filter (fun x => G.Adj v x)).card := Finset.mul_sum ..
            _ < ∑ _v ∈ V', X.card := Finset.sum_lt_sum_of_nonempty hVne (fun v hv => hno v hv)
            _ = V'.card * X.card := by simp
            _ ≤ k * X.card := Nat.mul_le_mul_right X.card hVcard
        exact Nat.lt_of_mul_lt_mul_left hsum_lt
      · have hVempty : V' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hVne
        have hhit_empty : hit = ∅ := by
          ext x; simp [hit, hVempty]
        rw [hhit_empty, Finset.card_empty]
        exact Finset.card_pos.mpr hXne
    have hss : hit ⊂ X := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ X, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨u, huX, hu_not⟩ := Finset.exists_of_ssubset hss
    refine ⟨u, huX, fun v hv hadj => hu_not (Finset.mem_filter.mpr ⟨huX, v, hv, hadj⟩)⟩
  obtain ⟨u, huX, hu_noadj⟩ := hex_u
  obtain ⟨S, T, hST, huS, hSX⟩ := hX_sides u huX
  obtain ⟨hdisjST, hSc, hTc, hadjST⟩ := isBiclique_iff.mp hST
  have hS_surv : ∀ s ∈ S, s ∉ V' := fun s hs hsV =>
    Finset.disjoint_left.mp hdisj hsV (hSX hs)
  have hT_surv : ∀ t ∈ T, t ∉ V' := fun t ht htV =>
    hu_noadj t htV (hadjST u huS t ht).symm
  let S' : Finset { w : V // w ∉ V' } := S.attach.image (fun s => ⟨s.1, hS_surv s.1 s.2⟩)
  let T' : Finset { w : V // w ∉ V' } := T.attach.image (fun t => ⟨t.1, hT_surv t.1 t.2⟩)
  have hinjS : Function.Injective (fun s : { w // w ∈ S } =>
      (⟨s.1, hS_surv s.1 s.2⟩ : { w : V // w ∉ V' })) := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : { w : V // w ∉ V' } → V) h)
  have hinjT : Function.Injective (fun t : { w // w ∈ T } =>
      (⟨t.1, hT_surv t.1 t.2⟩ : { w : V // w ∉ V' })) := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : { w : V // w ∉ V' } → V) h)
  have hST' : IsBiclique (G.induce (V' : Set V)ᶜ) i j S' T' := by
    rw [isBiclique_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      obtain ⟨⟨s, hs⟩, _, hxs⟩ := Finset.mem_image.mp hxS
      obtain ⟨⟨t, ht⟩, _, hxt⟩ := Finset.mem_image.mp hxT
      have hst : s = t := congrArg (Subtype.val : { w : V // w ∉ V' } → V) (hxs.trans hxt.symm)
      exact Finset.disjoint_left.mp hdisjST hs (hst ▸ ht)
    · rw [Finset.card_image_of_injective _ hinjS, Finset.card_attach, hSc]
    · rw [Finset.card_image_of_injective _ hinjT, Finset.card_attach, hTc]
    · intro x hxS y hyT
      obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hyT
      exact hadjST s hs t ht
  exact (isBicliqueFree_iff.mp hVfree) (hasBiclique_iff.mpr ⟨S', T', hST'⟩)

/-- Real-division formulation of **Lemma 6 (`\label{lemma:must-hit-many}`)**: for `k ≥ 1`, some
`v ∈ V'` has at least `|X| / k` neighbors in `X`. -/
theorem lemma_must_hit_many_real {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k : ℕ} (hk : 1 ≤ k)
    {X : Finset V} (hXne : X.Nonempty)
    (hX_sides : ∀ u ∈ X, ∃ S T : Finset V, IsBiclique G i j S T ∧ u ∈ S ∧ S ⊆ X)
    {V' : Finset V} (hsol : IsBFVDSolution G i j k V') (hdisj : Disjoint V' X) :
    ∃ v ∈ V', (X.card : ℝ) / (k : ℝ) ≤ ((X.filter (fun x => G.Adj v x)).card : ℝ) := by
  obtain ⟨v, hv, hle⟩ := lemma_must_hit_many G hXne hX_sides hsol hdisj
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨v, hv, (div_le_iff₀ hkpos).mpr ?_⟩
  have hcast : (X.card : ℝ) ≤ ((k * (X.filter (fun x => G.Adj v x)).card : ℕ) : ℝ) := by
    exact_mod_cast hle
  push_cast at hcast
  linarith

/-! ### Lemma 7 (`lemma:branches`): Branching set `W = X ∪ U` -/

/-- Vertices of `G` adjacent to at least `X.length / k` vertices of `X`
(i.e., `|X| ≤ k * |N(v) ∩ X|`). -/
def heavyNeighbors (G : Graph) (X : List ℕ) (k : ℕ) : List ℕ :=
  G.distinctVertices.filter (fun v =>
    decide (X.length ≤ k * (X.filter (fun x => G.adjBool v x)).length))

/-- The Section 3 branching set `W = X ∪ U` (duplicate-free). -/
def dkBranchSet (G : Graph) (X : List ℕ) (k : ℕ) : List ℕ :=
  addNewFromList X (heavyNeighbors G X k)

/-- Membership in `dkBranchSet G X k`. -/
theorem mem_dkBranchSet_iff {G : Graph} {X : List ℕ} {k v : ℕ} :
    v ∈ dkBranchSet G X k ↔ v ∈ X ∨ v ∈ heavyNeighbors G X k :=
  mem_addNewFromList_iff

/-- `heavyNeighbors G X k` is duplicate-free and contained in `G.vertices`. -/
theorem heavyNeighbors_basic (G : Graph) (X : List ℕ) (k : ℕ) :
    (heavyNeighbors G X k).Nodup ∧ (∀ v ∈ heavyNeighbors G X k, v ∈ G.vertices) :=
  ⟨(Graph.nodup_distinctVertices G).filter _, fun _ hv =>
    Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1⟩

/-- **Lemma 7 (`\label{lemma:branches}`), parameterized form**: given any degeneracy upper bound
`d ≥ graphDegeneracy G`, `1 ≤ i ≤ j`, `1 ≤ k`, if `X := findBranchSetX G i j ((4d + 2) * k)` has
size at least `(4d + 2) * k`, then `W := dkBranchSet G X k` is a duplicate-free subset of
`G.vertices` of size at most `(8d + 4) * k + i` that intersects every BFVD solution of
`(G, i, j, k)`. -/
theorem lemma_branches_of_X_large {G : Graph} {i j d k : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hk : 1 ≤ k) (hd : graphDegeneracy G ≤ d)
    (hXge : (4 * d + 2) * k ≤ (findBranchSetX G i j ((4 * d + 2) * k)).length) :
    let W := dkBranchSet G (findBranchSetX G i j ((4 * d + 2) * k)) k
    W.Nodup ∧ (∀ w ∈ W, w ∈ G.vertices) ∧ W.length ≤ (8 * d + 4) * k + i ∧
    ∀ V' : Finset { u // u ∈ G.vertices }, IsBFVDSolution G.induced i j k V' →
      ∃ v ∈ V', v.1 ∈ W := by
  classical
  set thresh := (4 * d + 2) * k
  set X := findBranchSetX G i j thresh
  set U := heavyNeighbors G X k
  set W := dkBranchSet G X k
  obtain ⟨hXnd, hXmem, hXlen, ⟨𝒳, h𝒳sub, h𝒳eq⟩, _⟩ :=
    findBranchSetX_spec (G := G) (i := i) (j := j) (threshold := thresh) hi (hi.trans hij)
  have hUnd : U.Nodup := (heavyNeighbors_basic G X k).1
  have hUmem : ∀ v ∈ U, v ∈ G.vertices := (heavyNeighbors_basic G X k).2
  have hWnd : W.Nodup := nodup_addNewFromList hXnd hUnd
  have hWmem : ∀ w ∈ W, w ∈ G.vertices := fun w hw => by
    rcases mem_addNewFromList_iff.mp hw with h | h
    · exact hXmem w h
    · exact hUmem w h
  -- Lift `X` to `Finset { u // u ∈ G.vertices }`
  let Xf : Finset { u // u ∈ G.vertices } := Finset.univ.filter (fun v => v.1 ∈ X)
  have hXf_card : Xf.card = X.length := by
    have himg : Xf.image Subtype.val = X.toFinset := by
      ext v
      simp only [Xf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      exact ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun hv => ⟨⟨v, hXmem v hv⟩, hv, rfl⟩⟩
    rw [← List.toFinset_card_of_nodup hXnd, ← himg,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hdeg_eq : ∀ v : { u // u ∈ G.vertices },
      (Xf.filter (fun x => G.induced.Adj v x)).card =
      (X.filter (fun x => G.adjBool v.1 x)).length := by
    intro v
    have himg : (Xf.filter (fun x => G.induced.Adj v x)).image Subtype.val =
        (X.filter (fun x => G.adjBool v.1 x)).toFinset := by
      ext u
      simp only [Xf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff]
      constructor
      · rintro ⟨w, ⟨hwX, hadj⟩, rfl⟩; exact ⟨hwX, hadj⟩
      · rintro ⟨huX, hadj⟩; exact ⟨⟨u, hXmem u huX⟩, ⟨huX, hadj⟩, rfl⟩
    rw [← List.toFinset_card_of_nodup (hXnd.filter _), ← himg,
      Finset.card_image_of_injective _ Subtype.val_injective]
  -- Bound `U.length ≤ (4 * d + 2) * k` via Alon–Gutner Lemma 5
  have hUlen : U.length ≤ thresh := by
    let Uf : Finset { u // u ∈ G.vertices } :=
      Finset.univ.filter (fun v => Xf.card ≤ k * (Xf.filter (fun x => G.induced.Adj v x)).card)
    have hUimg : Uf.image Subtype.val = U.toFinset := by
      ext v
      simp only [Uf, U, heavyNeighbors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices,
        decide_eq_true_eq]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [hXf_card, hdeg_eq w] at hw
        exact ⟨w.2, hw⟩
      · rintro ⟨hvG, hle⟩
        refine ⟨⟨v, hvG⟩, ?_, rfl⟩
        rwa [hXf_card, hdeg_eq ⟨v, hvG⟩]
    have hcard_U : U.length = Uf.card := by
      rw [← List.toFinset_card_of_nodup hUnd, ← hUimg,
        Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcard_U]
    have hdeg_le : G.induced.degeneracy ≤ d := by rwa [← graphDegeneracy_eq]
    exact lemma_not_many_hit_many G.induced hdeg_le hk (by rw [hXf_card]; exact hXge)
  have hWlen : W.length ≤ (8 * d + 4) * k + i := by
    have hle := length_addNewFromList_le X U
    change W.length ≤ X.length + U.length at hle
    have hXlen' : X.length ≤ thresh + i := hXlen
    dsimp only [thresh] at hXlen' hUlen
    nlinarith
  refine ⟨hWnd, hWmem, hWlen, ?_⟩
  intro V' hsol
  by_cases hhitX : ∃ v ∈ V', v.1 ∈ X
  · obtain ⟨v, hv, hvX⟩ := hhitX
    exact ⟨v, hv, mem_addNewFromList_iff.mpr (Or.inl hvX)⟩
  · push Not at hhitX
    have hdisj : Disjoint V' Xf := by
      rw [Finset.disjoint_left]
      intro v hv hvX
      exact hhitX v hv (Finset.mem_filter.mp hvX).2
    have hXne : Xf.Nonempty := by
      rw [← Finset.card_pos, hXf_card]
      have hXge' : (4 * d + 2) * k ≤ X.length := hXge
      nlinarith
    have hX_sides : ∀ u ∈ Xf,
        ∃ S T : Finset { w // w ∈ G.vertices }, IsBiclique G.induced i j S T ∧ u ∈ S ∧ S ⊆ Xf := by
      intro u hu
      have huX : u.1 ∈ X := (Finset.mem_filter.mp hu).2
      obtain ⟨S, hS𝒳, huS⟩ := (h𝒳eq u).mp huX
      obtain ⟨T, hST⟩ := mem_smallerSides_iff.mp (h𝒳sub hS𝒳)
      refine ⟨S, T, hST, huS, fun s hs => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h𝒳eq s).mpr ⟨S, hS𝒳, hs⟩⟩
    obtain ⟨v, hvV', hv_heavy⟩ := lemma_must_hit_many G.induced hXne hX_sides hsol hdisj
    rw [hXf_card, hdeg_eq v] at hv_heavy
    have hvU : v.1 ∈ U := by
      simp only [U, heavyNeighbors, List.mem_filter, Graph.mem_distinctVertices, decide_eq_true_eq]
      exact ⟨v.2, hv_heavy⟩
    exact ⟨v, hvV', mem_addNewFromList_iff.mpr (Or.inr hvU)⟩

/-- **Lemma 7 (`\label{lemma:branches}`)**: if `sside(G) > (4d + 2)k` (with `1 ≤ i ≤ j` and
`1 ≤ k`), then `dkBranchSet G (findBranchSetX G i j ((4d + 2)k)) k` has at most `(8d + 4)k + i`
vertices and intersects every BFVD solution of `(G, i, j, k)`. -/
theorem lemma_branches {G : Graph} {i j k : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hk : 1 ≤ k)
    (hsside : (4 * graphDegeneracy G + 2) * k < sside G.induced i j) :
    let W := dkBranchSet G (findBranchSetX G i j ((4 * graphDegeneracy G + 2) * k)) k
    W.Nodup ∧ (∀ w ∈ W, w ∈ G.vertices) ∧ W.length ≤ (8 * graphDegeneracy G + 4) * k + i ∧
    ∀ V' : Finset { u // u ∈ G.vertices }, IsBFVDSolution G.induced i j k V' →
      ∃ v ∈ V', v.1 ∈ W := by
  set thresh := (4 * graphDegeneracy G + 2) * k
  set X := findBranchSetX G i j thresh
  have hXge : thresh ≤ X.length := by
    by_contra hlt
    have hlt' : X.length < thresh := Nat.lt_of_not_le hlt
    obtain ⟨hXnd, hXmem, _, _, hfull⟩ :=
      findBranchSetX_spec (G := G) (i := i) (j := j) (threshold := thresh) hi (hi.trans hij)
    have hfull' := hfull hlt'
    classical
    have himg : Subtype.val '' smallerSideUnion G.induced i j = (X.toFinset : Set ℕ) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact (hfull' u).mp hu
      · intro hv; exact ⟨⟨v, hXmem v hv⟩, (hfull' ⟨v, hXmem v hv⟩).mpr hv, rfl⟩
    have hss_eq : sside G.induced i j = X.length := by
      rw [sside_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
        Set.ncard_coe_finset, List.toFinset_card_of_nodup hXnd]
    omega
  exact lemma_branches_of_X_large hi hij hk le_rfl hXge

/-- `heavyNeighbors` is polynomial-time computable (with `k` in binary). -/
theorem computableInPolyTime_heavyNeighbors :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => heavyNeighbors p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  let encIn := encPair (encPair encGraph (encList encNat)) encNat
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1) encIn encGraph :=
    ((fst encGraph _).comp (fst _ encNat)).of_enc_eq fun _ => rfl
  have hX : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2) encIn (encList encNat) :=
    ((snd encGraph _).comp (fst _ encNat)).of_enc_eq fun _ => rfl
  have hk : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2) encIn encNat :=
    snd _ encNat
  have hdv : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1.distinctVertices)
      encIn (encList encNat) :=
    ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp
      hG).of_enc_eq fun _ => rfl
  unfold heavyNeighbors
  refine filterWithInput
    (test := fun p v =>
      decide (p.1.2.length ≤ p.2 * (p.1.2.filter (fun x => p.1.1.adjBool v x)).length))
    hdv ?_
  let encQ := encPair encIn encNat
  have hG' := (hG.comp (fst encIn encNat)).of_enc_eq fun _ => rfl
  have hX' := (hX.comp (fst encIn encNat)).of_enc_eq fun _ => rfl
  have hk' := (hk.comp (fst encIn encNat)).of_enc_eq fun _ => rfl
  have hv' : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2) encQ encNat :=
    snd encIn encNat
  have hXlen : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.2.length)
      encQ encNat := (unary_to_binary.comp ((length_list encNat).comp hX')).of_enc_eq fun _ => rfl
  have hnbrs : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.2.filter (fun x => q.1.1.1.adjBool q.2 x))
      encQ (encList encNat) :=
    filterWithInput (test := fun q x => q.1.1.1.adjBool q.2 x) hX'
      (Graph.computableInPolyTime_adjBool.comp
        (((hG'.comp (fst encQ encNat)).prod (hv'.comp (fst encQ encNat))).prod (snd encQ encNat)))
  have hdeg : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
        (q.1.1.2.filter (fun x => q.1.1.1.adjBool q.2 x)).length)
      encQ encNat :=
    (unary_to_binary.comp ((length_list encNat).comp hnbrs)).of_enc_eq fun _ => rfl
  exact (binary_le.comp (hXlen.prod (binary_mul.comp (hk'.prod hdeg)))).of_enc_eq fun _ => rfl

/-- `dkBranchSet` is polynomial-time computable (with `k` in binary). -/
theorem computableInPolyTime_dkBranchSet :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => dkBranchSet p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  let encIn := encPair (encPair encGraph (encList encNat)) encNat
  have hX : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2) encIn (encList encNat) :=
    ((snd encGraph _).comp (fst _ encNat)).of_enc_eq fun _ => rfl
  unfold dkBranchSet
  exact (computableInPolyTime_addNewFromList.comp
    (hX.prod computableInPolyTime_heavyNeighbors)).of_enc_eq fun _ => rfl

end Papers.arxiv_2308_00501
