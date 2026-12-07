module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import Papers.arxiv_2308_00501.BDDKernel
public import Papers.arxiv_2308_00501.WBDDPathRule

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_00501.FeedbackEdgeNum
import Papers.arxiv_2308_00501.FeedbackEdgeStruct
import Papers.arxiv_2308_00501.WBDDKernelCore

/-!
# Section 6: Feedback-Edge-Number Kernels for Biclique-Free Vertex Deletion (Theorem 15, Prop 25)

Formalizes the remaining Section 6 results of `arXiv:2308.00501`:
- **Rule 8 (`rr:fen:bfvd-1`, `main.tex:1019–1024`)**: deleting vertices of degree at most 1 when
  $2 \le i \le j$.
- **Rule 9 & Lemma 24 (`rr:fen:bfvd-2`, `main.tex:1026–1040`)**: deleting the center vertex $v_3$
  of any 5-vertex inner-degree-2 path $(v_1, v_2, v_3, v_4, v_5)$ when $2 \le i \le j$.
- **Proposition 25 (`prop:bfvd-fen`, `main.tex:1045–1048`)**: \textsc{BFVD} with $i \ge 2$ admits a
  linear $O(\mathrm{fen})$ vertex/edge kernel (`|V'| ≤ 12 · fen`, `|E'| ≤ 12 · fen`) and hence a
  polynomial kernel (`HasPolyKernel`).
- **Theorem 15 (`thm:bdd-fen-kernel`, `main.tex:703–706`)**: \textsc{BFVD} parameterized by
  $\mathrm{fen}$ admits an $O(\mathrm{fen}^2)$ kernel for $i = 1$ (from Proposition 23 via
  `bdd_mem_iff_bfvd_one`) and an $O(\mathrm{fen})$ kernel for $i \ge 2$ (from Proposition 25).

## Main definitions

* `Papers.«arxiv-2308.00501».bfvdGe2ReduceStep`, `bfvdGe2ReduceExhaustive`: polynomial-time
  exhaustive reduction under Rules 8 and 9.
* `Papers.«arxiv-2308.00501».bfvdGe2Kernel`: linear $O(\mathrm{fen})$ kernelization for `BFVDGe2`.
* `Papers.«arxiv-2308.00501».bfvdOneKernel`: quadratic $O(\mathrm{fen}^2)$ kernelization for
  `BFVDFixed 1`.

## Main results

* `Papers.«arxiv-2308.00501».rr_fen_bfvd_1`: Rule 8 (`rr:fen:bfvd-1`).
* `Papers.«arxiv-2308.00501».lemma_rr_fen_bfvd_2`: Rule 9 & Lemma 24 (`rr:fen:bfvd-2`).
* `Papers.«arxiv-2308.00501».prop_bfvd_fen`, `prop_bfvd_fen_hasPolyKernel`: **Proposition 25**.
* `Papers.«arxiv-2308.00501».thm_bdd_fen_kernel`: **Theorem 15**.
* `Papers.«arxiv-2308.00501».thm_bfvd_fen_hasPolyKernel`: unified `HasPolyKernel` for `BFVD`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Rules 8–9 and Lemma 24 (`rr:fen:bfvd-1`, `rr:fen:bfvd-2`) -/

section AbstractRules

variable {V W : Type*}

/-- Any vertex of degree at most `1` belongs to no biclique `K_{i, j}` with `2 ≤ i ≤ j`
(`rr:fen:bfvd-1`, `main.tex:1024`). -/
theorem not_partOfBicliqueVert_of_degree_le_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {i j : ℕ} (hi : 2 ≤ i) (hj : i ≤ j) {v : V}
    (hdeg : G.degree v ≤ 1) : ¬ PartOfBicliqueVert G i j v := by
  intro h
  obtain ⟨S, T, hST, hvS | hvT⟩ := partOfBicliqueVert_iff.mp h
  · have hST' := isBiclique_iff.mp hST
    have hsub : T ⊆ G.neighborFinset v := fun t ht => by
      rw [mem_neighborFinset]; exact hST'.2.2.2 v hvS t ht
    have hcard := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hST'.2.2.1] at hcard
    omega
  · have hST' := isBiclique_iff.mp hST
    have hsub : S ⊆ G.neighborFinset v := fun s hs => by
      rw [mem_neighborFinset]; exact (hST'.2.2.2 s hs v hvT).symm
    have hcard := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hST'.2.1] at hcard
    omega

/-- **Rule 8 (`rr:fen:bfvd-1`, `main.tex:1019–1024`)**: when `2 ≤ i ≤ j`, deleting a vertex of
degree at most `1` preserves \textsc{BFVD} solutions. -/
theorem rr_fen_bfvd_1 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {i j k : ℕ}
    (hi : 2 ≤ i) (hj : i ≤ j) {v : V} (hdeg : G.degree v ≤ 1) :
    HasBFVDSolution G i j k ↔ HasBFVDSolution (G.induce ({v}ᶜ : Set V)) i j k :=
  rule1_delete_vert_iff (not_partOfBicliqueVert_of_degree_le_one hi hj hdeg)

private lemma not_biclique_side_center {G : SimpleGraph V} {p : Fin 5 ↪ V}
    (hp : IsInnerDegTwoPath G 5 p) {A B : Finset V} (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hv : p ⟨2, by omega⟩ ∈ A) : False := by
  classical
  obtain ⟨_, _, hnbr⟩ := isInnerDegTwoPath_iff.mp hp
  have hN1 := hnbr ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hN2 := hnbr ⟨2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hN3 := hnbr ⟨3, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hBsub : B ⊆ {p ⟨1, by omega⟩, p ⟨3, by omega⟩} := by
    intro b hb
    have hmem : b ∈ G.neighborSet (p ⟨2, by omega⟩) := hadj _ hv b hb
    rw [hN2] at hmem
    simpa using hmem
  have hBeq : B = {p ⟨1, by omega⟩, p ⟨3, by omega⟩} :=
    Finset.eq_of_subset_of_card_le hBsub ((Finset.card_le_two).trans hB)
  have hp1B : p ⟨1, by omega⟩ ∈ B := by rw [hBeq]; simp
  have hp3B : p ⟨3, by omega⟩ ∈ B := by rw [hBeq]; simp
  have hAsub : A ⊆ {p ⟨2, by omega⟩} := by
    intro a ha
    have h1 : a ∈ G.neighborSet (p ⟨1, by omega⟩) := (hadj a ha _ hp1B).symm
    have h3 : a ∈ G.neighborSet (p ⟨3, by omega⟩) := (hadj a ha _ hp3B).symm
    rw [hN1] at h1
    rw [hN3] at h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h3
    rw [Finset.mem_singleton]
    rcases h1 with rfl | rfl
    · rcases h3 with h02 | h04
      · have := congrArg Fin.val (p.injective h02); dsimp only at this; omega
      · have := congrArg Fin.val (p.injective h04); dsimp only at this; omega
    · rfl
  have hcard := Finset.card_le_card hAsub
  rw [Finset.card_singleton] at hcard
  omega

/-- The middle vertex `p 2` of an inner-degree-2 path on 5 vertices belongs to no biclique
`K_{i, j}` with `2 ≤ i ≤ j` (`rr:fen:bfvd-2`, `main.tex:1035–1039`). -/
theorem not_partOfBicliqueVert_of_deg2_path5 {G : SimpleGraph V} {i j : ℕ}
    (hi : 2 ≤ i) (hj : i ≤ j) {p : Fin 5 ↪ V} (hp : IsInnerDegTwoPath G 5 p) :
    ¬ PartOfBicliqueVert G i j (p ⟨2, by omega⟩) := by
  intro h
  obtain ⟨S, T, hST, hvS | hvT⟩ := partOfBicliqueVert_iff.mp h
  · have hST' := isBiclique_iff.mp hST
    exact not_biclique_side_center hp (by rw [hST'.2.1]; exact hi)
      (by rw [hST'.2.2.1]; omega) hST'.2.2.2 hvS
  · have hST' := isBiclique_iff.mp hST
    exact not_biclique_side_center hp (by rw [hST'.2.2.1]; omega)
      (by rw [hST'.2.1]; exact hi) (fun t ht s hs => (hST'.2.2.2 s hs t ht).symm) hvT

/-- **Rule 9 & Lemma 24 (`rr:fen:bfvd-2`, `main.tex:1026–1040`)**:
If `(p 0, p 1, p 2, p 3, p 4)` is an inner-degree-2 path on 5 vertices in `G` and `2 ≤ i ≤ j`,
deleting `p 2` preserves \textsc{BFVD} solutions. -/
theorem lemma_rr_fen_bfvd_2 {G : SimpleGraph V} {i j k : ℕ}
    (hi : 2 ≤ i) (hj : i ≤ j) {p : Fin 5 ↪ V} (hp : IsInnerDegTwoPath G 5 p) :
    HasBFVDSolution G i j k ↔
      HasBFVDSolution (G.induce ({p ⟨2, by omega⟩}ᶜ : Set V)) i j k :=
  rule1_delete_vert_iff (not_partOfBicliqueVert_of_deg2_path5 hi hj hp)

private lemma hasBFVDSolution_iso_dir {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : GA ≃g GB) {i j k : ℕ} (h : HasBFVDSolution GA i j k) : HasBFVDSolution GB i j k := by
  obtain ⟨D, hD⟩ := hasBFVDSolution_iff.mp h
  rw [isBFVDSolution_iff_hits] at hD
  rw [hasBFVDSolution_iff]
  refine ⟨D.map f.toEquiv.toEmbedding, isBFVDSolution_iff_hits.mpr ⟨by simp [hD.1], ?_⟩⟩
  intro S T hST ⟨hDS, hDT⟩
  have hSTb := isBiclique_iff.mp hST
  let S' := S.map f.symm.toEquiv.toEmbedding
  let T' := T.map f.symm.toEquiv.toEmbedding
  have hST' : IsBiclique GA i j S' T' := by
    refine isBiclique_iff.mpr ⟨(Finset.disjoint_map _).mpr hSTb.1, by simp [S', hSTb.2.1],
      by simp [T', hSTb.2.2.1], fun s hs t ht => ?_⟩
    obtain ⟨s0, hs0, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨t0, ht0, rfl⟩ := Finset.mem_map.mp ht
    exact f.symm.map_rel_iff.mpr (hSTb.2.2.2 s0 hs0 t0 ht0)
  refine hD.2 S' T' hST' ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]; intro a haD haS
    obtain ⟨s0, hs0, hs0eq⟩ := Finset.mem_map.mp haS
    exact Finset.disjoint_left.mp hDS
      (Finset.mem_map.mpr ⟨a, haD, by
        change f a = s0
        have h1 : f (f.symm s0) = s0 := f.apply_symm_apply s0
        exact (congrArg f hs0eq.symm).trans h1⟩) hs0
  · rw [Finset.disjoint_left]; intro a haD haT
    obtain ⟨t0, ht0, ht0eq⟩ := Finset.mem_map.mp haT
    exact Finset.disjoint_left.mp hDT
      (Finset.mem_map.mpr ⟨a, haD, by
        change f a = t0
        have h1 : f (f.symm t0) = t0 := f.apply_symm_apply t0
        exact (congrArg f ht0eq.symm).trans h1⟩) ht0

/-- Graph isomorphism invariance of `HasBFVDSolution`. -/
private lemma hasBFVDSolution_iso_iff' {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {i j k : ℕ} : HasBFVDSolution G i j k ↔ HasBFVDSolution H i j k :=
  ⟨hasBFVDSolution_iso_dir e, hasBFVDSolution_iso_dir e.symm⟩

end AbstractRules

/-! ### Polynomial-time exhaustive reduction for `BFVDGe2` (Proposition 25) -/

/-- Initial deduplicated graph for `BFVDGe2` kernelization. -/
def bfvdGe2Init (G : Graph) : Graph :=
  ⟨G.distinctVertices, G.edges⟩

/-- One step of Rules 8 and 9: delete a vertex of degree at most 1 if one exists, else delete the
middle vertex of a 5-vertex inner-degree-2 path if `findDeg2Path5` finds one. -/
def bfvdGe2ReduceStep (G : Graph) : Graph :=
  (G.vertices.find? fun v => decide (vertDeg G v ≤ 1)).elim
    ((findDeg2Path5 G).elim G fun P =>
      ⟨G.vertices.filter fun u => decide (u ≠ P.getD 2 0), G.edges⟩)
    (fun v => ⟨G.vertices.filter fun u => decide (u ≠ v), G.edges⟩)

/-- Exhaustive application of Rules 8 and 9, running `|V(G)|` iterations of
`bfvdGe2ReduceStep`. -/
def bfvdGe2ReduceExhaustive (G : Graph) : Graph :=
  bfvdGe2ReduceStep^[G.distinctVertices.length] (bfvdGe2Init G)

/-- Invariant preserved by every step of `bfvdGe2ReduceStep`. -/
private def BFVDGe2Inv (G0 G : Graph) : Prop :=
  G.vertices.Nodup ∧
  (∀ v ∈ G.vertices, v ∈ G0.vertices) ∧
  G.edges = G0.edges ∧
  graphFEN G ≤ graphFEN G0 ∧
  ∀ i j k, 2 ≤ i → i ≤ j →
    (HasBFVDSolution G.induced i j k ↔ HasBFVDSolution G0.induced i j k)

/-- Reducedness predicate: minimum degree at least 2 and no 5-vertex inner-degree-2 path. -/
private def BFVDGe2Reduced (G : Graph) : Prop :=
  (∀ v ∈ G.vertices, 2 ≤ vertDeg G v) ∧
  ∀ p : Fin 5 ↪ { v // v ∈ G.vertices }, ¬ IsInnerDegTwoPath G.induced 5 p

private lemma graphFEN_filter_le' (G : Graph) (p : ℕ → Bool) :
    graphFEN ⟨G.vertices.filter p, G.edges⟩ ≤ graphFEN G := by
  rw [graphFEN_eq, graphFEN_eq]
  let S : Set { v // v ∈ G.vertices } := { v | p v.1 = true }
  let iso : (⟨G.vertices.filter p, G.edges⟩ : Graph).induced ≃g G.induced.induce S :=
    { toFun := fun u => ⟨⟨u.1, (List.mem_filter.mp u.2).1⟩, (List.mem_filter.mp u.2).2⟩
      invFun := fun u => ⟨u.1.1, List.mem_filter.mpr ⟨u.1.2, u.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [SimpleGraph.Iso.fesNum_eq iso]
  exact fesNum_induce_le G.induced S

private def filter_ne_iso (G : Graph) {v : ℕ} (hv : v ∈ G.vertices) :
    (⟨G.vertices.filter (fun u => decide (u ≠ v)), G.edges⟩ : Graph).induced ≃g
      G.induced.induce ({(⟨v, hv⟩ : { u // u ∈ G.vertices })}ᶜ : Set _) :=
  { toFun := fun u => ⟨⟨u.1, (List.mem_filter.mp u.2).1⟩, by
      have hne : u.1 ≠ v := by simpa using (List.mem_filter.mp u.2).2
      intro h; exact hne (congrArg Subtype.val h)⟩
    invFun := fun u => ⟨u.1.1, List.mem_filter.mpr ⟨u.1.2, by
      simp only [decide_eq_true_eq]
      intro h; exact u.2 (Subtype.ext h)⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }

private lemma filter_ne_length_lt' {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    (l.filter fun u => decide (u ≠ v)).length < l.length := by
  induction l with
  | nil => exact (List.not_mem_nil hv).elim
  | cons a tl ih =>
    simp only [List.mem_cons] at hv
    by_cases hav : a = v
    · subst hav
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le List.filter_sublist.length_le
    · simp only [List.filter_cons, ne_eq, hav, not_false_eq_true, decide_true, ↓reduceIte,
        List.length_cons]
      exact Nat.succ_lt_succ (ih (hv.resolve_left (Ne.symm hav)))

private lemma bfvdGe2Init_inv (G0 : Graph) : BFVDGe2Inv G0 (bfvdGe2Init G0) := by
  let iso : (bfvdGe2Init G0).induced ≃g G0.induced :=
    { toFun := fun v => ⟨v.1, Graph.mem_distinctVertices.mp v.2⟩
      invFun := fun v => ⟨v.1, Graph.mem_distinctVertices.mpr v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨Graph.nodup_distinctVertices G0, fun v hv => Graph.mem_distinctVertices.mp hv, rfl, ?_,
    fun i j k _ _ => hasBFVDSolution_iso_iff' iso⟩
  rw [graphFEN_eq, graphFEN_eq]
  exact (SimpleGraph.Iso.fesNum_eq iso).le

private lemma bfvdGe2ReduceStep_inv_progress {G0 G : Graph} (hinv : BFVDGe2Inv G0 G) :
    BFVDGe2Inv G0 (bfvdGe2ReduceStep G) ∧
    (BFVDGe2Reduced (bfvdGe2ReduceStep G) ∨
      (bfvdGe2ReduceStep G).vertices.length < G.vertices.length) := by
  obtain ⟨hnd, hvsub, hedges, hfen, hsol⟩ := hinv
  unfold bfvdGe2ReduceStep
  cases hf1 : G.vertices.find? (fun v => decide (vertDeg G v ≤ 1)) with
  | some v =>
    dsimp only [Option.elim]
    have hv : v ∈ G.vertices := List.mem_of_find?_eq_some hf1
    have hdeg1 : vertDeg G v ≤ 1 := by simpa using List.find?_some hf1
    refine ⟨⟨hnd.filter _, fun u hu => hvsub u (List.mem_filter.mp hu).1, hedges,
      (graphFEN_filter_le' G _).trans hfen, fun i j k hi hj => ?_⟩,
      Or.inr (filter_ne_length_lt' hv)⟩
    classical
    rw [hasBFVDSolution_iso_iff' (filter_ne_iso G hv), ← rr_fen_bfvd_1 hi hj
      (by rw [← vertDeg_eq_degree hnd hv]; exact hdeg1)]
    exact hsol i j k hi hj
  | none =>
    dsimp only [Option.elim]
    have hmin2 : ∀ v ∈ G.vertices, 2 ≤ vertDeg G v := fun v hv => by
      have h := List.find?_eq_none.mp hf1 v hv
      simp only [decide_eq_true_eq, not_le] at h
      omega
    cases hf2 : findDeg2Path5 G with
    | some P =>
      dsimp only [Option.elim]
      obtain ⟨p, hp_get, hp_path⟩ :=
        isValidDeg2Path_sound hnd (by omega) (findDeg2Path5_some_valid hf2)
      have hv : P.getD 2 0 ∈ G.vertices := by
        rw [← hp_get ⟨2, by omega⟩]; exact (p ⟨2, by omega⟩).2
      have hpeq : (⟨P.getD 2 0, hv⟩ : { u // u ∈ G.vertices }) = p ⟨2, by omega⟩ :=
        Subtype.ext (hp_get ⟨2, by omega⟩).symm
      refine ⟨⟨hnd.filter _, fun u hu => hvsub u (List.mem_filter.mp hu).1, hedges,
        (graphFEN_filter_le' G _).trans hfen, fun i j k hi hj => ?_⟩,
        Or.inr (filter_ne_length_lt' hv)⟩
      rw [hasBFVDSolution_iso_iff' (filter_ne_iso G hv), hpeq, ← lemma_rr_fen_bfvd_2 hi hj hp_path]
      exact hsol i j k hi hj
    | none =>
      dsimp only [Option.elim]
      exact ⟨⟨hnd, hvsub, hedges, hfen, hsol⟩,
        Or.inl ⟨hmin2, findDeg2Path5_none_no_path hnd hf2⟩⟩

private lemma bfvdGe2ReduceStep_eq_of_reduced {G : Graph}
    (hnd : G.vertices.Nodup) (hred : BFVDGe2Reduced G) :
    bfvdGe2ReduceStep G = G := by
  obtain ⟨hmin2, hno5⟩ := hred
  unfold bfvdGe2ReduceStep
  have hf1 : G.vertices.find? (fun v => decide (vertDeg G v ≤ 1)) = none := by
    rw [List.find?_eq_none]
    intro v hv
    have := hmin2 v hv
    simp only [decide_eq_true_eq]; omega
  have hf2 : findDeg2Path5 G = none := by
    cases h : findDeg2Path5 G with
    | none => rfl
    | some P =>
      obtain ⟨p, _, hp⟩ := isValidDeg2Path_sound hnd (by omega) (findDeg2Path5_some_valid h)
      exact (hno5 p hp).elim
  rw [hf1, hf2]
  rfl

private lemma bfvdGe2ReduceStep_iterate_inv (G0 : Graph) :
    ∀ t : ℕ, BFVDGe2Inv G0 (bfvdGe2ReduceStep^[t] (bfvdGe2Init G0))
  | 0 => bfvdGe2Init_inv G0
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact (bfvdGe2ReduceStep_inv_progress (bfvdGe2ReduceStep_iterate_inv G0 t)).1

private lemma bfvdGe2ReduceExhaustive_inv (G0 : Graph) :
    BFVDGe2Inv G0 (bfvdGe2ReduceExhaustive G0) :=
  bfvdGe2ReduceStep_iterate_inv G0 G0.distinctVertices.length

private lemma bfvdGe2ReduceStep_iterate_preserves_reduced {G0 : Graph} :
    ∀ (t : ℕ) {G : Graph}, BFVDGe2Inv G0 G → BFVDGe2Reduced G →
      BFVDGe2Reduced (bfvdGe2ReduceStep^[t] G)
  | 0, _, _, hred => hred
  | t + 1, G, hinv, hred => by
    rw [Function.iterate_succ_apply, bfvdGe2ReduceStep_eq_of_reduced hinv.1 hred]
    exact bfvdGe2ReduceStep_iterate_preserves_reduced t hinv hred

private lemma bfvdGe2ReduceStep_iterate_reduced {G0 : Graph} :
    ∀ (n : ℕ) {G : Graph}, BFVDGe2Inv G0 G → G.vertices.length ≤ n →
      BFVDGe2Reduced (bfvdGe2ReduceStep^[n] G)
  | 0, G, _, hlen => by
    simp only [Function.iterate_zero, id_eq]
    have hnil : G.vertices = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    refine ⟨fun v hv => by rw [hnil] at hv; exact (List.not_mem_nil hv).elim, fun p _ => ?_⟩
    exact List.eq_nil_iff_forall_not_mem.mp hnil (p ⟨0, by omega⟩).1 (p ⟨0, by omega⟩).2
  | n + 1, G, hinv, hlen => by
    rw [Function.iterate_succ_apply]
    obtain ⟨hinv', hred | hlt⟩ := bfvdGe2ReduceStep_inv_progress hinv
    · exact bfvdGe2ReduceStep_iterate_preserves_reduced n hinv' hred
    · exact bfvdGe2ReduceStep_iterate_reduced n hinv' (by omega)

private lemma bfvdGe2ReduceExhaustive_card_le (G0 : Graph) :
    (bfvdGe2ReduceExhaustive G0).vertices.length ≤
      (bfvdGe2ReduceExhaustive G0).induced.edgeFinset.card ∧
    (bfvdGe2ReduceExhaustive G0).induced.edgeFinset.card ≤ 12 * graphFEN G0 := by
  classical
  set G' := bfvdGe2ReduceExhaustive G0
  have hinv := bfvdGe2ReduceExhaustive_inv G0
  have hred : BFVDGe2Reduced G' :=
    bfvdGe2ReduceStep_iterate_reduced G0.distinctVertices.length (bfvdGe2Init_inv G0) le_rfl
  obtain ⟨hnd, _, _, hfen, _⟩ := hinv
  have hmin : ∀ v : { u // u ∈ G'.vertices }, 2 ≤ G'.induced.degree v := fun v => by
    rw [← vertDeg_eq_degree hnd v.2]
    exact hred.1 v.1 v.2
  have hcard := card_le_of_no_long_deg2_path G'.induced hmin (L := 3) le_rfl hred.2
  have hvcard : Fintype.card { u // u ∈ G'.vertices } = G'.vertices.length := by
    have h1 : Fintype.card { u // u ∈ G'.vertices } = G'.vertices.toFinset.card :=
      Fintype.card_of_subtype G'.vertices.toFinset fun _ => List.mem_toFinset
    rw [h1, List.toFinset_card_of_nodup hnd]
  rw [hvcard] at hcard
  have hfen' : SimpleGraph.fesNum G'.induced ≤ graphFEN G0 := by rw [← graphFEN_eq]; exact hfen
  exact ⟨hcard.1, hcard.2.trans (by omega)⟩

private theorem computableInPolyTime_bfvdGe2ReduceStep :
    ComputableInPolyTime bfvdGe2ReduceStep encGraph encGraph := by
  have hf1 : ComputableInPolyTime
      (fun G : Graph => G.vertices.find? fun v => decide (vertDeg G v ≤ 1))
      encGraph (encOption encNat) :=
    findWithInput (encGraph_vertices_polyTime id')
      (unary_le' (computableInPolyTime_vertDeg.comp ((fst encGraph encNat).prod (snd _ _)))
        (const (encOut := encUnary) 1))
  have hdelV : ComputableInPolyTime
      (fun p : Graph × ℕ => (⟨p.1.vertices.filter fun u => decide (u ≠ p.2), p.1.edges⟩ : Graph))
      (encPair encGraph encNat) encGraph := by
    have hG := fst encGraph encNat
    have hv := snd encGraph encNat
    have hvs : ComputableInPolyTime
        (fun p : Graph × ℕ => p.1.vertices.filter fun u => decide (u ≠ p.2))
        (encPair encGraph encNat) (encList encNat) := by
      refine filterWithInput (encGraph_vertices_polyTime hG) ?_
      exact (bool_not.comp (ComputableInPolyTime.beq (snd _ _) (hv.comp (fst _ _)))).of_enc_eq
        fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
    exact encGraph_mk_polyTime hvs (encGraph_edges_polyTime hG)
  have hdelP : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        (⟨p.1.vertices.filter fun u => decide (u ≠ p.2.getD 2 0), p.1.edges⟩ : Graph))
      (encPair encGraph (encList encNat)) encGraph :=
    (hdelV.comp ((fst encGraph (encList encNat)).prod
      (listGetDWithInput (snd encGraph (encList encNat))
        (const (encOut := encUnary) 2) 0))).of_enc_eq fun _ => rfl
  have ha2 := optionElimWithInput
    (body := fun G P => (⟨G.vertices.filter fun u => decide (u ≠ P.getD 2 0), G.edges⟩ : Graph))
    computableInPolyTime_findDeg2Path5 id' hdelP
  exact (optionElimWithInput
    (body := fun G v => (⟨G.vertices.filter fun u => decide (u ≠ v), G.edges⟩ : Graph))
    hf1 ha2 hdelV).of_enc_eq fun _ => rfl

/-- `bfvdGe2ReduceExhaustive` is computable in polynomial time. -/
theorem computableInPolyTime_bfvdGe2ReduceExhaustive :
    ComputableInPolyTime bfvdGe2ReduceExhaustive encGraph encGraph := by
  have hcount : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hinit : ComputableInPolyTime bfvdGe2Init encGraph encGraph :=
    (encGraph_mk_polyTime Graph.computableInPolyTime_distinctVertices
      (encGraph_edges_polyTime id')).of_enc_eq fun _ => rfl
  have hbound : PolyBounded (fun G : Graph => (encGraph G).length)
      (fun G : Graph => 3 * (encGraph G).length + 1) :=
    PolyBounded.of_forall_le 4 1 fun _ => by simp; omega
  have hit := ComputableInPolyTime.iterate hcount hinit computableInPolyTime_bfvdGe2ReduceStep
    hbound fun G i _ => by
      obtain ⟨hnd, hvsub, hedges, _, _⟩ := bfvdGe2ReduceStep_iterate_inv G i
      have hv_le := length_encList_nodup_subset_vertices_le hnd hvsub
      have he_le : (encList (encPair encNat encNat) G.edges).length ≤ (encGraph G).length := by
        enc_len [encGraph_apply]
      rw [encGraph_apply, length_encPair]
      dsimp only
      rw [hedges]
      omega
  exact hit.of_enc_eq fun _ => rfl

/-! ### Linear kernel for `BFVDGe2` (Proposition 25) -/

/-- Trivial YES-instance of `BFVDGe2` (empty graph, `k = 0`, `i = 2`, `j = 2`, `fen = 0`). -/
def bfvdGe2TrivialYes : BFVDInstance :=
  ⟨⟨[], []⟩, 0, 2, 2⟩

/-- Trivial NO-instance of `BFVDGe2` (`i = 0 < 2`, `fen = 0`). -/
def bfvdGe2TrivialNo : BFVDInstance :=
  ⟨⟨[], []⟩, 0, 0, 0⟩

private lemma graphFEN_empty : graphFEN ⟨[], []⟩ = 0 := by
  rw [graphFEN_eq, SimpleGraph.fesNum_def]
  apply Nat.eq_zero_of_le_zero
  refine Nat.sInf_le ⟨∅, SimpleGraph.isFeedbackEdgeSet_iff.mpr ⟨by simp, fun v _ _ =>
    (List.not_mem_nil v.2).elim⟩, by simp⟩

private lemma bfvdGe2TrivialYes_mem : bfvdGe2TrivialYes ∈ BFVDGe2 := by
  rw [mem_BFVDGe2_iff, mem_BFVD_iff, hasBFVDSolution_iff]
  dsimp only [bfvdGe2TrivialYes]
  refine ⟨le_rfl, by omega, le_rfl, ∅, isBFVDSolution_iff_hits.mpr ⟨by simp, fun S _ hST _ => ?_⟩⟩
  have hST' := isBiclique_iff.mp hST
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hST'.2.1]; omega)
  obtain ⟨v, _⟩ := hne
  exact List.not_mem_nil v.2

private lemma bfvdGe2TrivialNo_not_mem : bfvdGe2TrivialNo ∉ BFVDGe2 := by
  rw [mem_BFVDGe2_iff]
  rintro ⟨h2, _⟩
  simp [bfvdGe2TrivialNo] at h2

/-- Polynomial-time linear $O(\mathrm{fen})$ kernelization for `BFVDGe2` (`prop:bfvd-fen`). -/
def bfvdGe2Kernel (x : BFVDInstance) : BFVDInstance :=
  if 2 ≤ x.i ∧ x.i ≤ x.j then
    let G' := bfvdGe2ReduceExhaustive x.graph
    if G'.vertices.length < x.i + x.j ∨ G'.vertices.length ≤ x.k then bfvdGe2TrivialYes
    else ⟨relabelGraph G', x.k, x.i, x.j⟩
  else bfvdGe2TrivialNo

/-- Unfolding characterization of `bfvdGe2Kernel`. -/
theorem bfvdGe2Kernel_eq (x : BFVDInstance) :
    bfvdGe2Kernel x =
      if 2 ≤ x.i ∧ x.i ≤ x.j then
        let G' := bfvdGe2ReduceExhaustive x.graph
        if G'.vertices.length < x.i + x.j ∨ G'.vertices.length ≤ x.k then bfvdGe2TrivialYes
        else ⟨relabelGraph G', x.k, x.i, x.j⟩
      else bfvdGe2TrivialNo := by
  exact (rfl : _ = bfvdGe2Kernel x).symm

/-- `bfvdGe2Kernel` preserves membership in `BFVDGe2`. -/
theorem bfvdGe2Kernel_mem_iff (x : BFVDInstance) : bfvdGe2Kernel x ∈ BFVDGe2 ↔ x ∈ BFVDGe2 := by
  rw [bfvdGe2Kernel_eq]
  by_cases hij : 2 ≤ x.i ∧ x.i ≤ x.j
  · simp only [hij, and_self, ↓reduceIte]
    set G' := bfvdGe2ReduceExhaustive x.graph
    obtain ⟨hnd, _, _, _, hsol⟩ := bfvdGe2ReduceExhaustive_inv x.graph
    have hsol' : HasBFVDSolution G'.induced x.i x.j x.k ↔
        HasBFVDSolution x.graph.induced x.i x.j x.k := hsol x.i x.j x.k hij.1 hij.2
    have hcard : Fintype.card { u // u ∈ G'.vertices } = G'.vertices.length := by
      have h1 : Fintype.card { u // u ∈ G'.vertices } = G'.vertices.toFinset.card :=
        Fintype.card_of_subtype G'.vertices.toFinset fun _ => List.mem_toFinset
      rw [h1, List.toFinset_card_of_nodup hnd]
    by_cases htriv : G'.vertices.length < x.i + x.j ∨ G'.vertices.length ≤ x.k
    · simp only [htriv, ↓reduceIte]
      have hmemx : x ∈ BFVDGe2 := by
        rw [mem_BFVDGe2_iff, mem_BFVD_iff, ← hsol']
        refine ⟨hij.1, by omega, hij.2, ?_⟩
        rw [hasBFVDSolution_iff]
        rcases htriv with hlt | hle
        · refine ⟨∅, isBFVDSolution_iff_hits.mpr ⟨by simp, fun S T hST _ => ?_⟩⟩
          have hST' := isBiclique_iff.mp hST
          have hu : (S ∪ T).card ≤ Fintype.card { u // u ∈ G'.vertices } := Finset.card_le_univ _
          rw [Finset.card_union_of_disjoint hST'.1, hST'.2.1, hST'.2.2.1, hcard] at hu
          omega
        · refine ⟨Finset.univ, isBFVDSolution_iff_hits.mpr ⟨by rwa [Finset.card_univ, hcard],
            fun S _ hST ⟨hDS, _⟩ => ?_⟩⟩
          have hST' := isBiclique_iff.mp hST
          have hne : S.Nonempty := Finset.card_pos.mp (by rw [hST'.2.1]; omega)
          obtain ⟨v, hv⟩ := hne
          exact Finset.disjoint_left.mp hDS (Finset.mem_univ v) hv
      exact ⟨fun _ => hmemx, fun _ => bfvdGe2TrivialYes_mem⟩
    · simp only [htriv, ↓reduceIte, mem_BFVDGe2_iff, mem_BFVD_iff]
      rw [← hsol']
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        hasBFVDSolution_iso_iff' (relabelGraphInducedIso hnd)
  · simp only [hij, ↓reduceIte]
    have hnotx : x ∉ BFVDGe2 := by
      rw [mem_BFVDGe2_iff, mem_BFVD_iff]
      rintro ⟨h2, _, hle, _⟩
      exact hij ⟨h2, hle⟩
    exact ⟨fun h => (bfvdGe2TrivialNo_not_mem h).elim, fun h => (hnotx h).elim⟩

/-- Linear vertex/edge bounds and parameter non-increase for `bfvdGe2Kernel x`:
`|V(G')| ≤ 12 · fen(G)`, `|E(G')| ≤ 12 · fen(G)`, and `fen(G') ≤ fen(G)`. -/
theorem bfvdGe2Kernel_graph_bounds (x : BFVDInstance) :
    (bfvdGe2Kernel x).graph.vertices.length ≤ 12 * graphFEN x.graph ∧
    (bfvdGe2Kernel x).graph.edges.length ≤ 12 * graphFEN x.graph ∧
    graphFEN (bfvdGe2Kernel x).graph ≤ graphFEN x.graph := by
  rw [bfvdGe2Kernel_eq]
  by_cases hij : 2 ≤ x.i ∧ x.i ≤ x.j
  · simp only [hij, and_self, ↓reduceIte]
    set G' := bfvdGe2ReduceExhaustive x.graph
    obtain ⟨hnd, _, _, hfen, _⟩ := bfvdGe2ReduceExhaustive_inv x.graph
    by_cases htriv : G'.vertices.length < x.i + x.j ∨ G'.vertices.length ≤ x.k
    · simp only [htriv, ↓reduceIte, bfvdGe2TrivialYes, List.length_nil]
      exact ⟨Nat.zero_le _, Nat.zero_le _, by rw [graphFEN_empty]; exact Nat.zero_le _⟩
    · simp only [htriv, ↓reduceIte]
      obtain ⟨hVE, hE⟩ := bfvdGe2ReduceExhaustive_card_le x.graph
      refine ⟨?_, ?_, ?_⟩
      · rw [relabelGraph_vertices, List.length_range]
        exact hVE.trans hE
      · rw [relabelGraph_edges_length hnd]
        exact hE
      · rw [relabelGraph_graphFEN_eq hnd]
        exact hfen
  · simp only [hij, ↓reduceIte, bfvdGe2TrivialNo, List.length_nil]
    exact ⟨Nat.zero_le _, Nat.zero_le _, by rw [graphFEN_empty]; exact Nat.zero_le _⟩

/-- Quadratic bit-length bound for `encBFVD (bfvdGe2Kernel x)` as a function of
`graphFEN x.graph`. -/
theorem bfvdGe2Kernel_enc_length_le (x : BFVDInstance) :
    (encBFVD (bfvdGe2Kernel x)).length ≤
      (4000 + (encBFVD bfvdGe2TrivialYes).length + (encBFVD bfvdGe2TrivialNo).length) *
        (graphFEN x.graph + 1) ^ 2 := by
  set C := 4000 + (encBFVD bfvdGe2TrivialYes).length + (encBFVD bfvdGe2TrivialNo).length
  set f := graphFEN x.graph
  set P2 := (f + 1) ^ 2
  have h1sq : 1 ≤ P2 := Nat.one_le_pow 2 (f + 1) (by omega)
  have hyes : (encBFVD bfvdGe2TrivialYes).length ≤ C * P2 :=
    (show (encBFVD bfvdGe2TrivialYes).length ≤ C by dsimp [C]; omega).trans
      (Nat.le_mul_of_pos_right C h1sq)
  have hno : (encBFVD bfvdGe2TrivialNo).length ≤ C * P2 :=
    (show (encBFVD bfvdGe2TrivialNo).length ≤ C by dsimp [C]; omega).trans
      (Nat.le_mul_of_pos_right C h1sq)
  rw [bfvdGe2Kernel_eq]
  by_cases hij : 2 ≤ x.i ∧ x.i ≤ x.j
  · simp only [hij, and_self, ↓reduceIte]
    set G' := bfvdGe2ReduceExhaustive x.graph
    obtain ⟨hnd, _, _, _, _⟩ := bfvdGe2ReduceExhaustive_inv x.graph
    by_cases htriv : G'.vertices.length < x.i + x.j ∨ G'.vertices.length ≤ x.k
    · simp only [htriv, ↓reduceIte]; exact hyes
    · simp only [htriv, ↓reduceIte]
      push Not at htriv
      obtain ⟨hVE, hE⟩ := bfvdGe2ReduceExhaustive_card_le x.graph
      set n := G'.vertices.length
      have hn : n ≤ 12 * f := hVE.trans hE
      have hm : (relabelGraph G').edges.length ≤ 12 * f := by
        rw [relabelGraph_edges_length hnd]; exact hE
      have hG_enc := length_encGraph_relabelGraph_le G'
      have hnn : n * (2 * n + 1) ≤ 12 * f * (2 * (12 * f) + 1) := Nat.mul_le_mul hn (by omega)
      have hnm : (relabelGraph G').edges.length * (6 * n + 5) ≤
          12 * f * (6 * (12 * f) + 5) := Nat.mul_le_mul hm (by omega)
      have hf2_eq : P2 = f * f + 2 * f + 1 := by dsimp only [P2]; ring
      have hnn' : 12 * f * (2 * (12 * f) + 1) ≤ 300 * P2 := by
        calc 12 * f * (2 * (12 * f) + 1) = 288 * (f * f) + 12 * f := by ring
          _ ≤ 300 * (f * f + 2 * f + 1) := by omega
          _ = 300 * P2 := by rw [hf2_eq]
      have hnm' : 12 * f * (6 * (12 * f) + 5) ≤ 900 * P2 := by
        calc 12 * f * (6 * (12 * f) + 5) = 864 * (f * f) + 60 * f := by ring
          _ ≤ 900 * (f * f + 2 * f + 1) := by omega
          _ = 900 * P2 := by rw [hf2_eq]
      have hG_le : (encGraph (relabelGraph G')).length ≤ 1600 * P2 := by
        change (encGraph (relabelGraph G')).length ≤
          2 * (n * (2 * n + 1)) + (relabelGraph G').edges.length * (6 * n + 5) + 4 at hG_enc
        have h1 := hnn.trans hnn'
        have h2 := hnm.trans hnm'
        omega
      have hf_le : f ≤ P2 := by omega
      have hk_enc : (encNat x.k).length ≤ 12 * P2 :=
        (length_encNat_le_self' x.k).trans (by omega)
      have hi_enc : (encNat x.i).length ≤ 12 * P2 :=
        (length_encNat_le_self' x.i).trans (by omega)
      have hj_enc : (encNat x.j).length ≤ 12 * P2 :=
        (length_encNat_le_self' x.j).trans (by omega)
      have htot : (encBFVD ⟨relabelGraph G', x.k, x.i, x.j⟩).length =
          2 * (encGraph (relabelGraph G')).length + 1 +
          (2 * (encNat x.k).length + 1 +
          (2 * (encNat x.i).length + 1 + (encNat x.j).length)) := by
        rw [encBFVD_apply, length_encPair, length_encPair, length_encPair]
      have hC_ge : 4000 ≤ C := by dsimp [C]; omega
      have hCP : 4000 * P2 ≤ C * P2 := Nat.mul_le_mul_right P2 hC_ge
      change (encBFVD ⟨relabelGraph G', x.k, x.i, x.j⟩).length ≤ C * P2
      omega
  · simp only [hij, ↓reduceIte]; exact hno

/-- `bfvdGe2Kernel` is computable in polynomial time. -/
theorem computableInPolyTime_bfvdGe2Kernel :
    ComputableInPolyTime bfvdGe2Kernel encBFVD encBFVD := by
  have hG := encBFVD_graph_polyTime id'
  have hk := encBFVD_k_polyTime id'
  have hi := encBFVD_i_polyTime id'
  have hj := encBFVD_j_polyTime id'
  have hc1 := binary_le' (const (encOut := encNat) 2) hi
  have hc2 := binary_le' hi hj
  have hcond : ComputableInPolyTime (fun x : BFVDInstance => decide (2 ≤ x.i ∧ x.i ≤ x.j))
      encBFVD encBool :=
    (ComputableInPolyTime.ite hc1 hc2 (const false)).of_enc_eq fun x =>
      congrArg encBool (by by_cases h1 : 2 ≤ x.i <;> by_cases h2 : x.i ≤ x.j <;> simp [h1, h2])
  have hG' : ComputableInPolyTime (fun x : BFVDInstance => bfvdGe2ReduceExhaustive x.graph)
      encBFVD encGraph :=
    (computableInPolyTime_bfvdGe2ReduceExhaustive.comp hG).of_enc_eq fun _ => rfl
  have hnv : ComputableInPolyTime
      (fun x : BFVDInstance => (bfvdGe2ReduceExhaustive x.graph).vertices.length)
      encBFVD encNat :=
    unary_to_binary.comp ((length_list encNat).comp (encGraph_vertices_polyTime hG'))
  have ht1 := binary_lt' hnv (binary_add' hi hj)
  have ht2 := binary_le' hnv hk
  have htriv : ComputableInPolyTime
      (fun x : BFVDInstance =>
        decide ((bfvdGe2ReduceExhaustive x.graph).vertices.length < x.i + x.j ∨
          (bfvdGe2ReduceExhaustive x.graph).vertices.length ≤ x.k))
      encBFVD encBool :=
    (ComputableInPolyTime.ite ht1 (const true) ht2).of_enc_eq fun x =>
      congrArg encBool (by
        by_cases h1 : (bfvdGe2ReduceExhaustive x.graph).vertices.length < x.i + x.j <;>
          by_cases h2 : (bfvdGe2ReduceExhaustive x.graph).vertices.length ≤ x.k <;>
          simp [h1, h2])
  have hrel : ComputableInPolyTime
      (fun x : BFVDInstance => relabelGraph (bfvdGe2ReduceExhaustive x.graph))
      encBFVD encGraph :=
    (computableInPolyTime_relabelGraph.comp hG').of_enc_eq fun _ => rfl
  have hmain := encBFVD_mk_polyTime hrel hk hi hj
  have hbr1 := ComputableInPolyTime.ite htriv (const (encOut := encBFVD) bfvdGe2TrivialYes) hmain
  have hbr2 := ComputableInPolyTime.ite hcond hbr1 (const (encOut := encBFVD) bfvdGe2TrivialNo)
  exact hbr2.of_enc_eq fun x => congrArg encBFVD (by rw [bfvdGe2Kernel_eq]; simp)

/-- **Proposition 25 (`prop:bfvd-fen`, `main.tex:1045–1048`)**:
**Biclique-Free Vertex Deletion** (\textsc{BFVD}) with $i \ge 2$ admits a polynomial-time
kernelization `bfvdGe2Kernel` whose output graph has at most `12 · fen(G)` vertices, at most
`12 · fen(G)` edges, and feedback edge number at most `fen(G)`. -/
theorem prop_bfvd_fen :
    ComputableInPolyTime bfvdGe2Kernel encBFVD encBFVD ∧
    (∀ x, bfvdGe2Kernel x ∈ BFVDGe2 ↔ x ∈ BFVDGe2) ∧
    (∀ x, (bfvdGe2Kernel x).graph.vertices.length ≤ 12 * graphFEN x.graph ∧
      (bfvdGe2Kernel x).graph.edges.length ≤ 12 * graphFEN x.graph ∧
      graphFEN (bfvdGe2Kernel x).graph ≤ graphFEN x.graph) :=
  ⟨computableInPolyTime_bfvdGe2Kernel, bfvdGe2Kernel_mem_iff, bfvdGe2Kernel_graph_bounds⟩

/-- **Proposition 25 (`prop:bfvd-fen`), `HasPolyKernel` form**:
`(BFVDGe2, graphFEN)` admits a polynomial kernel. -/
theorem prop_bfvd_fen_hasPolyKernel :
    HasPolyKernel encBFVD (fun x => graphFEN x.graph) BFVDGe2 := by
  let C := 4000 + (encBFVD bfvdGe2TrivialYes).length + (encBFVD bfvdGe2TrivialNo).length
  refine ⟨bfvdGe2Kernel, fun f => C * (f + 1) ^ 2, ?_, ?_⟩
  · fun_prop
  · refine ⟨computableInPolyTime_bfvdGe2Kernel, bfvdGe2Kernel_mem_iff,
      bfvdGe2Kernel_enc_length_le, fun x => ?_⟩
    have hfen := (bfvdGe2Kernel_graph_bounds x).2.2
    have hC1 : 1 ≤ C := by dsimp [C]; omega
    nlinarith

/-! ### Quadratic kernel for `BFVDFixed 1` and Theorem 15 (`thm:bdd-fen-kernel`) -/

/-- Polynomial-time $O(\mathrm{fen}^2)$ kernelization for `BFVDFixed 1`, obtained by translating
to \textsc{BDD} (`r = j - 1`), running `bddKernel`, and translating back (`j' = r' + 1`). -/
def bfvdOneKernel (x : BFVDInstance) : BFVDInstance :=
  if x.i = 1 ∧ 1 ≤ x.j then
    let y := bddKernel ⟨x.graph, x.k, x.j - 1⟩
    ⟨y.graph, y.k, 1, y.r + 1⟩
  else ⟨⟨[], []⟩, 0, 0, 0⟩

/-- Unfolding characterization of `bfvdOneKernel`. -/
theorem bfvdOneKernel_eq (x : BFVDInstance) :
    bfvdOneKernel x =
      if x.i = 1 ∧ 1 ≤ x.j then
        let y := bddKernel ⟨x.graph, x.k, x.j - 1⟩
        ⟨y.graph, y.k, 1, y.r + 1⟩
      else ⟨⟨[], []⟩, 0, 0, 0⟩ := by
  exact (rfl : _ = bfvdOneKernel x).symm

/-- `bfvdOneKernel` preserves membership in `BFVDFixed 1`. -/
theorem bfvdOneKernel_mem_iff (x : BFVDInstance) :
    bfvdOneKernel x ∈ BFVDFixed 1 ↔ x ∈ BFVDFixed 1 := by
  rw [bfvdOneKernel_eq]
  by_cases h : x.i = 1 ∧ 1 ≤ x.j
  · simp only [h, and_self, ↓reduceIte]
    let b : BDDInstance := ⟨x.graph, x.k, x.j - 1⟩
    have hxeq : x = ⟨b.graph, b.k, 1, b.r + 1⟩ := by
      ext <;> simp [b, h.1, Nat.sub_add_cancel h.2]
    rw [← bdd_mem_iff_bfvd_one (bddKernel b), bddKernel_mem_iff b, bdd_mem_iff_bfvd_one b, ← hxeq]
  · simp only [h, ↓reduceIte]
    have hl : (⟨⟨[], []⟩, 0, 0, 0⟩ : BFVDInstance) ∉ BFVDFixed 1 := by
      rw [mem_BFVDFixed_iff]; rintro ⟨h0, _⟩; exact absurd h0 (by decide)
    have hr : x ∉ BFVDFixed 1 := by
      rw [mem_BFVDFixed_iff, mem_BFVD_iff]
      rintro ⟨h1, _, hle, _⟩
      exact h ⟨h1, by omega⟩
    exact ⟨fun hm => (hl hm).elim, fun hm => (hr hm).elim⟩

/-- Quadratic vertex/edge bounds and parameter non-increase for `bfvdOneKernel x`. -/
theorem bfvdOneKernel_graph_bounds (x : BFVDInstance) :
    (bfvdOneKernel x).graph.vertices.length ≤
      900 * graphFEN x.graph ^ 2 + 30 * graphFEN x.graph + 2 ∧
    (bfvdOneKernel x).graph.edges.length ≤
      900 * graphFEN x.graph ^ 2 + 30 * graphFEN x.graph + 1 ∧
    graphFEN (bfvdOneKernel x).graph ≤ graphFEN x.graph := by
  rw [bfvdOneKernel_eq]
  by_cases h : x.i = 1 ∧ 1 ≤ x.j
  · simp only [h, and_self, ↓reduceIte]
    exact bddKernel_graph_bounds ⟨x.graph, x.k, x.j - 1⟩
  · simp only [h, ↓reduceIte, List.length_nil]
    exact ⟨by omega, by omega, by rw [graphFEN_empty]; exact Nat.zero_le _⟩

/-- Polynomial bit-length bound for `encBFVD (bfvdOneKernel x)` as a function of
`graphFEN x.graph`. -/
theorem bfvdOneKernel_enc_length_le (x : BFVDInstance) :
    (encBFVD (bfvdOneKernel x)).length ≤
      (80000000 + 4 * (encBDD bddTrivialYes).length + 4 * (encBDD bddTrivialNo).length +
        (encBFVD ⟨⟨[], []⟩, 0, 0, 0⟩).length) * (graphFEN x.graph + 1) ^ 4 := by
  set C := 80000000 + 4 * (encBDD bddTrivialYes).length + 4 * (encBDD bddTrivialNo).length +
    (encBFVD ⟨⟨[], []⟩, 0, 0, 0⟩).length
  set P4 := (graphFEN x.graph + 1) ^ 4
  have hP4 : 1 ≤ P4 := Nat.one_le_pow 4 (graphFEN x.graph + 1) (by omega)
  rw [bfvdOneKernel_eq]
  by_cases h : x.i = 1 ∧ 1 ≤ x.j
  · simp only [h, and_self, ↓reduceIte]
    set y := bddKernel ⟨x.graph, x.k, x.j - 1⟩
    have hy := bddKernel_enc_length_le ⟨x.graph, x.k, x.j - 1⟩
    have hyr1 : (encNat (y.r + 1)).length ≤ (encNat y.r).length + 1 := length_encNat_succ_le y.r
    have h1 : (encNat 1).length = 1 := by simp [encNat_apply]
    have htot : (encBFVD ⟨y.graph, y.k, 1, y.r + 1⟩).length =
        2 * (encGraph y.graph).length + 1 +
        (2 * (encNat y.k).length + 1 +
        (2 * (encNat 1).length + 1 + (encNat (y.r + 1)).length)) := by
      rw [encBFVD_apply, length_encPair, length_encPair, length_encPair]
    have hbdd_exp : (encBDD y).length =
        2 * (encGraph y.graph).length + 1 +
        (2 * (encNat y.k).length + 1 + (encNat y.r).length) := by
      rw [encBDD_apply, length_encPair, length_encPair]
    have htight : (encBFVD ⟨y.graph, y.k, 1, y.r + 1⟩).length ≤ (encBDD y).length + 4 := by
      omega
    have hC_ge : (20000000 + (encBDD bddTrivialYes).length + (encBDD bddTrivialNo).length) + 4 ≤
        C := by dsimp [C]; omega
    have hy' : (encBDD y).length ≤
        (20000000 + (encBDD bddTrivialYes).length + (encBDD bddTrivialNo).length) * P4 := hy
    have hmul := Nat.mul_le_mul_right P4 hC_ge
    change (encBFVD ⟨y.graph, y.k, 1, y.r + 1⟩).length ≤ C * P4
    nlinarith
  · simp only [h, ↓reduceIte]
    exact (show (encBFVD ⟨⟨[], []⟩, 0, 0, 0⟩).length ≤ C by dsimp [C]; omega).trans
      (Nat.le_mul_of_pos_right C hP4)

/-- `bfvdOneKernel` is computable in polynomial time. -/
theorem computableInPolyTime_bfvdOneKernel :
    ComputableInPolyTime bfvdOneKernel encBFVD encBFVD := by
  have hG := encBFVD_graph_polyTime id'
  have hk := encBFVD_k_polyTime id'
  have hi := encBFVD_i_polyTime id'
  have hj := encBFVD_j_polyTime id'
  have hc1 : ComputableInPolyTime (fun x : BFVDInstance => decide (x.i = 1)) encBFVD encBool :=
    (ComputableInPolyTime.beq hi (const (encOut := encNat) 1)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hc2 := binary_le' (const (encOut := encNat) 1) hj
  have hcond : ComputableInPolyTime (fun x : BFVDInstance => decide (x.i = 1 ∧ 1 ≤ x.j))
      encBFVD encBool :=
    (ComputableInPolyTime.ite hc1 hc2 (const false)).of_enc_eq fun x =>
      congrArg encBool (by by_cases h1 : x.i = 1 <;> by_cases h2 : 1 ≤ x.j <;> simp [h1, h2])
  have hbddIn := encBDD_mk_polyTime hG hk (binary_sub' hj (const (encOut := encNat) 1))
  have hy : ComputableInPolyTime (fun x : BFVDInstance => bddKernel ⟨x.graph, x.k, x.j - 1⟩)
      encBFVD encBDD :=
    (computableInPolyTime_bddKernel.comp hbddIn).of_enc_eq fun _ => rfl
  have hmain := encBFVD_mk_polyTime (encBDD_graph_polyTime hy) (encBDD_k_polyTime hy)
    (const (encOut := encNat) 1) (binary_add' (encBDD_r_polyTime hy) (const (encOut := encNat) 1))
  have hbr := ComputableInPolyTime.ite hcond hmain (const (encOut := encBFVD) ⟨⟨[], []⟩, 0, 0, 0⟩)
  exact hbr.of_enc_eq fun x => congrArg encBFVD (by rw [bfvdOneKernel_eq]; simp)

/-- `HasPolyKernel` for `(BFVDFixed 1, graphFEN)`. -/
theorem bfvdOne_hasPolyKernel :
    HasPolyKernel encBFVD (fun x => graphFEN x.graph) (BFVDFixed 1) := by
  let C := 80000000 + 4 * (encBDD bddTrivialYes).length + 4 * (encBDD bddTrivialNo).length +
    (encBFVD ⟨⟨[], []⟩, 0, 0, 0⟩).length
  refine ⟨bfvdOneKernel, fun f => C * (f + 1) ^ 4, ?_, ?_⟩
  · fun_prop
  · refine ⟨computableInPolyTime_bfvdOneKernel, bfvdOneKernel_mem_iff,
      bfvdOneKernel_enc_length_le, fun x => ?_⟩
    have hfen := (bfvdOneKernel_graph_bounds x).2.2
    have hC1 : 1 ≤ C := by dsimp [C]; omega
    have hfp : graphFEN x.graph ≤ (graphFEN x.graph + 1) ^ 4 := by
      have h1 : graphFEN x.graph + 1 ≤ (graphFEN x.graph + 1) ^ 4 := by
        simpa using Nat.pow_le_pow_right (show 1 ≤ graphFEN x.graph + 1 by omega)
          (show 1 ≤ 4 by omega)
      omega
    exact hfen.trans (hfp.trans (Nat.le_mul_of_pos_left _ hC1))

/-- **Theorem 15 (`thm:bdd-fen-kernel`, `main.tex:703–706`)**:
**Biclique-Free Vertex Deletion** (\textsc{BFVD}) parameterized by the feedback edge number
$\mathrm{fen}$ admits:
1. for $i = 1$ (`BFVDFixed 1`), a polynomial-time $O(\mathrm{fen}^2)$ kernel (`bfvdOneKernel`,
   with $|V'| \le 900\,\mathrm{fen}^2 + 30\,\mathrm{fen} + 2$,
   $|E'| \le 900\,\mathrm{fen}^2 + 30\,\mathrm{fen} + 1$, and `HasPolyKernel`); and
2. for $i \ge 2$ (`BFVDGe2`), a polynomial-time $O(\mathrm{fen})$ kernel (`bfvdGe2Kernel`,
   with $|V'| \le 12\,\mathrm{fen}$, $|E'| \le 12\,\mathrm{fen}$, and `HasPolyKernel`). -/
theorem thm_bdd_fen_kernel :
    (ComputableInPolyTime bfvdOneKernel encBFVD encBFVD ∧
      (∀ x, bfvdOneKernel x ∈ BFVDFixed 1 ↔ x ∈ BFVDFixed 1) ∧
      (∀ x, (bfvdOneKernel x).graph.vertices.length ≤
          900 * graphFEN x.graph ^ 2 + 30 * graphFEN x.graph + 2 ∧
        (bfvdOneKernel x).graph.edges.length ≤
          900 * graphFEN x.graph ^ 2 + 30 * graphFEN x.graph + 1 ∧
        graphFEN (bfvdOneKernel x).graph ≤ graphFEN x.graph) ∧
      HasPolyKernel encBFVD (fun x => graphFEN x.graph) (BFVDFixed 1)) ∧
    (ComputableInPolyTime bfvdGe2Kernel encBFVD encBFVD ∧
      (∀ x, bfvdGe2Kernel x ∈ BFVDGe2 ↔ x ∈ BFVDGe2) ∧
      (∀ x, (bfvdGe2Kernel x).graph.vertices.length ≤ 12 * graphFEN x.graph ∧
        (bfvdGe2Kernel x).graph.edges.length ≤ 12 * graphFEN x.graph ∧
        graphFEN (bfvdGe2Kernel x).graph ≤ graphFEN x.graph) ∧
      HasPolyKernel encBFVD (fun x => graphFEN x.graph) BFVDGe2) :=
  ⟨⟨computableInPolyTime_bfvdOneKernel, bfvdOneKernel_mem_iff, bfvdOneKernel_graph_bounds,
      bfvdOne_hasPolyKernel⟩,
   ⟨computableInPolyTime_bfvdGe2Kernel, bfvdGe2Kernel_mem_iff, bfvdGe2Kernel_graph_bounds,
      prop_bfvd_fen_hasPolyKernel⟩⟩

/-- Combined polynomial kernel for full `BFVD` parameterized by `graphFEN`, dispatching `x.i = 1`
to `bfvdOneKernel` and `x.i ≥ 2` to `bfvdGe2Kernel`. -/
def bfvdFenKernel (x : BFVDInstance) : BFVDInstance :=
  if x.i = 1 then bfvdOneKernel x else bfvdGe2Kernel x

/-- Full `BFVD` parameterized by `graphFEN` admits a polynomial kernel (`HasPolyKernel`). -/
theorem thm_bfvd_fen_hasPolyKernel :
    HasPolyKernel encBFVD (fun x => graphFEN x.graph) BFVD := by
  let C1 := 80000000 + 4 * (encBDD bddTrivialYes).length + 4 * (encBDD bddTrivialNo).length +
    (encBFVD ⟨⟨[], []⟩, 0, 0, 0⟩).length
  let C2 := 4000 + (encBFVD bfvdGe2TrivialYes).length + (encBFVD bfvdGe2TrivialNo).length
  let C := C1 + C2
  refine ⟨bfvdFenKernel, fun f => C * (f + 1) ^ 4, ?_, ?_⟩
  · fun_prop
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : ComputableInPolyTime (fun x : BFVDInstance => decide (x.i = 1)) encBFVD encBool :=
        (ComputableInPolyTime.beq (encBFVD_i_polyTime id') (const (encOut := encNat) 1)).of_enc_eq
          fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
      exact (ComputableInPolyTime.ite hc computableInPolyTime_bfvdOneKernel
        computableInPolyTime_bfvdGe2Kernel).of_enc_eq fun x =>
          congrArg encBFVD (by unfold bfvdFenKernel; simp)
    · intro x
      unfold bfvdFenKernel
      by_cases h1 : x.i = 1
      · simp only [h1, ↓reduceIte]
        have hiff := bfvdOneKernel_mem_iff x
        rw [mem_BFVDFixed_iff, mem_BFVDFixed_iff] at hiff
        constructor
        · intro hm
          have hk1 : (bfvdOneKernel x).i = 1 := by
            rw [bfvdOneKernel_eq] at hm ⊢
            by_cases hj : 1 ≤ x.j
            · simp [h1, hj]
            · simp only [h1, hj, and_false, ↓reduceIte, mem_BFVD_iff] at hm
              omega
          exact (hiff.mp ⟨hk1, hm⟩).2
        · intro hm
          exact (hiff.mpr ⟨h1, hm⟩).2
      · simp only [h1, ↓reduceIte]
        have hiff := bfvdGe2Kernel_mem_iff x
        rw [mem_BFVDGe2_iff, mem_BFVDGe2_iff] at hiff
        constructor
        · intro hm
          have hk2 : 2 ≤ (bfvdGe2Kernel x).i := by
            rw [bfvdGe2Kernel_eq] at hm ⊢
            by_cases hij : 2 ≤ x.i ∧ x.i ≤ x.j
            · simp only [hij, and_self, ↓reduceIte] at hm ⊢
              split_ifs at hm ⊢
              · simp [bfvdGe2TrivialYes]
              · exact hij.1
            · simp only [hij, ↓reduceIte, bfvdGe2TrivialNo, mem_BFVD_iff] at hm
              omega
          exact (hiff.mp ⟨hk2, hm⟩).2
        · intro hm
          have hi2 : 2 ≤ x.i := by
            have := (mem_BFVD_iff.mp hm).1; omega
          exact (hiff.mpr ⟨hi2, hm⟩).2
    · intro x
      unfold bfvdFenKernel
      set f := graphFEN x.graph
      by_cases h1 : x.i = 1
      · simp only [h1, ↓reduceIte]
        exact (bfvdOneKernel_enc_length_le x).trans
          (Nat.mul_le_mul_right _ (show C1 ≤ C by dsimp [C]; omega))
      · simp only [h1, ↓reduceIte]
        have h24 : (f + 1) ^ 2 ≤ (f + 1) ^ 4 :=
          Nat.pow_le_pow_right (show 1 ≤ f + 1 by omega) (by omega)
        exact (bfvdGe2Kernel_enc_length_le x).trans
          (Nat.mul_le_mul (show C2 ≤ C by dsimp [C]; omega) h24)
    · intro x
      unfold bfvdFenKernel
      have hfen : graphFEN (if x.i = 1 then bfvdOneKernel x else bfvdGe2Kernel x).graph ≤
          graphFEN x.graph := by
        split_ifs
        · exact (bfvdOneKernel_graph_bounds x).2.2
        · exact (bfvdGe2Kernel_graph_bounds x).2.2
      have hC1 : 1 ≤ C := by dsimp [C, C1]; omega
      have hfp : graphFEN x.graph ≤ (graphFEN x.graph + 1) ^ 4 := by
        have h1 : graphFEN x.graph + 1 ≤ (graphFEN x.graph + 1) ^ 4 := by
          simpa using Nat.pow_le_pow_right (show 1 ≤ graphFEN x.graph + 1 by omega)
            (show 1 ≤ 4 by omega)
        omega
      exact hfen.trans (hfp.trans (Nat.le_mul_of_pos_left _ hC1))

end Papers.arxiv_2308_00501
