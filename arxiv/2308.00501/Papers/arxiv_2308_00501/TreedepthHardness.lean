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

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2308_00501.BDDTreedepthCore
public import Papers.arxiv_2308_00501.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Papers.arxiv_2308_00501.BDDTreedepthHardness
import Papers.arxiv_2308_00501.BDDTreedepthPoly
import Papers.arxiv_2308_00501.BDDTreedepthSwitch

/-!
# Section 5: Parameterized Hardness of BFVD by Treedepth (`TreedepthHardness`)

This module formalizes Section 5 of Goldmann, Kellerhals, and Koana (arXiv:2308.00501): for every
fixed `i ≥ 1`, \textsc{Biclique-Free Vertex Deletion} (\textsc{BFVD}) is $\mathrm{W}[1]$-hard
when parameterized by treedepth.

Given a \textsc{BDD} instance `(G, k, r)` on `n` distinct vertices, we set `t := i * n + i + 1`
and `j := t + r + 1` (ensuring `t > i * n` and `t > i` uniformly for all `i ≥ 1` and `n ≥ 0`),
replace each vertex `v` by `S'_v = {tdVid 0 v s | s < i}` and a pendant side
`T_v = {tdVid 1 v ℓ | ℓ < t}` forming `K_{i, t}`, and connect `tdVid 0 u 0` to `tdVid 0 v s` for
every original edge `uv` and `s < i`.

## Main definitions

* `Papers.«arxiv-2308.00501».bddToBFVDGraph`: graph gadget of the \textsc{BDD}-to-\textsc{BFVD}
  reduction.
* `Papers.«arxiv-2308.00501».bddToBFVD`: polynomial-time parameterized reduction from
  `BDDInstance` to `BFVDInstance`.

## Main results

* `Papers.«arxiv-2308.00501».computableInPolyTime_bddToBFVD`: `bddToBFVD i` is polynomial-time
  computable.
* `Papers.«arxiv-2308.00501».bddToBFVD_mem_iff`: `x ∈ BDD ↔ bddToBFVD i x ∈ BFVDFixed i`
  (for `1 ≤ i`).
* `Papers.«arxiv-2308.00501».bddToBFVD_treedepth_le`:
  `graphTD (bddToBFVD i x).graph ≤ i * graphTD x.graph + 1` (for `1 ≤ i`).
* `Papers.«arxiv-2308.00501».bfvd_wHard_treedepth`: Section 5 Theorem — for every fixed `1 ≤ i`,
  `WHard 1 encBFVD (fun x => graphTD x.graph) (BFVDFixed i)`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM

/-! ### Reduction `bddToBFVD` -/

/-- Graph constructed by the Section 5 reduction from \textsc{BDD} to \textsc{BFVD} for fixed
`i ≥ 1`, using pendant block size `t = i * n + i + 1`. -/
def bddToBFVDGraph (i : ℕ) (G : Graph) : Graph :=
  let n := G.distinctVertices.length
  let t := i * n + i + 1
  let dirE := cliqueDirEdges G
  let sVerts := (List.range n).flatMap fun v => (List.range i).map fun s => tdVid 0 v s
  let tVerts := (List.range n).flatMap fun v => (List.range t).map fun ℓ => tdVid 1 v ℓ
  let stEdges := (List.range n).flatMap fun v =>
    (List.range i).flatMap fun s =>
      (List.range t).map fun ℓ => (tdVid 0 v s, tdVid 1 v ℓ)
  let adjEdges := dirE.flatMap fun e =>
    (List.range i).map fun s => (tdVid 0 e.1 0, tdVid 0 e.2 s)
  { vertices := sVerts ++ tVerts
    edges := stEdges ++ adjEdges }

/-- Unfolding equation for `bddToBFVDGraph`. -/
theorem bddToBFVDGraph_eq (i : ℕ) (G : Graph) :
    bddToBFVDGraph i G =
      { vertices :=
          ((List.range G.distinctVertices.length).flatMap fun v =>
            (List.range i).map fun s => tdVid 0 v s) ++
          ((List.range G.distinctVertices.length).flatMap fun v =>
            (List.range (i * G.distinctVertices.length + i + 1)).map fun ℓ => tdVid 1 v ℓ)
        edges :=
          ((List.range G.distinctVertices.length).flatMap fun v =>
            (List.range i).flatMap fun s =>
              (List.range (i * G.distinctVertices.length + i + 1)).map fun ℓ =>
                (tdVid 0 v s, tdVid 1 v ℓ)) ++
          ((cliqueDirEdges G).flatMap fun e =>
            (List.range i).map fun s => (tdVid 0 e.1 0, tdVid 0 e.2 s)) } := by rfl

/-- Polynomial-time parameterized reduction from \textsc{BDD} to \textsc{BFVD} with fixed `i`. -/
def bddToBFVD (i : ℕ) (x : BDDInstance) : BFVDInstance :=
  let n := x.graph.distinctVertices.length
  let t := i * n + i + 1
  ⟨bddToBFVDGraph i x.graph, x.k, i, t + x.r + 1⟩

/-- Unfolding equation for `bddToBFVD`. -/
theorem bddToBFVD_eq (i : ℕ) (x : BDDInstance) :
    bddToBFVD i x =
      ⟨bddToBFVDGraph i x.graph, x.k, i, i * x.graph.distinctVertices.length + i + 1 + x.r + 1⟩ :=
  by rfl

/-! ### Polynomial-time computability of `bddToBFVD i` -/

open ComputableInPolyTime in
/-- For every fixed `i : ℕ`, `bddToBFVD i` is polynomial-time computable. -/
theorem computableInPolyTime_bddToBFVD (i : ℕ) :
    ComputableInPolyTime (bddToBFVD i) encBDD encBFVD := by
  let encE := encPair encNat encNat
  have hG : ComputableInPolyTime (fun x : BDDInstance => x.graph) encBDD encGraph := by fun_prop
  have hk : ComputableInPolyTime (fun x : BDDInstance => x.k) encBDD encNat := by fun_prop
  have hr : ComputableInPolyTime (fun x : BDDInstance => x.r) encBDD encNat := by fun_prop
  have hV : ComputableInPolyTime (fun x : BDDInstance => x.graph.distinctVertices)
      encBDD (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : BDDInstance => x.graph.distinctVertices.length)
      encBDD encUnary :=
    (length_list encNat).comp hV
  have ht : ComputableInPolyTime
      (fun x : BDDInstance => i * x.graph.distinctVertices.length + i + 1)
      encBDD encUnary := by
    have h1 := unary_mul.comp ((const (encOut := encUnary) i).prod hn)
    have h2 := unary_add.comp (h1.prod (const (encOut := encUnary) i))
    exact unary_add.comp (h2.prod (const (encOut := encUnary) 1))
  have hDirE : ComputableInPolyTime (fun x : BDDInstance => cliqueDirEdges x.graph)
      encBDD (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_cliqueDirEdges.comp hG
  have hTdV : ∀ tag : ℕ, ComputableInPolyTime (fun p : ℕ × ℕ => tdVid tag p.1 p.2)
      (encPair encUnary encUnary) encNat := fun tag =>
    (computableInPolyTime_tdVid.comp
      ((const (encOut := encNat) tag).prod
        ((unary_to_binary.comp (fst encUnary encUnary)).prod
          (unary_to_binary.comp (snd encUnary encUnary))))).of_enc_eq fun _ => rfl
  -- `sVerts`
  have hsRow : ComputableInPolyTime
      (fun v : ℕ => (List.range i).map fun s => tdVid 0 v s) encUnary (encList encNat) :=
    (mapWith (encA := encUnary) (encB := encNat) (encP := encUnary)
      (hTdV 0) id' (range.comp (const (encOut := encUnary) i))).of_enc_eq fun _ => rfl
  have hsVerts : ComputableInPolyTime
      (fun x : BDDInstance => (List.range x.graph.distinctVertices.length).flatMap fun v =>
        (List.range i).map fun s => tdVid 0 v s) encBDD (encList encNat) :=
    (flatMapWith (encA := encUnary) (encB := encNat) (encP := encUnary)
      (hsRow.comp (snd encUnary encUnary))
      (const (encOut := encUnary) 0) (range.comp hn)).of_enc_eq fun _ => rfl
  -- `tVerts`
  have htRow : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map fun ℓ => tdVid 1 p.2 ℓ)
      (encPair encUnary encUnary) (encList encNat) :=
    (mapWith (encA := encUnary) (encB := encNat) (encP := encUnary)
      (hTdV 1) (snd encUnary encUnary) (range.comp (fst encUnary encUnary))).of_enc_eq fun _ => rfl
  have htVerts : ComputableInPolyTime
      (fun x : BDDInstance => (List.range x.graph.distinctVertices.length).flatMap fun v =>
        (List.range (i * x.graph.distinctVertices.length + i + 1)).map fun ℓ => tdVid 1 v ℓ)
      encBDD (encList encNat) :=
    (flatMapWith (encA := encUnary) (encB := encNat) (encP := encUnary)
      htRow ht (range.comp hn)).of_enc_eq fun _ => rfl
  have hVerts := (listAppend encNat).comp (hsVerts.prod htVerts)
  -- `stEdges`
  have hstLeaf : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (tdVid 0 p.1.1 p.1.2, tdVid 1 p.1.1 p.2))
      (encPair (encPair encUnary encUnary) encUnary) encE := by
    have hp1 := fst (encPair encUnary encUnary) encUnary
    have hv := (fst encUnary encUnary).comp hp1
    have hs := (snd encUnary encUnary).comp hp1
    have hl := snd (encPair encUnary encUnary) encUnary
    exact (((hTdV 0).comp (hv.prod hs)).prod ((hTdV 1).comp (hv.prod hl))).of_enc_eq fun _ => rfl
  have hstMid : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        (List.range p.1.1).map fun ℓ => (tdVid 0 p.1.2 p.2, tdVid 1 p.1.2 ℓ))
      (encPair (encPair encUnary encUnary) encUnary) (encList encE) := by
    have hp1 := fst (encPair encUnary encUnary) encUnary
    have hpt := (fst encUnary encUnary).comp hp1
    have hpv := (snd encUnary encUnary).comp hp1
    have hps := snd (encPair encUnary encUnary) encUnary
    exact (mapWith (encA := encUnary) (encB := encE) (encP := encPair encUnary encUnary)
      hstLeaf (hpv.prod hps) (range.comp hpt)).of_enc_eq fun _ => rfl
  have hstOuter : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range i).flatMap fun s =>
        (List.range p.1).map fun ℓ => (tdVid 0 p.2 s, tdVid 1 p.2 ℓ))
      (encPair encUnary encUnary) (encList encE) :=
    (flatMapWith (encA := encUnary) (encB := encE) (encP := encPair encUnary encUnary)
      hstMid id' (range.comp (const (encOut := encUnary) i))).of_enc_eq fun _ => rfl
  have hstEdges : ComputableInPolyTime
      (fun x : BDDInstance => (List.range x.graph.distinctVertices.length).flatMap fun v =>
        (List.range i).flatMap fun s =>
          (List.range (i * x.graph.distinctVertices.length + i + 1)).map fun ℓ =>
            (tdVid 0 v s, tdVid 1 v ℓ))
      encBDD (encList encE) :=
    (flatMapWith (encA := encUnary) (encB := encE) (encP := encUnary)
      hstOuter ht (range.comp hn)).of_enc_eq fun _ => rfl
  -- `adjEdges`
  have hadjPair : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (tdVid 0 p.1.1 0, tdVid 0 p.1.2 p.2))
      (encPair (encPair encUnary encUnary) encUnary) encE := by
    have hp1 := fst (encPair encUnary encUnary) encUnary
    have hu := (fst encUnary encUnary).comp hp1
    have hv := (snd encUnary encUnary).comp hp1
    have hs := snd (encPair encUnary encUnary) encUnary
    exact (((hTdV 0).comp (hu.prod (const (encOut := encUnary) 0))).prod
      ((hTdV 0).comp (hv.prod hs))).of_enc_eq fun _ => rfl
  have hadjRow : ComputableInPolyTime
      (fun e : ℕ × ℕ => (List.range i).map fun s => (tdVid 0 e.1 0, tdVid 0 e.2 s))
      (encPair encUnary encUnary) (encList encE) :=
    (mapWith (encA := encUnary) (encB := encE) (encP := encPair encUnary encUnary)
      hadjPair id' (range.comp (const (encOut := encUnary) i))).of_enc_eq fun _ => rfl
  have hadjEdges : ComputableInPolyTime
      (fun x : BDDInstance => (cliqueDirEdges x.graph).flatMap fun e =>
        (List.range i).map fun s => (tdVid 0 e.1 0, tdVid 0 e.2 s))
      encBDD (encList encE) :=
    (flatMapWith (encA := encPair encUnary encUnary) (encB := encE) (encP := encUnary)
      (hadjRow.comp (snd encUnary (encPair encUnary encUnary)))
      (const (encOut := encUnary) 0) hDirE).of_enc_eq fun _ => rfl
  have hEdges := (listAppend encE).comp (hstEdges.prod hadjEdges)
  have hGraphMk : ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => Graph.mk p.1 p.2)
      (encPair (encList encNat) (encList encE)) encGraph := by fun_prop
  have hGraph : ComputableInPolyTime (fun x : BDDInstance => bddToBFVDGraph i x.graph)
      encBDD encGraph :=
    (hGraphMk.comp (hVerts.prod hEdges)).of_enc_eq fun x => by
      dsimp only [encE, Function.comp_apply]
      rw [bddToBFVDGraph_eq]
  have hj : ComputableInPolyTime
      (fun x : BDDInstance => i * x.graph.distinctVertices.length + i + 1 + x.r + 1)
      encBDD encNat := by
    have ht_bin := unary_to_binary.comp ht
    have htr := binary_add.comp (ht_bin.prod hr)
    exact binary_add.comp (htr.prod (const (encOut := encNat) 1))
  have hMk : ComputableInPolyTime
      (fun p : Graph × ℕ × ℕ × ℕ => (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : BFVDInstance))
      (encPair encGraph (encPair encNat (encPair encNat encNat))) encBFVD := by fun_prop
  exact (hMk.comp
    (hGraph.prod (hk.prod ((const (encOut := encNat) i).prod hj)))).of_enc_eq
    fun x => by
      dsimp only [Function.comp_apply]
      rw [bddToBFVD_eq]

/-! ### Graph structure and correctness (`bddToBFVD_mem_iff`) -/

/-- Exact vertex characterization of `bddToBFVDGraph i G`. -/
private lemma mem_bddToBFVDGraph_vertices {i : ℕ} {G : Graph} {u : ℕ} :
    u ∈ (bddToBFVDGraph i G).vertices ↔
      (∃ v < G.distinctVertices.length, ∃ s < i, u = tdVid 0 v s) ∨
      (∃ v < G.distinctVertices.length,
        ∃ ℓ < i * G.distinctVertices.length + i + 1, u = tdVid 1 v ℓ) := by
  rw [bddToBFVDGraph_eq]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro (⟨v, hv, s, hs, rfl⟩ | ⟨v, hv, ℓ, hℓ, rfl⟩)
    · exact Or.inl ⟨v, hv, s, hs, rfl⟩
    · exact Or.inr ⟨v, hv, ℓ, hℓ, rfl⟩
  · rintro (⟨v, hv, s, hs, rfl⟩ | ⟨v, hv, ℓ, hℓ, rfl⟩)
    · exact Or.inl ⟨v, hv, s, hs, rfl⟩
    · exact Or.inr ⟨v, hv, ℓ, hℓ, rfl⟩

/-- Exact adjacency characterization in `(bddToBFVDGraph i G).toSimpleGraph`. -/
private lemma bddToBFVDGraph_adj_iff {i : ℕ} {G : Graph} {x y : ℕ} :
    (bddToBFVDGraph i G).toSimpleGraph.Adj x y ↔
      (∃ v < G.distinctVertices.length, ∃ s < i,
        ∃ ℓ < i * G.distinctVertices.length + i + 1,
          (x = tdVid 0 v s ∧ y = tdVid 1 v ℓ) ∨ (y = tdVid 0 v s ∧ x = tdVid 1 v ℓ)) ∨
      (∃ u < G.distinctVertices.length, ∃ v < G.distinctVertices.length, ∃ s < i,
        G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) ∧
        ((x = tdVid 0 u 0 ∧ y = tdVid 0 v s) ∨ (y = tdVid 0 u 0 ∧ x = tdVid 0 v s))) := by
  rw [Graph.toSimpleGraph_adj, bddToBFVDGraph_eq]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, Prod.exists,
    Prod.mk.injEq, mem_cliqueDirEdges_iff, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨_, (⟨v, hv, s, hs, ℓ, hℓ, rfl, rfl⟩ | ⟨u, v, ⟨hu, hv, hadj⟩, s, hs, rfl, rfl⟩) |
        (⟨v, hv, s, hs, ℓ, hℓ, rfl, rfl⟩ | ⟨u, v, ⟨hu, hv, hadj⟩, s, hs, rfl, rfl⟩)⟩
    · exact Or.inl ⟨v, hv, s, hs, ℓ, hℓ, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨u, hu, v, hv, s, hs, hadj, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨v, hv, s, hs, ℓ, hℓ, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨u, hu, v, hv, s, hs, hadj, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (⟨v, hv, s, hs, ℓ, hℓ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨u, hu, v, hv, s, hs, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · refine ⟨?_, Or.inl (Or.inl ⟨v, hv, s, hs, ℓ, hℓ, rfl, rfl⟩)⟩
      intro h; rw [tdVid_eq_iff (by omega) (by omega)] at h; omega
    · refine ⟨?_, Or.inr (Or.inl ⟨v, hv, s, hs, ℓ, hℓ, rfl, rfl⟩)⟩
      intro h; rw [tdVid_eq_iff (by omega) (by omega)] at h; omega
    · refine ⟨?_, Or.inl (Or.inr ⟨u, v, ⟨hu, hv, hadj⟩, s, hs, rfl, rfl⟩)⟩
      intro h
      rw [tdVid_eq_iff (by omega) (by omega)] at h
      have huv : u = v := h.2.1
      subst huv
      exact hadj.ne rfl
    · refine ⟨?_, Or.inr (Or.inr ⟨u, v, ⟨hu, hv, hadj⟩, s, hs, rfl, rfl⟩)⟩
      intro h
      rw [tdVid_eq_iff (by omega) (by omega)] at h
      have hvu : v = u := h.2.1
      subst hvu
      exact hadj.ne rfl

/-- `Nat`-level BFVD characterization on `G.induced`. -/
private lemma hasBFVDSolution_induced_iff_nat {G : Graph} {i j k : ℕ} :
    HasBFVDSolution G.induced i j k ↔
      ∃ D : Finset ℕ, D.card ≤ k ∧ (∀ v ∈ D, v ∈ G.vertices) ∧
        ∀ A B : Finset ℕ, (∀ a ∈ A, a ∈ G.vertices ∧ a ∉ D) →
          (∀ b ∈ B, b ∈ G.vertices ∧ b ∉ D) →
          Disjoint A B → A.card = i → B.card = j →
          ¬ (∀ a ∈ A, ∀ b ∈ B, G.toSimpleGraph.Adj a b) := by
  classical
  rw [hasBFVDSolution_iff]
  constructor
  · rintro ⟨D', hD'⟩
    rw [isBFVDSolution_iff, isBicliqueFree_iff, hasBiclique_iff] at hD'
    obtain ⟨hcard, hfree⟩ := hD'
    refine ⟨D'.image Subtype.val, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hcard
    · intro v hv; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv; exact w.2
    · intro A B hA hB hdisj hAc hBc hadj
      let lift : (S : Finset ℕ) → (∀ x ∈ S, x ∈ G.vertices ∧ x ∉ D'.image Subtype.val) →
          Finset { v : { u // u ∈ G.vertices } // v ∈ (D' : Set _)ᶜ } := fun S hS =>
        Finset.univ.filter fun w => w.1.1 ∈ S
      have hlift_img : ∀ (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ G.vertices ∧ x ∉ D'.image Subtype.val),
          (lift S hS).image (fun w => w.1.1) = S := by
        intro S hS
        ext u
        simp only [lift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Subtype.exists, Set.mem_compl_iff, Finset.mem_coe]
        constructor
        · rintro ⟨_, _, _, huS, rfl⟩; exact huS
        · intro huS
          obtain ⟨huV, huD⟩ := hS u huS
          exact ⟨u, huV, fun h => huD (Finset.mem_image.mpr ⟨⟨u, huV⟩, h, rfl⟩), huS, rfl⟩
      have hinj : Function.Injective
          (fun w : { v : { u // u ∈ G.vertices } // v ∈ (D' : Set _)ᶜ } => w.1.1) :=
        fun _ _ h => Subtype.ext (Subtype.ext h)
      refine hfree ⟨lift A hA, lift B hB, isBiclique_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [Finset.disjoint_left]
        intro w hwA hwB
        simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and] at hwA hwB
        exact Finset.disjoint_left.mp hdisj hwA hwB
      · rw [← Finset.card_image_of_injective (lift A hA) hinj, hlift_img A hA, hAc]
      · rw [← Finset.card_image_of_injective (lift B hB) hinj, hlift_img B hB, hBc]
      · intro a ha b hb
        simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hadj a.1.1 ha b.1.1 hb
  · rintro ⟨D, hcard, hsub, hfree⟩
    let D' : Finset { u // u ∈ G.vertices } := Finset.univ.filter fun u => u.1 ∈ D
    have hD'_img : D'.image Subtype.val = D := by
      ext u
      simp only [D', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub u h, h⟩⟩
    refine ⟨D', isBFVDSolution_iff.mpr ⟨?_, ?_⟩⟩
    · rw [← Finset.card_image_of_injective D' Subtype.val_injective, hD'_img]; exact hcard
    · rw [isBicliqueFree_iff, hasBiclique_iff]
      rintro ⟨A', B', hbic⟩
      obtain ⟨hdisj, hAc, hBc, hadj⟩ := isBiclique_iff.mp hbic
      have hinj : Function.Injective
          (fun w : { v : { u // u ∈ G.vertices } // v ∈ (D' : Set _)ᶜ } => w.1.1) :=
        fun _ _ h => Subtype.ext (Subtype.ext h)
      refine hfree (A'.image fun w => w.1.1) (B'.image fun w => w.1.1) ?_ ?_ ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
        refine ⟨w.1.2, fun hD => ?_⟩
        exact w.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)
      · intro b hb
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hb
        refine ⟨w.1.2, fun hD => ?_⟩
        exact w.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)
      · rw [Finset.disjoint_left]
        intro u huA huB
        obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp huA
        obtain ⟨w₂, hw₂, heq⟩ := Finset.mem_image.mp huB
        have : w₁ = w₂ := hinj heq.symm
        subst this
        exact Finset.disjoint_left.mp hdisj hw₁ hw₂
      · rw [Finset.card_image_of_injective _ hinj, hAc]
      · rw [Finset.card_image_of_injective _ hinj, hBc]
      · intro a ha b hb
        obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hb
        exact hadj w₁ hw₁ w₂ hw₂

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Correctness of the Section 5 reduction for every `1 ≤ i`. -/
theorem bddToBFVD_mem_iff {i : ℕ} (hi : 1 ≤ i) (x : BDDInstance) :
    x ∈ BDD ↔ bddToBFVD i x ∈ BFVDFixed i := by
  classical
  let V := x.graph.distinctVertices
  let n := V.length
  let t := i * n + i + 1
  let j := t + x.r + 1
  let G' := bddToBFVDGraph i x.graph
  rw [bddToBFVD_eq, mem_BDD_iff, mem_BFVDFixed_iff, mem_BFVD_iff,
    hasBDDSolution_induced_iff_nat, hasBFVDSolution_induced_iff_nat]
  dsimp only
  simp only [true_and]
  have hij : i ≤ j := by omega
  constructor
  · -- Forward direction: BDD solution `S` lifts to `D = {tdVid 0 v 0 | V[v] ∈ S}`.
    rintro ⟨S, hS⟩
    obtain ⟨hScard, hSsub, hSdeg⟩ := isBDDSolNat_iff.mp hS
    refine ⟨hi, hij, ?_⟩
    let D : Finset ℕ := ((Finset.range n).filter fun v => V.getD v 0 ∈ S).image
      (fun v => tdVid 0 v 0)
    have hD_card : D.card ≤ x.k := by
      have h1 : D.card ≤ ((Finset.range n).filter fun v => V.getD v 0 ∈ S).card :=
        Finset.card_image_le
      have h2 : ((Finset.range n).filter fun v => V.getD v 0 ∈ S).card ≤ S.card := by
        have hinj : Set.InjOn (fun v => V.getD v 0)
            ((Finset.range n).filter fun v => V.getD v 0 ∈ S) := by
          intro v₁ hv₁ v₂ hv₂ heq
          have hlt₁ := Finset.mem_range.mp (Finset.mem_filter.mp hv₁).1
          have hlt₂ := Finset.mem_range.mp (Finset.mem_filter.mp hv₂).1
          dsimp only at heq
          rw [list_getD_eq_getElem V _ 0 hlt₁, list_getD_eq_getElem V _ 0 hlt₂] at heq
          exact (List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices x.graph)).mp heq
        have hsub' : ((Finset.range n).filter fun v => V.getD v 0 ∈ S).image
            (fun v => V.getD v 0) ⊆ S := by
          intro u hu
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
          exact (Finset.mem_filter.mp hv).2
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub'
      omega
    have hD_sub : ∀ u ∈ D, u ∈ G'.vertices := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      have hvlt := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      exact mem_bddToBFVDGraph_vertices.mpr (Or.inl ⟨v, hvlt, 0, by omega, rfl⟩)
    refine ⟨D, hD_card, hD_sub, fun A B hA hB hdisj hAc hBc hadj => ?_⟩
    -- Step 1: `B` cannot lie wholly inside `⋃_{v < n} S'_v` (which has size `≤ i * n < t < j`).
    let allS : Finset ℕ := (Finset.range n ×ˢ Finset.range i).image fun vs => tdVid 0 vs.1 vs.2
    have hallS_card : allS.card ≤ i * n := by
      have h1 : allS.card ≤ (Finset.range n ×ˢ Finset.range i).card := Finset.card_image_le
      rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_comm] at h1
      exact h1
    have hex_T : ∃ y ∈ B, ∃ v < n, ∃ ℓ < t, y = tdVid 1 v ℓ := by
      by_contra hno
      push Not at hno
      have hBsub : B ⊆ allS := by
        intro y hy
        rcases mem_bddToBFVDGraph_vertices.mp (hB y hy).1 with
          ⟨v, hv, s, hs, rfl⟩ | ⟨v, hv, ℓ, hℓ, rfl⟩
        · exact Finset.mem_image.mpr
            ⟨(v, s), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv, Finset.mem_range.mpr hs⟩, rfl⟩
        · exact (hno _ hy v hv ℓ hℓ rfl).elim
      have := Finset.card_le_card hBsub
      dsimp only [t, n, V] at hallS_card ⊢
      omega
    obtain ⟨y₀, hy₀B, v₀, hv₀, ℓ₀, hℓ₀, hy₀_eq⟩ := hex_T
    -- Step 2: Every `a ∈ A` is adjacent to `y₀ = tdVid 1 v₀ ℓ₀`, so `A ⊆ S'_{v₀}`.
    let Sv₀ : Finset ℕ := (Finset.range i).image fun s => tdVid 0 v₀ s
    have hA_sub : A ⊆ Sv₀ := by
      intro a ha
      have h := bddToBFVDGraph_adj_iff.mp (hadj a ha y₀ hy₀B)
      rw [hy₀_eq] at h
      rcases h with ⟨v, _, s, hs, _, _, ⟨rfl, h1⟩ | ⟨h1, _⟩⟩ |
          ⟨_, _, _, _, _, _, _, ⟨_, h1⟩ | ⟨h1, _⟩⟩
      · rw [tdVid_eq_iff (by omega) (by omega)] at h1
        rw [← h1.2.1]; exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩
      · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
      · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
      · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
    have hSv₀_card : Sv₀.card = i := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro s₁ s₂ h; rw [tdVid_eq_iff (by omega) (by omega)] at h; exact h.2.2
    have hA_eq : A = Sv₀ := Finset.eq_of_subset_of_card_le hA_sub (by omega)
    -- Hence `tdVid 0 v₀ 0 ∈ A`, so `V.getD v₀ 0 ∉ S`.
    have hv₀0_A : tdVid 0 v₀ 0 ∈ A := by
      rw [hA_eq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hv₀_notS : V.getD v₀ 0 ∉ S := by
      intro hmem
      have : tdVid 0 v₀ 0 ∈ D := Finset.mem_image.mpr
        ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv₀, hmem⟩, rfl⟩
      exact (hA _ hv₀0_A).2 this
    -- Step 3: Every `b ∈ B` is either in `T_{v₀}` or is `tdVid 0 u 0` with
    -- `V.getD u 0 ∈ nbrSet x.graph (V.getD v₀ 0) \ S`.
    let Tv₀ : Finset ℕ := (Finset.range t).image fun ℓ => tdVid 1 v₀ ℓ
    let Nv₀ : Finset ℕ := ((Finset.range n).filter fun u =>
      V.getD u 0 ∈ nbrSet x.graph (V.getD v₀ 0) \ S).image (fun u => tdVid 0 u 0)
    have hB_sub : B ⊆ Tv₀ ∪ Nv₀ := by
      intro b hb
      rw [Finset.mem_union]
      rcases mem_bddToBFVDGraph_vertices.mp (hB b hb).1 with
        ⟨u, hu, s, hs, rfl⟩ | ⟨v, hv, ℓ, hℓ, rfl⟩
      · right
        have hs0_and_adj : s = 0 ∧ x.graph.toSimpleGraph.Adj (V.getD u 0) (V.getD v₀ 0) := by
          by_cases hi1 : i = 1
          · have hs0 : s = 0 := by omega
            subst hs0
            have h := bddToBFVDGraph_adj_iff.mp (hadj _ hv₀0_A _ hb)
            rcases h with ⟨_, _, _, _, _, _, ⟨_, h1⟩ | ⟨_, h1⟩⟩ |
                ⟨u', _, v', _, _, _, hadj', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
            · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
            · rw [tdVid_eq_iff (by omega) (by omega)] at h1 h2
              rw [h2.2.1, h1.2.1]; exact ⟨rfl, hadj'.symm⟩
            · rw [tdVid_eq_iff (by omega) (by omega)] at h1 h2
              rw [h1.2.1, h2.2.1]; exact ⟨rfl, hadj'⟩
          · have hv₀1_A : tdVid 0 v₀ 1 ∈ A := by
              rw [hA_eq]; exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
            have h := bddToBFVDGraph_adj_iff.mp (hadj _ hv₀1_A _ hb)
            rcases h with ⟨_, _, _, _, _, _, ⟨_, h1⟩ | ⟨_, h1⟩⟩ |
                ⟨u', _, v', _, _, _, hadj', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
            · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
            · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
            · rw [tdVid_eq_iff (by omega) (by omega)] at h1 h2
              rw [h1.2.1, h2.2.1]; exact ⟨h1.2.2, hadj'⟩
        obtain ⟨rfl, hadj_uv⟩ := hs0_and_adj
        have hu_notS : V.getD u 0 ∉ S := fun hmem =>
          (hB _ hb).2 (Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hmem⟩, rfl⟩)
        have hu_V : V.getD u 0 ∈ x.graph.vertices := by
          rw [list_getD_eq_getElem V _ 0 hu]
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hu)
        refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, ?_⟩, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨mem_nbrSet_iff.mpr ⟨hu_V, hadj_uv.symm⟩, hu_notS⟩
      · left
        have h := bddToBFVDGraph_adj_iff.mp (hadj _ hv₀0_A _ hb)
        rcases h with ⟨v', _, _, _, _, _, ⟨h1, h2⟩ | ⟨_, h1⟩⟩ |
            ⟨_, _, _, _, _, _, _, ⟨_, h1⟩ | ⟨h1, _⟩⟩
        · rw [tdVid_eq_iff (by omega) (by omega)] at h1 h2
          rw [h2.2.1, ← h1.2.1]
          exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_range.mpr hℓ, rfl⟩
        · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
        · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
        · rw [tdVid_eq_iff (by omega) (by omega)] at h1; omega
    have hTv₀_card : Tv₀.card ≤ t := Finset.card_image_le.trans (by simp)
    have hNv₀_card : Nv₀.card ≤ x.r := by
      have h1 : Nv₀.card ≤
          ((Finset.range n).filter fun u => V.getD u 0 ∈ nbrSet x.graph (V.getD v₀ 0) \ S).card :=
        Finset.card_image_le
      have hinj : Set.InjOn (fun u => V.getD u 0)
          ((Finset.range n).filter fun u => V.getD u 0 ∈ nbrSet x.graph (V.getD v₀ 0) \ S) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hlt₁ := Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1
        have hlt₂ := Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1
        dsimp only at heq
        rw [list_getD_eq_getElem V _ 0 hlt₁, list_getD_eq_getElem V _ 0 hlt₂] at heq
        exact (List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices x.graph)).mp heq
      have hsub' : ((Finset.range n).filter fun u =>
          V.getD u 0 ∈ nbrSet x.graph (V.getD v₀ 0) \ S).image (fun u => V.getD u 0) ⊆
          nbrSet x.graph (V.getD v₀ 0) \ S := by
        intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hu).2
      have hv₀_V : V.getD v₀ 0 ∈ x.graph.vertices := by
        rw [list_getD_eq_getElem V _ 0 hv₀]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem hv₀)
      have h2 := Finset.card_le_card hsub'
      rw [Finset.card_image_of_injOn hinj] at h2
      have h3 := hSdeg (V.getD v₀ 0) hv₀_V hv₀_notS
      omega
    have hB_le : B.card ≤ t + x.r :=
      (Finset.card_le_card hB_sub).trans ((Finset.card_union_le Tv₀ Nv₀).trans (by omega))
    dsimp only [t, n, V] at hB_le
    omega
  · -- Backward direction: BFVD solution `D` projects to `S = {V[v] | ∃ u ∈ D, block(u) = v}`.
    rintro ⟨_, _, D, hDcard, hDsub, hDfree⟩
    let S : Finset ℕ := D.image fun u => V.getD (Nat.unpair (u / 10)).1 0
    have hD_idx : ∀ u ∈ D, (Nat.unpair (u / 10)).1 < n := by
      intro u hu
      rcases mem_bddToBFVDGraph_vertices.mp (hDsub u hu) with
        ⟨v, hv, _, _, rfl⟩ | ⟨v, hv, _, _, rfl⟩
      · rw [tdVid_div_ten (by omega), Nat.unpair_pair]; exact hv
      · rw [tdVid_div_ten (by omega), Nat.unpair_pair]; exact hv
    have hS_sub : ∀ w ∈ S, w ∈ x.graph.vertices := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hlt := hD_idx u hu
      rw [list_getD_eq_getElem V _ 0 hlt]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hlt)
    refine ⟨S, isBDDSolNat_iff.mpr
      ⟨Finset.card_image_le.trans hDcard, hS_sub, fun v_val hvV hvS => ?_⟩⟩
    by_contra hgt
    push Not at hgt
    have hv_mem : v_val ∈ V := Graph.mem_distinctVertices.mpr hvV
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := List.mem_iff_getElem.mp hv_mem
    have hv₀_get : V.getD v₀ 0 = v_val := by rw [list_getD_eq_getElem V _ 0 hv₀, hv₀_eq]
    -- No vertex of `S'_{v₀} ∪ T_{v₀}` is in `D` (otherwise `v_val ∈ S`).
    have hS_notD : ∀ s < i, tdVid 0 v₀ s ∉ D := fun s _ hmem => by
      have : V.getD (Nat.unpair (tdVid 0 v₀ s / 10)).1 0 ∈ S :=
        Finset.mem_image.mpr ⟨tdVid 0 v₀ s, hmem, rfl⟩
      rw [tdVid_div_ten (by omega), Nat.unpair_pair, hv₀_get] at this
      exact hvS this
    have hT_notD : ∀ ℓ < t, tdVid 1 v₀ ℓ ∉ D := fun ℓ _ hmem => by
      have : V.getD (Nat.unpair (tdVid 1 v₀ ℓ / 10)).1 0 ∈ S :=
        Finset.mem_image.mpr ⟨tdVid 1 v₀ ℓ, hmem, rfl⟩
      rw [tdVid_div_ten (by omega), Nat.unpair_pair, hv₀_get] at this
      exact hvS this
    let A : Finset ℕ := (Finset.range i).image fun s => tdVid 0 v₀ s
    let Tv₀ : Finset ℕ := (Finset.range t).image fun ℓ => tdVid 1 v₀ ℓ
    let Nv₀ : Finset ℕ := (nbrSet x.graph v_val \ S).image fun u_val => tdVid 0 (V.idxOf u_val) 0
    have hA_card : A.card = i := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro s₁ s₂ h; rw [tdVid_eq_iff (by omega) (by omega)] at h; exact h.2.2
    have hTv₀_card : Tv₀.card = t := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro ℓ₁ ℓ₂ h; rw [tdVid_eq_iff (by omega) (by omega)] at h; exact h.2.2
    have hNv₀_card : Nv₀.card = (nbrSet x.graph v_val \ S).card := by
      refine Finset.card_image_of_injOn ?_
      intro u₁ hu₁ u₂ hu₂ heq
      have h1V : u₁ ∈ V := Graph.mem_distinctVertices.mpr
        (mem_nbrSet_iff.mp (Finset.mem_sdiff.mp hu₁).1).1
      have h2V : u₂ ∈ V := Graph.mem_distinctVertices.mpr
        (mem_nbrSet_iff.mp (Finset.mem_sdiff.mp hu₂).1).1
      rw [tdVid_eq_iff (by omega) (by omega)] at heq
      have hidx : V.idxOf u₁ = V.idxOf u₂ := heq.2.1
      have hlt₁ := List.idxOf_lt_length_of_mem h1V
      have hlt₂ := List.idxOf_lt_length_of_mem h2V
      calc u₁ = V[V.idxOf u₁]'hlt₁ := (List.getElem_idxOf hlt₁).symm
        _ = V[V.idxOf u₂]'hlt₂ := by simp only [hidx]
        _ = u₂ := List.getElem_idxOf hlt₂
    have hdisjTN : Disjoint Tv₀ Nv₀ := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hw2
      rw [tdVid_eq_iff (by omega) (by omega)] at h; omega
    have hB_ge : j ≤ (Tv₀ ∪ Nv₀).card := by
      rw [Finset.card_union_of_disjoint hdisjTN, hTv₀_card, hNv₀_card]; omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hB_ge
    refine hDfree A B ?_ ?_ ?_ hA_card hBcard ?_
    · intro a ha
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
      have hs' := Finset.mem_range.mp hs
      exact ⟨mem_bddToBFVDGraph_vertices.mpr (Or.inl ⟨v₀, hv₀, s, hs', rfl⟩), hS_notD s hs'⟩
    · intro b hb
      rcases Finset.mem_union.mp (hBsub hb) with hT | hN
      · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hT
        have hℓ' := Finset.mem_range.mp hℓ
        exact ⟨mem_bddToBFVDGraph_vertices.mpr (Or.inr ⟨v₀, hv₀, ℓ, hℓ', rfl⟩), hT_notD ℓ hℓ'⟩
      · obtain ⟨u_val, hu, rfl⟩ := Finset.mem_image.mp hN
        have hu_mem : u_val ∈ V := Graph.mem_distinctVertices.mpr
          (mem_nbrSet_iff.mp (Finset.mem_sdiff.mp hu).1).1
        have hlt := List.idxOf_lt_length_of_mem hu_mem
        refine ⟨mem_bddToBFVDGraph_vertices.mpr (Or.inl ⟨V.idxOf u_val, hlt, 0, by omega, rfl⟩),
          fun hmem => ?_⟩
        have : V.getD (Nat.unpair (tdVid 0 (V.idxOf u_val) 0 / 10)).1 0 ∈ S :=
          Finset.mem_image.mpr ⟨tdVid 0 (V.idxOf u_val) 0, hmem, rfl⟩
        rw [tdVid_div_ten (by omega), Nat.unpair_pair, list_getD_eq_getElem V _ 0 hlt,
          List.getElem_idxOf hlt] at this
        exact (Finset.mem_sdiff.mp hu).2 this
    · rw [Finset.disjoint_left]
      intro w hwA hwB
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hwA
      rcases Finset.mem_union.mp (hBsub hwB) with hT | hN
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hT
        rw [tdVid_eq_iff (by omega) (by omega)] at h; omega
      · obtain ⟨u_val, hu, h⟩ := Finset.mem_image.mp hN
        rw [tdVid_eq_iff (by omega) (by omega)] at h
        have hu_mem : u_val ∈ V := Graph.mem_distinctVertices.mpr
          (mem_nbrSet_iff.mp (Finset.mem_sdiff.mp hu).1).1
        have hlt := List.idxOf_lt_length_of_mem hu_mem
        have hueq : u_val = v_val := by
          calc u_val = V[V.idxOf u_val]'hlt := (List.getElem_idxOf hlt).symm
            _ = V[v₀]'hv₀ := by simp only [h.2.1]
            _ = v_val := hv₀_eq
        exact (mem_nbrSet_iff.mp (Finset.mem_sdiff.mp hu).1).2.ne hueq.symm
    · intro a ha b hb
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
      have hs' := Finset.mem_range.mp hs
      rcases Finset.mem_union.mp (hBsub hb) with hT | hN
      · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hT
        exact bddToBFVDGraph_adj_iff.mpr
          (Or.inl ⟨v₀, hv₀, s, hs', ℓ, Finset.mem_range.mp hℓ, Or.inl ⟨rfl, rfl⟩⟩)
      · obtain ⟨u_val, hu, rfl⟩ := Finset.mem_image.mp hN
        have hu_mem : u_val ∈ V := Graph.mem_distinctVertices.mpr
          (mem_nbrSet_iff.mp (Finset.mem_sdiff.mp hu).1).1
        have hlt := List.idxOf_lt_length_of_mem hu_mem
        have hadj_uv : x.graph.toSimpleGraph.Adj (V.getD (V.idxOf u_val) 0) (V.getD v₀ 0) := by
          rw [list_getD_eq_getElem V _ 0 hlt, List.getElem_idxOf hlt, hv₀_get]
          exact (mem_nbrSet_iff.mp (Finset.mem_sdiff.mp hu).1).2.symm
        exact bddToBFVDGraph_adj_iff.mpr
          (Or.inr ⟨V.idxOf u_val, hlt, v₀, hv₀, s, hs', hadj_uv, Or.inr ⟨rfl, rfl⟩⟩)

/-! ### Treedepth upper bound: `graphTD (bddToBFVD i x).graph ≤ i * graphTD x.graph + 1` -/

/-- Every finite graph `G.induced` has a trivial chain treedepth decomposition of depth
`G.distinctVertices.length`. -/
private lemma hasTreedepthLe_induced_length (G : Graph) :
    HasTreedepthLe G.induced G.distinctVertices.length := by
  let V := G.distinctVertices
  have hmem : ∀ u : { w // w ∈ G.vertices }, u.1 ∈ V := fun u =>
    Graph.mem_distinctVertices.mpr u.2
  let parent : { w // w ∈ G.vertices } → Option { w // w ∈ G.vertices } := fun u =>
    let k := V.idxOf u.1
    if h : 0 < k ∧ k < V.length then
      some ⟨V[k - 1]'(Nat.lt_trans (Nat.sub_lt h.1 Nat.zero_lt_one) h.2),
        Graph.mem_distinctVertices.mp
          (List.getElem_mem (Nat.lt_trans (Nat.sub_lt h.1 Nat.zero_lt_one) h.2))⟩
    else none
  have hreach : ∀ k (u : { w // w ∈ G.vertices }), V.idxOf u.1 ≤ k →
      ReachesRootIn parent (k + 1) u := by
    intro k
    induction k with
    | zero =>
      intro u hu
      rw [reachesRootIn_succ_iff]; left
      simp [parent, Nat.le_zero.mp hu]
    | succ k ih =>
      intro u hu
      by_cases h0 : V.idxOf u.1 = 0
      · rw [reachesRootIn_succ_iff]; left; simp [parent, h0]
      · have hlt : V.idxOf u.1 < V.length := List.idxOf_lt_length_of_mem (hmem u)
        have hlt1 : V.idxOf u.1 - 1 < V.length := by omega
        let p : { w // w ∈ G.vertices } :=
          ⟨V[V.idxOf u.1 - 1]'hlt1, Graph.mem_distinctVertices.mp (List.getElem_mem hlt1)⟩
        have hp_eq : parent u = some p := by simp [parent, p, hlt, show 0 < V.idxOf u.1 by omega]
        have hp_idx : V.idxOf p.1 = V.idxOf u.1 - 1 :=
          List.Nodup.idxOf_getElem (Graph.nodup_distinctVertices G) (V.idxOf u.1 - 1) hlt1
        rw [reachesRootIn_succ_iff]; right
        exact ⟨p, hp_eq, ih p (by omega)⟩
  have hanc : ∀ d (u v : { w // w ∈ G.vertices }), V.idxOf v.1 = V.idxOf u.1 + d →
      IsForestAncestor parent u v := by
    intro d
    induction d with
    | zero =>
      intro u v heq
      have h1 := List.idxOf_lt_length_of_mem (hmem u)
      have h2 := List.idxOf_lt_length_of_mem (hmem v)
      have huv : u = v := Subtype.ext (by
        calc u.1 = V[V.idxOf u.1]'h1 := (List.getElem_idxOf h1).symm
          _ = V[V.idxOf v.1]'h2 := by simp only [heq, add_zero]
          _ = v.1 := List.getElem_idxOf h2)
      subst huv
      exact isForestAncestor_iff.mpr Relation.ReflTransGen.refl
    | succ d ih =>
      intro u v heq
      have hlt : V.idxOf v.1 < V.length := List.idxOf_lt_length_of_mem (hmem v)
      have hlt1 : V.idxOf v.1 - 1 < V.length := by omega
      let p : { w // w ∈ G.vertices } :=
        ⟨V[V.idxOf v.1 - 1]'hlt1, Graph.mem_distinctVertices.mp (List.getElem_mem hlt1)⟩
      have hp_eq : parent v = some p := by simp [parent, p, hlt, show 0 < V.idxOf v.1 by omega]
      have hp_idx : V.idxOf p.1 = V.idxOf v.1 - 1 :=
        List.Nodup.idxOf_getElem (Graph.nodup_distinctVertices G) (V.idxOf v.1 - 1) hlt1
      exact isForestAncestor_trans (ih u p (by omega)) (isForestAncestor_of_parent hp_eq)
  rw [hasTreedepthLe_iff]
  refine ⟨parent, fun u => ?_, fun u v _ => ?_⟩
  · have hlt := List.idxOf_lt_length_of_mem (hmem u)
    exact reachesRootIn_mono (hreach (V.idxOf u.1) u le_rfl) (by dsimp only [V] at hlt ⊢; omega)
  · by_cases h : V.idxOf u.1 ≤ V.idxOf v.1
    · left; exact hanc (V.idxOf v.1 - V.idxOf u.1) u v (by omega)
    · right; exact hanc (V.idxOf u.1 - V.idxOf v.1) v u (by omega)

/-- Parameter bound for `bddToBFVD`: `graphTD (bddToBFVD i x).graph ≤ i * graphTD x.graph + 1`
(Section 5, lines 691–694). -/
theorem bddToBFVD_treedepth_le {i : ℕ} (hi : 1 ≤ i) (x : BDDInstance) :
    graphTD (bddToBFVD i x).graph ≤ i * graphTD x.graph + 1 := by
  let V := x.graph.distinctVertices
  let n := V.length
  let t := i * n + i + 1
  let G' := bddToBFVDGraph i x.graph
  let d := graphTD x.graph
  have htd : HasTreedepthLe x.graph.induced d := by
    rw [show d = graphTD x.graph from rfl, graphTD_eq, treedepth_eq]
    have hne : ({ k : ℕ | HasTreedepthLe x.graph.induced k }).Nonempty :=
      ⟨n, hasTreedepthLe_induced_length x.graph⟩
    exact Nat.sInf_mem hne
  obtain ⟨parent, hreach, hadj_anc⟩ := hasTreedepthLe_iff.mp htd
  have hS_mem : ∀ v (hv : v < n) s (hs : s < i), tdVid 0 v s ∈ G'.vertices := fun v hv s hs =>
    mem_bddToBFVDGraph_vertices.mpr (Or.inl ⟨v, hv, s, hs, rfl⟩)
  let mkS : ∀ v, v < n → ∀ s, s < i → { u // u ∈ G'.vertices } := fun v hv s hs =>
    ⟨tdVid 0 v s, hS_mem v hv s hs⟩
  let mkV : ∀ v, v < n → { w // w ∈ x.graph.vertices } := fun v hv =>
    ⟨V[v]'hv, Graph.mem_distinctVertices.mp (List.getElem_mem hv)⟩
  -- Build `parent'` on `G'.vertices` by replacing each `v` with the chain `S'_v` of length `i`
  -- and attaching all `T_v` as leaves under `mkS v (i - 1)`.
  let parent' : { u // u ∈ G'.vertices } → Option { u // u ∈ G'.vertices } := fun u =>
    let tag := u.1 % 10
    let ab := Nat.unpair (u.1 / 10)
    let v := ab.1
    let s := ab.2
    if hv : v < n then
      if tag = 0 then
        if hs0 : s = 0 then
          match parent (mkV v hv) with
          | none => none
          | some p =>
            have hp : V.idxOf p.1 < n :=
              List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr p.2)
            some (mkS (V.idxOf p.1) hp (i - 1) (by omega))
        else if hs : s < i then
          some (mkS v hv (s - 1) (by omega))
        else none
      else
        some (mkS v hv (i - 1) (by omega))
    else none
  -- Explicit equations for `parent'` on `S'_v` and `T_v`.
  have hp'_S0 : ∀ v (hv : v < n),
      parent' (mkS v hv 0 (by omega)) =
        match parent (mkV v hv) with
        | none => none
        | some p =>
          some (mkS (V.idxOf p.1)
            (List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr p.2))
            (i - 1) (by omega)) := by
    intro v hv
    have hm : tdVid 0 v 0 % 10 = 0 := tdVid_mod_ten (by omega)
    have hd : tdVid 0 v 0 / 10 = Nat.pair v 0 := tdVid_div_ten (by omega)
    simp only [parent', mkS, hm, hd, Nat.unpair_pair, hv, ↓reduceDIte, ↓reduceIte]
  have hp'_Ssucc : ∀ v (hv : v < n) s (hs : s + 1 < i),
      parent' (mkS v hv (s + 1) hs) = some (mkS v hv s (by omega)) := by
    intro v hv s hs
    have hm : tdVid 0 v (s + 1) % 10 = 0 := tdVid_mod_ten (by omega)
    have hd : tdVid 0 v (s + 1) / 10 = Nat.pair v (s + 1) := tdVid_div_ten (by omega)
    simp only [parent', mkS, hm, hd, Nat.unpair_pair, hv, hs, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel, ↓reduceDIte, ↓reduceIte]
  have hp'_T : ∀ v (hv : v < n) ℓ (hℓ : ℓ < t) (hmem : tdVid 1 v ℓ ∈ G'.vertices),
      parent' ⟨tdVid 1 v ℓ, hmem⟩ = some (mkS v hv (i - 1) (by omega)) := by
    intro v hv ℓ _ hmem
    have hm : tdVid 1 v ℓ % 10 = 1 := tdVid_mod_ten (by omega)
    have hd : tdVid 1 v ℓ / 10 = Nat.pair v ℓ := tdVid_div_ten (by omega)
    simp only [parent', hm, hd, Nat.unpair_pair, hv, one_ne_zero, ↓reduceDIte, ↓reduceIte]
  -- Chain ancestry inside `S'_v`: `s₁ ≤ s₂ < i → IsForestAncestor parent' (mkS v s₁) (mkS v s₂)`.
  have hchain_anc : ∀ v (hv : v < n) s₁ s₂ (hs₁ : s₁ < i) (hs₂ : s₂ < i), s₁ ≤ s₂ →
      IsForestAncestor parent' (mkS v hv s₁ hs₁) (mkS v hv s₂ hs₂) := by
    intro v hv s₁ s₂ hs₁ hs₂ hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction k with
    | zero => exact isForestAncestor_iff.mpr Relation.ReflTransGen.refl
    | succ k ih =>
      exact isForestAncestor_trans (ih (by omega) (by omega))
        (isForestAncestor_of_parent (hp'_Ssucc v hv (s₁ + k) hs₂))
  -- Depth inside `S'_v`: if `ReachesRootIn parent' m (mkS v 0)`, then
  -- `ReachesRootIn parent' (m + s) (mkS v s)`.
  have hchain_reach : ∀ v (hv : v < n) m s (hs : s < i),
      ReachesRootIn parent' m (mkS v hv 0 (by omega)) →
      ReachesRootIn parent' (m + s) (mkS v hv s hs) := by
    intro v hv m s
    induction s with
    | zero => intro _ h; simpa using h
    | succ s ih =>
      intro hs h0
      rw [show m + (s + 1) = (m + s) + 1 by omega, reachesRootIn_succ_iff]
      right
      exact ⟨mkS v hv s (by omega), hp'_Ssucc v hv s hs, ih (by omega) h0⟩
  -- Lifting `ReachesRootIn parent k (mkV v)` to `ReachesRootIn parent' (i * k) (mkS v s)`.
  have hreach_S : ∀ k v (hv : v < n) s (hs : s < i),
      ReachesRootIn parent k (mkV v hv) → ReachesRootIn parent' (i * k) (mkS v hv s hs) := by
    intro k
    induction k with
    | zero => intro v hv _ _ h; exact (reachesRootIn_zero_iff.mp h).elim
    | succ k ih =>
      intro v hv s hs hrk
      rw [reachesRootIn_succ_iff] at hrk
      have h0 : ReachesRootIn parent' (i * k + 1) (mkS v hv 0 (by omega)) := by
        rw [reachesRootIn_succ_iff]
        rcases hrk with hnone | ⟨p, hp, hrec⟩
        · left; rw [hp'_S0 v hv, hnone]
        · right
          have hplt : V.idxOf p.1 < n :=
            List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr p.2)
          refine ⟨mkS (V.idxOf p.1) hplt (i - 1) (by omega), ?_, ?_⟩
          · rw [hp'_S0 v hv, hp]
          · have hpeq : mkV (V.idxOf p.1) hplt = p := Subtype.ext (List.getElem_idxOf hplt)
            exact ih (V.idxOf p.1) hplt (i - 1) (by omega) (hpeq.symm ▸ hrec)
      have hms := hchain_reach v hv (i * k + 1) s hs h0
      have hle : i * k + 1 + s ≤ i * (k + 1) := by
        rw [Nat.mul_succ]; omega
      exact reachesRootIn_mono hms hle
  -- Lifting `IsForestAncestor parent (mkV u) (mkV v)` to
  -- `IsForestAncestor parent' (mkS u (i - 1)) (mkS v 0)` when `u ≠ v`.
  have hanc_lift : ∀ {p q : { w // w ∈ x.graph.vertices }},
      IsForestAncestor parent p q → p ≠ q →
      ∀ (hu : V.idxOf p.1 < n) (hv : V.idxOf q.1 < n),
        IsForestAncestor parent' (mkS (V.idxOf p.1) hu (i - 1) (by omega))
          (mkS (V.idxOf q.1) hv 0 (by omega)) := by
    intro p q hanc hne
    have hrtg := isForestAncestor_iff.mp hanc
    induction hrtg with
    | refl => exact (hne rfl).elim
    | @tail b c hpb hbc ih =>
      intro hu hc
      have hb_lt : V.idxOf b.1 < n :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr b.2)
      have hc_eq : mkV (V.idxOf c.1) hc = c := Subtype.ext (List.getElem_idxOf hc)
      have hstep : IsForestAncestor parent' (mkS (V.idxOf b.1) hb_lt (i - 1) (by omega))
          (mkS (V.idxOf c.1) hc 0 (by omega)) := by
        refine isForestAncestor_of_parent ?_
        rw [hp'_S0 (V.idxOf c.1) hc, hc_eq, hbc]
      by_cases hpb_eq : p = b
      · subst hpb_eq; exact hstep
      · have h1 := ih (isForestAncestor_iff.mpr hpb) hpb_eq hu hb_lt
        have h2 := hchain_anc (V.idxOf b.1) hb_lt 0 (i - 1) (by omega) (by omega) (by omega)
        exact isForestAncestor_trans (isForestAncestor_trans h1 h2) hstep
  -- Assemble `HasTreedepthLe G'.induced (i * d + 1)`.
  rw [bddToBFVD_eq, graphTD_eq]
  dsimp only
  refine treedepth_le_of_hasTreedepthLe
    (hasTreedepthLe_iff.mpr ⟨parent', fun u => ?_, fun a b hadj => ?_⟩)
  · rcases mem_bddToBFVDGraph_vertices.mp u.2 with ⟨v, hv, s, hs, hu⟩ | ⟨v, hv, ℓ, hℓ, hu⟩
    · have hueq : u = mkS v hv s hs := Subtype.ext hu
      rw [hueq]
      exact reachesRootIn_mono (hreach_S d v hv s hs (hreach (mkV v hv)))
        (by dsimp only [d]; omega)
    · have hueq : u = ⟨tdVid 1 v ℓ, hu ▸ u.2⟩ := Subtype.ext hu
      rw [hueq, reachesRootIn_succ_iff]
      right
      exact ⟨mkS v hv (i - 1) (by omega), hp'_T v hv ℓ hℓ (hu ▸ u.2),
        hreach_S d v hv (i - 1) (by omega) (hreach (mkV v hv))⟩
  · rw [Graph.induced_adj] at hadj
    rcases bddToBFVDGraph_adj_iff.mp hadj with
      ⟨v, hv, s, hs, ℓ, hℓ, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ |
      ⟨u, hu, v, hv, s, hs, hadj_uv, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · left
      have haeq : a = mkS v hv s hs := Subtype.ext ha
      have hbeq : b = ⟨tdVid 1 v ℓ, hb ▸ b.2⟩ := Subtype.ext hb
      rw [haeq, hbeq]
      exact isForestAncestor_trans (hchain_anc v hv s (i - 1) hs (by omega) (by omega))
        (isForestAncestor_of_parent (hp'_T v hv ℓ hℓ (hb ▸ b.2)))
    · right
      have haeq : a = ⟨tdVid 1 v ℓ, ha ▸ a.2⟩ := Subtype.ext ha
      have hbeq : b = mkS v hv s hs := Subtype.ext hb
      rw [haeq, hbeq]
      exact isForestAncestor_trans (hchain_anc v hv s (i - 1) hs (by omega) (by omega))
        (isForestAncestor_of_parent (hp'_T v hv ℓ hℓ (ha ▸ a.2)))
    · have haeq : a = mkS u hu 0 (by omega) := Subtype.ext ha
      have hbeq : b = mkS v hv s hs := Subtype.ext hb
      rw [list_getD_eq_getElem V _ 0 hu, list_getD_eq_getElem V _ 0 hv] at hadj_uv
      have hadj_ind : x.graph.induced.Adj (mkV u hu) (mkV v hv) := hadj_uv
      have hne_uv : mkV u hu ≠ mkV v hv := hadj_ind.ne
      have hu_idx : V.idxOf (mkV u hu).1 = u :=
        List.Nodup.idxOf_getElem (Graph.nodup_distinctVertices x.graph) u hu
      have hv_idx : V.idxOf (mkV v hv).1 = v :=
        List.Nodup.idxOf_getElem (Graph.nodup_distinctVertices x.graph) v hv
      rw [haeq, hbeq]
      rcases hadj_anc (mkV u hu) (mkV v hv) hadj_ind with hanc | hanc
      · left
        have hlift := hanc_lift hanc hne_uv (hu_idx.symm ▸ hu) (hv_idx.symm ▸ hv)
        simp only [hu_idx, hv_idx] at hlift
        exact isForestAncestor_trans
          (isForestAncestor_trans (hchain_anc u hu 0 (i - 1) (by omega) (by omega) (by omega))
            hlift)
          (hchain_anc v hv 0 s (by omega) hs (by omega))
      · right
        have hlift := hanc_lift hanc hne_uv.symm (hv_idx.symm ▸ hv) (hu_idx.symm ▸ hu)
        simp only [hu_idx, hv_idx] at hlift
        exact isForestAncestor_trans (hchain_anc v hv s (i - 1) hs (by omega) (by omega)) hlift
    · have haeq : a = mkS v hv s hs := Subtype.ext ha
      have hbeq : b = mkS u hu 0 (by omega) := Subtype.ext hb
      rw [list_getD_eq_getElem V _ 0 hu, list_getD_eq_getElem V _ 0 hv] at hadj_uv
      have hadj_ind : x.graph.induced.Adj (mkV u hu) (mkV v hv) := hadj_uv
      have hne_uv : mkV u hu ≠ mkV v hv := hadj_ind.ne
      have hu_idx : V.idxOf (mkV u hu).1 = u :=
        List.Nodup.idxOf_getElem (Graph.nodup_distinctVertices x.graph) u hu
      have hv_idx : V.idxOf (mkV v hv).1 = v :=
        List.Nodup.idxOf_getElem (Graph.nodup_distinctVertices x.graph) v hv
      rw [haeq, hbeq]
      rcases hadj_anc (mkV u hu) (mkV v hv) hadj_ind with hanc | hanc
      · right
        have hlift := hanc_lift hanc hne_uv (hu_idx.symm ▸ hu) (hv_idx.symm ▸ hv)
        simp only [hu_idx, hv_idx] at hlift
        exact isForestAncestor_trans
          (isForestAncestor_trans (hchain_anc u hu 0 (i - 1) (by omega) (by omega) (by omega))
            hlift)
          (hchain_anc v hv 0 s (by omega) hs (by omega))
      · left
        have hlift := hanc_lift hanc hne_uv.symm (hv_idx.symm ▸ hv) (hu_idx.symm ▸ hu)
        simp only [hu_idx, hv_idx] at hlift
        exact isForestAncestor_trans (hchain_anc v hv s (i - 1) hs (by omega) (by omega)) hlift

/-! ### Section 5 Theorem: W[1]-hardness of `BFVDFixed i` by treedepth -/

/-- **Section 5 Theorem** (Goldmann, Kellerhals, Koana, arXiv:2308.00501, Section 5):
For every fixed `i ≥ 1`, \textsc{Biclique-Free Vertex Deletion} (\textsc{BFVD}) is
$\mathrm{W}[1]$-hard when parameterized by the treedepth of the input graph. -/
theorem bfvd_wHard_treedepth (i : ℕ) (hi : 1 ≤ i) :
    WHard 1 encBFVD (fun x => graphTD x.graph) (BFVDFixed i) := by
  have hred : FPTReducible encBDD encBFVD (fun x => graphTD x.graph) (fun x => graphTD x.graph)
      BDD (BFVDFixed i) :=
    FPTReducible.of_computableInPolyTime (computableInPolyTime_bddToBFVD i)
      (h := fun d => i * d + 1) (bddToBFVD_treedepth_le hi) (bddToBFVD_mem_iff hi)
  exact bdd_wHard_treedepth.trans hred

end Papers.arxiv_2308_00501
