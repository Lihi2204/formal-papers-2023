module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Adrian Dumitrescu, Andrzej Lingas,
   "Finding Small Complete Subgraphs Efficiently", arXiv:2308.11146,
   https://arxiv.org/abs/2308.11146. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2308_11146.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_11146.HybridTriangles

/-!
# Extremal Constructions for Triangles and `K_ℓ` Copies

This module formalizes Section 3 (`\section{Constructions}`, `main.tex:514–567`) of Chen,
Dumitrescu, and Lingas, *"Finding Small Complete Subgraphs Efficiently"* (`arXiv:2308.11146`).

## Main definitions

* `Papers.arxiv_2308_11146.triangleExtremalGraph`: the graph on `Fin n` consisting of a clique
  `K_x` plus `r = m - x.choose 2` edges from vertex `x` to `{0, ..., r - 1}`, attaining `m` edges
  and `Θ(m^{3/2})` triangles.
* `Papers.arxiv_2308_11146.arboricityCliqueGraph`: the graph on `Fin (k * b + b / 2)` consisting
  of `k` disjoint `K_b` cliques fully joined to an independent set of size `b / 2` (Fig. 1 of
  `main.tex:548–553`).
* `Papers.arxiv_2308_11146.embedWithIsolated`: embeds a graph on `Fin a` into `Fin n` (`a ≤ n`)
  by adding `n - a` isolated vertices.

## Main results

* `Papers.arxiv_2308_11146.lemma_2_theta_triangles`: **Lemma 2 (`lem:m`)** — for every `n ≥ 3`
  and `3 ≤ m ≤ n.choose 2`, there exists `G : SimpleGraph (Fin n)` with `m` edges and
  `(1 / 27) * m^{3/2} ≤ #(G.cliqueFinset 3) ≤ 4 * m^{3/2}`.
* `Papers.arxiv_2308_11146.card_edgeFinset_arboricityCliqueGraph`: exact edge count
  `k * b.choose 2 + k * b * (b / 2)` (`main.tex:559`).
* `Papers.arxiv_2308_11146.card_cliqueFinset_arboricityCliqueGraph`: exact `K_ℓ` count
  `k * b.choose ℓ + k * b.choose (ℓ - 1) * (b / 2)` for `ℓ ≥ 2` (`main.tex:560`).
* `Papers.arxiv_2308_11146.arboricity_arboricityCliqueGraph_le`: exact upper bound `α(G) ≤ b`
  (`main.tex:563–566`).
* `Papers.arxiv_2308_11146.lemma_3_tight_clique_count`: **Lemma 3 (`lem:ell`)** — for every fixed
  `ℓ ≥ 3`, every `n`, and every `⌈ℓ / 2⌉ ≤ b ≤ n / 2`, there exists a non-degenerate graph
  `G : SimpleGraph (Fin n)` with `(b + 1) / 2 ≤ α(G) ≤ b`, `1 ≤ #E`, and
  `(1 / ℓ^ℓ) * α(G)^{ℓ - 2} * #E ≤ #(G.cliqueFinset ℓ)`.
* `Papers.arxiv_2308_11146.lemma_3_small_arboricity_obstruction`: sharp obstruction showing that
  when `α(G) < ⌈ℓ / 2⌉`, `G` contains zero copies of `K_ℓ`.
* `Papers.arxiv_2308_11146.lemma_3_all_b`: the literal statement of Lemma 3 over all `b ≤ n / 2`.
-/

namespace Papers.arxiv_2308_11146

open scoped Finset

public section

/-! ### 1. Embedding with Isolated Vertices -/

/-- Embed a graph `G` on `Fin a` into `Fin n` by leaving vertices `≥ a` isolated. -/
def embedWithIsolated {a : ℕ} (n : ℕ) (G : SimpleGraph (Fin a)) : SimpleGraph (Fin n) where
  Adj u v := ∃ (hu : u.1 < a) (hv : v.1 < a), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hu, _, h⟩ ↦ G.loopless.irrefl ⟨_, hu⟩ h⟩

private lemma card_edgeFinset_embedWithIsolated {a n : ℕ} (han : a ≤ n)
    (G : SimpleGraph (Fin a)) [DecidableRel G.Adj]
    [DecidableRel (embedWithIsolated n G).Adj] :
    #(embedWithIsolated n G).edgeFinset = #G.edgeFinset := by
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map (Fin.castLE han) e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact ⟨u.2, v.2, he⟩
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective (Fin.castLE_injective han) h
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      obtain ⟨hu, hv, hadj⟩ := he
      refine ⟨s(⟨u.1, hu⟩, ⟨v.1, hv⟩), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      rfl

private lemma card_cliqueFinset_embedWithIsolated {a n : ℕ} (han : a ≤ n)
    (G : SimpleGraph (Fin a)) [DecidableRel G.Adj]
    [DecidableRel (embedWithIsolated n G).Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    #((embedWithIsolated n G).cliqueFinset ℓ) = #(G.cliqueFinset ℓ) := by
  symm
  refine Finset.card_bij (fun C _ ↦ C.map (Fin.castLEEmb han)) ?_ ?_ ?_
  · intro C hC
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hC ⊢
    refine ⟨?_, by rw [Finset.card_map, hC.2]⟩
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact ⟨u.2, v.2, hC.1 hu hv fun h ↦ hxy (congrArg (Fin.castLE han) h)⟩
  · intro C₁ _ C₂ _ h
    exact Finset.map_injective (Fin.castLEEmb han) h
  · intro C hC
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hC
    have hlt : ∀ x ∈ C, x.1 < a := by
      intro x hx
      have hne : ∃ y ∈ C, y ≠ x := by
        by_contra hall
        push Not at hall
        have hle : C.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
          rw [hall u hu, hall v hv]
        omega
      obtain ⟨y, hy, hyx⟩ := hne
      obtain ⟨hx', _, _⟩ := hC.1 hx hy hyx.symm
      exact hx'
    let D : Finset (Fin a) := C.attach.image fun x ↦ ⟨x.1.1, hlt x.1 x.2⟩
    refine ⟨D, ?_, ?_⟩
    · rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        have hxy : x ≠ y := fun h ↦ huv (Fin.ext (congrArg (fun z : Fin n ↦ z.1) h))
        obtain ⟨_, _, hadj⟩ := hC.1 hx hy hxy
        exact hadj
      · have hinj : Function.Injective (fun x : {x // x ∈ C} ↦ (⟨x.1.1, hlt x.1 x.2⟩ : Fin a)) := by
          intro x y h
          exact Subtype.ext (Fin.ext (congrArg (fun z : Fin a ↦ z.1) h))
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hC.2]
    · ext x
      simp only [D, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
        have hxy : y = x := Fin.ext (congrArg Fin.val h)
        rwa [← hxy]
      · intro hx
        exact ⟨⟨x.1, hlt x hx⟩, ⟨x, hx, rfl⟩, rfl⟩

private lemma arboricity_embedWithIsolated {a n : ℕ} (han : a ≤ n) (G : SimpleGraph (Fin a)) :
    arboricity (embedWithIsolated n G) = arboricity G := by
  classical
  apply le_antisymm
  · rw [arboricity_le_iff_forall_induce]
    intro U hU
    let U' : Finset (Fin a) := Finset.univ.filter fun x ↦ Fin.castLE han x ∈ U
    have hcard_le : U'.card ≤ U.card := by
      calc U'.card = (U'.map (Fin.castLEEmb han)).card := (Finset.card_map _).symm
        _ ≤ U.card := Finset.card_le_card fun y hy ↦ by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
            exact (Finset.mem_filter.mp hx).2
    have hedges_eq : #((embedWithIsolated n G).induce (U : Set (Fin n))).edgeFinset =
        #(G.induce (U' : Set (Fin a))).edgeFinset := by
      symm
      refine Finset.card_bij
        (fun e _ ↦ Sym2.map (fun x : (U' : Set (Fin a)) ↦
          (⟨Fin.castLE han x.1, (Finset.mem_filter.mp x.2).2⟩ : (U : Set (Fin n)))) e) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact ⟨u.1.2, v.1.2, he⟩
      · intro e₁ _ e₂ _ h
        refine Sym2.map.injective (fun x y hxy ↦ ?_) h
        exact Subtype.ext (Fin.castLE_injective han (congrArg Subtype.val hxy))
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he
          obtain ⟨hu, hv, hadj⟩ := he
          have hu' : (⟨u.1.1, hu⟩ : Fin a) ∈ U' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
          have hv' : (⟨v.1.1, hv⟩ : Fin a) ∈ U' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
          refine ⟨s(⟨⟨u.1.1, hu⟩, hu'⟩, ⟨⟨v.1.1, hv⟩, hv'⟩),
            SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
          rfl
    rw [hedges_eq]
    by_cases hU'2 : 2 ≤ U'.card
    · exact (arboricity_le_iff_forall_induce G (arboricity G) |>.mp le_rfl U' hU'2).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hcard_le 1))
    · have h0 : #(G.induce (U' : Set (Fin a))).edgeFinset = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he
          have hne : u.1 ≠ v.1 := fun h ↦ he.ne h
          have h2 : 2 ≤ U'.card := by
            have hpair : ({u.1, v.1} : Finset (Fin a)) ⊆ U' := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> [exact u.2; exact v.2]
            simpa [Finset.card_pair hne] using Finset.card_le_card hpair
          omega
      rw [h0]
      exact Nat.zero_le _
  · rw [arboricity_le_iff_forall_induce]
    intro U hU
    let U' : Finset (Fin n) := U.map (Fin.castLEEmb han)
    have hcard : U'.card = U.card := Finset.card_map _
    have hU' : 2 ≤ U'.card := hcard ▸ hU
    have hedges : #(G.induce (U : Set (Fin a))).edgeFinset ≤
        #((embedWithIsolated n G).induce (U' : Set (Fin n))).edgeFinset := by
      refine Finset.card_le_card_of_injOn
        (Sym2.map fun x : (U : Set (Fin a)) ↦
          (⟨Fin.castLE han x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ : (U' : Set (Fin n)))) ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
          exact ⟨u.1.2, v.1.2, he⟩
      · intro e₁ _ e₂ _ h
        refine Sym2.map.injective (fun x y hxy ↦ ?_) h
        exact Subtype.ext (Fin.castLE_injective han (congrArg Subtype.val hxy))
    calc #(G.induce (U : Set (Fin a))).edgeFinset
        ≤ #((embedWithIsolated n G).induce (U' : Set (Fin n))).edgeFinset := hedges
      _ ≤ arboricity (embedWithIsolated n G) * (U'.card - 1) :=
          (arboricity_le_iff_forall_induce (embedWithIsolated n G) _).mp le_rfl U' hU'
      _ = arboricity (embedWithIsolated n G) * (U.card - 1) := by rw [hcard]

/-! ### 2. Lemma 2 (`lem:m`, `main.tex:517–530`): `Θ(m^{3/2})` Triangles -/

/-- Explicit extremal graph on `Fin n` for Lemma 2 (`lem:m`): a complete graph on `{0, ..., x - 1}`
together with `r` edges connecting vertex `x` to `{0, ..., r - 1}`. -/
def triangleExtremalGraph (n x r : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ ((u.1 < x ∧ v.1 < x) ∨ (u.1 = x ∧ v.1 < r) ∨ (v.1 = x ∧ u.1 < r))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma card_edgeFinset_triangleExtremalGraph {n x r : ℕ} (hx : x ≤ n) (hrx : r ≤ x)
    (hrn : r > 0 → x < n) [DecidableRel (triangleExtremalGraph n x r).Adj] :
    #(triangleExtremalGraph n x r).edgeFinset = x.choose 2 + r := by
  classical
  let G := triangleExtremalGraph n x r
  let V1 : Finset (Fin n) := Finset.univ.filter fun u ↦ u.1 < x
  let E1 : Finset (Sym2 (Fin n)) := G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ u.1 < x ∧ v.1 < x, fun _ _ ↦ propext and_comm⟩ e
  let E2 : Finset (Sym2 (Fin n)) := G.edgeFinset.filter fun e ↦
    ¬ Sym2.lift ⟨fun u v ↦ u.1 < x ∧ v.1 < x, fun _ _ ↦ propext and_comm⟩ e
  have hsplit : #G.edgeFinset = #E1 + #E2 := by
    rw [← Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
      (p := fun e ↦ Sym2.lift ⟨fun u v ↦ u.1 < x ∧ v.1 < x, fun _ _ ↦ propext and_comm⟩ e)]
  have hV1_card : V1.card = x := by
    have hbij : V1.card = Fintype.card (Fin x) := by
      refine Finset.card_bij (fun u hu ↦ ⟨u.1, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _ v _ h; exact Fin.ext (congrArg (fun z : Fin x ↦ z.1) h)
      · intro i _
        exact ⟨⟨i.1, lt_of_lt_of_le i.2 hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
    simpa using hbij
  have hE1 : #E1 = x.choose 2 := by
    rw [← hV1_card, ← Finset.card_powersetCard 2 V1]
    refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨heG, hu, hv⟩ := Finset.mem_filter.mp he
        rw [SimpleGraph.mem_edgeFinset] at heG
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro w hw
          simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        · have hpair : s(u, v).toFinset = {u, v} := by ext w; simp [Sym2.mem_toFinset]
          rw [hpair, Finset.card_pair heG.1]
    · intro e₁ he₁ e₂ he₂ h
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hne₁ : u₁ ≠ v₁ := (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1).1
          have hm : ∀ w, w ∈ ({u₁, v₁} : Finset (Fin n)) ↔ w ∈ ({u₂, v₂} : Finset (Fin n)) :=
            fun w ↦ by simpa [Sym2.mem_toFinset] using Finset.ext_iff.mp h w
          have hu1 := (hm u₁).mp (by simp)
          have hv1 := (hm v₁).mp (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
          rw [Sym2.eq_iff]
          rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
          · exact (hne₁ rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hne₁ rfl).elim
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.2
      have hu : u.1 < x := (Finset.mem_filter.mp (hs.1 (by simp))).2
      have hv : v.1 < x := (Finset.mem_filter.mp (hs.1 (by simp))).2
      refine ⟨s(u, v), Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr ⟨huv, Or.inl ⟨hu, hv⟩⟩, ⟨hu, hv⟩⟩, ?_⟩
      ext w
      simp [Sym2.mem_toFinset]
  have hE2 : #E2 = r := by
    by_cases hr0 : r = 0
    · subst hr0
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨heG, hnot⟩ := Finset.mem_filter.mp he
        rw [SimpleGraph.mem_edgeFinset] at heG
        rcases heG.2 with h | ⟨_, h⟩ | ⟨_, h⟩
        · exact hnot h
        · omega
        · omega
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hxn : x < n := hrn hrpos
      let vx : Fin n := ⟨x, hxn⟩
      have hbij : #E2 = Fintype.card (Fin r) := by
        symm
        refine Finset.card_bij
          (fun i _ ↦ s(vx, ⟨i.1, lt_of_lt_of_le (lt_of_lt_of_le i.2 hrx) hx⟩)) ?_ ?_ ?_
        · intro i _
          have hi_lt : i.1 < x := lt_of_lt_of_le i.2 hrx
          refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
          · refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [vx] at this; omega,
              Or.inr (Or.inl ⟨rfl, i.2⟩)⟩
          · rintro ⟨h1, _⟩
            dsimp [vx] at h1
            omega
        · intro i _ j _ h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Fin.ext (congrArg (fun z : Fin n ↦ z.1) h2)
          · have := congrArg (fun z : Fin n ↦ z.1) h1
            dsimp [vx] at this
            have := lt_of_lt_of_le j.2 hrx
            omega
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            obtain ⟨heG, hnot⟩ := Finset.mem_filter.mp he
            rw [SimpleGraph.mem_edgeFinset] at heG
            rcases heG.2 with h | ⟨hu, hv⟩ | ⟨hv, hu⟩
            · exact (hnot h).elim
            · refine ⟨⟨v.1, hv⟩, Finset.mem_univ _, ?_⟩
              have huvx : u = vx := Fin.ext hu
              rw [huvx]
            · refine ⟨⟨u.1, hu⟩, Finset.mem_univ _, ?_⟩
              have hvvx : v = vx := Fin.ext hv
              rw [hvvx, Sym2.eq_swap]
      simpa using hbij
  rw [hsplit, hE1, hE2]

private lemma card_cliqueFinset_three_triangleExtremalGraph_ge {n x r : ℕ} (hx : x ≤ n)
    [DecidableRel (triangleExtremalGraph n x r).Adj] :
    x.choose 3 ≤ #((triangleExtremalGraph n x r).cliqueFinset 3) := by
  let V1 : Finset (Fin n) := Finset.univ.filter fun u ↦ u.1 < x
  have hV1_card : V1.card = x := by
    have hbij : V1.card = Fintype.card (Fin x) := by
      refine Finset.card_bij (fun u hu ↦ ⟨u.1, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _ v _ h; exact Fin.ext (congrArg (fun z : Fin x ↦ z.1) h)
      · intro i _
        exact ⟨⟨i.1, lt_of_lt_of_le i.2 hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
    simpa using hbij
  calc x.choose 3 = V1.card.choose 3 := by rw [hV1_card]
    _ = (V1.powersetCard 3).card := (Finset.card_powersetCard 3 V1).symm
    _ ≤ #((triangleExtremalGraph n x r).cliqueFinset 3) := by
      refine Finset.card_le_card fun s hs ↦ ?_
      rw [Finset.mem_powersetCard] at hs
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
      refine ⟨fun u hu v hv huv ↦ ⟨huv, Or.inl ⟨(Finset.mem_filter.mp (hs.1 hu)).2,
        (Finset.mem_filter.mp (hs.1 hv)).2⟩⟩, hs.2⟩

/-- **Lemma 2 (`lem:m`, `main.tex:517–530`)**: for every `n ≥ 3` and `3 ≤ m ≤ n.choose 2`, there
exists a simple graph `G` on `Fin n` with exactly `m` edges that contains `Θ(m^{3/2})` triangles,
specifically `(1 / 27) * m^{3/2} ≤ #(G.cliqueFinset 3) ≤ 4 * m^{3/2}`. -/
theorem lemma_2_theta_triangles {n m : ℕ} (hn : 3 ≤ n) (hm3 : 3 ≤ m) (hmn : m ≤ n.choose 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      #G.edgeFinset = m ∧
      (1 / 27 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) ≤ (#(G.cliqueFinset 3) : ℝ) ∧
      (#(G.cliqueFinset 3) : ℝ) ≤ 4 * (m : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  -- Find the maximal `x ∈ [3, n]` with `x.choose 2 ≤ m`.
  let S : Finset ℕ := (Finset.Icc 3 n).filter fun k ↦ k.choose 2 ≤ m
  have h3S : 3 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by simpa using hm3⟩
  let x : ℕ := S.max' ⟨3, h3S⟩
  have hxS : x ∈ S := Finset.max'_mem S ⟨3, h3S⟩
  have hx_ge : 3 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxS).1).1
  have hx_le : x ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxS).1).2
  have hxm : x.choose 2 ≤ m := (Finset.mem_filter.mp hxS).2
  have hm_lt : m < (x + 1).choose 2 := by
    by_cases hxn : x = n
    · have hstep : (x + 1).choose 2 = x.choose 2 + x := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [hxn] at hstep ⊢
      omega
    · have hlt : x < n := lt_of_le_of_ne hx_le hxn
      by_contra hge
      push Not at hge
      have hx1S : x + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
      have hle := Finset.le_max' S (x + 1) hx1S
      omega
  let r : ℕ := m - x.choose 2
  have hrx : r ≤ x := by
    have hstep : (x + 1).choose 2 = x.choose 2 + x := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega
  have hrn : r > 0 → x < n := by
    intro hrpos
    by_contra hge
    have hxn : x = n := by omega
    rw [hxn] at hxm
    have : r = 0 := by dsimp only [r]; rw [hxn]; omega
    omega
  let G := triangleExtremalGraph n x r
  refine ⟨G, inferInstance, ?_, ?_, ?_⟩
  · rw [card_edgeFinset_triangleExtremalGraph hx_le hrx hrn]
    omega
  · have htri_ge : (x.choose 3 : ℝ) ≤ (#(G.cliqueFinset 3) : ℝ) := by
      exact_mod_cast card_cliqueFinset_three_triangleExtremalGraph_ge hx_le
    -- Since `m < (x + 1).choose 2 ≤ x^2`, we have `m^{3/2} ≤ x^3 ≤ 27 * x.choose 3`.
    have hm_le_xsq : (m : ℝ) ≤ (x : ℝ) ^ 2 := by
      have hnat : 2 * m ≤ x * (x + 1) := by
        have hch : 2 * (x + 1).choose 2 = (x + 1) * x := by
          have h2 : (x + 1).choose 2 = (x + 1) * (x + 1 - 1) / 2 := Nat.choose_two_right (x + 1)
          rw [h2, Nat.mul_div_cancel' (Nat.even_mul_pred_self (x + 1)).two_dvd, Nat.add_sub_cancel]
        nlinarith
      have hnat2 : m ≤ x * x := by nlinarith
      have hcast : (m : ℝ) ≤ ((x * x : ℕ) : ℝ) := by exact_mod_cast hnat2
      push_cast at hcast
      nlinarith
    have hm32_le : (m : ℝ) ^ (3 / 2 : ℝ) ≤ (x : ℝ) ^ 3 := by
      calc (m : ℝ) ^ (3 / 2 : ℝ)
          ≤ ((x : ℝ) ^ 2) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_xsq (by norm_num)
        _ = (x : ℝ) ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast (x : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
            norm_num
        _ = (x : ℝ) ^ 3 := by
            norm_num
    have hx3_le : (x : ℝ) ^ 3 ≤ 27 * (x.choose 3 : ℝ) := by
      have hfact : 6 * x.choose 3 = x * (x - 1) * (x - 2) := by
        have h1 : x.descFactorial 3 = Nat.factorial 3 * x.choose 3 :=
          Nat.descFactorial_eq_factorial_mul_choose x 3
        simp only [Nat.factorial, Nat.descFactorial_succ, Nat.descFactorial_zero] at h1
        have h1' : (x - 2) * ((x - 1) * ((x - 0) * 1)) = 6 * x.choose 3 := by simpa using h1
        rw [Nat.sub_zero] at h1'
        nlinarith
      have hnat : x ^ 3 ≤ 27 * x.choose 3 := by
        have hx2 : 2 * x ^ 3 ≤ 9 * (x * (x - 1) * (x - 2)) := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hx_ge
          have h1 : x - 1 = t + 2 := by omega
          have h2 : x - 2 = t + 1 := by omega
          rw [h1, h2, ht]
          have hid : 9 * ((3 + t) * (t + 2) * (t + 1)) =
              2 * (3 + t) ^ 3 + (7 * t ^ 3 + 36 * t ^ 2 + 45 * t) := by ring
          omega
        omega
      exact_mod_cast hnat
    linarith
  · have hm_eq : #G.edgeFinset = m := by
      rw [card_edgeFinset_triangleExtremalGraph hx_le hrx hrn]
      omega
    simpa [hm_eq] using corollary_1_triangle_count_edges G

/-! ### 3. Lemma 3 (`lem:ell`, `main.tex:533–567`): `Ω(α^{ℓ - 2} m)` Copies of `K_ℓ` -/

/-- Explicit extremal graph on `Fin (k * b + b / 2)` for Lemma 3 (`lem:ell`, Fig. 1 of
`main.tex:541–553`): `k` disjoint complete subgraphs `K_b` on `V₁ = {0, ..., k*b - 1}` joined
completely to an independent set `V₂ = {k*b, ..., k*b + b/2 - 1}` of size `b / 2`. -/
def arboricityCliqueGraph (k b : ℕ) : SimpleGraph (Fin (k * b + b / 2)) where
  Adj u v :=
    u ≠ v ∧ ((u.1 < k * b ∧ v.1 < k * b ∧ u.1 / b = v.1 / b) ∨
      (u.1 < k * b ∧ k * b ≤ v.1) ∨ (k * b ≤ u.1 ∧ v.1 < k * b))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `arboricityCliqueGraph`. -/
theorem arboricityCliqueGraph_adj_iff (k b : ℕ) (u v : Fin (k * b + b / 2)) :
    (arboricityCliqueGraph k b).Adj u v ↔
      u ≠ v ∧ ((u.1 < k * b ∧ v.1 < k * b ∧ u.1 / b = v.1 / b) ∨
        (u.1 < k * b ∧ k * b ≤ v.1) ∨ (k * b ≤ u.1 ∧ v.1 < k * b)) :=
  Iff.rfl

instance instDecidableRelArboricityCliqueGraph (k b : ℕ) :
    DecidableRel (arboricityCliqueGraph k b).Adj :=
  fun u v ↦ decidable_of_iff _ (arboricityCliqueGraph_adj_iff k b u v).symm

/-- The `j`-th clique block `B_j = {v | j * b ≤ v < (j + 1) * b}` in `arboricityCliqueGraph k b`. -/
private def cliqueBlock (k b : ℕ) (j : Fin k) : Finset (Fin (k * b + b / 2)) :=
  Finset.univ.filter fun u ↦ u.1 < k * b ∧ u.1 / b = j.1

private lemma card_cliqueBlock (k b : ℕ) (hb : 0 < b) (j : Fin k) :
    (cliqueBlock k b j).card = b := by
  have hbij : (cliqueBlock k b j).card = Fintype.card (Fin b) := by
    refine Finset.card_bij (fun u _ ↦ ⟨u.1 % b, Nat.mod_lt _ hb⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u hu v hv h
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have hdiv : u.1 / b = v.1 / b := hu'.2.trans hv'.2.symm
      have hmod : u.1 % b = v.1 % b := congrArg (fun z : Fin b ↦ z.1) h
      apply Fin.ext
      have hdu := Nat.div_add_mod u.1 b
      have hdv := Nat.div_add_mod v.1 b
      rw [hdiv, hmod] at hdu
      linarith
    · intro i _
      have hlt : j.1 * b + i.1 < k * b := by
        have hj : j.1 + 1 ≤ k := j.2
        have hmul : (j.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj
        linarith [i.2]
      refine ⟨⟨j.1 * b + i.1, by omega⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
        change (j.1 * b + i.1) / b = j.1
        rw [mul_comm j.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt i.2, add_zero]
      · apply Fin.ext
        change (j.1 * b + i.1) % b = i.1
        rw [mul_comm j.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  simpa using hbij

/-- **Exact `K_ℓ` count of `arboricityCliqueGraph k b`** (`main.tex:560`): for every `ℓ ≥ 2` and
`b ≥ 1`, `#(G.cliqueFinset ℓ) = k * b.choose ℓ + k * b.choose (ℓ - 1) * (b / 2)`. -/
theorem card_cliqueFinset_arboricityCliqueGraph (k b : ℕ) (hb : 0 < b) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    [DecidableRel (arboricityCliqueGraph k b).Adj] :
    #((arboricityCliqueGraph k b).cliqueFinset ℓ) =
      k * b.choose ℓ + k * b.choose (ℓ - 1) * (b / 2) := by
  classical
  let G := arboricityCliqueGraph k b
  let V2 : Finset (Fin (k * b + b / 2)) := Finset.univ.filter fun u ↦ k * b ≤ u.1
  have hV2_card : V2.card = b / 2 := by
    have hbij : V2.card = Fintype.card (Fin (b / 2)) := by
      refine Finset.card_bij (fun u hu ↦ ⟨u.1 - k * b, by
        have := (Finset.mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u hu v hv h
        have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
        have hsub : u.1 - k * b = v.1 - k * b := congrArg (fun z : Fin (b / 2) ↦ z.1) h
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨k * b + i.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    simpa using hbij
  let K0 : Finset (Finset (Fin (k * b + b / 2))) :=
    (G.cliqueFinset ℓ).filter fun C ↦ Disjoint C V2
  let K1 : Finset (Finset (Fin (k * b + b / 2))) :=
    (G.cliqueFinset ℓ).filter fun C ↦ ¬ Disjoint C V2
  have hsplit : #(G.cliqueFinset ℓ) = #K0 + #K1 := by
    rw [← Finset.card_filter_add_card_filter_not (s := G.cliqueFinset ℓ)
      (p := fun C ↦ Disjoint C V2)]
  -- Cliques disjoint from `V₂` are precisely `ℓ`-subsets of a single block `B_j`.
  have hK0 : #K0 = k * b.choose ℓ := by
    have hK0_eq : K0 = Finset.univ.biUnion fun j : Fin k ↦ (cliqueBlock k b j).powersetCard ℓ := by
      ext C
      simp only [K0, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hclq, hcard⟩, hdisj⟩
        have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u₀, hu₀⟩ := hCne
        have hu₀_lt : u₀.1 < k * b := by
          by_contra hge
          push Not at hge
          exact Finset.disjoint_left.mp hdisj hu₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        have hj_lt : u₀.1 / b < k :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu₀_lt (mul_comm k b))
        refine ⟨⟨u₀.1 / b, hj_lt⟩, fun v hv ↦ ?_, hcard⟩
        have hv_lt : v.1 < k * b := by
          by_contra hge
          push Not at hge
          exact Finset.disjoint_left.mp hdisj hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_lt, ?_⟩
        by_cases heq : v = u₀
        · subst heq; rfl
        · obtain ⟨_, h | ⟨_, h⟩ | ⟨h, _⟩⟩ := hclq hv hu₀ heq
          · exact h.2.2
          · omega
          · omega
      · rintro ⟨j, hsub, hcard⟩
        refine ⟨⟨?_, hcard⟩, ?_⟩
        · intro u hu v hv huv
          have hu' := (Finset.mem_filter.mp (hsub hu)).2
          have hv' := (Finset.mem_filter.mp (hsub hv)).2
          exact ⟨huv, Or.inl ⟨hu'.1, hv'.1, hu'.2.trans hv'.2.symm⟩⟩
        · rw [Finset.disjoint_left]
          intro u hu huV2
          have hu1 := (Finset.mem_filter.mp (hsub hu)).2.1
          have hu2 := (Finset.mem_filter.mp huV2).2
          omega
    rw [hK0_eq, Finset.card_biUnion]
    · simp [card_cliqueBlock k b hb]
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro C h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      have h1u := (Finset.mem_filter.mp (h1.1 hu)).2.2
      have h2u := (Finset.mem_filter.mp (h2.1 hu)).2.2
      exact hne (Fin.ext (h1u.symm.trans h2u))
  -- Cliques meeting `V₂` meet `V₂` in a unique vertex `w` and have `ℓ - 1` vertices in one `B_j`.
  have hK1 : #K1 = k * b.choose (ℓ - 1) * (b / 2) := by
    let P := (Finset.univ.biUnion fun j : Fin k ↦
      (cliqueBlock k b j).powersetCard (ℓ - 1)) ×ˢ V2
    have hP_card : #P = k * b.choose (ℓ - 1) * (b / 2) := by
      rw [Finset.card_product, hV2_card, Finset.card_biUnion]
      · simp [card_cliqueBlock k b hb]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro A h1 h2
        rw [Finset.mem_powersetCard] at h1 h2
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have h1u := (Finset.mem_filter.mp (h1.1 hu)).2.2
        have h2u := (Finset.mem_filter.mp (h2.1 hu)).2.2
        exact hne (Fin.ext (h1u.symm.trans h2u))
    rw [← hP_card]
    symm
    refine Finset.card_bij (fun p _ ↦ insert p.2 p.1) ?_ ?_ ?_
    · rintro ⟨A, w⟩ hp
      rw [Finset.mem_product, Finset.mem_biUnion] at hp
      obtain ⟨⟨j, _, hA⟩, hw⟩ := hp
      rw [Finset.mem_powersetCard] at hA
      have hw_ge : k * b ≤ w.1 := (Finset.mem_filter.mp hw).2
      have hw_notMem : w ∉ A := fun h ↦ by
        have := (Finset.mem_filter.mp (hA.1 h)).2.1
        omega
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · intro u hu v hv huv
        simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact (huv rfl).elim
        · exact ⟨huv, Or.inr (Or.inr ⟨hw_ge, (Finset.mem_filter.mp (hA.1 hv)).2.1⟩)⟩
        · exact ⟨huv, Or.inr (Or.inl ⟨(Finset.mem_filter.mp (hA.1 hu)).2.1, hw_ge⟩)⟩
        · have hu' := (Finset.mem_filter.mp (hA.1 hu)).2
          have hv' := (Finset.mem_filter.mp (hA.1 hv)).2
          exact ⟨huv, Or.inl ⟨hu'.1, hv'.1, hu'.2.trans hv'.2.symm⟩⟩
      · rw [Finset.card_insert_of_notMem hw_notMem, hA.2]
        omega
      · rw [Finset.not_disjoint_iff]
        exact ⟨w, Finset.mem_insert_self _ _, hw⟩
    · rintro ⟨A₁, w₁⟩ hp₁ ⟨A₂, w₂⟩ hp₂ heq
      rw [Finset.mem_product, Finset.mem_biUnion] at hp₁ hp₂
      obtain ⟨⟨j₁, _, hA₁⟩, hw₁⟩ := hp₁
      obtain ⟨⟨j₂, _, hA₂⟩, hw₂⟩ := hp₂
      rw [Finset.mem_powersetCard] at hA₁ hA₂
      have hw₁_ge : k * b ≤ w₁.1 := (Finset.mem_filter.mp hw₁).2
      have hw₂_ge : k * b ≤ w₂.1 := (Finset.mem_filter.mp hw₂).2
      have hw₁_mem : w₁ ∈ insert w₂ A₂ := heq ▸ Finset.mem_insert_self _ _
      rw [Finset.mem_insert] at hw₁_mem
      have hw_eq : w₁ = w₂ := by
        rcases hw₁_mem with h | h
        · exact h
        · have := (Finset.mem_filter.mp (hA₂.1 h)).2.1
          omega
      subst hw_eq
      have hnot₁ : w₁ ∉ A₁ := fun h ↦ by
        have := (Finset.mem_filter.mp (hA₁.1 h)).2.1; omega
      have hnot₂ : w₁ ∉ A₂ := fun h ↦ by
        have := (Finset.mem_filter.mp (hA₂.1 h)).2.1; omega
      have hA_eq : A₁ = A₂ := by
        have := congrArg (fun S ↦ S.erase w₁) heq
        simpa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] using this
      exact Prod.ext hA_eq rfl
    · intro C hC
      obtain ⟨hCclq, hnotDisj⟩ := Finset.mem_filter.mp hC
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hCclq
      obtain ⟨w, hwC, hwV2⟩ := Finset.not_disjoint_iff.mp hnotDisj
      have hw_ge : k * b ≤ w.1 := (Finset.mem_filter.mp hwV2).2
      let A : Finset (Fin (k * b + b / 2)) := C.erase w
      have hA_card : A.card = ℓ - 1 := by rw [Finset.card_erase_of_mem hwC, hCclq.2]
      have hA_lt : ∀ u ∈ A, u.1 < k * b := by
        intro u hu
        obtain ⟨huw, huC⟩ := Finset.mem_erase.mp hu
        obtain ⟨_, h | ⟨h, _⟩ | ⟨_, h⟩⟩ := hCclq.1 huC hwC huw
        · omega
        · exact h
        · omega
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hu₀_lt : u₀.1 < k * b := hA_lt u₀ hu₀
      have hj_lt : u₀.1 / b < k :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu₀_lt (mul_comm k b))
      refine ⟨(A, w), Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨⟨u₀.1 / b, hj_lt⟩, Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, hA_card⟩⟩, hwV2⟩,
        Finset.insert_erase hwC⟩
      intro u hu
      have hu_lt := hA_lt u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lt, ?_⟩
      by_cases heq : u = u₀
      · subst heq; rfl
      · obtain ⟨_, h | ⟨_, h⟩ | ⟨h, _⟩⟩ := hCclq.1 (Finset.mem_of_mem_erase hu)
          (Finset.mem_of_mem_erase hu₀) heq
        · exact h.2.2
        · omega
        · omega
  rw [hsplit, hK0, hK1]

/-- **Exact edge count of `arboricityCliqueGraph k b`** (`main.tex:559`):
`#E = k * b.choose 2 + k * b * (b / 2)`. -/
theorem card_edgeFinset_arboricityCliqueGraph (k b : ℕ) (hb : 0 < b)
    [DecidableRel (arboricityCliqueGraph k b).Adj] :
    #(arboricityCliqueGraph k b).edgeFinset = k * b.choose 2 + k * b * (b / 2) := by
  rw [← card_cliqueFinset_two_eq_card_edgeFinset,
    card_cliqueFinset_arboricityCliqueGraph k b hb le_rfl]
  simp

/-- **Arboricity upper bound for `arboricityCliqueGraph k b`** (`main.tex:563–566`):
`α(arboricityCliqueGraph k b) ≤ b`. -/
theorem arboricity_arboricityCliqueGraph_le (k b : ℕ) :
    arboricity (arboricityCliqueGraph k b) ≤ b := by
  classical
  let G := arboricityCliqueGraph k b
  rw [arboricity_le_iff_forall_induce]
  intro U hU
  by_cases hb0 : b = 0
  · subst hb0
    have h0 : #(G.induce (U : Set (Fin (k * 0 + 0 / 2)))).edgeFinset = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        exact Fin.elim0 u.1
    rw [h0]
    exact Nat.zero_le _
  have hb : 0 < b := Nat.pos_of_ne_zero hb0
  let U1 : Finset (Fin (k * b + b / 2)) := U.filter fun u ↦ u.1 < k * b
  let U2 : Finset (Fin (k * b + b / 2)) := U.filter fun u ↦ ¬ (u.1 < k * b)
  have hU_card : U.card = U1.card + U2.card :=
    (Finset.card_filter_add_card_filter_not (s := U) (p := fun u ↦ u.1 < k * b)).symm
  have hU2_le : 2 * U2.card ≤ b := by
    have hsub : U2 ⊆ Finset.univ.filter fun u : Fin (k * b + b / 2) ↦ k * b ≤ u.1 := by
      intro u hu
      have hnot := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hV2 : (Finset.univ.filter fun u : Fin (k * b + b / 2) ↦ k * b ≤ u.1).card = b / 2 := by
      have hbij : (Finset.univ.filter fun u : Fin (k * b + b / 2) ↦ k * b ≤ u.1).card =
          Fintype.card (Fin (b / 2)) := by
        refine Finset.card_bij (fun u hu ↦ ⟨u.1 - k * b, by
          have := (Finset.mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u hu v hv h
          have hu' := (Finset.mem_filter.mp hu).2
          have hv' := (Finset.mem_filter.mp hv).2
          have hsub : u.1 - k * b = v.1 - k * b := congrArg (fun z : Fin (b / 2) ↦ z.1) h
          exact Fin.ext (by omega)
        · intro i _
          refine ⟨⟨k * b + i.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
      simpa using hbij
    have hle := (Finset.card_le_card hsub).trans_eq hV2
    omega
  -- Degree bound in `G[U]`: every `u ∈ U1` has degree `≤ (b - 1) + U2.card`,
  -- and every `u ∈ U2` has degree `≤ U1.card`.
  have hdeg_U1 : ∀ u : (U : Set (Fin (k * b + b / 2))), u.1 ∈ U1 →
      (G.induce (U : Set (Fin (k * b + b / 2)))).degree u ≤ (b - 1) + U2.card := by
    intro u hu1
    have hu_lt : u.1.1 < k * b := (Finset.mem_filter.mp hu1).2
    let j : Fin k := ⟨u.1.1 / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu_lt (mul_comm k b))⟩
    have hsub : ((G.induce (U : Set (Fin (k * b + b / 2)))).neighborFinset u).image Subtype.val ⊆
        (cliqueBlock k b j).erase u.1 ∪ U2 := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      rw [SimpleGraph.mem_neighborFinset] at hv
      change G.Adj u.1 v.1 at hv
      obtain ⟨hne, h | ⟨_, hv2⟩ | ⟨hu2, _⟩⟩ := hv
      · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun heq ↦ hne heq.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2.symm⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨v.2, by omega⟩)
      · omega
    have hu_blk : u.1 ∈ cliqueBlock k b j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lt, rfl⟩
    calc (G.induce (U : Set (Fin (k * b + b / 2)))).degree u
        = ((G.induce (U : Set (Fin (k * b + b / 2)))).neighborFinset u).card := rfl
      _ = (((G.induce (U : Set (Fin (k * b + b / 2)))).neighborFinset u).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((cliqueBlock k b j).erase u.1 ∪ U2).card := Finset.card_le_card hsub
      _ ≤ ((cliqueBlock k b j).erase u.1).card + U2.card := Finset.card_union_le _ _
      _ = (b - 1) + U2.card := by rw [Finset.card_erase_of_mem hu_blk, card_cliqueBlock k b hb j]
  have hdeg_U2 : ∀ u : (U : Set (Fin (k * b + b / 2))), u.1 ∈ U2 →
      (G.induce (U : Set (Fin (k * b + b / 2)))).degree u ≤ U1.card := by
    intro u hu2
    have hu_ge : ¬ (u.1.1 < k * b) := (Finset.mem_filter.mp hu2).2
    have hsub : ((G.induce (U : Set (Fin (k * b + b / 2)))).neighborFinset u).image Subtype.val ⊆
        U1 := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      rw [SimpleGraph.mem_neighborFinset] at hv
      change G.Adj u.1 v.1 at hv
      obtain ⟨_, h | ⟨h, _⟩ | ⟨_, hv1⟩⟩ := hv
      · omega
      · omega
      · exact Finset.mem_filter.mpr ⟨v.2, hv1⟩
    calc (G.induce (U : Set (Fin (k * b + b / 2)))).degree u
        = (((G.induce (U : Set (Fin (k * b + b / 2)))).neighborFinset u).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ U1.card := Finset.card_le_card hsub
  -- Sum degrees over `U = U1 ∪ U2` via the handshake lemma.
  have hhand : 2 * #(G.induce (U : Set (Fin (k * b + b / 2)))).edgeFinset ≤
      U1.card * (b - 1) + 2 * U1.card * U2.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    let S1 : Finset (U : Set (Fin (k * b + b / 2))) := Finset.univ.filter fun u ↦ u.1 ∈ U1
    let S2 : Finset (U : Set (Fin (k * b + b / 2))) := Finset.univ.filter fun u ↦ ¬ (u.1 ∈ U1)
    have hS1_card : S1.card = U1.card := by
      refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u _ v _ h; exact Subtype.ext h
      · intro x hx
        exact ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hS2_card : S2.card = U2.card := by
      refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
      · intro u hu
        have hnot := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨u.2, fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨u.2, hlt⟩)⟩
      · intro u _ v _ h; exact Subtype.ext h
      · intro x hx
        have hnot := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hnot (Finset.mem_filter.mp h).2⟩, rfl⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : (U : Set _) ↦ u.1 ∈ U1)]
    have h1 : ∑ u ∈ S1, (G.induce (U : Set _)).degree u ≤ U1.card * ((b - 1) + U2.card) := by
      calc ∑ u ∈ S1, (G.induce (U : Set _)).degree u
          ≤ ∑ _u ∈ S1, ((b - 1) + U2.card) :=
            Finset.sum_le_sum fun u hu ↦ hdeg_U1 u (Finset.mem_filter.mp hu).2
        _ = S1.card * ((b - 1) + U2.card) := by simp
        _ = U1.card * ((b - 1) + U2.card) := by rw [hS1_card]
    have h2 : ∑ u ∈ S2, (G.induce (U : Set _)).degree u ≤ U2.card * U1.card := by
      calc ∑ u ∈ S2, (G.induce (U : Set _)).degree u
          ≤ ∑ _u ∈ S2, U1.card := Finset.sum_le_sum fun u hu ↦
            hdeg_U2 u (Finset.mem_filter.mpr ⟨u.2, fun hlt ↦
              (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mpr ⟨u.2, hlt⟩)⟩)
        _ = S2.card * U1.card := by simp
        _ = U2.card * U1.card := by rw [hS2_card]
    have hlin : U1.card * ((b - 1) + U2.card) + U2.card * U1.card =
        U1.card * (b - 1) + 2 * U1.card * U2.card := by ring
    exact (Nat.add_le_add h1 h2).trans_eq hlin
  -- Conclude `2 * e(U) ≤ 2 * b * (U.card - 1)` in all three cases.
  suffices h2 : 2 * #(G.induce (U : Set (Fin (k * b + b / 2)))).edgeFinset ≤
      2 * (b * (U.card - 1)) by
    exact Nat.le_of_mul_le_mul_left h2 (by decide)
  by_cases hU1 : U1.card = 0
  · rw [hU1] at hhand
    simp only [zero_mul, mul_zero, add_zero, Nat.le_zero, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or] at hhand
    rw [hhand]
    exact Nat.zero_le _
  · by_cases hU2 : U2.card = 0
    · have hU1_ge : 2 ≤ U1.card := by omega
      have h1 : U1.card * (b - 1) + 2 * b ≤ 2 * b * U1.card := by
        have : U1.card * (b - 1) + U1.card = U1.card * b := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hb]
        nlinarith
      have h2' : 2 * (b * (U.card - 1)) + 2 * b = 2 * b * U1.card := by
        have hsub : U.card - 1 = U1.card - 1 := by omega
        rw [hsub]
        have : b * (U1.card - 1) + b = b * U1.card := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ U1.card)]
        linarith
      rw [hU2] at hhand
      simp only [mul_zero, add_zero] at hhand
      linarith
    · have hU2_ge : 1 ≤ U2.card := Nat.pos_of_ne_zero hU2
      have hU1_le_sub : U1.card ≤ U.card - 1 := by omega
      have hterm : 2 * U1.card * U2.card ≤ U1.card * b := by
        calc 2 * U1.card * U2.card = U1.card * (2 * U2.card) := by ring
          _ ≤ U1.card * b := Nat.mul_le_mul_left _ hU2_le
      have hsum_le : U1.card * (b - 1) + 2 * U1.card * U2.card ≤ 2 * b * U1.card := by
        have : U1.card * (b - 1) ≤ U1.card * b := Nat.mul_le_mul_left _ (Nat.sub_le b 1)
        linarith
      calc 2 * #(G.induce (U : Set (Fin (k * b + b / 2)))).edgeFinset
          ≤ U1.card * (b - 1) + 2 * U1.card * U2.card := hhand
        _ ≤ 2 * b * U1.card := hsum_le
        _ ≤ 2 * b * (U.card - 1) := Nat.mul_le_mul_left _ hU1_le_sub
        _ = 2 * (b * (U.card - 1)) := by ring

/-- **Arboricity lower bound for `arboricityCliqueGraph k b`**: whenever `k ≥ 1` and `b ≥ 2`,
`⌈b / 2⌉ = (b + 1) / 2 ≤ α(arboricityCliqueGraph k b)` (since block `0` induces `K_b`). -/
theorem arboricity_arboricityCliqueGraph_ge {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b) :
    (b + 1) / 2 ≤ arboricity (arboricityCliqueGraph k b) := by
  classical
  let G := arboricityCliqueGraph k b
  let B0 := cliqueBlock k b ⟨0, hk⟩
  have hB0_card : B0.card = b := card_cliqueBlock k b (by omega) ⟨0, hk⟩
  have hB0_edges : #(G.induce (B0 : Set (Fin (k * b + b / 2)))).edgeFinset = b.choose 2 := by
    have hcomp : G.induce (B0 : Set (Fin (k * b + b / 2))) = ⊤ := by
      ext u v
      simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, SimpleGraph.top_adj]
      constructor
      · intro h; exact Subtype.ext_iff.not.mpr h.1
      · intro hne
        have hu := (Finset.mem_filter.mp u.2).2
        have hv := (Finset.mem_filter.mp v.2).2
        exact ⟨Subtype.coe_ne_coe.mpr hne, Or.inl ⟨hu.1, hv.1, hu.2.trans hv.2.symm⟩⟩
    have hset : (G.induce (B0 : Set (Fin (k * b + b / 2)))).edgeFinset =
        (⊤ : SimpleGraph (B0 : Set (Fin (k * b + b / 2)))).edgeFinset := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, hcomp]
    rw [hset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    simp [hB0_card]
  have hnw := (arboricity_le_iff_forall_induce G (arboricity G)).mp le_rfl B0 (by omega)
  rw [hB0_edges, hB0_card] at hnw
  have h2 : 2 * b.choose 2 = b * (b - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
  have hmul : b * (b - 1) ≤ 2 * arboricity G * (b - 1) := by
    calc b * (b - 1) = 2 * b.choose 2 := h2.symm
      _ ≤ 2 * (arboricity G * (b - 1)) := Nat.mul_le_mul_left 2 hnw
      _ = 2 * arboricity G * (b - 1) := by ring
  have hle : b ≤ 2 * arboricity G := Nat.le_of_mul_le_mul_right hmul (by omega)
  change (b + 1) / 2 ≤ arboricity G
  omega

/-- Elementary binomial lower bound: for all `ℓ ≤ b`, `b^ℓ ≤ ℓ^ℓ * b.choose ℓ`. -/
private lemma pow_le_pow_mul_choose {b ℓ : ℕ} (hℓb : ℓ ≤ b) :
    b ^ ℓ ≤ ℓ ^ ℓ * b.choose ℓ := by
  have hprod : ∏ i ∈ Finset.range ℓ, (b * (ℓ - i)) ≤ ∏ i ∈ Finset.range ℓ, ((b - i) * ℓ) := by
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hi' : i < ℓ := Finset.mem_range.mp hi
    have h1 : b * (ℓ - i) + b * i = b * ℓ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hi'.le]
    have h2 : (b - i) * ℓ + i * ℓ = b * ℓ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_trans hi'.le hℓb)]
    have h3 : i * ℓ ≤ b * i := by
      rw [mul_comm b i]
      exact Nat.mul_le_mul_left i hℓb
    omega
  have hlhs : ∏ i ∈ Finset.range ℓ, (b * (ℓ - i)) = b ^ ℓ * Nat.factorial ℓ := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    clear hprod hℓb
    induction ℓ with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
      have hshift : ∏ x ∈ Finset.range n, (n + 1 - (x + 1)) = ∏ x ∈ Finset.range n, (n - x) := by
        refine Finset.prod_congr rfl fun x _ ↦ by omega
      rw [hshift, ih, mul_comm]
  have hrhs : ∏ i ∈ Finset.range ℓ, ((b - i) * ℓ) = ℓ ^ ℓ * (Nat.factorial ℓ * b.choose ℓ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_comm _ (ℓ ^ ℓ)]
    congr 1
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  rw [hlhs, hrhs] at hprod
  have hfact_pos : 0 < Nat.factorial ℓ := Nat.factorial_pos ℓ
  have hprod' : b ^ ℓ * Nat.factorial ℓ ≤ (ℓ ^ ℓ * b.choose ℓ) * Nat.factorial ℓ := by
    linarith
  exact Nat.le_of_mul_le_mul_right hprod' hfact_pos

/-- **Obstruction for Lemma 3 when `b < ⌈ℓ / 2⌉`**: any finite simple graph `G` with
`arboricity G < (ℓ + 1) / 2` contains zero copies of `K_ℓ` (for `ℓ ≥ 2`). Thus non-degenerate
graphs with `K_ℓ` copies in Lemma 3 (`lem:ell`) necessarily satisfy `⌈ℓ / 2⌉ ≤ b`. -/
theorem lemma_3_small_arboricity_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hα : arboricity G < (ℓ + 1) / 2) :
    #(G.cliqueFinset ℓ) = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro C hC
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hC
  have hcomp : G.induce (C : Set V) = ⊤ := by
    ext u v
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, SimpleGraph.top_adj]
    constructor
    · intro h; exact Subtype.ext_iff.not.mpr h.ne
    · intro hne; exact hC.1 u.2 v.2 (Subtype.coe_ne_coe.mpr hne)
  have hedges : #(G.induce (C : Set V)).edgeFinset = ℓ.choose 2 := by
    have hset : (G.induce (C : Set V)).edgeFinset = (⊤ : SimpleGraph (C : Set V)).edgeFinset := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, hcomp]
    rw [hset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    simp [hC.2]
  have hnw := (arboricity_le_iff_forall_induce G (arboricity G)).mp le_rfl C (by omega)
  rw [hedges, hC.2] at hnw
  have h2 : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd]
  have hmul : ℓ * (ℓ - 1) ≤ 2 * arboricity G * (ℓ - 1) := by
    calc ℓ * (ℓ - 1) = 2 * ℓ.choose 2 := h2.symm
      _ ≤ 2 * (arboricity G * (ℓ - 1)) := Nat.mul_le_mul_left 2 hnw
      _ = 2 * arboricity G * (ℓ - 1) := by ring
  have hle : ℓ ≤ 2 * arboricity G := Nat.le_of_mul_le_mul_right hmul (by omega)
  omega

/-- **Lemma 3 (`lem:ell`, `main.tex:533–567`, non-degenerate range `⌈ℓ / 2⌉ ≤ b ≤ n / 2`)**:
for every fixed `ℓ ≥ 3`, every `n`, and every `(ℓ + 1) / 2 ≤ b ≤ n / 2`, there exists a
non-degenerate graph `G : SimpleGraph (Fin n)` with `(b + 1) / 2 ≤ α(G) ≤ b`, `1 ≤ #G.edgeFinset`,
and `(1 / ℓ^ℓ) * α(G)^{ℓ - 2} * #G.edgeFinset ≤ #(G.cliqueFinset ℓ)`. -/
theorem lemma_3_tight_clique_count {ℓ n b : ℕ} (hℓ : 3 ≤ ℓ) (hb_lo : (ℓ + 1) / 2 ≤ b)
    (hb_hi : b ≤ n / 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      (b + 1) / 2 ≤ arboricity G ∧
      arboricity G ≤ b ∧
      1 ≤ #G.edgeFinset ∧
      ((1 : ℝ) / (ℓ : ℝ) ^ ℓ) * (arboricity G : ℝ) ^ (ℓ - 2) * (#G.edgeFinset : ℝ) ≤
        (#(G.cliqueFinset ℓ) : ℝ) := by
  classical
  by_cases hℓb : ℓ ≤ b
  · -- Main regime `b ≥ ℓ`: embed `arboricityCliqueGraph k b` with `k = (n - b / 2) / b ≥ 1`.
    let k : ℕ := (n - b / 2) / b
    have hb_pos : 0 < b := by omega
    have hk_ge : 1 ≤ k := by
      have h2b : 2 * b ≤ n := by omega
      have hsub : b ≤ n - b / 2 := by omega
      exact (Nat.le_div_iff_mul_le hb_pos).mpr (by omega)
    have hkn : k * b + b / 2 ≤ n := by
      have hmul : k * b ≤ n - b / 2 := Nat.div_mul_le_self (n - b / 2) b
      have hb2 : b / 2 ≤ n := by omega
      omega
    let G0 := arboricityCliqueGraph k b
    let G := embedWithIsolated n G0
    refine ⟨G, inferInstance, ?_, ?_, ?_, ?_⟩
    · rw [arboricity_embedWithIsolated hkn]
      exact arboricity_arboricityCliqueGraph_ge hk_ge (by omega)
    · rw [arboricity_embedWithIsolated hkn]
      exact arboricity_arboricityCliqueGraph_le k b
    · rw [card_edgeFinset_embedWithIsolated hkn, card_edgeFinset_arboricityCliqueGraph k b hb_pos]
      have hch : 1 ≤ b.choose 2 := by
        have h2 : 2 * b.choose 2 = b * (b - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
        have hb2 : 2 ≤ b - 1 := by omega
        have : 6 ≤ b * (b - 1) := Nat.mul_le_mul (by omega : 3 ≤ b) hb2
        omega
      have hk1 : 1 ≤ k * b.choose 2 := Nat.mul_le_mul hk_ge hch
      omega
    · rw [arboricity_embedWithIsolated hkn, card_edgeFinset_embedWithIsolated hkn,
        card_cliqueFinset_embedWithIsolated hkn _ (by omega),
        card_edgeFinset_arboricityCliqueGraph k b hb_pos,
        card_cliqueFinset_arboricityCliqueGraph k b hb_pos (by omega)]
      have hα_le : arboricity G0 ≤ b := arboricity_arboricityCliqueGraph_le k b
      have hm_le : k * b.choose 2 + k * b * (b / 2) ≤ k * b ^ 2 := by
        have hch : 2 * b.choose 2 = b * (b - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
        have hsq1 : b * (b - 1) ≤ b * b := Nat.mul_le_mul_left b (Nat.sub_le b 1)
        have hsq2 : 2 * (b * (b / 2)) ≤ b * b := by
          calc 2 * (b * (b / 2)) = b * (2 * (b / 2)) := by ring
            _ ≤ b * b := Nat.mul_le_mul_left b (Nat.mul_div_le b 2)
        have h2 : b.choose 2 + b * (b / 2) ≤ b ^ 2 := by
          have : b ^ 2 = b * b := sq b
          omega
        calc k * b.choose 2 + k * b * (b / 2)
            = k * (b.choose 2 + b * (b / 2)) := by ring
          _ ≤ k * b ^ 2 := Nat.mul_le_mul_left k h2
      have hnat : (arboricity G0) ^ (ℓ - 2) * (k * b.choose 2 + k * b * (b / 2)) ≤
          ℓ ^ ℓ * (k * b.choose ℓ + k * b.choose (ℓ - 1) * (b / 2)) := by
        have hpow : b ^ (ℓ - 2) * b ^ 2 = b ^ ℓ := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ ℓ)]
        calc (arboricity G0) ^ (ℓ - 2) * (k * b.choose 2 + k * b * (b / 2))
            ≤ b ^ (ℓ - 2) * (k * b ^ 2) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hα_le _) hm_le
          _ = k * (b ^ (ℓ - 2) * b ^ 2) := by ring
          _ = k * b ^ ℓ := by rw [hpow]
          _ ≤ k * (ℓ ^ ℓ * b.choose ℓ) :=
              Nat.mul_le_mul_left k (pow_le_pow_mul_choose hℓb)
          _ = ℓ ^ ℓ * (k * b.choose ℓ) := by ring
          _ ≤ ℓ ^ ℓ * (k * b.choose ℓ + k * b.choose (ℓ - 1) * (b / 2)) :=
              Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      have hcast : ((arboricity G0 : ℝ) ^ (ℓ - 2)) *
          ((k * b.choose 2 + k * b * (b / 2) : ℕ) : ℝ) ≤
          (ℓ : ℝ) ^ ℓ * ((k * b.choose ℓ + k * b.choose (ℓ - 1) * (b / 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hℓpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ ℓ := by positivity
      rw [one_div, mul_assoc, inv_mul_le_iff₀ hℓpow_pos]
      simpa using hcast
  · -- Small-`b` regime `(ℓ + 1) / 2 ≤ b < ℓ`: embed a single `K_ℓ` on the first `ℓ` vertices.
    have hℓn : ℓ ≤ n := by omega
    let G := embedWithIsolated n (⊤ : SimpleGraph (Fin ℓ))
    have hα_eq : arboricity G = (ℓ + 1) / 2 := by
      rw [arboricity_embedWithIsolated hℓn, arboricity_completeGraph (by omega)]
    have hm_eq : #G.edgeFinset = ℓ.choose 2 := by
      rw [card_edgeFinset_embedWithIsolated hℓn, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      simp
    have hclq_eq : #(G.cliqueFinset ℓ) = 1 := by
      rw [card_cliqueFinset_embedWithIsolated hℓn _ (by omega)]
      have htop : ((⊤ : SimpleGraph (Fin ℓ)).cliqueFinset ℓ) = {Finset.univ} := by
        ext C
        simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
          Finset.mem_singleton]
        constructor
        · intro ⟨_, hcard⟩
          exact Finset.eq_univ_of_card C (by simpa using hcard)
        · rintro rfl
          exact ⟨fun _ _ _ _ h ↦ h, by simp⟩
      rw [htop, Finset.card_singleton]
    refine ⟨G, inferInstance, ?_, ?_, ?_, ?_⟩
    · rw [hα_eq]; omega
    · rw [hα_eq]; exact hb_lo
    · rw [hm_eq]
      have h2 : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd]
      have hℓ2 : 2 ≤ ℓ - 1 := by omega
      have : 6 ≤ ℓ * (ℓ - 1) := Nat.mul_le_mul hℓ hℓ2
      omega
    · rw [hα_eq, hm_eq, hclq_eq, Nat.cast_one]
      have hα_le_ℓ : (ℓ + 1) / 2 ≤ ℓ := by omega
      have hch_le : ℓ.choose 2 ≤ ℓ ^ 2 := by
        have h2 : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd]
        have hsq : ℓ * (ℓ - 1) ≤ ℓ * ℓ := Nat.mul_le_mul_left ℓ (Nat.sub_le ℓ 1)
        have : ℓ ^ 2 = ℓ * ℓ := sq ℓ
        omega
      have hnat : ((ℓ + 1) / 2) ^ (ℓ - 2) * ℓ.choose 2 ≤ ℓ ^ ℓ := by
        calc ((ℓ + 1) / 2) ^ (ℓ - 2) * ℓ.choose 2
            ≤ ℓ ^ (ℓ - 2) * ℓ ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hα_le_ℓ _) hch_le
          _ = ℓ ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ ℓ)]
      have hcast : (((ℓ + 1) / 2 : ℕ) : ℝ) ^ (ℓ - 2) * (ℓ.choose 2 : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by
        exact_mod_cast hnat
      have hℓpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ ℓ := by positivity
      rw [one_div, mul_assoc, inv_mul_le_iff₀ hℓpow_pos, mul_one]
      exact hcast

/-- **Literal Lemma 3 (`lem:ell`, `main.tex:533–538`) over all `b ≤ n / 2`**: pairs
`lemma_3_tight_clique_count` for `b ≥ ⌈ℓ / 2⌉` with the empty graph `⊥` when `b < ⌈ℓ / 2⌉`
(where `lemma_3_small_arboricity_obstruction` proves no graph can contain a `K_ℓ`). -/
theorem lemma_3_all_b {ℓ n b : ℕ} (hℓ : 3 ≤ ℓ) (hb_hi : b ≤ n / 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      arboricity G ≤ b ∧
      ((1 : ℝ) / (ℓ : ℝ) ^ ℓ) * (arboricity G : ℝ) ^ (ℓ - 2) * (#G.edgeFinset : ℝ) ≤
        (#(G.cliqueFinset ℓ) : ℝ) := by
  by_cases hb_lo : (ℓ + 1) / 2 ≤ b
  · obtain ⟨G, inst, _, hα, _, hbound⟩ := lemma_3_tight_clique_count hℓ hb_lo hb_hi
    exact ⟨G, inst, hα, hbound⟩
  · refine ⟨⊥, inferInstance, ?_, ?_⟩
    · rw [arboricity_bot]
      exact Nat.zero_le b
    · rw [arboricity_bot]
      have hpow : (0 : ℝ) ^ (ℓ - 2) = 0 := zero_pow (by omega)
      simp [hpow]

/-- **Concrete Figure 1 witness (`main.tex:548–553`)**: for `k = 3, b = 4`, the graph
`arboricityCliqueGraph 3 4` on `14` vertices has `42` edges, `12 + 36 = 48` triangles,
`3 + 24 = 27` copies of `K_4`, and arboricity in `[2, 4]`. -/
theorem figure_1_witness :
    #(arboricityCliqueGraph 3 4).edgeFinset = 42 ∧
    #((arboricityCliqueGraph 3 4).cliqueFinset 3) = 48 ∧
    #((arboricityCliqueGraph 3 4).cliqueFinset 4) = 27 ∧
    2 ≤ arboricity (arboricityCliqueGraph 3 4) ∧
    arboricity (arboricityCliqueGraph 3 4) ≤ 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_edgeFinset_arboricityCliqueGraph 3 4 (by decide)]
    decide
  · rw [card_cliqueFinset_arboricityCliqueGraph 3 4 (by decide) (by decide : 2 ≤ 3)]
    decide
  · rw [card_cliqueFinset_arboricityCliqueGraph 3 4 (by decide) (by decide : 2 ≤ 4)]
    decide
  · exact arboricity_arboricityCliqueGraph_ge (by decide : 1 ≤ 3) (by decide : 2 ≤ 4)
  · exact arboricity_arboricityCliqueGraph_le 3 4

end

end Papers.arxiv_2308_11146
