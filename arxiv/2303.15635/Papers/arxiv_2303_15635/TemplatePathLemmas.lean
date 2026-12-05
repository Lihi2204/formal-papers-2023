module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15635.Definitions

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intersecting-Cycle Containment, Template Freeness, and Bipartite Path Slicing

This module establishes the intersecting-even-cycle containment lemma, extremal-template freeness
and containment results for `snkPlusGraph`, `snkGraph`, and `fnkGraph` across intersecting even
cycles, cycle-path hybrids, and connected bipartite subgraphs of minimum color-class size `κ + 1`,
together with the bipartite path-slicing lemmas and neighborhood edge/degree-sum bounds for
`(intersectingEvenCycle k)`-free graphs under standard Lean axioms (`arXiv:2303.15635`).

## Main declarations

- `intersectingEvenCycle_isContained_of_center_disjoint_paths`
- `free_intersectingEvenCyclePath_snkPlusGraph`, `free_intersectingEvenCycle_snkPlusGraph`,
  `free_intersectingEvenCycle_snkGraph`, `free_intersectingEvenCycle_fnkGraph_const_two`,
  `free_cycleGraph_four_fnkGraph_one`
- `free_snkGraph_of_connected_isContained_iec_min_part`
- `iecDeleteNoncenterEdges_isContained_snkPlusGraph`,
  `iecDeleteNoncenterEdges_isContained_fnkGraph`,
  `free_iecDeleteNoncenterEdges_snkGraph`
- `exists_disjoint_paths_of_bipartite_plus_left`,
  `exists_disjoint_paths_of_bipartite_edges_gt`,
  `exists_disjoint_paths_of_bipartite_two_mul_edges_gt`
- `two_mul_card_edgeFinset_induce_add_between_le_of_free_intersectingEvenCycle`,
  `two_mul_card_edgeFinset_induce_neighborFinset_le_of_free_intersectingEvenCycle`,
  `sum_degree_sub_one_neighborFinset_le_of_free_intersectingEvenCycle`

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 155–185`):
  - `\label{theorem intersecting even cycles and paths}` (template freeness):
    `free_intersectingEvenCyclePath_snkPlusGraph`.
  - `\label{remark two on intersecting cycles and paths}`:
    `iecDeleteNoncenterEdges_isContained_snkPlusGraph`,
    `iecDeleteNoncenterEdges_isContained_fnkGraph`,
    `free_iecDeleteNoncenterEdges_snkGraph`.
  - `\label{theorem small subgraph of intersecting even cycle}` (`line 179`,
    $S_{n,\kappa}$-freeness): `free_snkGraph_of_connected_isContained_iec_min_part`.
- Section 3 (`lines 251–302`):
  - `\label{long paths in bipartite subgraph}`:
    `exists_disjoint_paths_of_bipartite_plus_left`.
  - `\label{Many edges in a bipartition II}`:
    `exists_disjoint_paths_of_bipartite_edges_gt`,
    `exists_disjoint_paths_of_bipartite_two_mul_edges_gt`.

## Formalization Notes

None in this module; source statement notes are documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph

/-! ### 1. Intersecting-Cycle Containment and Extremal-Template Freeness -/

section ContainmentAndFreeness

/-- Gluing `t` pairwise vertex-disjoint simple path walks `p i : G.Walk (a i) (b i)` of lengths
`2 * (k i - 1)` avoiding `v` with `a i, b i ∈ G.neighborSet v` produces a copy
`intersectingEvenCycle k ⊑ G`. -/
theorem intersectingEvenCycle_isContained_of_center_disjoint_paths {V : Type*}
    {G : SimpleGraph V} {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (v : V) (a b : Fin t → V) (p : ∀ i, G.Walk (a i) (b i))
    (hp_path : ∀ i, (p i).IsPath) (hp_len : ∀ i, (p i).length = 2 * (k i - 1))
    (ha : ∀ i, a i ∈ G.neighborSet v) (hb : ∀ i, b i ∈ G.neighborSet v)
    (hv : ∀ i, v ∉ (p i).support)
    (hdisj : Pairwise fun i₁ i₂ ↦ List.Disjoint (p i₁).support (p i₂).support) :
    intersectingEvenCycle k ⊑ G := by
  let f : Option (Σ i : Fin t, Fin (2 * k i - 1)) → V
    | none => v
    | some ⟨i, j⟩ => (p i).getVert j.1
  have hget_mem : ∀ (i : Fin t) (j : Fin (2 * k i - 1)), (p i).getVert j.1 ∈ (p i).support :=
    fun i j ↦ Walk.getVert_mem_support (p i) j.1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some q =>
        have hmem := hget_mem q.1 q.2
        rw [show (p q.1).getVert q.2.1 = v from hxy.symm] at hmem
        exact absurd hmem (hv q.1)
    | some p₁ =>
      cases y with
      | none =>
        have hmem := hget_mem p₁.1 p₁.2
        rw [show (p p₁.1).getVert p₁.2.1 = v from hxy] at hmem
        exact absurd hmem (hv p₁.1)
      | some p₂ =>
        rcases p₁ with ⟨i₁, j₁⟩
        rcases p₂ with ⟨i₂, j₂⟩
        dsimp only [f] at hxy
        by_cases hi : i₁ = i₂
        · subst hi
          have hj₁ : j₁.1 ≤ (p i₁).length := by rw [hp_len i₁]; have := hk i₁; have := j₁.2; omega
          have hj₂ : j₂.1 ≤ (p i₁).length := by rw [hp_len i₁]; have := hk i₁; have := j₂.2; omega
          have hj_eq : j₁.1 = j₂.1 := (hp_path i₁).getVert_injOn hj₁ hj₂ hxy
          exact congrArg some (congrArg (Sigma.mk i₁) (Fin.ext hj_eq))
        · exact absurd (hxy ▸ hget_mem i₂ j₂) (hdisj hi (hget_mem i₁ j₁))
  refine ⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩
  cases x with
  | none =>
    cases y with
    | none => exact False.elim hxy
    | some q =>
      rcases q with ⟨i, j⟩
      rw [intersectingEvenCycle_adj_none_some] at hxy
      rcases hxy.2 with h0 | hlast
      · simpa [f, h0] using ha i
      · have hlen : j.1 = (p i).length := by rw [hp_len i]; omega
        simpa [f, hlen] using hb i
  | some p₁ =>
    cases y with
    | none =>
      rcases p₁ with ⟨i, j⟩
      rw [intersectingEvenCycle_adj_some_none] at hxy
      rcases hxy.2 with h0 | hlast
      · simpa [f, h0] using (ha i).symm
      · have hlen : j.1 = (p i).length := by rw [hp_len i]; omega
        simpa [f, hlen] using (hb i).symm
    | some p₂ =>
      rcases p₁ with ⟨i₁, j₁⟩
      rcases p₂ with ⟨i₂, j₂⟩
      rw [intersectingEvenCycle_adj_some_some] at hxy
      rcases hxy with ⟨rfl, _, h1 | h1⟩
      · have hlt : j₁.1 < (p i₁).length := by rw [hp_len i₁]; have := j₂.2; omega
        have hadj := (p i₁).adj_getVert_succ hlt
        simpa [f, h1] using hadj
      · have hlt : j₂.1 < (p i₁).length := by rw [hp_len i₁]; have := j₁.2; omega
        have hadj := (p i₁).adj_getVert_succ hlt
        simpa [f, h1] using hadj.symm

private lemma sigma_fin_ext {I : Type*} {F : I → ℕ} {a b : I} {x : Fin (F a)} {y : Fin (F b)}
    (h₁ : a = b) (h₂ : x.1 = y.1) : (⟨a, x⟩ : Σ i, Fin (F i)) = ⟨b, y⟩ := by
  subst h₁
  exact congrArg (Sigma.mk a) (Fin.ext h₂)

private lemma card_edgeFinset_filter_mem_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    #(G.edgeFinset.filter (fun e : Sym2 V ↦ u ∈ e)) = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun v _ ↦ s(u, v))
    (fun v hv ↦ Finset.mem_filter.mpr
      ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset u v).mp hv), by simp⟩)
    (fun v₁ hv₁ v₂ hv₂ hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (G.ne_of_adj ((G.mem_neighborFinset u v₂).mp hv₂)))
    (fun e he ↦ by
      rcases e with ⟨a, b⟩
      have he' := Finset.mem_filter.mp he
      have hadj : G.Adj a b := G.mem_edgeFinset.mp he'.1
      rcases Sym2.mem_iff.mp he'.2 with rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset _ b).mpr hadj, rfl⟩
      · exact ⟨a, (G.mem_neighborFinset _ a).mpr hadj.symm, Sym2.eq_swap⟩)).symm

private lemma card_edgeFinset_hit_le_two_mul {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (E : Finset (Sym2 W)) (hE : E ⊆ H.edgeFinset)
    (T : Finset W) (hdeg : ∀ u ∈ T, H.degree u ≤ 2) :
    #(E.filter (fun e ↦ ∃ u ∈ T, u ∈ e)) ≤ 2 * #T := by
  have hsub : E.filter (fun e ↦ ∃ u ∈ T, u ∈ e) ⊆
      T.biUnion (fun u ↦ H.edgeFinset.filter (fun e : Sym2 W ↦ u ∈ e)) := by
    intro e he
    obtain ⟨heE, u, hu, hue⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hE heE, hue⟩⟩
  calc #(E.filter (fun e ↦ ∃ u ∈ T, u ∈ e))
      ≤ #(T.biUnion (fun u ↦ H.edgeFinset.filter (fun e : Sym2 W ↦ u ∈ e))) :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ T, #(H.edgeFinset.filter (fun e : Sym2 W ↦ u ∈ e)) := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, 2 := Finset.sum_le_sum fun u hu ↦ by
        rw [card_edgeFinset_filter_mem_eq_degree]
        exact hdeg u hu
    _ = 2 * #T := by simp [smul_eq_mul, mul_comm]

private lemma card_filter_isLeft_le {W β : Type*} [Fintype W] {m : ℕ}
    (g : W → Fin m ⊕ β) (hg : Function.Injective g) :
    #(Finset.univ.filter fun u ↦ (g u).isLeft) ≤ m := by
  let S := Finset.univ.filter fun u ↦ (g u).isLeft
  change #S ≤ m
  rw [← Fintype.card_coe, ← Fintype.card_fin m]
  refine Fintype.card_le_of_injective
    (fun u : S ↦ (g u.1).getLeft (Finset.mem_filter.mp u.2).2)
    (fun u v heq ↦ ?_)
  dsimp only at heq
  have hu := Sum.inl_getLeft (g u.1) (Finset.mem_filter.mp u.2).2
  have hv := Sum.inl_getLeft (g v.1) (Finset.mem_filter.mp v.2).2
  have h1 : g u.1 = g v.1 := by rw [← hu, ← hv, heq]
  exact Subtype.ext (hg h1)

private lemma card_left_and_right_edges_of_copy_snkPlusGraph {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj] {n κ : ℕ}
    (f : Copy H (snkPlusGraph n κ)) :
    let S := Finset.univ.filter fun u ↦ (f u).isLeft
    #S ≤ κ ∧ #(H.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∉ S)) ≤ 1 := by
  intro S
  have hS_card : #S ≤ κ := card_filter_isLeft_le f f.injective
  let toR : ∀ u ∉ S, Fin (n - κ) := fun u hu ↦ match hf : f u with
    | .inl _ => False.elim (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hf]⟩))
    | .inr b => b
  have htoR_eq : ∀ u hu, f u = .inr (toR u hu) := fun u hu ↦ by
    dsimp only [toR]
    split
    · rename_i a hf
      exact False.elim (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hf]⟩))
    · rename_i b hf; exact hf
  have hedge_R : ∀ e ∈ H.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∉ S),
      ∃ e' ∈ (oneEdgeGraph (n - κ)).edgeFinset,
        e'.map Sum.inr = e.map f := by
    intro e he
    rcases e with ⟨u, v⟩
    have he' := Finset.mem_filter.mp he
    have hadj : H.Adj u v := H.mem_edgeFinset.mp he'.1
    have hu : u ∉ S := he'.2 u (by simp)
    have hv : v ∉ S := he'.2 v (by simp)
    have hadj_snk : (snkPlusGraph n κ).Adj (f u) (f v) := f.toHom.map_adj hadj
    change (snkPlusGraph n κ).Adj (f u) (f v) at hadj_snk
    rw [htoR_eq u hu, htoR_eq v hv] at hadj_snk
    exact ⟨s(toR u hu, toR v hv), (oneEdgeGraph (n - κ)).mem_edgeFinset.mpr hadj_snk, by
      rw [Sym2.map_mk, Sym2.map_mk, htoR_eq u hu, htoR_eq v hv]⟩
  refine ⟨hS_card, ?_⟩
  let F_R := H.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∉ S)
  have hinj : Set.InjOn (fun e : Sym2 W ↦ e.map f) (F_R : Set _) :=
    fun _ _ _ _ heq ↦ Sym2.map.injective f.injective heq
  have himg_sub : F_R.image (Sym2.map f) ⊆
      (oneEdgeGraph (n - κ)).edgeFinset.image (Sym2.map Sum.inr) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e', he', heq⟩ := hedge_R e he
    exact Finset.mem_image.mpr ⟨e', he', heq⟩
  calc #F_R = #(F_R.image (Sym2.map f)) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #((oneEdgeGraph (n - κ)).edgeFinset.image (Sym2.map Sum.inr)) :=
        Finset.card_le_card himg_sub
    _ ≤ #(oneEdgeGraph (n - κ)).edgeFinset := Finset.card_image_le
    _ ≤ 1 := by rw [card_edgeFinset_oneEdgeGraph]; split_ifs <;> omega

/-- For `∀ i, 2 ≤ k i`, `∀ j, 2 ≤ p j`, and `1 ≤ t₁ ∨ 2 ≤ t₂`,
`snkPlusGraph n ((∑ i, (k i - 1)) + (∑ j, (p j - 1)))` is
`(intersectingEvenCyclePath k p)`-free for every `n : ℕ`. -/
theorem free_intersectingEvenCyclePath_snkPlusGraph {t₁ t₂ : ℕ} {k : Fin t₁ → ℕ}
    {p : Fin t₂ → ℕ} (hk : ∀ i, 2 ≤ k i) (hp : ∀ j, 2 ≤ p j) (ht : 1 ≤ t₁ ∨ 2 ≤ t₂)
    (n : ℕ) :
    (intersectingEvenCyclePath k p).Free
      (snkPlusGraph n ((∑ i, (k i - 1)) + (∑ j, (p j - 1)))) := by
  classical
  rintro ⟨f⟩
  let H := intersectingEvenCyclePath k p
  let κ := (∑ i, (k i - 1)) + (∑ j, (p j - 1))
  let k' : Fin (t₁ + t₂) → ℕ := Sum.elim k p ∘ finSumFinEquiv.symm
  have hk' : ∀ m, 2 ≤ k' m := fun m ↦ by
    dsimp only [k', Function.comp_apply]
    rcases finSumFinEquiv.symm m with i | j
    · exact hk i
    · exact hp j
  have hκ_eq : kappaVal k' = κ := kappaVal_sumElim_comp_finSumFinEquiv_symm k p
  have hκ1 : 1 ≤ κ := by
    rw [← hκ_eq]
    have := le_kappaVal_of_two_le hk'
    omega
  let eV : Option (Σ q : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p q - 1)) ≃
      Option (Σ m : Fin (t₁ + t₂), Fin (2 * k' m - 1)) :=
    { toFun := Option.map fun ⟨q, j⟩ ↦ ⟨finSumFinEquiv q, ⟨j.1, by simp [k', j.2]⟩⟩
      invFun := Option.map fun ⟨m, j⟩ ↦ ⟨finSumFinEquiv.symm m, ⟨j.1, j.2⟩⟩
      left_inv := fun u ↦ by
        cases u with
        | none => rfl
        | some q =>
          rcases q with ⟨i, j⟩
          dsimp only [Option.map]
          exact congrArg some (sigma_fin_ext (F := fun q ↦ 2 * Sum.elim k p q - 1)
            (finSumFinEquiv.symm_apply_apply i) rfl)
      right_inv := fun u ↦ by
        cases u with
        | none => rfl
        | some q =>
          rcases q with ⟨m, j⟩
          dsimp only [Option.map]
          exact congrArg some (sigma_fin_ext (F := fun m ↦ 2 * k' m - 1)
            (finSumFinEquiv.apply_symm_apply m) rfl) }
  have hdeg_some_le : ∀ q, H.degree (some q) ≤ 2 :=
    degree_intersectingEvenCyclePath_some_le hk hp
  have hdeg_none : H.degree none = 2 * t₁ + t₂ :=
    degree_intersectingEvenCyclePath_none hk hp
  let E_int := H.edgeFinset.filter (fun e ↦ none ∉ e)
  have hiec_int : #((intersectingEvenCycle k').edgeFinset.filter (fun e ↦ none ∉ e)) = 2 * κ := by
    have htot' := card_edgeFinset_intersectingEvenCycle hk'
    have hinc' : #((intersectingEvenCycle k').edgeFinset.filter (fun e : Sym2 _ ↦ none ∈ e)) =
        2 * (t₁ + t₂) := by
      rw [card_edgeFinset_filter_mem_eq_degree, degree_intersectingEvenCycle_none hk']
    have hpart' := Finset.card_filter_add_card_filter_not
      (s := (intersectingEvenCycle k').edgeFinset) (p := fun e : Sym2 _ ↦ none ∈ e)
    change #((intersectingEvenCycle k').edgeFinset.filter (fun e : Sym2 _ ↦ none ∈ e)) +
      #((intersectingEvenCycle k').edgeFinset.filter (fun e ↦ none ∉ e)) =
      #(intersectingEvenCycle k').edgeFinset at hpart'
    omega
  have hE_int_card : #E_int = 2 * κ := by
    rw [← hiec_int]
    refine Finset.card_bij (fun e _ ↦ e.map eV)
      (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective eV.injective h)
      (fun e' he' ↦ ?_)
    · rcases e with ⟨u, v⟩
      obtain ⟨heE, hnone_e⟩ := Finset.mem_filter.mp he
      cases u with
      | none => exact False.elim (hnone_e (by simp))
      | some q₁ =>
        cases v with
        | none => exact False.elim (hnone_e (by simp))
        | some q₂ =>
          rcases q₁ with ⟨i₁, j₁⟩
          rcases q₂ with ⟨i₂, j₂⟩
          have hadj : H.Adj (some ⟨i₁, j₁⟩) (some ⟨i₂, j₂⟩) := H.mem_edgeFinset.mp heE
          rcases hadj with ⟨rfl, h2, h1⟩
          refine Finset.mem_filter.mpr ⟨(intersectingEvenCycle k').mem_edgeFinset.mpr ?_, ?_⟩
          · simpa [eV, k'] using ⟨h2, h1⟩
          · simp [eV]
    · rcases e' with ⟨u', v'⟩
      obtain ⟨heE', hnone_e'⟩ := Finset.mem_filter.mp he'
      cases u' with
      | none => exact False.elim (hnone_e' (by simp))
      | some q₁ =>
        cases v' with
        | none => exact False.elim (hnone_e' (by simp))
        | some q₂ =>
          rcases q₁ with ⟨m₁, j₁⟩
          rcases q₂ with ⟨m₂, j₂⟩
          have hadj' : (intersectingEvenCycle k').Adj (some ⟨m₁, j₁⟩) (some ⟨m₂, j₂⟩) :=
            (intersectingEvenCycle k').mem_edgeFinset.mp heE'
          rw [intersectingEvenCycle_adj_some_some] at hadj'
          rcases hadj' with ⟨rfl, h2, h1⟩
          refine ⟨s(eV.symm (some ⟨m₁, j₁⟩), eV.symm (some ⟨m₁, j₂⟩)),
            Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr ?_, ?_⟩, ?_⟩
          · rw [H.mem_edgeSet]
            exact ⟨rfl, by simpa [k'] using h2, h1⟩
          · simp [eV]
          · simp
  have htot_edges : #H.edgeFinset = 2 * κ + 2 * t₁ + t₂ := by
    have hinc : #(H.edgeFinset.filter (fun e : Sym2 _ ↦ none ∈ e)) = 2 * t₁ + t₂ := by
      rw [card_edgeFinset_filter_mem_eq_degree H none, hdeg_none]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := H.edgeFinset) (p := fun e : Sym2 _ ↦ none ∈ e)
    change #(H.edgeFinset.filter (fun e : Sym2 _ ↦ none ∈ e)) + #E_int = #H.edgeFinset at hpart
    omega
  let S : Finset (Option (Σ q : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p q - 1))) :=
    Finset.univ.filter fun u ↦ (f u).isLeft
  obtain ⟨hS_card, hR_le_one⟩ := card_left_and_right_edges_of_copy_snkPlusGraph f
  change #S ≤ κ at hS_card
  change #(H.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∉ S)) ≤ 1 at hR_le_one
  by_cases hnone : none ∈ S
  · have hhit := card_edgeFinset_hit_le_two_mul H E_int (Finset.filter_subset _ _) (S.erase none)
      (fun u hu ↦ by
        cases u with
        | none => exact False.elim ((Finset.mem_erase.mp hu).1 rfl)
        | some q => exact hdeg_some_le q)
    have herase : #(S.erase none) ≤ κ - 1 := by rw [Finset.card_erase_of_mem hnone]; omega
    have hrem : E_int.filter (fun e ↦ ¬ ∃ u ∈ S.erase none, u ∈ e) ⊆
        H.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∉ S) := by
      intro e he
      obtain ⟨he_int, hno⟩ := Finset.mem_filter.mp he
      obtain ⟨he_E, hnone_e⟩ := Finset.mem_filter.mp he_int
      refine Finset.mem_filter.mpr ⟨he_E, fun u hue huS ↦ ?_⟩
      by_cases hun : u = none
      · exact hnone_e (hun ▸ hue)
      · exact hno ⟨u, Finset.mem_erase.mpr ⟨hun, huS⟩, hue⟩
    have hpart2 := Finset.card_filter_add_card_filter_not
      (s := E_int) (p := fun e : Sym2 _ ↦ ∃ u ∈ S.erase none, u ∈ e)
    have h2 : 2 ≤ #(H.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∉ S)) :=
      le_trans (by omega) (Finset.card_le_card hrem)
    omega
  · have hhit := card_edgeFinset_hit_le_two_mul H H.edgeFinset Subset.rfl S
      (fun u hu ↦ by
        cases u with
        | none => exact False.elim (hnone hu)
        | some q => exact hdeg_some_le q)
    have hrem : H.edgeFinset.filter (fun e ↦ ¬ ∃ u ∈ S, u ∈ e) ⊆
        H.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∉ S) := by
      intro e he
      obtain ⟨heE, hno⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heE, fun u hue huS ↦ hno ⟨u, huS, hue⟩⟩
    have hpart := Finset.card_filter_add_card_filter_not
      (s := H.edgeFinset) (p := fun e : Sym2 _ ↦ ∃ u ∈ S, u ∈ e)
    have h2 : 2 ≤ #(H.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∉ S)) :=
      le_trans (by omega) (Finset.card_le_card hrem)
    omega

/-- For `1 ≤ t` and `∀ i, 2 ≤ k i`, `snkPlusGraph n (kappaVal k)` is
`(intersectingEvenCycle k)`-free for every `n : ℕ`. -/
theorem free_intersectingEvenCycle_snkPlusGraph {t : ℕ} {k : Fin t → ℕ} (n : ℕ)
    (ht : 1 ≤ t) (hk : ∀ i, 2 ≤ k i) :
    (intersectingEvenCycle k).Free (snkPlusGraph n (kappaVal k)) := by
  intro hcont
  have hcp := (intersectingEvenCyclePath_zero_isContained_intersectingEvenCycle k).trans hcont
  have hfree := free_intersectingEvenCyclePath_snkPlusGraph (p := Fin.elim0) hk
    (fun j ↦ j.elim0) (Or.inl ht) n
  rw [Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero, ← kappaVal_def] at hfree
  exact hfree hcp

/-- For `1 ≤ t` and `∀ i, 2 ≤ k i`, `snkGraph n (kappaVal k)` is
`(intersectingEvenCycle k)`-free for every `n : ℕ`. -/
theorem free_intersectingEvenCycle_snkGraph {t : ℕ} {k : Fin t → ℕ} (n : ℕ)
    (ht : 1 ≤ t) (hk : ∀ i, 2 ≤ k i) :
    (intersectingEvenCycle k).Free (snkGraph n (kappaVal k)) := fun ⟨f⟩ ↦
  free_intersectingEvenCycle_snkPlusGraph n ht hk
    ⟨⟨(Hom.ofLE (snkGraph_le_snkPlusGraph n (kappaVal k))).comp f.toHom, f.injective⟩⟩

/-- Any connected subgraph `H` of `intersectingEvenCycle k` (`1 ≤ t`, `∀ i, 2 ≤ k i`) admitting a
covering bipartition with smaller color class of size `kappaVal k + 1` is absent from
`snkGraph n (kappaVal k)` for every `n : ℕ`. -/
theorem free_snkGraph_of_connected_isContained_iec_min_part {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (hsub : H ⊑ intersectingEvenCycle k)
    (hbip : ∃ X Y : Finset W, H.IsBipartiteWith (X : Set W) (Y : Set W) ∧
      (X : Set W) ∪ (Y : Set W) = Set.univ ∧ min #X #Y = kappaVal k + 1)
    (n : ℕ) :
    H.Free (snkGraph n (kappaVal k)) := by
  classical
  rintro ⟨φ⟩
  obtain ⟨ψ⟩ := hsub
  have _ : Finite W := Finite.of_injective ψ ψ.injective
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨X, Y, hXY_bip, hXY_cov, hXY_min⟩ := hbip
  let κ := kappaVal k
  have hκ1 : 1 ≤ κ := le_trans ht (le_kappaVal_of_two_le hk)
  let A_H : Finset W := Finset.univ.filter fun w ↦ ψ w ∈ iecEvenPart k
  let B_H : Finset W := Finset.univ.filter fun w ↦ ψ w ∈ iecOddPart k
  have hiec_bip := isBipartiteWith_intersectingEvenCycle k
  have hAB_disj : Disjoint A_H B_H := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact Set.disjoint_left.mp hiec_bip.1.disjoint
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hwA).2)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hwB).2)
  have hAB_bip : H.IsBipartiteWith (A_H : Set W) (B_H : Set W) := by
    refine ⟨Finset.disjoint_coe.mpr hAB_disj, fun u v huv ↦ ?_⟩
    rcases hiec_bip.1.mem_of_adj (ψ.toHom.map_adj huv) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
    · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
  have hAB_cov : (A_H : Set W) ∪ (B_H : Set W) = Set.univ := by
    ext w
    simp only [Set.mem_union, Finset.mem_coe, A_H, B_H, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_univ, iff_true]
    have hw := hiec_bip.2.symm ▸ Set.mem_univ (ψ w)
    simpa using hw
  have hmin_AB : min #A_H #B_H = κ + 1 := by
    rcases isBipartiteWith_eq_or_eq_swap_of_connected hconn hAB_bip hAB_cov hXY_bip hXY_cov with
        ⟨hX, hY⟩ | ⟨hX, hY⟩
    · rw [← Finset.coe_inj.mp hX, ← Finset.coe_inj.mp hY, hXY_min]
    · rw [← Finset.coe_inj.mp hY, ← Finset.coe_inj.mp hX, Nat.min_comm, hXY_min]
  have hA_le : #A_H ≤ κ + 1 := by
    rw [← card_iecEvenPart hk]
    exact Finset.card_le_card_of_injOn ψ
      (fun w hw ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2)
      (fun _ _ _ _ h ↦ ψ.injective h)
  have hA_card : #A_H = κ + 1 := by omega
  have hB_card : κ + 1 ≤ #B_H := by omega
  have hdeg_B : ∀ b ∈ B_H, H.degree b ≤ 2 := by
    intro b hb
    have hψb : ψ b ∈ iecOddPart k := (Finset.mem_filter.mp hb).2
    calc H.degree b
        = #(H.neighborFinset b) := (H.card_neighborFinset_eq_degree b).symm
      _ ≤ #((intersectingEvenCycle k).neighborFinset (ψ b)) :=
          Finset.card_le_card_of_injOn ψ
            (fun x hx ↦ ((intersectingEvenCycle k).mem_neighborFinset _ _).mpr
              (ψ.toHom.map_adj ((H.mem_neighborFinset _ _).mp hx)))
            (fun _ _ _ _ h ↦ ψ.injective h)
      _ = (intersectingEvenCycle k).degree (ψ b) :=
          (intersectingEvenCycle k).card_neighborFinset_eq_degree (ψ b)
      _ = 2 := degree_intersectingEvenCycle_oddPart hk hψb
  let C : Finset W := Finset.univ.filter fun w ↦ (φ w).isLeft
  have hC_card : #C ≤ κ := card_filter_isLeft_le φ φ.injective
  have hC_cover : ∀ {u v : W}, H.Adj u v → u ∈ C ∨ v ∈ C := by
    intro u v huv
    by_contra! hnot
    rcases hnot with ⟨hu, hv⟩
    rcases hfu : φ u with a₁ | b₁
    · exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfu]⟩)
    · rcases hfv : φ v with a₂ | b₂
      · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfv]⟩)
      · have hadj : (snkGraph n κ).Adj (φ u) (φ v) := φ.toHom.map_adj huv
        rw [hfu, hfv] at hadj
        exact not_snkGraph_adj_inr_inr hadj
  let C_A := A_H ∩ C
  let U := A_H \ C
  let C_B := B_H ∩ C
  let V_B := B_H \ C
  have hAB_univ : A_H ∪ B_H = Finset.univ := by
    ext w
    have := Set.ext_iff.mp hAB_cov w
    simpa using this
  have hC_split : #C_A + #C_B = #C := by
    have hd : Disjoint C_A C_B := Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      hAB_disj
    have hu : C_A ∪ C_B = C := by
      rw [← Finset.union_inter_distrib_right, hAB_univ, Finset.univ_inter]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hA_split : #U + #C_A = #A_H := Finset.card_sdiff_add_card_inter A_H C
  have hB_split : #V_B + #C_B = #B_H := Finset.card_sdiff_add_card_inter B_H C
  have hU_gt : #C_B + 1 ≤ #U := by omega
  have hU_adj : ∀ {u w : W}, u ∈ U → H.Adj u w → w ∈ C_B := by
    intro u w hu huv
    obtain ⟨huA, huC⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_inter.mpr ⟨hAB_bip.mem_of_mem_adj huA huv, (hC_cover huv).resolve_left huC⟩
  have hVB_adj : ∀ {v w : W}, v ∈ V_B → H.Adj v w → w ∈ C_A := by
    intro v w hv hvw
    obtain ⟨hvB, hvC⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_inter.mpr
      ⟨hAB_bip.symm.mem_of_mem_adj hvB hvw, (hC_cover hvw).resolve_left hvC⟩
  by_cases hCA : C_A = ∅
  · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < #V_B)
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #U)
    have hne : v₀ ≠ u₀ := fun h ↦ Finset.disjoint_left.mp hAB_disj
      (Finset.mem_sdiff.mp hu₀).1 (h ▸ (Finset.mem_sdiff.mp hv₀).1)
    obtain ⟨p⟩ := hconn v₀ u₀
    cases p with
    | nil => exact hne rfl
    | @cons _ w _ hadj _ =>
      have hw : w ∈ C_A := hVB_adj hv₀ hadj
      rw [hCA] at hw
      exact Finset.notMem_empty w hw
  · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hCA
    let M := U ∪ C_B
    have hUCB_disj : Disjoint U C_B :=
      Disjoint.mono Finset.sdiff_subset Finset.inter_subset_left hAB_disj
    have hM_card : #M = #U + #C_B := Finset.card_union_of_disjoint hUCB_disj
    have ha₀_not_M : a₀ ∉ M := by
      obtain ⟨ha₀A, ha₀C⟩ := Finset.mem_inter.mp ha₀
      rw [Finset.mem_union]
      rintro (hU | hCB)
      · exact (Finset.mem_sdiff.mp hU).2 ha₀C
      · exact Finset.disjoint_left.mp hAB_disj ha₀A (Finset.mem_inter.mp hCB).1
    let G₀ := H.induce (M : Set W)
    obtain ⟨F, hFG₀, hF_acyc, hF_reach⟩ := G₀.exists_isAcyclic_reachable_eq_le
    let _ : Fintype F.ConnectedComponent := Fintype.ofFinite F.ConnectedComponent
    let m := Fintype.card F.ConnectedComponent
    have hforest : #M ≤ #G₀.edgeFinset + m := by
      have h1 := hF_acyc.ncard_edgeSet_add_card_connectedComponent
      rw [Nat.card_eq_fintype_card (α := F.ConnectedComponent), Nat.card_coe_set_eq,
        Set.ncard_coe_finset] at h1
      have hle_e : F.edgeSet.ncard ≤ #G₀.edgeFinset := by
        rw [← Set.ncard_coe_finset G₀.edgeFinset, G₀.coe_edgeFinset]
        exact Set.ncard_le_ncard (edgeSet_mono hFG₀)
      omega
    let E_in := H.edgeFinset.filter fun e ↦ (∀ w ∈ e, w ∈ M) ∧ ∃ b ∈ C_B, b ∈ e
    let E_out := H.edgeFinset.filter fun e ↦ (¬ ∀ w ∈ e, w ∈ M) ∧ ∃ b ∈ C_B, b ∈ e
    have hEin_ge : #G₀.edgeFinset ≤ #E_in := by
      refine Finset.card_le_card_of_injOn (fun e : Sym2 M ↦ e.map Subtype.val)
        (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
      rcases e with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      have hadj : H.Adj x y := G₀.mem_edgeFinset.mp he
      refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hadj, ?_, ?_⟩
      · intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      · rcases Finset.mem_union.mp hx with hxU | hxCB
        · exact ⟨y, hU_adj hxU hadj, by simp⟩
        · exact ⟨x, hxCB, by simp⟩
    have hexit : ∀ K : F.ConnectedComponent,
        ∃ (x : M) (y : W), F.connectedComponentMk x = K ∧ x.1 ∈ C_B ∧ y ∉ M ∧ H.Adj x.1 y := by
      have hwalk : ∀ {w z : W} (p : H.Walk w z) (hw : w ∈ M), z ∉ M →
          ∃ (x : M) (y : W), F.connectedComponentMk x = F.connectedComponentMk ⟨w, hw⟩ ∧
            x.1 ∈ C_B ∧ y ∉ M ∧ H.Adj x.1 y := by
        intro w z p
        induction p with
        | nil => intro hw hz; exact False.elim (hz hw)
        | @cons w u z hadj q ih =>
          intro hw hz
          by_cases hu : u ∈ M
          · obtain ⟨x, y, hxK, hxB, hyM, hxy⟩ := ih hu hz
            have hg₀ : G₀.Reachable ⟨w, hw⟩ ⟨u, hu⟩ := Adj.reachable hadj
            have hf₀ : F.Reachable ⟨w, hw⟩ ⟨u, hu⟩ := hF_reach.symm ▸ hg₀
            exact ⟨x, y, hxK.trans (ConnectedComponent.sound hf₀).symm, hxB, hyM, hxy⟩
          · rcases Finset.mem_union.mp hw with hwU | hwCB
            · exact False.elim (hu (Finset.mem_union_right U (hU_adj hwU hadj)))
            · exact ⟨⟨w, hw⟩, u, rfl, hwCB, hu, hadj⟩
      intro K
      exact ConnectedComponent.ind (fun z ↦ hwalk (hconn z.1 a₀).some z.2 ha₀_not_M) K
    have hEout_ge : m ≤ #E_out := by
      change #(Finset.univ : Finset F.ConnectedComponent) ≤ #E_out
      refine Finset.card_le_card_of_injOn
        (fun K : F.ConnectedComponent ↦ s(((hexit K).choose).1, (hexit K).choose_spec.choose))
        (fun K _ ↦ ?_)
        (fun K₁ _ K₂ _ hEq ↦ ?_)
      · obtain ⟨_, hCB, hyM, hadj⟩ := (hexit K).choose_spec.choose_spec
        refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hadj, ?_, ⟨_, hCB, by simp⟩⟩
        intro hall
        exact hyM (hall _ (by simp))
      · obtain ⟨hK₁, _, _, _⟩ := (hexit K₁).choose_spec.choose_spec
        obtain ⟨hK₂, _, hyM₂, _⟩ := (hexit K₂).choose_spec.choose_spec
        rcases Sym2.eq_iff.mp hEq with ⟨hx, _⟩ | ⟨hxy, _⟩
        · have hx_sub : (hexit K₁).choose = (hexit K₂).choose := Subtype.ext hx
          rw [← hK₁, hx_sub, hK₂]
        · exact False.elim (hyM₂ (hxy ▸ ((hexit K₁).choose).2))
    have hdisj_io : Disjoint E_in E_out := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact (Finset.mem_filter.mp he₂).2.1 (Finset.mem_filter.mp he₁).2.1
    have hio_sub : E_in ∪ E_out ⊆ H.edgeFinset.filter (fun e ↦ ∃ b ∈ C_B, b ∈ e) := by
      intro e he
      rcases Finset.mem_union.mp he with he₁ | he₂
      · obtain ⟨heE, _, hb⟩ := Finset.mem_filter.mp he₁
        exact Finset.mem_filter.mpr ⟨heE, hb⟩
      · obtain ⟨heE, _, hb⟩ := Finset.mem_filter.mp he₂
        exact Finset.mem_filter.mpr ⟨heE, hb⟩
    have hio_le : #E_in + #E_out ≤ 2 * #C_B := by
      rw [← Finset.card_union_of_disjoint hdisj_io]
      exact (Finset.card_le_card hio_sub).trans
        (card_edgeFinset_hit_le_two_mul H H.edgeFinset Subset.rfl C_B
          (fun b hb ↦ hdeg_B b (Finset.mem_inter.mp hb).1))
    omega

private lemma isContained_snkPlusGraph_of_isBipartiteWith_leaf {W : Type*}
    {H : SimpleGraph W} {A B : Finset W} {κ n : ℕ}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    {u₀ v₀ : W} (hu₀ : u₀ ∈ A) (hv₀ : v₀ ∈ B) (honly : ∀ b, H.Adj u₀ b → b = v₀)
    (hA : #A = κ + 1) (hn : #A + #B ≤ n) :
    H ⊑ snkPlusGraph n κ := by
  classical
  have hB_pos : 1 ≤ #B := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hdisj : Disjoint A B := Finset.disjoint_coe.mp hBip.disjoint
  have hmem : ∀ w : W, w ∈ A ∨ w ∈ B := fun w ↦ by
    have := hcov.symm ▸ Set.mem_univ w
    simpa using this
  let E' := A.erase u₀
  let O' := B.erase v₀
  have hE'_card : #E' = κ := by rw [Finset.card_erase_of_mem hu₀, hA]; omega
  have hO'_card : #O' = #B - 1 := Finset.card_erase_of_mem hv₀
  let eE : E' ≃ Fin κ := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE'_card])
  let eO : O' ≃ Fin (#B - 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hO'_card])
  let f : W → Fin κ ⊕ Fin (n - κ) := fun w ↦
    if hwA : w ∈ A then
      if hwu : w = u₀ then Sum.inr ⟨0, by omega⟩
      else Sum.inl (eE ⟨w, Finset.mem_erase.mpr ⟨hwu, hwA⟩⟩)
    else
      if hwv : w = v₀ then Sum.inr ⟨1, by omega⟩
      else Sum.inr ⟨(eO ⟨w, Finset.mem_erase.mpr ⟨hwv, (hmem w).resolve_left hwA⟩⟩).1 + 2, by
        have := (eO ⟨w, Finset.mem_erase.mpr ⟨hwv, (hmem w).resolve_left hwA⟩⟩).2
        omega⟩
  have hv₀_notA : v₀ ∉ A := Finset.disjoint_right.mp hdisj hv₀
  have hf_u₀ : f u₀ = Sum.inr ⟨0, by omega⟩ := by simp only [f, hu₀, ↓reduceDIte]
  have hf_v₀ : f v₀ = Sum.inr ⟨1, by omega⟩ := by simp only [f, hv₀_notA, ↓reduceDIte]
  have hf_E' : ∀ x (hxA : x ∈ A) (hxu : x ≠ u₀),
      f x = Sum.inl (eE ⟨x, Finset.mem_erase.mpr ⟨hxu, hxA⟩⟩) :=
    fun x hxA hxu ↦ by simp only [f, hxA, hxu, ↓reduceDIte]
  have hf_O' : ∀ x (hxA : x ∉ A) (hxv : x ≠ v₀),
      f x = Sum.inr ⟨(eO ⟨x, Finset.mem_erase.mpr ⟨hxv, (hmem x).resolve_left hxA⟩⟩).1 + 2, by
        have := (eO ⟨x, Finset.mem_erase.mpr ⟨hxv, (hmem x).resolve_left hxA⟩⟩).2; omega⟩ :=
    fun x hxA hxv ↦ by simp only [f, hxA, hxv, ↓reduceDIte]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · by_cases hxu : x = u₀ <;> by_cases hyu : y = u₀
      · exact hxu.trans hyu.symm
      · rw [hxu, hf_u₀, hf_E' y hyA hyu] at hxy; exact nomatch hxy
      · rw [hyu, hf_E' x hxA hxu, hf_u₀] at hxy; exact nomatch hxy
      · rw [hf_E' x hxA hxu, hf_E' y hyA hyu] at hxy
        exact congrArg Subtype.val (eE.injective (Sum.inl.inj hxy))
    · by_cases hxu : x = u₀
      · by_cases hyv : y = v₀
        · rw [hxu, hyv, hf_u₀, hf_v₀] at hxy
          exact absurd (congrArg Fin.val (Sum.inr.inj hxy)) (by dsimp only; omega)
        · rw [hxu, hf_u₀, hf_O' y hyA hyv] at hxy
          have hv := congrArg Fin.val (Sum.inr.inj hxy)
          dsimp only at hv; omega
      · rw [hf_E' x hxA hxu] at hxy
        by_cases hyv : y = v₀
        · rw [hyv, hf_v₀] at hxy; exact nomatch hxy
        · rw [hf_O' y hyA hyv] at hxy; exact nomatch hxy
    · by_cases hyu : y = u₀
      · by_cases hxv : x = v₀
        · rw [hxv, hyu, hf_v₀, hf_u₀] at hxy
          exact absurd (congrArg Fin.val (Sum.inr.inj hxy)) (by dsimp only; omega)
        · rw [hyu, hf_O' x hxA hxv, hf_u₀] at hxy
          have hv := congrArg Fin.val (Sum.inr.inj hxy)
          dsimp only at hv; omega
      · rw [hf_E' y hyA hyu] at hxy
        by_cases hxv : x = v₀
        · rw [hxv, hf_v₀] at hxy; exact nomatch hxy
        · rw [hf_O' x hxA hxv] at hxy; exact nomatch hxy
    · by_cases hxv : x = v₀ <;> by_cases hyv : y = v₀
      · exact hxv.trans hyv.symm
      · rw [hxv, hf_v₀, hf_O' y hyA hyv] at hxy
        have hv := congrArg Fin.val (Sum.inr.inj hxy)
        dsimp only at hv; omega
      · rw [hyv, hf_O' x hxA hxv, hf_v₀] at hxy
        have hv := congrArg Fin.val (Sum.inr.inj hxy)
        dsimp only at hv; omega
      · rw [hf_O' x hxA hxv, hf_O' y hyA hyv] at hxy
        have hv := congrArg Fin.val (Sum.inr.inj hxy)
        dsimp only at hv
        have hEq : eO ⟨x, Finset.mem_erase.mpr ⟨hxv, (hmem x).resolve_left hxA⟩⟩ =
            eO ⟨y, Finset.mem_erase.mpr ⟨hyv, (hmem y).resolve_left hyA⟩⟩ :=
          Fin.ext (by omega)
        exact congrArg Subtype.val (eO.injective hEq)
  have hmap_side : ∀ {x y}, x ∈ A → y ∈ B → H.Adj x y → (snkPlusGraph n κ).Adj (f x) (f y) := by
    intro x y hxA hyB hxy
    have hy_notA : y ∉ A := Finset.disjoint_right.mp hdisj hyB
    by_cases hxu : x = u₀
    · have hyv : y = v₀ := honly y (hxu ▸ hxy)
      rw [hxu, hyv, hf_u₀, hf_v₀]
      simp
    · rw [hf_E' x hxA hxu]
      by_cases hyv : y = v₀
      · rw [hyv, hf_v₀]; simp
      · rw [hf_O' y hy_notA hyv]; simp
  refine ⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩
  rcases hBip.mem_of_adj hxy with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
  · exact hmap_side hxA hyB hxy
  · exact (hmap_side hyA hxB hxy.symm).symm

/-- Deleting at least one non-central edge (and at most one per constituent cycle) from
`intersectingEvenCycle k` (`∀ i, 2 ≤ k i`) produces a graph that embeds into
`snkPlusGraph n (kappaVal k)` whenever `2 * kappaVal k + t + 1 ≤ n`. -/
theorem iecDeleteNoncenterEdges_isContained_snkPlusGraph {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) {del : ∀ i : Fin t, Option (Fin (2 * k i - 2))}
    (hdel : ∃ i₀, (del i₀).isSome) {n : ℕ} (hn : 2 * kappaVal k + t + 1 ≤ n) :
    iecDeleteNoncenterEdges k del ⊑ snkPlusGraph n (kappaVal k) := by
  let H := iecDeleteNoncenterEdges k del
  obtain ⟨i₀, hi₀⟩ := hdel
  obtain ⟨r, hdi₀⟩ := Option.isSome_iff_exists.mp hi₀
  have hk₀ : 2 ≤ k i₀ := hk i₀
  have hr_lt : r.1 < 2 * k i₀ - 2 := r.2
  have hex_pair : ∃ u₀ v₀ : Option (Σ i : Fin t, Fin (2 * k i - 1)),
      u₀ ∈ iecEvenPart k ∧ v₀ ∈ iecOddPart k ∧ ∀ b, H.Adj u₀ b → b = v₀ := by
    by_cases hpar : r.1 % 2 = 1
    · let u₀ : Option (Σ i : Fin t, Fin (2 * k i - 1)) := some ⟨i₀, ⟨r.1, by omega⟩⟩
      let v₀ : Option (Σ i : Fin t, Fin (2 * k i - 1)) := some ⟨i₀, ⟨r.1 - 1, by omega⟩⟩
      refine ⟨u₀, v₀, by simp [u₀, hpar],
        by simp only [v₀, mem_iecOddPart]; omega, fun b hb ↦ ?_⟩
      cases b with
      | none =>
        rw [iecDeleteNoncenterEdges_adj_some_none] at hb
        dsimp only at hb
        omega
      | some q =>
        rcases q with ⟨i', j'⟩
        rw [iecDeleteNoncenterEdges_adj_some_some] at hb
        rcases hb with ⟨hi', _, hj', hnot⟩
        subst hi'
        dsimp only at hj' hnot
        rw [hdi₀, Option.map_some, ne_eq, Option.some.injEq] at hnot
        exact congrArg some (congrArg (Sigma.mk i₀) (Fin.ext (by dsimp only; omega)))
    · let u₀ : Option (Σ i : Fin t, Fin (2 * k i - 1)) := some ⟨i₀, ⟨r.1 + 1, by omega⟩⟩
      let v₀ : Option (Σ i : Fin t, Fin (2 * k i - 1)) := some ⟨i₀, ⟨r.1 + 2, by omega⟩⟩
      refine ⟨u₀, v₀, by simp only [u₀, mem_iecEvenPart]; omega,
        by simp only [v₀, mem_iecOddPart]; omega, fun b hb ↦ ?_⟩
      cases b with
      | none =>
        rw [iecDeleteNoncenterEdges_adj_some_none] at hb
        dsimp only at hb
        omega
      | some q =>
        rcases q with ⟨i', j'⟩
        rw [iecDeleteNoncenterEdges_adj_some_some] at hb
        rcases hb with ⟨hi', _, hj', hnot⟩
        subst hi'
        dsimp only at hj' hnot
        rw [hdi₀, Option.map_some, ne_eq, Option.some.injEq] at hnot
        exact congrArg some (congrArg (Sigma.mk i₀) (Fin.ext (by dsimp only; omega)))
  obtain ⟨u₀, v₀, hu₀, hv₀, honly⟩ := hex_pair
  have hbip := isBipartiteWith_iecDeleteNoncenterEdges k del
  exact isContained_snkPlusGraph_of_isBipartiteWith_leaf hbip.1 hbip.2 hu₀ hv₀ honly
    (card_iecEvenPart hk) (by rw [card_iecEvenPart hk, card_iecOddPart hk]; omega)

/-- Deleting at least one non-central edge (and at most one per constituent cycle) from
`intersectingEvenCycle k` (`∀ i, 2 ≤ k i`) produces a graph that embeds into
`fnkGraph n (kappaVal k)` whenever `2 * kappaVal k + t + 1 ≤ n`. -/
theorem iecDeleteNoncenterEdges_isContained_fnkGraph {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) {del : ∀ i : Fin t, Option (Fin (2 * k i - 2))}
    (hdel : ∃ i₀, (del i₀).isSome) {n : ℕ} (hn : 2 * kappaVal k + t + 1 ≤ n) :
    iecDeleteNoncenterEdges k del ⊑ fnkGraph n (kappaVal k) :=
  (iecDeleteNoncenterEdges_isContained_snkPlusGraph hk hdel hn).trans
    ⟨Hom.ofLE (snkPlusGraph_le_fnkGraph n (kappaVal k)), Function.injective_id⟩

/-- For `1 ≤ t` and `∀ i, 2 ≤ k i`, `iecDeleteNoncenterEdges k del` is absent from
`snkGraph n (kappaVal k)` for every `n : ℕ`. -/
theorem free_iecDeleteNoncenterEdges_snkGraph {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (del : ∀ i : Fin t, Option (Fin (2 * k i - 2))) (n : ℕ) :
    (iecDeleteNoncenterEdges k del).Free (snkGraph n (kappaVal k)) := by
  have hbip := isBipartiteWith_iecDeleteNoncenterEdges k del
  exact free_snkGraph_of_connected_isContained_iec_min_part ht hk
    (connected_iecDeleteNoncenterEdges hk del)
    (iecDeleteNoncenterEdges_isContained_intersectingEvenCycle k del)
    ⟨iecEvenPart k, iecOddPart k, hbip.1, hbip.2,
      min_card_bipartition_iecDeleteNoncenterEdges ht hk del _ _ hbip.1 hbip.2⟩
    n

/-- For `1 ≤ t`, `fnkGraph n t` is `(intersectingEvenCycle (fun _ : Fin t ↦ 2))`-free for every
`n : ℕ`. -/
theorem free_intersectingEvenCycle_fnkGraph_const_two (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (intersectingEvenCycle (fun _ : Fin t ↦ 2)).Free (fnkGraph n t) := by
  classical
  rintro ⟨f⟩
  let k : Fin t → ℕ := fun _ ↦ 2
  let H := intersectingEvenCycle k
  let S : Finset (Option (Σ i : Fin t, Fin (2 * k i - 1))) :=
    Finset.univ.filter fun u ↦ (f u).isLeft
  have hS_card : #S ≤ t := card_filter_isLeft_le f f.injective
  let toR : ∀ u ∉ S, Fin (n - t) := fun u hu ↦ match hf : f u with
    | .inl _ => False.elim (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hf]⟩))
    | .inr b => b
  have htoR_eq : ∀ u hu, f u = .inr (toR u hu) := fun u hu ↦ by
    dsimp only [toR]
    split
    · rename_i a hf
      exact False.elim (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hf]⟩))
    · rename_i b hf; exact hf
  have hno_two : ∀ {u v₁ v₂}, u ∉ S → v₁ ∉ S → v₂ ∉ S → v₁ ≠ v₂ →
      H.Adj u v₁ → H.Adj u v₂ → False := by
    intro u v₁ v₂ hu hv₁ hv₂ hne hadj₁ hadj₂
    have ha₁ : (fnkGraph n t).Adj (f u) (f v₁) := f.toHom.map_adj hadj₁
    have ha₂ : (fnkGraph n t).Adj (f u) (f v₂) := f.toHom.map_adj hadj₂
    change (fnkGraph n t).Adj (f u) (f v₁) at ha₁
    change (fnkGraph n t).Adj (f u) (f v₂) at ha₂
    rw [htoR_eq u hu, htoR_eq v₁ hv₁] at ha₁
    rw [htoR_eq u hu, htoR_eq v₂ hv₂] at ha₂
    have hneR : toR v₁ hv₁ ≠ toR v₂ hv₂ := fun h ↦ hne (f.injective
      ((htoR_eq v₁ hv₁).trans (congrArg Sum.inr h) |>.trans (htoR_eq v₂ hv₂).symm))
    have hsub : ({toR v₁ hv₁, toR v₂ hv₂} : Finset (Fin (n - t))) ⊆
        (maxMatchingGraph (n - t)).neighborFinset (toR u hu) := by
      intro x hx
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha₁
      · rw [Finset.mem_singleton.mp hx]; exact ha₂
    have hle : #({toR v₁ hv₁, toR v₂ hv₂} : Finset (Fin (n - t))) ≤ 1 :=
      (Finset.card_le_card hsub).trans (by
        rw [card_neighborFinset_eq_degree]
        exact degree_maxMatchingGraph_le_one (n - t) (toR u hu))
    rw [Finset.card_pair hneR] at hle
    omega
  by_cases hnone : none ∈ S
  · have h_all_hit : ∀ i : Fin t, ∃ j : Fin (2 * k i - 1), some ⟨i, j⟩ ∈ S := by
      intro i
      by_contra! hno
      have hadj0 : H.Adj (some ⟨i, ⟨1, by simp [k]⟩⟩) (some ⟨i, ⟨0, by simp [k]⟩⟩) := by
        simp [H, k]
      have hadj2 : H.Adj (some ⟨i, ⟨1, by simp [k]⟩⟩) (some ⟨i, ⟨2, by simp [k]⟩⟩) := by
        simp [H, k]
      exact hno_two (hno ⟨1, by simp [k]⟩) (hno ⟨0, by simp [k]⟩) (hno ⟨2, by simp [k]⟩)
        (fun h ↦ by
          have hv := congrArg (Option.map fun p : Σ i' : Fin t, Fin (2 * k i' - 1) ↦ p.2.1) h
          simp at hv)
        hadj0 hadj2
    let g : Fin t → Option (Σ i : Fin t, Fin (2 * k i - 1)) :=
      fun i ↦ some ⟨i, (h_all_hit i).choose⟩
    have hg_inj : Function.Injective g := fun i₁ i₂ hEq ↦ by
      simp only [g, Option.some.injEq, Sigma.mk.injEq] at hEq
      exact hEq.1
    have hsub : (Finset.univ : Finset (Fin t)).image g ⊆ S.erase none := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨by simp [g], (h_all_hit i).choose_spec⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem hnone] at hle
    omega
  · let E_ends : Finset (Option (Σ i : Fin t, Fin (2 * k i - 1))) :=
      (Finset.univ : Finset (Fin t × Bool)).image fun ⟨i, b⟩ ↦
        some ⟨i, ⟨if b then 0 else 2, by simp [k]; cases b <;> simp⟩⟩
    have hE_card : #E_ends = 2 * t := by
      rw [Finset.card_image_of_injective _ (fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq ↦ by
        simp only [Option.some.injEq, Sigma.mk.injEq] at hEq
        rcases hEq with ⟨rfl, hEq⟩
        have hval := congrArg Fin.val (eq_of_heq hEq)
        cases b₁ <;> cases b₂ <;> simp_all),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    have hE_adj : ∀ u ∈ E_ends, H.Adj none u := by
      intro u hu
      obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hu
      cases b <;> simp [H, k]
    have h_notS : #(E_ends \ S) ≤ 1 := by
      refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
      rw [Finset.mem_sdiff] at hv₁ hv₂
      by_contra hne
      exact hno_two hnone hv₁.2 hv₂.2 hne (hE_adj v₁ hv₁.1) (hE_adj v₂ hv₂.1)
    have hsub_diff := Finset.card_le_card_sdiff_add_card (s := E_ends) (t := S)
    have hle_inter : #(E_ends ∩ S) ≤ #S := Finset.card_le_card Finset.inter_subset_right
    have hpart := Finset.card_sdiff_add_card_inter E_ends S
    have ht1 : t = 1 := by omega
    subst ht1
    have hS_eq : #S = 1 := by omega
    have hS_sub : S ⊆ E_ends := by
      by_contra hnot
      rw [Finset.not_subset] at hnot
      obtain ⟨u, huS, huE⟩ := hnot
      have hdisj_one : Disjoint E_ends S := by
        rcases Finset.card_eq_one.mp hS_eq with ⟨s₀, hs₀⟩
        rw [hs₀] at huS ⊢
        rw [Finset.mem_singleton] at huS
        exact Finset.disjoint_singleton_right.mpr (huS ▸ huE)
      rw [Finset.sdiff_eq_self_of_disjoint hdisj_one, hE_card] at h_notS
      omega
    have hmid : some ⟨0, ⟨1, by simp [k]⟩⟩ ∉ S := fun h ↦ by
      have hm := hS_sub h
      simp only [E_ends, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
        Bool.exists_bool, Option.some.injEq, Sigma.mk.injEq] at hm
      rcases hm with ⟨i, ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ <;>
        have := congrArg Fin.val (eq_of_heq hEq) <;> simp at this
    have h_rem : 1 ≤ #(E_ends \ S) := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h_rem
    obtain ⟨hwE, hwS⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨⟨i, b⟩, _, hw_eq⟩ := Finset.mem_image.mp hwE
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hadj_w_mid : H.Adj w (some ⟨0, ⟨1, by simp [k]⟩⟩) := by
      rw [← hw_eq]
      cases b <;> simp [H, k]
    have hne_none_mid : none ≠ (some ⟨0, ⟨1, by simp [k]⟩⟩ :
        Option (Σ i : Fin 1, Fin (2 * k i - 1))) := by simp
    exact hno_two hwS hnone hmid hne_none_mid (hE_adj w hwE).symm hadj_w_mid

/-- `fnkGraph n 1` is `C_4`-free for every `n : ℕ`. -/
theorem free_cycleGraph_four_fnkGraph_one (n : ℕ) : (cycleGraph 4).Free (fnkGraph n 1) := by
  let f : Option (Σ _ : Fin 1, Fin (2 * 2 - 1)) → Fin 4
    | none => 0
    | some ⟨_, j⟩ => ⟨j.1 + 1, by have := j.2; omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases a with _ | ⟨i₁, j₁⟩ <;> rcases b with _ | ⟨i₂, j₂⟩
    · rfl
    · simp only [f, Fin.ext_iff] at hab; omega
    · simp only [f, Fin.ext_iff] at hab; omega
    · have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
      subst hi
      simp only [f, Fin.ext_iff] at hab
      exact congrArg some (congrArg (Sigma.mk i₁) (Fin.ext (by omega)))
  have hcopy : intersectingEvenCycle (fun _ : Fin 1 ↦ 2) ⊑ cycleGraph 4 := by
    refine ⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩
    rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
    · exact False.elim huv
    · rw [intersectingEvenCycle_adj_none_some] at huv
      rcases huv.2 with h0 | h2
      · have hj : j₂ = 0 := Fin.ext h0; subst hj; simp only [f]; decide
      · have hj : j₂ = 2 := Fin.ext (by dsimp; omega); subst hj; simp only [f]; decide
    · rw [intersectingEvenCycle_adj_some_none] at huv
      rcases huv.2 with h0 | h2
      · have hj : j₁ = 0 := Fin.ext h0; subst hj; simp only [f]; decide
      · have hj : j₁ = 2 := Fin.ext (by dsimp; omega); subst hj; simp only [f]; decide
    · rw [intersectingEvenCycle_adj_some_some] at huv
      rcases huv with ⟨_, _, h1 | h1⟩ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        (dsimp at h1; try omega) <;> simp only [f] <;> decide
  exact fun h ↦ free_intersectingEvenCycle_fnkGraph_const_two n (le_refl 1) (hcopy.trans h)

end ContainmentAndFreeness

/-! ### 2. Bipartite Path Slicing and Neighborhood Edge Bounds -/

section PathSlicingAndNeighborhoodBounds

private lemma exists_subwalk_endpoints_in_left_aux {V : Type*} {H : SimpleGraph V} {U : Finset V}
    (hleft : ∀ a b, H.Adj a b → a ∈ U ∨ b ∈ U) {m : ℕ} (hm : 1 ≤ m) {u v : V}
    (q : H.Walk u v) (hq_len : q.length = 4 * m - 1) (hu : u ∈ U) :
    ∃ (s : ℕ), s + 2 * m ≤ q.length ∧ q.getVert s ∈ U ∧ q.getVert (s + 2 * m) ∈ U := by
  by_contra! hno
  have hstep : ∀ j < 2 * m, q.getVert j ∈ U → q.getVert (j + 2 * m) ∉ U :=
    fun j hj hju ↦ hno j (by omega) hju
  have hind : ∀ r ≤ m, q.getVert (2 * r) ∈ U := by
    intro r
    induction r with
    | zero => intro _; simpa using hu
    | succ r ih =>
      intro hr
      have hr2 : 2 * r < 2 * m := by omega
      have h2r_in : q.getVert (2 * r) ∈ U := ih (by omega)
      have h2rm_not : q.getVert (2 * r + 2 * m) ∉ U := hstep (2 * r) hr2 h2r_in
      have hadj1 : H.Adj (q.getVert (2 * r + 2 * m)) (q.getVert (2 * r + 2 * m + 1)) :=
        q.adj_getVert_succ (by omega)
      have h2rm1_in : q.getVert (2 * r + 2 * m + 1) ∈ U :=
        (hleft _ _ hadj1).resolve_left h2rm_not
      have h2r1_not : q.getVert (2 * r + 1) ∉ U := by
        have := hstep (2 * r + 1) (by omega)
        intro hmem
        exact this hmem
          (by rw [show 2 * r + 1 + 2 * m = 2 * r + 2 * m + 1 by omega]; exact h2rm1_in)
      have hadj2 : H.Adj (q.getVert (2 * r + 1)) (q.getVert (2 * (r + 1))) := by
        simpa [show 2 * (r + 1) = (2 * r + 1) + 1 by omega] using q.adj_getVert_succ (by omega)
      exact (hleft _ _ hadj2).resolve_left h2r1_not
  have hm_in := hind m le_rfl
  exact hstep 0 (by omega) (by simpa using hu) (by simpa using hm_in)

private lemma exists_subwalk_endpoints_in_left {V : Type*} {H : SimpleGraph V} {U : Finset V}
    (hleft : ∀ a b, H.Adj a b → a ∈ U ∨ b ∈ U) {m : ℕ} (hm : 1 ≤ m) {u v : V}
    {p : H.Walk u v} (hp_path : p.IsPath) (hp_len : p.length = 4 * m) :
    ∃ (a b : V) (q : H.Walk a b), q.IsPath ∧ q.length = 2 * m ∧ a ∈ U ∧ b ∈ U ∧
      q.support ⊆ p.support := by
  have hstart : p.getVert 0 ∈ U ∨ p.getVert 1 ∈ U := by
    by_cases h0 : p.getVert 0 ∈ U
    · exact Or.inl h0
    · exact Or.inr ((hleft _ _ (p.adj_getVert_succ (by omega))).resolve_left h0)
  rcases hstart with h0 | h1
  · let q₀ := p.take (4 * m - 1)
    have hq₀_len : q₀.length = 4 * m - 1 := by simp [q₀, hp_len]
    obtain ⟨s, hs_le, hsa, hsb⟩ := exists_subwalk_endpoints_in_left_aux hleft hm q₀ hq₀_len
      (by simpa [q₀] using h0)
    let q := (q₀.drop s).take (2 * m)
    have hq_path : q.IsPath := ((hp_path.take (4 * m - 1)).drop s).take (2 * m)
    have hq_len : q.length = 2 * m := by
      simp [q, hq₀_len]; omega
    have hq_sub : q.support ⊆ p.support :=
      ((SimpleGraph.Walk.isSubwalk_take _ _).trans
        ((SimpleGraph.Walk.isSubwalk_drop _ _).trans
          (SimpleGraph.Walk.isSubwalk_take _ _))).support_subset
    have ha : q₀.getVert s ∈ U := hsa
    have hb : (q₀.drop s).getVert (2 * m) ∈ U := by simpa [Walk.drop_getVert] using hsb
    exact ⟨_, _, q, hq_path, hq_len, ha, hb, hq_sub⟩
  · let q₀ := p.drop 1
    have hq₀_len : q₀.length = 4 * m - 1 := by simp [q₀, hp_len]
    obtain ⟨s, hs_le, hsa, hsb⟩ := exists_subwalk_endpoints_in_left_aux hleft hm q₀ hq₀_len
      (by simpa [q₀] using h1)
    let q := (q₀.drop s).take (2 * m)
    have hq_path : q.IsPath := ((hp_path.drop 1).drop s).take (2 * m)
    have hq_len : q.length = 2 * m := by
      simp [q, hq₀_len]; omega
    have hq_sub : q.support ⊆ p.support :=
      ((SimpleGraph.Walk.isSubwalk_take _ _).trans
        ((SimpleGraph.Walk.isSubwalk_drop _ _).trans
          (SimpleGraph.Walk.isSubwalk_drop _ _))).support_subset
    have ha : q₀.getVert s ∈ U := hsa
    have hb : (q₀.drop s).getVert (2 * m) ∈ U := by simpa [Walk.drop_getVert] using hsb
    exact ⟨_, _, q, hq_path, hq_len, ha, hb, hq_sub⟩

/-- If every edge of `H` has at least one endpoint in `U` and `pathGraph (4 * kappaVal k + t) ⊑ H`
(`1 ≤ t`, `∀ i, 2 ≤ k i`), then `H` contains `t` pairwise vertex-disjoint simple path walks of
lengths `2 * (k i - 1)` with both endpoints in `U`. -/
theorem exists_disjoint_paths_of_bipartite_plus_left {V : Type*}
    {H : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    {U : Finset V} (hleft : ∀ a b, H.Adj a b → a ∈ U ∨ b ∈ U)
    (hpath : pathGraph (4 * kappaVal k + t) ⊑ H) :
    ∃ (a b : Fin t → V) (p : ∀ i, H.Walk (a i) (b i)),
      (∀ i, (p i).IsPath) ∧ (∀ i, (p i).length = 2 * (k i - 1)) ∧
      (∀ i, a i ∈ U) ∧ (∀ i, b i ∈ U) ∧
      Pairwise fun i₁ i₂ ↦ List.Disjoint (p i₁).support (p i₂).support := by
  have hr : 1 ≤ 4 * kappaVal k + t := by omega
  obtain ⟨u, v, P, hP_path, hP_len⟩ := (pathGraph_isContained_iff hr).mp hpath
  let off : Fin t → ℕ := fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), (4 * (k j - 1) + 1)
  have hoff_end : ∀ i : Fin t, off i + 4 * (k i - 1) ≤ P.length := by
    intro i
    have hsplit : off i + (4 * (k i - 1) + 1) ≤ ∑ j : Fin t, (4 * (k j - 1) + 1) := by
      have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
      have hnot : i ∉ Finset.univ.filter (· < i) := by simp
      calc off i + (4 * (k i - 1) + 1)
          = ∑ j ∈ insert i (Finset.univ.filter (· < i)), (4 * (k j - 1) + 1) := by
            rw [Finset.sum_insert hnot, add_comm]
        _ ≤ ∑ j : Fin t, (4 * (k j - 1) + 1) := Finset.sum_le_sum_of_subset hsub
    have hsum_eq : ∑ j : Fin t, (4 * (k j - 1) + 1) = 4 * kappaVal k + t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, kappaVal_def, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hoff_lt : ∀ {i₁ i₂ : Fin t}, i₁ < i₂ →
      off i₁ + 4 * (k i₁ - 1) < off i₂ := by
    intro i₁ i₂ hlt
    have hsub : insert i₁ (Finset.univ.filter (· < i₁)) ⊆ Finset.univ.filter (· < i₂) := by
      intro j hj
      rw [Finset.mem_insert, Finset.mem_filter] at hj
      rcases hj with rfl | ⟨_, hji⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.trans hlt⟩
    have hnot : i₁ ∉ Finset.univ.filter (· < i₁) := by simp
    calc off i₁ + 4 * (k i₁ - 1)
        < off i₁ + (4 * (k i₁ - 1) + 1) := Nat.lt_succ_self _
      _ = ∑ j ∈ insert i₁ (Finset.univ.filter (· < i₁)), (4 * (k j - 1) + 1) := by
          rw [Finset.sum_insert hnot, add_comm]
      _ ≤ off i₂ := Finset.sum_le_sum_of_subset hsub
  have hex : ∀ i : Fin t, ∃ (a b : V) (q : H.Walk a b), q.IsPath ∧ q.length = 2 * (k i - 1) ∧
      a ∈ U ∧ b ∈ U ∧ q.support ⊆ ((P.drop (off i)).take (4 * (k i - 1))).support := by
    intro i
    let subP := (P.drop (off i)).take (4 * (k i - 1))
    have hsub_path : subP.IsPath := (hP_path.drop (off i)).take (4 * (k i - 1))
    have hsub_len : subP.length = 4 * (k i - 1) := by
      simp only [subP, Walk.take_length, Walk.drop_length]
      have := hoff_end i
      omega
    exact exists_subwalk_endpoints_in_left hleft (by have := hk i; omega) hsub_path hsub_len
  refine ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.choose,
    fun i ↦ (hex i).choose_spec.choose_spec.choose,
    fun i ↦ (hex i).choose_spec.choose_spec.choose_spec.1,
    fun i ↦ (hex i).choose_spec.choose_spec.choose_spec.2.1,
    fun i ↦ (hex i).choose_spec.choose_spec.choose_spec.2.2.1,
    fun i ↦ (hex i).choose_spec.choose_spec.choose_spec.2.2.2.1, ?_⟩
  intro i₁ i₂ hne x hx₁ hx₂
  have hs₁ := (hex i₁).choose_spec.choose_spec.choose_spec.2.2.2.2 hx₁
  have hs₂ := (hex i₂).choose_spec.choose_spec.choose_spec.2.2.2.2 hx₂
  have hmem_range : ∀ (i : Fin t),
      x ∈ ((P.drop (off i)).take (4 * (k i - 1))).support →
      ∃ m ≤ 4 * (k i - 1), P.getVert (off i + m) = x := by
    intro i hx
    obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rw [Walk.take_length, Walk.drop_length] at hm_le
    rw [Walk.take_getVert, Walk.drop_getVert] at hm_eq
    have hm1 : min (4 * (k i - 1)) m ≤ 4 * (k i - 1) := min_le_left _ _
    exact ⟨min (4 * (k i - 1)) m, hm1, hm_eq⟩
  obtain ⟨m₁, hm₁_le, hm₁_eq⟩ := hmem_range i₁ hs₁
  obtain ⟨m₂, hm₂_le, hm₂_eq⟩ := hmem_range i₂ hs₂
  have hi₁_le : off i₁ + m₁ ≤ P.length := by have := hoff_end i₁; omega
  have hi₂_le : off i₂ + m₂ ≤ P.length := by have := hoff_end i₂; omega
  have hidx_eq := hP_path.getVert_injOn hi₁_le hi₂_le (hm₁_eq.trans hm₂_eq.symm)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hoff_lt hlt; omega
  · have := hoff_lt hlt; omega

private lemma card_edgeFinset_sup_between {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U W : Finset V} (hdisj : Disjoint U W) :
    ((G.induce (U : Set V)).spanningCoe ⊔ G.between (U : Set V) (W : Set V)).edgeFinset.card =
      (G.induce (U : Set V)).edgeFinset.card +
        (G.between (U : Set V) (W : Set V)).edgeFinset.card := by
  classical
  have himg_ind : (G.induce (U : Set V)).spanningCoe.edgeFinset.card =
      (G.induce (U : Set V)).edgeFinset.card := by
    refine (Finset.card_bij (fun e _ ↦ e.map Subtype.val)
      (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
      (fun e he ↦ ?_)).symm
    · rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      simp only [mem_edgeFinset, mem_edgeSet, comap_adj, Function.Embedding.coe_subtype] at he
      simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet, map_adj, comap_adj,
        Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨a, ha, b, hb, he, rfl, rfl⟩
    · rcases e with ⟨a, b⟩
      simp only [mem_edgeFinset, mem_edgeSet, map_adj, comap_adj, Function.Embedding.coe_subtype,
        Subtype.exists] at he
      obtain ⟨a', ha', b', hb', hab, rfl, rfl⟩ := he
      exact ⟨s(⟨a', ha'⟩, ⟨b', hb'⟩), by simpa [mem_edgeFinset] using hab, rfl⟩
  have hdisj_e : Disjoint (G.induce (U : Set V)).spanningCoe.edgeFinset
      (G.between (U : Set V) (W : Set V)).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases e with ⟨a, b⟩
    simp only [mem_edgeFinset, mem_edgeSet, map_adj, comap_adj, Function.Embedding.coe_subtype,
      Subtype.exists, between_adj, mem_coe] at he₁ he₂
    obtain ⟨_, haU, _, hbU, _, rfl, rfl⟩ := he₁
    rcases he₂.2 with ⟨_, hbW⟩ | ⟨haW, _⟩
    · exact Finset.disjoint_left.mp hdisj hbU hbW
    · exact Finset.disjoint_left.mp hdisj haU haW
  have hunion : ((G.induce (U : Set V)).spanningCoe ⊔
      G.between (U : Set V) (W : Set V)).edgeFinset =
      (G.induce (U : Set V)).spanningCoe.edgeFinset ∪
        (G.between (U : Set V) (W : Set V)).edgeFinset := by
    ext e; rcases e with ⟨a, b⟩; simp [mem_edgeFinset]
  rw [hunion, Finset.card_union_of_disjoint hdisj_e, himg_ind]

/-- For disjoint vertex subsets `U, W` of `G`, if
`2 * (e(U) + e(U, W)) > (4 * κ + t - 2) * |V|`, then `G` contains `t` pairwise vertex-disjoint
simple path walks of lengths `2 * (k i - 1)` with both endpoints in `U`. -/
theorem exists_disjoint_paths_of_bipartite_edges_gt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) {U W : Finset V} (hdisj : Disjoint U W)
    [DecidableRel (G.between (U : Set V) (W : Set V)).Adj]
    (hedges : (4 * kappaVal k + t - 2) * Fintype.card V <
      2 * ((G.induce (U : Set V)).edgeFinset.card +
        (G.between (U : Set V) (W : Set V)).edgeFinset.card)) :
    ∃ (a b : Fin t → V) (p : ∀ i, G.Walk (a i) (b i)),
      (∀ i, (p i).IsPath) ∧ (∀ i, (p i).length = 2 * (k i - 1)) ∧
      (∀ i, a i ∈ U) ∧ (∀ i, b i ∈ U) ∧
      Pairwise fun i₁ i₂ ↦ List.Disjoint (p i₁).support (p i₂).support := by
  classical
  let H : SimpleGraph V := (G.induce (U : Set V)).spanningCoe ⊔ G.between (U : Set V) (W : Set V)
  have hHG : H ≤ G := sup_le (G.spanningCoe_induce_le _) between_le
  have hleft : ∀ a b, H.Adj a b → a ∈ U ∨ b ∈ U := by
    intro a b hab
    rw [sup_adj, map_adj, between_adj] at hab
    rcases hab with ⟨⟨a', ha'⟩, _, _, rfl, rfl⟩ | ⟨_, ⟨ha, _⟩ | ⟨_, hb⟩⟩
    · exact Or.inl ha'
    · exact Or.inl ha
    · exact Or.inr hb
  have hcard_H : H.edgeFinset.card =
      (G.induce (U : Set V)).edgeFinset.card +
        (G.between (U : Set V) (W : Set V)).edgeFinset.card := by
    convert card_edgeFinset_sup_between G hdisj
  have hnot_free : ¬ (pathGraph (4 * kappaVal k + t)).Free H := by
    intro hfree
    have hκ : 1 ≤ kappaVal k := le_trans ht (le_kappaVal_of_two_le hk)
    have hle := two_mul_card_edgeFinset_le_of_free_pathGraph (G := H)
      (by omega : 2 ≤ 4 * kappaVal k + t) hfree
    rw [hcard_H] at hle
    exact (by omega : False)
  rw [Free, not_not] at hnot_free
  obtain ⟨a, b, p, hp_path, hp_len, ha, hb, hp_disj⟩ :=
    exists_disjoint_paths_of_bipartite_plus_left ht hk hleft hnot_free
  refine ⟨a, b, fun i ↦ (p i).map (Hom.ofLE hHG),
    fun i ↦ (hp_path i).map Function.injective_id,
    fun i ↦ by simpa using hp_len i, ha, hb, fun i₁ i₂ hne x hx₁ hx₂ ↦ ?_⟩
  simp only [Walk.support_map] at hx₁ hx₂
  exact hp_disj hne (by simpa using hx₁) (by simpa using hx₂)

/-- For disjoint vertex subsets `U, W` of `G`, if
`2 * (2 * e(U) + e(U, W)) > (4 * κ + t - 2) * (|U| + |V|)`, then `G` contains `t` pairwise
vertex-disjoint simple path walks of lengths `2 * (k i - 1)` with both endpoints in `U`. -/
theorem exists_disjoint_paths_of_bipartite_two_mul_edges_gt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) {U W : Finset V} (hdisj : Disjoint U W)
    [DecidableRel (G.between (U : Set V) (W : Set V)).Adj]
    (hedges : (4 * kappaVal k + t - 2) * (#U + Fintype.card V) <
      2 * (2 * (G.induce (U : Set V)).edgeFinset.card +
        (G.between (U : Set V) (W : Set V)).edgeFinset.card)) :
    ∃ (a b : Fin t → V) (p : ∀ i, G.Walk (a i) (b i)),
      (∀ i, (p i).IsPath) ∧ (∀ i, (p i).length = 2 * (k i - 1)) ∧
      (∀ i, a i ∈ U) ∧ (∀ i, b i ∈ U) ∧
      Pairwise fun i₁ i₂ ↦ List.Disjoint (p i₁).support (p i₂).support := by
  classical
  by_cases hU : (4 * kappaVal k + t - 2) * #U < 2 * (G.induce (U : Set V)).edgeFinset.card
  · have hnot_free : ¬ (pathGraph (4 * kappaVal k + t)).Free (G.induce (U : Set V)) := by
      intro hfree
      have hκ : 1 ≤ kappaVal k := le_trans ht (le_kappaVal_of_two_le hk)
      have hle := two_mul_card_edgeFinset_le_of_free_pathGraph
        (by omega : 2 ≤ 4 * kappaVal k + t) hfree
      have hcardU : Fintype.card (U : Set V) = #U := Fintype.card_coe U
      rw [hcardU] at hle
      exact (by omega : False)
    rw [Free, not_not] at hnot_free
    obtain ⟨a, b, p, hp_path, hp_len, _, _, hp_disj⟩ :=
      exists_disjoint_paths_of_bipartite_plus_left ht hk
        (U := Finset.univ) (fun a _ _ ↦ Or.inl (Finset.mem_univ a))
        hnot_free
    let f : G.induce (U : Set V) →g G := (Embedding.induce (U : Set V)).toHom
    refine ⟨fun i ↦ (a i).1, fun i ↦ (b i).1, fun i ↦ (p i).map f,
      fun i ↦ (hp_path i).map Subtype.val_injective,
      fun i ↦ (Walk.length_map _ _).trans (hp_len i), fun i ↦ (a i).2, fun i ↦ (b i).2,
      fun i₁ i₂ hne x hx₁ hx₂ ↦ ?_⟩
    have hx₁' : x ∈ ((p i₁).map f).support := hx₁
    have hx₂' : x ∈ ((p i₂).map f).support := hx₂
    rw [Walk.support_map, List.mem_map] at hx₁' hx₂'
    obtain ⟨y₁, hy₁, hy₁eq⟩ := hx₁'
    obtain ⟨y₂, hy₂, hy₂eq⟩ := hx₂'
    have hy_eq : y₁ = y₂ := Subtype.ext (hy₁eq.trans hy₂eq.symm)
    exact hp_disj hne hy₁ (hy_eq ▸ hy₂)
  · have hUW : (4 * kappaVal k + t - 2) * Fintype.card V <
        2 * ((G.induce (U : Set V)).edgeFinset.card +
          (G.between (U : Set V) (W : Set V)).edgeFinset.card) := by
      rw [Nat.mul_add] at hedges
      omega
    exact exists_disjoint_paths_of_bipartite_edges_gt ht hk hdisj hUW

/-- General neighborhood bipartition edge bound for `(intersectingEvenCycle k)`-free graphs: for
any `U' ⊆ G.neighborFinset u` and `W'` disjoint from `insert u U'`,
`2 * (2 * e(U') + e(U', W')) ≤ (4 * κ + t - 2) * (2 * #U' + #W')`. -/
theorem two_mul_card_edgeFinset_induce_add_between_le_of_free_intersectingEvenCycle
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hfree : (intersectingEvenCycle k).Free G) (u : V) {U' W' : Finset V}
    (hU' : U' ⊆ G.neighborFinset u) (huW : u ∉ W') (hdisj : Disjoint U' W')
    [DecidableRel (G.between (U' : Set V) (W' : Set V)).Adj] :
    2 * (2 * (G.induce (U' : Set V)).edgeFinset.card +
        (G.between (U' : Set V) (W' : Set V)).edgeFinset.card) ≤
      (4 * kappaVal k + t - 2) * (2 * #U' + #W') := by
  classical
  by_contra! hgt
  let S : Finset V := U' ∪ W'
  let G_S := G.induce (S : Set V)
  let U_S : Finset S := Finset.univ.filter fun x ↦ x.1 ∈ U'
  let W_S : Finset S := Finset.univ.filter fun x ↦ x.1 ∈ W'
  have hdisj_S : Disjoint U_S W_S := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hcard_U : #U_S = #U' := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, Finset.mem_union_left W' hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  have hcard_S : Fintype.card S = #U' + #W' := by
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
  have heU : (G_S.induce (U_S : Set S)).edgeFinset.card =
      (G.induce (U' : Set V)).edgeFinset.card := by
    let e : G_S.induce (U_S : Set S) ≃g G.induce (U' : Set V) :=
      { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨⟨x.1, Finset.mem_union_left W' x.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.card_edgeFinset_eq
  have heUW : (G_S.between (U_S : Set S) (W_S : Set S)).edgeFinset.card =
      (G.between (U' : Set V) (W' : Set V)).edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val)
      (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
      (fun e he ↦ ?_)
    · rcases e with ⟨⟨x, hxS⟩, ⟨y, hyS⟩⟩
      simp only [mem_edgeFinset, mem_edgeSet, between_adj, G_S, comap_adj,
        Function.Embedding.coe_subtype, mem_coe, U_S, W_S, Finset.mem_filter, Finset.mem_univ,
        true_and] at he
      simpa [Sym2.map_mk, mem_edgeFinset, between_adj] using he
    · rcases e with ⟨x, y⟩
      simp only [mem_edgeFinset, mem_edgeSet, between_adj, mem_coe] at he
      have hxS : x ∈ S := by
        rcases he.2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact Finset.mem_union_left W' hx
        · exact Finset.mem_union_right U' hx
      have hyS : y ∈ S := by
        rcases he.2 with ⟨_, hy⟩ | ⟨_, hy⟩
        · exact Finset.mem_union_right U' hy
        · exact Finset.mem_union_left W' hy
      refine ⟨s(⟨x, hxS⟩, ⟨y, hyS⟩), ?_, rfl⟩
      simp only [mem_edgeFinset, mem_edgeSet, between_adj, G_S, comap_adj,
        Function.Embedding.coe_subtype, mem_coe, U_S, W_S, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact he
  have hedges_S : (4 * kappaVal k + t - 2) * (#U_S + Fintype.card S) <
      2 * (2 * (G_S.induce (U_S : Set S)).edgeFinset.card +
        (G_S.between (U_S : Set S) (W_S : Set S)).edgeFinset.card) := by
    rw [hcard_U, hcard_S, heU, heUW]
    have h2 : #U' + (#U' + #W') = 2 * #U' + #W' := by omega
    rw [h2]
    exact hgt
  obtain ⟨a, b, p, hp_path, hp_len, ha, hb, hp_disj⟩ :=
    exists_disjoint_paths_of_bipartite_two_mul_edges_gt ht hk hdisj_S hedges_S
  let f : G_S →g G := (Embedding.induce (S : Set V)).toHom
  refine hfree (intersectingEvenCycle_isContained_of_center_disjoint_paths hk u
    (fun i ↦ (a i).1) (fun i ↦ (b i).1) (fun i ↦ (p i).map f)
    (fun i ↦ (hp_path i).map Subtype.val_injective)
    (fun i ↦ (Walk.length_map _ _).trans (hp_len i))
    (fun i ↦ (G.mem_neighborFinset u _).mp (hU' (Finset.mem_filter.mp (ha i)).2))
    (fun i ↦ (G.mem_neighborFinset u _).mp (hU' (Finset.mem_filter.mp (hb i)).2))
    (fun i hmem ↦ ?_) (fun i₁ i₂ hne x hx₁ hx₂ ↦ ?_))
  · have hmem' : u ∈ ((p i).map f).support := hmem
    rw [Walk.support_map, List.mem_map] at hmem'
    obtain ⟨y, _, hyu⟩ := hmem'
    have hyS := y.2
    change (y : V) = u at hyu
    rw [hyu] at hyS
    rcases Finset.mem_union.mp hyS with h1 | h2
    · exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hU' h1))
    · exact huW h2
  · have hx₁' : x ∈ ((p i₁).map f).support := hx₁
    have hx₂' : x ∈ ((p i₂).map f).support := hx₂
    rw [Walk.support_map, List.mem_map] at hx₁' hx₂'
    obtain ⟨y₁, hy₁, hy₁eq⟩ := hx₁'
    obtain ⟨y₂, hy₂, hy₂eq⟩ := hx₂'
    exact hp_disj hne hy₁ (Subtype.ext (hy₁eq.trans hy₂eq.symm) ▸ hy₂)

/-- Neighborhood-induced edge bound for `(intersectingEvenCycle k)`-free graphs:
`2 * e(G[N_1(u)]) ≤ (4 * κ + t - 2) * d(u)`. -/
theorem two_mul_card_edgeFinset_induce_neighborFinset_le_of_free_intersectingEvenCycle
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hfree : (intersectingEvenCycle k).Free G) (u : V) :
    2 * (G.induce (G.neighborFinset u : Set V)).edgeFinset.card ≤
      (4 * kappaVal k + t - 2) * G.degree u := by
  classical
  have h := two_mul_card_edgeFinset_induce_add_between_le_of_free_intersectingEvenCycle
    ht hk hfree u (U' := G.neighborFinset u) (W' := ∅) Subset.rfl (by simp) (by simp)
  have hbot : (G.between (G.neighborFinset u : Set V) ((∅ : Finset V) : Set V)).edgeFinset.card =
      0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he; rcases e with ⟨a, b⟩; simp [mem_edgeFinset, between_adj] at he
  rw [hbot, add_zero, Finset.card_empty, add_zero, G.card_neighborFinset_eq_degree] at h
  exact Nat.le_of_mul_le_mul_left (by nlinarith : 2 * (2 * _) ≤ 2 * (_ * _)) zero_lt_two

/-- Neighborhood degree-sum bound for `(intersectingEvenCycle k)`-free graphs:
`2 * ∑ v ∈ G.neighborFinset u, (G.degree v - 1) ≤ (4 * κ + t - 2) * (G.degree u + |V| - 1)`. -/
theorem sum_degree_sub_one_neighborFinset_le_of_free_intersectingEvenCycle
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hfree : (intersectingEvenCycle k).Free G) (u : V) :
    2 * ∑ v ∈ G.neighborFinset u, (G.degree v - 1) ≤
      (4 * kappaVal k + t - 2) * (G.degree u + (Fintype.card V - 1)) := by
  classical
  let N₁ := G.neighborFinset u
  let N₂ := distLayer G u 2
  have huN₁ : u ∉ N₁ := by simp [N₁]
  have huN₂ : u ∉ N₂ := by simp [N₂]
  have hdisj : Disjoint N₁ N₂ := by
    dsimp only [N₁, N₂]
    rw [← distLayer_one_eq_neighborFinset]
    exact pairwise_disjoint_distLayer G u (by decide : 1 ≠ 2)
  have hsub_deg : ∀ v ∈ N₁, G.degree v - 1 = degIn G N₁ v + degIn G N₂ v := by
    intro v hv
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have hsplit : G.neighborFinset v =
        insert u ((N₁ ∩ G.neighborFinset v) ∪ (N₂ ∩ G.neighborFinset v)) := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset,
        N₁, N₂, mem_distLayer]
      constructor
      · intro hvw
        by_cases hwu : w = u
        · exact Or.inl hwu
        · by_cases huw : G.Adj u w
          · exact Or.inr (Or.inl ⟨huw, hvw⟩)
          · refine Or.inr (Or.inr ⟨?_, hvw⟩)
            have hle : G.edist u w ≤ 2 := by
              have hw2 := (Walk.cons huv (Walk.cons hvw .nil)).edist_le
              simpa using hw2
            have hne0 : G.edist u w ≠ 0 := by rwa [ne_eq, edist_eq_zero_iff, eq_comm]
            have hne1 : G.edist u w ≠ 1 := by rwa [ne_eq, edist_eq_one_iff_adj]
            cases hed : G.edist u w with
            | top => rw [hed] at hle; simp at hle
            | coe d =>
              have hd : d ≤ 2 := by simpa [hed] using hle
              have hd0 : d ≠ 0 := fun h ↦ hne0 (by simp [hed, h])
              have hd1 : d ≠ 1 := fun h ↦ hne1 (by simp [hed, h])
              exact congrArg Nat.cast (by omega : d = 2)
      · rintro (rfl | ⟨_, hvw⟩ | ⟨_, hvw⟩)
        · exact huv.symm
        · exact hvw
        · exact hvw
    have hu_not_union : u ∉ (N₁ ∩ G.neighborFinset v) ∪ (N₂ ∩ G.neighborFinset v) := by
      simp [huN₁, huN₂]
    have hdisj_int : Disjoint (N₁ ∩ G.neighborFinset v) (N₂ ∩ G.neighborFinset v) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj
    rw [← G.card_neighborFinset_eq_degree v, hsplit, Finset.card_insert_of_notMem hu_not_union,
      Finset.card_union_of_disjoint hdisj_int, Nat.add_sub_cancel, degIn_def, degIn_def]
  have hsum_eq : ∑ v ∈ N₁, (G.degree v - 1) =
      2 * (G.induce (N₁ : Set V)).edgeFinset.card +
        (G.between (N₁ : Set V) (N₂ : Set V)).edgeFinset.card := by
    rw [Finset.sum_congr rfl hsub_deg, Finset.sum_add_distrib]
    have h1 : ∑ v ∈ N₁, degIn G N₁ v = 2 * (G.induce (N₁ : Set V)).edgeFinset.card := by
      rw [← (G.induce (N₁ : Set V)).sum_degrees_eq_twice_card_edges]
      calc ∑ v ∈ N₁, degIn G N₁ v
          = ∑ v : N₁, degIn G N₁ v.1 := (Finset.sum_coe_sort N₁ (degIn G N₁)).symm
        _ = ∑ v : N₁, (G.induce (N₁ : Set V)).degree v := Finset.sum_congr rfl fun v _ ↦ by
            rw [degIn_def, ← card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun x _ ↦ ⟨x, ?_⟩)
              (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun x hx ↦ ⟨x.1, ?_, Subtype.ext rfl⟩)
            · exact (Finset.mem_inter.mp ‹_›).1
            · rw [mem_neighborFinset]
              exact (G.mem_neighborFinset v.1 x).mp (Finset.mem_inter.mp hx).2
            · rw [mem_neighborFinset] at hx
              exact Finset.mem_inter.mpr ⟨x.2, (G.mem_neighborFinset v.1 x.1).mpr hx⟩
    have h2 : ∑ v ∈ N₁, degIn G N₂ v = (G.between (N₁ : Set V) (N₂ : Set V)).edgeFinset.card := by
      have hbip : (G.between (N₁ : Set V) (N₂ : Set V)).IsBipartiteWith (N₁ : Set V) (N₂ : Set V) :=
        ⟨Finset.disjoint_coe.mpr hdisj, fun a b hab ↦ hab.2⟩
      rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [degIn_def, ← card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [Finset.mem_inter, mem_neighborFinset, between_adj, mem_coe]
      exact ⟨fun ⟨hw₂, hvw⟩ ↦ ⟨hvw, Or.inl ⟨hv, hw₂⟩⟩, fun ⟨hvw, hside⟩ ↦ by
        rcases hside with ⟨_, hw₂⟩ | ⟨hv₂, _⟩
        · exact ⟨hw₂, hvw⟩
        · exact absurd hv (Finset.disjoint_right.mp hdisj hv₂)⟩
    rw [h1, h2]
  have hle := two_mul_card_edgeFinset_induce_add_between_le_of_free_intersectingEvenCycle
    ht hk hfree u (U' := N₁) (W' := N₂) Subset.rfl huN₂ hdisj
  have hcard_le : #N₁ + #N₂ ≤ Fintype.card V - 1 := by
    have hsub : N₁ ∪ N₂ ⊆ Finset.univ.erase u := fun x hx ↦ by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rcases Finset.mem_union.mp hx with h | h
      · exact huN₁ h
      · exact huN₂ h
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ] at this
    exact this
  have hN1 : #N₁ = G.degree u := G.card_neighborFinset_eq_degree u
  rw [hsum_eq]
  exact hle.trans (Nat.mul_le_mul_left _ (by omega))

end PathSlicingAndNeighborhoodBounds

end Papers.arxiv_2303_15635
