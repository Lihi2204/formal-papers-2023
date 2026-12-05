module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Hereditary
public import Papers.arxiv_2301_01696.TreeDichotomy

import CslibFrontier.Computability.Machines.Turing.TM2.Computable
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Headline Witnesses & Formalization Notes for `arXiv:2301.01696`

This module accompanies [`Hereditary`](Hereditary.lean) (`thm_main_hereditary`) and
[`TreeDichotomy`](TreeDichotomy.lean) (`thm_main`) with:

1. **Compiling Formalization-Note Witness (`starQ_v5_deg_two_v6_deg_three`)**:
   Verifies on `starQ k d` (`k ≥ 2`, `d ≥ 3`, `v < (2k)^2`) that the vertex corresponding to `v_5`
   in Definition `def:taustar` (`main.tex:1354`) has degree `2` while `v_6` has degree `3`,
   documenting the `i ∈ {2, 4, 5}` vs `i ∈ {2, 4, 6}` index slip noted in `README.md`.
2. **Joint-Hypothesis Non-Vacuity Witnesses on Intended-Domain Graph Classes**:
   - `nonvacuity_hereditary_tractable`: `matchingGraphClass` (all graphs of max degree `≤ 1`) is
     hereditary and matching-splittable, instantiating the tractable branch of
     `thm_main_hereditary`.
   - `nonvacuity_hereditary_intractable`: `Set.univ` (all finite graphs) is hereditary and not
     matching-splittable, instantiating the intractable branch of `thm_main_hereditary`.
   - `nonvacuity_trees_tractable`: `starTreeClass` (all finite star graphs `K_{1, n}`) is a
     recursively enumerable matching-splittable class of trees, instantiating the tractable branch
     of `thm_main`.
   - `nonvacuity_trees_intractable`: `allTreesClass` (all finite trees) is a recursively enumerable
     non-matching-splittable class of trees, instantiating the intractable branch of `thm_main`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Compiling Witness for Definition `def:taustar` (`main.tex:1354`) -/

section DefTauStarWitness

/-- In `starQ k d` (`k ≥ 2`, `d ≥ 3`), for every gadget `v < (2k)^2`, the spine vertex `v_5`
(`starSpineVert d v (2 * (d - 1))`) has degree `2` (so it admits no `(2, 1)`-block partition of
three incident edges), whereas `v_6` (`starSpineVert d v (2 * (d - 1) + 1)`) has degree `3`.
This witnesses the `i ∈ {2, 4, 5}` vs `i ∈ {2, 4, 6}` typographical slip in Definition
`def:taustar` (`main.tex:1354`). -/
theorem starQ_v5_deg_two_v6_deg_three {k d v : ℕ} (hk : 2 ≤ k) (hd : 3 ≤ d)
    (hv : v < 2 * k * (2 * k)) :
    have : (starQ k d).induced.LocallyFinite := by classical infer_instance
    let hv5 : starSpineVert d v (2 * (d - 1)) ∈ (starQ k d).vertices :=
      (starQ_mem_vertices_iff hk hd).mpr (Or.inl ⟨v, hv, 2 * (d - 1),
        by simp only [starSpineStride_def]; omega, rfl⟩)
    let hv6 : starSpineVert d v (2 * (d - 1) + 1) ∈ (starQ k d).vertices :=
      (starQ_mem_vertices_iff hk hd).mpr (Or.inl ⟨v, hv, 2 * (d - 1) + 1,
        by simp only [starSpineStride_def]; omega, rfl⟩)
    (starQ k d).induced.degree ⟨starSpineVert d v (2 * (d - 1)), hv5⟩ = 2 ∧
      (starQ k d).induced.degree ⟨starSpineVert d v (2 * (d - 1) + 1), hv6⟩ = 3 := by
  classical
  let hv5 : starSpineVert d v (2 * (d - 1)) ∈ (starQ k d).vertices :=
    (starQ_mem_vertices_iff hk hd).mpr (Or.inl ⟨v, hv, 2 * (d - 1),
      by simp only [starSpineStride_def]; omega, rfl⟩)
  let hv6 : starSpineVert d v (2 * (d - 1) + 1) ∈ (starQ k d).vertices :=
    (starQ_mem_vertices_iff hk hd).mpr (Or.inl ⟨v, hv, 2 * (d - 1) + 1,
      by simp only [starSpineStride_def]; omega, rfl⟩)
  let v5 : {q // q ∈ (starQ k d).vertices} := ⟨starSpineVert d v (2 * (d - 1)), hv5⟩
  let v6 : {q // q ∈ (starQ k d).vertices} := ⟨starSpineVert d v (2 * (d - 1) + 1), hv6⟩
  let uL : {q // q ∈ (starQ k d).vertices} :=
    ⟨starSpineVert d v (2 * (d - 1) - 1),
      (starQ_mem_vertices_iff hk hd).mpr (Or.inl ⟨v, hv, 2 * (d - 1) - 1,
        by simp only [starSpineStride_def]; omega, rfl⟩)⟩
  let uR : {q // q ∈ (starQ k d).vertices} :=
    ⟨starSpineVert d v (2 * (d - 1) + 2),
      (starQ_mem_vertices_iff hk hd).mpr (Or.inl ⟨v, hv, 2 * (d - 1) + 2,
        by simp only [starSpineStride_def]; omega, rfl⟩)⟩
  let uLeg : {q // q ∈ (starQ k d).vertices} :=
    ⟨starLegVert k d v 2 1,
      (starQ_mem_vertices_iff hk hd).mpr (Or.inr (Or.inl ⟨v, hv, 2, by omega, 1,
        by omega, by omega, rfl⟩))⟩
  have hspine_lt_leg : ∀ {v₁ t₁ v₂ i₂ t₂ : ℕ}, v₁ < 2 * k * (2 * k) → t₁ < starSpineStride d →
      starSpineVert d v₁ t₁ < starLegVert k d v₂ i₂ t₂ := by
    intro v₁ t₁ v₂ i₂ t₂ hv₁ ht₁
    have := starSpineVert_lt (k := k) hv₁ ht₁
    simp only [starLegVert_def]; omega
  have hspine_lt_mid : ∀ {v₁ t₁ v₂ i₂ : ℕ}, v₁ < 2 * k * (2 * k) → t₁ < starSpineStride d →
      starSpineVert d v₁ t₁ < starMidVertNat k d v₂ i₂ := by
    intro v₁ t₁ v₂ i₂ hv₁ ht₁
    have h1 := starSpineVert_lt (k := k) hv₁ ht₁
    have h2 := starMidVertNat_ge k d v₂ i₂
    omega
  have hdeg5 : (starQ k d).induced.neighborFinset v5 = {uL, v6} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      have hadj' : (v5.1, w.1) ∈ (starQ k d).edges ∨ (w.1, v5.1) ∈ (starQ k d).edges := hadj.2
      rcases hadj' with he | he
      · rcases (starQ_mem_edges_iff hd).mp he with
            ⟨v', hv', t', ht', h1, h2⟩ | ⟨v', hv', i', hi', hcase⟩
        · dsimp only [v5] at h1
          have ⟨rfl, ht_eq⟩ := starSpineVert_inj (by simp only [starSpineStride_def]; omega)
            (by simp only [starSpineStride_def]; omega) h1
          right; exact Subtype.ext (by dsimp only [v6]; rw [h2, ← ht_eq])
        · rcases hcase with ⟨h1, _⟩ | ⟨t', _, _, h1, _⟩ | ⟨h1, _⟩
          · dsimp only [v5] at h1
            have hi_le : i' * (d - 1) ≤ 2 * (d - 1) :=
              Nat.mul_le_mul_right (d - 1) (by omega)
            have ⟨_, ht_eq⟩ := starSpineVert_inj (by simp only [starSpineStride_def]; omega)
              (by simp only [starSpineStride_def]; omega) h1
            have : i' = 0 ∨ i' = 1 ∨ i' = 2 := by omega
            rcases this with rfl | rfl | rfl <;> omega
          · dsimp only [v5] at h1
            have := hspine_lt_leg (v₂ := v') (i₂ := i') (t₂ := t') hv
              (t₁ := 2 * (d - 1)) (by simp only [starSpineStride_def]; omega)
            omega
          · dsimp only [v5] at h1
            have := hspine_lt_leg (v₂ := v') (i₂ := i') (t₂ := d - 2) hv
              (t₁ := 2 * (d - 1)) (by simp only [starSpineStride_def]; omega)
            omega
      · rcases (starQ_mem_edges_iff hd).mp he with
            ⟨v', hv', t', ht', h1, h2⟩ | ⟨v', hv', i', hi', hcase⟩
        · dsimp only [v5] at h2
          have ⟨rfl, ht_eq⟩ := starSpineVert_inj (by simp only [starSpineStride_def]; omega)
            (by simp only [starSpineStride_def]; omega) h2
          left; exact Subtype.ext (by dsimp only [uL]; rw [h1, show t' = 2 * (d - 1) - 1 by omega])
        · rcases hcase with ⟨_, h2⟩ | ⟨t', _, _, _, h2⟩ | ⟨_, h2⟩
          · dsimp only [v5] at h2
            have := hspine_lt_leg (v₂ := v') (i₂ := i') (t₂ := 1) hv
              (t₁ := 2 * (d - 1)) (by simp only [starSpineStride_def]; omega)
            omega
          · dsimp only [v5] at h2
            have := hspine_lt_leg (v₂ := v') (i₂ := i') (t₂ := t' + 1) hv
              (t₁ := 2 * (d - 1)) (by simp only [starSpineStride_def]; omega)
            omega
          · dsimp only [v5] at h2
            have := hspine_lt_mid (v₂ := v') (i₂ := i') hv
              (t₁ := 2 * (d - 1)) (by simp only [starSpineStride_def]; omega)
            omega
    · rintro (rfl | rfl)
      · have h := (starQ_adj_spine (k := k) hd hv (t := 2 * (d - 1) - 1) (by omega)).symm
        rwa [show 2 * (d - 1) - 1 + 1 = 2 * (d - 1) by omega] at h
      · exact starQ_adj_spine hd hv (by omega)
  have hdeg6 : (starQ k d).induced.neighborFinset v6 = {v5, uR, uLeg} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      have hadj' : (v6.1, w.1) ∈ (starQ k d).edges ∨ (w.1, v6.1) ∈ (starQ k d).edges := hadj.2
      rcases hadj' with he | he
      · rcases (starQ_mem_edges_iff hd).mp he with
            ⟨v', hv', t', ht', h1, h2⟩ | ⟨v', hv', i', hi', hcase⟩
        · dsimp only [v6] at h1
          have ⟨rfl, ht_eq⟩ := starSpineVert_inj (by simp only [starSpineStride_def]; omega)
            (by simp only [starSpineStride_def]; omega) h1
          right; left; exact Subtype.ext (by dsimp only [uR]; rw [h2, ← ht_eq])
        · rcases hcase with ⟨h1, h2⟩ | ⟨t', _, _, h1, _⟩ | ⟨h1, _⟩
          · dsimp only [v6] at h1
            have hi_le : i' * (d - 1) ≤ 2 * (d - 1) :=
              Nat.mul_le_mul_right (d - 1) (by omega)
            have ⟨rfl, ht_eq⟩ := starSpineVert_inj (by simp only [starSpineStride_def]; omega)
              (by simp only [starSpineStride_def]; omega) h1
            have hi2 : i' = 2 := by
              have : i' = 0 ∨ i' = 1 ∨ i' = 2 := by omega
              rcases this with rfl | rfl | rfl <;> omega
            subst hi2; right; right; exact Subtype.ext h2
          · dsimp only [v6] at h1
            have := hspine_lt_leg (v₂ := v') (i₂ := i') (t₂ := t') hv
              (t₁ := 2 * (d - 1) + 1) (by simp only [starSpineStride_def]; omega)
            omega
          · dsimp only [v6] at h1
            have := hspine_lt_leg (v₂ := v') (i₂ := i') (t₂ := d - 2) hv
              (t₁ := 2 * (d - 1) + 1) (by simp only [starSpineStride_def]; omega)
            omega
      · rcases (starQ_mem_edges_iff hd).mp he with
            ⟨v', hv', t', ht', h1, h2⟩ | ⟨v', hv', i', hi', hcase⟩
        · dsimp only [v6] at h2
          have ⟨rfl, ht_eq⟩ := starSpineVert_inj (by simp only [starSpineStride_def]; omega)
            (by simp only [starSpineStride_def]; omega) h2
          left; exact Subtype.ext (by dsimp only [v5]; rw [h1, show t' = 2 * (d - 1) by omega])
        · rcases hcase with ⟨_, h2⟩ | ⟨t', _, _, _, h2⟩ | ⟨_, h2⟩
          · dsimp only [v6] at h2
            have := hspine_lt_leg (v₂ := v') (i₂ := i') (t₂ := 1) hv
              (t₁ := 2 * (d - 1) + 1) (by simp only [starSpineStride_def]; omega)
            omega
          · dsimp only [v6] at h2
            have := hspine_lt_leg (v₂ := v') (i₂ := i') (t₂ := t' + 1) hv
              (t₁ := 2 * (d - 1) + 1) (by simp only [starSpineStride_def]; omega)
            omega
          · dsimp only [v6] at h2
            have := hspine_lt_mid (v₂ := v') (i₂ := i') hv
              (t₁ := 2 * (d - 1) + 1) (by simp only [starSpineStride_def]; omega)
            omega
    · rintro (rfl | rfl | rfl)
      · exact (starQ_adj_spine hd hv (by omega)).symm
      · exact starQ_adj_spine hd hv (by omega)
      · exact starQ_adj_spine_leg hd hv (i := 2) (by omega)
  have huL_ne_v6 : uL ≠ v6 := fun h => by
    have := congrArg Subtype.val h; dsimp only [uL, v6, starSpineVert_def] at this; omega
  have hv5_ne_uR : v5 ≠ uR := fun h => by
    have := congrArg Subtype.val h; dsimp only [v5, uR, starSpineVert_def] at this; omega
  have hv5_ne_uLeg : v5 ≠ uLeg := fun h => by
    have := congrArg Subtype.val h
    have hlt := hspine_lt_leg (v₂ := v) (i₂ := 2) (t₂ := 1) hv
      (t₁ := 2 * (d - 1)) (by simp only [starSpineStride_def]; omega)
    dsimp only [v5, uLeg] at this; omega
  have huR_ne_uLeg : uR ≠ uLeg := fun h => by
    have := congrArg Subtype.val h
    have hlt := hspine_lt_leg (v₂ := v) (i₂ := 2) (t₂ := 1) hv
      (t₁ := 2 * (d - 1) + 2) (by simp only [starSpineStride_def]; omega)
    dsimp only [uR, uLeg] at this; omega
  constructor
  · change (starQ k d).induced.degree v5 = 2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hdeg5, Finset.card_pair huL_ne_v6]
  · change (starQ k d).induced.degree v6 = 3
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hdeg6,
      Finset.card_insert_of_notMem (by simp [hv5_ne_uR, hv5_ne_uLeg]),
      Finset.card_pair huR_ne_uLeg]

end DefTauStarWitness

/-! ### 2. Joint-Hypothesis Non-Vacuity Witnesses (`thm_main_hereditary` and `thm_main`) -/

section NonVacuityWitnesses

/-- The class of all finite graphs of maximum degree `≤ 1` (disjoint unions of isolated vertices
and edges). -/
@[expose]
def matchingGraphClass : Set Graph :=
  {H : Graph | IsMatchingGraph H.induced}

private noncomputable def inducedSubgraphGraph (H : Graph)
    (S : Set {v // v ∈ H.vertices}) : Graph :=
  let := Classical.propDecidable
  { vertices := H.vertices.filter fun v =>
      if hv : v ∈ H.vertices then decide (⟨v, hv⟩ ∈ S) else false
    edges := H.edges }

private noncomputable def inducedSubgraphGraph_iso (H : Graph)
    (S : Set {v // v ∈ H.vertices}) :
    (inducedSubgraphGraph H S).induced ≃g H.induced.induce S :=
  let := Classical.propDecidable
  { toFun := fun v =>
      have hv := List.mem_filter.mp v.2
      ⟨⟨v.1, hv.1⟩, by simpa [hv.1] using hv.2⟩
    invFun := fun v => ⟨v.1.1, List.mem_filter.mpr ⟨v.1.2, by simp [v.1.2, v.2]⟩⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    map_rel_iff' := by intro _ _; rfl }

/-- **Non-vacuity of `thm_main_hereditary` (tractable branch)**: `matchingGraphClass` is hereditary
and matching-splittable, so `ParitySub matchingGraphClass` lies in `P` and `FPT`. -/
theorem nonvacuity_hereditary_tractable :
    IsHereditary matchingGraphClass ∧ IsMatchingSplittable matchingGraphClass ∧
      ParitySub matchingGraphClass ∈ P (encSubInstanceOn matchingGraphClass) ∧
      ParitySub matchingGraphClass ∈ FPT (encSubInstanceOn matchingGraphClass)
        (paramSub matchingGraphClass) := by
  classical
  have hHer : IsHereditary matchingGraphClass := by
    refine ⟨fun H₁ H₂ ⟨e⟩ => ?_, fun H hH S => ?_⟩
    · constructor <;> intro hm v u₁ u₂ h1 h2
      · exact e.symm.injective (hm (e.symm v) (e.symm u₁) (e.symm u₂)
          (e.symm.map_rel_iff.mpr h1) (e.symm.map_rel_iff.mpr h2))
      · exact e.injective (hm (e v) (e u₁) (e u₂) (e.map_rel_iff.mpr h1) (e.map_rel_iff.mpr h2))
    · refine ⟨inducedSubgraphGraph H S, ?_, ⟨inducedSubgraphGraph_iso H S⟩⟩
      intro v u₁ u₂ h1 h2
      have hv := List.mem_filter.mp v.2
      have h1v := List.mem_filter.mp u₁.2
      have h2v := List.mem_filter.mp u₂.2
      have hval := hH ⟨v.1, hv.1⟩ ⟨u₁.1, h1v.1⟩ ⟨u₂.1, h2v.1⟩ h1 h2
      exact Subtype.ext (Subtype.mk.inj hval)
  have hMS : IsMatchingSplittable matchingGraphClass := by
    refine ⟨0, fun H hH => ⟨∅, le_rfl, fun v u₁ u₂ h1 h2 => Subtype.ext (hH v.1 u₁.1 u₂.1 h1 h2)⟩⟩
  have ⟨hP, hFPT⟩ := (thm_main_hereditary hHer).1 hMS
  exact ⟨hHer, hMS, hP, hFPT⟩

/-- **Non-vacuity of `thm_main_hereditary` (intractable branch)**: `Set.univ` (all finite graphs)
is hereditary and not matching-splittable, so `ParitySub Set.univ` is `⊕W[1]`-complete and
satisfies the `rETH` lower bound. -/
theorem nonvacuity_hereditary_intractable :
    IsHereditary (Set.univ : Set Graph) ∧ ¬IsMatchingSplittable (Set.univ : Set Graph) ∧
      ParityW1Complete (encSubInstanceOn (Set.univ : Set Graph))
        (paramSub (Set.univ : Set Graph)) (ParitySub (Set.univ : Set Graph)) ∧
      (rETH → ¬SolvableInSubLogExpTime (encSubInstanceOn (Set.univ : Set Graph))
        (ParitySub (Set.univ : Set Graph)) (paramSub (Set.univ : Set Graph))
        (fun x => x.1.pattern.distinctVertices.length) (fun x => graphSize x.1.host)) := by
  classical
  have hHer : IsHereditary (Set.univ : Set Graph) :=
    ⟨fun _ _ _ => Iff.rfl, fun H _ S => ⟨inducedSubgraphGraph H S, trivial,
      ⟨inducedSubgraphGraph_iso H S⟩⟩⟩
  have hNotMS : ¬IsMatchingSplittable (Set.univ : Set Graph) := by
    rintro ⟨B, hB⟩
    let K : Graph :=
      ⟨List.range (B + 3),
        (List.range (B + 3)).flatMap fun i => (List.range (B + 3)).filterMap fun j =>
          if i < j then some (i, j) else none⟩
    obtain ⟨S, hScard, hSm⟩ := hB K trivial
    let rem : Finset {v // v ∈ K.vertices} := Finset.univ \ S
    have hKcard : Fintype.card {v // v ∈ K.vertices} = B + 3 := by
      have hnd : K.vertices.Nodup := List.nodup_range
      rw [← List.length_range (n := B + 3), ← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun v => ⟨v.1, List.mem_toFinset.mpr v.2⟩
          invFun := fun v => ⟨v.1, List.mem_toFinset.mp v.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hrem_card : 3 ≤ rem.card := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset {v // v ∈ K.vertices}) S
      have h2 : (Finset.univ ∩ S).card ≤ B := by simpa using hScard
      rw [Finset.card_univ, hKcard] at h1; dsimp only [rem]; omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < rem.card)
    have hnotS : ∀ z ∈ rem, z ∉ (S : Set {v // v ∈ K.vertices}) := fun z hz =>
      (Finset.mem_sdiff.mp hz).2
    have hadjK : ∀ u w : {v // v ∈ K.vertices}, u ≠ w → K.induced.Adj u w := by
      intro u w hne
      have hu : u.1 < B + 3 := List.mem_range.mp u.2
      have hw : w.1 < B + 3 := List.mem_range.mp w.2
      have hne' : u.1 ≠ w.1 := fun h => hne (Subtype.ext h)
      refine ⟨hne', ?_⟩
      change (u.1, w.1) ∈ K.edges ∨ (w.1, u.1) ∈ K.edges
      simp only [K, List.mem_flatMap, List.mem_range, List.mem_filterMap]
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨u.1, hu, w.1, hw, by simp [hlt]⟩
      · exact Or.inr ⟨w.1, hw, u.1, hu, by simp [hgt]⟩
    have heq := hSm ⟨a, hnotS a ha⟩ ⟨b, hnotS b hb⟩ ⟨c, hnotS c hc⟩
      (hadjK a b hab) (hadjK a c hac)
    exact hbc (congrArg Subtype.val heq)
  have ⟨hW1, hrETH⟩ := (thm_main_hereditary hHer).2 hNotMS
  exact ⟨hHer, hNotMS, hW1, hrETH⟩

/-- Boolean connectivity and tree checker on `Graph`, primitive-recursive via `TreePrimrec`. -/
private def reachStep (G : Graph) (acc : List ℕ) : List ℕ :=
  (acc ++ acc.flatMap (treeNbrs G)).dedup

private def isTreeBool (G : Graph) : Bool :=
  let V := graphVerts G
  if 0 < V.length then
    let reach := (List.range V.length).foldl (fun acc _ => reachStep G acc) [V.getD 0 0]
    let degSum := (V.map fun v => (treeNbrs G v).length).sum
    V.all (fun v => decide (v ∈ reach)) && decide (degSum = 2 * (V.length - 1))
  else false

private theorem primrec_list_dedup_local : Primrec (List.dedup : List ℕ → List ℕ) :=
  primrec_list_dedup.of_eq fun l => by
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldr_cons, ih]
      by_cases h : a ∈ as.dedup
      · simp [h, List.dedup_cons_of_mem (List.mem_dedup.mp h)]
      · simp [h, List.dedup_cons_of_notMem (fun hm => h (List.mem_dedup.mpr hm))]

private theorem primrec_reachStep : Primrec₂ reachStep := by
  have hflat : Primrec (fun p : Graph × List ℕ => p.2.flatMap (treeNbrs p.1)) :=
    Primrec.list_flatMap Primrec.snd
      (primrec_treeNbrs.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (primrec_list_dedup_local.comp (Primrec.list_append.comp Primrec.snd hflat)).to₂

private theorem primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 + p.2) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep).of_eq fun l => by
    induction l with
    | nil => rfl
    | cons a as ih => simp only [id_eq, List.foldr_cons, List.sum_cons]; exact congrArg (a + ·) ih

private theorem primrec_decide_eq_local {α β : Type*} [Primcodable α] [Primcodable β]
    [DecidableEq β] {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) :=
  (Primrec.ite (Primrec.eq.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

private theorem primrec_list_all_local {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have hstep : Primrec₂ (fun a (q : β × Bool) => p a q.1 && q.2) :=
    (primrec_bool_and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr hf (Primrec.const true) hstep).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b bs ih => simp only [List.foldr_cons, List.all_cons, ih]

private theorem primrec_list_any_local {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have hstep : Primrec₂ (fun a (q : β × Bool) => p a q.1 || q.2) :=
    (primrec_bool_or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr hf (Primrec.const false) hstep).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b bs ih => simp only [List.foldr_cons, List.any_cons, ih]

private theorem primrec_isTreeBool : Primrec isTreeBool := by
  have hV : Primrec graphVerts := primrec_graphVerts
  have hVlen : Primrec (fun G => (graphVerts G).length) := Primrec.list_length.comp hV
  have hV0 : Primrec (fun G => (graphVerts G).getD 0 0) :=
    (Primrec.option_casesOn (Primrec.list_getElem?.comp hV (Primrec.const 0))
      (Primrec.const 0) Primrec.snd.to₂).of_eq fun G => by
        simp only [List.getD_eq_getElem?_getD]; cases (graphVerts G)[0]? <;> rfl
  have hreach : Primrec (fun G =>
      (List.range (graphVerts G).length).foldl (fun acc _ => reachStep G acc)
        [(graphVerts G).getD 0 0]) := by
    have hstep : Primrec₂ (fun G (q : List ℕ × ℕ) => reachStep G q.1) :=
      (primrec_reachStep.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to₂
    exact Primrec.list_foldl (Primrec.list_range.comp hVlen)
      (Primrec.list_cons.comp hV0 (Primrec.const ([] : List ℕ))) hstep
  have hall : Primrec (fun G =>
      (graphVerts G).all fun v => decide (v ∈
        (List.range (graphVerts G).length).foldl (fun acc _ => reachStep G acc)
          [(graphVerts G).getD 0 0])) :=
    primrec_list_all_local hV (primrec_decide_mem (hreach.comp Primrec.fst) Primrec.snd).to₂
  have hdegSum : Primrec (fun G => ((graphVerts G).map fun v => (treeNbrs G v).length).sum) :=
    primrec_list_sum.comp (Primrec.list_map hV
      (Primrec.list_length.comp primrec_treeNbrs).to₂)
  have h2m : Primrec (fun G => 2 * ((graphVerts G).length - 1)) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hVlen (Primrec.const 1))
  have hdegEq : Primrec (fun G =>
      decide (((graphVerts G).map fun v => (treeNbrs G v).length).sum =
        2 * ((graphVerts G).length - 1))) :=
    primrec_decide_eq_local hdegSum h2m
  exact Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hVlen)
    (primrec_bool_and.comp hall hdegEq) (Primrec.const false)

private theorem isTreeBool_eq_true_iff (G : Graph) : isTreeBool G = true ↔ G.induced.IsTree := by
  classical
  set V := graphVerts G
  have hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices := fun v => mem_graphVerts_iff G v
  have hV_nd : V.Nodup := graphVerts_nodup G
  have hcardV : Fintype.card {v // v ∈ G.vertices} = V.length := by
    rw [← List.toFinset_card_of_nodup hV_nd, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun v => ⟨v.1, List.mem_toFinset.mpr ((hV_mem v.1).mpr v.2)⟩
        invFun := fun v => ⟨v.1, (hV_mem v.1).mp (List.mem_toFinset.mp v.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hdeg_sum_eq : (V.map fun v => (treeNbrs G v).length).sum =
      2 * Fintype.card G.induced.edgeSet := by
    have hEcard : G.induced.edgeFinset.card = Fintype.card G.induced.edgeSet := by
      rw [SimpleGraph.edgeFinset_card]
    rw [← hEcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges G.induced]
    have h1 : ∑ v : {w // w ∈ G.vertices}, G.induced.degree v =
        ∑ v ∈ V.toFinset, (treeNbrs G v).length := by
      refine Finset.sum_bij (fun v _ => v.1)
        (fun v _ => List.mem_toFinset.mpr ((hV_mem v.1).mpr v.2))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (hV_mem v).mp (List.mem_toFinset.mp hv)⟩, Finset.mem_univ _, rfl⟩)
        (fun v _ => (treeNbrs_length_eq_degree G v).symm)
    rw [h1, List.sum_toFinset _ hV_nd]
  let fstep (n : ℕ) (r : ℕ) : List ℕ :=
    (List.range n).foldl (fun acc _ => reachStep G acc) [r]
  have hfstep_succ : ∀ n r, fstep (n + 1) r = reachStep G (fstep n r) := fun n r => by
    simp only [fstep, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfstep_sub : ∀ n r (hr : r ∈ G.vertices) v, v ∈ fstep n r →
      ∃ hv : v ∈ G.vertices, G.induced.Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
    intro n r hr
    induction n with
    | zero =>
      intro v hv
      simp only [fstep, List.range_zero, List.foldl_nil, List.mem_singleton] at hv
      subst hv; exact ⟨hr, SimpleGraph.Reachable.refl _⟩
    | succ n ih =>
      intro v hv
      rw [hfstep_succ, reachStep, List.mem_dedup, List.mem_append, List.mem_flatMap] at hv
      rcases hv with h | ⟨u, hu, hvu⟩
      · exact ih v h
      · obtain ⟨huV, hru⟩ := ih u hu
        have hspec := (mem_treeNbrs_iff G u v).mp hvu
        exact ⟨hspec.1, hru.trans (SimpleGraph.Adj.reachable hspec.2)⟩
  have hfstep_walk : ∀ n r (hr : r ∈ G.vertices) (v : {w // w ∈ G.vertices})
      (p : G.induced.Walk ⟨r, hr⟩ v), p.length ≤ n → v.1 ∈ fstep n r := by
    intro n r hr
    induction n with
    | zero =>
      intro v p hp
      cases p with
      | nil => simp [fstep]
      | cons _ _ => simp at hp
    | succ n ih =>
      intro v p hp
      cases hrp : p.reverse with
      | nil =>
        have hrev : p = .nil := by
          have := congrArg SimpleGraph.Walk.reverse hrp
          simpa using this
        cases hrev
        rw [hfstep_succ, reachStep, List.mem_dedup, List.mem_append]
        exact Or.inl (ih ⟨r, hr⟩ .nil (Nat.zero_le _))
      | @cons _ u _ hadj q =>
        have hp_eq : p = (SimpleGraph.Walk.cons hadj q).reverse := by
          rw [← hrp, SimpleGraph.Walk.reverse_reverse]
        have hqlen : q.reverse.length ≤ n := by
          have h1 : p.length = q.length + 1 := by
            rw [hp_eq, SimpleGraph.Walk.length_reverse]; rfl
          rw [SimpleGraph.Walk.length_reverse]; omega
        rw [hfstep_succ, reachStep, List.mem_dedup, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨u.1, ih u q.reverse hqlen,
          (mem_treeNbrs_iff G u.1 v.1).mpr ⟨v.2, hadj.symm⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, hcardV]
  unfold isTreeBool
  dsimp only
  simp only [show graphVerts G = V from rfl]
  split_ifs with hpos
  · have hr0 : V.getD 0 0 ∈ G.vertices := (hV_mem _).mp (by
      rw [List.getD_eq_getElem V 0 hpos]; exact List.getElem_mem _)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hall, hsum⟩
      have : Nonempty {w // w ∈ G.vertices} := ⟨⟨V.getD 0 0, hr0⟩⟩
      refine ⟨⟨fun u v => ?_⟩, by rw [hdeg_sum_eq] at hsum; omega⟩
      obtain ⟨_, hru⟩ := hfstep_sub V.length (V.getD 0 0) hr0 u.1 (hall u.1 ((hV_mem u.1).mpr u.2))
      obtain ⟨_, hrv⟩ := hfstep_sub V.length (V.getD 0 0) hr0 v.1 (hall v.1 ((hV_mem v.1).mpr v.2))
      exact hru.symm.trans hrv
    · rintro ⟨hconn, hcard⟩
      refine ⟨fun v hv => ?_, by rw [hdeg_sum_eq]; omega⟩
      obtain ⟨p⟩ := hconn.preconnected ⟨V.getD 0 0, hr0⟩ ⟨v, (hV_mem v).mp hv⟩
      have hplen : p.toPath.1.length ≤ V.length := by
        have hnd := p.toPath.2.support_nodup
        have hle := hnd.length_le_card
        rw [SimpleGraph.Walk.length_support, hcardV] at hle; omega
      exact hfstep_walk V.length (V.getD 0 0) hr0 ⟨v, (hV_mem v).mp hv⟩ p.toPath.1 hplen
  · constructor
    · intro h; simp at h
    · rintro ⟨hconn, _⟩
      obtain ⟨v⟩ := hconn.nonempty
      have : 0 < V.length := List.length_pos_of_mem ((hV_mem v.1).mpr v.2)
      omega

private theorem primrec_frame_local : Primrec (frame : List Bool → List Bool) := by
  have hstep : Primrec (fun p : List Bool × (Bool × List Bool) => true :: p.2.1 :: p.2.2) :=
    Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have hfold : Primrec (fun w : List Bool =>
      w.foldr (fun b acc => true :: b :: acc) ([] : List Bool)) :=
    Primrec.list_foldr Primrec.id (Primrec.const ([] : List Bool)) hstep.to₂
  have hmap : Primrec (fun w : List Bool => w.flatMap fun b => [true, b]) :=
    hfold.of_eq fun w => by
      induction w with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, ih]
  exact (Primrec.list_append.comp hmap (Primrec.const [false])).of_eq fun _ => rfl

private theorem primrec_encGraph_local : Primrec (fun G : Graph => encGraph G) := by
  have hNat : Primrec (fun n : ℕ => encNat n) := Turing.PartrecToTM2.primrec_bits.of_eq fun _ => rfl
  have hPair : ∀ {α β : Type} [Primcodable α] [Primcodable β]
      {encA : α ↪ List Bool} {encB : β ↪ List Bool},
      Primrec (fun a => encA a) → Primrec (fun b => encB b) →
      Primrec (fun p : α × β => encPair encA encB p) := fun hA hB =>
    (Primrec.list_append.comp (primrec_frame_local.comp (hA.comp Primrec.fst))
      (hB.comp Primrec.snd)).of_eq fun _ => rfl
  have hList : ∀ {α : Type} [Primcodable α] {encA : α ↪ List Bool},
      Primrec (fun a => encA a) → Primrec (fun l : List α => encList encA l) := by
    intro α _ encA hA
    have hstep : Primrec₂ (fun (_ : List α) (p : α × List Bool) => frame (encA p.1) ++ p.2) :=
      (Primrec.list_append.comp (primrec_frame_local.comp (hA.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)).to₂
    exact (Primrec.list_foldr Primrec.id (Primrec.const ([] : List Bool)) hstep).of_eq fun l => by
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [id_eq, List.foldr_cons, encList_cons]
        exact congrArg (frame (encA a) ++ ·) ih
  have he : Primrec (fun p : List ℕ × List (ℕ × ℕ) =>
      encPair (encList encNat) (encList (encPair encNat encNat)) p) :=
    hPair (hList hNat) (hList (hPair hNat hNat))
  exact (he.comp (primrec_graph_vertices.pair primrec_graph_edges)).of_eq fun _ => rfl

private theorem isRE_of_primrec_pred {P : Graph → Bool} (hP : Primrec P)
    {G₀ : Graph} (hG₀ : P G₀ = true) :
    IsRecursivelyEnumerable {G : Graph | P G = true} := by
  right
  let enum : ℕ → Graph := fun n =>
    match Encodable.decode (α := Graph) n with
    | some G => if P G then G else G₀
    | none => G₀
  have henum_prim : Primrec enum := by
    have hdec : Primrec (Encodable.decode (α := Graph)) := Primrec.decode
    have hcase : Primrec₂ (fun (_ : ℕ) (G : Graph) => if P G = true then G else G₀) :=
      (Primrec.ite (Primrec.eq.comp (hP.comp Primrec.snd) (Primrec.const true))
        Primrec.snd (Primrec.const G₀)).to₂
    exact (Primrec.option_casesOn hdec (Primrec.const G₀) hcase).of_eq fun n => by
      dsimp only [enum]; cases Encodable.decode (α := Graph) n <;> simp
  refine ⟨enum, isComputable_of_computable_sim
    ((primrec_encGraph_local.comp henum_prim).comp Primrec.list_length).to_comp
    (fun n => by simp [encUnary_apply]), ?_⟩
  ext G
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only [enum]
    cases h : Encodable.decode (α := Graph) n with
    | none => exact hG₀
    | some G' =>
      by_cases hp : P G' = true
      · simp [hp]
      · simp [hp, hG₀]
  · intro hPG
    refine ⟨Encodable.encode G, ?_⟩
    simp [enum, Encodable.encodek, hPG]

/-- The class of all finite star graphs `K_{1, n}` (`n ≥ 0`), i.e., trees with at most one vertex
of degree `≥ 2`. -/
@[expose]
def starTreeClass : Set Graph :=
  {T : Graph | T.induced.IsTree ∧
    ∃ c : {v // v ∈ T.vertices}, ∀ u w : {v // v ∈ T.vertices}, T.induced.Adj u w → u = c ∨ w = c}

private def isStarTreeBool (G : Graph) : Bool :=
  isTreeBool G &&
    (graphVerts G).any fun c =>
      (graphVerts G).all fun u =>
        (treeNbrs G u).all fun w => decide (u = c) || decide (w = c)

private theorem primrec_isStarTreeBool : Primrec isStarTreeBool := by
  have hinner2 : Primrec₂ (fun (q : (Graph × ℕ) × ℕ) (w : ℕ) =>
      decide (q.2 = q.1.2) || decide (w = q.1.2)) :=
    (primrec_bool_or.comp
      (primrec_decide_eq_local
        (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (primrec_decide_eq_local Primrec.snd
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to₂
  have hinner1 : Primrec₂ (fun (p : Graph × ℕ) (u : ℕ) =>
      (treeNbrs p.1 u).all fun w => decide (u = p.2) || decide (w = p.2)) :=
    (primrec_list_all_local (primrec_treeNbrs.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      hinner2).to₂
  have hany : Primrec (fun G =>
      (graphVerts G).any fun c =>
        (graphVerts G).all fun u =>
          (treeNbrs G u).all fun w => decide (u = c) || decide (w = c)) :=
    primrec_list_any_local primrec_graphVerts
      (primrec_list_all_local (primrec_graphVerts.comp Primrec.fst) hinner1).to₂
  exact primrec_bool_and.comp primrec_isTreeBool hany

/-- **Non-vacuity of `thm_main` (tractable branch)**: `starTreeClass` (all finite stars `K_{1, n}`)
is a recursively enumerable matching-splittable tree class, so `ParitySub starTreeClass` lies in
`P` and `FPT`. -/
theorem nonvacuity_trees_tractable :
    IsRecursivelyEnumerable starTreeClass ∧ IsTreeClass starTreeClass ∧
      IsMatchingSplittable starTreeClass ∧
      ParitySub starTreeClass ∈ P (encSubInstanceOn starTreeClass) ∧
      ParitySub starTreeClass ∈ FPT (encSubInstanceOn starTreeClass) (paramSub starTreeClass) := by
  classical
  have hTree : IsTreeClass starTreeClass := by
    refine ⟨fun T₁ T₂ ⟨e⟩ => ?_, fun _ hT => hT.1⟩
    constructor
    · rintro ⟨hT₁, c, hc⟩
      refine ⟨isTree_of_iso e.symm hT₁, e c, fun u w hadj => ?_⟩
      rcases hc (e.symm u) (e.symm w) (e.symm.map_rel_iff.mpr hadj) with h | h
      · left; exact (e.apply_symm_apply u).symm.trans (congrArg e h)
      · right; exact (e.apply_symm_apply w).symm.trans (congrArg e h)
    · rintro ⟨hT₂, c, hc⟩
      refine ⟨isTree_of_iso e hT₂, e.symm c, fun u w hadj => ?_⟩
      rcases hc (e u) (e w) (e.map_rel_iff.mpr hadj) with h | h
      · left; exact (e.symm_apply_apply u).symm.trans (congrArg e.symm h)
      · right; exact (e.symm_apply_apply w).symm.trans (congrArg e.symm h)
  have hMS : IsMatchingSplittable starTreeClass := by
    refine ⟨1, fun T ⟨_, c, hc⟩ => ⟨{c}, by simp, fun v u₁ u₂ h1 _ => ?_⟩⟩
    exfalso
    rcases hc v.1 u₁.1 h1 with h | h
    · exact v.2 (Finset.mem_singleton.mpr h)
    · exact u₁.2 (Finset.mem_singleton.mpr h)
  have heq_set : starTreeClass = {G : Graph | isStarTreeBool G = true} := by
    ext G
    simp only [starTreeClass, Set.mem_ofPred_eq, isStarTreeBool, Bool.and_eq_true,
      isTreeBool_eq_true_iff, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hT, c, hc⟩
      refine ⟨hT, c.1, (mem_graphVerts_iff G c.1).mpr c.2, fun u hu w hw => ?_⟩
      have huV := (mem_graphVerts_iff G u).mp hu
      have hwspec := (mem_treeNbrs_iff G u w).mp hw
      rcases hc ⟨u, huV⟩ ⟨w, hwspec.1⟩ hwspec.2 with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    · rintro ⟨hT, c, hcV, hall⟩
      refine ⟨hT, ⟨c, (mem_graphVerts_iff G c).mp hcV⟩, fun u w hadj => ?_⟩
      rcases hall u.1 ((mem_graphVerts_iff G u.1).mpr u.2) w.1
          ((mem_treeNbrs_iff G u.1 w.1).mpr ⟨w.2, hadj⟩) with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  have hG0 : isStarTreeBool ⟨[0], []⟩ = true := by
    rw [show isStarTreeBool ⟨[0], []⟩ = true ↔ (⟨[0], []⟩ : Graph) ∈ starTreeClass by
      rw [heq_set]; rfl]
    have : Nonempty {v // v ∈ ({ vertices := [0], edges := [] } : Graph).vertices} :=
      ⟨⟨0, List.mem_singleton.mpr rfl⟩⟩
    refine ⟨⟨⟨fun u v => by
      have hu : u.1 = 0 := List.mem_singleton.mp u.2
      have hv : v.1 = 0 := List.mem_singleton.mp v.2
      have : u = v := Subtype.ext (hu.trans hv.symm)
      subst this; exact SimpleGraph.Reachable.refl _⟩, fun u p hp => by
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons hadj _ => rcases hadj.2 with h | h <;> cases h⟩,
      ⟨0, List.mem_singleton.mpr rfl⟩,
      fun _ _ hadj => by rcases hadj.2 with h | h <;> cases h⟩
  have hRE : IsRecursivelyEnumerable starTreeClass := by
    rw [heq_set]
    exact isRE_of_primrec_pred primrec_isStarTreeBool hG0
  have ⟨hP, hFPT⟩ := (thm_main hRE hTree).1 hMS
  exact ⟨hRE, hTree, hMS, hP, hFPT⟩

/-- The class of all finite trees. -/
@[expose]
def allTreesClass : Set Graph :=
  {T : Graph | T.induced.IsTree}

private def pathGraphN (n : ℕ) : Graph where
  vertices := List.range n
  edges := (List.range (n - 1)).map fun i => (i, i + 1)

private theorem pathGraphN_isTree {n : ℕ} (hn : 1 ≤ n) : (pathGraphN n).induced.IsTree := by
  classical
  have hadj_iff : ∀ u v : {w // w ∈ (pathGraphN n).vertices},
      (pathGraphN n).induced.Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by
    intro u v
    have hu : u.1 < n := List.mem_range.mp u.2
    have hv : v.1 < n := List.mem_range.mp v.2
    change u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ (pathGraphN n).edges ∨ (v.1, u.1) ∈ (pathGraphN n).edges) ↔ _
    simp only [pathGraphN, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨i, _, hi1, hi2⟩ | ⟨i, _, hi1, hi2⟩⟩
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · rintro (h | h)
      · exact ⟨by omega, Or.inl ⟨u.1, by omega, rfl, h⟩⟩
      · exact ⟨by omega, Or.inr ⟨v.1, by omega, rfl, h⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  have hconn : (pathGraphN n).induced.Connected := by
    have : Nonempty {w // w ∈ (pathGraphN n).vertices} := ⟨⟨0, List.mem_range.mpr (by omega)⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreach0 : ∀ k (hk : k < n),
        (pathGraphN n).induced.Reachable ⟨0, List.mem_range.mpr (by omega)⟩
          ⟨k, List.mem_range.mpr hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable ((hadj_iff _ _).mpr (Or.inl rfl)))
    exact (hreach0 u.1 (List.mem_range.mp u.2)).symm.trans (hreach0 v.1 (List.mem_range.mp v.2))
  have hcardV : Fintype.card {w // w ∈ (pathGraphN n).vertices} = n := by
    have hnd : (pathGraphN n).vertices.Nodup := List.nodup_range
    calc Fintype.card {w // w ∈ (pathGraphN n).vertices}
        = Fintype.card (pathGraphN n).vertices.toFinset := Fintype.card_congr
          { toFun := fun v => ⟨v.1, List.mem_toFinset.mpr v.2⟩
            invFun := fun v => ⟨v.1, List.mem_toFinset.mp v.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      _ = (pathGraphN n).vertices.toFinset.card := Fintype.card_coe _
      _ = (pathGraphN n).vertices.length := List.toFinset_card_of_nodup hnd
      _ = n := List.length_range
  have hcardE : Fintype.card (pathGraphN n).induced.edgeSet = n - 1 := by
    let f : Fin (n - 1) → (pathGraphN n).induced.edgeSet := fun i =>
      ⟨s(⟨i.1, List.mem_range.mpr (by omega)⟩, ⟨i.1 + 1, List.mem_range.mpr (by omega)⟩),
        (hadj_iff _ _).mpr (Or.inl rfl)⟩
    have hf_inj : Function.Injective f := fun i j hij => by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by have := congrArg Subtype.val h1; dsimp at this; omega)
      · exact Fin.ext (by
          have a1 := congrArg Subtype.val h1; have a2 := congrArg Subtype.val h2
          dsimp at a1 a2; omega)
    have hf_surj : Function.Surjective f := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases (hadj_iff u v).mp he with h | h
        · have hu : u.1 < n - 1 := by have := List.mem_range.mp v.2; omega
          refine ⟨⟨u.1, hu⟩, Subtype.ext ?_⟩
          simp only [f]
          have hv : (⟨u.1 + 1, List.mem_range.mpr (by omega)⟩ :
              {w // w ∈ (pathGraphN n).vertices}) = v := Subtype.ext h
          rw [hv]
        · have hv : v.1 < n - 1 := by have := List.mem_range.mp u.2; omega
          refine ⟨⟨v.1, hv⟩, Subtype.ext ?_⟩
          simp only [f]
          have hu : (⟨v.1 + 1, List.mem_range.mpr (by omega)⟩ :
              {w // w ∈ (pathGraphN n).vertices}) = u := Subtype.ext h
          rw [hu, Sym2.eq_swap]
    rw [← Fintype.card_fin (n - 1)]
    exact (Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm
  exact ⟨hconn, by rw [hcardE, hcardV]; omega⟩

/-- **Non-vacuity of `thm_main` (intractable branch)**: `allTreesClass` (all finite trees) is a
recursively enumerable non-matching-splittable tree class, so `ParitySub allTreesClass` is
`⊕W[1]`-complete. -/
theorem nonvacuity_trees_intractable :
    IsRecursivelyEnumerable allTreesClass ∧ IsTreeClass allTreesClass ∧
      ¬IsMatchingSplittable allTreesClass ∧
      ParityW1Complete (encSubInstanceOn allTreesClass) (paramSub allTreesClass)
        (ParitySub allTreesClass) := by
  classical
  have hTree : IsTreeClass allTreesClass :=
    ⟨fun _ _ ⟨e⟩ => ⟨fun h => isTree_of_iso e.symm h, fun h => isTree_of_iso e h⟩, fun _ hT => hT⟩
  have hRE : IsRecursivelyEnumerable allTreesClass := by
    have heq : allTreesClass = {G : Graph | isTreeBool G = true} := by
      ext G; simp [allTreesClass, isTreeBool_eq_true_iff]
    rw [heq]
    exact isRE_of_primrec_pred primrec_isTreeBool
      ((isTreeBool_eq_true_iff (pathGraphN 1)).mpr (pathGraphN_isTree le_rfl))
  have hNotMS : ¬IsMatchingSplittable allTreesClass := by
    rintro ⟨B, hB⟩
    let P := pathGraphN (3 * (B + 1))
    obtain ⟨S, hScard, hSm⟩ := hB P (pathGraphN_isTree (by omega))
    -- Pigeonhole on `B + 1` disjoint triples `{3*i, 3*i + 1, 3*i + 2}`: some triple avoids `S`.
    let hit : Finset (Fin (B + 1)) :=
      S.image fun v => ⟨v.1 / 3, by have := List.mem_range.mp v.2; omega⟩
    have hhit_lt : hit.card < (Finset.univ : Finset (Fin (B + 1))).card := by
      have h1 : hit.card ≤ S.card := Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hhit_lt
    have hi_lt : i.1 < B + 1 := i.2
    have hnotS : ∀ r (hr : r < 3), (⟨3 * i.1 + r, List.mem_range.mpr (by omega)⟩ :
        {w // w ∈ P.vertices}) ∉ (S : Set {w // w ∈ P.vertices}) := by
      intro r hr hm
      apply hi
      refine Finset.mem_image.mpr ⟨⟨3 * i.1 + r, List.mem_range.mpr (by omega)⟩, hm, ?_⟩
      exact Fin.ext (by dsimp only; omega)
    have hadj : ∀ a (ha : a + 1 < 3 * (B + 1)),
        P.induced.Adj ⟨a, List.mem_range.mpr (by omega)⟩ ⟨a + 1, List.mem_range.mpr ha⟩ := by
      intro a ha
      change a ≠ a + 1 ∧ ((a, a + 1) ∈ P.edges ∨ (a + 1, a) ∈ P.edges)
      exact ⟨by omega, Or.inl (List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩)⟩
    have heq := hSm ⟨⟨3 * i.1 + 1, List.mem_range.mpr (by omega)⟩, hnotS 1 (by omega)⟩
      ⟨⟨3 * i.1, List.mem_range.mpr (by omega)⟩, hnotS 0 (by omega)⟩
      ⟨⟨3 * i.1 + 2, List.mem_range.mpr (by omega)⟩, hnotS 2 (by omega)⟩
      (hadj (3 * i.1) (by omega)).symm (hadj (3 * i.1 + 1) (by omega))
    have hval := congrArg (fun z : {w // w ∈ P.vertices} => z.1) (congrArg Subtype.val heq)
    dsimp only at hval; omega
  exact ⟨hRE, hTree, hNotMS, (thm_main hRE hTree).2 hNotMS⟩

end NonVacuityWitnesses

end Papers.arxiv_2301_01696
