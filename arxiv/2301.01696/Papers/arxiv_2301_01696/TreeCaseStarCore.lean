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

public import Papers.arxiv_2301_01696.TreeCaseStarDef
public import Papers.arxiv_2301_01696.TreeQuotientHostDef

import Mathlib.Tactic.Linarith

/-!
# Section 4.2 (Unbounded Star Number): Core Specification, Soundness, and Completeness

This module proves that any `StarWitness` extracted by `findCaseStar` defines a valid
`QuotientCoreSpec T (starQ k d) (starCoreMap k d rays)` with at most `2` fracture blocks per
pattern vertex, and establishes soundness and completeness of `findCaseStar`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 4. Star Witness, Core Specification, Soundness, and Completeness -/

section StarCore

/-- Extracted witness for Section 4.2: a source `s ∈ V(T)` with a list `rays` of at least
`6 * (2k)^2` rays of exact length `d ≥ 3` starting at distinct neighbours of `s`. -/
structure StarWitness (T : Graph) (k d s : ℕ) (rays : List (List ℕ)) : Prop where
  hk : 2 ≤ k
  hd : 3 ≤ d
  hs : s ∈ T.vertices
  hlen : 6 * (2 * k * (2 * k)) ≤ rays.length
  hray : ∀ j (hj : j < rays.length),
    rays[j].length = d + 1 ∧
    ∃ w ∈ T.vertices, rayEndLen T s w = some rays[j]
  hfirst_nd : (rays.map fun r => r.getD 1 0).Nodup

/-- Two rays from the same source `s` through distinct first neighbours `w₁ ≠ w₂` in a tree `T`
have completely vertex-disjoint tails and no edges between their tails. -/
theorem rayEndLen_tails_disjoint_and_no_edge {T : Graph} (hT : T.induced.IsTree)
    {s w₁ w₂ : ℕ} (hs : s ∈ T.vertices) (hw₁ : w₁ ∈ T.vertices) (hw₂ : w₂ ∈ T.vertices)
    (hne : w₁ ≠ w₂) {p₁ p₂ : List ℕ}
    (hp₁ : rayEndLen T s w₁ = some p₁) (hp₂ : rayEndLen T s w₂ = some p₂) :
    (∀ i₁ i₂, (hi₁ : 1 ≤ i₁) → (hi₁' : i₁ < p₁.length) →
      (hi₂ : 1 ≤ i₂) → (hi₂' : i₂ < p₂.length) → p₁[i₁] ≠ p₂[i₂]) ∧
    (∀ i₁ i₂, (hi₁ : 1 ≤ i₁) → (hi₁' : i₁ < p₁.length) →
      (hi₂ : 1 ≤ i₂) → (hi₂' : i₂ < p₂.length) → ¬T.toSimpleGraph.Adj p₁[i₁] p₂[i₂]) := by
  have h1 := rayEndLen_eq_some_props hT hs hw₁ hp₁
  have h2 := rayEndLen_eq_some_props hT hs hw₂ hp₂
  have mkPath : ∀ {w : ℕ} {p : List ℕ},
      p.Nodup → (hmem : ∀ x ∈ p, x ∈ T.vertices) →
      p[0]? = some s → p[1]? = some w →
      (∀ i, (hi : i + 1 < p.length) → T.toSimpleGraph.Adj p[i] p[i + 1]) →
      ∀ m (hm1 : 1 ≤ m) (hm2 : m < p.length),
        ∃ (wk : T.induced.Path ⟨s, hs⟩ ⟨p[m]'hm2, hmem _ (List.getElem_mem _)⟩),
          wk.1.length = m ∧ (wk.1.getVert 1).1 = w ∧
          wk.1.support.map Subtype.val = (List.range (m + 1)).map fun t => p.getD t 0 := by
    intro w p hnd hmem hp0 hp1 hadj m hm1 hm2
    let x : Fin (m + 1) → {v // v ∈ T.vertices} := fun t =>
      ⟨p[t.1]'(by omega), hmem _ (List.getElem_mem _)⟩
    have hx_inj : Function.Injective x := fun a b hab =>
      Fin.ext (hnd.getElem_inj_iff.mp (congrArg Subtype.val hab))
    have hx_adj : ∀ t : Fin m, T.induced.Adj (x t.castSucc) (x t.succ) := fun t =>
      hadj t.1 (by omega)
    have hx0 : x 0 = ⟨s, hs⟩ := Subtype.ext (by
      have h0 : p[0]'(by omega) = s := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hp0]
      exact h0)
    have hx1 : (x ⟨1, by omega⟩).1 = w := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hp1]
    have hp_path : (walkOfPath x hx_adj).IsPath := walkOfPath_isPath x hx_inj hx_adj
    have hcopy_path : ((walkOfPath x hx_adj).copy hx0 rfl).IsPath := by
      cases hx0; exact hp_path
    refine ⟨⟨(walkOfPath x hx_adj).copy hx0 rfl, hcopy_path⟩,
      by rw [SimpleGraph.Walk.length_copy, walkOfPath_length],
      by rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert x hx_adj 1 (by omega), hx1], ?_⟩
    rw [SimpleGraph.Walk.support_copy, walkOfPath_support, List.map_map]
    apply List.ext_getElem (by simp)
    intro t ht1 ht2
    have hlt : t < p.length := by simp at ht1; omega
    simp [x, List.getElem?_eq_getElem hlt]
  have hpath_copy : ∀ {u v₁ v₂ : {x // x ∈ T.vertices}} (h : v₁ = v₂)
      (q : T.induced.Walk u v₁), q.IsPath → (q.copy rfl h).IsPath := fun h q hq => by
    subst h; exact hq
  have hdisj : ∀ i₁ i₂, (hi₁ : 1 ≤ i₁) → (hi₁' : i₁ < p₁.length) →
      (hi₂ : 1 ≤ i₂) → (hi₂' : i₂ < p₂.length) → p₁[i₁] ≠ p₂[i₂] := by
    intro i₁ i₂ hi₁ hi₁' hi₂ hi₂' heq
    obtain ⟨wk₁, _, hgv1, _⟩ := mkPath h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1
      h1.2.2.2.2.2.2.1 i₁ hi₁ hi₁'
    obtain ⟨wk₂, _, hgv2, _⟩ := mkPath h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1
      h2.2.2.2.2.2.2.1 i₂ hi₂ hi₂'
    have hend : (⟨p₂[i₂]'hi₂', h2.2.2.2.1 _ (List.getElem_mem _)⟩ : {v // v ∈ T.vertices}) =
        ⟨p₁[i₁]'hi₁', h1.2.2.2.1 _ (List.getElem_mem _)⟩ := Subtype.ext heq.symm
    have wk₂_path : (wk₂.1.copy rfl hend).IsPath := hpath_copy hend wk₂.1 wk₂.2
    have huniq := (hT.existsUnique_path ⟨s, hs⟩ _).unique wk₁.2 wk₂_path
    have h1eq := congrArg (fun p => (p.getVert 1).1) huniq
    rw [hgv1, SimpleGraph.Walk.getVert_copy, hgv2] at h1eq
    exact hne h1eq
  refine ⟨hdisj, ?_⟩
  intro i₁ i₂ hi₁ hi₁' hi₂ hi₂' hadj
  obtain ⟨wk₁, hlen1, hgv1, hsupp1⟩ := mkPath h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1
    h1.2.2.2.2.2.2.1 i₁ hi₁ hi₁'
  obtain ⟨wk₂, _, hgv2, hsupp2⟩ := mkPath h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1
    h2.2.2.2.2.2.2.1 i₂ hi₂ hi₂'
  have hnot_in : (⟨p₂[i₂]'hi₂', h2.2.2.2.1 _ (List.getElem_mem _)⟩ : {v // v ∈ T.vertices}) ∉
      wk₁.1.support := by
    intro hmem
    have hv := List.mem_map_of_mem (f := Subtype.val) hmem
    rw [hsupp1, List.mem_map] at hv
    rcases hv with ⟨t, ht, hteq⟩
    rw [List.mem_range] at ht
    rw [List.getD_eq_getElem _ _ (by omega)] at hteq
    by_cases ht0 : t = 0
    · subst ht0
      have hp10 : p₁[0]'(by omega) = s := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), h1.2.2.2.2.1]
      have hp20 : p₂[0]'(by omega) = s := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), h2.2.2.2.2.1]
      have hidx := h2.2.2.1.getElem_inj_iff.mp (hp20.trans (hp10.symm.trans hteq))
      omega
    · exact hdisj t i₂ (by omega) (by omega) hi₂ hi₂' hteq
  have hadj_ind : T.induced.Adj
      ⟨p₁[i₁]'hi₁', h1.2.2.2.1 _ (List.getElem_mem _)⟩
      ⟨p₂[i₂]'hi₂', h2.2.2.2.1 _ (List.getElem_mem _)⟩ := hadj
  let wext : T.induced.Walk ⟨s, hs⟩ ⟨p₂[i₂]'hi₂', h2.2.2.2.1 _ (List.getElem_mem _)⟩ :=
    wk₁.1.append (SimpleGraph.Walk.cons hadj_ind SimpleGraph.Walk.nil)
  have hwext_path : wext.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hs' : wext.support =
        wk₁.1.support ++ [⟨p₂[i₂]'hi₂', h2.2.2.2.1 _ (List.getElem_mem _)⟩] := by
      simp [wext, SimpleGraph.Walk.support_append]
    rw [hs', List.nodup_append]
    exact ⟨wk₁.2.support_nodup, List.nodup_singleton _, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact fun h => hnot_in (h ▸ ha)⟩
  have huniq := (hT.existsUnique_path ⟨s, hs⟩ _).unique hwext_path wk₂.2
  have h1eq := congrArg (fun p => (p.getVert 1).1) huniq
  have hgv_ext : (wext.getVert 1).1 = w₁ := by
    have hge1 : 1 ≤ wk₁.1.length := by omega
    rw [show wext = wk₁.1.append (SimpleGraph.Walk.cons hadj_ind SimpleGraph.Walk.nil) from rfl,
      SimpleGraph.Walk.getVert_append]
    split_ifs with hlt
    · exact hgv1
    · have h1eq' : wk₁.1.length = 1 := by omega
      have hi1_eq : i₁ = 1 := by omega
      rw [h1eq', Nat.sub_self, SimpleGraph.Walk.getVert_zero]
      dsimp only
      have hp1 : p₁[i₁]'hi₁' = w₁ := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem hi₁', hi1_eq, h1.2.2.2.2.2.1]
      exact hp1
  rw [hgv_ext, hgv2] at h1eq
  exact hne h1eq

/-- Every edge of `starQ k d` (`k ≥ 2`, `d ≥ 3`) is covered by a unique `(v, m, step)` step along
the `6 * (2k)^2` ray paths `starRayImg`. -/
theorem starRayImg_mem_vertices {k d v m step : ℕ} (hk : 2 ≤ k) (hd : 3 ≤ d)
    (hv : v < 2 * k * (2 * k)) (hm : m < 6) (hstep : step < d) :
    starRayImg k d v m step ∈ (starQ k d).vertices := by
  rw [starQ_mem_vertices_iff hk hd]
  simp only [starRayImg_def]
  by_cases h0 : m = 0
  · subst h0; simp only [↓reduceIte]
    exact Or.inl ⟨v, hv, step, by simp only [starSpineStride_def]; omega, rfl⟩
  · by_cases h1 : m = 1
    · subst h1; simp only [h0, ↓reduceIte]
      split_ifs with hs0 hslt
      · exact Or.inl ⟨v, hv, 1, by simp only [starSpineStride_def]; omega, rfl⟩
      · exact Or.inr (Or.inl ⟨v, hv, 0, by omega, step, by omega, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨v, hv, 0, by omega, rfl⟩)
    · by_cases h2 : m = 2
      · subst h2; simp only [h0, h1, ↓reduceIte]
        exact Or.inl ⟨v, hv, d - 1 + step, by simp only [starSpineStride_def]; omega, rfl⟩
      · by_cases h3 : m = 3
        · subst h3; simp only [h0, h1, h2, ↓reduceIte]
          split_ifs with hs0 hslt
          · exact Or.inl ⟨v, hv, d, by simp only [starSpineStride_def]; omega, rfl⟩
          · exact Or.inr (Or.inl ⟨v, hv, 1, by omega, step, by omega, by omega, rfl⟩)
          · exact Or.inr (Or.inr ⟨v, hv, 1, by omega, rfl⟩)
        · by_cases h4 : m = 4
          · subst h4; simp only [h0, h1, h2, h3, ↓reduceIte]
            exact Or.inl ⟨v, hv, 2 * (d - 1) + step, by simp only [starSpineStride_def]; omega, rfl⟩
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
            split_ifs with hs0 hslt
            · exact Or.inl ⟨v, hv, 2 * (d - 1) + 1, by simp only [starSpineStride_def]; omega, rfl⟩
            · exact Or.inr (Or.inl ⟨v, hv, 2, by omega, step, by omega, by omega, rfl⟩)
            · exact Or.inr (Or.inr ⟨v, hv, 2, by omega, rfl⟩)

theorem starRayImg_adj_succ {k d v m step : ℕ} (hd : 3 ≤ d)
    (hv : v < 2 * k * (2 * k)) (hm : m < 6) (hstep : step + 1 < d) :
    (starQ k d).toSimpleGraph.Adj (starRayImg k d v m step) (starRayImg k d v m (step + 1)) := by
  simp only [starRayImg_def]
  by_cases h0 : m = 0
  · subst h0; simp only [↓reduceIte]
    exact starQ_adj_spine hd hv (by omega)
  · by_cases h1 : m = 1
    · subst h1; simp only [h0, ↓reduceIte]
      by_cases hs0 : step = 0
      · subst hs0
        have hlt : 1 + 1 < d := by omega
        simpa [hlt] using starQ_adj_spine_leg (k := k) hd hv (i := 0) (by omega)
      · by_cases hslt : step + 1 + 1 < d
        · have hs1 : step + 1 < d := by omega
          simp only [hs0, hs1, hslt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          exact starQ_adj_leg_step hd hv (by omega) (by omega) (by omega)
        · have heq : step = d - 2 := by omega
          subst heq
          have hne0 : d - 2 ≠ 0 := by omega
          have hlt1 : d - 2 + 1 < d := by omega
          have hlt2 : ¬(d - 2 + 1 + 1 < d) := by omega
          simp only [hne0, hlt1, hlt2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          exact starQ_adj_leg_mid hd hv (by omega)
    · by_cases h2 : m = 2
      · subst h2; simp only [h0, h1, ↓reduceIte]
        have : d - 1 + (step + 1) = (d - 1 + step) + 1 := by omega
        rw [this]; exact starQ_adj_spine hd hv (by omega)
      · by_cases h3 : m = 3
        · subst h3; simp only [h0, h1, h2, ↓reduceIte]
          by_cases hs0 : step = 0
          · subst hs0
            have hlt : 1 + 1 < d := by omega
            have h1d : d - 1 + 1 = d := by omega
            simpa [hlt, h1d] using starQ_adj_spine_leg (k := k) hd hv (i := 1) (by omega)
          · by_cases hslt : step + 1 + 1 < d
            · have hs1 : step + 1 < d := by omega
              simp only [hs0, hs1, hslt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              exact starQ_adj_leg_step hd hv (by omega) (by omega) (by omega)
            · have heq : step = d - 2 := by omega
              subst heq
              have hne0 : d - 2 ≠ 0 := by omega
              have hlt1 : d - 2 + 1 < d := by omega
              have hlt2 : ¬(d - 2 + 1 + 1 < d) := by omega
              simp only [hne0, hlt1, hlt2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              exact starQ_adj_leg_mid hd hv (by omega)
        · by_cases h4 : m = 4
          · subst h4; simp only [h0, h1, h2, h3, ↓reduceIte]
            have : 2 * (d - 1) + (step + 1) = (2 * (d - 1) + step) + 1 := by omega
            rw [this]; exact starQ_adj_spine hd hv (by omega)
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
            by_cases hs0 : step = 0
            · subst hs0
              have hlt : 1 + 1 < d := by omega
              simpa [hlt] using starQ_adj_spine_leg (k := k) hd hv (i := 2) (by omega)
            · by_cases hslt : step + 1 + 1 < d
              · have hs1 : step + 1 < d := by omega
                simp only [hs0, hs1, hslt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
                exact starQ_adj_leg_step hd hv (by omega) (by omega) (by omega)
              · have heq : step = d - 2 := by omega
                subst heq
                have hne0 : d - 2 ≠ 0 := by omega
                have hlt1 : d - 2 + 1 < d := by omega
                have hlt2 : ¬(d - 2 + 1 + 1 < d) := by omega
                simp only [hne0, hlt1, hlt2, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceIte]
                exact starQ_adj_leg_mid hd hv (by omega)

/-- Every undirected edge `{starRayImg k d v m step, starRayImg k d v m (step + 1)}` uniquely
determines `(v, m, step)`. -/
theorem starRayImg_edge_inj {k d v₁ m₁ s₁ v₂ m₂ s₂ : ℕ} (_hk : 2 ≤ k) (hd : 3 ≤ d)
    (hv₁ : v₁ < 2 * k * (2 * k)) (hm₁ : m₁ < 6) (hs₁ : s₁ + 1 < d)
    (hv₂ : v₂ < 2 * k * (2 * k)) (hm₂ : m₂ < 6) (hs₂ : s₂ + 1 < d)
    (heq : ordPair (starRayImg k d v₁ m₁ s₁) (starRayImg k d v₁ m₁ (s₁ + 1)) =
           ordPair (starRayImg k d v₂ m₂ s₂) (starRayImg k d v₂ m₂ (s₂ + 1))) :
    v₁ = v₂ ∧ m₁ = m₂ ∧ s₁ = s₂ := by
  -- Classify each edge by its type: spine-spine (`m ∈ {0,2,4}`), spine-leg (`s = 0`),
  -- leg-leg (`1 ≤ s < d-2`), or leg-mid (`s = d-2`).
  have hclass : ∀ v m s, v < 2 * k * (2 * k) → m < 6 → s + 1 < d →
      let a := starRayImg k d v m s
      let b := starRayImg k d v m (s + 1)
      let B1 := 2 * k * (2 * k) * starSpineStride d
      let B2 := B1 + 3 * (2 * k * (2 * k)) * (d - 2)
      (a < B1 ∧ b < B1 ∧ (m = 0 ∨ m = 2 ∨ m = 4) ∧
        a = starSpineVert d v ((m / 2) * (d - 1) + s) ∧
        b = starSpineVert d v ((m / 2) * (d - 1) + s + 1)) ∨
      (a < B1 ∧ B1 ≤ b ∧ b < B2 ∧ (m = 1 ∨ m = 3 ∨ m = 5) ∧ s = 0 ∧
        b = starLegVert k d v (m / 2) 1) ∨
      (B1 ≤ a ∧ a < B2 ∧ B1 ≤ b ∧ b < B2 ∧ (m = 1 ∨ m = 3 ∨ m = 5) ∧ 1 ≤ s ∧ s + 2 < d ∧
        a = starLegVert k d v (m / 2) s ∧ b = starLegVert k d v (m / 2) (s + 1)) ∨
      (B1 ≤ a ∧ a < B2 ∧ B2 ≤ b ∧ (m = 1 ∨ m = 3 ∨ m = 5) ∧ s = d - 2 ∧
        a = starLegVert k d v (m / 2) (d - 2)) := by
    intro v m s hv hm hs
    have hsp : ∀ t, t < starSpineStride d →
        starSpineVert d v t < 2 * k * (2 * k) * starSpineStride d :=
      fun t ht => starSpineVert_lt hv ht
    have hlg : ∀ i t, i < 3 → 1 ≤ t → t ≤ d - 2 →
        2 * k * (2 * k) * starSpineStride d ≤ starLegVert k d v i t ∧
        starLegVert k d v i t <
          2 * k * (2 * k) * starSpineStride d + 3 * (2 * k * (2 * k)) * (d - 2) :=
      fun i t hi h1 h2 => starLegVert_bounds hd hv hi h1 h2
    have hmd : ∀ i, 2 * k * (2 * k) * starSpineStride d + 3 * (2 * k * (2 * k)) * (d - 2) ≤
        starMidVertNat k d v i := fun i => starMidVertNat_ge k d v i
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · left; refine ⟨hsp _ (by simp only [starSpineStride_def]; omega),
        hsp _ (by simp only [starSpineStride_def]; omega),
        Or.inl rfl, by simp [starRayImg_def], by simp [starRayImg_def]⟩
    · by_cases hs0 : s = 0
      · subst hs0; right; left
        have hlt : 1 + 1 < d := by omega
        have hb := hlg 0 1 (by omega) le_rfl (by omega)
        refine ⟨by simpa [starRayImg_def] using hsp 1 (by simp only [starSpineStride_def]; omega),
          by simpa [starRayImg_def, hlt] using hb.1, by simpa [starRayImg_def, hlt] using hb.2,
          Or.inl rfl, rfl, by simp [starRayImg_def, hlt]⟩
      · by_cases hs2 : s + 2 < d
        · right; right; left
          have ha := hlg 0 s (by omega) (by omega) (by omega)
          have hb := hlg 0 (s + 1) (by omega) (by omega) (by omega)
          refine ⟨by simpa [starRayImg_def, hs0, show s + 1 < d by omega] using ha.1,
            by simpa [starRayImg_def, hs0, show s + 1 < d by omega] using ha.2,
            by simpa [starRayImg_def, hs2] using hb.1, by simpa [starRayImg_def, hs2] using hb.2,
            Or.inl rfl, by omega, hs2, by simp [starRayImg_def, hs0, show s + 1 < d by omega],
            by simp [starRayImg_def, hs2]⟩
        · right; right; right
          have hse : s = d - 2 := by omega
          subst hse
          have hne0 : d - 2 ≠ 0 := by omega
          have hlt1 : d - 2 + 1 < d := by omega
          have hlt2 : ¬(d - 2 + 1 + 1 < d) := by omega
          have ha := hlg 0 (d - 2) (by omega) (by omega) le_rfl
          have hb := hmd 0
          refine ⟨by simpa [starRayImg_def, hne0, hlt1] using ha.1,
            by simpa [starRayImg_def, hne0, hlt1] using ha.2,
            by simpa [starRayImg_def, hlt2] using hb,
            Or.inl rfl, rfl, by simp [starRayImg_def, hne0, hlt1]⟩
    · left; refine ⟨hsp _ (by simp only [starSpineStride_def]; omega),
        hsp _ (by simp only [starSpineStride_def]; omega),
        Or.inr (Or.inl rfl), by simp [starRayImg_def], by simp [starRayImg_def, Nat.add_assoc]⟩
    · by_cases hs0 : s = 0
      · subst hs0; right; left
        have hlt : 1 + 1 < d := by omega
        have hb := hlg 1 1 (by omega) le_rfl (by omega)
        refine ⟨by simpa [starRayImg_def] using hsp d (by simp only [starSpineStride_def]; omega),
          by simpa [starRayImg_def, hlt] using hb.1, by simpa [starRayImg_def, hlt] using hb.2,
          Or.inr (Or.inl rfl), rfl, by simp [starRayImg_def, hlt]⟩
      · by_cases hs2 : s + 2 < d
        · right; right; left
          have ha := hlg 1 s (by omega) (by omega) (by omega)
          have hb := hlg 1 (s + 1) (by omega) (by omega) (by omega)
          refine ⟨by simpa [starRayImg_def, hs0, show s + 1 < d by omega] using ha.1,
            by simpa [starRayImg_def, hs0, show s + 1 < d by omega] using ha.2,
            by simpa [starRayImg_def, hs2] using hb.1, by simpa [starRayImg_def, hs2] using hb.2,
            Or.inr (Or.inl rfl), by omega, hs2, by simp [starRayImg_def, hs0, show s +
              1 < d by omega],
            by simp [starRayImg_def, hs2]⟩
        · right; right; right
          have hse : s = d - 2 := by omega
          subst hse
          have hne0 : d - 2 ≠ 0 := by omega
          have hlt1 : d - 2 + 1 < d := by omega
          have hlt2 : ¬(d - 2 + 1 + 1 < d) := by omega
          have ha := hlg 1 (d - 2) (by omega) (by omega) le_rfl
          have hb := hmd 1
          refine ⟨by simpa [starRayImg_def, hne0, hlt1] using ha.1,
            by simpa [starRayImg_def, hne0, hlt1] using ha.2,
            by simpa [starRayImg_def, hlt2] using hb,
            Or.inr (Or.inl rfl), rfl, by simp [starRayImg_def, hne0, hlt1]⟩
    · left; refine ⟨hsp _ (by simp only [starSpineStride_def]; omega),
        hsp _ (by simp only [starSpineStride_def]; omega),
        Or.inr (Or.inr rfl), by simp [starRayImg_def], by simp [starRayImg_def, Nat.add_assoc]⟩
    · by_cases hs0 : s = 0
      · subst hs0; right; left
        have hlt : 1 + 1 < d := by omega
        have hb := hlg 2 1 (by omega) le_rfl (by omega)
        have hsp2 := hsp (2 * (d - 1) + 1) (by simp only [starSpineStride_def]; omega)
        refine ⟨by simpa [starRayImg_def] using hsp2,
          by simpa [starRayImg_def, hlt] using hb.1, by simpa [starRayImg_def, hlt] using hb.2,
          Or.inr (Or.inr rfl), rfl, by simp [starRayImg_def, hlt]⟩
      · by_cases hs2 : s + 2 < d
        · right; right; left
          have ha := hlg 2 s (by omega) (by omega) (by omega)
          have hb := hlg 2 (s + 1) (by omega) (by omega) (by omega)
          refine ⟨by simpa [starRayImg_def, hs0, show s + 1 < d by omega] using ha.1,
            by simpa [starRayImg_def, hs0, show s + 1 < d by omega] using ha.2,
            by simpa [starRayImg_def, hs2] using hb.1, by simpa [starRayImg_def, hs2] using hb.2,
            Or.inr (Or.inr rfl), by omega, hs2, by simp [starRayImg_def, hs0, show s +
              1 < d by omega],
            by simp [starRayImg_def, hs2]⟩
        · right; right; right
          have hse : s = d - 2 := by omega
          subst hse
          have hne0 : d - 2 ≠ 0 := by omega
          have hlt1 : d - 2 + 1 < d := by omega
          have hlt2 : ¬(d - 2 + 1 + 1 < d) := by omega
          have ha := hlg 2 (d - 2) (by omega) (by omega) le_rfl
          have hb := hmd 2
          refine ⟨by simpa [starRayImg_def, hne0, hlt1] using ha.1,
            by simpa [starRayImg_def, hne0, hlt1] using ha.2,
            by simpa [starRayImg_def, hlt2] using hb,
            Or.inr (Or.inr rfl), rfl, by simp [starRayImg_def, hne0, hlt1]⟩
  have hc1 := hclass v₁ m₁ s₁ hv₁ hm₁ hs₁
  have hc2 := hclass v₂ m₂ s₂ hv₂ hm₂ hs₂
  rcases ordPair_eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases hc1 with ⟨a1, b1, em1, ea1, eb1⟩ | ⟨a1, b1l, b1u, em1, es1, eb1⟩ |
        ⟨a1l, a1u, b1l, b1u, em1, es1l, es1u, ea1, eb1⟩ | ⟨a1l, a1u, b1l, em1, es1, ea1⟩ <;>
    rcases hc2 with ⟨a2, b2, em2, ea2, eb2⟩ | ⟨a2, b2l, b2u, em2, es2, eb2⟩ |
        ⟨a2l, a2u, b2l, b2u, em2, es2l, es2u, ea2, eb2⟩ | ⟨a2l, a2u, b2l, em2, es2, ea2⟩
  all_goals try omega
  · rw [ea1, ea2] at ha
    rcases em1 with rfl | rfl | rfl <;> rcases em2 with rfl | rfl | rfl <;>
      (have hsp := starSpineVert_inj (by simp only [starSpineStride_def]; omega)
          (by simp only [starSpineStride_def]; omega) ha;
       exact ⟨hsp.1, by omega, by omega⟩)
  · rw [eb1, eb2] at hb
    have hlg := starLegVert_inj hd (by omega) (by omega) le_rfl (by omega) le_rfl (by omega) hb
    exact ⟨hlg.1, by omega, by omega⟩
  · rw [ea1, ea2] at ha
    have hlg := starLegVert_inj hd (by omega) (by omega) es1l (by omega) es2l (by omega) ha
    exact ⟨hlg.1, by omega, hlg.2.2⟩
  · rw [ea1, ea2] at ha
    have hlg := starLegVert_inj hd (by omega) (by omega) (by omega) le_rfl (by omega) le_rfl ha
    exact ⟨hlg.1, by omega, by omega⟩
  · rw [ea1, eb2] at ha; rw [eb1, ea2] at hb
    rcases em1 with rfl | rfl | rfl <;> rcases em2 with rfl | rfl | rfl <;>
      (have h1 := starSpineVert_inj (by simp only [starSpineStride_def]; omega)
          (by simp only [starSpineStride_def]; omega) ha;
       have h2 := starSpineVert_inj (by simp only [starSpineStride_def]; omega)
          (by simp only [starSpineStride_def]; omega) hb;
       omega)
  · rw [ea1, eb2] at ha; rw [eb1, ea2] at hb
    have h1 := starLegVert_inj hd (by omega) (by omega) es1l (by omega) (by omega) (by omega) ha
    have h2 := starLegVert_inj hd (by omega) (by omega) (by omega) (by omega) es2l (by omega) hb
    omega

/-- Any `StarWitness` produces a valid `QuotientCoreSpec T (starQ k d) (starCoreMap k d rays)`
whose induced fracture `coreFracture` has at most `2` blocks at every vertex of `starQ k d`. -/
theorem starCoreSpec_and_blocks {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays) :
    ∃ hspec : QuotientCoreSpec T (starQ k d) (starCoreMap k d rays),
      ∀ q, (coreFracture hspec).numBlocks q ≤ 2 := by
  set N := 2 * k * (2 * k) with hN_def
  have hN_pos : 0 < N := by rw [hN_def]; nlinarith [hw.hk]
  have hray_at : ∀ v m, v < N → m < 6 →
      let j := 6 * v + m
      let r := rays.getD j []
      r.length = d + 1 ∧ ∃ w ∈ T.vertices, rayEndLen T s w = some r := by
    intro v m hv hm
    have hj : 6 * v + m < rays.length := by have := hw.hlen; omega
    have hget : rays.getD (6 * v + m) [] = rays[6 * v + m]'hj := List.getD_eq_getElem _ _ hj
    dsimp only; rw [hget]; exact hw.hray (6 * v + m) hj
  have hfirst_inj : ∀ j₁ j₂, (h1 : j₁ < rays.length) → (h2 : j₂ < rays.length) →
      (rays[j₁]'h1).getD 1 0 = (rays[j₂]'h2).getD 1 0 → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    have hnd := hw.hfirst_nd
    have h1' : j₁ < (rays.map fun r => r.getD 1 0).length := by simpa using h1
    have h2' : j₂ < (rays.map fun r => r.getD 1 0).length := by simpa using h2
    exact (hnd.getElem_inj_iff (hi := h1') (hj := h2')).mp (by simpa using heq)
  have hcoord_inj : ∀ v₁ m₁ t₁ v₂ m₂ t₂,
      v₁ < N → m₁ < 6 → t₁ < d → v₂ < N → m₂ < 6 → t₂ < d →
      (rays.getD (6 * v₁ + m₁) []).getD (t₁ + 1) 0 =
        (rays.getD (6 * v₂ + m₂) []).getD (t₂ + 1) 0 →
      v₁ = v₂ ∧ m₁ = m₂ ∧ t₁ = t₂ := by
    intro v₁ m₁ t₁ v₂ m₂ t₂ hv₁ hm₁ ht₁ hv₂ hm₂ ht₂ heq
    obtain ⟨hl₁, w₁, hw₁, hr₁⟩ := hray_at v₁ m₁ hv₁ hm₁
    obtain ⟨hl₂, w₂, hw₂, hr₂⟩ := hray_at v₂ m₂ hv₂ hm₂
    have hp₁ := rayEndLen_eq_some_props hT hw.hs hw₁ hr₁
    have hp₂ := rayEndLen_eq_some_props hT hw.hs hw₂ hr₂
    have hj₁ : 6 * v₁ + m₁ < rays.length := by have := hw.hlen; omega
    have hj₂ : 6 * v₂ + m₂ < rays.length := by have := hw.hlen; omega
    have hg1 : (rays.getD (6 * v₁ + m₁) []).getD (t₁ + 1) 0 =
        (rays.getD (6 * v₁ + m₁) [])[t₁ + 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hg2 : (rays.getD (6 * v₂ + m₂) []).getD (t₂ + 1) 0 =
        (rays.getD (6 * v₂ + m₂) [])[t₂ + 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    rw [hg1, hg2] at heq
    by_cases hweq : w₁ = w₂
    · have hw1_eq : (rays[6 * v₁ + m₁]'hj₁).getD 1 0 = w₁ := by
        have hlen1 : (rays[6 * v₁ + m₁]'hj₁).length = d + 1 := by
          rw [← List.getD_eq_getElem rays [] hj₁]; exact hl₁
        rw [List.getD_eq_getElem _ _ (by omega), ← Option.some.injEq,
          ← List.getElem?_eq_getElem (by omega)]
        have h := hp₁.2.2.2.2.2.1; rw [List.getD_eq_getElem rays [] hj₁] at h; exact h
      have hw2_eq : (rays[6 * v₂ + m₂]'hj₂).getD 1 0 = w₂ := by
        have hlen2 : (rays[6 * v₂ + m₂]'hj₂).length = d + 1 := by
          rw [← List.getD_eq_getElem rays [] hj₂]; exact hl₂
        rw [List.getD_eq_getElem _ _ (by omega), ← Option.some.injEq,
          ← List.getElem?_eq_getElem (by omega)]
        have h := hp₂.2.2.2.2.2.1; rw [List.getD_eq_getElem rays [] hj₂] at h; exact h
      have hjeq := hfirst_inj _ _ hj₁ hj₂ (hw1_eq.trans (hweq.trans hw2_eq.symm))
      have hvm : v₁ = v₂ ∧ m₁ = m₂ := ⟨by omega, by omega⟩
      rcases hvm with ⟨rfl, rfl⟩
      have ht := hp₁.2.2.1.getElem_inj_iff.mp heq
      exact ⟨rfl, rfl, by omega⟩
    · exact absurd heq ((rayEndLen_tails_disjoint_and_no_edge hT hw.hs hw₁ hw₂ hweq hr₁ hr₂).1
        (t₁ + 1) (t₂ + 1) (by omega) (by omega) (by omega) (by omega))
  have hmem_coreMap : ∀ x, x ∈ starCoreMap k d rays ↔
      ∃ v < N, ∃ m < 6, ∃ t < d,
        x = ((rays.getD (6 * v + m) []).getD (t + 1) 0, starRayImg k d v m t) := by
    intro x
    simp only [starCoreMap_def, List.mem_flatMap, List.mem_map, List.mem_range, ← hN_def]
    constructor
    · rintro ⟨v, hv, m, hm, t, ht, rfl⟩; exact ⟨v, hv, m, hm, t, ht, rfl⟩
    · rintro ⟨v, hv, m, hm, t, ht, rfl⟩; exact ⟨v, hv, m, hm, t, ht, rfl⟩
  have hnodup_fst : (coreVerts (starCoreMap k d rays)).Nodup := by
    simp only [coreVerts_def, starCoreMap_def]
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [List.mem_range] at hv
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun m hm => ?_, ?_⟩
      · rw [List.mem_range] at hm
        rw [List.map_map]
        exact List.nodup_range.map_on fun t₁ ht₁ t₂ ht₂ heq => by
          rw [List.mem_range] at ht₁ ht₂
          exact (hcoord_inj v m t₁ v m t₂ (by omega) hm ht₁ (by omega) hm ht₂ heq).2.2
      · refine List.Pairwise.imp_of_mem (fun {m₁ m₂} hm₁ hm₂ hne => ?_) List.nodup_range
        rw [List.mem_range] at hm₁ hm₂
        intro x hx₁ hx₂
        simp only [List.mem_map, List.mem_range] at hx₁ hx₂
        rcases hx₁ with ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩
        rcases hx₂ with ⟨_, ⟨t₂, ht₂, rfl⟩, heq⟩
        exact hne (hcoord_inj v m₁ t₁ v m₂ t₂ (by omega) hm₁ ht₁ (by omega) hm₂ ht₂ heq.symm).2.1
    · refine List.Pairwise.imp_of_mem (fun {v₁ v₂} hv₁ hv₂ hne => ?_) List.nodup_range
      rw [List.mem_range] at hv₁ hv₂
      intro x hx₁ hx₂
      simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hx₁ hx₂
      rcases hx₁ with ⟨_, ⟨m₁, hm₁, t₁, ht₁, rfl⟩, rfl⟩
      rcases hx₂ with ⟨_, ⟨m₂, hm₂, t₂, ht₂, rfl⟩, heq⟩
      exact hne (hcoord_inj v₁ m₁ t₁ v₂ m₂ t₂ (by omega) hm₁ ht₁ (by omega) hm₂ ht₂ heq.symm).1
  have hmem_coreVerts : ∀ x, x ∈ coreVerts (starCoreMap k d rays) ↔
      ∃ v < N, ∃ m < 6, ∃ t < d, x = (rays.getD (6 * v + m) []).getD (t + 1) 0 := by
    intro x
    simp only [coreVerts_def, List.mem_map, hmem_coreMap]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨v, hv, m, hm, t, ht, heq⟩, rfl⟩
      exact ⟨v, hv, m, hm, t, ht, (Prod.mk.inj heq).1⟩
    · rintro ⟨v, hv, m, hm, t, ht, rfl⟩
      exact ⟨(_, starRayImg k d v m t), ⟨v, hv, m, hm, t, ht, rfl⟩, rfl⟩
  have hval_at : ∀ v m t, v < N → m < 6 → t < d →
      coreVal (starCoreMap k d rays) ((rays.getD (6 * v + m) []).getD (t + 1) 0) =
        starRayImg k d v m t := fun v m t hv hm ht =>
    coreVal_eq_of_mem hnodup_fst ((hmem_coreMap _).mpr ⟨v, hv, m, hm, t, ht, rfl⟩)
  -- Helper: adjacent core vertices must be consecutive on the same ray.
  have hadj_same_ray : ∀ v₁ m₁ t₁ v₂ m₂ t₂,
      v₁ < N → m₁ < 6 → t₁ < d → v₂ < N → m₂ < 6 → t₂ < d →
      T.toSimpleGraph.Adj ((rays.getD (6 * v₁ + m₁) []).getD (t₁ + 1) 0)
        ((rays.getD (6 * v₂ + m₂) []).getD (t₂ + 1) 0) →
      v₁ = v₂ ∧ m₁ = m₂ ∧ (t₂ = t₁ + 1 ∨ t₁ = t₂ + 1) := by
    intro v₁ m₁ t₁ v₂ m₂ t₂ hv₁ hm₁ ht₁ hv₂ hm₂ ht₂ hadj
    obtain ⟨hl₁, w₁, hw₁, hr₁⟩ := hray_at v₁ m₁ hv₁ hm₁
    obtain ⟨hl₂, w₂, hw₂, hr₂⟩ := hray_at v₂ m₂ hv₂ hm₂
    have hp₁ := rayEndLen_eq_some_props hT hw.hs hw₁ hr₁
    have hp₂ := rayEndLen_eq_some_props hT hw.hs hw₂ hr₂
    have hj₁ : 6 * v₁ + m₁ < rays.length := by have := hw.hlen; omega
    have hj₂ : 6 * v₂ + m₂ < rays.length := by have := hw.hlen; omega
    have hg1 : (rays.getD (6 * v₁ + m₁) []).getD (t₁ + 1) 0 =
        (rays.getD (6 * v₁ + m₁) [])[t₁ + 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hg2 : (rays.getD (6 * v₂ + m₂) []).getD (t₂ + 1) 0 =
        (rays.getD (6 * v₂ + m₂) [])[t₂ + 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    rw [hg1, hg2] at hadj
    by_cases hweq : w₁ = w₂
    · have hw1_eq : (rays[6 * v₁ + m₁]'hj₁).getD 1 0 = w₁ := by
        have hlen1 : (rays[6 * v₁ + m₁]'hj₁).length = d + 1 := by
          rw [← List.getD_eq_getElem rays [] hj₁]; exact hl₁
        rw [List.getD_eq_getElem _ _ (by omega), ← Option.some.injEq,
          ← List.getElem?_eq_getElem (by omega)]
        have h := hp₁.2.2.2.2.2.1; rw [List.getD_eq_getElem rays [] hj₁] at h; exact h
      have hw2_eq : (rays[6 * v₂ + m₂]'hj₂).getD 1 0 = w₂ := by
        have hlen2 : (rays[6 * v₂ + m₂]'hj₂).length = d + 1 := by
          rw [← List.getD_eq_getElem rays [] hj₂]; exact hl₂
        rw [List.getD_eq_getElem _ _ (by omega), ← Option.some.injEq,
          ← List.getElem?_eq_getElem (by omega)]
        have h := hp₂.2.2.2.2.2.1; rw [List.getD_eq_getElem rays [] hj₂] at h; exact h
      have hjeq := hfirst_inj _ _ hj₁ hj₂ (hw1_eq.trans (hweq.trans hw2_eq.symm))
      have hvm : v₁ = v₂ ∧ m₁ = m₂ := ⟨by omega, by omega⟩
      rcases hvm with ⟨rfl, rfl⟩
      -- Within a single ray, no chords exist because `T` is a tree (or by degree 2 / degree 1).
      refine ⟨rfl, rfl, ?_⟩
      set r := rays.getD (6 * v₁ + m₁) []
      have hne_t : t₁ ≠ t₂ := fun h => T.toSimpleGraph.ne_of_adj hadj (by subst h; rfl)
      by_cases hconsec : t₂ = t₁ + 1 ∨ t₁ = t₂ + 1
      · exact hconsec
      · -- WLOG `t₁ < t₂` (else swap); then `r[t₁ + 1]` has degree `2`, so its only neighbours are
        -- `r[t₁]` and `r[t₁ + 2]`.
        have hnbr_of_deg2 : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < r.length) (z : ℕ),
            z ∈ T.vertices → T.toSimpleGraph.Adj (r[i]'(by omega)) z →
            z = r[i - 1]'(by omega) ∨ z = r[i + 1]'hi2 := by
          intro i hi1 hi2 z hz hadjz
          have hdeg := hp₁.2.2.2.2.2.2.2.1 i hi1 hi2
          have hprev : T.toSimpleGraph.Adj (r[i - 1]'(by omega)) (r[i]'(by omega)) := by
            simpa [show i - 1 + 1 = i by omega] using hp₁.2.2.2.2.2.2.1 (i - 1) (by omega)
          have hm_prev : r[i - 1]'(by omega) ∈ treeNbrs T (r[i]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hp₁.2.2.2.1 _ (List.getElem_mem _), hprev.symm⟩
          have hm_next : r[i + 1]'hi2 ∈ treeNbrs T (r[i]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hp₁.2.2.2.1 _ (List.getElem_mem _),
              hp₁.2.2.2.2.2.2.1 i hi2⟩
          have hm_z : z ∈ treeNbrs T (r[i]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hz, hadjz⟩
          have hne_pn : r[i - 1]'(by omega) ≠ r[i + 1]'hi2 := fun h => by
            have := hp₁.2.2.1.getElem_inj_iff.mp h; omega
          rcases List.length_eq_two.mp hdeg with ⟨a1, a2, heql⟩
          rw [heql] at hm_prev hm_next hm_z
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_prev hm_next hm_z
          rcases hm_prev with rfl | rfl <;> rcases hm_next with h | h
          · exact absurd h.symm hne_pn
          · subst h; exact hm_z
          · subst h; exact hm_z.symm
          · exact absurd h.symm hne_pn
        rcases lt_or_gt_of_ne hne_t with hlt | hgt
        · have hz := hnbr_of_deg2 (t₁ + 1) (by omega) (by omega) (r[t₂ + 1]'(by omega))
            (hp₁.2.2.2.1 _ (List.getElem_mem _)) hadj
          rcases hz with h | h <;> have := hp₁.2.2.1.getElem_inj_iff.mp h <;> omega
        · have hz := hnbr_of_deg2 (t₂ + 1) (by omega) (by omega) (r[t₁ + 1]'(by omega))
            (hp₁.2.2.2.1 _ (List.getElem_mem _)) hadj.symm
          rcases hz with h | h <;> have := hp₁.2.2.1.getElem_inj_iff.mp h <;> omega
    · exact absurd hadj ((rayEndLen_tails_disjoint_and_no_edge hT hw.hs hw₁ hw₂ hweq hr₁ hr₂).2
        (t₁ + 1) (t₂ + 1) (by omega) (by omega) (by omega) (by omega))
  have hspec : QuotientCoreSpec T (starQ k d) (starCoreMap k d rays) := by
    refine ⟨hnodup_fst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `core_sub_T`
      intro t ht
      rcases (hmem_coreVerts t).mp ht with ⟨v, hv, m, hm, step, hstep, rfl⟩
      obtain ⟨hl, w, hw', hr⟩ := hray_at v m hv hm
      have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hp.2.2.2.1 _ (List.getElem_mem _)
    · -- `val_mem_Q`
      intro t ht
      rcases (hmem_coreVerts t).mp ht with ⟨v, hv, m, hm, step, hstep, rfl⟩
      rw [hval_at v m step hv hm hstep]
      exact starRayImg_mem_vertices hw.hk hw.hd hv hm hstep
    · -- `edge_maps`
      intro u v hu hv hadj
      rcases (hmem_coreVerts u).mp hu with ⟨v₁, hv₁, m₁, hm₁, t₁, ht₁, rfl⟩
      rcases (hmem_coreVerts v).mp hv with ⟨v₂, hv₂, m₂, hm₂, t₂, ht₂, rfl⟩
      obtain ⟨rfl, rfl, hstep⟩ := hadj_same_ray v₁ m₁ t₁ v₂ m₂ t₂ hv₁ hm₁ ht₁ hv₂ hm₂ ht₂ hadj
      rw [hval_at v₁ m₁ t₁ hv₁ hm₁ ht₁, hval_at v₁ m₁ t₂ hv₁ hm₁ ht₂]
      rcases hstep with rfl | rfl
      · exact starRayImg_adj_succ hw.hd hv₁ hm₁ ht₂
      · exact (starRayImg_adj_succ hw.hd hv₁ hm₁ ht₁).symm
    · -- `edge_inj`
      intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hadj₁ hadj₂ hord
      rcases (hmem_coreVerts u₁).mp hu₁ with ⟨a₁, ha₁, m₁, hm₁, t₁, ht₁, rfl⟩
      rcases (hmem_coreVerts v₁).mp hv₁ with ⟨b₁, hb₁, n₁, hn₁, s₁, hs₁, rfl⟩
      rcases (hmem_coreVerts u₂).mp hu₂ with ⟨a₂, ha₂, m₂, hm₂, t₂, ht₂, rfl⟩
      rcases (hmem_coreVerts v₂).mp hv₂ with ⟨b₂, hb₂, n₂, hn₂, s₂, hs₂, rfl⟩
      obtain ⟨rfl, rfl, h1⟩ := hadj_same_ray a₁ m₁ t₁ b₁ n₁ s₁ ha₁ hm₁ ht₁ hb₁ hn₁ hs₁ hadj₁
      obtain ⟨rfl, rfl, h2⟩ := hadj_same_ray a₂ m₂ t₂ b₂ n₂ s₂ ha₂ hm₂ ht₂ hb₂ hn₂ hs₂ hadj₂
      rw [hval_at a₁ m₁ t₁ ha₁ hm₁ ht₁, hval_at a₁ m₁ s₁ ha₁ hm₁ hs₁,
          hval_at a₂ m₂ t₂ ha₂ hm₂ ht₂, hval_at a₂ m₂ s₂ ha₂ hm₂ hs₂] at hord
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · obtain ⟨rfl, rfl, rfl⟩ := starRayImg_edge_inj hw.hk hw.hd ha₁ hm₁ hs₁ ha₂ hm₂ hs₂ hord
        rfl
      · rw [ordPair_comm (starRayImg k d a₂ m₂ (s₂ + 1))] at hord
        obtain ⟨rfl, rfl, rfl⟩ := starRayImg_edge_inj hw.hk hw.hd ha₁ hm₁ hs₁ ha₂ hm₂ ht₂ hord
        exact ordPair_comm _ _
      · rw [ordPair_comm (starRayImg k d a₁ m₁ (s₁ + 1))] at hord
        obtain ⟨rfl, rfl, rfl⟩ := starRayImg_edge_inj hw.hk hw.hd ha₁ hm₁ ht₁ ha₂ hm₂ hs₂ hord
        exact ordPair_comm _ _
      · rw [ordPair_comm (starRayImg k d a₁ m₁ (s₁ + 1)),
            ordPair_comm (starRayImg k d a₂ m₂ (s₂ + 1))] at hord
        obtain ⟨rfl, rfl, rfl⟩ := starRayImg_edge_inj hw.hk hw.hd ha₁ hm₁ ht₁ ha₂ hm₂ ht₂ hord
        rfl
    · -- `edge_surj`
      intro q₁ q₂ _ _ hadj
      have hd3 := hw.hd
      have hcov : ∀ a b, (a, b) ∈ (starQ k d).edges →
          ∃ v < N, ∃ m < 6, ∃ step, step + 1 < d ∧
            starRayImg k d v m step = a ∧ starRayImg k d v m (step + 1) = b := by
        intro a b hab
        rw [starQ_mem_edges_iff hw.hd] at hab
        rcases hab with ⟨v, hv, t, ht, rfl, rfl⟩ | ⟨v, hv, i, hi, he⟩
        · by_cases ht1 : t < d - 1
          · exact ⟨v, hv, 0, by omega, t, by omega, by simp [starRayImg_def],
            by simp [starRayImg_def]⟩
          · by_cases ht2 : t < 2 * (d - 1)
            · refine ⟨v, hv, 2, by omega, t - (d - 1), by omega, ?_, ?_⟩ <;>
                simp [starRayImg_def] <;> congr 1 <;> omega
            · refine ⟨v, hv, 4, by omega, t - 2 * (d - 1), by omega, ?_, ?_⟩ <;>
                simp [starRayImg_def] <;> congr 1 <;> omega
        · rcases he with ⟨rfl, rfl⟩ | ⟨t, ht1, ht2, rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨v, hv, 2 * i + 1, by omega, 0, by omega, ?_, ?_⟩
            · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
              · simp [starRayImg_def]
              · simp [starRayImg_def]; congr 1; omega
              · simp [starRayImg_def]
            · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
              have hlt : 1 + 1 < d := by omega
              rcases hi3 with rfl | rfl | rfl <;> simp [starRayImg_def, hlt]
          · refine ⟨v, hv, 2 * i + 1, by omega, t, by omega, ?_, ?_⟩
            · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
              have ht0 : t ≠ 0 := by omega
              have htl : t + 1 < d := by omega
              rcases hi3 with rfl | rfl | rfl <;> simp [starRayImg_def, ht0, htl]
            · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
              have htl : t + 1 + 1 < d := by omega
              rcases hi3 with rfl | rfl | rfl <;> simp [starRayImg_def, htl]
          · refine ⟨v, hv, 2 * i + 1, by omega, d - 2, by omega, ?_, ?_⟩
            · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
              have ht0 : d - 2 ≠ 0 := by omega
              have htl : d - 2 + 1 < d := by omega
              rcases hi3 with rfl | rfl | rfl <;> simp [starRayImg_def, ht0, htl]
            · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
              have htl : ¬(d - 2 + 1 + 1 < d) := by omega
              rcases hi3 with rfl | rfl | rfl <;> simp [starRayImg_def, htl]
      rw [Graph.toSimpleGraph_adj] at hadj
      rcases hadj.2 with hdir | hrev
      · obtain ⟨v, hv, m, hm, step, hstep, rfl, rfl⟩ := hcov q₁ q₂ hdir
        obtain ⟨hl, w, hw', hr⟩ := hray_at v m hv hm
        have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
        set r := rays.getD (6 * v + m) []
        refine ⟨r.getD (step + 1) 0, r.getD (step + 2) 0,
          (hmem_coreVerts _).mpr ⟨v, hv, m, hm, step, by omega, rfl⟩,
          (hmem_coreVerts _).mpr ⟨v, hv, m, hm, step + 1, hstep, rfl⟩, ?_,
          hval_at v m step hv hm (by omega), hval_at v m (step + 1) hv hm hstep⟩
        have hg1 : r.getD (step + 1) 0 = r[step + 1]'(by omega) :=
          List.getD_eq_getElem _ _ (by omega)
        have hg2 : r.getD (step + 2) 0 = r[step + 2]'(by omega) :=
          List.getD_eq_getElem _ _ (by omega)
        rw [hg1, hg2]
        exact hp.2.2.2.2.2.2.1 (step + 1) (by omega)
      · obtain ⟨v, hv, m, hm, step, hstep, rfl, rfl⟩ := hcov q₂ q₁ hrev
        obtain ⟨hl, w, hw', hr⟩ := hray_at v m hv hm
        have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
        set r := rays.getD (6 * v + m) []
        refine ⟨r.getD (step + 2) 0, r.getD (step + 1) 0,
          (hmem_coreVerts _).mpr ⟨v, hv, m, hm, step + 1, hstep, rfl⟩,
          (hmem_coreVerts _).mpr ⟨v, hv, m, hm, step, by omega, rfl⟩, ?_,
          hval_at v m (step + 1) hv hm hstep, hval_at v m step hv hm (by omega)⟩
        have hg1 : r.getD (step + 2) 0 = r[step + 2]'(by omega) :=
          List.getD_eq_getElem _ _ (by omega)
        have hg2 : r.getD (step + 1) 0 = r[step + 1]'(by omega) :=
          List.getD_eq_getElem _ _ (by omega)
        rw [hg1, hg2]
        exact (hp.2.2.2.2.2.2.1 (step + 1) (by omega)).symm
    · -- `cross_inj`: any non-core neighbour of a core vertex must be `s` adjacent to `step = 0`,
      -- and `starRayImg k d v m 0` is injective in `(v, m)`.
      intro z y₁ y₂ hzV hzNC hy₁ hy₂ hzy₁ hzy₂ hval_eq
      have hd3 := hw.hd
      rcases (hmem_coreVerts y₁).mp hy₁ with ⟨v₁, hv₁, m₁, hm₁, t₁, ht₁, rfl⟩
      rcases (hmem_coreVerts y₂).mp hy₂ with ⟨v₂, hv₂, m₂, hm₂, t₂, ht₂, rfl⟩
      have hmust0 : ∀ v m t, v < N → m < 6 → t < d →
          T.toSimpleGraph.Adj z ((rays.getD (6 * v + m) []).getD (t + 1) 0) → t = 0 := by
        intro v m t hv hm ht hadjz
        obtain ⟨hl, w, hw', hr⟩ := hray_at v m hv hm
        have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
        set r := rays.getD (6 * v + m) []
        rw [List.getD_eq_getElem _ _ (by omega)] at hadjz
        by_contra ht0
        by_cases hlast : t + 1 = d
        · -- `r[d]` is a leaf (degree 1), so its only neighbour is `r[d - 1] ∈ coreVerts`!
          have hdeg1 : (treeNbrs T (r[t + 1]'(by omega))).length = 1 := by
            have hlrev : r.reverse.headD w = r[d]'(by omega) := by
              cases hlr : r.reverse with
              | nil => exact absurd (List.reverse_eq_nil_iff.mp hlr) (by intro h; simp [h] at hl)
              | cons b bs =>
                have hrev : r = bs.reverse ++ [b] := by simpa using congrArg List.reverse hlr
                have hlen_r : r.length = bs.reverse.length + 1 := by simp [hrev]
                have hd_eq : d = bs.reverse.length := by omega
                simp [hrev, hd_eq]
            have h1 := hp.2.2.2.2.2.2.2.2
            rw [hlrev] at h1
            simpa [hlast] using h1
          have hm1 : r[t]'(by omega) ∈ treeNbrs T (r[t + 1]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hp.2.2.2.1 _ (List.getElem_mem _),
              (hp.2.2.2.2.2.2.1 t (by omega)).symm⟩
          have hmz : z ∈ treeNbrs T (r[t + 1]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hzV, hadjz.symm⟩
          rcases List.length_eq_one_iff.mp hdeg1 with ⟨a, ha⟩
          rw [ha, List.mem_singleton] at hm1 hmz
          have hzeq : z = r[t]'(by omega) := hmz.trans hm1.symm
          have hgd : r.getD (t - 1 + 1) 0 = z := by
            rw [List.getD_eq_getElem _ _ (by omega), hzeq]; congr 1; omega
          exact hzNC ((hmem_coreVerts z).mpr ⟨v, hv, m, hm, t - 1, by omega, hgd.symm⟩)
        · -- `r[t + 1]` has degree 2, so its neighbours are `r[t]` and `r[t + 2]`, both in core.
          have hdeg2 := hp.2.2.2.2.2.2.2.1 (t + 1) (by omega) (by omega)
          have hm_prev : r[t]'(by omega) ∈ treeNbrs T (r[t + 1]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hp.2.2.2.1 _ (List.getElem_mem _),
              (hp.2.2.2.2.2.2.1 t (by omega)).symm⟩
          have hm_next : r[t + 2]'(by omega) ∈ treeNbrs T (r[t + 1]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hp.2.2.2.1 _ (List.getElem_mem _),
              hp.2.2.2.2.2.2.1 (t + 1) (by omega)⟩
          have hm_z : z ∈ treeNbrs T (r[t + 1]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hzV, hadjz.symm⟩
          have hne_pn : r[t]'(by omega) ≠ r[t + 2]'(by omega) := fun h => by
            have := hp.2.2.1.getElem_inj_iff.mp h; omega
          rcases List.length_eq_two.mp hdeg2 with ⟨a1, a2, heql⟩
          rw [heql] at hm_prev hm_next hm_z
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_prev hm_next hm_z
          have hz_or : z = r[t]'(by omega) ∨ z = r[t + 2]'(by omega) := by
            rcases hm_prev with rfl | rfl <;> rcases hm_next with h | h
            · exact absurd h.symm hne_pn
            · subst h; exact hm_z
            · subst h; exact hm_z.symm
            · exact absurd h.symm hne_pn
          rcases hz_or with hzeq | hzeq
          · have hgd : r.getD (t - 1 + 1) 0 = z := by
              rw [List.getD_eq_getElem _ _ (by omega), hzeq]; congr 1; omega
            exact hzNC ((hmem_coreVerts z).mpr ⟨v, hv, m, hm, t - 1, by omega, hgd.symm⟩)
          · have hgd : r.getD (t + 1 + 1) 0 = z :=
              (List.getD_eq_getElem _ _ (by omega)).trans hzeq.symm
            exact hzNC ((hmem_coreVerts z).mpr ⟨v, hv, m, hm, t + 1, by omega, hgd.symm⟩)
      have ht10 : t₁ = 0 := hmust0 v₁ m₁ t₁ hv₁ hm₁ ht₁ hzy₁
      have ht20 : t₂ = 0 := hmust0 v₂ m₂ t₂ hv₂ hm₂ ht₂ hzy₂
      subst ht10; subst ht20
      rw [hval_at v₁ m₁ 0 hv₁ hm₁ (by omega), hval_at v₂ m₂ 0 hv₂ hm₂ (by omega)] at hval_eq
      -- `starRayImg k d v m 0` takes spine indices `0, 1, d-1, d, 2(d-1), 2(d-1)+1`, all distinct!
      have hidx : ∀ v m, m < 6 →
          ∃ t < starSpineStride d, starRayImg k d v m 0 = starSpineVert d v t ∧
            ((m = 0 ∧ t = 0) ∨ (m = 1 ∧ t = 1) ∨ (m = 2 ∧ t = d - 1) ∨
             (m = 3 ∧ t = d) ∨ (m = 4 ∧ t = 2 * (d - 1)) ∨ (m = 5 ∧ t = 2 * (d - 1) + 1)) := by
        intro v m hm
        have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
          Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨1, by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
            Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨d - 1, by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨d, by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        · exact ⟨2 * (d - 1), by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
        · exact ⟨2 * (d - 1) +
          1, by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
      obtain ⟨sp₁, hsp₁, heq₁, hor₁⟩ := hidx v₁ m₁ hm₁
      obtain ⟨sp₂, hsp₂, heq₂, hor₂⟩ := hidx v₂ m₂ hm₂
      rw [heq₁, heq₂] at hval_eq
      obtain ⟨rfl, hspeq⟩ := starSpineVert_inj hsp₁ hsp₂ hval_eq
      have hm_eq : m₁ = m₂ := by
        rcases hor₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hor₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | rfl | omega
      subst hm_eq; rfl
    · -- `core_noIso`
      intro t ht
      have hd3 := hw.hd
      rcases (hmem_coreVerts t).mp ht with ⟨v, hv, m, hm, step, hstep, rfl⟩
      obtain ⟨hl, w, hw', hr⟩ := hray_at v m hv hm
      have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
      set r := rays.getD (6 * v + m) []
      by_cases hs0 : step = 0
      · subst hs0
        refine ⟨r.getD 2 0, (hmem_coreVerts _).mpr ⟨v, hv, m, hm, 1, by omega, rfl⟩, ?_⟩
        have hg1 : r.getD 1 0 = r[1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        have hg2 : r.getD 2 0 = r[2]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        rw [hg1, hg2]
        exact hp.2.2.2.2.2.2.1 1 (by omega)
      · refine ⟨r.getD step 0,
          (hmem_coreVerts _).mpr ⟨v, hv, m, hm, step - 1, by omega, by congr 1; omega⟩, ?_⟩
        have hg1 : r.getD (step + 1) 0 = r[step + 1]'(by omega) :=
          List.getD_eq_getElem _ _ (by omega)
        have hg2 : r.getD step 0 = r[step]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        rw [hg1, hg2]
        exact (hp.2.2.2.2.2.2.1 step (by omega)).symm
    · -- `T_noIso`: `T` is a tree with at least two vertices (`s` and `rays[0][1]`).
      intro x
      have hd3 := hw.hd
      obtain ⟨hl, w, hw', hr⟩ := hray_at 0 0 hN_pos (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at hl hr
      have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
      have hadj_sw : T.induced.Adj ⟨s, hw.hs⟩ ⟨w, hw'⟩ := by
        change T.toSimpleGraph.Adj s w
        have h0 : (rays.getD 0 [])[0]'(by omega) = s := by
          rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hp.2.2.2.2.1]
        have h1 : (rays.getD 0 [])[1]'(by omega) = w := by
          rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hp.2.2.2.2.2.1]
        have h01 := hp.2.2.2.2.2.2.1 0 (by omega)
        rw [h0, h1] at h01
        exact h01
      by_cases hxs : x = ⟨s, hw.hs⟩
      · exact ⟨⟨w, hw'⟩, hxs ▸ hadj_sw⟩
      · obtain ⟨wk⟩ := hT.1.preconnected x ⟨s, hw.hs⟩
        cases wk with
        | nil => exact absurd rfl hxs
        | cons hadj _ => exact ⟨_, hadj⟩
  refine ⟨hspec, coreFracture_numBlocks_le hspec fun q hq => ?_⟩
  -- A nodup list has length ≤ 2 iff among any 3 elements two are equal.
  have hle2_of_three : ∀ {l : List ℕ}, l.Nodup →
      (∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a = b ∨ a = c ∨ b = c) → l.length ≤ 2 := by
    intro l hnd h3
    by_contra hgt
    have hge : 3 ≤ l.length := by omega
    have h012 := h3 (l[0]'(by omega)) (List.getElem_mem _)
      (l[1]'(by omega)) (List.getElem_mem _) (l[2]'(by omega)) (List.getElem_mem _)
    rcases h012 with h | h | h <;> have := hnd.getElem_inj_iff.mp h <;> omega
  refine hle2_of_three (hnodup_fst.filter _) fun a ha b hb c hc => ?_
  simp only [List.mem_filter, decide_eq_true_eq] at ha hb hc
  rcases (hmem_coreVerts a).mp ha.1 with ⟨v₁, hv₁, m₁, hm₁, t₁, ht₁, rfl⟩
  rcases (hmem_coreVerts b).mp hb.1 with ⟨v₂, hv₂, m₂, hm₂, t₂, ht₂, rfl⟩
  rcases (hmem_coreVerts c).mp hc.1 with ⟨v₃, hv₃, m₃, hm₃, t₃, ht₃, rfl⟩
  rw [hval_at v₁ m₁ t₁ hv₁ hm₁ ht₁] at ha
  rw [hval_at v₂ m₂ t₂ hv₂ hm₂ ht₂] at hb
  rw [hval_at v₃ m₃ t₃ hv₃ hm₃ ht₃] at hc
  -- Every `q ∈ (starQ k d).vertices` has at most 2 `(v, m, t)` preimages under `starRayImg`.
  have hpre_at_most_2 : ∀ v m t, v < N → m < 6 → t < d → starRayImg k d v m t = q →
      ∃ p₁ p₂ : ℕ × ℕ × ℕ,
        ∀ v' m' t', v' < N → m' < 6 → t' < d → starRayImg k d v' m' t' = q →
          (v', m', t') = p₁ ∨ (v', m', t') = p₂ := by
    intro v m t hv hm ht heq
    have hd3 := hw.hd
    rw [starQ_mem_vertices_iff hw.hk hw.hd] at hq
    rcases hq with ⟨vq, hvq, tq, htq, rfl⟩ | ⟨vq, hvq, iq, hiq, tq, htq1, htq2, rfl⟩ |
        ⟨vq, hvq, iq, hiq, rfl⟩
    · -- Spine vertex `starSpineVert d vq tq`: preimages have `v' = vq` and at most 2 `(m', t')`.
      have hsp_pre : ∀ v' m' t', v' < N → m' < 6 → t' < d →
          starRayImg k d v' m' t' = starSpineVert d vq tq →
          v' = vq ∧
          ((m' = 0 ∧ t' = tq) ∨ (m' = 1 ∧ t' = 0 ∧ tq = 1) ∨
           (m' = 2 ∧ d - 1 + t' = tq) ∨ (m' = 3 ∧ t' = 0 ∧ tq = d) ∨
           (m' = 4 ∧ 2 * (d - 1) + t' = tq) ∨ (m' = 5 ∧ t' = 0 ∧ tq = 2 * (d - 1) + 1)) := by
        intro v' m' t' hv' hm' ht' h'
        have hlt_q := starSpineVert_lt (k := k) hvq htq
        have hcases : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 ∨ m' = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [starRayImg_def, ↓reduceIte] at h'
          obtain ⟨rfl, rfl⟩ := starSpineVert_inj (by simp only [starSpineStride_def]; omega) htq h'
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · simp only [starRayImg_def, one_ne_zero, ↓reduceIte] at h'
          split_ifs at h' with hs0 hslt
          · obtain ⟨rfl, hte⟩ :=
            starSpineVert_inj (by simp only [starSpineStride_def]; omega) htq h'
            exact ⟨rfl, Or.inr (Or.inl ⟨rfl, hs0, hte.symm⟩)⟩
          · have h1 := (starLegVert_bounds hw.hd hv' (i := 0) (t := t')
              (by omega) (by omega) (by omega)).1
            omega
          · have := starMidVertNat_ge k d v' 0; omega
        · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h'
          obtain ⟨rfl, hte⟩ := starSpineVert_inj (by simp only [starSpineStride_def]; omega) htq h'
          exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hte⟩))⟩
        · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
            ↓reduceIte] at h'
          split_ifs at h' with hs0 hslt
          · obtain ⟨rfl, hte⟩ :=
            starSpineVert_inj (by simp only [starSpineStride_def]; omega) htq h'
            exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs0, hte.symm⟩)))⟩
          · have h1 := (starLegVert_bounds hw.hd hv' (i := 1) (t := t')
              (by omega) (by omega) (by omega)).1
            omega
          · have := starMidVertNat_ge k d v' 1; omega
        · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
            ↓reduceIte] at h'
          obtain ⟨rfl, hte⟩ := starSpineVert_inj (by simp only [starSpineStride_def]; omega) htq h'
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hte⟩))))⟩
        · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
            ↓reduceIte] at h'
          split_ifs at h' with hs0 hslt
          · obtain ⟨rfl, hte⟩ :=
            starSpineVert_inj (by simp only [starSpineStride_def]; omega) htq h'
            exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hs0, hte.symm⟩))))⟩
          · have h1 := (starLegVert_bounds hw.hd hv' (i := 2) (t := t')
              (by omega) (by omega) (by omega)).1
            omega
          · have := starMidVertNat_ge k d v' 2; omega
      by_cases h1 : tq = 1
      · refine ⟨(vq, 0, 1), (vq, 1, 0), fun v' m' t' hv' hm' ht' h' => ?_⟩
        obtain ⟨rfl, hor⟩ := hsp_pre v' m' t' hv' hm' ht' h'
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ |
            ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ <;>
          first | (left; simp [h1]; done) | (right; rfl) | omega
      · by_cases h2 : tq = d - 1
        · refine ⟨(vq, 0, d - 1), (vq, 2, 0), fun v' m' t' hv' hm' ht' h' => ?_⟩
          obtain ⟨rfl, hor⟩ := hsp_pre v' m' t' hv' hm' ht' h'
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ |
              ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ <;>
            first | (left; simp [h2]; done) | (right; simp [show t' = 0 by omega]; done) | omega
        · by_cases h3 : tq = d
          · refine ⟨(vq, 2, 1), (vq, 3, 0), fun v' m' t' hv' hm' ht' h' => ?_⟩
            obtain ⟨rfl, hor⟩ := hsp_pre v' m' t' hv' hm' ht' h'
            rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ |
                ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ <;>
              first | (left; simp [show t' = 1 by omega]; done) | (right; rfl) | omega
          · by_cases h4 : tq = 2 * (d - 1)
            · refine ⟨(vq, 2, d - 1), (vq, 4, 0), fun v' m' t' hv' hm' ht' h' => ?_⟩
              obtain ⟨rfl, hor⟩ := hsp_pre v' m' t' hv' hm' ht' h'
              rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ |
                  ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ <;>
                first | (left; simp [show t' = d - 1 by omega]; done) |
                        (right; simp [show t' = 0 by omega]; done) | omega
            · by_cases h5 : tq = 2 * (d - 1) + 1
              · refine ⟨(vq, 4, 1), (vq, 5, 0), fun v' m' t' hv' hm' ht' h' => ?_⟩
                obtain ⟨rfl, hor⟩ := hsp_pre v' m' t' hv' hm' ht' h'
                rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ |
                    ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ <;>
                  first | (left; simp [show t' = 1 by omega]; done) | (right; rfl) | omega
              · refine ⟨(v, m, t), (v, m, t), fun v' m' t' hv' hm' ht' h' => ?_⟩
                obtain ⟨rfl, hor⟩ := hsp_pre v m t hv hm ht heq
                obtain ⟨rfl, hor'⟩ := hsp_pre v' m' t' hv' hm' ht' h'
                left
                have hmt : m' = m ∧ t' = t := by
                  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ |
                      ⟨rfl, he⟩ | ⟨rfl, rfl, he⟩ <;>
                    rcases hor' with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, he'⟩ | ⟨rfl, rfl, he'⟩ |
                      ⟨rfl, he'⟩ | ⟨rfl, rfl, he'⟩ <;>
                    exact ⟨by omega, by omega⟩
                rcases hmt with ⟨rfl, rfl⟩; rfl
    · -- Leg vertex `starLegVert k d vq iq tq`: unique preimage `(vq, 2*iq+1, tq)`!
      refine ⟨(vq, 2 * iq + 1, tq), (vq, 2 * iq + 1, tq), fun v' m' t' hv' hm' ht' h' => ?_⟩
      left
      have hqB := starLegVert_bounds hw.hd hvq hiq htq1 htq2
      have hcases : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 ∨ m' = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [starRayImg_def, ↓reduceIte] at h'
        have := starSpineVert_lt (k := k) (d := d) (t := t') hv'
          (by simp only [starSpineStride_def]; omega)
        omega
      · simp only [starRayImg_def, one_ne_zero, ↓reduceIte] at h'
        split_ifs at h' with hs0 hslt
        · have := starSpineVert_lt (k := k) (d := d) (t := 1) hv'
            (by simp only [starSpineStride_def]; omega)
          omega
        · obtain ⟨rfl, rfl, rfl⟩ := starLegVert_inj hw.hd (by omega) hiq (by omega) (by omega)
            htq1 htq2 h'
          rfl
        · have := starMidVertNat_ge k d v' 0; omega
      · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h'
        have := starSpineVert_lt (k := k) (d := d) (t := d - 1 + t') hv'
          (by simp only [starSpineStride_def]; omega)
        omega
      · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
          ↓reduceIte] at h'
        split_ifs at h' with hs0 hslt
        · have := starSpineVert_lt (k := k) (d := d) (t := d) hv'
            (by simp only [starSpineStride_def]; omega)
          omega
        · obtain ⟨rfl, rfl, rfl⟩ := starLegVert_inj hw.hd (by omega) hiq (by omega) (by omega)
            htq1 htq2 h'
          rfl
        · have := starMidVertNat_ge k d v' 1; omega
      · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
          ↓reduceIte] at h'
        have := starSpineVert_lt (k := k) (d := d) (t := 2 * (d - 1) + t') hv'
          (by simp only [starSpineStride_def]; omega)
        omega
      · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
          ↓reduceIte] at h'
        split_ifs at h' with hs0 hslt
        · have := starSpineVert_lt (k := k) (d := d) (t := 2 * (d - 1) + 1) hv'
            (by simp only [starSpineStride_def]; omega)
          omega
        · obtain ⟨rfl, rfl, rfl⟩ := starLegVert_inj hw.hd (by omega) hiq (by omega) (by omega)
            htq1 htq2 h'
          rfl
        · have := starMidVertNat_ge k d v' 2; omega
    · -- Midpoint vertex `starMidVertNat k d vq iq`: at most 2 preimages `(vq, 2*iq+1, d-1)` and
      -- `(hexWallNbr k vq iq, 2*iq+1, d-1)`.
      refine ⟨(vq, 2 * iq + 1, d - 1), (hexWallNbr k vq ⟨iq, hiq⟩, 2 * iq + 1, d - 1),
        fun v' m' t' hv' hm' ht' h' => ?_⟩
      have hqB := starMidVertNat_ge k d vq iq
      have hcases : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 ∨ m' = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [starRayImg_def, ↓reduceIte] at h'
        have := starSpineVert_lt (k := k) (d := d) (t := t') hv'
          (by simp only [starSpineStride_def]; omega)
        omega
      · simp only [starRayImg_def, one_ne_zero, ↓reduceIte] at h'
        split_ifs at h' with hs0 hslt
        · have := starSpineVert_lt (k := k) (d := d) (t := 1) hv'
            (by simp only [starSpineStride_def]; omega)
          omega
        · have := (starLegVert_bounds hw.hd hv' (i := 0) (t := t')
            (by omega) (by omega) (by omega)).2
          omega
        · obtain ⟨hi_eq, rfl | rfl⟩ := (starMidVertNat_eq_iff hw.hk hv' hvq (by omega) hiq).mp h'
          · left; simp [← hi_eq, show t' = d - 1 by omega]
          · right; simp [← hi_eq, show t' = d - 1 by omega]
      · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h'
        have := starSpineVert_lt (k := k) (d := d) (t := d - 1 + t') hv'
          (by simp only [starSpineStride_def]; omega)
        omega
      · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
          ↓reduceIte] at h'
        split_ifs at h' with hs0 hslt
        · have := starSpineVert_lt (k := k) (d := d) (t := d) hv'
            (by simp only [starSpineStride_def]; omega)
          omega
        · have := (starLegVert_bounds hw.hd hv' (i := 1) (t := t')
            (by omega) (by omega) (by omega)).2
          omega
        · obtain ⟨hi_eq, rfl | rfl⟩ := (starMidVertNat_eq_iff hw.hk hv' hvq (by omega) hiq).mp h'
          · left; simp [← hi_eq, show t' = d - 1 by omega]
          · right; simp [← hi_eq, show t' = d - 1 by omega]
      · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
          ↓reduceIte] at h'
        have := starSpineVert_lt (k := k) (d := d) (t := 2 * (d - 1) + t') hv'
          (by simp only [starSpineStride_def]; omega)
        omega
      · simp only [starRayImg_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
          ↓reduceIte] at h'
        split_ifs at h' with hs0 hslt
        · have := starSpineVert_lt (k := k) (d := d) (t := 2 * (d - 1) + 1) hv'
            (by simp only [starSpineStride_def]; omega)
          omega
        · have := (starLegVert_bounds hw.hd hv' (i := 2) (t := t')
            (by omega) (by omega) (by omega)).2
          omega
        · obtain ⟨hi_eq, rfl | rfl⟩ := (starMidVertNat_eq_iff hw.hk hv' hvq (by omega) hiq).mp h'
          · left; simp [← hi_eq, show t' = d - 1 by omega]
          · right; simp [← hi_eq, show t' = d - 1 by omega]
  obtain ⟨p₁, p₂, hp12⟩ := hpre_at_most_2 v₁ m₁ t₁ hv₁ hm₁ ht₁ ha.2
  have h1 := hp12 v₁ m₁ t₁ hv₁ hm₁ ht₁ ha.2
  have h2 := hp12 v₂ m₂ t₂ hv₂ hm₂ ht₂ hb.2
  have h3 := hp12 v₃ m₃ t₃ hv₃ hm₃ ht₃ hc.2
  rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3
  · left; have h := e1.trans e2.symm; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · left; have h := e1.trans e2.symm; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · right; left; have h := e1.trans e3.symm; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · right; right; have h := e2.trans e3.symm; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · right; right; have h := e2.trans e3.symm; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · right; left; have h := e1.trans e3.symm; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · left; have h := e1.trans e2.symm; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · left; have h := e1.trans e2.symm; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl

/-- Soundness of `findCaseStar`: whenever `findCaseStar (k, T) = some (c, coreMap)` on a tree `T`,
it comes from a valid `StarWitness T k d s rays` with `c = starQCert k d` and
`coreMap = starCoreMap k d rays`. -/
theorem findCaseStar_sound {T : Graph} (hT : T.induced.IsTree)
    {k : ℕ} {c : GridMinorCert} {coreMap : List (ℕ × ℕ)}
    (hfind : findCaseStar (k, T) = some (c, coreMap)) :
    ∃ d s rays, StarWitness T k d s rays ∧ c = starQCert k d ∧ coreMap = starCoreMap k d rays := by
  simp only [findCaseStar_def] at hfind
  split_ifs at hfind with hk
  simp only [decide_eq_true_eq] at hk
  rw [List.findSome?_eq_some_iff] at hfind
  rcases hfind with ⟨l₁, d, l₂, hrange, hd_some, _⟩
  split_ifs at hd_some with hd
  simp only [decide_eq_true_eq] at hd
  rw [List.findSome?_eq_some_iff] at hd_some
  rcases hd_some with ⟨m₁, s, m₂, hverts, hs_some, _⟩
  have hs : s ∈ T.vertices := (mem_graphVerts_iff T s).mp (by rw [hverts]; simp)
  split_ifs at hs_some with hlen
  simp only [decide_eq_true_eq] at hlen
  simp only [Option.some.injEq, Prod.mk.injEq] at hs_some
  set rays := (treeNbrs T s).filterMap fun w =>
    match rayEndLen T s w with
    | some path => if path.length = d + 1 then some path else none
    | none => none
  refine ⟨d, s, rays, ⟨hk, hd, hs, hlen, ?_, ?_⟩, hs_some.1.symm, hs_some.2.symm⟩
  · intro j hj
    have hmem : rays[j]'hj ∈ rays := List.getElem_mem hj
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨w, hw_nbr, hmatch⟩
    have hwV : w ∈ T.vertices := ((mem_treeNbrs_iff T s w).mp hw_nbr).1
    cases hr : rayEndLen T s w with
    | none => rw [hr] at hmatch; cases hmatch
    | some path =>
      rw [hr] at hmatch
      dsimp only at hmatch
      split_ifs at hmatch with hplen
      simp only [Option.some.injEq] at hmatch
      exact ⟨hmatch ▸ hplen, w, hwV, hmatch ▸ hr⟩
  · -- First steps `r.getD 1 0` are the `w ∈ treeNbrs T s` in order, which is `Nodup`!
    have hmap_sub : ∀ (l : List ℕ), l.Nodup → (∀ w ∈ l, w ∈ T.vertices) →
        ((l.filterMap fun w =>
          match rayEndLen T s w with
          | some path => if path.length = d + 1 then some path else none
          | none => none).map fun r => r.getD 1 0).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons w ws ih =>
        intro hnd hmem
        rcases List.nodup_cons.mp hnd with ⟨hw_not, hnd_ws⟩
        have hws_mem : ∀ x ∈ ws, x ∈ T.vertices := fun x hx => hmem x (List.mem_cons_of_mem _ hx)
        have hih := ih hnd_ws hws_mem
        simp only [List.filterMap_cons]
        cases hr : rayEndLen T s w with
        | none => exact hih
        | some path =>
          dsimp only
          split_ifs with hplen
          · simp only [List.map_cons, List.nodup_cons]
            have hp := rayEndLen_eq_some_props hT hs (hmem w (List.mem_cons_self ..)) hr
            have hp1 : path.getD 1 0 = w := by
              rw [List.getD_eq_getElem _ _ (by omega), ← Option.some.injEq,
                  ← List.getElem?_eq_getElem (by omega), hp.2.2.2.2.2.1]
            refine ⟨?_, hih⟩
            rw [hp1, List.mem_map]
            rintro ⟨p', hp', hp'1⟩
            rw [List.mem_filterMap] at hp'
            rcases hp' with ⟨w', hw'_mem, hm'⟩
            cases hr' : rayEndLen T s w' with
            | none => rw [hr'] at hm'; cases hm'
            | some path' =>
              rw [hr'] at hm'
              dsimp only at hm'
              split_ifs at hm' with hpl'
              simp only [Option.some.injEq] at hm'
              subst hm'
              have hp' := rayEndLen_eq_some_props hT hs (hws_mem w' hw'_mem) hr'
              have hp'1_eq : path'.getD 1 0 = w' := by
                rw [List.getD_eq_getElem _ _ (by omega), ← Option.some.injEq,
                    ← List.getElem?_eq_getElem (by omega), hp'.2.2.2.2.2.1]
              exact hw_not (hp'1.symm.trans hp'1_eq ▸ hw'_mem)
          · exact hih
    exact hmap_sub (treeNbrs T s) (treeNbrs_nodup T s)
      fun w hw => ((mem_treeNbrs_iff T s w).mp hw).1

/-- Completeness of `findCaseStar`: if `T` is a tree with `star_c(T) ≥ 6 * (2k)^2` (`k ≥ 2`),
then `findCaseStar (k, T)` succeeds. -/
theorem findCaseStar_complete {T : Graph} (hT : T.induced.IsTree) {k c : ℕ} (hk : 2 ≤ k)
    (hstar : have : T.induced.LocallyFinite := by classical infer_instance
      HasStarNumGe T.induced c (6 * (2 * k * (2 * k)))) :
    ∃ out, findCaseStar (k, T) = some out := by
  have hfindSome_exists : ∀ {α β : Type} (l : List α) (f : α → Option β) (a : α) (b : β),
      a ∈ l → f a = some b → ∃ y, l.findSome? f = some y := by
    intro α β l f a b ha hfa
    induction l with
    | nil => cases ha
    | cons x xs ih =>
      simp only [List.findSome?_cons]
      cases hfx : f x with
      | some y => exact ⟨y, rfl⟩
      | none =>
        rcases List.mem_cons.mp ha with rfl | hmem
        · rw [hfx] at hfa; cases hfa
        · exact ih hmem
  have hwitness : 3 ≤ c ∧ c ≤ (graphVerts T).length ∧
      ∃ s ∈ T.vertices, 6 * (2 * k * (2 * k)) ≤
        ((treeNbrs T s).filter fun w => isRayNbrLenBool T s w c).length := by
    classical
    rcases hstar with ⟨hc3, s, _, hdeg⟩
    have hN_pos : 0 < 6 * (2 * k * (2 * k)) := by nlinarith
    have hdeg_pos : 0 < degla T.induced s c := by omega
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hdeg_pos
    rw [rayNbrsLen_def, Finset.mem_filter] at hw0
    obtain ⟨path0, hpath0, hlen0⟩ := rayEndLen_of_isRayNbrLen hT s.2 w0.2 hw0.2
    have hp0 := rayEndLen_eq_some_props hT s.2 w0.2 hpath0
    have hc_le : c ≤ (graphVerts T).length := by
      have hsub : path0.toFinset.card ≤ (graphVerts T).toFinset.card := by
        refine Finset.card_le_card fun x hx => List.mem_toFinset.mpr ?_
        exact (mem_graphVerts_iff T x).mpr (hp0.2.2.2.1 x (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup hp0.2.2.1,
        List.toFinset_card_of_nodup (graphVerts_nodup T)] at hsub
      omega
    have hrays_len :
        ((treeNbrs T s.1).filter fun w => isRayNbrLenBool T s.1 w c).length =
          degla T.induced s c := by
      rw [← List.toFinset_card_of_nodup ((treeNbrs_nodup T s.1).filter _)]
      simp only [degla_def, rayNbrsLen_def]
      refine Finset.card_bij
        (fun w hw =>
          ⟨w, ((mem_treeNbrs_iff T s.1 w).mp (List.mem_filter.mp (List.mem_toFinset.mp hw)).1).1⟩)
        (fun w hw => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun w hw => ?_)
      · have hm := List.mem_filter.mp (List.mem_toFinset.mp hw)
        have hsp := (mem_treeNbrs_iff T s.1 w).mp hm.1
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hsp.2, (isRayNbrLenBool_eq_true_iff hT s.2 hsp.1).mp hm.2⟩
      · rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
        exact ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(mem_treeNbrs_iff T s.1 w.1).mpr ⟨w.2, hw.1⟩,
           (isRayNbrLenBool_eq_true_iff hT s.2 w.2).mpr hw.2⟩), rfl⟩
    exact ⟨hc3, hc_le, s.1, s.2, hrays_len.symm ▸ hdeg⟩
  rcases hwitness with ⟨hc3, hc_le, s, hs, hdeg_filt⟩
  have hdeg : 6 * (2 * k * (2 * k)) ≤
      ((treeNbrs T s).filterMap fun w =>
        match rayEndLen T s w with
        | some path => if path.length = c + 1 then some path else none
        | none => none).length := by
    have hgen : ∀ l : List ℕ,
        (l.filterMap fun w =>
          match rayEndLen T s w with
          | some path => if path.length = c + 1 then some path else none
          | none => none).length =
        (l.filter fun w => isRayNbrLenBool T s w c).length := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.filterMap_cons, List.filter_cons]
        have hstep : isRayNbrLenBool T s x c =
            match rayEndLen T s x with
            | some p => decide (p.length = c + 1)
            | none => false := rfl
        rw [hstep]
        cases rayEndLen T s x with
        | none => simp [ih]
        | some p =>
          by_cases hp : p.length = c + 1 <;> simp [hp, ih]
    rw [hgen (treeNbrs T s)]
    exact hdeg_filt
  simp only [findCaseStar_def]
  simp only [decide_eq_true hk, ↓reduceIte]
  have hinner : ∃ out,
      ((graphVerts T).findSome? fun s' =>
        let rays' := (treeNbrs T s').filterMap fun w =>
          match rayEndLen T s' w with
          | some path => if path.length = c + 1 then some path else none
          | none => none
        if decide (6 * (2 * k * (2 * k)) ≤ rays'.length) then
          some (starQCert k c, starCoreMap k c rays')
        else none) = some out := by
    refine hfindSome_exists (graphVerts T) _ s
      (starQCert k c, starCoreMap k c ((treeNbrs T s).filterMap fun w =>
        match rayEndLen T s w with
        | some path => if path.length = c + 1 then some path else none
        | none => none))
      ((mem_graphVerts_iff T s).mpr hs) ?_
    dsimp only
    simp only [decide_eq_true hdeg, ↓reduceIte]
  obtain ⟨out, hout⟩ := hinner
  refine hfindSome_exists (List.range ((graphVerts T).length + 1)) _ c out
    (List.mem_range.mpr (by omega)) ?_
  simp only [decide_eq_true hc3, ↓reduceIte]
  exact hout

end StarCore

end Papers.arxiv_2301_01696

