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

public import Papers.arxiv_2301_01696.TreeCaseStarCore

import Mathlib.Tactic.Linarith

/-!
# Section 4.2 (Unbounded Star Number): Witness Geometry & Depth Potential Helpers

Helper lemmas on `StarWitness` coordinates, degrees, cross edges, and the depth potential
`starDepth` on `starQ k d` used by `TreeCaseStar`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

section StarWitnessProps

/-- Core vertex at ray `(v, m)` (`v < (2k)^2`, `m < 6`) and step `t < d` (1-indexed in `rays`). -/
@[expose]
def starCoreVert (rays : List (List ℕ)) (v m t : ℕ) : ℕ :=
  (rays.getD (6 * v + m) []).getD (t + 1) 0

theorem starCoreVert_def (rays : List (List ℕ)) (v m t : ℕ) :
    starCoreVert rays v m t = ((rays.getD (6 * v + m) []).getD (t + 1) 0) := rfl

theorem starRayImg_zero_inj {k d v₁ m₁ v₂ m₂ : ℕ} (hd : 3 ≤ d)
    (hm₁ : m₁ < 6) (hm₂ : m₂ < 6)
    (heq : starRayImg k d v₁ m₁ 0 = starRayImg k d v₂ m₂ 0) :
    v₁ = v₂ ∧ m₁ = m₂ := by
  have hidx : ∀ v m, m < 6 →
      ∃ t < starSpineStride d, starRayImg k d v m 0 = starSpineVert d v t ∧
        ((m = 0 ∧ t = 0) ∨ (m = 1 ∧ t = 1) ∨ (m = 2 ∧ t = d - 1) ∨
         (m = 3 ∧ t = d) ∨ (m = 4 ∧ t = 2 * (d - 1)) ∨ (m = 5 ∧ t = 2 * (d - 1) + 1)) := by
    intro v m hm
    have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp only [starSpineStride_def]; omega, by simp [starRayImg_def], Or.inl ⟨rfl,
      rfl⟩⟩
    · exact ⟨1, by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
        Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨d - 1, by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨d, by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · exact ⟨2 * (d - 1), by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · exact ⟨2 * (d - 1) + 1, by simp only [starSpineStride_def]; omega, by simp [starRayImg_def],
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  obtain ⟨sp₁, hsp₁, h1, hor₁⟩ := hidx v₁ m₁ hm₁
  obtain ⟨sp₂, hsp₂, h2, hor₂⟩ := hidx v₂ m₂ hm₂
  rw [h1, h2] at heq
  obtain ⟨rfl, hspeq⟩ := starSpineVert_inj hsp₁ hsp₂ heq
  refine ⟨rfl, ?_⟩
  rcases hor₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hor₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | rfl | omega

theorem starWitness_ray_at {T : Graph} {k d s : ℕ} {rays : List (List ℕ)}
    (hw : StarWitness T k d s rays) {v m : ℕ} (hv : v < 2 * k * (2 * k)) (hm : m < 6) :
    (rays.getD (6 * v + m) []).length = d + 1 ∧
    ∃ w ∈ T.vertices, rayEndLen T s w = some (rays.getD (6 * v + m) []) := by
  have hj : 6 * v + m < rays.length := by have := hw.hlen; omega
  rw [List.getD_eq_getElem _ _ hj]
  exact hw.hray (6 * v + m) hj

theorem starWitness_mem_coreVerts {k d : ℕ} {rays : List (List ℕ)} {u : ℕ} :
    u ∈ coreVerts (starCoreMap k d rays) ↔
      ∃ v < 2 * k * (2 * k), ∃ m < 6, ∃ t < d, u = starCoreVert rays v m t := by
  simp only [coreVerts_def, starCoreMap_def, starCoreVert, List.mem_map, List.mem_flatMap,
    List.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨v, hv, m, hm, t, ht, heq⟩, rfl⟩
    exact ⟨v, hv, m, hm, t, ht, (Prod.mk.inj heq).1.symm⟩
  · rintro ⟨v, hv, m, hm, t, ht, rfl⟩
    exact ⟨(_, starRayImg k d v m t), ⟨v, hv, m, hm, t, ht, rfl⟩, rfl⟩

theorem starWitness_coreVal {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    {v m t : ℕ} (hv : v < 2 * k * (2 * k)) (hm : m < 6) (ht : t < d) :
    coreVal (starCoreMap k d rays) (starCoreVert rays v m t) = starRayImg k d v m t := by
  obtain ⟨hspec, _⟩ := starCoreSpec_and_blocks hT hw
  refine coreVal_eq_of_mem hspec.nodup_fst ?_
  simp only [starCoreMap_def, starCoreVert, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨v, hv, m, hm, t, ht, rfl⟩

theorem starWitness_coord_inj {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    {v₁ m₁ t₁ v₂ m₂ t₂ : ℕ}
    (hv₁ : v₁ < 2 * k * (2 * k)) (hm₁ : m₁ < 6) (ht₁ : t₁ < d)
    (hv₂ : v₂ < 2 * k * (2 * k)) (hm₂ : m₂ < 6) (ht₂ : t₂ < d)
    (heq : starCoreVert rays v₁ m₁ t₁ = starCoreVert rays v₂ m₂ t₂) :
    v₁ = v₂ ∧ m₁ = m₂ ∧ t₁ = t₂ := by
  have hd := hw.hd
  obtain ⟨hl₁, w₁, hw₁, hr₁⟩ := starWitness_ray_at hw hv₁ hm₁
  obtain ⟨hl₂, w₂, hw₂, hr₂⟩ := starWitness_ray_at hw hv₂ hm₂
  have hp₁ := rayEndLen_eq_some_props hT hw.hs hw₁ hr₁
  have hp₂ := rayEndLen_eq_some_props hT hw.hs hw₂ hr₂
  have hj₁ : 6 * v₁ + m₁ < rays.length := by have := hw.hlen; omega
  have hj₂ : 6 * v₂ + m₂ < rays.length := by have := hw.hlen; omega
  set r₁ := rays.getD (6 * v₁ + m₁) []
  set r₂ := rays.getD (6 * v₂ + m₂) []
  have heq' : r₁[t₁ + 1]'(by omega) = r₂[t₂ + 1]'(by omega) := by
    rw [← List.getD_eq_getElem r₁ 0 (by omega), ← List.getD_eq_getElem r₂ 0 (by omega)]
    exact heq
  by_cases hweq : w₁ = w₂
  · have hw1_eq : (rays[6 * v₁ + m₁]'hj₁).getD 1 0 = w₁ := by
      have hr1_eq : rays[6 * v₁ + m₁]'hj₁ = r₁ := (List.getD_eq_getElem rays [] hj₁).symm
      rw [hr1_eq, List.getD_eq_getElem r₁ 0 (by omega),
          ← Option.some.injEq, ← List.getElem?_eq_getElem (by omega)]
      exact hp₁.2.2.2.2.2.1
    have hw2_eq : (rays[6 * v₂ + m₂]'hj₂).getD 1 0 = w₂ := by
      have hr2_eq : rays[6 * v₂ + m₂]'hj₂ = r₂ := (List.getD_eq_getElem rays [] hj₂).symm
      rw [hr2_eq, List.getD_eq_getElem r₂ 0 (by omega),
          ← Option.some.injEq, ← List.getElem?_eq_getElem (by omega)]
      exact hp₂.2.2.2.2.2.1
    have hjeq : 6 * v₁ + m₁ = 6 * v₂ + m₂ := by
      have hmap_eq : (rays.map fun r => r.getD 1 0)[6 * v₁ + m₁]'(by simpa using hj₁) =
          (rays.map fun r => r.getD 1 0)[6 * v₂ + m₂]'(by simpa using hj₂) := by
        simpa using hw1_eq.trans (hweq.trans hw2_eq.symm)
      exact hw.hfirst_nd.getElem_inj_iff.mp hmap_eq
    have hvm : v₁ = v₂ ∧ m₁ = m₂ := ⟨by omega, by omega⟩
    rcases hvm with ⟨rfl, rfl⟩
    have ht := hp₁.2.2.1.getElem_inj_iff.mp heq'
    exact ⟨rfl, rfl, by omega⟩
  · exact absurd heq' ((rayEndLen_tails_disjoint_and_no_edge hT hw.hs hw₁ hw₂ hweq hr₁ hr₂).1
      (t₁ + 1) (t₂ + 1) (by omega) (by omega) (by omega) (by omega))

theorem starWitness_s_not_mem_core {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays) :
    s ∉ coreVerts (starCoreMap k d rays) := by
  intro hmem
  rcases starWitness_mem_coreVerts.mp hmem with ⟨v, hv, m, hm, t, ht, hse⟩
  obtain ⟨hl, w, hw', hr⟩ := starWitness_ray_at hw hv hm
  have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
  set r := rays.getD (6 * v + m) []
  have h0 : r[0]'(by omega) = s := by
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hp.2.2.2.2.1]
  have ht1 : r[t + 1]'(by omega) = s := by
    rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hse.symm
  have hidx := hp.2.2.1.getElem_inj_iff.mp (h0.trans ht1.symm)
  omega

theorem starWitness_adj_s_zero {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    {v m : ℕ} (hv : v < 2 * k * (2 * k)) (hm : m < 6) :
    T.toSimpleGraph.Adj s (starCoreVert rays v m 0) := by
  have hd := hw.hd
  obtain ⟨hl, w, hw', hr⟩ := starWitness_ray_at hw hv hm
  have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
  set r := rays.getD (6 * v + m) []
  have h0 : s = r[0]'(by omega) := by
    symm; rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hp.2.2.2.2.1]
  have h1 : starCoreVert rays v m 0 = r[1]'(by omega) := List.getD_eq_getElem r 0 (by omega)
  rw [h0, h1]
  exact hp.2.2.2.2.2.2.1 0 (by omega)

theorem starWitness_adj_step {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    {v m t : ℕ} (hv : v < 2 * k * (2 * k)) (hm : m < 6) (ht : t + 1 < d) :
    T.toSimpleGraph.Adj (starCoreVert rays v m t) (starCoreVert rays v m (t + 1)) := by
  obtain ⟨hl, w, hw', hr⟩ := starWitness_ray_at hw hv hm
  have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
  set r := rays.getD (6 * v + m) []
  have h1 : starCoreVert rays v m t = r[t + 1]'(by omega) := List.getD_eq_getElem r 0 (by omega)
  have h2 : starCoreVert rays v m (t + 1) = r[t + 2]'(by omega) :=
    List.getD_eq_getElem r 0 (by omega)
  rw [h1, h2]
  exact hp.2.2.2.2.2.2.1 (t + 1) (by omega)

theorem starWitness_core_deg_le_two {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    {u : ℕ} (huV : u ∈ T.vertices) (huC : u ∈ coreVerts (starCoreMap k d rays)) :
    T.induced.degree ⟨u, huV⟩ ≤ 2 := by
  classical
  have hd := hw.hd
  rcases starWitness_mem_coreVerts.mp huC with ⟨v, hv, m, hm, t, ht, rfl⟩
  obtain ⟨hl, w, hw', hr⟩ := starWitness_ray_at hw hv hm
  have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
  set r := rays.getD (6 * v + m) []
  have hget : starCoreVert rays v m t = r[t + 1]'(by omega) := List.getD_eq_getElem r 0 (by omega)
  have hdeg_eq : T.induced.degree ⟨starCoreVert rays v m t, huV⟩ =
      (treeNbrs T (r[t + 1]'(by omega))).length := by
    rw [← treeNbrs_length_eq_degree T ⟨starCoreVert rays v m t, huV⟩]
    dsimp only
    rw [hget]
  rw [hdeg_eq]
  by_cases hlast : t + 1 = d
  · have hlrev : r.reverse.headD w = r[d]'(by omega) := by
      cases hlr : r.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hlr) (by intro h; simp [h] at hl)
      | cons b bs =>
        have hrev : r = bs.reverse ++ [b] := by simpa using congrArg List.reverse hlr
        have hlen_r : r.length = bs.reverse.length + 1 := by simp [hrev]
        have hd_eq : d = bs.reverse.length := by omega
        simp [hrev, hd_eq]
    have h1 := hp.2.2.2.2.2.2.2.2
    rw [hlrev] at h1
    have h1' : (treeNbrs T (r[t + 1]'(by omega))).length = 1 := by simpa [hlast] using h1
    omega
  · have h2 := hp.2.2.2.2.2.2.2.1 (t + 1) (by omega) (by omega)
    omega

theorem starWitness_cross_eq {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    {z y : ℕ} (hzV : z ∈ T.vertices) (hzNC : z ∉ coreVerts (starCoreMap k d rays))
    (hyC : y ∈ coreVerts (starCoreMap k d rays)) (hadj : T.toSimpleGraph.Adj z y) :
    z = s ∧ ∃ v < 2 * k * (2 * k), ∃ m < 6, y = starCoreVert rays v m 0 := by
  have hd := hw.hd
  rcases starWitness_mem_coreVerts.mp hyC with ⟨v, hv, m, hm, t, ht, rfl⟩
  obtain ⟨hl, w, hw', hr⟩ := starWitness_ray_at hw hv hm
  have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
  set r := rays.getD (6 * v + m) []
  have hget : starCoreVert rays v m t = r[t + 1]'(by omega) := List.getD_eq_getElem r 0 (by omega)
  rw [hget] at hadj
  have ht0 : t = 0 := by
    by_contra ht0
    by_cases hlast : t + 1 = d
    · have hlrev : r.reverse.headD w = r[d]'(by omega) := by
        cases hlr : r.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hlr) (by intro h; simp [h] at hl)
        | cons b bs =>
          have hrev : r = bs.reverse ++ [b] := by simpa using congrArg List.reverse hlr
          have hlen_r : r.length = bs.reverse.length + 1 := by simp [hrev]
          have hd_eq : d = bs.reverse.length := by omega
          simp [hrev, hd_eq]
      have hdeg1 : (treeNbrs T (r[t + 1]'(by omega))).length = 1 := by
        have h1 := hp.2.2.2.2.2.2.2.2; rw [hlrev] at h1; simpa [hlast] using h1
      have hm1 : r[t]'(by omega) ∈ treeNbrs T (r[t + 1]'(by omega)) :=
        (mem_treeNbrs_iff T _ _).mpr ⟨hp.2.2.2.1 _ (List.getElem_mem _),
          (hp.2.2.2.2.2.2.1 t (by omega)).symm⟩
      have hmz : z ∈ treeNbrs T (r[t + 1]'(by omega)) :=
        (mem_treeNbrs_iff T _ _).mpr ⟨hzV, hadj.symm⟩
      rcases List.length_eq_one_iff.mp hdeg1 with ⟨a, ha⟩
      rw [ha, List.mem_singleton] at hm1 hmz
      exact hzNC (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, t - 1, by omega, by
        unfold starCoreVert
        rw [List.getD_eq_getElem r 0 (by omega)]
        rw [hmz.trans hm1.symm]; congr 1; omega⟩)
    · have hdeg2 := hp.2.2.2.2.2.2.2.1 (t + 1) (by omega) (by omega)
      have hm_prev : r[t]'(by omega) ∈ treeNbrs T (r[t + 1]'(by omega)) :=
        (mem_treeNbrs_iff T _ _).mpr ⟨hp.2.2.2.1 _ (List.getElem_mem _),
          (hp.2.2.2.2.2.2.1 t (by omega)).symm⟩
      have hm_next : r[t + 2]'(by omega) ∈ treeNbrs T (r[t + 1]'(by omega)) :=
        (mem_treeNbrs_iff T _ _).mpr ⟨hp.2.2.2.1 _ (List.getElem_mem _),
          hp.2.2.2.2.2.2.1 (t + 1) (by omega)⟩
      have hm_z : z ∈ treeNbrs T (r[t + 1]'(by omega)) :=
        (mem_treeNbrs_iff T _ _).mpr ⟨hzV, hadj.symm⟩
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
      · exact hzNC (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, t - 1, by omega, by
          unfold starCoreVert
          rw [List.getD_eq_getElem r 0 (by omega), hzeq]; congr 1; omega⟩)
      · exact hzNC (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, t + 1, by omega, by
          unfold starCoreVert
          rw [List.getD_eq_getElem r 0 (by omega)]; exact hzeq⟩)
  subst ht0
  -- Now `r[1]` has degree 2, with neighbours `r[0] = s` and `r[2] ∈ C`, so `z = s`!
  have hdeg2 := hp.2.2.2.2.2.2.2.1 1 (by omega) (by omega)
  have hm_prev : r[0]'(by omega) ∈ treeNbrs T (r[1]'(by omega)) :=
    (mem_treeNbrs_iff T _ _).mpr ⟨hp.2.2.2.1 _ (List.getElem_mem _),
      (hp.2.2.2.2.2.2.1 0 (by omega)).symm⟩
  have hm_next : r[2]'(by omega) ∈ treeNbrs T (r[1]'(by omega)) :=
    (mem_treeNbrs_iff T _ _).mpr ⟨hp.2.2.2.1 _ (List.getElem_mem _),
      hp.2.2.2.2.2.2.1 1 (by omega)⟩
  have hm_z : z ∈ treeNbrs T (r[1]'(by omega)) :=
    (mem_treeNbrs_iff T _ _).mpr ⟨hzV, hadj.symm⟩
  have hne_pn : r[0]'(by omega) ≠ r[2]'(by omega) := fun h => by
    have := hp.2.2.1.getElem_inj_iff.mp h; omega
  rcases List.length_eq_two.mp hdeg2 with ⟨a1, a2, heql⟩
  rw [heql] at hm_prev hm_next hm_z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_prev hm_next hm_z
  have hz_or : z = r[0]'(by omega) ∨ z = r[2]'(by omega) := by
    rcases hm_prev with rfl | rfl <;> rcases hm_next with h | h
    · exact absurd h.symm hne_pn
    · subst h; exact hm_z
    · subst h; exact hm_z.symm
    · exact absurd h.symm hne_pn
  rcases hz_or with hzeq | hzeq
  · have h0 : r[0]'(by omega) = s := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hp.2.2.2.2.1]
    exact ⟨hzeq.trans h0, v, hv, m, hm, rfl⟩
  · exact absurd (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, 1, by omega, by
      unfold starCoreVert; rw [List.getD_eq_getElem r 0 (by omega)]; exact hzeq⟩) hzNC

theorem starWitness_ray_len {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    {v m : ℕ} (hv : v < 2 * k * (2 * k)) (hm : m < 6)
    (hmem : starCoreVert rays v m 0 ∈ T.vertices) :
    have : T.induced.LocallyFinite := by classical infer_instance
    IsRayNbrLen T.induced ⟨s, hw.hs⟩ ⟨starCoreVert rays v m 0, hmem⟩ d := by
  classical
  have hd := hw.hd
  obtain ⟨hl, w, hw', hr⟩ := starWitness_ray_at hw hv hm
  have hp := rayEndLen_eq_some_props hT hw.hs hw' hr
  set r := rays.getD (6 * v + m) []
  have hw_eq : starCoreVert rays v m 0 = w := by
    unfold starCoreVert
    rw [List.getD_eq_getElem r 0 (by omega), ← Option.some.injEq,
        ← List.getElem?_eq_getElem (by omega)]
    exact hp.2.2.2.2.2.1
  have hbool : isRayNbrLenBool T s (starCoreVert rays v m 0) d = true := by
    rw [hw_eq]; simp only [isRayNbrLenBool_def]; rw [hr]; simp only [hl, decide_true]
  exact (isRayNbrLenBool_eq_true_iff hT hw.hs hmem).mp hbool

theorem starWitness_deg_s_ge {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays) :
    have : T.induced.LocallyFinite := by classical infer_instance
    6 * (2 * k * (2 * k)) ≤ T.induced.degree ⟨s, hw.hs⟩ := by
  classical
  set N := 2 * k * (2 * k)
  obtain ⟨hspec, _⟩ := starCoreSpec_and_blocks hT hw
  let f : Fin N × Fin 6 → {u // u ∈ T.vertices} := fun p =>
    ⟨starCoreVert rays p.1.1 p.2.1 0,
      hspec.core_sub_T _ (starWitness_mem_coreVerts.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, 0,
        by have := hw.hd; omega, rfl⟩)⟩
  have hf_inj : Function.Injective f := fun p₁ p₂ h => by
    have hv := congrArg Subtype.val h
    obtain ⟨h1, h2, _⟩ := starWitness_coord_inj hT hw p₁.1.2 p₁.2.2 (by have := hw.hd; omega)
      p₂.1.2 p₂.2.2 (by have := hw.hd; omega) hv
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsub : (Finset.univ.image f) ⊆ T.induced.neighborFinset ⟨s, hw.hs⟩ := by
    intro u hu
    rw [Finset.mem_image] at hu
    rcases hu with ⟨p, _, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact starWitness_adj_s_zero hT hw p.1.2 p.2.2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  omega

end StarWitnessProps

/-! ### 2. Depth Potential on `starQ k d` -/

section StarDepth

/-- Distance from the spine in `starQ k d`: `0` on spine vertices, `t` on internal leg vertex
`starLegVert k d v i t` (`1 ≤ t ≤ d - 2`), and `d - 1` on shared midpoint vertices. -/
@[expose]
def starDepth (k d q : ℕ) : ℕ :=
  let N := 2 * k * (2 * k)
  let B1 := N * starSpineStride d
  let B2 := B1 + 3 * N * (d - 2)
  if q < B1 then 0
  else if q < B2 then ((q - B1) % (d - 2)) + 1
  else d - 1

theorem starDepth_def (k d q : ℕ) :
    starDepth k d q = (
      let N := 2 * k * (2 * k)
      let B1 := N * starSpineStride d
      let B2 := B1 + 3 * N * (d - 2)
      if q < B1 then 0
      else if q < B2 then ((q - B1) % (d - 2)) + 1
      else d - 1) := rfl

theorem starDepth_spine {k d v t : ℕ} (hv : v < 2 * k * (2 * k))
    (ht : t < starSpineStride d) : starDepth k d (starSpineVert d v t) = 0 := by
  have h := starSpineVert_lt hv ht
  simp [starDepth, h]

theorem starDepth_leg {k d v i t : ℕ} (hd : 3 ≤ d) (hv : v < 2 * k * (2 * k))
    (hi : i < 3) (ht1 : 1 ≤ t) (ht2 : t ≤ d - 2) :
    starDepth k d (starLegVert k d v i t) = t := by
  have hb := starLegVert_bounds hd hv hi ht1 ht2
  unfold starDepth
  simp only [show ¬(starLegVert k d v i t < 2 * k * (2 * k) * starSpineStride d) by omega,
    ↓reduceIte, hb.2]
  simp only [starLegVert_def]
  have hsub : 2 * k * (2 * k) * starSpineStride d + (3 * v + i) * (d - 2) + (t - 1) -
      2 * k * (2 * k) * starSpineStride d = (t - 1) + (d - 2) * (3 * v + i) := by
    have : (3 * v + i) * (d - 2) = (d - 2) * (3 * v + i) := Nat.mul_comm _ _
    omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : t - 1 < d - 2)]
  omega

theorem starDepth_mid {k d v i : ℕ} :
    starDepth k d (starMidVertNat k d v i) = d - 1 := by
  have h := starMidVertNat_ge k d v i
  unfold starDepth
  have h1 : ¬(starMidVertNat k d v i < 2 * k * (2 * k) * starSpineStride d) := by omega
  have h2 : ¬(starMidVertNat k d v i <
      2 * k * (2 * k) * starSpineStride d + 3 * (2 * k * (2 * k)) * (d - 2)) := by omega
  simp [h1, h2]

theorem starDepth_adj_le {k d q₁ q₂ : ℕ} (hd : 3 ≤ d)
    (hadj : (starQ k d).toSimpleGraph.Adj q₁ q₂) :
    starDepth k d q₁ ≤ starDepth k d q₂ + 1 := by
  have hdir : ∀ a b, (a, b) ∈ (starQ k d).edges →
      starDepth k d a ≤ starDepth k d b + 1 ∧ starDepth k d b ≤ starDepth k d a + 1 := by
    intro a b hab
    rcases (starQ_mem_edges_iff hd).mp hab with
      ⟨v, hv, t, ht, rfl, rfl⟩ | ⟨v, hv, i, hi, he⟩
    · rw [starDepth_spine hv (by simp only [starSpineStride_def]; omega),
          starDepth_spine hv (by simp only [starSpineStride_def]; omega)]; omega
    · rcases he with ⟨rfl, rfl⟩ | ⟨t, ht1, ht2, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hmul : i * (d - 1) ≤ 2 * (d - 1) := Nat.mul_le_mul_right _ (by omega)
        rw [starDepth_spine hv (by simp only [starSpineStride_def]; omega),
            starDepth_leg hd hv hi le_rfl (by omega)]; omega
      · rw [starDepth_leg hd hv hi ht1 (by omega), starDepth_leg hd hv hi (by omega) ht2]; omega
      · rw [starDepth_leg hd hv hi (by omega) le_rfl, starDepth_mid]; omega
  rw [Graph.toSimpleGraph_adj] at hadj
  rcases hadj.2 with h | h
  · exact (hdir q₁ q₂ h).1
  · exact (hdir q₂ q₁ h).2

/-- In `starQ k d`, any neighbour `q` of `starLegVert k d v i t` with `starDepth k d q < t` must be
its unique parent along leg `(v, i)` (`starSpineVert d v (i * (d - 1) + 1)` if `t = 1`, else
`starLegVert k d v i (t - 1)`). -/
theorem starQ_adj_leg_down {k d v i t q : ℕ} (hd : 3 ≤ d)
    (hv : v < 2 * k * (2 * k)) (hi : i < 3) (ht1 : 1 ≤ t) (ht2 : t ≤ d - 2)
    (hadj : (starQ k d).toSimpleGraph.Adj (starLegVert k d v i t) q)
    (hdep : starDepth k d q < t) :
    if t = 1 then q = starSpineVert d v (i * (d - 1) + 1)
    else q = starLegVert k d v i (t - 1) := by
  have hB := starLegVert_bounds hd hv hi ht1 ht2
  rw [Graph.toSimpleGraph_adj] at hadj
  rcases hadj.2 with hmem | hmem <;> rw [starQ_mem_edges_iff hd] at hmem
  · rcases hmem with ⟨v', hv', s', hs', ha, _⟩ | ⟨v', hv', i', hi', he⟩
    · have := starSpineVert_lt hv'
        (show s' < starSpineStride d by simp only [starSpineStride_def]; omega)
      omega
    · rcases he with ⟨ha, _⟩ | ⟨s', hs1, hs2, ha, rfl⟩ | ⟨ha, rfl⟩
      · have hmul : i' * (d - 1) ≤ 2 * (d - 1) := Nat.mul_le_mul_right _ (by omega)
        have := starSpineVert_lt hv'
          (show i' * (d - 1) + 1 < starSpineStride d by simp only [starSpineStride_def]; omega)
        omega
      · obtain ⟨rfl, rfl, rfl⟩ := starLegVert_inj hd hi hi' ht1 ht2 hs1 (by omega) ha
        rw [starDepth_leg hd hv hi (by omega) hs2] at hdep; omega
      · rw [starDepth_mid] at hdep; omega
  · rcases hmem with ⟨v', hv', s', hs', _, hb⟩ | ⟨v', hv', i', hi', he⟩
    · have := starSpineVert_lt hv'
        (show s' + 1 < starSpineStride d by simp only [starSpineStride_def]; omega)
      omega
    · rcases he with ⟨rfl, hb⟩ | ⟨s', hs1, hs2, rfl, hb⟩ | ⟨_, hb⟩
      · obtain ⟨rfl, rfl, ht1'⟩ := starLegVert_inj hd hi hi' ht1 ht2 le_rfl (by omega) hb
        simp [ht1']
      · obtain ⟨rfl, rfl, hteq⟩ := starLegVert_inj hd hi hi' ht1 ht2 (by omega) hs2 hb
        have hne1 : t ≠ 1 := by omega
        simp only [hne1, ↓reduceIte]
        congr 1; omega
      · have := starMidVertNat_ge k d v' i'; omega

/-- In `starQ k d`, any spine-vertex neighbour `q` of `starSpineVert d v t`
(`t < starSpineStride d`)
must be `starSpineVert d v (t + 1)` or (if `1 ≤ t`) `starSpineVert d v (t - 1)`. -/
theorem starQ_adj_spine_spine {k d v t q : ℕ} (hd : 3 ≤ d)
    (hv : v < 2 * k * (2 * k)) (ht : t < starSpineStride d)
    (hadj : (starQ k d).toSimpleGraph.Adj (starSpineVert d v t) q)
    (hq_sp : q < 2 * k * (2 * k) * starSpineStride d) :
    (t + 1 < starSpineStride d ∧ q = starSpineVert d v (t + 1)) ∨
    (1 ≤ t ∧ q = starSpineVert d v (t - 1)) := by
  rw [Graph.toSimpleGraph_adj] at hadj
  rcases hadj.2 with hmem | hmem <;> rw [starQ_mem_edges_iff hd] at hmem
  · rcases hmem with ⟨v', hv', s', hs', ha, rfl⟩ | ⟨v', hv', i', hi', he⟩
    · obtain ⟨rfl, rfl⟩ := starSpineVert_inj ht (by simp only [starSpineStride_def]; omega) ha
      exact Or.inl ⟨by simp only [starSpineStride_def]; omega, rfl⟩
    · rcases he with ⟨_, rfl⟩ | ⟨s', hs1, hs2, _, rfl⟩ | ⟨_, rfl⟩
      · have := (starLegVert_bounds hd hv' hi' le_rfl (by omega)).1; omega
      · have := (starLegVert_bounds hd hv' hi' (by omega) hs2).1; omega
      · have := starMidVertNat_ge k d v' i'; omega
  · rcases hmem with ⟨v', hv', s', hs', rfl, hb⟩ | ⟨v', hv', i', hi', he⟩
    · obtain ⟨rfl, rfl⟩ := starSpineVert_inj ht (by simp only [starSpineStride_def]; omega) hb
      exact Or.inr ⟨by omega, by simp⟩
    · rcases he with ⟨_, hb⟩ | ⟨s', hs1, hs2, _, hb⟩ | ⟨_, hb⟩
      · have := (starLegVert_bounds hd hv' hi' le_rfl (by omega)).1
        have := starSpineVert_lt hv ht; omega
      · have := (starLegVert_bounds hd hv' hi' (by omega) hs2).1
        have := starSpineVert_lt hv ht; omega
      · have := starMidVertNat_ge k d v' i'
        have := starSpineVert_lt hv ht; omega

end StarDepth


section StarPhase1

/-- **Phase 1 of Section 4.2 rigidity**: every cross-edge in `S` from an odd (non-core) vertex to an
even (`G`) vertex originates at `2 * s + 1` and hits one of the `6N` cross targets `aVM v m`, and
every such pair starts a length-`d` ray in `S`. -/
theorem star_rainbow_phase1 {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    (hspec : QuotientCoreSpec T (starQ k d) (starCoreMap k d rays))
    {x : CpHomInstance} (_hx : x.IsValidSurjective) (_hpat : x.pattern = starQ k d)
    {S : (quotientHost ((T, starCoreMap k d rays), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, starCoreMap k d rays), x)).2.IsRainbow S) :
    have : S.coe.LocallyFinite := by classical infer_instance
    (∀ (u v : S.verts), u.1.1 % 2 = 1 → v.1.1 % 2 = 0 → S.coe.Adj u v →
      u.1.1 = 2 * s + 1 ∧
      ∃ (w : ℕ) (hwv : w < 2 * k * (2 * k)) (m : ℕ) (hm : m < 6),
        v.1.1 = 2 * (rainbow_crossTarget hspec hIso hRain hw.hs
          (starWitness_s_not_mem_core hT hw)
          (starWitness_mem_coreVerts.mpr ⟨w, hwv, m, hm, 0, by have := hw.hd; omega, rfl⟩)
          (starWitness_adj_s_zero hT hw hwv hm)).1) ∧
    (∀ (u v : S.verts) (w : ℕ) (hwv : w < 2 * k * (2 * k)) (m : ℕ) (hm : m < 6),
      u.1.1 = 2 * s + 1 →
      v.1.1 = 2 * (rainbow_crossTarget hspec hIso hRain hw.hs
        (starWitness_s_not_mem_core hT hw)
        (starWitness_mem_coreVerts.mpr ⟨w, hwv, m, hm, 0, by have := hw.hd; omega, rfl⟩)
        (starWitness_adj_s_zero hT hw hwv hm)).1 →
      IsRayNbrLen S.coe u v d) := by
  classical
  let coreMap := starCoreMap k d rays
  let C := coreVerts coreMap
  set N := 2 * k * (2 * k) with hN_def
  have hk : 2 ≤ k := hw.hk
  have hd : 3 ≤ d := hw.hd
  have hs_nc : s ∉ C := starWitness_s_not_mem_core hT hw
  have hIsoE : S.coe ≃g T.induced := Classical.choice hIso
  have hS_tree : S.coe.IsTree := by
    have : Nonempty S.verts := ⟨hIsoE.symm ⟨s, hw.hs⟩⟩
    refine ⟨⟨fun u v => ?_⟩, fun u p hp => ?_⟩
    · obtain ⟨w⟩ := hT.1.preconnected (hIsoE u) (hIsoE v)
      exact ⟨(w.map hIsoE.symm.toHom).copy (hIsoE.symm_apply_apply u) (hIsoE.symm_apply_apply v)⟩
    · exact hT.2 (p.map hIsoE.toHom) (by
        rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
        refine ⟨?_, fun hnil => hp.2.1 (by cases p <;> simp at hnil ⊢), ?_⟩
        · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
          exact hp.1.edges_nodup.map (Sym2.map.injective hIsoE.injective)
        · rw [SimpleGraph.Walk.support_map]
          cases hsp : p.support with
          | nil => exact absurd hsp (SimpleGraph.Walk.support_ne_nil p)
          | cons a l =>
            rw [hsp] at hp
            simpa using hp.2.2.map hIsoE.injective)
  -- Helper: vertices of `S` split into odd (`2*t+1`, `t ∉ C`) and even (`2*g`, `g ∈ V(G)`).
  have hS_vert_cases : ∀ u : S.verts,
      (∃ g ∈ x.host.vertices, u.1.1 = 2 * g) ∨
      (∃ t ∈ T.vertices, t ∉ C ∧ u.1.1 = 2 * t + 1) := fun u =>
    (quotientHost_mem_vertices_iff u.1.1).mp u.1.2
  -- Embedding of non-core vertices `V(T) \ C` into `S.verts` via `t ↦ 2 * t + 1`.
  let NonCore := {t : {v // v ∈ T.vertices} // t.1 ∉ C}
  let embOdd : NonCore → S.verts := fun t =>
    let hm := quotientRainbow_nonCore_mem hspec hIso hRain t.1.2 t.2
    ⟨⟨2 * t.1.1 + 1, hm.choose⟩, hm.choose_spec⟩
  have hembOdd_val : ∀ t : NonCore, (embOdd t).1.1 = 2 * t.1.1 + 1 := fun _ => rfl
  have hembOdd_inj : Function.Injective embOdd := fun t₁ t₂ h => by
    have hv := congrArg (fun w : S.verts => w.1.1) h
    simp only [hembOdd_val] at hv
    exact Subtype.ext (Subtype.ext (by omega))
  -- Every odd vertex in `S.verts` is in the range of `embOdd`.
  have hodd_eq_emb : ∀ u : S.verts, u.1.1 % 2 = 1 →
      ∃ t : NonCore, u = embOdd t := by
    intro u hmod
    rcases hS_vert_cases u with ⟨g, _, hge⟩ | ⟨t, htV, htNC, hte⟩
    · omega
    · refine ⟨⟨⟨t, htV⟩, htNC⟩, Subtype.ext (Subtype.ext ?_)⟩
      rw [hte, hembOdd_val]
  -- Non-core adjacency in `S` matches `T` exactly.
  have hodd_adj_iff : ∀ t₁ t₂ : NonCore,
      S.coe.Adj (embOdd t₁) (embOdd t₂) ↔ T.toSimpleGraph.Adj t₁.1.1 t₂.1.1 := by
    intro t₁ t₂
    constructor
    · intro hadj
      obtain ⟨e, he, hcol⟩ := quotientRainbow_edge_has_color hadj
      rw [quotientHost_hasEdgeColor_iff] at hcol
      rcases hcol with ⟨e', he', _, hcase⟩
      have he'_T := (mem_canonicalEdges_iff T e').mp he'
      rcases hcase with ⟨_, _, g₁, g₂, _, _, _, _, h1, _⟩ |
          ⟨_, _, g, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
          ⟨_, _, g, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
          ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h2; omega
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h2; omega
      · simp only [hembOdd_val] at h1 h2
        have ha : t₁.1.1 = e'.1 := by omega
        have hb : t₂.1.1 = e'.2 := by omega
        rw [ha, hb]; exact he'_T.2.2.2
      · simp only [hembOdd_val] at h1 h2
        have ha : t₁.1.1 = e'.2 := by omega
        have hb : t₂.1.1 = e'.1 := by omega
        rw [ha, hb]; exact he'_T.2.2.2.symm
    · intro hadj
      obtain ⟨hp1, hp2, hSadj⟩ := quotientRainbow_nonCore_adj hRain t₁.1.2 t₂.1.2 t₁.2 t₂.2 hadj
      exact hSadj
  -- Cross-edge target vertices `aVM v m : {g // g ∈ x.host.vertices}` for `v < N, m < 6`.
  let aVM : ∀ v m, v < N → m < 6 → {g // g ∈ x.host.vertices} := fun v m hv hm =>
    rainbow_crossTarget hspec hIso hRain hw.hs hs_nc
      (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, 0, by omega, rfl⟩)
      (starWitness_adj_s_zero hT hw hv hm)
  let aVMVert : ∀ v m, v < N → m < 6 → S.verts := fun v m hv hm =>
    let hsp := (rainbow_crossTarget_spec hspec hIso hRain hw.hs hs_nc
      (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, 0, by omega, rfl⟩)
      (starWitness_adj_s_zero hT hw hv hm)).2
    ⟨⟨2 * (aVM v m hv hm).1, hsp.choose_spec.choose⟩, S.edge_vert hsp.choose_spec.choose_spec.symm⟩
  have haVM_col : ∀ v m hv hm,
      lookupCol x.host x.colList (aVM v m hv hm).1 = starRayImg k d v m 0 := fun v m hv hm => by
    have h1 := (rainbow_crossTarget_spec hspec hIso hRain hw.hs hs_nc
      (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, 0, by omega, rfl⟩)
      (starWitness_adj_s_zero hT hw hv hm)).1
    exact h1.trans (starWitness_coreVal hT hw hv hm (by omega))
  have haVM_inj : ∀ v₁ m₁ hv₁ hm₁ v₂ m₂ hv₂ hm₂,
      (aVM v₁ m₁ hv₁ hm₁).1 = (aVM v₂ m₂ hv₂ hm₂).1 → v₁ = v₂ ∧ m₁ = m₂ := by
    intro v₁ m₁ hv₁ hm₁ v₂ m₂ hv₂ hm₂ heq
    have hc : starRayImg k d v₁ m₁ 0 = starRayImg k d v₂ m₂ 0 := by
      rw [← haVM_col v₁ m₁ hv₁ hm₁, ← haVM_col v₂ m₂ hv₂ hm₂, heq]
    exact starRayImg_zero_inj hd hm₁ hm₂ hc
  have haVM_adj : ∀ v m hv hm,
      S.coe.Adj (embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩) (aVMVert v m hv hm) := fun v m hv hm => by
    have hsp := (rainbow_crossTarget_spec hspec hIso hRain hw.hs hs_nc
      (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, 0, by omega, rfl⟩)
      (starWitness_adj_s_zero hT hw hv hm)).2
    exact hsp.choose_spec.choose_spec
  -- Any `S`-edge between an odd vertex `embOdd t` and an even vertex `u` must have `t = s` and
  -- `u = aVMVert v m` for some `v < N, m < 6`.
  have hcross_S_only : ∀ (t : NonCore) (u : S.verts),
      u.1.1 % 2 = 0 → S.coe.Adj (embOdd t) u →
      t.1.1 = s ∧ ∃ (v : ℕ) (hv : v < N) (m : ℕ) (hm : m < 6), u = aVMVert v m hv hm := by
    intro t u hu_even hadj
    obtain ⟨e, he, hcol⟩ := quotientRainbow_edge_has_color hadj
    rw [quotientHost_hasEdgeColor_iff] at hcol
    rcases hcol with ⟨e', he', _, hcase⟩
    have he'_T := (mem_canonicalEdges_iff T e').mp he'
    have hcross_pair : ∃ y ∈ C, T.toSimpleGraph.Adj t.1.1 y ∧
        ∃ g ∈ x.host.vertices, lookupCol x.host x.colList g = coreVal coreMap y ∧
          u.1.1 = 2 * g := by
      rcases hcase with ⟨_, _, _, _, _, _, _, _, h1, _⟩ |
          ⟨h1c, h2n, g, hgV, hgcol, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
          ⟨h1n, h2c, g, hgV, hgcol, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
          ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h1
        have hte : t.1.1 = e'.2 := by omega
        exact ⟨e'.1, h1c, hte ▸ he'_T.2.2.2.symm, g, hgV, hgcol, h2⟩
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h1
        have hte : t.1.1 = e'.1 := by omega
        exact ⟨e'.2, h2c, hte ▸ he'_T.2.2.2, g, hgV, hgcol, h2⟩
      · omega
      · omega
    rcases hcross_pair with ⟨y, hyC, hty, g, hgV, hgcol, hu_eq⟩
    obtain ⟨hts, v, hv, m, hm, rfl⟩ := starWitness_cross_eq hT hw t.1.2 t.2 hyC hty
    refine ⟨hts, v, hv, m, hm, ?_⟩
    have huniq1 := (quotientRainbow_unique_crossEdge hspec hIso hRain hw.hs hs_nc hyC
      (starWitness_adj_s_zero hT hw hv hm)).choose_spec.2 ⟨g, hgV⟩
      ⟨hgcol, by
        refine ⟨(embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩).1.2, by rw [← hu_eq]; exact u.1.2, ?_⟩
        have ht_eq : t = ⟨⟨s, hw.hs⟩, hs_nc⟩ := Subtype.ext (Subtype.ext hts)
        have hu_pt : (⟨2 * g, by rw [← hu_eq]; exact u.1.2⟩ :
            {w // w ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices}) = u.1 :=
          Subtype.ext hu_eq.symm
        rw [ht_eq] at hadj
        simpa [hu_pt] using hadj⟩
    have huniq2 := (quotientRainbow_unique_crossEdge hspec hIso hRain hw.hs hs_nc hyC
      (starWitness_adj_s_zero hT hw hv hm)).choose_spec.2 (aVM v m hv hm)
      (rainbow_crossTarget_spec hspec hIso hRain hw.hs hs_nc hyC
        (starWitness_adj_s_zero hT hw hv hm))
    have hg_eq : g = (aVM v m hv hm).1 := congrArg Subtype.val (huniq1.trans huniq2.symm)
    exact Subtype.ext (Subtype.ext (by rw [hu_eq, hg_eq]))
  -- Helper: `SimpleGraph.degree` is independent of the `Fintype` instance on `neighborSet`.
  have hdeg_irrel : ∀ {V : Type} (G : SimpleGraph V) (v : V)
      (i₁ i₂ : Fintype (G.neighborSet v)),
      @SimpleGraph.degree V G v i₁ = @SimpleGraph.degree V G v i₂ := fun G v i₁ i₂ => by
    congr 1; exact Subsingleton.elim i₁ i₂
  have hdeg_eq_of_eq : ∀ {V : Type} (G : SimpleGraph V) {u v : V} (h : u = v)
      [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)],
      G.degree u = G.degree v := fun G h _ _ => by subst h; exact hdeg_irrel G _ _ _
  -- Degree identity on `NonCore`: polymorphic over `Fintype` instances so `rw [hdeg_odd]` never
  -- spins.
  have hdeg_odd_base : ∀ t : NonCore, S.coe.degree (embOdd t) = T.induced.degree t.1 := by
    intro t
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hts : t.1.1 = s
    · -- Split `S`-neighbours of `embOdd s` into odd (`T \ C`) and even (`aVM`).
      have ht_eq : t = ⟨⟨s, hw.hs⟩, hs_nc⟩ := Subtype.ext (Subtype.ext hts)
      subst ht_eq
      have hS_split := (Finset.card_filter_add_card_filter_not (s := S.coe.neighborFinset
        (embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩)) (p := fun u : S.verts => u.1.1 % 2 = 1)).symm
      have hT_split := (Finset.card_filter_add_card_filter_not (s := T.induced.neighborFinset
        ⟨s, hw.hs⟩) (p := fun w : {v // v ∈ T.vertices} => w.1 ∉ C)).symm
      rw [hS_split, hT_split]
      congr 1
      · refine Finset.card_bij
          (fun u hu => (hodd_eq_emb u (Finset.mem_filter.mp hu).2).choose.1)
          (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_) (fun w hw_mem => ?_)
        · have hf := Finset.mem_filter.mp hu
          set t' := (hodd_eq_emb u hf.2).choose
          have hu_eq : u = embOdd t' := (hodd_eq_emb u hf.2).choose_spec
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          have hadj : S.coe.Adj (embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩) (embOdd t') := by
            rw [← hu_eq]; exact (SimpleGraph.mem_neighborFinset ..).mp hf.1
          exact ⟨(hodd_adj_iff _ _).mp hadj, t'.2⟩
        · have hf₁ := Finset.mem_filter.mp hu₁
          have hf₂ := Finset.mem_filter.mp hu₂
          rw [(hodd_eq_emb u₁ hf₁.2).choose_spec, (hodd_eq_emb u₂ hf₂.2).choose_spec]
          congr 1; exact Subtype.ext heq
        · rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw_mem
          refine ⟨embOdd ⟨w, hw_mem.2⟩,
            Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr
            ((hodd_adj_iff _ _).mpr hw_mem.1), by simp [hembOdd_val]⟩, ?_⟩
          have hch := (hodd_eq_emb (embOdd ⟨w, hw_mem.2⟩) (by simp [hembOdd_val])).choose_spec
          exact congrArg Subtype.val (hembOdd_inj hch).symm
      · -- Even `S`-neighbours of `embOdd s` and `C`-neighbours of `s` both have size `6 * N`.
        have hS_even_card : ((S.coe.neighborFinset (embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩)).filter
            fun u : S.verts => ¬u.1.1 % 2 = 1).card = 6 * N := by
          have hbij := Finset.card_bij (s := (Finset.univ : Finset (Fin N × Fin 6)))
            (t := (S.coe.neighborFinset (embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩)).filter
              fun u : S.verts => ¬u.1.1 % 2 = 1)
            (fun p _ => aVMVert p.1.1 p.2.1 p.1.2 p.2.2)
            (fun p _ => Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr
              (haVM_adj p.1.1 p.2.1 p.1.2 p.2.2), by
                change ¬(2 * (aVM p.1.1 p.2.1 p.1.2 p.2.2).1) % 2 = 1; omega⟩)
            (fun p₁ _ p₂ _ heq => by
              have hv : 2 * (aVM p₁.1.1 p₁.2.1 p₁.1.2 p₁.2.2).1 =
                  2 * (aVM p₂.1.1 p₂.2.1 p₂.1.2 p₂.2.2).1 :=
                congrArg (fun w : S.verts => w.1.1) heq
              obtain ⟨h1, h2⟩ := haVM_inj p₁.1.1 p₁.2.1 p₁.1.2 p₁.2.2 p₂.1.1 p₂.2.1 p₂.1.2 p₂.2.2
                (by omega)
              exact Prod.ext (Fin.ext h1) (Fin.ext h2))
            (fun u hu => by
              have hf := Finset.mem_filter.mp hu
              obtain ⟨_, v, hv, m, hm, rfl⟩ := hcross_S_only ⟨⟨s, hw.hs⟩, hs_nc⟩ u
                (by omega) ((SimpleGraph.mem_neighborFinset ..).mp hf.1)
              exact ⟨(⟨v, hv⟩, ⟨m, hm⟩), Finset.mem_univ _, rfl⟩)
          rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          omega
        have hT_core_card : ((T.induced.neighborFinset ⟨s, hw.hs⟩).filter
            fun w : {v // v ∈ T.vertices} => ¬w.1 ∉ C).card = 6 * N := by
          have hbij := Finset.card_bij (s := (Finset.univ : Finset (Fin N × Fin 6)))
            (t := (T.induced.neighborFinset ⟨s, hw.hs⟩).filter
              fun w : {v // v ∈ T.vertices} => ¬w.1 ∉ C)
            (fun p _ => ⟨starCoreVert rays p.1.1 p.2.1 0,
              hspec.core_sub_T _ (starWitness_mem_coreVerts.mpr
                ⟨p.1.1, p.1.2, p.2.1, p.2.2, 0, by omega, rfl⟩)⟩)
            (fun p _ => Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr
              (starWitness_adj_s_zero hT hw p.1.2 p.2.2), not_not.mpr
                (starWitness_mem_coreVerts.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, 0, by omega, rfl⟩)⟩)
            (fun p₁ _ p₂ _ heq => by
              obtain ⟨h1, h2, _⟩ := starWitness_coord_inj hT hw p₁.1.2 p₁.2.2 (by omega)
                p₂.1.2 p₂.2.2 (by omega) (congrArg Subtype.val heq)
              exact Prod.ext (Fin.ext h1) (Fin.ext h2))
            (fun w hw_m => by
              have hf := Finset.mem_filter.mp hw_m
              have hwC : w.1 ∈ C := not_not.mp hf.2
              have hadj_sw : T.toSimpleGraph.Adj s w.1 :=
                (SimpleGraph.mem_neighborFinset T.induced ⟨s, hw.hs⟩ w).mp hf.1
              obtain ⟨_, v, hv, m, hm, hweq⟩ := starWitness_cross_eq hT hw hw.hs hs_nc hwC hadj_sw
              exact ⟨(⟨v, hv⟩, ⟨m, hm⟩), Finset.mem_univ _, Subtype.ext hweq.symm⟩)
          rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          omega
        rw [hS_even_card, hT_core_card]
    · -- `t ≠ s`: every `S`-neighbour of `embOdd t` is odd and every `T`-neighbour is non-core.
      refine Finset.card_bij
        (fun u hu =>
          have hodd : u.1.1 % 2 = 1 := by
            by_contra hev
            have := (hcross_S_only t u (by omega) ((SimpleGraph.mem_neighborFinset ..).mp hu)).1
            exact hts this
          (hodd_eq_emb u hodd).choose.1)
        (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_) (fun w hw_m => ?_)
      · have hodd : u.1.1 % 2 = 1 := by
          by_contra hev
          exact hts (hcross_S_only t u (by omega) ((SimpleGraph.mem_neighborFinset ..).mp hu)).1
        set t' := (hodd_eq_emb u hodd).choose
        have hu_eq : u = embOdd t' := (hodd_eq_emb u hodd).choose_spec
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        rw [hu_eq] at hu
        exact (hodd_adj_iff t t').mp hu
      · have hodd₁ : u₁.1.1 % 2 = 1 := by
          by_contra hev
          exact hts (hcross_S_only t u₁ (by omega) ((SimpleGraph.mem_neighborFinset ..).mp hu₁)).1
        have hodd₂ : u₂.1.1 % 2 = 1 := by
          by_contra hev
          exact hts (hcross_S_only t u₂ (by omega) ((SimpleGraph.mem_neighborFinset ..).mp hu₂)).1
        rw [(hodd_eq_emb u₁ hodd₁).choose_spec, (hodd_eq_emb u₂ hodd₂).choose_spec]
        congr 1; exact Subtype.ext heq
      · rw [SimpleGraph.mem_neighborFinset] at hw_m
        have hwNC : w.1 ∉ C := fun hwC =>
          hts (starWitness_cross_eq hT hw t.1.2 t.2 hwC hw_m).1
        refine ⟨embOdd ⟨w, hwNC⟩,
          (SimpleGraph.mem_neighborFinset ..).mpr ((hodd_adj_iff t ⟨w, hwNC⟩).mpr hw_m), ?_⟩
        have hodd : (embOdd ⟨w, hwNC⟩).1.1 % 2 = 1 := by simp [hembOdd_val]
        exact congrArg Subtype.val (hembOdd_inj (hodd_eq_emb _ hodd).choose_spec).symm
  have hdeg_odd : ∀ (t : NonCore) [Fintype (S.coe.neighborSet (embOdd t))]
      [Fintype (T.induced.neighborSet t.1)],
      S.coe.degree (embOdd t) = T.induced.degree t.1 := fun t _ _ =>
    (hdeg_irrel S.coe (embOdd t) _ _).trans ((hdeg_odd_base t).trans (hdeg_irrel T.induced t.1 _ _))
  -- Step 1: Every even vertex `u ∈ S.verts` has `S.coe.degree u ≤ 2`!
  have hdeg_even_le_two : ∀ u : S.verts, u.1.1 % 2 = 0 → S.coe.degree u ≤ 2 := by
    have hsum_eq : ∑ u : S.verts, (S.coe.degree u - 2) =
        ∑ t : {v // v ∈ T.vertices}, (T.induced.degree t - 2) := by
      refine Fintype.sum_equiv hIsoE.toEquiv _ _ fun u => ?_
      exact congrArg (· - 2) ((hdeg_irrel S.coe u _ _).trans
        ((hIsoE.degree_eq u).symm.trans (hdeg_irrel T.induced (hIsoE u) _ _)))
    have hS_split : ∑ u : S.verts, (S.coe.degree u - 2) =
        (∑ u ∈ Finset.univ.filter (fun u : S.verts => u.1.1 % 2 = 1), (S.coe.degree u - 2)) +
        (∑ u ∈ Finset.univ.filter (fun u : S.verts => ¬u.1.1 % 2 = 1), (S.coe.degree u - 2)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hT_split : ∑ t : {v // v ∈ T.vertices}, (T.induced.degree t - 2) =
        (∑ t ∈ Finset.univ.filter (fun t : {v // v ∈ T.vertices} => t.1 ∉ C),
          (T.induced.degree t - 2)) +
        (∑ t ∈ Finset.univ.filter (fun t : {v // v ∈ T.vertices} => ¬t.1 ∉ C),
          (T.induced.degree t - 2)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hodd_sum :
        (∑ u ∈ Finset.univ.filter (fun u : S.verts => u.1.1 % 2 = 1), (S.coe.degree u - 2)) =
        (∑ t ∈ Finset.univ.filter (fun t : {v // v ∈ T.vertices} => t.1 ∉ C),
          (T.induced.degree t - 2)) := by
      refine Finset.sum_bij (fun u hu => (hodd_eq_emb u (Finset.mem_filter.mp hu).2).choose.1)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hodd_eq_emb u (Finset.mem_filter.mp hu).2).choose.2⟩)
        (fun u₁ hu₁ u₂ hu₂ heq => by
          rw [(hodd_eq_emb u₁ (Finset.mem_filter.mp hu₁).2).choose_spec,
              (hodd_eq_emb u₂ (Finset.mem_filter.mp hu₂).2).choose_spec]
          congr 1; exact Subtype.ext heq)
        (fun t ht => by
          have htNC := (Finset.mem_filter.mp ht).2
          have hodd_emb : (embOdd ⟨t, htNC⟩).1.1 % 2 = 1 := by simp [hembOdd_val]
          refine ⟨embOdd ⟨t, htNC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd_emb⟩,
            congrArg Subtype.val (hembOdd_inj (hodd_eq_emb _ hodd_emb).choose_spec).symm⟩)
        (fun u hu => by
          have hch := (hodd_eq_emb u (Finset.mem_filter.mp hu).2).choose_spec
          conv_lhs => rw [hch]
          rw [hdeg_odd])
    have hcore_sum_zero :
        (∑ t ∈ Finset.univ.filter (fun t : {v // v ∈ T.vertices} => ¬t.1 ∉ C),
          (T.induced.degree t - 2)) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hle := starWitness_core_deg_le_two hT hw t.2 (not_not.mp (Finset.mem_filter.mp ht).2)
      have hle' : T.induced.degree t ≤ 2 := by
        simpa only [hdeg_irrel T.induced t _ _] using hle
      omega
    have heven_sum_zero :
        (∑ u ∈ Finset.univ.filter (fun u : S.verts => ¬u.1.1 % 2 = 1),
          (S.coe.degree u - 2)) = 0 := by omega
    intro u hu_even
    have hu_in : u ∈ Finset.univ.filter (fun u : S.verts => ¬u.1.1 % 2 = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have h0 := (Finset.sum_eq_zero_iff.mp heven_sum_zero) u hu_in
    omega
  -- Step 2: `IsRayNbrLen` agrees on pairs of `NonCore` vertices between `S.coe` and `T.induced`.
  have hdeg_s_ge3 : 3 ≤ T.induced.degree ⟨s, hw.hs⟩ := by
    have hge := starWitness_deg_s_ge hT hw
    have hge' : 6 * (2 * k * (2 * k)) ≤ T.induced.degree ⟨s, hw.hs⟩ := by
      simpa only [hdeg_irrel T.induced ⟨s, hw.hs⟩ _ _] using hge
    have : 1 ≤ 2 * k * (2 * k) := by nlinarith
    omega
  have hpath_copy : ∀ {V : Type} {G : SimpleGraph V} {u u' v : V} (h : u = u')
      (q : G.Walk u v), q.IsPath → (q.copy h rfl).IsPath := fun h q hq => by
    subst h; exact hq
  have hray_nonCore_iff : ∀ (u w : NonCore),
      3 ≤ T.induced.degree u.1 →
      (IsRayNbrLen S.coe (embOdd u) (embOdd w) d ↔ IsRayNbrLen T.induced u.1 w.1 d) := by
    intro u w hdegu
    constructor
    · rintro ⟨hadj, ℓ, p, ⟨hp, hsrc, hdegℓ⟩, hgv1⟩
      have hlen_p : p.length = d := hp.2.1
      -- Every vertex `p.getVert j` (`j ≥ 1`) has degree `≤ 2`, so it cannot equal `embOdd s`,
      -- hence by induction every `p.getVert j` is odd (`= embOdd ...`)!
      have hall_odd : ∀ j, j ≤ p.length → (p.getVert j).1.1 % 2 = 1 := by
        intro j
        induction j with
        | zero => intro _; rw [SimpleGraph.Walk.getVert_zero]; simp [hembOdd_val]
        | succ m ih =>
          intro hm
          have hpm_odd := ih (by omega)
          obtain ⟨tm, htm⟩ := hodd_eq_emb (p.getVert m) hpm_odd
          have hadj_m : S.coe.Adj (p.getVert m) (p.getVert (m + 1)) :=
            p.adj_getVert_succ (by omega)
          by_contra hev
          rw [htm] at hadj_m
          have htms := (hcross_S_only tm (p.getVert (m + 1)) (by omega) hadj_m).1
          by_cases hm0 : m = 0
          · subst hm0
            rw [SimpleGraph.Walk.getVert_zero] at htm
            rw [hgv1] at hev; simp [hembOdd_val] at hev
          · have hdeg_m : S.coe.degree (p.getVert m) = 2 :=
              hp.2.2.2.2.2 m (by omega) (by omega)
            rw [htm, hdeg_odd] at hdeg_m
            have htm_eq : tm.1 = ⟨s, hw.hs⟩ := Subtype.ext htms
            rw [htm_eq] at hdeg_m
            omega
      let xT : Fin (d + 1) → {v // v ∈ T.vertices} := fun j =>
        (hodd_eq_emb (p.getVert j.1) (hall_odd j.1 (by omega))).choose.1
      have hxT_emb : ∀ j : Fin (d + 1), p.getVert j.1 =
          embOdd (hodd_eq_emb (p.getVert j.1) (hall_odd j.1 (by omega))).choose := fun j =>
        (hodd_eq_emb (p.getVert j.1) (hall_odd j.1 (by omega))).choose_spec
      have hxT_inj : Function.Injective xT := fun a b hab => by
        have hch_eq : (hodd_eq_emb (p.getVert a.1) (hall_odd a.1 (by omega))).choose =
            (hodd_eq_emb (p.getVert b.1) (hall_odd b.1 (by omega))).choose := Subtype.ext hab
        have hgv_eq : p.getVert a.1 = p.getVert b.1 := by rw [hxT_emb a, hxT_emb b, hch_eq]
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at hgv_eq
        exact Fin.ext (hp.1.support_nodup.getElem_inj_iff.mp hgv_eq)
      have hxT_adj : ∀ j : Fin d, T.induced.Adj (xT j.castSucc) (xT j.succ) := fun j => by
        have hadj_j : S.coe.Adj (p.getVert j.castSucc.1) (p.getVert j.succ.1) :=
          p.adj_getVert_succ (by have := j.2; dsimp only [Fin.val_castSucc]; omega)
        rw [hxT_emb j.castSucc, hxT_emb j.succ] at hadj_j
        exact (hodd_adj_iff _ _).mp hadj_j
      have hxT0 : xT 0 = u.1 := by
        have h0 : embOdd u =
            embOdd (hodd_eq_emb (p.getVert 0) (hall_odd 0 (by omega))).choose :=
          (SimpleGraph.Walk.getVert_zero p).symm.trans (hxT_emb 0)
        exact congrArg Subtype.val (hembOdd_inj h0).symm
      have hxT1 : xT ⟨1, by omega⟩ = w.1 := by
        have h1 : embOdd w =
            embOdd (hodd_eq_emb (p.getVert 1) (hall_odd 1 (by omega))).choose :=
          hgv1.symm.trans (hxT_emb ⟨1, by omega⟩)
        exact congrArg Subtype.val (hembOdd_inj h1).symm
      let wkT := (walkOfPath xT hxT_adj).copy hxT0 rfl
      have hwkT_path : wkT.IsPath :=
        hpath_copy hxT0 (walkOfPath xT hxT_adj) (walkOfPath_isPath xT hxT_inj hxT_adj)
      have hld : p.getVert d = ℓ := by
        have : p.getVert p.length = ℓ := p.getVert_length
        exact (congrArg p.getVert hlen_p.symm).trans this
      have hdeg_xd : T.induced.degree (xT ⟨d, by omega⟩) = 1 := by
        have hd_eq : S.coe.degree (p.getVert d) = 1 :=
          (hdeg_eq_of_eq S.coe hld).trans hdegℓ
        rw [hxT_emb ⟨d, by omega⟩, hdeg_odd] at hd_eq
        exact (hdeg_irrel T.induced _ _ _).trans hd_eq
      refine ⟨(hodd_adj_iff u w).mp hadj, xT ⟨d, by omega⟩, wkT, ⟨⟨hwkT_path,
        by rw [SimpleGraph.Walk.length_copy, walkOfPath_length], by omega, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · have h3 : 3 ≤ T.induced.degree u.1 :=
        Nat.le_trans hdegu (le_of_eq (hdeg_irrel T.induced u.1 _ _))
        omega
      · intro h2
        have : 1 = 2 := hdeg_xd.symm.trans ((hdeg_irrel T.induced _ _ _).trans h2)
        omega
      · intro i hi1 hi2
        rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert xT hxT_adj i (by omega)]
        have h2 := hp.2.2.2.2.2 i hi1 (by omega)
        rw [hxT_emb ⟨i, by omega⟩, hdeg_odd] at h2
        exact (hdeg_irrel T.induced _ _ _).trans h2
      · simp only [IsSource_def]
        exact Nat.le_trans hdegu (le_of_eq (hdeg_irrel T.induced u.1 _ _))
      · exact (hdeg_irrel T.induced (xT ⟨d, by omega⟩) _ _).trans hdeg_xd
      · rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert xT hxT_adj 1 (by omega), hxT1]
    · rintro ⟨hadj, ℓ, p, ⟨hp, hsrc, hdegℓ⟩, hgv1⟩
      have hlen_p : p.length = d := hp.2.1
      -- Symmetric direction: every vertex on `p` in `T` is non-core!
      have hall_nc : ∀ j, j ≤ p.length → (p.getVert j).1 ∉ C := by
        intro j
        induction j with
        | zero => intro _; rw [SimpleGraph.Walk.getVert_zero]; exact u.2
        | succ m ih =>
          intro hm
          have hpm_nc := ih (by omega)
          have hadj_m : T.toSimpleGraph.Adj (p.getVert m).1 (p.getVert (m + 1)).1 :=
            p.adj_getVert_succ (by omega)
          intro hmemC
          have htms := (starWitness_cross_eq hT hw (p.getVert m).2 hpm_nc hmemC hadj_m).1
          by_cases hm0 : m = 0
          · subst hm0
            rw [hgv1] at hmemC; exact w.2 hmemC
          · have hdeg_m : T.induced.degree (p.getVert m) = 2 :=
              hp.2.2.2.2.2 m (by omega) (by omega)
            have hpm_eq : p.getVert m = ⟨s, hw.hs⟩ := Subtype.ext htms
            have hds := (hdeg_eq_of_eq T.induced hpm_eq).symm.trans hdeg_m
            have : 3 ≤ 2 := Nat.le_trans hdeg_s_ge3
              (le_of_eq ((hdeg_irrel T.induced ⟨s, hw.hs⟩ _ _).trans hds))
            omega
      let xS : Fin (d + 1) → S.verts := fun j =>
        embOdd ⟨p.getVert j.1, hall_nc j.1 (by omega)⟩
      have hxS_inj : Function.Injective xS := fun a b hab => by
        have hgv_eq : p.getVert a.1 = p.getVert b.1 := congrArg Subtype.val (hembOdd_inj hab)
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at hgv_eq
        exact Fin.ext (hp.1.support_nodup.getElem_inj_iff.mp hgv_eq)
      have hxS_adj : ∀ j : Fin d, S.coe.Adj (xS j.castSucc) (xS j.succ) := fun j =>
        (hodd_adj_iff _ _).mpr
          (p.adj_getVert_succ (by have := j.2; dsimp only [Fin.val_castSucc]; omega))
      have hxS0 : xS 0 = embOdd u := by
        dsimp only [xS]; congr 1; apply Subtype.ext; exact p.getVert_zero
      have hxS1 : xS ⟨1, by omega⟩ = embOdd w := by
        dsimp only [xS]; congr 1; apply Subtype.ext; exact hgv1
      let wkS := (walkOfPath xS hxS_adj).copy hxS0 rfl
      have hwkS_path : wkS.IsPath :=
        hpath_copy hxS0 (walkOfPath xS hxS_adj) (walkOfPath_isPath xS hxS_inj hxS_adj)
      have hld : p.getVert d = ℓ := by
        have : p.getVert p.length = ℓ := p.getVert_length
        exact (congrArg p.getVert hlen_p.symm).trans this
      have hdeg_ld : T.induced.degree (p.getVert d) = 1 :=
        (hdeg_eq_of_eq T.induced hld).trans hdegℓ
      refine ⟨(hodd_adj_iff u w).mpr hadj, xS ⟨d, by omega⟩, wkS, ⟨⟨hwkS_path,
        by rw [SimpleGraph.Walk.length_copy, walkOfPath_length], by omega, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · intro h2
        rw [hdeg_odd] at h2
        have : 3 ≤ 2 := Nat.le_trans hdegu (le_of_eq ((hdeg_irrel T.induced u.1 _ _).trans h2))
        omega
      · intro h2
        dsimp only [xS] at h2
        rw [hdeg_odd] at h2
        dsimp only at h2
        have : 1 = 2 := hdeg_ld.symm.trans ((hdeg_irrel T.induced _ _ _).trans h2)
        omega
      · intro i hi1 hi2
        rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert xS hxS_adj i (by omega)]
        dsimp only [xS]; rw [hdeg_odd]; dsimp only
        exact (hdeg_irrel T.induced _ _ _).trans (hp.2.2.2.2.2 i hi1 (by omega))
      · simp only [IsSource_def]
        rw [hdeg_odd]
        exact Nat.le_trans hdegu (le_of_eq (hdeg_irrel T.induced u.1 _ _))
      · dsimp only [xS]; rw [hdeg_odd]; dsimp only
        exact (hdeg_irrel T.induced (p.getVert d) _ _).trans hdeg_ld
      · rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert xS hxS_adj 1 (by omega), hxS1]
  -- Step 3 (`obs:colTisoSTretchStar`): EVERY `(v, m)` (`v < N, m < 6`) starts a length-`d` ray
  -- from `embOdd s` in `S`!
  have hall_aVM_ray : ∀ v m (hv : v < N) (hm : m < 6),
      IsRayNbrLen S.coe (embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩) (aVMVert v m hv hm) d := by
    let RS : Finset (S.verts × S.verts) := Finset.univ.filter fun p =>
      3 ≤ S.coe.degree p.1 ∧ IsRayNbrLen S.coe p.1 p.2 d
    let RT : Finset ({v // v ∈ T.vertices} × {v // v ∈ T.vertices}) := Finset.univ.filter fun p =>
      3 ≤ T.induced.degree p.1 ∧ IsRayNbrLen T.induced p.1 p.2 d
    have hcard_eq : RS.card = RT.card := by
      refine Finset.card_bij (fun p _ => (hIsoE p.1, hIsoE p.2))
        (fun p hp => by
          have hf := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by
            have hdeq : S.coe.degree p.1 = T.induced.degree (hIsoE p.1) :=
              (hdeg_irrel S.coe p.1 _ _).trans
                ((hIsoE.degree_eq p.1).symm.trans (hdeg_irrel T.induced (hIsoE p.1) _ _))
            exact Nat.le_trans hf.1 (le_of_eq hdeq),
            (iso_isRayNbrLen hIsoE p.1 p.2 d).mpr hf.2⟩)
        (fun p₁ _ p₂ _ heq => Prod.ext (hIsoE.injective (congrArg Prod.fst heq))
          (hIsoE.injective (congrArg Prod.snd heq)))
        (fun q hq => by
          have hf := (Finset.mem_filter.mp hq).2
          refine ⟨(hIsoE.symm q.1, hIsoE.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            ?_⟩,
            Prod.ext (hIsoE.apply_symm_apply _) (hIsoE.apply_symm_apply _)⟩
          · have hdeq : T.induced.degree q.1 = S.coe.degree (hIsoE.symm q.1) := by
              have h1 := (hIsoE.degree_eq (hIsoE.symm q.1))
              rw [hIsoE.apply_symm_apply] at h1
              exact (hdeg_irrel T.induced q.1 _ _).trans
                (h1.trans (hdeg_irrel S.coe (hIsoE.symm q.1) _ _))
            exact Nat.le_trans hf.1 (le_of_eq hdeq)
          · exact (iso_isRayNbrLen hIsoE _ _ d).mp (by simpa using hf.2))
    have hRS_split := (Finset.card_filter_add_card_filter_not (s := RS)
      (p := fun p : S.verts × S.verts => p.2.1.1 % 2 = 1)).symm
    have hRT_split := (Finset.card_filter_add_card_filter_not (s := RT)
      (p := fun p : {v // v ∈ T.vertices} × {v // v ∈ T.vertices} => p.2.1 ∉ C)).symm
    have hcommon_eq : (RS.filter fun p => p.2.1.1 % 2 = 1).card =
        (RT.filter fun p => p.2.1 ∉ C).card := by
      refine Finset.card_bij
        (fun p hp =>
          have hp1 : p.1.1.1 % 2 = 1 := by
            by_contra hev
            have hge := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
            have : 3 ≤ 2 := Nat.le_trans hge
              (Nat.le_trans (le_of_eq (hdeg_irrel S.coe p.1 _ _)) (hdeg_even_le_two p.1 (by omega)))
            omega
          have hp2 : p.2.1.1 % 2 = 1 := (Finset.mem_filter.mp hp).2
          ((hodd_eq_emb p.1 hp1).choose.1, (hodd_eq_emb p.2 hp2).choose.1))
        (fun p hp => by
          have hpf := Finset.mem_filter.mp hp
          have hrf := (Finset.mem_filter.mp hpf.1).2
          have hp1 : p.1.1.1 % 2 = 1 := by
            by_contra hev
            have : 3 ≤ 2 := Nat.le_trans hrf.1
              (Nat.le_trans (le_of_eq (hdeg_irrel S.coe p.1 _ _)) (hdeg_even_le_two p.1 (by omega)))
            omega
          set u := (hodd_eq_emb p.1 hp1).choose
          set w := (hodd_eq_emb p.2 hpf.2).choose
          have hp1e : p.1 = embOdd u := (hodd_eq_emb p.1 hp1).choose_spec
          have hp2e : p.2 = embOdd w := (hodd_eq_emb p.2 hpf.2).choose_spec
          have hdu : 3 ≤ T.induced.degree u.1 := by
            have hdeq : S.coe.degree p.1 = T.induced.degree u.1 :=
              (hdeg_eq_of_eq S.coe hp1e).trans (hdeg_odd u)
            exact Nat.le_trans hrf.1 (le_of_eq hdeq)
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, hdu, ?_⟩, w.2⟩
          rw [hp1e, hp2e] at hrf
          exact (hray_nonCore_iff u w hdu).mp hrf.2)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have hp₁1 : p₁.1.1.1 % 2 = 1 := by
            by_contra hev
            have hge := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
            have : 3 ≤ 2 := Nat.le_trans hge
              (Nat.le_trans (le_of_eq (hdeg_irrel S.coe p₁.1 _ _))
                (hdeg_even_le_two p₁.1 (by omega)))
            omega
          have hp₂1 : p₂.1.1.1 % 2 = 1 := by
            by_contra hev
            have hge := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
            have : 3 ≤ 2 := Nat.le_trans hge
              (Nat.le_trans (le_of_eq (hdeg_irrel S.coe p₂.1 _ _))
                (hdeg_even_le_two p₂.1 (by omega)))
            omega
          have hp₁2 := (Finset.mem_filter.mp hp₁).2
          have hp₂2 := (Finset.mem_filter.mp hp₂).2
          refine Prod.ext ?_ ?_
          · rw [(hodd_eq_emb p₁.1 hp₁1).choose_spec, (hodd_eq_emb p₂.1 hp₂1).choose_spec]
            congr 1; exact Subtype.ext (congrArg Prod.fst heq)
          · rw [(hodd_eq_emb p₁.2 hp₁2).choose_spec, (hodd_eq_emb p₂.2 hp₂2).choose_spec]
            congr 1; exact Subtype.ext (congrArg Prod.snd heq))
        (fun q hq => by
          have hqf := Finset.mem_filter.mp hq
          have hrf := (Finset.mem_filter.mp hqf.1).2
          have hq1_nc : q.1.1 ∉ C := fun hC => by
            have : 3 ≤ 2 := Nat.le_trans hrf.1
              (Nat.le_trans (le_of_eq (hdeg_irrel T.induced q.1 _ _))
                (starWitness_core_deg_le_two hT hw q.1.2 hC))
            omega
          let u : NonCore := ⟨q.1, hq1_nc⟩
          let w : NonCore := ⟨q.2, hqf.2⟩
          refine ⟨(embOdd u, embOdd w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [hdeg_odd]; exact hrf.1,
              (hray_nonCore_iff u w hrf.1).mpr hrf.2⟩, by simp [hembOdd_val]⟩, ?_⟩
          refine Prod.ext ?_ ?_
          · exact congrArg Subtype.val
              (hembOdd_inj (hodd_eq_emb (embOdd u) (by simp [hembOdd_val])).choose_spec).symm
          · exact congrArg Subtype.val
              (hembOdd_inj (hodd_eq_emb (embOdd w) (by simp [hembOdd_val])).choose_spec).symm)
    have hRT_core_card : (RT.filter fun p => ¬p.2.1 ∉ C).card = 6 * N := by
      have hbij := Finset.card_bij (s := (Finset.univ : Finset (Fin N × Fin 6)))
        (t := RT.filter fun p => ¬p.2.1 ∉ C)
        (fun p _ => (⟨s, hw.hs⟩, ⟨starCoreVert rays p.1.1 p.2.1 0,
          hspec.core_sub_T _ (starWitness_mem_coreVerts.mpr
            ⟨p.1.1, p.1.2, p.2.1, p.2.2, 0, by omega, rfl⟩)⟩))
        (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.le_trans hdeg_s_ge3 (le_of_eq (hdeg_irrel T.induced ⟨s, hw.hs⟩ _ _)),
          starWitness_ray_len hT hw p.1.2 p.2.2 _⟩, not_not.mpr
            (starWitness_mem_coreVerts.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, 0, by omega, rfl⟩)⟩)
        (fun p₁ _ p₂ _ heq => by
          obtain ⟨h1, h2, _⟩ := starWitness_coord_inj hT hw p₁.1.2 p₁.2.2 (by omega)
            p₂.1.2 p₂.2.2 (by omega) (congrArg (fun x => x.2.1) heq)
          exact Prod.ext (Fin.ext h1) (Fin.ext h2))
        (fun q hq => by
          have hqf := Finset.mem_filter.mp hq
          have hrf := (Finset.mem_filter.mp hqf.1).2
          have hq1_nc : q.1.1 ∉ C := fun hC => by
            have : 3 ≤ 2 := Nat.le_trans hrf.1
              (Nat.le_trans (le_of_eq (hdeg_irrel T.induced q.1 _ _))
                (starWitness_core_deg_le_two hT hw q.1.2 hC))
            omega
          obtain ⟨hs_eq, v, hv, m, hm, hweq⟩ := starWitness_cross_eq hT hw q.1.2 hq1_nc
            (not_not.mp hqf.2) hrf.2.1
          exact ⟨(⟨v, hv⟩, ⟨m, hm⟩), Finset.mem_univ _,
            Prod.ext (Subtype.ext hs_eq.symm) (Subtype.ext hweq.symm)⟩)
      rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
    have hRS_even_card : (RS.filter fun p => ¬p.2.1.1 % 2 = 1).card = 6 * N := by omega
    let GoodVM : Finset (Fin N × Fin 6) := Finset.univ.filter fun p =>
      IsRayNbrLen S.coe (embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩) (aVMVert p.1.1 p.2.1 p.1.2 p.2.2) d
    have hGood_card : GoodVM.card = (RS.filter fun p => ¬p.2.1.1 % 2 = 1).card := by
      refine Finset.card_bij
        (fun p _ => (embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩, aVMVert p.1.1 p.2.1 p.1.2 p.2.2))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [hdeg_odd]; exact Nat.le_trans hdeg_s_ge3 (le_of_eq (hdeg_irrel T.induced ⟨s,
            hw.hs⟩ _ _)),
          (Finset.mem_filter.mp hp).2⟩, by
            change ¬(2 * (aVM p.1.1 p.2.1 p.1.2 p.2.2).1) % 2 = 1; omega⟩)
        (fun p₁ _ p₂ _ heq => by
          have hv : 2 * (aVM p₁.1.1 p₁.2.1 p₁.1.2 p₁.2.2).1 =
              2 * (aVM p₂.1.1 p₂.2.1 p₂.1.2 p₂.2.2).1 :=
            congrArg (fun x => x.2.1.1) heq
          obtain ⟨h1, h2⟩ := haVM_inj p₁.1.1 p₁.2.1 p₁.1.2 p₁.2.2 p₂.1.1 p₂.2.1 p₂.1.2 p₂.2.2
            (by omega)
          exact Prod.ext (Fin.ext h1) (Fin.ext h2))
        (fun q hq => by
          have hqf := Finset.mem_filter.mp hq
          have hrf := (Finset.mem_filter.mp hqf.1).2
          have hq1_odd : q.1.1.1 % 2 = 1 := by
            by_contra hev
            have : 3 ≤ 2 := Nat.le_trans hrf.1
              (Nat.le_trans (le_of_eq (hdeg_irrel S.coe q.1 _ _)) (hdeg_even_le_two q.1 (by omega)))
            omega
          obtain ⟨t1, ht1⟩ := hodd_eq_emb q.1 hq1_odd
          have hadj_t : S.coe.Adj (embOdd t1) q.2 := by rw [← ht1]; exact hrf.2.1
          obtain ⟨ht1s, v, hv, m, hm, hq2e⟩ := hcross_S_only t1 q.2 (by omega) hadj_t
          have hq1e : q.1 = embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩ := by
            rw [ht1]; congr 1; exact Subtype.ext (Subtype.ext ht1s)
          refine ⟨(⟨v, hv⟩, ⟨m, hm⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Prod.ext hq1e.symm hq2e.symm⟩
          rw [← hq1e, ← hq2e]; exact hrf.2)
    have hGood_univ : GoodVM = Finset.univ := Finset.eq_univ_of_card GoodVM (by
      rw [hGood_card, hRS_even_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    intro v m hv hm
    have hmem : (⟨v, hv⟩, ⟨m, hm⟩) ∈ GoodVM := by rw [hGood_univ]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hmem).2
  refine ⟨fun u v hu hv hadj => ?_, fun u v w hwv m hm hu hv => ?_⟩
  · obtain ⟨t, rfl⟩ := hodd_eq_emb u hu
    obtain ⟨hts, w, hwv, m, hm, rfl⟩ := hcross_S_only t v hv hadj
    exact ⟨by rw [hembOdd_val, hts], w, hwv, m, hm, rfl⟩
  · have hu_eq : u = embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩ := Subtype.ext (Subtype.ext hu)
    have hv_eq : v = aVMVert w m hwv hm := Subtype.ext (Subtype.ext hv)
    rw [hu_eq, hv_eq]; exact hall_aVM_ray w m hwv hm

end StarPhase1

end Papers.arxiv_2301_01696
