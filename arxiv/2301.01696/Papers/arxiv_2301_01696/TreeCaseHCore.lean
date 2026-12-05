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

public import Papers.arxiv_2301_01696.TreeCaseHAux
public import Papers.arxiv_2301_01696.TreeQuotientBridge

import Mathlib.Tactic.Linarith

/-!
# Section 4.1 Part 2 (Unbounded `hal`-Number): Core Spec, Fracture Bound, and Finder Correctness

This module verifies that every `CaseHWitness` returned by `findCaseH` produces a valid
`QuotientCoreSpec T (caseHQ k d juncs) (caseHCoreMap k d path juncs rays)` whose induced fracture
`coreFracture` has at most `2` blocks at every vertex of `caseHQ`, and proves soundness and
completeness of `findCaseH` relative to `IsClosedStrongHalGadget`.
-/

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

section CaseHCore

/-- Explicit witness extracted from `findCaseH` on a tree `T`: a `hal`-gadget path `path` of
order `d ≥ 1`, `N = (2k)^2` strictly spaced junction indices `juncs`, and one off-path length-`d`
ray `rays[r]` at each junction `path[juncs[r]]`, with neither endpoint junction a fork. -/
public structure CaseHWitness (T : Graph) (k d : ℕ) (path juncs : List ℕ)
    (rays : List (List ℕ)) : Prop where
  hk : 2 ≤ k
  hd : 1 ≤ d
  hpath_nd : path.Nodup
  hpath_mem : ∀ x ∈ path, x ∈ T.vertices
  hpath_adj : ∀ i (hi : i + 1 < path.length), T.toSimpleGraph.Adj path[i] path[i + 1]
  hhal : ∀ i, 0 < i → i + 1 < path.length →
    (treeNbrs T (path.getD i 0)).length = 2 ∨
      (3 ≤ (treeNbrs T (path.getD i 0)).length ∧
        ∀ w ∈ treeNbrs T (path.getD i 0),
          w ≠ path.getD (i - 1) 0 → w ≠ path.getD (i + 1) 0 →
          ∃ r, rayEndLen T (path.getD i 0) w = some r ∧ r.length ≤ d + 1)
  hjunc : CaseHJuncSpec k d juncs
  hbounds : 2 * d < juncs.getD 0 0 ∧
    juncs.getD (2 * k * (2 * k) - 1) 0 + 2 * d + 1 < path.length
  hclosed : ¬isForkBool T (path.getD (juncs.getD 0 0) 0) ∧
    ¬isForkBool T (path.getD (juncs.getD (2 * k * (2 * k) - 1) 0) 0)
  hrays_len : rays.length = 2 * k * (2 * k)
  hray_at : ∀ r, r < 2 * k * (2 * k) →
    let j := juncs.getD r 0
    let ray := rays.getD r []
    ray.length = d + 1 ∧
      ∃ w ∈ treeNbrs T (path.getD j 0),
        w ≠ path.getD (j - 1) 0 ∧ w ≠ path.getD (j + 1) 0 ∧
        rayEndLen T (path.getD j 0) w = some ray

/-- Any `CaseHWitness` produces a valid `QuotientCoreSpec T (caseHQ k d juncs) (caseHCoreMap ...)`
whose induced fracture `coreFracture` has at most `2` blocks at every vertex of `caseHQ`. -/
public theorem caseHCoreSpec_and_blocks {T : Graph} (hT : T.induced.IsTree)
    {k d : ℕ} {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays) :
    ∃ hspec : QuotientCoreSpec T (caseHQ k d juncs) (caseHCoreMap k d path juncs rays),
      ∀ q, (coreFracture hspec).numBlocks q ≤ 2 := by
  set N := 2 * k * (2 * k) with hN
  set L := caseHCoreLen k juncs with hL
  set i0 := juncs.getD 0 0 with hi0
  have hk := hw.hk
  have hd := hw.hd
  have hN4 : 4 ≤ N := by rw [hN]; nlinarith
  have hi_le : ∀ r, r < N → i0 ≤ juncs.getD r 0 := fun r hr => by
    by_cases hr0 : r = 0
    · subst hr0; exact le_rfl
    · have := caseHJPos_strictMono hw.hjunc (by omega : 0 < r) hr
      simp only [caseHJPos_def] at this; omega
  have hj_lt_path : ∀ r, r < N → juncs.getD r 0 + 1 < path.length := fun r hr => by
    have hle := caseHJPos_le_coreLen hw.hjunc hr
    have h0 := hi_le r hr
    have h0N := hi_le (N - 1) (by omega)
    have hbd := hw.hbounds.2
    simp only [caseHCoreLen_def, caseHJPos_def] at hle
    rw [← hN] at hbd hle
    omega
  have hj_pos : ∀ r, r < N → 0 < juncs.getD r 0 := fun r hr => by
    have := hi_le r hr; have := hw.hbounds.1; omega
  have hL_lt_path : i0 + L < path.length := by
    have hle := hi_le (N - 1) (by omega)
    have hbd := hw.hbounds.2
    simp only [caseHCoreLen_def] at hL
    rw [← hN] at hbd hL
    omega
  have hj_eq_i0 : ∀ r, r < N → i0 + caseHJPos juncs r = juncs.getD r 0 := fun r hr => by
    have := hi_le r hr; simp only [caseHJPos_def]; omega
  have hray_props : ∀ r (hr : r < N),
      let ray := rays.getD r []
      let j := juncs.getD r 0
      ray.length = d + 1 ∧
      ∃ w ∈ T.vertices, w ≠ path[j - 1]'(by have := hj_lt_path r hr; omega) ∧
        w ≠ path[j + 1]'(hj_lt_path r hr) ∧
        rayEndLen T (path[j]'(by have := hj_lt_path r hr; omega)) w = some ray := by
    intro r hr
    obtain ⟨hlen, w, hwnbr, hwp, hwn, hrel⟩ := hw.hray_at r hr
    have hjlt := hj_lt_path r hr
    have hjpos := hj_pos r hr
    have hg0 : path.getD (juncs.getD r 0) 0 = path[juncs.getD r 0]'(by omega) :=
      List.getD_eq_getElem _ _ (by omega)
    have hgm : path.getD (juncs.getD r 0 - 1) 0 = path[juncs.getD r 0 - 1]'(by omega) :=
      List.getD_eq_getElem _ _ (by omega)
    have hgp : path.getD (juncs.getD r 0 + 1) 0 = path[juncs.getD r 0 + 1]'hjlt :=
      List.getD_eq_getElem _ _ hjlt
    rw [hg0] at hwnbr hrel
    rw [hgm] at hwp
    rw [hgp] at hwn
    exact ⟨hlen, w, ((mem_treeNbrs_iff T _ w).mp hwnbr).1, hwp, hwn, hrel⟩
  have hj_inj : ∀ r₁ r₂, r₁ < N → r₂ < N → juncs.getD r₁ 0 = juncs.getD r₂ 0 → r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := caseHJPos_strictMono hw.hjunc hlt hr₂
      have := hi_le r₁ hr₁; have := hi_le r₂ hr₂; simp only [caseHJPos_def] at *; omega
    · have := caseHJPos_strictMono hw.hjunc hgt hr₁
      have := hi_le r₁ hr₁; have := hi_le r₂ hr₂; simp only [caseHJPos_def] at *; omega
  -- Disjointness of spine vertices from all ray tail vertices, and among distinct ray tails.
  have hspine_ray_ne : ∀ p ≤ L, ∀ r < N, ∀ s < d,
      path.getD (i0 + p) 0 ≠ (rays.getD r []).getD (s + 1) 0 := by
    intro p hp r hr s hs
    obtain ⟨hlen, w, hwV, hwp, hwn, hrel⟩ := hray_props r hr
    have hg1 : path.getD (i0 + p) 0 = path[i0 + p]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hg2 : (rays.getD r []).getD (s + 1) 0 = (rays.getD r [])[s + 1]'(by omega) :=
      List.getD_eq_getElem _ _ (by omega)
    rw [hg1, hg2]
    exact (offPath_ray_disjoint_path hT hw.hpath_nd hw.hpath_mem hw.hpath_adj
      (hj_pos r hr) (hj_lt_path r hr) hwV hwp hwn hrel).1 (s + 1) (by omega) (by omega)
      (i0 + p) (by omega) |>.symm
  have hray_ray_inj : ∀ r₁ s₁ r₂ s₂, r₁ < N → s₁ < d → r₂ < N → s₂ < d →
      (rays.getD r₁ []).getD (s₁ + 1) 0 = (rays.getD r₂ []).getD (s₂ + 1) 0 →
      r₁ = r₂ ∧ s₁ = s₂ := by
    intro r₁ s₁ r₂ s₂ hr₁ hs₁ hr₂ hs₂ heq
    obtain ⟨hl₁, w₁, hw1V, hwp1, hwn1, hrel₁⟩ := hray_props r₁ hr₁
    obtain ⟨hl₂, w₂, hw2V, hwp2, hwn2, hrel₂⟩ := hray_props r₂ hr₂
    have hg1 : (rays.getD r₁ []).getD (s₁ + 1) 0 = (rays.getD r₁ [])[s₁ + 1]'(by omega) :=
      List.getD_eq_getElem _ _ (by omega)
    have hg2 : (rays.getD r₂ []).getD (s₂ + 1) 0 = (rays.getD r₂ [])[s₂ + 1]'(by omega) :=
      List.getD_eq_getElem _ _ (by omega)
    rw [hg1, hg2] at heq
    by_cases hre : r₁ = r₂
    · subst hre
      have hp1 := rayEndLen_eq_some_props hT (hw.hpath_mem _ (List.getElem_mem _)) hw1V hrel₁
      have := hp1.2.2.1.getElem_inj_iff.mp heq
      exact ⟨rfl, by omega⟩
    · have hjne : juncs.getD r₁ 0 ≠ juncs.getD r₂ 0 := fun h => hre (hj_inj r₁ r₂ hr₁ hr₂ h)
      exact absurd heq ((two_offPath_rays_disjoint hT hw.hpath_nd hw.hpath_mem hw.hpath_adj
        (hj_pos r₁ hr₁) (hj_lt_path r₁ hr₁) (hj_pos r₂ hr₂) (hj_lt_path r₂ hr₂) hjne
        hw1V hwp1 hwn1 hw2V hwp2 hwn2 hrel₁ hrel₂).1 (s₁ + 1) (by omega) (by omega)
        (s₂ + 1) (by omega) (by omega))
  -- Membership and Nodup of `coreVerts (caseHCoreMap ...)`.
  have hmem_coreMap : ∀ x, x ∈ caseHCoreMap k d path juncs rays ↔
      (∃ p ≤ L, x = (path.getD (i0 + p) 0, p)) ∨
      (∃ r < N, ∃ s < d, x = ((rays.getD r []).getD (s + 1) 0, caseHRayImg k L d r s)) := by
    intro x
    simp only [caseHCoreMap_def]
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨r, hr, s, hs, rfl⟩)
      · left; exact ⟨p, by omega, rfl⟩
      · right; exact ⟨r, hr, s, hs, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨r, hr, s, hs, rfl⟩)
      · left; exact ⟨p, by omega, rfl⟩
      · right; exact ⟨r, hr, s, hs, rfl⟩
  have hnodup_fst : (coreVerts (caseHCoreMap k d path juncs rays)).Nodup := by
    simp only [coreVerts_def, caseHCoreMap_def]
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_flatMap]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact (List.nodup_range ..).map_on fun a ha b hb heq => by
        rw [List.mem_range] at ha hb
        have hg1 : path.getD (i0 + a) 0 = path[i0 + a]'(by omega) :=
          List.getD_eq_getElem _ _ (by omega)
        have hg2 : path.getD (i0 + b) 0 = path[i0 + b]'(by omega) :=
          List.getD_eq_getElem _ _ (by omega)
        rw [hg1, hg2] at heq
        have := hw.hpath_nd.getElem_inj_iff.mp heq; omega
    · rw [List.nodup_flatMap]
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [List.mem_range] at hr
        exact (List.nodup_range ..).map_on fun s₁ hs₁ s₂ hs₂ heq => by
          rw [List.mem_range] at hs₁ hs₂
          exact (hray_ray_inj r s₁ r s₂ hr hs₁ hr hs₂ heq).2
      · refine (List.nodup_range ..).imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne => ?_
        rw [List.mem_range] at hr₁ hr₂
        intro x hx1 hx2
        rw [List.mem_map] at hx1 hx2
        rcases hx1 with ⟨s₁, hs₁, rfl⟩; rcases hx2 with ⟨s₂, hs₂, heq⟩
        rw [List.mem_range] at hs₁ hs₂
        exact hne (hray_ray_inj r₁ s₁ r₂ s₂ hr₁ hs₁ hr₂ hs₂ heq.symm).1
    · intro a ha b hb heq
      subst heq
      rw [List.mem_map] at ha
      rcases ha with ⟨p, hp, rfl⟩
      rw [List.mem_range] at hp
      rw [List.mem_flatMap] at hb
      rcases hb with ⟨r, hr, hbr⟩
      rw [List.mem_range] at hr
      rw [List.mem_map] at hbr
      rcases hbr with ⟨s, hs, heq⟩
      rw [List.mem_range] at hs
      exact hspine_ray_ne p (by omega) r hr s hs heq.symm
  have hmem_coreVerts : ∀ x, x ∈ coreVerts (caseHCoreMap k d path juncs rays) ↔
      (∃ p ≤ L, x = path.getD (i0 + p) 0) ∨
      (∃ r < N, ∃ s < d, x = (rays.getD r []).getD (s + 1) 0) := by
    intro x
    simp only [coreVerts_def]
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      rcases (hmem_coreMap _).mp hab with ⟨p, hp, he⟩ | ⟨r, hr, s, hs, he⟩
      · left; exact ⟨p, hp, congrArg Prod.fst he⟩
      · right; exact ⟨r, hr, s, hs, congrArg Prod.fst he⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨r, hr, s, hs, rfl⟩)
      · exact ⟨(_, p), (hmem_coreMap _).mpr (Or.inl ⟨p, hp, rfl⟩), rfl⟩
      · exact ⟨(_, caseHRayImg k L d r s), (hmem_coreMap _).mpr (Or.inr ⟨r, hr, s, hs, rfl⟩), rfl⟩
  have hval_spine : ∀ p ≤ L, coreVal (caseHCoreMap k d path juncs rays) (path.getD (i0 + p) 0) =
    p :=
    fun p hp => coreVal_eq_of_mem hnodup_fst ((hmem_coreMap _).mpr (Or.inl ⟨p, hp, rfl⟩))
  have hval_ray : ∀ r < N, ∀ s < d,
      coreVal (caseHCoreMap k d path juncs rays) ((rays.getD r []).getD (s + 1) 0) =
        caseHRayImg k L d r s :=
    fun r hr s hs => coreVal_eq_of_mem hnodup_fst ((hmem_coreMap _).mpr (Or.inr ⟨r, hr, s, hs,
      rfl⟩))
  -- Helper: characterise adjacency within `coreVerts`.
  have hadj_core : ∀ u v, u ∈ coreVerts (caseHCoreMap k d path juncs rays) →
      v ∈ coreVerts (caseHCoreMap k d path juncs rays) → T.toSimpleGraph.Adj u v →
      (∃ p < L, (u = path.getD (i0 + p) 0 ∧ v = path.getD (i0 + (p + 1)) 0) ∨
                (u = path.getD (i0 + (p + 1)) 0 ∧ v = path.getD (i0 + p) 0)) ∨
      (∃ r < N, (u = path.getD (i0 + caseHJPos juncs r) 0 ∧ v = (rays.getD r []).getD 1 0) ∨
                (u = (rays.getD r []).getD 1 0 ∧ v = path.getD (i0 + caseHJPos juncs r) 0)) ∨
      (∃ r < N, ∃ s, s + 1 < d ∧
        ((u = (rays.getD r []).getD (s + 1) 0 ∧ v = (rays.getD r []).getD (s + 2) 0) ∨
         (u = (rays.getD r []).getD (s + 2) 0 ∧ v = (rays.getD r []).getD (s + 1) 0))) := by
    intro u v hu hv hadj
    rcases (hmem_coreVerts u).mp hu with ⟨p₁, hp₁, rfl⟩ | ⟨r₁, hr₁, s₁, hs₁, rfl⟩ <;>
      rcases (hmem_coreVerts v).mp hv with ⟨p₂, hp₂, rfl⟩ | ⟨r₂, hr₂, s₂, hs₂, rfl⟩
    · -- spine-spine: `tree_path_no_chord` forces `|p₁ - p₂| = 1`
      have hg1 : path.getD (i0 + p₁) 0 = path[i0 + p₁]'(by omega) :=
        List.getD_eq_getElem _ _ (by omega)
      have hg2 : path.getD (i0 + p₂) 0 = path[i0 + p₂]'(by omega) :=
        List.getD_eq_getElem _ _ (by omega)
      rw [hg1, hg2] at hadj
      rcases tree_path_no_chord hT hw.hpath_nd hw.hpath_mem hw.hpath_adj
          (by omega) (by omega) hadj with h | h
      · have hp : p₂ = p₁ + 1 := by omega
        subst hp; left; exact ⟨p₁, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · have hp : p₁ = p₂ + 1 := by omega
        subst hp; left; exact ⟨p₂, by omega, Or.inr ⟨rfl, rfl⟩⟩
    · -- spine-ray: `offPath_ray_disjoint_path` forces `s₂ = 0` and `i0 + p₁ = juncs[r₂]`
      obtain ⟨hl₂, w₂, hw2V, hwp2, hwn2, hrel₂⟩ := hray_props r₂ hr₂
      have hg1 : path.getD (i0 + p₁) 0 = path[i0 + p₁]'(by omega) :=
        List.getD_eq_getElem _ _ (by omega)
      have hg2 : (rays.getD r₂ []).getD (s₂ + 1) 0 = (rays.getD r₂ [])[s₂ + 1]'(by omega) :=
        List.getD_eq_getElem _ _ (by omega)
      rw [hg1, hg2] at hadj
      have ⟨hs0, hpj⟩ := (offPath_ray_disjoint_path hT hw.hpath_nd hw.hpath_mem hw.hpath_adj
        (hj_pos r₂ hr₂) (hj_lt_path r₂ hr₂) hw2V hwp2 hwn2 hrel₂).2
        (s₂ + 1) (by omega) (by omega) (i0 + p₁) (by omega) hadj.symm
      have hs20 : s₂ = 0 := by omega
      subst hs20
      right; left
      refine ⟨r₂, hr₂, Or.inl ⟨?_, rfl⟩⟩
      congr 1; rw [hj_eq_i0 r₂ hr₂]; exact hpj
    · -- ray-spine: symmetric
      obtain ⟨hl₁, w₁, hw1V, hwp1, hwn1, hrel₁⟩ := hray_props r₁ hr₁
      have hg1 : (rays.getD r₁ []).getD (s₁ + 1) 0 = (rays.getD r₁ [])[s₁ + 1]'(by omega) :=
        List.getD_eq_getElem _ _ (by omega)
      have hg2 : path.getD (i0 + p₂) 0 = path[i0 + p₂]'(by omega) :=
        List.getD_eq_getElem _ _ (by omega)
      rw [hg1, hg2] at hadj
      have ⟨hs0, hpj⟩ := (offPath_ray_disjoint_path hT hw.hpath_nd hw.hpath_mem hw.hpath_adj
        (hj_pos r₁ hr₁) (hj_lt_path r₁ hr₁) hw1V hwp1 hwn1 hrel₁).2
        (s₁ + 1) (by omega) (by omega) (i0 + p₂) (by omega) hadj
      have hs10 : s₁ = 0 := by omega
      subst hs10
      right; left
      refine ⟨r₁, hr₁, Or.inr ⟨rfl, ?_⟩⟩
      congr 1; rw [hj_eq_i0 r₁ hr₁]; exact hpj
    · -- ray-ray: must be same ray and consecutive steps
      obtain ⟨hl₁, w₁, hw1V, hwp1, hwn1, hrel₁⟩ := hray_props r₁ hr₁
      obtain ⟨hl₂, w₂, hw2V, hwp2, hwn2, hrel₂⟩ := hray_props r₂ hr₂
      have hg1 : (rays.getD r₁ []).getD (s₁ + 1) 0 = (rays.getD r₁ [])[s₁ + 1]'(by omega) :=
        List.getD_eq_getElem _ _ (by omega)
      have hg2 : (rays.getD r₂ []).getD (s₂ + 1) 0 = (rays.getD r₂ [])[s₂ + 1]'(by omega) :=
        List.getD_eq_getElem _ _ (by omega)
      rw [hg1, hg2] at hadj
      by_cases hre : r₁ = r₂
      · subst hre
        have hp1 := rayEndLen_eq_some_props hT (hw.hpath_mem _ (List.getElem_mem _)) hw1V hrel₁
        rcases tree_path_no_chord hT hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2.2.2.1
            (by omega) (by omega) hadj with h | h
        · have hs : s₂ = s₁ + 1 := by omega
          subst hs; right; right; exact ⟨r₁, hr₁, s₁, by omega, Or.inl ⟨rfl, rfl⟩⟩
        · have hs : s₁ = s₂ + 1 := by omega
          subst hs; right; right; exact ⟨r₁, hr₁, s₂, by omega, Or.inr ⟨rfl, rfl⟩⟩
      · have hjne : juncs.getD r₁ 0 ≠ juncs.getD r₂ 0 := fun h => hre (hj_inj r₁ r₂ hr₁ hr₂ h)
        exact absurd hadj ((two_offPath_rays_disjoint hT hw.hpath_nd hw.hpath_mem hw.hpath_adj
          (hj_pos r₁ hr₁) (hj_lt_path r₁ hr₁) (hj_pos r₂ hr₂) (hj_lt_path r₂ hr₂) hjne
          hw1V hwp1 hwn1 hw2V hwp2 hwn2 hrel₁ hrel₂).2 (s₁ + 1) (by omega) (by omega)
          (s₂ + 1) (by omega) (by omega))
  -- Helper: `ordPair` injectivity on `caseHQ` edges induced by `caseHCoreMap`.
  have hspec : QuotientCoreSpec T (caseHQ k d juncs) (caseHCoreMap k d path juncs rays) := by
    refine ⟨hnodup_fst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `core_sub_T`
      intro t ht
      rcases (hmem_coreVerts t).mp ht with ⟨p, hp, rfl⟩ | ⟨r, hr, s, hs, rfl⟩
      · rw [List.getD_eq_getElem _ _ (by omega)]; exact hw.hpath_mem _ (List.getElem_mem _)
      · obtain ⟨hl, w, hwV, _, _, hrel⟩ := hray_props r hr
        have hp := rayEndLen_eq_some_props hT (hw.hpath_mem _ (List.getElem_mem _)) hwV hrel
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hp.2.2.2.1 _ (List.getElem_mem _)
    · -- `val_mem_Q`
      intro t ht
      rw [caseHQ_mem_vertices_iff hk]
      rcases (hmem_coreVerts t).mp ht with ⟨p, hp, rfl⟩ | ⟨r, hr, s, hs, rfl⟩
      · rw [hval_spine p hp]; left; exact hp
      · rw [hval_ray r hr s hs]
        simp only [caseHRayImg_def]
        split_ifs with hlt
        · right; left; exact ⟨r, hr, s + 1, by omega, hlt, rfl⟩
        · right; right; exact ⟨r, hr, rfl⟩
    · -- `edge_maps`
      intro u v hu hv hadj
      rcases hadj_core u v hu hv hadj with
        ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨r, hr, s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hval_spine p (by omega), hval_spine (p + 1) (by omega)]
        exact caseHQ_adj_spine hk hp
      · rw [hval_spine (p + 1) (by omega), hval_spine p (by omega)]
        exact (caseHQ_adj_spine hk hp).symm
      · rw [hval_spine (caseHJPos juncs r) (caseHJPos_le_coreLen hw.hjunc hr),
          hval_ray r hr 0 (by omega)]
        simp only [caseHRayImg_def]
        split_ifs with hlt
        · exact caseHQ_adj_junc_ray hw.hjunc (by omega) hr
        · exact caseHQ_adj_junc_mid hw.hjunc (by omega) hr
      · rw [hval_ray r hr 0 (by omega),
          hval_spine (caseHJPos juncs r) (caseHJPos_le_coreLen hw.hjunc hr)]
        simp only [caseHRayImg_def]
        split_ifs with hlt
        · exact (caseHQ_adj_junc_ray hw.hjunc (by omega) hr).symm
        · exact (caseHQ_adj_junc_mid hw.hjunc (by omega) hr).symm
      · rw [hval_ray r hr s (by omega), hval_ray r hr (s + 1) hs]
        simp only [caseHRayImg_def]
        simp only [hs, ↓reduceIte]
        split_ifs with hlt2
        · exact caseHQ_adj_ray_step (by omega) hr (by omega : 1 ≤ s + 1) hlt2
        · have hsd : s + 1 = d - 1 := by omega
          rw [hsd]; exact caseHQ_adj_ray_mid (by omega) hr
      · rw [hval_ray r hr (s + 1) hs, hval_ray r hr s (by omega)]
        simp only [caseHRayImg_def]
        simp only [hs, ↓reduceIte]
        split_ifs with hlt2
        · exact (caseHQ_adj_ray_step (by omega) hr (by omega : 1 ≤ s + 1) hlt2).symm
        · have hsd : s + 1 = d - 1 := by omega
          rw [hsd]; exact (caseHQ_adj_ray_mid (by omega) hr).symm
    · -- `edge_inj`
      -- Every core edge maps to a distinct undirected edge of `caseHQ`:
      -- spine edges `< L+1` × `< L+1`; junc-ray/junc-mid edges `< L+1` × `≥ L+1`;
      -- ray-ray edges inside `[L+1, B)` × `[L+1, B)`; ray-mid edges `[L+1, B)` × `≥ B`.
      intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hadj₁ hadj₂ hord
      have hclass : ∀ u v, u ∈ coreVerts (caseHCoreMap k d path juncs rays) →
          v ∈ coreVerts (caseHCoreMap k d path juncs rays) → T.toSimpleGraph.Adj u v →
          (∃ p < L, ordPair u v = ordPair (path.getD (i0 + p) 0) (path.getD (i0 + (p + 1)) 0) ∧
            ordPair (coreVal (caseHCoreMap k d path juncs rays) u)
              (coreVal (caseHCoreMap k d path juncs rays) v) = ordPair p (p + 1)) ∨
          (∃ r < N, ordPair u v = ordPair (path.getD (i0 + caseHJPos juncs r) 0)
              ((rays.getD r []).getD 1 0) ∧
            ordPair (coreVal (caseHCoreMap k d path juncs rays) u)
              (coreVal (caseHCoreMap k d path juncs rays) v) =
              ordPair (caseHJPos juncs r) (caseHRayImg k L d r 0)) ∨
          (∃ r < N, ∃ s, s + 1 < d ∧
            ordPair u v = ordPair ((rays.getD r []).getD (s + 1) 0)
              ((rays.getD r []).getD (s + 2) 0) ∧
            ordPair (coreVal (caseHCoreMap k d path juncs rays) u)
              (coreVal (caseHCoreMap k d path juncs rays) v) =
              ordPair (caseHRayImg k L d r s) (caseHRayImg k L d r (s + 1))) := by
        intro u v hu hv hadj
        rcases hadj_core u v hu hv hadj with
          ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨r, hr, s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · left; refine ⟨p, hp, rfl, ?_⟩
          rw [hval_spine p (by omega), hval_spine (p + 1) (by omega)]
        · left; refine ⟨p, hp, ordPair_comm _ _, ?_⟩
          rw [hval_spine (p + 1) (by omega), hval_spine p (by omega), ordPair_comm]
        · right; left; refine ⟨r, hr, rfl, ?_⟩
          rw [hval_spine (caseHJPos juncs r) (caseHJPos_le_coreLen hw.hjunc hr),
            hval_ray r hr 0 (by omega)]
        · right; left; refine ⟨r, hr, ordPair_comm _ _, ?_⟩
          rw [hval_ray r hr 0 (by omega),
            hval_spine (caseHJPos juncs r) (caseHJPos_le_coreLen hw.hjunc hr), ordPair_comm]
        · right; right; refine ⟨r, hr, s, hs, rfl, ?_⟩
          rw [hval_ray r hr s (by omega), hval_ray r hr (s + 1) hs]
        · right; right; refine ⟨r, hr, s, hs, ordPair_comm _ _, ?_⟩
          rw [hval_ray r hr (s + 1) hs, hval_ray r hr s (by omega), ordPair_comm]
      have hrayImg_ge : ∀ r < N, ∀ s < d, L + 1 ≤ caseHRayImg k L d r s := fun r hr s hs => by
        simp only [caseHRayImg_def]; split_ifs with hlt
        · exact (caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ s + 1) hlt).1
        · have := caseHMidVert_ge k L d r; omega
      have h1 := hclass u₁ v₁ hu₁ hv₁ hadj₁
      have h2 := hclass u₂ v₂ hu₂ hv₂ hadj₂
      rcases h1 with ⟨p₁, hp₁, hu1, hv1⟩ | ⟨r₁, hr₁, hu1, hv1⟩ | ⟨r₁, hr₁, s₁, hs₁, hu1, hv1⟩ <;>
        rcases h2 with ⟨p₂, hp₂, hu2, hv2⟩ | ⟨r₂, hr₂, hu2, hv2⟩ | ⟨r₂, hr₂, s₂, hs₂, hu2, hv2⟩
      · rw [hv1, hv2] at hord
        rcases ordPair_eq_iff.mp hord with ⟨h, _⟩ | ⟨h, h'⟩
        · subst h; exact hu1.trans hu2.symm
        · omega
      · rw [hv1, hv2] at hord
        have hge := hrayImg_ge r₂ hr₂ 0 (by omega)
        rcases ordPair_eq_iff.mp hord with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      · rw [hv1, hv2] at hord
        have hge := hrayImg_ge r₂ hr₂ s₂ (by omega)
        rcases ordPair_eq_iff.mp hord with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      · rw [hv1, hv2] at hord
        have hge := hrayImg_ge r₁ hr₁ 0 (by omega)
        rcases ordPair_eq_iff.mp hord with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · rw [hv1, hv2] at hord
        have hge1 := hrayImg_ge r₁ hr₁ 0 (by omega)
        have hge2 := hrayImg_ge r₂ hr₂ 0 (by omega)
        have hle1 := caseHJPos_le_coreLen hw.hjunc hr₁
        have hle2 := caseHJPos_le_coreLen hw.hjunc hr₂
        rcases ordPair_eq_iff.mp hord with ⟨ha, _⟩ | ⟨ha, _⟩
        · have hre : r₁ = r₂ := by
            have := congrArg (i0 + ·) ha
            rw [hj_eq_i0 r₁ hr₁, hj_eq_i0 r₂ hr₂] at this
            exact hj_inj r₁ r₂ hr₁ hr₂ this
          subst hre; exact hu1.trans hu2.symm
        · omega
      · rw [hv1, hv2] at hord
        have hle1 := caseHJPos_le_coreLen hw.hjunc hr₁
        have hge2a := hrayImg_ge r₂ hr₂ s₂ (by omega)
        have hge2b := hrayImg_ge r₂ hr₂ (s₂ + 1) hs₂
        rcases ordPair_eq_iff.mp hord with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
      · rw [hv1, hv2] at hord
        have hge := hrayImg_ge r₁ hr₁ s₁ (by omega)
        rcases ordPair_eq_iff.mp hord with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · rw [hv1, hv2] at hord
        have hle2 := caseHJPos_le_coreLen hw.hjunc hr₂
        have hge1a := hrayImg_ge r₁ hr₁ s₁ (by omega)
        have hge1b := hrayImg_ge r₁ hr₁ (s₁ + 1) hs₁
        rcases ordPair_eq_iff.mp hord with ⟨ha, _⟩ | ⟨_, hb⟩ <;> omega
      · rw [hv1, hv2] at hord
        -- Both are ray-ray or ray-mid edges; `caseHRayImg k L d r s` for `s + 1 < d` is ALWAYS a
        -- `caseHRayVert L d r (s + 1)` (`< B`), uniquely determining `(r, s)`!
        simp only [caseHRayImg_def] at hord
        simp only [hs₁, hs₂, ↓reduceIte] at hord
        have hbd1 := caseHRayVert_bounds (L := L) hr₁ (by omega : 1 ≤ s₁ + 1) hs₁
        have hbd2 := caseHRayVert_bounds (L := L) hr₂ (by omega : 1 ≤ s₂ + 1) hs₂
        split_ifs at hord with h1b h2b
        · rcases ordPair_eq_iff.mp hord with ⟨ha, _⟩ | ⟨ha, hb⟩
          · obtain ⟨rfl, hse⟩ := caseHRayVert_inj (by omega) hs₁ (by omega) hs₂ ha
            have hse' : s₁ = s₂ := by omega
            subst hse'; exact hu1.trans hu2.symm
          · obtain ⟨rfl, h1⟩ := caseHRayVert_inj (by omega) hs₁ (by omega) h2b ha
            obtain ⟨_, h2⟩ := caseHRayVert_inj (by omega) h1b (by omega) hs₂ hb
            omega
        · have hge2 := caseHMidVert_ge k L d r₂
          have hbd1b := caseHRayVert_bounds (L := L) hr₁ (by omega : 1 ≤ s₁ + 2) h1b
          have hbd1a := caseHRayVert_bounds (L := L) hr₁ (by omega : 1 ≤ s₁ + 1) hs₁
          rw [show s₁ + 1 + 1 = s₁ + 2 by omega] at hord
          rcases ordPair_eq_iff.mp hord with ⟨_, hb⟩ | ⟨ha, _⟩ <;> omega
        · have hge1 := caseHMidVert_ge k L d r₁
          have hbd2b := caseHRayVert_bounds (L := L) hr₂ (by omega : 1 ≤ s₂ + 2) (by omega)
          have hbd2a := caseHRayVert_bounds (L := L) hr₂ (by omega : 1 ≤ s₂ + 1) hs₂
          rw [show s₂ + 1 + 1 = s₂ + 2 by omega] at hord
          rcases ordPair_eq_iff.mp hord with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega
        · have hge1 := caseHMidVert_ge k L d r₁
          have hge2 := caseHMidVert_ge k L d r₂
          rcases ordPair_eq_iff.mp hord with ⟨ha, _⟩ | ⟨ha, _⟩
          · obtain ⟨rfl, hse⟩ := caseHRayVert_inj (by omega) hs₁ (by omega) hs₂ ha
            have hse' : s₁ = s₂ := by omega
            subst hse'; exact hu1.trans hu2.symm
          · omega
    · -- `edge_surj`
      intro q₁ q₂ _ _ hadj
      have hdir : ∀ a b, (a, b) ∈ (caseHQ k d juncs).edges →
          ∃ u v, u ∈ coreVerts (caseHCoreMap k d path juncs rays) ∧
            v ∈ coreVerts (caseHCoreMap k d path juncs rays) ∧
            T.toSimpleGraph.Adj u v ∧
            coreVal (caseHCoreMap k d path juncs rays) u = a ∧
            coreVal (caseHCoreMap k d path juncs rays) v = b := by
        intro a b hab
        rw [caseHQ_mem_edges_iff] at hab
        rcases hab with ⟨p, hp, ha, hb⟩ | ⟨r, hr, hre⟩
        · rw [ha, hb]
          refine ⟨path.getD (i0 + p) 0, path.getD (i0 + (p + 1)) 0,
            (hmem_coreVerts _).mpr (Or.inl ⟨p, by omega, rfl⟩),
            (hmem_coreVerts _).mpr (Or.inl ⟨p + 1, by omega, rfl⟩), ?_,
            hval_spine p (by omega), hval_spine (p + 1) (by omega)⟩
          have hg1 : path.getD (i0 + p) 0 = path[i0 + p]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          have hg2 : path.getD (i0 + (p + 1)) 0 = path[i0 + p + 1]'(by omega) := by
            rw [← Nat.add_assoc, List.getD_eq_getElem _ _ (by omega)]
          rw [hg1, hg2]; exact hw.hpath_adj (i0 + p) (by omega)
        · obtain ⟨hl, w, hwV, _, _, hrel⟩ := hray_props r hr
          have hrp := rayEndLen_eq_some_props hT (hw.hpath_mem _ (List.getElem_mem _)) hwV hrel
          set ray := rays.getD r []
          have hr0 : ray[0]'(by omega) =
              path[juncs.getD r 0]'(by have := hj_lt_path r hr; omega) := by
            rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hrp.2.2.2.2.1]
          rcases hre with ⟨hd1, rfl, rfl⟩ | ⟨hd2, rfl, rfl⟩ | ⟨hd2, t, ht1, ht2, rfl, rfl⟩ |
            ⟨hd2, rfl, rfl⟩
          · refine ⟨path.getD (i0 + caseHJPos juncs r) 0, ray.getD 1 0,
              (hmem_coreVerts _).mpr
                (Or.inl ⟨caseHJPos juncs r, caseHJPos_le_coreLen hw.hjunc hr, rfl⟩),
              (hmem_coreVerts _).mpr (Or.inr ⟨r, hr, 0, by omega, rfl⟩), ?_,
              hval_spine _ (caseHJPos_le_coreLen hw.hjunc hr), ?_⟩
            · have hg1 : path.getD (i0 + caseHJPos juncs r) 0 = ray[0]'(by omega) := by
                have hjlt := hj_lt_path r hr
                rw [hj_eq_i0 r hr, List.getD_eq_getElem _ _ (by omega), hr0]
              have hg2 : ray.getD 1 0 = ray[1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
              rw [hg1, hg2]; exact hrp.2.2.2.2.2.2.1 0 (by omega)
            · rw [hval_ray r hr 0 (by omega)]; simp only [caseHRayImg_def]
              simp only [show ¬ (0 + 1 < d) by omega, ↓reduceIte, ← hL]
          · refine ⟨path.getD (i0 + caseHJPos juncs r) 0, ray.getD 1 0,
              (hmem_coreVerts _).mpr
                (Or.inl ⟨caseHJPos juncs r, caseHJPos_le_coreLen hw.hjunc hr, rfl⟩),
              (hmem_coreVerts _).mpr (Or.inr ⟨r, hr, 0, by omega, rfl⟩), ?_,
              hval_spine _ (caseHJPos_le_coreLen hw.hjunc hr), ?_⟩
            · have hg1 : path.getD (i0 + caseHJPos juncs r) 0 = ray[0]'(by omega) := by
                have hjlt := hj_lt_path r hr
                rw [hj_eq_i0 r hr, List.getD_eq_getElem _ _ (by omega), hr0]
              have hg2 : ray.getD 1 0 = ray[1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
              rw [hg1, hg2]; exact hrp.2.2.2.2.2.2.1 0 (by omega)
            · rw [hval_ray r hr 0 (by omega)]; simp only [caseHRayImg_def]
              simp only [show 0 + 1 < d by omega, ↓reduceIte, ← hL]
          · refine ⟨ray.getD t 0, ray.getD (t + 1) 0,
              (hmem_coreVerts _).mpr (Or.inr ⟨r, hr, t - 1, by omega, by congr 1; omega⟩),
              (hmem_coreVerts _).mpr (Or.inr ⟨r, hr, t, by omega, rfl⟩), ?_, ?_, ?_⟩
            · have hg1 : ray.getD t 0 = ray[t]'(by omega) := List.getD_eq_getElem _ _ (by omega)
              have hg2 : ray.getD (t + 1) 0 = ray[t + 1]'(by omega) :=
                List.getD_eq_getElem _ _ (by omega)
              rw [hg1, hg2]; exact hrp.2.2.2.2.2.2.1 t (by omega)
            · have ht_eq : ray.getD t 0 = ray.getD (t - 1 + 1) 0 := by congr 1; omega
              rw [ht_eq, hval_ray r hr (t - 1) (by omega)]
              simp only [caseHRayImg_def]
              simp only [show t - 1 + 1 < d by omega, ↓reduceIte, ← hL]
              congr 1; omega
            · rw [hval_ray r hr t (by omega)]
              simp only [caseHRayImg_def]
              simp only [ht2, ↓reduceIte, ← hL]
          · refine ⟨ray.getD (d - 1) 0, ray.getD d 0,
              (hmem_coreVerts _).mpr (Or.inr ⟨r, hr, d - 2, by omega, by congr 1; omega⟩),
              (hmem_coreVerts _).mpr (Or.inr ⟨r, hr, d -
                1, by omega, by congr 1; omega⟩), ?_, ?_, ?_⟩
            · have hg1 : ray.getD (d - 1) 0 = ray[d - 1]'(by omega) :=
                List.getD_eq_getElem _ _ (by omega)
              have hg2 : ray.getD d 0 = ray[d]'(by omega) := List.getD_eq_getElem _ _ (by omega)
              have hadj' := hrp.2.2.2.2.2.2.1 (d - 1) (by omega)
              rw [hg1, hg2]; simpa [show d - 1 + 1 = d by omega] using hadj'
            · have ht_eq : ray.getD (d - 1) 0 = ray.getD (d - 2 + 1) 0 := by congr 1; omega
              rw [ht_eq, hval_ray r hr (d - 2) (by omega)]
              simp only [caseHRayImg_def]
              simp only [show d - 2 + 1 < d by omega, ↓reduceIte, ← hL]
              congr 1; omega
            · have ht_eq : ray.getD d 0 = ray.getD (d - 1 + 1) 0 := by congr 1; omega
              rw [ht_eq, hval_ray r hr (d - 1) (by omega)]
              simp only [caseHRayImg_def]
              simp only [show ¬ d - 1 + 1 < d by omega, ↓reduceIte, ← hL]
      rw [Graph.toSimpleGraph_adj] at hadj
      rcases hadj.2 with h | h
      · exact hdir q₁ q₂ h
      · obtain ⟨u, v, hu, hv, huv, hcu, hcv⟩ := hdir q₂ q₁ h
        exact ⟨v, u, hv, hu, huv.symm, hcv, hcu⟩
    · -- `cross_inj`: no non-core vertex is adjacent to any ray tail vertex `rays[r][s+1]`,
      -- and `coreVal` is injective on the spine!
      intro z y₁ y₂ hzV hzNC hy₁ hy₂ hzy₁ hzy₂ hval_eq
      have hnot_ray : ∀ r < N, ∀ s < d,
          ¬T.toSimpleGraph.Adj z ((rays.getD r []).getD (s + 1) 0) := by
        intro r hr s hs hadjz
        obtain ⟨hl, w, hwV, _, _, hrel⟩ := hray_props r hr
        have hrp := rayEndLen_eq_some_props hT (hw.hpath_mem _ (List.getElem_mem _)) hwV hrel
        set ray := rays.getD r []
        rw [List.getD_eq_getElem _ _ (by omega)] at hadjz
        have hjlt := hj_lt_path r hr
        have hr0 : ray[0]'(by omega) = path[juncs.getD r 0]'(by omega) := by
          rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hrp.2.2.2.2.1]
        have hprev_in : ray[s]'(by omega) ∈ coreVerts (caseHCoreMap k d path juncs rays) := by
          by_cases hs0 : s = 0
          · subst hs0
            refine (hmem_coreVerts _).mpr (Or.inl ⟨caseHJPos juncs r,
              caseHJPos_le_coreLen hw.hjunc hr, ?_⟩)
            rw [hj_eq_i0 r hr, List.getD_eq_getElem _ _ (by have := hj_lt_path r hr; omega), hr0]
          · refine (hmem_coreVerts _).mpr (Or.inr ⟨r, hr, s - 1, by omega, ?_⟩)
            have hs_eq : s - 1 + 1 = s := by omega
            change ray[s]'(by omega) = (rays.getD r []).getD (s - 1 + 1) 0
            rw [hs_eq]
            exact (List.getD_eq_getElem ray 0 (by omega)).symm
        by_cases hlast : s + 1 = d
        · have hdeg1 : (treeNbrs T (ray[s + 1]'(by omega))).length = 1 := by
            have hlrev : ray.reverse.headD w = ray[d]'(by omega) := by
              cases hlr : ray.reverse with
              | nil => exact absurd (List.reverse_eq_nil_iff.mp hlr) (by intro h; simp [h] at hl)
              | cons b bs =>
                have hrev : ray = bs.reverse ++ [b] := by simpa using congrArg List.reverse hlr
                have hlen_r : ray.length = bs.reverse.length + 1 := by simp [hrev]
                have hd_eq : d = bs.reverse.length := by omega
                simp [hrev, hd_eq]
            have h1 := hrp.2.2.2.2.2.2.2.2
            rw [hlrev] at h1; simpa [hlast] using h1
          have hm1 : ray[s]'(by omega) ∈ treeNbrs T (ray[s + 1]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hrp.2.2.2.1 _ (List.getElem_mem _),
              (hrp.2.2.2.2.2.2.1 s (by omega)).symm⟩
          have hmz : z ∈ treeNbrs T (ray[s + 1]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hzV, hadjz.symm⟩
          rcases List.length_eq_one_iff.mp hdeg1 with ⟨a, ha⟩
          rw [ha, List.mem_singleton] at hm1 hmz
          exact hzNC ((hmz.trans hm1.symm) ▸ hprev_in)
        · have hdeg2 := hrp.2.2.2.2.2.2.2.1 (s + 1) (by omega) (by omega)
          have hm_p : ray[s]'(by omega) ∈ treeNbrs T (ray[s + 1]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hrp.2.2.2.1 _ (List.getElem_mem _),
              (hrp.2.2.2.2.2.2.1 s (by omega)).symm⟩
          have hm_n : ray[s + 2]'(by omega) ∈ treeNbrs T (ray[s + 1]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hrp.2.2.2.1 _ (List.getElem_mem _),
              hrp.2.2.2.2.2.2.1 (s + 1) (by omega)⟩
          have hm_z : z ∈ treeNbrs T (ray[s + 1]'(by omega)) :=
            (mem_treeNbrs_iff T _ _).mpr ⟨hzV, hadjz.symm⟩
          have hne_pn : ray[s]'(by omega) ≠ ray[s + 2]'(by omega) := fun h => by
            have := hrp.2.2.1.getElem_inj_iff.mp h; omega
          rcases List.length_eq_two.mp hdeg2 with ⟨a1, a2, heql⟩
          rw [heql] at hm_p hm_n hm_z
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_p hm_n hm_z
          have hz_or : z = ray[s]'(by omega) ∨ z = ray[s + 2]'(by omega) := by
            rcases hm_p with rfl | rfl <;> rcases hm_n with h | h
            · exact absurd h.symm hne_pn
            · subst h; exact hm_z
            · subst h; exact hm_z.symm
            · exact absurd h.symm hne_pn
          rcases hz_or with hzeq | hzeq
          · exact hzNC (hzeq ▸ hprev_in)
          · exact hzNC ((hmem_coreVerts z).mpr (Or.inr ⟨r, hr, s + 1, by omega,
              (List.getD_eq_getElem _ _ (by omega)).trans hzeq.symm |>.symm⟩))
      rcases (hmem_coreVerts y₁).mp hy₁ with ⟨p₁, hp₁, rfl⟩ | ⟨r₁, hr₁, s₁, hs₁, rfl⟩
      · rcases (hmem_coreVerts y₂).mp hy₂ with ⟨p₂, hp₂, rfl⟩ | ⟨r₂, hr₂, s₂, hs₂, rfl⟩
        · rw [hval_spine p₁ hp₁, hval_spine p₂ hp₂] at hval_eq
          subst hval_eq; rfl
        · exact absurd hzy₂ (hnot_ray r₂ hr₂ s₂ hs₂)
      · exact absurd hzy₁ (hnot_ray r₁ hr₁ s₁ hs₁)
    · -- `core_noIso`
      intro t ht
      have hL_pos : 0 < L := by
        have := caseHJPos_strictMono hw.hjunc (by omega : 0 < N - 1) (by omega)
        simp only [caseHCoreLen_def, caseHJPos_def] at *; rw [← hN] at *; omega
      rcases (hmem_coreVerts t).mp ht with ⟨p, hp, rfl⟩ | ⟨r, hr, s, hs, rfl⟩
      · by_cases hlt : p < L
        · refine ⟨path.getD (i0 + (p + 1)) 0, (hmem_coreVerts _).mpr (Or.inl ⟨p +
          1, by omega, rfl⟩), ?_⟩
          have hg1 : path.getD (i0 + p) 0 = path[i0 + p]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          have hg2 : path.getD (i0 + (p + 1)) 0 = path[i0 + p + 1]'(by omega) := by
            rw [← Nat.add_assoc, List.getD_eq_getElem _ _ (by omega)]
          rw [hg1, hg2]; exact hw.hpath_adj (i0 + p) (by omega)
        · refine ⟨path.getD (i0 +
          (p - 1)) 0, (hmem_coreVerts _).mpr (Or.inl ⟨p - 1, by omega, rfl⟩), ?_⟩
          have hg1 : path.getD (i0 + p) 0 = path[i0 + (p - 1) + 1]'(by omega) := by
            rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
          have hg2 : path.getD (i0 + (p - 1)) 0 = path[i0 + (p - 1)]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          rw [hg1, hg2]; exact (hw.hpath_adj (i0 + (p - 1)) (by omega)).symm
      · obtain ⟨hl, w, hwV, _, _, hrel⟩ := hray_props r hr
        have hrp := rayEndLen_eq_some_props hT (hw.hpath_mem _ (List.getElem_mem _)) hwV hrel
        set ray := rays.getD r []
        have hjlt := hj_lt_path r hr
        have hr0 : ray[0]'(by omega) = path[juncs.getD r 0]'(by omega) := by
          rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hrp.2.2.2.2.1]
        by_cases hs0 : s = 0
        · subst hs0
          refine ⟨path.getD (i0 + caseHJPos juncs r) 0,
            (hmem_coreVerts _).mpr (Or.inl ⟨caseHJPos juncs r, caseHJPos_le_coreLen hw.hjunc hr,
              rfl⟩), ?_⟩
          have hg1 : ray.getD 1 0 = ray[1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
          have hg2 : path.getD (i0 + caseHJPos juncs r) 0 = ray[0]'(by omega) := by
            rw [hj_eq_i0 r hr, List.getD_eq_getElem _ _ (by have := hj_lt_path r hr; omega), hr0]
          rw [hg1, hg2]; exact (hrp.2.2.2.2.2.2.1 0 (by omega)).symm
        · refine ⟨ray.getD s 0, (hmem_coreVerts _).mpr (Or.inr ⟨r, hr, s -
          1, by omega, by congr 1; omega⟩), ?_⟩
          have hg1 : ray.getD (s + 1) 0 = ray[s + 1]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          have hg2 : ray.getD s 0 = ray[s]'(by omega) := List.getD_eq_getElem _ _ (by omega)
          rw [hg1, hg2]; exact (hrp.2.2.2.2.2.2.1 s (by omega)).symm
    · -- `T_noIso`
      intro x
      have hp_len : 2 ≤ path.length := by have := hw.hbounds.2; omega
      have hadj01 : T.induced.Adj ⟨path[0]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩
          ⟨path[1]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩ := hw.hpath_adj 0 (by omega)
      by_cases hx0 : x = ⟨path[0]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩
      · exact ⟨_, hx0 ▸ hadj01⟩
      · obtain ⟨wk⟩ := hT.1.preconnected x ⟨path[0]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩
        cases wk with
        | nil => exact absurd rfl hx0
        | cons hadj _ => exact ⟨_, hadj⟩
  -- Bound `numBlocks q ≤ 2`: every vertex of `caseHQ` has at most 2 preimages under `coreVal`!
  refine ⟨hspec, coreFracture_numBlocks_le hspec fun q hq => ?_⟩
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
  have hpre : ∀ x, x ∈ coreVerts (caseHCoreMap k d path juncs rays) →
      coreVal (caseHCoreMap k d path juncs rays) x = q →
      (q ≤ L → x = path.getD (i0 + q) 0) ∧
      (∀ r < N, ∀ t, 1 ≤ t → t < d → q = caseHRayVert L d r t → x = (rays.getD r []).getD t 0) ∧
      (∀ r < N, q = caseHMidVert k L d r →
        x = (rays.getD r []).getD d 0 ∨ x = (rays.getD (chordPartner k r) []).getD d 0) := by
    intro x hx hxq
    have hray_ge : ∀ r < N, ∀ s < d, L + 1 ≤ caseHRayImg k L d r s := fun r hr s hs => by
      simp only [caseHRayImg_def]; split_ifs with hlt
      · exact (caseHRayVert_bounds hr (by omega : 1 ≤ s + 1) hlt).1
      · have := caseHMidVert_ge k L d r; omega
    rcases (hmem_coreVerts x).mp hx with ⟨p, hp, rfl⟩ | ⟨r', hr', s', hs', rfl⟩
    · rw [hval_spine p hp] at hxq
      refine ⟨fun _ => by rw [hxq], fun r hr t ht1 ht2 hqt => ?_, fun r hr hqm => ?_⟩
      · have := (caseHRayVert_bounds (L := L) hr ht1 ht2).1; omega
      · have := caseHMidVert_ge k L d r; omega
    · rw [hval_ray r' hr' s' hs'] at hxq
      refine ⟨fun hqL => ?_, fun r hr t ht1 ht2 hqt => ?_, fun r hr hqm => ?_⟩
      · have := hray_ge r' hr' s' hs'; omega
      · rw [hqt] at hxq
        simp only [caseHRayImg_def] at hxq
        split_ifs at hxq with hlt
        · obtain ⟨rfl, ht_eq⟩ := caseHRayVert_inj (by omega) hlt ht1 ht2 hxq
          rw [ht_eq]
        · have h1 := (caseHRayVert_bounds (L := L) hr ht1 ht2).2
          have h2 := caseHMidVert_ge k L d r'; omega
      · rw [hqm] at hxq
        simp only [caseHRayImg_def] at hxq
        split_ifs at hxq with hlt
        · have h1 := (caseHRayVert_bounds (L := L) hr' (by omega : 1 ≤ s' + 1) hlt).2
          have h2 := caseHMidVert_ge k L d r; omega
        · have hsd : s' + 1 = d := by omega
          rw [hsd]
          rcases (caseHMidVert_eq_iff hk hr' hr).mp hxq with rfl | rfl
          · left; rfl
          · right; rfl
  rw [caseHQ_mem_vertices_iff hk] at hq
  rcases hq with hqL | ⟨r, hr, t, ht1, ht2, hqt⟩ | ⟨r, hr, hqm⟩
  · left; exact ((hpre a ha.1 ha.2).1 hqL).trans ((hpre b hb.1 hb.2).1 hqL).symm
  · left; exact ((hpre a ha.1 ha.2).2.1 r hr t ht1 ht2 hqt).trans
      ((hpre b hb.1 hb.2).2.1 r hr t ht1 ht2 hqt).symm
  · rcases (hpre a ha.1 ha.2).2.2 r hr hqm with ea | ea <;>
      rcases (hpre b hb.1 hb.2).2.2 r hr hqm with eb | eb <;>
      rcases (hpre c hc.1 hc.2).2.2 r hr hqm with ec | ec
    · left; exact ea.trans eb.symm
    · left; exact ea.trans eb.symm
    · right; left; exact ea.trans ec.symm
    · right; right; exact eb.trans ec.symm
    · right; right; exact eb.trans ec.symm
    · right; left; exact ea.trans ec.symm
    · left; exact ea.trans eb.symm
    · left; exact ea.trans eb.symm

/-! ### 2. Soundness and Completeness of `findCaseH` -/

private theorem greedyJuncsStep_sound {T : Graph} {d : ℕ} {path : List ℕ} {iEnd : ℕ} :
    ∀ n (init js : List ℕ),
      0 < init.length →
      (∀ r, r + 1 < init.length → init.getD r 0 + 2 * d < init.getD (r + 1) 0) →
      (∀ r, r < init.length → (offPathRayLen T d path (init.getD r 0)).isSome) →
      (∀ r, r < init.length → init.getD r 0 < iEnd) →
      (greedyJuncsStep T d path iEnd)^[n] (some init) = some js →
      js.length = init.length + n ∧
      js.getD 0 0 = init.getD 0 0 ∧
      (∀ r, r + 1 < js.length → js.getD r 0 + 2 * d < js.getD (r + 1) 0) ∧
      (∀ r, r < js.length → (offPathRayLen T d path (js.getD r 0)).isSome) ∧
      (∀ r, r < js.length → js.getD r 0 < iEnd) := by
  intro n
  induction n with
  | zero =>
    intro init js _ hstep hray hlt heq
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at heq
    subst heq
    exact ⟨rfl, rfl, hstep, hray, hlt⟩
  | succ n ih =>
    intro init js hpos hstep hray hlt heq
    rw [Function.iterate_succ_apply'] at heq
    cases hprev : (greedyJuncsStep T d path iEnd)^[n] (some init) with
    | none => rw [hprev] at heq; simp [greedyJuncsStep_def] at heq
    | some mid =>
      rw [hprev] at heq
      obtain ⟨hmlen, hm0, hmstep, hmray, hmlt⟩ := ih init mid hpos hstep hray hlt hprev
      simp only [greedyJuncsStep_def] at heq
      cases hfind : (List.range iEnd).find? (fun j =>
          decide (mid.getD (mid.length - 1) 0 + 2 * d < j) &&
            (offPathRayLen T d path j).isSome) with
      | none => rw [hfind] at heq; cases heq
      | some j =>
        rw [hfind] at heq
        simp only [Option.some.injEq] at heq
        subst heq
        have hj_mem : j ∈ List.range iEnd := List.mem_of_find?_eq_some hfind
        have hj_pred := List.find?_some hfind
        rw [List.mem_range] at hj_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj_pred
        have hget_append : ∀ r, r < mid.length + 1 →
            (mid ++ [j]).getD r 0 = if r < mid.length then mid.getD r 0 else j := by
          intro r hr
          by_cases hrm : r < mid.length
          · simp only [hrm, ↓reduceIte]
            rw [List.getD_eq_getElem _ _ (by simp; omega),
              List.getD_eq_getElem _ _ hrm, List.getElem_append_left hrm]
          · have hre : r = mid.length := by omega
            subst hre
            simp only [lt_irrefl, ↓reduceIte]
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
            simp
        refine ⟨by simp [hmlen]; omega, ?_, ?_, ?_, ?_⟩
        · rw [hget_append 0 (by omega)]; simp only [show 0 < mid.length by omega, ↓reduceIte, hm0]
        · intro r hr
          simp only [List.length_append, List.length_singleton] at hr
          rw [hget_append r (by omega), hget_append (r + 1) (by omega)]
          by_cases hr1 : r + 1 < mid.length
          · simp only [show r < mid.length by omega, hr1, ↓reduceIte]; exact hmstep r hr1
          · have hre : r = mid.length - 1 := by omega
            rw [hre]
            simp only [show mid.length - 1 < mid.length by omega,
              show ¬ (mid.length - 1 + 1 < mid.length) by omega, ↓reduceIte]
            exact hj_pred.1
        · intro r hr
          simp only [List.length_append, List.length_singleton] at hr
          rw [hget_append r hr]
          split_ifs with hrm
          · exact hmray r hrm
          · exact hj_pred.2
        · intro r hr
          simp only [List.length_append, List.length_singleton] at hr
          rw [hget_append r hr]
          split_ifs with hrm
          · exact hmlt r hrm
          · exact hj_mem

/-- Soundness of `findCaseH`: whenever `findCaseH (k, T) = some (c, coreMap)` on a tree `T`,
it comes from a valid `CaseHWitness T k d path juncs rays` with `c = caseHQCert k d juncs` and
`coreMap = caseHCoreMap k d path juncs rays`. -/
public theorem findCaseH_sound {T : Graph} (hT : T.induced.IsTree)
    {k : ℕ} {c : GridMinorCert} {coreMap : List (ℕ × ℕ)}
    (hfind : findCaseH (k, T) = some (c, coreMap)) :
    ∃ d path juncs rays, CaseHWitness T k d path juncs rays ∧
      c = caseHQCert k d juncs ∧ coreMap = caseHCoreMap k d path juncs rays := by
  simp only [findCaseH_def] at hfind
  split_ifs at hfind with hk
  simp only [decide_eq_true_eq] at hk
  rw [List.findSome?_eq_some_iff] at hfind
  rcases hfind with ⟨_, d, _, _, hd_some, _⟩
  split_ifs at hd_some with hd
  simp only [decide_eq_true_eq] at hd
  rw [List.findSome?_eq_some_iff] at hd_some
  rcases hd_some with ⟨_, u, _, hu_mem, hu_some, _⟩
  rw [List.findSome?_eq_some_iff] at hu_some
  rcases hu_some with ⟨_, v, _, hv_mem, hv_some, _⟩
  have huV : u ∈ T.vertices := (mem_graphVerts_iff T u).mp (by rw [hu_mem]; simp)
  have hvV : v ∈ T.vertices := (mem_graphVerts_iff T v).mp (by rw [hv_mem]; simp)
  cases htp : treePath T u v with
  | none => rw [htp] at hv_some; cases hv_some
  | some path =>
    rw [htp] at hv_some
    dsimp only at hv_some
    split_ifs at hv_some with hhal_b
    rw [List.findSome?_eq_some_iff] at hv_some
    rcases hv_some with ⟨_, iStart, _, _, hS_some, _⟩
    rw [List.findSome?_eq_some_iff] at hS_some
    rcases hS_some with ⟨_, iEnd, _, _, htry, _⟩
    simp only [tryJuncWindow_def] at htry
    split_ifs at htry with hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨h2dS, hSE, hE2d⟩, hnfS⟩, hnfE⟩, hrayS⟩, hrayE⟩
    cases hgr : (greedyJuncsStep T d path iEnd)^[2 * k * (2 * k) - 2] (some [iStart]) with
    | none => rw [hgr] at htry; cases htry
    | some js =>
      rw [hgr] at htry
      dsimp only at htry
      split_ifs at htry with hlast_lt
      simp only [decide_eq_true_eq] at hlast_lt
      simp only [Option.some.injEq, Prod.mk.injEq] at htry
      have hN4 : 4 ≤ 2 * k * (2 * k) := by nlinarith
      obtain ⟨hjs_len, hjs0, hjs_step, hjs_ray, hjs_lt⟩ :=
        greedyJuncsStep_sound (2 * k * (2 * k) - 2) [iStart] js (by simp)
          (fun r hr => by simp at hr)
          (fun r hr => by
            simp only [List.length_singleton, Nat.lt_one_iff] at hr; subst hr; exact hrayS)
          (fun r hr => by
            simp only [List.length_singleton, Nat.lt_one_iff] at hr; subst hr; exact hSE) hgr
      set juncs := js ++ [iEnd]
      set rays := juncs.map fun j => (offPathRayLen T d path j).getD []
      have hjuncs_len : juncs.length = 2 * k * (2 * k) := by simp [juncs, hjs_len]; omega
      have hget_j : ∀ r, r < 2 * k * (2 * k) →
          juncs.getD r 0 = if r < js.length then js.getD r 0 else iEnd := by
        intro r hr
        by_cases hrm : r < js.length
        · simp only [hrm, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by omega),
            List.getD_eq_getElem _ _ hrm, List.getElem_append_left hrm]
        · have hre : r = js.length := by simp at hjs_len; omega
          subst hre
          simp only [lt_irrefl, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right le_rfl]
          simp
      obtain ⟨path', htp', _, _, hpath_nd, hpath_mem, hpath_adj⟩ := treePath_spec hT huV hvV
      rw [htp, Option.some.injEq] at htp'
      subst htp'
      have hhal_prop : ∀ i, 0 < i → i + 1 < path.length →
          (treeNbrs T (path.getD i 0)).length = 2 ∨
            (3 ≤ (treeNbrs T (path.getD i 0)).length ∧
              ∀ w ∈ treeNbrs T (path.getD i 0),
                w ≠ path.getD (i - 1) 0 → w ≠ path.getD (i + 1) 0 →
                ∃ r, rayEndLen T (path.getD i 0) w = some r ∧ r.length ≤ d + 1) := by
        intro i hi0 hiL
        simp only [isHalPathBool_def] at hhal_b
        rw [List.all_eq_true] at hhal_b
        have hi := hhal_b i (List.mem_range.mpr (by omega))
        simp only [hi0, hiL, and_self, ↓reduceIte] at hi
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hi
        rcases hi with h2 | ⟨h3, hall⟩
        · exact Or.inl h2
        · refine Or.inr ⟨h3, fun w hwn hwp hwn' => ?_⟩
          have hw := hall w hwn
          rcases hw with hpn | hrm
          · rcases hpn with rfl | rfl
            · exact absurd rfl hwp
            · exact absurd rfl hwn'
          · cases hrel : rayEndLen T (path.getD i 0) w with
            | none => rw [hrel] at hrm; simp at hrm
            | some r =>
              rw [hrel] at hrm
              exact ⟨r, rfl, by simpa [decide_eq_true_eq] using hrm⟩
      refine ⟨d, path, juncs, rays, ⟨hk, hd, hpath_nd, hpath_mem, hpath_adj, hhal_prop,
        ⟨hk, hd, hjuncs_len, ?_⟩, ?_, ?_, by simp [rays, hjuncs_len], ?_⟩,
        htry.1.symm, htry.2.symm⟩
      · -- `hstep`
        intro r hr
        rw [hget_j r (by omega), hget_j (r + 1) hr]
        by_cases hr1 : r + 1 < js.length
        · simp only [show r < js.length by omega, hr1, ↓reduceIte]; exact hjs_step r hr1
        · have hre : r = js.length - 1 := by simp at hjs_len; omega
          rw [hre]
          simp only [show js.length - 1 < js.length by simp at hjs_len; omega,
            show ¬ (js.length - 1 + 1 < js.length) by simp at hjs_len; omega, ↓reduceIte]
          exact hlast_lt
      · -- `hbounds`
        rw [hget_j 0 (by omega), hget_j (2 * k * (2 * k) - 1) (by omega)]
        simp only [show 0 < js.length by simp at hjs_len; omega,
          show ¬ (2 * k * (2 * k) - 1 < js.length) by simp at hjs_len; omega, ↓reduceIte, hjs0]
        exact ⟨h2dS, hE2d⟩
      · -- `hclosed`
        rw [hget_j 0 (by omega), hget_j (2 * k * (2 * k) - 1) (by omega)]
        simp only [show 0 < js.length by simp at hjs_len; omega,
          show ¬ (2 * k * (2 * k) - 1 < js.length) by simp at hjs_len; omega, ↓reduceIte, hjs0]
        exact ⟨by change ¬isForkBool T (path.getD iStart 0) = true; rw [hnfS]; decide,
          by rw [hnfE]; decide⟩
      · -- `hray_at`
        intro r hr
        have hray_isSome : (offPathRayLen T d path (juncs.getD r 0)).isSome := by
          rw [hget_j r hr]
          split_ifs with hrm
          · exact hjs_ray r hrm
          · exact hrayE
        obtain ⟨ray, hray_eq⟩ := Option.isSome_iff_exists.mp hray_isSome
        have hget_ray : rays.getD r [] = ray := by
          rw [List.getD_eq_getElem _ _ (by simp only [rays, List.length_map, hjuncs_len]; exact hr)]
          simp only [rays, List.getElem_map]
          have hgj : juncs[r]'(by omega) = juncs.getD r 0 :=
            (List.getD_eq_getElem juncs 0 (by omega)).symm
          rw [hgj, hray_eq]; rfl
        dsimp only
        rw [hget_ray]
        simp only [offPathRayLen_def] at hray_eq
        rw [List.findSome?_eq_some_iff] at hray_eq
        rcases hray_eq with ⟨_, w, _, hw_split, hw_some, _⟩
        have hw_mem : w ∈ treeNbrs T (path.getD (juncs.getD r 0) 0) := by rw [hw_split]; simp
        split_ifs at hw_some with hwpn
        cases hrel : rayEndLen T (path.getD (juncs.getD r 0) 0) w with
        | none => rw [hrel] at hw_some; cases hw_some
        | some r' =>
          rw [hrel] at hw_some
          dsimp only at hw_some
          split_ifs at hw_some with hrlen
          simp only [Option.some.injEq] at hw_some
          subst hw_some
          exact ⟨hrlen, w, hw_mem, hwpn.1, hwpn.2, hrel⟩

private theorem greedyJuncsStep_complete {T : Graph} {d : ℕ} {path : List ℕ} {N : ℕ}
    {idx : Fin (N + 2) → ℕ}
    (hstep : ∀ j : Fin (N + 1), idx j.castSucc + 2 * d < idx j.succ)
    (hray : ∀ j : Fin N, (offPathRayLen T d path (idx ⟨j.1 + 1, by omega⟩)).isSome) :
    ∀ t (ht : t + 1 < N),
      ∃ js, (greedyJuncsStep T d path (idx ⟨N, by omega⟩))^[t]
          (some [idx ⟨1, by omega⟩]) = some js ∧
        js.length = t + 1 ∧
        js.getD (js.length - 1) 0 ≤ idx ⟨t + 1, by omega⟩ := by
  intro t
  induction t with
  | zero =>
    intro ht
    exact ⟨[idx ⟨1, by omega⟩], rfl, rfl, le_rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨js, hjs_eq, hjs_len, hjs_le⟩ := ih (by omega)
    have hlt_next : js.getD (js.length - 1) 0 + 2 * d < idx ⟨t + 2, by omega⟩ := by
      have hs := hstep ⟨t + 1, by omega⟩
      dsimp only [Fin.castSucc_mk, Fin.succ_mk] at hs
      have hf : (⟨t + 1 + 1, by omega⟩ : Fin (N + 2)) = ⟨t + 2, by omega⟩ := Fin.ext rfl
      rw [hf] at hs; omega
    have hnext_lt_end : idx ⟨t + 2, by omega⟩ < idx ⟨N, by omega⟩ := by
      have hmono : ∀ m a (ha : a + m + 1 < N + 2), idx ⟨a, by omega⟩ < idx ⟨a + m + 1, ha⟩ := by
        intro m
        induction m with
        | zero =>
          intro a ha
          have h1 := hstep ⟨a, by omega⟩
          dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h1
          have hf : (⟨a + 0 + 1, ha⟩ : Fin (N + 2)) = ⟨a + 1, by omega⟩ := Fin.ext rfl
          rw [hf]; omega
        | succ m ihm =>
          intro a ha
          have h1 := ihm a (by omega)
          have h2 := hstep ⟨a + m + 1, by omega⟩
          dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h2
          have hfin : (⟨a + (m + 1) + 1, ha⟩ : Fin (N + 2)) = ⟨a + m + 1 + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]; omega
      have hsub := hmono (N - (t + 2) - 1) (t + 2) (by omega)
      have hfin : (⟨t + 2 + (N - (t + 2) - 1) + 1, by omega⟩ : Fin (N + 2)) =
          ⟨N, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin] at hsub; exact hsub
    -- Since `idx (t + 2)` satisfies the `find?` predicate and lies in `List.range (idx N)`,
    -- `find?` returns the MINIMUM such `j`, hence `j ≤ idx (t + 2)`!
    have hpred_ok : (decide (js.getD (js.length - 1) 0 + 2 * d < idx ⟨t + 2, by omega⟩) &&
        (offPathRayLen T d path (idx ⟨t + 2, by omega⟩)).isSome) = true := by
      have hr := hray ⟨t + 1, by omega⟩
      have hf : (⟨t + 1 + 1, by omega⟩ : Fin (N + 2)) = ⟨t + 2, by omega⟩ := Fin.ext rfl
      rw [hf] at hr
      simp only [hlt_next, decide_true, Bool.true_and, hr]
    have hfind_ex : ∃ j, (List.range (idx ⟨N, by omega⟩)).find? (fun j =>
        decide (js.getD (js.length - 1) 0 + 2 * d < j) &&
          (offPathRayLen T d path j).isSome) = some j ∧ j ≤ idx ⟨t + 2, by omega⟩ := by
      have hgen : ∀ n (p : ℕ → Bool) (a : ℕ), a < n → p a = true →
          ∃ j, (List.range n).find? p = some j ∧ j ≤ a := by
        intro n p a ha hpa
        cases hf : (List.range n).find? p with
        | none =>
          have := List.find?_eq_none.mp hf a (List.mem_range.mpr ha)
          simp [hpa] at this
        | some j =>
          refine ⟨j, rfl, ?_⟩
          rw [List.find?_eq_some_iff_append] at hf
          rcases hf with ⟨_, l₁, l₂, hsplit, hnone⟩
          by_contra hgt
          have hal : a < j := by omega
          -- Since `List.range n` is strictly sorted, `a < j` implies `a ∈ l₁`!
          have ha_in : a ∈ l₁ := by
            have hmem := List.mem_range.mpr ha
            rw [hsplit, List.mem_append, List.mem_cons] at hmem
            rcases hmem with h1 | rfl | h2
            · exact h1
            · omega
            · exfalso
              have hpw : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
              rw [hsplit, List.pairwise_append] at hpw
              have := (List.pairwise_cons.mp hpw.2.1).1 a h2
              omega
          have := hnone a ha_in
          simp [hpa] at this
      exact hgen _ _ _ hnext_lt_end hpred_ok
    obtain ⟨j, hfind, hj_le⟩ := hfind_ex
    refine ⟨js ++ [j], ?_, by simp [hjs_len], ?_⟩
    · rw [Function.iterate_succ_apply', hjs_eq]
      simp only [greedyJuncsStep_def]; rw [hfind]
    · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
      simpa using hj_le

/-- Completeness of `findCaseH`: if a tree `T` contains a closed strong `hal`-gadget of order
`d ≥ 1` with `N = (2k)^2` junctions (`k ≥ 2`), then `findCaseH (k, T)` succeeds. -/
public theorem findCaseH_complete {T : Graph} (hT : T.induced.IsTree) {k d L : ℕ}
    (hk : 2 ≤ k) (x : Fin (L + 1) → {v // v ∈ T.vertices})
    (idx : Fin (2 * k * (2 * k) + 2) → ℕ)
    (hclosed : have : T.induced.LocallyFinite := by classical infer_instance
      IsClosedStrongHalGadget T.induced d L (2 * k * (2 * k)) x idx) :
    ∃ out, findCaseH (k, T) = some out := by
  have hfindSome_exists : ∀ {α β : Type} (l : List α) (f : α → Option β) (a : α) (b : β),
      a ∈ l → f a = some b → ∃ y, l.findSome? f = some y := by
    intro α β l f a b ha hfa
    induction l with
    | nil => cases ha
    | cons y ys ih =>
      simp only [List.findSome?_cons]
      cases hfy : f y with
      | some z => exact ⟨z, rfl⟩
      | none =>
        rcases List.mem_cons.mp ha with rfl | hmem
        · rw [hfy] at hfa; cases hfa
        · exact ih hmem
  have hwit : 1 ≤ d ∧ d ≤ (graphVerts T).length ∧
      ∃ u ∈ T.vertices, ∃ v ∈ T.vertices, ∃ path,
        treePath T u v = some path ∧
        isHalPathBool T d path = true ∧
        ∃ iStart < path.length, ∃ iEnd < path.length, ∃ out0,
          tryJuncWindow k d T path iStart iEnd = some out0 := by
    classical
    let N := 2 * k * (2 * k)
    have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
    rcases hclosed with ⟨⟨hd1, ⟨hx_inj, hx_adj, hx_hal⟩, hidx0, hidxL, hstep, hjunc⟩, _, hnotfork⟩
    set path := List.ofFn fun i : Fin (L + 1) => (x i).1
    have htp : treePath T (x 0).1 (x ⟨L, by omega⟩).1 = some path :=
      treePath_eq_of_path hT x hx_inj hx_adj
    have hpath_len : path.length = L + 1 := by simp [path]
    have hpath_get : ∀ i (hi : i < L + 1), path.getD i 0 = (x ⟨i, hi⟩).1 := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [path, List.getElem_ofFn]
    have hd_le_V : d ≤ (graphVerts T).length := by
      have hL_ge : d ≤ L := by
        have h1 := hstep ⟨0, by omega⟩
        dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h1
        have hf0 : (⟨0, by omega⟩ : Fin (N + 2)) = 0 := rfl
        have hf1 : (⟨0 + 1, by omega⟩ : Fin (N + 2)) = ⟨1, by omega⟩ := Fin.ext rfl
        rw [hf0, hf1, hidx0] at h1
        have hle : idx ⟨1, by omega⟩ ≤ L := by
          have hmono : ∀ m a (ha : a + m < N + 2), idx ⟨a, by omega⟩ ≤ idx ⟨a + m, ha⟩ := by
            intro m
            induction m with
            | zero => intro a _; exact le_rfl
            | succ m ihm =>
              intro a ha
              have h1' := ihm a (by omega)
              have h2' := hstep ⟨a + m, by omega⟩
              dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h2'
              have hfin : (⟨a + (m + 1), ha⟩ : Fin (N + 2)) = ⟨a + m + 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hfin]; omega
          have := hmono N 1 (by omega)
          have hfin : (⟨1 + N, by omega⟩ : Fin (N + 2)) = ⟨N + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin, hidxL] at this; exact this
        omega
      have hsub : path.toFinset.card ≤ (graphVerts T).toFinset.card := by
        refine Finset.card_le_card fun v hv => List.mem_toFinset.mpr ?_
        rw [mem_graphVerts_iff]
        have hmv := List.mem_toFinset.mp hv
        rw [List.mem_ofFn] at hmv
        rcases hmv with ⟨u, rfl⟩; exact (x u).2
      have hnd_p : path.Nodup := List.nodup_ofFn.mpr (Subtype.val_injective.comp hx_inj)
      rw [List.toFinset_card_of_nodup hnd_p, List.toFinset_card_of_nodup (graphVerts_nodup T),
        hpath_len] at hsub
      omega
    have hhal_b : isHalPathBool T d path = true := by
      simp only [isHalPathBool_def]
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      split_ifs with hmid
      · rcases hmid with ⟨hi0, hiL⟩
        have hiL' : i < L := by omega
        have hg0 := hpath_get i (by omega)
        have hgm := hpath_get (i - 1) (by omega)
        have hgp := hpath_get (i + 1) (by omega)
        rw [hg0, hgm, hgp]
        have hdeg_eq := treeNbrs_length_eq_degree T (x ⟨i, by omega⟩)
        rcases hx_hal ⟨i, by omega⟩ hi0 hiL' with hdeg2 | ⟨hsrc, hoff⟩
        · simp [hdeg_eq, hdeg2]
        · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          right
          refine ⟨by rw [hdeg_eq]; exact hsrc, fun w hwn => ?_⟩
          by_cases hpn : w = (x ⟨i - 1, by omega⟩).1 ∨ w = (x ⟨i + 1, by omega⟩).1
          · exact Or.inl hpn
          · right
            push Not at hpn
            have hwsp := (mem_treeNbrs_iff T _ w).mp hwn
            obtain ⟨a, ha_le, hray_a⟩ := hoff ⟨w, hwsp.1⟩ hwsp.2
              (fun h => hpn.1 (congrArg Subtype.val h))
              (fun h => hpn.2 (congrArg Subtype.val h))
            obtain ⟨r, hr_eq, hr_len⟩ :=
              rayEndLen_of_isRayNbrLen hT (x ⟨i, by omega⟩).2 hwsp.1 hray_a
            rw [hr_eq]; simp only [decide_eq_true_eq]; omega
      · rfl
    have hray_ok : ∀ j : Fin N,
        (offPathRayLen T d path (idx ⟨j.1 + 1, by omega⟩)).isSome := by
      intro j
      obtain ⟨hbd, hpos, w, hadjw, hwp, hwn, hray_d⟩ := hjunc j
      obtain ⟨r, hr_eq, hr_len⟩ := rayEndLen_of_isRayNbrLen hT
        (x ⟨idx ⟨j.1 + 1, by omega⟩, by omega⟩).2 w.2 hray_d
      have hg0 := hpath_get (idx ⟨j.1 + 1, by omega⟩) (by omega)
      have hgm := hpath_get (idx ⟨j.1 + 1, by omega⟩ - 1) (by omega)
      have hgp := hpath_get (idx ⟨j.1 + 1, by omega⟩ + 1) (by omega)
      simp only [offPathRayLen_def]
      rw [hg0, hgm, hgp]
      let f : ℕ → Option (List ℕ) := fun w' =>
        if w' ≠ (x ⟨idx ⟨j.1 + 1, by omega⟩ - 1, by omega⟩).1 ∧
            w' ≠ (x ⟨idx ⟨j.1 + 1, by omega⟩ + 1, by omega⟩).1 then
          match rayEndLen T (x ⟨idx ⟨j.1 + 1, by omega⟩, by omega⟩).1 w' with
          | some r' => if r'.length = d + 1 then some r' else none
          | none => none
        else none
      obtain ⟨y, hy⟩ := hfindSome_exists (treeNbrs T (x ⟨idx ⟨j.1 + 1, by omega⟩, by omega⟩).1)
        f w.1 r ((mem_treeNbrs_iff T _ w.1).mpr ⟨w.2, hadjw⟩)
        (by
          dsimp only [f]
          have hne_pn : w.1 ≠ (x ⟨idx ⟨j.1 + 1, by omega⟩ - 1, by omega⟩).1 ∧
              w.1 ≠ (x ⟨idx ⟨j.1 + 1, by omega⟩ + 1, by omega⟩).1 :=
            ⟨fun h => hwp (Subtype.ext h), fun h => hwn (Subtype.ext h)⟩
          split_ifs
          simp only [hr_eq, hr_len, ↓reduceIte])
      change ((treeNbrs T (x ⟨idx ⟨j.1 + 1, by omega⟩, by omega⟩).1).findSome? f).isSome = true
      rw [hy]; rfl
    obtain ⟨js, hjs_eq, hjs_len, hjs_le⟩ :=
      greedyJuncsStep_complete hstep hray_ok (N - 2) (by omega)
    have hidx1_gt : 2 * d < idx ⟨1, by omega⟩ := by
      have h1 := hstep ⟨0, by omega⟩; dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h1
      have hf0 : (⟨0, by omega⟩ : Fin (N + 2)) = 0 := rfl
      have hf1 : (⟨0 + 1, by omega⟩ : Fin (N + 2)) = ⟨1, by omega⟩ := Fin.ext rfl
      rw [hf0, hf1, hidx0] at h1; omega
    have hidxN_lt : idx ⟨N, by omega⟩ + 2 * d + 1 < path.length := by
      have h1 := hstep ⟨N, by omega⟩; dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h1
      rw [hidxL] at h1; omega
    have hidx1_lt_N : idx ⟨1, by omega⟩ < idx ⟨N, by omega⟩ := by
      have hmono : ∀ m a (ha : a + m + 1 < N + 2), idx ⟨a, by omega⟩ < idx ⟨a + m + 1, ha⟩ := by
        intro m
        induction m with
        | zero =>
          intro a ha
          have h1 := hstep ⟨a, by omega⟩; dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h1
          have hf : (⟨a + 0 + 1, ha⟩ : Fin (N + 2)) = ⟨a + 1, by omega⟩ := Fin.ext rfl
          rw [hf]; omega
        | succ m ihm =>
          intro a ha
          have h1 := ihm a (by omega)
          have h2 := hstep ⟨a + m + 1, by omega⟩
          dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h2
          have hfin : (⟨a + (m + 1) + 1, ha⟩ : Fin (N + 2)) = ⟨a + m + 1 + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]; omega
      have hsub := hmono (N - 2) 1 (by omega)
      have hfin : (⟨1 + (N - 2) + 1, by omega⟩ : Fin (N + 2)) = ⟨N, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin] at hsub; exact hsub
    have hlast_lt : js.getD (js.length - 1) 0 + 2 * d < idx ⟨N, by omega⟩ := by
      have hs := hstep ⟨N - 1, by omega⟩
      dsimp only [Fin.castSucc_mk, Fin.succ_mk] at hs
      have hf1 : (⟨N - 2 + 1, by omega⟩ : Fin (N + 2)) = ⟨N - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hf2 : (⟨N - 1 + 1, by omega⟩ : Fin (N + 2)) = ⟨N, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hf1] at hjs_le; rw [hf2] at hs; omega
    have hnf := hnotfork (by omega) (show idx ⟨N, by omega⟩ ≤ L by omega)
    have hnf1 : isForkBool T (path.getD (idx ⟨1, by omega⟩) 0) = false := by
      rw [hpath_get _ (by omega)]
      by_contra h
      have ht : isForkBool T (x ⟨idx ⟨1, by omega⟩, by omega⟩).1 = true := by
        cases hb : isForkBool T (x ⟨idx ⟨1, by omega⟩, by omega⟩).1 <;> simp_all
      exact hnf.1 ((isForkBool_eq_true_iff hT _).mp ht)
    have hnfN : isForkBool T (path.getD (idx ⟨N, by omega⟩) 0) = false := by
      rw [hpath_get _ (by omega)]
      by_contra h
      have ht : isForkBool T (x ⟨idx ⟨N, by omega⟩, by omega⟩).1 = true := by
        cases hb : isForkBool T (x ⟨idx ⟨N, by omega⟩, by omega⟩).1 <;> simp_all
      exact hnf.2 ((isForkBool_eq_true_iff hT _).mp ht)
    have htry_ok : ∃ out0, tryJuncWindow k d T path (idx ⟨1, by omega⟩) (idx ⟨N, by omega⟩) =
        some out0 := by
      simp only [tryJuncWindow_def]
      have hr0 : (offPathRayLen T d path (idx ⟨1, by omega⟩)).isSome = true := hray_ok ⟨0, by omega⟩
      have hrN : (offPathRayLen T d path (idx ⟨N, by omega⟩)).isSome = true := by
        have h := hray_ok ⟨N - 1, by omega⟩
        have hfN : (⟨N - 1 + 1, by omega⟩ : Fin (N + 2)) = ⟨N, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [hfN] at h
      have hcond_t :
          (decide (2 * d < idx ⟨1, by omega⟩ ∧ idx ⟨1, by omega⟩ < idx ⟨N, by omega⟩ ∧
            idx ⟨N, by omega⟩ + 2 * d + 1 < path.length) &&
            !isForkBool T (path.getD (idx ⟨1, by omega⟩) 0) &&
            !isForkBool T (path.getD (idx ⟨N, by omega⟩) 0) &&
            (offPathRayLen T d path (idx ⟨1, by omega⟩)).isSome &&
            (offPathRayLen T d path (idx ⟨N, by omega⟩)).isSome) = true := by
        rw [decide_eq_true ⟨hidx1_gt, hidx1_lt_N, hidxN_lt⟩, hnf1, hnfN, hr0, hrN]; rfl
      simp only [hcond_t, ↓reduceIte]
      rw [hjs_eq]
      simp only [decide_eq_true hlast_lt, ↓reduceIte]
      exact ⟨_, rfl⟩
    obtain ⟨out0, hout0⟩ := htry_ok
    exact ⟨hd1, hd_le_V, (x 0).1, (x 0).2, (x ⟨L, by omega⟩).1, (x ⟨L, by omega⟩).2,
      path, htp, hhal_b, idx ⟨1, by omega⟩, by omega, idx ⟨N, by omega⟩, by omega, out0, hout0⟩
  rcases hwit with ⟨hd1, hd_le_V, u, huV, v, hvV, path, htp, hhal_b,
    iStart, hiS, iEnd, hiE, out0, hout0⟩
  have h1 : ∃ out1, ((List.range path.length).findSome? fun iE =>
      tryJuncWindow k d T path iStart iE) = some out1 :=
    hfindSome_exists (List.range path.length) _ iEnd out0 (List.mem_range.mpr hiE) hout0
  obtain ⟨out1, hout1⟩ := h1
  have h2 : ∃ out2, ((List.range path.length).findSome? fun iS =>
      (List.range path.length).findSome? fun iE =>
        tryJuncWindow k d T path iS iE) = some out2 :=
    hfindSome_exists (List.range path.length) _ iStart out1 (List.mem_range.mpr hiS) hout1
  obtain ⟨out2, hout2⟩ := h2
  have h3 : ∃ out3, ((graphVerts T).findSome? fun v' =>
      match treePath T u v' with
      | some p =>
        if isHalPathBool T d p then
          (List.range p.length).findSome? fun iS =>
            (List.range p.length).findSome? fun iE =>
              tryJuncWindow k d T p iS iE
        else none
      | none => none) = some out3 := by
    refine hfindSome_exists (graphVerts T) _ v out2 ((mem_graphVerts_iff T v).mpr hvV) ?_
    rw [htp]; simp only [hhal_b, ↓reduceIte]; exact hout2
  obtain ⟨out3, hout3⟩ := h3
  have h4 : ∃ out4, ((graphVerts T).findSome? fun u' =>
      (graphVerts T).findSome? fun v' =>
        match treePath T u' v' with
        | some p =>
          if isHalPathBool T d p then
            (List.range p.length).findSome? fun iS =>
              (List.range p.length).findSome? fun iE =>
                tryJuncWindow k d T p iS iE
          else none
        | none => none) = some out4 :=
    hfindSome_exists (graphVerts T) _ u out3 ((mem_graphVerts_iff T u).mpr huV) hout3
  obtain ⟨out4, hout4⟩ := h4
  simp only [findCaseH_def]
  simp only [decide_eq_true hk, ↓reduceIte]
  refine hfindSome_exists (List.range ((graphVerts T).length + 1)) _ d out4
    (List.mem_range.mpr (by omega)) ?_
  simp only [decide_eq_true hd1, ↓reduceIte]
  exact hout4

end CaseHCore

end Papers.arxiv_2301_01696
