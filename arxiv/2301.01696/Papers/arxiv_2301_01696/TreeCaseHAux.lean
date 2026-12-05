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

public import Papers.arxiv_2301_01696.TreeCaseHDef

/-!
# Section 4.1 Part 2 (`TreeCaseH`): Tree Path and Off-Path Ray Disjointness Helpers

Auxiliary tree-geometry lemmas (`tree_path_no_chord`, `offPath_ray_disjoint_path`,
`two_offPath_rays_disjoint`) used by `TreeCaseHCore` and `TreeCaseH`.
-/

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

private theorem hpath_copy {T : Graph} {u v₁ v₂ : {x // x ∈ T.vertices}} (h : v₁ = v₂)
    (q : T.induced.Walk u v₁) (hq : q.IsPath) : (q.copy rfl h).IsPath := by
  subst h; exact hq

private theorem hpath_copy_both {V : Type} {G : SimpleGraph V} {u u' v v' : V}
    (hu : u = u') (hv : v = v') (q : G.Walk u v) (hq : q.IsPath) :
    (q.copy hu hv).IsPath := by
  subst hu; subst hv; exact hq

private theorem walk_getVert_one_val_eq_getD {T : Graph}
    {u v : {x // x ∈ T.vertices}} (w : T.induced.Walk u v) (h1 : 1 ≤ w.length)
    {l : List ℕ} (hsupp : w.support.map Subtype.val = l) :
    (w.getVert 1).1 = l.getD 1 0 := by
  have hlen_m : 1 < (w.support.map Subtype.val).length := by
    rw [List.length_map, SimpleGraph.Walk.length_support]; omega
  have hgv : (w.getVert 1).1 = (w.support.map Subtype.val).getD 1 0 := by
    rw [List.getD_eq_getElem _ _ hlen_m, List.getElem_map,
      ← SimpleGraph.Walk.getVert_eq_support_getElem w h1]
  rw [hgv, hsupp]

/-- Construct a `T.induced.Path` along any slice `a ≤ b` of a nodup adjacent list `p`. -/
public theorem list_slice_path {T : Graph} {p : List ℕ} (hnd : p.Nodup)
    (hmem : ∀ x ∈ p, x ∈ T.vertices)
    (hadj : ∀ i (hi : i + 1 < p.length), T.toSimpleGraph.Adj p[i] p[i + 1])
    {a b : ℕ} (hab : a ≤ b) (hb : b < p.length) :
    ∃ wk : T.induced.Path ⟨p[a]'(by omega), hmem _ (List.getElem_mem _)⟩
        ⟨p[b]'hb, hmem _ (List.getElem_mem _)⟩,
      wk.1.length = b - a ∧
      wk.1.support.map Subtype.val =
        (List.range (b - a + 1)).map fun t => p.getD (a + t) 0 := by
  let x : Fin (b - a + 1) → {v // v ∈ T.vertices} := fun t =>
    ⟨p[a + t.1]'(by omega), hmem _ (List.getElem_mem _)⟩
  have hx_inj : Function.Injective x := fun t₁ t₂ ht => by
    have h1 := hnd.getElem_inj_iff.mp (congrArg Subtype.val ht)
    exact Fin.ext (by omega)
  have hx_adj : ∀ t : Fin (b - a), T.induced.Adj (x t.castSucc) (x t.succ) := fun t => by
    change T.toSimpleGraph.Adj (p[a + t.1]'(by omega)) (p[a + (t.1 + 1)]'(by omega))
    simpa [Nat.add_assoc] using hadj (a + t.1) (by omega)
  have hx0 : x 0 = ⟨p[a]'(by omega), hmem _ (List.getElem_mem _)⟩ :=
    Subtype.ext (by simp [x])
  have hxL : x ⟨b - a, by omega⟩ = ⟨p[b]'hb, hmem _ (List.getElem_mem _)⟩ :=
    Subtype.ext (by dsimp only [x]; congr 1; omega)
  have hp_path : (walkOfPath x hx_adj).IsPath := walkOfPath_isPath x hx_inj hx_adj
  have hcopy_path : ((walkOfPath x hx_adj).copy hx0 hxL).IsPath :=
    hpath_copy_both hx0 hxL (walkOfPath x hx_adj) hp_path
  refine ⟨⟨(walkOfPath x hx_adj).copy hx0 hxL, hcopy_path⟩,
    by rw [SimpleGraph.Walk.length_copy, walkOfPath_length], ?_⟩
  rw [SimpleGraph.Walk.support_copy, walkOfPath_support, List.map_map]
  apply List.ext_getElem (by simp)
  intro t ht1 ht2
  have hlt : a + t < p.length := by simp at ht1; omega
  simp [x, List.getElem?_eq_getElem hlt]

/-- On a tree `T`, a simple path `p` has no chords: `p[i]` and `p[j]` are adjacent iff
`|i - j| = 1`. -/
public theorem tree_path_no_chord {T : Graph} (hT : T.induced.IsTree) {p : List ℕ}
    (hnd : p.Nodup) (hmem : ∀ x ∈ p, x ∈ T.vertices)
    (hadj : ∀ i (hi : i + 1 < p.length), T.toSimpleGraph.Adj p[i] p[i + 1])
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
    (he : T.toSimpleGraph.Adj p[i] p[j]) :
    j = i + 1 ∨ i = j + 1 := by
  have hne : i ≠ j := fun h => T.toSimpleGraph.ne_of_adj he (by subst h; rfl)
  have hdir : ∀ a b (ha : a < p.length) (hb : b < p.length), a < b →
      T.toSimpleGraph.Adj p[a] p[b] → b = a + 1 := by
    intro a b ha hb hab hadjab
    obtain ⟨wk, hlen, _⟩ := list_slice_path hnd hmem hadj (le_of_lt hab) hb
    have hadj_ind : T.induced.Adj
        ⟨p[a]'ha, hmem _ (List.getElem_mem _)⟩
        ⟨p[b]'hb, hmem _ (List.getElem_mem _)⟩ := hadjab
    let ewalk : T.induced.Walk ⟨p[a]'ha, hmem _ (List.getElem_mem _)⟩
        ⟨p[b]'hb, hmem _ (List.getElem_mem _)⟩ :=
      SimpleGraph.Walk.cons hadj_ind SimpleGraph.Walk.nil
    have hepath : ewalk.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp only [ewalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
      exact ⟨fun h => T.toSimpleGraph.ne_of_adj hadjab (congrArg Subtype.val h), List.not_mem_nil⟩
    have huniq := (hT.existsUnique_path _ _).unique wk.2 hepath
    have hleq := congrArg SimpleGraph.Walk.length huniq
    rw [hlen] at hleq
    simp only [ewalk, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hleq
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left; exact hdir i j hi hj hlt he
  · right; exact hdir j i hj hi hgt he.symm

/-- Any off-path ray `ray` attached at an interior vertex `path[j]` of a path `path` in a tree `T`
is completely disjoint from `path` on indices `≥ 1`, and has no edge to any `path[i]` (`i ≠ j`). -/
public theorem offPath_ray_disjoint_path {T : Graph} (hT : T.induced.IsTree)
    {path ray : List ℕ} {j w : ℕ}
    (hnd : path.Nodup) (hmem : ∀ x ∈ path, x ∈ T.vertices)
    (hadj : ∀ i (hi : i + 1 < path.length), T.toSimpleGraph.Adj path[i] path[i + 1])
    (hj1 : 0 < j) (hj2 : j + 1 < path.length)
    (hwV : w ∈ T.vertices) (hwp : w ≠ path[j - 1]'(by omega)) (hwn : w ≠ path[j + 1]'hj2)
    (hray : rayEndLen T (path[j]'(by omega)) w = some ray) :
    (∀ s (_hs1 : 1 ≤ s) (hs2 : s < ray.length), ∀ i (hi : i < path.length), ray[s] ≠ path[i]) ∧
    (∀ s (_hs1 : 1 ≤ s) (hs2 : s < ray.length), ∀ i (hi : i < path.length),
      T.toSimpleGraph.Adj ray[s] path[i] → s = 1 ∧ i = j) := by
  have hrp := rayEndLen_eq_some_props hT (hmem _ (List.getElem_mem _)) hwV hray
  have hr0 : ray[0]'(by omega) = path[j]'(by omega) := by
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hrp.2.2.2.2.1]
  have hr1 : ray[1]'(by omega) = w := by
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hrp.2.2.2.2.2.1]
  have hpath_to : ∀ i (hi : i < path.length), i ≠ j →
      ∃ wk : T.induced.Path ⟨path[j]'(by omega), hmem _ (List.getElem_mem _)⟩
          ⟨path[i]'hi, hmem _ (List.getElem_mem _)⟩,
        (wk.1.getVert 1).1 = path[j - 1]'(by omega) ∨
        (wk.1.getVert 1).1 = path[j + 1]'hj2 := by
    intro i hi hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨wk, hlen, hsupp⟩ := list_slice_path hnd hmem hadj (le_of_lt hlt) (by omega)
      refine ⟨wk.reverse, Or.inl ?_⟩
      change (wk.1.reverse.getVert 1).1 = path[j - 1]'(by omega)
      have hlen_rev : wk.1.reverse.length = j - i := by rw [SimpleGraph.Walk.length_reverse, hlen]
      have hsupp_rev : wk.1.reverse.support.map Subtype.val =
          ((List.range (j - i + 1)).map fun t => path.getD (i + t) 0).reverse := by
        rw [SimpleGraph.Walk.support_reverse, List.map_reverse, hsupp]
      rw [walk_getVert_one_val_eq_getD wk.1.reverse (by omega) hsupp_rev]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by omega)]
      congr 1; omega
    · obtain ⟨wk, hlen, hsupp⟩ := list_slice_path hnd hmem hadj (le_of_lt hgt) hi
      refine ⟨wk, Or.inr ?_⟩
      rw [walk_getVert_one_val_eq_getD wk.1 (by omega) hsupp]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by omega)]
  have hray_wk : ∀ s (hs1 : 1 ≤ s) (hs2 : s < ray.length),
      ∃ wk : T.induced.Path ⟨path[j]'(by omega), hmem _ (List.getElem_mem _)⟩
          ⟨ray[s]'hs2, hrp.2.2.2.1 _ (List.getElem_mem _)⟩,
        wk.1.length = s ∧ (wk.1.getVert 1).1 = w ∧
        wk.1.support.map Subtype.val = (List.range (s + 1)).map fun t => ray.getD t 0 := by
    intro s hs1 hs2
    obtain ⟨wk, hlen, hsupp⟩ := list_slice_path hrp.2.2.1 hrp.2.2.2.1 hrp.2.2.2.2.2.2.1
      (Nat.zero_le s) hs2
    have h0 : (⟨ray[0]'(by omega), hrp.2.2.2.1 _ (List.getElem_mem _)⟩ : {x // x ∈ T.vertices}) =
        ⟨path[j]'(by omega), hmem _ (List.getElem_mem _)⟩ := Subtype.ext hr0
    have hcp : (wk.1.copy h0 rfl).IsPath := hpath_copy_both h0 rfl wk.1 wk.2
    refine ⟨⟨wk.1.copy h0 rfl, hcp⟩, by rw [SimpleGraph.Walk.length_copy, hlen]; omega, ?_, ?_⟩
    · rw [SimpleGraph.Walk.getVert_copy]
      rw [walk_getVert_one_val_eq_getD wk.1 (by omega) hsupp]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [List.getD_eq_getElem _ _ (by omega), hr1]
    · rw [SimpleGraph.Walk.support_copy, hsupp]; simp
  have hdisj : ∀ s (hs1 : 1 ≤ s) (hs2 : s < ray.length), ∀ i (hi : i < path.length),
      ray[s] ≠ path[i] := by
    intro s hs1 hs2 i hi heq
    by_cases hij : i = j
    · subst hij
      have := hrp.2.2.1.getElem_inj_iff.mp (heq.trans hr0.symm)
      omega
    · obtain ⟨wkp, hgvP⟩ := hpath_to i hi hij
      obtain ⟨wkr, _, hgvR, _⟩ := hray_wk s hs1 hs2
      have hend : (⟨ray[s]'hs2, hrp.2.2.2.1 _ (List.getElem_mem _)⟩ : {x // x ∈ T.vertices}) =
          ⟨path[i]'hi, hmem _ (List.getElem_mem _)⟩ := Subtype.ext heq
      have huniq := (hT.existsUnique_path _ _).unique (hpath_copy hend wkr.1 wkr.2) wkp.2
      have h1 := congrArg (fun q => (q.getVert 1).1) huniq
      rw [SimpleGraph.Walk.getVert_copy, hgvR] at h1
      rcases hgvP with hgvP | hgvP
      · exact hwp (h1.trans hgvP)
      · exact hwn (h1.trans hgvP)
  refine ⟨hdisj, ?_⟩
  intro s hs1 hs2 i hi hadj_ri
  by_cases hij : i = j
  · subst hij
    refine ⟨?_, rfl⟩
    have := tree_path_no_chord hT hrp.2.2.1 hrp.2.2.2.1 hrp.2.2.2.2.2.2.1
      (i := 0) (j := s) (by omega) hs2 (by rw [hr0]; exact hadj_ri.symm)
    omega
  · exfalso
    obtain ⟨wkp, hgvP⟩ := hpath_to i hi hij
    obtain ⟨wkr, hlenR, hgvR, hsuppR⟩ := hray_wk s hs1 hs2
    have hnot_in : (⟨path[i]'hi, hmem _ (List.getElem_mem _)⟩ : {x // x ∈ T.vertices}) ∉
        wkr.1.support := by
      intro hm
      have hv := List.mem_map_of_mem (f := Subtype.val) hm
      rw [hsuppR, List.mem_map] at hv
      rcases hv with ⟨t, ht, hteq⟩
      rw [List.mem_range] at ht
      rw [List.getD_eq_getElem _ _ (by omega)] at hteq
      by_cases ht0 : t = 0
      · subst ht0
        have := hnd.getElem_inj_iff.mp (hr0.symm.trans hteq)
        exact hij this.symm
      · exact hdisj t (by omega) (by omega) i hi hteq
    have hadj_ind : T.induced.Adj
        ⟨ray[s]'hs2, hrp.2.2.2.1 _ (List.getElem_mem _)⟩
        ⟨path[i]'hi, hmem _ (List.getElem_mem _)⟩ := hadj_ri
    let wext : T.induced.Walk ⟨path[j]'(by omega), hmem _ (List.getElem_mem _)⟩
        ⟨path[i]'hi, hmem _ (List.getElem_mem _)⟩ :=
      wkr.1.append (SimpleGraph.Walk.cons hadj_ind SimpleGraph.Walk.nil)
    have hwext_path : wext.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hs' : wext.support = wkr.1.support ++ [⟨path[i]'hi, hmem _ (List.getElem_mem _)⟩] := by
        simp [wext, SimpleGraph.Walk.support_append]
      rw [hs', List.nodup_append]
      exact ⟨wkr.2.support_nodup, List.nodup_singleton _, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; exact fun h => hnot_in (h ▸ ha)⟩
    have huniq := (hT.existsUnique_path _ _).unique hwext_path wkp.2
    have h1 := congrArg (fun q => (q.getVert 1).1) huniq
    have hgv_ext : (wext.getVert 1).1 = w := by
      rw [show wext = wkr.1.append (SimpleGraph.Walk.cons hadj_ind SimpleGraph.Walk.nil) from rfl,
        SimpleGraph.Walk.getVert_append]
      split_ifs with hlt
      · exact hgvR
      · have h1eq' : wkr.1.length = 1 := by omega
        have hs_eq : s = 1 := by omega
        rw [h1eq', Nat.sub_self, SimpleGraph.Walk.getVert_zero]
        dsimp only
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem hs2, hs_eq, hrp.2.2.2.2.2.1]
    rw [hgv_ext] at h1
    rcases hgvP with hgvP | hgvP
    · exact hwp (h1.trans hgvP)
    · exact hwn (h1.trans hgvP)

/-- Two off-path rays attached at DISTINCT interior vertices `path[j₁]` and `path[j₂]` of `path`
in a tree `T` are disjoint on indices `≥ 1` and have no edges between their `≥ 1` tails. -/
public theorem two_offPath_rays_disjoint {T : Graph} (hT : T.induced.IsTree)
    {path ray₁ ray₂ : List ℕ} {j₁ j₂ w₁ w₂ : ℕ}
    (hnd : path.Nodup) (hmem : ∀ x ∈ path, x ∈ T.vertices)
    (hadj : ∀ i (hi : i + 1 < path.length), T.toSimpleGraph.Adj path[i] path[i + 1])
    (hj1a : 0 < j₁) (hj1b : j₁ + 1 < path.length)
    (hj2a : 0 < j₂) (hj2b : j₂ + 1 < path.length) (hne : j₁ ≠ j₂)
    (hw1V : w₁ ∈ T.vertices) (hwp1 : w₁ ≠ path[j₁ - 1]'(by omega)) (hwn1 : w₁ ≠ path[j₁ + 1]'hj1b)
    (hw2V : w₂ ∈ T.vertices) (hwp2 : w₂ ≠ path[j₂ - 1]'(by omega)) (hwn2 : w₂ ≠ path[j₂ + 1]'hj2b)
    (hray₁ : rayEndLen T (path[j₁]'(by omega)) w₁ = some ray₁)
    (hray₂ : rayEndLen T (path[j₂]'(by omega)) w₂ = some ray₂) :
    (∀ s₁ (_hs1a : 1 ≤ s₁) (hs1b : s₁ < ray₁.length),
      ∀ s₂ (_hs2a : 1 ≤ s₂) (hs2b : s₂ < ray₂.length), ray₁[s₁] ≠ ray₂[s₂]) ∧
    (∀ s₁ (_hs1a : 1 ≤ s₁) (hs1b : s₁ < ray₁.length),
      ∀ s₂ (_hs2a : 1 ≤ s₂) (hs2b : s₂ < ray₂.length),
      ¬T.toSimpleGraph.Adj ray₁[s₁] ray₂[s₂]) := by
  have hrp₁ := rayEndLen_eq_some_props hT (hmem _ (List.getElem_mem _)) hw1V hray₁
  have hrp₂ := rayEndLen_eq_some_props hT (hmem _ (List.getElem_mem _)) hw2V hray₂
  have hdisj1 := offPath_ray_disjoint_path hT hnd hmem hadj hj1a hj1b hw1V hwp1 hwn1 hray₁
  have hdisj2 := offPath_ray_disjoint_path hT hnd hmem hadj hj2a hj2b hw2V hwp2 hwn2 hray₂
  have hr10 : ray₁[0]'(by omega) = path[j₁]'(by omega) := by
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hrp₁.2.2.2.2.1]
  have hpath12 : ∃ wk : T.induced.Path ⟨path[j₁]'(by omega), hmem _ (List.getElem_mem _)⟩
      ⟨path[j₂]'(by omega), hmem _ (List.getElem_mem _)⟩,
      ((wk.1.getVert 1).1 = path[j₁ - 1]'(by omega) ∨ (wk.1.getVert 1).1 = path[j₁ + 1]'hj1b) ∧
      (wk.1.length = 1 → path[j₂]'(by omega) = path[j₁ - 1]'(by omega) ∨
        path[j₂]'(by omega) = path[j₁ + 1]'hj1b) ∧
      ∀ v ∈ wk.1.support, ∃ i, ∃ (hi : i < path.length), v.1 = path[i]'hi := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨wk, hlen, hsupp⟩ := list_slice_path hnd hmem hadj (le_of_lt hlt) (by omega)
      refine ⟨wk, Or.inr ?_, fun h1 => Or.inr (by congr 1; omega), fun v hv => ?_⟩
      · rw [walk_getVert_one_val_eq_getD wk.1 (by omega) hsupp]
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ (by omega)]
      · have hmv := List.mem_map_of_mem (f := Subtype.val) hv
        rw [hsupp, List.mem_map] at hmv
        rcases hmv with ⟨t, ht, hteq⟩
        rw [List.mem_range] at ht
        rw [List.getD_eq_getElem _ _ (by omega)] at hteq
        exact ⟨j₁ + t, by omega, hteq.symm⟩
    · obtain ⟨wk, hlen, hsupp⟩ := list_slice_path hnd hmem hadj (le_of_lt hgt) (by omega)
      have hlen_rev : wk.1.reverse.length = j₁ - j₂ := by rw [SimpleGraph.Walk.length_reverse, hlen]
      refine ⟨wk.reverse, Or.inl ?_, fun h1 => Or.inl ?_, fun v hv => ?_⟩
      · change (wk.1.reverse.getVert 1).1 = path[j₁ - 1]'(by omega)
        have hsupp_rev : wk.1.reverse.support.map Subtype.val =
            ((List.range (j₁ - j₂ + 1)).map fun t => path.getD (j₂ + t) 0).reverse := by
          rw [SimpleGraph.Walk.support_reverse, List.map_reverse, hsupp]
        rw [walk_getVert_one_val_eq_getD wk.1.reverse (by omega) hsupp_rev]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse (by simp; omega)]
        simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
      · change wk.1.reverse.length = 1 at h1
        congr 1; omega
      · change v ∈ wk.1.reverse.support at hv
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
        have hmv := List.mem_map_of_mem (f := Subtype.val) hv
        rw [hsupp, List.mem_map] at hmv
        rcases hmv with ⟨t, ht, hteq⟩
        rw [List.mem_range] at ht
        rw [List.getD_eq_getElem _ _ (by omega)] at hteq
        exact ⟨j₂ + t, by omega, hteq.symm⟩
  obtain ⟨wk12, hgv12, hlen12_one, hsupp12⟩ := hpath12
  have hmkRay : ∀ {ray : List ℕ} {j w : ℕ} (hj : j < path.length)
      (hnd_r : ray.Nodup) (hmem_r : ∀ x ∈ ray, x ∈ T.vertices)
      (hr0_eq : ray[0]? = some (path[j]'hj)) (hr1_eq : ray[1]? = some w)
      (hadj_r : ∀ i (hi : i + 1 < ray.length), T.toSimpleGraph.Adj ray[i] ray[i + 1])
      (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s < ray.length),
      ∃ wk : T.induced.Path ⟨path[j]'hj, hmem _ (List.getElem_mem _)⟩
          ⟨ray[s]'hs2, hmem_r _ (List.getElem_mem _)⟩,
        wk.1.length = s ∧ (wk.1.getVert 1).1 = w ∧
        wk.1.support.map Subtype.val = (List.range (s + 1)).map fun t => ray.getD t 0 := by
    intro ray j w hj hnd_r hmem_r hr0_eq hr1_eq hadj_r s hs1 hs2
    obtain ⟨wk, hlen, hsupp⟩ := list_slice_path hnd_r hmem_r hadj_r (Nat.zero_le s) hs2
    have hr0' : ray[0]'(by omega) = path[j]'hj := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hr0_eq]
    have hr1' : ray[1]'(by omega) = w := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hr1_eq]
    have h0 : (⟨ray[0]'(by omega), hmem_r _ (List.getElem_mem _)⟩ : {x // x ∈ T.vertices}) =
        ⟨path[j]'hj, hmem _ (List.getElem_mem _)⟩ := Subtype.ext hr0'
    have hcp : (wk.1.copy h0 rfl).IsPath := hpath_copy_both h0 rfl wk.1 wk.2
    refine ⟨⟨wk.1.copy h0 rfl, hcp⟩, by rw [SimpleGraph.Walk.length_copy, hlen]; omega, ?_, ?_⟩
    · rw [SimpleGraph.Walk.getVert_copy]
      rw [walk_getVert_one_val_eq_getD wk.1 (by omega) hsupp]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [List.getD_eq_getElem _ _ (by omega), hr1']
    · rw [SimpleGraph.Walk.support_copy, hsupp]; simp
  have hwk_combo : ∀ s₂ (hs2a : 1 ≤ s₂) (hs2b : s₂ < ray₂.length),
      ∃ wk : T.induced.Path ⟨path[j₁]'(by omega), hmem _ (List.getElem_mem _)⟩
          ⟨ray₂[s₂]'hs2b, hrp₂.2.2.2.1 _ (List.getElem_mem _)⟩,
        (wk.1.getVert 1).1 = path[j₁ - 1]'(by omega) ∨ (wk.1.getVert 1).1 = path[j₁ + 1]'hj1b := by
    intro s₂ hs2a hs2b
    obtain ⟨wk2, _, _, hsupp2⟩ := hmkRay (j := j₂) (by omega) hrp₂.2.2.1 hrp₂.2.2.2.1
      hrp₂.2.2.2.2.1 hrp₂.2.2.2.2.2.1 hrp₂.2.2.2.2.2.2.1 s₂ hs2a hs2b
    let wcat := wk12.1.append wk2.1
    have hwcat_path : wcat.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨wk12.2.support_nodup, wk2.2.support_nodup.tail, fun a ha b hb heq => ?_⟩
      subst heq
      obtain ⟨i, hi, hai⟩ := hsupp12 a ha
      have hbt : a ∈ wk2.1.support.tail := hb
      have hsub := List.mem_map_of_mem (f := Subtype.val) hbt
      rw [List.map_tail, hsupp2] at hsub
      have htail : ((List.range (s₂ + 1)).map fun t => ray₂.getD t 0).tail =
          (List.range s₂).map fun t => ray₂.getD (t + 1) 0 := by
        rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]; rfl
      rw [htail, List.mem_map] at hsub
      rcases hsub with ⟨t, ht, hteq⟩
      rw [List.mem_range] at ht
      rw [List.getD_eq_getElem _ _ (by omega)] at hteq
      exact hdisj2.1 (t + 1) (by omega) (by omega) i hi (hteq.trans hai)
    refine ⟨⟨wcat, hwcat_path⟩, ?_⟩
    have hlen12 : 1 ≤ wk12.1.length := by
      by_contra h0
      have hle : wk12.1.length = 0 := by omega
      have heq := SimpleGraph.Walk.eq_of_length_eq_zero hle
      exact hne (hnd.getElem_inj_iff.mp (congrArg Subtype.val heq))
    change ((wk12.1.append wk2.1).getVert 1).1 = path[j₁ - 1]'(by omega) ∨
      ((wk12.1.append wk2.1).getVert 1).1 = path[j₁ + 1]'hj1b
    rw [SimpleGraph.Walk.getVert_append]
    split_ifs with hlt
    · exact hgv12
    · have h1eq' : wk12.1.length = 1 := by omega
      rw [h1eq', Nat.sub_self, SimpleGraph.Walk.getVert_zero]
      exact hlen12_one h1eq'
  have hdisj : ∀ s₁ (hs1a : 1 ≤ s₁) (hs1b : s₁ < ray₁.length),
      ∀ s₂ (hs2a : 1 ≤ s₂) (hs2b : s₂ < ray₂.length), ray₁[s₁] ≠ ray₂[s₂] := by
    intro s₁ hs1a hs1b s₂ hs2a hs2b heq
    obtain ⟨wk1, _, hgv1, _⟩ := hmkRay (j := j₁) (by omega) hrp₁.2.2.1 hrp₁.2.2.2.1
      hrp₁.2.2.2.2.1 hrp₁.2.2.2.2.2.1 hrp₁.2.2.2.2.2.2.1 s₁ hs1a hs1b
    obtain ⟨wkc, hgvc⟩ := hwk_combo s₂ hs2a hs2b
    have hend : (⟨ray₁[s₁]'hs1b, hrp₁.2.2.2.1 _ (List.getElem_mem _)⟩ : {x // x ∈ T.vertices}) =
        ⟨ray₂[s₂]'hs2b, hrp₂.2.2.2.1 _ (List.getElem_mem _)⟩ := Subtype.ext heq
    have huniq := (hT.existsUnique_path _ _).unique (hpath_copy hend wk1.1 wk1.2) wkc.2
    have h1 := congrArg (fun q => (q.getVert 1).1) huniq
    rw [SimpleGraph.Walk.getVert_copy, hgv1] at h1
    rcases hgvc with hgvc | hgvc
    · exact hwp1 (h1.trans hgvc)
    · exact hwn1 (h1.trans hgvc)
  refine ⟨hdisj, ?_⟩
  intro s₁ hs1a hs1b s₂ hs2a hs2b hadj12
  obtain ⟨wk1, hlen1, hgv1, hsupp1⟩ := hmkRay (j := j₁) (by omega) hrp₁.2.2.1 hrp₁.2.2.2.1
    hrp₁.2.2.2.2.1 hrp₁.2.2.2.2.2.1 hrp₁.2.2.2.2.2.2.1 s₁ hs1a hs1b
  obtain ⟨wkc, hgvc⟩ := hwk_combo s₂ hs2a hs2b
  have hnot_in : (⟨ray₂[s₂]'hs2b, hrp₂.2.2.2.1 _ (List.getElem_mem _)⟩ : {x // x ∈ T.vertices}) ∉
      wk1.1.support := by
    intro hm
    have hv := List.mem_map_of_mem (f := Subtype.val) hm
    rw [hsupp1, List.mem_map] at hv
    rcases hv with ⟨t, ht, hteq⟩
    rw [List.mem_range] at ht
    rw [List.getD_eq_getElem _ _ (by omega)] at hteq
    by_cases ht0 : t = 0
    · subst ht0
      exact hdisj2.1 s₂ hs2a hs2b j₁ (by omega) (hteq.symm.trans hr10)
    · exact hdisj t (by omega) (by omega) s₂ hs2a hs2b hteq
  have hadj_ind : T.induced.Adj
      ⟨ray₁[s₁]'hs1b, hrp₁.2.2.2.1 _ (List.getElem_mem _)⟩
      ⟨ray₂[s₂]'hs2b, hrp₂.2.2.2.1 _ (List.getElem_mem _)⟩ := hadj12
  let wext : T.induced.Walk ⟨path[j₁]'(by omega), hmem _ (List.getElem_mem _)⟩
      ⟨ray₂[s₂]'hs2b, hrp₂.2.2.2.1 _ (List.getElem_mem _)⟩ :=
    wk1.1.append (SimpleGraph.Walk.cons hadj_ind SimpleGraph.Walk.nil)
  have hwext_path : wext.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hs' : wext.support =
        wk1.1.support ++ [⟨ray₂[s₂]'hs2b, hrp₂.2.2.2.1 _ (List.getElem_mem _)⟩] := by
      simp [wext, SimpleGraph.Walk.support_append]
    rw [hs', List.nodup_append]
    exact ⟨wk1.2.support_nodup, List.nodup_singleton _, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact fun h => hnot_in (h ▸ ha)⟩
  have huniq := (hT.existsUnique_path _ _).unique hwext_path wkc.2
  have h1 := congrArg (fun q => (q.getVert 1).1) huniq
  have hgv_ext : (wext.getVert 1).1 = w₁ := by
    rw [show wext = wk1.1.append (SimpleGraph.Walk.cons hadj_ind SimpleGraph.Walk.nil) from rfl,
      SimpleGraph.Walk.getVert_append]
    split_ifs with hlt
    · exact hgv1
    · have h1eq' : wk1.1.length = 1 := by omega
      have hs1_eq : s₁ = 1 := by omega
      rw [h1eq', Nat.sub_self, SimpleGraph.Walk.getVert_zero]
      dsimp only
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem hs1b, hs1_eq, hrp₁.2.2.2.2.2.1]
  rw [hgv_ext] at h1
  rcases hgvc with hgvc | hgvc
  · exact hwp1 (h1.trans hgvc)
  · exact hwn1 (h1.trans hgvc)

end Papers.arxiv_2301_01696
