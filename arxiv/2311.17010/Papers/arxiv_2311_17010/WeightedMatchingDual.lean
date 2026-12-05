module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.WeightedMatchingGrow
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' Weighted Matching: Dual Step and Dual Update Preservation

Correctness, progress, and dual-bound proofs for `computeDelta` and `applyDualUpdate`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### `computeDelta` and `applyDualUpdate` -/

private def optMin (a b : Option ℤ) : Option ℤ :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (min x y)

private lemma optMin_some_iff (a b : Option ℤ) (δ : ℤ) :
    optMin a b = some δ ↔
      (a = none ∧ b = some δ) ∨
      (a = some δ ∧ b = none) ∨
      (∃ x y, a = some x ∧ b = some y ∧ δ = min x y) := by
  cases a <;> cases b <;> simp [optMin, eq_comm]

private lemma optMin_le_left {a b : Option ℤ} {δ x : ℤ} (h : optMin a b = some δ)
    (ha : a = some x) : δ ≤ x := by
  subst ha
  cases b with
  | none => simp [optMin] at h; omega
  | some y => simp [optMin] at h; omega

private lemma optMin_le_right {a b : Option ℤ} {δ y : ℤ} (h : optMin a b = some δ)
    (hb : b = some y) : δ ≤ y := by
  subst hb
  cases a with
  | none => simp [optMin] at h; omega
  | some x => simp [optMin] at h; omega

private lemma optMin_isSome_left {a b : Option ℤ} (ha : a.isSome) : (optMin a b).isSome := by
  cases a with
  | none => simp at ha
  | some x => cases b <;> simp [optMin]

private lemma optMin_isSome_right {a b : Option ℤ} (hb : b.isSome) : (optMin a b).isSome := by
  cases b with
  | none => simp at hb
  | some y => cases a <;> simp [optMin]

private lemma foldl_optMin_spec {α : Type*} (L : List α) (f : α → Option ℤ) (init : Option ℤ) :
    let res := L.foldl (fun acc x => optMin acc (f x)) init
    (∀ d, res = some d →
      (∀ d₀, init = some d₀ → d ≤ d₀) ∧
      (∀ x ∈ L, ∀ y, f x = some y → d ≤ y) ∧
      (init = some d ∨ ∃ x ∈ L, f x = some d)) ∧
    (res = none → init = none ∧ ∀ x ∈ L, f x = none) := by
  induction L generalizing init with
  | nil =>
    dsimp only [List.foldl_nil]
    refine ⟨fun d hd => ⟨fun d₀ hd₀ => by rw [hd] at hd₀; cases hd₀; exact le_rfl,
      fun _ hx => absurd hx (List.not_mem_nil), Or.inl hd⟩,
      fun h => ⟨h, fun _ hx => absurd hx (List.not_mem_nil)⟩⟩
  | cons a L ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hsome, hnone⟩ := ih (optMin init (f a))
    refine ⟨fun d hd => ?_, fun h => ?_⟩
    · obtain ⟨hle_init, hle_L, hatt⟩ := hsome d hd
      refine ⟨fun d₀ hd₀ => ?_, fun x hx y hfx => ?_, ?_⟩
      · cases hfa : f a with
        | none => exact hle_init d₀ (by simp [optMin, hd₀, hfa])
        | some ya =>
          exact (hle_init (min d₀ ya) (by simp [optMin, hd₀, hfa])).trans (min_le_left _ _)
      · rcases List.mem_cons.mp hx with rfl | hxL
        · cases hinit : init with
          | none => exact hle_init y (by simp [optMin, hinit, hfx])
          | some d₀ =>
            exact (hle_init (min d₀ y) (by simp [optMin, hinit, hfx])).trans (min_le_right _ _)
        · exact hle_L x hxL y hfx
      · rcases hatt with hopt | ⟨x, hxL, hfx⟩
        · cases hinit : init with
          | none =>
            cases hfa : f a with
            | none => rw [hinit, hfa] at hopt; cases hopt
            | some ya =>
              rw [hinit, hfa] at hopt
              simp only [optMin, Option.some.injEq] at hopt
              exact Or.inr ⟨a, List.mem_cons_self, by rw [hfa, hopt]⟩
          | some d₀ =>
            cases hfa : f a with
            | none =>
              rw [hinit, hfa] at hopt
              simp only [optMin, Option.some.injEq] at hopt
              exact Or.inl (congrArg some hopt)
            | some ya =>
              rw [hinit, hfa] at hopt
              simp only [optMin, Option.some.injEq] at hopt
              rcases min_cases d₀ ya with ⟨hmin, _⟩ | ⟨hmin, _⟩
              · exact Or.inl (congrArg some (hmin.symm.trans hopt))
              · exact Or.inr ⟨a, List.mem_cons_self, by rw [hfa, ← hopt, hmin]⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem a hxL, hfx⟩
    · obtain ⟨h0, hL⟩ := hnone h
      cases hinit : init with
      | some d₀ =>
        cases hfa : f a <;> (rw [hinit, hfa] at h0; cases h0)
      | none =>
        cases hfa : f a with
        | some ya => rw [hinit, hfa] at h0; cases h0
        | none =>
          refine ⟨rfl, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxL
          · exact hfa
          · exact hL x hxL

/-- Exact specification of `computeDelta n c s` when `2 ≤ unmatchedCount n s`,
`findTightEdge n c s = none`, and `findZeroTBlossom n s = none`. -/
theorem computeDelta_spec {n : ℕ} {c : ℕ → ℕ → ℤ} {W : ℤ}
    (hceven : ∀ u < n, ∀ v < n, Even (c u v))
    (hcbound : ∀ u < n, ∀ v < n, c u v ≤ 2 * W)
    {s : EdmondsState} (h : EdmondsPhaseInv n c s)
    (hnoEdge : findTightEdge n c s = none)
    (hnoBloss : findZeroTBlossom n s = none)
    (hunm : 2 ≤ unmatchedCount n s) :
    ∃ δ : ℤ, computeDelta n c s = some δ ∧ 0 < δ ∧ δ ≤ W ∧
      (∀ u < n, ∀ v < n, s.top.getD u u ≠ s.top.getD v v →
        s.label.getD (s.top.getD u u) 0 = 1 → s.label.getD (s.top.getD v v) 0 = 0 →
        δ ≤ c u v - s.y.getD u 0 - s.y.getD v 0) ∧
      (∀ u < n, ∀ v < n, s.top.getD u u ≠ s.top.getD v v →
        s.label.getD (s.top.getD u u) 0 = 1 → s.label.getD (s.top.getD v v) 0 = 1 →
        2 * δ ≤ c u v - s.y.getD u 0 - s.y.getD v 0) ∧
      (∀ idx < s.blossoms.length, isTopBlossom n s (n + idx) = true →
        s.label.getD (n + idx) 0 = 2 →
        2 * δ ≤ (s.blossoms.getD idx defaultBlossom).dual) ∧
      ((∃ u < n, ∃ v < n, s.top.getD u u ≠ s.top.getD v v ∧
          s.label.getD (s.top.getD u u) 0 = 1 ∧ s.label.getD (s.top.getD v v) 0 = 0 ∧
          c u v - s.y.getD u 0 - s.y.getD v 0 = δ) ∨
       (∃ u < n, ∃ v < n, s.top.getD u u ≠ s.top.getD v v ∧
          s.label.getD (s.top.getD u u) 0 = 1 ∧ s.label.getD (s.top.getD v v) 0 = 1 ∧
          c u v - s.y.getD u 0 - s.y.getD v 0 = 2 * δ) ∨
       (∃ idx < s.blossoms.length, isTopBlossom n s (n + idx) = true ∧
          s.label.getD (n + idx) 0 = 2 ∧
          (s.blossoms.getD idx defaultBlossom).dual = 2 * δ)) := by
  -- Express `computeDelta` using `foldl_optMin_spec` on inner/outer lists.
  let edgeCand (u v : ℕ) : Option ℤ :=
    let bu := s.top.getD u u
    let bv := s.top.getD v v
    if s.label.getD bu 0 == 1 && bu != bv then
      let lv := s.label.getD bv 0
      let rc := c u v - s.y.getD u 0 - s.y.getD v 0
      if lv == 0 then some rc
      else if lv == 1 then some (rc / 2)
      else none
    else none
  let rowCand (u : ℕ) : Option ℤ :=
    (List.range n).foldl (fun acc v => optMin acc (edgeCand u v)) none
  let blossCand (idx : ℕ) : Option ℤ :=
    let bId := n + idx
    if isTopBlossom n s bId && s.label.getD bId 0 == 2 then
      some ((s.blossoms.getD idx defaultBlossom).dual / 2)
    else none
  have hrow_eq : ∀ u acc,
      (if s.label.getD (s.top.getD u u) 0 == 1 then
        (List.range n).foldl (fun acc2 v =>
          let bu := s.top.getD u u
          let bv := s.top.getD v v
          if bu != bv then
            let lv := s.label.getD bv 0
            let rc := c u v - s.y.getD u 0 - s.y.getD v 0
            if lv == 0 then optMin acc2 (some rc)
            else if lv == 1 then optMin acc2 (some (rc / 2))
            else acc2
          else acc2) acc
      else acc) =
      (List.range n).foldl (fun acc2 v => optMin acc2 (edgeCand u v)) acc := by
    intro u acc
    by_cases hlu : (s.label.getD (s.top.getD u u) 0 == 1) = true
    · simp only [hlu, ↓reduceIte]
      congr 1
      funext acc2 v
      dsimp only [edgeCand]
      rw [hlu, Bool.true_and]
      by_cases hne : (s.top.getD u u != s.top.getD v v) = true
      · simp only [hne, ↓reduceIte]
        split_ifs
        · rfl
        · rfl
        · cases acc2 <;> rfl
      · simp only [hne]
        cases acc2 <;> rfl
    · simp only [hlu]
      symm
      have hnone_row : ∀ L : List ℕ, ∀ a,
          L.foldl (fun acc2 v => optMin acc2 (edgeCand u v)) a = a := by
        intro L
        induction L with
        | nil => intro a; rfl
        | cons v L ih =>
          intro a
          rw [List.foldl_cons]
          have hcv : edgeCand u v = none := by
            dsimp only [edgeCand]
            have hf : (s.label.getD (s.top.getD u u) 0 == 1) = false := Bool.eq_false_iff.mpr hlu
            simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hcv]
          have hopt : optMin a none = a := by cases a <;> rfl
          rw [hopt, ih]
      exact hnone_row (List.range n) acc
  have hcomp_eq : computeDelta n c s =
      (List.range s.blossoms.length).foldl (fun acc idx => optMin acc (blossCand idx))
        ((List.range n).foldl (fun acc u =>
          (List.range n).foldl (fun acc2 v => optMin acc2 (edgeCand u v)) acc) none) := by
    simp only [computeDelta_eq]
    change (List.range s.blossoms.length).foldl (fun acc idx =>
        let bId := n + idx
        if isTopBlossom n s bId && s.label.getD bId 0 == 2 then
          optMin acc (some ((s.blossoms.getD idx defaultBlossom).dual / 2))
        else acc)
      ((List.range n).foldl (fun acc u =>
        if s.label.getD (s.top.getD u u) 0 == 1 then
          (List.range n).foldl (fun acc2 v =>
            let bu := s.top.getD u u
            let bv := s.top.getD v v
            if bu != bv then
              let lv := s.label.getD bv 0
              let rc := c u v - s.y.getD u 0 - s.y.getD v 0
              if lv == 0 then optMin acc2 (some rc)
              else if lv == 1 then optMin acc2 (some (rc / 2))
              else acc2
            else acc2) acc
        else acc) none) = _
    have hstep1 :
        (List.range n).foldl (fun acc u =>
          if s.label.getD (s.top.getD u u) 0 == 1 then
            (List.range n).foldl (fun acc2 v =>
              let bu := s.top.getD u u
              let bv := s.top.getD v v
              if bu != bv then
                let lv := s.label.getD bv 0
                let rc := c u v - s.y.getD u 0 - s.y.getD v 0
                if lv == 0 then optMin acc2 (some rc)
                else if lv == 1 then optMin acc2 (some (rc / 2))
                else acc2
              else acc2) acc
          else acc) none =
        (List.range n).foldl (fun acc u =>
          (List.range n).foldl (fun acc2 v => optMin acc2 (edgeCand u v)) acc) none := by
      congr 1
      funext acc u
      exact hrow_eq u acc
    rw [hstep1]
    congr 1
    funext acc idx
    dsimp only [blossCand]
    split_ifs
    · rfl
    · cases acc <;> rfl
  -- Flatten the nested `foldl` over `List.range n × List.range n` using `foldl_optMin_spec`.
  have hflat : ∀ (L : List ℕ) (init : Option ℤ),
      L.foldl (fun acc u =>
        (List.range n).foldl (fun acc2 v => optMin acc2 (edgeCand u v)) acc) init =
      (L.flatMap fun u => (List.range n).map fun v => (u, v)).foldl
        (fun acc p => optMin acc (edgeCand p.1 p.2)) init := by
    intro L
    induction L with
    | nil => intro init; rfl
    | cons u L ih =>
      intro init
      rw [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih, List.foldl_map]
  -- Extract two distinct unmatched vertices `r₁ ≠ r₂`, proving `top[r₁] ≠ top[r₂]` both `S`!
  obtain ⟨r₁, r₂, hr₁, hr₂, hrne, hmr₁, hmr₂⟩ :
      ∃ r₁ r₂, r₁ < n ∧ r₂ < n ∧ r₁ ≠ r₂ ∧
        s.mate.getD r₁ none = none ∧ s.mate.getD r₂ none = none := by
    simp only [unmatchedCount_eq] at hunm
    set U := (List.range n).filter fun v => (s.mate.getD v none).isNone
    cases hU : U with
    | nil => rw [hU] at hunm; simp at hunm
    | cons a rest =>
      cases hR : rest with
      | nil => rw [hU, hR] at hunm; simp at hunm
      | cons b rest' =>
        have hnd : U.Nodup := List.nodup_range.filter _
        rw [hU, hR, List.nodup_cons] at hnd
        have ha : a ∈ U := by rw [hU]; exact List.mem_cons_self
        have hb : b ∈ U := by rw [hU, hR]; exact List.mem_cons_of_mem a List.mem_cons_self
        simp only [U, List.mem_filter, List.mem_range, Option.isNone_iff_eq_none] at ha hb
        exact ⟨a, b, ha.1, hb.1, fun heq => hnd.1 (by simp [heq]), ha.2, hb.2⟩
  -- Both `top[r₁]` and `top[r₂]` must have label `1` (`S`), and be distinct (each blossom has
  -- at most one unmatched vertex!).
  have htop_unm_ne : s.top.getD r₁ r₁ ≠ s.top.getD r₂ r₂ := by
    intro hEq
    have hact := (h.base.top_inv.2.1 r₁ hr₁).1
    obtain ⟨base, _, _, hbase_in⟩ := blossom_near_perfect h.base (s.top.getD r₁ r₁) hact
    have h1 : r₁ = base := by
      by_contra hne'
      obtain ⟨_, _, hm⟩ := hbase_in r₁ (h.base.top_inv.2.1 r₁ hr₁).2 hne'
      rw [hmr₁] at hm; cases hm
    have h2 : r₂ = base := by
      by_contra hne'
      obtain ⟨_, _, hm⟩ := hbase_in r₂ (hEq ▸ (h.base.top_inv.2.1 r₂ hr₂).2) hne'
      rw [hmr₂] at hm; cases hm
    exact hrne (h1.trans h2.symm)
  have hlbl_unm : ∀ r < n, s.mate.getD r none = none →
      s.label.getD (s.top.getD r r) 0 = 1 := by
    intro r hr hmr
    obtain ⟨depth, hdepth⟩ := h.forest
    have htop : isTopBlossom n s (s.top.getD r r) = true :=
      isTopBlossom_eq_true_iff.mpr ⟨r, hr, rfl⟩
    have hf := hdepth (s.top.getD r r) htop
    have hact := (h.base.top_inv.2.1 r hr).1
    obtain ⟨base, _, _, hbase_in⟩ := blossom_near_perfect h.base (s.top.getD r r) hact
    have hr_base : r = base := by
      by_contra hne'
      obtain ⟨_, _, hm⟩ := hbase_in r (h.base.top_inv.2.1 r hr).2 hne'
      rw [hmr] at hm; cases hm
    rcases hf.1 with hl0 | hl1 | hl2
    · exfalso
      obtain ⟨_, x, w, hxin, hxm, hwne, _⟩ := hf.2.1 hl0
      have hxb : x = base := by
        by_contra hne'
        obtain ⟨z, hzin, hmx⟩ := hbase_in x hxin hne'
        have hzeq : z = w := Option.some.inj (hmx.symm.trans hxm)
        have hxlt := (active_verts_props h.base _ hact).2.1 x hxin
        have hwlt := (h.base.mate_ok.2 x hxlt w hxm).1
        exact hwne (h.base.top_inv.2.2.1 w hwlt _ htop (hzeq ▸ hzin))
      rw [← hr_base] at hxb
      rw [hxb, hmr] at hxm; cases hxm
    · exact hl1
    · exfalso
      obtain ⟨_, x, w, hxin, hxm, hwne, _, _⟩ := hf.2.2.2 hl2
      have hxb : x = base := by
        by_contra hne'
        obtain ⟨z, hzin, hmx⟩ := hbase_in x hxin hne'
        have hzeq : z = w := Option.some.inj (hmx.symm.trans hxm)
        have hxlt := (active_verts_props h.base _ hact).2.1 x hxin
        have hwlt := (h.base.mate_ok.2 x hxlt w hxm).1
        exact hwne (h.base.top_inv.2.2.1 w hwlt _ htop (hzeq ▸ hzin))
      rw [← hr_base] at hxb
      rw [hxb, hmr] at hxm; cases hxm
  have hlr₁ : s.label.getD (s.top.getD r₁ r₁) 0 = 1 := hlbl_unm r₁ hr₁ hmr₁
  have hlr₂ : s.label.getD (s.top.getD r₂ r₂) 0 = 1 := hlbl_unm r₂ hr₂ hmr₂
  have hcand_r : edgeCand r₁ r₂ =
      some ((c r₁ r₂ - s.y.getD r₁ 0 - s.y.getD r₂ 0) / 2) := by
    dsimp only [edgeCand]
    have hne_b : (s.top.getD r₁ r₁ != s.top.getD r₂ r₂) = true := bne_iff_ne.mpr htop_unm_ne
    simp only [hlr₁, hlr₂, hne_b, beq_self_eq_true, Bool.true_and, ↓reduceIte,
      show (1 == 0) = false by rfl, Bool.false_eq_true]
  -- Apply `foldl_optMin_spec` to both folds!
  set pairs := (List.range n).flatMap fun u => (List.range n).map fun v => (u, v)
  set dEdges := pairs.foldl (fun acc p => optMin acc (edgeCand p.1 p.2)) none
  have hcomp_eq' : computeDelta n c s =
      (List.range s.blossoms.length).foldl (fun acc idx => optMin acc (blossCand idx)) dEdges := by
    rw [hcomp_eq, hflat]
  obtain ⟨hE_some, hE_none⟩ := foldl_optMin_spec pairs (fun p => edgeCand p.1 p.2) none
  obtain ⟨hB_some, hB_none⟩ := foldl_optMin_spec (List.range s.blossoms.length) blossCand dEdges
  have hr_mem : (r₁, r₂) ∈ pairs := by
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    exact ⟨r₁, hr₁, r₂, hr₂, rfl, rfl⟩
  -- `computeDelta n c s` cannot be `none` since `edgeCand r₁ r₂ = some _`.
  cases hres : computeDelta n c s with
  | none =>
    exfalso
    rw [hcomp_eq'] at hres
    have hE0 := (hB_none hres).1
    have hrc_none := (hE_none hE0).2 (r₁, r₂) hr_mem
    rw [hcand_r] at hrc_none; cases hrc_none
  | some δ =>
    rw [hcomp_eq'] at hres
    obtain ⟨hle_E, hle_B, hatt_B⟩ := hB_some δ hres
    have hle_edge : ∀ u < n, ∀ v < n, ∀ y, edgeCand u v = some y → δ ≤ y := by
      intro u hu v hv y hy
      cases hE : dEdges with
      | none =>
        have hmem : (u, v) ∈ pairs := by
          simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
          exact ⟨u, hu, v, hv, rfl, rfl⟩
        have := (hE_none hE).2 (u, v) hmem
        rw [hy] at this; cases this
      | some dE =>
        have hmem : (u, v) ∈ pairs := by
          simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
          exact ⟨u, hu, v, hv, rfl, rfl⟩
        exact (hle_E dE hE).trans ((hE_some dE hE).2.1 (u, v) hmem y hy)
    -- Upper bound `δ ≤ W` via `(r₁, r₂)`.
    have hδ_le_W : δ ≤ W := by
      have h1 := hle_edge r₁ hr₁ r₂ hr₂ _ hcand_r
      have hy1 := h.base.unmatched_y_nonneg r₁ hr₁ hmr₁
      have hy2 := h.base.unmatched_y_nonneg r₂ hr₂ hmr₂
      have hcW := hcbound r₁ hr₁ r₂ hr₂
      omega
    -- Parity of `rc` on `S`-`S` edges.
    have hrc_even : ∀ u < n, ∀ v < n,
        s.label.getD (s.top.getD u u) 0 = 1 → s.label.getD (s.top.getD v v) 0 = 1 →
        Even (c u v - s.y.getD u 0 - s.y.getD v 0) := by
      intro u hu v hv hlu hlv
      obtain ⟨k₁, hk₁⟩ := hceven u hu v hv
      obtain ⟨k₂, hk₂⟩ := h.st_parity u hu v hv (Or.inl hlu) (Or.inl hlv)
      exact ⟨k₁ - k₂ - s.y.getD v 0, by linarith⟩
    -- Prove attainment and `0 < δ`.
    have hatt :
        (∃ u < n, ∃ v < n, s.top.getD u u ≠ s.top.getD v v ∧
          s.label.getD (s.top.getD u u) 0 = 1 ∧ s.label.getD (s.top.getD v v) 0 = 0 ∧
          c u v - s.y.getD u 0 - s.y.getD v 0 = δ) ∨
        (∃ u < n, ∃ v < n, s.top.getD u u ≠ s.top.getD v v ∧
          s.label.getD (s.top.getD u u) 0 = 1 ∧ s.label.getD (s.top.getD v v) 0 = 1 ∧
          c u v - s.y.getD u 0 - s.y.getD v 0 = 2 * δ) ∨
        (∃ idx < s.blossoms.length, isTopBlossom n s (n + idx) = true ∧
          s.label.getD (n + idx) 0 = 2 ∧
          (s.blossoms.getD idx defaultBlossom).dual = 2 * δ) := by
      rcases hatt_B with hEd | ⟨idx, hidx_mem, hbc⟩
      · rcases (hE_some δ hEd).2.2 with hnone_some | ⟨⟨u, v⟩, huv_mem, hec⟩
        · cases hnone_some
        · simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map,
            Prod.mk.injEq] at huv_mem
          obtain ⟨u', hu', v', hv', hu_eq, hv_eq⟩ := huv_mem
          subst hu_eq; subst hv_eq
          dsimp only [edgeCand] at hec
          split_ifs at hec with h1 h2 h3
          · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
            rw [beq_iff_eq] at h2
            simp only [Option.some.injEq] at hec
            exact Or.inl ⟨u', hu', v', hv', h1.2, h1.1, h2, hec⟩
          · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
            rw [beq_iff_eq] at h3
            simp only [Option.some.injEq] at hec
            obtain ⟨k, hk⟩ := hrc_even u' hu' v' hv' h1.1 h3
            exact Or.inr (Or.inl ⟨u', hu', v', hv', h1.2, h1.1, h3, by omega⟩)
      · rw [List.mem_range] at hidx_mem
        dsimp only [blossCand] at hbc
        split_ifs at hbc with hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        simp only [Option.some.injEq] at hbc
        have hact : (s.blossoms.getD idx defaultBlossom).active = true := by
          obtain ⟨v₀, hv₀n, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp hcond.1
          have hact0 := (h.base.top_inv.2.1 v₀ hv₀n).1
          rw [hv₀eq] at hact0
          rcases hact0 with hlt | ⟨_, _, ha⟩
          · omega
          · simpa using ha
        obtain ⟨k, hk⟩ := (h.base.bloss_valid idx hidx_mem hact).2.2.2.2.2.2.2.2.2.2.2
        exact Or.inr (Or.inr ⟨idx, hidx_mem, hcond.1, hcond.2, by omega⟩)
    have hδ_pos : 0 < δ := by
      rcases hatt with ⟨u, hu, v, hv, hne, hlu, hlv, hrc⟩ |
          ⟨u, hu, v, hv, hne, hlu, hlv, hrc⟩ | ⟨idx, hidx, htop, hlbl, hdual⟩
      · have hne_uv : u ≠ v := by intro hEq; subst hEq; exact hne rfl
        have hge0 := h.base.dual_feas u hu v hv hne_uv
        rw [reducedCost_of_top_ne h.base hne] at hge0
        have hnz := findTightEdge_none_spec hnoEdge u hu v hv hne hlu (Or.inl hlv)
        omega
      · have hne_uv : u ≠ v := by intro hEq; subst hEq; exact hne rfl
        have hge0 := h.base.dual_feas u hu v hv hne_uv
        rw [reducedCost_of_top_ne h.base hne] at hge0
        have hnz := findTightEdge_none_spec hnoEdge u hu v hv hne hlu (Or.inr hlv)
        omega
      · have hact : (s.blossoms.getD idx defaultBlossom).active = true := by
          obtain ⟨v₀, hv₀n, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp htop
          have hact0 := (h.base.top_inv.2.1 v₀ hv₀n).1
          rw [hv₀eq] at hact0
          rcases hact0 with hlt | ⟨_, _, ha⟩
          · omega
          · simpa using ha
        have hge0 := (h.base.bloss_valid idx hidx hact).2.2.2.2.2.2.2.2.2.2.1
        have hnz := findZeroTBlossom_none_spec hnoBloss idx hidx htop hlbl
        omega
    refine ⟨δ, rfl, hδ_pos, hδ_le_W, ?_, ?_, ?_, hatt⟩
    · intro u hu v hv hne hlu hlv
      apply hle_edge u hu v hv
      dsimp only [edgeCand]
      have hne_b : (s.top.getD u u != s.top.getD v v) = true := bne_iff_ne.mpr hne
      simp only [hlu, hlv, hne_b, beq_self_eq_true, Bool.true_and, ↓reduceIte]
    · intro u hu v hv hne hlu hlv
      have h1 := hle_edge u hu v hv ((c u v - s.y.getD u 0 - s.y.getD v 0) / 2) (by
        dsimp only [edgeCand]
        have hne_b : (s.top.getD u u != s.top.getD v v) = true := bne_iff_ne.mpr hne
        simp only [hlu, hlv, hne_b, beq_self_eq_true, Bool.true_and, ↓reduceIte,
          show (1 == 0) = false by rfl, Bool.false_eq_true])
      obtain ⟨k, hk⟩ := hrc_even u hu v hv hlu hlv
      omega
    · intro idx hidx htop hlbl
      have h1 := hle_B idx (List.mem_range.mpr hidx)
        ((s.blossoms.getD idx defaultBlossom).dual / 2) (by
          dsimp only [blossCand]
          simp only [htop, hlbl, beq_self_eq_true, Bool.true_and, ↓reduceIte])
      have hact : (s.blossoms.getD idx defaultBlossom).active = true := by
        obtain ⟨v₀, hv₀n, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp htop
        have hact0 := (h.base.top_inv.2.1 v₀ hv₀n).1
        rw [hv₀eq] at hact0
        rcases hact0 with hlt | ⟨_, _, ha⟩
        · omega
        · simpa using ha
      obtain ⟨k, hk⟩ := (h.base.bloss_valid idx hidx hact).2.2.2.2.2.2.2.2.2.2.2
      omega

private lemma applyDualUpdate_y_getD {n : ℕ} (s : EdmondsState) (δ : ℤ) {v : ℕ} (hv : v < n) :
    (applyDualUpdate n s δ).y.getD v 0 =
      let lv := s.label.getD (s.top.getD v v) 0
      if lv == 1 then s.y.getD v 0 + δ
      else if lv == 2 then s.y.getD v 0 - δ
      else s.y.getD v 0 := by
  simp only [applyDualUpdate_eq]
  exact getD_map_range n v _ 0 hv

private lemma applyDualUpdate_blossoms_getD {n : ℕ} (s : EdmondsState) (δ : ℤ) {i : ℕ}
    (hi : i < s.blossoms.length) :
    (applyDualUpdate n s δ).blossoms.getD i defaultBlossom =
      let B := s.blossoms.getD i defaultBlossom
      let bId := n + i
      if isTopBlossom n s bId then
        let lb := s.label.getD bId 0
        if lb == 1 then { B with dual := B.dual + 2 * δ }
        else if lb == 2 then { B with dual := B.dual - 2 * δ }
        else B
      else B := by
  simp only [applyDualUpdate_eq]
  exact getD_map_range s.blossoms.length i _ defaultBlossom hi

private lemma applyDualUpdate_reducedCost_same_top {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) (δ : ℤ) {u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v)
    (htop_eq : s.top.getD u u = s.top.getD v v) :
    reducedCost c (applyDualUpdate n s δ).y (applyDualUpdate n s δ).blossoms u v =
      reducedCost c s.y s.blossoms u v := by
  set T := s.top.getD u u
  have hT_top : isTopBlossom n s T = true := isTopBlossom_eq_true_iff.mpr ⟨u, hu, rfl⟩
  have hT_act : IsActiveBlossom n s.blossoms T := (h.top_inv.2.1 u hu).1
  have hT_ge : n ≤ T := by
    by_contra hlt
    push Not at hlt
    have hu_in := (h.top_inv.2.1 u hu).2
    have hv_in := (h.top_inv.2.1 v hv).2
    rw [htop_eq.symm] at hv_in
    rw [vertsOf_lt hlt, List.mem_singleton] at hu_in hv_in
    exact hne (hu_in.trans hv_in.symm)
  set idx := T - n
  have hidx_lt : idx < s.blossoms.length := by
    rcases hT_act with hlt | ⟨_, hlt, _⟩ <;> omega
  have hT_eq : T = n + idx := by omega
  have hidx_act : (s.blossoms.getD idx defaultBlossom).active = true := by
    rcases hT_act with hlt | ⟨_, _, ha⟩
    · omega
    · exact ha
  have hu_in_idx : u ∈ (s.blossoms.getD idx defaultBlossom).verts := by
    have := (h.top_inv.2.1 u hu).2
    rwa [vertsOf_ge hT_ge] at this
  have hv_in_idx : v ∈ (s.blossoms.getD idx defaultBlossom).verts := by
    have := (h.top_inv.2.1 v hv).2
    rw [htop_eq.symm, vertsOf_ge hT_ge] at this
    exact this
  -- Compute the difference in `blossomDualSum`: ONLY index `idx` changes, by `±2δ` or `0`!
  let deltaB : ℤ :=
    if s.label.getD T 0 == 1 then 2 * δ
    else if s.label.getD T 0 == 2 then -(2 * δ)
    else 0
  have hbd_diff :
      blossomDualSum (applyDualUpdate n s δ).blossoms u v =
        blossomDualSum s.blossoms u v + deltaB := by
    simp only [blossomDualSum_eq_sum]
    have hsum_idx : ∀ (L : List Blossom) (f : ℕ → Blossom) (k : ℕ),
        k ≤ L.length →
        ((List.range k).map fun i =>
          let B := f i
          if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0).sum =
        ((List.range k).map fun i =>
          let B := L.getD i defaultBlossom
          if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0).sum +
        (if idx < k then deltaB else 0) →
        True := fun _ _ _ _ _ => trivial
    -- Direct induction on `k ≤ s.blossoms.length`:
    have haux : ∀ k ≤ s.blossoms.length,
        (((List.range k).map fun i =>
          let B := (applyDualUpdate n s δ).blossoms.getD i defaultBlossom
          if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0)).sum =
        (((List.range k).map fun i =>
          let B := s.blossoms.getD i defaultBlossom
          if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0)).sum +
        (if idx < k then deltaB else 0) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih (by omega)]
        have hk_lt : k < s.blossoms.length := by omega
        rw [applyDualUpdate_blossoms_getD s δ hk_lt]
        by_cases hki : k = idx
        · rw [hki]
          have htop_k : isTopBlossom n s (n + idx) = true := hT_eq ▸ hT_top
          have hcond : ((s.blossoms.getD idx defaultBlossom).active &&
              (s.blossoms.getD idx defaultBlossom).verts.contains u &&
              (s.blossoms.getD idx defaultBlossom).verts.contains v) = true := by
            simp only [Bool.and_eq_true, List.contains_iff_mem]
            exact ⟨⟨hidx_act, hu_in_idx⟩, hv_in_idx⟩
          have hlt1 : ¬ idx < idx := Nat.lt_irrefl idx
          have hlt2 : idx < idx + 1 := Nat.lt_succ_self idx
          simp only [htop_k, ↓reduceIte, hlt1, hlt2, add_zero]
          dsimp only [deltaB]
          rw [hT_eq]
          by_cases h1 : (s.label.getD (n + idx) 0 == 1) = true
          · simp only [h1, ↓reduceIte, hcond]
            ring
          · by_cases h2 : (s.label.getD (n + idx) 0 == 2) = true
            · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hcond]
              ring
            · simp only [h1, h2, Bool.false_eq_true, hcond, ↓reduceIte]
              ring
        · have hterm_eq :
              (let B :=
                if isTopBlossom n s (n + k) = true then
                  if (s.label.getD (n + k) 0 == 1) = true then
                    { s.blossoms.getD k defaultBlossom with
                      dual := (s.blossoms.getD k defaultBlossom).dual + 2 * δ }
                  else if (s.label.getD (n + k) 0 == 2) = true then
                    { s.blossoms.getD k defaultBlossom with
                      dual := (s.blossoms.getD k defaultBlossom).dual - 2 * δ }
                  else s.blossoms.getD k defaultBlossom
                else s.blossoms.getD k defaultBlossom
              if (B.active && B.verts.contains u && B.verts.contains v) = true then B.dual else 0) =
              (if ((s.blossoms.getD k defaultBlossom).active &&
                  (s.blossoms.getD k defaultBlossom).verts.contains u &&
                  (s.blossoms.getD k defaultBlossom).verts.contains v) = true
                then (s.blossoms.getD k defaultBlossom).dual else 0) := by
            by_cases htk : isTopBlossom n s (n + k) = true
            · have hu_not : (s.blossoms.getD k defaultBlossom).verts.contains u = false := by
                rw [Bool.eq_false_iff]
                intro hmem
                have hu_in_k : u ∈ vertsOf n s.blossoms (n + k) := by
                  rw [vertsOf_ge (by omega), show n + k - n = k by omega]
                  exact List.contains_iff_mem.mp hmem
                have htu_k := h.top_inv.2.2.1 u hu (n + k) htk hu_in_k
                exact hki (by omega)
              simp only [htk, ↓reduceIte]
              by_cases h1 : (s.label.getD (n + k) 0 == 1) = true
              · simp only [h1, ↓reduceIte, hu_not, Bool.and_false, Bool.false_and,
                  Bool.false_eq_true]
              · by_cases h2 : (s.label.getD (n + k) 0 == 2) = true
                · simp only [h1, h2, ↓reduceIte, hu_not, Bool.and_false, Bool.false_and,
                    Bool.false_eq_true]
                · simp only [h1, h2]; rfl
            · simp only [htk]; rfl
          rw [hterm_eq]
          have hiff : (idx < k + 1) ↔ (idx < k) := by omega
          by_cases hlt : idx < k
          · simp only [hlt, hiff.mpr hlt, ↓reduceIte]; ring
          · simp only [hlt, mt hiff.mp hlt, ↓reduceIte]; ring
    have hmap_eq : ∀ (L : List Blossom) (f : Blossom → ℤ),
        (L.map f).sum = ((List.range L.length).map fun i => f (L.getD i defaultBlossom)).sum := by
      intro L f
      have hsub : ∀ k ≤ L.length,
          ((L.take k).map f).sum =
          ((List.range k).map fun i => f (L.getD i defaultBlossom)).sum := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append,
            List.range_succ, List.map_append, List.sum_append, ih (by omega),
            List.map_singleton, List.sum_singleton, List.map_singleton, List.sum_singleton,
            getD_eq_getElem_of_lt L k defaultBlossom (by omega)]
      simpa using hsub L.length le_rfl
    have hlen' : (applyDualUpdate n s δ).blossoms.length = s.blossoms.length := by
      simp [applyDualUpdate_eq]
    rw [hmap_eq (applyDualUpdate n s δ).blossoms, hlen', hmap_eq s.blossoms,
      haux s.blossoms.length le_rfl]
    simp only [hidx_lt, ↓reduceIte]
  rw [reducedCost_eq, reducedCost_eq, applyDualUpdate_y_getD s δ hu, applyDualUpdate_y_getD s δ hv,
    hbd_diff]
  dsimp only [deltaB]
  rw [← htop_eq]
  split_ifs <;> ring

private lemma filter_active_length_eq (L₁ L₂ : List Blossom)
    (hlen : L₁.length = L₂.length)
    (hact : ∀ i < L₁.length,
      (L₁.getD i defaultBlossom).active = (L₂.getD i defaultBlossom).active) :
    (L₁.filter fun B => B.active).length = (L₂.filter fun B => B.active).length := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a L₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b L₂ =>
      simp only [List.length_cons] at hlen
      have hab : a.active = b.active := hact 0 (by simp)
      have hrest := ih L₂ (by omega) fun i hi => hact (i + 1) (by simp; omega)
      simp only [List.filter_cons, hab]
      cases b.active <;> simp [hrest]

/-- **Dual Update Preservation & Progress**: given `computeDelta n c s = some δ` from
`computeDelta_spec`, `applyDualUpdate n s δ` preserves `EdmondsPhaseInv`, keeps
`activeBlossomCount` and `sVertCount` unchanged, bounds every dual change by `δ` / `2δ`, and
creates either a tight `S`-`Free`/`S`-`S` edge or a zero-dual top-level `T`-blossom. -/
theorem applyDualUpdate_of_computeDelta {n : ℕ} {c : ℕ → ℕ → ℤ} {W : ℤ}
    (hcsym : ∀ u < n, ∀ v < n, c u v = c v u)
    (hceven : ∀ u < n, ∀ v < n, Even (c u v))
    (hcbound : ∀ u < n, ∀ v < n, c u v ≤ 2 * W)
    {s : EdmondsState} (h : EdmondsPhaseInv n c s)
    (hnoEdge : findTightEdge n c s = none)
    (hnoBloss : findZeroTBlossom n s = none)
    (hunm : 2 ≤ unmatchedCount n s) :
    ∃ δ : ℤ, computeDelta n c s = some δ ∧ 0 < δ ∧ δ ≤ W ∧
      let s' := applyDualUpdate n s δ
      EdmondsPhaseInv n c s' ∧
      activeBlossomCount s' = activeBlossomCount s ∧
      sVertCount n s' = sVertCount n s ∧
      ((findTightEdge n c s').isSome = true ∨ (findZeroTBlossom n s').isSome = true) ∧
      s'.blossoms.length = s.blossoms.length ∧
      s'.mate = s.mate ∧
      (∀ v < n, -δ ≤ s'.y.getD v 0 - s.y.getD v 0 ∧ s'.y.getD v 0 - s.y.getD v 0 ≤ δ) ∧
      (∀ i < s.blossoms.length,
        -(2 * δ) ≤ (s'.blossoms.getD i defaultBlossom).dual -
            (s.blossoms.getD i defaultBlossom).dual ∧
        (s'.blossoms.getD i defaultBlossom).dual -
            (s.blossoms.getD i defaultBlossom).dual ≤ 2 * δ) := by
  obtain ⟨δ, hcomp, hδpos, hδW, hle_SF, hle_SS, hle_T, hatt⟩ :=
    computeDelta_spec hceven hcbound h hnoEdge hnoBloss hunm
  set s' := applyDualUpdate n s δ
  have hbloss_len' : s'.blossoms.length = s.blossoms.length := by simp [s', applyDualUpdate_eq]
  have hbloss_fields : ∀ i < s.blossoms.length,
      (s'.blossoms.getD i defaultBlossom).subs = (s.blossoms.getD i defaultBlossom).subs ∧
      (s'.blossoms.getD i defaultBlossom).edges = (s.blossoms.getD i defaultBlossom).edges ∧
      (s'.blossoms.getD i defaultBlossom).verts = (s.blossoms.getD i defaultBlossom).verts ∧
      (s'.blossoms.getD i defaultBlossom).active = (s.blossoms.getD i defaultBlossom).active := by
    intro i hi
    rw [applyDualUpdate_blossoms_getD s δ hi]
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hverts_eq : ∀ b, vertsOf n s'.blossoms b = vertsOf n s.blossoms b := by
    intro b
    by_cases hlt : b < n
    · rw [vertsOf_lt hlt, vertsOf_lt hlt]
    · rw [vertsOf_ge (by omega), vertsOf_ge (by omega)]
      by_cases hi : b - n < s.blossoms.length
      · exact (hbloss_fields (b - n) hi).2.2.1
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  have hact_iff : ∀ b, IsActiveBlossom n s'.blossoms b ↔ IsActiveBlossom n s.blossoms b := by
    intro b
    simp only [isActiveBlossom_iff]
    rw [hbloss_len']
    constructor <;> (rintro (h1 | ⟨hge, hlt, ha⟩); · exact Or.inl h1)
    · exact Or.inr ⟨hge, hlt, by rw [← (hbloss_fields (b - n) (by omega)).2.2.2]; exact ha⟩
    · exact Or.inr ⟨hge, hlt, by rw [(hbloss_fields (b - n) (by omega)).2.2.2]; exact ha⟩
  have htop_inv' : TopInv n s' := by
    refine ⟨h.base.top_inv.1, ?_, ?_, ?_⟩
    · intro v hv
      have h0 := h.base.top_inv.2.1 v hv
      exact ⟨(hact_iff _).mpr h0.1, by rw [hverts_eq]; exact h0.2⟩
    · intro v hv b htop hvb
      rw [hverts_eq] at hvb
      exact h.base.top_inv.2.2.1 v hv b htop hvb
    · intro b hb
      rw [hact_iff] at hb
      rcases h.base.top_inv.2.2.2 b hb with ⟨htop, hno⟩ | ⟨hntop, j, ⟨hjlt, hjact, hbsub⟩, huniq⟩
      · left
        refine ⟨htop, fun j hj hjact => ?_⟩
        rw [hbloss_len'] at hj
        rw [(hbloss_fields j hj).1]
        rw [(hbloss_fields j hj).2.2.2] at hjact
        exact hno j hj hjact
      · right
        refine ⟨hntop, j, ⟨by omega, by rw [(hbloss_fields j hjlt).2.2.2]; exact hjact,
          by rw [(hbloss_fields j hjlt).1]; exact hbsub⟩, ?_⟩
        intro j' ⟨hj'lt, hj'act, hbj'⟩
        rw [hbloss_len'] at hj'lt
        rw [(hbloss_fields j' hj'lt).2.2.2] at hj'act
        rw [(hbloss_fields j' hj'lt).1] at hbj'
        exact huniq j' ⟨hj'lt, hj'act, hbj'⟩
  -- For `u, v < n` with `top[u] ≠ top[v]`, `blossomDualSum` is `0` in BOTH `s` and `s'`!
  have hbd0_s' : ∀ u < n, ∀ v < n, s.top.getD u u ≠ s.top.getD v v →
      blossomDualSum s'.blossoms u v = 0 := by
    intro u hu v hv hne
    -- Mirror `blossomDualSum_eq_zero_of_top_ne`: same active sets and `verts`, so `blossomDualSum`
    -- has the exact same active containment!
    simp only [blossomDualSum_eq_sum]
    have hzero : ∀ B ∈ s'.blossoms,
        (if (B.active && B.verts.contains u && B.verts.contains v) = true
          then B.dual else 0) = 0 := by
      intro B hB
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
      have hi' : i < s.blossoms.length := by omega
      have hget := getD_eq_getElem_of_lt s'.blossoms i defaultBlossom hi
      split_ifs with hc
      · exfalso
        simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hc
        rw [← hget, (hbloss_fields i hi').2.2.2, (hbloss_fields i hi').2.2.1] at hc
        obtain ⟨T, _, hTall⟩ := active_contained_in_unique_top h.base (n + i)
          (Or.inr ⟨by omega, by omega, by simpa using hc.1.1⟩)
        have hveq : vertsOf n s.blossoms (n + i) = (s.blossoms.getD i defaultBlossom).verts := by
          rw [vertsOf_ge (by omega), show n + i - n = i by omega]
        exact hne ((hTall u (hveq ▸ hc.1.2)).trans (hTall v (hveq ▸ hc.2)).symm)
      · rfl
    generalize s'.blossoms = L at hzero ⊢
    induction L with
    | nil => rfl
    | cons B rest ih =>
      rw [List.map_cons, List.sum_cons, hzero B List.mem_cons_self, zero_add]
      exact ih fun B' hB' => hzero B' (List.mem_cons_of_mem B hB')
  have hrc_diff : ∀ u < n, ∀ v < n, s.top.getD u u ≠ s.top.getD v v →
      reducedCost c s'.y s'.blossoms u v =
        reducedCost c s.y s.blossoms u v -
          (if s.label.getD (s.top.getD u u) 0 == 1 then δ
           else if s.label.getD (s.top.getD u u) 0 == 2 then -δ else 0) -
          (if s.label.getD (s.top.getD v v) 0 == 1 then δ
           else if s.label.getD (s.top.getD v v) 0 == 2 then -δ else 0) := by
    intro u hu v hv hne
    rw [reducedCost_eq, hbd0_s' u hu v hv hne, add_zero, reducedCost_of_top_ne h.base hne,
      applyDualUpdate_y_getD s δ hu, applyDualUpdate_y_getD s δ hv]
    dsimp only
    split_ifs <;> ring
  have hrc_same : ∀ u < n, ∀ v < n, u ≠ v → s.top.getD u u = s.top.getD v v →
      reducedCost c s'.y s'.blossoms u v = reducedCost c s.y s.blossoms u v :=
    fun u hu v hv hne heq => applyDualUpdate_reducedCost_same_top h.base δ hu hv hne heq
  -- Dual feasibility in `s'`:
  have hdual_feas' : ∀ u < n, ∀ v < n, u ≠ v → 0 ≤ reducedCost c s'.y s'.blossoms u v := by
    intro u hu v hv hne
    by_cases hteq : s.top.getD u u = s.top.getD v v
    · rw [hrc_same u hu v hv hne hteq]
      exact h.base.dual_feas u hu v hv hne
    · rw [hrc_diff u hu v hv hteq]
      have hge0 := h.base.dual_feas u hu v hv hne
      rw [reducedCost_of_top_ne h.base hteq] at hge0
      rw [reducedCost_of_top_ne h.base hteq]
      obtain ⟨depth, hdepth⟩ := h.forest
      have hlu_cases := (hdepth (s.top.getD u u) (isTopBlossom_eq_true_iff.mpr ⟨u, hu, rfl⟩)).1
      have hlv_cases := (hdepth (s.top.getD v v) (isTopBlossom_eq_true_iff.mpr ⟨v, hv, rfl⟩)).1
      rcases hlu_cases with hu0 | hu1 | hu2 <;> rcases hlv_cases with hv0 | hv1 | hv2
      · simp only [hu0, hv0, show (0 == 1) = false by rfl, show (0 == 2) = false by rfl,
          Bool.false_eq_true, ↓reduceIte, sub_zero]
        exact hge0
      · simp only [hu0, hv1, show (0 == 1) = false by rfl, show (0 == 2) = false by rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        have := hle_SF v hv u hu (Ne.symm hteq) hv1 hu0
        rw [hcsym v hv u hu] at this
        linarith
      · simp only [hu0, hv2, show (0 == 1) = false by rfl, show (0 == 2) = false by rfl,
          show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp only [hu1, hv0, show (0 == 1) = false by rfl, show (0 == 2) = false by rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        have := hle_SF u hu v hv hteq hu1 hv0
        linarith
      · simp only [hu1, hv1, beq_self_eq_true, ↓reduceIte]
        have := hle_SS u hu v hv hteq hu1 hv1
        linarith
      · simp only [hu1, hv2, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte]
        linarith
      · simp only [hu2, hv0, show (0 == 1) = false by rfl, show (0 == 2) = false by rfl,
          show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp only [hu2, hv1, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte]
        linarith
      · simp only [hu2, hv2, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte]
        linarith
  -- Tightness of any edge `(u, v)` that is tight in `s` and either inside one top blossom OR
  -- between `S`-`T` or `Free`-`Free`!
  have htight_ST : ∀ u < n, ∀ v < n, reducedCost c s.y s.blossoms u v = 0 →
      ((s.top.getD u u = s.top.getD v v ∧ u ≠ v) ∨
       (s.top.getD u u ≠ s.top.getD v v ∧
         ((s.label.getD (s.top.getD u u) 0 = 1 ∧ s.label.getD (s.top.getD v v) 0 = 2) ∨
          (s.label.getD (s.top.getD u u) 0 = 2 ∧ s.label.getD (s.top.getD v v) 0 = 1) ∨
          (s.label.getD (s.top.getD u u) 0 = 0 ∧ s.label.getD (s.top.getD v v) 0 = 0)))) →
      reducedCost c s'.y s'.blossoms u v = 0 := by
    intro u hu v hv hrc hcase
    rcases hcase with ⟨hteq, hne⟩ | ⟨htne, hlbls⟩
    · rw [hrc_same u hu v hv hne hteq, hrc]
    · rw [hrc_diff u hu v hv htne, hrc]
      rcases hlbls with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, beq_self_eq_true, show (2 == 1) = false by rfl, Bool.false_eq_true,
          ↓reduceIte]; ring
      · simp only [h1, h2, beq_self_eq_true, show (2 == 1) = false by rfl, Bool.false_eq_true,
          ↓reduceIte]; ring
      · simp only [h1, h2, show (0 == 1) = false by rfl, show (0 == 2) = false by rfl,
          Bool.false_eq_true, ↓reduceIte]; ring
  have hmate_tight' : ∀ u < n, ∀ v, s.mate.getD u none = some v →
      reducedCost c s'.y s'.blossoms u v = 0 := by
    intro u hu v hmu
    have hv := h.base.mate_ok.2 u hu v hmu
    have hrc := h.base.mate_tight u hu v hmu
    by_cases hteq : s.top.getD u u = s.top.getD v v
    · exact htight_ST u hu v hv.1 hrc (Or.inl ⟨hteq, hv.2.1.symm⟩)
    · apply htight_ST u hu v hv.1 hrc (Or.inr ⟨hteq, ?_⟩)
      obtain ⟨depth, hdepth⟩ := h.forest
      have htu : isTopBlossom n s (s.top.getD u u) = true :=
        isTopBlossom_eq_true_iff.mpr ⟨u, hu, rfl⟩
      have htv : isTopBlossom n s (s.top.getD v v) = true :=
        isTopBlossom_eq_true_iff.mpr ⟨v, hv.1, rfl⟩
      have hfu := hdepth (s.top.getD u u) htu
      have hfv := hdepth (s.top.getD v v) htv
      -- Show `(u, v)` is matched across top blossoms, so both are `Free` or one is `S` and one `T`!
      have hunique_out : ∀ a < n, ∀ b < n, s.mate.getD a none = some b →
          s.top.getD a a ≠ s.top.getD b b →
          ∀ x w, x ∈ vertsOf n s.blossoms (s.top.getD a a) → s.mate.getD x none = some w →
            s.top.getD w w ≠ s.top.getD a a → x = a ∧ w = b := by
        intro a ha b hb hma hab x w hxin hmx hwx
        have hact := (h.base.top_inv.2.1 a ha).1
        obtain ⟨base, _, _, hbase_in⟩ := blossom_near_perfect h.base (s.top.getD a a) hact
        have hab_eq : a = base := by
          by_contra hne'
          obtain ⟨z, hzin, hm⟩ := hbase_in a (h.base.top_inv.2.1 a ha).2 hne'
          have hzb : z = b := Option.some.inj (hm.symm.trans hma)
          exact hab (h.base.top_inv.2.2.1 b hb _ (isTopBlossom_eq_true_iff.mpr ⟨a, ha, rfl⟩)
            (hzb ▸ hzin)).symm
        have hxb_eq : x = base := by
          by_contra hne'
          obtain ⟨z, hzin, hm⟩ := hbase_in x hxin hne'
          have hzw : z = w := Option.some.inj (hm.symm.trans hmx)
          have hxlt := (active_verts_props h.base _ hact).2.1 x hxin
          have hwlt := (h.base.mate_ok.2 x hxlt w hmx).1
          exact hwx (h.base.top_inv.2.2.1 w hwlt _ (isTopBlossom_eq_true_iff.mpr ⟨a, ha, rfl⟩)
            (hzw ▸ hzin))
        have hxa : x = a := hxb_eq.trans hab_eq.symm
        exact ⟨hxa, Option.some.inj (hmx.symm.trans (hxa ▸ hma))⟩
      rcases hfu.1 with hu0 | hu1 | hu2
      · obtain ⟨_, x, w, hxin, hmx, hwx, hlw0⟩ := hfu.2.1 hu0
        obtain ⟨_, rfl⟩ := hunique_out u hu v hv.1 hmu hteq x w hxin hmx hwx
        exact Or.inr (Or.inr ⟨hu0, hlw0⟩)
      · rcases hfu.2.2.1 hu1 with ⟨_, base, hbin, hbm⟩ | ⟨p, q, _, hp, hq, hpne, hpl2, _, hpm⟩
        · exfalso
          have hact := (h.base.top_inv.2.1 u hu).1
          obtain ⟨base0, _, _, hbase_in⟩ := blossom_near_perfect h.base (s.top.getD u u) hact
          have h1 : base = base0 := by
            by_contra hne'
            obtain ⟨_, _, hm⟩ := hbase_in base hbin hne'
            rw [hbm] at hm; cases hm
          have h2 : u = base0 := by
            by_contra hne'
            obtain ⟨z, hzin, hm⟩ := hbase_in u (h.base.top_inv.2.1 u hu).2 hne'
            have hzv : z = v := Option.some.inj (hm.symm.trans hmu)
            exact hteq (h.base.top_inv.2.2.1 v hv.1 _ htu (hzv ▸ hzin)).symm
          rw [← h1] at h2
          rw [h2, hbm] at hmu; cases hmu
        · have hqp := (h.base.mate_ok.2 p hp q hpm).2.2
          obtain ⟨_, rfl⟩ := hunique_out u hu v hv.1 hmu hteq q p hq hqp hpne
          exact Or.inl ⟨hu1, hpl2⟩
      · obtain ⟨_, x, w, hxin, hmx, hwx, hlw1, _⟩ := hfu.2.2.2 hu2
        obtain ⟨_, rfl⟩ := hunique_out u hu v hv.1 hmu hteq x w hxin hmx hwx
        exact Or.inr (Or.inl ⟨hu2, hlw1⟩)
  -- Blossom validity in `s'`:
  have hbloss_valid' : ∀ i < s'.blossoms.length,
      (s'.blossoms.getD i defaultBlossom).active = true → BlossomValid n c s' i := by
    intro i hi hact
    rw [hbloss_len'] at hi
    have hact_s : (s.blossoms.getD i defaultBlossom).active = true := by
      rwa [← (hbloss_fields i hi).2.2.2]
    have hbv := h.base.bloss_valid i hi hact_s
    simp only [blossomValid_iff] at hbv ⊢
    rw [(hbloss_fields i hi).1, (hbloss_fields i hi).2.1, (hbloss_fields i hi).2.2.1]
    refine ⟨hbv.1, hbv.2.1, hbv.2.2.1, hbv.2.2.2.1, ?_, ?_, hbv.2.2.2.2.2.2.1, ?_, ?_,
      hbv.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
    · intro b hb
      have h0 := hbv.2.2.2.2.1 b hb
      exact ⟨h0.1, (hact_iff b).mpr h0.2⟩
    · exact hbv.2.2.2.2.2.1.imp fun hd x h1 h2 => hd x (by rwa [← hverts_eq]) (by rwa [← hverts_eq])
    · intro x
      rw [hbv.2.2.2.2.2.2.2.1 x]
      simp only [hverts_eq]
    · intro m hm
      have h0 := hbv.2.2.2.2.2.2.2.2.1 m hm
      generalize he : (s.blossoms.getD i defaultBlossom).edges.getD m (0, 0) = pq at h0 ⊢
      rcases pq with ⟨p, q⟩
      rw [hverts_eq, hverts_eq]
      refine ⟨h0.1, h0.2.1, ?_⟩
      -- Both `p` and `q` belong to active blossom `n + i`, so they lie in the SAME top blossom!
      have hi_act : IsActiveBlossom n s.blossoms (n + i) :=
        Or.inr ⟨by omega, by omega, by simpa using hact_s⟩
      obtain ⟨T, _, hTall⟩ := active_contained_in_unique_top h.base (n + i) hi_act
      have hp_in : p ∈ vertsOf n s.blossoms (n + i) := by
        rw [vertsOf_ge (by omega), show n + i - n = i by omega]
        exact (hbv.2.2.2.2.2.2.2.1 p).mpr ⟨_, by
          rw [getD_eq_getElem_of_lt _ m _ hm]; exact List.getElem_mem hm, h0.1⟩
      have hq_in : q ∈ vertsOf n s.blossoms (n + i) := by
        rw [vertsOf_ge (by omega), show n + i - n = i by omega]
        have hm' : (m + 1) % (s.blossoms.getD i defaultBlossom).subs.length <
            (s.blossoms.getD i defaultBlossom).subs.length := Nat.mod_lt _ (by omega)
        exact (hbv.2.2.2.2.2.2.2.1 q).mpr ⟨_, by
          rw [getD_eq_getElem_of_lt _ _ _ hm']; exact List.getElem_mem hm', h0.2.1⟩
      have hpn := (active_verts_props h.base (n + i) hi_act).2.1 p hp_in
      have hqn := (active_verts_props h.base (n + i) hi_act).2.1 q hq_in
      have hne_pq : p ≠ q := by
        intro hEq; subst hEq
        have hlen := hbv.1
        have hm1_ne : m ≠ (m + 1) % (s.blossoms.getD i defaultBlossom).subs.length := by
          by_cases hlast : m + 1 = (s.blossoms.getD i defaultBlossom).subs.length
          · rw [hlast, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hm' : (m + 1) % (s.blossoms.getD i defaultBlossom).subs.length <
            (s.blossoms.getD i defaultBlossom).subs.length := Nat.mod_lt _ (by omega)
        have h1 := h0.1
        have h2 := h0.2.1
        rw [getD_eq_getElem_of_lt _ m _ hm] at h1
        rw [getD_eq_getElem_of_lt _ _ _ hm'] at h2
        rcases lt_or_gt_of_ne hm1_ne with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hbv.2.2.2.2.2.1 m _ hm hm' hlt) p h1 h2
        · exact (List.pairwise_iff_getElem.mp hbv.2.2.2.2.2.1 _ m hm' hm hgt) p h2 h1
      rw [hrc_same p hpn q hqn hne_pq ((hTall p hp_in).trans (hTall q hq_in).symm), h0.2.2]
    · rw [applyDualUpdate_blossoms_getD s δ hi]
      have hge0 := hbv.2.2.2.2.2.2.2.2.2.2.1
      dsimp only
      split_ifs with ht h1 h2
      · linarith
      · have hle := hle_T i hi ht (beq_iff_eq.mp h2)
        linarith
      · exact hge0
      · exact hge0
    · rw [applyDualUpdate_blossoms_getD s δ hi]
      obtain ⟨k, hk⟩ := hbv.2.2.2.2.2.2.2.2.2.2.2
      dsimp only
      split_ifs with ht h1 h2
      · exact ⟨k + δ, by linarith⟩
      · exact ⟨k - δ, by linarith⟩
      · exact ⟨k, hk⟩
      · exact ⟨k, hk⟩
  -- Unmatched `y ≥ 0` and parity: every unmatched vertex is in `S`, so shifts by `+δ`!
  have hunm_S : ∀ u < n, s.mate.getD u none = none → s.label.getD (s.top.getD u u) 0 = 1 := by
    intro u hu hmu
    obtain ⟨depth, hdepth⟩ := h.forest
    have htu : isTopBlossom n s (s.top.getD u u) = true :=
      isTopBlossom_eq_true_iff.mpr ⟨u, hu, rfl⟩
    have hfu := hdepth (s.top.getD u u) htu
    have hact := (h.base.top_inv.2.1 u hu).1
    obtain ⟨base, _, _, hbase_in⟩ := blossom_near_perfect h.base (s.top.getD u u) hact
    have hub : u = base := by
      by_contra hne'
      obtain ⟨_, _, hm⟩ := hbase_in u (h.base.top_inv.2.1 u hu).2 hne'
      rw [hmu] at hm; cases hm
    rcases hfu.1 with h0 | h1 | h2
    · exfalso
      obtain ⟨_, x, w, hxin, hmx, hwx, _⟩ := hfu.2.1 h0
      have hxb : x = base := by
        by_contra hne'
        obtain ⟨z, hzin, hm⟩ := hbase_in x hxin hne'
        have hzw : z = w := Option.some.inj (hm.symm.trans hmx)
        have hxlt := (active_verts_props h.base _ hact).2.1 x hxin
        have hwlt := (h.base.mate_ok.2 x hxlt w hmx).1
        exact hwx (h.base.top_inv.2.2.1 w hwlt _ htu (hzw ▸ hzin))
      rw [← hub] at hxb; rw [hxb, hmu] at hmx; cases hmx
    · exact h1
    · exfalso
      obtain ⟨_, x, w, hxin, hmx, hwx, _, _⟩ := hfu.2.2.2 h2
      have hxb : x = base := by
        by_contra hne'
        obtain ⟨z, hzin, hm⟩ := hbase_in x hxin hne'
        have hzw : z = w := Option.some.inj (hm.symm.trans hmx)
        have hxlt := (active_verts_props h.base _ hact).2.1 x hxin
        have hwlt := (h.base.mate_ok.2 x hxlt w hmx).1
        exact hwx (h.base.top_inv.2.2.1 w hwlt _ htu (hzw ▸ hzin))
      rw [← hub] at hxb; rw [hxb, hmu] at hmx; cases hmx
  have hbase' : EdmondsBaseInv n c s' :=
    { mate_ok := h.base.mate_ok
      y_len := by simp [s', applyDualUpdate_eq]
      lbl_len := by rw [hbloss_len']; exact h.base.lbl_len
      te_len := by rw [hbloss_len']; exact h.base.te_len
      bloss_valid := hbloss_valid'
      top_inv := htop_inv'
      dual_feas := hdual_feas'
      mate_tight := hmate_tight'
      unmatched_y_nonneg := fun u hu hmu => by
        rw [applyDualUpdate_y_getD s δ hu]
        simp only [hunm_S u hu hmu, beq_self_eq_true, ↓reduceIte]
        have := h.base.unmatched_y_nonneg u hu hmu
        linarith
      unmatched_parity := fun u hu v hv hmu hmv => by
        rw [applyDualUpdate_y_getD s δ hu, applyDualUpdate_y_getD s δ hv]
        simp only [hunm_S u hu hmu, hunm_S v hv hmv, beq_self_eq_true, ↓reduceIte]
        have := h.base.unmatched_parity u hu v hv hmu hmv
        simpa [add_sub_add_right_eq_sub] using this }
  -- Phase invariant in `s'`:
  have hphase' : EdmondsPhaseInv n c s' := by
    obtain ⟨depth, hdepth⟩ := h.forest
    refine ⟨hbase', h.not_aug, ?_, ⟨depth, ?_⟩⟩
    · intro u hu v hv hlu hlv
      have hlu_s : s.label.getD (s.top.getD u u) 0 = 1 ∨ s.label.getD (s.top.getD u u) 0 = 2 := hlu
      have hlv_s : s.label.getD (s.top.getD v v) 0 = 1 ∨ s.label.getD (s.top.getD v v) 0 = 2 := hlv
      rw [applyDualUpdate_y_getD s δ hu, applyDualUpdate_y_getD s δ hv]
      dsimp only
      obtain ⟨k, hk⟩ := h.st_parity u hu v hv hlu_s hlv_s
      rcases hlu_s with hu1 | hu2 <;> rcases hlv_s with hv1 | hv2
      · simp only [hu1, hv1, beq_self_eq_true, ↓reduceIte]; exact ⟨k, by linarith⟩
      · simp only [hu1, hv2, beq_self_eq_true, ↓reduceIte, show (2 == 1) = false by rfl,
          Bool.false_eq_true]
        exact ⟨k + δ, by linarith⟩
      · simp only [hu2, hv1, beq_self_eq_true, ↓reduceIte, show (2 == 1) = false by rfl,
          Bool.false_eq_true]
        exact ⟨k - δ, by linarith⟩
      · simp only [hu2, hv2, beq_self_eq_true, ↓reduceIte, show (2 == 1) = false by rfl,
          Bool.false_eq_true]
        exact ⟨k, by linarith⟩
    · intro b htop
      have htop_s : isTopBlossom n s b = true := htop
      have hf := hdepth b htop_s
      refine ⟨hf.1, ?_, ?_, ?_⟩
      · intro hl0
        obtain ⟨hte, x, w, hxin, hxm, hwne, hwl0⟩ := hf.2.1 hl0
        exact ⟨hte, x, w, by rw [hverts_eq]; exact hxin, hxm, hwne, hwl0⟩
      · intro hl1
        rcases hf.2.2.1 hl1 with ⟨hte, base, hbin, hbm⟩ |
            ⟨p, q, hte, hp, hq, hpne, hpl2, hdp, hpm⟩
        · exact Or.inl ⟨hte, base, by rw [hverts_eq]; exact hbin, hbm⟩
        · exact Or.inr ⟨p, q, hte, hp, by rw [hverts_eq]; exact hq, hpne, hpl2, hdp, hpm⟩
      · intro hl2
        obtain ⟨⟨p, q, hte, hp, hq, hpne, hpl1, hdp, hrcpq⟩,
            ⟨x, w, hxin, hxm, hwne, hwl1, htew⟩⟩ := hf.2.2.2 hl2
        have hqn : q < n := by
          obtain ⟨v₀, hv₀n, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp htop_s
          exact (active_verts_props h.base b (hv₀eq ▸ (h.base.top_inv.2.1 v₀ hv₀n).1)).2.1 q hq
        have hqt : s.top.getD q q = b := h.base.top_inv.2.2.1 q hqn b htop_s hq
        have hrc' : reducedCost c s'.y s'.blossoms p q = 0 :=
          htight_ST p hp q hqn hrcpq (Or.inr ⟨by rwa [hqt], Or.inl ⟨hpl1, by rwa [hqt]⟩⟩)
        exact ⟨⟨p, q, hte, hp, by rw [hverts_eq]; exact hq, hpne, hpl1, hdp, hrc'⟩,
          ⟨x, w, by rw [hverts_eq]; exact hxin, hxm, hwne, hwl1, htew⟩⟩
  -- `activeBlossomCount` unchanged:
  have hact_cnt : activeBlossomCount s' = activeBlossomCount s :=
    filter_active_length_eq s'.blossoms s.blossoms hbloss_len' fun i hi =>
      (hbloss_fields i (by omega)).2.2.2
  -- Progress: attainment witnesses `findTightEdge` or `findZeroTBlossom` in `s'`!
  have hprog : (findTightEdge n c s').isSome = true ∨ (findZeroTBlossom n s').isSome = true := by
    have hs'_top : s'.top = s.top := rfl
    have hs'_lbl : s'.label = s.label := rfl
    rcases hatt with ⟨u, hu, v, hv, hne, hlu, hlv, hrc⟩ |
        ⟨u, hu, v, hv, hne, hlu, hlv, hrc⟩ | ⟨idx, hidx, htop, hlbl, hdual⟩
    · left
      refine findTightEdge_isSome_of_witness (s := s') hu hv
        (by rw [hs'_top]; exact hne) (by rw [hs'_lbl, hs'_top]; exact hlu)
        (by rw [hs'_lbl, hs'_top]; exact Or.inl hlv) ?_
      rw [applyDualUpdate_y_getD s δ hu, applyDualUpdate_y_getD s δ hv]
      dsimp only
      simp only [hlu, hlv, beq_self_eq_true, ↓reduceIte, show (0 == 1) = false by rfl,
        show (0 == 2) = false by rfl, Bool.false_eq_true]
      linarith
    · left
      refine findTightEdge_isSome_of_witness (s := s') hu hv
        (by rw [hs'_top]; exact hne) (by rw [hs'_lbl, hs'_top]; exact hlu)
        (by rw [hs'_lbl, hs'_top]; exact Or.inr hlv) ?_
      rw [applyDualUpdate_y_getD s δ hu, applyDualUpdate_y_getD s δ hv]
      dsimp only
      simp only [hlu, hlv, beq_self_eq_true, ↓reduceIte]
      linarith
    · right
      refine findZeroTBlossom_isSome_of_witness (s := s') (by rw [hbloss_len']; exact hidx)
        (by simp only [isTopBlossom_eq]; rw [hs'_top]; exact htop)
        (by rw [hs'_lbl]; exact hlbl) ?_
      rw [applyDualUpdate_blossoms_getD s δ hidx]
      dsimp only
      simp only [htop, hlbl, ↓reduceIte, show (2 == 1) = false by rfl, Bool.false_eq_true,
        beq_self_eq_true]
      linarith
  refine ⟨δ, hcomp, hδpos, hδW, hphase', hact_cnt, rfl, hprog, hbloss_len', rfl, ?_, ?_⟩
  · intro v hv
    rw [applyDualUpdate_y_getD s δ hv]
    dsimp only
    split_ifs <;> constructor <;> linarith
  · intro i hi
    rw [applyDualUpdate_blossoms_getD s δ hi]
    dsimp only
    split_ifs <;> constructor <;> linarith


end Papers.arxiv_2311_17010
