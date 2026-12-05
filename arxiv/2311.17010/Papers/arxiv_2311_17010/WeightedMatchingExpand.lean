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

public import Papers.arxiv_2311_17010.WeightedMatchingShrink
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Edmonds' Weighted Matching: Blossom Expansion (`expandStep`)

Preservation of `EdmondsPhaseInv`, decrease of `activeBlossomCount` by `1`, and monotonicity of
`sVertCount` under `expandStep` on a top-level `T`-blossom with `dual = 0`.

## Main results

* `Papers.arxiv_2311_17010.findSubIdx_spec`: specification of `findSubIdx`.
* `Papers.arxiv_2311_17010.expandStep_preserves`: `expandStep` preserves `EdmondsPhaseInv`,
  decreases `activeBlossomCount` by `1`, and preserves `sVertCount` monotonically.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Loop Invariants for `expandStep` -/

/-- Loop characterization for the even-index backward walk in `expandStep`. -/
private lemma expand_even_foldl (B : Blossom) (t N : ℕ)
    (hnd : B.subs.Nodup) (ht : 2 * t < B.subs.length)
    (hsub_lt : ∀ b ∈ B.subs, b < N)
    (lbl1 : List ℕ) (te1 : List (Option (ℕ × ℕ)))
    (hl1 : lbl1.length = N) (ht1 : te1.length = N) :
    let res := (List.range t).foldl
      (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
        let r := t - step
        let sS := B.subs.getD (2 * r - 1) 0
        let sT := B.subs.getD (2 * r - 2) 0
        let (a, b) := B.edges.getD (2 * r - 1) (0, 0)
        let (c', d') := B.edges.getD (2 * r - 2) (0, 0)
        (((acc.1.set sS 1).set sT 2),
          ((acc.2.set sS (some (b, a))).set sT (some (d', c')))))
      (lbl1, te1)
    res.1.length = N ∧ res.2.length = N ∧
    (∀ r, 1 ≤ r → r ≤ t →
      let sS := B.subs.getD (2 * r - 1) 0
      let sT := B.subs.getD (2 * r - 2) 0
      let e1 := B.edges.getD (2 * r - 1) (0, 0)
      let e2 := B.edges.getD (2 * r - 2) (0, 0)
      res.1.getD sS 0 = 1 ∧ res.2.getD sS none = some (e1.2, e1.1) ∧
      res.1.getD sT 0 = 2 ∧ res.2.getD sT none = some (e2.2, e2.1)) ∧
    (∀ x, (∀ m < 2 * t, x ≠ B.subs.getD m 0) →
      res.1.getD x 0 = lbl1.getD x 0 ∧ res.2.getD x none = te1.getD x none) := by
  have hsub_inj : ∀ i j, i < B.subs.length → j < B.subs.length →
      B.subs.getD i 0 = B.subs.getD j 0 → i = j := by
    intro i j hi hj heq
    rw [getD_eq_getElem_of_lt _ i 0 hi, getD_eq_getElem_of_lt _ j 0 hj] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  have haux : ∀ m ≤ t,
      let res := (List.range m).foldl
        (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
          let r := t - step
          let sS := B.subs.getD (2 * r - 1) 0
          let sT := B.subs.getD (2 * r - 2) 0
          let (a, b) := B.edges.getD (2 * r - 1) (0, 0)
          let (c', d') := B.edges.getD (2 * r - 2) (0, 0)
          (((acc.1.set sS 1).set sT 2),
            ((acc.2.set sS (some (b, a))).set sT (some (d', c')))))
        (lbl1, te1)
      res.1.length = N ∧ res.2.length = N ∧
      (∀ r, t - m < r → r ≤ t →
        let sS := B.subs.getD (2 * r - 1) 0
        let sT := B.subs.getD (2 * r - 2) 0
        let e1 := B.edges.getD (2 * r - 1) (0, 0)
        let e2 := B.edges.getD (2 * r - 2) (0, 0)
        res.1.getD sS 0 = 1 ∧ res.2.getD sS none = some (e1.2, e1.1) ∧
        res.1.getD sT 0 = 2 ∧ res.2.getD sT none = some (e2.2, e2.1)) ∧
      (∀ x, (∀ r, t - m < r → r ≤ t →
          x ≠ B.subs.getD (2 * r - 1) 0 ∧ x ≠ B.subs.getD (2 * r - 2) 0) →
        res.1.getD x 0 = lbl1.getD x 0 ∧ res.2.getD x none = te1.getD x none) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨hl1, ht1, fun _ h1 h2 => by omega, fun _ _ => ⟨rfl, rfl⟩⟩
    | succ m ih =>
      obtain ⟨hll, htl, hset, hkeep⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl
        (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
          let r := t - step
          let sS := B.subs.getD (2 * r - 1) 0
          let sT := B.subs.getD (2 * r - 2) 0
          let (a, b) := B.edges.getD (2 * r - 1) (0, 0)
          let (c', d') := B.edges.getD (2 * r - 2) (0, 0)
          (((acc.1.set sS 1).set sT 2),
            ((acc.2.set sS (some (b, a))).set sT (some (d', c')))))
        (lbl1, te1)
      set r0 := t - m
      set sS0 := B.subs.getD (2 * r0 - 1) 0
      set sT0 := B.subs.getD (2 * r0 - 2) 0
      have hsS0_lt : sS0 < N := hsub_lt _ (by
        dsimp only [sS0]; rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _)
      have hsT0_lt : sT0 < N := hsub_lt _ (by
        dsimp only [sT0]; rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _)
      have hne_ST : sT0 ≠ sS0 := fun heq => by
        have := hsub_inj (2 * r0 - 2) (2 * r0 - 1) (by omega) (by omega) heq; omega
      refine ⟨by simp [hll], by simp [htl], ?_, ?_⟩
      · intro r hr1 hr2
        by_cases hreq : r = r0
        · subst hreq
          dsimp only
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [getD_set_ne _ _ _ hne_ST, getD_set_eq _ _ _ _ (by omega)]
          · rw [getD_set_ne _ _ _ hne_ST, getD_set_eq _ _ _ _ (by omega)]
          · exact getD_set_eq _ _ _ _ (by simp [hll]; omega)
          · exact getD_set_eq _ _ _ _ (by simp [htl]; omega)
        · have hr_gt : t - m < r := by omega
          have hne1 : sS0 ≠ B.subs.getD (2 * r - 1) 0 := fun heq => by
            have := hsub_inj (2 * r0 - 1) (2 * r - 1) (by omega) (by omega) heq; omega
          have hne2 : sT0 ≠ B.subs.getD (2 * r - 1) 0 := fun heq => by
            have := hsub_inj (2 * r0 - 2) (2 * r - 1) (by omega) (by omega) heq; omega
          have hne3 : sS0 ≠ B.subs.getD (2 * r - 2) 0 := fun heq => by
            have := hsub_inj (2 * r0 - 1) (2 * r - 2) (by omega) (by omega) heq; omega
          have hne4 : sT0 ≠ B.subs.getD (2 * r - 2) 0 := fun heq => by
            have := hsub_inj (2 * r0 - 2) (2 * r - 2) (by omega) (by omega) heq; omega
          have hp := hset r hr_gt hr2
          dsimp only at hp ⊢
          rw [getD_set_ne _ _ _ hne2, getD_set_ne _ _ _ hne1,
            getD_set_ne _ _ _ hne2, getD_set_ne _ _ _ hne1,
            getD_set_ne _ _ _ hne4, getD_set_ne _ _ _ hne3,
            getD_set_ne _ _ _ hne4, getD_set_ne _ _ _ hne3]
          exact hp
      · intro x hx
        have hx0 := hx r0 (by omega) (by omega)
        dsimp only
        rw [getD_set_ne _ _ _ (Ne.symm hx0.2), getD_set_ne _ _ _ (Ne.symm hx0.1),
          getD_set_ne _ _ _ (Ne.symm hx0.2), getD_set_ne _ _ _ (Ne.symm hx0.1)]
        exact hkeep x fun r hr1 hr2 => hx r (by omega) hr2
  obtain ⟨h1, h2, h3, h4⟩ := haux t le_rfl
  refine ⟨h1, h2, fun r hr1 hr2 => h3 r (by omega) hr2, fun x hx => h4 x fun r hr1 hr2 => ?_⟩
  exact ⟨hx (2 * r - 1) (by omega), hx (2 * r - 2) (by omega)⟩

/-- Loop characterization for the odd-index forward walk in `expandStep`. -/
private lemma expand_odd_foldl (B : Blossom) (t k N : ℕ)
    (hnd : B.subs.Nodup) (hL : B.subs.length = 2 * k + 1) (htk : t < k)
    (hsub_lt : ∀ b ∈ B.subs, b < N)
    (lbl1 : List ℕ) (te1 : List (Option (ℕ × ℕ)))
    (hl1 : lbl1.length = N) (ht1 : te1.length = N) :
    let L := B.subs.length
    let steps := k - t
    let res := (List.range steps).foldl
      (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
        let r := t + step
        let sS := B.subs.getD (2 * r + 2) 0
        let sT := B.subs.getD ((2 * r + 3) % L) 0
        let (a, b) := B.edges.getD (2 * r + 1) (0, 0)
        let (c', d') := B.edges.getD (2 * r + 2) (0, 0)
        (((acc.1.set sS 1).set sT 2),
          ((acc.2.set sS (some (a, b))).set sT (some (c', d')))))
      (lbl1, te1)
    res.1.length = N ∧ res.2.length = N ∧
    (∀ r, t ≤ r → r < k →
      let sS := B.subs.getD (2 * r + 2) 0
      let sT := B.subs.getD ((2 * r + 3) % L) 0
      let e1 := B.edges.getD (2 * r + 1) (0, 0)
      let e2 := B.edges.getD (2 * r + 2) (0, 0)
      res.1.getD sS 0 = 1 ∧ res.2.getD sS none = some e1 ∧
      res.1.getD sT 0 = 2 ∧ res.2.getD sT none = some e2) ∧
    (∀ x, (∀ r, t ≤ r → r < k →
        x ≠ B.subs.getD (2 * r + 2) 0 ∧ x ≠ B.subs.getD ((2 * r + 3) % L) 0) →
      res.1.getD x 0 = lbl1.getD x 0 ∧ res.2.getD x none = te1.getD x none) := by
  have hsub_inj : ∀ i j, i < B.subs.length → j < B.subs.length →
      B.subs.getD i 0 = B.subs.getD j 0 → i = j := by
    intro i j hi hj heq
    rw [getD_eq_getElem_of_lt _ i 0 hi, getD_eq_getElem_of_lt _ j 0 hj] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  set L := B.subs.length
  have hmod_lt : ∀ r, (2 * r + 3) % L < L := fun r => Nat.mod_lt _ (by omega)
  have hmod_val : ∀ r < k, (2 * r + 3) % L = if r + 1 = k then 0 else 2 * r + 3 := by
    intro r hr
    by_cases hlast : r + 1 = k
    · simp only [hlast, ↓reduceIte]
      rw [show 2 * r + 3 = L by omega, Nat.mod_self]
    · simp only [hlast, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
  have haux : ∀ m ≤ k - t,
      let res := (List.range m).foldl
        (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
          let r := t + step
          let sS := B.subs.getD (2 * r + 2) 0
          let sT := B.subs.getD ((2 * r + 3) % L) 0
          let (a, b) := B.edges.getD (2 * r + 1) (0, 0)
          let (c', d') := B.edges.getD (2 * r + 2) (0, 0)
          (((acc.1.set sS 1).set sT 2),
            ((acc.2.set sS (some (a, b))).set sT (some (c', d')))))
        (lbl1, te1)
      res.1.length = N ∧ res.2.length = N ∧
      (∀ r, t ≤ r → r < t + m →
        let sS := B.subs.getD (2 * r + 2) 0
        let sT := B.subs.getD ((2 * r + 3) % L) 0
        let e1 := B.edges.getD (2 * r + 1) (0, 0)
        let e2 := B.edges.getD (2 * r + 2) (0, 0)
        res.1.getD sS 0 = 1 ∧ res.2.getD sS none = some e1 ∧
        res.1.getD sT 0 = 2 ∧ res.2.getD sT none = some e2) ∧
      (∀ x, (∀ r, t ≤ r → r < t + m →
          x ≠ B.subs.getD (2 * r + 2) 0 ∧ x ≠ B.subs.getD ((2 * r + 3) % L) 0) →
        res.1.getD x 0 = lbl1.getD x 0 ∧ res.2.getD x none = te1.getD x none) := by
    intro m hm
    induction m with
    | zero => exact ⟨hl1, ht1, fun _ h1 h2 => by omega, fun _ _ => ⟨rfl, rfl⟩⟩
    | succ m ih =>
      obtain ⟨hll, htl, hset, hkeep⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl
        (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
          let r := t + step
          let sS := B.subs.getD (2 * r + 2) 0
          let sT := B.subs.getD ((2 * r + 3) % L) 0
          let (a, b) := B.edges.getD (2 * r + 1) (0, 0)
          let (c', d') := B.edges.getD (2 * r + 2) (0, 0)
          (((acc.1.set sS 1).set sT 2),
            ((acc.2.set sS (some (a, b))).set sT (some (c', d')))))
        (lbl1, te1)
      set r0 := t + m
      set sS0 := B.subs.getD (2 * r0 + 2) 0
      set sT0 := B.subs.getD ((2 * r0 + 3) % L) 0
      have hr0_lt : r0 < k := by omega
      have hsS0_lt : sS0 < N := hsub_lt _ (by
        dsimp only [sS0]; rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _)
      have hsT0_lt : sT0 < N := hsub_lt _ (by
        dsimp only [sT0]; rw [getD_eq_getElem_of_lt _ _ 0 (hmod_lt r0)]; exact List.getElem_mem _)
      have hne_ST : sT0 ≠ sS0 := fun heq => by
        have hidx := hsub_inj ((2 * r0 + 3) % L) (2 * r0 + 2) (hmod_lt r0) (by omega) heq
        rw [hmod_val r0 hr0_lt] at hidx
        split_ifs at hidx; omega
      refine ⟨by simp only [List.length_set, hll], by simp only [List.length_set, htl], ?_, ?_⟩
      · intro r hr1 hr2
        by_cases hreq : r = r0
        · subst hreq
          dsimp only
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [getD_set_ne _ _ _ hne_ST, getD_set_eq _ _ _ _ (by rw [hll]; exact hsS0_lt)]
          · rw [getD_set_ne _ _ _ hne_ST, getD_set_eq _ _ _ _ (by rw [htl]; exact hsS0_lt)]
          · exact getD_set_eq _ _ _ _ (by simp only [List.length_set, hll]; exact hsT0_lt)
          · exact getD_set_eq _ _ _ _ (by simp only [List.length_set, htl]; exact hsT0_lt)
        · have hr_lt : r < t + m := by omega
          have hr_ltk : r < k := by omega
          have hne1 : sS0 ≠ B.subs.getD (2 * r + 2) 0 := fun heq => by
            have := hsub_inj (2 * r0 + 2) (2 * r + 2) (by omega) (by omega) heq; omega
          have hne2 : sT0 ≠ B.subs.getD (2 * r + 2) 0 := fun heq => by
            have hidx := hsub_inj ((2 * r0 + 3) % L) (2 * r + 2) (hmod_lt r0) (by omega) heq
            rw [hmod_val r0 hr0_lt] at hidx; split_ifs at hidx; omega
          have hne3 : sS0 ≠ B.subs.getD ((2 * r + 3) % L) 0 := fun heq => by
            have hidx := hsub_inj (2 * r0 + 2) ((2 * r + 3) % L) (by omega) (hmod_lt r) heq
            rw [hmod_val r hr_ltk] at hidx; split_ifs at hidx; omega
          have hne4 : sT0 ≠ B.subs.getD ((2 * r + 3) % L) 0 := fun heq => by
            have hidx := hsub_inj ((2 * r0 + 3) % L) ((2 * r + 3) % L)
              (hmod_lt r0) (hmod_lt r) heq
            rw [hmod_val r0 hr0_lt, hmod_val r hr_ltk] at hidx
            split_ifs at hidx <;> omega
          have hp := hset r hr1 hr_lt
          dsimp only at hp ⊢
          rw [getD_set_ne _ _ _ hne2, getD_set_ne _ _ _ hne1,
            getD_set_ne _ _ _ hne2, getD_set_ne _ _ _ hne1,
            getD_set_ne _ _ _ hne4, getD_set_ne _ _ _ hne3,
            getD_set_ne _ _ _ hne4, getD_set_ne _ _ _ hne3]
          exact hp
      · intro x hx
        have hx0 := hx r0 (by omega) (by omega)
        dsimp only
        rw [getD_set_ne _ _ _ (Ne.symm hx0.2), getD_set_ne _ _ _ (Ne.symm hx0.1),
          getD_set_ne _ _ _ (Ne.symm hx0.2), getD_set_ne _ _ _ (Ne.symm hx0.1)]
        exact hkeep x fun r hr1 hr2 => hx r hr1 (by omega)
  have hfin := haux (k - t) le_rfl
  rw [show t + (k - t) = k by omega] at hfin
  exact hfin

/-! ### Preservation Theorem for `expandStep` -/

/-- `expandStep` on a top-level zero-dual `T`-blossom `n + idx` preserves `EdmondsPhaseInv`,
decreases `activeBlossomCount` by `1`, and preserves `sVertCount` monotonically. -/
theorem expandStep_preserves {n : ℕ} {c : ℕ → ℕ → ℤ}
    (hsym : ∀ x < n, ∀ z < n, c x z = c z x)
    {s : EdmondsState} (h : EdmondsPhaseInv n c s)
    {idx : ℕ} (hidx : idx < s.blossoms.length)
    (htop : isTopBlossom n s (n + idx) = true)
    (hlbl : s.label.getD (n + idx) 0 = 2)
    (hdual : (s.blossoms.getD idx defaultBlossom).dual = 0) :
    let s' := expandStep n s idx
    EdmondsPhaseInv n c s' ∧
    activeBlossomCount s' + 1 = activeBlossomCount s ∧
    sVertCount n s ≤ sVertCount n s' ∧
    s'.blossoms.length = s.blossoms.length ∧
    s'.y = s.y ∧
    s'.mate = s.mate ∧
    (∀ i < s.blossoms.length,
      (s'.blossoms.getD i defaultBlossom).dual = (s.blossoms.getD i defaultBlossom).dual) := by
  set bId := n + idx
  set B := s.blossoms.getD idx defaultBlossom with hB_def
  set blossoms' := s.blossoms.set idx { B with active := false }
  set top' := B.subs.foldl
    (fun t sub => (vertsOf n blossoms' sub).foldl (fun t' x => t'.set x sub) t) s.top
  set lbl0 := B.subs.foldl (fun l sub => l.set sub 0) (s.label.set bId 0)
  set te0 := B.subs.foldl (fun t sub => t.set sub none) (s.treeEdge.set bId none)
  have hB_act : B.active = true := by
    obtain ⟨v₀, hv₀, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp htop
    rcases hv₀eq ▸ (h.base.top_inv.2.1 v₀ hv₀).1 with hlt | ⟨_, _, hact⟩
    · omega
    · rw [show bId - n = idx by omega] at hact; exact hact
  have hbv := h.base.bloss_valid idx hidx hB_act
  simp only [blossomValid_iff] at hbv
  rw [← hB_def] at hbv
  set L := B.subs.length
  have hB_len : B.subs.length = L := rfl
  have hL_ge3 : 3 ≤ L := hbv.1
  have hL_odd : Odd L := hbv.2.1
  set k := L / 2
  have hL_eq : L = 2 * k + 1 := by rcases hL_odd with ⟨m, hm⟩; omega
  have hk_pos : 1 ≤ k := by omega
  have hsub_lt_bId : ∀ sub ∈ B.subs, sub < bId := fun sub hs => (hbv.2.2.2.2.1 sub hs).1
  have hsub_act_old : ∀ sub ∈ B.subs, IsActiveBlossom n s.blossoms sub := fun sub hs =>
    (hbv.2.2.2.2.1 sub hs).2
  have hsub_lt_N : ∀ sub ∈ B.subs, sub < n + s.blossoms.length := fun sub hs => by
    have := hsub_lt_bId sub hs; omega
  have hsub_not_top_old : ∀ sub ∈ B.subs, isTopBlossom n s sub = false := by
    intro sub hs
    rcases h.base.top_inv.2.2.2 sub (hsub_act_old sub hs) with ⟨_, hno⟩ | ⟨hnt, _⟩
    · exact absurd hs (hno idx hidx hB_act)
    · exact hnt
  -- Basic properties of `blossoms'`, `vertsOf`, `IsActiveBlossom`, `reducedCost`:
  have hbloss'_len : blossoms'.length = s.blossoms.length := List.length_set
  have hbloss'_getD_ne : ∀ i, i ≠ idx →
      blossoms'.getD i defaultBlossom = s.blossoms.getD i defaultBlossom := fun i hne =>
    getD_set_ne s.blossoms _ defaultBlossom (Ne.symm hne)
  have hbloss'_getD_eq : blossoms'.getD idx defaultBlossom = { B with active := false } :=
    getD_set_eq s.blossoms idx _ defaultBlossom hidx
  have hvertsOf_ne : ∀ b, b ≠ bId → vertsOf n blossoms' b = vertsOf n s.blossoms b := by
    intro b hne
    by_cases hlt : b < n
    · rw [vertsOf_lt hlt, vertsOf_lt hlt]
    · rw [vertsOf_ge (by omega), vertsOf_ge (by omega), hbloss'_getD_ne (b - n) (by omega)]
  have hact'_iff : ∀ b, IsActiveBlossom n blossoms' b ↔
      b ≠ bId ∧ IsActiveBlossom n s.blossoms b := by
    intro b
    simp only [isActiveBlossom_iff]
    rw [hbloss'_len]
    by_cases hlt : b < n
    · constructor
      · intro _; exact ⟨by omega, Or.inl hlt⟩
      · intro _; exact Or.inl hlt
    · by_cases heq : b = bId
      · subst heq
        constructor
        · rintro (h1 | ⟨_, _, hact⟩)
          · exact absurd h1 hlt
          · rw [show bId - n = idx by omega, hbloss'_getD_eq] at hact; cases hact
        · rintro ⟨hne, _⟩; exact absurd rfl hne
      · constructor
        · rintro (h1 | ⟨hge, hlt', hact⟩)
          · exact absurd h1 hlt
          · rw [hbloss'_getD_ne (b - n) (by omega)] at hact
            exact ⟨heq, Or.inr ⟨hge, hlt', hact⟩⟩
        · rintro ⟨_, h1 | ⟨hge, hlt', hact⟩⟩
          · exact absurd h1 hlt
          · exact Or.inr ⟨hge, hlt', by rw [hbloss'_getD_ne (b - n) (by omega)]; exact hact⟩
  have hrc_eq : ∀ x z, reducedCost c s.y blossoms' x z = reducedCost c s.y s.blossoms x z := by
    intro x z
    simp only [reducedCost_eq]
    rw [blossomDualSum_set_inactive_zero_dual s.blossoms idx hidx hdual x z]
  -- `top'` properties via `foldl_set_subs_top`:
  have hsub_disj' : B.subs.Pairwise fun b₁ b₂ =>
      ∀ x, x ∈ vertsOf n blossoms' b₁ → x ∉ vertsOf n blossoms' b₂ := by
    refine hbv.2.2.2.2.2.1.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hdisj x hx₁ hx₂ => ?_
    have h1 : b₁ ≠ bId := by have := hsub_lt_bId b₁ hb₁; omega
    have h2 : b₂ ≠ bId := by have := hsub_lt_bId b₂ hb₂; omega
    rw [hvertsOf_ne b₁ h1] at hx₁
    rw [hvertsOf_ne b₂ h2] at hx₂
    exact hdisj x hx₁ hx₂
  have hsub_vlt' : ∀ sub ∈ B.subs, ∀ x ∈ vertsOf n blossoms' sub, x < n := by
    intro sub hs x hx
    have hne : sub ≠ bId := by have := hsub_lt_bId sub hs; omega
    rw [hvertsOf_ne sub hne] at hx
    exact (active_verts_props h.base sub (hsub_act_old sub hs)).2.1 x hx
  have htop'_props :=
    foldl_set_subs_top blossoms' B.subs s.top h.base.top_inv.1 hsub_disj' hsub_vlt'
  have hB_verts_iff_top : ∀ x < n, x ∈ B.verts ↔ s.top.getD x x = bId := by
    intro x hx
    constructor
    · intro hxv
      have hxv' : x ∈ vertsOf n s.blossoms bId := by
        rw [vertsOf_ge (by omega), show bId - n = idx by omega]; exact hxv
      exact h.base.top_inv.2.2.1 x hx bId htop hxv'
    · intro hxt
      have hxv' : x ∈ vertsOf n s.blossoms bId := hxt ▸ (h.base.top_inv.2.1 x hx).2
      rw [vertsOf_ge (by omega), show bId - n = idx by omega] at hxv'
      exact hxv'
  have htop'_out : ∀ x < n, s.top.getD x x ≠ bId → top'.getD x x = s.top.getD x x := by
    intro x hx hne
    apply htop'_props.2.2 x hx
    intro sub hs hxsub
    have hsub_ne : sub ≠ bId := by have := hsub_lt_bId sub hs; omega
    rw [hvertsOf_ne sub hsub_ne] at hxsub
    exact hne ((hB_verts_iff_top x hx).mp ((hbv.2.2.2.2.2.2.2.1 x).mpr ⟨sub, hs, hxsub⟩))
  have htop'_in : ∀ sub ∈ B.subs, ∀ x ∈ vertsOf n s.blossoms sub, top'.getD x x = sub := by
    intro sub hs x hx
    have hsub_ne : sub ≠ bId := by have := hsub_lt_bId sub hs; omega
    exact htop'_props.2.1 sub hs x (by rw [hvertsOf_ne sub hsub_ne]; exact hx)
  -- Incoming edge `(p, entry)` and outgoing matched `S`-child `(xOut, wOut)` of `bId` in `s`:
  obtain ⟨depth, hdepth⟩ := h.forest
  obtain ⟨⟨p, entry, hte_bId, hpn, hentry_in, hpne_bId, hpl1, hdp_bId, hrc_pe⟩,
      ⟨xOut, wOut, hxOut_in, hmxOut, hwOut_ne, hwOut_l1, hte_wOut⟩⟩ :=
    (hdepth bId htop).2.2.2 hlbl
  have hentry_verts : entry ∈ B.verts := by
    rw [vertsOf_ge (by omega), show bId - n = idx by omega] at hentry_in; exact hentry_in
  have hxOut_verts : xOut ∈ B.verts := by
    rw [vertsOf_ge (by omega), show bId - n = idx by omega] at hxOut_in; exact hxOut_in
  have hxOut_lt : xOut < n := (active_verts_props h.base bId (Or.inr ⟨by omega, by omega, by
    rw [show bId - n = idx by omega]; exact hB_act⟩)).2.1 xOut hxOut_in
  have hwOut_lt : wOut < n := (h.base.mate_ok.2 xOut hxOut_lt wOut hmxOut).1
  -- Key fact: `xOut ∈ vertsOf n s.blossoms (B.subs.getD 0 0)`!
  have hxOut_in_s0 : xOut ∈ vertsOf n s.blossoms (B.subs.getD 0 0) := by
    obtain ⟨sub, hsub_mem, hx_sub⟩ := (hbv.2.2.2.2.2.2.2.1 xOut).mp hxOut_verts
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hsub_mem
    have hm0 : m = 0 := by
      by_contra hmne
      -- `m ∈ {1, ..., 2*k}` is paired with `m+1` (if odd) or `m-1` (if even) by `B.edges[2*t + 1]`!
      set t' := (m - 1) / 2
      have ht'_lt : t' < B.subs.length / 2 := by omega
      have hpair_e := hbv.2.2.2.2.2.2.2.2.1 (2 * t' + 1) (by omega)
      have hpair_m := hbv.2.2.2.2.2.2.2.2.2.1 t' ht'_lt
      set e := B.edges.getD (2 * t' + 1) (0, 0)
      have hsub_act := hsub_act_old _ hsub_mem
      obtain ⟨base, _, _, hbase_in⟩ := blossom_near_perfect h.base (B.subs[m]'hm) hsub_act
      have hx_base : xOut = base := by
        by_contra hxb
        obtain ⟨z, hzin, hmz⟩ := hbase_in xOut hx_sub hxb
        have hzw : z = wOut := Option.some.inj (hmz.symm.trans hmxOut)
        have hw_in_B : wOut ∈ B.verts := (hbv.2.2.2.2.2.2.2.1 wOut).mpr ⟨_, hsub_mem, hzw ▸ hzin⟩
        exact hwOut_ne ((hB_verts_iff_top wOut hwOut_lt).mp hw_in_B)
      have hmod_eq : (2 * t' + 1 + 1) % L = 2 * t' + 2 := Nat.mod_eq_of_lt (by omega)
      rw [hmod_eq] at hpair_e
      by_cases hm_odd : m = 2 * t' + 1
      · have he1_in : e.1 ∈ vertsOf n s.blossoms (B.subs[m]'hm) := by
          rw [← getD_eq_getElem_of_lt B.subs m 0 hm, hm_odd]; exact hpair_e.1
        have he1_base : e.1 = base := by
          by_contra heb
          obtain ⟨z, hzin, hmz⟩ := hbase_in e.1 he1_in heb
          have hze2 : z = e.2 := Option.some.inj (hmz.symm.trans hpair_m.1)
          have hdisj := List.pairwise_iff_getElem.mp hbv.2.2.2.2.2.1 (2 * t' + 1) (2 * t' + 2)
            (by omega) (by omega) (by omega)
          rw [← getD_eq_getElem_of_lt B.subs (2 * t' + 1) 0 (by omega),
            ← getD_eq_getElem_of_lt B.subs (2 * t' + 2) 0 (by omega)] at hdisj
          rw [← getD_eq_getElem_of_lt B.subs m 0 hm, hm_odd] at hzin
          exact hdisj e.2 (hze2 ▸ hzin) hpair_e.2.1
        have hxe1 : xOut = e.1 := hx_base.trans he1_base.symm
        have hwe2 : wOut = e.2 := Option.some.inj (hmxOut.symm.trans (hxe1 ▸ hpair_m.1))
        have he2_mem : B.subs.getD (2 * t' + 2) 0 ∈ B.subs := by
          rw [getD_eq_getElem_of_lt B.subs (2 * t' + 2) 0 (by omega)]; exact List.getElem_mem _
        have hw_in_B : wOut ∈ B.verts :=
          (hbv.2.2.2.2.2.2.2.1 wOut).mpr ⟨_, he2_mem, hwe2 ▸ hpair_e.2.1⟩
        exact hwOut_ne ((hB_verts_iff_top wOut hwOut_lt).mp hw_in_B)
      · have hm_ev : m = 2 * t' + 2 := by omega
        have he2_in : e.2 ∈ vertsOf n s.blossoms (B.subs[m]'hm) := by
          rw [← getD_eq_getElem_of_lt B.subs m 0 hm, hm_ev]; exact hpair_e.2.1
        have he2_base : e.2 = base := by
          by_contra heb
          obtain ⟨z, hzin, hmz⟩ := hbase_in e.2 he2_in heb
          have hze1 : z = e.1 := Option.some.inj (hmz.symm.trans hpair_m.2)
          have hdisj := List.pairwise_iff_getElem.mp hbv.2.2.2.2.2.1 (2 * t' + 1) (2 * t' + 2)
            (by omega) (by omega) (by omega)
          rw [← getD_eq_getElem_of_lt B.subs (2 * t' + 1) 0 (by omega),
            ← getD_eq_getElem_of_lt B.subs (2 * t' + 2) 0 (by omega)] at hdisj
          rw [← getD_eq_getElem_of_lt B.subs m 0 hm, hm_ev] at hzin
          exact hdisj e.1 hpair_e.1 (hze1 ▸ hzin)
        have hxe2 : xOut = e.2 := hx_base.trans he2_base.symm
        have hwe1 : wOut = e.1 := Option.some.inj (hmxOut.symm.trans (hxe2 ▸ hpair_m.2))
        have he1_mem : B.subs.getD (2 * t' + 1) 0 ∈ B.subs := by
          rw [getD_eq_getElem_of_lt B.subs (2 * t' + 1) 0 (by omega)]; exact List.getElem_mem _
        have hw_in_B : wOut ∈ B.verts :=
          (hbv.2.2.2.2.2.2.2.1 wOut).mpr ⟨_, he1_mem, hwe1 ▸ hpair_e.1⟩
        exact hwOut_ne ((hB_verts_iff_top wOut hwOut_lt).mp hw_in_B)
    subst hm0
    rwa [getD_eq_getElem_of_lt B.subs 0 0 hm]
  -- Depth of `s.top[wOut]` is strictly greater than `depth bId`:
  have hdepth_wOut : depth bId < depth (s.top.getD wOut wOut) := by
    have htwOut : isTopBlossom n s (s.top.getD wOut wOut) = true :=
      isTopBlossom_eq_true_iff.mpr ⟨wOut, hwOut_lt, rfl⟩
    rcases (hdepth _ htwOut).2.2.1 hwOut_l1 with ⟨hn, _⟩ | ⟨p', q', hte', _, _, _, _, hdp', _⟩
    · rw [hn] at hte_wOut; cases hte_wOut
    · rw [hte_wOut] at hte'
      simp only [Option.some.injEq, Prod.mk.injEq] at hte'
      rcases hte' with ⟨rfl, rfl⟩
      have hx_top : s.top.getD xOut xOut = bId := (hB_verts_iff_top xOut hxOut_lt).mp hxOut_verts
      rwa [hx_top] at hdp'
  -- `j = findSubIdx n blossoms' B.subs entry`:
  have hentry_ex : ∃ m < B.subs.length, entry ∈ vertsOf n blossoms' (B.subs.getD m 0) := by
    obtain ⟨sub, hs, hxs⟩ := (hbv.2.2.2.2.2.2.2.1 entry).mp hentry_verts
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hs
    refine ⟨m, hm, ?_⟩
    have hne : B.subs[m]'hm ≠ bId := by have := hsub_lt_bId _ hs; omega
    rw [getD_eq_getElem_of_lt B.subs m 0 hm, hvertsOf_ne _ hne]
    exact hxs
  set j := findSubIdx n blossoms' B.subs entry
  have hj_spec := findSubIdx_spec hentry_ex
  have hj_lt : j < L := hj_spec.1
  have hentry_sj_old : entry ∈ vertsOf n s.blossoms (B.subs.getD j 0) := by
    have hsj_mem : B.subs.getD j 0 ∈ B.subs := by
      rw [getD_eq_getElem_of_lt B.subs j 0 hj_lt]; exact List.getElem_mem _
    have hsj_ne : B.subs.getD j 0 ≠ bId := by have := hsub_lt_bId _ hsj_mem; omega
    have h1 := hj_spec.2
    rwa [hvertsOf_ne _ hsj_ne] at h1
  -- Properties of `lbl0`, `te0`, `lbl1`, `te1`:
  set N := n + s.blossoms.length
  set sj := B.subs.getD j 0
  set lbl1 := lbl0.set sj 2
  set te1 := te0.set sj (some (p, entry))
  have hsj_mem : sj ∈ B.subs := by
    dsimp only [sj]; rw [getD_eq_getElem_of_lt B.subs j 0 hj_lt]; exact List.getElem_mem _
  have hsj_lt : sj < N := hsub_lt_N sj hsj_mem
  have hlbl0_props := foldl_set_const_poly B.subs (s.label.set bId 0) 0 0 (fun x hx => by
    rw [List.length_set, h.base.lbl_len]; exact hsub_lt_N x hx)
  have hte0_props := foldl_set_const_poly B.subs (s.treeEdge.set bId none) none none (fun x hx => by
    rw [List.length_set, h.base.te_len]; exact hsub_lt_N x hx)
  have hlbl0_len : lbl0.length = N := by rw [hlbl0_props.1, List.length_set, h.base.lbl_len]
  have hte0_len : te0.length = N := by rw [hte0_props.1, List.length_set, h.base.te_len]
  have hlbl1_len : lbl1.length = N := by rw [List.length_set, hlbl0_len]
  have hte1_len : te1.length = N := by rw [List.length_set, hte0_len]
  have hlbl0_out : ∀ x < N, x ≠ bId → x ∉ B.subs → lbl0.getD x 0 = s.label.getD x 0 := by
    intro x hx hne hnot
    rw [hlbl0_props.2 x (by rw [List.length_set, h.base.lbl_len]; exact hx)]
    simp only [hnot, ↓reduceIte]
    exact getD_set_ne s.label 0 0 (Ne.symm hne)
  have hte0_out : ∀ x < N, x ≠ bId → x ∉ B.subs → te0.getD x none = s.treeEdge.getD x none := by
    intro x hx hne hnot
    rw [hte0_props.2 x (by rw [List.length_set, h.base.te_len]; exact hx)]
    simp only [hnot, ↓reduceIte]
    exact getD_set_ne s.treeEdge none none (Ne.symm hne)
  have hlbl0_in : ∀ x ∈ B.subs, lbl0.getD x 0 = 0 := by
    intro x hx
    rw [hlbl0_props.2 x (by rw [List.length_set, h.base.lbl_len]; exact hsub_lt_N x hx)]
    simp only [hx, ↓reduceIte]
  have hte0_in : ∀ x ∈ B.subs, te0.getD x none = none := by
    intro x hx
    rw [hte0_props.2 x (by rw [List.length_set, h.base.te_len]; exact hsub_lt_N x hx)]
    simp only [hx, ↓reduceIte]
  -- Extract the exact `(lbl', te')` of `s' = expandStep n s idx`:
  set s' := expandStep n s idx
  have hs'_bloss : s'.blossoms = blossoms' := by
    simp only [s', expandStep_eq]; rw [hte_bId]; dsimp only; split_ifs <;> rfl
  have hs'_top : s'.top = top' := by
    simp only [s', expandStep_eq]; rw [hte_bId]; dsimp only; split_ifs <;> rfl
  have hs'_y : s'.y = s.y := by
    simp only [s', expandStep_eq]; rw [hte_bId]; dsimp only; split_ifs <;> rfl
  have hs'_mate : s'.mate = s.mate := by
    simp only [s', expandStep_eq]; rw [hte_bId]; dsimp only; split_ifs <;> rfl
  have hs'_aug : s'.augmented = s.augmented := by
    simp only [s', expandStep_eq]; rw [hte_bId]; dsimp only; split_ifs <;> rfl
  -- Prove `isTopBlossom n s'` characterization and `TopInv n s'`:
  have htop'_iff : ∀ x, isTopBlossom n s' x = true ↔
      x ∈ B.subs ∨ (isTopBlossom n s x = true ∧ x ≠ bId) := by
    intro x
    constructor
    · intro htx
      obtain ⟨w, hw, hwx⟩ := isTopBlossom_eq_true_iff.mp htx
      rw [hs'_top] at hwx
      by_cases hwb : s.top.getD w w = bId
      · have hwB : w ∈ B.verts := (hB_verts_iff_top w hw).mpr hwb
        obtain ⟨sub, hs, hws⟩ := (hbv.2.2.2.2.2.2.2.1 w).mp hwB
        have htop_sub := htop'_in sub hs w hws
        rw [htop_sub] at hwx; subst hwx; exact Or.inl hs
      · rw [htop'_out w hw hwb] at hwx
        exact Or.inr ⟨isTopBlossom_eq_true_iff.mpr ⟨w, hw, hwx⟩, hwx ▸ hwb⟩
    · rintro (hxs | ⟨htx, hne⟩)
      · obtain ⟨w, hws⟩ : ∃ w, w ∈ vertsOf n s.blossoms x := by
          cases hvs : vertsOf n s.blossoms x with
          | nil =>
            obtain ⟨m, hm⟩ := (active_verts_props h.base x (hsub_act_old x hxs)).2.2
            rw [hvs] at hm; simp at hm
          | cons a _ => exact ⟨a, List.mem_cons_self⟩
        have hwn := (active_verts_props h.base x (hsub_act_old x hxs)).2.1 w hws
        exact isTopBlossom_eq_true_iff.mpr ⟨w, hwn, by rw [hs'_top]; exact htop'_in x hxs w hws⟩
      · obtain ⟨w, hw, hwx⟩ := isTopBlossom_eq_true_iff.mp htx
        exact isTopBlossom_eq_true_iff.mpr
          ⟨w, hw, by rw [hs'_top, htop'_out w hw (hwx ▸ hne), hwx]⟩
  have htop_inv' : TopInv n s' := by
    rw [topInv_iff, hs'_top, hs'_bloss]
    refine ⟨htop'_props.1, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxb : s.top.getD x x = bId
      · obtain ⟨sub, hs, hxs⟩ := (hbv.2.2.2.2.2.2.2.1 x).mp ((hB_verts_iff_top x hx).mpr hxb)
        have hsub_ne : sub ≠ bId := by have := hsub_lt_bId sub hs; omega
        rw [htop'_in sub hs x hxs, hvertsOf_ne sub hsub_ne]
        exact ⟨(hact'_iff sub).mpr ⟨hsub_ne, hsub_act_old sub hs⟩, hxs⟩
      · rw [htop'_out x hx hxb]
        have hact := (h.base.top_inv.2.1 x hx).1
        rw [hvertsOf_ne _ hxb]
        exact ⟨(hact'_iff _).mpr ⟨hxb, hact⟩, (h.base.top_inv.2.1 x hx).2⟩
    · intro x hx b' htb' hxb'
      rcases (htop'_iff b').mp htb' with hbs | ⟨htb_old, hbne⟩
      · have hbne : b' ≠ bId := by have := hsub_lt_bId b' hbs; omega
        rw [hvertsOf_ne b' hbne] at hxb'
        exact htop'_in b' hbs x hxb'
      · rw [hvertsOf_ne b' hbne] at hxb'
        have hx_old := h.base.top_inv.2.2.1 x hx b' htb_old hxb'
        rw [htop'_out x hx (hx_old ▸ hbne), hx_old]
    · intro b' hb'
      obtain ⟨hbne, hb_old⟩ := (hact'_iff b').mp hb'
      by_cases hbs : b' ∈ B.subs
      · left
        have htb' : isTopBlossom n s' b' = true := (htop'_iff b').mpr (Or.inl hbs)
        refine ⟨htb', fun j hj hja hmem => ?_⟩
        rw [hbloss'_len] at hj
        by_cases hjeq : j = idx
        · subst hjeq; rw [hbloss'_getD_eq] at hja; cases hja
        · rw [hbloss'_getD_ne j hjeq] at hja hmem
          rcases h.base.top_inv.2.2.2 b' hb_old with ⟨ht_old, _⟩ | ⟨_, j₀, hj₀, hj₀u⟩
          · rw [hsub_not_top_old b' hbs] at ht_old; cases ht_old
          · have h1 := hj₀u idx ⟨hidx, hB_act, hbs⟩
            have h2 := hj₀u j ⟨hj, hja, hmem⟩
            exact hjeq (h2.trans h1.symm)
      · rcases h.base.top_inv.2.2.2 b' hb_old with ⟨ht_old, hno⟩ | ⟨hnt_old, j₀, hj₀, hj₀u⟩
        · left
          have htb' : isTopBlossom n s' b' = true := (htop'_iff b').mpr (Or.inr ⟨ht_old, hbne⟩)
          refine ⟨htb', fun j hj hja hmem => ?_⟩
          rw [hbloss'_len] at hj
          by_cases hjeq : j = idx
          · subst hjeq; rw [hbloss'_getD_eq] at hja; cases hja
          · rw [hbloss'_getD_ne j hjeq] at hja hmem
            exact hno j hj hja hmem
        · right
          have hnt' : isTopBlossom n s' b' = false := by
            rw [Bool.eq_false_iff]
            intro htx
            rcases (htop'_iff b').mp htx with h1 | ⟨h2, _⟩
            · exact hbs h1
            · rw [h2] at hnt_old; cases hnt_old
          have hj0_ne : j₀ ≠ idx := by
            intro hEq; subst hEq; exact hbs hj₀.2.2
          refine ⟨hnt',
            j₀, ⟨by rw [hbloss'_len]; exact hj₀.1,
              by rw [hbloss'_getD_ne j₀ hj0_ne]; exact hj₀.2.1,
              by rw [hbloss'_getD_ne j₀ hj0_ne]; exact hj₀.2.2⟩, ?_⟩
          rintro j ⟨hj, hja, hmem⟩
          rw [hbloss'_len] at hj
          by_cases hjeq : j = idx
          · subst hjeq; rw [hbloss'_getD_eq] at hja; cases hja
          · rw [hbloss'_getD_ne j hjeq] at hja hmem
            exact hj₀u j ⟨hj, hja, hmem⟩
  -- `BlossomValid n c s' i` for all active `i < blossoms'.length`:
  have hbloss_valid' : ∀ i < s'.blossoms.length,
      (s'.blossoms.getD i defaultBlossom).active = true → BlossomValid n c s' i := by
    intro i hi hia
    rw [hs'_bloss, hbloss'_len] at hi
    rw [hs'_bloss] at hia
    have hine : i ≠ idx := by
      intro heq; subst heq; rw [hbloss'_getD_eq] at hia; cases hia
    rw [hbloss'_getD_ne i hine] at hia
    have hbv_i := h.base.bloss_valid i hi hia
    simp only [blossomValid_iff] at hbv_i ⊢
    rw [hs'_bloss, hbloss'_getD_ne i hine, hs'_y, hs'_mate]
    set Bi := s.blossoms.getD i defaultBlossom
    -- Note: no sub-blossom of `Bi` can equal `bId` because `bId` was top-level in `s`!
    have hsub_ne_bId : ∀ sub ∈ Bi.subs, sub ≠ bId := by
      intro sub hsub heq
      subst heq
      rcases h.base.top_inv.2.2.2 bId
          (Or.inr ⟨by omega, by omega, by rw [show bId - n = idx by omega]; exact hB_act⟩)
        with ⟨_, hno⟩ | ⟨hnt, _⟩
      · exact hno i hi hia hsub
      · rw [htop] at hnt; cases hnt
    refine ⟨hbv_i.1, hbv_i.2.1, hbv_i.2.2.1, hbv_i.2.2.2.1, ?_, ?_, hbv_i.2.2.2.2.2.2.1, ?_, ?_,
      hbv_i.2.2.2.2.2.2.2.2.2.1, hbv_i.2.2.2.2.2.2.2.2.2.2⟩
    · intro sub hsub
      have hs := hbv_i.2.2.2.2.1 sub hsub
      exact ⟨hs.1, (hact'_iff sub).mpr ⟨hsub_ne_bId sub hsub, hs.2⟩⟩
    · refine hbv_i.2.2.2.2.2.1.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hdisj x hx₁ hx₂ => ?_
      rw [hvertsOf_ne b₁ (hsub_ne_bId b₁ hb₁)] at hx₁
      rw [hvertsOf_ne b₂ (hsub_ne_bId b₂ hb₂)] at hx₂
      exact hdisj x hx₁ hx₂
    · intro x
      rw [hbv_i.2.2.2.2.2.2.2.1 x]
      constructor
      · rintro ⟨sub, hsub, hxsub⟩
        exact ⟨sub, hsub, by rw [hvertsOf_ne sub (hsub_ne_bId sub hsub)]; exact hxsub⟩
      · rintro ⟨sub, hsub, hxsub⟩
        exact ⟨sub, hsub, by rwa [hvertsOf_ne sub (hsub_ne_bId sub hsub)] at hxsub⟩
    · intro m hm
      have he := hbv_i.2.2.2.2.2.2.2.2.1 m hm
      have hsm_mem : Bi.subs.getD m 0 ∈ Bi.subs := by
        rw [getD_eq_getElem_of_lt _ m 0 hm]; exact List.getElem_mem _
      have hsn_mem : Bi.subs.getD ((m + 1) % Bi.subs.length) 0 ∈ Bi.subs := by
        rw [getD_eq_getElem_of_lt _ _ 0 (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
      rw [hvertsOf_ne _ (hsub_ne_bId _ hsm_mem), hvertsOf_ne _ (hsub_ne_bId _ hsn_mem), hrc_eq]
      exact he
  -- Now establish the exact `(s'.label, s'.treeEdge)` characterization and `forest` by splitting
  -- on `j % 2 == 0`!
  have hsub_inj : ∀ m₁ m₂, m₁ < L → m₂ < L →
      B.subs.getD m₁ 0 = B.subs.getD m₂ 0 → m₁ = m₂ := by
    intro m₁ m₂ hm₁ hm₂ heq
    rw [getD_eq_getElem_of_lt _ m₁ 0 hm₁, getD_eq_getElem_of_lt _ m₂ 0 hm₂] at heq
    exact (List.Nodup.getElem_inj_iff hbv.2.2.2.1).mp heq
  -- Helper: `s'` label & treeEdge agree with `s` outside `B.subs ∪ {bId}`, with length `N`,
  -- `s'.treeEdge.length = N`, and `forest` holds for `s'`.
  have hlbl_te_forest :
      s'.label.length = N ∧ s'.treeEdge.length = N ∧
      (∀ x < N, x ≠ bId → x ∉ B.subs →
        s'.label.getD x 0 = s.label.getD x 0 ∧ s'.treeEdge.getD x none = s.treeEdge.getD x none) ∧
      (∃ depth' : ℕ → ℕ,
        ∀ b, isTopBlossom n s' b = true →
          let lb := s'.label.getD b 0
          (lb = 0 ∨ lb = 1 ∨ lb = 2) ∧
          (lb = 0 → s'.treeEdge.getD b none = none ∧
            ∃ x w, x ∈ vertsOf n s'.blossoms b ∧ s'.mate.getD x none = some w ∧
              s'.top.getD w w ≠ b ∧ s'.label.getD (s'.top.getD w w) 0 = 0) ∧
          (lb = 1 →
            (s'.treeEdge.getD b none = none ∧
              ∃ base ∈ vertsOf n s'.blossoms b, s'.mate.getD base none = none) ∨
            (∃ p' q', s'.treeEdge.getD b none = some (p', q') ∧
              p' < n ∧ q' ∈ vertsOf n s'.blossoms b ∧
              s'.top.getD p' p' ≠ b ∧ s'.label.getD (s'.top.getD p' p') 0 = 2 ∧
              depth' (s'.top.getD p' p') < depth' b ∧
              s'.mate.getD p' none = some q')) ∧
          (lb = 2 →
            (∃ p' q', s'.treeEdge.getD b none = some (p', q') ∧
              p' < n ∧ q' ∈ vertsOf n s'.blossoms b ∧
              s'.top.getD p' p' ≠ b ∧ s'.label.getD (s'.top.getD p' p') 0 = 1 ∧
              depth' (s'.top.getD p' p') < depth' b ∧
              reducedCost c s'.y s'.blossoms p' q' = 0) ∧
            (∃ x w, x ∈ vertsOf n s'.blossoms b ∧ s'.mate.getD x none = some w ∧
              s'.top.getD w w ≠ b ∧ s'.label.getD (s'.top.getD w w) 0 = 1 ∧
              s'.treeEdge.getD (s'.top.getD w w) none = some (x, w)))) := by
    -- Helper proving the `forest` obligation for any top-level `b ∉ B.subs` (so `b ≠ bId`)
    -- once we know `lbl'/te'` agree outside `B.subs ∪ {bId}`, `s'.label[subs[0]] = 2`,
    -- `depth'` scales outside `B.subs` by `L + 2`, and `depth' (subs[0]) < (depth bId + 1)*(L+2)`:
    have hout_forest : ∀ (depth' : ℕ → ℕ),
        (∀ x < N, x ≠ bId → x ∉ B.subs →
          s'.label.getD x 0 = s.label.getD x 0 ∧
          s'.treeEdge.getD x none = s.treeEdge.getD x none) →
        s'.label.getD (B.subs.getD 0 0) 0 = 2 →
        (∀ x, x ∉ B.subs → depth' x = depth x * (L + 2)) →
        depth' (B.subs.getD 0 0) < (depth bId + 1) * (L + 2) →
        ∀ b, isTopBlossom n s b = true → b ≠ bId →
          let lb := s'.label.getD b 0
          (lb = 0 ∨ lb = 1 ∨ lb = 2) ∧
          (lb = 0 → s'.treeEdge.getD b none = none ∧
            ∃ x w, x ∈ vertsOf n s'.blossoms b ∧ s'.mate.getD x none = some w ∧
              s'.top.getD w w ≠ b ∧ s'.label.getD (s'.top.getD w w) 0 = 0) ∧
          (lb = 1 →
            (s'.treeEdge.getD b none = none ∧
              ∃ base ∈ vertsOf n s'.blossoms b, s'.mate.getD base none = none) ∨
            (∃ p' q', s'.treeEdge.getD b none = some (p', q') ∧
              p' < n ∧ q' ∈ vertsOf n s'.blossoms b ∧
              s'.top.getD p' p' ≠ b ∧ s'.label.getD (s'.top.getD p' p') 0 = 2 ∧
              depth' (s'.top.getD p' p') < depth' b ∧
              s'.mate.getD p' none = some q')) ∧
          (lb = 2 →
            (∃ p' q', s'.treeEdge.getD b none = some (p', q') ∧
              p' < n ∧ q' ∈ vertsOf n s'.blossoms b ∧
              s'.top.getD p' p' ≠ b ∧ s'.label.getD (s'.top.getD p' p') 0 = 1 ∧
              depth' (s'.top.getD p' p') < depth' b ∧
              reducedCost c s'.y s'.blossoms p' q' = 0) ∧
            (∃ x w, x ∈ vertsOf n s'.blossoms b ∧ s'.mate.getD x none = some w ∧
              s'.top.getD w w ≠ b ∧ s'.label.getD (s'.top.getD w w) 0 = 1 ∧
              s'.treeEdge.getD (s'.top.getD w w) none = some (x, w))) := by
      intro depth' hagree hs0_lbl hd_out hd_s0 b htb hbne
      have hb_not_sub : b ∉ B.subs := fun hs => by rw [hsub_not_top_old b hs] at htb; cases htb
      obtain ⟨w₀, hw₀, hw₀b⟩ := isTopBlossom_eq_true_iff.mp htb
      have hb_act := hw₀b ▸ (h.base.top_inv.2.1 w₀ hw₀).1
      have hb_lt : b < N := by rcases hb_act with h1 | ⟨_, h2, _⟩ <;> omega
      have hfb := hdepth b htb
      have hag := hagree b hb_lt hbne hb_not_sub
      rw [hag.1, hag.2, hs'_bloss, hs'_y, hs'_mate, hs'_top, hvertsOf_ne b hbne]
      refine ⟨hfb.1, ?_, ?_, ?_⟩
      · intro hl0
        obtain ⟨hte, x, w, hxin, hxm, hwne, hwl0⟩ := hfb.2.1 hl0
        have hxlt := (active_verts_props h.base b hb_act).2.1 x hxin
        have hwlt := (h.base.mate_ok.2 x hxlt w hxm).1
        have hwb : s.top.getD w w ≠ bId := fun heq => by rw [heq, hlbl] at hwl0; omega
        have hw_top := (isTopBlossom_eq_true_iff (s := s)).mpr ⟨w, hwlt, rfl⟩
        have hw_ns : s.top.getD w w ∉ B.subs := fun hs => by
          rw [hsub_not_top_old _ hs] at hw_top; cases hw_top
        have hw_ltN : s.top.getD w w < N := by
          rcases (h.base.top_inv.2.1 w hwlt).1 with h1 | ⟨_, h2, _⟩ <;> omega
        refine ⟨hte, x, w, hxin, hxm, ?_, ?_⟩
        · rw [htop'_out w hwlt hwb]; exact hwne
        · rw [htop'_out w hwlt hwb, (hagree _ hw_ltN hwb hw_ns).1]; exact hwl0
      · intro hl1
        rcases hfb.2.2.1 hl1 with ⟨hte, base, hbin, hbm⟩ |
            ⟨p', q', hte, hp'n, hq'in, hp'ne, hp'l2, hdp', hp'm⟩
        · exact Or.inl ⟨hte, base, hbin, hbm⟩
        · right
          by_cases hp'b : s.top.getD p' p' = bId
          · -- `b` is the unique `S`-child of `bId`, so `p' = xOut ∈ vertsOf (subs[0])`!
            have hbeqw : b = s.top.getD wOut wOut :=
              unique_tBlossom_child h htop hlbl htb
                (isTopBlossom_eq_true_iff.mpr ⟨wOut, hwOut_lt, rfl⟩)
                hte hp'b
                hte_wOut ((hB_verts_iff_top xOut hxOut_lt).mp hxOut_verts)
            have hp'eq : p' = xOut := by
              rw [hbeqw, hte_wOut] at hte
              simp only [Option.some.injEq, Prod.mk.injEq] at hte; exact hte.1.symm
            have hs0_mem : B.subs.getD 0 0 ∈ B.subs := by
              rw [getD_eq_getElem_of_lt B.subs 0 0 (by omega)]; exact List.getElem_mem _
            have htp' : top'.getD p' p' = B.subs.getD 0 0 :=
              hp'eq ▸ htop'_in (B.subs.getD 0 0) hs0_mem xOut hxOut_in_s0
            refine ⟨p', q', hte, hp'n, hq'in, ?_, ?_, ?_, hp'm⟩
            · rw [htp']; intro heq; exact hb_not_sub (heq ▸ hs0_mem)
            · rw [htp']; exact hs0_lbl
            · rw [htp', hd_out b hb_not_sub]
              have hstep : depth bId + 1 ≤ depth b := by rw [hbeqw]; omega
              calc depth' (B.subs.getD 0 0) < (depth bId + 1) * (L + 2) := hd_s0
                _ ≤ depth b * (L + 2) := Nat.mul_le_mul_right (L + 2) hstep
          · have hp'_top := (isTopBlossom_eq_true_iff (s := s)).mpr ⟨p', hp'n, rfl⟩
            have hp'_ns : s.top.getD p' p' ∉ B.subs := fun hs => by
              rw [hsub_not_top_old _ hs] at hp'_top; cases hp'_top
            have hp'_ltN : s.top.getD p' p' < N := by
              rcases (h.base.top_inv.2.1 p' hp'n).1 with h1 | ⟨_, h2, _⟩ <;> omega
            refine ⟨p', q', hte, hp'n, hq'in, ?_, ?_, ?_, hp'm⟩
            · rw [htop'_out p' hp'n hp'b]; exact hp'ne
            · rw [htop'_out p' hp'n hp'b, (hagree _ hp'_ltN hp'b hp'_ns).1]; exact hp'l2
            · rw [htop'_out p' hp'n hp'b, hd_out _ hp'_ns, hd_out b hb_not_sub]
              exact Nat.mul_lt_mul_of_pos_right hdp' (by omega)
      · intro hl2
        obtain ⟨⟨p', q', hte, hp'n, hq'in, hp'ne, hp'l1, hdp', hrcpq⟩,
            ⟨x, w, hxin, hxm, hwne, hwl1, htew⟩⟩ := hfb.2.2.2 hl2
        have hxlt := (active_verts_props h.base b hb_act).2.1 x hxin
        have hwlt := (h.base.mate_ok.2 x hxlt w hxm).1
        have hp'b : s.top.getD p' p' ≠ bId := fun heq => by rw [heq, hlbl] at hp'l1; omega
        have hwb : s.top.getD w w ≠ bId := fun heq => by rw [heq, hlbl] at hwl1; omega
        have hp'_top := (isTopBlossom_eq_true_iff (s := s)).mpr ⟨p', hp'n, rfl⟩
        have hw_top := (isTopBlossom_eq_true_iff (s := s)).mpr ⟨w, hwlt, rfl⟩
        have hp'_ns : s.top.getD p' p' ∉ B.subs := fun hs => by
          rw [hsub_not_top_old _ hs] at hp'_top; cases hp'_top
        have hw_ns : s.top.getD w w ∉ B.subs := fun hs => by
          rw [hsub_not_top_old _ hs] at hw_top; cases hw_top
        have hp'_ltN : s.top.getD p' p' < N := by
          rcases (h.base.top_inv.2.1 p' hp'n).1 with h1 | ⟨_, h2, _⟩ <;> omega
        have hw_ltN : s.top.getD w w < N := by
          rcases (h.base.top_inv.2.1 w hwlt).1 with h1 | ⟨_, h2, _⟩ <;> omega
        refine ⟨⟨p', q', hte, hp'n, hq'in, ?_, ?_, ?_, by rw [hrc_eq]; exact hrcpq⟩,
          ⟨x, w, hxin, hxm, ?_, ?_, ?_⟩⟩
        · rw [htop'_out p' hp'n hp'b]; exact hp'ne
        · rw [htop'_out p' hp'n hp'b, (hagree _ hp'_ltN hp'b hp'_ns).1]; exact hp'l1
        · rw [htop'_out p' hp'n hp'b, hd_out _ hp'_ns, hd_out b hb_not_sub]
          exact Nat.mul_lt_mul_of_pos_right hdp' (by omega)
        · rw [htop'_out w hwlt hwb]; exact hwne
        · rw [htop'_out w hwlt hwb, (hagree _ hw_ltN hwb hw_ns).1]; exact hwl1
        · rw [htop'_out w hwlt hwb, (hagree _ hw_ltN hwb hw_ns).2]; exact htew
    -- Now split on `j % 2 == 0`:
    by_cases hj_ev : (j % 2 == 0) = true
    · -- EVEN CASE: `j = 2 * t`.
      set t := j / 2
      have hj_eq : j = 2 * t := by
        have := beq_iff_eq.mp hj_ev; omega
      have hs'_lbl_te : (s'.label, s'.treeEdge) =
          (List.range t).foldl
            (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
              let r := t - step
              let sS := B.subs.getD (2 * r - 1) 0
              let sT := B.subs.getD (2 * r - 2) 0
              let (a, b) := B.edges.getD (2 * r - 1) (0, 0)
              let (c', d') := B.edges.getD (2 * r - 2) (0, 0)
              (((acc.1.set sS 1).set sT 2),
                ((acc.2.set sS (some (b, a))).set sT (some (d', c')))))
            (lbl1, te1) := by
        simp only [s', expandStep_eq]
        rw [hte_bId]
        dsimp only
        have hcond :
            (findSubIdx n
              (s.blossoms.set idx { s.blossoms.getD idx defaultBlossom with active := false })
              (s.blossoms.getD idx defaultBlossom).subs entry % 2 == 0) = true := hj_ev
        simp only [hcond, ↓reduceIte]
        rfl
      have hloop := expand_even_foldl B t N hbv.2.2.2.1 (by omega) hsub_lt_N lbl1 te1
        hlbl1_len hte1_len
      have hs'_lbl_eq : s'.label = ((List.range t).foldl _ (lbl1, te1)).1 :=
        congrArg Prod.fst hs'_lbl_te
      have hs'_te_eq : s'.treeEdge = ((List.range t).foldl _ (lbl1, te1)).2 :=
        congrArg Prod.snd hs'_lbl_te
      have hagree : ∀ x < N, x ≠ bId → x ∉ B.subs →
          s'.label.getD x 0 = s.label.getD x 0 ∧
          s'.treeEdge.getD x none = s.treeEdge.getD x none := by
        intro x hx hne hnot
        rw [hs'_lbl_eq, hs'_te_eq]
        have hne_m : ∀ m < 2 * t, x ≠ B.subs.getD m 0 := fun m hm heq => hnot (by
          rw [heq, getD_eq_getElem_of_lt _ m 0 (by omega)]; exact List.getElem_mem _)
        have hkp := hloop.2.2.2 x hne_m
        have hne_sj : x ≠ sj := fun heq => hnot (heq ▸ hsj_mem)
        rw [hkp.1, hkp.2, getD_set_ne lbl0 2 0 (Ne.symm hne_sj),
          getD_set_ne te0 _ none (Ne.symm hne_sj),
          hlbl0_out x hx hne hnot, hte0_out x hx hne hnot]
        exact ⟨rfl, rfl⟩
      -- Values on `B.subs[m]` (`m < L`):
      have hsj_vals : s'.label.getD sj 0 = 2 ∧ s'.treeEdge.getD sj none = some (p, entry) := by
        rw [hs'_lbl_eq, hs'_te_eq]
        have hkp := hloop.2.2.2 sj fun m hm heq => by
          have := hsub_inj j m hj_lt (by omega) heq; omega
        rw [hkp.1, hkp.2, getD_set_eq lbl0 sj 2 0 (by omega),
          getD_set_eq te0 sj (some (p, entry)) none (by omega)]
        exact ⟨rfl, rfl⟩
      have hs0_lbl : s'.label.getD (B.subs.getD 0 0) 0 = 2 := by
        by_cases ht0 : t = 0
        · have hj0 : j = 0 := by omega
          simpa [sj, hj0] using hsj_vals.1
        · have h1 := hloop.2.2.1 1 (by omega) (by omega)
          rw [hs'_lbl_eq]; exact h1.2.2.1
      have hoff_vals : ∀ m, 2 * t < m → m < L →
          s'.label.getD (B.subs.getD m 0) 0 = 0 ∧
          s'.treeEdge.getD (B.subs.getD m 0) none = none := by
        intro m hm1 hm2
        rw [hs'_lbl_eq, hs'_te_eq]
        have hkp := hloop.2.2.2 (B.subs.getD m 0) fun m' hm' heq => by
          have := hsub_inj m m' hm2 (by omega) heq; omega
        have hne_sj : sj ≠ B.subs.getD m 0 := fun heq => by
          have := hsub_inj j m hj_lt hm2 heq; omega
        have hmm : B.subs.getD m 0 ∈ B.subs := by
          rw [getD_eq_getElem_of_lt _ m 0 hm2]; exact List.getElem_mem _
        rw [hkp.1, hkp.2, getD_set_ne lbl0 2 0 hne_sj, getD_set_ne te0 _ none hne_sj,
          hlbl0_in _ hmm, hte0_in _ hmm]
        exact ⟨rfl, rfl⟩
      -- Define `depth'` for Even case:
      set depth' : ℕ → ℕ := fun x =>
        if x ∈ B.subs then depth bId * (L + 2) + (j - B.subs.idxOf x) else depth x * (L + 2)
      have hd_sub : ∀ m < L, depth' (B.subs.getD m 0) = depth bId * (L + 2) + (j - m) := by
        intro m hm
        have hmem : B.subs.getD m 0 ∈ B.subs := by
          rw [getD_eq_getElem_of_lt _ m 0 hm]; exact List.getElem_mem _
        dsimp only [depth']
        simp only [hmem, ↓reduceIte]
        rw [idxOf_getD_of_nodup hbv.2.2.2.1 hm 0]
      have hd_out : ∀ x, x ∉ B.subs → depth' x = depth x * (L + 2) := fun x hx => by
        dsimp only [depth']; simp only [hx, ↓reduceIte]
      have hd_s0 : depth' (B.subs.getD 0 0) < (depth bId + 1) * (L + 2) := by
        rw [hd_sub 0 (by omega)]
        have hj_l2 : j - 0 < L + 2 := by omega
        calc depth bId * (L + 2) + (j - 0) < depth bId * (L + 2) + (L + 2) :=
              Nat.add_lt_add_left hj_l2 _
          _ = (depth bId + 1) * (L + 2) := (Nat.succ_mul (depth bId) (L + 2)).symm
      refine ⟨by rw [hs'_lbl_eq]; exact hloop.1, by rw [hs'_te_eq]; exact hloop.2.1, hagree,
        ⟨depth', fun b htb => ?_⟩⟩
      rcases (htop'_iff b).mp htb with hbs | ⟨htb_old, hbne⟩
      · -- `b ∈ B.subs`: let `b = B.subs.getD m 0` with `m < L`.
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hbs
        rw [← getD_eq_getElem_of_lt B.subs m 0 hm]
        have hsm_ne : B.subs.getD m 0 ≠ bId := by
          have := hsub_lt_bId _ hbs
          rw [← getD_eq_getElem_of_lt B.subs m 0 hm] at this; omega
        rw [hs'_bloss, hs'_y, hs'_mate, hs'_top, hvertsOf_ne _ hsm_ne]
        by_cases hm_gt : 2 * t < m
        · -- Off-path `Free` (`0`): paired with `m+1` (if `m` odd) or `m-1` (if `m` even).
          have hoff := hoff_vals m hm_gt hm
          rw [hoff.1, hoff.2]
          refine ⟨Or.inl rfl, fun _ => ⟨rfl, ?_⟩, fun h1 => by omega, fun h2 => by omega⟩
          set r' := (m - 1) / 2
          have hr'_lt : r' < B.subs.length / 2 := by omega
          have he := hbv.2.2.2.2.2.2.2.2.1 (2 * r' + 1) (by omega)
          have hmt := hbv.2.2.2.2.2.2.2.2.2.1 r' hr'_lt
          rw [Nat.mod_eq_of_lt (by omega : 2 * r' + 1 + 1 < L)] at he
          set e := B.edges.getD (2 * r' + 1) (0, 0)
          have hmem1 : B.subs.getD (2 * r' + 1) 0 ∈ B.subs := by
            rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
          have hmem2 : B.subs.getD (2 * r' + 2) 0 ∈ B.subs := by
            rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
          by_cases hm_odd : m = 2 * r' + 1
          · have h2_gt : 2 * t < 2 * r' + 2 := by omega
            have hne12 : B.subs.getD (2 * r' + 2) 0 ≠ B.subs.getD m 0 := fun heq => by
              have := hsub_inj (2 * r' + 2) m (by omega) hm heq; omega
            refine ⟨e.1, e.2, hm_odd ▸ he.1, hmt.1, ?_, ?_⟩
            · rw [htop'_in _ hmem2 e.2 he.2.1]; exact hne12
            · rw [htop'_in _ hmem2 e.2 he.2.1]; exact (hoff_vals _ h2_gt (by omega)).1
          · have hm_ev : m = 2 * r' + 2 := by omega
            have h1_gt : 2 * t < 2 * r' + 1 := by omega
            have hne21 : B.subs.getD (2 * r' + 1) 0 ≠ B.subs.getD m 0 := fun heq => by
              have := hsub_inj (2 * r' + 1) m (by omega) hm heq; omega
            refine ⟨e.2, e.1, hm_ev ▸ he.2.1, hmt.2, ?_, ?_⟩
            · rw [htop'_in _ hmem1 e.1 he.1]; exact hne21
            · rw [htop'_in _ hmem1 e.1 he.1]; exact (hoff_vals _ h1_gt (by omega)).1
        · by_cases hm_even : m % 2 = 0
          · -- On-path `T` (`2`), `m = 2 * r` with `r ≤ t`.
            set r := m / 2
            have hmr : m = 2 * r := by omega
            have hrt : r ≤ t := by omega
            have hlbl_m : s'.label.getD (B.subs.getD m 0) 0 = 2 := by
              by_cases hreq : r = t
              · have hmj : m = j := by omega
                rw [hmj]; exact hsj_vals.1
              · have hlp := hloop.2.2.1 (r + 1) (by omega) (by omega)
                rw [hs'_lbl_eq, show m = 2 * (r + 1) - 2 by omega]; exact hlp.2.2.1
            rw [hlbl_m]
            refine ⟨Or.inr (Or.inr rfl), fun h0 => by omega, fun h1 => by omega, fun _ => ⟨?_, ?_⟩⟩
            · -- Incoming `S`-parent edge of `subs[m]`:
              by_cases hreq : r = t
              · have hmj : m = j := by omega
                rw [hmj]
                have hp_top_old := (isTopBlossom_eq_true_iff (s := s)).mpr ⟨p, hpn, rfl⟩
                have hp_ns : s.top.getD p p ∉ B.subs := fun hs => by
                  rw [hsub_not_top_old _ hs] at hp_top_old; cases hp_top_old
                have hp_ltN : s.top.getD p p < N := by
                  rcases (h.base.top_inv.2.1 p hpn).1 with h1 | ⟨_, h2, _⟩ <;> omega
                refine ⟨p, entry, hsj_vals.2, hpn, hentry_sj_old, ?_, ?_, ?_,
                  by rw [hrc_eq]; exact hrc_pe⟩
                · rw [htop'_out p hpn hpne_bId]; intro heq; exact hp_ns (heq ▸ hsj_mem)
                · rw [htop'_out p hpn hpne_bId, (hagree _ hp_ltN hpne_bId hp_ns).1]; exact hpl1
                · rw [htop'_out p hpn hpne_bId, hd_out _ hp_ns, hd_sub j hj_lt, Nat.sub_self,
                    add_zero]
                  exact Nat.mul_lt_mul_of_pos_right hdp_bId (by omega)
              · have hlp := hloop.2.2.1 (r + 1) (by omega) (by omega)
                have hte_m : s'.treeEdge.getD (B.subs.getD m 0) none =
                    some ((B.edges.getD m (0, 0)).2, (B.edges.getD m (0, 0)).1) := by
                  rw [hs'_te_eq, show m = 2 * (r + 1) - 2 by omega]; exact hlp.2.2.2
                have he := hbv.2.2.2.2.2.2.2.2.1 m hm
                rw [Nat.mod_eq_of_lt (by omega : m + 1 < L)] at he
                set e := B.edges.getD m (0, 0)
                have hmem_m1 : B.subs.getD (m + 1) 0 ∈ B.subs := by
                  rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
                have he1_lt : e.1 < n := (active_verts_props h.base _
                  (hsub_act_old _ (by
                    rw [getD_eq_getElem_of_lt _ m 0 hm]; exact List.getElem_mem _))).2.1
                  e.1 he.1
                have he2_lt : e.2 < n := (active_verts_props h.base _
                  (hsub_act_old _ hmem_m1)).2.1 e.2 he.2.1
                have hne_m1 : B.subs.getD (m + 1) 0 ≠ B.subs.getD m 0 := fun heq => by
                  have := hsub_inj (m + 1) m (by omega) hm heq; omega
                refine ⟨e.2, e.1, hte_m, he2_lt, he.1, ?_, ?_, ?_, ?_⟩
                · rw [htop'_in _ hmem_m1 e.2 he.2.1]; exact hne_m1
                · rw [htop'_in _ hmem_m1 e.2 he.2.1, hs'_lbl_eq,
                    show m + 1 = 2 * (r + 1) - 1 by omega]
                  exact hlp.1
                · rw [htop'_in _ hmem_m1 e.2 he.2.1, hd_sub (m + 1) (by omega), hd_sub m hm]
                  omega
                · rw [hrc_eq, reducedCost_symm (hsym e.2 he2_lt e.1 he1_lt)]; exact he.2.2
            · -- Outgoing matched `S`-child of `subs[m]`:
              by_cases hr0 : r = 0
              · have hm0 : m = 0 := by omega
                rw [hm0]
                have hw_top := (isTopBlossom_eq_true_iff (s := s)).mpr ⟨wOut, hwOut_lt, rfl⟩
                have hw_ns : s.top.getD wOut wOut ∉ B.subs := fun hs => by
                  rw [hsub_not_top_old _ hs] at hw_top; cases hw_top
                have hw_ltN : s.top.getD wOut wOut < N := by
                  rcases (h.base.top_inv.2.1 wOut hwOut_lt).1 with h1 | ⟨_, h2, _⟩ <;> omega
                have hs0_mem : B.subs.getD 0 0 ∈ B.subs := by
                  rw [getD_eq_getElem_of_lt _ 0 0 (by omega)]; exact List.getElem_mem _
                refine ⟨xOut, wOut, hxOut_in_s0, hmxOut, ?_, ?_, ?_⟩
                · rw [htop'_out wOut hwOut_lt hwOut_ne]; intro heq; exact hw_ns (heq ▸ hs0_mem)
                · rw [htop'_out wOut hwOut_lt hwOut_ne, (hagree _ hw_ltN hwOut_ne hw_ns).1]
                  exact hwOut_l1
                · rw [htop'_out wOut hwOut_lt hwOut_ne, (hagree _ hw_ltN hwOut_ne hw_ns).2]
                  exact hte_wOut
              · have hlp := hloop.2.2.1 r (by omega) hrt
                have he := hbv.2.2.2.2.2.2.2.2.1 (2 * r - 1) (by omega)
                have hmt := hbv.2.2.2.2.2.2.2.2.2.1 (r - 1) (by omega)
                rw [show 2 * (r - 1) + 1 = 2 * r - 1 by omega] at hmt
                rw [show (2 * r - 1 + 1) % L = m by rw [Nat.mod_eq_of_lt (by omega)]; omega] at he
                set e := B.edges.getD (2 * r - 1) (0, 0)
                have hmem_prev : B.subs.getD (2 * r - 1) 0 ∈ B.subs := by
                  rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
                have hne_prev : B.subs.getD (2 * r - 1) 0 ≠ B.subs.getD m 0 := fun heq => by
                  have := hsub_inj (2 * r - 1) m (by omega) hm heq; omega
                refine ⟨e.2, e.1, he.2.1, hmt.2, ?_, ?_, ?_⟩
                · rw [htop'_in _ hmem_prev e.1 he.1]; exact hne_prev
                · rw [htop'_in _ hmem_prev e.1 he.1, hs'_lbl_eq]; exact hlp.1
                · rw [htop'_in _ hmem_prev e.1 he.1, hs'_te_eq]; exact hlp.2.1
          · -- On-path `S` (`1`), `m = 2 * r - 1` with `1 ≤ r ≤ t`.
            set r := (m + 1) / 2
            have hmr : m = 2 * r - 1 := by omega
            have hr1 : 1 ≤ r := by omega
            have hrt : r ≤ t := by omega
            have hlp := hloop.2.2.1 r hr1 hrt
            have hlbl_m : s'.label.getD (B.subs.getD m 0) 0 = 1 := by
              rw [hs'_lbl_eq, hmr]; exact hlp.1
            rw [hlbl_m, hmr]
            refine ⟨Or.inr (Or.inl rfl), fun h0 => by omega, fun _ => Or.inr ?_, fun h2 => by omega⟩
            have he := hbv.2.2.2.2.2.2.2.2.1 (2 * r - 1) (by omega)
            have hmt := hbv.2.2.2.2.2.2.2.2.2.1 (r - 1) (by omega)
            rw [show 2 * (r - 1) + 1 = 2 * r - 1 by omega] at hmt
            rw [show (2 * r - 1 + 1) % L = 2 * r by rw [Nat.mod_eq_of_lt (by omega)]; omega] at he
            set e := B.edges.getD (2 * r - 1) (0, 0)
            have hmem_nxt : B.subs.getD (2 * r) 0 ∈ B.subs := by
              rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
            have he2_lt : e.2 < n := (active_verts_props h.base _
              (hsub_act_old _ hmem_nxt)).2.1 e.2 he.2.1
            have hne_nxt : B.subs.getD (2 * r) 0 ≠ B.subs.getD (2 * r - 1) 0 := fun heq => by
              have := hsub_inj (2 * r) (2 * r - 1) (by omega) (by omega) heq; omega
            have hlbl_2r : s'.label.getD (B.subs.getD (2 * r) 0) 0 = 2 := by
              by_cases hreq : r = t
              · rw [show 2 * r = j by omega]; exact hsj_vals.1
              · have hlp' := hloop.2.2.1 (r + 1) (by omega) (by omega)
                rw [hs'_lbl_eq, show 2 * r = 2 * (r + 1) - 2 by omega]; exact hlp'.2.2.1
            refine ⟨e.2, e.1, by rw [hs'_te_eq]; exact hlp.2.1, he2_lt, he.1, ?_, ?_, ?_, hmt.2⟩
            · rw [htop'_in _ hmem_nxt e.2 he.2.1]; exact hne_nxt
            · rw [htop'_in _ hmem_nxt e.2 he.2.1]; exact hlbl_2r
            · rw [htop'_in _ hmem_nxt e.2 he.2.1, hd_sub (2 * r) (by omega),
                hd_sub (2 * r - 1) (by omega)]
              omega
      · exact hout_forest depth' hagree hs0_lbl hd_out hd_s0 b htb_old hbne
    · -- ODD CASE: `j = 2 * t + 1`.
      set t := j / 2
      have hj_eq : j = 2 * t + 1 := by
        have : j % 2 ≠ 0 := fun h0 => hj_ev (beq_iff_eq.mpr h0)
        omega
      have htk : t < k := by omega
      have hs'_lbl_te : (s'.label, s'.treeEdge) =
          (List.range (k - t)).foldl
            (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
              let r := t + step
              let sS := B.subs.getD (2 * r + 2) 0
              let sT := B.subs.getD ((2 * r + 3) % L) 0
              let (a, b) := B.edges.getD (2 * r + 1) (0, 0)
              let (c', d') := B.edges.getD (2 * r + 2) (0, 0)
              (((acc.1.set sS 1).set sT 2),
                ((acc.2.set sS (some (a, b))).set sT (some (c', d')))))
            (lbl1, te1) := by
        simp only [s', expandStep_eq]
        rw [hte_bId]
        dsimp only
        have hcond :
            ¬ (findSubIdx n
              (s.blossoms.set idx { s.blossoms.getD idx defaultBlossom with active := false })
              (s.blossoms.getD idx defaultBlossom).subs entry % 2 == 0) = true := hj_ev
        simp only [hcond]
        rfl
      have hloop := expand_odd_foldl B t k N hbv.2.2.2.1 hL_eq htk hsub_lt_N lbl1 te1
        hlbl1_len hte1_len
      have hs'_lbl_eq : s'.label = ((List.range (k - t)).foldl _ (lbl1, te1)).1 :=
        congrArg Prod.fst hs'_lbl_te
      have hs'_te_eq : s'.treeEdge = ((List.range (k - t)).foldl _ (lbl1, te1)).2 :=
        congrArg Prod.snd hs'_lbl_te
      have hmod_val : ∀ r < k, (2 * r + 3) % L = if r + 1 = k then 0 else 2 * r + 3 := by
        intro r hr
        by_cases hlast : r + 1 = k
        · simp only [hlast, ↓reduceIte]; rw [show 2 * r + 3 = L by omega, Nat.mod_self]
        · simp only [hlast, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
      have hagree : ∀ x < N, x ≠ bId → x ∉ B.subs →
          s'.label.getD x 0 = s.label.getD x 0 ∧
          s'.treeEdge.getD x none = s.treeEdge.getD x none := by
        intro x hx hne hnot
        rw [hs'_lbl_eq, hs'_te_eq]
        have hkp := hloop.2.2.2 x fun r hr1 hr2 =>
          ⟨fun heq => hnot (by
              rw [heq, getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _),
           fun heq => hnot (by
              rw [heq, getD_eq_getElem_of_lt _ _ 0 (Nat.mod_lt _ (by omega))]
              exact List.getElem_mem _)⟩
        have hne_sj : x ≠ sj := fun heq => hnot (heq ▸ hsj_mem)
        rw [hkp.1, hkp.2, getD_set_ne lbl0 2 0 (Ne.symm hne_sj),
          getD_set_ne te0 _ none (Ne.symm hne_sj),
          hlbl0_out x hx hne hnot, hte0_out x hx hne hnot]
        exact ⟨rfl, rfl⟩
      have hsj_vals : s'.label.getD sj 0 = 2 ∧ s'.treeEdge.getD sj none = some (p, entry) := by
        rw [hs'_lbl_eq, hs'_te_eq]
        have hkp := hloop.2.2.2 sj fun r hr1 hr2 =>
          ⟨fun heq => by have := hsub_inj j (2 * r + 2) hj_lt (by omega) heq; omega,
           fun heq => by
             have hidx := hsub_inj j ((2 * r + 3) % L) hj_lt (Nat.mod_lt _ (by omega)) heq
             rw [hmod_val r hr2] at hidx; split_ifs at hidx <;> omega⟩
        rw [hkp.1, hkp.2, getD_set_eq lbl0 sj 2 0 (by omega),
          getD_set_eq te0 sj (some (p, entry)) none (by omega)]
        exact ⟨rfl, rfl⟩
      have hs0_vals : s'.label.getD (B.subs.getD 0 0) 0 = 2 ∧
          s'.treeEdge.getD (B.subs.getD 0 0) none = some (B.edges.getD (2 * k) (0, 0)) := by
        have hlp := hloop.2.2.1 (k - 1) (by omega) (by omega)
        have hmod0 : (2 * (k - 1) + 3) % L = 0 := by
          rw [show 2 * (k - 1) + 3 = L by omega, Nat.mod_self]
        rw [hmod0, show 2 * (k - 1) + 2 = 2 * k by omega] at hlp
        rw [hs'_lbl_eq, hs'_te_eq]; exact ⟨hlp.2.2.1, hlp.2.2.2⟩
      have hoff_vals : ∀ m, 1 ≤ m → m ≤ 2 * t →
          s'.label.getD (B.subs.getD m 0) 0 = 0 ∧
          s'.treeEdge.getD (B.subs.getD m 0) none = none := by
        intro m hm1 hm2
        rw [hs'_lbl_eq, hs'_te_eq]
        have hkp := hloop.2.2.2 (B.subs.getD m 0) fun r hr1 hr2 =>
          ⟨fun heq => by have := hsub_inj m (2 * r + 2) (by omega) (by omega) heq; omega,
           fun heq => by
             have hidx := hsub_inj m ((2 * r + 3) % L) (by omega) (Nat.mod_lt _ (by omega)) heq
             rw [hmod_val r hr2] at hidx; split_ifs at hidx <;> omega⟩
        have hne_sj : sj ≠ B.subs.getD m 0 := fun heq => by
          have := hsub_inj j m hj_lt (by omega) heq; omega
        have hmm : B.subs.getD m 0 ∈ B.subs := by
          rw [getD_eq_getElem_of_lt _ m 0 (by omega)]; exact List.getElem_mem _
        rw [hkp.1, hkp.2, getD_set_ne lbl0 2 0 hne_sj, getD_set_ne te0 _ none hne_sj,
          hlbl0_in _ hmm, hte0_in _ hmm]
        exact ⟨rfl, rfl⟩
      -- Define `depth'` for Odd case:
      set depth' : ℕ → ℕ := fun x =>
        if x ∈ B.subs then
          depth bId * (L + 2) + (if B.subs.idxOf x = 0 then L - j else B.subs.idxOf x - j)
        else depth x * (L + 2)
      have hd_sub : ∀ m < L, depth' (B.subs.getD m 0) =
          depth bId * (L + 2) + (if m = 0 then L - j else m - j) := by
        intro m hm
        have hmem : B.subs.getD m 0 ∈ B.subs := by
          rw [getD_eq_getElem_of_lt _ m 0 hm]; exact List.getElem_mem _
        dsimp only [depth']
        simp only [hmem, ↓reduceIte]
        rw [idxOf_getD_of_nodup hbv.2.2.2.1 hm 0]
      have hd_out : ∀ x, x ∉ B.subs → depth' x = depth x * (L + 2) := fun x hx => by
        dsimp only [depth']; simp only [hx, ↓reduceIte]
      have hd_s0 : depth' (B.subs.getD 0 0) < (depth bId + 1) * (L + 2) := by
        rw [hd_sub 0 (by omega)]; simp only [↓reduceIte]
        have hlj : L - j < L + 2 := by omega
        calc depth bId * (L + 2) + (L - j) < depth bId * (L + 2) + (L + 2) :=
              Nat.add_lt_add_left hlj _
          _ = (depth bId + 1) * (L + 2) := (Nat.succ_mul (depth bId) (L + 2)).symm
      refine ⟨by rw [hs'_lbl_eq]; exact hloop.1, by rw [hs'_te_eq]; exact hloop.2.1, hagree,
        ⟨depth', fun b htb => ?_⟩⟩
      rcases (htop'_iff b).mp htb with hbs | ⟨htb_old, hbne⟩
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hbs
        rw [← getD_eq_getElem_of_lt B.subs m 0 hm]
        have hsm_ne : B.subs.getD m 0 ≠ bId := by
          have := hsub_lt_bId _ hbs
          rw [← getD_eq_getElem_of_lt B.subs m 0 hm] at this; omega
        rw [hs'_bloss, hs'_y, hs'_mate, hs'_top, hvertsOf_ne _ hsm_ne]
        by_cases hm_off : 1 ≤ m ∧ m ≤ 2 * t
        · -- Off-path `Free` (`0`): paired `(2*r'+1, 2*r'+2)` with `r' < t`.
          have hoff := hoff_vals m hm_off.1 hm_off.2
          rw [hoff.1, hoff.2]
          refine ⟨Or.inl rfl, fun _ => ⟨rfl, ?_⟩, fun h1 => by omega, fun h2 => by omega⟩
          set r' := (m - 1) / 2
          have hr'_lt : r' < B.subs.length / 2 := by omega
          have he := hbv.2.2.2.2.2.2.2.2.1 (2 * r' + 1) (by omega)
          have hmt := hbv.2.2.2.2.2.2.2.2.2.1 r' hr'_lt
          rw [Nat.mod_eq_of_lt (by omega : 2 * r' + 1 + 1 < L)] at he
          set e := B.edges.getD (2 * r' + 1) (0, 0)
          have hmem1 : B.subs.getD (2 * r' + 1) 0 ∈ B.subs := by
            rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
          have hmem2 : B.subs.getD (2 * r' + 2) 0 ∈ B.subs := by
            rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
          by_cases hm_odd : m = 2 * r' + 1
          · have hne12 : B.subs.getD (2 * r' + 2) 0 ≠ B.subs.getD m 0 := fun heq => by
              have := hsub_inj (2 * r' + 2) m (by omega) hm heq; omega
            refine ⟨e.1, e.2, hm_odd ▸ he.1, hmt.1, ?_, ?_⟩
            · rw [htop'_in _ hmem2 e.2 he.2.1]; exact hne12
            · rw [htop'_in _ hmem2 e.2 he.2.1]; exact (hoff_vals _ (by omega) (by omega)).1
          · have hm_ev : m = 2 * r' + 2 := by omega
            have hne21 : B.subs.getD (2 * r' + 1) 0 ≠ B.subs.getD m 0 := fun heq => by
              have := hsub_inj (2 * r' + 1) m (by omega) hm heq; omega
            refine ⟨e.2, e.1, hm_ev ▸ he.2.1, hmt.2, ?_, ?_⟩
            · rw [htop'_in _ hmem1 e.1 he.1]; exact hne21
            · rw [htop'_in _ hmem1 e.1 he.1]; exact (hoff_vals _ (by omega) (by omega)).1
        · by_cases hm0 : m = 0
          · -- `m = 0` (`T`, incoming from `2*k`, outgoing `(xOut, wOut)`):
            rw [hm0, hs0_vals.1]
            refine ⟨Or.inr (Or.inr rfl), fun h0 => by omega, fun h1 => by omega, fun _ => ⟨?_, ?_⟩⟩
            · have he := hbv.2.2.2.2.2.2.2.2.1 (2 * k) (by omega)
              rw [show (2 * k + 1) % L = 0 by rw [← hL_eq, Nat.mod_self]] at he
              set e := B.edges.getD (2 * k) (0, 0)
              have hmem2k : B.subs.getD (2 * k) 0 ∈ B.subs := by
                rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
              have he1_lt : e.1 < n := (active_verts_props h.base _
                (hsub_act_old _ hmem2k)).2.1 e.1 he.1
              have hne2k : B.subs.getD (2 * k) 0 ≠ B.subs.getD 0 0 := fun heq => by
                have := hsub_inj (2 * k) 0 (by omega) (by omega) heq; omega
              have hlp := hloop.2.2.1 (k - 1) (by omega) (by omega)
              refine ⟨e.1, e.2, hs0_vals.2, he1_lt, he.2.1, ?_, ?_, ?_,
                by rw [hrc_eq]; exact he.2.2⟩
              · rw [htop'_in _ hmem2k e.1 he.1]; exact hne2k
              · rw [htop'_in _ hmem2k e.1 he.1, hs'_lbl_eq,
                  show 2 * k = 2 * (k - 1) + 2 by omega]
                exact hlp.1
              · rw [htop'_in _ hmem2k e.1 he.1, hd_sub (2 * k) (by omega), hd_sub 0 (by omega)]
                have h2k_ne : 2 * k ≠ 0 := by omega
                simp only [h2k_ne, ↓reduceIte]; omega
            · have hw_top := (isTopBlossom_eq_true_iff (s := s)).mpr ⟨wOut, hwOut_lt, rfl⟩
              have hw_ns : s.top.getD wOut wOut ∉ B.subs := fun hs => by
                rw [hsub_not_top_old _ hs] at hw_top; cases hw_top
              have hw_ltN : s.top.getD wOut wOut < N := by
                rcases (h.base.top_inv.2.1 wOut hwOut_lt).1 with h1 | ⟨_, h2, _⟩ <;> omega
              have hs0_mem : B.subs.getD 0 0 ∈ B.subs := by
                rw [getD_eq_getElem_of_lt _ 0 0 (by omega)]; exact List.getElem_mem _
              refine ⟨xOut, wOut, hxOut_in_s0, hmxOut, ?_, ?_, ?_⟩
              · rw [htop'_out wOut hwOut_lt hwOut_ne]; intro heq; exact hw_ns (heq ▸ hs0_mem)
              · rw [htop'_out wOut hwOut_lt hwOut_ne, (hagree _ hw_ltN hwOut_ne hw_ns).1]
                exact hwOut_l1
              · rw [htop'_out wOut hwOut_lt hwOut_ne, (hagree _ hw_ltN hwOut_ne hw_ns).2]
                exact hte_wOut
          · have hm_ge : j ≤ m := by omega
            by_cases hm_odd : m % 2 = 1
            · -- On-path `T` (`2`), `m = 2 * r + 1` with `t ≤ r < k`:
              set r := m / 2
              have hmr : m = 2 * r + 1 := by omega
              have hrt : t ≤ r := by omega
              have hrk : r < k := by omega
              have hlbl_m : s'.label.getD (B.subs.getD m 0) 0 = 2 := by
                by_cases hreq : r = t
                · rw [show m = j by omega]; exact hsj_vals.1
                · have hlp := hloop.2.2.1 (r - 1) (by omega) (by omega)
                  have hmod_m : (2 * (r - 1) + 3) % L = m := by
                    rw [show 2 * (r - 1) + 3 = m by omega, Nat.mod_eq_of_lt hm]
                  rw [hmod_m] at hlp
                  rw [hs'_lbl_eq]; exact hlp.2.2.1
              rw [hlbl_m]
              refine ⟨Or.inr (Or.inr rfl), fun h0 => by omega, fun h1 => by omega,
                fun _ => ⟨?_, ?_⟩⟩
              · -- Incoming `S`-parent:
                by_cases hreq : r = t
                · rw [show m = j by omega]
                  have hp_top_old := (isTopBlossom_eq_true_iff (s := s)).mpr ⟨p, hpn, rfl⟩
                  have hp_ns : s.top.getD p p ∉ B.subs := fun hs => by
                    rw [hsub_not_top_old _ hs] at hp_top_old; cases hp_top_old
                  have hp_ltN : s.top.getD p p < N := by
                    rcases (h.base.top_inv.2.1 p hpn).1 with h1 | ⟨_, h2, _⟩ <;> omega
                  refine ⟨p, entry, hsj_vals.2, hpn, hentry_sj_old, ?_, ?_, ?_,
                    by rw [hrc_eq]; exact hrc_pe⟩
                  · rw [htop'_out p hpn hpne_bId]; intro heq; exact hp_ns (heq ▸ hsj_mem)
                  · rw [htop'_out p hpn hpne_bId, (hagree _ hp_ltN hpne_bId hp_ns).1]; exact hpl1
                  · rw [htop'_out p hpn hpne_bId, hd_out _ hp_ns, hd_sub j hj_lt]
                    have hj_ne0 : j ≠ 0 := by omega
                    simp only [hj_ne0, ↓reduceIte, Nat.sub_self, add_zero]
                    exact Nat.mul_lt_mul_of_pos_right hdp_bId (by omega)
                · have hlp := hloop.2.2.1 (r - 1) (by omega) (by omega)
                  have hmod_m : (2 * (r - 1) + 3) % L = m := by
                    rw [show 2 * (r - 1) + 3 = m by omega, Nat.mod_eq_of_lt hm]
                  rw [hmod_m, show 2 * (r - 1) + 2 = 2 * r by omega] at hlp
                  have he := hbv.2.2.2.2.2.2.2.2.1 (2 * r) (by omega)
                  rw [show (2 * r + 1) % L = m by rw [← hmr, Nat.mod_eq_of_lt hm]] at he
                  set e := B.edges.getD (2 * r) (0, 0)
                  have hmem2r : B.subs.getD (2 * r) 0 ∈ B.subs := by
                    rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
                  have he1_lt : e.1 < n := (active_verts_props h.base _
                    (hsub_act_old _ hmem2r)).2.1 e.1 he.1
                  have hne2r : B.subs.getD (2 * r) 0 ≠ B.subs.getD m 0 := fun heq => by
                    have := hsub_inj (2 * r) m (by omega) hm heq; omega
                  refine ⟨e.1, e.2, by rw [hs'_te_eq]; exact hlp.2.2.2, he1_lt, he.2.1, ?_, ?_, ?_,
                    by rw [hrc_eq]; exact he.2.2⟩
                  · rw [htop'_in _ hmem2r e.1 he.1]; exact hne2r
                  · rw [htop'_in _ hmem2r e.1 he.1, hs'_lbl_eq]; exact hlp.1
                  · rw [htop'_in _ hmem2r e.1 he.1, hd_sub (2 * r) (by omega), hd_sub m hm]
                    have h2r_ne : 2 * r ≠ 0 := by omega
                    simp only [h2r_ne, hm0, ↓reduceIte]; omega
              · -- Outgoing matched `S`-child `subs[2 * r + 2]`:
                have hlp := hloop.2.2.1 r hrt hrk
                have he := hbv.2.2.2.2.2.2.2.2.1 m hm
                have hmt := hbv.2.2.2.2.2.2.2.2.2.1 r (by omega)
                rw [← hmr] at hmt
                rw [show (m + 1) % L = 2 * r + 2 by rw [Nat.mod_eq_of_lt (by omega)]; omega] at he
                set e := B.edges.getD m (0, 0)
                have hmem_nxt : B.subs.getD (2 * r + 2) 0 ∈ B.subs := by
                  rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
                have hne_nxt : B.subs.getD (2 * r + 2) 0 ≠ B.subs.getD m 0 := fun heq => by
                  have := hsub_inj (2 * r + 2) m (by omega) hm heq; omega
                refine ⟨e.1, e.2, he.1, hmt.1, ?_, ?_, ?_⟩
                · rw [htop'_in _ hmem_nxt e.2 he.2.1]; exact hne_nxt
                · rw [htop'_in _ hmem_nxt e.2 he.2.1, hs'_lbl_eq]; exact hlp.1
                · rw [htop'_in _ hmem_nxt e.2 he.2.1, hs'_te_eq]
                  dsimp only [e]; rw [hmr]; exact hlp.2.1
            · -- On-path `S` (`1`), `m = 2 * r + 2` with `t ≤ r < k`:
              set r := (m - 2) / 2
              have hmr : m = 2 * r + 2 := by omega
              have hrt : t ≤ r := by omega
              have hrk : r < k := by omega
              have hlp := hloop.2.2.1 r hrt hrk
              have hlbl_m : s'.label.getD (B.subs.getD m 0) 0 = 1 := by
                rw [hs'_lbl_eq, hmr]; exact hlp.1
              rw [hlbl_m, hmr]
              refine ⟨Or.inr (Or.inl rfl), fun h0 => by omega, fun _ => Or.inr ?_,
                fun h2 => by omega⟩
              have he := hbv.2.2.2.2.2.2.2.2.1 (2 * r + 1) (by omega)
              have hmt := hbv.2.2.2.2.2.2.2.2.2.1 r (by omega)
              rw [show (2 * r + 1 + 1) % L = 2 * r + 2 by rw [Nat.mod_eq_of_lt (by omega)]] at he
              set e := B.edges.getD (2 * r + 1) (0, 0)
              have hmem_prev : B.subs.getD (2 * r + 1) 0 ∈ B.subs := by
                rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
              have he1_lt : e.1 < n := (active_verts_props h.base _
                (hsub_act_old _ hmem_prev)).2.1 e.1 he.1
              have hne_prev : B.subs.getD (2 * r + 1) 0 ≠ B.subs.getD (2 * r + 2) 0 := fun heq => by
                have := hsub_inj (2 * r + 1) (2 * r + 2) (by omega) (by omega) heq; omega
              have hlbl_prev : s'.label.getD (B.subs.getD (2 * r + 1) 0) 0 = 2 := by
                by_cases hreq : r = t
                · rw [show 2 * r + 1 = j by omega]; exact hsj_vals.1
                · have hlp' := hloop.2.2.1 (r - 1) (by omega) (by omega)
                  have hmod_p : (2 * (r - 1) + 3) % L = 2 * r + 1 := by
                    rw [show 2 * (r - 1) + 3 = 2 * r + 1 by omega, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod_p] at hlp'
                  rw [hs'_lbl_eq]; exact hlp'.2.2.1
              refine ⟨e.1, e.2, by rw [hs'_te_eq]; exact hlp.2.1, he1_lt, he.2.1, ?_, ?_, ?_, hmt.1⟩
              · rw [htop'_in _ hmem_prev e.1 he.1]; exact hne_prev
              · rw [htop'_in _ hmem_prev e.1 he.1]; exact hlbl_prev
              · rw [htop'_in _ hmem_prev e.1 he.1, hd_sub (2 * r + 1) (by omega),
                  hd_sub (2 * r + 2) (by omega)]
                have hne1 : 2 * r + 1 ≠ 0 := by omega
                have hne2 : 2 * r + 2 ≠ 0 := by omega
                simp only [hne1, hne2, ↓reduceIte]; omega
      · exact hout_forest depth' hagree hs0_vals.1 hd_out hd_s0 b htb_old hbne
  -- Assemble `EdmondsBaseInv`, `EdmondsPhaseInv`, `activeBlossomCount`, `sVertCount`:
  have hbase' : EdmondsBaseInv n c s' :=
    { mate_ok := by rw [hs'_mate]; exact h.base.mate_ok
      y_len := by rw [hs'_y]; exact h.base.y_len
      lbl_len := by rw [hs'_bloss, hbloss'_len]; exact hlbl_te_forest.1
      te_len := by rw [hs'_bloss, hbloss'_len]; exact hlbl_te_forest.2.1
      bloss_valid := hbloss_valid'
      top_inv := htop_inv'
      dual_feas := fun u hu v hv huv => by
        rw [hs'_y, hs'_bloss, hrc_eq]; exact h.base.dual_feas u hu v hv huv
      mate_tight := fun u hu v hmv => by
        rw [hs'_mate] at hmv; rw [hs'_y, hs'_bloss, hrc_eq]; exact h.base.mate_tight u hu v hmv
      unmatched_y_nonneg := fun u hu hmu => by
        rw [hs'_mate] at hmu; rw [hs'_y]; exact h.base.unmatched_y_nonneg u hu hmu
      unmatched_parity := fun u hu v hv hmu hmv => by
        rw [hs'_mate] at hmu hmv; rw [hs'_y]; exact h.base.unmatched_parity u hu v hv hmu hmv }
  have hphase' : EdmondsPhaseInv n c s' := by
    refine ⟨hbase', by rw [hs'_aug]; exact h.not_aug, ?_, hlbl_te_forest.2.2.2⟩
    · -- `st_parity`: every vertex in `S' ∪ T'` was ALREADY in `S ∪ T` in `s`!
      intro u hu v hv hlu hlv
      rw [hs'_y]
      have hwas : ∀ x < n,
          (s'.label.getD (s'.top.getD x x) 0 = 1 ∨ s'.label.getD (s'.top.getD x x) 0 = 2) →
          (s.label.getD (s.top.getD x x) 0 = 1 ∨ s.label.getD (s.top.getD x x) 0 = 2) := by
        intro x hx hlx
        by_cases hxb : s.top.getD x x = bId
        · rw [hxb, hlbl]; exact Or.inr rfl
        · rw [hs'_top, htop'_out x hx hxb] at hlx
          have hx_top := (isTopBlossom_eq_true_iff (s := s)).mpr ⟨x, hx, rfl⟩
          have hx_ns : s.top.getD x x ∉ B.subs := fun hs => by
            rw [hsub_not_top_old _ hs] at hx_top; cases hx_top
          have hx_ltN : s.top.getD x x < N := by
            rcases (h.base.top_inv.2.1 x hx).1 with h1 | ⟨_, h2, _⟩ <;> omega
          rwa [(hlbl_te_forest.2.2.1 _ hx_ltN hxb hx_ns).1] at hlx
      exact h.st_parity u hu v hv (hwas u hu hlu) (hwas v hv hlv)
  have hact_cnt : activeBlossomCount s' + 1 = activeBlossomCount s := by
    simp only [activeBlossomCount_eq]
    rw [hs'_bloss]
    exact filter_active_set_false s.blossoms idx hidx hB_act
  have hs_mono : sVertCount n s ≤ sVertCount n s' := by
    simp only [sVertCount_eq]
    have haux : ∀ L : List ℕ, (∀ x ∈ L, x < n) →
        (L.filter fun x => s.label.getD (s.top.getD x x) 0 == 1).length ≤
        (L.filter fun x => s'.label.getD (s'.top.getD x x) 0 == 1).length := by
      intro L hL
      induction L with
      | nil => simp
      | cons a rest ih =>
        have ha : a < n := hL a List.mem_cons_self
        have ih' := ih fun x hx => hL x (List.mem_cons_of_mem a hx)
        simp only [List.filter_cons]
        by_cases ha1 : (s.label.getD (s.top.getD a a) 0 == 1) = true
        · have h1 : s.label.getD (s.top.getD a a) 0 = 1 := beq_iff_eq.mp ha1
          have hab : s.top.getD a a ≠ bId := fun heq => by rw [heq, hlbl] at h1; omega
          have ha_top := (isTopBlossom_eq_true_iff (s := s)).mpr ⟨a, ha, rfl⟩
          have ha_ns : s.top.getD a a ∉ B.subs := fun hs => by
            rw [hsub_not_top_old _ hs] at ha_top; cases ha_top
          have ha_ltN : s.top.getD a a < N := by
            rcases (h.base.top_inv.2.1 a ha).1 with h1' | ⟨_, h2, _⟩ <;> omega
          have ha1' : (s'.label.getD (s'.top.getD a a) 0 == 1) = true := by
            rw [hs'_top, htop'_out a ha hab, (hlbl_te_forest.2.2.1 _ ha_ltN hab ha_ns).1]
            exact ha1
          simp only [ha1, ha1', ↓reduceIte, List.length_cons]
          omega
        · have ha1f : (s.label.getD (s.top.getD a a) 0 == 1) = false := Bool.eq_false_iff.mpr ha1
          rw [ha1f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases ha1' : (s'.label.getD (s'.top.getD a a) 0 == 1) = true
          · simp only [ha1', ↓reduceIte, List.length_cons]; omega
          · have ha1'f : (s'.label.getD (s'.top.getD a a) 0 == 1) = false :=
              Bool.eq_false_iff.mpr ha1'
            rw [ha1'f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih'
    exact haux (List.range n) fun x hx => List.mem_range.mp hx
  refine ⟨hphase', hact_cnt, hs_mono, by rw [hs'_bloss, hbloss'_len], hs'_y, hs'_mate, ?_⟩
  intro i hi
  rw [hs'_bloss]
  by_cases hieq : i = idx
  · subst hieq; rw [hbloss'_getD_eq]
  · rw [hbloss'_getD_ne i hieq]

end Papers.arxiv_2311_17010
