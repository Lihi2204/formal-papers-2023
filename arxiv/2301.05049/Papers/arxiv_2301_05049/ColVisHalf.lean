module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, Maria Saumell, "On Voronoi
   visibility maps of 1.5D terrains with multiple viewpoints", arXiv:2301.05049,
   https://arxiv.org/abs/2301.05049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05049.ColVisCharging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rightward Colored Visibility Sweep (`colVisHalf`)

This module implements and verifies the vertex-by-vertex rightward visibility sweep (`colVisHalf`)
that forms each half of the Hurtado et al. (2014) `O(n + (m^2 + k_c) log n)` colored visibility
map algorithm.

## Main definitions

* `VisTransition`: a single viewpoint visibility transition `(q, vp, isAppear)`.
* `Terrain.colVisHalf`: sweeps terrain vertices left-to-right using an `AVLTree (Fin n)` of active
  rightward-visible viewpoints, a cached maximum viewpoint `curMax` (`O(1)` per-vertex check), and
  an `O(n)` bucket array of pending re-appearances.

## Main results

* `Terrain.colVisHalfPrefix_spec`: full loop invariant, exact visibility-set reconstruction at
  `T.xMax`, exact soundness and completeness of rightward appear/disappear transitions, and
  `O(n + (nApp + nDis + m) log n)` running-time bound.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean Cslib.DataStructure

/-- A single viewpoint visibility transition at coordinate `q` for viewpoint `vp`. -/
structure VisTransition (n : ℕ) where
  /-- The `x`-coordinate at which the visibility transition occurs. -/
  q : ℝ
  /-- The viewpoint whose visibility changes at `q`. -/
  vp : Fin n
  /-- `true` if `vp` becomes visible moving right across `q`, `false` if it disappears. -/
  isAppear : Bool

private theorem array_getD_set_self {α : Type*} (a : Array α) (i : ℕ) (x d : α)
    (h : i < a.size) : (a.set i x h).getD i d = x := by
  simp [Array.getD, h]

private theorem array_getD_set_ne {α : Type*} (a : Array α) (i j : ℕ) (x d : α)
    (h : i < a.size) (hne : i ≠ j) : (a.set i x h).getD j d = a.getD j d := by
  by_cases hj : j < a.size
  · simp only [Array.getD, hj, Array.size_set, ↓reduceDIte]
    exact Array.getElem_set_ne h hj hne
  · simp [Array.getD, hj]

private theorem nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ rest
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)] at h
      have := List.toFinset_card_le rest
      omega
    · rw [Finset.card_insert_of_notMem (by simpa using ha)] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

private theorem array_getD_replicate_self {α : Type*} (n i : ℕ) (x : α) :
    (Array.replicate n x).getD i x = x := by
  by_cases h : i < n <;> simp [Array.getD, h]

namespace Terrain

variable {n : ℕ}

/-- Build a boolean membership lookup array of size `n` from `pList` in `O(n + |pList|)` time. -/
def mkMembershipArrayAux (arr : Array Bool) : List (Fin n) → TimeM ℕ (Array Bool)
  | [] => pure arr
  | i :: rest =>
      TimeM.tick 1 >>= fun _ ↦
        let arr' := if h : i.1 < arr.size then arr.set i.1 true h else arr
        mkMembershipArrayAux arr' rest

/-- Build a boolean membership lookup array of size `n` for `pList` in `O(n + |pList|)` time. -/
def mkMembershipArray (n : ℕ) (pList : List (Fin n)) : TimeM ℕ (Array Bool) :=
  TimeM.tick n >>= fun _ ↦
    mkMembershipArrayAux (Array.replicate n false) pList

private theorem mkMembershipArrayAux_spec (arr : Array Bool) (hs : arr.size = n)
    (l : List (Fin n)) :
    (mkMembershipArrayAux arr l).time ≤ l.length ∧
    (mkMembershipArrayAux arr l).ret.size = n ∧
    (∀ i : Fin n, (mkMembershipArrayAux arr l).ret.getD i.1 false = true ↔
      arr.getD i.1 false = true ∨ i ∈ l) := by
  induction l generalizing arr with
  | nil => simp [mkMembershipArrayAux, hs]
  | cons a rest ih =>
    have ha : a.1 < arr.size := by omega
    have hsz' : (arr.set a.1 true ha).size = n := by simp [hs]
    have hrec := ih (arr.set a.1 true ha) hsz'
    simp only [mkMembershipArrayAux, ha, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick,
      TimeM.ret_bind, List.length_cons, List.mem_cons]
    refine ⟨by omega, hrec.2.1, fun i ↦ ?_⟩
    rw [hrec.2.2 i]
    by_cases hia : i = a
    · subst hia
      rw [array_getD_set_self]
      simp
    · have hne : a.1 ≠ i.1 := fun h ↦ hia (Fin.ext h.symm)
      rw [array_getD_set_ne (hne := hne)]
      tauto

theorem mkMembershipArray_spec (n : ℕ) (pList : List (Fin n)) :
    (mkMembershipArray n pList).time ≤ n + pList.length ∧
    (mkMembershipArray n pList).ret.size = n ∧
    (∀ i : Fin n, (mkMembershipArray n pList).ret.getD i.1 false = true ↔ i ∈ pList) := by
  have h := mkMembershipArrayAux_spec (Array.replicate n false) (by simp) pList
  simp only [mkMembershipArray, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
  refine ⟨by omega, h.2.1, fun i ↦ ?_⟩
  rw [h.2.2 i, array_getD_replicate_self]
  simp

/-- Push `x` onto `buckets[idx]` in `O(1)` time if `idx < buckets.size`. -/
def pushBucket {α : Type*} (buckets : Array (List α)) (idx : ℕ) (x : α) : Array (List α) :=
  if h : idx < buckets.size then
    buckets.set idx (x :: buckets[idx]) h
  else buckets

theorem pushBucket_size {α : Type*} (buckets : Array (List α)) (idx : ℕ) (x : α) :
    (pushBucket buckets idx x).size = buckets.size := by
  unfold pushBucket
  split_ifs <;> simp

private theorem pushBucket_getD_self {α : Type*} (buckets : Array (List α)) (idx : ℕ) (x : α)
    (h : idx < buckets.size) :
    (pushBucket buckets idx x).getD idx [] = x :: buckets.getD idx [] := by
  simp [pushBucket, h, Array.getD]

private theorem pushBucket_getD_ne {α : Type*} (buckets : Array (List α)) (idx j : ℕ) (x : α)
    (hne : idx ≠ j) :
    (pushBucket buckets idx x).getD j [] = buckets.getD j [] := by
  unfold pushBucket
  split_ifs with h
  · exact array_getD_set_ne buckets idx j _ [] h hne
  · rfl

/-- State carried across the vertex-by-vertex rightward sweep `colVisHalf`. -/
structure ColVisHalfState (n : ℕ) where
  /-- Active AVL tree of viewpoints currently visible to the right. -/
  V : AVLTree (Fin n)
  /-- Cached maximum index currently stored in `V`. -/
  curMax : Option (Fin n)
  /-- Per-edge bucket array scheduling future viewpoint disappearance events. -/
  buckets : Array (List (ℝ × Fin n))
  /-- Accumulated list of colored visibility transition events. -/
  evs : List (VisTransition n)

/-- Update cached maximum `curMax` after inserting `i` in `O(1)`. -/
def updateMax (curMax : Option (Fin n)) (i : Fin n) : Option (Fin n) :=
  match curMax with
  | none => some i
  | some m => some (max m i)

private theorem updateMax_eq_min_rev {V : AVLTree (Fin n)} (hv : AVLTree.Valid V)
    {curMax : Option (Fin n)} (hcm : curMax = (AVLTree.minimum V).map Fin.rev) (i : Fin n) :
    updateMax curMax i = (AVLTree.minimum (AVLTree.insert i.rev V)).map Fin.rev := by
  have hmin1 := AVLTree.minimum_spec hv.ordered
  have hmin2 := AVLTree.minimum_spec (AVLTree.valid_insert hv i.rev).ordered
  rw [AVLTree.elements_insert] at hmin2
  cases hm2 : AVLTree.minimum (AVLTree.insert i.rev V) with
  | none =>
    rw [hm2] at hmin2
    simp only [OrderedSet.LeastResult, Finset.insert_ne_empty] at hmin2
  | some r₂ =>
    rw [hm2] at hmin2
    simp only [Option.map_some]
    cases hm1 : AVLTree.minimum V with
    | none =>
      rw [hm1] at hmin1 hcm
      subst hcm
      simp only [OrderedSet.LeastResult] at hmin1
      rw [hmin1] at hmin2
      have hr2 : r₂ = i.rev := Finset.mem_singleton.mp hmin2.1
      subst hr2
      simp [updateMax]
    | some r₁ =>
      rw [hm1] at hmin1 hcm
      subst hcm
      simp only [Option.map_some, updateMax, Option.some.injEq]
      apply Fin.rev_injective
      rw [Fin.rev_rev]
      have hrev_max : (max r₁.rev i).rev = min r₁ i.rev := by
        rcases le_total r₁.rev i with h | h
        · rw [max_eq_right h, min_eq_right]
          have h' : i.rev ≤ r₁.rev.rev := Fin.rev_le_rev.mpr h
          rw [Fin.rev_rev] at h'; exact h'
        · rw [max_eq_left h, Fin.rev_rev, min_eq_left]
          have h' : r₁.rev.rev ≤ i.rev := Fin.rev_le_rev.mpr h
          rw [Fin.rev_rev] at h'; exact h'
      rw [hrev_max]
      apply le_antisymm
      · rcases Finset.mem_insert.mp hmin2.1 with rfl | hmem
        · exact min_le_right ..
        · exact le_trans (min_le_left ..) (hmin1.2 r₂ hmem)
      · exact le_min (hmin2.2 r₁ (Finset.mem_insert_of_mem hmin1.1))
          (hmin2.2 i.rev (Finset.mem_insert_self ..))

/-- Substep 1: drain all re-appearances queued in `buckets[k]`, inserting them into `V`. -/
def drainBucket (bucket : List (ℝ × Fin n)) (V : AVLTree (Fin n)) (curMax : Option (Fin n))
    (evs : List (VisTransition n)) :
    TimeM ℕ (AVLTree (Fin n) × Option (Fin n) × List (VisTransition n)) :=
  match bucket with
  | [] => pure (V, curMax, evs)
  | (q, i) :: rest =>
      avlInsertM i.rev V >>= fun V' ↦
        TimeM.tick 1 >>= fun _ ↦
          drainBucket rest V' (updateMax curMax i)
            ({ q := q, vp := i, isAppear := true } :: evs)

private theorem drainBucket_spec (bucket : List (ℝ × Fin n)) (V : AVLTree (Fin n))
    (curMax : Option (Fin n)) (evs : List (VisTransition n))
    (hv : AVLTree.Valid V) (hcm : curMax = (AVLTree.minimum V).map Fin.rev) :
    let res := drainBucket bucket V curMax evs
    res.time ≤ bucket.length * (2 * Nat.clog 2 n + 4) ∧
    AVLTree.Valid res.ret.1 ∧
    res.ret.2.1 = (AVLTree.minimum res.ret.1).map Fin.rev ∧
    (∀ r : Fin n, r ∈ AVLTree.elements res.ret.1 ↔
      r ∈ AVLTree.elements V ∨ ∃ q, (q, r.rev) ∈ bucket) ∧
    (∀ e : VisTransition n, e ∈ res.ret.2.2 ↔
      e ∈ evs ∨ (e.isAppear = true ∧ (e.q, e.vp) ∈ bucket)) ∧
    (res.ret.2.2.filter (·.isAppear)).length =
      (evs.filter (·.isAppear)).length + bucket.length ∧
    (res.ret.2.2.filter (!·.isAppear)).length = (evs.filter (!·.isAppear)).length := by
  induction bucket generalizing V curMax evs with
  | nil => simp [drainBucket, hv, hcm]
  | cons p rest ih =>
    rcases p with ⟨q, i⟩
    have hins := avlInsertM_spec hv i.rev
    have hh := avlTree_fin_height_le hv
    have hcm' := updateMax_eq_min_rev hv hcm i
    have hrec := ih (AVLTree.insert i.rev V) (updateMax curMax i)
      ({ q := q, vp := i, isAppear := true } :: evs)
      (hins.2.1 ▸ hins.2.2.1) hcm'
    dsimp only at hrec ⊢
    simp only [drainBucket, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, hins.2.1,
      List.length_cons, List.mem_cons, List.filter_cons, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hrec ⊢
    refine ⟨by have h1 := hins.1; have h2 := hrec.1; nlinarith,
      hrec.2.1, hrec.2.2.1, fun r ↦ ?_, fun e ↦ ?_, by omega, hrec.2.2.2.2.2.2⟩
    · rw [hrec.2.2.2.1, AVLTree.elements_insert, Finset.mem_insert]
      constructor
      · rintro ((rfl | hr) | ⟨q', hq'⟩)
        · exact Or.inr ⟨q, Or.inl (by simp)⟩
        · exact Or.inl hr
        · exact Or.inr ⟨q', Or.inr hq'⟩
      · rintro (hr | ⟨q', (heq | hq')⟩)
        · exact Or.inl (Or.inr hr)
        · rcases heq with ⟨rfl, rfl⟩
          exact Or.inl (Or.inl (Fin.rev_rev r).symm)
        · exact Or.inr ⟨q', hq'⟩
    · rw [hrec.2.2.2.2.1]
      constructor
      · rintro ((rfl | he) | ⟨ha, hmem⟩)
        · exact Or.inr ⟨rfl, Or.inl rfl⟩
        · exact Or.inl he
        · exact Or.inr ⟨ha, Or.inr hmem⟩
      · rintro (he | ⟨ha, (heq | hmem)⟩)
        · exact Or.inl (Or.inr he)
        · rcases e with ⟨eq, evp, ea⟩
          simp only at ha heq
          rcases heq with ⟨rfl, rfl⟩
          subst ha
          exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨ha, hmem⟩

/-- Substep 2: pop all viewpoints from `V` that disappear at vertex `k` (checking `curMax` in `O(1)`
when none disappear), shooting a ray for each popped viewpoint to enqueue its next re-appearance. -/
noncomputable def popDisappear (T : Terrain n) (rs : RayShooter n) (k : ℕ) (hk : k + 1 < n) :
    ℕ → AVLTree (Fin n) → Option (Fin n) → Array (List (ℝ × Fin n)) → List (VisTransition n) →
    TimeM ℕ (AVLTree (Fin n) × Option (Fin n) × Array (List (ℝ × Fin n)) × List (VisTransition n))
  | 0, V, curMax, buckets, evs => pure (V, curMax, buckets, evs)
  | fuel + 1, V, curMax, buckets, evs =>
      TimeM.tick 1 >>= fun _ ↦
        match curMax with
        | none => pure (V, none, buckets, evs)
        | some i =>
            by
              classical
              exact if hi : i.1 < k then
                let s := (T.y ⟨k, by omega⟩ - T.y i) / (T.x ⟨k, by omega⟩ - T.x i)
                if T.edgeSlope k hk < s then
                  avlEraseM i.rev V >>= fun V₁ ↦
                    avlMinM V₁ >>= fun m₁ ↦
                      let curMax₁ := m₁.map Fin.rev
                      let b := T.y i - s * T.x i
                      T.firstAboveFrom rs (k + 1) s b false >>= fun optV ↦
                        TimeM.tick 1 >>= fun _ ↦
                          let buckets₁ := match optV with
                            | none => buckets
                            | some v =>
                                if hv0 : 0 < v.1 then
                                  let m := v.1 - 1
                                  let hm : m + 1 < n := by omega
                                  let sE := T.edgeSlope m hm
                                  let xm := T.x ⟨m, by omega⟩
                                  let ym := T.y ⟨m, by omega⟩
                                  let qR := xm + (s * xm + b - ym) / (sE - s)
                                  pushBucket buckets v.1 (qR, i)
                                else buckets
                          T.popDisappear rs k hk fuel V₁ curMax₁ buckets₁
                            ({ q := T.x ⟨k, by omega⟩, vp := i, isAppear := false } :: evs)
                else pure (V, some i, buckets, evs)
              else pure (V, some i, buckets, evs)

private theorem popDisappear_spec (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs) (P : Finset (Fin n))
    (k : ℕ) (hk : k + 1 < n) :
    ∀ (fuel : ℕ) (V : AVLTree (Fin n)) (curMax : Option (Fin n))
      (buckets : Array (List (ℝ × Fin n))) (evs : List (VisTransition n)),
      (AVLTree.elements V).card ≤ fuel →
      AVLTree.Valid V →
      curMax = (AVLTree.minimum V).map Fin.rev →
      (∀ r ∈ AVLTree.elements V, r.rev ∈ P ∧ r.rev.1 < k ∧
        T.Visible (T.x r.rev) (T.x ⟨k, by omega⟩)) →
      buckets.size = n →
      (∀ b (_hb : b < n), b ≤ k → buckets.getD b [] = []) →
      (∀ b (hb : b < n), k + 1 ≤ b → (buckets.getD b []).Nodup ∧
        ∀ q i, (q, i) ∈ buckets.getD b [] ↔
          T.PendingReappear P (k + 1) (by omega) (by omega) q i b hb ∧
            i.rev ∉ AVLTree.elements V ∧ i.1 < k) →
      let res := T.popDisappear rs k hk fuel V curMax buckets evs
      let popped := (res.ret.2.2.2.filter (!·.isAppear)).length -
        (evs.filter (!·.isAppear)).length
      res.time ≤ 1 + popped * (17 * Nat.clog 2 n + 12) ∧
      AVLTree.Valid res.ret.1 ∧
      res.ret.2.1 = (AVLTree.minimum res.ret.1).map Fin.rev ∧
      (AVLTree.elements res.ret.1).card + popped = (AVLTree.elements V).card ∧
      (res.ret.2.2.2.filter (·.isAppear)).length = (evs.filter (·.isAppear)).length ∧
      (evs.filter (!·.isAppear)).length ≤ (res.ret.2.2.2.filter (!·.isAppear)).length ∧
      (∀ r : Fin n, r ∈ AVLTree.elements res.ret.1 ↔
        r ∈ AVLTree.elements V ∧
          (T.y ⟨k, by omega⟩ - T.y r.rev) / (T.x ⟨k, by omega⟩ - T.x r.rev) ≤ T.edgeSlope k hk) ∧
      (∀ e : VisTransition n, e ∈ res.ret.2.2.2 ↔
        e ∈ evs ∨ (e.q = T.x ⟨k, by omega⟩ ∧ e.isAppear = false ∧
          e.vp.rev ∈ AVLTree.elements V ∧
          T.edgeSlope k hk <
            (T.y ⟨k, by omega⟩ - T.y e.vp) / (T.x ⟨k, by omega⟩ - T.x e.vp))) ∧
      res.ret.2.2.1.size = n ∧
      (∀ b (_hb : b < n), b ≤ k → res.ret.2.2.1.getD b [] = []) ∧
      (∀ b (hb : b < n), k + 1 ≤ b → (res.ret.2.2.1.getD b []).Nodup ∧
        ∀ q i, (q, i) ∈ res.ret.2.2.1.getD b [] ↔
          T.PendingReappear P (k + 1) (by omega) (by omega) q i b hb ∧
            i.rev ∉ AVLTree.elements res.ret.1 ∧ i.1 < k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro V curMax buckets evs hfuel hv hcm hV hbsz hb_lo hb_hi
    have hempty : AVLTree.elements V = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    simp only [popDisappear, TimeM.time_pure, TimeM.ret_pure, Nat.sub_self, zero_mul, add_zero,
      Nat.zero_le, hv, hcm, hempty, Finset.notMem_empty, false_and, true_and, le_rfl, hbsz]
    refine ⟨fun _ ↦ trivial, fun _ ↦ by simp, hb_lo, ?_⟩
    simpa [hempty] using hb_hi
  | succ fuel ih =>
    intro V curMax buckets evs hfuel hv hcm hV hbsz hb_lo hb_hi
    have hmin := AVLTree.minimum_spec hv.ordered
    unfold popDisappear
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
    cases hm : AVLTree.minimum V with
    | none =>
      rw [hm] at hmin hcm
      subst hcm
      have hempty : AVLTree.elements V = ∅ := hmin
      simp only [Option.map_none, TimeM.time_pure, TimeM.ret_pure, Nat.sub_self, zero_mul,
        add_zero, le_rfl, hv, hempty, Finset.notMem_empty, false_and, true_and, hbsz]
      refine ⟨by simp [hm], fun _ ↦ trivial, fun _ ↦ by simp, hb_lo, ?_⟩
      simpa [hempty] using hb_hi
    | some r₀ =>
      rw [hm] at hmin hcm
      subst hcm
      simp only [Option.map_some]
      set i := r₀.rev
      have hi_mem : i.rev ∈ AVLTree.elements V := by simpa [i] using hmin.1
      obtain ⟨hiP, hik, hvis_i⟩ := hV r₀ hmin.1
      have hik' : i.1 < k := hik
      simp only [hik', ↓reduceDIte]
      set s := (T.y ⟨k, by omega⟩ - T.y i) / (T.x ⟨k, by omega⟩ - T.x i)
      by_cases hsl : T.edgeSlope k hk < s
      · simp only [hsl, ↓reduceIte]
        have her := avlEraseM_spec hv i.rev
        have hV1_v : AVLTree.Valid (AVLTree.erase i.rev V) := her.2.1 ▸ her.2.2.1
        have hV1_el : AVLTree.elements (AVLTree.erase i.rev V) =
            (AVLTree.elements V).erase i.rev := her.2.1 ▸ her.2.2.2
        have hmin1 := avlMinM_spec hV1_v
        have hhV := avlTree_fin_height_le hv
        have hhV1 := avlTree_fin_height_le hV1_v
        set b_line := T.y i - s * T.x i
        have hray_t := (T.firstAboveFrom_spec hrs (k + 1) s b_line false).1
        have hray_spec := T.ray_hit_pendingReappear hntc hrs hk hiP hik hvis_i hsl
        dsimp only at hray_spec
        set optV := (T.firstAboveFrom rs (k + 1) s b_line false).ret
        set buckets₁ := match optV with
          | none => buckets
          | some v =>
              if hv0 : 0 < v.1 then
                let m := v.1 - 1
                let hm : m + 1 < n := by omega
                let sE := T.edgeSlope m hm
                let xm := T.x ⟨m, by omega⟩
                let ym := T.y ⟨m, by omega⟩
                let qR := xm + (s * xm + b_line - ym) / (sE - s)
                pushBucket buckets v.1 (qR, i)
              else buckets
        have hbsz1 : buckets₁.size = n := by
          dsimp only [buckets₁]
          cases hopt : optV with
          | none => exact hbsz
          | some v => dsimp only; split_ifs <;> simp [pushBucket_size, hbsz]
        have hb_lo1 : ∀ b (hb : b < n), b ≤ k → buckets₁.getD b [] = [] := by
          intro b hb hbk
          dsimp only [buckets₁]
          cases hopt : optV with
          | none => exact hb_lo b hb hbk
          | some v =>
            rw [hopt] at hray_spec
            have hv0 : 0 < v.1 := by omega
            simp only [hv0, ↓reduceDIte]
            rw [pushBucket_getD_ne (hne := by omega)]
            exact hb_lo b hb hbk
        have hb_hi1 : ∀ b (hb : b < n), k + 1 ≤ b → (buckets₁.getD b []).Nodup ∧
            ∀ q j, (q, j) ∈ buckets₁.getD b [] ↔
              T.PendingReappear P (k + 1) (by omega) (by omega) q j b hb ∧
                j.rev ∉ AVLTree.elements (AVLTree.erase i.rev V) ∧ j.1 < k := by
          intro b hb hkb
          have hold := hb_hi b hb hkb
          dsimp only [buckets₁]
          cases hopt : optV with
          | none =>
            rw [hopt] at hray_spec
            refine ⟨hold.1, fun q j ↦ ?_⟩
            rw [hold.2 q j, hV1_el, Finset.mem_erase]
            by_cases hji : j = i
            · subst hji
              exact ⟨fun h ↦ absurd hi_mem h.2.1, fun h ↦ absurd h.1 (hray_spec b hb q)⟩
            · have hne : j.rev ≠ i.rev := fun h ↦ hji (Fin.rev_injective h)
              simp [hne]
          | some v =>
            rw [hopt] at hray_spec
            obtain ⟨hv2, hiff⟩ := hray_spec
            have hv0 : 0 < v.1 := by omega
            simp only [hv0, ↓reduceDIte]
            by_cases hbv : b = v.1
            · subst hbv
              rw [pushBucket_getD_self (h := by omega)]
              set m := v.1 - 1
              have hm' : m + 1 < n := by omega
              set qR := T.x ⟨m, by omega⟩ +
                (s * T.x ⟨m, by omega⟩ + b_line - T.y ⟨m, by omega⟩) / (T.edgeSlope m hm' - s)
              have hni : (qR, i) ∉ buckets.getD v.1 [] := fun hmem ↦
                ((hold.2 qR i).mp hmem).2.1 hi_mem
              refine ⟨List.nodup_cons.mpr ⟨hni, hold.1⟩, fun q j ↦ ?_⟩
              rw [List.mem_cons, hold.2 q j, hV1_el, Finset.mem_erase]
              by_cases hji : j = i
              · subst hji
                rw [hiff v.1 hb q]
                constructor
                · rintro (h | ⟨_, hnot, _⟩)
                  · obtain ⟨rfl, _⟩ := Prod.mk.inj h
                    exact ⟨⟨rfl, rfl⟩, fun hm ↦ hm.1 rfl, hik'⟩
                  · exact absurd hi_mem hnot
                · rintro ⟨⟨_, rfl⟩, _, _⟩
                  exact Or.inl rfl
              · have hne : j.rev ≠ i.rev := fun h ↦ hji (Fin.rev_injective h)
                simp [hji, hne]
            · rw [pushBucket_getD_ne (hne := Ne.symm hbv)]
              refine ⟨hold.1, fun q j ↦ ?_⟩
              rw [hold.2 q j, hV1_el, Finset.mem_erase]
              by_cases hji : j = i
              · subst hji
                exact ⟨fun h ↦ absurd hi_mem h.2.1,
                  fun h ↦ absurd ((hiff b hb q).mp h.1).1 hbv⟩
              · have hne : j.rev ≠ i.rev := fun h ↦ hji (Fin.rev_injective h)
                simp [hne]
        have hcard1 : (AVLTree.elements (AVLTree.erase i.rev V)).card + 1 =
            (AVLTree.elements V).card := by
          rw [hV1_el, Finset.card_erase_add_one hi_mem]
        have hrec := ih (AVLTree.erase i.rev V)
          ((AVLTree.minimum (AVLTree.erase i.rev V)).map Fin.rev)
          buckets₁ ({ q := T.x ⟨k, by omega⟩, vp := i, isAppear := false } :: evs)
          (by omega) hV1_v rfl
          (fun r hr ↦ hV r (Finset.mem_of_mem_erase (hV1_el ▸ hr)))
          hbsz1 hb_lo1 hb_hi1
        dsimp only [buckets₁, optV] at hrec
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, her.2.1, hmin1.2.1,
          List.filter_cons, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] at hrec ⊢
        refine ⟨?_, hrec.2.1, hrec.2.2.1, ?_, hrec.2.2.2.2.1, by have := hrec.2.2.2.2.2.1; omega,
          fun r ↦ ?_, fun e ↦ ?_, hrec.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.2.2.2.2⟩
        · have hpop_eq :
              ((T.popDisappear rs k hk fuel (AVLTree.erase i.rev V)
                ((AVLTree.minimum (AVLTree.erase i.rev V)).map Fin.rev) buckets₁
                ({ q := T.x ⟨k, by omega⟩, vp := i, isAppear := false } :: evs)).ret.2.2.2.filter
                  (!·.isAppear)).length - (evs.filter (!·.isAppear)).length =
              (((T.popDisappear rs k hk fuel (AVLTree.erase i.rev V)
                ((AVLTree.minimum (AVLTree.erase i.rev V)).map Fin.rev) buckets₁
                ({ q := T.x ⟨k, by omega⟩, vp := i, isAppear := false } :: evs)).ret.2.2.2.filter
                  (!·.isAppear)).length - ((evs.filter (!·.isAppear)).length + 1)) + 1 := by
            dsimp only [buckets₁, optV]
            have := hrec.2.2.2.2.2.1; omega
          dsimp only [buckets₁, optV] at hpop_eq
          rw [hpop_eq, Nat.add_mul, one_mul]
          have h1 := her.1; have h2 := hmin1.1; have h3 := hrec.1
          omega
        · have := hrec.2.2.2.1; have := hrec.2.2.2.2.2.1; omega
        · rw [hrec.2.2.2.2.2.2.1, hV1_el, Finset.mem_erase]
          by_cases hri : r = i.rev
          · subst hri; simp only [Fin.rev_rev]
            exact ⟨fun h ↦ absurd rfl h.1.1, fun h ↦ by linarith⟩
          · simp [hri]
        · rw [hrec.2.2.2.2.2.2.2.1, List.mem_cons, hV1_el, Finset.mem_erase]
          constructor
          · rintro ((rfl | he) | ⟨hq, ha, ⟨hne, hmem⟩, hsl'⟩)
            · exact Or.inr ⟨rfl, rfl, hi_mem, hsl⟩
            · exact Or.inl he
            · exact Or.inr ⟨hq, ha, hmem, hsl'⟩
          · rintro (he | ⟨hq, ha, hmem, hsl'⟩)
            · exact Or.inl (Or.inr he)
            · by_cases hevp : e.vp = i
              · rcases e with ⟨eq, evp, ea⟩
                simp only at hq ha hevp
                subst hq ha hevp
                exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨hq, ha, ⟨fun h ↦ hevp (Fin.rev_injective h), hmem⟩, hsl'⟩
      · have hall : ∀ r ∈ AVLTree.elements V,
            (T.y ⟨k, by omega⟩ - T.y r.rev) / (T.x ⟨k, by omega⟩ - T.x r.rev) ≤
              T.edgeSlope k hk := by
          intro r hr
          have hle_r : r₀ ≤ r := hmin.2 r hr
          have hrev_le : r.rev ≤ i := by simpa [i] using Fin.rev_le_rev.mpr hle_r
          rcases eq_or_lt_of_le hrev_le with heq | hlt
          · rw [heq]; exact le_of_not_gt hsl
          · have hmono := T.visible_slope_mono hlt hik (hV r hr).2.2
            exact le_trans hmono (le_of_not_gt hsl)
        simp only [hsl, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, Nat.sub_self, zero_mul,
          add_zero, le_rfl, hv, true_and, hbsz]
        refine ⟨by simp [hm, i], fun r ↦ ⟨fun hr ↦ ⟨hr, hall r hr⟩, And.left⟩,
          fun e ↦ ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, hmem, hsl'⟩ ↦
            absurd (hall e.vp.rev hmem) (not_le.mpr (by simpa using hsl'))⟩, hb_lo, hb_hi⟩

/-- Substep 2 wrapper for `colVisHalfStep`: pop disappearing viewpoints if `k + 1 < n`. -/
private noncomputable def colVisHalfStep2 (T : Terrain n) (rs : RayShooter n) (k : ℕ)
    (V₁ : AVLTree (Fin n)) (cm₁ : Option (Fin n)) (buckets0 : Array (List (ℝ × Fin n)))
    (evs₁ : List (VisTransition n)) :
    TimeM ℕ (AVLTree (Fin n) × Option (Fin n) × Array (List (ℝ × Fin n)) ×
      List (VisTransition n)) :=
  if hk1 : k + 1 < n then T.popDisappear rs k hk1 n V₁ cm₁ buckets0 evs₁
  else pure (V₁, cm₁, buckets0, evs₁)

/-- One step of the vertex-by-vertex rightward sweep at vertex `k` (`k < n`). -/
noncomputable def colVisHalfStep (T : Terrain n) (rs : RayShooter n) (inP : Array Bool)
    (k : ℕ) (hk : k < n) (st : ColVisHalfState n) : TimeM ℕ (ColVisHalfState n) :=
  TimeM.tick 1 >>= fun _ ↦
    let bkt := st.buckets.getD k []
    let buckets0 := if h : k < st.buckets.size then st.buckets.set k [] h else st.buckets
    drainBucket bkt st.V st.curMax st.evs >>= fun (V₁, cm₁, evs₁) ↦
      T.colVisHalfStep2 rs k V₁ cm₁ buckets0 evs₁ >>= fun (V₂, cm₂, buckets₂, evs₂) ↦
        TimeM.tick 1 >>= fun _ ↦
          if inP.getD k false then
            let u : Fin n := ⟨k, hk⟩
            avlInsertM u.rev V₂ >>= fun V₃ ↦
              TimeM.tick 1 >>= fun _ ↦
                pure { V := V₃, curMax := some u, buckets := buckets₂, evs := evs₂ }
          else pure { V := V₂, curMax := cm₂, buckets := buckets₂, evs := evs₂ }

/-- Execute the first `k` vertex steps (`0 ≤ k ≤ n`) of the rightward sweep. -/
noncomputable def colVisHalfPrefix (T : Terrain n) (rs : RayShooter n) (inP : Array Bool) :
    (k : ℕ) → k ≤ n → TimeM ℕ (ColVisHalfState n)
  | 0, _ =>
      TimeM.tick n >>= fun _ ↦
        pure { V := .nil, curMax := none, buckets := Array.replicate n [], evs := [] }
  | k + 1, hk =>
      T.colVisHalfPrefix rs inP k (by omega) >>= fun st ↦
        T.colVisHalfStep rs inP k hk st

/-- Full rightward colored visibility sweep on `T` for viewpoint list `pList`. -/
@[expose] noncomputable def colVisHalf (T : Terrain n) (rs : RayShooter n) (pList : List (Fin n)) :
    TimeM ℕ (AVLTree (Fin n) × List (VisTransition n)) :=
  mkMembershipArray n pList >>= fun inP ↦
    T.colVisHalfPrefix rs inP n le_rfl >>= fun st ↦
      pure (st.V, st.evs)

theorem colVisHalf_time (T : Terrain n) (rs : RayShooter n) (pList : List (Fin n)) :
    (T.colVisHalf rs pList).time =
      (mkMembershipArray n pList).time +
        (T.colVisHalfPrefix rs (mkMembershipArray n pList).ret n le_rfl).time := by
  change (mkMembershipArray n pList >>= fun inP ↦
    T.colVisHalfPrefix rs inP n le_rfl >>= fun st ↦ pure (st.V, st.evs)).time = _
  simp [TimeM.time_bind]

theorem colVisHalf_ret (T : Terrain n) (rs : RayShooter n) (pList : List (Fin n)) :
    (T.colVisHalf rs pList).ret =
      let st := (T.colVisHalfPrefix rs (mkMembershipArray n pList).ret n le_rfl).ret
      (st.V, st.evs) := by
  simp [colVisHalf]

/-- Packaged loop invariant for `colVisHalfPrefix` after `k` steps (`0 ≤ k ≤ n`). -/
private structure ColVisHalfInv (T : Terrain n) (P : Finset (Fin n)) (k : ℕ) (hk : k ≤ n)
    (st : ColVisHalfState n) : Prop where
  validV : AVLTree.Valid st.V
  curMaxEq : st.curMax = (AVLTree.minimum st.V).map Fin.rev
  cardEq : (AVLTree.elements st.V).card + (st.evs.filter (!·.isAppear)).length =
    (st.evs.filter (·.isAppear)).length + (P.filter (·.1 < k)).card
  bktSize : st.buckets.size = n
  bktZero : k = 0 → st.V = .nil ∧ st.evs = [] ∧ ∀ b, st.buckets.getD b [] = []
  bktLo : ∀ b (_hb : b < n), b < k → st.buckets.getD b [] = []
  bktHi : ∀ (hk0 : 0 < k) b (hb : b < n), k ≤ b → (st.buckets.getD b []).Nodup ∧
    ∀ q i, (q, i) ∈ st.buckets.getD b [] ↔ T.PendingReappear P k hk0 hk q i b hb
  vMid : ∀ (hk0 : 0 < k) (hkn : k < n) (i : Fin n), i.rev ∈ AVLTree.elements st.V ↔
    i ∈ P ∧ i.1 < k ∧ T.Visible (T.x i) (T.x ⟨k - 1, by omega⟩) ∧
      T.Visible (T.x i) (T.x ⟨k, hkn⟩)
  vEnd : k = n → ∀ i : Fin n, i.rev ∈ AVLTree.elements st.V ↔ i ∈ P ∧ T.Visible (T.x i) T.xMax
  nodupApp : (st.evs.filter (·.isAppear)).Nodup
  appSound : ∀ e : VisTransition n, e ∈ st.evs → e.isAppear = true →
    e.vp ∈ P ∧ ∃ b : Fin n, b.1 < k ∧ 0 < b.1 ∧
      T.x ⟨b.1 - 1, by omega⟩ < e.q ∧ e.q < T.x b ∧
      (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) e.q, ¬ T.Visible (T.x e.vp) t) ∧
      (∀ t ∈ Set.Icc e.q (T.x b), T.Visible (T.x e.vp) t)
  appComp : ∀ (b : Fin n), b.1 < k → ∀ (hb0 : 0 < b.1) (i : Fin n) (q : ℝ),
    i ∈ P → i.1 < b.1 → T.x ⟨b.1 - 1, by omega⟩ < q → q < T.x b →
    (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q, ¬ T.Visible (T.x i) t) →
    (∀ t ∈ Set.Icc q (T.x b), T.Visible (T.x i) t) →
    ({ q := q, vp := i, isAppear := true } : VisTransition n) ∈ st.evs
  disSound : ∀ e : VisTransition n, e ∈ st.evs → e.isAppear = false →
    e.vp ∈ P ∧ ∃ (j : ℕ) (hj : j + 1 < n), j < k ∧ e.q = T.x ⟨j, by omega⟩ ∧
      T.IsRightDisappear e.vp j hj
  disComp : ∀ (j : ℕ) (hj : j + 1 < n), j < k → ∀ i ∈ P, T.IsRightDisappear i j hj →
    ({ q := T.x ⟨j, by omega⟩, vp := i, isAppear := false } : VisTransition n) ∈ st.evs

/-- Helper: single-step transition of `ColVisHalfInv` and time bound for `colVisHalfStep`. -/
private theorem colVisHalfStep_spec (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs) (P : Finset (Fin n))
    (inP : Array Bool) (hinP : ∀ i : Fin n, inP.getD i.1 false = true ↔ i ∈ P)
    (k : ℕ) (hk1 : k + 1 ≤ n) (st : ColVisHalfState n)
    (inv : T.ColVisHalfInv P k (by omega) st) :
    let res := T.colVisHalfStep rs inP k hk1 st
    let st' := res.ret
    (st.evs.filter (·.isAppear)).length ≤ (st'.evs.filter (·.isAppear)).length ∧
    (st.evs.filter (!·.isAppear)).length ≤ (st'.evs.filter (!·.isAppear)).length ∧
    res.time ≤ 5 +
      ((st'.evs.filter (·.isAppear)).length - (st.evs.filter (·.isAppear)).length) *
        (2 * Nat.clog 2 n + 4) +
      ((st'.evs.filter (!·.isAppear)).length - (st.evs.filter (!·.isAppear)).length) *
        (17 * Nat.clog 2 n + 12) +
      ((P.filter (·.1 < k + 1)).card - (P.filter (·.1 < k)).card) *
        (2 * Nat.clog 2 n + 4) ∧
    T.ColVisHalfInv P (k + 1) hk1 st' := by
  have hk : k < n := hk1
  have hb_k : k < st.buckets.size := by rw [inv.bktSize]; exact hk
  set bkt := st.buckets.getD k []
  set buckets0 := st.buckets.set k [] hb_k
  have hdrain := drainBucket_spec bkt st.V st.curMax st.evs inv.validV inv.curMaxEq
  dsimp only at hdrain
  set V₁ := (drainBucket bkt st.V st.curMax st.evs).ret.1
  set cm₁ := (drainBucket bkt st.V st.curMax st.evs).ret.2.1
  set evs₁ := (drainBucket bkt st.V st.curMax st.evs).ret.2.2
  have hV1_iff : ∀ i : Fin n, i.rev ∈ AVLTree.elements V₁ ↔
      i ∈ P ∧ i.1 < k ∧ T.Visible (T.x i) (T.x ⟨k, hk⟩) := by
    intro i
    rw [hdrain.2.2.2.1, Fin.rev_rev]
    by_cases hk0 : 0 < k
    · rw [inv.vMid hk0 hk i]
      constructor
      · rintro (⟨hiP, hik, _, hv_k⟩ | ⟨q, hq⟩)
        · exact ⟨hiP, hik, hv_k⟩
        · have hp := ((inv.bktHi hk0 k hk le_rfl).2 q i).mp hq
          exact ⟨hp.1, hp.2.1, hp.2.2.2.2.2.2 (T.x ⟨k, hk⟩) ⟨le_of_lt hp.2.2.2.2.1, le_rfl⟩⟩
      · rintro ⟨hiP, hik, hv_k⟩
        by_cases hv_prev : T.Visible (T.x i) (T.x ⟨k - 1, by omega⟩)
        · exact Or.inl ⟨hiP, hik, hv_prev, hv_k⟩
        · obtain ⟨q, hq⟩ := T.exists_pendingReappear_of_visible_edge_right hntc hk0 hk hiP hik
            hv_k hv_prev
          exact Or.inr ⟨q, ((inv.bktHi hk0 k hk le_rfl).2 q i).mpr hq⟩
    · have hk_eq : k = 0 := by omega
      obtain ⟨hVnil, _, hb0⟩ := inv.bktZero hk_eq
      have hbkt0 : bkt = [] := hb0 k
      simp [hVnil, hbkt0, hk_eq]
  have hV1_card : (AVLTree.elements V₁).card = (AVLTree.elements st.V).card + bkt.length := by
    by_cases hk0 : 0 < k
    · have hbkt_nd := (inv.bktHi hk0 k hk le_rfl).1
      have hdisj : Disjoint (AVLTree.elements st.V) (bkt.map (fun p ↦ p.2.rev)).toFinset := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rw [List.mem_toFinset, List.mem_map] at hr2
        obtain ⟨⟨q, i⟩, hqi, rfl⟩ := hr2
        have hv_prev := (inv.vMid hk0 hk i).mp hr1
        have hp := ((inv.bktHi hk0 k hk le_rfl).2 q i).mp hqi
        have hmid : (T.x ⟨k - 1, by omega⟩ + q) / 2 ∈ Set.Ioo (T.x ⟨k - 1, by omega⟩) q :=
          ⟨by linarith [hp.2.2.2.1], by linarith [hp.2.2.2.1]⟩
        apply hp.2.2.2.2.2.1 _ hmid
        by_cases hik1 : i.1 < k - 1
        · have hslope : (T.y ⟨k - 1, by omega⟩ - T.y i) / (T.x ⟨k - 1, by omega⟩ - T.x i) ≤
              T.edgeSlope (k - 1) (by omega) := by
            by_contra hgt
            exact T.not_visible_edge_of_edgeSlope_lt (k := k - 1) (by omega) hik1
              (lt_of_not_ge hgt)
              (T.x_strictMono (show (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hk⟩ by
                change k - 1 < k; omega))
              (by have : (⟨(k - 1) + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
                  rw [this]) hv_prev.2.2.2
          exact T.visible_edge_of_slope_le (k := k - 1) (by omega) hik1 hv_prev.2.2.1 hslope
            (le_of_lt hmid.1)
            (by have : (⟨(k - 1) + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
                rw [this]; exact le_of_lt (lt_trans hmid.2 hp.2.2.2.2.1))
        · have hi_eq : i = ⟨k - 1, by omega⟩ := by
            ext; change i.1 = k - 1; have := hv_prev.2.1; omega
          have hxi_eq : T.x i = T.x ⟨k - 1, by omega⟩ := congrArg T.x hi_eq
          rw [hxi_eq]
          exact T.visible_self_edge_right (k := k - 1) (by omega) (le_of_lt hmid.1)
            (by have : (⟨(k - 1) + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
                rw [this]; exact le_of_lt (lt_trans hmid.2 hp.2.2.2.2.1))
      have hmap_nd : (bkt.map (fun p ↦ p.2.rev)).Nodup := by
        rw [List.nodup_map_iff_inj_on hbkt_nd]
        rintro ⟨q₁, i₁⟩ h1 ⟨q₂, i₂⟩ h2 heq
        have hi_eq : i₁ = i₂ := Fin.rev_injective heq
        subst hi_eq
        have hq_eq := T.pendingReappear_unique_q (((inv.bktHi hk0 k hk le_rfl).2 q₁ i₁).mp h1)
          (((inv.bktHi hk0 k hk le_rfl).2 q₂ i₁).mp h2)
        subst hq_eq; rfl
      have hset : AVLTree.elements V₁ =
          AVLTree.elements st.V ∪ (bkt.map (fun p ↦ p.2.rev)).toFinset := by
        ext r
        simp only [hdrain.2.2.2.1, Finset.mem_union, List.mem_toFinset, List.mem_map]
        constructor
        · rintro (h | ⟨q, hq⟩)
          · exact Or.inl h
          · exact Or.inr ⟨(q, r.rev), hq, Fin.rev_rev r⟩
        · rintro (h | ⟨⟨q, i⟩, hqi, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨q, by simpa using hqi⟩
      rw [hset, Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hmap_nd,
        List.length_map]
    · have hk_eq : k = 0 := by omega
      have hbkt0 : bkt = [] := (inv.bktZero hk_eq).2.2 k
      simp [V₁, hbkt0, drainBucket]
  have hb0_sz : buckets0.size = n := by simp [buckets0, inv.bktSize]
  have hb0_lo : ∀ b (hb : b < n), b ≤ k → buckets0.getD b [] = [] := by
    intro b hb hbk
    rcases eq_or_lt_of_le hbk with rfl | hlt
    · exact array_getD_set_self st.buckets b [] [] hb_k
    · rw [array_getD_set_ne (hne := by omega)]
      exact inv.bktLo b hb hlt
  have hb0_hi : ∀ b (hb : b < n), k + 1 ≤ b → (buckets0.getD b []).Nodup ∧
      ∀ q i, (q, i) ∈ buckets0.getD b [] ↔
        T.PendingReappear P (k + 1) (by omega) hk1 q i b hb ∧
          i.rev ∉ AVLTree.elements V₁ ∧ i.1 < k := by
    intro b hb hkb
    rw [array_getD_set_ne (hne := by omega)]
    by_cases hk0 : 0 < k
    · have hold := inv.bktHi hk0 b hb (by omega)
      refine ⟨hold.1, fun q i ↦ ?_⟩
      rw [hold.2 q i, hV1_iff i]
      constructor
      · intro hp
        have hxk : T.x ⟨k, hk⟩ ∈ Set.Ioo (T.x ⟨k - 1, by omega⟩) q :=
          ⟨T.x_strictMono (show (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hk⟩ by change k - 1 < k; omega),
            lt_of_le_of_lt (T.x_strictMono.monotone
              (show (⟨k, hk⟩ : Fin n) ≤ ⟨b - 1, by omega⟩ by change k ≤ b - 1; omega))
              hp.2.2.2.1⟩
        have hnot_k : ¬ T.Visible (T.x i) (T.x ⟨k, hk⟩) := hp.2.2.2.2.2.1 _ hxk
        have hi_lt_k : i.1 < k := hp.2.1
        refine ⟨⟨hp.1, by omega, hkb, hp.2.2.2.1, hp.2.2.2.2.1, fun t ht ↦
          hp.2.2.2.2.2.1 t ⟨lt_trans hxk.1 ht.1, ht.2⟩, hp.2.2.2.2.2.2⟩,
          fun h ↦ hnot_k h.2.2, hp.2.1⟩
      · rintro ⟨hp, hnotV, hik⟩
        have hnot_k : ¬ T.Visible (T.x i) (T.x ⟨k, hk⟩) := fun hv ↦ hnotV ⟨hp.1, hik, hv⟩
        refine ⟨hp.1, hik, by omega, hp.2.2.2.1, hp.2.2.2.2.1, fun t ⟨ht1, ht2⟩ ↦ ?_,
          hp.2.2.2.2.2.2⟩
        rcases lt_trichotomy t (T.x ⟨k, hk⟩) with hlt | rfl | hgt
        · intro hvis_t
          by_cases hik1 : i.1 < k - 1
          · have hm' : (k - 1) + 1 < n := by omega
            have hkm : (⟨(k - 1) + 1, hm'⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
            have hcase := T.visible_on_open_edge_right hm' hik1
            dsimp only at hcase; rw [hkm] at hcase
            have hcl : T.x ⟨k, hk⟩ ∈ closure (T.viewshed i) := by
              rcases hcase with hemp | hfull | ⟨a, ⟨ha1, ha2⟩, hico⟩
              · have : t ∈ (∅ : Set ℝ) := hemp ▸ ⟨⟨ht1, hlt⟩, hvis_t⟩; exact False.elim this
              · rw [Metric.mem_closure_iff]
                intro ε hε
                set s := T.x ⟨k, hk⟩ - min (ε / 2) ((T.x ⟨k, hk⟩ - t) / 2)
                have hs_mem : s ∈ Set.Ioo (T.x ⟨k - 1, by omega⟩) (T.x ⟨k, hk⟩) := by
                  have hpos : 0 < min (ε / 2) ((T.x ⟨k, hk⟩ - t) / 2) :=
                    lt_min (by positivity) (by linarith)
                  have hmr := min_le_right (ε / 2) ((T.x ⟨k, hk⟩ - t) / 2)
                  exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
                rw [← hfull] at hs_mem
                refine ⟨s, T.mem_viewshed_iff.mpr hs_mem.2, ?_⟩
                rw [Real.dist_eq, abs_of_pos (by linarith [hs_mem.1.2])]
                dsimp only [s]; linarith [min_le_left (ε / 2) ((T.x ⟨k, hk⟩ - t) / 2)]
              · rw [Metric.mem_closure_iff]
                intro ε hε
                set s := T.x ⟨k, hk⟩ - min (ε / 2) ((T.x ⟨k, hk⟩ - a) / 2)
                have hs_mem : s ∈ Set.Ico a (T.x ⟨k, hk⟩) := by
                  have hpos : 0 < min (ε / 2) ((T.x ⟨k, hk⟩ - a) / 2) :=
                    lt_min (by positivity) (by linarith)
                  have hmr := min_le_right (ε / 2) ((T.x ⟨k, hk⟩ - a) / 2)
                  exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
                rw [← hico] at hs_mem
                refine ⟨s, T.mem_viewshed_iff.mpr hs_mem.2, ?_⟩
                rw [Real.dist_eq, abs_of_pos (by linarith [hs_mem.1.2])]
                dsimp only [s]; linarith [min_le_left (ε / 2) ((T.x ⟨k, hk⟩ - a) / 2)]
            rw [(T.isClosed_viewshed i).closure_eq] at hcl
            exact hnot_k (T.mem_viewshed_iff.mp hcl)
          · have hi_eq : i = ⟨k - 1, by omega⟩ := by ext; change i.1 = k - 1; omega
            have hxi_eq : T.x i = T.x ⟨k - 1, by omega⟩ := congrArg T.x hi_eq
            apply hnot_k
            rw [hxi_eq]
            exact T.visible_self_edge_right (k := k - 1) (by omega)
              (T.x_strictMono.monotone (show (⟨k - 1, by omega⟩ : Fin n) ≤ ⟨k, hk⟩ by
                change k - 1 ≤ k; omega))
              (by have : (⟨(k - 1) + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
                  rw [this])
        · exact hnot_k
        · exact hp.2.2.2.2.2.1 t ⟨hgt, ht2⟩
    · have hk_eq : k = 0 := by omega
      have hb0_e : st.buckets.getD b [] = [] := (inv.bktZero hk_eq).2.2 b
      simp [hb0_e, hk_eq]
  -- Step 2: popDisappear
  set step2 := T.colVisHalfStep2 rs k V₁ cm₁ buckets0 evs₁
  set V₂ := step2.ret.1
  set cm₂ := step2.ret.2.1
  set buckets₂ := step2.ret.2.2.1
  set evs₂ := step2.ret.2.2.2
  have hstep2_spec :
      let popped := (evs₂.filter (!·.isAppear)).length - (st.evs.filter (!·.isAppear)).length
      step2.time ≤ 1 + popped * (17 * Nat.clog 2 n + 12) ∧
      AVLTree.Valid V₂ ∧
      cm₂ = (AVLTree.minimum V₂).map Fin.rev ∧
      (AVLTree.elements V₂).card + popped = (AVLTree.elements V₁).card ∧
      (evs₂.filter (·.isAppear)).length = (st.evs.filter (·.isAppear)).length + bkt.length ∧
      (st.evs.filter (!·.isAppear)).length ≤ (evs₂.filter (!·.isAppear)).length ∧
      buckets₂.size = n ∧
      (∀ b (hb : b < n), b ≤ k → buckets₂.getD b [] = []) ∧
      (∀ b (hb : b < n), k + 1 ≤ b → (buckets₂.getD b []).Nodup ∧
        ∀ q i, (q, i) ∈ buckets₂.getD b [] ↔
          T.PendingReappear P (k + 1) (by omega) hk1 q i b hb) ∧
      (∀ (hk1' : k + 1 < n) (i : Fin n), i.rev ∈ AVLTree.elements V₂ ↔
        i ∈ P ∧ i.1 < k ∧ T.Visible (T.x i) (T.x ⟨k, hk⟩) ∧
          T.Visible (T.x i) (T.x ⟨k + 1, hk1'⟩)) ∧
      (k + 1 = n → ∀ i : Fin n, i.rev ∈ AVLTree.elements V₂ ↔
        i ∈ P ∧ i.1 < k ∧ T.Visible (T.x i) (T.x ⟨k, hk⟩)) ∧
      (∀ e : VisTransition n, e ∈ evs₂ ↔
        e ∈ evs₁ ∨ (∃ hk1' : k + 1 < n, e.q = T.x ⟨k, hk⟩ ∧ e.isAppear = false ∧
          e.vp ∈ P ∧ T.IsRightDisappear e.vp k hk1')) := by
    by_cases hk1' : k + 1 < n
    · have hcardV1 : (AVLTree.elements V₁).card ≤ n := by
        have := Finset.card_le_univ (AVLTree.elements V₁); simpa [Fintype.card_fin] using this
      have hpop := T.popDisappear_spec hntc hrs P k hk1' n V₁ cm₁ buckets0 evs₁ hcardV1
        hdrain.2.1 hdrain.2.2.1 (fun r hr ↦ by simpa using (hV1_iff r.rev).mp (by simpa using hr))
        hb0_sz hb0_lo hb0_hi
      dsimp only at hpop
      have hst2 : step2 = T.popDisappear rs k hk1' n V₁ cm₁ buckets0 evs₁ := by
        simp [step2, colVisHalfStep2, hk1']
      simp only [V₂, cm₂, buckets₂, evs₂, hst2]
      rw [hdrain.2.2.2.2.2.2] at hpop
      have hV2_iff : ∀ i : Fin n,
          i.rev ∈ AVLTree.elements (T.popDisappear rs k hk1' n V₁ cm₁ buckets0 evs₁).ret.1 ↔
            i ∈ P ∧ i.1 < k ∧ T.Visible (T.x i) (T.x ⟨k, hk⟩) ∧
              T.Visible (T.x i) (T.x ⟨k + 1, hk1'⟩) := by
        intro i
        rw [hpop.2.2.2.2.2.2.1, hV1_iff, Fin.rev_rev]
        constructor
        · rintro ⟨⟨hiP, hik, hv_k⟩, hsl⟩
          exact ⟨hiP, hik, hv_k, T.visible_edge_of_slope_le hk1' hik hv_k hsl
            (T.x_strictMono.monotone (show (⟨k, hk⟩ : Fin n) ≤ ⟨k + 1, hk1'⟩ by
              change k ≤ k + 1; omega)) le_rfl⟩
        · rintro ⟨hiP, hik, hv_k, hv_k1⟩
          refine ⟨⟨hiP, hik, hv_k⟩, ?_⟩
          by_contra hgt
          exact T.not_visible_edge_of_edgeSlope_lt hk1' hik (lt_of_not_ge hgt)
            (T.x_strictMono (show (⟨k, hk⟩ : Fin n) < ⟨k + 1, hk1'⟩ by change k < k + 1; omega))
            le_rfl hv_k1
      refine ⟨hpop.1, hpop.2.1, hpop.2.2.1, hpop.2.2.2.1,
        by rw [hpop.2.2.2.2.1, hdrain.2.2.2.2.2.1], hpop.2.2.2.2.2.1,
        hpop.2.2.2.2.2.2.2.2.1, hpop.2.2.2.2.2.2.2.2.2.1, ?_, fun _ ↦ hV2_iff,
        fun h ↦ by omega, fun e ↦ ?_⟩
      · intro b hb hkb
        have hbh := hpop.2.2.2.2.2.2.2.2.2.2 b hb hkb
        refine ⟨hbh.1, fun q i ↦ ?_⟩
        rw [hbh.2 q i]
        refine ⟨And.left, fun hp ↦ ⟨hp, fun hmem ↦ ?_, ?_⟩⟩
        · have hvis := (hV2_iff i).mp hmem
          by_cases hb1 : b = k + 1
          · subst hb1
            have hxb : T.x ⟨k + 1 - 1, by omega⟩ = T.x ⟨k, hk⟩ := by congr 1
            have hq1' : T.x ⟨k, hk⟩ < q := hxb ▸ hp.2.2.2.1
            have hmid : (T.x ⟨k, hk⟩ + q) / 2 ∈ Set.Ioo (T.x ⟨k, hk⟩) q :=
              ⟨by linarith, by linarith⟩
            have hsl := ((hpop.2.2.2.2.2.2.1 i.rev).mp hmem).2
            rw [Fin.rev_rev] at hsl
            exact hp.2.2.2.2.2.1 _ hmid (T.visible_edge_of_slope_le hk1' hvis.2.1 hvis.2.2.1 hsl
              (le_of_lt hmid.1) (le_of_lt (lt_trans hmid.2 hp.2.2.2.2.1)))
          · have hxk1_mem : T.x ⟨k + 1, hk1'⟩ ∈ Set.Ioo (T.x ⟨k, hk⟩) q :=
              ⟨T.x_strictMono (show (⟨k, hk⟩ : Fin n) < ⟨k + 1, hk1'⟩ by change k < k + 1; omega),
                lt_of_le_of_lt (T.x_strictMono.monotone
                  (show (⟨k + 1, hk1'⟩ : Fin n) ≤ ⟨b - 1, by omega⟩ by change k + 1 ≤ b - 1; omega))
                  hp.2.2.2.1⟩
            exact hp.2.2.2.2.2.1 _ hxk1_mem hvis.2.2.2
        · by_contra hge
          have hi_eq : i = ⟨k, hk⟩ := by ext; change i.1 = k; have := hp.2.1; omega
          have hxi_eq : T.x i = T.x ⟨k, hk⟩ := congrArg T.x hi_eq
          have hq_gt : T.x ⟨k, hk⟩ < q := lt_of_le_of_lt
            (T.x_strictMono.monotone (show (⟨k, hk⟩ : Fin n) ≤ ⟨b - 1, by omega⟩ by
              change k ≤ b - 1; omega)) hp.2.2.2.1
          have hxk1_gt : T.x ⟨k, hk⟩ < T.x ⟨k + 1, hk1'⟩ :=
            T.x_strictMono (show (⟨k, hk⟩ : Fin n) < ⟨k + 1, hk1'⟩ by change k < k + 1; omega)
          have hmin_gt : T.x ⟨k, hk⟩ < min q (T.x ⟨k + 1, hk1'⟩) := lt_min hq_gt hxk1_gt
          have hmid : (T.x ⟨k, hk⟩ + min q (T.x ⟨k + 1, hk1'⟩)) / 2 ∈ Set.Ioo (T.x ⟨k, hk⟩) q :=
            ⟨by linarith, by linarith [min_le_left q (T.x ⟨k + 1, hk1'⟩)]⟩
          exact hp.2.2.2.2.2.1 _ hmid (by
            rw [hxi_eq]
            exact T.visible_self_edge_right hk1' (le_of_lt hmid.1)
              (by linarith [hmid.1, min_le_right q (T.x ⟨k + 1, hk1'⟩)]))
      · rw [hpop.2.2.2.2.2.2.2.1]
        constructor
        · rintro (h | ⟨hq, ha, hmem, hsl⟩)
          · exact Or.inl h
          · obtain ⟨hiP, hik, hv_k⟩ := (hV1_iff e.vp).mp hmem
            exact Or.inr ⟨hk1', hq, ha, hiP, hik, hv_k, hsl⟩
        · rintro (h | ⟨_, hq, ha, hiP, hik, hv_k, hsl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hq, ha, (hV1_iff e.vp).mpr ⟨hiP, hik, hv_k⟩, hsl⟩
    · have hst2 : step2 = pure (V₁, cm₁, buckets0, evs₁) := by
        simp [step2, colVisHalfStep2, hk1']
      simp only [V₂, cm₂, buckets₂, evs₂, hst2, TimeM.time_pure,
        TimeM.ret_pure, hdrain.2.2.2.2.2.2, Nat.sub_self, zero_mul, add_zero, Nat.zero_le,
        hdrain.2.1, hdrain.2.2.1, hdrain.2.2.2.2.2.1, le_rfl, hb0_sz, true_and]
      refine ⟨hb0_lo, fun b hb hkb ↦ by omega, fun h ↦ absurd h hk1', fun _ ↦ hV1_iff, fun e ↦ ?_⟩
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, _⟩ ↦ absurd h1 hk1'⟩
  have hstep2_t := hstep2_spec.1
  obtain ⟨_, hV2_v, hcm2, hV2_card, hevs2_app, hevs2_dis_le, hb2_sz, hb2_lo, hb2_hi,
    hV2_mid, hV2_end, hevs2_mem⟩ := hstep2_spec
  have hP_card_step : (P.filter (·.1 < k + 1)).card =
      (P.filter (·.1 < k)).card + if (⟨k, hk⟩ : Fin n) ∈ P then 1 else 0 := by
    have hset : P.filter (·.1 < k + 1) =
        if (⟨k, hk⟩ : Fin n) ∈ P then insert ⟨k, hk⟩ (P.filter (·.1 < k))
        else P.filter (·.1 < k) := by
      ext i; split_ifs with hkP
      · simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hiP, hlt⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨hiP, hlt'⟩
        · rintro (rfl | ⟨hiP, hlt⟩)
          · exact ⟨hkP, Nat.lt_succ_self k⟩
          · exact ⟨hiP, by omega⟩
      · simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hiP, hlt⟩
          refine ⟨hiP, ?_⟩
          by_contra hge
          exact hkP ((show i = ⟨k, hk⟩ by ext; change i.1 = k; omega) ▸ hiP)
        · rintro ⟨hiP, hlt⟩; exact ⟨hiP, by omega⟩
    rw [hset]
    split_ifs with hkP
    · rw [Finset.card_insert_of_notMem (by simp)]
    · omega
  have hnodup_app2 : (evs₂.filter (·.isAppear)).Nodup := by
    classical
    have hfilt : ∀ e : VisTransition n, e ∈ evs₂.filter (·.isAppear) ↔
        e ∈ st.evs.filter (·.isAppear) ∨ (e.isAppear = true ∧ (e.q, e.vp) ∈ bkt) := by
      intro e
      simp only [List.mem_filter, hevs2_mem, hdrain.2.2.2.2.1]
      constructor
      · rintro ⟨(h | ⟨ha, hb⟩) | ⟨_, _, ha, _, _⟩, htrue⟩
        · exact Or.inl ⟨h, htrue⟩
        · exact Or.inr ⟨ha, hb⟩
        · simp [ha] at htrue
      · rintro (⟨h, htrue⟩ | ⟨ha, hb⟩)
        · exact ⟨Or.inl (Or.inl h), htrue⟩
        · exact ⟨Or.inl (Or.inr ⟨ha, hb⟩), ha⟩
    have hdisj_bkt : ∀ e : VisTransition n, e ∈ st.evs.filter (·.isAppear) →
        ¬ (e.isAppear = true ∧ (e.q, e.vp) ∈ bkt) := by
      intro e he ⟨_, hbkt⟩
      obtain ⟨heS, htrue⟩ := List.mem_filter.mp he
      obtain ⟨_, b, hbk, hb0, _, hq_lt_b, _, _⟩ := inv.appSound e heS htrue
      have hk0 : 0 < k := by omega
      have hp := ((inv.bktHi hk0 k hk le_rfl).2 e.q e.vp).mp hbkt
      have hxb : T.x b ≤ T.x ⟨k - 1, by omega⟩ :=
        T.x_strictMono.monotone (show b ≤ ⟨k - 1, by omega⟩ by change b.1 ≤ k - 1; omega)
      linarith [hp.2.2.2.1]
    have hcard_eq : (evs₂.filter (·.isAppear)).toFinset.card =
        (evs₂.filter (·.isAppear)).length := by
      have hset : (evs₂.filter (·.isAppear)).toFinset =
          (st.evs.filter (·.isAppear)).toFinset ∪
            (bkt.map (fun p ↦ ({ q := p.1, vp := p.2, isAppear := true } :
              VisTransition n))).toFinset := by
        ext e
        simp only [List.mem_toFinset, Finset.mem_union, List.mem_map, hfilt]
        constructor
        · rintro (h | ⟨ha, hb⟩)
          · exact Or.inl h
          · rcases e with ⟨eq, evp, ea⟩; simp only at ha; subst ha
            exact Or.inr ⟨(eq, evp), hb, rfl⟩
        · rintro (h | ⟨⟨q, i⟩, hb, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨rfl, hb⟩
      have hdisj : Disjoint (st.evs.filter (·.isAppear)).toFinset
          (bkt.map (fun p ↦ ({ q := p.1, vp := p.2, isAppear := true } :
            VisTransition n))).toFinset := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        rw [List.mem_toFinset, List.mem_map] at h2
        obtain ⟨⟨q, i⟩, hb, rfl⟩ := h2
        exact hdisj_bkt _ (List.mem_toFinset.mp h1) ⟨rfl, hb⟩
      have hbkt_nd : bkt.Nodup := by
        by_cases hk0 : 0 < k
        · exact (inv.bktHi hk0 k hk le_rfl).1
        · have hb0 : bkt = [] := (inv.bktZero (by omega)).2.2 k
          simp [hb0]
      have hmap_nd : (bkt.map (fun p ↦ ({ q := p.1, vp := p.2, isAppear := true } :
          VisTransition n))).Nodup :=
        hbkt_nd.map (fun ⟨q₁, i₁⟩ ⟨q₂, i₂⟩ h ↦ by cases h; rfl)
      rw [hset, Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup inv.nodupApp,
        List.toFinset_card_of_nodup hmap_nd, List.length_map, hevs2_app]
    exact nodup_of_toFinset_card_eq hcard_eq
  have happ_sound2 : ∀ e : VisTransition n, e ∈ evs₂ → e.isAppear = true →
      e.vp ∈ P ∧ ∃ b : Fin n, b.1 < k + 1 ∧ 0 < b.1 ∧
        T.x ⟨b.1 - 1, by omega⟩ < e.q ∧ e.q < T.x b ∧
        (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) e.q, ¬ T.Visible (T.x e.vp) t) ∧
        (∀ t ∈ Set.Icc e.q (T.x b), T.Visible (T.x e.vp) t) := by
    intro e he htrue
    rcases (hevs2_mem e).mp he with h1 | ⟨_, _, ha, _, _⟩
    · rcases (hdrain.2.2.2.2.1 e).mp h1 with hst | ⟨_, hbkt⟩
      · obtain ⟨hvp, b, hbk, hb0, hq1, hq2, hi1, hi2⟩ := inv.appSound e hst htrue
        exact ⟨hvp, b, by omega, hb0, hq1, hq2, hi1, hi2⟩
      · by_cases hk0 : 0 < k
        · have hp := ((inv.bktHi hk0 k hk le_rfl).2 e.q e.vp).mp hbkt
          exact ⟨hp.1, ⟨k, hk⟩, Nat.lt_succ_self k, hk0, hp.2.2.2.1, hp.2.2.2.2.1,
            hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
        · have hb0 : bkt = [] := (inv.bktZero (by omega)).2.2 k
          simp [hb0] at hbkt
    · simp [ha] at htrue
  have happ_comp2 : ∀ (b : Fin n), b.1 < k + 1 → ∀ (hb0 : 0 < b.1) (i : Fin n) (q : ℝ),
      i ∈ P → i.1 < b.1 → T.x ⟨b.1 - 1, by omega⟩ < q → q < T.x b →
      (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q, ¬ T.Visible (T.x i) t) →
      (∀ t ∈ Set.Icc q (T.x b), T.Visible (T.x i) t) →
      ({ q := q, vp := i, isAppear := true } : VisTransition n) ∈ evs₂ := by
    intro b hbk hb0 i q hiP hib hq1 hq2 hinv hvis
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hbk) with hbk_eq | hlt
    · have hb_eq : b = ⟨k, hk⟩ := Fin.ext hbk_eq
      subst hb_eq
      have hp : T.PendingReappear P k hb0 (le_of_lt hk) q i k hk :=
        ⟨hiP, hib, le_rfl, hq1, hq2, hinv, hvis⟩
      exact (hevs2_mem _).mpr (Or.inl ((hdrain.2.2.2.2.1 _).mpr
        (Or.inr ⟨rfl, ((inv.bktHi hb0 k hk le_rfl).2 q i).mpr hp⟩)))
    · exact (hevs2_mem _).mpr (Or.inl ((hdrain.2.2.2.2.1 _).mpr
        (Or.inl (inv.appComp b hlt hb0 i q hiP hib hq1 hq2 hinv hvis))))
  have hdis_sound2 : ∀ e : VisTransition n, e ∈ evs₂ → e.isAppear = false →
      e.vp ∈ P ∧ ∃ (j : ℕ) (hj : j + 1 < n), j < k + 1 ∧ e.q = T.x ⟨j, by omega⟩ ∧
        T.IsRightDisappear e.vp j hj := by
    intro e he hfalse
    rcases (hevs2_mem e).mp he with h1 | ⟨hk1', hq, _, hiP, hdis⟩
    · rcases (hdrain.2.2.2.2.1 e).mp h1 with hst | ⟨ha, _⟩
      · obtain ⟨hvp, j, hj, hjk, hq, hd⟩ := inv.disSound e hst hfalse
        exact ⟨hvp, j, hj, by omega, hq, hd⟩
      · simp [ha] at hfalse
    · exact ⟨hiP, k, hk1', Nat.lt_succ_self k, hq, hdis⟩
  have hdis_comp2 : ∀ (j : ℕ) (hj : j + 1 < n), j < k + 1 → ∀ i ∈ P,
      T.IsRightDisappear i j hj →
      ({ q := T.x ⟨j, by omega⟩, vp := i, isAppear := false } : VisTransition n) ∈ evs₂ := by
    intro j hj hjk i hiP hdis
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with rfl | hlt
    · exact (hevs2_mem _).mpr (Or.inr ⟨hj, rfl, rfl, hiP, hdis⟩)
    · exact (hevs2_mem _).mpr (Or.inl ((hdrain.2.2.2.2.1 _).mpr
        (Or.inl (inv.disComp j hj hlt i hiP hdis))))
  have hk_not_V2 : (⟨k, hk⟩ : Fin n).rev ∉ AVLTree.elements V₂ := by
    intro hmem
    by_cases hk1' : k + 1 < n
    · exact absurd ((hV2_mid hk1' ⟨k, hk⟩).mp hmem).2.1 (lt_irrefl k)
    · exact absurd ((hV2_end (by omega) ⟨k, hk⟩).mp hmem).2.1 (lt_irrefl k)
  -- Final step: insert `k` if `inP.getD k false = true`
  have hset0 : (if h : k < st.buckets.size then st.buckets.set k [] h else st.buckets) =
      buckets0 := by simp [buckets0, hb_k]
  have hstep_time : (T.colVisHalfStep rs inP k hk1 st).time =
      1 + (drainBucket bkt st.V st.curMax st.evs).time + step2.time + 1 +
        if inP.getD k false = true then
          (avlInsertM (⟨k, hk⟩ : Fin n).rev V₂).time + 1
        else 0 := by
    unfold colVisHalfStep
    simp only [TimeM.time_bind, TimeM.time_tick, hset0]
    by_cases hp : inP.getD k false = true
    · simp only [hp, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      dsimp only [bkt, step2, V₂, V₁, cm₁, evs₁]
      simp only [add_assoc, add_zero]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]
      dsimp only [bkt, step2, V₁, cm₁, evs₁]
      simp only [add_assoc, add_zero]
  have hstep_ret : (T.colVisHalfStep rs inP k hk1 st).ret =
      if inP.getD k false = true then
        { V := AVLTree.insert (⟨k, hk⟩ : Fin n).rev V₂, curMax := some ⟨k, hk⟩,
          buckets := buckets₂, evs := evs₂ }
      else { V := V₂, curMax := cm₂, buckets := buckets₂, evs := evs₂ } := by
    unfold colVisHalfStep
    simp only [TimeM.ret_bind, hset0]
    by_cases hp : inP.getD k false = true
    · simp only [hp, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      dsimp only [bkt, step2, V₂, buckets₂, evs₂, V₁, cm₁, evs₁]
      congr 1
      exact (avlInsertM_spec hV2_v (⟨k, hk⟩ : Fin n).rev).2.1
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
      rfl
  dsimp only
  rw [hstep_time, hstep_ret]
  by_cases hmemP : inP.getD k false = true
  · have hkP : (⟨k, hk⟩ : Fin n) ∈ P := (hinP ⟨k, hk⟩).mp hmemP
    have hins := avlInsertM_spec hV2_v (⟨k, hk⟩ : Fin n).rev
    have hhV2 := avlTree_fin_height_le hV2_v
    have hcm3 : some (⟨k, hk⟩ : Fin n) =
        (AVLTree.minimum (AVLTree.insert (⟨k, hk⟩ : Fin n).rev V₂)).map Fin.rev := by
      have hmin3 := AVLTree.minimum_spec
        (AVLTree.valid_insert hV2_v (⟨k, hk⟩ : Fin n).rev).ordered
      rw [AVLTree.elements_insert] at hmin3
      cases hm3 : AVLTree.minimum (AVLTree.insert (⟨k, hk⟩ : Fin n).rev V₂) with
      | none => rw [hm3] at hmin3; simp [OrderedSet.LeastResult] at hmin3
      | some r₃ =>
        rw [hm3] at hmin3
        simp only [Option.map_some, Option.some.injEq]
        apply Fin.rev_injective; rw [Fin.rev_rev]
        apply le_antisymm
        · rcases Finset.mem_insert.mp hmin3.1 with rfl | hr2
          · exact le_rfl
          · have hr2_lt : r₃.rev.1 < k := by
              by_cases hk1' : k + 1 < n
              · exact ((hV2_mid hk1' r₃.rev).mp (by simpa using hr2)).2.1
              · exact ((hV2_end (by omega) r₃.rev).mp (by simpa using hr2)).2.1
            have hle : r₃.rev ≤ (⟨k, hk⟩ : Fin n) := le_of_lt hr2_lt
            have h' : (⟨k, hk⟩ : Fin n).rev ≤ r₃.rev.rev := Fin.rev_le_rev.mpr hle
            rw [Fin.rev_rev] at h'; exact h'
        · exact hmin3.2 _ (Finset.mem_insert_self ..)
    simp only [hmemP, ↓reduceIte]
    refine ⟨by omega, hevs2_dis_le, ?_,
      ⟨hins.2.1 ▸ hins.2.2.1, hcm3, ?_, hb2_sz, fun h ↦ by omega,
        fun b hb hbk ↦ hb2_lo b hb (by omega), fun _ ↦ hb2_hi, ?_, ?_,
        hnodup_app2, happ_sound2, happ_comp2, hdis_sound2, hdis_comp2⟩⟩
    · have h1 := hdrain.1; have h2 := hins.1; have h3 := hstep2_t
      have hd_app : (evs₂.filter (·.isAppear)).length - (st.evs.filter (·.isAppear)).length =
          bkt.length := by omega
      have hd_P : (P.filter (·.1 < k + 1)).card - (P.filter (·.1 < k)).card = 1 := by
        simp only [hP_card_step, hkP, ↓reduceIte]; omega
      rw [hd_app, hd_P, one_mul]
      omega
    · rw [AVLTree.elements_insert, Finset.card_insert_of_notMem hk_not_V2, hevs2_app,
        hP_card_step]
      simp only [hkP, ↓reduceIte]
      have := inv.cardEq; omega
    · intro _ hkn i
      rw [AVLTree.elements_insert, Finset.mem_insert, hV2_mid hkn i]
      constructor
      · rintro (heq | ⟨hiP, hik, hv1, hv2⟩)
        · have hi_eq : i = ⟨k, hk⟩ := Fin.rev_injective heq
          subst hi_eq
          exact ⟨hkP, Nat.lt_succ_self k, T.visible_self (T.x_mem_domain _),
            T.visible_self_edge_right hkn (T.x_strictMono.monotone
              (show (⟨k, hk⟩ : Fin n) ≤ ⟨k + 1, hkn⟩ by change k ≤ k + 1; omega)) le_rfl⟩
        · exact ⟨hiP, by omega, hv1, hv2⟩
      · rintro ⟨hiP, hik, hv1, hv2⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hik) with heq | hlt
        · exact Or.inl (congrArg Fin.rev (Fin.ext heq))
        · exact Or.inr ⟨hiP, hlt, hv1, hv2⟩
    · intro hkn i
      rw [AVLTree.elements_insert, Finset.mem_insert, hV2_end hkn i]
      have hlast : (⟨k, hk⟩ : Fin n) = T.lastIdx := by ext; simp [lastIdx_val]; omega
      rw [T.xMax_eq, ← hlast]
      constructor
      · rintro (heq | ⟨hiP, _, hv⟩)
        · have hi_eq : i = ⟨k, hk⟩ := Fin.rev_injective heq
          subst hi_eq
          exact ⟨hkP, T.visible_self (T.x_mem_domain _)⟩
        · exact ⟨hiP, hv⟩
      · rintro ⟨hiP, hv⟩
        rcases eq_or_lt_of_le (show i.1 ≤ k by omega) with heq | hlt
        · exact Or.inl (congrArg Fin.rev (Fin.ext heq))
        · exact Or.inr ⟨hiP, hlt, hv⟩
  · have hkP : (⟨k, hk⟩ : Fin n) ∉ P := fun h ↦ hmemP ((hinP ⟨k, hk⟩).mpr h)
    simp only [hmemP, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, hevs2_dis_le, ?_,
      ⟨hV2_v, hcm2, ?_, hb2_sz, fun h ↦ by omega,
        fun b hb hbk ↦ hb2_lo b hb (by omega), fun _ ↦ hb2_hi, ?_, ?_,
        hnodup_app2, happ_sound2, happ_comp2, hdis_sound2, hdis_comp2⟩⟩
    · have h1 := hdrain.1; have h3 := hstep2_t
      have hd_app : (evs₂.filter (·.isAppear)).length - (st.evs.filter (·.isAppear)).length =
          bkt.length := by omega
      rw [hd_app]
      omega
    · rw [hevs2_app, hP_card_step]
      simp only [hkP, ↓reduceIte]
      have := inv.cardEq; omega
    · intro _ hkn i
      rw [hV2_mid hkn i]
      constructor
      · rintro ⟨hiP, hik, hv1, hv2⟩; exact ⟨hiP, by omega, hv1, hv2⟩
      · rintro ⟨hiP, hik, hv1, hv2⟩
        refine ⟨hiP, ?_, hv1, hv2⟩
        by_contra hge
        exact hkP ((show i = ⟨k, hk⟩ by ext; change i.1 = k; omega) ▸ hiP)
    · intro hkn i
      rw [hV2_end hkn i]
      have hlast : (⟨k, hk⟩ : Fin n) = T.lastIdx := by ext; simp [lastIdx_val]; omega
      rw [T.xMax_eq, ← hlast]
      constructor
      · rintro ⟨hiP, _, hv⟩; exact ⟨hiP, hv⟩
      · rintro ⟨hiP, hv⟩
        refine ⟨hiP, ?_, hv⟩
        by_contra hge
        exact hkP ((show i = ⟨k, hk⟩ by ext; change i.1 = k; omega) ▸ hiP)

private theorem colVisHalfPrefix_inv (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs) (P : Finset (Fin n))
    (inP : Array Bool) (hinP : ∀ i : Fin n, inP.getD i.1 false = true ↔ i ∈ P) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let res := T.colVisHalfPrefix rs inP k hk
      let st := res.ret
      res.time ≤ n + 5 * k + (st.evs.filter (·.isAppear)).length * (2 * Nat.clog 2 n + 4) +
        (st.evs.filter (!·.isAppear)).length * (17 * Nat.clog 2 n + 12) +
        (P.filter (·.1 < k)).card * (2 * Nat.clog 2 n + 4) ∧
      T.ColVisHalfInv P k hk st := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨?_, ?_⟩
    · simp [colVisHalfPrefix]
    · refine ⟨AVLTree.valid_nil, rfl, ?_, by simp [colVisHalfPrefix],
        fun _ ↦ ⟨rfl, rfl, fun b ↦ array_getD_replicate_self n b []⟩,
        fun _ _ h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by have := T.hn; omega, List.nodup_nil,
        fun _ h ↦ by simp [colVisHalfPrefix] at h, fun _ h ↦ by omega,
        fun _ h ↦ by simp [colVisHalfPrefix] at h, fun _ _ h ↦ by omega⟩
      simp [colVisHalfPrefix]
  | succ k ih =>
    intro hk1
    obtain ⟨ht_pre, hinv_pre⟩ := ih (by omega)
    have hstep := T.colVisHalfStep_spec hntc hrs P inP hinP k hk1
      (T.colVisHalfPrefix rs inP k (by omega)).ret hinv_pre
    dsimp only at hstep
    unfold colVisHalfPrefix
    simp only [TimeM.time_bind, TimeM.ret_bind]
    refine ⟨?_, hstep.2.2.2⟩
    have hP_le : (P.filter (·.1 < k)).card ≤ (P.filter (·.1 < k + 1)).card :=
      Finset.card_le_card fun x hx ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨h1, by omega⟩
    have h1 := hstep.1; have h2 := hstep.2.1; have h3 := hstep.2.2.1
    set st0 := (T.colVisHalfPrefix rs inP k (by omega)).ret
    set st1 := (T.colVisHalfStep rs inP k hk1 st0).ret
    have hsub1 : (st1.evs.filter (·.isAppear)).length =
        (st0.evs.filter (·.isAppear)).length +
        ((st1.evs.filter (·.isAppear)).length - (st0.evs.filter (·.isAppear)).length) := by omega
    have hsub2 : (st1.evs.filter (!·.isAppear)).length =
        (st0.evs.filter (!·.isAppear)).length +
        ((st1.evs.filter (!·.isAppear)).length - (st0.evs.filter (!·.isAppear)).length) := by omega
    have hsub3 : (P.filter (·.1 < k + 1)).card =
        (P.filter (·.1 < k)).card +
        ((P.filter (·.1 < k + 1)).card - (P.filter (·.1 < k)).card) := by omega
    rw [hsub1, hsub2, hsub3]
    nlinarith

/-- Main specification for `colVisHalfPrefix` (exported for `ColVisAlgo`). -/
theorem colVisHalfPrefix_spec (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs) (P : Finset (Fin n))
    (inP : Array Bool) (_hinP_sz : inP.size = n)
    (hinP : ∀ i : Fin n, inP.getD i.1 false = true ↔ i ∈ P) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let res := T.colVisHalfPrefix rs inP k hk
      let st := res.ret
      let nApp := (st.evs.filter (·.isAppear)).length
      let nDis := (st.evs.filter (!·.isAppear)).length
      res.time ≤ n + 5 * k + nApp * (2 * Nat.clog 2 n + 4) +
        nDis * (17 * Nat.clog 2 n + 12) +
        (P.filter (·.1 < k)).card * (2 * Nat.clog 2 n + 4) ∧
      AVLTree.Valid st.V ∧
      st.curMax = (AVLTree.minimum st.V).map Fin.rev ∧
      (AVLTree.elements st.V).card + nDis = nApp + (P.filter (·.1 < k)).card ∧
      st.buckets.size = n ∧
      (∀ b (_hb : b < n), b < k → st.buckets.getD b [] = []) ∧
      (∀ (hk0 : 0 < k) b (hb : b < n), k ≤ b → (st.buckets.getD b []).Nodup ∧
        ∀ q i, (q, i) ∈ st.buckets.getD b [] ↔ T.PendingReappear P k hk0 hk q i b hb) ∧
      (∀ (hk0 : 0 < k) (hkn : k < n) (i : Fin n), i.rev ∈ AVLTree.elements st.V ↔
        i ∈ P ∧ i.1 < k ∧ T.Visible (T.x i) (T.x ⟨k - 1, by omega⟩) ∧
          T.Visible (T.x i) (T.x ⟨k, hkn⟩)) ∧
      (k = n → ∀ i : Fin n, i.rev ∈ AVLTree.elements st.V ↔ i ∈ P ∧ T.Visible (T.x i) T.xMax) ∧
      (st.evs.filter (·.isAppear)).Nodup ∧
      (∀ e : VisTransition n, e ∈ st.evs → e.isAppear = true →
        e.vp ∈ P ∧ ∃ b : Fin n, b.1 < k ∧ 0 < b.1 ∧
          T.x ⟨b.1 - 1, by omega⟩ < e.q ∧ e.q < T.x b ∧
          (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) e.q, ¬ T.Visible (T.x e.vp) t) ∧
          (∀ t ∈ Set.Icc e.q (T.x b), T.Visible (T.x e.vp) t)) ∧
      (∀ (b : Fin n), b.1 < k → ∀ (hb0 : 0 < b.1) (i : Fin n) (q : ℝ),
        i ∈ P → i.1 < b.1 → T.x ⟨b.1 - 1, by omega⟩ < q → q < T.x b →
        (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q, ¬ T.Visible (T.x i) t) →
        (∀ t ∈ Set.Icc q (T.x b), T.Visible (T.x i) t) →
        ({ q := q, vp := i, isAppear := true } : VisTransition n) ∈ st.evs) ∧
      (∀ e : VisTransition n, e ∈ st.evs → e.isAppear = false →
        e.vp ∈ P ∧ ∃ (j : ℕ) (hj : j + 1 < n), j < k ∧ e.q = T.x ⟨j, by omega⟩ ∧
          T.IsRightDisappear e.vp j hj) ∧
      (∀ (j : ℕ) (hj : j + 1 < n), j < k → ∀ i ∈ P, T.IsRightDisappear i j hj →
        ({ q := T.x ⟨j, by omega⟩, vp := i, isAppear := false } : VisTransition n) ∈ st.evs) := by
  intro k hk
  obtain ⟨ht, hinv⟩ := T.colVisHalfPrefix_inv hntc hrs P inP hinP k hk
  exact ⟨ht, hinv.validV, hinv.curMaxEq, hinv.cardEq, hinv.bktSize, hinv.bktLo, hinv.bktHi,
    hinv.vMid, hinv.vEnd, hinv.nodupApp, hinv.appSound, hinv.appComp, hinv.disSound, hinv.disComp⟩

end Terrain

end Papers.arxiv_2301_05049
