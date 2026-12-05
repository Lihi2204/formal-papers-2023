module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13785.BalanceFlatten
public import Papers.arxiv_2306_13785.IST
public import Papers.arxiv_2306_13785.MergeRank
public import Papers.arxiv_2306_13785.Primitives
public import Papers.arxiv_2306_13785.WorkSpan
import Mathlib.Tactic.Linarith

/-!
# Shared Structural Update, Routing, and Potential Helpers (Sections 5–7)

This module collects the shared structural lemmas used by both `BatchedInsert` (Section 5) and
`BatchedRemove` (Section 6) for Kokorin, Aksenov, and Martsenyuk, *Parallel-batched Interpolation
Search Tree* (`arXiv:2306.13785`):

- Potential bounds (`IsIdealIST.potential_eq_zero`, `IST.modCnt_le_potential`, `potentialCoeff`).
- Sparse child/flag node updates (`updRepHit`, `lookupChild`, `updateRest`) and the unified
  additive telescoping identity `sum_updated_children` (applied to `IST.potential`, `IST.physSize`,
  and `IST.liveSize`).
- Routing and ordering lemmas (`pairwise_physKeys_node_of_bounds`, `routing_bounds_of_miss`,
  `miss_liveKeys_iff_child`, `hit_rank_mem_iff`, `groupRuns_rank_pairwise_lt`,
  `run_sublist_of_miss`, `seqSearchWork_node_updRepHit`, `pmerge_length_le`).
-/

namespace Papers.arxiv_2306_13785

public section

/-! ### Potential and Child-Lookup Primitives -/

/-- Every ideally balanced IST has zero rebuilding potential (`modCnt = 0` at every node). -/
theorem IsIdealIST.potential_eq_zero {K : Type*} [LinearOrder K] {H : ℕ} {t : IST K}
    (hi : IsIdealIST H t) : t.potential = 0 := by
  induction hi with
  | leaf _ _ _ _ hm => rw [IST.potential_leaf]; exact hm
  | @node first rest s i m _ _ _ _ hm _ _ _ _ _ _ ihf ihr =>
    rw [IST.potential_node, hm, ihf]
    have hsum : (rest.map fun e ↦ e.2.2.potential).sum = 0 := by
      have hzero : ∀ p ∈ rest.map (fun e ↦ e.2.2.potential), p = 0 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
        exact ihr e he
      exact List.sum_eq_zero hzero
    omega

/-- Root modification count is bounded by the total subtree potential. -/
theorem IST.modCnt_le_potential {K : Type*} (t : IST K) : t.modCnt ≤ t.potential := by
  cases t with
  | leaf entries s i m => rw [IST.potential_leaf]; exact le_rfl
  | node first rest s i m => rw [IST.potential_node, IST.modCnt_node]; omega

/-- In-bounds positive evaluation of `childAt` without dependent-motive rewrites. -/
theorem childAt_of_pos_le {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    {r : ℕ} (hpos : 0 < r) (hle : r ≤ rest.length) :
    childAt first rest r = (rest[r - 1]'(by omega)).2.2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact childAt_succ_of_lt first rest (by omega)

/-- Rebuild potential coefficient `γ = 160 * (q + p)` used in amortized complexity proofs. -/
@[expose] def potentialCoeff (p q : ℕ) : ℕ := 160 * (q + p)

/-! ### Sparse Non-Leaf Node Updates -/

/-- Hit predicate for a `(key, rank)` pair against a non-leaf node's `rest` array. -/
@[expose] def updRepHit {K : Type*} [DecidableEq K] (rest : List (K × Bool × IST K))
    (xr : K × ℕ) : Bool :=
  if h : 0 < xr.2 ∧ xr.2 ≤ rest.length then
    decide ((rest[xr.2 - 1]'(by omega)).1 = xr.1)
  else
    false

/-- Rank `0` is never a representative hit. -/
@[simp] theorem updRepHit_zero {K : Type*} [DecidableEq K] (rest : List (K × Bool × IST K))
    (x : K) : updRepHit rest (x, 0) = false := by
  unfold updRepHit; simp

/-- Evaluation of `updRepHit` at a valid positive rank `j + 1` (`j < rest.length`). -/
theorem updRepHit_succ {K : Type*} [DecidableEq K] (rest : List (K × Bool × IST K))
    (x : K) {j : ℕ} (hj : j < rest.length) :
    updRepHit rest (x, j + 1) = decide ((rest[j]'hj).1 = x) := by
  unfold updRepHit
  have h1 : 0 < j + 1 := Nat.succ_pos j
  have h2 : j + 1 ≤ rest.length := by omega
  simp only [h1, h2, and_self, ↓reduceDIte, Nat.add_sub_cancel]

/-- Extract the in-bounds rank and matching representative key from
`updRepHit rest (x, r) = true`. -/
theorem updRepHit_eq_true_dest {K : Type*} [DecidableEq K] {rest : List (K × Bool × IST K)}
    {x : K} {r : ℕ} (h : updRepHit rest (x, r) = true) :
    ∃ (hpos : 0 < r) (hle : r ≤ rest.length), (rest[r - 1]'(by omega)).1 = x := by
  unfold updRepHit at h
  split_ifs at h with hb
  exact ⟨hb.1, hb.2, of_decide_eq_true h⟩

/-- Lookup a replacement child for tag `r` in an association list `updates : List (ℕ × IST K)`. -/
def lookupChild {K : Type*} (updates : List (ℕ × IST K)) (r : ℕ) (default : IST K) : IST K :=
  match updates.find? (fun p ↦ p.1 == r) with
  | some (_, c) => c
  | none => default

/-- Update flags and children of `rest` from 1-indexed hit ranks `hitRanks` and child replacement
list `updates`. `flagVal = true` revives hits (insert); `flagVal = false` logically deletes hits
(remove). -/
def updateRest {K : Type*} (rest : List (K × Bool × IST K)) (hitRanks : List ℕ) (flagVal : Bool)
    (updates : List (ℕ × IST K)) : List (K × Bool × IST K) :=
  rest.mapIdx fun j e ↦
    (e.1, if (j + 1) ∈ hitRanks then flagVal else e.2.1, lookupChild updates (j + 1) e.2.2)

/-- `lookupChild` on an empty update list returns `default`. -/
theorem lookupChild_nil {K : Type*} (r : ℕ) (default : IST K) :
    lookupChild ([] : List (ℕ × IST K)) r default = default := by
  unfold lookupChild; rfl

/-- Equation lemma for `lookupChild` on a cons update list. -/
theorem lookupChild_cons {K : Type*} (hd : ℕ × IST K) (tl : List (ℕ × IST K))
    (r : ℕ) (default : IST K) :
    lookupChild (hd :: tl) r default =
      if hd.1 = r then hd.2 else lookupChild tl r default := by
  unfold lookupChild
  simp only [List.find?_cons]
  by_cases h : hd.1 = r
  · simp [h]
  · have hbeq : (hd.1 == r) = false := beq_false_of_ne h
    simp [h, hbeq]

/-- `lookupChild` returns `default` when no entry in `updates` has tag `r`. -/
theorem lookupChild_eq_default {K : Type*} {updates : List (ℕ × IST K)} {r : ℕ}
    (h : ∀ p ∈ updates, p.1 ≠ r) (default : IST K) :
    lookupChild updates r default = default := by
  induction updates with
  | nil => exact lookupChild_nil r default
  | cons hd tl ih =>
    rw [lookupChild_cons]
    have hne : hd.1 ≠ r := h hd List.mem_cons_self
    simp only [hne, ↓reduceIte]
    exact ih fun p hp ↦ h p (List.mem_cons_of_mem _ hp)

/-- When update tags are duplicate-free, `lookupChild` returns the exact replacement child for any
present `(r, c) ∈ updates`. -/
theorem lookupChild_eq_of_mem {K : Type*} {updates : List (ℕ × IST K)}
    (hnd : (updates.map Prod.fst).Nodup) {r : ℕ} {c : IST K}
    (hmem : (r, c) ∈ updates) (default : IST K) :
    lookupChild updates r default = c := by
  induction updates with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [lookupChild_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : hd.1 ≠ r := fun heq ↦
        hnd.1 (List.mem_map.mpr ⟨(r, c), htl, heq.symm⟩)
      simp only [hne, ↓reduceIte]
      exact ih hnd.2 htl

/-- Length of `updateRest` equals `rest.length`. -/
theorem updateRest_length {K : Type*} (rest : List (K × Bool × IST K)) (hitRanks : List ℕ)
    (flagVal : Bool) (updates : List (ℕ × IST K)) :
    (updateRest rest hitRanks flagVal updates).length = rest.length := by
  unfold updateRest; simp

/-- Elementwise characterization of `updateRest`. -/
theorem updateRest_getElem {K : Type*} (rest : List (K × Bool × IST K)) (hitRanks : List ℕ)
    (flagVal : Bool) (updates : List (ℕ × IST K)) {j : ℕ} (hj : j < rest.length) :
    (updateRest rest hitRanks flagVal updates)[j]'(by rw [updateRest_length]; exact hj) =
      ((rest[j]'hj).1,
        if (j + 1) ∈ hitRanks then flagVal else (rest[j]'hj).2.1,
        lookupChild updates (j + 1) (rest[j]'hj).2.2) := by
  have h1 :
      (updateRest rest hitRanks flagVal updates)[j]'(by rw [updateRest_length]; exact hj) =
      (rest.mapIdx fun j e ↦
        (e.1, if (j + 1) ∈ hitRanks then flagVal else e.2.1,
          lookupChild updates (j + 1) e.2.2))[j]'(by simp [hj]) := rfl
  rw [h1, List.getElem_mapIdx]

/-- Representative keys of `updateRest` are unchanged. -/
theorem updateRest_map_fst {K : Type*} (rest : List (K × Bool × IST K)) (hitRanks : List ℕ)
    (flagVal : Bool) (updates : List (ℕ × IST K)) :
    (updateRest rest hitRanks flagVal updates).map Prod.fst = rest.map Prod.fst := by
  refine List.ext_getElem (by simp [updateRest_length]) fun j h1 h2 ↦ ?_
  have hj : j < rest.length := by simpa using h2
  simp [updateRest_getElem rest hitRanks flagVal updates hj]

private theorem sum_mapIdx_point_update {α : Type*} (l : List α) (f g : ℕ → α → ℕ)
    (k : ℕ) (hk : k < l.length)
    (hother : ∀ j (hj : j < l.length), j ≠ k → f j (l[j]'hj) = g j (l[j]'hj)) :
    (l.mapIdx f).sum + g k (l[k]'hk) = (l.mapIdx g).sum + f k (l[k]'hk) := by
  induction l generalizing k f g with
  | nil => simp at hk
  | cons a tl ih =>
    simp only [List.mapIdx_cons, List.sum_cons]
    cases k with
    | zero =>
      have htl : tl.mapIdx (fun i ↦ f (i + 1)) = tl.mapIdx (fun i ↦ g (i + 1)) := by
        refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
        have hj : j < tl.length := by simpa using h1
        simp only [List.getElem_mapIdx]
        exact hother (j + 1) (by simp; omega) (by omega)
      rw [htl]; simp; omega
    | succ k' =>
      have hk' : k' < tl.length := by simp at hk; omega
      have h0 : f 0 a = g 0 a := hother 0 (by simp) (by omega)
      have hrec := ih (fun i ↦ f (i + 1)) (fun i ↦ g (i + 1)) k' hk'
        (fun j hj hne ↦ hother (j + 1) (by simp; omega) (by omega))
      simp only [List.getElem_cons_succ]
      omega

/-- Additive child-sum telescoping identity for `updateRest`: holds for any node metric
`f : IST K → ℕ` (used simultaneously for `IST.potential`, `IST.physSize`, and `IST.liveSize`). -/
theorem sum_updated_children {K : Type*} (f : IST K → ℕ)
    (first : IST K) (rest : List (K × Bool × IST K))
    (hitRanks : List ℕ) (flagVal : Bool) (updates : List (ℕ × IST K))
    (hnd : (updates.map Prod.fst).Nodup)
    (hbnd : ∀ p ∈ updates, p.1 ≤ rest.length) :
    f (lookupChild updates 0 first) +
        ((updateRest rest hitRanks flagVal updates).map fun e ↦ f e.2.2).sum +
        (updates.map fun p ↦ f (childAt first rest p.1)).sum =
      f first + (rest.map fun e ↦ f e.2.2).sum +
        (updates.map fun p ↦ f p.2).sum := by
  induction updates with
  | nil =>
    rw [lookupChild_nil]
    have hmap : ((updateRest rest hitRanks flagVal []).map fun e ↦ f e.2.2) =
        rest.map fun e ↦ f e.2.2 := by
      refine List.ext_getElem (by simp [updateRest_length]) fun j h1 h2 ↦ ?_
      have hj : j < rest.length := by simpa using h2
      simp [updateRest_getElem rest hitRanks flagVal [] hj, lookupChild_nil]
    rw [hmap]
    simp
  | cons hd tl ih =>
    rcases hd with ⟨r, c⟩
    simp only [List.map_cons, List.nodup_cons, List.sum_cons] at hnd ⊢
    have hr_not_mem : ∀ p ∈ tl, p.1 ≠ r := fun p hp heq ↦
      hnd.1 (List.mem_map.mpr ⟨p, hp, heq⟩)
    have hr_le : r ≤ rest.length := hbnd (r, c) List.mem_cons_self
    have ih' := ih hnd.2 fun p hp ↦ hbnd p (List.mem_cons_of_mem _ hp)
    have hsum_eq : ∀ u : List (ℕ × IST K),
        ((updateRest rest hitRanks flagVal u).map fun e ↦ f e.2.2).sum =
          (rest.mapIdx fun j e ↦ f (lookupChild u (j + 1) e.2.2)).sum := by
      intro u
      congr 1
      refine List.ext_getElem (by simp [updateRest_length]) fun j h1 h2 ↦ ?_
      have hj : j < rest.length := by simpa using h2
      simp [updateRest_getElem rest hitRanks flagVal u hj]
    rw [hsum_eq ((r, c) :: tl)]
    rw [hsum_eq tl] at ih'
    cases r with
    | zero =>
      rw [lookupChild_cons]; simp only [↓reduceIte, childAt_zero]
      have htl0 : lookupChild tl 0 first = first := lookupChild_eq_default hr_not_mem first
      rw [htl0] at ih'
      have hrest_eq :
          (rest.mapIdx fun j e ↦ f (lookupChild ((0, c) :: tl) (j + 1) e.2.2)) =
          (rest.mapIdx fun j e ↦ f (lookupChild tl (j + 1) e.2.2)) := by
        refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
        have hj : j < rest.length := by simpa using h1
        simp [lookupChild_cons]
      rw [hrest_eq]
      omega
    | succ j =>
      have hj : j < rest.length := by omega
      rw [lookupChild_cons]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, childAt_succ_of_lt _ _ hj]
      have hupd := sum_mapIdx_point_update rest
        (fun i e ↦ f (lookupChild ((j + 1, c) :: tl) (i + 1) e.2.2))
        (fun i e ↦ f (lookupChild tl (i + 1) e.2.2))
        j hj
        (fun i hi hne ↦ by
          rw [lookupChild_cons]
          split_ifs with h
          · omega
          · rfl)
      have hnew_j : lookupChild ((j + 1, c) :: tl) (j + 1) (rest[j]'hj).2.2 = c := by
        rw [lookupChild_cons]; simp
      have hold_j : lookupChild tl (j + 1) (rest[j]'hj).2.2 = (rest[j]'hj).2.2 :=
        lookupChild_eq_default hr_not_mem _
      rw [hnew_j, hold_j] at hupd
      omega

/-! ### Ordering, Routing, and Membership Lemmas -/

/-- Constructing strict sortedness of `physKeys` for a non-leaf node directly from sorted
representative keys, sorted child `physKeys`, and strict child interval bounds. -/
theorem pairwise_physKeys_node_of_bounds {K : Type*} [LinearOrder K]
    {first : IST K} {rest : List (K × Bool × IST K)} {s i m : ℕ}
    (hne : rest ≠ [])
    (hrep : (rest.map Prod.fst).Pairwise (· < ·))
    (hfirst_pw : first.physKeys.Pairwise (· < ·))
    (hrest_pw : ∀ e ∈ rest, e.2.2.physKeys.Pairwise (· < ·))
    (hfirst_lt : ∀ x ∈ first.physKeys, x < (rest[0]'(List.length_pos_of_ne_nil hne)).1)
    (hgt : ∀ j (hj : j < rest.length), ∀ x ∈ (rest[j]'hj).2.2.physKeys, (rest[j]'hj).1 < x)
    (hlt : ∀ j (hj : j + 1 < rest.length),
      ∀ x ∈ (rest[j]'(by omega)).2.2.physKeys, x < (rest[j + 1]'hj).1) :
    (IST.node first rest s i m).physKeys.Pairwise (· < ·) := by
  rw [IST.physKeys_node, List.pairwise_append]
  have hrest_part :
      ∀ (l : List (K × Bool × IST K)),
        (l.map Prod.fst).Pairwise (· < ·) →
        (∀ e ∈ l, e.2.2.physKeys.Pairwise (· < ·)) →
        (∀ j (hj : j < l.length), ∀ x ∈ (l[j]'hj).2.2.physKeys, (l[j]'hj).1 < x) →
        (∀ j (hj : j + 1 < l.length),
          ∀ x ∈ (l[j]'(by omega)).2.2.physKeys, x < (l[j + 1]'hj).1) →
        (l.flatMap fun e ↦ e.1 :: e.2.2.physKeys).Pairwise (· < ·) ∧
          (∀ hne' : l ≠ [], ∀ y ∈ l.flatMap (fun e ↦ e.1 :: e.2.2.physKeys),
            (l[0]'(List.length_pos_of_ne_nil hne')).1 ≤ y) := by
    intro l
    induction l with
    | nil =>
      intro _ _ _ _
      exact ⟨List.Pairwise.nil, fun h ↦ absurd rfl h⟩
    | cons hd tl ih =>
      intro hl_rep hl_pw hl_gt hl_lt
      simp only [List.map_cons, List.pairwise_cons] at hl_rep
      have hrec := ih hl_rep.2
        (fun e he ↦ hl_pw e (List.mem_cons_of_mem _ he))
        (fun j hj x hx ↦ hl_gt (j + 1) (by simp; omega) x hx)
        (fun j hj x hx ↦ hl_lt (j + 1) (by simp; omega) x hx)
      have hhd_pw : hd.2.2.physKeys.Pairwise (· < ·) := hl_pw hd List.mem_cons_self
      have hhd_gt : ∀ x ∈ hd.2.2.physKeys, hd.1 < x := hl_gt 0 (by simp)
      have hcons_pw : (hd.1 :: hd.2.2.physKeys).Pairwise (· < ·) :=
        List.pairwise_cons.mpr ⟨hhd_gt, hhd_pw⟩
      simp only [List.flatMap_cons]
      have hlt_tl : ∀ a ∈ hd.1 :: hd.2.2.physKeys,
          ∀ b ∈ tl.flatMap (fun e ↦ e.1 :: e.2.2.physKeys), a < b := by
        intro a ha b hb
        cases htl : tl with
        | nil => simp [htl] at hb
        | cons hd2 tl2 =>
          have htl_ne : tl ≠ [] := by simp [htl]
          have hb_ge : (tl[0]'(List.length_pos_of_ne_nil htl_ne)).1 ≤ b := hrec.2 htl_ne b hb
          rcases List.mem_cons.mp ha with rfl | hac
          · have h1 : hd.1 < (tl[0]'(List.length_pos_of_ne_nil htl_ne)).1 :=
              hl_rep.1 _ (List.mem_map.mpr ⟨tl[0]'(List.length_pos_of_ne_nil htl_ne),
                List.getElem_mem _, rfl⟩)
            exact lt_of_lt_of_le h1 hb_ge
          · have h1 : a < (tl[0]'(List.length_pos_of_ne_nil htl_ne)).1 := by
              have hlt0 := hl_lt 0 (by simp [htl]) a hac
              simpa [htl] using hlt0
            exact lt_of_lt_of_le h1 hb_ge
      refine ⟨List.pairwise_append.mpr ⟨hcons_pw, hrec.1, hlt_tl⟩, fun _ y hy ↦ ?_⟩
      rcases List.mem_append.mp hy with hy1 | hy2
      · rcases List.mem_cons.mp hy1 with rfl | hyc
        · exact le_rfl
        · exact le_of_lt (hhd_gt y hyc)
      · exact le_of_lt (hlt_tl hd.1 List.mem_cons_self y hy2)
  have hr := hrest_part rest hrep hrest_pw hgt hlt
  refine ⟨hfirst_pw, hr.1, fun a ha b hb ↦ ?_⟩
  exact lt_of_lt_of_le (hfirst_lt a ha) (hr.2 hne b hb)

/-- Routing interval bounds for a miss key `(x, r)` with `r = elemRank (rest.map Prod.fst) x` and
`updRepHit rest (x, r) = false`. -/
theorem routing_bounds_of_miss {K : Type*} [LinearOrder K]
    {rest : List (K × Bool × IST K)} (hrep : (rest.map Prod.fst).Pairwise (· < ·))
    {x : K} (hmiss : updRepHit rest (x, elemRank (rest.map Prod.fst) x) = false) :
    let r := elemRank (rest.map Prod.fst) x
    r ≤ rest.length ∧
      (r = 0 → ∀ h0 : 0 < rest.length, x < (rest[0]'h0).1) ∧
      (∀ j (hj : j < rest.length), r = j + 1 →
        (rest[j]'hj).1 < x ∧ ∀ hj1 : j + 1 < rest.length, x < (rest[j + 1]'hj1).1) := by
  intro r
  have hr_le : r ≤ rest.length := by
    have := elemRank_le_length (rest.map Prod.fst) x; simpa [r] using this
  rcases elemRank_partition hrep x with ⟨hle, hgt⟩
  refine ⟨hr_le, ?_, ?_⟩
  · intro hr0 h0
    have hmem : (rest.map Prod.fst)[0]'(by simp; omega) ∈ (rest.map Prod.fst).drop r := by
      rw [hr0, List.drop_zero]; exact List.getElem_mem (by simp; omega)
    simpa using hgt _ hmem
  · intro j hj hrj
    have hle_j : (rest[j]'hj).1 ≤ x := by
      have ht : j < ((rest.map Prod.fst).take r).length := by rw [List.length_take]; simp; omega
      have hmem : (rest.map Prod.fst)[j]'(by simp; omega) ∈ (rest.map Prod.fst).take r := by
        have hg : ((rest.map Prod.fst).take r)[j]'ht = (rest.map Prod.fst)[j]'(by simp; omega) :=
          List.getElem_take
        rw [← hg]; exact List.getElem_mem ht
      simpa using hle _ hmem
    have hne_j : (rest[j]'hj).1 ≠ x := by
      intro heq
      have hpos : 0 < r := by omega
      have hhit : updRepHit rest (x, r) = true := by
        unfold updRepHit
        simp only [hpos, hr_le, and_self, ↓reduceDIte]
        have heq' : (rest[r - 1]'(by omega)).1 = x := by
          have : r - 1 = j := by omega
          simpa [this] using heq
        simp [heq']
      rw [hhit] at hmiss
      exact Bool.noConfusion hmiss
    refine ⟨lt_of_le_of_ne hle_j hne_j, fun hj1 ↦ ?_⟩
    have hd : 0 < ((rest.map Prod.fst).drop r).length := by rw [List.length_drop]; simp; omega
    have hmem : (rest.map Prod.fst)[j + 1]'(by simp; omega) ∈ (rest.map Prod.fst).drop r := by
      have hg :
          ((rest.map Prod.fst).drop r)[0]'hd = (rest.map Prod.fst)[j + 1]'(by simp; omega) := by
        rw [List.getElem_drop]; congr 1
      rw [← hg]; exact List.getElem_mem hd
    simpa using hgt _ hmem

/-- For any miss key `x` (`updRepHit rest (x, elemRank (rest.map Prod.fst) x) = false`) in a valid
non-leaf node, membership in the node's `liveKeys` agrees with membership in child `r`. -/
theorem miss_liveKeys_iff_child {K : Type*} [LinearOrder K]
    {first : IST K} {rest : List (K × Bool × IST K)} {s i m : ℕ}
    (hv : IsValidIST (.node first rest s i m))
    {x : K} (hmiss : updRepHit rest (x, elemRank (rest.map Prod.fst) x) = false) :
    x ∈ (IST.node first rest s i m).liveKeys ↔
      x ∈ (childAt first rest (elemRank (rest.map Prod.fst) x)).liveKeys := by
  have hroute := hv.mem_liveKeys_node_iff x
  dsimp only at hroute
  have hnot_hit : ¬ (0 < elemRank (rest.map Prod.fst) x ∧
      elemRank (rest.map Prod.fst) x ≤ rest.length ∧
      rest[elemRank (rest.map Prod.fst) x - 1]?.map Prod.fst = some x) := by
    rintro ⟨h1, h2, h3⟩
    have hj : elemRank (rest.map Prod.fst) x - 1 < rest.length := by omega
    rw [List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at h3
    have hhit_t : updRepHit rest (x, elemRank (rest.map Prod.fst) x) = true := by
      unfold updRepHit
      simp [h1, h2, h3]
    rw [hhit_t] at hmiss
    exact Bool.noConfusion hmiss
  simp only [hnot_hit, ↓reduceDIte] at hroute
  exact hroute

/-- Exact characterization of hit rank membership: `(j + 1)` appears in `hits.map Prod.snd` iff
the `j`-th representative key `rest[j].1` belongs to `ks`. -/
theorem hit_rank_mem_iff {K : Type*} [LinearOrder K]
    {rest : List (K × Bool × IST K)} (hpw_rep : (rest.map Prod.fst).Pairwise (· < ·))
    (ks : List K) {j : ℕ} (hj : j < rest.length) :
    let tagged := ks.map fun x ↦ (x, elemRank (rest.map Prod.fst) x)
    let hits := tagged.filter (updRepHit rest)
    (j + 1) ∈ hits.map Prod.snd ↔ (rest[j]'hj).1 ∈ ks := by
  intro tagged hits
  rw [List.mem_map]
  constructor
  · rintro ⟨xr, hxr, hrj⟩
    rw [show hits = tagged.filter (updRepHit rest) from rfl, List.mem_filter,
      show tagged = ks.map fun x ↦ (x, elemRank (rest.map Prod.fst) x) from rfl,
      List.mem_map] at hxr
    rcases hxr.1 with ⟨y, hyk, rfl⟩
    dsimp only at hrj
    have hh := hxr.2
    unfold updRepHit at hh
    have hpos : 0 < elemRank (rest.map Prod.fst) y := by omega
    have hle : elemRank (rest.map Prod.fst) y ≤ rest.length := by omega
    simp only [hpos, hle, and_self, ↓reduceDIte, decide_eq_true_eq] at hh
    have heq_idx : elemRank (rest.map Prod.fst) y - 1 = j := by omega
    have hy_eq : (rest[j]'hj).1 = y := by simpa [heq_idx] using hh
    rwa [hy_eq]
  · intro hmem_k
    have hr_val : elemRank (rest.map Prod.fst) (rest[j]'hj).1 = j + 1 := by
      have hmem_rep : (rest[j]'hj).1 ∈ rest.map Prod.fst :=
        List.mem_map.mpr ⟨rest[j]'hj, List.getElem_mem hj, rfl⟩
      rcases (mem_iff_elemRank hpw_rep (rest[j]'hj).1).mp hmem_rep with ⟨hpos, hget⟩
      have hrle : elemRank (rest.map Prod.fst) (rest[j]'hj).1 ≤ rest.length := by
        have := elemRank_le_length (rest.map Prod.fst) (rest[j]'hj).1
        simpa using this
      have heq_idx : elemRank (rest.map Prod.fst) (rest[j]'hj).1 - 1 = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := getElem_lt_getElem_of_pairwise_lt hpw_rep
            (by simp; omega) (by simp; omega) hlt
          simp only [List.getElem_map] at hget h1
          rw [hget] at h1; exact lt_irrefl _ h1
        · have h1 := getElem_lt_getElem_of_pairwise_lt hpw_rep
            (by simp; omega) (by simp; omega) hgt
          simp only [List.getElem_map] at hget h1
          rw [hget] at h1; exact lt_irrefl _ h1
      omega
    refine ⟨((rest[j]'hj).1, j + 1), ?_, rfl⟩
    rw [show hits = tagged.filter (updRepHit rest) from rfl, List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [show tagged = ks.map fun x ↦ (x, elemRank (rest.map Prod.fst) x) from rfl, List.mem_map]
      exact ⟨(rest[j]'hj).1, hmem_k, by simp [hr_val]⟩
    · unfold updRepHit
      simp [hj]

/-- General `liveKeys` membership decomposition at a non-leaf node. -/
theorem mem_liveKeys_node_iff_or {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) (x : K) :
    x ∈ (IST.node first rest s i m).liveKeys ↔
      x ∈ first.liveKeys ∨
        ∃ j, ∃ hj : j < rest.length,
          ((rest[j]'hj).2.1 = true ∧ (rest[j]'hj).1 = x) ∨ x ∈ (rest[j]'hj).2.2.liveKeys := by
  rw [IST.liveKeys_node, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (hf | ⟨e, he, hxe⟩)
    · exact Or.inl hf
    · rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      right
      refine ⟨j, hj, ?_⟩
      rw [List.mem_append] at hxe
      rcases hxe with hb | hc
      · left
        cases hflag : (rest[j]'hj).2.1
        · simp [hflag] at hb
        · simp [hflag] at hb; exact ⟨rfl, hb.symm⟩
      · exact Or.inr hc
  · rintro (hf | ⟨j, hj, h⟩)
    · exact Or.inl hf
    · right
      refine ⟨rest[j]'hj, List.getElem_mem hj, ?_⟩
      rw [List.mem_append]
      rcases h with ⟨hflag, hxeq⟩ | hc
      · left; simp [hflag, hxeq]
      · exact Or.inr hc

/-- Run tags of `groupRuns` on `(elemRank rep x, x)` from a strictly sorted list are strictly
increasing (`Pairwise (· < ·)`), hence duplicate-free. -/
theorem groupRuns_rank_pairwise_lt {K : Type*} [LinearOrder K] (rep : List K)
    {miss : List (K × ℕ)} (hsub : (miss.map Prod.fst).Pairwise (· < ·))
    (hrank : ∀ xr ∈ miss, xr.2 = elemRank rep xr.1) :
    ((groupRuns (miss.map fun xr ↦ (xr.2, xr.1))).map Prod.fst).Pairwise (· < ·) := by
  refine groupRuns_pairwise_lt_tags ?_
  rw [List.map_map]
  have hmono : ∀ l : List (K × ℕ), (l.map Prod.fst).Pairwise (· < ·) →
      (∀ xr ∈ l, xr.2 = elemRank rep xr.1) →
      (l.map (Prod.fst ∘ fun xr ↦ (xr.2, xr.1))).Pairwise (· ≤ ·) := by
    intro l
    induction l with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons hd tl ih =>
      intro hpw hr
      simp only [List.map_cons, List.pairwise_cons] at hpw ⊢
      refine ⟨fun r hr_mem ↦ ?_, ih hpw.2 fun xr hxr ↦ hr xr (List.mem_cons_of_mem _ hxr)⟩
      rcases List.mem_map.mp hr_mem with ⟨xr, hxr, rfl⟩
      dsimp only [Function.comp_apply]
      rw [hr hd List.mem_cons_self, hr xr (List.mem_cons_of_mem _ hxr)]
      exact elemRank_mono rep (le_of_lt (hpw.1 xr.1 (List.mem_map.mpr ⟨xr, hxr, rfl⟩)))
  exact hmono miss hsub hrank

/-- Every run from `groupRuns` of `(elemRank rep x, x)` satisfies `rs.2.Sublist ks` when
`(miss.map Prod.fst).Sublist ks`. -/
theorem run_sublist_of_miss {α : Type*} {miss : List (α × ℕ)} {ks : List α}
    (hmiss : (miss.map Prod.fst).Sublist ks) :
    ∀ rs ∈ groupRuns (miss.map fun xr ↦ (xr.2, xr.1)), rs.2.Sublist ks := by
  intro rs hrs
  have hmap : (groupRuns (miss.map fun xr ↦ (xr.2, xr.1))).flatMap Prod.snd =
      miss.map Prod.fst := by
    rw [groupRuns_flatMap, List.map_map]; rfl
  have h1 : rs.2.Sublist (miss.map Prod.fst) := by
    rw [← hmap]
    rcases List.mem_iff_append.mp hrs with ⟨l₁, l₂, heq⟩
    rw [heq, List.flatMap_append, List.flatMap_cons]
    exact List.Sublist.trans (List.sublist_append_left _ _) (List.sublist_append_right _ _)
  exact h1.trans hmiss

/-- `seqSearchWork` decomposition at a non-leaf node in terms of `updRepHit`. -/
theorem seqSearchWork_node_updRepHit {K : Type*} [LinearOrder K]
    (nodeCost : List K → K → ℕ) (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) (x : K) :
    seqSearchWork nodeCost (.node first rest s i m) x =
      nodeCost (rest.map Prod.fst) x + 1 +
        if updRepHit rest (x, elemRank (rest.map Prod.fst) x) then 0
        else seqSearchWork nodeCost (childAt first rest (elemRank (rest.map Prod.fst) x)) x := by
  rw [seqSearchWork_node]
  have hr_le : elemRank (rest.map Prod.fst) x ≤ rest.length := by
    have := elemRank_le_length (rest.map Prod.fst) x; simpa using this
  by_cases h : 0 < elemRank (rest.map Prod.fst) x ∧ elemRank (rest.map Prod.fst) x ≤ rest.length
  · have hhit : updRepHit rest (x, elemRank (rest.map Prod.fst) x) =
        decide ((rest[elemRank (rest.map Prod.fst) x - 1]'(by omega)).1 = x) := by
      simp [updRepHit, h.1, h.2]
    rw [hhit]
    simp only [h.1, h.2, and_self, ↓reduceDIte]
    have hj : elemRank (rest.map Prod.fst) x - 1 < rest.length := by omega
    by_cases hxeq : (rest[elemRank (rest.map Prod.fst) x - 1]'hj).1 = x
    · simp only [hxeq, decide_true, ↓reduceIte]
    · simp only [hxeq, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [childAt_of_pos_le first rest h.1 h.2]
  · have hhit : updRepHit rest (x, elemRank (rest.map Prod.fst) x) = false := by
      simp [updRepHit, h]
    rw [hhit]
    simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    have hr0 : elemRank (rest.map Prod.fst) x = 0 := by omega
    rw [hr0, childAt_zero]

/-- Rewriting a `sum` of conditional terms into a `filter` sum. -/
theorem sum_if_eq_filter_sum {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    (l.map fun x ↦ if p x then 0 else f x).sum =
      ((l.filter fun x ↦ !p x).map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p a <;> simp [ih]

/-- Zipping `l` with `l.map f` equals mapping `x ↦ (x, f x)`. -/
theorem zip_map_eq_map_pair {α β : Type*} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun x ↦ (x, f x) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [ih]

/-- Sum of `f x + 1` over a list is at least `l.length`. -/
theorem length_le_sum_succ {α : Type*} (l : List α) (f : α → ℕ) :
    l.length ≤ (l.map fun x ↦ f x + 1).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Sum of `seqSearchWork` over a list is at least its length. -/
theorem length_le_sum_seqSearchWork {K : Type*} [LinearOrder K] (nodeCost : List K → K → ℕ)
    (t : IST K) (l : List K) : l.length ≤ (l.map (seqSearchWork nodeCost t)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := seqSearchWork_pos nodeCost t a
    omega

/-- Monotonicity of list sums along a sublist. -/
theorem sum_map_sublist_le {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂) (f : α → ℕ) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- Length bound for `pmerge` on strictly sorted inputs: `|(pmerge a b).val| ≤ |a| + |b|`. -/
theorem pmerge_length_le {K : Type*} [LinearOrder K] {a b : List K}
    (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) :
    (pmerge a b).val.length ≤ a.length + b.length := by
  have hm := pmerge_spec ha hb
  have hcard : (pmerge a b).val.length = (pmerge a b).val.toFinset.card :=
    (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hm.1)).symm
  have hsub : (pmerge a b).val.toFinset ⊆ a.toFinset ∪ b.toFinset := by
    intro x hx
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    exact (hm.2 x).mp (List.mem_toFinset.mp hx)
  calc (pmerge a b).val.length = (pmerge a b).val.toFinset.card := hcard
    _ ≤ (a.toFinset ∪ b.toFinset).card := Finset.card_le_card hsub
    _ ≤ a.toFinset.card + b.toFinset.card := Finset.card_union_le _ _
    _ ≤ a.length + b.length :=
        Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)

/-- Combined structural properties of `miss` and `runs` for a sorted batch `ks` routed through
`rep = rest.map Prod.fst`: sublist preservation, rank/miss-flag consistency, duplicate-free run
tags, and tag bounds `rs.1 ≤ rest.length`. -/
theorem miss_runs_props {K : Type*} [LinearOrder K]
    {rest : List (K × Bool × IST K)} {ks : List K} (hkeys : ks.Pairwise (· < ·)) :
    let rep := rest.map Prod.fst
    let tagged := ks.map fun x ↦ (x, elemRank rep x)
    let miss := tagged.filter fun xr ↦ !updRepHit rest xr
    let runs := groupRuns (miss.map fun xr ↦ (xr.2, xr.1))
    (miss.map Prod.fst).Sublist ks ∧
      (∀ xr ∈ miss, xr.2 = elemRank rep xr.1 ∧ updRepHit rest xr = false) ∧
      (runs.map Prod.fst).Nodup ∧
      (∀ rs ∈ runs, rs.1 ≤ rest.length) := by
  intro rep tagged miss runs
  have hsub : (miss.map Prod.fst).Sublist ks := by
    have h1 : miss.Sublist tagged := List.filter_sublist
    have h2 := h1.map Prod.fst
    have h3 : tagged.map Prod.fst = ks := by
      simp only [tagged, List.map_map]; exact List.map_id'' (fun _ ↦ rfl) ks
    rwa [h3] at h2
  have hrank : ∀ xr ∈ miss, xr.2 = elemRank rep xr.1 ∧ updRepHit rest xr = false := by
    intro xr hxr
    rw [show miss = tagged.filter fun xr ↦ !updRepHit rest xr from rfl, List.mem_filter,
      show tagged = ks.map fun x ↦ (x, elemRank rep x) from rfl, List.mem_map] at hxr
    rcases hxr.1 with ⟨y, _, rfl⟩
    exact ⟨rfl, by simpa using hxr.2⟩
  have hnd : (runs.map Prod.fst).Nodup :=
    nodup_of_pairwise_lt (groupRuns_rank_pairwise_lt rep
      (hkeys.sublist hsub) fun xr hxr ↦ (hrank xr hxr).1)
  have hbnd : ∀ rs ∈ runs, rs.1 ≤ rest.length := by
    intro rs hrs
    have hne := groupRuns_nonempty _ rs hrs
    rcases List.exists_mem_of_ne_nil rs.2 hne with ⟨y, hy⟩
    have hmem := groupRuns_mem_tag _ rs hrs y hy
    rcases List.mem_map.mp hmem with ⟨xr, hxr, heq⟩
    rcases Prod.mk.inj heq with ⟨hr1, _⟩
    have hr2 := (hrank xr hxr).1
    have hle := elemRank_le_length rep xr.1
    have hlen : rep.length = rest.length := List.length_map _
    omega
  exact ⟨hsub, hrank, hnd, hbnd⟩

end

end Papers.arxiv_2306_13785
