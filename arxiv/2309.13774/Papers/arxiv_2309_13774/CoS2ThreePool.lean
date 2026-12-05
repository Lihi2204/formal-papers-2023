module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v1),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.CoS2ThreeState
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Ring

/-!
# Greedy Pool Scheduler and Cycle-Split Helpers for 3-State CoS-2

Helper infrastructure for the right-to-left split/merge involution on 3-state CoS-2 walks:
list splitting and rotation (`splitAtElem`, `rotateTo`), duplicate-vertex witness search
(`findCycleContaining`, `findFirstBadAux`), cyclic-rotation permutations (`RotPerm`), and the
greedy `nextPair?` tail-cycle scheduler (`schedulePool`).

## Main declarations

- `Papers.arxiv_2309_13774.splitAtElem`, `Papers.arxiv_2309_13774.rotateTo`:
  List splitting and cyclic rotation bringing a target vertex to the cycle head.
- `Papers.arxiv_2309_13774.findCycleContaining`, `Papers.arxiv_2309_13774.BadWitnessThree`,
  `Papers.arxiv_2309_13774.findFirstBadAux`: First repeated-vertex / tail-collision locator.
- `Papers.arxiv_2309_13774.RotPerm`, `Papers.arxiv_2309_13774.schedulePoolAux`,
  `Papers.arxiv_2309_13774.schedulePool`, `Papers.arxiv_2309_13774.nodup_of_flatten_nodup`,
  `Papers.arxiv_2309_13774.tail_prefix_step`: Greedy pool scheduler and shared helper lemmas
  reconstructing unique valid tails.

## Source correspondence

- `main.tex` (`\label{subsec:approach2}`, line 102)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### List splitting, cyclic rotation, and repeated-vertex locator -/

/-- Splits `l` at the first occurrence of `m` into `(prefix, suffix)`. -/
def splitAtElem {α : Type*} [DecidableEq α] (m : α) : List α → List α × List α
  | [] => ([], [])
  | x :: xs => if x = m then ([], xs) else let r := splitAtElem m xs; (x :: r.1, r.2)

private lemma splitAtElem_spec {α : Type*} [DecidableEq α] (m : α) :
    ∀ (l : List α), m ∈ l →
      l = (splitAtElem m l).1 ++ m :: (splitAtElem m l).2 ∧ m ∉ (splitAtElem m l).1
  | [], hm => by cases hm
  | x :: xs, hm => by
    dsimp [splitAtElem]; split_ifs with hxm
    · subst hxm; simp
    · have ih := splitAtElem_spec m xs ((List.mem_cons.mp hm).resolve_left (Ne.symm hxm))
      exact ⟨by simpa using ih.1, by simp [Ne.symm hxm, ih.2]⟩

private lemma splitAtElem_unique {α : Type*} [DecidableEq α] (m : α) :
    ∀ (p1 p2 : List α), m ∉ p1 → splitAtElem m (p1 ++ m :: p2) = (p1, p2)
  | [], _, _ => by simp [splitAtElem]
  | x :: p1, p2, hnot => by
    have hxm : x ≠ m := fun h ↦ hnot (h ▸ List.mem_cons_self)
    simp [splitAtElem, hxm, splitAtElem_unique m p1 p2 (fun h ↦ hnot (List.mem_cons_of_mem _ h))]

/-- Rotates `l` so that the first occurrence of `m` becomes the list head. -/
def rotateTo {α : Type*} [DecidableEq α] (m : α) (l : List α) : List α :=
  let r := splitAtElem m l; m :: (r.2 ++ r.1)

theorem rotateTo_def {α : Type*} [DecidableEq α] (m : α) (l : List α) :
    rotateTo m l = m :: ((splitAtElem m l).2 ++ (splitAtElem m l).1) := by
  dsimp only [rotateTo]

private lemma rotate_append_length {α : Type*} :
    ∀ (a b : List α), (a ++ b).rotate a.length = b ++ a
  | [], _ => by simp
  | x :: xs, b => by
    simp only [List.length_cons, List.cons_append, List.rotate_cons_succ, List.append_assoc,
      rotate_append_length xs (b ++ [x])]; simp

theorem rotateTo_eq_rotate {α : Type*} [DecidableEq α] (m : α) (l : List α) (hm : m ∈ l) :
    rotateTo m l = l.rotate (splitAtElem m l).1.length := by
  dsimp [rotateTo]; rw [← List.cons_append, ← rotate_append_length _ _,
    ← (splitAtElem_spec m l hm).1]

theorem rotateTo_perm {α : Type*} [DecidableEq α] (m : α) (l : List α) (hm : m ∈ l) :
    (rotateTo m l).Perm l := by
  rw [rotateTo_eq_rotate m l hm]; exact List.rotate_perm l _

theorem rotateTo_head_of_rotate {α : Type*} [DecidableEq α] :
    ∀ (d : List α) (hd : d ≠ []), d.Nodup → ∀ k : ℕ, rotateTo (d.head hd) (d.rotate k) = d
  | [], hd, _, _ => (hd rfl).elim
  | h :: tl, _, hnd, k => by
    rw [← List.rotate_mod (h :: tl) k]
    have hlt : k % (h :: tl).length < (h :: tl).length := Nat.mod_lt _ (by simp)
    generalize hr : k % (h :: tl).length = r at hlt ⊢
    cases r with
    | zero => simp [rotateTo, splitAtElem]
    | succ r' =>
      let a := (h :: tl).take (r' + 1); let b := (h :: tl).drop (r' + 1)
      have hsp : a ++ b = h :: tl := List.take_append_drop _ _
      have ha_len : a.length = r' + 1 := List.length_take_of_le (by omega)
      have ha_ne : a ≠ [] := fun hn ↦ by rw [hn] at ha_len; simp at ha_len
      obtain ⟨a0, a', ha_eq⟩ := List.exists_cons_of_ne_nil ha_ne
      have ha0 : a0 = h := by have := congrArg List.head? hsp; rw [ha_eq] at this; simpa using this
      rw [ha0] at ha_eq
      have hnot : h ∉ b := fun hm ↦
        (List.nodup_cons.mp (by rw [← List.cons_append, ← ha_eq, hsp]; exact hnd)).1 (by simp [hm])
      change rotateTo h ((h :: tl).rotate (r' + 1)) = h :: tl
      rw [← hsp, ← ha_len, rotate_append_length, ha_eq]
      dsimp only [rotateTo]; rw [splitAtElem_unique h b a' hnot, ← List.cons_append, ← ha_eq]

/-- Finds the first cycle in a cycle list containing `v`, returning `(before, q, after)`. -/
def findCycleContaining {α : Type*} [DecidableEq α] (v : α) :
    List (List α) → Option (List (List α) × List α × List (List α))
  | [] => none
  | q :: qs => if v ∈ q then some ([], q, qs) else
      (findCycleContaining v qs).map fun (p1, q', p2) ↦ (q :: p1, q', p2)

theorem findCycleContaining_none_iff {α : Type*} [DecidableEq α] (v : α) :
    ∀ post : List (List α), findCycleContaining v post = none ↔ v ∉ post.flatten
  | [] => by simp [findCycleContaining]
  | q :: qs => by
    dsimp [findCycleContaining]; split_ifs with hvq
    · simp [hvq]
    · simp [hvq, findCycleContaining_none_iff v qs]

theorem findCycleContaining_some {α : Type*} [DecidableEq α] {v : α} :
    ∀ {post p1 : List (List α)} {q : List α} {p2 : List (List α)},
      findCycleContaining v post = some (p1, q, p2) →
      post = p1 ++ q :: p2 ∧ v ∈ q ∧ ∀ d ∈ p1, v ∉ d
  | [], _, _, _, h => by simp [findCycleContaining] at h
  | r :: rs, p1, q, p2, h => by
    dsimp [findCycleContaining] at h; split_ifs at h with hvr
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hvr, by simp⟩
    · simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨p1', q', p2', hrec, heq⟩ := h
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      obtain ⟨hpost, hvq, hp1⟩ := findCycleContaining_some hrec
      exact ⟨by simp [hpost], hvq, fun d hd ↦
        (List.mem_cons.mp hd).elim (fun e ↦ e ▸ hvr) (hp1 d)⟩

/-- Sum type encoding either an internal repetition in a cycle (`Sum.inl`) or a collision with a
later tail cycle (`Sum.inr`). -/
abbrev BadWitnessThree (α : Type*) :=
  (List α × α × List α × List α) ⊕
    (List α × α × List α × List (List α) × List α × List (List α))

/-- Scans the remaining suffix of a cycle left-to-right for the first vertex repeated earlier in
the cycle (`Sum.inl`) or occurring in `post` (`Sum.inr`). -/
def findFirstBadAux {α : Type*} [DecidableEq α] (post : List (List α)) :
    List α → List α → Option (BadWitnessThree α)
  | _, [] => none
  | a, x :: xs =>
    if x ∈ a then let r := splitAtElem x a; some (Sum.inl (r.1, x, r.2, xs))
    else match findCycleContaining x post with
      | some (p1, q, p2) => some (Sum.inr (a, x, xs, p1, q, p2))
      | none => findFirstBadAux post (a ++ [x]) xs

@[simp] theorem findFirstBadAux_nil {α : Type*} [DecidableEq α] (post : List (List α))
    (a : List α) : findFirstBadAux post a [] = none := by rfl

theorem findFirstBadAux_cons_not_mem {α : Type*} [DecidableEq α] (post : List (List α))
    {a : List α} {x : α} (hx : x ∉ a) (xs : List α) :
    findFirstBadAux post a (x :: xs) =
      match findCycleContaining x post with
      | some (p1, q, p2) => some (Sum.inr (a, x, xs, p1, q, p2))
      | none => findFirstBadAux post (a ++ [x]) xs := by
  dsimp only [findFirstBadAux]; simp [hx]; rfl

private lemma nodup_append_snoc {α : Type*} {a : List α} {x : α} (hnd : a.Nodup) (hx : x ∉ a) :
    (a ++ [x]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton x,
  fun _ hy _ hz ↦ by simp only [List.mem_singleton] at hz; exact fun e ↦ hx (hz ▸ e ▸ hy)⟩

private lemma notMem_append_snoc {α : Type*} {post : List (List α)} {a : List α} {x : α}
    (ha : ∀ z ∈ a, z ∉ post.flatten) (hx : x ∉ post.flatten) :
    ∀ z ∈ a ++ [x], z ∉ post.flatten := fun z hz ↦
  (List.mem_append.mp hz).elim (ha z) fun hz' ↦ (List.mem_singleton.mp hz') ▸ hx

theorem findFirstBadAux_none {α : Type*} [DecidableEq α] (post : List (List α)) :
    ∀ (rem a : List α), a.Nodup → (∀ z ∈ a, z ∉ post.flatten) →
      findFirstBadAux post a rem = none → (a ++ rem).Nodup ∧ ∀ z ∈ rem, z ∉ post.flatten
  | [], _, ha_nd, _, _ => by simp [ha_nd]
  | x :: xs, a, ha_nd, ha_disj, h => by
    dsimp [findFirstBadAux] at h; split_ifs at h with hxa
    cases hfc : findCycleContaining x post with
    | some _ => rw [hfc] at h; cases h
    | none =>
      rw [hfc] at h; have hx := (findCycleContaining_none_iff x post).mp hfc
      have ih := findFirstBadAux_none post xs (a ++ [x])
        (nodup_append_snoc ha_nd hxa) (notMem_append_snoc ha_disj hx) h
      rw [List.append_assoc, List.singleton_append] at ih
      exact ⟨ih.1, fun z hz ↦ (List.mem_cons.mp hz).elim (fun e ↦ e ▸ hx) (ih.2 z)⟩

theorem findFirstBadAux_inl {α : Type*} [DecidableEq α] (post : List (List α)) :
    ∀ {rem a aPre mid b : List α} {v : α}, a.Nodup → (∀ z ∈ a, z ∉ post.flatten) →
      findFirstBadAux post a rem = some (Sum.inl (aPre, v, mid, b)) →
      a ++ rem = aPre ++ [v] ++ mid ++ [v] ++ b ∧ (aPre ++ [v] ++ mid).Nodup ∧
        ∀ z ∈ aPre ++ [v] ++ mid, z ∉ post.flatten
  | [], _, _, _, _, _, _, _, h => by simp [findFirstBadAux] at h
  | x :: xs, a, aPre, mid, b, v, ha_nd, ha_disj, h => by
    dsimp [findFirstBadAux] at h; split_ifs at h with hxa
    · simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; obtain ⟨heq, _⟩ := splitAtElem_spec x a hxa
      exact ⟨by (conv_lhs => rw [heq]); simp [List.append_assoc],
        by simpa [← heq] using ha_nd, by simpa [← heq] using ha_disj⟩
    · cases hfc : findCycleContaining x post with
      | none =>
        rw [hfc] at h; have hx := (findCycleContaining_none_iff x post).mp hfc
        simpa [List.append_assoc] using findFirstBadAux_inl post
          (nodup_append_snoc ha_nd hxa) (notMem_append_snoc ha_disj hx) h
      | some _ => rw [hfc] at h; cases h

theorem findFirstBadAux_inr {α : Type*} [DecidableEq α] (post : List (List α)) :
    ∀ {rem a a' b : List α} {v : α} {p1 : List (List α)} {q : List α} {p2 : List (List α)},
      a.Nodup → (∀ z ∈ a, z ∉ post.flatten) →
      findFirstBadAux post a rem = some (Sum.inr (a', v, b, p1, q, p2)) →
      a ++ rem = a' ++ [v] ++ b ∧ a'.Nodup ∧ (∀ z ∈ a', z ∉ post.flatten) ∧
        post = p1 ++ q :: p2 ∧ v ∈ q ∧ ∀ d ∈ p1, v ∉ d
  | [], _, _, _, _, _, _, _, _, _, h => by simp [findFirstBadAux] at h
  | x :: xs, a, a', b, v, p1, q, p2, ha_nd, ha_disj, h => by
    dsimp [findFirstBadAux] at h; split_ifs at h with hxa
    · cases h
    · cases hfc : findCycleContaining x post with
      | some _ =>
        rw [hfc] at h; simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hpost, hvq, hp1⟩ := findCycleContaining_some hfc
        exact ⟨by simp, ha_nd, ha_disj, hpost, hvq, hp1⟩
      | none =>
        rw [hfc] at h; have hx := (findCycleContaining_none_iff x post).mp hfc
        simpa [List.append_assoc] using findFirstBadAux_inr post
          (nodup_append_snoc ha_nd hxa) (notMem_append_snoc ha_disj hx) h

theorem findFirstBadAux_append_left {α : Type*} [DecidableEq α] (post : List (List α)) :
    ∀ (p a rem : List α), (a ++ p).Nodup → (∀ z ∈ p, z ∉ post.flatten) →
      findFirstBadAux post a (p ++ rem) = findFirstBadAux post (a ++ p) rem
  | [], _, _, _, _ => by simp
  | x :: ps, a, rem, hnd, hdisj => by
    have hx_a : x ∉ a := fun h ↦ (List.nodup_append.mp hnd).2.2 x h x List.mem_cons_self rfl
    have hfc := (findCycleContaining_none_iff x post).mpr (hdisj x List.mem_cons_self)
    have ih := findFirstBadAux_append_left post ps (a ++ [x]) rem
      (by simpa [List.append_assoc] using hnd) (fun z hz ↦ hdisj z (List.mem_cons_of_mem _ hz))
    simp only [List.cons_append, findFirstBadAux, hx_a, ↓reduceIte, hfc]
    simpa [List.append_assoc] using ih

theorem findFirstBadAux_unique_inl {α : Type*} [DecidableEq α] (post : List (List α))
    (aPre : List α) (v : α) (mid b : List α) (hnd : (aPre ++ [v] ++ mid).Nodup)
    (hdisj : ∀ z ∈ aPre ++ [v] ++ mid, z ∉ post.flatten) :
    findFirstBadAux post [] (aPre ++ [v] ++ mid ++ [v] ++ b) =
      some (Sum.inl (aPre, v, mid, b)) := by
  rw [show aPre ++ [v] ++ mid ++ [v] ++ b = (aPre ++ [v] ++ mid) ++ (v :: b) by simp,
    findFirstBadAux_append_left post _ [] _ (by simpa using hnd) hdisj, List.nil_append]
  have hv : v ∉ aPre := fun hm ↦ (List.nodup_append.mp (List.append_assoc aPre [v] mid ▸
    hnd)).2.2 v hm v List.mem_cons_self rfl
  simp [findFirstBadAux, splitAtElem_unique v aPre mid hv]

/-! ### Cyclic-rotation equivalence and greedy `schedulePool` -/

/-- Two cycle lists agree up to permutation of cycles and cyclic rotation of each cycle. -/
def RotPerm {α : Type*} (xs ys : List (List α)) : Prop :=
  ∃ xs', xs.Perm xs' ∧ List.Forall₂ (fun x y ↦ ∃ k, x = y.rotate k) xs' ys

theorem forall₂_append {α β : Type*} {R : α → β → Prop} {xs₁ xs₂ : List α}
    {ys₁ ys₂ : List β} (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with | nil => exact h2 | cons hxy _ ih => exact .cons hxy ih

private lemma forall₂_perm_left {α β : Type*} {R : α → β → Prop} :
    ∀ {xs ys : List α} {zs : List β}, xs.Perm ys → List.Forall₂ R ys zs →
      ∃ zs', zs.Perm zs' ∧ List.Forall₂ R xs zs'
  | _, _, [], .nil, .nil => ⟨[], .nil, .nil⟩
  | _, _, z :: _, .cons _ hxy, .cons hxz hfor => by
    obtain ⟨zs', hp, hf⟩ := forall₂_perm_left hxy hfor; exact ⟨z :: zs', .cons z hp, .cons hxz hf⟩
  | _, _, z₁ :: z₂ :: zs, .swap _ _ _, .cons h1 (.cons h2 hfor) =>
    ⟨z₂ :: z₁ :: zs, .swap z₂ z₁ zs, .cons h2 (.cons h1 hfor)⟩
  | _, _, _, .trans h1 h2, hfor => by
    obtain ⟨zs₁, hp₁, hf₁⟩ := forall₂_perm_left h2 hfor
    obtain ⟨zs₂, hp₂, hf₂⟩ := forall₂_perm_left h1 hf₁
    exact ⟨zs₂, hp₁.trans hp₂, hf₂⟩

theorem forall₂_append_right_inv {α β : Type*} {R : α → β → Prop} :
    ∀ {xs : List α} {ys₁ ys₂ : List β}, List.Forall₂ R xs (ys₁ ++ ys₂) →
      ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂
  | xs, [], _, h => ⟨[], xs, rfl, .nil, h⟩
  | [], _ :: _, _, h => by cases h
  | x :: _, _ :: _, _, .cons hxy hfor => by
    obtain ⟨xs₁, xs₂, rfl, h1, h2⟩ := forall₂_append_right_inv hfor
    exact ⟨x :: xs₁, xs₂, rfl, .cons hxy h1, h2⟩

private lemma rotPerm_refl {α : Type*} (xs : List (List α)) : RotPerm xs xs :=
  ⟨xs, .refl _, by induction xs with
    | nil => exact .nil | cons _ _ ih => exact .cons ⟨0, (List.rotate_zero _).symm⟩ ih⟩

theorem rotPerm_perm_right {α : Type*} {xs ys ys' : List (List α)}
    (hr : RotPerm xs ys) (hp : ys.Perm ys') : RotPerm xs ys' := by
  obtain ⟨m, hm, hf⟩ := hr; obtain ⟨m', hm', hf'⟩ := forall₂_perm_left hp.symm hf.flip
  exact ⟨m', hm.trans hm', hf'.flip⟩

theorem rotPerm_flatten_perm {α : Type*} {xs ys : List (List α)} (hr : RotPerm xs ys) :
    xs.flatten.Perm ys.flatten := by
  obtain ⟨m, hm, hf⟩ := hr
  have hf_p : m.flatten.Perm ys.flatten := by
    clear hm; induction hf with
    | nil => exact .nil
    | cons hxy _ ih => obtain ⟨k, rfl⟩ := hxy; exact (List.rotate_perm _ k).append ih
  exact hm.flatten.trans hf_p

theorem rotPerm_length_eq {α : Type*} {xs ys : List (List α)} (hr : RotPerm xs ys) :
    xs.length = ys.length := by
  obtain ⟨m, hm, hf⟩ := hr; exact hm.length_eq.trans hf.length_eq

theorem rotPerm_mk {α : Type*} {xs xs' ys : List (List α)} (hp : xs.Perm xs')
    (hf : List.Forall₂ (fun x y ↦ ∃ k, x = y.rotate k) xs' ys) : RotPerm xs ys :=
  ⟨xs', hp, hf⟩

theorem rotPerm_dest {α : Type*} {xs ys : List (List α)} (hr : RotPerm xs ys) :
    ∃ xs', xs.Perm xs' ∧ List.Forall₂ (fun x y ↦ ∃ k, x = y.rotate k) xs' ys := hr

private lemma rotPerm_nonempty {α : Type*} {xs ys : List (List α)} (hr : RotPerm xs ys)
    (hne : ∀ d ∈ ys, d ≠ []) : ∀ d ∈ xs, d ≠ [] := fun d hd ↦ by
  obtain ⟨m, hm, hf⟩ := hr
  have hf_ne : ∀ d ∈ m, d ≠ [] := by
    clear hm hd; induction hf with
    | nil => intro _ h; cases h
    | @cons a b _ _ hab _ ih =>
      intro d hd; rcases List.mem_cons.mp hd with rfl | hm'
      · intro h0; obtain ⟨k, rfl⟩ := hab
        have := (List.rotate_perm b k).length_eq; rw [h0, List.length_nil] at this
        exact hne b List.mem_cons_self (List.eq_nil_of_length_eq_zero this.symm)
      · exact ih (fun e he ↦ hne e (List.mem_cons_of_mem _ he)) d hm'
  exact hf_ne d (hm.subset hd)

private def pickByPair {n : ℕ} (P : Pairing n) (p : Fin n) :
    List (List (Fin (2 * n))) → Option (List (Fin (2 * n)) × List (List (Fin (2 * n))))
  | [] => none
  | q :: qs =>
    match q.find? (fun x ↦ decide (pairIdx P x = p)) with
    | some x => some (rotateTo x q, qs)
    | none => (pickByPair P p qs).map fun (q', rem) ↦ (q', q :: rem)

private lemma pickByPair_some {n : ℕ} {P : Pairing n} {p : Fin n} :
    ∀ {pool : List (List (Fin (2 * n)))} {q' : List (Fin (2 * n))}
      {rem : List (List (Fin (2 * n)))},
      pickByPair P p pool = some (q', rem) →
      ∃ q x, x ∈ q ∧ pairIdx P x = p ∧ q' = rotateTo x q ∧
        pool.Perm (q :: rem) ∧ rem.length + 1 = pool.length
  | [], _, _, h => by simp [pickByPair] at h
  | q :: qs, q', rem, h => by
    dsimp [pickByPair] at h
    cases hv : q.find? (fun x ↦ decide (pairIdx P x = p)) with
    | some x =>
      rw [hv] at h; injection h with h; injection h with h1 h2; subst h1 h2
      obtain ⟨hx, _, _, hq_eq, _⟩ := List.find?_eq_some_iff_append.mp hv
      exact ⟨q, x, hq_eq ▸ by simp, decide_eq_true_eq.mp hx, rfl, .refl _, rfl⟩
    | none =>
      rw [hv] at h; simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨q₁, rem₁, hrec, heq⟩ := h; injection heq with h1 h2; subst h1 h2
      obtain ⟨q₀, x, hx, hp, hrot, hperm, hlen⟩ := pickByPair_some hrec
      exact ⟨q₀, x, hx, hp, hrot, (List.Perm.cons q hperm).trans (.swap q₀ q rem₁), by simp [hlen]⟩

private lemma pickByPair_isSome {n : ℕ} {P : Pairing n} {p : Fin n} :
    ∀ {pool : List (List (Fin (2 * n)))}, (∃ x ∈ pool.flatten, pairIdx P x = p) →
      ∃ q' rem, pickByPair P p pool = some (q', rem)
  | [], ⟨_, hx, _⟩ => by simp at hx
  | q :: qs, ⟨x, hx, hp⟩ => by
    dsimp [pickByPair]
    cases hv : q.find? (fun y ↦ decide (pairIdx P y = p)) with
    | some y => exact ⟨rotateTo y q, qs, rfl⟩
    | none =>
      have hnot : x ∉ q := fun hxq ↦ (List.find?_eq_none.mp hv x hxq) (decide_eq_true hp)
      obtain ⟨q', rem, hrec⟩ := pickByPair_isSome ⟨x, by simpa [hnot] using hx, hp⟩
      exact ⟨q', q :: rem, by simp [hrec]⟩

theorem nodup_flatten_eq_of_mem {α : Type*} :
    ∀ {cs : List (List α)}, cs.flatten.Nodup → ∀ {q₁ q₂ : List α} {v : α},
      q₁ ∈ cs → v ∈ q₁ → q₂ ∈ cs → v ∈ q₂ → q₁ = q₂
  | [], _, _, _, _, h1, _, _, _ => by cases h1
  | c :: cs, hnd, q₁, q₂, v, h1, hv1, h2, hv2 => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact (hnd.2.2 v hv1 v (List.mem_flatten.mpr ⟨q₂, h2', hv2⟩) rfl).elim
    · exact (hnd.2.2 v hv2 v (List.mem_flatten.mpr ⟨q₁, h1', hv1⟩) rfl).elim
    · exact nodup_flatten_eq_of_mem hnd.2.1 h1' hv1 h2' hv2

private lemma pairCount_eq_one_unique {n : ℕ} (P : Pairing n) (p : Fin n) :
    ∀ {l : List (Fin (2 * n))}, pairCount P l p = 1 →
      ∀ {x y}, x ∈ l → y ∈ l → pairIdx P x = p → pairIdx P y = p → x = y
  | [], _, _, _, hx, _, _, _ => by cases hx
  | a :: as, hc, x, y, hx, hy, hpx, hpy => by
    rw [pairCount_cons] at hc; split_ifs at hc with hap
    · have hnone := (pairCount_eq_zero_iff P as p).mp (by omega)
      rcases List.mem_cons.mp hx with rfl | hxa <;> rcases List.mem_cons.mp hy with rfl | hya
      exacts [rfl, (hnone _ hya hpy).elim, (hnone _ hxa hpx).elim, (hnone _ hxa hpx).elim]
    · rcases List.mem_cons.mp hx with rfl | hxa <;> rcases List.mem_cons.mp hy with rfl | hya
      exacts [(hap hpx).elim, (hap hpx).elim, (hap hpy).elim,
        pairCount_eq_one_unique P p (by omega) hxa hya hpx hpy]

private lemma pickByPair_unique {n : ℕ} {P : Pairing n} {p : Fin n}
    {pool : List (List (Fin (2 * n)))} (hnd : pool.flatten.Nodup)
    (hc1 : pairCount P pool.flatten p = 1) {d₀ : List (Fin (2 * n))}
    {ds₀ : List (List (Fin (2 * n)))} (hperm₀ : pool.Perm (d₀ :: ds₀)) {x : Fin (2 * n)}
    (hx : x ∈ d₀) (hpx : pairIdx P x = p) {q' : List (Fin (2 * n))}
    {rem : List (List (Fin (2 * n)))} (hpick : pickByPair P p pool = some (q', rem)) :
    q' = rotateTo x d₀ ∧ rem.Perm ds₀ := by
  obtain ⟨q, y, hy, hpy, rfl, hperm₁, _⟩ := pickByPair_some hpick
  obtain rfl := pairCount_eq_one_unique P p hc1
    (hperm₀.flatten.symm.subset (by simp [hx])) (hperm₁.flatten.symm.subset (by simp [hy])) hpx hpy
  obtain rfl : q = d₀ := nodup_flatten_eq_of_mem hnd
    (hperm₁.symm.subset List.mem_cons_self) hy (hperm₀.symm.subset List.mem_cons_self) hx
  exact ⟨rfl, (hperm₁.symm.trans hperm₀).cons_inv⟩

/-- Bounded fuel auxiliary loop for greedy `nextPair?` tail scheduling. -/
def schedulePoolAux {n : ℕ} (P : Pairing n) :
    ℕ → (Fin n → ℕ) → List (List (Fin (2 * n))) → List (List (Fin (2 * n)))
  | 0, _, pool => pool
  | m + 1, cnt, pool =>
    if pool = [] then []
    else match nextPair? cnt with
      | none => pool
      | some p => match pickByPair P p pool with
        | none => pool
        | some (q', rem) => q' :: schedulePoolAux P m (fun r ↦ cnt r + pairCount P q' r) rem

/-- Reorders and rotates a pool of disjoint cycles to satisfy `IsCoS2ThreeTail P cnt`. -/
def schedulePool {n : ℕ} (P : Pairing n) (cnt : Fin n → ℕ)
    (pool : List (List (Fin (2 * n)))) : List (List (Fin (2 * n))) :=
  schedulePoolAux P pool.length cnt pool

private lemma schedulePoolAux_weight {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    ∀ (m : ℕ) (pool : List (List (Fin (2 * n)))) (cnt : Fin n → ℕ),
      pool.length ≤ m → cycleListWeight g (schedulePoolAux P m cnt pool) = cycleListWeight g pool
  | m, [], _, _ => by cases m <;> rfl
  | 0, _ :: _, _, hlen => by simp at hlen
  | m + 1, d :: ds, cnt, hlen => by
    dsimp only [schedulePoolAux]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (List.cons_ne_nil d ds))]
    cases hnx : nextPair? cnt with
    | none => rfl
    | some p =>
      dsimp only
      cases hpick : pickByPair P p (d :: ds) with
      | none => rfl
      | some qr =>
        rcases qr with ⟨q', rem⟩; dsimp only
        obtain ⟨q, x, hx, _, rfl, hperm, hlen_r⟩ := pickByPair_some hpick
        rw [cycleListWeight_cons, schedulePoolAux_weight P g m rem _
            (by simp only [List.length_cons] at hlen hlen_r; omega),
          rotateTo_eq_rotate x q hx, singleCycleWeight_rotate, ← cycleListWeight_cons]
        simp only [cycleListWeight_def]; exact (hperm.map _).prod_eq.symm

theorem schedulePool_weight {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (pool : List (List (Fin (2 * n))))
    (cnt : Fin n → ℕ) : cycleListWeight g (schedulePool P cnt pool) = cycleListWeight g pool :=
  schedulePoolAux_weight P g pool.length pool cnt le_rfl

private lemma schedulePoolAux_spec {n : ℕ} (P : Pairing n) :
    ∀ (m : ℕ) (pool : List (List (Fin (2 * n)))) (cnt : Fin n → ℕ),
      pool.length ≤ m → pool.flatten.Nodup → (∀ d ∈ pool, d ≠ []) →
      (∀ r, cnt r + pairCount P pool.flatten r = 2) →
      (∀ done rem, pool.Perm (done ++ rem) → rem ≠ [] →
        ∃ r, cnt r + pairCount P done.flatten r = 1) →
      RotPerm (schedulePoolAux P m cnt pool) pool ∧
        IsCoS2ThreeTail P cnt (schedulePoolAux P m cnt pool)
  | m, [], _, _, _, _, _, _ => by cases m <;> exact ⟨rotPerm_refl [], trivial⟩
  | 0, _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | m + 1, d₀ :: ds₀, cnt, hlen, hnd, hne, htot, hstep => by
    have hnx : ∃ p, nextPair? cnt = some p := by
      obtain ⟨r, hr⟩ := hstep [] (d₀ :: ds₀) (.refl _) (by simp)
      simp only [List.flatten_nil, pairCount_nil, add_zero] at hr
      cases hn : nextPair? cnt with
      | none => exact ((nextPair?_eq_none_iff cnt).mp hn r hr).elim
      | some p => exact ⟨p, rfl⟩
    obtain ⟨p, hp⟩ := hnx; have hcnt_p := ((nextPair?_eq_some_iff cnt p).mp hp).1
    have hrem_p : pairCount P (d₀ :: ds₀).flatten p = 1 := by have := htot p; omega
    obtain ⟨v, hv_flat, hv_p⟩ := (one_le_pairCount_iff P (d₀ :: ds₀).flatten p).mp (by omega)
    obtain ⟨q', rem, hpick⟩ := pickByPair_isSome ⟨v, hv_flat, hv_p⟩
    obtain ⟨q, x, hx, hxp, rfl, hperm, hlen_r⟩ := pickByPair_some hpick
    have hnd_rem : rem.flatten.Nodup :=
      (List.nodup_append.mp (List.flatten_cons ▸ (hperm.flatten.nodup_iff).mp hnd)).2.1
    have hpc_eq : ∀ r, pairCount P (rotateTo x q) r = pairCount P q r :=
      fun r ↦ pairCount_perm P (rotateTo_perm x q hx) r
    obtain ⟨ih_rp, ih_tail⟩ := schedulePoolAux_spec P m rem
      (fun r ↦ cnt r + pairCount P (rotateTo x q) r)
      (by simp only [List.length_cons] at hlen hlen_r; omega) hnd_rem
      (fun e he ↦ hne e (hperm.symm.subset (List.mem_cons_of_mem _ he)))
      (fun r ↦ by
        have h1 := htot r; rw [pairCount_perm P hperm.flatten r, List.flatten_cons,
          pairCount_append] at h1; rw [hpc_eq r]; omega)
      (fun done' rem' hpr hne' ↦ by
        obtain ⟨r, hr⟩ := hstep (q :: done') rem' (hperm.trans (.cons q hpr)) hne'
        exact ⟨r, by rw [hpc_eq r]; simp only [List.flatten_cons, pairCount_append] at hr; omega⟩)
    dsimp only [schedulePoolAux]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (List.cons_ne_nil d₀ ds₀)), hp]; dsimp only
    rw [hpick]; dsimp only
    refine ⟨?_, ⟨by simp [rotateTo], by simp [rotateTo, hxp, hp], ih_tail⟩⟩
    obtain ⟨m', hm, hf⟩ := ih_rp
    exact rotPerm_perm_right ⟨rotateTo x q :: m', .cons _ hm,
      .cons ⟨_, rotateTo_eq_rotate x q hx⟩ hf⟩ hperm.symm

theorem schedulePoolAux_eq_of_isValidTail {n : ℕ} (P : Pairing n) :
    ∀ (rest : List (List (Fin (2 * n)))) (m : ℕ) (pool : List (List (Fin (2 * n))))
      (cnt : Fin n → ℕ), pool.length ≤ m → (∀ d ∈ rest, d ≠ []) → rest.flatten.Nodup →
      (∀ r, cnt r + pairCount P rest.flatten r = 2) → IsCoS2ThreeTail P cnt rest →
      RotPerm pool rest → schedulePoolAux P m cnt pool = rest
  | [], m, pool, _, _, _, _, _, _, ⟨_, hm, hf⟩ => by
    obtain rfl : pool = [] := List.eq_nil_of_length_eq_zero (hm.length_eq.trans hf.length_eq)
    cases m <;> rfl
  | _ :: _, 0, _, _, _, _, _, _, _, ⟨_, hm, hf⟩ => by
    have := hm.length_eq.trans hf.length_eq; simp only [List.length_cons] at this; omega
  | d :: ds, m + 1, pool, cnt, hlen, hne, hnd, htot, ⟨hd, hnx, htail⟩, ⟨_, hperm_m, hfor⟩ => by
    cases hfor with
    | cons hd' hfor' =>
      rename_i d' ds'
      have hpool_ne : pool ≠ [] := fun h0 ↦ by simp [h0] at hperm_m
      have hnd_rest := List.nodup_append.mp (List.flatten_cons ▸ hnd)
      have hnd_pool : pool.flatten.Nodup :=
        ((rotPerm_flatten_perm ⟨d' :: ds', hperm_m, .cons hd' hfor'⟩).nodup_iff).mpr hnd
      set p := pairIdx P (d.head hd)
      have hp1 : pairCount P pool.flatten p = 1 := by
        have hc := ((nextPair?_eq_some_iff cnt p).mp hnx).1; have htotp := htot p
        rw [pairCount_perm P (rotPerm_flatten_perm ⟨d' :: ds', hperm_m, .cons hd' hfor'⟩) p]
        omega
      obtain ⟨k, hk⟩ := hd'
      have hxd' : d.head hd ∈ d' := hk ▸ (List.rotate_perm d k).symm.subset (List.head_mem hd)
      obtain ⟨q', rem, hpick⟩ := pickByPair_isSome
        ⟨d.head hd, hperm_m.flatten.symm.subset (by simp [hxd']), rfl⟩
      obtain ⟨hq', hrem⟩ := pickByPair_unique hnd_pool hp1 hperm_m hxd' rfl hpick
      obtain ⟨_, _, _, _, _, _, hlen_r⟩ := pickByPair_some hpick
      dsimp only [schedulePoolAux]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpool_ne), hnx]; dsimp only; rw [hpick]; dsimp only
      rw [hq', hk, rotateTo_head_of_rotate d hd hnd_rest.1 k]
      congr 1; exact schedulePoolAux_eq_of_isValidTail P ds m rem
        (fun r ↦ cnt r + pairCount P d r) (by omega)
        (fun e he ↦ hne e (List.mem_cons_of_mem _ he)) hnd_rest.2.1
        (fun r ↦ by have h1 := htot r; rw [List.flatten_cons, pairCount_append] at h1; omega)
        htail ⟨ds', hrem, hfor'⟩

theorem schedulePool_eq_of_isValidTail {n : ℕ} (P : Pairing n)
    (rest pool : List (List (Fin (2 * n)))) (cnt : Fin n → ℕ)
    (hne : ∀ d ∈ rest, d ≠ []) (hnd : rest.flatten.Nodup)
    (htot : ∀ r, cnt r + pairCount P rest.flatten r = 2) (htail : IsCoS2ThreeTail P cnt rest)
    (hrot : RotPerm pool rest) : schedulePool P cnt pool = rest :=
  schedulePoolAux_eq_of_isValidTail P rest pool.length pool cnt le_rfl hne hnd htot htail hrot

private lemma exists_split_first_mem {α : Type*} (P : α → Prop) :
    ∀ (l : List α), (∃ x ∈ l, P x) →
      ∃ pre x suf, l = pre ++ x :: suf ∧ P x ∧ ∀ y ∈ pre, ¬ P y
  | [], ⟨_, hx, _⟩ => by cases hx
  | a :: as, h => by
    classical
    by_cases ha : P a
    · exact ⟨[], a, as, rfl, ha, fun _ hy ↦ by cases hy⟩
    · obtain ⟨y, hy, hpy⟩ := h
      obtain ⟨pre, x, suf, heq, hx, hnot⟩ := exists_split_first_mem P as
        ⟨y, (List.mem_cons.mp hy).resolve_left fun e ↦ ha (e ▸ hpy), hpy⟩
      exact ⟨a :: pre, x, suf, by simp [heq], hx,
        fun z hz ↦ (List.mem_cons.mp hz).elim (fun e ↦ e ▸ ha) (hnot z)⟩

theorem nodup_of_flatten_nodup {α : Type*} :
    ∀ {cs : List (List α)}, cs.flatten.Nodup → (∀ c ∈ cs, c ≠ []) → cs.Nodup
  | [], _, _ => .nil
  | c :: cs, hnd, hne => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    refine List.nodup_cons.mpr ⟨fun hc ↦ ?_,
      nodup_of_flatten_nodup hnd.2.1 fun d hd ↦ hne d (List.mem_cons_of_mem _ hd)⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c (hne c List.mem_cons_self)
    exact hnd.2.2 x hx x (List.mem_flatten.mpr ⟨c, hc, hx⟩) rfl

theorem exists_perm_append_of_sub_disj {α : Type*} :
    ∀ {sub pool done rem : List α}, pool.Nodup → pool.Perm (done ++ rem) → sub.Nodup →
      (∀ x ∈ sub, x ∈ pool ∧ x ∉ rem) → ∃ r, done.Perm (sub ++ r)
  | [], _, done, _, _, _, _, _ => ⟨done, .refl _⟩
  | x :: xs, pool, done, rem, hnd_p, hperm, hnd_s, hsub => by
    classical
    obtain ⟨hxp, hx_rem⟩ := hsub x List.mem_cons_self
    have hx_done : x ∈ done := (List.mem_append.mp (hperm.subset hxp)).resolve_right hx_rem
    have hperm_d : done.Perm (x :: done.erase x) := List.perm_cons_erase hx_done
    have hperm' : (pool.erase x).Perm (done.erase x ++ rem) :=
      ((List.perm_cons_erase hxp).symm.trans (hperm.trans (hperm_d.append_right rem))).cons_inv
    obtain ⟨r, hr⟩ := exists_perm_append_of_sub_disj (hnd_p.erase x) hperm'
      (List.nodup_cons.mp hnd_s).2 fun y hy ↦ by
        obtain ⟨hyp, hyr⟩ := hsub y (List.mem_cons_of_mem _ hy)
        exact ⟨(List.mem_erase_of_ne
          (ne_of_mem_of_not_mem hy (List.nodup_cons.mp hnd_s).1)).mpr hyp, hyr⟩
    exact ⟨r, hperm_d.trans (.cons x hr)⟩

private lemma isCoS2ThreeTail_append_left {n : ℕ} (P : Pairing n) :
    ∀ (before after : List (List (Fin (2 * n)))) (cnt : Fin n → ℕ),
      IsCoS2ThreeTail P cnt (before ++ after) →
      IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P before.flatten p) after
  | [], _, _, h => by simpa using h
  | b :: bs, after, cnt, ⟨_, _, htail⟩ => by
    simpa [List.flatten_cons, pairCount_append, add_assoc] using
      isCoS2ThreeTail_append_left P bs after (fun p ↦ cnt p + pairCount P b p) htail

theorem pairCount_sub_le_of_perm {n : ℕ} (P : Pairing n) {a b r : List (List (Fin (2 * n)))}
    (hp : b.Perm (a ++ r)) (p : Fin n) : pairCount P a.flatten p ≤ pairCount P b.flatten p := by
  have h1 := pairCount_perm P hp.flatten p; rw [List.flatten_append, pairCount_append] at h1; omega

theorem schedulePool_post_props {n : ℕ} (P : Pairing n) (cnt : Fin n → ℕ)
    (c' : List (Fin (2 * n))) (pool : List (List (Fin (2 * n))))
    (hnd : pool.flatten.Nodup) (hne : ∀ d ∈ pool, d ≠ [])
    (htot : ∀ p, (cnt p + pairCount P c' p) + pairCount P pool.flatten p = 2)
    (hstep : ∀ done rem, pool.Perm (done ++ rem) → rem ≠ [] →
      ∃ r, (cnt r + pairCount P c' r) + pairCount P done.flatten r = 1) :
    let post' := schedulePool P (fun p ↦ cnt p + pairCount P c' p) pool
    RotPerm post' pool ∧ (∀ d ∈ post', d ≠ []) ∧
      (∀ p, cnt p + pairCount P (c' :: post').flatten p = 2) ∧
      post'.flatten.Nodup ∧ IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P c' p) post' := by
  obtain ⟨hrp, htail'⟩ := schedulePoolAux_spec P pool.length pool
    (fun p ↦ cnt p + pairCount P c' p) le_rfl hnd hne htot hstep
  refine ⟨hrp, rotPerm_nonempty hrp hne, fun p ↦ ?_,
    ((rotPerm_flatten_perm hrp).nodup_iff).mpr hnd, htail'⟩
  have h1 := htot p; have h2 := pairCount_perm P (rotPerm_flatten_perm hrp) p
  simp only [schedulePool, List.flatten_cons, pairCount_append] at h1 ⊢; rw [h2]; omega

theorem tail_prefix_step {n : ℕ} (P : Pairing n) {rest : List (List (Fin (2 * n)))}
    {cntR : Fin n → ℕ} (htail : IsCoS2ThreeTail P cntR rest)
    {rem : List (List (Fin (2 * n)))} {d₀ : List (Fin (2 * n))} (hd₀_r : d₀ ∈ rest)
    (hd₀ : d₀ ∈ rem) :
    ∃ before d after, rest = before ++ d :: after ∧ d ∈ rem ∧ (∀ x ∈ before, x ∉ rem) ∧
      ∃ hd_ne : d ≠ [],
        cntR (pairIdx P (d.head hd_ne)) +
          pairCount P before.flatten (pairIdx P (d.head hd_ne)) = 1 ∧
        1 ≤ pairCount P rem.flatten (pairIdx P (d.head hd_ne)) := by
  obtain ⟨before, d, after, hrest_eq, hd_rem, hbef⟩ :=
    exists_split_first_mem (· ∈ rem) rest ⟨d₀, hd₀_r, hd₀⟩
  obtain ⟨hd_ne, hnx, _⟩ := isCoS2ThreeTail_append_left P before (d :: after) _ (hrest_eq ▸ htail)
  exact ⟨before, d, after, hrest_eq, hd_rem, hbef, hd_ne, ((nextPair?_eq_some_iff _ _).mp hnx).1,
    (one_le_pairCount_iff P rem.flatten _).mpr
      ⟨d.head hd_ne, List.mem_flatten.mpr ⟨d, hd_rem, List.head_mem hd_ne⟩, rfl⟩⟩

end

end Papers.arxiv_2309_13774
