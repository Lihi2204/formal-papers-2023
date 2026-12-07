module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v4),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.MahajanVinayPaths
import Mathlib.Data.List.Rotate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Mahajan-Vinay Sign-Reversing Involution and Determinant Identity

Formalizes the computable rightmost-bad-clow sign-reversing involution on `ClowSeq n`, proves that
it cancels all repeated-vertex clow sequences while fixing canonical cycle covers, establishes the
Mahajan-Vinay determinant identity `(mvGraph n g).totalVal = g.det` under standard Lean axioms,
and evaluates the order-2 block-diagonal example (`Fig_graphs.pdf` panel c).

## Main declarations

- `Papers.arxiv_2309_13774.mvInvolution`: Computable sign-reversing involution on `ClowSeq n`.
- `Papers.arxiv_2309_13774.mvInvolution_involutive`, `mvInvolution_fixed_iff`,
  `mvInvolution_weight`, and `mvInvolution_sign`: Involution, fixed-point, weight-preservation,
  and sign-reversal properties.
- `Papers.arxiv_2309_13774.mvGraph_eval_eq_det`: Mahajan-Vinay determinant identity.
- `Papers.arxiv_2309_13774.fig1cDisconnectedPath`, `fig1cDisconnectedPath_weight`, and
  `mvGraph_n2_blockDiag_eval`: Concrete order-2 block-diagonal example (`Fig_graphs.pdf` panel c).

## Source correspondence

- `main.tex` (`\label{subsec:determinant}`, lines 41, 64-70)
- `Fig_graphs.pdf` (panel c)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### List rotation, splitting, and rightmost-bad-clow helpers -/

private def listMin {α : Type*} [LinearOrder α] : (l : List α) → l ≠ [] → α
  | [], h => absurd rfl h
  | [x], _ => x
  | x :: y :: ys, _ => min x (listMin (y :: ys) (List.cons_ne_nil y ys))

private lemma listMin_mem {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (h : l ≠ []), listMin l h ∈ l
  | [], h => absurd rfl h
  | [_], _ => List.mem_singleton.mpr rfl
  | x :: y :: ys, _ => by
    dsimp [listMin]
    rcases min_cases x (listMin (y :: ys) (List.cons_ne_nil y ys)) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact List.mem_cons_self
    · rw [h1]; exact List.mem_cons_of_mem _ (listMin_mem (y :: ys) _)

private lemma listMin_le {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (h : l ≠ []) (z : α), z ∈ l → listMin l h ≤ z
  | [], h, _, _ => absurd rfl h
  | [x], _, z, hz => by simp at hz; simp [listMin, hz]
  | x :: y :: ys, _, z, hz => by
    dsimp [listMin]; rcases List.mem_cons.mp hz with rfl | hz'
    exacts [min_le_left _ _, le_trans (min_le_right _ _) (listMin_le (y :: ys) _ z hz')]

private lemma listMin_eq_head_of_le {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) (hperm : l₁.Perm l₂) (hle : ∀ x ∈ l₂, l₂.head h2 ≤ x) :
    listMin l₁ h1 = l₂.head h2 :=
  le_antisymm (listMin_le l₁ h1 _ (hperm.symm.subset (List.head_mem h2)))
    (hle _ (hperm.subset (listMin_mem l₁ h1)))

private def splitAtElem {α : Type*} [DecidableEq α] (m : α) : List α → List α × List α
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
  | [], p2, _ => by simp [splitAtElem]
  | x :: p1, p2, hnot => by
    have hxm : x ≠ m := fun h ↦ hnot (h ▸ List.mem_cons_self)
    simp [splitAtElem, hxm, splitAtElem_unique m p1 p2 (fun h ↦ hnot (List.mem_cons_of_mem _ h))]

private def rotateTo {α : Type*} [DecidableEq α] (m : α) (l : List α) : List α :=
  let r := splitAtElem m l; m :: (r.2 ++ r.1)

private lemma rotateTo_eq_rotate {α : Type*} [DecidableEq α] (m : α) (l : List α) (hm : m ∈ l) :
    rotateTo m l = l.rotate (splitAtElem m l).1.length := by
  have hrot : ∀ (a b : List α), (a ++ b).rotate a.length = b ++ a := by
    intro a; induction a with
    | nil => simp
    | cons x xs ih =>
      intro b; simp only [List.length_cons, List.cons_append, List.rotate_cons_succ,
        List.append_assoc, ih (b ++ [x])]; simp
  dsimp [rotateTo]; rw [← List.cons_append, ← hrot _ _, ← (splitAtElem_spec m l hm).1]

private lemma rotateTo_perm {α : Type*} [DecidableEq α] (m : α) (l : List α) (hm : m ∈ l) :
    (rotateTo m l).Perm l := by rw [rotateTo_eq_rotate m l hm]; exact List.rotate_perm l _

private lemma rotateTo_rotateTo {α : Type*} [DecidableEq α] {a b : α} {xs : List α}
    (hnd : (a :: xs).Nodup) (hb : b ∈ a :: xs) : rotateTo a (rotateTo b (a :: xs)) = a :: xs := by
  obtain ⟨heq, _⟩ := splitAtElem_spec b (a :: xs) hb
  rcases hsp_eq : splitAtElem b (a :: xs) with ⟨p1, p2⟩; rw [hsp_eq] at heq
  have hrot_eq : rotateTo b (a :: xs) = b :: (p2 ++ p1) := by simp [rotateTo, hsp_eq]
  have hrot_nd := hrot_eq ▸ ((rotateTo_perm b (a :: xs) hb).nodup_iff).mpr hnd
  rcases p1 with _ | ⟨x, p1'⟩
  · simp only [List.nil_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    have h1 : rotateTo a (a :: xs) = a :: xs := by dsimp [rotateTo]; rw [show splitAtElem a
      (a :: xs) = ([], xs) from splitAtElem_unique a [] xs (by simp)]; simp
    rw [h1, h1]
  · simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    have heq2 : b :: (p2 ++ (a :: p1')) = (b :: p2) ++ a :: p1' := by simp
    have hsp := splitAtElem_unique a (b :: p2) p1' fun hxm ↦
      (List.nodup_append.mp (heq2 ▸ hrot_nd)).2.2 a hxm a List.mem_cons_self rfl
    rw [← heq2, ← hrot_eq] at hsp; (conv_lhs => rw [rotateTo]); rw [hsp]

private def splitByHead {n : ℕ} (h : Fin (2 * n)) :
    List (List (Fin (2 * n))) → List (List (Fin (2 * n))) × List (List (Fin (2 * n)))
  | [] => ([], [])
  | d :: ds => if hd : d ≠ [] then
      if d.head hd < h then let r := splitByHead h ds; (d :: r.1, r.2) else ([], d :: ds)
    else ([], d :: ds)

private lemma splitByHead_cons_lt {n : ℕ} (h : Fin (2 * n)) {d : List (Fin (2 * n))}
    (hd : d ≠ []) (hlt : d.head hd < h) (ds : List (List (Fin (2 * n)))) :
    splitByHead h (d :: ds) = (d :: (splitByHead h ds).1, (splitByHead h ds).2) := by
  dsimp [splitByHead]; rw [dite_eq_left_of_eq_true (eq_true hd),
    ite_eq_left_iff.mpr (fun h1 ↦ absurd hlt h1)]

private lemma splitByHead_cons_le {n : ℕ} (h : Fin (2 * n)) {d : List (Fin (2 * n))}
    (hd : d ≠ []) (hle : h ≤ d.head hd) (ds : List (List (Fin (2 * n)))) :
    splitByHead h (d :: ds) = ([], d :: ds) := by
  dsimp [splitByHead]; rw [dite_eq_left_of_eq_true (eq_true hd),
    ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 (not_lt_of_ge hle))]

private lemma splitByHead_spec {n : ℕ} (h : Fin (2 * n)) :
    ∀ ds : List (List (Fin (2 * n))), (∀ d ∈ ds, d ≠ []) →
      ds = (splitByHead h ds).1 ++ (splitByHead h ds).2 ∧
      (∀ d ∈ (splitByHead h ds).1, ∀ hd : d ≠ [], d.head hd < h) ∧
      (∀ (q : List (Fin (2 * n))) (qs : List (List (Fin (2 * n)))),
        (splitByHead h ds).2 = q :: qs → ∀ hq : q ≠ [], h ≤ q.head hq)
  | [], _ => by simp [splitByHead]
  | d :: ds, hne => by
    have hd : d ≠ [] := hne d List.mem_cons_self
    by_cases hlt : d.head hd < h
    · rw [splitByHead_cons_lt h hd hlt ds]
      have ih := splitByHead_spec h ds (fun q hq ↦ hne q (List.mem_cons_of_mem _ hq))
      exact ⟨congrArg (d :: ·) ih.1, fun q hq ↦ (by
        rcases List.mem_cons.mp hq with rfl | hq'
        exacts [fun _ ↦ hlt, ih.2.1 q hq']), ih.2.2⟩
    · rw [splitByHead_cons_le h hd (le_of_not_gt hlt) ds]
      exact ⟨rfl, by simp, fun q qs hqs _ ↦ (by
        simp only [List.cons.injEq] at hqs; rcases hqs with ⟨rfl, rfl⟩; exact le_of_not_gt hlt)⟩

private lemma splitByHead_append {n : ℕ} (h : Fin (2 * n)) :
    ∀ preR post : List (List (Fin (2 * n))),
      (∀ d ∈ preR, d ≠ []) → (∀ d ∈ post, d ≠ []) →
      (∀ d ∈ preR, ∀ hd : d ≠ [], d.head hd < h) →
      (∀ (q : List (Fin (2 * n))) (qs : List (List (Fin (2 * n)))),
        post = q :: qs → ∀ hq : q ≠ [], h ≤ q.head hq) →
      splitByHead h (preR ++ post) = (preR, post)
  | [], [], _, _, _, _ => by simp [splitByHead]
  | [], q :: qs, _, hneP, _, hge =>
    splitByHead_cons_le h (hneP q List.mem_cons_self) (hge q qs rfl _) qs
  | d :: preR, post, hneR, hneP, hlt, hge => by
    have hd : d ≠ [] := hneR d List.mem_cons_self
    rw [List.cons_append, splitByHead_cons_lt h hd (hlt d List.mem_cons_self hd) (preR ++ post),
      splitByHead_append h preR post (fun r hr ↦ hneR r (List.mem_cons_of_mem _ hr)) hneP
        (fun r hr ↦ hlt r (List.mem_cons_of_mem _ hr)) hge]

private def findCycleContaining {α : Type*} [DecidableEq α] (v : α) :
    List (List α) → Option (List (List α) × List α × List (List α))
  | [] => none
  | q :: qs => if v ∈ q then some ([], q, qs) else match findCycleContaining v qs with
      | none => none
      | some (p1, q', p2) => some (q :: p1, q', p2)

private lemma findCycleContaining_none_iff {α : Type*} [DecidableEq α] (v : α) :
    ∀ post : List (List α), findCycleContaining v post = none ↔ v ∉ post.flatten
  | [] => by simp [findCycleContaining]
  | q :: qs => by
    dsimp [findCycleContaining]; split_ifs with hvq
    · simp [hvq]
    · cases hrec : findCycleContaining v qs with
      | none => simp [hvq, (findCycleContaining_none_iff v qs).mp hrec]
      | some _ => simp [not_not.mp fun hnot ↦
          by rw [(findCycleContaining_none_iff v qs).mpr hnot] at hrec; cases hrec]

private lemma findCycleContaining_some {α : Type*} [DecidableEq α] {v : α} :
    ∀ {post p1 : List (List α)} {q : List α} {p2 : List (List α)},
      findCycleContaining v post = some (p1, q, p2) →
      post = p1 ++ q :: p2 ∧ v ∈ q ∧ ∀ d ∈ p1, v ∉ d
  | [], _, _, _, h => by simp [findCycleContaining] at h
  | r :: rs, p1, q, p2, h => by
    dsimp [findCycleContaining] at h; split_ifs at h with hvr
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hvr, by simp⟩
    · cases hrec : findCycleContaining v rs with
      | none => rw [hrec] at h; cases h
      | some _ =>
        rw [hrec] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; obtain ⟨heq, hvq, hp1⟩ := findCycleContaining_some hrec
        exact ⟨by simp [heq], hvq, fun d hd ↦
          by rcases List.mem_cons.mp hd with rfl | hd'; exacts [hvr, hp1 d hd']⟩

private lemma findCycleContaining_unique {α : Type*} [DecidableEq α] (v : α) :
    ∀ (p1 : List (List α)) (q : List α) (p2 : List (List α)),
      (∀ d ∈ p1, v ∉ d) → v ∈ q → findCycleContaining v (p1 ++ q :: p2) = some (p1, q, p2)
  | [], q, p2, _, hvq => by simp [findCycleContaining, hvq]
  | d :: p1, q, p2, hp1, hvq => by
    simp [findCycleContaining, hp1 d List.mem_cons_self, findCycleContaining_unique v p1 q p2
      (fun r hr ↦ hp1 r (List.mem_cons_of_mem _ hr)) hvq]

private abbrev BadWitness (α : Type*) :=
  (List α × α × List α × List α) ⊕
    (List α × α × List α × List (List α) × List α × List (List α))

private def findFirstBadAux {α : Type*} [DecidableEq α] (post : List (List α)) :
    List α → List α → Option (BadWitness α)
  | _, [] => none
  | a, x :: xs =>
    if x ∈ a then let r := splitAtElem x a; some (Sum.inl (r.1, x, r.2, xs))
    else match findCycleContaining x post with
      | some (p1, q, p2) => some (Sum.inr (a, x, xs, p1, q, p2))
      | none => findFirstBadAux post (a ++ [x]) xs

private lemma nodup_append_singleton {α : Type*} {a : List α} {x : α} (hnd : a.Nodup)
    (hx : x ∉ a) : (a ++ [x]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton x,
  fun _ hy _ hz ↦ by simp only [List.mem_singleton] at hz; exact fun h ↦ hx ((hz ▸ h) ▸ hy)⟩

private lemma notMem_append_singleton {α : Type*} {post : List (List α)} {a : List α} {x : α}
    (ha : ∀ z ∈ a, z ∉ post.flatten) (hx : x ∉ post.flatten) :
    ∀ z ∈ a ++ [x], z ∉ post.flatten := fun z hz ↦
  (List.mem_append.mp hz).elim (ha z) (fun hz' ↦ (List.mem_singleton.mp hz') ▸ hx)

private lemma findFirstBadAux_none {α : Type*} [DecidableEq α] (post : List (List α)) :
    ∀ (rem a : List α), a.Nodup → (∀ z ∈ a, z ∉ post.flatten) →
      findFirstBadAux post a rem = none → (a ++ rem).Nodup ∧ ∀ z ∈ rem, z ∉ post.flatten
  | [], a, ha_nd, _, _ => by simp [ha_nd]
  | x :: xs, a, ha_nd, ha_disj, h => by
    dsimp [findFirstBadAux] at h; split_ifs at h with hxa
    cases hfc : findCycleContaining x post with
    | some _ => rw [hfc] at h; cases h
    | none =>
      have hx := (findCycleContaining_none_iff x post).mp hfc; rw [hfc] at h
      have ih := findFirstBadAux_none post xs (a ++ [x]) (nodup_append_singleton ha_nd hxa)
        (notMem_append_singleton ha_disj hx) h
      rw [List.append_assoc, List.singleton_append] at ih; exact ⟨ih.1, fun z hz ↦
        by rcases List.mem_cons.mp hz with rfl | hzs; exacts [hx, ih.2 z hzs]⟩

private lemma findFirstBadAux_inl {α : Type*} [DecidableEq α] (post : List (List α)) :
    ∀ {rem a aPre mid b : List α} {v : α}, a.Nodup → (∀ z ∈ a, z ∉ post.flatten) →
      findFirstBadAux post a rem = some (Sum.inl (aPre, v, mid, b)) →
      a ++ rem = aPre ++ [v] ++ mid ++ [v] ++ b ∧ (aPre ++ [v] ++ mid).Nodup ∧
        ∀ z ∈ aPre ++ [v] ++ mid, z ∉ post.flatten
  | [], _, _, _, _, _, _, _, h => by simp [findFirstBadAux] at h
  | x :: xs, a, aPre, mid, b, v, ha_nd, ha_disj, h => by
    dsimp [findFirstBadAux] at h; split_ifs at h with hxa
    · simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; obtain ⟨heq, _⟩ := splitAtElem_spec x a hxa
      have hlhs : a ++ x :: xs = (splitAtElem x a).1 ++ [x] ++
          (splitAtElem x a).2 ++ [x] ++ xs := by (conv_lhs => rw [heq]); simp [List.append_assoc]
      exact ⟨hlhs, by simpa [← heq] using ha_nd, by simpa [← heq] using ha_disj⟩
    · cases hfc : findCycleContaining x post with
      | none =>
        rw [hfc] at h
        have hx := (findCycleContaining_none_iff x post).mp hfc
        simpa [List.append_assoc] using findFirstBadAux_inl post
          (nodup_append_singleton ha_nd hxa) (notMem_append_singleton ha_disj hx) h
      | some _ => rw [hfc] at h; cases h

private lemma findFirstBadAux_inr {α : Type*} [DecidableEq α] (post : List (List α)) :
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
        rw [hfc] at h
        have hx := (findCycleContaining_none_iff x post).mp hfc
        simpa [List.append_assoc] using findFirstBadAux_inr post
          (nodup_append_singleton ha_nd hxa) (notMem_append_singleton ha_disj hx) h

private lemma findFirstBadAux_append_left {α : Type*} [DecidableEq α] (post : List (List α)) :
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

private lemma findFirstBadAux_unique_inl {α : Type*} [DecidableEq α] (post : List (List α))
    (aPre : List α) (v : α) (mid b : List α) (hnd : (aPre ++ [v] ++ mid).Nodup)
    (hdisj : ∀ z ∈ aPre ++ [v] ++ mid, z ∉ post.flatten) :
    findFirstBadAux post [] (aPre ++ [v] ++ mid ++ [v] ++ b) =
      some (Sum.inl (aPre, v, mid, b)) := by
  rw [show aPre ++ [v] ++ mid ++ [v] ++ b = (aPre ++ [v] ++ mid) ++ (v :: b) by simp,
    findFirstBadAux_append_left post _ [] _ (by simpa using hnd) hdisj, List.nil_append]
  have hv : v ∉ aPre := fun hm ↦ (List.nodup_append.mp (List.append_assoc aPre [v] mid ▸
    hnd)).2.2 v hm v List.mem_cons_self rfl
  simp [findFirstBadAux, splitAtElem_unique v aPre mid hv]

private lemma findFirstBadAux_unique_inr {α : Type*} [DecidableEq α]
    (a : List α) (v : α) (b : List α) (p1 : List (List α)) (q : List α) (p2 : List (List α))
    (ha_nd : a.Nodup) (ha_disj : ∀ z ∈ a, z ∉ (p1 ++ q :: p2).flatten) (hv_not : v ∉ a)
    (hv_q : v ∈ q) (hp1 : ∀ d ∈ p1, v ∉ d) :
    findFirstBadAux (p1 ++ q :: p2) [] (a ++ [v] ++ b) = some (Sum.inr (a, v, b, p1, q, p2)) := by
  rw [show a ++ [v] ++ b = a ++ (v :: b) by simp, findFirstBadAux_append_left (p1 ++ q :: p2) a []
    (v :: b) (by simpa using ha_nd) ha_disj, List.nil_append]
  simp [findFirstBadAux, hv_not, findCycleContaining_unique v p1 q p2 hp1 hv_q]

/-! ### Partial clow invariant and rightmost-bad-clow step -/

private structure IsPartialClow (n : ℕ) (cs : List (List (Fin (2 * n)))) : Prop where
  cycles_nonempty : ∀ c ∈ cs, c ≠ []
  head_lt_tail : ∀ c ∈ cs, ∀ x ∈ c.tail, ∀ h : c ≠ [], c.head h < x
  heads_sorted :
    cs.Pairwise (fun c₁ c₂ ↦ ∀ (h1 : c₁ ≠ []) (h2 : c₂ ≠ []), c₁.head h1 < c₂.head h2)

private lemma isPartialClow_head_le {n : ℕ} {cs : List (List (Fin (2 * n)))}
    (hcs : IsPartialClow n cs) {c : List (Fin (2 * n))} (hc : c ∈ cs) (hne : c ≠ [])
    {x : Fin (2 * n)} (hx : x ∈ c) : c.head hne ≤ x := by
  rcases c with _ | ⟨h, xs⟩; · exact absurd rfl hne
  rcases List.mem_cons.mp hx with rfl | hx'
  exacts [le_rfl, le_of_lt (hcs.head_lt_tail (h :: xs) hc x hx' (List.cons_ne_nil h xs))]

private lemma isPartialClow_tail {n : ℕ} {c : List (Fin (2 * n))}
    {rest : List (List (Fin (2 * n)))} (hcs : IsPartialClow n (c :: rest)) : IsPartialClow n rest :=
  ⟨fun d hd ↦ hcs.cycles_nonempty d (List.mem_cons_of_mem _ hd), fun d hd x hx hne ↦
    hcs.head_lt_tail d (List.mem_cons_of_mem _ hd) x hx hne,
   (List.pairwise_cons.mp hcs.heads_sorted).2⟩

private lemma isPartialClow_cons {n : ℕ} {c : List (Fin (2 * n))}
    {rest : List (List (Fin (2 * n)))}
    (hc : c ≠ []) (htail : ∀ x ∈ c.tail, ∀ h : c ≠ [], c.head h < x)
    (hrest : IsPartialClow n rest)
    (hpw : ∀ d ∈ rest, ∀ (h1 : c ≠ []) (h2 : d ≠ []), c.head h1 < d.head h2) :
    IsPartialClow n (c :: rest) :=
  ⟨fun d hd ↦ (by
     rcases List.mem_cons.mp hd with rfl | h'
     exacts [hc, hrest.cycles_nonempty d h']),
   fun d hd x hx hne ↦ (by
     rcases List.mem_cons.mp hd with rfl | h'
     exacts [htail x hx hne, hrest.head_lt_tail d h' x hx hne]),
   List.pairwise_cons.mpr ⟨hpw, hrest.heads_sorted⟩⟩

private lemma isPartialClow_of_clowSeq {n : ℕ} (W : ClowSeq n) : IsPartialClow n W.cycles :=
  ⟨W.cycles_nonempty, W.head_lt_tail,
   List.pairwise_iff_getElem.mpr fun i j hi hj hij _ _ ↦ W.heads_sorted i j hi hj hij⟩

private def transformHead {n : ℕ} (c : List (Fin (2 * n))) (post : List (List (Fin (2 * n)))) :
    List (List (Fin (2 * n))) :=
  match findFirstBadAux post [] c with
  | none => c :: post
  | some (Sum.inl (aPre, v, mid, b)) =>
    let m := listMin (v :: mid) (List.cons_ne_nil v mid); let sp := splitByHead m post
    (aPre ++ [v] ++ b) :: (sp.1 ++ [rotateTo m (v :: mid)] ++ sp.2)
  | some (Sum.inr (a, v, b, p1, q, p2)) => (a ++ rotateTo v q ++ [v] ++ b) :: (p1 ++ p2)

private lemma transformHead_inl_spec {n : ℕ} {c : List (Fin (2 * n))}
    {post : List (List (Fin (2 * n)))} (hcp : IsPartialClow n (c :: post))
    (hnd : post.flatten.Nodup) {aPre mid b : List (Fin (2 * n))} {v : Fin (2 * n)}
    (hbad : findFirstBadAux post [] c = some (Sum.inl (aPre, v, mid, b))) :
    IsPartialClow n (transformHead c post) ∧
      (transformHead c post).flatten.Perm (c :: post).flatten ∧
      (transformHead c post).length = (c :: post).length + 1 ∧ ¬ (c :: post).flatten.Nodup ∧
      ∃ c' post', transformHead c post = c' :: post' ∧ post'.flatten.Nodup ∧
        transformHead c' post' = c :: post := by
  obtain ⟨hc_eq, hamid_nd, hamid_disj⟩ :=
    findFirstBadAux_inl post List.nodup_nil (fun _ h ↦ nomatch h) hbad
  rw [List.nil_append] at hc_eq
  have hc_ne : c ≠ [] := hcp.cycles_nonempty c List.mem_cons_self
  have ha_ne : aPre ≠ [] := fun ha0 ↦ by
    subst ha0; simp only [List.nil_append, List.singleton_append] at hc_eq
    exact absurd (hcp.head_lt_tail c List.mem_cons_self v (by rw [hc_eq]; simp) hc_ne)
      (by simp [hc_eq])
  obtain ⟨h, a', rfl⟩ := List.exists_cons_of_ne_nil ha_ne
  have hc_head : c.head hc_ne = h := by simp [hc_eq]
  set m := listMin (v :: mid) (List.cons_ne_nil v mid); set cNew := rotateTo m (v :: mid)
  set sp := splitByHead m post; set c' := (h :: a') ++ [v] ++ b; set post' := sp.1 ++ [cNew] ++ sp.2
  rw [show transformHead c post = c' :: post' by dsimp [transformHead]; rw [hbad]]
  have hm_mem : m ∈ v :: mid := listMin_mem _ _
  have hcNew_perm : cNew.Perm (v :: mid) := rotateTo_perm m (v :: mid) hm_mem
  have hvmid_nd : (v :: mid).Nodup :=
    (List.nodup_append.mp (List.append_assoc (h :: a') [v] mid ▸ hamid_nd)).2.1
  have hcNew_nd : cNew.Nodup := hcNew_perm.nodup_iff.mpr hvmid_nd
  have hcNew_eq : cNew = m :: ((splitAtElem m (v :: mid)).2 ++
      (splitAtElem m (v :: mid)).1) := rfl
  have hh_lt_m : h < m := hc_head ▸ hcp.head_lt_tail c List.mem_cons_self m (by
    rw [hc_eq]; rcases List.mem_cons.mp hm_mem with hmv | hmm
    exacts [by simp [hmv], by simp [hmm]]) hc_ne
  have hsp := splitByHead_spec m post
    (fun d hd ↦ hcp.cycles_nonempty d (List.mem_cons_of_mem _ hd))
  have hsp_pw := hsp.1 ▸ (List.pairwise_cons.mp hcp.heads_sorted).2
  rw [List.pairwise_append] at hsp_pw
  have hsp2_gt : ∀ d ∈ sp.2, ∀ hd_ne : d ≠ [], m < d.head hd_ne := fun d hd hd_ne ↦ by
    refine lt_of_le_of_ne ?_ (fun heq ↦ hamid_disj m (by simp [hm_mem]) (hsp.1 ▸
      List.mem_flatten.mpr ⟨d, List.mem_append_right sp.1 hd, heq ▸ List.head_mem hd_ne⟩))
    rcases hsp2_eq : sp.2 with _ | ⟨q, qs⟩
    · cases hsp2_eq ▸ hd
    · have hq_ge := hsp.2.2 q qs hsp2_eq (hcp.cycles_nonempty q
        (List.mem_cons_of_mem _ (by rw [hsp.1, hsp2_eq]; simp)))
      rcases List.mem_cons.mp (hsp2_eq ▸ hd) with rfl | hd'
      · exact hq_ge
      · have hp := hsp_pw.2.1; rw [hsp2_eq, List.pairwise_cons] at hp
        exact le_trans hq_ge (le_of_lt (hp.1 d hd' _ _))
  have hpost'_pw : post'.Pairwise
      (fun c₁ c₂ ↦ ∀ (h1 : c₁ ≠ []) (h2 : c₂ ≠ []), c₁.head h1 < c₂.head h2) := by
    rw [show post' = sp.1 ++ ([cNew] ++ sp.2) by simp [post'], List.pairwise_append]
    refine ⟨hsp_pw.1, List.pairwise_cons.mpr ⟨(fun d hd _ _ ↦ by
      simp only [hcNew_eq, List.head_cons]; exact hsp2_gt d hd _), hsp_pw.2.1⟩,
      fun d1 hd1 d2 hd2 ↦ (by
        rcases List.mem_cons.mp hd2 with rfl | hd2'
        · exact fun h1 _ ↦ by simp only [hcNew_eq, List.head_cons]; exact hsp.2.1 d1 hd1 h1
        · exact hsp_pw.2.2 d1 hd1 d2 hd2')⟩
  have hpost'_mem : ∀ {d}, d ∈ post' → d = cNew ∨ d ∈ post := fun hd ↦ by
    simp only [post', List.mem_append, List.mem_singleton] at hd; rcases hd with (h1 | rfl) | h2
    exacts [Or.inr (hsp.1 ▸ List.mem_append_left _ h1), Or.inl rfl,
      Or.inr (hsp.1 ▸ List.mem_append_right _ h2)]
  have hpost'_clow : IsPartialClow n post' :=
    ⟨fun d hd ↦ by rcases hpost'_mem hd with rfl | hdp; exacts
        [hcNew_eq ▸ List.cons_ne_nil _ _, hcp.cycles_nonempty d (List.mem_cons_of_mem _ hdp)],
     fun d hd x hx hd_ne ↦ by
       rcases hpost'_mem hd with rfl | hdp
       · have h1 := hcNew_nd; rw [hcNew_eq, List.nodup_cons] at h1
         have hle := listMin_le (v :: mid) (List.cons_ne_nil v mid) x
           (hcNew_perm.subset (by rw [hcNew_eq] at hx ⊢; exact List.mem_cons_of_mem _ hx))
         simpa [hcNew_eq] using lt_of_le_of_ne hle (fun heq : m = x ↦ by
           rw [hcNew_eq, List.tail_cons] at hx
           exact h1.1 (heq ▸ hx))
       · exact hcp.head_lt_tail d (List.mem_cons_of_mem _ hdp) x hx hd_ne,
     hpost'_pw⟩
  have hclow' : IsPartialClow n (c' :: post') :=
    isPartialClow_cons (List.cons_ne_nil _ _) (fun x hx _ ↦ by
      change h < x; refine hc_head ▸ hcp.head_lt_tail c List.mem_cons_self x ?_ hc_ne
      rw [hc_eq]; simp only [c', List.cons_append, List.tail_cons, List.mem_append,
        List.mem_singleton] at hx ⊢; tauto)
      hpost'_clow (fun d hd _ hd_ne ↦ by
        change h < d.head hd_ne; rcases hpost'_mem hd with rfl | hdp
        exacts [hh_lt_m,
          hc_head ▸ (List.pairwise_cons.mp hcp.heads_sorted).1 d hdp hc_ne hd_ne])
  have hperm_p : post'.flatten.Perm (cNew ++ post.flatten) := by
    have hsp_flat : post.flatten = sp.1.flatten ++ sp.2.flatten := by
      (conv_lhs => rw [hsp.1]); simp [sp]
    simp only [post', List.flatten_append, List.flatten_singleton, hsp_flat]
    exact (List.Perm.append_right _ List.perm_append_comm).trans (by simp [List.append_assoc])
  have hperm_flat : (c' :: post').flatten.Perm (c :: post).flatten := by
    have hp2 : (c' ++ cNew).Perm c := by
      rw [hc_eq]; refine (List.Perm.append_left c' hcNew_perm).trans ?_
      simp only [c', List.cons_append, List.append_assoc]
      exact List.Perm.cons h (List.Perm.append_left a' (List.Perm.cons v ((List.perm_append_comm
        (l₁ := b) (l₂ := v :: mid)).trans (by simpa using (List.perm_middle (a := v)).symm))))
    simpa [List.flatten_cons, List.append_assoc] using ((List.Perm.append_left c' hperm_p).trans
      (by simpa [List.append_assoc] using List.Perm.append_right post.flatten hp2))
  have hlen : (c' :: post').length = (c :: post).length + 1 := by
    have hplen := congrArg List.length hsp.1.symm; rw [List.length_append] at hplen
    change sp.1.length + sp.2.length = post.length at hplen; simp [post']; omega
  have hnot_nd : ¬ (c :: post).flatten.Nodup := fun hflat ↦ by
    have hc_nd := (List.nodup_append.mp (List.flatten_cons ▸ hflat)).1; rw [hc_eq] at hc_nd
    simp only [List.cons_append, List.append_assoc, List.nodup_cons] at hc_nd
    exact (List.nodup_cons.mp (List.nodup_append.mp hc_nd.2).2.1).1 (by simp)
  have hpost'_nd : post'.flatten.Nodup := hperm_p.nodup_iff.mpr (List.nodup_append.mpr
    ⟨hcNew_nd, hnd, fun a ha b hb heq ↦ hamid_disj a (by simp [hcNew_perm.subset ha]) (heq ▸ hb)⟩)
  have hback : findFirstBadAux post' [] c' =
      some (Sum.inr (h :: a', v, b, sp.1, cNew, sp.2)) := by
    have hamid_sp := List.nodup_append.mp (List.append_assoc (h :: a') [v] mid ▸ hamid_nd)
    rw [show post' = sp.1 ++ cNew :: sp.2 by simp [post']]
    exact findFirstBadAux_unique_inr (h :: a') v b sp.1 cNew sp.2 hamid_sp.1 (fun z hz ↦ by
      simp only [List.flatten_append, List.flatten_cons, List.mem_append, not_or]
      have hz_post := hamid_disj z (by rcases List.mem_cons.mp hz with rfl | hza <;> simp [*])
      rw [hsp.1, List.flatten_append, List.mem_append, not_or] at hz_post
      exact ⟨hz_post.1, fun hzc ↦ hamid_sp.2.2 z hz z (hcNew_perm.subset hzc) rfl, hz_post.2⟩)
      (fun hm ↦ hamid_sp.2.2 v hm v List.mem_cons_self rfl)
      (hcNew_perm.symm.subset List.mem_cons_self) (fun d hd hvd ↦ hamid_disj v (by simp)
        (hsp.1 ▸ List.mem_flatten.mpr ⟨d, List.mem_append_left _ hd, hvd⟩))
  have hinv : transformHead c' post' = c :: post := by
    dsimp [transformHead]; rw [hback]; dsimp only; rw [show cNew = rotateTo m (v :: mid) from rfl,
      rotateTo_rotateTo hvmid_nd hm_mem, ← hsp.1, hc_eq]; simp
  exact ⟨hclow', hperm_flat, hlen, hnot_nd, c', post', rfl, hpost'_nd, hinv⟩

private lemma transformHead_inr_spec {n : ℕ} {c : List (Fin (2 * n))}
    {post : List (List (Fin (2 * n)))} (hcp : IsPartialClow n (c :: post))
    (hnd : post.flatten.Nodup) {a b : List (Fin (2 * n))} {v : Fin (2 * n)}
    {p1 : List (List (Fin (2 * n)))} {q : List (Fin (2 * n))} {p2 : List (List (Fin (2 * n)))}
    (hbad : findFirstBadAux post [] c = some (Sum.inr (a, v, b, p1, q, p2))) :
    IsPartialClow n (transformHead c post) ∧
      (transformHead c post).flatten.Perm (c :: post).flatten ∧
      (transformHead c post).length + 1 = (c :: post).length ∧ ¬ (c :: post).flatten.Nodup ∧
      ∃ c' post', transformHead c post = c' :: post' ∧ post'.flatten.Nodup ∧
        transformHead c' post' = c :: post := by
  obtain ⟨hc_eq, ha_nd, ha_disj, hpost_eq, hvq, hp1⟩ :=
    findFirstBadAux_inr post List.nodup_nil (fun _ h ↦ nomatch h) hbad
  rw [List.nil_append] at hc_eq
  have hc_ne : c ≠ [] := hcp.cycles_nonempty c List.mem_cons_self
  have hq_mem : q ∈ post := by rw [hpost_eq]; simp
  have hq_ne : q ≠ [] := hcp.cycles_nonempty q (List.mem_cons_of_mem _ hq_mem)
  have hc_lt_q := (List.pairwise_cons.mp hcp.heads_sorted).1 q hq_mem hc_ne hq_ne
  have hc_lt_v := lt_of_lt_of_le hc_lt_q (isPartialClow_head_le hcp
    (List.mem_cons_of_mem _ hq_mem) hq_ne hvq)
  have ha_ne : a ≠ [] := fun ha0 ↦ by
    subst ha0; simp only [List.nil_append, List.singleton_append] at hc_eq
    exact ne_of_lt hc_lt_v (by simp [hc_eq])
  obtain ⟨h, a', rfl⟩ := List.exists_cons_of_ne_nil ha_ne
  have hc_head : c.head hc_ne = h := by simp [hc_eq]
  set mid := (splitAtElem v q).2 ++ (splitAtElem v q).1
  have hrot_eq : rotateTo v q = v :: mid := rfl
  set c' := (h :: a') ++ rotateTo v q ++ [v] ++ b; set post' := p1 ++ p2
  rw [show transformHead c post = c' :: post' by dsimp [transformHead]; rw [hbad]]
  have hvmid_perm : (v :: mid).Perm q := hrot_eq ▸ rotateTo_perm v q hvq
  have hq_nd : q.Nodup := (List.nodup_flatten.mp hnd).1 q hq_mem
  have hvmid_nd : (v :: mid).Nodup := hvmid_perm.nodup_iff.mpr hq_nd
  have hpost_pw := (List.pairwise_cons.mp hcp.heads_sorted).2
  have hsub_post : post'.Sublist post :=
    hpost_eq ▸ List.Sublist.append (List.Sublist.refl p1) (List.sublist_cons_self q p2)
  have hpost'_clow : IsPartialClow n post' :=
    ⟨fun d hd ↦ hcp.cycles_nonempty d (List.mem_cons_of_mem _ (hsub_post.subset hd)),
     fun d hd x hx ↦ hcp.head_lt_tail d (List.mem_cons_of_mem _ (hsub_post.subset hd)) x hx,
     hpost_pw.sublist hsub_post⟩
  have hclow' : IsPartialClow n (c' :: post') := by
    refine isPartialClow_cons (List.cons_ne_nil _ _) (fun x hx _ ↦ ?_) hpost'_clow
      (fun d hd _ hd_ne ↦ by change h < d.head hd_ne; exact hc_head ▸
        (List.pairwise_cons.mp hcp.heads_sorted).1 d (hsub_post.subset hd) hc_ne hd_ne)
    change h < x; simp only [c', hrot_eq, List.cons_append, List.tail_cons, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with ((hxa | hxrot) | rfl) | hxb
    exacts [hc_head ▸ hcp.head_lt_tail c List.mem_cons_self x (by rw [hc_eq]; simp [hxa]) hc_ne,
      lt_of_lt_of_le (hc_head ▸ hc_lt_q) (isPartialClow_head_le hcp
        (List.mem_cons_of_mem _ hq_mem) hq_ne (hvmid_perm.subset hxrot)),
      hc_head ▸ hc_lt_v,
      hc_head ▸ hcp.head_lt_tail c List.mem_cons_self x (by rw [hc_eq]; simp [hxb]) hc_ne]
  have hperm_flat : (c' :: post').flatten.Perm (c :: post).flatten := by
    rw [List.flatten_cons, List.flatten_cons, hc_eq, hpost_eq]
    simp only [c', hrot_eq, post', List.flatten_append, List.flatten_cons, List.append_assoc]
    refine List.Perm.cons h (List.Perm.append_left a' (List.Perm.trans
      (List.perm_middle.trans (List.Perm.cons v (List.perm_append_comm.trans (by
        simpa [List.append_assoc] using List.Perm.append_left b (List.Perm.append_left p1.flatten
          (List.perm_append_comm (l₁ := p2.flatten) (l₂ := v :: mid)))))))
      (List.Perm.cons v (List.Perm.append_left b (List.Perm.append_left p1.flatten
        (List.Perm.append_right p2.flatten hvmid_perm))))))
  have hlen : (c' :: post').length + 1 = (c :: post).length := by simp [post', hpost_eq]; omega
  have hnot_nd : ¬ (c :: post).flatten.Nodup := fun hflat ↦ (List.nodup_append.mp
    (List.flatten_cons ▸ hflat)).2.2 v (by rw [hc_eq]; simp) v (by rw [hpost_eq]; simp [hvq]) rfl
  have hpost'_nd : post'.flatten.Nodup := hnd.sublist (by
    rw [hpost_eq, List.flatten_append, List.flatten_append, List.flatten_cons]
    exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _))
  have hback : findFirstBadAux post' [] c' = some (Sum.inl (h :: a', v, mid, b)) := by
    rw [show c' = (h :: a') ++ [v] ++ mid ++ [v] ++ b by simp [c', hrot_eq]]
    refine findFirstBadAux_unique_inl post' (h :: a') v mid b ?_ (fun z hz hmem ↦ ?_)
    · rw [List.append_assoc, List.nodup_append]; exact ⟨ha_nd, hvmid_nd, fun z hz1 z2 hz2 heq ↦
        ha_disj z hz1 (by rw [hpost_eq]; simp [heq ▸ hvmid_perm.subset hz2])⟩
    · simp only [List.mem_append, List.mem_singleton] at hz
      have hzq : z ∈ h :: a' ∨ z ∈ q := by
        rcases hz with (hza | rfl) | hzm
        exacts [Or.inl hza, Or.inr hvq, Or.inr (hvmid_perm.subset (List.mem_cons_of_mem _ hzm))]
      rcases hzq with hza | hzq
      · obtain ⟨d, hd, hzd⟩ := List.mem_flatten.mp hmem
        exact ha_disj z hza (List.mem_flatten.mpr ⟨d, hsub_post.subset hd, hzd⟩)
      · have hnd' := hnd
        rw [hpost_eq, List.flatten_append, List.flatten_cons, List.nodup_append] at hnd'
        simp only [post', List.flatten_append, List.mem_append] at hmem
        rcases hmem with hp1m | hp2m
        exacts [hnd'.2.2 z hp1m z (List.mem_append_left _ hzq) rfl,
          (List.nodup_append.mp hnd'.2.1).2.2 z hzq z hp2m rfl]
  have hinv : transformHead c' post' = c :: post := by
    dsimp [transformHead]; rw [hback]; dsimp only
    have hm_eq : listMin (v :: mid) (List.cons_ne_nil v mid) = q.head hq_ne :=
      listMin_eq_head_of_le (List.cons_ne_nil v mid) hq_ne hvmid_perm
        (fun x hx ↦ isPartialClow_head_le hcp (List.mem_cons_of_mem _ hq_mem) hq_ne hx)
    have hpw_eq := hpost_eq ▸ hpost_pw; rw [List.pairwise_append] at hpw_eq
    have hrot_back : rotateTo (q.head hq_ne) (v :: mid) = q := by
      rw [← hrot_eq]
      rcases q with _ | ⟨_, _⟩
      · exact absurd rfl hq_ne
      · exact rotateTo_rotateTo hq_nd hvq
    rw [hm_eq, hrot_back,
      splitByHead_append (q.head hq_ne) p1 p2
        (fun d hd ↦ hcp.cycles_nonempty d (List.mem_cons_of_mem _ (hpost_eq ▸ by simp [hd])))
        (fun d hd ↦ hcp.cycles_nonempty d (List.mem_cons_of_mem _ (hpost_eq ▸ by simp [hd])))
        (fun d hd hd_ne ↦ hpw_eq.2.2 d hd q List.mem_cons_self hd_ne hq_ne)
        (fun r rs hr_eq hr_ne ↦ le_of_lt ((List.pairwise_cons.mp hpw_eq.2.1).1 r
          (hr_eq ▸ List.mem_cons_self) hq_ne hr_ne)), hc_eq, hpost_eq]; simp
  exact ⟨hclow', hperm_flat, hlen, hnot_nd, c', post', rfl, hpost'_nd, hinv⟩

private lemma transformHead_weight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    {c : List (Fin (2 * n))} {post : List (List (Fin (2 * n)))}
    (hcp : IsPartialClow n (c :: post)) :
    ((transformHead c post).map (loopWeight g)).prod = ((c :: post).map (loopWeight g)).prod := by
  dsimp [transformHead]; cases hbad : findFirstBadAux post [] c with
  | none => rfl
  | some w =>
    rcases w with ⟨aPre, v, mid, b⟩ | ⟨a, v, b, p1, q, p2⟩
    · obtain ⟨hc_eq, _, _⟩ := findFirstBadAux_inl post List.nodup_nil (fun _ h ↦ nomatch h) hbad
      rw [List.nil_append] at hc_eq
      set m := listMin (v :: mid) (List.cons_ne_nil v mid); set sp := splitByHead m post
      have hsp := splitByHead_spec m post
        (fun d hd ↦ hcp.cycles_nonempty d (List.mem_cons_of_mem _ hd))
      have hcNew_w : loopWeight g (rotateTo m (v :: mid)) = loopWeight g (v :: mid) := by
        rw [rotateTo_eq_rotate m (v :: mid) (listMin_mem _ _), loopWeight_rotate]
      have hsp_w : ((sp.1 ++ [rotateTo m (v :: mid)] ++ sp.2).map (loopWeight g)).prod =
          loopWeight g (v :: mid) * (post.map (loopWeight g)).prod := by
        have hpost_w : (post.map (loopWeight g)).prod =
            (sp.1.map (loopWeight g)).prod * (sp.2.map (loopWeight g)).prod := by
          (conv_lhs => rw [hsp.1]); dsimp [sp]; simp
        simp [hcNew_w, hpost_w]; ring
      change loopWeight g (aPre ++ [v] ++ b) *
          ((sp.1 ++ [rotateTo m (v :: mid)] ++ sp.2).map (loopWeight g)).prod =
        loopWeight g c * (post.map (loopWeight g)).prod
      rw [hsp_w, ← mul_assoc, ← loopWeight_splice g aPre v mid b, ← hc_eq]
    · obtain ⟨hc_eq, _, _, hpost_eq, hvq, _⟩ :=
        findFirstBadAux_inr post List.nodup_nil (fun _ h ↦ nomatch h) hbad
      rw [List.nil_append] at hc_eq; set mid := (splitAtElem v q).2 ++ (splitAtElem v q).1
      have hq_w : loopWeight g (v :: mid) = loopWeight g q := by
        rw [show v :: mid = rotateTo v q from rfl, rotateTo_eq_rotate v q hvq, loopWeight_rotate]
      have hc'_w : loopWeight g (a ++ rotateTo v q ++ [v] ++ b) =
          loopWeight g c * loopWeight g q := by
        rw [show rotateTo v q = v :: mid from rfl, hc_eq]
        simpa [List.append_assoc, hq_w] using loopWeight_splice g a v mid b
      have hpost_w : (post.map (loopWeight g)).prod =
          loopWeight g q * ((p1 ++ p2).map (loopWeight g)).prod := by
        (conv_lhs => rw [hpost_eq]); simp; ring
      simp only [List.map_cons, List.prod_cons, hc'_w, hpost_w]; ring

private def stepFromRight {n : ℕ} : List (List (Fin (2 * n))) → List (List (Fin (2 * n)))
  | [] => []
  | c :: rest => if rest.flatten.Nodup then transformHead c rest else c :: stepFromRight rest

private lemma stepFromRight_spec {n : ℕ} :
    ∀ (cs : List (List (Fin (2 * n)))), IsPartialClow n cs →
      IsPartialClow n (stepFromRight cs) ∧ (stepFromRight cs).flatten.Perm cs.flatten ∧
      (stepFromRight cs = cs ↔ cs.flatten.Nodup) ∧
      (¬ cs.flatten.Nodup → (stepFromRight cs).length = cs.length + 1 ∨
        (stepFromRight cs).length + 1 = cs.length) ∧
      stepFromRight (stepFromRight cs) = cs
  | [], _ => ⟨⟨by simp [stepFromRight], by simp [stepFromRight], by simp [stepFromRight]⟩,
      by simp [stepFromRight], by simp [stepFromRight], fun h ↦ absurd List.nodup_nil h, rfl⟩
  | c :: rest, hcp => by
    dsimp [stepFromRight]; split_ifs with hnd_rest
    · cases hbad : findFirstBadAux rest [] c with
      | none =>
        have hc_nd := findFirstBadAux_none rest c [] List.nodup_nil (fun _ h ↦ nomatch h) hbad
        have hnd : (c :: rest).flatten.Nodup := List.flatten_cons ▸ List.nodup_append.mpr
          ⟨by simpa using hc_nd.1, hnd_rest, fun x hx y hy heq ↦ hc_nd.2 x hx (heq ▸ hy)⟩
        have htr : transformHead c rest = c :: rest := by simp [transformHead, hbad]
        refine ⟨htr ▸ hcp, by rw [htr, List.flatten_cons], htr ▸ ⟨fun _ ↦ hnd, fun _ ↦ rfl⟩,
          fun h ↦ absurd hnd h, by rw [htr, stepFromRight, ite_eq_left_iff.mpr
            (fun h1 ↦ absurd hnd_rest h1)]; exact htr⟩
      | some w =>
        rcases w with ⟨aPre, v, mid, b⟩ | ⟨a, v, b, p1, q, p2⟩
        · obtain ⟨hclow', hperm', hlen', hnot_nd, c', post', htr, hpost'_nd, hinv⟩ :=
            transformHead_inl_spec hcp hnd_rest hbad
          exact ⟨hclow', hperm', ⟨fun heq ↦ by have := congrArg List.length heq; omega,
            fun hnd ↦ absurd hnd hnot_nd⟩, fun _ ↦ Or.inl hlen', by
            rw [htr, stepFromRight, ite_eq_left_iff.mpr (fun h1 ↦ absurd hpost'_nd h1)]; exact hinv⟩
        · obtain ⟨hclow', hperm', hlen', hnot_nd, c', post', htr, hpost'_nd, hinv⟩ :=
            transformHead_inr_spec hcp hnd_rest hbad
          exact ⟨hclow', hperm', ⟨fun heq ↦ by have := congrArg List.length heq; omega,
            fun hnd ↦ absurd hnd hnot_nd⟩, fun _ ↦ Or.inr hlen', by
            rw [htr, stepFromRight, ite_eq_left_iff.mpr (fun h1 ↦ absurd hpost'_nd h1)]; exact hinv⟩
    · obtain ⟨ih_clow, ih_perm, ih_fix, ih_len, ih_inv⟩ :=
        stepFromRight_spec rest (isPartialClow_tail hcp)
      have hclow' := isPartialClow_cons (hcp.cycles_nonempty c List.mem_cons_self)
        (fun x hx hne ↦ hcp.head_lt_tail c List.mem_cons_self x hx hne) ih_clow
        (fun d hd h1 h2 ↦ by
          obtain ⟨r, hr_mem, hr_el⟩ := List.mem_flatten.mp
            (ih_perm.subset (List.mem_flatten.mpr ⟨d, hd, List.head_mem h2⟩))
          have hr_ne := hcp.cycles_nonempty r (List.mem_cons_of_mem _ hr_mem)
          exact lt_of_lt_of_le ((List.pairwise_cons.mp hcp.heads_sorted).1 r hr_mem h1 hr_ne)
            (isPartialClow_head_le hcp (List.mem_cons_of_mem _ hr_mem) hr_ne hr_el))
      refine ⟨hclow', by simpa [List.flatten_cons] using List.Perm.append_left c ih_perm,
        ⟨fun heq ↦ absurd (ih_fix.mp (List.cons.inj heq).2) hnd_rest, fun hnd ↦
          absurd (List.nodup_append.mp (List.flatten_cons ▸ hnd)).2.1 hnd_rest⟩,
        fun _ ↦ by rcases ih_len hnd_rest with h | h <;> simp [h],
        by rw [stepFromRight, ite_eq_right_iff.mpr (fun h1 ↦
          absurd (ih_perm.nodup_iff.mp h1) hnd_rest), ih_inv]⟩

private lemma stepFromRight_weight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    ∀ (cs : List (List (Fin (2 * n)))), IsPartialClow n cs →
      ((stepFromRight cs).map (loopWeight g)).prod = (cs.map (loopWeight g)).prod
  | [], _ => rfl
  | c :: rest, hcp => by
    dsimp [stepFromRight]; split_ifs with hnd
    · exact transformHead_weight g hcp
    · simp [stepFromRight_weight g rest (isPartialClow_tail hcp)]

/-! ### Mahajan-Vinay sign-reversing involution and determinant identity -/

/-- Sign-reversing involution on `ClowSeq n` via the rightmost bad clow: fixes duplicate-free
cycle covers and pairs every repeated-vertex clow sequence with one of equal propagator weight and
opposite sign. -/
def mvInvolution {n : ℕ} (W : ClowSeq n) : ClowSeq n :=
  let hspec := stepFromRight_spec W.cycles (isPartialClow_of_clowSeq W)
  { cycles := stepFromRight W.cycles
    cycles_nonempty := hspec.1.cycles_nonempty
    head_lt_tail := hspec.1.head_lt_tail
    heads_sorted := fun i j hi hj hij ↦
      (List.pairwise_iff_getElem.mp hspec.1.heads_sorted) i j hi hj hij _ _
    first_head_zero hpos := by
      have hposW : 0 < W.cycles.length := List.length_pos_of_ne_nil
        fun hnil ↦ by rw [hnil, stepFromRight] at hpos; simp at hpos
      obtain ⟨c, hc_mem, hc_0⟩ := List.mem_flatten.mp (hspec.2.1.symm.subset (List.mem_flatten.mpr
        ⟨W.cycles[0], List.getElem_mem hposW, List.head_mem
          (W.cycles_nonempty _ (List.getElem_mem hposW))⟩))
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc_mem
      have hle0 := isPartialClow_head_le hspec.1 hc_mem (hspec.1.cycles_nonempty _ hc_mem) hc_0
      have h0_le_j : (stepFromRight W.cycles)[0].head
          (hspec.1.cycles_nonempty _ (List.getElem_mem hpos)) ≤
          (stepFromRight W.cycles)[j].head (hspec.1.cycles_nonempty _ hc_mem) := by
        rcases j with _ | j'; exacts [le_rfl, le_of_lt
          ((List.pairwise_iff_getElem.mp hspec.1.heads_sorted) 0 (j' + 1) hpos hj
            (Nat.zero_lt_succ _) _ _)]
      have := W.first_head_zero hposW; have := Fin.val_le_of_le (le_trans h0_le_j hle0); omega
    length_flatten := (hspec.2.1.length_eq).trans W.length_flatten }

/-- `mvInvolution` is an involution on `ClowSeq n`. -/
theorem mvInvolution_involutive {n : ℕ} (W : ClowSeq n) : mvInvolution (mvInvolution W) = W := by
  ext : 1; exact (stepFromRight_spec W.cycles (isPartialClow_of_clowSeq W)).2.2.2.2

/-- A clow sequence is fixed by `mvInvolution` if and only if its flattened vertex list has no
duplicates. -/
theorem mvInvolution_fixed_iff {n : ℕ} (W : ClowSeq n) :
    mvInvolution W = W ↔ W.cycles.flatten.Nodup := by
  have h := (stepFromRight_spec W.cycles (isPartialClow_of_clowSeq W)).2.2.1
  exact ⟨fun heq ↦ h.mp (congrArg ClowSeq.cycles heq), fun hnd ↦ by ext : 1; exact h.mpr hnd⟩

/-- `mvInvolution` preserves the propagator product `W.weight g`. -/
theorem mvInvolution_weight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (W : ClowSeq n) :
    (mvInvolution W).weight g = W.weight g := by
  rw [ClowSeq.weight_def, ClowSeq.weight_def]; exact stepFromRight_weight g W.cycles
    (isPartialClow_of_clowSeq W)

/-- `mvInvolution` reverses the sign `W.sign` whenever `W` contains a repeated vertex. -/
theorem mvInvolution_sign {n : ℕ} (W : ClowSeq n) (hdup : ¬ W.cycles.flatten.Nodup) :
    (mvInvolution W).sign = -W.sign := by
  have hlen := (stepFromRight_spec W.cycles (isPartialClow_of_clowSeq W)).2.2.2.1 hdup
  rw [ClowSeq.sign_def, ClowSeq.sign_def]; change (-1 : ℤ) ^ (2 * n +
    (stepFromRight W.cycles).length) = -((-1 : ℤ) ^ (2 * n + W.cycles.length))
  rcases hlen with h | h <;> [rw [h, show 2 * n + (W.cycles.length + 1) =
    2 * n + W.cycles.length + 1 by omega]; rw [show 2 * n + W.cycles.length =
    2 * n + (stepFromRight W.cycles).length + 1 by omega]] <;> { rw [pow_succ]; ring }

private def clowSeqToCycleCover {n : ℕ} (W : ClowSeq n) (hnd : W.cycles.flatten.Nodup) :
    CycleCover n where
  cycles := W.cycles; cycles_nonempty := W.cycles_nonempty; heads_sorted := W.heads_sorted
  nodup_flatten := hnd; length_flatten := W.length_flatten
  head_min c hc x hx hne := by
    rcases c with _ | ⟨h, xs⟩
    · exact absurd rfl hne
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact le_of_lt (W.head_lt_tail (h :: xs) hc x hx' (List.cons_ne_nil h xs))

private def cycleCoverToClowSeq {n : ℕ} (C : CycleCover n) : ClowSeq n where
  cycles := C.cycles; cycles_nonempty := C.cycles_nonempty
  heads_sorted := C.heads_sorted; length_flatten := C.length_flatten
  head_lt_tail c hc x hx hne := by
    have hle := C.head_min c hc x (List.mem_of_mem_tail hx) hne
    have hc_nd : c.Nodup := (List.nodup_flatten.mp C.nodup_flatten).1 c hc
    rcases c with _ | ⟨h, xs⟩; · exact absurd rfl hne
    simp only [List.head_cons, List.tail_cons, List.nodup_cons] at hle hc_nd hx ⊢
    exact lt_of_le_of_ne hle (fun heq ↦ hc_nd.1 (heq ▸ hx))
  first_head_zero hpos := by
    obtain ⟨c, hc_mem, h0_c⟩ := List.mem_flatten.mp (C.mem_flatten ⟨0, by
      rcases hcs : C.cycles with _ | ⟨c, cs⟩
      · cases hcs ▸ hpos
      · have := List.length_pos_of_ne_nil (C.cycles_nonempty c (hcs ▸ List.mem_cons_self))
        have hlen := C.length_flatten; rw [hcs, List.flatten_cons, List.length_append] at hlen
        omega⟩)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc_mem
    have hle0 := C.head_min C.cycles[j] hc_mem _ h0_c (C.cycles_nonempty _ hc_mem)
    have h0_le_j : (C.cycles[0].head (C.cycles_nonempty _ (List.getElem_mem hpos))).val ≤ 0 := by
      rcases j with _ | j'; exacts [hle0, le_trans
        (le_of_lt (C.heads_sorted 0 (j' + 1) hpos hj (Nat.zero_lt_succ _))) hle0]
    omega

/-- Mahajan-Vinay (1997) determinant theorem: dynamic-programming evaluation of the
polynomial-size layered DAG `mvGraph n g` equals `g.det`. -/
theorem mvGraph_eval_eq_det (n : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : (mvGraph n g).totalVal = g.det := by
  classical
  rw [mvGraph_eval_eq_sum_clowSeq, det_eq_sum_cycleCover]
  let P : ClowSeq n → Prop := fun W ↦ W.cycles.flatten.Nodup
  have hcancel :
      (∑ W ∈ Finset.univ.filter (fun W ↦ ¬ P W), (W.sign : R) * W.weight g) = 0 := by
    refine Finset.sum_involution (fun W _ ↦ mvInvolution W) ?_ ?_ ?_
      (fun W _ ↦ mvInvolution_involutive W)
    · intro W hW
      rw [mvInvolution_sign W (Finset.mem_filter.mp hW).2, mvInvolution_weight g W]
      push_cast; ring
    · intro W hW _ hfix
      exact (Finset.mem_filter.mp hW).2 ((mvInvolution_fixed_iff W).mp hfix)
    · intro W hW
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hnd ↦
        (Finset.mem_filter.mp hW).2 ?_⟩
      have h := (mvInvolution_fixed_iff (mvInvolution W)).mpr hnd
      rw [mvInvolution_involutive] at h
      exact (mvInvolution_fixed_iff W).mp h.symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P, hcancel, add_zero]
  refine Finset.sum_bij (fun W hW ↦ clowSeqToCycleCover W (Finset.mem_filter.mp hW).2)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by ext : 1; exact congrArg CycleCover.cycles h)
    (fun C _ ↦ ⟨cycleCoverToClowSeq C, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      C.nodup_flatten⟩, by ext : 1; rfl⟩) (fun W _ ↦ by simp [ClowSeq.sign_def,
      CycleCover.sign_def, ClowSeq.weight_def, CycleCover.coverWeight_def, clowSeqToCycleCover])

/-! ### Concrete order-2 block-diagonal example (`Fig_graphs.pdf` panel c) -/

/-- Highlighted disconnected path `[0,0] → [1,1] → [2,2] → [3,3] → result` in
`Fig_graphs.pdf` panel c. -/
def fig1cDisconnectedPath : Fin 5 → Option (MVNode 2) :=
  ![some ⟨0, 0⟩, some ⟨1, 1⟩, some ⟨2, 2⟩, some ⟨3, 3⟩, none]

/-- Path weight of `fig1cDisconnectedPath` in `mvGraph 2 g` equals
`g 0 0 * g 1 1 * g 2 2 * g 3 3` (`Fig_graphs.pdf` panel c). -/
theorem fig1cDisconnectedPath_weight {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) :
    (mvGraph 2 g).pathWeight fig1cDisconnectedPath = g 0 0 * g 1 1 * g 2 2 * g 3 3 := by
  rw [LayeredDAG.pathWeight_def, mvGraph_init_def, mvGraph_weight_def, Fin.prod_univ_four]
  simp [fig1cDisconnectedPath]

/-- Order-2 block-diagonal Mahajan-Vinay DAG evaluation (`Fig_graphs.pdf` panel c): for
`g = (Matrix.fromBlocks g₁ 0 0 g₂).reindex finSumFinEquiv finSumFinEquiv`, `(mvGraph 2 g).totalVal`
factors as `(g₁ 0 0 * g₁ 1 1 - g₁ 0 1 * g₁ 1 0) * (g₂ 0 0 * g₂ 1 1 - g₂ 0 1 * g₂ 1 0)`. -/
theorem mvGraph_n2_blockDiag_eval {R : Type*} [CommRing R]
    (g₁ g₂ : Matrix (Fin 2) (Fin 2) R) :
    (mvGraph 2 ((Matrix.fromBlocks g₁ 0 0 g₂).reindex finSumFinEquiv finSumFinEquiv)).totalVal =
      (g₁ 0 0 * g₁ 1 1 - g₁ 0 1 * g₁ 1 0) * (g₂ 0 0 * g₂ 1 1 - g₂ 0 1 * g₂ 1 0) := by
  rw [mvGraph_eval_eq_det 2, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fin_two, Matrix.det_fin_two]

end

end Papers.arxiv_2309_13774
