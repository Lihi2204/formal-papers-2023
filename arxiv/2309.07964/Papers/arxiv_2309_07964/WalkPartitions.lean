module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v2),
   https://arxiv.org/abs/2309.07964v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.Defs

/-!
# Walk Slices, Contiguous Walk Partitions, and Restorability (`arXiv:2309.07964v2`, Section 2)

Index-based walk slices, inductive contiguous walk partitions, chain-to-partition and
partition-to-chain conversions, `(q, r)`-restorability relative to `f` edge faults, and
monotonicity of restorability.

## Main declarations

- `Papers.arxiv_2309_07964.walkTakePrefix`, `Papers.arxiv_2309_07964.walkDropPrefix`, and
  `Papers.arxiv_2309_07964.walkSlice`: index-based subwalk extraction without `DecidableEq`.
- `Papers.arxiv_2309_07964.WalkPartition`: inductive partition of a walk into contiguous
  subwalks, with length, universal segment predicate, concatenation, padding, chain construction
  `WalkPartition.ofChain`, and segment extraction `WalkPartition.exists_segment_of_partition`.
- `Papers.arxiv_2309_07964.IsRestorable` and `Papers.arxiv_2309_07964.IsRestorableNat`:
  `(q, r)`-restorability relative to `f` edge faults and monotonicity lemmas.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.07964v2`, Section 2):
- Section 2 Definition (Restorable): `IsRestorable`, `IsRestorableNat`.
- Section 2 Remark (Monotonicity of Restorability): `isRestorable_add_one_left`,
  `isRestorable_add_one_right`, `not_isRestorable_of_not_add_one_left`,
  `not_isRestorable_of_not_add_one_right`, `isRestorableNat_add_one_left`,
  `isRestorableNat_add_one_right`.

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section WalkSlices

variable {V : Type*} {G : SimpleGraph V}

/-- Prefix of a walk `p : G.Walk s t` consisting of its first `min n p.length` edges. -/
def walkTakePrefix : ∀ {s t : V} (p : G.Walk s t) (n : ℕ), G.Walk s (p.getVert n)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons hadj p', n + 1 => .cons hadj (walkTakePrefix p' n)

/-- Suffix of a walk `p : G.Walk s t` obtained by dropping its first `min n p.length` edges. -/
def walkDropPrefix : ∀ {s t : V} (p : G.Walk s t) (n : ℕ), G.Walk (p.getVert n) t
  | _, _, .nil, _ => .nil
  | _, _, p@(.cons _ _), 0 => p
  | _, _, .cons _ p', n + 1 => walkDropPrefix p' n

@[simp]
lemma walkTakePrefix_append_walkDropPrefix :
    ∀ {s t : V} (p : G.Walk s t) (n : ℕ),
      (walkTakePrefix p n).append (walkDropPrefix p n) = p
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _, 0 => rfl
  | _, _, .cons hadj p', n + 1 =>
    congrArg (Walk.cons hadj) (walkTakePrefix_append_walkDropPrefix p' n)

@[simp]
lemma length_walkTakePrefix {s t : V} (p : G.Walk s t) (n : ℕ) :
    (walkTakePrefix p n).length = min n p.length := by
  induction p generalizing n with
  | nil => simp [walkTakePrefix]
  | cons hadj p' ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (Walk.cons hadj (walkTakePrefix p' n)).length = min (n + 1) (Walk.cons hadj p').length
      rw [Walk.length_cons, Walk.length_cons, ih n]
      omega

@[simp]
lemma length_walkDropPrefix {s t : V} (p : G.Walk s t) (n : ℕ) :
    (walkDropPrefix p n).length = p.length - n := by
  induction p generalizing n with
  | nil => simp [walkDropPrefix]
  | cons hadj p' ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (walkDropPrefix p' n).length = (Walk.cons hadj p').length - (n + 1)
      rw [ih n, Walk.length_cons]
      omega

lemma getVert_walkDropPrefix {s t : V} (p : G.Walk s t) (n k : ℕ) :
    (walkDropPrefix p n).getVert k = p.getVert (n + k) := by
  induction p generalizing n k with
  | nil => simp [walkDropPrefix]
  | cons hadj p' ih =>
    cases n with
    | zero => rw [Nat.zero_add]; rfl
    | succ n =>
      change (walkDropPrefix p' n).getVert k = (Walk.cons hadj p').getVert (n + 1 + k)
      rw [show n + 1 + k = (n + k) + 1 by omega, Walk.getVert_cons_succ, ih n k]

lemma getVert_walkTakePrefix {s t : V} (p : G.Walk s t) (n k : ℕ) :
    (walkTakePrefix p n).getVert k = p.getVert (min k n) := by
  induction p generalizing n k with
  | nil => simp [walkTakePrefix]
  | cons hadj p' ih =>
    cases n with
    | zero => cases k <;> rfl
    | succ n =>
      cases k with
      | zero => rfl
      | succ k =>
        change (Walk.cons hadj (walkTakePrefix p' n)).getVert (k + 1) =
          (Walk.cons hadj p').getVert (min (k + 1) (n + 1))
        rw [show min (k + 1) (n + 1) = min k n + 1 by omega, Walk.getVert_cons_succ,
          Walk.getVert_cons_succ, ih n k]

lemma walkTakePrefix_isSubwalk {s t : V} (p : G.Walk s t) (n : ℕ) :
    (walkTakePrefix p n).IsSubwalk p := ⟨Walk.nil, walkDropPrefix p n, by simp⟩

lemma walkDropPrefix_isSubwalk {s t : V} (p : G.Walk s t) (n : ℕ) :
    (walkDropPrefix p n).IsSubwalk p := ⟨walkTakePrefix p n, Walk.nil, by simp⟩

private lemma isSubwalk_copy {s t u v u' v' : V} {p : G.Walk s t} {q : G.Walk u v}
    (hu : u = u') (hv : v = v') (hq : q.IsSubwalk p) : (q.copy hu hv).IsSubwalk p := by
  subst hu hv
  exact hq

/-- Contiguous subwalk of `p : G.Walk s t` from vertex index `a` to vertex index `b`
(for `a ≤ b`, returning `Walk.nil` when `b ≤ a`). -/
def walkSlice {s t : V} (p : G.Walk s t) (a b : ℕ) :
    G.Walk (p.getVert a) (p.getVert (a + (b - a))) :=
  (walkTakePrefix (walkDropPrefix p a) (b - a)).copy rfl (getVert_walkDropPrefix p a (b - a))

lemma walkSlice_def {s t : V} (p : G.Walk s t) (a b : ℕ) :
    walkSlice p a b =
      (walkTakePrefix (walkDropPrefix p a) (b - a)).copy rfl (getVert_walkDropPrefix p a (b - a)) :=
  rfl

@[simp]
lemma length_walkSlice {s t : V} (p : G.Walk s t) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.length) :
    (walkSlice p a b).length = b - a := by
  rw [walkSlice, Walk.length_copy, length_walkTakePrefix, length_walkDropPrefix]
  omega

lemma walkSlice_isSubwalk {s t : V} (p : G.Walk s t) (a b : ℕ) :
    (walkSlice p a b).IsSubwalk p :=
  isSubwalk_copy rfl _ ((walkTakePrefix_isSubwalk _ _).trans (walkDropPrefix_isSubwalk p a))

private lemma walk_copy_heq {s t s' t' : V} (hs : s = s') (ht : t = t') (w : G.Walk s t) :
    w.copy hs ht ≍ w := by subst hs ht; rfl

private lemma walk_cons_heq {s v t₁ t₂ : V} (hadj : G.Adj s v)
    {w₁ : G.Walk v t₁} {w₂ : G.Walk v t₂} (ht : t₁ = t₂) (hw : w₁ ≍ w₂) :
    Walk.cons hadj w₁ ≍ Walk.cons hadj w₂ := by subst ht; cases eq_of_heq hw; rfl

private lemma walk_append_heq {s m₁ t₁ m₂ t₂ : V}
    {u₁ : G.Walk s m₁} {v₁ : G.Walk m₁ t₁} {u₂ : G.Walk s m₂} {v₂ : G.Walk m₂ t₂}
    (hm : m₁ = m₂) (ht : t₁ = t₂) (hu : u₁ ≍ u₂) (hv : v₁ ≍ v₂) :
    u₁.append v₁ ≍ u₂.append v₂ := by subst hm ht; cases eq_of_heq hu; cases eq_of_heq hv; rfl

private lemma walk_append_nil_left_heq {s m t : V} {u : G.Walk s m} {v : G.Walk m t}
    (hm : s = m) (hu : u ≍ (Walk.nil : G.Walk s s)) :
    u.append v ≍ v := by subst hm; cases eq_of_heq hu; simp

private lemma walk_append_cons_left_heq {s v m t : V} (hadj : G.Adj s v)
    {u : G.Walk s m} {u' : G.Walk v m} {w : G.Walk m t}
    (hu : u ≍ Walk.cons hadj u') :
    u.append w ≍ Walk.cons hadj (u'.append w) := by cases eq_of_heq hu; rfl

private lemma walkTakePrefix_congr_heq {s₁ s₂ t₁ t₂ : V}
    {w₁ : G.Walk s₁ t₁} {w₂ : G.Walk s₂ t₂}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (hw : w₁ ≍ w₂) (m : ℕ) :
    walkTakePrefix w₁ m ≍ walkTakePrefix w₂ m := by subst hs ht; cases eq_of_heq hw; rfl

private lemma walkTakePrefix_congr_idx_heq {s t : V} (w : G.Walk s t) {n m : ℕ} (h : n = m) :
    walkTakePrefix w n ≍ walkTakePrefix w m := by subst h; rfl

private lemma walkDropPrefix_add_heq :
    ∀ {s t : V} (p : G.Walk s t) (a d : ℕ),
      walkDropPrefix (walkDropPrefix p a) d ≍ walkDropPrefix p (a + d)
  | _, _, .nil, _, _ => HEq.rfl
  | _, _, .cons _ _, 0, d => by rw [Nat.zero_add]; rfl
  | _, _, .cons _ p', a + 1, d => by
    rw [walkDropPrefix, show a + 1 + d = (a + d) + 1 by omega, walkDropPrefix]
    exact walkDropPrefix_add_heq p' a d

private lemma walkTakePrefix_append_drop_heq :
    ∀ {s t : V} (w : G.Walk s t) (n m : ℕ),
      (walkTakePrefix w n).append (walkTakePrefix (walkDropPrefix w n) m) ≍
        walkTakePrefix w (n + m)
  | _, _, .nil, _, _ => HEq.rfl
  | _, _, .cons h p, 0, m => by
    rw [Nat.zero_add]
    exact walk_append_nil_left_heq (by simp) HEq.rfl
  | _, _, .cons hadj w', n + 1, m => by
    have hidx : n + 1 + m = (n + m) + 1 := by omega
    refine (walk_append_cons_left_heq hadj HEq.rfl).trans ?_
    refine HEq.trans ?_ (walkTakePrefix_congr_idx_heq (Walk.cons hadj w') hidx).symm
    exact walk_cons_heq hadj (getVert_walkDropPrefix w' n m)
      (walkTakePrefix_append_drop_heq w' n m)

lemma walkSlice_append_walkSlice {s t : V} (p : G.Walk s t) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (walkSlice p a b).append
        ((walkSlice p b c).copy (congrArg p.getVert (Nat.add_sub_cancel' hab).symm)
          (congrArg p.getVert (show b + (c - b) = a + (c - a) from by omega))) =
      walkSlice p a c := by
  refine eq_of_heq ?_
  have had : a + (b - a) = b := Nat.add_sub_cancel' hab
  have hm : p.getVert (a + (b - a)) = (walkDropPrefix p a).getVert (b - a) := by
    simp [had, getVert_walkDropPrefix]
  have ht : p.getVert (a + (c - a)) =
      (walkDropPrefix (walkDropPrefix p a) (b - a)).getVert (c - b) := by
    rw [getVert_walkDropPrefix, getVert_walkDropPrefix,
      show a + ((b - a) + (c - b)) = a + (c - a) by omega]
  have htake1 : (walkSlice p a b).append
      ((walkSlice p b c).copy (congrArg p.getVert (Nat.add_sub_cancel' hab).symm)
        (congrArg p.getVert (show b + (c - b) = a + (c - a) from by omega))) ≍
      (walkTakePrefix (walkDropPrefix p a) (b - a)).append
        (walkTakePrefix (walkDropPrefix (walkDropPrefix p a) (b - a)) (c - b)) := by
    refine walk_append_heq hm ht (walk_copy_heq _ _ _) ?_
    refine (walk_copy_heq _ _ _).trans ((walk_copy_heq _ _ _).trans ?_)
    have hdrop : walkDropPrefix p b ≍ walkDropPrefix (walkDropPrefix p a) (b - a) := by
      have h1 := (walkDropPrefix_add_heq p a (b - a)).symm
      rw [had] at h1
      exact h1
    exact walkTakePrefix_congr_heq (by rw [had] at hm; exact hm) rfl hdrop (c - b)
  refine htake1.trans ?_
  have htake2 := walkTakePrefix_append_drop_heq (walkDropPrefix p a) (b - a) (c - b)
  rw [show (b - a) + (c - b) = c - a by omega] at htake2
  exact htake2.trans (walk_copy_heq _ _ _).symm

private lemma walkTakePrefix_zero_heq :
    ∀ {s t : V} (w : G.Walk s t), walkTakePrefix w 0 ≍ (Walk.nil : G.Walk s s)
  | _, _, .nil => HEq.rfl
  | _, _, .cons _ _ => HEq.rfl

private lemma walkTakePrefix_append_prefix_left :
    ∀ {s m t : V} (sub : G.Walk s m) (rest : G.Walk m t) (b : ℕ),
      b ≤ sub.length →
      ∃ rv : G.Walk ((sub.append rest).getVert b) m,
        sub = (walkTakePrefix (sub.append rest) b).append rv
  | s, _, _, .nil, rest, b, hb => by
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    have hv0 : ((Walk.nil : G.Walk s s).append rest).getVert 0 = s := by simp
    refine ⟨Walk.nil.copy hv0.symm rfl, eq_of_heq ?_⟩
    exact ((walk_append_heq hv0 rfl (walkTakePrefix_zero_heq _) (walk_copy_heq _ _ _)).trans
      (by simp)).symm
  | s, m, t, .cons hadj sub', rest, 0, _ => by
    have hv0 : ((Walk.cons hadj sub').append rest).getVert 0 = s := by simp
    refine ⟨(Walk.cons hadj sub').copy hv0.symm rfl, eq_of_heq ?_⟩
    exact ((walk_append_heq hv0 rfl (walkTakePrefix_zero_heq _) (walk_copy_heq _ _ _)).trans
      (by simp)).symm
  | s, m, t, .cons hadj sub', rest, b + 1, hb => by
    rw [Walk.length_cons] at hb
    obtain ⟨rv, hrv⟩ := walkTakePrefix_append_prefix_left sub' rest b (by omega)
    refine ⟨rv, ?_⟩
    conv_lhs => rw [hrv]
    rfl

private lemma getVert_append_add :
    ∀ {s m t : V} (sub : G.Walk s m) (rest : G.Walk m t) (k : ℕ),
      (sub.append rest).getVert (sub.length + k) = rest.getVert k
  | _, _, _, .nil, _, _ => by simp
  | _, _, _, .cons _ sub', rest, k => by
    rw [Walk.length_cons, Nat.add_right_comm]
    exact getVert_append_add sub' rest k

private lemma getVert_append_of_le :
    ∀ {s m t : V} (sub : G.Walk s m) (rest : G.Walk m t) {k : ℕ},
      k ≤ sub.length → (sub.append rest).getVert k = sub.getVert k
  | _, _, _, .nil, _, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | _, _, _, .cons _ _, _, 0, _ => by simp
  | _, _, _, .cons _ sub', rest, k + 1, hk => by
    rw [Walk.length_cons] at hk
    exact getVert_append_of_le sub' rest (by omega)

private lemma walkDropPrefix_append_add_heq :
    ∀ {s m t : V} (sub : G.Walk s m) (rest : G.Walk m t) (k : ℕ),
      walkDropPrefix (sub.append rest) (sub.length + k) ≍ walkDropPrefix rest k
  | _, _, _, .nil, _, _ => by rw [Walk.length_nil, Nat.zero_add]; rfl
  | _, _, _, .cons _ sub', rest, k => by
    rw [Walk.length_cons, Nat.add_right_comm]
    exact walkDropPrefix_append_add_heq sub' rest k

lemma walkSlice_append_add_eq {s m t : V}
    (sub : G.Walk s m) (rest : G.Walk m t) (a b : ℕ) :
    ∃ hu : (sub.append rest).getVert (sub.length + a) = rest.getVert a,
    ∃ hv : (sub.append rest).getVert (sub.length + a + (sub.length + b - (sub.length + a))) =
      rest.getVert (a + (b - a)),
      (walkSlice (sub.append rest) (sub.length + a) (sub.length + b)).copy hu hv =
        walkSlice rest a b := by
  have hu : (sub.append rest).getVert (sub.length + a) = rest.getVert a :=
    getVert_append_add sub rest a
  have hv : (sub.append rest).getVert (sub.length + a + (sub.length + b - (sub.length + a))) =
      rest.getVert (a + (b - a)) := by
    rw [show sub.length + a + (sub.length + b - (sub.length + a)) = sub.length + (a + (b - a))
      by omega]
    exact getVert_append_add sub rest (a + (b - a))
  refine ⟨hu, hv, ?_⟩
  rw [walkSlice_def, walkSlice_def]
  refine eq_of_heq ?_
  have h1 : ((walkTakePrefix (walkDropPrefix (sub.append rest) (sub.length + a))
      (sub.length + b - (sub.length + a))).copy rfl
      (getVert_walkDropPrefix (sub.append rest) (sub.length + a)
        (sub.length + b - (sub.length + a)))).copy hu hv ≍
      walkTakePrefix (walkDropPrefix (sub.append rest) (sub.length + a))
        (sub.length + b - (sub.length + a)) :=
    (walk_copy_heq _ _ _).trans (walk_copy_heq _ _ _)
  have h2 : walkTakePrefix (walkDropPrefix (sub.append rest) (sub.length + a))
      (sub.length + b - (sub.length + a)) ≍
      walkTakePrefix (walkDropPrefix rest a) (b - a) := by
    rw [show sub.length + b - (sub.length + a) = b - a by omega]
    exact walkTakePrefix_congr_heq hu rfl (walkDropPrefix_append_add_heq sub rest a) (b - a)
  exact h1.trans (h2.trans (walk_copy_heq _ _ _).symm)

private lemma isSubwalk_cons_of_isSubwalk {s v m u₁ u₂ : V} (hadj : G.Adj s v)
    {sub' : G.Walk v m} {q : G.Walk u₁ u₂} (hq : q.IsSubwalk sub') :
    q.IsSubwalk (Walk.cons hadj sub') := by
  obtain ⟨ru, rv, rfl⟩ := hq
  exact ⟨Walk.cons hadj ru, rv, rfl⟩

private lemma isSubwalk_of_copy_left {s t u v u' v' : V} {p : G.Walk s t}
    {q : G.Walk u v} {hu : u = u'} {hv : v = v'}
    (hq : (q.copy hu hv).IsSubwalk p) : q.IsSubwalk p := by
  subst hu hv
  exact hq

private lemma walkSlice_append_le_isSubwalk_raw :
    ∀ {s m t : V} (sub : G.Walk s m) (rest : G.Walk m t) {a b : ℕ},
      a ≤ b → b ≤ sub.length →
      (walkSlice (sub.append rest) a b).IsSubwalk sub
  | s, m, t, sub, rest, 0, b, _, hb => by
    obtain ⟨rv, hrv⟩ := walkTakePrefix_append_prefix_left sub rest b hb
    have htake : (walkTakePrefix (sub.append rest) b).IsSubwalk sub :=
      ⟨Walk.nil, rv, by simp [hrv]⟩
    have hu0 : (sub.append rest).getVert 0 = s := by simp
    have hv0 : (sub.append rest).getVert (0 + (b - 0)) = (sub.append rest).getVert b := by
      congr 1; omega
    have heq : (walkSlice (sub.append rest) 0 b).copy hu0 hv0 =
        walkTakePrefix (sub.append rest) b := by
      rw [walkSlice_def]
      refine eq_of_heq ((walk_copy_heq _ _ _).trans ((walk_copy_heq _ _ _).trans ?_))
      have hsub0 : b - 0 = b := Nat.sub_zero b
      rw [hsub0]
      exact walkTakePrefix_congr_heq hu0 rfl (walkDropPrefix_zero_heq _) b
    exact isSubwalk_of_copy_left (heq ▸ htake)
  | s, _, t, .nil, rest, a + 1, b, _, hb => by
    simp at hb
    omega
  | s, m, t, .cons hadj sub', rest, a + 1, b, hab, hb => by
    rw [Walk.length_cons] at hb
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have ih := walkSlice_append_le_isSubwalk_raw sub' rest (Nat.succ_le_succ_iff.mp hab) (by omega)
    have hu : ((Walk.cons hadj sub').append rest).getVert (a + 1) =
        (sub'.append rest).getVert a := rfl
    have hv : ((Walk.cons hadj sub').append rest).getVert (a + 1 + (b' + 1 - (a + 1))) =
        (sub'.append rest).getVert (a + (b' - a)) := by
      have hidx : a + 1 + (b' + 1 - (a + 1)) = a + (b' - a) + 1 := by
        rw [Nat.succ_sub_succ_eq_sub, Nat.add_right_comm]
      rw [hidx, Walk.cons_append, Walk.getVert_cons_succ]
    have heq : (walkSlice ((Walk.cons hadj sub').append rest) (a + 1) (b' + 1)).copy hu hv =
        walkSlice (sub'.append rest) a b' := by
      rw [walkSlice_def, walkSlice_def]
      refine eq_of_heq ((walk_copy_heq _ _ _).trans ((walk_copy_heq _ _ _).trans ?_))
      have hsub1 : b' + 1 - (a + 1) = b' - a := Nat.succ_sub_succ_eq_sub b' a
      rw [hsub1]
      exact (walk_copy_heq _ _ _).symm
    exact isSubwalk_cons_of_isSubwalk hadj (isSubwalk_of_copy_left (heq ▸ ih))
where
  walkDropPrefix_zero_heq :
      ∀ {s t : V} (w : G.Walk s t), walkDropPrefix w 0 ≍ w
    | _, _, .nil => HEq.rfl
    | _, _, .cons _ _ => HEq.rfl

lemma walkSlice_append_le_isSubwalk {s m t : V}
    (sub : G.Walk s m) (rest : G.Walk m t) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ sub.length) :
    ∃ hu : (sub.append rest).getVert a = sub.getVert a,
    ∃ hv : (sub.append rest).getVert (a + (b - a)) = sub.getVert (a + (b - a)),
      ((walkSlice (sub.append rest) a b).copy hu hv).IsSubwalk sub :=
  ⟨getVert_append_of_le sub rest (hab.trans hb),
   getVert_append_of_le sub rest (by omega),
   isSubwalk_copy _ _ (walkSlice_append_le_isSubwalk_raw sub rest hab hb)⟩

lemma walkSlice_subwalk_of_le {s t : V} (p : G.Walk s t) {a u v b : ℕ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    ∃ hu : p.getVert u = p.getVert (a + (u - a)),
    ∃ hv : p.getVert (u + (v - u)) = p.getVert (a + (v - a)),
      ((walkSlice p u v).copy hu hv).IsSubwalk (walkSlice p a b) := by
  have hu : p.getVert u = p.getVert (a + (u - a)) :=
    congrArg p.getVert (Nat.add_sub_cancel' hau).symm
  have hv1 : p.getVert (u + (v - u)) = p.getVert (a + (v - a)) :=
    congrArg p.getVert (by omega)
  have hv2 : p.getVert v = p.getVert (a + (v - a)) :=
    congrArg p.getVert (Nat.add_sub_cancel' (hau.trans huv)).symm
  have hb : p.getVert (v + (b - v)) = p.getVert (a + (b - a)) :=
    congrArg p.getVert (by omega)
  have h1 := walkSlice_append_walkSlice p hau huv
  have h2 := walkSlice_append_walkSlice p (hau.trans huv) hvb
  have hs1 : ((walkSlice p u v).copy hu hv1).IsSubwalk (walkSlice p a v) :=
    ⟨walkSlice p a u, Walk.nil, by simp [h1]⟩
  have hs2 : (walkSlice p a v).IsSubwalk (walkSlice p a b) :=
    ⟨Walk.nil, (walkSlice p v b).copy hv2 hb, by simp [h2]⟩
  exact ⟨hu, hv1, hs1.trans hs2⟩

end WalkSlices

section PartitionsAndRestorability

/-- A contiguous partition of a walk `p : G.Walk s t` into a finite sequence of subwalks
`π₀ ∘ π₁ ∘ ... ∘ π_{q-1}`. -/
inductive WalkPartition {V : Type*} (G : SimpleGraph V) : ∀ {s t : V}, G.Walk s t → Type _
  | nil (s : V) : WalkPartition G (Walk.nil : G.Walk s s)
  | cons {s m t : V} (sub : G.Walk s m) {rest : G.Walk m t}
      (tail : WalkPartition G rest) : WalkPartition G (sub.append rest)

namespace WalkPartition

variable {V : Type*} {G : SimpleGraph V}

/-- Transport a `WalkPartition` across a walk equality. -/
def cast {s t : V} {p q : G.Walk s t} (h : p = q) (part : WalkPartition G p) :
    WalkPartition G q := h ▸ part

/-- Transport a `WalkPartition` across endpoint equalities via `Walk.copy`. -/
def copy {s t s' t' : V} (hs : s = s') (ht : t = t') {p : G.Walk s t}
    (part : WalkPartition G p) : WalkPartition G (p.copy hs ht) := by
  subst hs ht
  exact part

/-- Number of subwalk segments in a `WalkPartition`. -/
def length : ∀ {s t : V} {p : G.Walk s t}, WalkPartition G p → ℕ
  | _, _, _, .nil _ => 0
  | _, _, _, .cons _ tail => 1 + tail.length

@[simp]
lemma length_cast {s t : V} {p q : G.Walk s t} (h : p = q) (part : WalkPartition G p) :
    (part.cast h).length = part.length := by
  subst h
  rfl

@[simp]
lemma length_copy {s t s' t' : V} (hs : s = s') (ht : t = t') {p : G.Walk s t}
    (part : WalkPartition G p) :
    (part.copy hs ht).length = part.length := by
  subst hs ht
  rfl

/-- Universal predicate holding when `P` holds on every subwalk segment of a `WalkPartition`. -/
def All (P : ∀ {a b : V}, G.Walk a b → Prop) :
    ∀ {s t : V} {p : G.Walk s t}, WalkPartition G p → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .cons sub tail => P sub ∧ tail.All P

@[simp]
lemma all_nil (P : ∀ {a b : V}, G.Walk a b → Prop) (s : V) :
    (nil s : WalkPartition G Walk.nil).All P ↔ True := Iff.rfl

@[simp]
lemma all_cons (P : ∀ {a b : V}, G.Walk a b → Prop) {s m t : V}
    (sub : G.Walk s m) {rest : G.Walk m t} (tail : WalkPartition G rest) :
    (cons sub tail).All P ↔ P sub ∧ tail.All P := Iff.rfl

@[simp]
lemma all_cast (P : ∀ {a b : V}, G.Walk a b → Prop) {s t : V} {p q : G.Walk s t}
    (h : p = q) (part : WalkPartition G p) :
    (part.cast h).All P ↔ part.All P := by
  subst h
  rfl

@[simp]
lemma all_copy (P : ∀ {a b : V}, G.Walk a b → Prop) {s t s' t' : V} (hs : s = s') (ht : t = t')
    {p : G.Walk s t} (part : WalkPartition G p) :
    (part.copy hs ht).All P ↔ part.All P := by
  subst hs ht
  rfl

theorem All.mono {P Q : ∀ {a b : V}, G.Walk a b → Prop}
    (hPQ : ∀ {a b : V} (w : G.Walk a b), P w → Q w) :
    ∀ {s t : V} {p : G.Walk s t} {part : WalkPartition G p}, part.All P → part.All Q
  | _, _, _, .nil _, _ => trivial
  | _, _, _, .cons sub tail, h =>
    ⟨hPQ sub ((all_cons P sub tail).mp h).1, All.mono hPQ ((all_cons P sub tail).mp h).2⟩

/-- Single-segment partition of a walk `p : G.Walk s t`. -/
def single {s t : V} (p : G.Walk s t) : WalkPartition G p :=
  (cons p (nil t)).cast (Walk.append_nil p)

@[simp]
lemma length_single {s t : V} (p : G.Walk s t) : (single p).length = 1 := by
  simp [single, length]

@[simp]
lemma all_single (P : ∀ {a b : V}, G.Walk a b → Prop) {s t : V} (p : G.Walk s t) :
    (single p).All P ↔ P p := by simp [single]

/-- Append one trivial zero-length walk `Walk.nil` at the end of a `WalkPartition`. -/
def appendNil : ∀ {s t : V} {p : G.Walk s t}, WalkPartition G p → WalkPartition G p
  | s, _, _, .nil _ => cons Walk.nil (nil s)
  | _, _, _, .cons sub tail => cons sub tail.appendNil

@[simp]
lemma length_appendNil : ∀ {s t : V} {p : G.Walk s t} (part : WalkPartition G p),
    part.appendNil.length = part.length + 1
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ tail => by
    simp [appendNil, length, length_appendNil tail, Nat.add_assoc]

theorem All.appendNil {P : ∀ {a b : V}, G.Walk a b → Prop} :
    ∀ {s t : V} {p : G.Walk s t} {part : WalkPartition G p},
      part.All P → P (Walk.nil : G.Walk t t) → part.appendNil.All P
  | _, _, _, .nil _, _, ht => ⟨ht, trivial⟩
  | _, _, _, .cons sub tail, h, ht =>
    ⟨((all_cons P sub tail).mp h).1, All.appendNil ((all_cons P sub tail).mp h).2 ht⟩

/-- Append `n` trivial zero-length walks `Walk.nil` to the end of a partition, increasing its
segment count by `n`. -/
def padNil {s t : V} {p : G.Walk s t} (part : WalkPartition G p) : ℕ → WalkPartition G p
  | 0 => part
  | n + 1 => (part.padNil n).appendNil

@[simp]
lemma length_padNil {s t : V} {p : G.Walk s t} (part : WalkPartition G p) (n : ℕ) :
    (part.padNil n).length = part.length + n := by
  induction n with
  | zero => simp [padNil]
  | succ n ih => simp [padNil, ih, Nat.add_assoc]

theorem All.padNil {P : ∀ {a b : V}, G.Walk a b → Prop}
    (hnil : ∀ a : V, P (Walk.nil : G.Walk a a))
    {s t : V} {p : G.Walk s t} {part : WalkPartition G p} (hpart : part.All P) (n : ℕ) :
    (part.padNil n).All P := by
  induction n with
  | zero => exact hpart
  | succ n ih => exact ih.appendNil (hnil t)

lemma chain_mono_le (c : ℕ → ℕ) {q : ℕ} (hmono : ∀ i < q, c i ≤ c (i + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ q) : c a ≤ c b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih => exact (ih (by omega) (by omega)).trans (hmono (a + d) (by omega))

lemma walkSlice_self {s t : V} (p : G.Walk s t) (a : ℕ) :
    (Walk.nil : G.Walk (p.getVert a) (p.getVert a)).copy rfl
      (congrArg p.getVert (by omega : a = a + (a - a))) = walkSlice p a a := by
  refine eq_of_heq ((walk_copy_heq _ _ _).trans (HEq.trans ?_ (walk_copy_heq _ _ _).symm))
  rw [Nat.sub_self a]
  exact (walkTakePrefix_zero_heq _).symm

/-- Inductive helper constructing a `WalkPartition` from a monotone chain of cut indices. -/
def ofChainAux :
    ∀ (k : ℕ) {s t : V} (p : G.Walk s t) (c : ℕ → ℕ),
      (∀ i < k, c i ≤ c (i + 1)) →
      Σ' (part : WalkPartition G (walkSlice p (c 0) (c k))),
        part.length = k ∧
        ∀ P : (∀ {a b : V}, G.Walk a b → Prop),
          (∀ i < k, P (walkSlice p (c i) (c (i + 1)))) → part.All P
  | 0, _, _, p, c, _ =>
    ⟨((nil (p.getVert (c 0))).copy rfl
        (congrArg p.getVert (by omega : c 0 = c 0 + (c 0 - c 0)))).cast
        (walkSlice_self p (c 0)),
      by rw [length_cast, length_copy, length],
      fun _ _ ↦ by simp⟩
  | k + 1, _, _, p, c, hmono =>
    let h01 : c 0 ≤ c 1 := hmono 0 (Nat.zero_lt_succ k)
    let h1k : c 1 ≤ c (k + 1) := chain_mono_le c hmono (Nat.succ_le_succ (Nat.zero_le k)) le_rfl
    let ⟨tail, hlen, hall⟩ :=
      ofChainAux k p (fun i ↦ c (i + 1)) (fun i hi ↦ hmono (i + 1) (by omega))
    let hu : p.getVert (c 1) = p.getVert (c 0 + (c 1 - c 0)) :=
      congrArg p.getVert (Nat.add_sub_cancel' h01).symm
    let hv : p.getVert (c 1 + (c (k + 1) - c 1)) = p.getVert (c 0 + (c (k + 1) - c 0)) :=
      congrArg p.getVert (by omega)
    let tail' : WalkPartition G ((walkSlice p (c 1) (c (k + 1))).copy hu hv) := tail.copy hu hv
    let heq := walkSlice_append_walkSlice p h01 h1k
    ⟨(cons (walkSlice p (c 0) (c 1)) tail').cast heq, by
      rw [length_cast, length, length_copy, hlen, Nat.add_comm],
      fun P hP ↦ by
        rw [all_cast, all_cons, all_copy]
        exact ⟨hP 0 (Nat.zero_lt_succ k), hall P (fun i hi ↦ hP (i + 1) (by omega))⟩⟩

private lemma walkDropPrefix_zero_heq :
    ∀ {s t : V} (w : G.Walk s t), walkDropPrefix w 0 ≍ w
  | _, _, .nil => HEq.rfl
  | _, _, .cons _ _ => HEq.rfl

private lemma walkTakePrefix_length_heq :
    ∀ {s t : V} (w : G.Walk s t), walkTakePrefix w w.length ≍ w
  | _, _, .nil => HEq.rfl
  | _, _, .cons hadj w' =>
    walk_cons_heq hadj (by simp) (walkTakePrefix_length_heq w')

lemma walkSlice_full {s t : V} (p : G.Walk s t)
    (a b : ℕ) (ha : a = 0) (hb : b = p.length)
    (hs : p.getVert a = s) (ht : p.getVert (a + (b - a)) = t) :
    (walkSlice p a b).copy hs ht = p := by
  subst ha hb
  refine eq_of_heq ((walk_copy_heq _ _ _).trans ((walk_copy_heq _ _ _).trans ?_))
  rw [Nat.sub_zero p.length]
  exact (walkTakePrefix_congr_heq (Walk.getVert_zero p) rfl (walkDropPrefix_zero_heq p)
    p.length).trans (walkTakePrefix_length_heq p)

/-- Construct a `WalkPartition G p` of length `q` from a monotone index chain
`0 = c 0 ≤ c 1 ≤ ... ≤ c q = p.length`, whose `i`-th segment is
`walkSlice p (c i) (c (i + 1))`. -/
def ofChain {s t : V} (p : G.Walk s t)
    (q : ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = 0) (hcq : c q = p.length) (hmono : ∀ i < q, c i ≤ c (i + 1)) :
    WalkPartition G p :=
  let ⟨part, _, _⟩ := ofChainAux q p c hmono
  have hs : p.getVert (c 0) = s := by rw [hc0, Walk.getVert_zero]
  have ht : p.getVert (c 0 + (c q - c 0)) = t := by
    rw [hc0, hcq, Nat.sub_zero, Nat.zero_add, Walk.getVert_length]
  (part.copy hs ht).cast (walkSlice_full p (c 0) (c q) hc0 hcq hs ht)

@[simp]
lemma length_ofChain {s t : V} (p : G.Walk s t)
    (q : ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = 0) (hcq : c q = p.length) (hmono : ∀ i < q, c i ≤ c (i + 1)) :
    (ofChain p q c hc0 hcq hmono).length = q := by
  simp [ofChain, (ofChainAux q p c hmono).2.1]

theorem all_ofChain {s t : V} (p : G.Walk s t)
    (q : ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = 0) (hcq : c q = p.length) (hmono : ∀ i < q, c i ≤ c (i + 1))
    (P : ∀ {a b : V}, G.Walk a b → Prop)
    (hP : ∀ i < q, P (walkSlice p (c i) (c (i + 1)))) :
    (ofChain p q c hc0 hcq hmono).All P := by
  simp [ofChain, (ofChainAux q p c hmono).2.2 P hP]

/-- Extract a monotone cut-index chain `0 = c 0 ≤ c 1 ≤ ... ≤ c part.length = p.length` from
any `WalkPartition G p` satisfying a hereditary subwalk predicate `P`. -/
theorem exists_segment_of_partition
    (P : ∀ {x y : V}, G.Walk x y → Prop)
    (hP_sub : ∀ {x y u v : V} {p : G.Walk x y} {q : G.Walk u v},
      P p → q.IsSubwalk p → P q)
    (hP_copy : ∀ {x y x' y' : V} (hx : x = x') (hy : y = y') (p : G.Walk x y),
      P (p.copy hx hy) ↔ P p) :
    ∀ {s t : V} {p : G.Walk s t} (part : WalkPartition G p),
      part.All P →
      ∃ c : ℕ → ℕ, c 0 = 0 ∧ c part.length = p.length ∧
        (∀ j < part.length, c j ≤ c (j + 1)) ∧
        (∀ j < part.length, ∀ a b : ℕ, c j ≤ a → a ≤ b → b ≤ c (j + 1) →
          P (walkSlice p a b))
  | _, _, _, .nil _, _ =>
    ⟨fun _ ↦ 0, rfl, by rw [length]; rfl,
      fun _ _ ↦ le_rfl,
      fun _ h ↦ by rw [length] at h; contradiction⟩
  | _, _, _, @WalkPartition.cons _ _ _ m _ sub rest tail, hall => by
    rw [all_cons] at hall
    obtain ⟨c', hc'0, hc'len, hc'mono, hc'seg⟩ :=
      exists_segment_of_partition P hP_sub hP_copy tail hall.2
    let c : ℕ → ℕ := fun j ↦ match j with | 0 => 0 | j' + 1 => sub.length + c' j'
    refine ⟨c, rfl, ?_, ?_, ?_⟩
    · rw [length, Nat.add_comm 1 tail.length]
      simp only [c]
      rw [hc'len, Walk.length_append]
    · intro j hj
      rw [length] at hj
      cases j with
      | zero => simp [c, hc'0]
      | succ j' =>
        simp only [c]
        exact Nat.add_le_add_left (hc'mono j' (by omega)) sub.length
    · intro j hj a b hca hab hbc
      rw [length] at hj
      cases j with
      | zero =>
        simp only [c, hc'0, Nat.add_zero] at hca hbc
        obtain ⟨hu, hv, hsub⟩ := walkSlice_append_le_isSubwalk sub rest hab hbc
        exact (hP_copy hu hv _).mp (hP_sub hall.1 hsub)
      | succ j' =>
        simp only [c] at hca hbc
        have ha' : a = sub.length + (a - sub.length) := by omega
        have hb' : b = sub.length + (b - sub.length) := by omega
        rw [ha', hb']
        obtain ⟨hu, hv, heq⟩ :=
          walkSlice_append_add_eq sub rest (a - sub.length) (b - sub.length)
        refine (hP_copy hu hv _).mp ?_
        rw [heq]
        exact hc'seg j' (by omega) (a - sub.length) (b - sub.length)
          (by omega) (by omega) (by omega)

end WalkPartition

end PartitionsAndRestorability

section RestorabilityDefs

/-- Relative to `f` edge failures, the pair `(q, r)` is restorable in universe `u` if in every
graph `G` on `V : Type u`, every `f`-fault replacement path partitions into `q` subpaths that are
each `r`-fault replacement paths in `G`. -/
def IsRestorable (f q : ℕ) (r : ℤ) : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) {s t : V} (p : G.Walk s t),
    IsFaultReplacementPath G f p →
      ∃ part : WalkPartition G p,
        part.length = q ∧ part.All (fun {_ _} sub ↦ IsIntFaultReplacementPath G r sub)

/-- Natural-number version of `(q, r)`-restorability relative to `f` faults. -/
def IsRestorableNat (f q r : ℕ) : Prop := IsRestorable.{u} f q (r : ℤ)

lemma isRestorable_def (f q : ℕ) (r : ℤ) :
    IsRestorable.{u} f q r =
      (∀ {V : Type u} (G : SimpleGraph V) {s t : V} (p : G.Walk s t),
        IsFaultReplacementPath G f p →
          ∃ part : WalkPartition G p,
            part.length = q ∧ part.All (fun {_ _} sub ↦ IsIntFaultReplacementPath G r sub)) :=
  rfl

lemma isRestorableNat_def (f q r : ℕ) :
    IsRestorableNat.{u} f q r = IsRestorable.{u} f q (r : ℤ) := rfl

lemma nonneg_of_isRestorable {f q : ℕ} {r : ℤ} (h : IsRestorable.{u} f q r) : 0 ≤ r := by
  let G : SimpleGraph (ULift.{u} Bool) := ⊤
  have hadj : G.Adj (ULift.up false) (ULift.up true) := by decide
  have hp0 : IsFaultReplacementPath G 0 hadj.toWalk := by
    rw [isFaultReplacementPath_zero_iff, isShortestWalk_iff, SimpleGraph.dist_top_of_ne hadj.ne]
    simp
  obtain ⟨part, _, hall⟩ := h G hadj.toWalk (hp0.mono (Nat.zero_le f))
  generalize hadj.toWalk = w at part hall
  cases part with
  | cons sub tail => exact ((WalkPartition.all_cons _ sub tail).mp hall).1.nonneg

/-- Monotonicity of restorability in the subpath count `q`: if `(q, r)` is restorable, then
`(q + 1, r)` is also restorable. -/
theorem isRestorable_add_one_left {f q : ℕ} {r : ℤ} (h : IsRestorable.{u} f q r) :
    IsRestorable.{u} f (q + 1) r := by
  intro V G s t p hp
  obtain ⟨part, hlen, hall⟩ := h G p hp
  have hr : 0 ≤ r := nonneg_of_isRestorable h
  have hnil : ∀ a : V, IsIntFaultReplacementPath G r (Walk.nil : G.Walk a a) :=
    fun a ↦ ⟨∅, by simpa using hr, fun _ hmem ↦ by simp at hmem, isReplacementPathFor_nil G _ a⟩
  exact ⟨part.padNil 1, by simp [hlen], hall.padNil hnil 1⟩

/-- Monotonicity of restorability in the fault parameter `r`: if `(q, r)` is restorable, then
`(q, r + 1)` is also restorable. -/
theorem isRestorable_add_one_right {f q : ℕ} {r : ℤ} (h : IsRestorable.{u} f q r) :
    IsRestorable.{u} f q (r + 1) := by
  intro V G s t p hp
  obtain ⟨part, hlen, hall⟩ := h G p hp
  exact ⟨part, hlen, hall.mono (fun _ hsub ↦ hsub.mono (by omega))⟩

/-- Contrapositive monotonicity in `q`: if `(q + 1, r)` is not restorable, then `(q, r)` is
not restorable. -/
theorem not_isRestorable_of_not_add_one_left {f q : ℕ} {r : ℤ}
    (h : ¬ IsRestorable.{u} f (q + 1) r) : ¬ IsRestorable.{u} f q r :=
  fun hq ↦ h (isRestorable_add_one_left hq)

/-- Contrapositive monotonicity in `r`: if `(q, r + 1)` is not restorable, then `(q, r)` is
not restorable. -/
theorem not_isRestorable_of_not_add_one_right {f q : ℕ} {r : ℤ}
    (h : ¬ IsRestorable.{u} f q (r + 1)) : ¬ IsRestorable.{u} f q r :=
  fun hr ↦ h (isRestorable_add_one_right hr)

/-- Natural-number monotonicity in `q`: if `(q, r)` is restorable, then `(q + 1, r)` is
restorable. -/
theorem isRestorableNat_add_one_left {f q r : ℕ} (h : IsRestorableNat.{u} f q r) :
    IsRestorableNat.{u} f (q + 1) r :=
  isRestorable_add_one_left h

/-- Natural-number monotonicity in `r`: if `(q, r)` is restorable, then `(q, r + 1)` is
restorable. -/
theorem isRestorableNat_add_one_right {f q r : ℕ} (h : IsRestorableNat.{u} f q r) :
    IsRestorableNat.{u} f q (r + 1) := by
  rw [isRestorableNat_def, Nat.cast_add, Nat.cast_one]
  exact isRestorable_add_one_right h

end RestorabilityDefs

end

end Papers.arxiv_2309_07964
