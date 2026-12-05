module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.HalfplanePolygonConverse
public import Papers.arxiv_2305_03985.HalfplaneCycleDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Part c): Shortest-Cycle Reduction (Lemma 3.5)

This module builds the directed graph `G` and proves the shortest-cycle reduction of Section 3.1
(`main.tex:612-699`):

* `HSeg`, `timeLineInterPts`, `timeAllSegs`: line-arrangement segments `Φ` (`|Φ| ≤ |H|^3`).
* `IsGVertex`, `IsGEdge`, `gEdgeWeight`, `gEdgeWind`, `cycle_weight_eq_two_pi_mul_wind`,
  `wind1_cycle_length_le`, `polygon_of_wind1_cycle`, and `lem_shortcycle` (**Lemma 3.5**,
  `main.tex:651-697`): existence of a well-behaved `H`-compatible convex polygon containing `p`
  iff the shortest cycle in `G` has weight `2π` (equivalently, winding count `1`), together with
  cost preservation.
* `timeRawTuples`, `timeBuildGVertices`: `O(|Φ|^{k+1})` construction of the vertex list of `G`.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### Line-Arrangement Segments `Φ` (`main.tex:614-624`) -/

/-- A directed line-arrangement segment `φ ∈ Φ` lying on the boundary of `hp`, directed clockwise
from `left` to `right` around the chosen interior point `p`. -/
@[ext]
structure HSeg where
  /-- Supporting halfplane `H(φ)` containing `φ` on its boundary line. -/
  hp : Halfplane
  /-- Left endpoint `a` of `φ` viewed from `p`. -/
  left : Point 2
  /-- Right endpoint `b` of `φ` viewed from `p`. -/
  right : Point 2

theorem hpIntersect_symm (H₁ H₂ : Halfplane) : hpIntersect H₁ H₂ = hpIntersect H₂ H₁ := by
  refine pt2_ext ?_ ?_
  · simp only [hpIntersect_eq_mkPt2, det2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero,
      mkPt2_one]
    rw [show H₂.b * H₁.c - H₁.b * H₂.c = -(H₁.b * H₂.c - H₂.b * H₁.c) by ring,
        show H₂.a * H₁.b - H₂.b * H₁.a = -(H₁.a * H₂.b - H₁.b * H₂.a) by ring, neg_div_neg_eq]
  · simp only [hpIntersect_eq_mkPt2, det2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero,
      mkPt2_one]
    rw [show H₁.a * H₂.c - H₂.a * H₁.c = -(H₂.a * H₁.c - H₁.a * H₂.c) by ring,
        show H₂.a * H₁.b - H₂.b * H₁.a = -(H₁.a * H₂.b - H₁.b * H₂.a) by ring, neg_div_neg_eq]

/-- A segment `φ` is valid for halfplane family `H` and interior point `p` if `φ.hp ∈ H`,
`φ.hp.eval p < 0`, `φ.left` and `φ.right` lie on `∂(φ.hp)`, and `p → left → right` is clockwise. -/
@[expose] def IsValidSeg (H : Finset Halfplane) (p : Point 2) (φ : HSeg) : Prop :=
  φ.hp ∈ H ∧ φ.hp.eval p < 0 ∧ φ.hp.eval φ.left = 0 ∧ φ.hp.eval φ.right = 0 ∧
  det2 (φ.left - p) (φ.right - p) < 0

/-- Step-counted list of all pairwise boundary-line intersection points on `∂K` for `K ∈ H`. -/
noncomputable def timeLineInterPts (K : Halfplane) (H : List Halfplane) :
    TimeM ℕ (List (Point 2)) :=
  timeFoldl (fun acc J ↦ by
    classical
    exact if det2 K.normal J.normal ≠ 0 then tickRet (hpIntersect K J :: acc) else tickRet acc)
    [] H

theorem timeLineInterPts_spec (K : Halfplane) (H : List Halfplane) :
    (∀ q ∈ (timeLineInterPts K H).ret,
      ∃ J ∈ H, det2 K.normal J.normal ≠ 0 ∧ q = hpIntersect K J) ∧
    (∀ J ∈ H, det2 K.normal J.normal ≠ 0 → hpIntersect K J ∈ (timeLineInterPts K H).ret) ∧
    (timeLineInterPts K H).ret.length ≤ H.length ∧
    (timeLineInterPts K H).time ≤ 2 * H.length := by
  classical
  have hgen : ∀ (l : List Halfplane) (acc : List (Point 2)),
      let res := l.foldl (fun a J ↦ if det2 K.normal J.normal ≠ 0 then hpIntersect K J :: a else a)
        acc
      (∀ q ∈ res, q ∈ acc ∨ ∃ J ∈ l, det2 K.normal J.normal ≠ 0 ∧ q = hpIntersect K J) ∧
      (∀ q ∈ acc, q ∈ res) ∧
      (∀ J ∈ l, det2 K.normal J.normal ≠ 0 → hpIntersect K J ∈ res) ∧
      res.length ≤ acc.length + l.length := by
    intro l
    induction l with
    | nil =>
      intro acc
      exact ⟨fun q hq ↦ Or.inl hq, fun q hq ↦ hq, (fun _ h ↦ by cases h), by simp⟩
    | cons J rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      let acc' := if det2 K.normal J.normal ≠ 0 then hpIntersect K J :: acc else acc
      have hsub := ih acc'
      have hacc'_len : acc'.length ≤ acc.length + 1 := by
        dsimp only [acc']; split_ifs <;> simp
      refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun J' hJ' hne ↦ ?_, hsub.2.2.2.trans (by omega)⟩
      · rcases hsub.1 q hq with h1 | ⟨J', hJ', hne, rfl⟩
        · dsimp only [acc'] at h1
          split_ifs at h1 with hne
          · rcases List.mem_cons.mp h1 with rfl | ha
            · exact Or.inr ⟨J, List.mem_cons_self .., hne, rfl⟩
            · exact Or.inl ha
          · exact Or.inl h1
        · exact Or.inr ⟨J', List.mem_cons_of_mem _ hJ', hne, rfl⟩
      · refine hsub.2.1 q ?_
        dsimp only [acc']; split_ifs <;> simp [hq]
      · rcases List.mem_cons.mp hJ' with hEq | hrest
        · rw [hEq]
          refine hsub.2.1 (hpIntersect K J) ?_
          dsimp only [acc']; simp [hEq ▸ hne]
        · exact hsub.2.2.1 J' hrest hne
  have hret : (timeLineInterPts K H).ret =
      H.foldl (fun a J ↦ if det2 K.normal J.normal ≠ 0 then hpIntersect K J :: a else a) [] := by
    unfold timeLineInterPts
    rw [ret_timeFoldl]
    congr 1; funext a J; split_ifs <;> simp
  have h := hgen H []
  rw [hret]
  refine ⟨fun q hq ↦ (h.1 q hq).resolve_left (by simp), h.2.2.1, by simpa using h.2.2.2, ?_⟩
  unfold timeLineInterPts
  refine (time_timeFoldl_le _ [] H 1 fun _ _ _ ↦ by classical split_ifs <;> simp).trans (by omega)

/-- Step-counted construction of all valid line-arrangement segments `Φ` around `p`
(`main.tex:615-617`), with `|Φ| ≤ |H|^3` and time `O((|H| + 1)^3)`. -/
noncomputable def timeAllSegs (H : List Halfplane) (p : Point 2) : TimeM ℕ (List HSeg) :=
  timeFoldl (fun acc K ↦ by
    classical
    exact if K.eval p < 0 then do
      let pts ← timeLineInterPts K H
      timeFoldl (fun acc₁ a ↦
        timeFoldl (fun acc₂ b ↦ by
          classical
          exact if det2 (a - p) (b - p) < 0 then tickRet (⟨K, a, b⟩ :: acc₂) else tickRet acc₂)
          acc₁ pts) acc pts
    else tickRet acc) [] H

theorem timeAllSegs_spec (H : List Halfplane) (p : Point 2) :
    (∀ φ ∈ (timeAllSegs H p).ret, IsValidSeg (toFset H) p φ) ∧
    (∀ K ∈ H, K.eval p < 0 → ∀ J₁ ∈ H, ∀ J₂ ∈ H,
      det2 K.normal J₁.normal ≠ 0 → det2 K.normal J₂.normal ≠ 0 →
      det2 (hpIntersect K J₁ - p) (hpIntersect K J₂ - p) < 0 →
      ⟨K, hpIntersect K J₁, hpIntersect K J₂⟩ ∈ (timeAllSegs H p).ret) ∧
    (timeAllSegs H p).ret.length ≤ H.length ^ 3 ∧
    (timeAllSegs H p).time ≤ 5 * (H.length + 1) ^ 3 := by
  classical
  -- Inner double-fold helper on a fixed halfplane `K` and point list `pts`.
  have hinner : ∀ (K : Halfplane) (pts : List (Point 2)) (acc : List HSeg),
      let f2 := fun (acc₁ : List HSeg) (a : Point 2) ↦
        pts.foldl (fun acc₂ b ↦ if det2 (a - p) (b - p) < 0 then ⟨K, a, b⟩ :: acc₂ else acc₂) acc₁
      let res := pts.foldl f2 acc
      (∀ φ ∈ res, φ ∈ acc ∨ ∃ a ∈ pts, ∃ b ∈ pts, det2 (a - p) (b - p) < 0 ∧ φ = ⟨K, a, b⟩) ∧
      (∀ φ ∈ acc, φ ∈ res) ∧
      (∀ a ∈ pts, ∀ b ∈ pts, det2 (a - p) (b - p) < 0 → ⟨K, a, b⟩ ∈ res) ∧
      res.length ≤ acc.length + pts.length * pts.length := by
    intro K pts
    have h1 : ∀ (a : Point 2) (l : List (Point 2)) (acc₁ : List HSeg),
        let res₁ := l.foldl (fun acc₂ b ↦ if det2 (a - p) (b - p) < 0 then ⟨K, a, b⟩ :: acc₂
          else acc₂) acc₁
        (∀ φ ∈ res₁, φ ∈ acc₁ ∨ ∃ b ∈ l, det2 (a - p) (b - p) < 0 ∧ φ = ⟨K, a, b⟩) ∧
        (∀ φ ∈ acc₁, φ ∈ res₁) ∧
        (∀ b ∈ l, det2 (a - p) (b - p) < 0 → ⟨K, a, b⟩ ∈ res₁) ∧
        res₁.length ≤ acc₁.length + l.length := by
      intro a l
      induction l with
      | nil =>
        intro acc₁; exact ⟨fun _ h ↦ Or.inl h, fun _ h ↦ h, (fun _ h ↦ by cases h), by simp⟩
      | cons b rest ih =>
        intro acc₁
        simp only [List.foldl_cons, List.length_cons]
        let acc₁' := if det2 (a - p) (b - p) < 0 then ⟨K, a, b⟩ :: acc₁ else acc₁
        have hs := ih acc₁'
        have hlen' : acc₁'.length ≤ acc₁.length + 1 := by dsimp only [acc₁']; split_ifs <;> simp
        refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun b' hb' hd ↦ ?_, hs.2.2.2.trans (by omega)⟩
        · rcases hs.1 φ hφ with h0 | ⟨b', hb', hd, rfl⟩
          · dsimp only [acc₁'] at h0
            split_ifs at h0 with hd
            · rcases List.mem_cons.mp h0 with rfl | ha
              · exact Or.inr ⟨b, List.mem_cons_self .., hd, rfl⟩
              · exact Or.inl ha
            · exact Or.inl h0
          · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', hd, rfl⟩
        · refine hs.2.1 φ ?_; dsimp only [acc₁']; split_ifs <;> simp [hφ]
        · rcases List.mem_cons.mp hb' with hEq | hr
          · rw [hEq]; refine hs.2.1 ⟨K, a, b⟩ ?_; dsimp only [acc₁']; simp [hEq ▸ hd]
          · exact hs.2.2.1 b' hr hd
    have h2 : ∀ (la : List (Point 2)) (acc : List HSeg),
        let f2 := fun (acc₁ : List HSeg) (a : Point 2) ↦
          pts.foldl (fun acc₂ b ↦ if det2 (a - p) (b - p) < 0 then ⟨K, a, b⟩ :: acc₂ else acc₂) acc₁
        let res := la.foldl f2 acc
        (∀ φ ∈ res, φ ∈ acc ∨ ∃ a ∈ la, ∃ b ∈ pts, det2 (a - p) (b - p) < 0 ∧ φ = ⟨K, a, b⟩) ∧
        (∀ φ ∈ acc, φ ∈ res) ∧
        (∀ a ∈ la, ∀ b ∈ pts, det2 (a - p) (b - p) < 0 → ⟨K, a, b⟩ ∈ res) ∧
        res.length ≤ acc.length + la.length * pts.length := by
      intro la
      induction la with
      | nil =>
        intro acc; exact ⟨fun _ h ↦ Or.inl h, fun _ h ↦ h, (fun _ h ↦ by cases h), by simp⟩
      | cons a rest ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        have ha := h1 a pts acc
        have hr := ih (pts.foldl
          (fun acc₂ b ↦ if det2 (a - p) (b - p) < 0 then ⟨K, a, b⟩ :: acc₂ else acc₂) acc)
        refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ hr.2.1 φ (ha.2.1 φ hφ), fun a' ha' b hb hd ↦ ?_, ?_⟩
        · rcases hr.1 φ hφ with h0 | ⟨a', ha', b, hb, hd, rfl⟩
          · rcases ha.1 φ h0 with h00 | ⟨b, hb, hd, rfl⟩
            · exact Or.inl h00
            · exact Or.inr ⟨a, List.mem_cons_self .., b, hb, hd, rfl⟩
          · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', b, hb, hd, rfl⟩
        · rcases List.mem_cons.mp ha' with rfl | hrest
          · exact hr.2.1 _ (ha.2.2.1 b hb hd)
          · exact hr.2.2.1 a' hrest b hb hd
        · have h1' := ha.2.2.2; have h2' := hr.2.2.2
          have hmul : (rest.length + 1) * pts.length = rest.length * pts.length + pts.length := by
            ring
          omega
    exact h2 pts
  let stepK : List HSeg → Halfplane → List HSeg := fun acc K ↦
    if K.eval p < 0 then
      let pts := (timeLineInterPts K H).ret
      pts.foldl (fun acc₁ a ↦
        pts.foldl (fun acc₂ b ↦ if det2 (a - p) (b - p) < 0 then ⟨K, a, b⟩ :: acc₂ else acc₂) acc₁)
        acc
    else acc
  have hret_eq : (timeAllSegs H p).ret = H.foldl stepK [] := by
    unfold timeAllSegs
    rw [ret_timeFoldl]
    congr 1; funext acc K
    dsimp only [stepK]
    split_ifs with hlt
    · simp only [TimeM.ret_bind, ret_timeFoldl]
      congr 1; funext acc₁ a
      congr 1; funext acc₂ b
      split_ifs <;> simp
    · simp
  have houter : ∀ (ls : List Halfplane) (acc : List HSeg),
      (∀ φ ∈ acc, IsValidSeg (toFset H) p φ) →
      (∀ K ∈ ls, K ∈ H) →
      let res := ls.foldl stepK acc
      (∀ φ ∈ res, IsValidSeg (toFset H) p φ) ∧
      (∀ φ ∈ acc, φ ∈ res) ∧
      (∀ K ∈ ls, K.eval p < 0 → ∀ J₁ ∈ H, ∀ J₂ ∈ H,
        det2 K.normal J₁.normal ≠ 0 → det2 K.normal J₂.normal ≠ 0 →
        det2 (hpIntersect K J₁ - p) (hpIntersect K J₂ - p) < 0 →
        ⟨K, hpIntersect K J₁, hpIntersect K J₂⟩ ∈ res) ∧
      res.length ≤ acc.length + ls.length * (H.length * H.length) := by
    intro ls
    induction ls with
    | nil =>
      intro acc hacc _
      exact ⟨hacc, fun _ h ↦ h, (fun _ h ↦ by cases h), by simp⟩
    | cons K rest ih =>
      intro acc hacc hsub
      simp only [List.foldl_cons, List.length_cons]
      have hKH : K ∈ H := hsub K (List.mem_cons_self ..)
      have hpts := timeLineInterPts_spec K H
      have hin := hinner K (timeLineInterPts K H).ret acc
      have hacc' : ∀ φ ∈ stepK acc K, IsValidSeg (toFset H) p φ := by
        intro φ hφ
        dsimp only [stepK] at hφ
        split_ifs at hφ with hKp
        · rcases hin.1 φ hφ with h0 | ⟨a, ha, b, hb, hdet, rfl⟩
          · exact hacc φ h0
          · obtain ⟨J₁, _, hne1, rfl⟩ := hpts.1 a ha
            obtain ⟨J₂, _, hne2, rfl⟩ := hpts.1 b hb
            exact ⟨mem_toFset.mpr hKH, hKp, hpIntersect_eval₁ hne1, hpIntersect_eval₁ hne2, hdet⟩
        · exact hacc φ hφ
      have hr := ih (stepK acc K) hacc' (fun J hJ ↦ hsub J (List.mem_cons_of_mem _ hJ))
      have hlen_step : (stepK acc K).length ≤ acc.length + H.length * H.length := by
        dsimp only [stepK]
        split_ifs
        · have h1 := hin.2.2.2; have h2 := hpts.2.2.1
          have h3 : (timeLineInterPts K H).ret.length * (timeLineInterPts K H).ret.length ≤
              H.length * H.length := Nat.mul_le_mul h2 h2
          omega
        · omega
      refine ⟨hr.1, fun φ hφ ↦ hr.2.1 φ ?_, fun K' hK' hKp' J₁ hJ₁ J₂ hJ₂ hn1 hn2 hdet ↦ ?_, ?_⟩
      · dsimp only [stepK]; split_ifs
        · exact hin.2.1 φ hφ
        · exact hφ
      · rcases List.mem_cons.mp hK' with rfl | hrest
        · refine hr.2.1 _ ?_
          dsimp only [stepK]; simp only [hKp', ↓reduceIte]
          exact hin.2.2.1 _ (hpts.2.1 J₁ hJ₁ hn1) _ (hpts.2.1 J₂ hJ₂ hn2) hdet
        · exact hr.2.2.1 K' hrest hKp' J₁ hJ₁ J₂ hJ₂ hn1 hn2 hdet
      · have h1 := hr.2.2.2
        have hmul : (rest.length + 1) * (H.length * H.length) =
            rest.length * (H.length * H.length) + H.length * H.length := by ring
        omega
  have hmain := houter H [] (fun _ h ↦ by cases h) (fun _ h ↦ h)
  rw [hret_eq]
  refine ⟨hmain.1, hmain.2.2.1, ?_, ?_⟩
  · have h1 := hmain.2.2.2
    simp only [List.length_nil, zero_add] at h1
    have hcube : H.length ^ 3 = H.length * (H.length * H.length) := by ring
    omega
  · unfold timeAllSegs
    refine (time_timeFoldl_le _ [] H (2 * H.length + H.length * (2 * H.length + 1))
      fun acc K hKH ↦ ?_).trans ?_
    · split_ifs
      · simp only [TimeM.time_bind]
        have h1 := (timeLineInterPts_spec K H).2.2.2
        have hlen := (timeLineInterPts_spec K H).2.2.1
        have h2 : (timeFoldl (fun acc₁ a ↦
            timeFoldl (fun acc₂ b ↦ by
              classical
              exact if det2 (a - p) (b - p) < 0 then tickRet (⟨K, a, b⟩ :: acc₂) else tickRet acc₂)
              acc₁ (timeLineInterPts K H).ret) acc (timeLineInterPts K H).ret).time ≤
            (timeLineInterPts K H).ret.length * (2 * (timeLineInterPts K H).ret.length + 1) := by
          refine time_timeFoldl_le _ acc _ (2 * (timeLineInterPts K H).ret.length)
            fun acc₁ a _ ↦ ?_
          refine (time_timeFoldl_le _ acc₁ _ 1 fun _ _ _ ↦ by
            classical split_ifs <;> simp).trans (by omega)
        have h3 : (timeLineInterPts K H).ret.length * (2 * (timeLineInterPts K H).ret.length + 1) ≤
            H.length * (2 * H.length + 1) := Nat.mul_le_mul hlen (by omega)
        omega
      · simp only [time_tickRet]
        have : 1 ≤ H.length := List.length_pos_of_mem hKH
        nlinarith
    · have hL : H.length * (2 * H.length + H.length * (2 * H.length + 1) + 1) =
          2 * H.length ^ 3 + 3 * H.length ^ 2 + H.length := by ring
      have hR : 5 * (H.length + 1) ^ 3 =
          5 * H.length ^ 3 + 15 * H.length ^ 2 + 15 * H.length + 5 := by ring
      omega

/-! ### Directed Graph `G` and Lemma 3.5 (`main.tex:625-697`) -/

/-- A `(k + 1)`-tuple `v : List HSeg` is a vertex of `G(S, S', p, k, Φ)` if it satisfies
Conditions 1, 2, and 3 (`main.tex:628-637`). -/
@[expose] def IsGVertex (S S' : Finset (Point 2)) (p : Point 2) (k : ℕ)
    (Φ : List HSeg) (v : List HSeg) : Prop :=
  v.length = k + 1 ∧
  (∀ φ ∈ v, φ ∈ Φ) ∧
  (∀ (i : ℕ) (hi : i + 1 < v.length),
    v[i].right = v[i + 1].left ∧ det2 v[i].hp.normal v[i + 1].hp.normal < 0) ∧
  (∀ φ ∈ v, ∀ s ∈ S, s ∈ closedTri p φ.left φ.right → s ∈ closedSeg φ.left φ.right) ∧
  (hpInter (toFset (v.map HSeg.hp)) ∩ (S' : Set (Point 2))) = ∅

/-- Directed edge `(u, v)` in `G(S, S', p, k, Φ)` (`main.tex:648`). -/
@[expose] def IsGEdge (S S' : Finset (Point 2)) (p : Point 2) (k : ℕ)
    (Φ : List HSeg) (u v : List HSeg) : Prop :=
  IsGVertex S S' p k Φ u ∧
  IsGVertex S S' p k Φ v ∧
  u.tail = v.dropLast ∧
  ∀ (hu : 0 < u.length) (hv : 0 < v.length),
    u[0].right = v[0].left ∧ det2 u[0].hp.normal v[0].hp.normal < 0

/-- Clockwise angular weight of outgoing edges from vertex `u` in `G` (`main.tex:648`). -/
@[expose] noncomputable def gEdgeWeight (p : Point 2) (φ : HSeg) : ℝ :=
  cwAngle (φ.left - p) (φ.right - p)

/-- Winding bit (`0` or `1`) of outgoing edges from vertex `u` in `G`. -/
@[expose] noncomputable def gEdgeWind (p : Point 2) (φ : HSeg) : ℕ :=
  windBit (φ.left - p) (φ.right - p)

/-- Fundamental cycle-weight identity: any closed sequence of segments `φ_0, ..., φ_{L-1}` with
`φ_i.right = φ_{i+1}.left` and `det2 (φ_i.left - p) (φ_i.right - p) < 0` has total angular weight
`2π * ∑ windBit`, which is always `≥ 2π` and equals `2π` iff the winding count is `1`. -/
theorem cycle_weight_eq_two_pi_mul_wind {L : ℕ} (hL : 0 < L) {p : Point 2}
    (φ : Fin L → HSeg)
    (hchain : ∀ i : Fin L, (φ i).right = (φ (cycNext hL i)).left)
    (hcw : ∀ i : Fin L, det2 ((φ i).left - p) ((φ i).right - p) < 0) :
    (∑ i : Fin L, gEdgeWeight p (φ i)) =
      2 * Real.pi * ((∑ i : Fin L, gEdgeWind p (φ i) : ℕ) : ℝ) ∧
    1 ≤ (∑ i : Fin L, gEdgeWind p (φ i)) ∧
    ((∑ i : Fin L, gEdgeWeight p (φ i)) = 2 * Real.pi ↔
      (∑ i : Fin L, gEdgeWind p (φ i)) = 1) := by
  have hne : ∀ i : Fin L, (φ i).left - p ≠ 0 := fun i h0 ↦ by
    have h := hcw i; rw [h0] at h; simp [det2_eq_coords] at h
  have hne_r : ∀ i : Fin L, (φ i).right - p ≠ 0 := fun i ↦ by
    rw [hchain i]; exact hne (cycNext hL i)
  have hterm : ∀ i : Fin L,
      gEdgeWeight p (φ i) =
        rayAngle ((φ (cycNext hL i)).left - p) - rayAngle ((φ i).left - p) +
        2 * Real.pi * (gEdgeWind p (φ i) : ℝ) := fun i ↦ by
    simp only [gEdgeWeight, gEdgeWind]
    rw [cwAngle_eq_rayAngle_sub_add_windBit (hne i) (hne_r i), hchain i]
  have hsum : (∑ i : Fin L, gEdgeWeight p (φ i)) =
      2 * Real.pi * ((∑ i : Fin L, gEdgeWind p (φ i) : ℕ) : ℝ) := by
    calc (∑ i : Fin L, gEdgeWeight p (φ i))
        = ∑ i : Fin L, ((rayAngle ((φ (cycNext hL i)).left - p) - rayAngle ((φ i).left - p)) +
            2 * Real.pi * (gEdgeWind p (φ i) : ℝ)) := Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i : Fin L, rayAngle ((φ (cycNext hL i)).left - p) -
            ∑ i : Fin L, rayAngle ((φ i).left - p)) +
          ∑ i : Fin L, 2 * Real.pi * (gEdgeWind p (φ i) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 0 + 2 * Real.pi * ∑ i : Fin L, (gEdgeWind p (φ i) : ℝ) := by
          have htele : ∑ i : Fin L, rayAngle ((φ (cycNext hL i)).left - p) =
              ∑ i : Fin L, rayAngle ((φ i).left - p) :=
            Fintype.sum_equiv (cycNextEquiv hL) _ _ fun _ ↦ rfl
          rw [htele, sub_self, ← Finset.mul_sum]
      _ = 2 * Real.pi * ((∑ i : Fin L, gEdgeWind p (φ i) : ℕ) : ℝ) := by
          rw [zero_add, Nat.cast_sum]
  have hpos : 0 < ∑ i : Fin L, gEdgeWeight p (φ i) := by
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    exact ((cwAngle_pos_and_lt_pi_iff (hne i) (hne_r i)).mpr (hcw i)).1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hw_ge1 : 1 ≤ ∑ i : Fin L, gEdgeWind p (φ i) := by
    by_contra h0
    have hz : ∑ i : Fin L, gEdgeWind p (φ i) = 0 := by omega
    rw [hz] at hsum; simp at hsum; linarith
  refine ⟨hsum, hw_ge1, ?_⟩
  rw [hsum]
  constructor
  · intro heq
    have h1 : ((∑ i : Fin L, gEdgeWind p (φ i) : ℕ) : ℝ) = 1 := by nlinarith
    exact_mod_cast h1
  · intro h1; rw [h1]; simp

/-- Helper: every winding-1 cycle in a positive-weight graph is simple (length `≤ n`). -/
theorem wind1_cycle_length_le {n L : ℕ} (hL : 0 < L) {edge : Fin n → Fin n → Bool}
    {wind : Fin n → Bool} (u : Fin L → Fin n)
    (hedge : ∀ i : Fin L, edge (u i) (u (cycNext hL i)) = true)
    (hwind : (∑ i : Fin L, if wind (u i) then 1 else 0) = 1)
    (hpos_cyc : ∀ (M : ℕ) (hM : 0 < M) (v : Fin M → Fin n),
      (∀ i : Fin M, edge (v i) (v (cycNext hM i)) = true) →
      1 ≤ ∑ i : Fin M, if wind (v i) then 1 else 0) :
    L ≤ n := by
  by_contra hgt
  push Not at hgt
  have hnot_inj : ¬ Function.Injective u := fun hinj ↦ by
    have := Fintype.card_le_of_injective u hinj
    simp only [Fintype.card_fin] at this; omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
  -- WLOG `a.1 < b.1`.
  wlog hlt : a.1 < b.1 generalizing a b
  · have hlt' : b.1 < a.1 := by
      have : a.1 ≠ b.1 := fun h ↦ hab_ne (Fin.ext h)
      omega
    exact this b a hab_eq.symm hab_ne.symm hlt'
  -- Split `u` into two subcycles: `a → b` (length `M₁ = b - a`) and `b → a` (length `M₂ = L - M₁`).
  let M₁ : ℕ := b.1 - a.1
  let M₂ : ℕ := L - M₁
  have hM₁ : 0 < M₁ := by omega
  have hM₂ : 0 < M₂ := by have := b.2; omega
  let v₁ : Fin M₁ → Fin n := fun i ↦ u ⟨a.1 + i.1, by have := b.2; omega⟩
  let v₂ : Fin M₂ → Fin n := fun i ↦ u ⟨(b.1 + i.1) % L, Nat.mod_lt _ hL⟩
  have hv₁_e : ∀ i : Fin M₁, edge (v₁ i) (v₁ (cycNext hM₁ i)) = true := by
    intro i
    have h1 := hedge ⟨a.1 + i.1, by have := b.2; omega⟩
    by_cases hlast : i.1 + 1 = M₁
    · have hnx₁ : cycNext hM₁ i = ⟨0, hM₁⟩ := by apply Fin.ext; simp [cycNext_val, hlast]
      have hnxL : cycNext hL ⟨a.1 + i.1, by have := b.2; omega⟩ = b := by
        apply Fin.ext; simp only [cycNext_val]
        rw [show a.1 + i.1 + 1 = b.1 by omega, Nat.mod_eq_of_lt b.2]
      rw [hnx₁]; rw [hnxL] at h1
      dsimp only [v₁]
      have ha0 : (⟨a.1 + 0, by have := b.2; omega⟩ : Fin L) = a := by apply Fin.ext; simp
      rwa [ha0, hab_eq]
    · have hlt' : i.1 + 1 < M₁ := by omega
      have hnx₁ : cycNext hM₁ i = ⟨i.1 + 1, hlt'⟩ := by
        apply Fin.ext; simp [cycNext_val, Nat.mod_eq_of_lt hlt']
      have hnxL : cycNext hL ⟨a.1 + i.1, by have := b.2; omega⟩ =
          ⟨a.1 + (i.1 + 1), by have := b.2; omega⟩ := by
        apply Fin.ext; simp only [cycNext_val]
        rw [show a.1 + i.1 + 1 = a.1 + (i.1 + 1) by omega,
          Nat.mod_eq_of_lt (show a.1 + (i.1 + 1) < L by have := b.2; omega)]
      rw [hnx₁]
      dsimp only [v₁]
      rwa [hnxL] at h1
  have hv₂_e : ∀ i : Fin M₂, edge (v₂ i) (v₂ (cycNext hM₂ i)) = true := by
    intro i
    have h1 := hedge ⟨(b.1 + i.1) % L, Nat.mod_lt _ hL⟩
    by_cases hlast : i.1 + 1 = M₂
    · have hnx₂ : cycNext hM₂ i = ⟨0, hM₂⟩ := by apply Fin.ext; simp [cycNext_val, hlast]
      have hnxL : cycNext hL ⟨(b.1 + i.1) % L, Nat.mod_lt _ hL⟩ = a := by
        apply Fin.ext; simp only [cycNext_val, Nat.mod_add_mod]
        rw [show b.1 + i.1 + 1 = a.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
      rw [hnx₂]; rw [hnxL] at h1
      dsimp only [v₂]
      have hb0 : (⟨(b.1 + 0) % L, Nat.mod_lt _ hL⟩ : Fin L) = b := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt b.2]
      rwa [hb0, ← hab_eq]
    · have hlt' : i.1 + 1 < M₂ := by omega
      have hnx₂ : cycNext hM₂ i = ⟨i.1 + 1, hlt'⟩ := by
        apply Fin.ext; simp [cycNext_val, Nat.mod_eq_of_lt hlt']
      have hnxL : cycNext hL ⟨(b.1 + i.1) % L, Nat.mod_lt _ hL⟩ =
          ⟨(b.1 + (i.1 + 1)) % L, Nat.mod_lt _ hL⟩ := by
        apply Fin.ext; simp only [cycNext_val, Nat.mod_add_mod, Nat.add_assoc]
      rw [hnx₂]
      dsimp only [v₂]
      rwa [hnxL] at h1
  have hc1 := hpos_cyc M₁ hM₁ v₁ hv₁_e
  have hc2 := hpos_cyc M₂ hM₂ v₂ hv₂_e
  -- The two subcycles partition `Fin L`, so their winding sums add to `1`, contradicting `≥ 1 + 1`.
  have hpart : (∑ i : Fin M₁, if wind (v₁ i) then 1 else 0) +
      (∑ i : Fin M₂, if wind (v₂ i) then 1 else 0) =
      ∑ i : Fin L, if wind (u i) then 1 else 0 := by
    let e : Fin M₁ ⊕ Fin M₂ ≃ Fin L :=
      { toFun := fun x ↦ match x with
          | Sum.inl i => ⟨a.1 + i.1, by have := b.2; omega⟩
          | Sum.inr i => ⟨(b.1 + i.1) % L, Nat.mod_lt _ hL⟩
        invFun := fun k ↦
          if h : a.1 ≤ k.1 ∧ k.1 < b.1 then Sum.inl ⟨k.1 - a.1, by omega⟩
          else Sum.inr ⟨(k.1 + L - b.1) % L, by
            have hk := k.2; have hb := b.2
            by_cases hkb : k.1 < b.1
            · have : k.1 < a.1 := by omega
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show k.1 + L - b.1 = (k.1 - b.1) + L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]; omega⟩
        left_inv := fun x ↦ by
          cases x with
          | inl i =>
            have hcond : a.1 ≤ a.1 + i.1 ∧ a.1 + i.1 < b.1 := by omega
            simp only [hcond, and_self, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]
            omega
          | inr i =>
            have hnot : ¬ (a.1 ≤ (b.1 + i.1) % L ∧ (b.1 + i.1) % L < b.1) := by
              have hi := i.2; have hb := b.2
              by_cases hltL : b.1 + i.1 < L
              · rw [Nat.mod_eq_of_lt hltL]; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
            have hi := i.2; have hb := b.2
            by_cases hltL : b.1 + i.1 < L
            · rw [Nat.mod_eq_of_lt hltL, show b.1 + i.1 + L - b.1 = i.1 + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hmod : (b.1 + i.1) % L = b.1 + i.1 - L := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod, show b.1 + i.1 - L + L - b.1 = i.1 by omega, Nat.mod_eq_of_lt (by omega)]
        right_inv := fun k ↦ by
          by_cases h : a.1 ≤ k.1 ∧ k.1 < b.1
          · simp only [h, and_self, ↓reduceDIte, Fin.ext_iff]; omega
          · simp only [h, ↓reduceDIte, Fin.ext_iff]
            exact cyc_add_sub_mod hL b k }
    let g : Fin M₁ ⊕ Fin M₂ → ℕ := fun x ↦ match x with
      | Sum.inl i => if wind (v₁ i) then 1 else 0
      | Sum.inr i => if wind (v₂ i) then 1 else 0
    calc (∑ i : Fin M₁, if wind (v₁ i) then 1 else 0) +
          (∑ i : Fin M₂, if wind (v₂ i) then 1 else 0)
        = ∑ x : Fin M₁ ⊕ Fin M₂, g x := (Fintype.sum_sum_type g).symm
      _ = ∑ k : Fin L, if wind (u k) then 1 else 0 :=
          Fintype.sum_equiv e g _ (fun x ↦ by cases x <;> rfl)
  omega

/-- First segment `φ_0` of a `G`-vertex `v` (returning a fallback if empty). -/
@[expose] noncomputable def gHead (v : List HSeg) : HSeg :=
  v.headD ⟨⟨1, 0, 0, by norm_num⟩, 0, 0⟩

theorem gHead_eq_getElem {v : List HSeg} (hv : 0 < v.length) :
    gHead v = v[0]'hv := by
  cases v with
  | nil => simp at hv
  | cons a l => rfl

/-- Construct a well-behaved `H`-compatible convex polygon `Γ` from any directed cycle `u` in `G`
of angular weight `2π`, preserving the exact edge-halfplane set and halfplane cost. -/
theorem polygon_of_wind1_cycle {S S' : Finset (Point 2)} {H : Finset Halfplane} {p : Point 2}
    {k L : ℕ} (hL : 0 < L) {Φ : List HSeg} (hΦ : ∀ φ ∈ Φ, IsValidSeg H p φ)
    (w : Halfplane → ℕ) (u : Fin L → List HSeg)
    (hedge : ∀ i : Fin L, IsGEdge S S' p k Φ (u i) (u (cycNext hL i)))
    (hweight : (∑ i : Fin L, gEdgeWeight p (gHead (u i))) = 2 * Real.pi) :
    ∃ Γ : HCompatiblePolygon H,
      Γ.center = p ∧
      Γ.hpSet = fsetImage (fun i : Fin L ↦ (gHead (u i)).hp) Finset.univ ∧
      IsWellBehaved S S' k Γ ∧
      (∀ i : Fin Γ.r, ⟨Γ.edgeHp i, Γ.verts i, Γ.verts (Γ.next i)⟩ ∈ Φ) ∧
      (∑ i : Fin Γ.r, w (Γ.edgeHp i)) = ∑ i : Fin L, w (gHead (u i)).hp := by
  let φ : Fin L → HSeg := fun i ↦ gHead (u i)
  have hulen : ∀ i : Fin L, (u i).length = k + 1 := fun i ↦ (hedge i).1.1
  have hφ_get0 : ∀ i : Fin L, (u i)[0]'(by rw [hulen i]; omega) = φ i := fun i ↦
    (gHead_eq_getElem (by rw [hulen i]; omega)).symm
  have hφ_mem : ∀ i : Fin L, φ i ∈ Φ := fun i ↦ by
    rw [← hφ_get0 i]; exact (hedge i).1.2.1 _ (List.getElem_mem _)
  have hφ_val : ∀ i : Fin L, IsValidSeg H p (φ i) := fun i ↦ hΦ _ (hφ_mem i)
  have hchain : ∀ i : Fin L, (φ i).right = (φ (cycNext hL i)).left := fun i ↦ by
    have h := (hedge i).2.2.2 (by rw [hulen i]; omega) (by rw [hulen _]; omega)
    rw [hφ_get0 i, hφ_get0 (cycNext hL i)] at h
    exact h.1
  have hturn : ∀ i : Fin L, det2 (φ i).hp.normal (φ (cycNext hL i)).hp.normal < 0 := fun i ↦ by
    have h := (hedge i).2.2.2 (by rw [hulen i]; omega) (by rw [hulen _]; omega)
    rw [hφ_get0 i, hφ_get0 (cycNext hL i)] at h
    exact h.2
  have hL3 : 3 ≤ L := by
    have hlt_pi : ∀ i : Fin L, gEdgeWeight p (φ i) < Real.pi := fun i ↦ by
      have hcw := (hφ_val i).2.2.2.2
      have hne1 : (φ i).left - p ≠ 0 := fun h0 ↦ by rw [h0] at hcw; simp [det2_eq_coords] at hcw
      have hne2 : (φ i).right - p ≠ 0 := fun h0 ↦ by rw [h0] at hcw; simp [det2_eq_coords] at hcw
      exact ((cwAngle_pos_and_lt_pi_iff hne1 hne2).mpr hcw).2
    have hsum_lt : (∑ i : Fin L, gEdgeWeight p (φ i)) < (L : ℝ) * Real.pi := by
      calc (∑ i : Fin L, gEdgeWeight p (φ i))
          < ∑ _i : Fin L, Real.pi :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun i _ ↦ hlt_pi i
        _ = (L : ℝ) * Real.pi := by simp
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2lt : (2 : ℝ) < (L : ℝ) := by nlinarith
    have h2lt' : 2 < L := by exact_mod_cast h2lt
    omega
  have hshift : ∀ (j : ℕ) (hj : j < k + 1) (i : Fin L),
      (u i)[j]'(by rw [hulen i]; exact hj) = φ ⟨(i.1 + j) % L, Nat.mod_lt _ hL⟩ := by
    intro j
    induction j with
    | zero =>
      intro _ i
      rw [hφ_get0 i]
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
    | succ j ih =>
      intro hj i
      have htail := (hedge i).2.2.1
      have hj_tail : j < (u i).tail.length := by simp [hulen i]; omega
      have hj_drop : j < (u (cycNext hL i)).dropLast.length := by simp [hulen _]; omega
      have hget_eq : (u i)[j + 1]'(by rw [hulen i]; exact hj) =
          (u (cycNext hL i))[j]'(by rw [hulen _]; omega) := by
        calc (u i)[j + 1]'(by rw [hulen i]; exact hj)
            = (u i).tail[j]'hj_tail := (List.getElem_tail _).symm
          _ = (u (cycNext hL i)).dropLast[j]'hj_drop := by
              simp only [htail]
          _ = (u (cycNext hL i))[j]'(by rw [hulen _]; omega) := List.getElem_dropLast _
      rw [hget_eq, ih (by omega) (cycNext hL i)]
      congr 1; apply Fin.ext
      simp only [cycNext_val, Nat.mod_add_mod, Nat.add_assoc]
      rw [Nat.add_comm 1 j]
  let Γ : HCompatiblePolygon H :=
    { r := L
      hr := hL3
      edgeHp := fun i ↦ (φ i).hp
      verts := fun i ↦ (φ i).left
      center := p
      mem_H := fun i ↦ (hφ_val i).1
      center_neg := fun i ↦ (hφ_val i).2.1
      eval_left := fun i ↦ (hφ_val i).2.2.1
      eval_right := fun i ↦ by rw [← hchain i]; exact (hφ_val i).2.2.2.1
      cw_edge := fun i ↦ by rw [← hchain i]; exact (hφ_val i).2.2.2.2
      cw_turn := hturn
      wind_sum := by
        calc (∑ i : Fin L, cwAngle ((φ i).left - p) ((φ (cycNext hL i)).left - p))
            = ∑ i : Fin L, gEdgeWeight p (φ i) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [← hchain i]; rfl
          _ = 2 * Real.pi := hweight }
  refine ⟨Γ, rfl, rfl, ⟨?_, ?_⟩, fun i ↦ ?_, rfl⟩
  · intro s hs hsInt
    have hsReg : s ∈ Γ.region := by
      rw [HCompatiblePolygon.mem_interior_iff] at hsInt
      rw [HCompatiblePolygon.mem_region_iff]
      exact fun i ↦ (hsInt i).le
    rw [Γ.region_eq_union_tri, Set.mem_iUnion] at hsReg
    obtain ⟨i, htri⟩ := hsReg
    have htri' : s ∈ closedTri p (φ i).left (φ i).right := by
      simpa only [Γ, HCompatiblePolygon.next_eq_cycNext, hchain i] using htri
    have hseg : s ∈ closedSeg (φ i).left (φ i).right :=
      (hedge i).1.2.2.2.1 (φ i) (by rw [← hφ_get0 i]; exact List.getElem_mem _) s hs htri'
    obtain ⟨t, _, _, rfl⟩ := hseg
    have hev0 : (φ i).hp.eval ((1 - t) • (φ i).left + t • (φ i).right) = 0 := by
      rw [Halfplane.eval_convexComb, (hφ_val i).2.2.1, (hφ_val i).2.2.2.1]
      ring
    have hneg : (φ i).hp.eval ((1 - t) • (φ i).left + t • (φ i).right) < 0 := by
      rw [HCompatiblePolygon.mem_interior_iff] at hsInt
      exact hsInt i
    linarith
  · intro start
    have hset : fsetImage (fun j : Fin (k + 1) ↦
          Γ.edgeHp ⟨(start.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) Finset.univ =
        toFset ((u start).map HSeg.hp) := by
      ext K
      simp only [mem_fsetImage, Finset.mem_univ, true_and, mem_toFset, List.mem_map]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨(u start)[j.1]'(by rw [hulen start]; exact j.2), List.getElem_mem _, ?_⟩
        rw [hshift j.1 j.2 start]
      · rintro ⟨ψ, hψ, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hψ
        have hj' : j < k + 1 := by simpa [hulen start] using hj
        refine ⟨⟨j, hj'⟩, ?_⟩
        rw [hshift j hj' start]
    rw [hset]
    exact (hedge start).1.2.2.2.2
  · change ⟨(φ i).hp, (φ i).left, (φ (cycNext hL i)).left⟩ ∈ Φ
    rw [← hchain i]
    exact hφ_mem i

/-- **Lemma 3.5 (`\label{lem-shortcycle}`, `main.tex:651-697`)** with cost preservation:
given valid segments `Φ` for `H` and interior point `p`, there exists a well-behaved
`H`-compatible convex polygon `Γ` with `Γ.center = p`, all edges in `Φ`, and total halfplane cost
`c` iff there exists a directed cycle in `G` of angular weight `2π` (equivalently winding count
`1`) and total cost `c`. -/
theorem lem_shortcycle {S S' : Finset (Point 2)} {H : Finset Halfplane} {p : Point 2} {k c : ℕ}
    {Φ : List HSeg} (hΦ : ∀ φ ∈ Φ, IsValidSeg H p φ) (w : Halfplane → ℕ) :
    (∃ Γ : HCompatiblePolygon H,
      Γ.center = p ∧
      IsWellBehaved S S' k Γ ∧
      (∀ i : Fin Γ.r, ⟨Γ.edgeHp i, Γ.verts i, Γ.verts (Γ.next i)⟩ ∈ Φ) ∧
      (∑ i : Fin Γ.r, w (Γ.edgeHp i)) = c) ↔
    (∃ (L : ℕ) (hL : 0 < L) (u : Fin L → List HSeg),
      (∀ i : Fin L, IsGEdge S S' p k Φ (u i) (u (cycNext hL i))) ∧
      (∑ i : Fin L, gEdgeWeight p (gHead (u i))) = 2 * Real.pi ∧
      (∑ i : Fin L, w (gHead (u i)).hp) = c) := by
  constructor
  · rintro ⟨Γ, hp, hwb, hmemΦ, hcost⟩
    subst hp
    let seg : Fin Γ.r → HSeg := fun i ↦ ⟨Γ.edgeHp i, Γ.verts i, Γ.verts (Γ.next i)⟩
    let u : Fin Γ.r → List HSeg := fun i ↦
      (List.finRange (k + 1)).map fun j ↦ seg ⟨(i.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
    have hulen : ∀ i : Fin Γ.r, (u i).length = k + 1 := fun i ↦ by
      simp [u]
    have hu_get : ∀ (i : Fin Γ.r) (j : ℕ) (hj : j < (u i).length),
        (u i)[j]'hj = seg ⟨(i.1 + j) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ := fun i j hj ↦ by
      have hj' : j < k + 1 := by simpa [hulen i] using hj
      simp [u]
    have hu_head : ∀ i : Fin Γ.r, gHead (u i) = seg i := fun i ↦ by
      rw [gHead_eq_getElem (by rw [hulen i]; omega), hu_get i 0]
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
    have hu_vert : ∀ i : Fin Γ.r, IsGVertex S S' Γ.center k Φ (u i) := by
      intro i
      refine ⟨hulen i, ?_, ?_, ?_, ?_⟩
      · intro φ hφ
        simp only [u, List.mem_map, List.mem_finRange, true_and] at hφ
        obtain ⟨j, rfl⟩ := hφ
        exact hmemΦ _
      · intro j hj
        have hj' : j + 1 < k + 1 := by simpa [hulen i] using hj
        rw [hu_get i j (by omega), hu_get i (j + 1) hj]
        let idx : Fin Γ.r := ⟨(i.1 + j) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
        have hnx : Γ.next idx = ⟨(i.1 + (j + 1)) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ := by
          apply Fin.ext
          simp [HCompatiblePolygon.next_eq_cycNext, cycNext_val, idx, Nat.mod_add_mod,
            Nat.add_assoc]
        rw [← hnx]
        exact ⟨rfl, Γ.cw_turn idx⟩
      · intro φ hφ s hs htri
        simp only [u, List.mem_map, List.mem_finRange, true_and] at hφ
        obtain ⟨j, rfl⟩ := hφ
        obtain ⟨α, β, hα, hβ, hab, hs_eq⟩ := htri
        rcases eq_or_lt_of_le hab with heq1 | hlt1
        · refine ⟨β, hβ, by linarith, ?_⟩
          rw [hs_eq]
          have h0 : 1 - α - β = 0 := by linarith
          have ha : α = 1 - β := by linarith
          rw [h0, zero_smul, zero_add, ha]
        · exfalso
          refine hwb.1 s hs ?_
          rw [HCompatiblePolygon.mem_interior_iff]
          intro m
          have hev : (Γ.edgeHp m).eval s =
              (1 - α - β) * (Γ.edgeHp m).eval Γ.center +
              α * (Γ.edgeHp m).eval (Γ.verts ⟨(i.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) +
              β * (Γ.edgeHp m).eval
                (Γ.verts (Γ.next ⟨(i.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)) := by
            rw [hs_eq]
            simp only [Halfplane.eval_eq_linear, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hev]
          have h1 := Γ.center_neg m
          have h2 := Γ.eval_vert_nonpos m ⟨(i.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
          have h3 := Γ.eval_vert_nonpos m (Γ.next ⟨(i.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)
          nlinarith
      · have hset : toFset ((u i).map HSeg.hp) =
            fsetImage (fun j : Fin (k + 1) ↦
              Γ.edgeHp ⟨(i.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) Finset.univ := by
          ext K
          simp only [mem_toFset, List.mem_map, u, List.mem_finRange, true_and, mem_fsetImage,
            Finset.mem_univ]
          constructor
          · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
          · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩
        rw [hset]
        exact hwb.2 i
    refine ⟨Γ.r, Γ.r_pos, u, fun i ↦ ?_, ?_, ?_⟩
    · refine ⟨hu_vert i, hu_vert (cycNext Γ.r_pos i), ?_, fun hu hv ↦ ?_⟩
      · refine List.ext_getElem ?_ fun j hj1 hj2 ↦ ?_
        · simp [hulen]
        · have hj' : j < k := by simp [hulen] at hj1; omega
          rw [List.getElem_tail, List.getElem_dropLast, hu_get i (j + 1),
            hu_get (cycNext Γ.r_pos i) j]
          congr 1; apply Fin.ext
          simp only [cycNext_val, Nat.mod_add_mod, Nat.add_assoc]
          rw [Nat.add_comm 1 j]
      · rw [hu_get i 0 hu, hu_get (cycNext Γ.r_pos i) 0 hv]
        have h0 : (⟨(i.1 + 0) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = i := by
          apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
        have h1 : (⟨((cycNext Γ.r_pos i).1 + 0) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) =
            Γ.next i := by
          apply Fin.ext; simp [HCompatiblePolygon.next_eq_cycNext, cycNext_val]
        rw [h0, h1]
        exact ⟨rfl, Γ.cw_turn i⟩
    · calc (∑ i : Fin Γ.r, gEdgeWeight Γ.center (gHead (u i)))
          = ∑ i : Fin Γ.r, cwAngle (Γ.verts i - Γ.center) (Γ.verts (Γ.next i) - Γ.center) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hu_head i]; rfl
        _ = 2 * Real.pi := Γ.wind_sum
    · calc (∑ i : Fin Γ.r, w (gHead (u i)).hp)
          = ∑ i : Fin Γ.r, w (Γ.edgeHp i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hu_head i]
        _ = c := hcost
  · rintro ⟨L, hL, u, hedge, hweight, hcost⟩
    obtain ⟨Γ, hp, _, hwb, hmemΦ, hcw⟩ := polygon_of_wind1_cycle hL hΦ w u hedge hweight
    exact ⟨Γ, hp, hwb, hmemΦ, hcw.trans hcost⟩

/-! ### Step-Counted Construction of `G` Vertex List (`O(|Φ|^{k+1})`) -/

/-- All `(m)`-tuples of elements from `Φ` built in `TimeM ℕ`. -/
def timeRawTuples {α : Type} (Φ : List α) : ℕ → TimeM ℕ (List (List α))
  | 0 => pure [[]]
  | m + 1 => do
    let prev ← timeRawTuples Φ m
    timeFoldl (fun acc φ ↦
      timeFoldl (fun acc₂ t ↦ tickRet ((φ :: t) :: acc₂)) acc prev) [] Φ

theorem timeRawTuples_spec {α : Type} (Φ : List α) (m : ℕ) :
    (∀ v, v ∈ (timeRawTuples Φ m).ret ↔ v.length = m ∧ ∀ x ∈ v, x ∈ Φ) ∧
    (timeRawTuples Φ m).ret.length ≤ Φ.length ^ m ∧
    (timeRawTuples Φ m).time ≤ 3 * (Φ.length + 1) ^ (m + 1) := by
  induction m with
  | zero =>
    refine ⟨fun v ↦ ?_, by simp [timeRawTuples], by simp [timeRawTuples]⟩
    simp only [timeRawTuples, TimeM.ret_pure, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h ↦ by cases h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ m ih =>
    have hinner : ∀ (φ : α) (ls : List (List α)) (acc : List (List α)),
        let res := ls.foldl (fun acc₂ t ↦ (φ :: t) :: acc₂) acc
        (∀ v, v ∈ res ↔ v ∈ acc ∨ ∃ t ∈ ls, v = φ :: t) ∧
        res.length = acc.length + ls.length := by
      intro φ ls
      induction ls with
      | nil => intro acc; exact ⟨fun v ↦ by simp, by simp⟩
      | cons t rest ih' =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        have hs := ih' ((φ :: t) :: acc)
        refine ⟨fun v ↦ ?_, by have hlen := hs.2; rw [List.length_cons] at hlen; omega⟩
        rw [hs.1]
        simp only [List.mem_cons]
        constructor
        · rintro ((rfl | ha) | ⟨t', ht', rfl⟩)
          · exact Or.inr ⟨t, Or.inl rfl, rfl⟩
          · exact Or.inl ha
          · exact Or.inr ⟨t', Or.inr ht', rfl⟩
        · rintro (ha | ⟨t', rfl | hr, rfl⟩)
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨t', hr, rfl⟩
    have houter : ∀ (lΦ : List α) (prev : List (List α)) (acc : List (List α)),
        let res := lΦ.foldl (fun a φ ↦ prev.foldl (fun a₂ t ↦ (φ :: t) :: a₂) a) acc
        (∀ v, v ∈ res ↔ v ∈ acc ∨ ∃ φ ∈ lΦ, ∃ t ∈ prev, v = φ :: t) ∧
        res.length = acc.length + lΦ.length * prev.length := by
      intro lΦ prev
      induction lΦ with
      | nil => intro acc; exact ⟨fun v ↦ by simp, by simp⟩
      | cons φ rest ih' =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        have h1 := hinner φ prev acc
        have h2 := ih' (prev.foldl (fun a₂ t ↦ (φ :: t) :: a₂) acc)
        refine ⟨fun v ↦ ?_, ?_⟩
        · rw [h2.1, h1.1]
          simp only [List.mem_cons]
          constructor
          · rintro ((ha | ⟨t, ht, rfl⟩) | ⟨φ', hφ', t, ht, rfl⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨φ, Or.inl rfl, t, ht, rfl⟩
            · exact Or.inr ⟨φ', Or.inr hφ', t, ht, rfl⟩
          · rintro (ha | ⟨φ', rfl | hr, t, ht, rfl⟩)
            · exact Or.inl (Or.inl ha)
            · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
            · exact Or.inr ⟨φ', hr, t, ht, rfl⟩
        · have hl1 := h1.2; have hl2 := h2.2
          have hmul : (rest.length + 1) * prev.length =
              rest.length * prev.length + prev.length := by ring
          omega
    have hret : (timeRawTuples Φ (m + 1)).ret =
        Φ.foldl (fun a φ ↦ (timeRawTuples Φ m).ret.foldl (fun a₂ t ↦ (φ :: t) :: a₂) a) [] := by
      simp only [timeRawTuples, TimeM.ret_bind, ret_timeFoldl]
      congr 1; funext a φ; congr 1; funext a₂ t; simp
    have h := houter Φ (timeRawTuples Φ m).ret []
    rw [hret]
    refine ⟨fun v ↦ ?_, ?_, ?_⟩
    · rw [h.1]
      simp only [List.not_mem_nil, false_or]
      constructor
      · rintro ⟨φ, hφ, t, ht, rfl⟩
        obtain ⟨hlen, hall⟩ := (ih.1 t).mp ht
        refine ⟨by simp [hlen], fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hφ
        · exact hall x hxt
      · rintro ⟨hlen, hall⟩
        cases v with
        | nil => simp at hlen
        | cons φ t =>
          refine ⟨φ, hall φ (List.mem_cons_self ..), t, (ih.1 t).mpr ⟨by simp at hlen; omega,
            fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)⟩, rfl⟩
    · rw [h.2, List.length_nil, zero_add, pow_succ']
      exact Nat.mul_le_mul_left Φ.length ih.2.1
    · simp only [timeRawTuples, TimeM.time_bind]
      have ht1 := ih.2.2
      have hlen_prev := ih.2.1
      have ht2 : (timeFoldl (fun acc φ ↦
          timeFoldl (fun acc₂ t ↦ tickRet ((φ :: t) :: acc₂)) acc (timeRawTuples Φ m).ret)
          [] Φ).time ≤ Φ.length * (2 * Φ.length ^ m + 1) := by
        refine time_timeFoldl_le _ [] Φ (2 * Φ.length ^ m) fun acc φ _ ↦ ?_
        refine (time_timeFoldl_le _ acc _ 1 fun _ _ _ ↦ by simp).trans ?_
        omega
      have hpow_le : Φ.length ^ m ≤ (Φ.length + 1) ^ m := Nat.pow_le_pow_left (by omega) m
      have h1 : 1 ≤ (Φ.length + 1) ^ m := Nat.one_le_pow m _ (by omega)
      have hstep : 3 * (Φ.length + 1) ^ (m + 1) + Φ.length * (2 * Φ.length ^ m + 1) ≤
          3 * (Φ.length + 1) ^ (m + 2) := by
        have hmul : (Φ.length + 1) ^ (m + 2) = (Φ.length + 1) * (Φ.length + 1) ^ (m + 1) := by
          rw [pow_succ']
        have hmul1 : (Φ.length + 1) ^ (m + 1) = (Φ.length + 1) * (Φ.length + 1) ^ m := by
          rw [pow_succ']
        have hle1 : Φ.length * (2 * Φ.length ^ m + 1) ≤
            Φ.length * (3 * (Φ.length + 1) ^ m) := Nat.mul_le_mul_left _ (by omega)
        have hle2 : 3 * (Φ.length + 1) ^ (m + 1) + Φ.length * (3 * (Φ.length + 1) ^ m) ≤
            3 * ((Φ.length + 1) * (Φ.length + 1) ^ (m + 1)) := by
          rw [hmul1]
          nlinarith
        omega
      change _ ≤ 3 * (Φ.length + 1) ^ (m + 2)
      omega

/-- Filter `timeRawTuples Φ (k + 1)` to valid vertices of `G(S, S', p, k, Φ)`. -/
noncomputable def timeBuildGVertices (S S' : List (Point 2)) (p : Point 2) (k : ℕ)
    (Φ : List HSeg) : TimeM ℕ (List (List HSeg)) := do
  let raw ← timeRawTuples Φ (k + 1)
  timeFilter (fun v ↦ by
    classical
    exact tickRet (decide (IsGVertex (toFset S) (toFset S') p k Φ v))) raw

theorem timeBuildGVertices_spec (S S' : List (Point 2)) (p : Point 2) (k : ℕ) (Φ : List HSeg) :
    (∀ v, v ∈ (timeBuildGVertices S S' p k Φ).ret ↔ IsGVertex (toFset S) (toFset S') p k Φ v) ∧
    (timeBuildGVertices S S' p k Φ).ret.length ≤ Φ.length ^ (k + 1) ∧
    (timeBuildGVertices S S' p k Φ).time ≤ 5 * (Φ.length + 1) ^ (k + 2) := by
  classical
  have hraw := timeRawTuples_spec Φ (k + 1)
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · simp only [timeBuildGVertices, TimeM.ret_bind, ret_timeFilter, List.mem_filter, ret_tickRet,
      decide_eq_true_eq, hraw.1]
    constructor
    · exact And.right
    · intro hv; exact ⟨⟨hv.1, hv.2.1⟩, hv⟩
  · simp only [timeBuildGVertices, TimeM.ret_bind, ret_timeFilter]
    exact (List.length_filter_le _ _).trans hraw.2.1
  · simp only [timeBuildGVertices, TimeM.time_bind]
    have hfilt := time_timeFilter_le (fun v : List HSeg ↦
      tickRet (decide (IsGVertex (toFset S) (toFset S') p k Φ v)))
      (timeRawTuples Φ (k + 1)).ret 1 (fun _ _ ↦ by simp)
    have h1 : (timeRawTuples Φ (k + 1)).ret.length ≤ (Φ.length + 1) ^ (k + 2) := by
      have ha : Φ.length ^ (k + 1) ≤ (Φ.length + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
      have hb : (Φ.length + 1) ^ (k + 1) ≤ (Φ.length + 1) ^ (k + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 : (timeRawTuples Φ (k + 1)).time ≤ 3 * (Φ.length + 1) ^ (k + 2) := hraw.2.2
    omega

end Papers.arxiv_2305_03985

