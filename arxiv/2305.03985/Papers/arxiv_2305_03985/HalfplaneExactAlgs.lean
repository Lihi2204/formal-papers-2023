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

public import Papers.arxiv_2305_03985.HalfplaneExact
public import Papers.arxiv_2305_03985.HalfplaneHelly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Part d): Exact Halfplane Algorithms (`n^{O(k)}`, `n^{O(opt)}`, and Min-Size Cover)

This module wires together `HalfplaneHelly`, `HalfplanePolygonConverse`, `HalfplaneCycleDP`, and
`HalfplaneExact` (Lemma 3.5) to deliver the exact algorithms of Section 3.1 (`main.tex:700-703`)
and the polynomial-time minimum-size halfplane set cover subroutine used in Section 3.2
(`main.tex:727-728`):

* `dummyDelta`, `timeAllInterPts`, `timeCandidateCenters`: disjoint bounding dummy halfplanes
  avoiding `S ∪ S'` and `H`, and the `O(|H|^6)` candidate polygon interior centroids.
* `timeCheckSizeLe3Valid`: exact minimum-size check over subsets of size `≤ 3` (covering Helly's
  `⋃ Z = ℝ²` case from Fact 3.3).
* `timeSolveFixedCenter`, `timeSolveRegular`: shortest wind-1 cycle solver minimizing real
  halfplane count over all candidate centers.
* `halfplaneExactDecisionAlg`: `n^{O(k)}`-time exact decision algorithm (`main.tex:701`), which
  simultaneously minimizes solution cardinality among valid solutions with `memb S' Z ≤ k`.
* `halfplaneMinSizeCoverAlg`: `n^{O(1)}`-time exact minimum-size halfplane set cover algorithm
  (`main.tex:727-728`), obtained directly as `halfplaneExactDecisionAlg S [] H 0`.
* `halfplaneExactAlg`: `n^{O(opt)}`-time exact generalized MMGSC algorithm (`main.tex:702`).
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### Disjoint Dummy Bounding Box Parameter -/

/-- Radius `Δ > 0` strictly exceeding all coordinates of `S ∪ S'` and all `|K.c|` for `K ∈ H`,
ensuring `dummyHalfplanes Δ` both avoid `S ∪ S'` and are disjoint from `H`. -/
noncomputable def dummyDelta (S S' : List (Point 2)) (H : List Halfplane) : ℝ :=
  boundingDelta (toFset S) (toFset S') + H.foldl (fun m K ↦ max m (|K.c| + 1)) 1

private theorem foldl_max_ge_init (H : List Halfplane) (m₀ : ℝ) :
    m₀ ≤ H.foldl (fun m K ↦ max m (|K.c| + 1)) m₀ := by
  induction H generalizing m₀ with
  | nil => exact le_rfl
  | cons K rest ih =>
    simp only [List.foldl_cons]
    exact (le_max_left m₀ _).trans (ih _)

private theorem foldl_max_ge_mem (H : List Halfplane) (m₀ : ℝ) {K : Halfplane} (hK : K ∈ H) :
    |K.c| + 1 ≤ H.foldl (fun m J ↦ max m (|J.c| + 1)) m₀ := by
  induction H generalizing m₀ with
  | nil => cases hK
  | cons J rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hK with rfl | hrest
    · exact (le_max_right m₀ _).trans (foldl_max_ge_init rest _)
    · exact ih _ hrest

theorem dummyDelta_pos (S S' : List (Point 2)) (H : List Halfplane) :
    0 < dummyDelta S S' H := by
  have h1 := boundingDelta_pos (toFset S) (toFset S')
  have h2 := foldl_max_ge_init H 1
  dsimp only [dummyDelta]; linarith

theorem dummyDelta_bounds (S S' : List (Point 2)) (H : List Halfplane) :
    ∀ p, p ∈ toFset S ∨ p ∈ toFset S' →
      |p 0| < dummyDelta S S' H ∧ |p 1| < dummyDelta S S' H := by
  intro p hp
  have hb := abs_lt_boundingDelta hp
  have h2 := foldl_max_ge_init H 1
  dsimp only [dummyDelta]
  exact ⟨by linarith, by linarith⟩

theorem dummyHalfplanes_disjoint_H (S S' : List (Point 2)) (H : List Halfplane) :
    ∀ d ∈ dummyHalfplanes (dummyDelta S S' H), d ∉ toFset H := by
  intro d hd hdH
  have hK := foldl_max_ge_mem H 1 (mem_toFset.mp hdH)
  have h1 := boundingDelta_pos (toFset S) (toFset S')
  have hdc : d.c = -dummyDelta S S' H := dummyHalfplanes_c_eq hd
  have habs : -|d.c| ≤ d.c := neg_abs_le d.c
  dsimp only [dummyDelta] at hdc
  linarith

/-! ### Candidate Center Points (`O(|H|^6)`) -/

/-- Collect all pairwise line intersection points of `H` in `O(|H|^2)` time. -/
noncomputable def timeAllInterPts (H : List Halfplane) : TimeM ℕ (List (Point 2)) :=
  timeFoldl (fun acc K ↦ do
    let pts ← timeLineInterPts K H
    timeFoldl (fun a q ↦ tickRet (q :: a)) acc pts) [] H

theorem timeAllInterPts_spec (H : List Halfplane) :
    (∀ K ∈ H, ∀ J ∈ H, det2 K.normal J.normal ≠ 0 →
      hpIntersect K J ∈ (timeAllInterPts H).ret) ∧
    (timeAllInterPts H).ret.length ≤ H.length ^ 2 ∧
    (timeAllInterPts H).time ≤ 5 * (H.length + 1) ^ 2 := by
  have hinner : ∀ (pts acc : List (Point 2)),
      let res := pts.foldl (fun a q ↦ q :: a) acc
      (∀ q ∈ acc, q ∈ res) ∧
      (∀ q ∈ pts, q ∈ res) ∧
      res.length = acc.length + pts.length := by
    intro pts
    induction pts with
    | nil => intro acc; exact ⟨fun _ h ↦ h, (fun _ h ↦ by cases h), by simp⟩
    | cons q rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hs := ih (q :: acc)
      refine ⟨fun x hx ↦ hs.1 x (List.mem_cons_of_mem _ hx), fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hr
        · exact hs.1 x (List.mem_cons_self ..)
        · exact hs.2.1 x hr
      · have hlen := hs.2.2; rw [List.length_cons] at hlen; omega
  have houter : ∀ (ls : List Halfplane) (acc : List (Point 2)),
      let res := ls.foldl (fun a K ↦ (timeLineInterPts K H).ret.foldl (fun a₂ q ↦ q :: a₂) a) acc
      (∀ q ∈ acc, q ∈ res) ∧
      (∀ K ∈ ls, ∀ J ∈ H, det2 K.normal J.normal ≠ 0 → hpIntersect K J ∈ res) ∧
      res.length ≤ acc.length + ls.length * H.length := by
    intro ls
    induction ls with
    | nil => intro acc; exact ⟨fun _ h ↦ h, (fun _ h ↦ by cases h), by simp⟩
    | cons K rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hpts := timeLineInterPts_spec K H
      have hin := hinner (timeLineInterPts K H).ret acc
      have hres := ih ((timeLineInterPts K H).ret.foldl (fun a₂ q ↦ q :: a₂) acc)
      refine ⟨fun q hq ↦ hres.1 q (hin.1 q hq), fun K' hK' J hJ hne ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hK' with rfl | hr
        · exact hres.1 _ (hin.2.1 _ (hpts.2.1 J hJ hne))
        · exact hres.2.1 K' hr J hJ hne
      · have h1 := hres.2.2; have h2 := hin.2.2; have h3 := hpts.2.2.1
        have hmul : (rest.length + 1) * H.length = rest.length * H.length + H.length := by ring
        omega
  have hret : (timeAllInterPts H).ret =
      H.foldl (fun a K ↦ (timeLineInterPts K H).ret.foldl (fun a₂ q ↦ q :: a₂) a) [] := by
    unfold timeAllInterPts
    simp only [ret_timeFoldl]
    congr 1; funext acc K
    simp only [TimeM.ret_bind, ret_timeFoldl]
    congr 1; funext a q; simp
  have h := houter H []
  rw [hret]
  refine ⟨h.2.1, ?_, ?_⟩
  · have h1 := h.2.2
    simp only [List.length_nil, zero_add] at h1
    have hsq : H.length ^ 2 = H.length * H.length := by ring
    omega
  · unfold timeAllInterPts
    refine (time_timeFoldl_le _ [] H (4 * H.length) fun acc K _ ↦ ?_).trans ?_
    · simp only [TimeM.time_bind]
      have h1 := (timeLineInterPts_spec K H).2.2.2
      have hlen := (timeLineInterPts_spec K H).2.2.1
      have h2 := time_timeFoldl_le (fun a (q : Point 2) ↦ tickRet (q :: a)) acc
        (timeLineInterPts K H).ret 1 (fun _ _ _ ↦ by simp)
      omega
    · have hL : H.length * (4 * H.length + 1) = 4 * H.length ^ 2 + H.length := by ring
      have hR : 5 * (H.length + 1) ^ 2 = 5 * H.length ^ 2 + 10 * H.length + 5 := by ring
      omega

/-- Candidate interior centroids `(1/3)•a + (1/3)•b + (1/3)•c` of all triples of boundary
line intersections of `H`, constructed in `O(|H|^6)` time. -/
noncomputable def timeCandidateCenters (H : List Halfplane) : TimeM ℕ (List (Point 2)) := do
  let pts ← timeAllInterPts H
  let triples ← timeRawTuples pts 3
  timeMap (fun t ↦ match t with
    | [a, b, c] => tickRet ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c)
    | _ => tickRet (0 : Point 2)) triples

theorem timeCandidateCenters_spec (H : List Halfplane) :
    (∀ a b c : Point 2,
      a ∈ (timeAllInterPts H).ret → b ∈ (timeAllInterPts H).ret → c ∈ (timeAllInterPts H).ret →
      (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c ∈ (timeCandidateCenters H).ret) ∧
    (timeCandidateCenters H).ret.length ≤ H.length ^ 6 ∧
    (timeCandidateCenters H).time ≤ 15 * (H.length + 1) ^ 8 := by
  have hpts := timeAllInterPts_spec H
  have htrip := timeRawTuples_spec (timeAllInterPts H).ret 3
  let f : List (Point 2) → Point 2 := fun t ↦ match t with
    | [a, b, c] => (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    | _ => 0
  have hret :
      (timeCandidateCenters H).ret = (timeRawTuples (timeAllInterPts H).ret 3).ret.map f := by
    simp only [timeCandidateCenters, TimeM.ret_bind, ret_timeMap]
    congr 1; funext t
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [f, ret_tickRet]
  refine ⟨fun a b c ha hb hc ↦ ?_, ?_, ?_⟩
  · rw [hret, List.mem_map]
    refine ⟨[a, b, c], (htrip.1 [a, b, c]).mpr ⟨rfl, fun x hx ↦ ?_⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hret, List.length_map]
    have h1 := htrip.2.1
    have h2 : (timeAllInterPts H).ret.length ^ 3 ≤ (H.length ^ 2) ^ 3 :=
      Nat.pow_le_pow_left hpts.2.1 3
    have h3 : (H.length ^ 2) ^ 3 = H.length ^ 6 := by ring
    omega
  · simp only [timeCandidateCenters, TimeM.time_bind]
    have h1 := hpts.2.2
    have h2 : (timeRawTuples (timeAllInterPts H).ret 3).time ≤
        3 * ((timeAllInterPts H).ret.length + 1) ^ 4 := htrip.2.2
    have h3 : (timeMap (fun t : List (Point 2) ↦ match t with
        | [a, b, c] => tickRet ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c)
        | _ => tickRet (0 : Point 2))
        (timeRawTuples (timeAllInterPts H).ret 3).ret).time ≤
        2 * (timeRawTuples (timeAllInterPts H).ret 3).ret.length := by
      refine (time_timeMap_le _ _ 1 fun t _ ↦ ?_).trans (by omega)
      rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp
    have hp1 : (timeAllInterPts H).ret.length + 1 ≤ (H.length + 1) ^ 2 := by
      have := hpts.2.1
      have hsq : (H.length + 1) ^ 2 = H.length ^ 2 + 2 * H.length + 1 := by ring
      omega
    have hp4 : ((timeAllInterPts H).ret.length + 1) ^ 4 ≤ (H.length + 1) ^ 8 := by
      calc ((timeAllInterPts H).ret.length + 1) ^ 4
          ≤ ((H.length + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left hp1 4
        _ = (H.length + 1) ^ 8 := by ring
    have hlen_trip : (timeRawTuples (timeAllInterPts H).ret 3).ret.length ≤ (H.length + 1) ^ 8 := by
      calc (timeRawTuples (timeAllInterPts H).ret 3).ret.length
          ≤ (timeAllInterPts H).ret.length ^ 3 := htrip.2.1
        _ ≤ (H.length ^ 2) ^ 3 := Nat.pow_le_pow_left hpts.2.1 3
        _ ≤ ((H.length + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) 2) 3
        _ = (H.length + 1) ^ 6 := by ring
        _ ≤ (H.length + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq_le : (H.length + 1) ^ 2 ≤ (H.length + 1) ^ 8 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-! ### Exact Check Over Subsets of Size `≤ 3` (Helly Case of Fact 3.3) -/

/-- Check all `m`-tuples from `H` for validity `(IsSetCover S ∧ memb S' ≤ k)`, returning the
first valid tuple found. -/
noncomputable def timeFindValidTuple (S S' : List (Point 2)) (H : List Halfplane) (k m : ℕ) :
    TimeM ℕ (Option (List Halfplane)) := do
  let tuples ← timeRawTuples H m
  timeFoldl (fun acc Z ↦ by
    classical
    exact match acc with
    | some _ => tickRet acc
    | none =>
      if IsSetCover (toFset S) (toFset Z) ∧ memb (toFset S') (toFset Z) ≤ k then
        tickRet (some Z)
      else tickRet none) none tuples

theorem timeFindValidTuple_spec (S S' : List (Point 2)) (H : List Halfplane) (k m : ℕ) :
    (∀ Z, (timeFindValidTuple S S' H k m).ret = some Z →
      Z.length = m ∧ toFset Z ⊆ toFset H ∧
      IsSetCover (toFset S) (toFset Z) ∧ memb (toFset S') (toFset Z) ≤ k) ∧
    ((∃ Z : List Halfplane, Z.length = m ∧ (∀ K ∈ Z, K ∈ H) ∧
      IsSetCover (toFset S) (toFset Z) ∧ memb (toFset S') (toFset Z) ≤ k) →
      (timeFindValidTuple S S' H k m).ret.isSome = true) ∧
    (timeFindValidTuple S S' H k m).time ≤ 5 * (H.length + 1) ^ (m + 1) := by
  classical
  have hraw := timeRawTuples_spec H m
  let step : Option (List Halfplane) → List Halfplane → Option (List Halfplane) := fun acc Z ↦
    match acc with
    | some _ => acc
    | none =>
      if IsSetCover (toFset S) (toFset Z) ∧ memb (toFset S') (toFset Z) ≤ k then some Z else none
  have hfold : ∀ (ls : List (List Halfplane)) (acc : Option (List Halfplane)),
      (∀ Z, acc = some Z →
        Z.length = m ∧ toFset Z ⊆ toFset H ∧
        IsSetCover (toFset S) (toFset Z) ∧ memb (toFset S') (toFset Z) ≤ k) →
      (∀ Z ∈ ls, Z.length = m ∧ ∀ K ∈ Z, K ∈ H) →
      let res := ls.foldl step acc
      (∀ Z, res = some Z →
        Z.length = m ∧ toFset Z ⊆ toFset H ∧
        IsSetCover (toFset S) (toFset Z) ∧ memb (toFset S') (toFset Z) ≤ k) ∧
      (acc.isSome = true → res.isSome = true) ∧
      ((∃ Z ∈ ls, IsSetCover (toFset S) (toFset Z) ∧ memb (toFset S') (toFset Z) ≤ k) →
        res.isSome = true) := by
    intro ls
    induction ls with
    | nil =>
      intro acc hacc _
      exact ⟨hacc, id, fun ⟨_, h, _⟩ ↦ by cases h⟩
    | cons Z rest ih =>
      intro acc hacc hmem
      simp only [List.foldl_cons]
      have hZ := hmem Z (List.mem_cons_self ..)
      have hacc' : ∀ Z', step acc Z = some Z' →
          Z'.length = m ∧ toFset Z' ⊆ toFset H ∧
          IsSetCover (toFset S) (toFset Z') ∧ memb (toFset S') (toFset Z') ≤ k := by
        intro Z' hEq
        dsimp only [step] at hEq
        cases acc with
        | some W => exact hacc Z' hEq
        | none =>
          split_ifs at hEq with hv
          · cases hEq
            exact ⟨hZ.1, fun K hK ↦ mem_toFset.mpr (hZ.2 K (mem_toFset.mp hK)), hv.1, hv.2⟩
      have hs := ih (step acc Z) hacc' (fun W hW ↦ hmem W (List.mem_cons_of_mem _ hW))
      refine ⟨hs.1, fun ha ↦ hs.2.1 ?_, fun ⟨W, hW, hcov, hmemb⟩ ↦ ?_⟩
      · cases acc with
        | none => simp at ha
        | some _ => simp [step]
      · rcases List.mem_cons.mp hW with rfl | hrest
        · refine hs.2.1 ?_
          cases acc with
          | some _ => simp [step]
          | none => simp [step, hcov, hmemb]
        · exact hs.2.2 ⟨W, hrest, hcov, hmemb⟩
  have hret : (timeFindValidTuple S S' H k m).ret = (timeRawTuples H m).ret.foldl step none := by
    unfold timeFindValidTuple
    simp only [TimeM.ret_bind, ret_timeFoldl]
    congr 1; funext acc Z
    cases acc with
    | some _ => simp [step, ret_tickRet]
    | none => dsimp only [step]; split_ifs <;> simp
  have h := hfold (timeRawTuples H m).ret none (fun _ h ↦ by cases h) (fun Z hZ ↦ (hraw.1 Z).mp hZ)
  rw [hret]
  refine ⟨h.1, fun ⟨Z, hlen, hsub, hcov, hmemb⟩ ↦
    h.2.2 ⟨Z, (hraw.1 Z).mpr ⟨hlen, hsub⟩, hcov, hmemb⟩, ?_⟩
  unfold timeFindValidTuple
  simp only [TimeM.time_bind]
  have ht1 := hraw.2.2
  have ht2 := time_timeFoldl_le (fun (acc : Option (List Halfplane)) (Z : List Halfplane) ↦
    match acc with
    | some _ => tickRet acc
    | none =>
      if IsSetCover (toFset S) (toFset Z) ∧ memb (toFset S') (toFset Z) ≤ k then
        tickRet (some Z)
      else tickRet none) none (timeRawTuples H m).ret 1 (fun acc Z _ ↦ by
        cases acc <;> simp; split_ifs <;> simp)
  have hlen_le : (timeRawTuples H m).ret.length ≤ (H.length + 1) ^ (m + 1) := by
    calc (timeRawTuples H m).ret.length
        ≤ H.length ^ m := hraw.2.1
      _ ≤ (H.length + 1) ^ m := Nat.pow_le_pow_left (by omega) m
      _ ≤ (H.length + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Check sizes `0, 1, 2, 3` in ascending order, returning a minimum-size valid subset of `H` of
size `≤ 3` if any exists. -/
noncomputable def timeCheckSizeLe3Valid (S S' : List (Point 2)) (H : List Halfplane) (k : ℕ) :
    TimeM ℕ (Option (List Halfplane)) := do
  let r0 ← timeFindValidTuple S S' H k 0
  match r0 with
  | some Z => tickRet (some Z)
  | none =>
    let r1 ← timeFindValidTuple S S' H k 1
    match r1 with
    | some Z => tickRet (some Z)
    | none =>
      let r2 ← timeFindValidTuple S S' H k 2
      match r2 with
      | some Z => tickRet (some Z)
      | none => timeFindValidTuple S S' H k 3

private theorem card_toFset_le_length {α : Type*} (l : List α) :
    (toFset l).card ≤ l.length := by
  classical
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hsub : toFset (a :: rest) ⊆ insert a (toFset rest) := by
      intro x hx
      rw [mem_toFset, List.mem_cons] at hx
      rcases hx with rfl | hr
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_toFset.mpr hr)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp; omega))

private theorem exists_list_of_finset_subset {H : List Halfplane} {Z : Finset Halfplane}
    (hsub : Z ⊆ toFset H) :
    ∃ L : List Halfplane, L.length = Z.card ∧ toFset L = Z ∧ ∀ K ∈ L, K ∈ H := by
  refine ⟨Z.toList, Finset.length_toList Z, ?_, fun K hK ↦
    mem_toFset.mp (hsub (Finset.mem_toList.mp hK))⟩
  ext K; simp [mem_toFset]

theorem timeCheckSizeLe3Valid_spec (S S' : List (Point 2)) (H : List Halfplane) (k : ℕ) :
    (∀ Z, (timeCheckSizeLe3Valid S S' H k).ret = some Z →
      toFset Z ⊆ toFset H ∧ IsSetCover (toFset S) (toFset Z) ∧
      memb (toFset S') (toFset Z) ≤ k ∧ (toFset Z).card ≤ 3) ∧
    (∀ Z' : Finset Halfplane, Z' ⊆ toFset H → IsSetCover (toFset S) Z' →
      memb (toFset S') Z' ≤ k → Z'.card ≤ 3 →
      ∃ Z, (timeCheckSizeLe3Valid S S' H k).ret = some Z ∧ (toFset Z).card ≤ Z'.card) ∧
    (timeCheckSizeLe3Valid S S' H k).time ≤ 25 * (H.length + 1) ^ 4 := by
  have h0 := timeFindValidTuple_spec S S' H k 0
  have h1 := timeFindValidTuple_spec S S' H k 1
  have h2 := timeFindValidTuple_spec S S' H k 2
  have h3 := timeFindValidTuple_spec S S' H k 3
  refine ⟨fun Z hZ ↦ ?_, fun Z' hZ'H hcov' hmemb' hcard' ↦ ?_, ?_⟩
  · unfold timeCheckSizeLe3Valid at hZ
    simp only [TimeM.ret_bind] at hZ
    cases hr0 : (timeFindValidTuple S S' H k 0).ret with
    | some Z0 =>
      rw [hr0] at hZ; simp only [ret_tickRet, Option.some.injEq] at hZ; subst hZ
      obtain ⟨hl, hs, hc, hm⟩ := h0.1 Z0 hr0
      exact ⟨hs, hc, hm, (card_toFset_le_length Z0).trans (by omega)⟩
    | none =>
      rw [hr0] at hZ; simp only [TimeM.ret_bind] at hZ
      cases hr1 : (timeFindValidTuple S S' H k 1).ret with
      | some Z1 =>
        rw [hr1] at hZ; simp only [ret_tickRet, Option.some.injEq] at hZ; subst hZ
        obtain ⟨hl, hs, hc, hm⟩ := h1.1 Z1 hr1
        exact ⟨hs, hc, hm, (card_toFset_le_length Z1).trans (by omega)⟩
      | none =>
        rw [hr1] at hZ; simp only [TimeM.ret_bind] at hZ
        cases hr2 : (timeFindValidTuple S S' H k 2).ret with
        | some Z2 =>
          rw [hr2] at hZ; simp only [ret_tickRet, Option.some.injEq] at hZ; subst hZ
          obtain ⟨hl, hs, hc, hm⟩ := h2.1 Z2 hr2
          exact ⟨hs, hc, hm, (card_toFset_le_length Z2).trans (by omega)⟩
        | none =>
          rw [hr2] at hZ
          obtain ⟨hl, hs, hc, hm⟩ := h3.1 Z hZ
          exact ⟨hs, hc, hm, (card_toFset_le_length Z).trans (by omega)⟩
  · obtain ⟨L', hL'len, hL'fin, hL'sub⟩ := exists_list_of_finset_subset hZ'H
    have hL'cov : IsSetCover (toFset S) (toFset L') := hL'fin.symm ▸ hcov'
    have hL'memb : memb (toFset S') (toFset L') ≤ k := hL'fin.symm ▸ hmemb'
    unfold timeCheckSizeLe3Valid
    simp only [TimeM.ret_bind]
    cases hr0 : (timeFindValidTuple S S' H k 0).ret with
    | some Z0 =>
      refine ⟨Z0, by simp, ?_⟩
      have hl := (h0.1 Z0 hr0).1
      exact (card_toFset_le_length Z0).trans (by omega)
    | none =>
      have hc0 : Z'.card ≠ 0 := fun h ↦ by
        have hsome := h0.2.1 ⟨L', by omega, hL'sub, hL'cov, hL'memb⟩
        rw [hr0] at hsome; simp at hsome
      simp only [TimeM.ret_bind]
      cases hr1 : (timeFindValidTuple S S' H k 1).ret with
      | some Z1 =>
        refine ⟨Z1, by simp, ?_⟩
        have hl := (h1.1 Z1 hr1).1
        exact (card_toFset_le_length Z1).trans (by omega)
      | none =>
        have hc1 : Z'.card ≠ 1 := fun h ↦ by
          have hsome := h1.2.1 ⟨L', by omega, hL'sub, hL'cov, hL'memb⟩
          rw [hr1] at hsome; simp at hsome
        simp only [TimeM.ret_bind]
        cases hr2 : (timeFindValidTuple S S' H k 2).ret with
        | some Z2 =>
          refine ⟨Z2, by simp, ?_⟩
          have hl := (h2.1 Z2 hr2).1
          exact (card_toFset_le_length Z2).trans (by omega)
        | none =>
          have hc2 : Z'.card ≠ 2 := fun h ↦ by
            have hsome := h2.2.1 ⟨L', by omega, hL'sub, hL'cov, hL'memb⟩
            rw [hr2] at hsome; simp at hsome
          have hc3 : Z'.card = 3 := by omega
          have hsome := h3.2.1 ⟨L', by omega, hL'sub, hL'cov, hL'memb⟩
          cases hr3 : (timeFindValidTuple S S' H k 3).ret with
          | none => rw [hr3] at hsome; simp at hsome
          | some Z3 =>
            refine ⟨Z3, rfl, ?_⟩
            have hl := (h3.1 Z3 hr3).1
            exact (card_toFset_le_length Z3).trans (by omega)
  · unfold timeCheckSizeLe3Valid
    have ht0 : (timeFindValidTuple S S' H k 0).time ≤ 5 * (H.length + 1) ^ 1 := h0.2.2
    have ht1 : (timeFindValidTuple S S' H k 1).time ≤ 5 * (H.length + 1) ^ 2 := h1.2.2
    have ht2 : (timeFindValidTuple S S' H k 2).time ≤ 5 * (H.length + 1) ^ 3 := h2.2.2
    have ht3 : (timeFindValidTuple S S' H k 3).time ≤ 5 * (H.length + 1) ^ 4 := h3.2.2
    have hp1 : (H.length + 1) ^ 1 ≤ (H.length + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : (H.length + 1) ^ 2 ≤ (H.length + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp3 : (H.length + 1) ^ 3 ≤ (H.length + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp0 : 1 ≤ (H.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    simp only [TimeM.time_bind]
    cases (timeFindValidTuple S S' H k 0).ret with
    | some _ => simp only [time_tickRet]; omega
    | none =>
      simp only [TimeM.time_bind]
      cases (timeFindValidTuple S S' H k 1).ret with
      | some _ => simp only [time_tickRet]; omega
      | none =>
        simp only [TimeM.time_bind]
        cases (timeFindValidTuple S S' H k 2).ret with
        | some _ => simp only [time_tickRet]; omega
        | none => dsimp only; omega

/-! ### Fixed-Center Shortest Wind-1 Cycle Solver -/

/-- Run Lemma 3.5 + Bellman-Ford wind-1 cycle DP for a single candidate center `p` and cost
function `w : Halfplane → ℕ`, returning `(cost, edgeHalfplanes)` of a minimum-cost well-behaved
polygon centered at `p` if any exists. -/
noncomputable def timeSolveFixedCenter (S S' : List (Point 2)) (p : Point 2) (k : ℕ)
    (H : List Halfplane) (w : Halfplane → ℕ) : TimeM ℕ (Option (ℕ × List Halfplane)) := do
  let Φ ← timeAllSegs H p
  let V ← timeBuildGVertices S S' p k Φ
  let n := V.length
  let edge : Fin n → Fin n → Bool := fun i j ↦ by
    classical exact decide (IsGEdge (toFset S) (toFset S') p k Φ V[i] V[j])
  let wind : Fin n → Bool := fun i ↦ decide (gEdgeWind p (gHead V[i]) = 1)
  let cost : Fin n → ℕ := fun i ↦ w (gHead V[i]).hp
  let res ← findMinWind1Cycle edge wind cost
  match res with
  | none => tickRet none
  | some (_, c, rev) =>
    let Z ← timeMap (fun i ↦ tickRet (gHead V[i]).hp) rev
    tickRet (some (c, Z))

/-- Helper: cycle-weight identity applied directly to a directed cycle of `G`-edges. -/
private theorem cycle_weight_of_gEdge {S S' : Finset (Point 2)} {H : Finset Halfplane}
    {p : Point 2} {k M : ℕ} (hM : 0 < M) {Φ : List HSeg} (hΦ : ∀ φ ∈ Φ, IsValidSeg H p φ)
    (u : Fin M → List HSeg)
    (hedge : ∀ i : Fin M, IsGEdge S S' p k Φ (u i) (u (cycNext hM i))) :
    (∑ i : Fin M, gEdgeWeight p (gHead (u i))) =
      2 * Real.pi * ((∑ i : Fin M, gEdgeWind p (gHead (u i)) : ℕ) : ℝ) ∧
    1 ≤ (∑ i : Fin M, gEdgeWind p (gHead (u i))) ∧
    ((∑ i : Fin M, gEdgeWeight p (gHead (u i))) = 2 * Real.pi ↔
      (∑ i : Fin M, gEdgeWind p (gHead (u i))) = 1) := by
  have hulen : ∀ i : Fin M, (u i).length = k + 1 := fun i ↦ (hedge i).1.1
  have hchain : ∀ i : Fin M, (gHead (u i)).right = (gHead (u (cycNext hM i))).left := fun i ↦ by
    have h := (hedge i).2.2.2 (by rw [hulen i]; omega) (by rw [hulen _]; omega)
    rw [gHead_eq_getElem (by rw [hulen i]; omega), gHead_eq_getElem (by rw [hulen _]; omega)]
    exact h.1
  have hcw : ∀ i : Fin M, det2 ((gHead (u i)).left - p) ((gHead (u i)).right - p) < 0 := fun i ↦ by
    have hmem : gHead (u i) ∈ Φ := by
      rw [gHead_eq_getElem (by rw [hulen i]; omega)]
      exact (hedge i).1.2.1 _ (List.getElem_mem _)
    exact (hΦ _ hmem).2.2.2.2
  exact cycle_weight_eq_two_pi_mul_wind hM (fun i ↦ gHead (u i)) hchain hcw

/-- Helper: every cycle in `G` has winding count `≥ 1`. -/
private theorem gGraph_cycle_wind_ge_one {S S' : Finset (Point 2)} {H : Finset Halfplane}
    {p : Point 2} {k : ℕ} {Φ : List HSeg} (hΦ : ∀ φ ∈ Φ, IsValidSeg H p φ)
    {V : List (List HSeg)} {M : ℕ} (hM : 0 < M) (v : Fin M → Fin V.length)
    (hedge : ∀ i : Fin M,
      IsGEdge S S' p k Φ V[v i] V[v (cycNext hM i)]) :
    1 ≤ ∑ i : Fin M, if decide (gEdgeWind p (gHead V[v i]) = 1) = true then 1 else 0 := by
  have hcw := cycle_weight_of_gEdge hM hΦ (fun i ↦ V[v i]) hedge
  have hsum_pos : 1 ≤ ∑ i : Fin M, gEdgeWind p (gHead V[v i]) := hcw.2.1
  have hwind_eq : ∀ i : Fin M,
      (if decide (gEdgeWind p (gHead V[v i]) = 1) = true then 1 else 0) =
        gEdgeWind p (gHead V[v i]) := fun i ↦ by
    have hle : gEdgeWind p (gHead V[v i]) ≤ 1 := windBit_le_one _ _
    simp only [decide_eq_true_eq]
    split_ifs with h1 <;> omega
  have heq : (∑ i : Fin M, if decide (gEdgeWind p (gHead V[v i]) = 1) = true then 1 else 0) =
      ∑ i : Fin M, gEdgeWind p (gHead V[v i]) :=
    Finset.sum_congr rfl fun i _ ↦ hwind_eq i
  omega

theorem timeSolveFixedCenter_spec (S S' : List (Point 2)) (p : Point 2) (k : ℕ)
    (H : List Halfplane) (w : Halfplane → ℕ) :
    (∀ c Z, (timeSolveFixedCenter S S' p k H w).ret = some (c, Z) →
      Z.length ≤ (H.length + 1) ^ (3 * k + 3) ∧
      ∃ Γ : HCompatiblePolygon (toFset H),
        Γ.hpSet = toFset Z ∧
        IsSetCover (toFset S) (toFset Z) ∧
        memb (toFset S') (toFset Z) ≤ k ∧
        (∑ i : Fin Γ.r, w (Γ.edgeHp i)) = c) ∧
    (∀ Γ : HCompatiblePolygon (toFset H),
      Γ.center = p →
      IsWellBehaved (toFset S) (toFset S') k Γ →
      (∀ i : Fin Γ.r, Γ.verts i = hpIntersect (Γ.edgeHp (Γ.prev i)) (Γ.edgeHp i)) →
      ∃ c Z, (timeSolveFixedCenter S S' p k H w).ret = some (c, Z) ∧
        c ≤ ∑ i : Fin Γ.r, w (Γ.edgeHp i)) ∧
    (timeSolveFixedCenter S S' p k H w).time ≤ 20 * (H.length + 1) ^ (12 * k + 16) := by
  classical
  let Φ := (timeAllSegs H p).ret
  let V := (timeBuildGVertices S S' p k Φ).ret
  let n := V.length
  let edge : Fin n → Fin n → Bool := fun i j ↦
    decide (IsGEdge (toFset S) (toFset S') p k Φ V[i] V[j])
  let wind : Fin n → Bool := fun i ↦ decide (gEdgeWind p (gHead V[i]) = 1)
  let cost : Fin n → ℕ := fun i ↦ w (gHead V[i]).hp
  have hΦspec := timeAllSegs_spec H p
  have hVspec := timeBuildGVertices_spec S S' p k Φ
  have hbfspec := findMinWind1Cycle_spec edge wind cost
  have hpos_cyc : ∀ (M : ℕ) (hM : 0 < M) (v : Fin M → Fin n),
      (∀ i : Fin M, edge (v i) (v (cycNext hM i)) = true) →
      1 ≤ ∑ i : Fin M, if wind (v i) then 1 else 0 := fun M hM v hv ↦
    gGraph_cycle_wind_ge_one hΦspec.1 hM v (fun i ↦ by
      have h := hv i; simp only [edge, decide_eq_true_eq] at h; exact h)
  have hwind_eq : ∀ i : Fin n,
      (if wind i then 1 else 0) = gEdgeWind p (gHead V[i]) := fun i ↦ by
    have hle : gEdgeWind p (gHead V[i]) ≤ 1 := windBit_le_one _ _
    simp only [wind, decide_eq_true_eq]; split_ifs <;> omega
  have hn_le : n + 1 ≤ (H.length + 1) ^ (3 * k + 3) := by
    have h1 : n ≤ Φ.length ^ (k + 1) := hVspec.2.1
    have h2 : Φ.length ^ (k + 1) ≤ (H.length ^ 3) ^ (k + 1) :=
      Nat.pow_le_pow_left hΦspec.2.2.1 (k + 1)
    have h3 : (H.length ^ 3) ^ (k + 1) = H.length ^ (3 * k + 3) := by
      rw [← pow_mul, show 3 * (k + 1) = 3 * k + 3 by ring]
    have h4 : H.length ^ (3 * k + 3) + 1 ≤ (H.length + 1) ^ (3 * k + 3) := by
      have hlt : H.length ^ (3 * k + 3) < (H.length + 1) ^ (3 * k + 3) :=
        Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    omega
  refine ⟨fun c Z hret ↦ ?_, fun Γ hp hwb hverts ↦ ?_, ?_⟩
  · unfold timeSolveFixedCenter at hret
    simp only [TimeM.ret_bind] at hret
    cases hres : (findMinWind1Cycle edge wind cost).ret with
    | none => rw [hres] at hret; simp at hret
    | some val =>
      rcases val with ⟨s, c0, rev⟩
      rw [hres] at hret
      simp only [TimeM.ret_bind, ret_timeMap, ret_tickRet, Option.some.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨rfl, rfl⟩
      have hwalk := hbfspec.1 s c0 rev hres
      obtain ⟨L, hL, u, hLlen, hmem_rev, hedge_u, hwind_u, hcost_u⟩ := cycle_of_isRevWalk hwalk
      have hL_le : L ≤ n := wind1_cycle_length_le hL u hedge_u hwind_u hpos_cyc
      have hedge' : ∀ i : Fin L, IsGEdge (toFset S) (toFset S') p k Φ V[u i] V[u (cycNext hL i)] :=
        fun i ↦ by have h := hedge_u i; simp only [edge, decide_eq_true_eq] at h; exact h
      have hwt : (∑ i : Fin L, gEdgeWeight p (gHead V[u i])) = 2 * Real.pi := by
        rw [(cycle_weight_of_gEdge hL hΦspec.1 (fun i ↦ V[u i]) hedge').2.2]
        calc (∑ i : Fin L, gEdgeWind p (gHead V[u i]))
            = ∑ i : Fin L, (if wind (u i) then 1 else 0) :=
              Finset.sum_congr rfl fun i _ ↦ (hwind_eq (u i)).symm
          _ = 1 := hwind_u
      obtain ⟨Γ, _, hΓset, hΓwb, _, hΓcost⟩ :=
        polygon_of_wind1_cycle hL hΦspec.1 w (fun i ↦ V[u i]) hedge' hwt
      have hset_eq : Γ.hpSet = toFset (rev.map fun i ↦ (gHead V[i]).hp) := by
        rw [hΓset]
        ext K
        simp only [mem_fsetImage, Finset.mem_univ, true_and, mem_toFset, List.mem_map]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨u i, (hmem_rev (u i)).mpr ⟨i, rfl⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩; obtain ⟨i, rfl⟩ := (hmem_rev x).mp hx; exact ⟨i, rfl⟩
      have hval := (isWellBehaved_iff_valid (toFset S) (toFset S') k Γ).mp hΓwb
      rw [hset_eq] at hval
      refine ⟨by rw [List.length_map]; omega, Γ, hset_eq, hval.1, hval.2, hΓcost.trans hcost_u⟩
  · have hmemΦ : ∀ i : Fin Γ.r, ⟨Γ.edgeHp i, Γ.verts i, Γ.verts (Γ.next i)⟩ ∈ Φ := by
      intro i
      have hK : Γ.edgeHp i ∈ H := mem_toFset.mp (Γ.mem_H i)
      have hKp : (Γ.edgeHp i).eval p < 0 := hp ▸ Γ.center_neg i
      have hJ1 : Γ.edgeHp (Γ.prev i) ∈ H := mem_toFset.mp (Γ.mem_H (Γ.prev i))
      have hJ2 : Γ.edgeHp (Γ.next i) ∈ H := mem_toFset.mp (Γ.mem_H (Γ.next i))
      have hdet1 : det2 (Γ.edgeHp i).normal (Γ.edgeHp (Γ.prev i)).normal ≠ 0 := by
        have h := Γ.cw_turn (Γ.prev i)
        have hnx : cycNext Γ.r_pos (Γ.prev i) = i := cycNext_prev Γ.r_pos i
        rw [hnx] at h
        have hswap : det2 (Γ.edgeHp i).normal (Γ.edgeHp (Γ.prev i)).normal =
            -det2 (Γ.edgeHp (Γ.prev i)).normal (Γ.edgeHp i).normal := by
          simp only [det2_eq_coords]; ring
        linarith
      have hdet2 : det2 (Γ.edgeHp i).normal (Γ.edgeHp (Γ.next i)).normal ≠ 0 := (Γ.cw_turn i).ne
      have hv1 : Γ.verts i = hpIntersect (Γ.edgeHp i) (Γ.edgeHp (Γ.prev i)) := by
        rw [hverts i, hpIntersect_symm]
      have hv2 : Γ.verts (Γ.next i) = hpIntersect (Γ.edgeHp i) (Γ.edgeHp (Γ.next i)) := by
        rw [hverts (Γ.next i)]
        simp [HCompatiblePolygon.prev_eq_cycPrev, HCompatiblePolygon.next_eq_cycNext, cycPrev_next]
      have hcw : det2 (Γ.verts i - p) (Γ.verts (Γ.next i) - p) < 0 := hp ▸ Γ.cw_edge i
      rw [hv1, hv2] at hcw ⊢
      exact hΦspec.2.1 _ hK hKp _ hJ1 _ hJ2 hdet1 hdet2 hcw
    obtain ⟨L, hL, u, hedge_u, hwt_u, hcost_u⟩ :=
      (lem_shortcycle hΦspec.1 w).mp ⟨Γ, hp, hwb, hmemΦ, rfl⟩
    have hu_mem : ∀ i : Fin L, u i ∈ V := fun i ↦ (hVspec.1 (u i)).mpr (hedge_u i).1
    have hu_idx : ∀ i : Fin L, ∃ idx : Fin n, V[idx] = u i := fun i ↦ by
      obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem (hu_mem i)
      exact ⟨⟨j, hj⟩, hEq⟩
    choose uIdx huIdx using hu_idx
    have hedge_idx : ∀ i : Fin L, edge (uIdx i) (uIdx (cycNext hL i)) = true := fun i ↦ by
      simp only [edge, decide_eq_true_eq, huIdx]
      exact hedge_u i
    have hwind_idx : (∑ i : Fin L, if wind (uIdx i) then 1 else 0) = 1 := by
      have h1' : (∑ i : Fin L, gEdgeWind p (gHead (u i))) = 1 :=
        (cycle_weight_of_gEdge hL hΦspec.1 u hedge_u).2.2.mp hwt_u
      calc (∑ i : Fin L, if wind (uIdx i) then 1 else 0)
          = ∑ i : Fin L, gEdgeWind p (gHead V[uIdx i]) :=
            Finset.sum_congr rfl fun i _ ↦ hwind_eq (uIdx i)
        _ = ∑ i : Fin L, gEdgeWind p (gHead (u i)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [huIdx i]
        _ = 1 := h1'
    have hL_le : L ≤ n := wind1_cycle_length_le hL uIdx hedge_idx hwind_idx hpos_cyc
    obtain ⟨rev, hrev_len, hrev_walk⟩ := isRevWalk_of_cycle hL uIdx hedge_idx hwind_idx
    obtain ⟨s', c', rev', hres, hcle⟩ :=
      hbfspec.2 (uIdx ⟨0, hL⟩) (∑ i : Fin L, cost (uIdx i)) rev hrev_walk (by omega)
    have hcost_eq : (∑ i : Fin L, cost (uIdx i)) = ∑ i : Fin Γ.r, w (Γ.edgeHp i) := by
      calc (∑ i : Fin L, cost (uIdx i))
          = ∑ i : Fin L, w (gHead (u i)).hp :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [cost, huIdx i]
        _ = ∑ i : Fin Γ.r, w (Γ.edgeHp i) := hcost_u
    refine ⟨c', rev'.map (fun i ↦ (gHead V[i]).hp), ?_, hcle.trans hcost_eq.le⟩
    unfold timeSolveFixedCenter
    simp only [TimeM.ret_bind]
    change (match (findMinWind1Cycle edge wind cost).ret with
      | none => tickRet none
      | some (_, c, rev) => do
        let Z ← timeMap (fun i ↦ tickRet (gHead V[i]).hp) rev
        tickRet (some (c, Z))).ret = _
    rw [hres]
    simp only [TimeM.ret_bind, ret_timeMap, ret_tickRet]
  · unfold timeSolveFixedCenter
    simp only [TimeM.time_bind]
    change (timeAllSegs H p).time +
      ((timeBuildGVertices S S' p k Φ).time +
        ((findMinWind1Cycle edge wind cost).time +
          (match (findMinWind1Cycle edge wind cost).ret with
            | none => tickRet none
            | some (_, c, rev) => do
              let Z ← timeMap (fun i ↦ tickRet (gHead V[i]).hp) rev
              tickRet (some (c, Z))).time)) ≤
      20 * (H.length + 1) ^ (12 * k + 16)
    have ht1 : (timeAllSegs H p).time ≤ 5 * (H.length + 1) ^ 3 := hΦspec.2.2.2
    have hΦlen : Φ.length ≤ H.length ^ 3 := hΦspec.2.2.1
    have hΦ1 : Φ.length + 1 ≤ (H.length + 1) ^ 3 := by
      have hexp : (H.length + 1) ^ 3 = H.length ^ 3 + 3 * H.length ^ 2 + 3 * H.length + 1 := by ring
      omega
    have ht2 : (timeBuildGVertices S S' p k Φ).time ≤ 5 * (H.length + 1) ^ (3 * k + 6) := by
      calc (timeBuildGVertices S S' p k Φ).time
          ≤ 5 * (Φ.length + 1) ^ (k + 2) := hVspec.2.2
        _ ≤ 5 * ((H.length + 1) ^ 3) ^ (k + 2) :=
            Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hΦ1 (k + 2))
        _ = 5 * (H.length + 1) ^ (3 * k + 6) := by
            rw [← pow_mul, show 3 * (k + 2) = 3 * k + 6 by ring]
    have ht3 : (findMinWind1Cycle edge wind cost).time ≤ 6 * (H.length + 1) ^ (12 * k + 12) := by
      calc (findMinWind1Cycle edge wind cost).time
          ≤ 6 * (n + 1) ^ 4 := findMinWind1Cycle_time_le edge wind cost
        _ ≤ 6 * ((H.length + 1) ^ (3 * k + 3)) ^ 4 :=
            Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hn_le 4)
        _ = 6 * (H.length + 1) ^ (12 * k + 12) := by
            rw [← pow_mul, show (3 * k + 3) * 4 = 12 * k + 12 by ring]
    have htail : (match (findMinWind1Cycle edge wind cost).ret with
        | none => tickRet none
        | some (_, c, rev) => do
            let Z ← timeMap (fun i ↦ tickRet (gHead V[i]).hp) rev
            tickRet (some (c, Z))).time ≤ 2 * n + 1 := by
      cases hres : (findMinWind1Cycle edge wind cost).ret with
      | none => simp
      | some val =>
        rcases val with ⟨s, c, rev⟩
        simp only [TimeM.time_bind, time_tickRet]
        have hwalk := hbfspec.1 s c rev hres
        obtain ⟨L, hL, u, hLlen, _, hedge_u, hwind_u, _⟩ := cycle_of_isRevWalk hwalk
        have hL_le : L ≤ n := wind1_cycle_length_le hL u hedge_u hwind_u hpos_cyc
        have htm := time_timeMap_le (fun i : Fin n ↦ tickRet (gHead V[i]).hp) rev 1
          (fun _ _ ↦ by simp)
        omega
    have hpA : (H.length + 1) ^ 3 ≤ (H.length + 1) ^ (12 * k + 16) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpB : (H.length + 1) ^ (3 * k + 6) ≤ (H.length + 1) ^ (12 * k + 16) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpC : (H.length + 1) ^ (12 * k + 12) ≤ (H.length + 1) ^ (12 * k + 16) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpD : (H.length + 1) ^ (3 * k + 3) ≤ (H.length + 1) ^ (12 * k + 16) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-! ### Exact Regular-Case Solver Over All Candidate Centers -/

/-- Solve the regular case of Fact 3.3 by augmenting `H` with four disjoint bounding dummy
halfplanes, searching all `O(|H|^6)` candidate centroids with real-halfplane weight `1` and dummy
weight `0`, and stripping dummy halfplanes from the winning solution. -/
noncomputable def timeSolveRegular (S S' : List (Point 2)) (k : ℕ) (H : List Halfplane) :
    TimeM ℕ (Option (ℕ × List Halfplane)) := do
  let Δ := dummyDelta S S' H
  let H_aug := H ++ dummyHalfplanes Δ
  let w : Halfplane → ℕ := fun K ↦ by classical exact if K ∈ toFset H then 1 else 0
  let centers ← timeCandidateCenters H_aug
  let best ← timeFoldl (fun acc p ↦ do
    let cand ← timeSolveFixedCenter S S' p k H_aug w
    match acc, cand with
    | none, none => tickRet none
    | none, some r => tickRet (some r)
    | some b, none => tickRet (some b)
    | some b, some r => if r.1 < b.1 then tickRet (some r) else tickRet (some b)) none centers
  match best with
  | none => tickRet none
  | some (c, Z) =>
    let Z0 ← timeFilter (fun K ↦ by classical exact tickRet (decide (K ∈ toFset H))) Z
    tickRet (some (c, Z0))

theorem timeSolveRegular_spec (S S' : List (Point 2)) (k : ℕ) (H : List Halfplane) :
    (∀ c Z, (timeSolveRegular S S' k H).ret = some (c, Z) →
      toFset Z ⊆ toFset H ∧ IsSetCover (toFset S) (toFset Z) ∧
      memb (toFset S') (toFset Z) ≤ k ∧ (toFset Z).card ≤ c) ∧
    (∀ Z'' : Finset Halfplane,
      Z'' ⊆ toFset (H ++ dummyHalfplanes (dummyDelta S S' H)) →
      IsSetCover (toFset S) Z'' →
      memb (toFset S') Z'' ≤ k →
      IsRegular Z'' →
      ∃ c Z, (timeSolveRegular S S' k H).ret = some (c, Z) ∧
        c ≤ (by classical exact (Z''.filter (· ∈ toFset H)).card)) ∧
    (timeSolveRegular S S' k H).time ≤ 30 * (H.length + 5) ^ (12 * k + 23) := by
  classical
  let Δ := dummyDelta S S' H
  let H_aug := H ++ dummyHalfplanes Δ
  let w : Halfplane → ℕ := fun K ↦ if K ∈ toFset H then 1 else 0
  have hAugLen : H_aug.length = H.length + 4 := by simp [H_aug, dummyHalfplanes_length]
  have hAugSet : toFset H_aug = toFset H ∪ toFset (dummyHalfplanes Δ) := by
    ext K; simp [H_aug, mem_toFset]
  have hbd := dummyDelta_bounds S S' H
  have hcent := timeCandidateCenters_spec H_aug
  let combine : Option (ℕ × List Halfplane) → Point 2 → Option (ℕ × List Halfplane) :=
    fun acc p ↦
      match acc, (timeSolveFixedCenter S S' p k H_aug w).ret with
      | none, none => none
      | none, some r => some r
      | some b, none => some b
      | some b, some r => if r.1 < b.1 then some r else some b
  let Good : Option (ℕ × List Halfplane) → Prop := fun o ↦
    ∀ c Z, o = some (c, Z) →
      Z.length ≤ (H.length + 5) ^ (3 * k + 3) ∧
      ∃ Γ : HCompatiblePolygon (toFset H_aug),
        Γ.hpSet = toFset Z ∧
        IsSetCover (toFset S) (toFset Z) ∧
        memb (toFset S') (toFset Z) ≤ k ∧
        (∑ i : Fin Γ.r, w (Γ.edgeHp i)) = c
  have hfold : ∀ (ps : List (Point 2)) (acc : Option (ℕ × List Halfplane)),
      Good acc →
      let res := ps.foldl combine acc
      Good res ∧
      (∀ c0 Z0, acc = some (c0, Z0) → ∃ c1 Z1, res = some (c1, Z1) ∧ c1 ≤ c0) ∧
      (∀ p ∈ ps, ∀ c0 Z0, (timeSolveFixedCenter S S' p k H_aug w).ret = some (c0, Z0) →
        ∃ c1 Z1, res = some (c1, Z1) ∧ c1 ≤ c0) := by
    intro ps
    induction ps with
    | nil =>
      intro acc hacc
      exact ⟨hacc, fun c0 Z0 h ↦ ⟨c0, Z0, h, le_rfl⟩, fun _ h ↦ by cases h⟩
    | cons p rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      have hpSpec := timeSolveFixedCenter_spec S S' p k H_aug w
      have hlen_aug : H_aug.length + 1 = H.length + 5 := by omega
      have hacc' : Good (combine acc p) := by
        intro c Z hEq
        dsimp only [combine] at hEq
        cases hacc_eq : acc with
        | none =>
          rw [hacc_eq] at hEq
          cases hc : (timeSolveFixedCenter S S' p k H_aug w).ret with
          | none => rw [hc] at hEq; cases hEq
          | some r =>
            rw [hc] at hEq; cases hEq
            have h := hpSpec.1 c Z hc; rw [hlen_aug] at h; exact h
        | some b =>
          rw [hacc_eq] at hEq
          cases hc : (timeSolveFixedCenter S S' p k H_aug w).ret with
          | none => rw [hc] at hEq; cases hEq; exact hacc c Z hacc_eq
          | some r =>
            rw [hc] at hEq; dsimp only at hEq
            split_ifs at hEq
            · cases hEq; have h := hpSpec.1 c Z hc; rw [hlen_aug] at h; exact h
            · cases hEq; exact hacc c Z hacc_eq
      have hs := ih (combine acc p) hacc'
      refine ⟨hs.1, fun c0 Z0 h0 ↦ ?_, fun q hq c0 Z0 h0 ↦ ?_⟩
      · have hle : ∃ c1 Z1, combine acc p = some (c1, Z1) ∧ c1 ≤ c0 := by
          dsimp only [combine]; rw [h0]
          cases hc : (timeSolveFixedCenter S S' p k H_aug w).ret with
          | none => exact ⟨c0, Z0, rfl, le_rfl⟩
          | some r =>
            dsimp only; split_ifs with hlt
            · exact ⟨r.1, r.2, rfl, hlt.le⟩
            · exact ⟨c0, Z0, rfl, le_rfl⟩
        obtain ⟨c1, Z1, h1, hle1⟩ := hle
        obtain ⟨c2, Z2, h2, hle2⟩ := hs.2.1 c1 Z1 h1
        exact ⟨c2, Z2, h2, hle2.trans hle1⟩
      · rcases List.mem_cons.mp hq with rfl | hrest
        · have hle : ∃ c1 Z1, combine acc q = some (c1, Z1) ∧ c1 ≤ c0 := by
            dsimp only [combine]; rw [h0]
            cases acc with
            | none => exact ⟨c0, Z0, rfl, le_rfl⟩
            | some b =>
              dsimp only; split_ifs with hlt
              · exact ⟨c0, Z0, rfl, le_rfl⟩
              · exact ⟨b.1, b.2, rfl, by omega⟩
          obtain ⟨c1, Z1, h1, hle1⟩ := hle
          obtain ⟨c2, Z2, h2, hle2⟩ := hs.2.1 c1 Z1 h1
          exact ⟨c2, Z2, h2, hle2.trans hle1⟩
        · exact hs.2.2 q hrest c0 Z0 h0
  let foldStep : Option (ℕ × List Halfplane) → Point 2 → TimeM ℕ (Option (ℕ × List Halfplane)) :=
    fun acc p ↦ do
      let cand ← timeSolveFixedCenter S S' p k H_aug w
      match acc, cand with
      | none, none => tickRet none
      | none, some r => tickRet (some r)
      | some b, none => tickRet (some b)
      | some b, some r => if r.1 < b.1 then tickRet (some r) else tickRet (some b)
  have hbest_eq :
      (timeFoldl foldStep none (timeCandidateCenters H_aug).ret).ret =
      (timeCandidateCenters H_aug).ret.foldl combine none := by
    rw [ret_timeFoldl]
    congr 1; funext acc p
    simp only [foldStep, TimeM.ret_bind]
    dsimp only [combine]
    cases acc <;> cases (timeSolveFixedCenter S S' p k H_aug w).ret <;> simp
    split_ifs <;> simp
  have hmain := hfold (timeCandidateCenters H_aug).ret none (fun _ _ h ↦ by cases h)
  have hsum_eq_card : ∀ (Γ : HCompatiblePolygon (toFset H_aug)),
      (∑ i : Fin Γ.r, w (Γ.edgeHp i)) = (Γ.hpSet.filter (· ∈ toFset H)).card := by
    intro Γ
    have hfilt : (Finset.univ.filter fun i : Fin Γ.r ↦ Γ.edgeHp i ∈ toFset H).image Γ.edgeHp =
        Γ.hpSet.filter (· ∈ toFset H) := by
      ext K
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        HCompatiblePolygon.mem_hpSet_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
      · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
    rw [← hfilt, Finset.card_image_of_injective _ Γ.edgeHp_injective, Finset.card_filter]
  refine ⟨fun c Z hret ↦ ?_, fun Z'' hZ''sub hZ''cov hZ''memb hZ''reg ↦ ?_, ?_⟩
  · unfold timeSolveRegular at hret
    simp only [TimeM.ret_bind] at hret
    change (match (timeFoldl foldStep none (timeCandidateCenters H_aug).ret).ret with
      | none => tickRet none
      | some (c, Z) => do
        let Z0 ← timeFilter (fun K ↦ tickRet (decide (K ∈ toFset H))) Z
        tickRet (some (c, Z0))).ret = some (c, Z) at hret
    rw [hbest_eq] at hret
    cases hb : (timeCandidateCenters H_aug).ret.foldl combine none with
    | none => rw [hb] at hret; simp at hret
    | some val =>
      rcases val with ⟨c0, Zraw⟩
      rw [hb] at hret
      simp only [TimeM.ret_bind, ret_timeFilter, ret_tickRet, Option.some.injEq,
        Prod.mk.injEq] at hret
      rcases hret with ⟨rfl, rfl⟩
      obtain ⟨_, Γ, hΓset, hcov, hmemb, hcost⟩ := hmain.1 c0 Zraw hb
      have hZraw_sub : toFset Zraw ⊆ toFset H ∪ toFset (dummyHalfplanes Δ) := by
        rw [← hAugSet, ← hΓset]
        intro K hK
        obtain ⟨i, _, rfl⟩ := mem_fsetImage.mp hK
        exact Γ.mem_H i
      have hstrip := strip_dummies_valid hbd hZraw_sub hcov
      have hfilt_eq : toFset (Zraw.filter fun K ↦ decide (K ∈ toFset H)) =
          (toFset Zraw).filter (· ∈ toFset H) := by
        ext K; simp [mem_toFset]
      rw [hfilt_eq]
      refine ⟨hstrip.1, hstrip.2.1, hstrip.2.2.1.trans hmemb, ?_⟩
      rw [← hΓset, ← hsum_eq_card Γ, hcost]
  · obtain ⟨Γ, hΓset, hΓverts, hΓcent⟩ := exists_hCompatiblePolygon_of_isRegular hZ''sub hZ''reg
    have hΓwb : IsWellBehaved (toFset S) (toFset S') k Γ :=
      (isWellBehaved_iff_valid (toFset S) (toFset S') k Γ).mpr
        (by rw [hΓset]; exact ⟨hZ''cov, hZ''memb⟩)
    have hvert_in : ∀ i : Fin Γ.r, Γ.verts i ∈ (timeAllInterPts H_aug).ret := fun i ↦ by
      rw [hΓverts i]
      have hdet : det2 (Γ.edgeHp (Γ.prev i)).normal (Γ.edgeHp i).normal ≠ 0 := by
        have h := Γ.cw_turn (Γ.prev i)
        have hnx : cycNext Γ.r_pos (Γ.prev i) = i := cycNext_prev Γ.r_pos i
        rw [hnx] at h; exact h.ne
      exact (timeAllInterPts_spec H_aug).1 _ (mem_toFset.mp (Γ.mem_H _)) _
        (mem_toFset.mp (Γ.mem_H _)) hdet
    have hcent_in : Γ.center ∈ (timeCandidateCenters H_aug).ret := by
      rw [hΓcent]
      exact hcent.1 _ _ _ (hvert_in ⟨0, Γ.r_pos⟩) (hvert_in ⟨1, by have := Γ.hr; omega⟩)
        (hvert_in ⟨2, by have := Γ.hr; omega⟩)
    obtain ⟨c0, Z0, hfc, hcle0⟩ :=
      (timeSolveFixedCenter_spec S S' Γ.center k H_aug w).2.1 Γ rfl hΓwb hΓverts
    obtain ⟨c1, Z1, hres1, hcle1⟩ := hmain.2.2 Γ.center hcent_in c0 Z0 hfc
    have hcost_card : (∑ i : Fin Γ.r, w (Γ.edgeHp i)) = (Z''.filter (· ∈ toFset H)).card := by
      rw [hsum_eq_card Γ, hΓset]
    refine ⟨c1, Z1.filter (fun K ↦ decide (K ∈ toFset H)), ?_,
      hcle1.trans (hcle0.trans hcost_card.le)⟩
    unfold timeSolveRegular
    simp only [TimeM.ret_bind]
    change (match (timeFoldl foldStep none (timeCandidateCenters H_aug).ret).ret with
      | none => tickRet none
      | some (c, Z) => do
        let Z0 ← timeFilter (fun K ↦ tickRet (decide (K ∈ toFset H))) Z
        tickRet (some (c, Z0))).ret = _
    rw [hbest_eq, hres1]
    simp [ret_timeFilter]
  · unfold timeSolveRegular
    simp only [TimeM.time_bind]
    change (timeCandidateCenters H_aug).time +
      ((timeFoldl foldStep none (timeCandidateCenters H_aug).ret).time +
        (match (timeFoldl foldStep none (timeCandidateCenters H_aug).ret).ret with
          | none => tickRet none
          | some (c, Z) => do
            let Z0 ← timeFilter (fun K ↦ tickRet (decide (K ∈ toFset H))) Z
            tickRet (some (c, Z0))).time) ≤
      30 * (H.length + 5) ^ (12 * k + 23)
    have hlen_aug : H_aug.length + 1 = H.length + 5 := by omega
    have ht1 : (timeCandidateCenters H_aug).time ≤ 15 * (H.length + 5) ^ 8 := by
      have := hcent.2.2; rw [hlen_aug] at this; exact this
    have hclen : (timeCandidateCenters H_aug).ret.length ≤ (H.length + 4) ^ 6 := by
      have := hcent.2.1; rw [hAugLen] at this; exact this
    have ht2 : (timeFoldl foldStep none (timeCandidateCenters H_aug).ret).time ≤
        (H.length + 4) ^ 6 * (20 * (H.length + 5) ^ (12 * k + 16) + 2) := by
      refine (time_timeFoldl_le foldStep none (timeCandidateCenters H_aug).ret
        (20 * (H.length + 5) ^ (12 * k + 16) + 1) fun acc p _ ↦ ?_).trans ?_
      · simp only [foldStep, TimeM.time_bind]
        have hfc := (timeSolveFixedCenter_spec S S' p k H_aug w).2.2
        rw [hlen_aug] at hfc
        have hm : (match acc, (timeSolveFixedCenter S S' p k H_aug w).ret with
            | none, none => tickRet none
            | none, some r => tickRet (some r)
            | some b, none => tickRet (some b)
            | some b, some r => if r.1 < b.1 then tickRet (some r) else tickRet (some b)).time ≤
            1 := by
          cases acc <;> cases (timeSolveFixedCenter S S' p k H_aug w).ret <;> simp
          split_ifs <;> simp
        omega
      · exact Nat.mul_le_mul_right _ hclen
    have htail : (match (timeFoldl foldStep none (timeCandidateCenters H_aug).ret).ret with
      | none => tickRet none
      | some (c, Z) => do
        let Z0 ← timeFilter (fun K ↦ tickRet (decide (K ∈ toFset H))) Z
        tickRet (some (c, Z0))).time ≤ 2 * (H.length + 5) ^ (3 * k + 3) + 1 := by
      rw [hbest_eq]
      cases hb : (timeCandidateCenters H_aug).ret.foldl combine none with
      | none => simp
      | some val =>
        rcases val with ⟨c, Z⟩
        simp only [TimeM.time_bind, time_tickRet]
        have hlenZ : Z.length ≤ (H.length + 5) ^ (3 * k + 3) := (hmain.1 c Z hb).1
        have hf := time_timeFilter_le (fun K : Halfplane ↦ tickRet (decide (K ∈ toFset H))) Z 1
          (fun _ _ ↦ by simp)
        omega
    have hmul_le : (H.length + 4) ^ 6 * (20 * (H.length + 5) ^ (12 * k + 16) + 2) ≤
        22 * (H.length + 5) ^ (12 * k + 22) := by
      have h1 : (H.length + 4) ^ 6 ≤ (H.length + 5) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      have h2 : 2 ≤ 2 * (H.length + 5) ^ (12 * k + 16) := by
        have := Nat.one_le_pow (12 * k + 16) (H.length + 5) (by omega); omega
      calc (H.length + 4) ^ 6 * (20 * (H.length + 5) ^ (12 * k + 16) + 2)
          ≤ (H.length + 5) ^ 6 * (22 * (H.length + 5) ^ (12 * k + 16)) :=
            Nat.mul_le_mul h1 (by omega)
        _ = 22 * ((H.length + 5) ^ 6 * (H.length + 5) ^ (12 * k + 16)) := by ring
        _ = 22 * (H.length + 5) ^ (12 * k + 22) := by rw [← pow_add]; congr 2; omega
    have hp1 : (H.length + 5) ^ 8 ≤ (H.length + 5) ^ (12 * k + 22) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : (H.length + 5) ^ (3 * k + 3) ≤ (H.length + 5) ^ (12 * k + 22) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp3 : (H.length + 5) ^ (12 * k + 23) =
        (H.length + 5) * (H.length + 5) ^ (12 * k + 22) := by rw [pow_succ']
    have hge5 : 5 * (H.length + 5) ^ (12 * k + 22) ≤ (H.length + 5) ^ (12 * k + 23) := by
      rw [hp3]; exact Nat.mul_le_mul_right _ (by omega)
    have h1 : 1 ≤ (H.length + 5) ^ (12 * k + 22) :=
      Nat.one_le_pow (12 * k + 22) (H.length + 5) (by omega)
    omega

/-! ### Exact `n^{O(k)}` Decision Algorithm, `n^{O(1)}` Min-Size Cover, and `n^{O(opt)}` Solver -/

/-- Exact `n^{O(k)}`-time decision algorithm for generalized MMGSC with halfplanes (`main.tex:701`):
decides whether there exists `Z ⊆ H` covering `S` with `memb S' Z ≤ k`, and whenever one exists
returns a valid solution of minimum cardinality among all valid solutions. -/
noncomputable def halfplaneExactDecisionAlg (S S' : List (Point 2)) (H : List Halfplane)
    (k : ℕ) : TimeM ℕ (Option (List Halfplane)) := do
  let r3 ← timeCheckSizeLe3Valid S S' H k
  let rReg ← timeSolveRegular S S' k H
  match r3, rReg with
  | none, none => tickRet none
  | some Z3, none => tickRet (some Z3)
  | none, some (_, Zr) => tickRet (some Zr)
  | some Z3, some (cr, Zr) =>
    if (toFset Z3).card ≤ cr then tickRet (some Z3) else tickRet (some Zr)

theorem halfplaneExactDecisionAlg_spec (S S' : List (Point 2)) (H : List Halfplane) (k : ℕ) :
    (∀ Z, (halfplaneExactDecisionAlg S S' H k).ret = some Z →
      toFset Z ⊆ toFset H ∧ IsSetCover (toFset S) (toFset Z) ∧
      memb (toFset S') (toFset Z) ≤ k) ∧
    (∀ Zstar : Finset Halfplane, Zstar ⊆ toFset H → IsSetCover (toFset S) Zstar →
      memb (toFset S') Zstar ≤ k →
      ∃ Z, (halfplaneExactDecisionAlg S S' H k).ret = some Z ∧ (toFset Z).card ≤ Zstar.card) ∧
    (halfplaneExactDecisionAlg S S' H k).time ≤ 40 * (H.length + 5) ^ (12 * k + 23) := by
  classical
  have h3 := timeCheckSizeLe3Valid_spec S S' H k
  have hR := timeSolveRegular_spec S S' k H
  refine ⟨fun Z hZ ↦ ?_, fun Zstar hZH hcov hmemb ↦ ?_, ?_⟩
  · unfold halfplaneExactDecisionAlg at hZ
    simp only [TimeM.ret_bind] at hZ
    cases hr3 : (timeCheckSizeLe3Valid S S' H k).ret with
    | none =>
      rw [hr3] at hZ
      cases hrR : (timeSolveRegular S S' k H).ret with
      | none => rw [hrR] at hZ; simp at hZ
      | some val =>
        rcases val with ⟨cr, Zr⟩
        rw [hrR] at hZ; simp only [ret_tickRet, Option.some.injEq] at hZ; subst hZ
        have h := hR.1 cr Zr hrR
        exact ⟨h.1, h.2.1, h.2.2.1⟩
    | some Z3 =>
      rw [hr3] at hZ
      cases hrR : (timeSolveRegular S S' k H).ret with
      | none =>
        rw [hrR] at hZ; simp only [ret_tickRet, Option.some.injEq] at hZ; subst hZ
        have h := h3.1 Z3 hr3
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      | some val =>
        rcases val with ⟨cr, Zr⟩
        rw [hrR] at hZ; dsimp only at hZ
        split_ifs at hZ
        · simp only [ret_tickRet, Option.some.injEq] at hZ; subst hZ
          have h := h3.1 Z3 hr3
          exact ⟨h.1, h.2.1, h.2.2.1⟩
        · simp only [ret_tickRet, Option.some.injEq] at hZ; subst hZ
          have h := hR.1 cr Zr hrR
          exact ⟨h.1, h.2.1, h.2.2.1⟩
  · -- Apply Fact 3.3 (preserving real-halfplane subset `⊆ Zstar` via disjoint dummies!).
    let Δ := dummyDelta S S' H
    let H_aug := H ++ dummyHalfplanes Δ
    have hΔ := dummyDelta_pos S S' H
    have hbd := dummyDelta_bounds S S' H
    have hdisj := dummyHalfplanes_disjoint_H S S' H
    let Z' : Finset Halfplane := Zstar ∪ toFset (dummyHalfplanes Δ)
    have hZ'sub : Z' ⊆ toFset H_aug := by
      intro K hK
      simp only [H_aug, mem_toFset, List.mem_append]
      rcases Finset.mem_union.mp hK with h1 | h2
      · exact Or.inl (mem_toFset.mp (hZH h1))
      · exact Or.inr (mem_toFset.mp h2)
    have hZ'cov : IsSetCover (toFset S) Z' := fun p hp ↦ by
      obtain ⟨K, hKZ, hpK⟩ := hcov p hp
      exact ⟨K, Finset.mem_union_left _ hKZ, hpK⟩
    have hZ'memb : memb (toFset S') Z' ≤ k := by
      have heq : ∀ p ∈ toFset S', pointMemb p Z' = pointMemb p Zstar := fun p hp ↦ by
        rw [pointMemb_eq_card_filter, pointMemb_eq_card_filter]
        congr 1; ext K
        simp only [Finset.mem_filter, Z', Finset.mem_union]
        constructor
        · rintro ⟨hKZ | hKd, hpK⟩
          · exact ⟨hKZ, hpK⟩
          · have hpt := hbd p (Or.inr hp)
            exact (mem_dummyHalfplanes_avoid hpt.1 hpt.2 K (mem_toFset.mp hKd) hpK).elim
        · rintro ⟨hKZ, hpK⟩; exact ⟨Or.inl hKZ, hpK⟩
      exact (memb_le_iff.mpr fun p hp ↦ by rw [heq p hp]; exact pointMemb_le_memb hp).trans hmemb
    obtain ⟨Z'', hZ''sub, hZ''irr, hZ''u⟩ := exists_irreducible_subset_same_union Z'
    have hZ''Haug : Z'' ⊆ toFset H_aug := hZ''sub.trans hZ'sub
    have hZ''cov : IsSetCover (toFset S) Z'' := fun p hp ↦ by
      obtain ⟨K, hKZ', hpK⟩ := hZ'cov p hp
      have hpU : p ∈ hpUnion Z'' := by rw [hZ''u]; exact mem_hpUnion_iff.mpr ⟨K, hKZ', hpK⟩
      exact mem_hpUnion_iff.mp hpU
    have hZ''memb : memb (toFset S') Z'' ≤ k := (memb_mono_right hZ''sub).trans hZ'memb
    have hfilt_sub : Z''.filter (· ∈ toFset H) ⊆ Zstar := by
      intro K hK
      obtain ⟨hKZ'', hKH⟩ := Finset.mem_filter.mp hK
      rcases Finset.mem_union.mp (hZ''sub hKZ'') with h1 | h2
      · exact h1
      · exact (hdisj K (mem_toFset.mp h2) hKH).elim
    by_cases huniv : hpUnion Z'' = Set.univ
    · -- Case 1: Helly extracts `Z₀ ⊆ Z''` of size `≤ 3` covering `ℝ²`; filter to `H` is `⊆ Zstar`.
      obtain ⟨Z₀, hZ₀sub, hZ₀card, hZ₀u⟩ := (helly_hpUnion_eq_univ Z'').mp huniv
      let Z0real : Finset Halfplane := Z₀.filter (· ∈ toFset H)
      have hZ0sub : Z0real ⊆ toFset H := fun K hK ↦ (Finset.mem_filter.mp hK).2
      have hZ0subStar : Z0real ⊆ Zstar := (Finset.filter_subset_filter _ hZ₀sub).trans hfilt_sub
      have hZ0cov : IsSetCover (toFset S) Z0real := fun p hp ↦ by
        have hpU : p ∈ hpUnion Z₀ := by rw [hZ₀u]; trivial
        obtain ⟨K, hKZ₀, hpK⟩ := mem_hpUnion_iff.mp hpU
        rcases Finset.mem_union.mp (hZ''sub (hZ₀sub hKZ₀)) with h1 | h2
        · exact ⟨K, Finset.mem_filter.mpr ⟨hKZ₀, hZH h1⟩, hpK⟩
        · have hpt := hbd p (Or.inl hp)
          exact (mem_dummyHalfplanes_avoid hpt.1 hpt.2 K (mem_toFset.mp h2) hpK).elim
      have hZ0memb : memb (toFset S') Z0real ≤ k :=
        (memb_mono_right ((Finset.filter_subset _ _).trans hZ₀sub)).trans hZ''memb
      have hZ0card3 : Z0real.card ≤ 3 := (Finset.card_filter_le _ _).trans hZ₀card
      obtain ⟨Z3, hr3, hcard3⟩ := h3.2.1 Z0real hZ0sub hZ0cov hZ0memb hZ0card3
      have hcard_star : (toFset Z3).card ≤ Zstar.card :=
        hcard3.trans (Finset.card_le_card hZ0subStar)
      unfold halfplaneExactDecisionAlg
      simp only [TimeM.ret_bind]
      rw [hr3]
      cases hrR : (timeSolveRegular S S' k H).ret with
      | none => exact ⟨Z3, by simp, hcard_star⟩
      | some val =>
        rcases val with ⟨cr, Zr⟩
        dsimp only
        split_ifs with hle
        · exact ⟨Z3, by simp, hcard_star⟩
        · have hZr := (hR.1 cr Zr hrR).2.2.2
          exact ⟨Zr, by simp, hZr.trans (by omega)⟩
    · -- Case 2: `Z''` is regular, so `timeSolveRegular` finds a cover of size `≤ Zstar.card`.
      have hZ''reg : IsRegular Z'' := ⟨hZ''irr, huniv, by
        have hcr : complRegion Z'' = complRegion Z' := complRegion_eq_of_hpUnion_eq hZ''u
        rw [hcr]; exact isBounded_complRegion_of_dummy hΔ Finset.subset_union_right⟩
      obtain ⟨cr, Zr, hrR, hcr_le⟩ := hR.2.1 Z'' hZ''Haug hZ''cov hZ''memb hZ''reg
      have hcr_star : cr ≤ Zstar.card := hcr_le.trans (Finset.card_le_card hfilt_sub)
      have hZr_le := (hR.1 cr Zr hrR).2.2.2
      unfold halfplaneExactDecisionAlg
      simp only [TimeM.ret_bind]
      rw [hrR]
      cases hr3 : (timeCheckSizeLe3Valid S S' H k).ret with
      | none => exact ⟨Zr, by simp, hZr_le.trans hcr_star⟩
      | some Z3 =>
        dsimp only
        split_ifs with hle
        · exact ⟨Z3, by simp, hle.trans hcr_star⟩
        · exact ⟨Zr, by simp, hZr_le.trans hcr_star⟩
  · unfold halfplaneExactDecisionAlg
    simp only [TimeM.time_bind]
    have ht1 : (timeCheckSizeLe3Valid S S' H k).time ≤ 25 * (H.length + 1) ^ 4 := h3.2.2
    have ht2 : (timeSolveRegular S S' k H).time ≤ 30 * (H.length + 5) ^ (12 * k + 23) := hR.2.2
    have hmatch : (match (timeCheckSizeLe3Valid S S' H k).ret,
        (timeSolveRegular S S' k H).ret with
      | none, none => tickRet none
      | some Z3, none => tickRet (some Z3)
      | none, some (_, Zr) => tickRet (some Zr)
      | some Z3, some (cr, Zr) =>
        if (toFset Z3).card ≤ cr then tickRet (some Z3) else tickRet (some Zr)).time ≤ 1 := by
      cases (timeCheckSizeLe3Valid S S' H k).ret <;>
        cases (timeSolveRegular S S' k H).ret <;> simp
      split_ifs <;> simp
    have h4 : 25 * (H.length + 1) ^ 4 + 1 ≤ 10 * (H.length + 5) ^ (12 * k + 23) := by
      have ha : (H.length + 1) ^ 4 ≤ (H.length + 5) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have hb : (H.length + 5) ^ 4 * 5 ≤ (H.length + 5) ^ 5 := by
        rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
      have hc : (H.length + 5) ^ 5 ≤ (H.length + 5) ^ (12 * k + 23) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hd : 1 ≤ (H.length + 5) ^ (12 * k + 23) :=
        Nat.one_le_pow (12 * k + 23) (H.length + 5) (by omega)
      omega
    omega

/-- Polynomial-time (`n^{O(1)}`) exact minimum-size set cover algorithm for halfplanes
(`main.tex:727-728`), implemented by running `halfplaneExactDecisionAlg S [] H 0`. -/
noncomputable def halfplaneMinSizeCoverAlg (S : List (Point 2)) (H : List Halfplane) :
    TimeM ℕ (Option (List Halfplane)) :=
  halfplaneExactDecisionAlg S [] H 0

theorem halfplaneMinSizeCoverAlg_spec (S : List (Point 2)) (H : List Halfplane) :
    (∀ Z, (halfplaneMinSizeCoverAlg S H).ret = some Z →
      toFset Z ⊆ toFset H ∧ IsSetCover (toFset S) (toFset Z) ∧
      IsMinSetCover (toFset S) (toFset H) (toFset Z)) ∧
    (IsSetCover (toFset S) (toFset H) →
      ∃ Z, (halfplaneMinSizeCoverAlg S H).ret = some Z ∧
        IsMinSetCover (toFset S) (toFset H) (toFset Z)) ∧
    (halfplaneMinSizeCoverAlg S H).time ≤ 40 * (H.length + 5) ^ 23 := by
  have h := halfplaneExactDecisionAlg_spec S [] H 0
  have hm0 : ∀ Z : Finset Halfplane, memb (toFset ([] : List (Point 2))) Z ≤ 0 := fun Z ↦ by
    rw [memb_le_iff]; intro p hp; simp at hp
  refine ⟨fun Z hZ ↦ ?_, fun hcov ↦ ?_, h.2.2⟩
  · unfold halfplaneMinSizeCoverAlg at hZ
    have h1 := h.1 Z hZ
    refine ⟨h1.1, h1.2.1, h1.1, h1.2.1, fun Z' hZ'H hZ'cov ↦ ?_⟩
    obtain ⟨Z0, hZ0, hle⟩ := h.2.1 Z' hZ'H hZ'cov (hm0 Z')
    rw [hZ] at hZ0; cases hZ0; exact hle
  · obtain ⟨Z, hZ, _⟩ := h.2.1 (toFset H) Finset.Subset.rfl hcov (hm0 (toFset H))
    refine ⟨Z, hZ, ?_⟩
    have h1 := h.1 Z hZ
    refine ⟨h1.1, h1.2.1, fun Z' hZ'H hZ'cov ↦ ?_⟩
    obtain ⟨Z0, hZ0, hle⟩ := h.2.1 Z' hZ'H hZ'cov (hm0 Z')
    rw [hZ] at hZ0; cases hZ0; exact hle

/-- Iterative loop trying `k, k + 1, ..., k + rem` for `halfplaneExactAlg`. -/
noncomputable def halfplaneExactLoop (S S' : List (Point 2)) (H : List Halfplane) :
    ℕ → ℕ → TimeM ℕ (Option (List Halfplane))
  | _, 0 => tickRet none
  | k, rem + 1 => do
    let r ← halfplaneExactDecisionAlg S S' H k
    match r with
    | some Z => tickRet (some Z)
    | none => halfplaneExactLoop S S' H (k + 1) rem

/-- Exact `n^{O(opt)}`-time generalized MMGSC algorithm for halfplanes (`main.tex:702`), trying
`k = 0, 1, ..., |H|` until the first feasible membership bound `k = opt` succeeds. -/
noncomputable def halfplaneExactAlg (S S' : List (Point 2)) (H : List Halfplane) :
    TimeM ℕ (Option (List Halfplane)) :=
  halfplaneExactLoop S S' H 0 (H.length + 1)

theorem halfplaneExactAlg_spec (S S' : List (Point 2)) (H : List Halfplane)
    (hcov : IsSetCover (toFset S) (toFset H)) :
    let opt := mmgscOpt (toFset S) (toFset S') (toFset H)
    ∃ Z, (halfplaneExactAlg S S' H).ret = some Z ∧
      toFset Z ⊆ toFset H ∧
      IsSetCover (toFset S) (toFset Z) ∧
      memb (toFset S') (toFset Z) = opt ∧
      (halfplaneExactAlg S S' H).time ≤ 41 * (opt + 1) * (H.length + 5) ^ (12 * opt + 23) := by
  let opt := mmgscOpt (toFset S) (toFset S') (toFset H)
  obtain ⟨Zopt, hZoptH, hZoptCov, hZoptMemb⟩ := exists_mmgscOpt (S' := toFset S') hcov
  have hopt_le_H : opt ≤ H.length :=
    (mmgscOpt_le_card hcov).trans (card_toFset_le_length H)
  have hloop : ∀ (rem k : ℕ), k ≤ opt → opt < k + rem →
      ∃ Z, (halfplaneExactLoop S S' H k rem).ret = some Z ∧
        toFset Z ⊆ toFset H ∧
        IsSetCover (toFset S) (toFset Z) ∧
        memb (toFset S') (toFset Z) = opt ∧
        (halfplaneExactLoop S S' H k rem).time ≤
          41 * (opt - k + 1) * (H.length + 5) ^ (12 * opt + 23) := by
    intro rem
    induction rem with
    | zero => intro k _ hlt; omega
    | succ rem ih =>
      intro k hk hlt
      have hdec := halfplaneExactDecisionAlg_spec S S' H k
      by_cases hkeq : k = opt
      · subst hkeq
        obtain ⟨Z, hZ, _⟩ := hdec.2.1 Zopt hZoptH hZoptCov (by omega)
        have hvalid := hdec.1 Z hZ
        have hge : opt ≤ memb (toFset S') (toFset Z) := mmgscOpt_le hvalid.1 hvalid.2.1
        refine ⟨Z, ?_, hvalid.1, hvalid.2.1, by omega, ?_⟩
        · simp [halfplaneExactLoop, hZ]
        · simp only [halfplaneExactLoop, TimeM.time_bind, hZ, time_tickRet]
          have ht := hdec.2.2
          have h1 : 1 ≤ (H.length + 5) ^ (12 * opt + 23) :=
            Nat.one_le_pow (12 * opt + 23) (H.length + 5) (by omega)
          have hsub : opt - opt + 1 = 1 := by omega
          rw [hsub]; omega
      · have hnone : (halfplaneExactDecisionAlg S S' H k).ret = none := by
          cases hr : (halfplaneExactDecisionAlg S S' H k).ret with
          | none => rfl
          | some Z =>
            have hv := hdec.1 Z hr
            have hge : opt ≤ memb (toFset S') (toFset Z) := mmgscOpt_le hv.1 hv.2.1
            omega
        obtain ⟨Z, hZ, hZH, hZcov, hZmemb, htime⟩ := ih (k + 1) (by omega) (by omega)
        refine ⟨Z, ?_, hZH, hZcov, hZmemb, ?_⟩
        · simp [halfplaneExactLoop, hnone, hZ]
        · simp only [halfplaneExactLoop, TimeM.time_bind, hnone]
          have ht := hdec.2.2
          have hpow : (H.length + 5) ^ (12 * k + 23) ≤ (H.length + 5) ^ (12 * opt + 23) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hstep : 41 * (opt - k + 1) = 41 + 41 * (opt - (k + 1) + 1) := by omega
          have hmul : 41 * (opt - k + 1) * (H.length + 5) ^ (12 * opt + 23) =
              41 * (H.length + 5) ^ (12 * opt + 23) +
              41 * (opt - (k + 1) + 1) * (H.length + 5) ^ (12 * opt + 23) := by
            rw [hstep, Nat.add_mul]
          omega
  simpa [halfplaneExactAlg] using hloop (H.length + 1) 0 (Nat.zero_le opt) (by omega)

end Papers.arxiv_2305_03985
