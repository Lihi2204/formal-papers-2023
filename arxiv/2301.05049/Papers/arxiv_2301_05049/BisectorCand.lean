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

public import Papers.arxiv_2301_05049.RayShooting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Visibility Queries and Bisector Candidate Enumeration

Using the `O(n)`-space `RayShooter` from `RayShooting.lean`, this module provides:

* `Terrain.isVisibleQuery`: `O(log n)` exact viewpoint-to-terrain visibility queries.
* `Terrain.bisectorCandidatesPair`: `O(log n)` enumeration of all mutually visible intersections
  (`≤ 2` points, exact equality with `Terrain.visibleBisectorPts`) for any pair `i ≠ j`.
* `Terrain.bisectorCandidates`: `O(m^2 log n)`-time, `O(m^2)`-space enumeration of all type-(iii)
  Voronoi visibility map event candidates across a viewpoint set `P` (Section 3.2 of
  `arXiv:2301.05049`).

## Main definitions

* `Terrain.isVisibleQuery`, `Terrain.bisectorCandidatesPair`, `Terrain.bisectorCandidates`.

## Main results

* `Terrain.isVisibleQuery_spec`: exact `O(log n)` viewpoint-to-terrain visibility queries.
* `Terrain.bisectorCandidatesPair_spec`, `Terrain.bisectorCandidates_spec`: exact `O(m^2 log n)`
  candidate bisector enumeration.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean

namespace Terrain

variable {n : ℕ}

/-! ### `O(log n)` Visibility Queries (`isVisibleQuery`) -/

/-- Decide `T.Visible (T.x i) t` for `t ∈ T.domain` in `O(log n)` time using `RayShooter`. -/
noncomputable def isVisibleQuery (T : Terrain n) (rs : RayShooter n) (i : Fin n) (t : ℝ) :
    TimeM ℕ Bool :=
  T.evalHeightM t >>= fun ht ↦
    TimeM.tick 1 >>= fun _ ↦
      by
        classical
        exact if T.x i < t then
          let s := (ht - T.y i) / (t - T.x i)
          let c := T.y i - s * T.x i
          T.firstAboveFrom rs (i.1 + 1) s c true >>= fun
            | none => pure true
            | some v => pure (decide (t ≤ T.x v))
        else if t < T.x i then
          let s := (T.y i - ht) / (T.x i - t)
          let c := T.y i - s * T.x i
          if 0 < i.1 then
            T.lastAboveUpTo rs (i.1 - 1) s c true >>= fun
              | none => pure true
              | some v => pure (decide (T.x v ≤ t))
          else pure true
        else pure true

theorem isVisibleQuery_spec (T : Terrain n) {rs : RayShooter n} (hrs : T.ValidRayShooter rs)
    (i : Fin n) {t : ℝ} (ht : t ∈ T.domain) :
    (T.isVisibleQuery rs i t).time ≤ 14 * Nat.clog 2 n + 6 ∧
    ((T.isVisibleQuery rs i t).ret = true ↔ T.Visible (T.x i) t) := by
  classical
  obtain ⟨he_t, he_r⟩ := T.evalHeightM_spec ht
  unfold isVisibleQuery
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, he_r]
  split_ifs with hlt hgt hi0
  · set s := (T.height t - T.y i) / (t - T.x i)
    set c := T.y i - s * T.x i
    have hdxt : 0 < t - T.x i := sub_pos.mpr hlt
    have hq := T.firstAboveFrom_spec hrs (i.1 + 1) s c true
    dsimp only at hq
    have hab_iff : ∀ j : Fin n, i < j →
        (T.aboveLine s c true j ↔
          ¬ ((T.y j - T.y i) * (t - T.x i) ≤ (T.height t - T.y i) * (T.x j - T.x i))) := by
      intro j hij
      simp only [aboveLine_true_iff, not_le]
      have hmul : (s * T.x j + c - T.y j) * (t - T.x i) =
          (T.height t - T.y i) * (T.x j - T.x i) - (T.y j - T.y i) * (t - T.x i) := by
        dsimp only [s, c]; field_simp [ne_of_gt hdxt]; ring
      constructor <;> intro h <;> nlinarith
    cases hres : (T.firstAboveFrom rs (i.1 + 1) s c true).ret with
    | none =>
      rw [hres] at hq
      simp only [TimeM.time_bind, TimeM.ret_bind, hres, TimeM.time_pure, TimeM.ret_pure, true_iff]
      refine ⟨by omega, (T.visible_right_iff_vertices ht hlt).mpr fun j hij _ ↦ ?_⟩
      by_contra hnot
      exact hq.2 j (Nat.succ_le_of_lt hij) ((hab_iff j hij).mpr hnot)
    | some v =>
      rw [hres] at hq
      simp only [TimeM.time_bind, TimeM.ret_bind, hres, TimeM.time_pure, TimeM.ret_pure,
        decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      rw [T.visible_right_iff_vertices ht hlt]
      constructor
      · intro htv j hij hjt
        have hjv : j < v := T.x_strictMono.lt_iff_lt.mp (lt_of_lt_of_le hjt htv)
        by_contra hnot
        exact hq.2.2.2 j (Nat.succ_le_of_lt hij) hjv ((hab_iff j hij).mpr hnot)
      · intro hall
        by_contra hnot
        exact ((hab_iff v (Nat.lt_of_succ_le hq.2.1)).mp hq.2.2.1)
          (hall v (Nat.lt_of_succ_le hq.2.1) (lt_of_not_ge hnot))
  · set s := (T.y i - T.height t) / (T.x i - t)
    set c := T.y i - s * T.x i
    have hdxt : 0 < T.x i - t := sub_pos.mpr hgt
    have hab_iff : ∀ j : Fin n, j < i →
        (T.aboveLine s c true j ↔
          ¬ ((T.y j - T.y i) * (T.x i - t) ≤ (T.height t - T.y i) * (T.x i - T.x j))) := by
      intro j hji
      simp only [aboveLine_true_iff, not_le]
      have hmul : (s * T.x j + c - T.y j) * (T.x i - t) =
          (T.height t - T.y i) * (T.x i - T.x j) - (T.y j - T.y i) * (T.x i - t) := by
        dsimp only [s, c]; field_simp [ne_of_gt hdxt]; ring
      constructor <;> intro h <;> nlinarith
    have hq := T.lastAboveUpTo_spec hrs (i.1 - 1) (by omega) s c true
    dsimp only at hq
    cases hres : (T.lastAboveUpTo rs (i.1 - 1) s c true).ret with
    | none =>
      rw [hres] at hq
      simp only [TimeM.time_bind, TimeM.ret_bind, hres, TimeM.time_pure, TimeM.ret_pure, true_iff]
      refine ⟨by omega, (T.visible_left_iff_vertices ht hgt).mpr fun j hji _ ↦ ?_⟩
      by_contra hnot
      exact hq.2 j (by omega) ((hab_iff j hji).mpr hnot)
    | some v =>
      rw [hres] at hq
      simp only [TimeM.time_bind, TimeM.ret_bind, hres, TimeM.time_pure, TimeM.ret_pure,
        decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      rw [T.visible_left_iff_vertices ht hgt]
      constructor
      · intro hvt j hji htj
        have hvj : v < j := T.x_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hvt htj)
        by_contra hnot
        exact hq.2.2.2 j (by omega) hvj ((hab_iff j hji).mpr hnot)
      · intro hall
        by_contra hnot
        exact ((hab_iff v (by change v.1 < i.1; omega)).mp hq.2.2.1)
          (hall v (by change v.1 < i.1; omega) (lt_of_not_ge hnot))
  · simp only [TimeM.time_pure, TimeM.ret_pure, true_iff]
    refine ⟨by omega, (T.visible_left_iff_vertices ht hgt).mpr fun j hji _ ↦ ?_⟩
    change j.1 < i.1 at hji; omega
  · have heq : t = T.x i := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
    subst heq
    simp only [TimeM.time_pure, TimeM.ret_pure, true_iff]
    exact ⟨by omega, T.visible_self ht⟩

/-! ### `O(log n)` Bisector Candidate Queries (`bisectorCandidatesPair` & `bisectorCandidates`) -/

/-- Given `i ≠ j` with `T.y i < T.y j`, find the unique candidate bisector intersections
to the right and left of `p_i`, filter by mutual visibility, and return the exact set
`T.visibleBisectorPts i j` (at most 2 points) in `O(log n)` time. -/
noncomputable def bisectorCandidatesOrdered (T : Terrain n) (rs : RayShooter n)
    (i j : Fin n) : TimeM ℕ (List ℝ) :=
  let a := -(T.x j - T.x i) / (T.y j - T.y i)
  let b := ((T.x j) ^ 2 + (T.y j) ^ 2 - (T.x i) ^ 2 - (T.y i) ^ 2) / (2 * (T.y j - T.y i))
  T.firstAboveFrom rs (i.1 + 1) a b false >>= fun optR ↦
    (match optR with
      | none => pure []
      | some v =>
          if hv0 : 0 < v.1 then
            let k := v.1 - 1
            let hk : k + 1 < n := by omega
            let sE := T.edgeSlope k hk
            let x1 := T.x ⟨k, by omega⟩
            let y1 := T.y ⟨k, by omega⟩
            let qR := x1 + (a * x1 + b - y1) / (sE - a)
            T.isVisibleQuery rs i qR >>= fun vi ↦
              T.isVisibleQuery rs j qR >>= fun vj ↦
                pure (if vi && vj then [qR] else [])
          else pure []) >>= fun listR ↦
      (if 0 < i.1 then
        T.lastAboveUpTo rs (i.1 - 1) a b false >>= fun optL ↦
          match optL with
          | none => pure []
          | some v =>
              if hv1 : v.1 + 1 < n then
                let sE := T.edgeSlope v.1 hv1
                let qL := T.x v + (T.y v - (a * T.x v + b)) / (a - sE)
                T.isVisibleQuery rs i qL >>= fun vi ↦
                  T.isVisibleQuery rs j qL >>= fun vj ↦
                    pure (if vi && vj then [qL] else [])
              else pure []
      else pure []) >>= fun listL ↦
        pure (listL ++ listR)

/-- Find all mutually visible intersections of `b_{i, j}` with `T` for any `i ≠ j` in `O(log n)`. -/
noncomputable def bisectorCandidatesPair (T : Terrain n) (rs : RayShooter n)
    (i j : Fin n) : TimeM ℕ (List ℝ) := by
  classical
  exact if T.y i = T.y j then
    let q := (T.x i + T.x j) / 2
    T.isVisibleQuery rs i q >>= fun vi ↦
      T.isVisibleQuery rs j q >>= fun vj ↦
        pure (if vi && vj then [q] else [])
  else if T.y i < T.y j then
    T.bisectorCandidatesOrdered rs i j
  else
    T.bisectorCandidatesOrdered rs j i

private theorem perpBisector_iff_line (T : Terrain n) {i j : Fin n} (hy : T.y i < T.y j) (q : ℝ) :
    let a := -(T.x j - T.x i) / (T.y j - T.y i)
    let b := ((T.x j) ^ 2 + (T.y j) ^ 2 - (T.x i) ^ 2 - (T.y i) ^ 2) / (2 * (T.y j - T.y i))
    T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j) ↔
      T.height q = a * q + b := by
  intro a b
  rw [T.point_mem_perpBisector_iff]
  have hdy : 0 < T.y j - T.y i := sub_pos.mpr hy
  have hdy_ne : T.y j - T.y i ≠ 0 := ne_of_gt hdy
  have hident : (q - T.x i) ^ 2 + (T.height q - T.y i) ^ 2 -
      ((q - T.x j) ^ 2 + (T.height q - T.y j) ^ 2) =
      2 * (T.y j - T.y i) * (T.height q - (a * q + b)) := by
    dsimp only [a, b]; field_simp [hdy_ne]; ring
  constructor
  · intro h
    have h0 : 2 * (T.y j - T.y i) * (T.height q - (a * q + b)) = 0 := by linarith
    have := (mul_eq_zero.mp h0).resolve_left (by positivity)
    linarith
  · intro h; rw [h] at hident ⊢; rw [sub_self, mul_zero] at hident; linarith

private theorem bisector_above_lower_vertex (T : Terrain n) {i j : Fin n} (hy : T.y i < T.y j) :
    let a := -(T.x j - T.x i) / (T.y j - T.y i)
    let b := ((T.x j) ^ 2 + (T.y j) ^ 2 - (T.x i) ^ 2 - (T.y i) ^ 2) / (2 * (T.y j - T.y i))
    T.y i < a * T.x i + b := by
  intro a b
  have hdy : 0 < T.y j - T.y i := sub_pos.mpr hy
  have hident : 2 * (T.y j - T.y i) * ((a * T.x i + b) - T.y i) =
      (T.x j - T.x i) ^ 2 + (T.y j - T.y i) ^ 2 := by
    dsimp only [a, b]; field_simp [ne_of_gt hdy]; ring
  have hpos : 0 < (T.x j - T.x i) ^ 2 + (T.y j - T.y i) ^ 2 := by positivity
  nlinarith

private theorem not_visible_past_line_hit_right (T : Terrain n) {i : Fin n} {a b q1 q2 : ℝ}
    (hbelow : T.y i < a * T.x i + b) (hq1 : T.x i < q1) (hq12 : q1 < q2)
    (h1 : T.height q1 = a * q1 + b) (h2 : T.height q2 = a * q2 + b) :
    ¬ T.Visible (T.x i) q2 := by
  intro hvis
  have hc := ((T.visible_iff_cross_le (lt_trans hq1 hq12)).mp hvis).2.2 q1
    ⟨le_of_lt hq1, le_of_lt hq12⟩
  rw [T.height_vertex i, h1, h2] at hc
  have hident : (a * q1 + b - T.y i) * (q2 - T.x i) - (a * q2 + b - T.y i) * (q1 - T.x i) =
      ((a * T.x i + b) - T.y i) * (q2 - q1) := by ring
  nlinarith

private theorem not_visible_past_line_hit_left (T : Terrain n) {i : Fin n} {a b q1 q2 : ℝ}
    (hbelow : T.y i < a * T.x i + b) (hq21 : q2 < q1) (hq1 : q1 < T.x i)
    (h1 : T.height q1 = a * q1 + b) (h2 : T.height q2 = a * q2 + b) :
    ¬ T.Visible (T.x i) q2 := by
  intro hvis
  rw [T.visible_comm] at hvis
  have hc := ((T.visible_iff_cross_le (lt_trans hq21 hq1)).mp hvis).2.2 q1
    ⟨le_of_lt hq21, le_of_lt hq1⟩
  rw [T.height_vertex i, h1, h2] at hc
  have hident : (a * q1 + b - (a * q2 + b)) * (T.x i - q2) -
      (T.y i - (a * q2 + b)) * (q1 - q2) =
      ((a * T.x i + b) - T.y i) * (q1 - q2) := by ring
  nlinarith

private theorem height_lt_line_of_verts_lt (T : Terrain n) {a b : ℝ} {lo hi : ℕ}
    (hle : lo ≤ hi) (hhi : hi < n)
    (hverts : ∀ u : Fin n, lo ≤ u.1 → u.1 ≤ hi → T.y u < a * T.x u + b)
    {q : ℝ} (hq1 : T.x ⟨lo, by omega⟩ ≤ q) (hq2 : q ≤ T.x ⟨hi, hhi⟩) :
    T.height q < a * q + b := by
  have hdom : q ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.xMin_le_x _) hq1, le_trans hq2 (T.x_le_xMax _)⟩
  obtain ⟨k, hk1, hk2⟩ := T.exists_edge_of_mem_domain hdom
  have hk_lt : k.1 + 1 < n := by have := T.hn; omega
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · rw [T.height_vertex]; exact hverts ⟨lo, by omega⟩ le_rfl hle
  · rcases eq_or_lt_of_le hq2 with rfl | hq2_lt
    · rw [T.height_vertex]; exact hverts ⟨hi, hhi⟩ hle le_rfl
    · have hk_lo : lo ≤ k.1 := by
        by_contra hlt
        have : T.x ⟨k.1 + 1, hk_lt⟩ ≤ T.x ⟨lo, by omega⟩ :=
          T.x_strictMono.monotone (show k.1 + 1 ≤ lo by omega)
        linarith
      have hk_hi : k.1 + 1 ≤ hi := by
        by_contra hgt
        have : T.x ⟨hi, hhi⟩ ≤ T.x ⟨k.1, by omega⟩ :=
          T.x_strictMono.monotone (show hi ≤ k.1 by omega)
        linarith
      have h1 := hverts ⟨k.1, by omega⟩ hk_lo (show k.1 ≤ hi by omega)
      have h2 := hverts ⟨k.1 + 1, hk_lt⟩ (show lo ≤ k.1 + 1 by omega) hk_hi
      rw [T.height_eq_edgeLine hk_lt hk1 hk2, T.edgeLine_apply]
      have hdx : 0 < T.x ⟨k.1 + 1, hk_lt⟩ - T.x ⟨k.1, by omega⟩ :=
        sub_pos.mpr (T.x_strictMono (show (⟨k.1, by omega⟩ : Fin n) < ⟨k.1 + 1, hk_lt⟩ by
          change k.1 < k.1 + 1; omega))
      have hident : (T.y ⟨k.1, by omega⟩ + T.edgeSlope k.1 hk_lt * (q - T.x ⟨k.1, by omega⟩) -
          (a * q + b)) * (T.x ⟨k.1 + 1, hk_lt⟩ - T.x ⟨k.1, by omega⟩) =
          (T.y ⟨k.1, by omega⟩ - (a * T.x ⟨k.1, by omega⟩ + b)) *
            (T.x ⟨k.1 + 1, hk_lt⟩ - q) +
          (T.y ⟨k.1 + 1, hk_lt⟩ - (a * T.x ⟨k.1 + 1, hk_lt⟩ + b)) *
            (q - T.x ⟨k.1, by omega⟩) := by
        rw [T.edgeSlope_eq]; field_simp [ne_of_gt hdx]; ring
      rcases eq_or_lt_of_le hk1 with hq_eq | hq_gt
      · rw [← hq_eq, sub_self, mul_zero, add_zero]; exact h1
      · have hm1 : (T.y ⟨k.1, by omega⟩ - (a * T.x ⟨k.1, by omega⟩ + b)) *
            (T.x ⟨k.1 + 1, hk_lt⟩ - q) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have hm2 : (T.y ⟨k.1 + 1, hk_lt⟩ - (a * T.x ⟨k.1 + 1, hk_lt⟩ + b)) *
            (q - T.x ⟨k.1, by omega⟩) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (by linarith)
        nlinarith

private theorem bisectorCandidatesOrdered_spec (T : Terrain n) {rs : RayShooter n}
    (hrs : T.ValidRayShooter rs) {i j : Fin n} (hy : T.y i < T.y j) :
    let res := T.bisectorCandidatesOrdered rs i j
    res.time ≤ 82 * Nat.clog 2 n + 32 ∧
    res.ret.length ≤ 2 ∧
    (∀ q, q ∈ res.ret ↔ q ∈ T.visibleBisectorPts i j) := by
  set a := -(T.x j - T.x i) / (T.y j - T.y i)
  set b := ((T.x j) ^ 2 + (T.y j) ^ 2 - (T.x i) ^ 2 - (T.y i) ^ 2) / (2 * (T.y j - T.y i))
  have hbelow : T.y i < a * T.x i + b := T.bisector_above_lower_vertex hy
  have hqR := T.firstAboveFrom_spec hrs (i.1 + 1) a b false
  dsimp only at hqR
  -- Analyze right sub-computation
  set compR : TimeM ℕ (List ℝ) := match (T.firstAboveFrom rs (i.1 + 1) a b false).ret with
    | none => pure []
    | some v =>
        if hv0 : 0 < v.1 then
          let k := v.1 - 1
          let hk : k + 1 < n := by omega
          let sE := T.edgeSlope k hk
          let x1 := T.x ⟨k, by omega⟩
          let y1 := T.y ⟨k, by omega⟩
          let qR := x1 + (a * x1 + b - y1) / (sE - a)
          T.isVisibleQuery rs i qR >>= fun vi ↦
            T.isVisibleQuery rs j qR >>= fun vj ↦
              pure (if vi && vj then [qR] else [])
        else pure []
  have hcompR : compR.time ≤ 28 * Nat.clog 2 n + 12 ∧ compR.ret.length ≤ 1 ∧
      (∀ q, q ∈ compR.ret ↔ T.x i < q ∧ q ∈ T.visibleBisectorPts i j) := by
    cases hresR : (T.firstAboveFrom rs (i.1 + 1) a b false).ret with
    | none =>
      rw [hresR] at hqR
      simp only [compR, hresR, TimeM.time_pure, TimeM.ret_pure, List.length_nil, Nat.zero_le,
        List.not_mem_nil, false_iff, not_and, true_and]
      intro q hxq hmem
      have hdom := (T.mem_visibleBisectorPts_iff.mp hmem).1
      have hline := (T.perpBisector_iff_line hy q).mp (T.mem_visibleBisectorPts_iff.mp hmem).2.1
      have hlt := T.height_lt_line_of_verts_lt (lo := i.1) (hi := n - 1) (by omega)
        (by have := T.hn; omega) (fun u hu1 _ ↦ by
          rcases eq_or_lt_of_le hu1 with heq | hlt
          · have : u = i := by ext; exact heq.symm
            rw [this]; exact hbelow
          · exact lt_of_not_ge
              (by simpa [aboveLine_false_iff] using hqR.2 u (Nat.succ_le_of_lt hlt)))
        (le_of_lt hxq) (by
          have hlast : (⟨n - 1, by have := T.hn; omega⟩ : Fin n) = T.lastIdx := by
            ext; simp [lastIdx_val]
          rw [hlast, ← T.xMax_eq]; exact (T.mem_domain_iff.mp hdom).2)
      linarith
    | some v =>
      rw [hresR] at hqR
      have hv0 : 0 < v.1 := by omega
      simp only [compR, hresR, hv0, ↓reduceDIte]
      set k := v.1 - 1
      have hk : k + 1 < n := by omega
      have hvk : (⟨k + 1, hk⟩ : Fin n) = v := by ext; simp [k]; omega
      set sE := T.edgeSlope k hk
      set x1 := T.x ⟨k, by omega⟩
      set y1 := T.y ⟨k, by omega⟩
      set qR := x1 + (a * x1 + b - y1) / (sE - a)
      have hy1_lt : y1 < a * x1 + b := by
        by_cases hki : k = i.1
        · have : (⟨k, by omega⟩ : Fin n) = i := by ext; exact hki
          simpa [x1, y1, this] using hbelow
        · have := hqR.2.2.2 ⟨k, by omega⟩ (show i.1 + 1 ≤ k by omega) (by change k < v.1; omega)
          simpa [aboveLine_false_iff, x1, y1] using this
      have hyv_ge : a * T.x v + b ≤ T.y v := by simpa [aboveLine_false_iff] using hqR.2.2.1
      have hdx : 0 < T.x v - x1 :=
        sub_pos.mpr (T.x_strictMono (show (⟨k, by omega⟩ : Fin n) < v by change k < v.1; omega))
      have hsE_eq : sE = (T.y v - y1) / (T.x v - x1) := by
        dsimp only [sE, x1, y1]; rw [T.edgeSlope_eq, hvk]
      have hsE_gt : 0 < sE - a := by
        have h1 : (sE - a) * (T.x v - x1) = (T.y v - (a * T.x v + b)) + (a * x1 + b - y1) := by
          rw [hsE_eq]; field_simp [ne_of_gt hdx]; ring
        nlinarith
      have hqR_gt : x1 < qR := by
        dsimp only [qR]
        have : 0 < (a * x1 + b - y1) / (sE - a) := div_pos (by linarith) hsE_gt
        linarith
      have hqR_le : qR ≤ T.x v := by
        have h1 : (a * x1 + b - y1) ≤ (T.x v - x1) * (sE - a) := by
          rw [hsE_eq]; field_simp [ne_of_gt hdx]; nlinarith
        have h2 : (a * x1 + b - y1) / (sE - a) ≤ T.x v - x1 := (div_le_iff₀ hsE_gt).mpr h1
        dsimp only [qR]; linarith
      have hqR_dom : qR ∈ T.domain := T.mem_domain_iff.mpr
        ⟨le_trans (T.xMin_le_x _) (le_of_lt hqR_gt), le_trans hqR_le (T.x_le_xMax _)⟩
      have hqR_xi : T.x i < qR :=
        lt_of_le_of_lt (T.x_strictMono.monotone (show i ≤ ⟨k, by omega⟩ by change i.1 ≤ k; omega))
          hqR_gt
      have hqR_ht : T.height qR = a * qR + b := by
        rw [T.height_eq_edgeLine hk (le_of_lt hqR_gt) (by rw [hvk]; exact hqR_le),
          T.edgeLine_apply]
        have hne : T.edgeSlope k hk - a ≠ 0 := ne_of_gt hsE_gt
        dsimp only [qR, sE, x1, y1]; field_simp [hne]; ring
      have hvi := T.isVisibleQuery_spec hrs i hqR_dom
      have hvj := T.isVisibleQuery_spec hrs j hqR_dom
      simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨by omega, by split_ifs <;> simp, fun q ↦ ?_⟩
      constructor
      · intro hq_in
        split_ifs at hq_in with hboth
        · simp only [List.mem_singleton] at hq_in; subst hq_in
          have h1 := ((Bool.and_eq_true ..).mp hboth).1
          have h2 := ((Bool.and_eq_true ..).mp hboth).2
          exact ⟨hqR_xi, T.mem_visibleBisectorPts_iff.mpr
            ⟨hqR_dom, (T.perpBisector_iff_line hy qR).mpr hqR_ht, hvi.2.mp h1, hvj.2.mp h2⟩⟩
        · simp at hq_in
      · rintro ⟨hxq, hmem⟩
        obtain ⟨hq_dom, hbis, hvis_i, hvis_j⟩ := T.mem_visibleBisectorPts_iff.mp hmem
        have hq_ht := (T.perpBisector_iff_line hy q).mp hbis
        have hq_eq : q = qR := by
          rcases lt_trichotomy q qR with hlt | heq | hgt
          · exfalso
            by_cases hqk : q ≤ x1
            · have hlt' := T.height_lt_line_of_verts_lt (lo := i.1) (hi := k) (by omega)
                (by omega) (fun u hu1 hu2 ↦ by
                  rcases eq_or_lt_of_le hu1 with heq' | hlt1
                  · have : u = i := by ext; exact heq'.symm
                    rw [this]; exact hbelow
                  · exact lt_of_not_ge (by
                      simpa [aboveLine_false_iff] using hqR.2.2.2 u (Nat.succ_le_of_lt hlt1)
                        (by change u.1 < v.1; omega)))
                (le_of_lt hxq) hqk
              linarith
            · have hx1_lt : x1 < q := lt_of_not_ge hqk
              have hq_edge : T.height q = y1 + sE * (q - x1) := by
                rw [T.height_eq_edgeLine hk (le_of_lt hx1_lt)
                  (by rw [hvk]; exact le_trans (le_of_lt hlt) hqR_le), T.edgeLine_apply]
              have : (sE - a) * (q - qR) = 0 := by
                have hqR_e : y1 + sE * (qR - x1) = a * qR + b := by
                  rw [← hqR_ht, T.height_eq_edgeLine hk (le_of_lt hqR_gt)
                    (by rw [hvk]; exact hqR_le), T.edgeLine_apply]
                linarith
              nlinarith
          · exact heq
          · exact absurd hvis_i (T.not_visible_past_line_hit_right hbelow hqR_xi hgt hqR_ht hq_ht)
        subst hq_eq
        have hboth : ((T.isVisibleQuery rs i qR).ret && (T.isVisibleQuery rs j qR).ret) = true :=
          Bool.and_eq_true_iff.mpr ⟨hvi.2.mpr hvis_i, hvj.2.mpr hvis_j⟩
        simp [hboth]
  -- Analyze left sub-computation
  set compL : TimeM ℕ (List ℝ) :=
    if 0 < i.1 then
      T.lastAboveUpTo rs (i.1 - 1) a b false >>= fun optL ↦
        match optL with
        | none => pure []
        | some v =>
            if hv1 : v.1 + 1 < n then
              let sE := T.edgeSlope v.1 hv1
              let qL := T.x v + (T.y v - (a * T.x v + b)) / (a - sE)
              T.isVisibleQuery rs i qL >>= fun vi ↦
                T.isVisibleQuery rs j qL >>= fun vj ↦
                  pure (if vi && vj then [qL] else [])
            else pure []
    else pure []
  have hcompL : compL.time ≤ 41 * Nat.clog 2 n + 16 ∧ compL.ret.length ≤ 1 ∧
      (∀ q, q ∈ compL.ret ↔ q < T.x i ∧ q ∈ T.visibleBisectorPts i j) := by
    by_cases hi0 : 0 < i.1
    · have hqL := T.lastAboveUpTo_spec hrs (i.1 - 1) (by omega) a b false
      dsimp only at hqL
      simp only [compL, hi0, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
      cases hresL : (T.lastAboveUpTo rs (i.1 - 1) a b false).ret with
      | none =>
        rw [hresL] at hqL
        simp only [TimeM.time_pure, TimeM.ret_pure, List.length_nil, Nat.zero_le,
          List.not_mem_nil, false_iff, not_and, true_and]
        refine ⟨by omega, fun q hqx hmem ↦ ?_⟩
        have hdom := (T.mem_visibleBisectorPts_iff.mp hmem).1
        have hline := (T.perpBisector_iff_line hy q).mp (T.mem_visibleBisectorPts_iff.mp hmem).2.1
        have hlt := T.height_lt_line_of_verts_lt (lo := 0) (hi := i.1) (Nat.zero_le _) i.2
          (fun u _ hu2 ↦ by
            rcases eq_or_lt_of_le hu2 with heq | hlt
            · have : u = i := by ext; exact heq
              rw [this]; exact hbelow
            · exact lt_of_not_ge (by simpa [aboveLine_false_iff] using hqL.2 u (by omega)))
          (by
            have h0 : (⟨0, by have := T.hn; omega⟩ : Fin n) = T.firstIdx := by
              ext; simp [firstIdx_val]
            rw [h0, ← T.xMin_eq]; exact (T.mem_domain_iff.mp hdom).1)
          (le_of_lt hqx)
        linarith
      | some v =>
        rw [hresL] at hqL
        have hv1 : v.1 + 1 < n := by omega
        simp only [hv1, ↓reduceDIte]
        set sE := T.edgeSlope v.1 hv1
        set qL := T.x v + (T.y v - (a * T.x v + b)) / (a - sE)
        have hyv_ge : a * T.x v + b ≤ T.y v := by simpa [aboveLine_false_iff] using hqL.2.2.1
        have hy1_lt : T.y ⟨v.1 + 1, hv1⟩ < a * T.x ⟨v.1 + 1, hv1⟩ + b := by
          by_cases hv_i : v.1 + 1 = i.1
          · have : (⟨v.1 + 1, hv1⟩ : Fin n) = i := by ext; exact hv_i
            rw [this]; exact hbelow
          · have := hqL.2.2.2 ⟨v.1 + 1, hv1⟩ (show v.1 + 1 ≤ i.1 - 1 by omega)
              (by change v.1 < v.1 + 1; omega)
            simpa [aboveLine_false_iff] using this
        have hdx : 0 < T.x ⟨v.1 + 1, hv1⟩ - T.x v :=
          sub_pos.mpr (T.x_strictMono (show v < ⟨v.1 + 1, hv1⟩ by change v.1 < v.1 + 1; omega))
        have hsE_eq : sE = (T.y ⟨v.1 + 1, hv1⟩ - T.y v) / (T.x ⟨v.1 + 1, hv1⟩ - T.x v) :=
          T.edgeSlope_eq v.1 hv1
        have hsE_lt : 0 < a - sE := by
          have h1 : (a - sE) * (T.x ⟨v.1 + 1, hv1⟩ - T.x v) =
              (T.y v - (a * T.x v + b)) +
              (a * T.x ⟨v.1 + 1, hv1⟩ + b - T.y ⟨v.1 + 1, hv1⟩) := by
            rw [hsE_eq]; field_simp [ne_of_gt hdx]; ring
          nlinarith
        have hqL_ge : T.x v ≤ qL := by
          dsimp only [qL]
          have : 0 ≤ (T.y v - (a * T.x v + b)) / (a - sE) :=
            div_nonneg (by linarith) (le_of_lt hsE_lt)
          linarith
        have hqL_lt : qL < T.x ⟨v.1 + 1, hv1⟩ := by
          have h1 : T.y v - (a * T.x v + b) < (T.x ⟨v.1 + 1, hv1⟩ - T.x v) * (a - sE) := by
            rw [hsE_eq]; field_simp [ne_of_gt hdx]; nlinarith
          have h2 : (T.y v - (a * T.x v + b)) / (a - sE) < T.x ⟨v.1 + 1, hv1⟩ - T.x v :=
            (div_lt_iff₀ hsE_lt).mpr h1
          dsimp only [qL]; linarith
        have hqL_dom : qL ∈ T.domain := T.mem_domain_iff.mpr
          ⟨le_trans (T.xMin_le_x _) hqL_ge, le_trans (le_of_lt hqL_lt) (T.x_le_xMax _)⟩
        have hqL_xi : qL < T.x i :=
          lt_of_lt_of_le hqL_lt
            (T.x_strictMono.monotone (show ⟨v.1 + 1, hv1⟩ ≤ i by change v.1 + 1 ≤ i.1; omega))
        have hqL_ht : T.height qL = a * qL + b := by
          rw [T.height_eq_edgeLine hv1 hqL_ge (le_of_lt hqL_lt), T.edgeLine_apply]
          have hne : a - T.edgeSlope v.1 hv1 ≠ 0 := ne_of_gt hsE_lt
          simp only [Fin.eta]
          dsimp only [qL, sE]; field_simp [hne]; ring
        have hvi := T.isVisibleQuery_spec hrs i hqL_dom
        have hvj := T.isVisibleQuery_spec hrs j hqL_dom
        simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨by omega, by split_ifs <;> simp, fun q ↦ ?_⟩
        constructor
        · intro hq_in
          split_ifs at hq_in with hboth
          · simp only [List.mem_singleton] at hq_in; subst hq_in
            have h1 := ((Bool.and_eq_true ..).mp hboth).1
            have h2 := ((Bool.and_eq_true ..).mp hboth).2
            exact ⟨hqL_xi, T.mem_visibleBisectorPts_iff.mpr
              ⟨hqL_dom, (T.perpBisector_iff_line hy qL).mpr hqL_ht, hvi.2.mp h1, hvj.2.mp h2⟩⟩
          · simp at hq_in
        · rintro ⟨hqx, hmem⟩
          obtain ⟨hq_dom, hbis, hvis_i, hvis_j⟩ := T.mem_visibleBisectorPts_iff.mp hmem
          have hq_ht := (T.perpBisector_iff_line hy q).mp hbis
          have hq_eq : q = qL := by
            rcases lt_trichotomy q qL with hlt | heq | hgt
            · exact absurd hvis_i
                (T.not_visible_past_line_hit_left hbelow hlt hqL_xi hqL_ht hq_ht)
            · exact heq
            · exfalso
              by_cases hqv1 : T.x ⟨v.1 + 1, hv1⟩ ≤ q
              · have hlt' := T.height_lt_line_of_verts_lt (lo := v.1 + 1) (hi := i.1) (by omega)
                  i.2 (fun u hu1 hu2 ↦ by
                    rcases eq_or_lt_of_le hu2 with heq' | hlt2
                    · have : u = i := by ext; exact heq'
                      rw [this]; exact hbelow
                    · exact lt_of_not_ge (by
                        simpa [aboveLine_false_iff] using hqL.2.2.2 u (by omega)
                          (by change v.1 < u.1; omega)))
                  hqv1 (le_of_lt hqx)
                linarith
              · have hq_lt1 : q < T.x ⟨v.1 + 1, hv1⟩ := lt_of_not_ge hqv1
                have hq_edge : T.height q = T.y v + sE * (q - T.x v) := by
                  rw [T.height_eq_edgeLine hv1 (le_trans hqL_ge (le_of_lt hgt)) (le_of_lt hq_lt1),
                    T.edgeLine_apply]
                have hqL_e : T.y v + sE * (qL - T.x v) = a * qL + b := by
                  rw [← hqL_ht, T.height_eq_edgeLine hv1 hqL_ge (le_of_lt hqL_lt), T.edgeLine_apply]
                nlinarith
          subst hq_eq
          have hboth : ((T.isVisibleQuery rs i qL).ret && (T.isVisibleQuery rs j qL).ret) = true :=
            Bool.and_eq_true_iff.mpr ⟨hvi.2.mpr hvis_i, hvj.2.mpr hvis_j⟩
          simp [hboth]
    · simp only [compL, hi0, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, List.length_nil,
        Nat.zero_le, List.not_mem_nil, false_iff, not_and, true_and]
      intro q hqx hmem
      have hdom := (T.mem_domain_iff.mp (T.mem_visibleBisectorPts_iff.mp hmem).1).1
      have hi_eq : i = T.firstIdx := by ext; simp [firstIdx_val]; omega
      rw [hi_eq, ← T.xMin_eq] at hqx; linarith
  -- Combine left and right lists
  unfold bisectorCandidatesOrdered
  simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
    List.length_append, List.mem_append]
  change (T.firstAboveFrom rs (i.1 + 1) a b false).time +
      (compR.time + (compL.time + 0)) ≤ _ ∧
    compL.ret.length + compR.ret.length ≤ 2 ∧
    ∀ q, (q ∈ compL.ret ∨ q ∈ compR.ret) ↔ q ∈ T.visibleBisectorPts i j
  refine ⟨by have := hqR.1; omega, by omega, fun q ↦ ?_⟩
  rw [hcompL.2.2 q, hcompR.2.2 q]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro hmem
    rcases lt_trichotomy q (T.x i) with hlt | rfl | hgt
    · exact Or.inl ⟨hlt, hmem⟩
    · exfalso
      have hline :=
        (T.perpBisector_iff_line hy (T.x i)).mp (T.mem_visibleBisectorPts_iff.mp hmem).2.1
      rw [T.height_vertex] at hline; linarith
    · exact Or.inr ⟨hgt, hmem⟩

theorem bisectorCandidatesPair_spec (T : Terrain n) {rs : RayShooter n}
    (hrs : T.ValidRayShooter rs) {i j : Fin n} (hij : i ≠ j) :
    (T.bisectorCandidatesPair rs i j).time ≤ 82 * Nat.clog 2 n + 32 ∧
    (T.bisectorCandidatesPair rs i j).ret.length ≤ 2 ∧
    (∀ q, q ∈ (T.bisectorCandidatesPair rs i j).ret ↔ q ∈ T.visibleBisectorPts i j) := by
  classical
  unfold bisectorCandidatesPair
  split_ifs with heq hlt
  · set q := (T.x i + T.x j) / 2
    have hdom : q ∈ T.domain := by
      have hi := T.mem_domain_iff.mp (T.x_mem_domain i)
      have hj := T.mem_domain_iff.mp (T.x_mem_domain j)
      exact T.mem_domain_iff.mpr ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith⟩
    have hvi := T.isVisibleQuery_spec hrs i hdom
    have hvj := T.isVisibleQuery_spec hrs j hdom
    have hbis_iff : ∀ t : ℝ,
        T.point t ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j) ↔ t = q := by
      intro t
      rw [T.point_mem_perpBisector_iff, heq]
      have hne : T.x i - T.x j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hij (T.x_injective h))
      have hident : (t - T.x i) ^ 2 + (T.height t - T.y j) ^ 2 -
          ((t - T.x j) ^ 2 + (T.height t - T.y j) ^ 2) =
          -2 * (T.x i - T.x j) * (t - q) := by dsimp only [q]; ring
      constructor
      · intro h
        have h0 : -2 * (T.x i - T.x j) * (t - q) = 0 := by linarith
        have := (mul_eq_zero.mp h0).resolve_left (by
          intro hz; exact hne ((mul_eq_zero.mp hz).resolve_left (by norm_num)))
        linarith
      · intro rfl; linarith
    simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨by omega, by split_ifs <;> simp, fun t ↦ ?_⟩
    constructor
    · intro ht_in
      split_ifs at ht_in with hboth
      · simp only [List.mem_singleton] at ht_in; subst ht_in
        have h1 := ((Bool.and_eq_true ..).mp hboth).1
        have h2 := ((Bool.and_eq_true ..).mp hboth).2
        exact T.mem_visibleBisectorPts_iff.mpr
          ⟨hdom, (hbis_iff q).mpr rfl, hvi.2.mp h1, hvj.2.mp h2⟩
      · simp at ht_in
    · intro hmem
      obtain ⟨_, hbis, hvis_i, hvis_j⟩ := T.mem_visibleBisectorPts_iff.mp hmem
      have htq : t = q := (hbis_iff t).mp hbis
      subst htq
      have hboth : ((T.isVisibleQuery rs i q).ret && (T.isVisibleQuery rs j q).ret) = true :=
        Bool.and_eq_true_iff.mpr ⟨hvi.2.mpr hvis_i, hvj.2.mpr hvis_j⟩
      simp [hboth]
  · exact T.bisectorCandidatesOrdered_spec hrs hlt
  · have hgt : T.y j < T.y i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hspec := T.bisectorCandidatesOrdered_spec hrs hgt
    refine ⟨hspec.1, hspec.2.1, fun q ↦ ?_⟩
    rw [hspec.2.2 q, T.mem_visibleBisectorPts_iff, T.mem_visibleBisectorPts_iff,
      AffineSubspace.perpBisector_comm]
    tauto

/-- Enumerate all mutually visible bisector candidates `(q, i, j)` for all unordered pairs in
`pList` in `O(|pList|^2 log n)` time and `O(|pList|^2)` space. -/
noncomputable def bisectorCandidatesWith (T : Terrain n) (rs : RayShooter n) (i : Fin n) :
    List (Fin n) → TimeM ℕ (List (ℝ × Fin n × Fin n))
  | [] => pure []
  | j :: js =>
      T.bisectorCandidatesPair rs i j >>= fun pts ↦
        T.bisectorCandidatesWith rs i js >>= fun acc ↦
          TimeM.tick (pts.length + 1) >>= fun _ ↦
            pure (pts.map (fun q ↦ (q, i, j)) ++ acc)

/-- Generate all Euclidean bisector-terrain intersection candidates for a viewpoint list. -/
noncomputable def bisectorCandidates (T : Terrain n) (rs : RayShooter n) :
    List (Fin n) → TimeM ℕ (List (ℝ × Fin n × Fin n))
  | [] => pure []
  | i :: rest =>
      T.bisectorCandidatesWith rs i rest >>= fun head ↦
        T.bisectorCandidates rs rest >>= fun tail ↦
          TimeM.tick (head.length + 1) >>= fun _ ↦
            pure (head ++ tail)

private theorem bisectorCandidatesWith_spec (T : Terrain n) {rs : RayShooter n}
    (hrs : T.ValidRayShooter rs) (i : Fin n) (js : List (Fin n)) (hni : i ∉ js) :
    (T.bisectorCandidatesWith rs i js).time ≤ js.length * (82 * Nat.clog 2 n + 35) ∧
    (T.bisectorCandidatesWith rs i js).ret.length ≤ 2 * js.length ∧
    (∀ q a b, (q, a, b) ∈ (T.bisectorCandidatesWith rs i js).ret →
      a = i ∧ b ∈ js ∧ a ≠ b ∧ q ∈ T.visibleBisectorPts a b) ∧
    (∀ j ∈ js, ∀ q ∈ T.visibleBisectorPts i j,
      (q, i, j) ∈ (T.bisectorCandidatesWith rs i js).ret) := by
  induction js with
  | nil => simp [bisectorCandidatesWith]
  | cons j js ih =>
    have hij : i ≠ j := fun h ↦ hni (h ▸ List.mem_cons_self ..)
    have hni' : i ∉ js := fun h ↦ hni (List.mem_cons_of_mem j h)
    have hp := T.bisectorCandidatesPair_spec hrs hij
    have hrec := ih hni'
    simp only [bisectorCandidatesWith, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      TimeM.ret_bind, TimeM.ret_pure, List.length_append, List.length_map, List.length_cons,
      List.mem_append, List.mem_map, List.mem_cons]
    refine ⟨by nlinarith [hp.1, hp.2.1, hrec.1], by omega, ?_, ?_⟩
    · rintro q a b (⟨q', hq', heq⟩ | hmem)
      · cases heq
        exact ⟨rfl, Or.inl rfl, hij, (hp.2.2 q).mp hq'⟩
      · obtain ⟨ha, hb, hab, hvis⟩ := hrec.2.2.1 q a b hmem
        exact ⟨ha, Or.inr hb, hab, hvis⟩
    · rintro j' (rfl | hj') q hq
      · exact Or.inl ⟨q, (hp.2.2 q).mpr hq, rfl⟩
      · exact Or.inr (hrec.2.2.2 j' hj' q hq)

theorem bisectorCandidates_spec (T : Terrain n) {rs : RayShooter n}
    (hrs : T.ValidRayShooter rs) (pList : List (Fin n)) (hnodup : pList.Nodup) :
    (T.bisectorCandidates rs pList).time ≤
      pList.length ^ 2 * (82 * Nat.clog 2 n + 38) + pList.length ∧
    (T.bisectorCandidates rs pList).ret.length ≤ pList.length ^ 2 ∧
    (∀ q a b, (q, a, b) ∈ (T.bisectorCandidates rs pList).ret →
      a ∈ pList ∧ b ∈ pList ∧ a ≠ b ∧ q ∈ T.visibleBisectorPts a b) ∧
    (∀ i ∈ pList, ∀ j ∈ pList, i ≠ j → ∀ q ∈ T.visibleBisectorPts i j,
      (q, i, j) ∈ (T.bisectorCandidates rs pList).ret ∨
      (q, j, i) ∈ (T.bisectorCandidates rs pList).ret) := by
  induction pList with
  | nil => simp [bisectorCandidates]
  | cons i rest ih =>
    obtain ⟨hni, hnd⟩ := List.nodup_cons.mp hnodup
    have hw := T.bisectorCandidatesWith_spec hrs i rest hni
    have hrec := ih hnd
    simp only [bisectorCandidates, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      TimeM.ret_bind, TimeM.ret_pure, List.length_append, List.length_cons,
      List.mem_append, List.mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hw.1; have h2 := hw.2.1; have h3 := hrec.1
      nlinarith
    · have h2 := hw.2.1; have h4 := hrec.2.1
      nlinarith
    · rintro q a b (h1 | h2)
      · obtain ⟨rfl, hb, hab, hvis⟩ := hw.2.2.1 q a b h1
        exact ⟨Or.inl rfl, Or.inr hb, hab, hvis⟩
      · obtain ⟨ha, hb, hab, hvis⟩ := hrec.2.2.1 q a b h2
        exact ⟨Or.inr ha, Or.inr hb, hab, hvis⟩
    · rintro a (rfl | ha) b (rfl | hb) hab q hq
      · exact absurd rfl hab
      · exact Or.inl (Or.inl (hw.2.2.2 b hb q hq))
      · have hq' : q ∈ T.visibleBisectorPts b a := by
          rw [T.mem_visibleBisectorPts_iff, AffineSubspace.perpBisector_comm]
          have := T.mem_visibleBisectorPts_iff.mp hq
          exact ⟨this.1, this.2.1, this.2.2.2, this.2.2.1⟩
        exact Or.inr (Or.inl (hw.2.2.2 a ha q hq'))
      · rcases hrec.2.2.2 a ha b hb hab q hq with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)

end Terrain

end Papers.arxiv_2301_05049
