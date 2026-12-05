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

public import Papers.arxiv_2305_03985.MPGSC
public import Papers.arxiv_2305_03985.YoungLP
public import Papers.arxiv_2305_03985.DomMinCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Linear Constant-Approximation MPGSC for Unit and Similarly Sized Squares

This module formalizes unconditional `O(n log⁴ n) = Õ(n)` constant-approximation algorithms for
minimum-ply geometric set cover (MPGSC) with unit squares and similarly sized axis-parallel
squares (the square cases of Theorem 1.4, `main.tex:171-173, 893-899`):

* `axisSquaresCellAlg` and `axisSquaresCellAlg_spec`: `O((n + m) log⁴(n + m))` 72-approximation
  algorithm for minimum-size set cover of axis-parallel squares of side `≥ a` inside a single
  grid cell of side `a`, obtained by pairing `youngCoveringLP` (`YoungLP.lean`) with 4-corner
  `domForwardSum` / `domBackwardSum` oracles (`DomSweep.lean`) and rounding each corner with
  `domMinCover` (`DomMinCover.lean`).
* `thm_ply_similarlySizedSquares` and `thm_ply_unitSquares`: unconditional `O(n log⁴ n)`
  constant-approximation MPGSC algorithms for similarly sized squares and unit squares via
  `gridMpgscAlg_spec` (`MPGSC.lean`).
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### 4-Corner Dominance Reduction Inside a Grid Cell for Axis-Parallel Squares -/

/-- Decidable coordinate-inequality form of `p ∈ Q` for `AxisSquare`. -/
private abbrev inAxisSq (p : Point 2) (Q : AxisSquare) : Prop :=
  Q.x ≤ p 0 ∧ p 0 ≤ Q.x + Q.side ∧ Q.y ≤ p 1 ∧ p 1 ≤ Q.y + Q.side

/-- Classify an axis-parallel square `Q` into one of 4 corners relative to `(x₀, y₀)`. -/
private noncomputable def sqCorner (x₀ y₀ : ℝ) (Q : AxisSquare) : Fin 4 :=
  if Q.x ≤ x₀ then
    if Q.y ≤ y₀ then 0 else 2
  else
    if Q.y ≤ y₀ then 1 else 3

/-- Dominance coordinates for a point `p ∈ ℝ^2` in corner class `k : Fin 4`. -/
private noncomputable def ptCoord (k : Fin 4) (p : Point 2) : ℝ × ℝ :=
  match k with
  | ⟨0, _⟩ => (p 0, p 1)
  | ⟨1, _⟩ => (-p 0, p 1)
  | ⟨2, _⟩ => (p 0, -p 1)
  | ⟨3, _⟩ => (-p 0, -p 1)

/-- Dominance coordinates for an axis-parallel square `Q` in corner class `k : Fin 4`. -/
private noncomputable def sqCoord (k : Fin 4) (Q : AxisSquare) : ℝ × ℝ :=
  match k with
  | ⟨0, _⟩ => (Q.x + Q.side, Q.y + Q.side)
  | ⟨1, _⟩ => (-Q.x, Q.y + Q.side)
  | ⟨2, _⟩ => (Q.x + Q.side, -Q.y)
  | ⟨3, _⟩ => (-Q.x, -Q.y)

/-- Inside `gridCellD a cell` (`a > 0`), membership `p ∈ Q` for any `AxisSquare` with
`a ≤ Q.side` is equivalent to 2D dominance in the corner class of `Q`. -/
private theorem mem_axisSquare_iff_dom {a : ℝ} (ha : 0 < a) (cell : Fin 2 → ℤ)
    {p : Point 2} {Q : AxisSquare} (hp : cellOfD a p = cell) (hQ : a ≤ Q.side) :
    let x₀ : ℝ := (cell 0 : ℝ) * a
    let y₀ : ℝ := (cell 1 : ℝ) * a
    let k : Fin 4 := sqCorner x₀ y₀ Q
    inAxisSq p Q ↔
      (ptCoord k p).1 ≤ (sqCoord k Q).1 ∧ (ptCoord k p).2 ≤ (sqCoord k Q).2 := by
  have hp0 := mem_gridCellD_cellOfD ha p 0
  have hp1 := mem_gridCellD_cellOfD ha p 1
  rw [hp] at hp0 hp1
  dsimp only
  simp only [inAxisSq, sqCorner]
  by_cases hx : Q.x ≤ (cell 0 : ℝ) * a <;> by_cases hy : Q.y ≤ (cell 1 : ℝ) * a <;>
    simp only [hx, hy, ↓reduceIte, ptCoord, sqCoord]
  · exact ⟨fun ⟨_, h2, _, h4⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨_, h2, h3, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨h1, _, _, h4⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨h1, _, h3, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-! ### Step-Counted List Combinators for 4-Corner Oracles and Rounding -/

/-- Step-counted elementwise addition of two real lists of equal length. -/
private def timeAdd2 : List ℝ → List ℝ → TimeM ℕ (List ℝ)
  | [], _ => pure []
  | _, [] => pure []
  | a :: as, b :: bs => do
    let rest ← timeAdd2 as bs
    TimeM.tick 1
    return (a + b) :: rest

private theorem timeAdd2_spec (l₁ l₂ : List ℝ) (h : l₁.length = l₂.length) :
    ∃ hlen : (timeAdd2 l₁ l₂).ret.length = l₁.length,
      (∀ (i : ℕ) (hi : i < l₁.length),
        (timeAdd2 l₁ l₂).ret[i]'(by rw [hlen]; exact hi) =
          l₁[i] + l₂[i]'(by rw [← h]; exact hi)) ∧
      (timeAdd2 l₁ l₂).time = l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [timeAdd2] at h ⊢
  | cons a as ih =>
    cases l₂ with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨hl, hg, ht⟩ := ih bs (by simpa using h)
      refine ⟨by simp [timeAdd2, hl], fun i hi ↦ ?_, by simp [timeAdd2, ht]⟩
      cases i with
      | zero => simp [timeAdd2]
      | succ i =>
        simp only [timeAdd2, TimeM.ret_bind, TimeM.ret_pure, List.getElem_cons_succ]
        exact hg i (by simp at hi; omega)

/-- Step-counted elementwise selection across 4 real lists according to `sqCorner x₀ y₀ Q`. -/
private noncomputable def timePick4 (x₀ y₀ : ℝ) :
    List AxisSquare → List ℝ → List ℝ → List ℝ → List ℝ → TimeM ℕ (List ℝ)
  | [], _, _, _, _ => pure []
  | Q :: Qs, a :: as, b :: bs, c :: cs, d :: ds => do
    let rest ← timePick4 x₀ y₀ Qs as bs cs ds
    TimeM.tick 1
    let v : ℝ := match sqCorner x₀ y₀ Q with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => c
      | ⟨3, _⟩ => d
    return v :: rest
  | _ :: _, _, _, _, _ => pure []

private theorem timePick4_spec (x₀ y₀ : ℝ) (Rc : List AxisSquare)
    (l0 l1 l2 l3 : List ℝ)
    (h0 : l0.length = Rc.length) (h1 : l1.length = Rc.length)
    (h2 : l2.length = Rc.length) (h3 : l3.length = Rc.length) :
    ∃ hlen : (timePick4 x₀ y₀ Rc l0 l1 l2 l3).ret.length = Rc.length,
      (∀ (j : ℕ) (hj : j < Rc.length),
        (timePick4 x₀ y₀ Rc l0 l1 l2 l3).ret[j]'(by rw [hlen]; exact hj) =
          match sqCorner x₀ y₀ Rc[j] with
          | ⟨0, _⟩ => l0[j]'(by rw [h0]; exact hj)
          | ⟨1, _⟩ => l1[j]'(by rw [h1]; exact hj)
          | ⟨2, _⟩ => l2[j]'(by rw [h2]; exact hj)
          | ⟨3, _⟩ => l3[j]'(by rw [h3]; exact hj)) ∧
      (timePick4 x₀ y₀ Rc l0 l1 l2 l3).time = Rc.length := by
  induction Rc generalizing l0 l1 l2 l3 with
  | nil => simp [timePick4]
  | cons Q Qs ih =>
    cases l0 with | nil => simp at h0 | cons a as =>
    cases l1 with | nil => simp at h1 | cons b bs =>
    cases l2 with | nil => simp at h2 | cons c cs =>
    cases l3 with | nil => simp at h3 | cons d ds =>
    obtain ⟨hl, hg, ht⟩ := ih as bs cs ds
      (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
    refine ⟨by simp [timePick4, hl], fun j hj ↦ ?_, by simp [timePick4, ht]⟩
    cases j with
    | zero => simp [timePick4]
    | succ j =>
      simp only [timePick4, TimeM.ret_bind, TimeM.ret_pure, List.getElem_cons_succ]
      exact hg j (by simp at hj; omega)

/-- Step-counted corner forward sum for a single corner `k : Fin 4`. -/
private noncomputable def cornerFwd (x₀ y₀ : ℝ) (k : Fin 4)
    (Sc : List (Point 2)) (Rc : List AxisSquare) (x : List ℝ) : TimeM ℕ (List ℝ) := do
  let pts ← timeMap (fun p ↦ tickRet (ptCoord k p)) Sc
  let wQuads ← timeMap (fun p : AxisSquare × ℝ ↦
    tickRet (sqCoord k p.1, if sqCorner x₀ y₀ p.1 = k then p.2 else 0)) (Rc.zip x)
  domForwardSum pts wQuads

private theorem cornerFwd_spec (x₀ y₀ : ℝ) (k : Fin 4)
    (Sc : List (Point 2)) (Rc : List AxisSquare) (x : List ℝ) (hx : x.length = Rc.length) :
    ∃ hlen : (cornerFwd x₀ y₀ k Sc Rc x).ret.length = Sc.length,
      (∀ i : Fin Sc.length,
        (cornerFwd x₀ y₀ k Sc Rc x).ret[i.1]'(by rw [hlen]; exact i.2) =
          ∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = k ∧
                (ptCoord k Sc[i]).1 ≤ (sqCoord k Rc[j]).1 ∧
                (ptCoord k Sc[i]).2 ≤ (sqCoord k Rc[j]).2
            then x[j.1]'(by rw [hx]; exact j.2) else 0) ∧
      (cornerFwd x₀ y₀ k Sc Rc x).time ≤
        16 * ((Sc.length + Rc.length) * Nat.clog 2 (Sc.length + Rc.length) +
          (Sc.length + Rc.length)) + 5 := by
  set pts := Sc.map (ptCoord k)
  set wQuads := (Rc.zip x).map fun p : AxisSquare × ℝ ↦
    (sqCoord k p.1, if sqCorner x₀ y₀ p.1 = k then p.2 else 0)
  have hpts_len : pts.length = Sc.length := by simp [pts]
  have hwq_len : wQuads.length = Rc.length := by simp [wQuads, hx]
  obtain ⟨hf_len, hf_get, hf_time⟩ := domForwardSum_spec pts wQuads
  have hr1 : (timeMap (fun p ↦ tickRet (ptCoord k p)) Sc).ret = pts := by
    simp [ret_timeMap, pts]
  have hr2 : (timeMap (fun p : AxisSquare × ℝ ↦
      tickRet (sqCoord k p.1, if sqCorner x₀ y₀ p.1 = k then p.2 else 0)) (Rc.zip x)).ret =
      wQuads := by
    simp [ret_timeMap, wQuads]
  have hret : (cornerFwd x₀ y₀ k Sc Rc x).ret = (domForwardSum pts wQuads).ret := by
    unfold cornerFwd
    simp only [TimeM.ret_bind, hr1, hr2]
  refine ⟨by rw [hret, hf_len, hpts_len], fun i ↦ ?_, ?_⟩
  · have hg := hf_get ⟨i.1, by rw [hpts_len]; exact i.2⟩
    simp only [hret]
    refine hg.trans ?_
    refine Fintype.sum_equiv (finCongr hwq_len) _ _ fun j ↦ ?_
    simp only [Fin.getElem_fin, pts, wQuads, List.getElem_map, List.getElem_zip,
      finCongr_apply, Fin.val_cast]
    by_cases hc : sqCorner x₀ y₀ Rc[j.1] = k <;>
      by_cases hd : (ptCoord k Sc[i.1]).1 ≤ (sqCoord k Rc[j.1]).1 ∧
        (ptCoord k Sc[i.1]).2 ≤ (sqCoord k Rc[j.1]).2 <;>
      simp [hc, hd]
  · unfold cornerFwd
    simp only [TimeM.time_bind, hr1, hr2]
    have ht1 : (timeMap (fun p ↦ tickRet (ptCoord k p)) Sc).time ≤ 2 * Sc.length :=
      (time_timeMap_le _ Sc 1 (fun _ _ ↦ by simp)).trans (by omega)
    have ht2 : (timeMap (fun p : AxisSquare × ℝ ↦
        tickRet (sqCoord k p.1, if sqCorner x₀ y₀ p.1 = k then p.2 else 0)) (Rc.zip x)).time ≤
        2 * Rc.length :=
      (time_timeMap_le _ (Rc.zip x) 1 (fun _ _ ↦ by simp)).trans (by simp [hx]; omega)
    rw [hpts_len, hwq_len] at hf_time
    omega

/-- Step-counted corner backward sum for a single corner `k : Fin 4`. -/
private noncomputable def cornerBwd (k : Fin 4)
    (Sc : List (Point 2)) (Rc : List AxisSquare) (y : List ℝ) : TimeM ℕ (List ℝ) := do
  let pts ← timeMap (fun p ↦ tickRet (ptCoord k p)) Sc
  let quads ← timeMap (fun Q ↦ tickRet (sqCoord k Q)) Rc
  domBackwardSum pts quads y

private theorem cornerBwd_spec (k : Fin 4)
    (Sc : List (Point 2)) (Rc : List AxisSquare) (y : List ℝ) (hy : y.length = Sc.length) :
    ∃ hlen : (cornerBwd k Sc Rc y).ret.length = Rc.length,
      (∀ j : Fin Rc.length,
        (cornerBwd k Sc Rc y).ret[j.1]'(by rw [hlen]; exact j.2) =
          ∑ i : Fin Sc.length,
            if (ptCoord k Sc[i]).1 ≤ (sqCoord k Rc[j]).1 ∧
                (ptCoord k Sc[i]).2 ≤ (sqCoord k Rc[j]).2
            then y[i.1]'(by rw [hy]; exact i.2) else 0) ∧
      (cornerBwd k Sc Rc y).time ≤
        18 * ((Sc.length + Rc.length) * Nat.clog 2 (Sc.length + Rc.length) +
          (Sc.length + Rc.length)) + 5 := by
  set pts := Sc.map (ptCoord k)
  set quads := Rc.map (sqCoord k)
  have hpts_len : pts.length = Sc.length := by simp [pts]
  have hq_len : quads.length = Rc.length := by simp [quads]
  obtain ⟨hb_len, hb_get, hb_time⟩ := domBackwardSum_spec pts quads y (hy.trans hpts_len.symm)
  have hr1 : (timeMap (fun p ↦ tickRet (ptCoord k p)) Sc).ret = pts := by
    simp [ret_timeMap, pts]
  have hr2 : (timeMap (fun Q ↦ tickRet (sqCoord k Q)) Rc).ret = quads := by
    simp [ret_timeMap, quads]
  have hret : (cornerBwd k Sc Rc y).ret = (domBackwardSum pts quads y).ret := by
    unfold cornerBwd
    simp only [TimeM.ret_bind, hr1, hr2]
  refine ⟨by rw [hret, hb_len, hq_len], fun j ↦ ?_, ?_⟩
  · have hg := hb_get ⟨j.1, by rw [hq_len]; exact j.2⟩
    simp only [hret]
    refine hg.trans ?_
    refine Fintype.sum_equiv (finCongr hpts_len) _ _ fun i ↦ ?_
    simp only [Fin.getElem_fin, pts, quads, List.getElem_map, finCongr_apply, Fin.val_cast]
  · unfold cornerBwd
    simp only [TimeM.time_bind, hr1, hr2]
    have ht1 : (timeMap (fun p ↦ tickRet (ptCoord k p)) Sc).time ≤ 2 * Sc.length :=
      (time_timeMap_le _ Sc 1 (fun _ _ ↦ by simp)).trans (by omega)
    have ht2 : (timeMap (fun Q ↦ tickRet (sqCoord k Q)) Rc).time ≤ 2 * Rc.length :=
      (time_timeMap_le _ Rc 1 (fun _ _ ↦ by simp)).trans (by omega)
    rw [hpts_len, hq_len] at hb_time
    omega

/-- 4-corner matrix-vector product `A x` for squares inside a grid cell. -/
private noncomputable def cellFwd (x₀ y₀ : ℝ)
    (Sc : List (Point 2)) (Rc : List AxisSquare) (x : List ℝ) : TimeM ℕ (List ℝ) := do
  let c0 ← cornerFwd x₀ y₀ 0 Sc Rc x
  let c1 ← cornerFwd x₀ y₀ 1 Sc Rc x
  let c2 ← cornerFwd x₀ y₀ 2 Sc Rc x
  let c3 ← cornerFwd x₀ y₀ 3 Sc Rc x
  let c01 ← timeAdd2 c0 c1
  let c23 ← timeAdd2 c2 c3
  timeAdd2 c01 c23

/-- 4-corner transpose product `A^T y` for squares inside a grid cell. -/
private noncomputable def cellBwd (x₀ y₀ : ℝ)
    (Sc : List (Point 2)) (Rc : List AxisSquare) (y : List ℝ) : TimeM ℕ (List ℝ) := do
  let d0 ← cornerBwd 0 Sc Rc y
  let d1 ← cornerBwd 1 Sc Rc y
  let d2 ← cornerBwd 2 Sc Rc y
  let d3 ← cornerBwd 3 Sc Rc y
  timePick4 x₀ y₀ Rc d0 d1 d2 d3

private theorem cellFwd_spec {a : ℝ} (ha : 0 < a) (cell : Fin 2 → ℤ)
    (Sc : List (Point 2)) (Rc : List AxisSquare)
    (hSc : ∀ p ∈ Sc, cellOfD a p = cell) (hRc : ∀ Q ∈ Rc, a ≤ Q.side)
    (x : List ℝ) (hx : x.length = Rc.length) :
    let x₀ : ℝ := (cell 0 : ℝ) * a
    let y₀ : ℝ := (cell 1 : ℝ) * a
    ∃ hlen : (cellFwd x₀ y₀ Sc Rc x).ret.length = Sc.length,
      (∀ i : Fin Sc.length,
        (cellFwd x₀ y₀ Sc Rc x).ret[i.1]'(by rw [hlen]; exact i.2) =
          ∑ j : Fin Rc.length,
            if inAxisSq Sc[i] Rc[j] then x[j.1]'(by rw [hx]; exact j.2) else 0) ∧
      (cellFwd x₀ y₀ Sc Rc x).time ≤
        80 * ((Sc.length + Rc.length) * Nat.clog 2 (Sc.length + Rc.length) +
          (Sc.length + Rc.length)) + 30 := by
  set x₀ : ℝ := (cell 0 : ℝ) * a
  set y₀ : ℝ := (cell 1 : ℝ) * a
  obtain ⟨hl0, hg0, ht0⟩ := cornerFwd_spec x₀ y₀ 0 Sc Rc x hx
  obtain ⟨hl1, hg1, ht1⟩ := cornerFwd_spec x₀ y₀ 1 Sc Rc x hx
  obtain ⟨hl2, hg2, ht2⟩ := cornerFwd_spec x₀ y₀ 2 Sc Rc x hx
  obtain ⟨hl3, hg3, ht3⟩ := cornerFwd_spec x₀ y₀ 3 Sc Rc x hx
  obtain ⟨hl01, hg01, ht01⟩ := timeAdd2_spec _ _ (hl0.trans hl1.symm)
  obtain ⟨hl23, hg23, ht23⟩ := timeAdd2_spec _ _ (hl2.trans hl3.symm)
  obtain ⟨hlA, hgA, htA⟩ := timeAdd2_spec _ _ ((hl01.trans hl0).trans (hl23.trans hl2).symm)
  have hret : (cellFwd x₀ y₀ Sc Rc x).ret =
      (timeAdd2 (timeAdd2 (cornerFwd x₀ y₀ 0 Sc Rc x).ret (cornerFwd x₀ y₀ 1 Sc Rc x).ret).ret
        (timeAdd2 (cornerFwd x₀ y₀ 2 Sc Rc x).ret (cornerFwd x₀ y₀ 3 Sc Rc x).ret).ret).ret := by
    simp [cellFwd]
  refine ⟨by rw [hret, hlA, hl01, hl0], fun i ↦ ?_, ?_⟩
  · simp only [hret]
    rw [hgA i.1 (by omega), hg01 i.1 (by omega), hg23 i.1 (by omega),
      hg0 i, hg1 i, hg2 i, hg3 i]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmem := mem_axisSquare_iff_dom ha cell (hSc Sc[i] (List.getElem_mem i.2))
      (hRc Rc[j] (List.getElem_mem j.2))
    dsimp only at hmem
    change inAxisSq Sc[i] Rc[j] ↔
      (ptCoord (sqCorner x₀ y₀ Rc[j]) Sc[i]).1 ≤ (sqCoord (sqCorner x₀ y₀ Rc[j]) Rc[j]).1 ∧
      (ptCoord (sqCorner x₀ y₀ Rc[j]) Sc[i]).2 ≤ (sqCoord (sqCorner x₀ y₀ Rc[j]) Rc[j]).2 at hmem
    simp only [hmem]
    generalize sqCorner x₀ y₀ Rc[j] = c
    fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        false_and, true_and, ↓reduceIte, add_zero, zero_add]
  · unfold cellFwd
    simp only [TimeM.time_bind]
    omega

private theorem cellBwd_spec {a : ℝ} (ha : 0 < a) (cell : Fin 2 → ℤ)
    (Sc : List (Point 2)) (Rc : List AxisSquare)
    (hSc : ∀ p ∈ Sc, cellOfD a p = cell) (hRc : ∀ Q ∈ Rc, a ≤ Q.side)
    (y : List ℝ) (hy : y.length = Sc.length) :
    let x₀ : ℝ := (cell 0 : ℝ) * a
    let y₀ : ℝ := (cell 1 : ℝ) * a
    ∃ hlen : (cellBwd x₀ y₀ Sc Rc y).ret.length = Rc.length,
      (∀ j : Fin Rc.length,
        (cellBwd x₀ y₀ Sc Rc y).ret[j.1]'(by rw [hlen]; exact j.2) =
          ∑ i : Fin Sc.length,
            if inAxisSq Sc[i] Rc[j] then y[i.1]'(by rw [hy]; exact i.2) else 0) ∧
      (cellBwd x₀ y₀ Sc Rc y).time ≤
        80 * ((Sc.length + Rc.length) * Nat.clog 2 (Sc.length + Rc.length) +
          (Sc.length + Rc.length)) + 30 := by
  set x₀ : ℝ := (cell 0 : ℝ) * a
  set y₀ : ℝ := (cell 1 : ℝ) * a
  obtain ⟨hl0, hg0, ht0⟩ := cornerBwd_spec 0 Sc Rc y hy
  obtain ⟨hl1, hg1, ht1⟩ := cornerBwd_spec 1 Sc Rc y hy
  obtain ⟨hl2, hg2, ht2⟩ := cornerBwd_spec 2 Sc Rc y hy
  obtain ⟨hl3, hg3, ht3⟩ := cornerBwd_spec 3 Sc Rc y hy
  obtain ⟨hlP, hgP, htP⟩ := timePick4_spec x₀ y₀ Rc _ _ _ _ hl0 hl1 hl2 hl3
  have hret : (cellBwd x₀ y₀ Sc Rc y).ret =
      (timePick4 x₀ y₀ Rc (cornerBwd 0 Sc Rc y).ret (cornerBwd 1 Sc Rc y).ret
        (cornerBwd 2 Sc Rc y).ret (cornerBwd 3 Sc Rc y).ret).ret := by
    simp [cellBwd]
  refine ⟨by rw [hret, hlP], fun j ↦ ?_, ?_⟩
  · simp only [hret]
    rw [hgP j.1 j.2]
    have hmem : ∀ i : Fin Sc.length, inAxisSq Sc[i] Rc[j] ↔
        (ptCoord (sqCorner x₀ y₀ Rc[j]) Sc[i]).1 ≤ (sqCoord (sqCorner x₀ y₀ Rc[j]) Rc[j]).1 ∧
        (ptCoord (sqCorner x₀ y₀ Rc[j]) Sc[i]).2 ≤ (sqCoord (sqCorner x₀ y₀ Rc[j]) Rc[j]).2 :=
      fun i ↦ mem_axisSquare_iff_dom ha cell (hSc Sc[i] (List.getElem_mem i.2))
        (hRc Rc[j] (List.getElem_mem j.2))
    simp_rw [hmem]
    generalize sqCorner x₀ y₀ Rc[j] = c
    fin_cases c
    · exact hg0 j
    · exact hg1 j
    · exact hg2 j
    · exact hg3 j
  · unfold cellBwd
    simp only [TimeM.time_bind]
    omega

/-- Select transformed points `(ptCoord k p)` whose corner coverage is at least `1 / 4`. -/
private noncomputable def timeSelectPts (k : Fin 4) :
    List (Point 2) → List ℝ → TimeM ℕ (List (ℝ × ℝ))
  | [], _ => pure []
  | _, [] => pure []
  | p :: ps, c :: cs => do
    let rest ← timeSelectPts k ps cs
    TimeM.tick 1
    if (1 / 4 : ℝ) ≤ c then return ptCoord k p :: rest else return rest

private theorem timeSelectPts_spec (k : Fin 4) (Sc : List (Point 2)) (cov : List ℝ)
    (h : cov.length = Sc.length) :
    (∀ q ∈ (timeSelectPts k Sc cov).ret,
      ∃ i : Fin Sc.length, q = ptCoord k Sc[i] ∧ (1 / 4 : ℝ) ≤ cov[i.1]'(by rw [h]; exact i.2)) ∧
    (∀ i : Fin Sc.length, (1 / 4 : ℝ) ≤ cov[i.1]'(by rw [h]; exact i.2) →
      ptCoord k Sc[i] ∈ (timeSelectPts k Sc cov).ret) ∧
    (timeSelectPts k Sc cov).ret.length ≤ Sc.length ∧
    (timeSelectPts k Sc cov).time = Sc.length := by
  induction Sc generalizing cov with
  | nil => cases cov <;> simp [timeSelectPts] at h ⊢
  | cons p ps ih =>
    cases cov with
    | nil => simp at h
    | cons c cs =>
      obtain ⟨hmem, hrev, hlen, htm⟩ := ih cs (by simpa using h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q hq
        simp only [timeSelectPts, TimeM.ret_bind] at hq
        split_ifs at hq with hc
        · simp only [TimeM.ret_pure, List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact ⟨⟨0, by simp⟩, rfl, hc⟩
          · obtain ⟨i, rfl, hi⟩ := hmem q hq'
            exact ⟨i.succ, rfl, hi⟩
        · simp only [TimeM.ret_pure] at hq
          obtain ⟨i, rfl, hi⟩ := hmem q hq
          exact ⟨i.succ, rfl, hi⟩
      · intro i hi
        simp only [timeSelectPts, TimeM.ret_bind]
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, List.getElem_cons_zero] at hi ⊢
          simp only [hi, ↓reduceIte, TimeM.ret_pure, List.mem_cons, Fin.getElem_fin,
            Fin.val_zero, List.getElem_cons_zero, true_or]
        | succ i =>
          simp only [Fin.val_succ, List.getElem_cons_succ] at hi ⊢
          split_ifs
          · exact List.mem_cons_of_mem _ (hrev i hi)
          · exact hrev i hi
      · simp only [timeSelectPts, TimeM.ret_bind, List.length_cons]
        split_ifs <;> simp only [TimeM.ret_pure, List.length_cons] <;> omega
      · simp only [timeSelectPts, TimeM.time_bind, TimeM.time_tick, List.length_cons]
        split_ifs <;> simp only [TimeM.time_pure] <;> omega

private theorem list_map_sum_eq_fin_sum {α : Type} (l : List α) (g : α → ℝ) :
    (l.map g).sum = ∑ j : Fin l.length, g l[j] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, ih]

/-- Filter a list of `(AxisSquare, ℝ)` pairs by corner `k` and relate sums to the full list. -/
private theorem sum_filter_corner_eq (x₀ y₀ : ℝ) (k : Fin 4)
    (l : List (AxisSquare × ℝ)) (f : AxisSquare → ℝ → ℝ) :
    let fl := l.filter (fun p ↦ decide (sqCorner x₀ y₀ p.1 = k))
    ∑ j : Fin fl.length, f fl[j].1 fl[j].2 =
      ∑ j : Fin l.length, if sqCorner x₀ y₀ l[j].1 = k then f l[j].1 l[j].2 else 0 := by
  dsimp only
  have h1 := list_map_sum_eq_fin_sum
    (l.filter (fun p ↦ decide (sqCorner x₀ y₀ p.1 = k))) (fun p ↦ f p.1 p.2)
  have h2 := list_map_sum_eq_fin_sum l (fun p ↦ if sqCorner x₀ y₀ p.1 = k then f p.1 p.2 else 0)
  rw [← h1, ← h2]
  clear h1 h2
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hk : sqCorner x₀ y₀ a.1 = k <;> simp [hk, ih]

/-- Round one corner `k : Fin 4` of fractional cover `x` using `domMinCover`. -/
private noncomputable def roundCorner (x₀ y₀ : ℝ) (k : Fin 4)
    (Sc : List (Point 2)) (Rc : List AxisSquare) (x : List ℝ) : TimeM ℕ (List AxisSquare) := do
  let cov ← cornerFwd x₀ y₀ k Sc Rc x
  let pts ← timeSelectPts k Sc cov
  let RcK ← timeFilter (fun Q ↦ tickRet (decide (sqCorner x₀ y₀ Q = k))) Rc
  domMinCover (sqCoord k) pts RcK

private theorem roundCorner_spec {a : ℝ} (ha : 0 < a) (cell : Fin 2 → ℤ) (k : Fin 4)
    (Sc : List (Point 2)) (Rc : List AxisSquare)
    (hSc : ∀ p ∈ Sc, cellOfD a p = cell) (hRc : ∀ Q ∈ Rc, a ≤ Q.side)
    (x : List ℝ) (hx : x.length = Rc.length)
    (hx_nn : ∀ j : Fin Rc.length, 0 ≤ x[j.1]'(by rw [hx]; exact j.2)) :
    let x₀ : ℝ := (cell 0 : ℝ) * a
    let y₀ : ℝ := (cell 1 : ℝ) * a
    let Zk := (roundCorner x₀ y₀ k Sc Rc x).ret
    (∀ Q ∈ Zk, Q ∈ Rc ∧ sqCorner x₀ y₀ Q = k) ∧
    (∀ i : Fin Sc.length,
      (1 / 4 : ℝ) ≤ (∑ j : Fin Rc.length,
        if sqCorner x₀ y₀ Rc[j] = k ∧ inAxisSq Sc[i] Rc[j]
        then x[j.1]'(by rw [hx]; exact j.2) else 0) →
      ∃ Q ∈ Zk, Sc[i] ∈ Q) ∧
    Zk.length ≤ Sc.length ∧
    ((toFset Zk).card : ℝ) ≤
      (4 * ∑ j : Fin Rc.length,
        if sqCorner x₀ y₀ Rc[j] = k then x[j.1]'(by rw [hx]; exact j.2) else 0) ∧
    (roundCorner x₀ y₀ k Sc Rc x).time ≤
      24 * ((Sc.length + Rc.length) * Nat.clog 2 (Sc.length + Rc.length) +
        (Sc.length + Rc.length)) + 15 := by
  classical
  set x₀ : ℝ := (cell 0 : ℝ) * a
  set y₀ : ℝ := (cell 1 : ℝ) * a
  obtain ⟨hcf_len, hcf_get, hcf_time⟩ := cornerFwd_spec x₀ y₀ k Sc Rc x hx
  set cov := (cornerFwd x₀ y₀ k Sc Rc x).ret
  obtain ⟨hpts_mem, hpts_rev, hpts_len, hpts_time⟩ := timeSelectPts_spec k Sc cov hcf_len
  set pts := (timeSelectPts k Sc cov).ret
  set RcK := (timeFilter (fun Q ↦ tickRet (decide (sqCorner x₀ y₀ Q = k))) Rc).ret
  have hRcK_eq : RcK = Rc.filter (fun Q ↦ decide (sqCorner x₀ y₀ Q = k)) := by
    simp [RcK, ret_timeFilter]
  have hRcK_len : RcK.length ≤ Rc.length := by rw [hRcK_eq]; exact List.length_filter_le _ _
  set pairK := (Rc.zip x).filter (fun p ↦ decide (sqCorner x₀ y₀ p.1 = k))
  have hmap_pairK : pairK.map Prod.fst = RcK := by
    rw [hRcK_eq]
    have hzip_fst : ∀ (l₁ : List AxisSquare) (l₂ : List ℝ), l₂.length = l₁.length →
        ((l₁.zip l₂).filter (fun p ↦ decide (sqCorner x₀ y₀ p.1 = k))).map Prod.fst =
          l₁.filter (fun Q ↦ decide (sqCorner x₀ y₀ Q = k)) := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ h; cases l₂ <;> simp at h ⊢
      | cons Q Qs ih =>
        intro l₂ h
        cases l₂ with
        | nil => simp at h
        | cons v vs =>
          simp only [List.zip_cons_cons, List.filter_cons]
          by_cases hk : sqCorner x₀ y₀ Q = k <;> simp [hk, ih vs (by simpa using h)]
    exact hzip_fst Rc x hx
  have hpairK_len : pairK.length = RcK.length := by
    have := congrArg List.length hmap_pairK
    simpa using this
  let wK : Fin RcK.length → ℝ := fun j ↦ 4 * (pairK[j.1]'(by rw [hpairK_len]; exact j.2)).2
  have hwK_nn : ∀ j : Fin RcK.length, 0 ≤ wK j := by
    intro j
    have hmem : pairK[j.1]'(by rw [hpairK_len]; exact j.2) ∈ Rc.zip x :=
      (List.mem_filter.mp (List.getElem_mem (by rw [hpairK_len]; exact j.2))).1
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    have hidxR : idx < Rc.length := by rw [List.length_zip, hx, min_self] at hidx; exact hidx
    rw [List.getElem_zip] at hget
    have h2 : (pairK[j.1]'(by rw [hpairK_len]; exact j.2)).2 =
        x[idx]'(by rw [hx]; exact hidxR) := by
      simpa using congrArg Prod.snd hget.symm
    dsimp only [wK]
    rw [h2]
    have := hx_nn ⟨idx, hidxR⟩
    linarith
  have hsum_wK : ∀ (p : ℝ × ℝ),
      (∑ j : Fin RcK.length,
        if p.1 ≤ (sqCoord k RcK[j]).1 ∧ p.2 ≤ (sqCoord k RcK[j]).2 then wK j else 0) =
      4 * ∑ j : Fin Rc.length,
        if sqCorner x₀ y₀ Rc[j] = k ∧ p.1 ≤ (sqCoord k Rc[j]).1 ∧ p.2 ≤ (sqCoord k Rc[j]).2
        then x[j.1]'(by rw [hx]; exact j.2) else 0 := by
    intro p
    have h1 : (∑ j : Fin RcK.length,
        if p.1 ≤ (sqCoord k RcK[j]).1 ∧ p.2 ≤ (sqCoord k RcK[j]).2 then wK j else 0) =
        ∑ j : Fin pairK.length,
          (fun Q v ↦ if p.1 ≤ (sqCoord k Q).1 ∧ p.2 ≤ (sqCoord k Q).2 then 4 * v else 0)
            pairK[j].1 pairK[j].2 := by
      refine Fintype.sum_equiv (finCongr hpairK_len.symm) _ _ fun j ↦ ?_
      have hQeq : RcK[j] = (pairK[j.1]'(by rw [hpairK_len]; exact j.2)).1 := by
        have h := congrArg (fun l : List AxisSquare ↦ l[j.1]?) hmap_pairK
        rw [List.getElem?_map,
          List.getElem?_eq_getElem (by rw [hpairK_len]; exact j.2),
          List.getElem?_eq_getElem j.2] at h
        exact (Option.some.inj (by simpa using h)).symm
      simp only [wK, finCongr_apply, Fin.getElem_fin, Fin.val_cast, hQeq]
    rw [h1, sum_filter_corner_eq x₀ y₀ k (Rc.zip x)
      (fun Q v ↦ if p.1 ≤ (sqCoord k Q).1 ∧ p.2 ≤ (sqCoord k Q).2 then 4 * v else 0)]
    have hlenZ : (Rc.zip x).length = Rc.length := by simp [hx]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (finCongr hlenZ) _ _ fun j ↦ ?_
    simp only [Fin.getElem_fin, List.getElem_zip, finCongr_apply, Fin.val_cast]
    by_cases hc : sqCorner x₀ y₀ Rc[j.1] = k <;>
      by_cases hd : p.1 ≤ (sqCoord k Rc[j.1]).1 ∧ p.2 ≤ (sqCoord k Rc[j.1]).2 <;>
      simp [hc, hd]
  have hwK_cov : ∀ p ∈ pts, 1 ≤ ∑ j : Fin RcK.length,
      if p.1 ≤ (sqCoord k RcK[j]).1 ∧ p.2 ≤ (sqCoord k RcK[j]).2 then wK j else 0 := by
    intro p hp
    obtain ⟨i, rfl, hci⟩ := hpts_mem p hp
    rw [hsum_wK]
    have hg := hcf_get i
    change cov[i.1]'(by rw [hcf_len]; exact i.2) = _ at hg
    rw [← hg]
    linarith
  have hpts_cov : ∀ p ∈ pts, ∃ Q ∈ RcK, p.1 ≤ (sqCoord k Q).1 ∧ p.2 ≤ (sqCoord k Q).2 := by
    intro p hp
    by_contra hno
    push Not at hno
    have hsum0 : (∑ j : Fin RcK.length,
        if p.1 ≤ (sqCoord k RcK[j]).1 ∧ p.2 ≤ (sqCoord k RcK[j]).2 then wK j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ (p.1 ≤ (sqCoord k RcK[j]).1 ∧ p.2 ≤ (sqCoord k RcK[j]).2) :=
        fun ⟨h1, h2⟩ ↦ (hno RcK[j] (List.getElem_mem j.2) h1).not_ge h2
      simp only [hnot, ↓reduceIte]
    linarith [hwK_cov p hp]
  obtain ⟨hdm_sub, hdm_cov, hdm_len, hdm_frac, hdm_time⟩ :=
    domMinCover_spec (sqCoord k) pts RcK hpts_cov
  have hret : (roundCorner x₀ y₀ k Sc Rc x).ret = (domMinCover (sqCoord k) pts RcK).ret := by
    simp [roundCorner, cov, pts, RcK]
  have hsum_total : (∑ j : Fin RcK.length, wK j) =
      4 * ∑ j : Fin Rc.length,
        if sqCorner x₀ y₀ Rc[j] = k then x[j.1]'(by rw [hx]; exact j.2) else 0 := by
    have h1 : (∑ j : Fin RcK.length, wK j) =
        ∑ j : Fin pairK.length, (fun (_ : AxisSquare) (v : ℝ) ↦ 4 * v) pairK[j].1 pairK[j].2 := by
      refine Fintype.sum_equiv (finCongr hpairK_len.symm) _ _ fun j ↦ ?_
      simp [wK]
    rw [h1, sum_filter_corner_eq x₀ y₀ k (Rc.zip x) (fun _ v ↦ 4 * v)]
    have hlenZ : (Rc.zip x).length = Rc.length := by simp [hx]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (finCongr hlenZ) _ _ fun j ↦ ?_
    simp only [Fin.getElem_fin, List.getElem_zip, finCongr_apply, Fin.val_cast]
    by_cases hc : sqCorner x₀ y₀ Rc[j.1] = k <;> simp [hc]
  refine ⟨?_, ?_, by rw [hret]; exact hdm_len.trans hpts_len, ?_, ?_⟩
  · intro Q hQ
    rw [hret] at hQ
    have hmem := hdm_sub Q hQ
    rw [hRcK_eq, List.mem_filter] at hmem
    exact ⟨hmem.1, of_decide_eq_true hmem.2⟩
  · intro i hge
    have hcov_eq : cov[i.1]'(by rw [hcf_len]; exact i.2) =
        ∑ j : Fin Rc.length,
          if sqCorner x₀ y₀ Rc[j] = k ∧ inAxisSq Sc[i] Rc[j]
          then x[j.1]'(by rw [hx]; exact j.2) else 0 := by
      rw [hcf_get i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem := mem_axisSquare_iff_dom ha cell (hSc Sc[i] (List.getElem_mem i.2))
        (hRc Rc[j] (List.getElem_mem j.2))
      dsimp only at hmem
      change inAxisSq Sc[i] Rc[j] ↔
        (ptCoord (sqCorner x₀ y₀ Rc[j]) Sc[i]).1 ≤ (sqCoord (sqCorner x₀ y₀ Rc[j]) Rc[j]).1 ∧
        (ptCoord (sqCorner x₀ y₀ Rc[j]) Sc[i]).2 ≤ (sqCoord (sqCorner x₀ y₀ Rc[j]) Rc[j]).2 at hmem
      by_cases hc : sqCorner x₀ y₀ Rc[j] = k
      · simp only [hc, true_and, hmem]
      · simp only [hc, false_and, ↓reduceIte]
    have hci : (1 / 4 : ℝ) ≤ cov[i.1]'(by rw [hcf_len]; exact i.2) := hcov_eq.symm ▸ hge
    obtain ⟨Q, hQ, hdom⟩ := hdm_cov (ptCoord k Sc[i]) (hpts_rev i hci)
    refine ⟨Q, hret.symm ▸ hQ, ?_⟩
    have hQR : Q ∈ Rc ∧ sqCorner x₀ y₀ Q = k := by
      have hmem := hdm_sub Q hQ
      rw [hRcK_eq, List.mem_filter] at hmem
      exact ⟨hmem.1, of_decide_eq_true hmem.2⟩
    have hmem := mem_axisSquare_iff_dom ha cell (hSc Sc[i] (List.getElem_mem i.2)) (hRc Q hQR.1)
    dsimp only at hmem
    change inAxisSq Sc[i] Q ↔
      (ptCoord (sqCorner x₀ y₀ Q) Sc[i]).1 ≤ (sqCoord (sqCorner x₀ y₀ Q) Q).1 ∧
      (ptCoord (sqCorner x₀ y₀ Q) Sc[i]).2 ≤ (sqCoord (sqCorner x₀ y₀ Q) Q).2 at hmem
    rw [hQR.2] at hmem
    exact mem_axisSquare_iff.mpr (hmem.mpr hdom)
  · rw [hret, ← hsum_total]
    exact hdm_frac wK hwK_nn hwK_cov
  · unfold roundCorner
    simp only [TimeM.time_bind]
    have ht_filt : (timeFilter (fun Q ↦ tickRet (decide (sqCorner x₀ y₀ Q = k))) Rc).time ≤
        2 * Rc.length :=
      (time_timeFilter_le _ Rc 1 (fun _ _ ↦ by simp)).trans (by omega)
    set N := Sc.length + Rc.length
    have hN_le : pts.length + RcK.length ≤ N := by omega
    have hclog_le : (pts.length + RcK.length) * Nat.clog 2 (pts.length + RcK.length) ≤
        N * Nat.clog 2 N :=
      Nat.mul_le_mul hN_le (Nat.clog_mono_right 2 hN_le)
    have hdm_t : (domMinCover (sqCoord k) pts RcK).time ≤ 2 * (N * Nat.clog 2 N + N) + 5 := by
      omega
    change (cornerFwd x₀ y₀ k Sc Rc x).time + ((timeSelectPts k Sc cov).time +
      ((timeFilter (fun Q ↦ tickRet (decide (sqCorner x₀ y₀ Q = k))) Rc).time +
        (domMinCover (sqCoord k) pts RcK).time)) ≤ _
    omega

/-! ### `O((n + m) log⁴(n + m))` 72-Approximation Set Cover Inside a Single Grid Cell -/

/-- `O((n + m) log⁴(n + m))` 72-approximation minimum-size set cover algorithm for axis-parallel
squares of side `≥ a` inside a single grid cell of side `a`. -/
noncomputable def axisSquaresCellAlg (a : ℝ)
    (Sc : List (Point 2)) (Rc : List AxisSquare) : TimeM ℕ (List AxisSquare) :=
  match Sc with
  | [] => pure []
  | p₀ :: _ =>
    let cell := cellOfD a p₀
    let x₀ : ℝ := (cell 0 : ℝ) * a
    let y₀ : ℝ := (cell 1 : ℝ) * a
    do
      let x ← youngCoveringLP Sc.length Rc.length (cellFwd x₀ y₀ Sc Rc) (cellBwd x₀ y₀ Sc Rc)
      let z0 ← roundCorner x₀ y₀ 0 Sc Rc x
      let z1 ← roundCorner x₀ y₀ 1 Sc Rc x
      let z2 ← roundCorner x₀ y₀ 2 Sc Rc x
      let z3 ← roundCorner x₀ y₀ 3 Sc Rc x
      TimeM.tick (z0.length + z1.length + z2.length + z3.length)
      return z0 ++ z1 ++ z2 ++ z3

/-- Arithmetic bound combining `youngCoveringLP` and 4-corner rounding into `60000 * N * L^4`. -/
private theorem cell_alg_time_arith (n m : ℕ) (hn : 1 ≤ n) :
    let N := n + m
    let B_mv := 80 * (N * Nat.clog 2 N + N) + 30
    let L := Nat.clog 2 (N + 2) + 3
    ((6 * L) ^ 3 * (2 * B_mv + 4 * N + 5) + 1) +
      4 * (24 * (N * Nat.clog 2 N + N) + 15) + 4 * n ≤
      60000 * N * L ^ 4 := by
  dsimp only
  set N := n + m
  set L := Nat.clog 2 (N + 2) + 3
  have hN1 : 1 ≤ N := by omega
  have hL3 : 3 ≤ L := by omega
  have hcl : Nat.clog 2 N ≤ L :=
    (Nat.clog_mono_right 2 (show N ≤ N + 2 by omega)).trans (by omega)
  have hNcl : N * Nat.clog 2 N ≤ N * L := Nat.mul_le_mul_left N hcl
  have hN_le_NL : 3 * N ≤ N * L := by
    have := Nat.mul_le_mul_left N hL3; omega
  have h1_le_NL : 3 ≤ N * L := by
    have := Nat.mul_le_mul hN1 hL3; omega
  have hB : 2 * (80 * (N * Nat.clog 2 N + N) + 30) + 4 * N + 5 ≤ 250 * (N * L) := by
    omega
  have hpow1 : (6 * L) ^ 3 * (2 * (80 * (N * Nat.clog 2 N + N) + 30) + 4 * N + 5) ≤
      (6 * L) ^ 3 * (250 * (N * L)) := Nat.mul_le_mul_left _ hB
  have hpow2 : (6 * L) ^ 3 * (250 * (N * L)) = 54000 * (N * L ^ 4) := by ring
  have hL3_ge : 27 ≤ L ^ 3 := by
    have h1 : 3 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL3 3
    omega
  have hNL_le_NL4 : N * L ≤ N * L ^ 4 := by
    have hL_le : L ≤ L ^ 4 := by
      have : L * 1 ≤ L * L ^ 3 := Nat.mul_le_mul_left L (by omega)
      have hpow : L * L ^ 3 = L ^ 4 := by ring
      omega
    exact Nat.mul_le_mul_left N hL_le
  have hrem : 1 + 4 * (24 * (N * Nat.clog 2 N + N) + 15) + 4 * n ≤ 200 * (N * L) := by
    omega
  have hmul : 60000 * N * L ^ 4 = 60000 * (N * L ^ 4) := by ring
  omega

/-- Correctness, 72-approximation, linear output length, and `O((n + m) log⁴(n + m))` step bound
of `axisSquaresCellAlg`. -/
theorem axisSquaresCellAlg_spec {a : ℝ} (ha : 0 < a) (cell : Fin 2 → ℤ)
    (Sc : List (Point 2)) (Rc : List AxisSquare)
    (hSc : ∀ p ∈ Sc, cellOfD a p = cell) (hRc : ∀ Q ∈ Rc, a ≤ Q.side)
    (hcov : IsSetCover (toFset Sc) (toFset Rc)) :
    let Z := (axisSquaresCellAlg a Sc Rc).ret
    toFset Z ⊆ toFset Rc ∧
    IsSetCover (toFset Sc) (toFset Z) ∧
    Z.length ≤ 4 * Sc.length ∧
    ((toFset Z).card : ℝ) ≤ 72 * (minSetCoverSize (toFset Sc) (toFset Rc) : ℝ) ∧
    (axisSquaresCellAlg a Sc Rc).time ≤
      60000 * (Sc.length + Rc.length) *
        (Nat.clog 2 (Sc.length + Rc.length + 2) + 3) ^ 4 := by
  classical
  cases Sc with
  | nil =>
    simp [axisSquaresCellAlg, isSetCover_empty_left]
  | cons p₀ ps =>
    set Sc' : List (Point 2) := p₀ :: ps
    have hcell : cellOfD a p₀ = cell := hSc p₀ (List.mem_cons_self ..)
    set x₀ : ℝ := (cell 0 : ℝ) * a
    set y₀ : ℝ := (cell 1 : ℝ) * a
    obtain ⟨Zopt, ⟨hZoptR, hZoptCov, _⟩, hZoptCard⟩ := exists_minSetCover hcov
    have hex_idx : ∀ Q : AxisSquare, Q ∈ Zopt → ∃ j : Fin Rc.length, Rc[j] = Q := by
      intro Q hQ
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (mem_toFset.mp (hZoptR hQ))
      exact ⟨⟨j, hj⟩, hget⟩
    choose idxOf hidxOf using hex_idx
    let optIdx : Finset (Fin Rc.length) := Zopt.attach.image fun q ↦ idxOf q.1 q.2
    have hopt_card : optIdx.card ≤ Zopt.card :=
      (Finset.card_image_le).trans (by simp)
    have hopt_cov : ∀ i : Fin Sc'.length, ∃ j ∈ optIdx, inAxisSq Sc'[i] Rc[j] := by
      intro i
      obtain ⟨Q, hQ, hpQ⟩ := hZoptCov Sc'[i] (mem_toFset.mpr (List.getElem_mem i.2))
      refine ⟨idxOf Q hQ, Finset.mem_image.mpr ⟨⟨Q, hQ⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      rw [hidxOf Q hQ]
      exact mem_axisSquare_iff.mp hpQ
    let B_mv : ℕ := 80 * ((Sc'.length + Rc.length) * Nat.clog 2 (Sc'.length + Rc.length) +
      (Sc'.length + Rc.length)) + 30
    obtain ⟨hx_len, hx_nn, hx_cov, hx_sum, hlp_time⟩ :=
      youngCoveringLP_spec (B_mv := B_mv)
        (fun (i : Fin Sc'.length) (j : Fin Rc.length) ↦ inAxisSq Sc'[i] Rc[j])
        (cellFwd x₀ y₀ Sc' Rc) (cellBwd x₀ y₀ Sc' Rc)
        (fun x hx ↦ cellFwd_spec ha cell Sc' Rc hSc hRc x hx)
        (fun y hy ↦ cellBwd_spec ha cell Sc' Rc hSc hRc y hy)
        optIdx hopt_cov
    set x :=
      (youngCoveringLP Sc'.length Rc.length (cellFwd x₀ y₀ Sc' Rc) (cellBwd x₀ y₀ Sc' Rc)).ret
    obtain ⟨hz0_sub, hz0_cov, hz0_len, hz0_card, hz0_time⟩ :=
      roundCorner_spec ha cell 0 Sc' Rc hSc hRc x hx_len hx_nn
    obtain ⟨hz1_sub, hz1_cov, hz1_len, hz1_card, hz1_time⟩ :=
      roundCorner_spec ha cell 1 Sc' Rc hSc hRc x hx_len hx_nn
    obtain ⟨hz2_sub, hz2_cov, hz2_len, hz2_card, hz2_time⟩ :=
      roundCorner_spec ha cell 2 Sc' Rc hSc hRc x hx_len hx_nn
    obtain ⟨hz3_sub, hz3_cov, hz3_len, hz3_card, hz3_time⟩ :=
      roundCorner_spec ha cell 3 Sc' Rc hSc hRc x hx_len hx_nn
    set z0 := (roundCorner x₀ y₀ 0 Sc' Rc x).ret
    set z1 := (roundCorner x₀ y₀ 1 Sc' Rc x).ret
    set z2 := (roundCorner x₀ y₀ 2 Sc' Rc x).ret
    set z3 := (roundCorner x₀ y₀ 3 Sc' Rc x).ret
    have hret : (axisSquaresCellAlg a Sc' Rc).ret = z0 ++ z1 ++ z2 ++ z3 := by
      simp [axisSquaresCellAlg, Sc', hcell, x₀, y₀, x, z0, z1, z2, z3]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro Q hQ
      rw [hret, mem_toFset] at hQ
      simp only [List.mem_append] at hQ
      rcases hQ with ((h0 | h1) | h2) | h3
      · exact mem_toFset.mpr (hz0_sub Q h0).1
      · exact mem_toFset.mpr (hz1_sub Q h1).1
      · exact mem_toFset.mpr (hz2_sub Q h2).1
      · exact mem_toFset.mpr (hz3_sub Q h3).1
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_toFset.mp hp)
      let i' : Fin Sc'.length := ⟨i, hi⟩
      have hsplit4 : (∑ j : Fin Rc.length,
          if inAxisSq Sc'[i'] Rc[j] then x[j.1]'(by rw [hx_len]; exact j.2) else 0) =
          (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 0 ∧ inAxisSq Sc'[i'] Rc[j]
            then x[j.1]'(by rw [hx_len]; exact j.2) else 0) +
          (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 1 ∧ inAxisSq Sc'[i'] Rc[j]
            then x[j.1]'(by rw [hx_len]; exact j.2) else 0) +
          (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 2 ∧ inAxisSq Sc'[i'] Rc[j]
            then x[j.1]'(by rw [hx_len]; exact j.2) else 0) +
          (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 3 ∧ inAxisSq Sc'[i'] Rc[j]
            then x[j.1]'(by rw [hx_len]; exact j.2) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        generalize sqCorner x₀ y₀ Rc[j] = c
        fin_cases c <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
            false_and, true_and, ↓reduceIte, add_zero, zero_add]
      have hge1 := hx_cov i'
      rw [hsplit4] at hge1
      have hor :
          (1 / 4 : ℝ) ≤ (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 0 ∧ inAxisSq Sc'[i'] Rc[j]
            then x[j.1]'(by rw [hx_len]; exact j.2) else 0) ∨
          (1 / 4 : ℝ) ≤ (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 1 ∧ inAxisSq Sc'[i'] Rc[j]
            then x[j.1]'(by rw [hx_len]; exact j.2) else 0) ∨
          (1 / 4 : ℝ) ≤ (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 2 ∧ inAxisSq Sc'[i'] Rc[j]
            then x[j.1]'(by rw [hx_len]; exact j.2) else 0) ∨
          (1 / 4 : ℝ) ≤ (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 3 ∧ inAxisSq Sc'[i'] Rc[j]
            then x[j.1]'(by rw [hx_len]; exact j.2) else 0) := by
        by_contra hall
        push Not at hall
        linarith
      rcases hor with h0 | h1 | h2 | h3
      · obtain ⟨Q, hQ, hpQ⟩ := hz0_cov i' h0
        exact ⟨Q, by rw [hret, mem_toFset]; simp [hQ], hpQ⟩
      · obtain ⟨Q, hQ, hpQ⟩ := hz1_cov i' h1
        exact ⟨Q, by rw [hret, mem_toFset]; simp [hQ], hpQ⟩
      · obtain ⟨Q, hQ, hpQ⟩ := hz2_cov i' h2
        exact ⟨Q, by rw [hret, mem_toFset]; simp [hQ], hpQ⟩
      · obtain ⟨Q, hQ, hpQ⟩ := hz3_cov i' h3
        exact ⟨Q, by rw [hret, mem_toFset]; simp [hQ], hpQ⟩
    · rw [hret]
      simp only [List.length_append]
      omega
    · have hcard_le : (toFset (z0 ++ z1 ++ z2 ++ z3)).card ≤
          (toFset z0).card + (toFset z1).card + (toFset z2).card + (toFset z3).card := by
        simp only [toFset_append]
        have h1 := Finset.card_union_le (toFset z0 ∪ toFset z1 ∪ toFset z2) (toFset z3)
        have h2 := Finset.card_union_le (toFset z0 ∪ toFset z1) (toFset z2)
        have h3 := Finset.card_union_le (toFset z0) (toFset z1)
        omega
      have hcard_R : ((toFset (z0 ++ z1 ++ z2 ++ z3)).card : ℝ) ≤
          ((toFset z0).card : ℝ) + ((toFset z1).card : ℝ) +
          ((toFset z2).card : ℝ) + ((toFset z3).card : ℝ) := by
        exact_mod_cast hcard_le
      have hsum_x : (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 0 then x[j.1]'(by rw [hx_len]; exact j.2) else 0) +
          (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 1 then x[j.1]'(by rw [hx_len]; exact j.2) else 0) +
          (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 2 then x[j.1]'(by rw [hx_len]; exact j.2) else 0) +
          (∑ j : Fin Rc.length,
            if sqCorner x₀ y₀ Rc[j] = 3 then x[j.1]'(by rw [hx_len]; exact j.2) else 0) =
          x.sum := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        have hlist_sum : x.sum = ∑ j : Fin Rc.length, x[j.1]'(by rw [hx_len]; exact j.2) := by
          have haux : ∀ (l : List ℝ), l.sum = ∑ i : Fin l.length, l[i] := by
            intro l
            induction l with
            | nil => simp
            | cons a l ih =>
              simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin,
                Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
          rw [haux x]
          exact Fintype.sum_equiv (finCongr hx_len) _ _ fun j ↦ by simp
        rw [hlist_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        generalize sqCorner x₀ y₀ Rc[j] = c
        fin_cases c <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
            ↓reduceIte, add_zero, zero_add]
      have hoptR : (optIdx.card : ℝ) ≤ (minSetCoverSize (toFset Sc') (toFset Rc) : ℝ) := by
        rw [← hZoptCard]; exact_mod_cast hopt_card
      rw [hret]
      linarith [hcard_R, hz0_card, hz1_card, hz2_card, hz3_card, hsum_x, hx_sum, hoptR]
    · have htime_eq : (axisSquaresCellAlg a Sc' Rc).time =
          (youngCoveringLP Sc'.length Rc.length
            (cellFwd x₀ y₀ Sc' Rc) (cellBwd x₀ y₀ Sc' Rc)).time +
          ((roundCorner x₀ y₀ 0 Sc' Rc x).time + ((roundCorner x₀ y₀ 1 Sc' Rc x).time +
          ((roundCorner x₀ y₀ 2 Sc' Rc x).time + ((roundCorner x₀ y₀ 3 Sc' Rc x).time +
            (z0.length + z1.length + z2.length + z3.length))))) := by
        simp [axisSquaresCellAlg, Sc', hcell, x₀, y₀, x, z0, z1, z2, z3]
      rw [htime_eq]
      dsimp only [B_mv] at hlp_time
      change (roundCorner x₀ y₀ 0 Sc' Rc x).time ≤ _ at hz0_time
      change (roundCorner x₀ y₀ 1 Sc' Rc x).time ≤ _ at hz1_time
      change (roundCorner x₀ y₀ 2 Sc' Rc x).time ≤ _ at hz2_time
      change (roundCorner x₀ y₀ 3 Sc' Rc x).time ≤ _ at hz3_time
      have harith := cell_alg_time_arith Sc'.length Rc.length (by simp [Sc'])
      dsimp only at harith
      omega

/-! ### Superadditivity of `N * (clog 2 (N + 2) + 3)^4` and Theorem 1.4 for Squares -/

/-- Superadditivity of `T(N) = C * N * (Nat.clog 2 (N + 2) + 3) ^ 4`. -/
private theorem superadditive_nlog4 (C : ℕ) (a b : ℕ) :
    C * a * (Nat.clog 2 (a + 2) + 3) ^ 4 + C * b * (Nat.clog 2 (b + 2) + 3) ^ 4 ≤
      C * (a + b) * (Nat.clog 2 (a + b + 2) + 3) ^ 4 := by
  have ha : (Nat.clog 2 (a + 2) + 3) ^ 4 ≤ (Nat.clog 2 (a + b + 2) + 3) ^ 4 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 3) 4
  have hb : (Nat.clog 2 (b + 2) + 3) ^ 4 ≤ (Nat.clog 2 (a + b + 2) + 3) ^ 4 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 3) 4
  have h1 : C * a * (Nat.clog 2 (a + 2) + 3) ^ 4 ≤
      C * a * (Nat.clog 2 (a + b + 2) + 3) ^ 4 := Nat.mul_le_mul_left _ ha
  have h2 : C * b * (Nat.clog 2 (b + 2) + 3) ^ 4 ≤
      C * b * (Nat.clog 2 (a + b + 2) + 3) ^ 4 := Nat.mul_le_mul_left _ hb
  have hdist : C * a * (Nat.clog 2 (a + b + 2) + 3) ^ 4 +
      C * b * (Nat.clog 2 (a + b + 2) + 3) ^ 4 =
      C * (a + b) * (Nat.clog 2 (a + b + 2) + 3) ^ 4 := by ring
  omega

/-- Helper combining `gridMpgscAlg_spec`'s time bound into `C_tot * (N * L^4 + 1)`. -/
private theorem grid_nlog4_combine (K C_cell C_grid N : ℕ) :
    let L := Nat.clog 2 (N + 2) + 3
    K ^ 2 * (C_cell * N * L ^ 4) + C_grid * (N * Nat.clog 2 N + N) + 1 ≤
      (K ^ 2 * C_cell + 2 * C_grid + 1) * (N * L ^ 4 + 1) := by
  dsimp only
  set L := Nat.clog 2 (N + 2) + 3
  have hcl_le : Nat.clog 2 N ≤ L :=
    (Nat.clog_mono_right 2 (show N ≤ N + 2 by omega)).trans (by omega)
  have hL4 : L ≤ L ^ 4 := by
    have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
    have h2 : L * 1 ≤ L * L ^ 3 := Nat.mul_le_mul_left L h1
    have h3 : L * L ^ 3 = L ^ 4 := by ring
    omega
  have hNlog : N * Nat.clog 2 N + N ≤ 2 * (N * L ^ 4) := by
    have h1 : N * Nat.clog 2 N ≤ N * L ^ 4 := Nat.mul_le_mul_left N (hcl_le.trans hL4)
    have h2 : N ≤ N * L ^ 4 := Nat.le_mul_of_pos_right N (by positivity)
    omega
  have hgrid_le : C_grid * (N * Nat.clog 2 N + N) ≤ 2 * C_grid * (N * L ^ 4) := by
    have := Nat.mul_le_mul_left C_grid hNlog
    have hmul : C_grid * (2 * (N * L ^ 4)) = 2 * C_grid * (N * L ^ 4) := by ring
    omega
  have h1 : K ^ 2 * (C_cell * N * L ^ 4) = K ^ 2 * C_cell * (N * L ^ 4) := by ring
  have h2 : (K ^ 2 * C_cell + 2 * C_grid + 1) * (N * L ^ 4 + 1) =
      K ^ 2 * C_cell * (N * L ^ 4) + 2 * C_grid * (N * L ^ 4) + N * L ^ 4 +
      (K ^ 2 * C_cell + 2 * C_grid + 1) := by ring
  omega

/-- **Theorem 1.4 (`\ply*`, similarly sized squares, `main.tex:171-173, 893-899`)**:
For any side-length interval `[a, b]` with `0 < a ≤ b`, MPGSC with similarly sized axis-parallel
squares admits an unconditional constant-approximation algorithm running in `O(n log⁴ n) = Õ(n)`
steps. -/
theorem thm_ply_similarlySizedSquares {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ (alg : List (Point 2) → List AxisSquare → TimeM ℕ (List AxisSquare)) (ρ : ℝ) (C : ℕ),
      0 ≤ ρ ∧
      ∀ (S : List (Point 2)) (R : List AxisSquare),
        (∀ Q ∈ R, a ≤ Q.side ∧ Q.side ≤ b) →
        IsSetCover (toFset S) (toFset R) →
        let Z := (alg S R).ret
        toFset Z ⊆ toFset R ∧
        IsSetCover (toFset S) (toFset Z) ∧
        (ply (toFset Z) : ℝ) ≤ ρ * (mpgscOpt (toFset S) (toFset R) : ℝ) ∧
        (alg S R).time ≤
          C * ((S.length + R.length) * (Nat.clog 2 (S.length + R.length + 2) + 3) ^ 4 + 1) := by
  let Cfam : Set (Set (Point 2)) :=
    { s : Set (Point 2) |
      ∃ Q : AxisSquare, a ≤ Q.side ∧ Q.side ≤ b ∧ s = (Q : Set (Point 2)) }
  have hfat := similarlySizedSquares_isFat ha hab
  let K : ℕ := Nat.ceil (2 * b / a) + 2
  let M : ℕ := (2 * (Nat.ceil (b / a) + 1) + 1) ^ 2 + 1
  let C_grid : ℕ := M * (Nat.clog 2 M + 1) + 7 * M
  let C_tot : ℕ := K ^ 2 * 60000 + 2 * C_grid + 1
  refine ⟨gridMpgscAlg b a (axisSquaresCellAlg a),
    (fatApproxFactor 2 (a / 2) b a : ℝ) * 72, C_tot, by positivity, fun S R hR hcov ↦ ?_⟩
  have hRC : ∀ Q ∈ R, (Q : Set (Point 2)) ∈ Cfam := fun Q hQ ↦ ⟨Q, (hR Q hQ).1, (hR Q hQ).2, rfl⟩
  have hgrid := gridMpgscAlg_spec (d := 2) (Obj := AxisSquare) hfat ha (by norm_num : (0 : ℝ) ≤ 72)
    (T := fun N ↦ 60000 * N * (Nat.clog 2 (N + 2) + 3) ^ 4)
    (superadditive_nlog4 60000) (axisSquaresCellAlg a)
    (fun cell Sc Rc hSc _ hRc hcov' ↦ by
      have hRc_a : ∀ Q ∈ Rc, a ≤ Q.side := fun Q hQ ↦ by
        obtain ⟨Q', hQ'a, _, hEq⟩ := hRc Q hQ
        have : Q' = Q := SetLike.coe_injective hEq.symm
        exact this ▸ hQ'a
      have hs := axisSquaresCellAlg_spec ha cell Sc Rc hSc hRc_a hcov'
      exact ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩)
    S R hRC hcov
  exact ⟨hgrid.1, hgrid.2.1, hgrid.2.2.1,
    hgrid.2.2.2.trans (grid_nlog4_combine K 60000 C_grid (S.length + R.length))⟩

/-- Convert a `UnitSquare` `[x - 1, x] × [y - 1, y]` to the identical `AxisSquare` of side `1`. -/
private def unitToAxis (Q : UnitSquare) : AxisSquare :=
  ⟨Q.x - 1, Q.y - 1, 1, zero_lt_one⟩

/-- Inverse conversion from a side-`1` `AxisSquare` back to `UnitSquare`. -/
private def axisToUnit (Q : AxisSquare) : UnitSquare :=
  ⟨Q.x + 1, Q.y + 1⟩

private theorem mem_unitToAxis_iff (p : Point 2) (Q : UnitSquare) :
    p ∈ unitToAxis Q ↔ p ∈ Q := by
  simp only [mem_axisSquare_iff, mem_unitSquare_iff, unitToAxis, sub_add_cancel]

private theorem axisToUnit_unitToAxis (Q : UnitSquare) : axisToUnit (unitToAxis Q) = Q := by
  ext <;> simp [axisToUnit, unitToAxis]

/-- `O((n + m) log⁴(n + m))` 72-approximation minimum-size set cover algorithm for `UnitSquare`
inside a single unit grid cell. -/
private noncomputable def unitSquaresCellAlg
    (Sc : List (Point 2)) (Rc : List UnitSquare) : TimeM ℕ (List UnitSquare) :=
  match Sc with
  | [] => pure []
  | p₀ :: ps => do
    let RcAx ← timeMap (fun Q ↦ tickRet (unitToAxis Q)) Rc
    let ZAx ← axisSquaresCellAlg 1 (p₀ :: ps) RcAx
    timeMap (fun Q ↦ tickRet (axisToUnit Q)) ZAx

/-- **Theorem 1.4 (`\ply*`, unit squares, `main.tex:171-173, 893-899`)**:
MPGSC with axis-parallel unit squares admits an unconditional constant-approximation algorithm
running in `O(n log⁴ n) = Õ(n)` steps. -/
theorem thm_ply_unitSquares :
    ∃ (alg : List (Point 2) → List UnitSquare → TimeM ℕ (List UnitSquare)) (ρ : ℝ) (C : ℕ),
      0 ≤ ρ ∧
      ∀ (S : List (Point 2)) (R : List UnitSquare),
        IsSetCover (toFset S) (toFset R) →
        let Z := (alg S R).ret
        toFset Z ⊆ toFset R ∧
        IsSetCover (toFset S) (toFset Z) ∧
        (ply (toFset Z) : ℝ) ≤ ρ * (mpgscOpt (toFset S) (toFset R) : ℝ) ∧
        (alg S R).time ≤
          C * ((S.length + R.length) * (Nat.clog 2 (S.length + R.length + 2) + 3) ^ 4 + 1) := by
  classical
  have hfat := unitSquares_isFat
  let K : ℕ := Nat.ceil (2 * (1 : ℝ) / (1 : ℝ)) + 2
  let M : ℕ := (2 * (Nat.ceil ((1 : ℝ) / (1 : ℝ)) + 1) + 1) ^ 2 + 1
  let C_grid : ℕ := M * (Nat.clog 2 M + 1) + 7 * M
  let C_tot : ℕ := K ^ 2 * 60020 + 2 * C_grid + 1
  refine ⟨gridMpgscAlg 1 1 unitSquaresCellAlg,
    (fatApproxFactor 2 (1 / 2) 1 1 : ℝ) * 72, C_tot, by positivity, fun S R hcov ↦ ?_⟩
  have hgrid := gridMpgscAlg_spec (d := 2) (Obj := UnitSquare) hfat zero_lt_one
    (by norm_num : (0 : ℝ) ≤ 72)
    (T := fun N ↦ 60020 * N * (Nat.clog 2 (N + 2) + 3) ^ 4)
    (superadditive_nlog4 60020) unitSquaresCellAlg
    (fun cell Sc Rc hSc _ _ hcov' ↦ by
      cases Sc with
      | nil => simp [unitSquaresCellAlg, isSetCover_empty_left]
      | cons p₀ ps =>
        set Sc' : List (Point 2) := p₀ :: ps
        set RcAx := Rc.map unitToAxis
        have hRcAx_side : ∀ Q ∈ RcAx, (1 : ℝ) ≤ Q.side := fun Q hQ ↦ by
          obtain ⟨U, _, rfl⟩ := List.mem_map.mp hQ
          simp [unitToAxis]
        have hcovAx : IsSetCover (toFset Sc') (toFset RcAx) := by
          intro p hp
          obtain ⟨U, hU, hpU⟩ := hcov' p hp
          exact ⟨unitToAxis U, mem_toFset.mpr (List.mem_map_of_mem (mem_toFset.mp hU)),
            (mem_unitToAxis_iff p U).mpr hpU⟩
        obtain ⟨hsubAx, hcovZAx, hlenAx, hcardAx, htimeAx⟩ :=
          axisSquaresCellAlg_spec zero_lt_one cell Sc' RcAx hSc hRcAx_side hcovAx
        set ZAx := (axisSquaresCellAlg 1 Sc' RcAx).ret
        have hr1 : (timeMap (fun Q ↦ tickRet (unitToAxis Q)) Rc).ret = RcAx := by
          simp [ret_timeMap, RcAx]
        have hret : (unitSquaresCellAlg Sc' Rc).ret = ZAx.map axisToUnit := by
          simp [unitSquaresCellAlg, Sc', ZAx, RcAx]
        have hsubU : toFset (ZAx.map axisToUnit) ⊆ toFset Rc := by
          intro U hU
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (mem_toFset.mp hU)
          obtain ⟨U', hU', rfl⟩ := List.mem_map.mp (mem_toFset.mp (hsubAx (mem_toFset.mpr hQ)))
          rw [axisToUnit_unitToAxis]
          exact mem_toFset.mpr hU'
        have hcovU : IsSetCover (toFset Sc') (toFset (ZAx.map axisToUnit)) := by
          intro p hp
          obtain ⟨Q, hQ, hpQ⟩ := hcovZAx p hp
          obtain ⟨U', _, rfl⟩ := List.mem_map.mp (mem_toFset.mp (hsubAx hQ))
          refine ⟨U', ?_, (mem_unitToAxis_iff p U').mp hpQ⟩
          rw [← axisToUnit_unitToAxis U']
          exact mem_toFset.mpr (List.mem_map_of_mem (mem_toFset.mp hQ))
        have hmin_le : minSetCoverSize (toFset Sc') (toFset RcAx) ≤
            minSetCoverSize (toFset Sc') (toFset Rc) := by
          obtain ⟨Zopt, ⟨hZoptR, hZoptCov, _⟩, hZoptCard⟩ := exists_minSetCover hcov'
          have hsub : Zopt.image unitToAxis ⊆ toFset RcAx := by
            intro Q hQ
            obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hQ
            exact mem_toFset.mpr (List.mem_map_of_mem (mem_toFset.mp (hZoptR hU)))
          have hcovI : IsSetCover (toFset Sc') (Zopt.image unitToAxis) := by
            intro p hp
            obtain ⟨U, hU, hpU⟩ := hZoptCov p hp
            exact ⟨unitToAxis U, Finset.mem_image_of_mem _ hU, (mem_unitToAxis_iff p U).mpr hpU⟩
          calc minSetCoverSize (toFset Sc') (toFset RcAx)
              ≤ (Zopt.image unitToAxis).card := minSetCoverSize_le hsub hcovI
            _ ≤ Zopt.card := Finset.card_image_le
            _ = minSetCoverSize (toFset Sc') (toFset Rc) := hZoptCard
        have hcardU : ((toFset (ZAx.map axisToUnit)).card : ℝ) ≤
            72 * (minSetCoverSize (toFset Sc') (toFset Rc) : ℝ) := by
          have hmap_eq : toFset (ZAx.map axisToUnit) = (toFset ZAx).image axisToUnit := by
            ext u; simp
          have h1 : (toFset (ZAx.map axisToUnit)).card ≤ (toFset ZAx).card := by
            rw [hmap_eq]; exact Finset.card_image_le
          have h1R : ((toFset (ZAx.map axisToUnit)).card : ℝ) ≤ ((toFset ZAx).card : ℝ) := by
            exact_mod_cast h1
          have hminR : (minSetCoverSize (toFset Sc') (toFset RcAx) : ℝ) ≤
              (minSetCoverSize (toFset Sc') (toFset Rc) : ℝ) := by exact_mod_cast hmin_le
          linarith
        refine ⟨hret.symm ▸ hsubU, hret.symm ▸ hcovU, hret.symm ▸ hcardU, ?_⟩
        simp only [unitSquaresCellAlg, Sc', TimeM.time_bind]
        have ht1 : (timeMap (fun Q ↦ tickRet (unitToAxis Q)) Rc).time ≤ 2 * Rc.length :=
          (time_timeMap_le _ Rc 1 (fun _ _ ↦ by simp [time_tickRet])).trans (by omega)
        have ht3 : (timeMap (fun Q ↦ tickRet (axisToUnit Q)) ZAx).time ≤ 2 * ZAx.length :=
          (time_timeMap_le _ ZAx 1 (fun _ _ ↦ by simp [time_tickRet])).trans (by omega)
        have hRcAx_len : RcAx.length = Rc.length := by simp [RcAx]
        rw [hRcAx_len] at htimeAx
        set N := Sc'.length + Rc.length
        set L := Nat.clog 2 (N + 2) + 3
        have hL4_ge : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega)
        have hN_le : N ≤ N * L ^ 4 := Nat.le_mul_of_pos_right N hL4_ge
        have hdist : 60020 * N * L ^ 4 = 60000 * N * L ^ 4 + 20 * (N * L ^ 4) := by ring
        change (timeMap (fun Q ↦ tickRet (unitToAxis Q)) Rc).time +
          ((axisSquaresCellAlg 1 Sc' (timeMap (fun Q ↦ tickRet (unitToAxis Q)) Rc).ret).time +
            (timeMap (fun Q ↦ tickRet (axisToUnit Q))
              (axisSquaresCellAlg 1 Sc'
                (timeMap (fun Q ↦ tickRet (unitToAxis Q)) Rc).ret).ret).time) ≤ _
        rw [hr1]
        change (timeMap (fun Q ↦ tickRet (unitToAxis Q)) Rc).time +
          ((axisSquaresCellAlg 1 Sc' RcAx).time +
            (timeMap (fun Q ↦ tickRet (axisToUnit Q)) ZAx).time) ≤ _
        omega)
    S R (fun Q _ ↦ ⟨Q, rfl⟩) hcov
  exact ⟨hgrid.1, hgrid.2.1, hgrid.2.2.1,
    hgrid.2.2.2.trans (grid_nlog4_combine K 60020 C_grid (S.length + R.length))⟩

end Papers.arxiv_2305_03985
