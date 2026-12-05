module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Kisfaludi-Bak, Geert van Wordragen,
   "A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space",
   arXiv:2305.01356, https://arxiv.org/abs/2305.01356, DOI:
   https://doi.org/10.20382/jocg.v16i2a5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01356.Horobox
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Max
import Mathlib.Order.Int.LeastGreatest

/-!
# The Hyperbolic Quadtree and Cell Geometry (`lem:cells`)

This module formalizes the construction of the finite hyperbolic quadtree `Q(P)` from Section 3.1
of `main.tex` (`arXiv:2305.01356`): the minimum bounding horobox
`R(x, z, w, h)` of a finite point set `P ⊂ ℍ^d`, the root level and root cell, the scale-dependent
cell subdivision rule, and Lemma `lem:cells` (`main.tex:299-312`). The four geometric properties of
the Theorem at `main.tex:314-322` are proved in `QuadtreeProperties.lean`.

## Main definitions

* `minBoundingHorobox`: minimum bounding cube-based horobox `R(x, z, w, h)` of a nonempty finite
  point set `P ⊂ ℍ^d` with `z = min_{p ∈ P} π_z(p)` (`main.tex:250-251`).
* `levelWidth`, `levelHeight`, `rootLevel`, `rootCell`: reference level parameters and root
  horobox of `Q(P)` (`main.tex:267-271`).
* `numChildren`, `IsChildCell`, `ChildIdx`, `childCellAt`, `IsQuadtreeCell`: scale-dependent cell
  subdivision and reachable cells of `Q(P)` (`main.tex:273-278`).

## Main results

* `mem_minBoundingHorobox`, `mem_rootCell`: containment of `P` in the bounding horobox and root.
* `minBoundingHorobox_height_mul_log_le_diam`,
  `minBoundingHorobox_width_le_two_mul_exp_diam_sub_one`: sharp metric bounds relating the minimum
  bounding horobox to `diam P`.
* `card_childIdx`, `isChildCell_iff_exists_childIdx`: exact enumeration of child cells.
* `quadtreeCell_properties`: Lemma `lem:cells` (`main.tex:299-312`), characterizing cell height,
  width, exact diameter, and the child width-factor ratio `α'/α ∈ {1, 2^{-2^{ℓ-1}}}`.
-/

public section

open Metric Set
open scoped BigOperators

noncomputable section

namespace Papers.arxiv_2305_01356

/-! ### Minimum bounding horobox and root cell (`main.tex:250-271`) -/

section RootConstruction

variable {d : ℕ}

/-- Minimum bounding cube-based horobox `R(x, z, w, h)` of a nonempty finite set `P ⊂ ℍ^d` with
base height `z = min_{p ∈ P} π_z(p)` (`main.tex:250-251`). -/
def minBoundingHorobox (P : Finset (HypSpace d)) (hP : P.Nonempty) : Horobox d :=
  let zMin : ℝ := P.inf' hP (fun p ↦ p.height)
  let zMax : ℝ := P.sup' hP (fun p ↦ p.height)
  let hzMin : 0 < zMin := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact p.height_pos
  let hzLe : zMin ≤ zMax := by
    obtain ⟨p0, hp0⟩ := hP
    exact (Finset.inf'_le (f := fun p : HypSpace d ↦ p.height) hp0).trans
      (Finset.le_sup' (f := fun p : HypSpace d ↦ p.height) hp0)
  let xMin : EuclideanSpace ℝ (Fin (d - 1)) :=
    WithLp.toLp 2 (fun k ↦ P.inf' hP (fun p ↦ p.coord k))
  let spanX : ℝ :=
    if hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty then
      Finset.univ.sup' hne (fun k ↦
        P.sup' hP (fun p ↦ p.coord k) - P.inf' hP (fun p ↦ p.coord k))
    else 0
  let hSpanX : 0 ≤ spanX := by
    dsimp only [spanX]
    split_ifs with hne
    · obtain ⟨k0, hk0⟩ := hne
      have ⟨p0, hp0⟩ := hP
      have h1 : P.inf' hP (fun p ↦ p.coord k0) ≤ p0.coord k0 :=
        Finset.inf'_le (f := fun p : HypSpace d ↦ p.coord k0) hp0
      have h2 : p0.coord k0 ≤ P.sup' hP (fun p ↦ p.coord k0) :=
        Finset.le_sup' (f := fun p : HypSpace d ↦ p.coord k0) hp0
      have h0 : 0 ≤ P.sup' hP (fun p ↦ p.coord k0) - P.inf' hP (fun p ↦ p.coord k0) := by
        linarith
      exact h0.trans (Finset.le_sup'
        (f := fun k ↦ P.sup' hP (fun p ↦ p.coord k) - P.inf' hP (fun p ↦ p.coord k)) hk0)
    · exact le_rfl
  { baseX := xMin
    baseZ := zMin
    baseZ_pos := hzMin
    width := spanX / zMin
    width_nonneg := div_nonneg hSpanX hzMin.le
    height := Real.logb 2 (zMax / zMin)
    height_nonneg := Real.logb_nonneg (by norm_num) ((one_le_div hzMin).mpr hzLe) }

theorem minBoundingHorobox_width_eq (hd : 2 ≤ d) (P : Finset (HypSpace d)) (hP : P.Nonempty) :
    let hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (minBoundingHorobox P hP).width =
      (Finset.univ.sup' hne
        (fun k ↦ P.sup' hP (fun p ↦ p.coord k) - P.inf' hP (fun p ↦ p.coord k))) /
        P.inf' hP (fun p ↦ p.height) := by
  have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simp [minBoundingHorobox, hne]

theorem minBoundingHorobox_height_eq (P : Finset (HypSpace d)) (hP : P.Nonempty) :
    (minBoundingHorobox P hP).height =
      Real.logb 2 (P.sup' hP (fun p ↦ p.height) / P.inf' hP (fun p ↦ p.height)) := by
  rfl

/-- Every point of `P` lies inside its minimum bounding horobox. -/
theorem mem_minBoundingHorobox {P : Finset (HypSpace d)} (hP : P.Nonempty)
    {p : HypSpace d} (hp : p ∈ P) :
    p ∈ (minBoundingHorobox P hP).toClosedSet := by
  have hzMin_pos : 0 < P.inf' hP (fun q ↦ q.height) := by
    rw [Finset.lt_inf'_iff]; intro q _; exact q.height_pos
  have hzMax_pos : 0 < P.sup' hP (fun q ↦ q.height) :=
    p.height_pos.trans_le (Finset.le_sup' (f := fun q : HypSpace d ↦ q.height) hp)
  rw [Horobox.mem_toClosedSet_iff]
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨k, Finset.mem_univ k⟩
    have hlo : P.inf' hP (fun q ↦ q.coord k) ≤ p.coord k :=
      Finset.inf'_le (f := fun q : HypSpace d ↦ q.coord k) hp
    have hhi : p.coord k ≤ P.sup' hP (fun q ↦ q.coord k) :=
      Finset.le_sup' (f := fun q : HypSpace d ↦ q.coord k) hp
    have hspan : P.sup' hP (fun q ↦ q.coord k) - P.inf' hP (fun q ↦ q.coord k) ≤
        Finset.univ.sup' hne (fun j ↦
          P.sup' hP (fun q ↦ q.coord j) - P.inf' hP (fun q ↦ q.coord j)) :=
      Finset.le_sup' (f := fun j ↦
        P.sup' hP (fun q ↦ q.coord j) - P.inf' hP (fun q ↦ q.coord j)) (Finset.mem_univ k)
    simp only [minBoundingHorobox, hne, ↓reduceDIte]
    rw [mul_div_cancel₀ _ hzMin_pos.ne']
    exact ⟨hlo, by linarith⟩
  · exact Finset.inf'_le (f := fun q : HypSpace d ↦ q.height) hp
  · simp only [minBoundingHorobox]
    rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hzMax_pos hzMin_pos),
      mul_div_cancel₀ _ hzMin_pos.ne']
    exact Finset.le_sup' (f := fun q : HypSpace d ↦ q.height) hp

/-- If `P` has at least two distinct points, its minimum bounding horobox has positive width or
positive height. -/
theorem minBoundingHorobox_width_or_height_pos {P : Finset (HypSpace d)} (hcard : 2 ≤ P.card) :
    let hP : P.Nonempty := Finset.card_pos.mp (by omega)
    0 < (minBoundingHorobox P hP).width ∨ 0 < (minBoundingHorobox P hP).height := by
  have hP : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  by_cases hz : p.height = q.height
  · left
    have hx : p.horiz ≠ q.horiz := fun h ↦ hpq (HypSpace.ext h hz)
    have hcoord : ∃ k : Fin (d - 1), p.coord k ≠ q.coord k := by
      by_contra hall
      push Not at hall
      exact hx (HypSpace.coord_eq_iff.mpr hall)
    obtain ⟨k, hk⟩ := hcoord
    have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨k, Finset.mem_univ k⟩
    have hzMin_pos : 0 < P.inf' hP (fun r ↦ r.height) := by
      rw [Finset.lt_inf'_iff]; intro r _; exact r.height_pos
    have hspan_pos : 0 < P.sup' hP (fun r ↦ r.coord k) - P.inf' hP (fun r ↦ r.coord k) := by
      have hp_lo := Finset.inf'_le (f := fun r : HypSpace d ↦ r.coord k) hp
      have hp_hi := Finset.le_sup' (f := fun r : HypSpace d ↦ r.coord k) hp
      have hq_lo := Finset.inf'_le (f := fun r : HypSpace d ↦ r.coord k) hq
      have hq_hi := Finset.le_sup' (f := fun r : HypSpace d ↦ r.coord k) hq
      rcases lt_or_gt_of_ne hk with hlt | hgt <;> linarith
    have hle : P.sup' hP (fun r ↦ r.coord k) - P.inf' hP (fun r ↦ r.coord k) ≤
        Finset.univ.sup' hne (fun j ↦
          P.sup' hP (fun r ↦ r.coord j) - P.inf' hP (fun r ↦ r.coord j)) :=
      Finset.le_sup' (f := fun j ↦
        P.sup' hP (fun r ↦ r.coord j) - P.inf' hP (fun r ↦ r.coord j)) (Finset.mem_univ k)
    simp only [minBoundingHorobox, hne, ↓reduceDIte]
    exact div_pos (hspan_pos.trans_le hle) hzMin_pos
  · right
    have hzMin_pos : 0 < P.inf' hP (fun r ↦ r.height) := by
      rw [Finset.lt_inf'_iff]; intro r _; exact r.height_pos
    have hlt : P.inf' hP (fun r ↦ r.height) < P.sup' hP (fun r ↦ r.height) := by
      have hp_lo := Finset.inf'_le (f := fun r : HypSpace d ↦ r.height) hp
      have hp_hi := Finset.le_sup' (f := fun r : HypSpace d ↦ r.height) hp
      have hq_lo := Finset.inf'_le (f := fun r : HypSpace d ↦ r.height) hq
      have hq_hi := Finset.le_sup' (f := fun r : HypSpace d ↦ r.height) hq
      rcases lt_or_gt_of_ne hz with h1 | h2 <;> linarith
    simp only [minBoundingHorobox]
    exact Real.logb_pos (by norm_num) ((one_lt_div hzMin_pos).mpr hlt)

/-- The vertical span of the minimum bounding horobox is at most `diam P / log 2`. -/
theorem minBoundingHorobox_height_mul_log_le_diam {P : Finset (HypSpace d)} (hP : P.Nonempty) :
    (minBoundingHorobox P hP).height * Real.log 2 ≤ Metric.diam (P : Set (HypSpace d)) := by
  obtain ⟨pMin, hpMin, hpMin_eq⟩ := Finset.exists_mem_eq_inf' hP (fun p : HypSpace d ↦ p.height)
  obtain ⟨pMax, hpMax, hpMax_eq⟩ := Finset.exists_mem_eq_sup' hP (fun p : HypSpace d ↦ p.height)
  have hzMin_pos : 0 < pMin.height := pMin.height_pos
  have hle : pMin.height ≤ pMax.height := by
    rw [← hpMin_eq, ← hpMax_eq]
    obtain ⟨p0, hp0⟩ := hP
    exact (Finset.inf'_le (f := fun p : HypSpace d ↦ p.height) hp0).trans
      (Finset.le_sup' (f := fun p : HypSpace d ↦ p.height) hp0)
  have h1 : (minBoundingHorobox P hP).height * Real.log 2 =
      Real.log (pMax.height / pMin.height) := by
    simp only [minBoundingHorobox, ← hpMin_eq, ← hpMax_eq, Real.logb]
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [h1, ← abs_of_nonneg (Real.log_nonneg ((one_le_div hzMin_pos).mpr hle))]
  exact (HypSpace.abs_log_div_le_dist pMax pMin).trans
    (Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hpMax hpMin)

/-- Sharp relation between minimum-bounding-horobox width and hyperbolic diameter of `P`:
`w ≤ 2 * (exp (diam P) - 1)`. -/
theorem minBoundingHorobox_width_le_two_mul_exp_diam_sub_one (hd : 2 ≤ d)
    {P : Finset (HypSpace d)} (hP : P.Nonempty) :
    (minBoundingHorobox P hP).width ≤
      2 * (Real.exp (Metric.diam (P : Set (HypSpace d))) - 1) := by
  have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨p0, hp0, hp0_eq⟩ := Finset.exists_mem_eq_inf' hP (fun p : HypSpace d ↦ p.height)
  obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup' hne
    (fun j : Fin (d - 1) ↦ P.sup' hP (fun p ↦ p.coord j) - P.inf' hP (fun p ↦ p.coord j))
  obtain ⟨p1, hp1, hp1_eq⟩ := Finset.exists_mem_eq_inf' hP (fun p : HypSpace d ↦ p.coord k)
  obtain ⟨p2, hp2, hp2_eq⟩ := Finset.exists_mem_eq_sup' hP (fun p : HypSpace d ↦ p.coord k)
  set D : ℝ := Metric.diam (P : Set (HypSpace d))
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  have hw_eq : (minBoundingHorobox P hP).width = (p2.coord k - p1.coord k) / p0.height := by
    simp only [minBoundingHorobox, hne, ↓reduceDIte, ← hk_eq, ← hp0_eq, ← hp1_eq, ← hp2_eq]
  have hbd := P.finite_toSet.isBounded
  have htri : p2.coord k - p1.coord k ≤
      |p2.coord k - p0.coord k| + |p1.coord k - p0.coord k| := by
    calc p2.coord k - p1.coord k
        = (p2.coord k - p0.coord k) - (p1.coord k - p0.coord k) := by ring
      _ ≤ |p2.coord k - p0.coord k| + |p1.coord k - p0.coord k| := by
        linarith [le_abs_self (p2.coord k - p0.coord k), neg_le_abs (p1.coord k - p0.coord k)]
  have hex : ∃ q ∈ P, (p2.coord k - p1.coord k) / 2 ≤ |q.coord k - p0.coord k| := by
    rcases le_total |p1.coord k - p0.coord k| |p2.coord k - p0.coord k| with h | h
    · exact ⟨p2, hp2, by linarith⟩
    · exact ⟨p1, hp1, by linarith⟩
  obtain ⟨q, hq, hq_coord⟩ := hex
  have hq_height_ge : p0.height ≤ q.height := by
    rw [← hp0_eq]; exact Finset.inf'_le (f := fun p : HypSpace d ↦ p.height) hq
  have hdist_le : dist q p0 ≤ D := Metric.dist_le_diam_of_mem hbd hq hp0
  have hlog_le : Real.log (q.height / p0.height) ≤ D := by
    have hnn := Real.log_nonneg ((one_le_div p0.height_pos).mpr hq_height_ge)
    exact (abs_of_nonneg hnn ▸ HypSpace.abs_log_div_le_dist q p0).trans hdist_le
  have hratio_le : q.height / p0.height ≤ Real.exp D := by
    calc q.height / p0.height = Real.exp (Real.log (q.height / p0.height)) :=
          (Real.exp_log (div_pos q.height_pos p0.height_pos)).symm
      _ ≤ Real.exp D := Real.exp_le_exp.mpr hlog_le
  have hsqrt_le : √(q.height / p0.height) ≤ Real.exp (D / 2) := by
    rw [← Real.sqrt_sq (Real.exp_pos (D / 2)).le]
    apply Real.sqrt_le_sqrt
    rw [sq, ← Real.exp_add, add_halves]
    exact hratio_le
  have hnorm_ge : (p2.coord k - p1.coord k) / 2 ≤ ‖q.horiz - p0.horiz‖ :=
    hq_coord.trans (HypSpace.abs_coord_sub_le_norm q p0 k)
  have hsinh_ge : ‖q.horiz - p0.horiz‖ / (2 * √(q.height * p0.height)) ≤ Real.sinh (D / 2) := by
    have h1 := HypSpace.two_mul_arsinh_horiz_le_dist q p0
    have h2 : Real.arsinh (‖q.horiz - p0.horiz‖ / (2 * √(q.height * p0.height))) ≤ D / 2 := by
      linarith
    calc ‖q.horiz - p0.horiz‖ / (2 * √(q.height * p0.height))
        = Real.sinh (Real.arsinh (‖q.horiz - p0.horiz‖ / (2 * √(q.height * p0.height)))) :=
          (Real.sinh_arsinh _).symm
      _ ≤ Real.sinh (D / 2) := Real.sinh_strictMono.monotone h2
  have hw_le_sinh : (minBoundingHorobox P hP).width ≤
      4 * Real.exp (D / 2) * Real.sinh (D / 2) := by
    rw [hw_eq]
    have hstep : (p2.coord k - p1.coord k) / (4 * √(q.height * p0.height)) ≤ Real.sinh (D / 2) := by
      calc (p2.coord k - p1.coord k) / (4 * √(q.height * p0.height))
          = ((p2.coord k - p1.coord k) / 2) / (2 * √(q.height * p0.height)) := by ring
        _ ≤ ‖q.horiz - p0.horiz‖ / (2 * √(q.height * p0.height)) := by gcongr
        _ ≤ Real.sinh (D / 2) := hsinh_ge
    have hsqrt_id : √(q.height * p0.height) / p0.height = √(q.height / p0.height) := by
      rw [Real.sqrt_mul q.height_pos.le, Real.sqrt_div q.height_pos.le]
      have hp0_sq : √p0.height * √p0.height = p0.height := Real.mul_self_sqrt p0.height_pos.le
      have hsp : √p0.height ≠ 0 := (Real.sqrt_pos.mpr p0.height_pos).ne'
      calc √q.height * √p0.height / p0.height
          = √q.height * √p0.height / (√p0.height * √p0.height) := by rw [hp0_sq]
        _ = √q.height / √p0.height := mul_div_mul_right _ _ hsp
    have hmul : (p2.coord k - p1.coord k) / p0.height ≤
        4 * √(q.height / p0.height) * Real.sinh (D / 2) := by
      rw [← hsqrt_id]
      have h1 := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4)
        (Real.sqrt_pos.mpr (mul_pos q.height_pos p0.height_pos)))).mp hstep
      have h2 := div_le_div_of_nonneg_right h1 p0.height_pos.le
      linarith [show Real.sinh (D / 2) * (4 * √(q.height * p0.height)) / p0.height =
        4 * (√(q.height * p0.height) / p0.height) * Real.sinh (D / 2) by ring]
    have hsinh_nn : 0 ≤ Real.sinh (D / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
    calc (p2.coord k - p1.coord k) / p0.height
        ≤ 4 * √(q.height / p0.height) * Real.sinh (D / 2) := hmul
      _ ≤ 4 * Real.exp (D / 2) * Real.sinh (D / 2) := by gcongr
  have hident : 4 * Real.exp (D / 2) * Real.sinh (D / 2) = 2 * (Real.exp D - 1) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (D / 2) * Real.exp (D / 2) = Real.exp D := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (D / 2) * Real.exp (-(D / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show 4 * Real.exp (D / 2) * ((Real.exp (D / 2) - Real.exp (-(D / 2))) / 2) =
      2 * (Real.exp (D / 2) * Real.exp (D / 2) - Real.exp (D / 2) * Real.exp (-(D / 2))) by ring]
  linarith

/-- Reference root width at level `ℓ ∈ ℤ`: `2^{2^ℓ - 1} / √(d - 1)` for `ℓ ≥ 0`, and
`2^ℓ / √(d - 1)` for `ℓ < 0` (`main.tex:269-270`). -/
def levelWidth (d : ℕ) (ℓ : ℤ) : ℝ :=
  if 0 ≤ ℓ then (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) / √((d : ℝ) - 1)
  else (2 : ℝ) ^ ℓ / √((d : ℝ) - 1)

/-- Cell height at level `ℓ ∈ ℤ`: `2^ℓ`. -/
def levelHeight (ℓ : ℤ) : ℝ := (2 : ℝ) ^ ℓ

theorem levelWidth_of_nonneg (d : ℕ) {ℓ : ℤ} (hℓ : 0 ≤ ℓ) :
    levelWidth d ℓ = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) / √((d : ℝ) - 1) := by
  simp [levelWidth, hℓ]

theorem levelWidth_of_neg (d : ℕ) {ℓ : ℤ} (hℓ : ℓ < 0) :
    levelWidth d ℓ = (2 : ℝ) ^ ℓ / √((d : ℝ) - 1) := by
  simp [levelWidth, not_le.mpr hℓ]

theorem levelHeight_eq (ℓ : ℤ) : levelHeight ℓ = (2 : ℝ) ^ ℓ := by rfl

theorem levelHeight_pos (ℓ : ℤ) : 0 < levelHeight ℓ :=
  zpow_pos (by norm_num) ℓ

theorem levelWidth_pos (hd : 2 ≤ d) (ℓ : ℤ) : 0 < levelWidth d ℓ := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  unfold levelWidth
  split_ifs
  · exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.mpr hd1)
  · exact div_pos (zpow_pos (by norm_num) _) (Real.sqrt_pos.mpr hd1)

theorem levelHeight_strictMono : StrictMono levelHeight := by
  intro a b hab
  exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hab

theorem levelWidth_strictMono (hd : 2 ≤ d) : StrictMono (levelWidth d) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  intro a b hab
  unfold levelWidth
  split_ifs with ha hb hb
  · apply div_lt_div_of_pos_right _ hsd
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hab]
  · omega
  · apply div_lt_div_of_pos_right _ hsd
    have h1 : (2 : ℝ) ^ a < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ b - 1) := by
      apply Real.one_le_rpow (by norm_num)
      have : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_zpow₀ (by norm_num) hb
      linarith
    linarith
  · apply div_lt_div_of_pos_right _ hsd
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hab

private lemma exists_level_fitting (hd : 2 ≤ d) (w h : ℝ) :
    ∃ ℓ : ℤ, w ≤ levelWidth d ℓ ∧ h ≤ levelHeight ℓ := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max h (max 1 (w * √((d : ℝ) - 1) + 2)))
  refine ⟨(n : ℤ), ?_, ?_⟩
  · simp only [levelWidth, Nat.cast_nonneg, ↓reduceIte]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hd1)]
    have h2n : (n : ℝ) < (2 : ℝ) ^ (n : ℤ) := by
      rw [zpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    have h1 : (n : ℝ) - 1 ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (n : ℤ) - 1) := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n : ℤ) := one_le_zpow₀ (by norm_num) (Nat.cast_nonneg n)
      have hstep : (2 : ℝ) ^ (n : ℤ) - 1 < (2 : ℝ) ^ ((2 : ℝ) ^ (n : ℤ) - 1) := by
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n : ℤ) - 1 := by linarith
        have hexp : ∀ t : ℝ, 0 ≤ t → t < (2 : ℝ) ^ t := by
          intro t ht
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          have hsq : Real.exp (Real.log 2 * t) ≥
              1 + Real.log 2 * t + (Real.log 2 * t) ^ 2 / 2 := by
            have := Real.sum_le_exp_of_nonneg (mul_nonneg hln2_pos.le ht) 3
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          have hln2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hsq2 : (0.693 * t) ^ 2 ≤ (Real.log 2 * t) ^ 2 := by gcongr
          nlinarith [sq_nonneg (t - 1)]
        exact hexp _ hpos
      linarith
    have hwn : w * √((d : ℝ) - 1) + 2 < (n : ℝ) :=
      (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn)
    linarith
  · simp only [levelHeight, zpow_natCast]
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hhn : h < (n : ℝ) := (le_max_left _ _).trans_lt hn
    linarith

private lemma exists_level_lower_bound (hd : 2 ≤ d) {w h : ℝ} (hpos : 0 < w ∨ 0 < h) :
    ∃ ℓ₀ : ℤ, ∀ ℓ : ℤ, w ≤ levelWidth d ℓ ∧ h ≤ levelHeight ℓ → ℓ₀ ≤ ℓ := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rcases hpos with hw | hh
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (w * √((d : ℝ) - 1)) + 1)
    refine ⟨-(n : ℤ), fun ℓ ⟨hw', _⟩ ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hle : levelWidth d ℓ < w := by
      have h1 : levelWidth d ℓ ≤ levelWidth d (-(n : ℤ)) :=
        (levelWidth_strictMono hd).monotone hlt.le
      have h2 : levelWidth d (-(n : ℤ)) < w := by
        have hpos_n : 0 < n := by
          have h0 : (1 : ℝ) < (n : ℝ) := by
            have : (0 : ℝ) < 1 / (w * √((d : ℝ) - 1)) := by positivity
            linarith
          exact_mod_cast (by linarith : (0 : ℝ) < n)
        have hneg_n : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
        simp only [levelWidth, hneg_n, ↓reduceIte, zpow_neg, zpow_natCast]
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hd1)]
        have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        have h1' : 1 / (w * √((d : ℝ) - 1)) < (2 : ℝ) ^ n := by linarith
        rw [inv_eq_one_div]
        have hmul := (div_lt_iff₀ (by positivity : 0 < w * √((d : ℝ) - 1))).mp h1'
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr (by linarith)
      exact h1.trans_lt h2
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / h + 1)
    refine ⟨-(n : ℤ), fun ℓ ⟨_, hh'⟩ ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hle : levelHeight ℓ < h := by
      have h1 : levelHeight ℓ ≤ levelHeight (-(n : ℤ)) :=
        levelHeight_strictMono.monotone hlt.le
      have h2 : levelHeight (-(n : ℤ)) < h := by
        simp only [levelHeight, zpow_neg, zpow_natCast, inv_eq_one_div]
        have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        have h1' : 1 / h < (2 : ℝ) ^ n := by linarith
        have hmul := (div_lt_iff₀ hh).mp h1'
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr (by linarith)
      exact h1.trans_lt h2
    linarith

/-- The root level `ℓ ∈ ℤ` of the hyperbolic quadtree `Q(P)` (`main.tex:269-270`): the smallest
integer `ℓ` such that `w ≤ levelWidth d ℓ` and `h ≤ levelHeight ℓ`. -/
def rootLevel (hd : 2 ≤ d) (P : Finset (HypSpace d)) (hcard : 2 ≤ P.card) : ℤ :=
  let hP : P.Nonempty := Finset.card_pos.mp (by omega)
  let C0 := minBoundingHorobox P hP
  Classical.choose <| Int.exists_least_of_bdd
    (exists_level_lower_bound hd (minBoundingHorobox_width_or_height_pos hcard))
    (exists_level_fitting hd C0.width C0.height)

/-- Minimality characterization of `rootLevel`: the minimum bounding horobox fits at `rootLevel`
and does not fit at any strictly smaller integer level. -/
theorem rootLevel_spec (hd : 2 ≤ d) (P : Finset (HypSpace d)) (hcard : 2 ≤ P.card) :
    let hP : P.Nonempty := Finset.card_pos.mp (by omega)
    let C0 := minBoundingHorobox P hP
    let ℓ := rootLevel hd P hcard
    (C0.width ≤ levelWidth d ℓ ∧ C0.height ≤ levelHeight ℓ) ∧
    ∀ m : ℤ, C0.width ≤ levelWidth d m → C0.height ≤ levelHeight m → ℓ ≤ m := by
  let hP : P.Nonempty := Finset.card_pos.mp (by omega)
  let C0 := minBoundingHorobox P hP
  have hspec := Classical.choose_spec <| Int.exists_least_of_bdd
    (exists_level_lower_bound hd (minBoundingHorobox_width_or_height_pos hcard))
    (exists_level_fitting hd C0.width C0.height)
  exact ⟨hspec.1, fun m hw hh ↦ hspec.2 m ⟨hw, hh⟩⟩

/-- The root cell of the hyperbolic quadtree `Q(P)` (`main.tex:269-270`). -/
def rootCell (hd : 2 ≤ d) (P : Finset (HypSpace d)) (hcard : 2 ≤ P.card) : Horobox d :=
  let hP : P.Nonempty := Finset.card_pos.mp (by omega)
  let C0 := minBoundingHorobox P hP
  let ℓ := rootLevel hd P hcard
  { baseX := C0.baseX
    baseZ := C0.baseZ
    baseZ_pos := C0.baseZ_pos
    width := levelWidth d ℓ
    width_nonneg := (levelWidth_pos hd ℓ).le
    height := levelHeight ℓ
    height_nonneg := (levelHeight_pos ℓ).le }

/-- Every point of `P` is contained in the root cell of `Q(P)`. -/
theorem mem_rootCell (hd : 2 ≤ d) {P : Finset (HypSpace d)} (hcard : 2 ≤ P.card)
    {p : HypSpace d} (hp : p ∈ P) :
    p ∈ (rootCell hd P hcard).toClosedSet := by
  have hP : P.Nonempty := Finset.card_pos.mp (by omega)
  have hmem := mem_minBoundingHorobox hP hp
  rw [Horobox.mem_toClosedSet_iff] at hmem ⊢
  have hfit := (rootLevel_spec hd P hcard).1
  simp only [rootCell]
  refine ⟨fun k ↦ ⟨(hmem.1 k).1, ?_⟩, hmem.2.1, ?_⟩
  · have hmul : (minBoundingHorobox P hP).baseZ * (minBoundingHorobox P hP).width ≤
        (minBoundingHorobox P hP).baseZ * levelWidth d (rootLevel hd P hcard) :=
      mul_le_mul_of_nonneg_left hfit.1 (minBoundingHorobox P hP).baseZ_pos.le
    linarith [(hmem.1 k).2]
  · have hpow : (2 : ℝ) ^ (minBoundingHorobox P hP).height ≤
        (2 : ℝ) ^ levelHeight (rootLevel hd P hcard) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hfit.2
    have hmul := mul_le_mul_of_nonneg_left hpow (minBoundingHorobox P hP).baseZ_pos.le
    exact hmem.2.2.trans hmul

end RootConstruction

/-! ### Cell subdivision and Lemma `lem:cells` (`main.tex:273-312`) -/

section Subdivision

variable {d : ℕ}

/-- Number of children of a hyperbolic quadtree cell at level `ℓ` (`main.tex:274-277`):
`2^d` for `ℓ ≤ 0`, and `2^{2^{ℓ-1} (d - 1)} + 1` for `ℓ > 0`. -/
def numChildren (d : ℕ) (ℓ : ℤ) : ℕ :=
  if ℓ ≤ 0 then 2 ^ d else 2 ^ (2 ^ (ℓ - 1).toNat * (d - 1)) + 1

theorem numChildren_of_nonpos (d : ℕ) {ℓ : ℤ} (hℓ : ℓ ≤ 0) :
    numChildren d ℓ = 2 ^ d := by
  simp [numChildren, hℓ]

theorem numChildren_of_pos (d : ℕ) {ℓ : ℤ} (hℓ : 0 < ℓ) :
    numChildren d ℓ = 2 ^ (2 ^ (ℓ - 1).toNat * (d - 1)) + 1 := by
  simp [numChildren, not_le.mpr hℓ]

/-- Child relation for hyperbolic quadtree subdivision (`main.tex:273-277`):
- For `ℓ ≤ 0`: `2^d` Euclidean-midpoint children (lower half has width `w / 2`, upper half has
  width `(w / 2) / 2^{h / 2}`, all of height `h / 2`).
- For `ℓ > 0`: `1` top child of width `w / 2^{h / 2}` plus a grid of `2^{(h/2)(d-1)}` bottom
  children of width `w / 2^{h / 2}`, all of height `h / 2`. -/
def IsChildCell (d : ℕ) (ℓ : ℤ) (C C' : Horobox d) : Prop :=
  if ℓ ≤ 0 then
    ∃ (side : Fin (d - 1) → Fin 2) (isTop : Bool),
      C'.baseX = WithLp.toLp 2 (fun k ↦ C.baseX.ofLp k + (side k : ℝ) * (C.baseZ * C.width / 2)) ∧
      C'.height = C.height / 2 ∧
      if isTop then
        C'.baseZ = C.baseZ * (2 : ℝ) ^ (C.height / 2) ∧
        C'.width = (C.width / 2) / (2 : ℝ) ^ (C.height / 2)
      else
        C'.baseZ = C.baseZ ∧
        C'.width = C.width / 2
  else
    let m : ℕ := 2 ^ (ℓ - 1).toNat
    C'.height = C.height / 2 ∧
    C'.width = C.width / (2 : ℝ) ^ (C.height / 2) ∧
    ((C'.baseX = C.baseX ∧ C'.baseZ = C.baseZ * (2 : ℝ) ^ (C.height / 2)) ∨
     ∃ grid : Fin (d - 1) → Fin (2 ^ m),
       C'.baseX = WithLp.toLp 2 (fun k ↦
         C.baseX.ofLp k + (grid k : ℝ) * (C.baseZ * C.width / (2 : ℝ) ^ (C.height / 2))) ∧
       C'.baseZ = C.baseZ)

theorem isChildCell_of_nonpos {d : ℕ} {ℓ : ℤ} (hℓ : ℓ ≤ 0) (C C' : Horobox d) :
    IsChildCell d ℓ C C' ↔
      ∃ (side : Fin (d - 1) → Fin 2) (isTop : Bool),
        C'.baseX =
          WithLp.toLp 2 (fun k ↦ C.baseX.ofLp k + (side k : ℝ) * (C.baseZ * C.width / 2)) ∧
        C'.height = C.height / 2 ∧
        if isTop then
          C'.baseZ = C.baseZ * (2 : ℝ) ^ (C.height / 2) ∧
          C'.width = (C.width / 2) / (2 : ℝ) ^ (C.height / 2)
        else
          C'.baseZ = C.baseZ ∧
          C'.width = C.width / 2 := by
  simp [IsChildCell, hℓ]

theorem isChildCell_of_pos {d : ℕ} {ℓ : ℤ} (hℓ : 0 < ℓ) (C C' : Horobox d) :
    IsChildCell d ℓ C C' ↔
      let m : ℕ := 2 ^ (ℓ - 1).toNat
      C'.height = C.height / 2 ∧
      C'.width = C.width / (2 : ℝ) ^ (C.height / 2) ∧
      ((C'.baseX = C.baseX ∧ C'.baseZ = C.baseZ * (2 : ℝ) ^ (C.height / 2)) ∨
       ∃ grid : Fin (d - 1) → Fin (2 ^ m),
         C'.baseX = WithLp.toLp 2 (fun k ↦
           C.baseX.ofLp k + (grid k : ℝ) * (C.baseZ * C.width / (2 : ℝ) ^ (C.height / 2))) ∧
         C'.baseZ = C.baseZ) := by
  simp [IsChildCell, not_le.mpr hℓ]

/-- Reachable cells of the hyperbolic quadtree `Q(P)` at level `ℓ ∈ ℤ`. -/
inductive IsQuadtreeCell (hd : 2 ≤ d) (P : Finset (HypSpace d)) (hcard : 2 ≤ P.card) :
    ℤ → Horobox d → Prop
  | root : IsQuadtreeCell hd P hcard (rootLevel hd P hcard) (rootCell hd P hcard)
  | child {ℓ : ℤ} {C C' : Horobox d} :
      IsQuadtreeCell hd P hcard ℓ C → IsChildCell d ℓ C C' →
      IsQuadtreeCell hd P hcard (ℓ - 1) C'

/-- The child index type of a cell at level `ℓ`, having exact cardinality `numChildren d ℓ`. -/
def ChildIdx (d : ℕ) (ℓ : ℤ) : Type :=
  if ℓ ≤ 0 then (Fin (d - 1) → Fin 2) × Bool
  else Option (Fin (d - 1) → Fin (2 ^ (2 ^ (ℓ - 1).toNat)))

/-- Construct the `idx`-th child cell of `C` at level `ℓ`. -/
def childCellAt (ℓ : ℤ) (C : Horobox d) (idx : ChildIdx d ℓ) : Horobox d :=
  if hle : ℓ ≤ 0 then
    let p : (Fin (d - 1) → Fin 2) × Bool := cast (by simp [ChildIdx, hle]) idx
    if p.2 then
      { baseX := WithLp.toLp 2 (fun k ↦ C.baseX.ofLp k + (p.1 k : ℝ) * (C.baseZ * C.width / 2))
        baseZ := C.baseZ * (2 : ℝ) ^ (C.height / 2)
        baseZ_pos := mul_pos C.baseZ_pos (Real.rpow_pos_of_pos (by norm_num) _)
        width := (C.width / 2) / (2 : ℝ) ^ (C.height / 2)
        width_nonneg := div_nonneg (div_nonneg C.width_nonneg (by norm_num))
          (Real.rpow_pos_of_pos (by norm_num) _).le
        height := C.height / 2
        height_nonneg := div_nonneg C.height_nonneg (by norm_num) }
    else
      { baseX := WithLp.toLp 2 (fun k ↦ C.baseX.ofLp k + (p.1 k : ℝ) * (C.baseZ * C.width / 2))
        baseZ := C.baseZ
        baseZ_pos := C.baseZ_pos
        width := C.width / 2
        width_nonneg := div_nonneg C.width_nonneg (by norm_num)
        height := C.height / 2
        height_nonneg := div_nonneg C.height_nonneg (by norm_num) }
  else
    let q : Option (Fin (d - 1) → Fin (2 ^ (2 ^ (ℓ - 1).toNat))) :=
      cast (by simp [ChildIdx, hle]) idx
    match q with
    | none =>
      { baseX := C.baseX
        baseZ := C.baseZ * (2 : ℝ) ^ (C.height / 2)
        baseZ_pos := mul_pos C.baseZ_pos (Real.rpow_pos_of_pos (by norm_num) _)
        width := C.width / (2 : ℝ) ^ (C.height / 2)
        width_nonneg := div_nonneg C.width_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
        height := C.height / 2
        height_nonneg := div_nonneg C.height_nonneg (by norm_num) }
    | some grid =>
      { baseX := WithLp.toLp 2 (fun k ↦
          C.baseX.ofLp k + (grid k : ℝ) * (C.baseZ * C.width / (2 : ℝ) ^ (C.height / 2)))
        baseZ := C.baseZ
        baseZ_pos := C.baseZ_pos
        width := C.width / (2 : ℝ) ^ (C.height / 2)
        width_nonneg := div_nonneg C.width_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
        height := C.height / 2
        height_nonneg := div_nonneg C.height_nonneg (by norm_num) }

/-- `ChildIdx d ℓ` is finite of cardinality `numChildren d ℓ` (when `1 ≤ d`). -/
theorem card_childIdx (hd : 1 ≤ d) (ℓ : ℤ) :
    Nat.card (ChildIdx d ℓ) = numChildren d ℓ := by
  unfold ChildIdx numChildren
  split_ifs
  · rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [← pow_succ, Nat.sub_add_cancel hd]
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]

/-- The `childCellAt` map covers exactly the cells satisfying `IsChildCell d ℓ C`. -/
theorem isChildCell_iff_exists_childIdx (ℓ : ℤ) (C C' : Horobox d) :
    IsChildCell d ℓ C C' ↔ ∃ idx : ChildIdx d ℓ, childCellAt ℓ C idx = C' := by
  constructor
  · intro h
    unfold IsChildCell at h
    by_cases hle : ℓ ≤ 0
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨side, isTop, hx, hh, hrest⟩ := h
      refine ⟨cast (by simp [ChildIdx, hle]) (side, isTop), ?_⟩
      simp only [childCellAt, hle, ↓reduceDIte, cast_cast, cast_eq]
      cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      · exact Horobox.ext hx.symm hrest.1.symm hrest.2.symm hh.symm
      · exact Horobox.ext hx.symm hrest.1.symm hrest.2.symm hh.symm
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨hh, hw, hcases⟩ := h
      rcases hcases with ⟨hx, hz⟩ | ⟨grid, hx, hz⟩
      · refine ⟨cast (by simp [ChildIdx, hle])
          (none : Option (Fin (d - 1) → Fin (2 ^ (2 ^ (ℓ - 1).toNat)))), ?_⟩
        simp only [childCellAt, hle, ↓reduceDIte, cast_cast, cast_eq]
        exact Horobox.ext hx.symm hz.symm hw.symm hh.symm
      · refine ⟨cast (by simp [ChildIdx, hle])
          (some grid : Option (Fin (d - 1) → Fin (2 ^ (2 ^ (ℓ - 1).toNat)))), ?_⟩
        simp only [childCellAt, hle, ↓reduceDIte, cast_cast, cast_eq]
        exact Horobox.ext hx.symm hz.symm hw.symm hh.symm
  · rintro ⟨idx, rfl⟩
    unfold IsChildCell childCellAt
    by_cases hle : ℓ ≤ 0
    · simp only [hle, ↓reduceDIte, ↓reduceIte]
      set p : (Fin (d - 1) → Fin 2) × Bool := cast (by simp [ChildIdx, hle]) idx
      refine ⟨p.1, p.2, ?_⟩
      cases hp : p.2 <;> simp
    · simp only [hle, ↓reduceDIte, ↓reduceIte]
      set q : Option (Fin (d - 1) → Fin (2 ^ (2 ^ (ℓ - 1).toNat))) :=
        cast (by simp [ChildIdx, hle]) idx
      cases q with
      | none => exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      | some grid => exact ⟨rfl, rfl, Or.inr ⟨grid, rfl, rfl⟩⟩

/-- For `ℓ ≥ 0`, `horoboxDiamFormula` takes its first branch:
`diam(R(x, z, 2^{2^ℓ - 1}/√(d-1), 2^ℓ)) = 2 * arsinh(2^{2^ℓ - 2})`. -/
theorem horoboxDiamFormula_nonneg_level (hd : 2 ≤ d) {ℓ : ℤ} (hℓ : 0 ≤ ℓ) :
    horoboxDiamFormula d ((2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) / √((d : ℝ) - 1)) ((2 : ℝ) ^ ℓ) =
      2 * Real.arsinh ((2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  set u : ℝ := (2 : ℝ) ^ ℓ
  have hu : 1 ≤ u := one_le_zpow₀ (by norm_num) hℓ
  set M : ℝ := (2 : ℝ) ^ u
  have hM : 2 ≤ M := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
  have hM_half : (2 : ℝ) ^ (u - 1) = M / 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hcond : √((M - 1) / ((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (u - 1) / √((d : ℝ) - 1) := by
    rw [Real.sqrt_div (by linarith)]
    apply div_le_div_of_nonneg_right _ hsd.le
    rw [hM_half, Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  rw [horoboxDiamFormula_of_ge hcond]
  congr 2
  rw [mul_div_assoc', div_mul_cancel₀ _ hsd.ne',
    show (1 / 2 : ℝ) * (2 : ℝ) ^ (u - 1) = (2 : ℝ) ^ (u - 2) by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one, Real.rpow_two]
      ring]

/-- For `ℓ < 0` and `0 ≤ α ≤ 1`, `horoboxDiamFormula` takes its second branch:
`diam = 2 * arsinh(1/2 * √((α² · 4^ℓ + (2^{2^ℓ} - 1)²) / 2^{2^ℓ}))`. -/
theorem horoboxDiamFormula_neg_level (hd : 2 ≤ d) {ℓ : ℤ} (hℓ : ℓ < 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    horoboxDiamFormula d (α * (2 : ℝ) ^ ℓ / √((d : ℝ) - 1)) ((2 : ℝ) ^ ℓ) =
      2 * Real.arsinh
        ((1 / 2 : ℝ) *
          √((α ^ 2 * (4 : ℝ) ^ ℓ + ((2 : ℝ) ^ ((2 : ℝ) ^ ℓ) - 1) ^ 2) /
            (2 : ℝ) ^ ((2 : ℝ) ^ ℓ))) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  set u : ℝ := (2 : ℝ) ^ ℓ
  have hu_pos : 0 < u := zpow_pos (by norm_num) ℓ
  have hu_le : u ≤ 1 / 2 := by
    have h1 : ℓ ≤ -1 := by omega
    calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h1
      _ = 1 / 2 := by norm_num
  have hln2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2u_sub : u ^ 2 < (2 : ℝ) ^ u - 1 := by
    have hexp : 1 + u * Real.log 2 ≤ (2 : ℝ) ^ u := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) u]
      linarith [Real.add_one_le_exp (u * Real.log 2)]
    nlinarith
  have hcond : α * u / √((d : ℝ) - 1) < √(((2 : ℝ) ^ u - 1) / ((d : ℝ) - 1)) := by
    rw [Real.sqrt_div (by nlinarith)]
    apply div_lt_div_of_pos_right _ hsd
    have h1 : (α * u) ^ 2 < (2 : ℝ) ^ u - 1 := by
      have : α ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg u]
    rw [Real.lt_sqrt (mul_nonneg hα0 hu_pos.le)]
    exact h1
  rw [horoboxDiamFormula_of_lt hcond]
  congr 4
  have hsq_d : ((d : ℝ) - 1) * (α * u / √((d : ℝ) - 1)) ^ 2 = α ^ 2 * (4 : ℝ) ^ ℓ := by
    rw [div_pow, Real.sq_sqrt hd1.le]
    have h4 : (4 : ℝ) ^ ℓ = u ^ 2 := by
      have h22 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h22, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [h4]
    field_simp [hd1.ne']
  rw [hsq_d]

/-- Inductive cell-width invariant strengthening Lemma `lem:cells` to track the exact lower bound
`2^{2^ℓ - 1} ≤ α ≤ 1` for `ℓ < 0`. -/
private lemma quadtreeCell_invariant (hd : 2 ≤ d) {P : Finset (HypSpace d)} (hcard : 2 ≤ P.card)
    {ℓ : ℤ} {C : Horobox d} (hC : IsQuadtreeCell hd P hcard ℓ C) :
    C.height = (2 : ℝ) ^ ℓ ∧
    (0 ≤ ℓ → C.width = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) / √((d : ℝ) - 1)) ∧
    (ℓ < 0 → ∃ α : ℝ, (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) ≤ α ∧ α ≤ 1 ∧
      C.width = α * (2 : ℝ) ^ ℓ / √((d : ℝ) - 1)) := by
  induction hC with
  | root =>
    refine ⟨rfl, fun hℓ ↦ ?_, fun hℓ ↦ ?_⟩
    · simp [rootCell, levelWidth, hℓ]
    · refine ⟨1, ?_, le_rfl, ?_⟩
      · apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        have h1 : (2 : ℝ) ^ (rootLevel hd P hcard) ≤ 1 :=
          zpow_le_one_of_nonpos₀ (by norm_num) hℓ.le
        linarith
      · have hnot : ¬ (0 : ℤ) ≤ rootLevel hd P hcard := not_le.mpr hℓ
        simp [rootCell, levelWidth, hnot]
  | @child ℓ C C' hC hchild ih =>
    obtain ⟨ih_h, ih_pos, ih_neg⟩ := ih
    have hpow_half : (2 : ℝ) ^ ℓ / 2 = (2 : ℝ) ^ (ℓ - 1) := by
      rw [zpow_sub₀ two_ne_zero, zpow_one]
    have h2l_eq : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by rw [← hpow_half]; ring
    by_cases hle : ℓ ≤ 0
    · simp only [IsChildCell, hle, ↓reduceIte] at hchild
      obtain ⟨side, isTop, _, hh', hrest⟩ := hchild
      have hh_eq : C'.height = (2 : ℝ) ^ (ℓ - 1) := by rw [hh', ih_h, hpow_half]
      refine ⟨hh_eq, fun hpos ↦ by omega, fun _ ↦ ?_⟩
      have hα_parent : ∃ α : ℝ, (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) ≤ α ∧ α ≤ 1 ∧
          C.width = α * (2 : ℝ) ^ ℓ / √((d : ℝ) - 1) := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · refine ⟨1, by norm_num, le_rfl, ?_⟩
          simpa using ih_pos le_rfl
        · exact ih_neg hlt
      obtain ⟨α, hα_lo, hα_hi, hα_w⟩ := hα_parent
      cases isTop with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrest
        refine ⟨α, ?_, hα_hi, ?_⟩
        · have hmono : (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1) - 1) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : ℓ - 1 ≤ ℓ)]
          exact hmono.trans hα_lo
        · rw [hrest.2, hα_w, ← hpow_half]; ring
      | true =>
        simp only [↓reduceIte] at hrest
        let α' : ℝ := α / (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1))
        refine ⟨α', ?_, ?_, ?_⟩
        · have hstep : (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1) - 1) =
              (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) / (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1)) := by
            rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 1; linarith
          rw [hstep]
          exact div_le_div_of_nonneg_right hα_lo (Real.rpow_pos_of_pos (by norm_num) _).le
        · have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1)) :=
            Real.one_le_rpow (by norm_num) (zpow_pos (by norm_num) _).le
          exact (div_le_one (by linarith)).mpr (hα_hi.trans hge1)
        · rw [hrest.2, hα_w, ih_h, hpow_half, h2l_eq]
          simp only [α']
          ring
    · simp only [IsChildCell, hle, ↓reduceIte] at hchild
      obtain ⟨hh', hw', _⟩ := hchild
      have hh_eq : C'.height = (2 : ℝ) ^ (ℓ - 1) := by rw [hh', ih_h, hpow_half]
      refine ⟨hh_eq, fun _ ↦ ?_, fun hneg ↦ by omega⟩
      have hw_parent := ih_pos (by omega)
      rw [hw', hw_parent, ih_h, hpow_half]
      have hsub : (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) / (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1)) =
          (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1) - 1) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; linarith
      rw [div_right_comm, hsub]

/-- **Lemma `lem:cells` (`main.tex:299-312`)**: Every cell `C` at level `ℓ` of the hyperbolic
quadtree `Q(P)` is a cube-based horobox of height `2^ℓ`; for `ℓ ≥ 0` its width is
`2^{2^ℓ - 1} / √(d - 1)` and its diameter is `2 * arsinh(2^{2^ℓ - 2})`; for `ℓ < 0` its width is
`α · 2^ℓ / √(d - 1)` with `α ∈ (1/2, 1]` and its diameter is
`2 * arsinh(1/2 * √((α² · 4^ℓ + (2^{2^ℓ} - 1)²) / 2^{2^ℓ}))`; and for any child `C'` of a level
`ℓ ≤ 0` cell, `α' / α ∈ {1, 2^{-2^{ℓ-1}}}`. -/
theorem quadtreeCell_properties (hd : 2 ≤ d) {P : Finset (HypSpace d)} (hcard : 2 ≤ P.card)
    {ℓ : ℤ} {C : Horobox d} (hC : IsQuadtreeCell hd P hcard ℓ C) :
    C.height = (2 : ℝ) ^ ℓ ∧
    (0 ≤ ℓ →
      C.width = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) / √((d : ℝ) - 1) ∧
      Metric.diam C.toSet = 2 * Real.arsinh ((2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2))) ∧
    (ℓ < 0 →
      ∃ α : ℝ, 1 / 2 < α ∧ α ≤ 1 ∧
        C.width = α * (2 : ℝ) ^ ℓ / √((d : ℝ) - 1) ∧
        Metric.diam C.toSet =
          2 * Real.arsinh
            ((1 / 2 : ℝ) *
              √((α ^ 2 * (4 : ℝ) ^ ℓ + ((2 : ℝ) ^ ((2 : ℝ) ^ ℓ) - 1) ^ 2) /
                (2 : ℝ) ^ ((2 : ℝ) ^ ℓ)))) ∧
    (∀ {C' : Horobox d}, IsChildCell d ℓ C C' → ℓ ≤ 0 →
      let α : ℝ := C.width * √((d : ℝ) - 1) / (2 : ℝ) ^ ℓ
      let α' : ℝ := C'.width * √((d : ℝ) - 1) / (2 : ℝ) ^ (ℓ - 1)
      α' / α = 1 ∨ α' / α = (2 : ℝ) ^ (-((2 : ℝ) ^ (ℓ - 1)))) := by
  obtain ⟨hh, hpos, hneg⟩ := quadtreeCell_invariant hd hcard hC
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  have hh_pos : 0 < C.height := by rw [hh]; exact zpow_pos (by norm_num) ℓ
  refine ⟨hh, fun hℓ ↦ ?_, fun hℓ ↦ ?_, fun hchild hle ↦ ?_⟩
  · have hw := hpos hℓ
    have hw_pos : 0 < C.width := by
      rw [hw]; exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) hsd
    refine ⟨hw, ?_⟩
    rw [Horobox.diam_toSet_eq hd C hw_pos hh_pos, hw, hh]
    exact horoboxDiamFormula_nonneg_level hd hℓ
  · obtain ⟨α, hα_lo, hα_hi, hw⟩ := hneg hℓ
    have hα_half : 1 / 2 < α := by
      have h1 : (1 / 2 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) := by
        have h2 : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
            (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) ℓ])
        have h3 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
        exact h3 ▸ h2
      exact h1.trans_le hα_lo
    have hw_pos : 0 < C.width := by
      rw [hw]
      exact div_pos (mul_pos (by linarith) (zpow_pos (by norm_num) ℓ)) hsd
    refine ⟨α, hα_half, hα_hi, hw, ?_⟩
    rw [Horobox.diam_toSet_eq hd C hw_pos hh_pos, hw, hh]
    exact horoboxDiamFormula_neg_level hd hℓ (by linarith) hα_hi
  · simp only [IsChildCell, hle, ↓reduceIte] at hchild
    obtain ⟨_, isTop, _, _, hrest⟩ := hchild
    have hw_pos : 0 < C.width := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [hpos le_rfl]; exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) hsd
      · obtain ⟨α, hα_lo, _, hw⟩ := hneg hlt
        rw [hw]
        exact div_pos (mul_pos ((Real.rpow_pos_of_pos (by norm_num) _).trans_le hα_lo)
          (zpow_pos (by norm_num) ℓ)) hsd
    have hpow_half : (2 : ℝ) ^ ℓ / 2 = (2 : ℝ) ^ (ℓ - 1) := by
      rw [zpow_sub₀ two_ne_zero, zpow_one]
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
    have h2l1_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ - 1) := zpow_pos (by norm_num) (ℓ - 1)
    cases isTop with
    | false =>
      left
      simp only [Bool.false_eq_true, ↓reduceIte] at hrest
      rw [hrest.2, ← hpow_half]
      field_simp [hw_pos.ne', hsd.ne', h2l_pos.ne']
    | true =>
      right
      simp only [↓reduceIte] at hrest
      rw [hrest.2, hh, hpow_half, Real.rpow_neg (by norm_num)]
      have hrp : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1)) := Real.rpow_pos_of_pos (by norm_num) _
      have h2l_eq : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by rw [← hpow_half]; ring
      rw [h2l_eq]
      field_simp [hw_pos.ne', hsd.ne', h2l1_pos.ne', hrp.ne']

end Subdivision

end Papers.arxiv_2305_01356
