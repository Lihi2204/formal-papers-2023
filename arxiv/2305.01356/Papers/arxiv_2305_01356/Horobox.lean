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

public import Papers.arxiv_2305_01356.HyperbolicSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Cube-Based Horoboxes in Hyperbolic Space

This module formalizes cube-based horoboxes `R(x, z, w, h)` (Section 3 of
`main.tex`, `arXiv:2305.01356`), their congruence under similarity
transformations `T_{σ,τ}`, their exact diameter formula (Lemma `lem:diam`), and their inscribed
hyperbolic balls (used for the fatness theorem).

## Main definitions

* `Horobox d`: a cube-based horobox `R(x, z, w, h)` in `HypSpace d` (`main.tex:193-196`).
* `Horobox.toClosedSet`, `Horobox.toSet`: the closed and half-open hyperbolic regions associated
  with a cube-based horobox.
* `horoboxDiamFormula`: the piecewise `2 * arsinh` diameter formula from Lemma `lem:diam`.

## Main results

* `Horobox.congruent_of_width_height_eq`: any two horoboxes of equal width and height are mapped to
  each other by a hyperbolic isometry `T_{σ,τ}` (`main.tex:199-200`).
* `Horobox.diam_toClosedSet_eq` and `Horobox.diam_toSet_eq`: Lemma `lem:diam` (`main.tex:203-238`).
* `Horobox.exists_inscribed_ball`: every non-degenerate horobox `R(x, z, w, h)` contains an open
  hyperbolic ball of diameter `min (h * log 2) (log (w + 1))` (`main.tex:421-428`).
-/

public section

open Filter Metric Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2305_01356

/-- A cube-based horobox `R(x, z, w, h)` in `HypSpace d` (`main.tex:193-196`), representing the
Euclidean box with opposite corners `(x, z)` and `(x + z · (w, ..., w), z · 2^h)`. -/
@[ext]
structure Horobox (d : ℕ) where
  /-- Lower horizontal corner `x ∈ ℝ^{d-1}`. -/
  baseX : EuclideanSpace ℝ (Fin (d - 1))
  /-- Lower vertical coordinate `z > 0`. -/
  baseZ : ℝ
  /-- Positivity of the base height `z`. -/
  baseZ_pos : 0 < baseZ
  /-- Width parameter `w ≥ 0` (Euclidean horizontal side length divided by `z`). -/
  width : ℝ
  /-- Nonnegativity of `w`. -/
  width_nonneg : 0 ≤ width
  /-- Height parameter `h ≥ 0` (logarithmic vertical span `log₂ (z_max / z_min)`). -/
  height : ℝ
  /-- Nonnegativity of `h`. -/
  height_nonneg : 0 ≤ height

/-- The exact diameter formula of a cube-based horobox `R(x, z, w, h)` in `ℍ^d`
(Lemma `lem:diam`, `main.tex:203-208`). -/
def horoboxDiamFormula (d : ℕ) (w h : ℝ) : ℝ :=
  if w ≥ √(((2 : ℝ) ^ h - 1) / ((d : ℝ) - 1)) then
    2 * Real.arsinh ((1 / 2 : ℝ) * w * √((d : ℝ) - 1))
  else
    2 * Real.arsinh
      ((1 / 2 : ℝ) * √((((d : ℝ) - 1) * w ^ 2 + ((2 : ℝ) ^ h - 1) ^ 2) / (2 : ℝ) ^ h))

theorem horoboxDiamFormula_of_ge {d : ℕ} {w h : ℝ}
    (hcond : √(((2 : ℝ) ^ h - 1) / ((d : ℝ) - 1)) ≤ w) :
    horoboxDiamFormula d w h = 2 * Real.arsinh ((1 / 2 : ℝ) * w * √((d : ℝ) - 1)) := by
  simp [horoboxDiamFormula, hcond]

theorem horoboxDiamFormula_of_lt {d : ℕ} {w h : ℝ}
    (hcond : w < √(((2 : ℝ) ^ h - 1) / ((d : ℝ) - 1))) :
    horoboxDiamFormula d w h =
      2 * Real.arsinh
        ((1 / 2 : ℝ) * √((((d : ℝ) - 1) * w ^ 2 + ((2 : ℝ) ^ h - 1) ^ 2) / (2 : ℝ) ^ h)) := by
  simp [horoboxDiamFormula, not_le.mpr hcond]

namespace Horobox

variable {d : ℕ}

/-- The closed hyperbolic region of a cube-based horobox `R(x, z, w, h)`. -/
def toClosedSet (C : Horobox d) : Set (HypSpace d) :=
  { p | (∀ k, C.baseX.ofLp k ≤ p.coord k ∧ p.coord k ≤ C.baseX.ofLp k + C.baseZ * C.width) ∧
        C.baseZ ≤ p.height ∧ p.height ≤ C.baseZ * (2 : ℝ) ^ C.height }

/-- The half-open hyperbolic region of a cube-based horobox `R(x, z, w, h)` (used in quadtree
partitions, matching `z`-range `[log₂ z, log₂ z + h)` in `main.tex:568`). -/
def toSet (C : Horobox d) : Set (HypSpace d) :=
  { p | (∀ k, C.baseX.ofLp k ≤ p.coord k ∧ p.coord k < C.baseX.ofLp k + C.baseZ * C.width) ∧
        C.baseZ ≤ p.height ∧ p.height < C.baseZ * (2 : ℝ) ^ C.height }

theorem mem_toClosedSet_iff {C : Horobox d} {p : HypSpace d} :
    p ∈ C.toClosedSet ↔
      (∀ k, C.baseX.ofLp k ≤ p.coord k ∧ p.coord k ≤ C.baseX.ofLp k + C.baseZ * C.width) ∧
      C.baseZ ≤ p.height ∧ p.height ≤ C.baseZ * (2 : ℝ) ^ C.height :=
  Iff.rfl

theorem mem_toSet_iff {C : Horobox d} {p : HypSpace d} :
    p ∈ C.toSet ↔
      (∀ k, C.baseX.ofLp k ≤ p.coord k ∧ p.coord k < C.baseX.ofLp k + C.baseZ * C.width) ∧
      C.baseZ ≤ p.height ∧ p.height < C.baseZ * (2 : ℝ) ^ C.height :=
  Iff.rfl

theorem toSet_subset_toClosedSet (C : Horobox d) : C.toSet ⊆ C.toClosedSet := by
  intro p ⟨hx, hz1, hz2⟩
  exact ⟨fun k ↦ ⟨(hx k).1, (hx k).2.le⟩, hz1, hz2.le⟩

/-- The standard horobox `R(0, 1, w, h)` anchored at the origin and height `1`. -/
def std (w : ℝ) (hw : 0 ≤ w) (h : ℝ) (hh : 0 ≤ h) : Horobox d where
  baseX := 0
  baseZ := 1
  baseZ_pos := zero_lt_one
  width := w
  width_nonneg := hw
  height := h
  height_nonneg := hh

/-- Apply a similarity transformation `T_{σ,τ}` to a horobox, preserving width and height. -/
def transform (σ : ℝ) (hσ : 0 < σ) (τ : EuclideanSpace ℝ (Fin (d - 1))) (C : Horobox d) :
    Horobox d where
  baseX := σ • C.baseX + τ
  baseZ := σ * C.baseZ
  baseZ_pos := mul_pos hσ C.baseZ_pos
  width := C.width
  width_nonneg := C.width_nonneg
  height := C.height
  height_nonneg := C.height_nonneg

theorem image_toClosedSet_similarity (σ : ℝ) (hσ : 0 < σ)
    (τ : EuclideanSpace ℝ (Fin (d - 1))) (C : Horobox d) :
    HypSpace.similarityTransform σ hσ τ '' C.toClosedSet = (C.transform σ hσ τ).toClosedSet := by
  ext q
  constructor
  · rintro ⟨p, ⟨hx, hz1, hz2⟩, rfl⟩
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · simp only [HypSpace.coord_similarityTransform, transform, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hk := hx k
      constructor
      · linarith [mul_le_mul_of_nonneg_left hk.1 hσ.le]
      · have hmul := mul_le_mul_of_nonneg_left hk.2 hσ.le
        have h1 : σ * (C.baseX.ofLp k + C.baseZ * C.width) + τ.ofLp k =
            (σ * C.baseX.ofLp k + τ.ofLp k) + σ * C.baseZ * C.width := by ring
        linarith
    · simp only [HypSpace.height_similarityTransform, transform]
      exact mul_le_mul_of_nonneg_left hz1 hσ.le
    · simp only [HypSpace.height_similarityTransform, transform]
      have hmul := mul_le_mul_of_nonneg_left hz2 hσ.le
      linarith [mul_assoc σ C.baseZ ((2 : ℝ) ^ C.height)]
  · intro ⟨hx, hz1, hz2⟩
    refine ⟨(HypSpace.similarityTransform σ hσ τ).symm q, ?_,
      (HypSpace.similarityTransform σ hσ τ).apply_symm_apply q⟩
    rw [HypSpace.similarityTransform_symm]
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · simp only [HypSpace.coord_similarityTransform]
      have hk := hx k
      simp only [transform, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.neg_apply] at hk ⊢
      have h1 : σ⁻¹ * q.coord k + -(σ⁻¹ * τ.ofLp k) = (q.coord k - τ.ofLp k) / σ := by
        field_simp [hσ.ne']; ring
      rw [h1]
      constructor
      · rw [le_div_iff₀ hσ]; linarith
      · rw [div_le_iff₀ hσ]; linarith
    · simp only [HypSpace.height_similarityTransform, transform] at hz1 ⊢
      rw [inv_mul_eq_div, le_div_iff₀ hσ]; linarith
    · simp only [HypSpace.height_similarityTransform, transform] at hz2 ⊢
      rw [inv_mul_eq_div, div_le_iff₀ hσ]; linarith

theorem image_toSet_similarity (σ : ℝ) (hσ : 0 < σ)
    (τ : EuclideanSpace ℝ (Fin (d - 1))) (C : Horobox d) :
    HypSpace.similarityTransform σ hσ τ '' C.toSet = (C.transform σ hσ τ).toSet := by
  ext q
  constructor
  · rintro ⟨p, ⟨hx, hz1, hz2⟩, rfl⟩
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · simp only [HypSpace.coord_similarityTransform, transform, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hk := hx k
      constructor
      · linarith [mul_le_mul_of_nonneg_left hk.1 hσ.le]
      · have hmul := mul_lt_mul_of_pos_left hk.2 hσ
        have h1 : σ * (C.baseX.ofLp k + C.baseZ * C.width) + τ.ofLp k =
            (σ * C.baseX.ofLp k + τ.ofLp k) + σ * C.baseZ * C.width := by ring
        linarith
    · simp only [HypSpace.height_similarityTransform, transform]
      exact mul_le_mul_of_nonneg_left hz1 hσ.le
    · simp only [HypSpace.height_similarityTransform, transform]
      have hmul := mul_lt_mul_of_pos_left hz2 hσ
      linarith [mul_assoc σ C.baseZ ((2 : ℝ) ^ C.height)]
  · intro ⟨hx, hz1, hz2⟩
    refine ⟨(HypSpace.similarityTransform σ hσ τ).symm q, ?_,
      (HypSpace.similarityTransform σ hσ τ).apply_symm_apply q⟩
    rw [HypSpace.similarityTransform_symm]
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · simp only [HypSpace.coord_similarityTransform]
      have hk := hx k
      simp only [transform, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.neg_apply] at hk ⊢
      have h1 : σ⁻¹ * q.coord k + -(σ⁻¹ * τ.ofLp k) = (q.coord k - τ.ofLp k) / σ := by
        field_simp [hσ.ne']; ring
      rw [h1]
      constructor
      · rw [le_div_iff₀ hσ]; linarith
      · rw [div_lt_iff₀ hσ]; linarith
    · simp only [HypSpace.height_similarityTransform, transform] at hz1 ⊢
      rw [inv_mul_eq_div, le_div_iff₀ hσ]; linarith
    · simp only [HypSpace.height_similarityTransform, transform] at hz2 ⊢
      rw [inv_mul_eq_div, div_lt_iff₀ hσ]; linarith

/-- Horoboxes with the same width and height are congruent via a similarity transformation
`T_{σ,τ}` (`main.tex:199-200`). -/
theorem congruent_of_width_height_eq (C C' : Horobox d)
    (hw : C.width = C'.width) (hh : C.height = C'.height) :
    ∃ (f : HypSpace d ≃ᵢ HypSpace d),
      f '' C.toClosedSet = C'.toClosedSet ∧ f '' C.toSet = C'.toSet := by
  let σ : ℝ := C'.baseZ / C.baseZ
  have hσ : 0 < σ := div_pos C'.baseZ_pos C.baseZ_pos
  let τ : EuclideanSpace ℝ (Fin (d - 1)) := C'.baseX - σ • C.baseX
  refine ⟨HypSpace.similarityTransform σ hσ τ, ?_, ?_⟩
  · rw [image_toClosedSet_similarity]
    congr 1
    ext
    · simp [transform, τ]
    · simp [transform, σ, div_mul_cancel₀ _ C.baseZ_pos.ne']
    · exact hw
    · exact hh
  · rw [image_toSet_similarity]
    congr 1
    ext
    · simp [transform, τ]
    · simp [transform, σ, div_mul_cancel₀ _ C.baseZ_pos.ne']
    · exact hw
    · exact hh

/-! ### Lemma `lem:diam`: exact diameter of a cube-based horobox (`main.tex:203-238`) -/

private lemma horoboxDiamFormula_nonneg {w h : ℝ} (hw : 0 ≤ w) :
    0 ≤ horoboxDiamFormula d w h := by
  unfold horoboxDiamFormula
  split_ifs
  · have : 0 ≤ Real.arsinh ((1 / 2 : ℝ) * w * √((d : ℝ) - 1)) := by
      rw [← Real.arsinh_zero]
      exact Real.arsinh_strictMono.monotone (by positivity)
    linarith
  · have : 0 ≤ Real.arsinh
        ((1 / 2 : ℝ) * √((((d : ℝ) - 1) * w ^ 2 + ((2 : ℝ) ^ h - 1) ^ 2) / (2 : ℝ) ^ h)) := by
      rw [← Real.arsinh_zero]
      exact Real.arsinh_strictMono.monotone (by positivity)
    linarith

private lemma horoboxDiamFormula_eq_max {w h : ℝ} (hd : 2 ≤ d) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    horoboxDiamFormula d w h =
      max (2 * Real.arsinh ((1 / 2 : ℝ) * w * √((d : ℝ) - 1)))
          (2 * Real.arsinh
            ((1 / 2 : ℝ) * √((((d : ℝ) - 1) * w ^ 2 + ((2 : ℝ) ^ h - 1) ^ 2) / (2 : ℝ) ^ h))) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hM : (1 : ℝ) ≤ (2 : ℝ) ^ h := Real.one_le_rpow (by norm_num) hh
  have hM_pos : (0 : ℝ) < (2 : ℝ) ^ h := by linarith
  have harg1 : (1 / 2 : ℝ) * w * √((d : ℝ) - 1) = (1 / 2 : ℝ) * √(((d : ℝ) - 1) * w ^ 2) := by
    rw [Real.sqrt_mul hd1.le, Real.sqrt_sq hw]
    ring
  have hdiff : ((d : ℝ) - 1) * w ^ 2 -
      (((d : ℝ) - 1) * w ^ 2 + ((2 : ℝ) ^ h - 1) ^ 2) / (2 : ℝ) ^ h =
      (((2 : ℝ) ^ h - 1) / (2 : ℝ) ^ h) * (((d : ℝ) - 1) * w ^ 2 - ((2 : ℝ) ^ h - 1)) := by
    field_simp [hM_pos.ne']
    ring
  have hq_nn : 0 ≤ ((2 : ℝ) ^ h - 1) / ((d : ℝ) - 1) := div_nonneg (by linarith) hd1.le
  unfold horoboxDiamFormula
  split_ifs with hcond
  · symm
    apply max_eq_left
    rw [harg1]
    have hsq : ((2 : ℝ) ^ h - 1) / ((d : ℝ) - 1) ≤ w ^ 2 := by
      have h0 := Real.sq_sqrt hq_nn
      nlinarith [Real.sqrt_nonneg (((2 : ℝ) ^ h - 1) / ((d : ℝ) - 1))]
    have hge : (2 : ℝ) ^ h - 1 ≤ ((d : ℝ) - 1) * w ^ 2 := by
      have := (div_le_iff₀ hd1).mp hsq
      linarith
    have hcomp : (((d : ℝ) - 1) * w ^ 2 + ((2 : ℝ) ^ h - 1) ^ 2) / (2 : ℝ) ^ h ≤
        ((d : ℝ) - 1) * w ^ 2 := by
      have hfac : 0 ≤ (((2 : ℝ) ^ h - 1) / (2 : ℝ) ^ h) *
          (((d : ℝ) - 1) * w ^ 2 - ((2 : ℝ) ^ h - 1)) :=
        mul_nonneg (div_nonneg (by linarith) hM_pos.le) (by linarith)
      linarith
    gcongr
  · symm
    apply max_eq_right
    rw [harg1]
    push Not at hcond
    have hsq : w ^ 2 < ((2 : ℝ) ^ h - 1) / ((d : ℝ) - 1) := by
      have h0 := Real.sq_sqrt hq_nn
      nlinarith
    have hlt : ((d : ℝ) - 1) * w ^ 2 < (2 : ℝ) ^ h - 1 := by
      have := (lt_div_iff₀ hd1).mp hsq
      linarith
    have hcomp : ((d : ℝ) - 1) * w ^ 2 ≤
        (((d : ℝ) - 1) * w ^ 2 + ((2 : ℝ) ^ h - 1) ^ 2) / (2 : ℝ) ^ h := by
      have hfac : (((2 : ℝ) ^ h - 1) / (2 : ℝ) ^ h) *
          (((d : ℝ) - 1) * w ^ 2 - ((2 : ℝ) ^ h - 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hM_pos.le) (by linarith)
      linarith
    gcongr

private lemma dist_le_horoboxDiamFormula_of_mem_std {w h : ℝ} (hd : 2 ≤ d)
    (hw : 0 ≤ w) (hh : 0 ≤ h) {p q : HypSpace d}
    (hp : p ∈ (std w hw h hh : Horobox d).toClosedSet)
    (hq : q ∈ (std w hw h hh : Horobox d).toClosedSet) :
    dist p q ≤ horoboxDiamFormula d w h := by
  suffices hsym : ∀ a b : HypSpace d,
      a ∈ (std w hw h hh : Horobox d).toClosedSet →
      b ∈ (std w hw h hh : Horobox d).toClosedSet →
      a.height ≤ b.height → dist a b ≤ horoboxDiamFormula d w h by
    rcases le_total p.height q.height with hle | hle
    · exact hsym p q hp hq hle
    · rw [dist_comm]; exact hsym q p hq hp hle
  intro a b ⟨hax, haz1, haz2⟩ ⟨hbx, hbz1, hbz2⟩ hab
  simp only [std, PiLp.zero_apply, zero_add, one_mul] at hax haz1 haz2 hbx hbz1 hbz2
  set A : ℝ := ((d : ℝ) - 1) * w ^ 2
  set M : ℝ := (2 : ℝ) ^ h
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hA : 0 ≤ A := mul_nonneg hd1 (sq_nonneg w)
  have hM : 1 ≤ M := Real.one_le_rpow (by norm_num) hh
  have hM_pos : 0 < M := by linarith
  have hnorm : ‖a.horiz - b.horiz‖ ^ 2 ≤ A := by
    rw [HypSpace.norm_horiz_sub_sq_eq]
    have hterm : ∀ k : Fin (d - 1), (a.coord k - b.coord k) ^ 2 ≤ w ^ 2 := by
      intro k
      have ha := hax k
      have hb := hbx k
      have hdiff : |a.coord k - b.coord k| ≤ w := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (a.coord k - b.coord k), abs_nonneg (a.coord k - b.coord k)]
    calc ∑ k : Fin (d - 1), (a.coord k - b.coord k) ^ 2
        ≤ ∑ _k : Fin (d - 1), w ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ((d - 1 : ℕ) : ℝ) * w ^ 2 := by simp
      _ = A := by
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
  set s : ℝ := a.height
  set t : ℝ := b.height
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by linarith
  have hstep1 : (‖a.horiz - b.horiz‖ ^ 2 + (s - t) ^ 2) / (s * t) ≤
      (A + (t - 1) ^ 2) / t := by
    have h1 : (‖a.horiz - b.horiz‖ ^ 2 + (s - t) ^ 2) / (s * t) ≤
        (A + (t - s) ^ 2) / (s * t) := by
      have hsq : (s - t) ^ 2 = (t - s) ^ 2 := by ring
      rw [hsq]
      gcongr
    have h2 : (A + (t - s) ^ 2) / (s * t) ≤ (A + (t - 1) ^ 2) / t := by
      rw [div_le_div_iff₀ (mul_pos hs_pos ht_pos) ht_pos]
      have hts : s ≤ t ^ 2 := by nlinarith
      have hfac : 0 ≤ (s - 1) * (A + (t ^ 2 - s)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    exact h1.trans h2
  have hstep2 : (A + (t - 1) ^ 2) / t ≤ max A ((A + (M - 1) ^ 2) / M) := by
    rcases le_total t (A + 1) with hle | hge
    · apply le_max_of_le_left
      rw [div_le_iff₀ ht_pos]
      nlinarith
    · apply le_max_of_le_right
      rw [div_le_div_iff₀ ht_pos hM_pos]
      have hMt : A + 1 ≤ M * t := by nlinarith
      have hfac : 0 ≤ (M - t) * (M * t - (A + 1)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  have hquot := hstep1.trans hstep2
  rw [HypSpace.dist_eq, horoboxDiamFormula_eq_max hd hw hh]
  have harg1 : (1 / 2 : ℝ) * w * √((d : ℝ) - 1) = (1 / 2 : ℝ) * √A := by
    rw [Real.sqrt_mul hd1, Real.sqrt_sq hw]; ring
  rw [harg1]
  rcases le_max_iff.mp hquot with hleA | hleM
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

/-- Every closed horobox is bounded in `HypSpace d`. -/
theorem isBounded_toClosedSet (hd : 2 ≤ d) (C : Horobox d) :
    Bornology.IsBounded C.toClosedSet := by
  obtain ⟨f, hf, _⟩ := congruent_of_width_height_eq
    (std C.width C.width_nonneg C.height C.height_nonneg) C rfl rfl
  rw [← hf, Metric.isBounded_iff]
  refine ⟨horoboxDiamFormula d C.width C.height, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [f.dist_eq]
  exact dist_le_horoboxDiamFormula_of_mem_std hd C.width_nonneg C.height_nonneg hp hq

/-- Every half-open horobox is bounded in `HypSpace d`. -/
theorem isBounded_toSet (hd : 2 ≤ d) (C : Horobox d) :
    Bornology.IsBounded C.toSet :=
  (isBounded_toClosedSet hd C).subset C.toSet_subset_toClosedSet

/-- **Lemma `lem:diam` (`main.tex:203-238`, closed horobox)**: The hyperbolic diameter of a
cube-based horobox `C = R(x, z, w, h)` equals `horoboxDiamFormula d w h`. -/
theorem diam_toClosedSet_eq (hd : 2 ≤ d) (C : Horobox d) :
    Metric.diam C.toClosedSet = horoboxDiamFormula d C.width C.height := by
  let C₀ : Horobox d := std C.width C.width_nonneg C.height C.height_nonneg
  obtain ⟨f, hf, _⟩ := congruent_of_width_height_eq C₀ C rfl rfl
  rw [← hf, f.isometry.diam_image]
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le
      (horoboxDiamFormula_nonneg C.width_nonneg)
      fun p hp q hq ↦
        dist_le_horoboxDiamFormula_of_mem_std hd C.width_nonneg C.height_nonneg hp hq
  · rw [horoboxDiamFormula_eq_max hd C.width_nonneg C.height_nonneg]
    have hbd := isBounded_toClosedSet hd C₀
    let x0 : EuclideanSpace ℝ (Fin (d - 1)) := 0
    let xw : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 (fun _ ↦ C.width)
    let p0 : HypSpace d := HypSpace.mk x0 1 zero_lt_one
    let p1 : HypSpace d := HypSpace.mk xw 1 zero_lt_one
    let p2 : HypSpace d := HypSpace.mk xw ((2 : ℝ) ^ C.height)
      (Real.rpow_pos_of_pos (by norm_num) C.height)
    have hp0 : p0 ∈ C₀.toClosedSet := by
      refine ⟨fun k ↦ ?_, le_rfl, ?_⟩
      · simp [C₀, std, p0, x0, C.width_nonneg]
      · simpa [C₀, std, p0] using
          Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) C.height_nonneg
    have hp1 : p1 ∈ C₀.toClosedSet := by
      refine ⟨fun k ↦ ?_, le_rfl, ?_⟩
      · simp [C₀, std, p1, xw, C.width_nonneg]
      · simpa [C₀, std, p1] using
          Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) C.height_nonneg
    have hp2 : p2 ∈ C₀.toClosedSet := by
      refine ⟨fun k ↦ ?_, ?_, ?_⟩
      · simp [C₀, std, p2, xw, C.width_nonneg]
      · simpa [C₀, std, p2] using
          Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) C.height_nonneg
      · simp [C₀, std, p2]
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hnorm_xw : ‖x0 - xw‖ ^ 2 = ((d : ℝ) - 1) * C.width ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ k : Fin (d - 1), ‖(x0 - xw).ofLp k‖ ^ 2 = C.width ^ 2 := by
        intro k
        simp [x0, xw, Real.norm_eq_abs]
      calc ∑ k : Fin (d - 1), ‖(x0 - xw).ofLp k‖ ^ 2
          = ∑ _k : Fin (d - 1), C.width ^ 2 := Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = ((d - 1 : ℕ) : ℝ) * C.width ^ 2 := by simp
        _ = ((d : ℝ) - 1) * C.width ^ 2 := by rw [hcast]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hdist01 : dist p0 p1 = 2 * Real.arsinh ((1 / 2 : ℝ) * C.width * √((d : ℝ) - 1)) := by
      rw [HypSpace.dist_eq]
      simp only [p0, p1, hnorm_xw, sub_self, zero_pow two_ne_zero, add_zero, mul_one, div_one]
      rw [Real.sqrt_mul hd1, Real.sqrt_sq C.width_nonneg]
      ring_nf
    have hdist02 : dist p0 p2 =
        2 * Real.arsinh
          ((1 / 2 : ℝ) *
            √((((d : ℝ) - 1) * C.width ^ 2 + ((2 : ℝ) ^ C.height - 1) ^ 2) /
              (2 : ℝ) ^ C.height)) := by
      rw [HypSpace.dist_eq]
      simp only [p0, p2, hnorm_xw, one_mul]
      have hsq : (1 - (2 : ℝ) ^ C.height) ^ 2 = ((2 : ℝ) ^ C.height - 1) ^ 2 := by ring
      rw [hsq]
    apply max_le
    · rw [← hdist01]; exact Metric.dist_le_diam_of_mem hbd hp0 hp1
    · rw [← hdist02]; exact Metric.dist_le_diam_of_mem hbd hp0 hp2

/-- **Lemma `lem:diam` (`main.tex:203-238`, half-open horobox)**: When `0 < C.width` and
`0 < C.height`, the half-open horobox `C.toSet` has the same diameter `horoboxDiamFormula d w h`. -/
theorem diam_toSet_eq (hd : 2 ≤ d) (C : Horobox d) (hw : 0 < C.width) (hh : 0 < C.height) :
    Metric.diam C.toSet = horoboxDiamFormula d C.width C.height := by
  let C₀ : Horobox d := std C.width C.width_nonneg C.height C.height_nonneg
  obtain ⟨f, _, hf⟩ := congruent_of_width_height_eq C₀ C rfl rfl
  rw [← hf, f.isometry.diam_image]
  apply le_antisymm
  · exact (Metric.diam_mono C₀.toSet_subset_toClosedSet (isBounded_toClosedSet hd C₀)).trans_eq
      (diam_toClosedSet_eq hd C₀)
  · rw [horoboxDiamFormula_eq_max hd C.width_nonneg C.height_nonneg]
    have hbd := isBounded_toSet hd C₀
    let x0 : EuclideanSpace ℝ (Fin (d - 1)) := 0
    let p0 : HypSpace d := HypSpace.mk x0 1 zero_lt_one
    have hp0 : p0 ∈ C₀.toSet := by
      refine ⟨fun k ↦ ?_, le_rfl, ?_⟩
      · simp [C₀, std, p0, x0, hw]
      · simpa [C₀, std, p0] using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hh
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    apply max_le
    · let g₁ : ℝ → ℝ := fun t ↦ 2 * Real.arsinh ((1 / 2 : ℝ) * (t * C.width) * √((d : ℝ) - 1))
      have hcont₁ : Continuous g₁ :=
        continuous_const.mul (Real.continuous_arsinh.comp
          ((continuous_const.mul (continuous_id.mul continuous_const)).mul continuous_const))
      have htend₁ : Tendsto g₁ (𝓝[<] 1) (𝓝 (g₁ 1)) :=
        hcont₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hle₁ : ∀ᶠ t in 𝓝[<] (1 : ℝ), g₁ t ≤ Metric.diam C₀.toSet := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
        let xt : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 (fun _ ↦ t * C.width)
        let pt : HypSpace d := HypSpace.mk xt 1 zero_lt_one
        have hpt : pt ∈ C₀.toSet := by
          refine ⟨fun k ↦ ?_, le_rfl, ?_⟩
          · simp only [C₀, std, pt, xt, HypSpace.coord_mk, PiLp.zero_apply, zero_add, one_mul]
            exact ⟨mul_nonneg ht0.le hw.le, by nlinarith⟩
          · simpa [C₀, std, pt] using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hh
        have hnorm : ‖x0 - xt‖ ^ 2 = ((d : ℝ) - 1) * (t * C.width) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ k : Fin (d - 1), ‖(x0 - xt).ofLp k‖ ^ 2 = (t * C.width) ^ 2 := by
            intro k; simp [x0, xt, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos hw]
          calc ∑ k : Fin (d - 1), ‖(x0 - xt).ofLp k‖ ^ 2
              = ∑ _k : Fin (d - 1), (t * C.width) ^ 2 := Finset.sum_congr rfl fun k _ ↦ hterm k
            _ = ((d - 1 : ℕ) : ℝ) * (t * C.width) ^ 2 := by simp
            _ = ((d : ℝ) - 1) * (t * C.width) ^ 2 := by rw [hcast]
        have hdist : dist p0 pt = g₁ t := by
          rw [HypSpace.dist_eq]
          simp only [p0, pt, hnorm, sub_self, zero_pow two_ne_zero, add_zero, mul_one, div_one, g₁]
          rw [Real.sqrt_mul hd1, Real.sqrt_sq (mul_nonneg ht0.le hw.le)]
          ring_nf
        rw [← hdist]
        exact Metric.dist_le_diam_of_mem hbd hp0 hpt
      simpa [g₁] using le_of_tendsto htend₁ hle₁
    · let g₂ : ℝ → ℝ := fun t ↦
        2 * Real.arsinh
          ((1 / 2 : ℝ) *
            √((((d : ℝ) - 1) * (t * C.width) ^ 2 + ((2 : ℝ) ^ (t * C.height) - 1) ^ 2) /
              (2 : ℝ) ^ (t * C.height)))
      have hcont₂ : Continuous g₂ := by
        refine continuous_const.mul (Real.continuous_arsinh.comp (continuous_const.mul ?_))
        refine Real.continuous_sqrt.comp (Continuous.div ?_ ?_ fun t ↦
          (Real.rpow_pos_of_pos (by norm_num) _).ne')
        · refine (continuous_const.mul ((continuous_id.mul continuous_const).pow 2)).add ?_
          exact (((continuous_const.rpow (continuous_id.mul continuous_const)
            fun _ ↦ Or.inl (by norm_num)).sub continuous_const).pow 2)
        · exact continuous_const.rpow (continuous_id.mul continuous_const)
            fun _ ↦ Or.inl (by norm_num)
      have htend₂ : Tendsto g₂ (𝓝[<] 1) (𝓝 (g₂ 1)) :=
        hcont₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hle₂ : ∀ᶠ t in 𝓝[<] (1 : ℝ), g₂ t ≤ Metric.diam C₀.toSet := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
        let xt : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 (fun _ ↦ t * C.width)
        let pt : HypSpace d := HypSpace.mk xt ((2 : ℝ) ^ (t * C.height))
          (Real.rpow_pos_of_pos (by norm_num) _)
        have hpt : pt ∈ C₀.toSet := by
          refine ⟨fun k ↦ ?_, ?_, ?_⟩
          · simp only [C₀, std, pt, xt, HypSpace.coord_mk, PiLp.zero_apply, zero_add, one_mul]
            exact ⟨mul_nonneg ht0.le hw.le, by nlinarith⟩
          · simpa [C₀, std, pt] using
              Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg ht0.le hh.le)
          · simpa [C₀, std, pt] using
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by nlinarith)
        have hnorm : ‖x0 - xt‖ ^ 2 = ((d : ℝ) - 1) * (t * C.width) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ k : Fin (d - 1), ‖(x0 - xt).ofLp k‖ ^ 2 = (t * C.width) ^ 2 := by
            intro k; simp [x0, xt, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos hw]
          calc ∑ k : Fin (d - 1), ‖(x0 - xt).ofLp k‖ ^ 2
              = ∑ _k : Fin (d - 1), (t * C.width) ^ 2 := Finset.sum_congr rfl fun k _ ↦ hterm k
            _ = ((d - 1 : ℕ) : ℝ) * (t * C.width) ^ 2 := by simp
            _ = ((d : ℝ) - 1) * (t * C.width) ^ 2 := by rw [hcast]
        have hdist : dist p0 pt = g₂ t := by
          rw [HypSpace.dist_eq]
          simp only [p0, pt, hnorm, one_mul, g₂]
          have hsq : (1 - (2 : ℝ) ^ (t * C.height)) ^ 2 =
              ((2 : ℝ) ^ (t * C.height) - 1) ^ 2 := by ring
          rw [hsq]
        rw [← hdist]
        exact Metric.dist_le_diam_of_mem hbd hp0 hpt
      simpa [g₂] using le_of_tendsto htend₂ hle₂

/-! ### Inscribed hyperbolic ball (`main.tex:421-428`) -/

/-- Every non-degenerate cube-based horobox `C = R(x, z, w, h)` (`w > 0`, `h > 0`) contains an
open hyperbolic ball `ball m R` of hyperbolic diameter `2 * R = min (h * log 2) (log (w + 1))`
(and the corresponding closed ball lies inside `C.toClosedSet`), matching `main.tex:421-428`. -/
theorem exists_inscribed_ball (C : Horobox d) (hw : 0 < C.width) (hh : 0 < C.height) :
    ∃ (m : HypSpace d),
      let r : ℝ := (1 / 2 : ℝ) * min (C.height * Real.log 2) (Real.log (C.width + 1))
      0 < r ∧
      Metric.ball m r ⊆ C.toSet ∧
      Metric.closedBall m r ⊆ C.toClosedSet ∧
      Metric.diam (Metric.ball m r) = min (C.height * Real.log 2) (Real.log (C.width + 1)) := by
  set r : ℝ := (1 / 2 : ℝ) * min (C.height * Real.log 2) (Real.log (C.width + 1)) with hr_def
  have hr_pos : 0 < r := by
    have h1 : 0 < C.height * Real.log 2 := mul_pos hh (Real.log_pos (by norm_num))
    have h2 : 0 < Real.log (C.width + 1) := Real.log_pos (by linarith)
    have hmin : 0 < min (C.height * Real.log 2) (Real.log (C.width + 1)) := lt_min h1 h2
    rw [hr_def]; linarith
  let midX : EuclideanSpace ℝ (Fin (d - 1)) :=
    WithLp.toLp 2 (fun k ↦ C.baseX.ofLp k + C.baseZ * C.width / 2)
  let m : HypSpace d := HypSpace.mk midX (C.baseZ * Real.exp r)
    (mul_pos C.baseZ_pos (Real.exp_pos r))
  have h2r_h : 2 * r ≤ C.height * Real.log 2 := by
    have := min_le_left (C.height * Real.log 2) (Real.log (C.width + 1))
    rw [hr_def]; linarith
  have h2r_w : 2 * r ≤ Real.log (C.width + 1) := by
    have := min_le_right (C.height * Real.log 2) (Real.log (C.width + 1))
    rw [hr_def]; linarith
  have hexp_h : Real.exp (2 * r) ≤ (2 : ℝ) ^ C.height := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) C.height]
    exact Real.exp_le_exp.mpr h2r_h
  have hexp_w : Real.exp (2 * r) - 1 ≤ C.width := by
    have h1 : Real.exp (2 * r) ≤ C.width + 1 := by
      calc Real.exp (2 * r) ≤ Real.exp (Real.log (C.width + 1)) := Real.exp_le_exp.mpr h2r_w
        _ = C.width + 1 := Real.exp_log (by linarith)
    linarith
  have hsinh_id : m.height * Real.sinh r = C.baseZ * (Real.exp (2 * r) - 1) / 2 := by
    simp only [m, Real.sinh_eq]
    have h1 : Real.exp r * Real.exp r = Real.exp (2 * r) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp r * Real.exp (-r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc C.baseZ * Real.exp r * ((Real.exp r - Real.exp (-r)) / 2)
        = C.baseZ * (Real.exp r * Real.exp r - Real.exp r * Real.exp (-r)) / 2 := by ring
      _ = C.baseZ * (Real.exp (2 * r) - 1) / 2 := by rw [h1, h2]
  have hlo_id : m.height * Real.cosh r - m.height * Real.sinh r = C.baseZ := by
    have hcs : Real.cosh r - Real.sinh r = Real.exp (-r) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    simp only [m]
    calc C.baseZ * Real.exp r * Real.cosh r - C.baseZ * Real.exp r * Real.sinh r
        = C.baseZ * Real.exp r * (Real.cosh r - Real.sinh r) := by ring
      _ = C.baseZ * (Real.exp r * Real.exp (-r)) := by rw [hcs]; ring
      _ = C.baseZ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hhi_id : m.height * Real.cosh r + m.height * Real.sinh r = C.baseZ * Real.exp (2 * r) := by
    have hcs : Real.cosh r + Real.sinh r = Real.exp r := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    simp only [m]
    calc C.baseZ * Real.exp r * Real.cosh r + C.baseZ * Real.exp r * Real.sinh r
        = C.baseZ * Real.exp r * (Real.cosh r + Real.sinh r) := by ring
      _ = C.baseZ * (Real.exp r * Real.exp r) := by rw [hcs]; ring
      _ = C.baseZ * Real.exp (2 * r) := by rw [← Real.exp_add]; ring_nf
  have hrad_le : m.height * Real.sinh r ≤ C.baseZ * C.width / 2 := by
    rw [hsinh_id]
    have h1 := mul_le_mul_of_nonneg_left hexp_w C.baseZ_pos.le
    linarith
  have hrad_pos : 0 < m.height * Real.sinh r :=
    mul_pos m.height_pos (Real.sinh_pos_iff.mpr hr_pos)
  refine ⟨m, hr_pos, ?_, ?_, ?_⟩
  · intro p hp
    rw [HypSpace.mem_ball_iff hr_pos] at hp
    have hz_abs : |p.height - m.height * Real.cosh r| < m.height * Real.sinh r := by
      have hsq : (p.height - m.height * Real.cosh r) ^ 2 < (m.height * Real.sinh r) ^ 2 := by
        nlinarith [norm_nonneg (p.horiz - m.horiz)]
      have h1 := sq_lt_sq.mp hsq
      rwa [abs_of_pos hrad_pos] at h1
    have hz_bounds := abs_lt.mp hz_abs
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · have hk_norm : |p.coord k - m.coord k| ≤ ‖p.horiz - m.horiz‖ :=
        HypSpace.abs_coord_sub_le_norm p m k
      have hk_sq : (p.coord k - m.coord k) ^ 2 < (m.height * Real.sinh r) ^ 2 := by
        have h1 : (p.coord k - m.coord k) ^ 2 ≤ ‖p.horiz - m.horiz‖ ^ 2 := by
          nlinarith [abs_nonneg (p.coord k - m.coord k), sq_abs (p.coord k - m.coord k)]
        nlinarith [sq_nonneg (p.height - m.height * Real.cosh r)]
      have hk_lt : |p.coord k - m.coord k| < m.height * Real.sinh r := by
        have h1 := sq_lt_sq.mp hk_sq
        rwa [abs_of_pos hrad_pos] at h1
      have hk_bounds := abs_lt.mp hk_lt
      simp only [m, midX, HypSpace.coord_mk] at hk_bounds
      exact ⟨by linarith, by linarith⟩
    · linarith
    · have htop : C.baseZ * Real.exp (2 * r) ≤ C.baseZ * (2 : ℝ) ^ C.height :=
        mul_le_mul_of_nonneg_left hexp_h C.baseZ_pos.le
      linarith
  · intro p hp
    rw [HypSpace.mem_closedBall_iff hr_pos.le] at hp
    have hz_abs : |p.height - m.height * Real.cosh r| ≤ m.height * Real.sinh r := by
      have hsq : (p.height - m.height * Real.cosh r) ^ 2 ≤ (m.height * Real.sinh r) ^ 2 := by
        nlinarith [norm_nonneg (p.horiz - m.horiz)]
      have h1 := sq_le_sq.mp hsq
      rwa [abs_of_pos hrad_pos] at h1
    have hz_bounds := abs_le.mp hz_abs
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · have hk_norm : |p.coord k - m.coord k| ≤ ‖p.horiz - m.horiz‖ :=
        HypSpace.abs_coord_sub_le_norm p m k
      have hk_sq : (p.coord k - m.coord k) ^ 2 ≤ (m.height * Real.sinh r) ^ 2 := by
        have h1 : (p.coord k - m.coord k) ^ 2 ≤ ‖p.horiz - m.horiz‖ ^ 2 := by
          nlinarith [abs_nonneg (p.coord k - m.coord k), sq_abs (p.coord k - m.coord k)]
        nlinarith [sq_nonneg (p.height - m.height * Real.cosh r)]
      have hk_le : |p.coord k - m.coord k| ≤ m.height * Real.sinh r := by
        have h1 := sq_le_sq.mp hk_sq
        rwa [abs_of_pos hrad_pos] at h1
      have hk_bounds := abs_le.mp hk_le
      simp only [m, midX, HypSpace.coord_mk] at hk_bounds
      exact ⟨by linarith, by linarith⟩
    · linarith
    · have htop : C.baseZ * Real.exp (2 * r) ≤ C.baseZ * (2 : ℝ) ^ C.height :=
        mul_le_mul_of_nonneg_left hexp_h C.baseZ_pos.le
      linarith
  · rw [HypSpace.diam_ball m hr_pos]
    simp only [r]
    ring

end Horobox

end Papers.arxiv_2305_01356
