module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.TreeDefs
public import Papers.arxiv_2303_04350.HullHelpers

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Tree Euler Tour and Exact Corner Count (`arXiv:2303.04350`, Section 4)

This module constructs the canonical CCW planar Euler tour around a finite noncrossing geometric
tree `T` and proves the exact corner-count identity needed for **Lemma 3**
(`\label{tree-polygon-lemma}`, `main.tex:446-449`):

* `unitDir`, `rot90`, `dirAngle`, `IsCCWBetween`: unit direction vectors, quarter-turn rotation,
  polar angle in `(-π, π]`, and cyclic CCW betweenness.
* `TreeDart`, `ccwNeighbors`, `ccwNext`, `nextDart`: directed darts of `T` and the planar Euler
  tour permutation `nextDart T : TreeDart T ≃ TreeDart T`.
* `eulerTour_isCycle`: for any finite noncrossing tree with at least one edge, `nextDart T` forms
  a single cycle visiting all `2|E(T)|` darts.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-! ### Unit Directions, Quarter-Turn Rotation, and Cyclic CCW Angle Order -/

section PlanarAngles

/-- Unit direction vector from `p` to `q` in `ℝ²`. -/
noncomputable def unitDir (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖q - p‖)⁻¹ • (q - p)

/-- Definitional formula for `unitDir`. -/
theorem unitDir_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    unitDir p q = (‖q - p‖)⁻¹ • (q - p) := by rfl

/-- Counterclockwise `90°` rotation `(x, y) ↦ (-y, x)` in `ℝ²`. -/
def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkPt (-v 1) (v 0)

/-- Polar angle in `(-π, π]` of the nonzero displacement `q - p`. -/
noncomputable def dirAngle (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (planeToComplex (q - p))

/-- Cyclic CCW open-interval predicate on `(-π, π]`: `γ` lies strictly counterclockwise between
`α` and `β`. -/
def IsCCWBetween (α β γ : ℝ) : Prop :=
  (α < β ∧ α < γ ∧ γ < β) ∨ (β < α ∧ (α < γ ∨ γ < β))

/-- Characterization of `IsCCWBetween`. -/
theorem isCCWBetween_iff (α β γ : ℝ) :
    IsCCWBetween α β γ ↔ (α < β ∧ α < γ ∧ γ < β) ∨ (β < α ∧ (α < γ ∨ γ < β)) := by rfl

/-- First coordinate of `rot90 v`. -/
@[simp]
theorem rot90_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 :=
  mkPt_zero (-v 1) (v 0)

/-- Second coordinate of `rot90 v`. -/
@[simp]
theorem rot90_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 :=
  mkPt_one (-v 1) (v 0)

/-- `rot90` corresponds to multiplication by `Complex.I` under `planeToComplex`. -/
theorem planeToComplex_rot90 (v : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex (rot90 v) = Complex.I * planeToComplex v := by
  apply Complex.ext <;> simp [rot90]

/-- `rot90` is an isometry. -/
@[simp]
theorem norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  rw [← planeToComplex.norm_map (rot90 v), planeToComplex_rot90, norm_mul, Complex.norm_I,
    one_mul, planeToComplex.norm_map]

/-- `rot90` is linear under negation. -/
@[simp]
theorem rot90_neg (v : EuclideanSpace ℝ (Fin 2)) : rot90 (-v) = -rot90 v := by
  apply pt_ext <;> simp

/-- `rot90` is additive. -/
theorem rot90_add (u v : EuclideanSpace ℝ (Fin 2)) : rot90 (u + v) = rot90 u + rot90 v := by
  apply pt_ext <;> simp; ring

/-- `rot90` commutes with scalar multiplication. -/
theorem rot90_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : rot90 (c • v) = c • rot90 v := by
  apply pt_ext <;> simp

/-- Applying `rot90` twice negates a vector. -/
@[simp]
theorem rot90_rot90 (v : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 v) = -v := by
  apply pt_ext <;> simp

/-- Standard Euclidean inner product in `ℝ²` in coordinates. -/
theorem inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- `rot90` preserves the inner product. -/
theorem inner_rot90_rot90 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 u) (rot90 v) = inner ℝ u v := by
  simp only [inner_fin2, rot90_zero, rot90_one]; ring

/-- `rot90 u` is orthogonal to `u`. -/
@[simp]
theorem inner_self_rot90 (u : EuclideanSpace ℝ (Fin 2)) : inner ℝ u (rot90 u) = 0 := by
  simp only [inner_fin2, rot90_zero, rot90_one]; ring

/-- `inner ℝ (rot90 u) v = cross2 u v`. -/
theorem inner_rot90_left (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 u) v = cross2 u v := by
  simp only [inner_fin2, rot90_zero, rot90_one, cross2_eq]; ring

/-- `inner ℝ u (rot90 v) = -cross2 u v`. -/
theorem inner_rot90_right (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (rot90 v) = -cross2 u v := by
  simp only [inner_fin2, rot90_zero, rot90_one, cross2_eq]; ring

/-- `unitDir p q` has norm `1` whenever `p ≠ q`. -/
theorem norm_unitDir {p q : EuclideanSpace ℝ (Fin 2)} (h : p ≠ q) : ‖unitDir p q‖ = 1 := by
  have hpos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [unitDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- `unitDir q p = -unitDir p q`. -/
theorem unitDir_symm (p q : EuclideanSpace ℝ (Fin 2)) : unitDir q p = -unitDir p q := by
  rw [unitDir, unitDir, norm_sub_rev, ← smul_neg, neg_sub]

/-- `q - p = ‖q - p‖ • unitDir p q`. -/
theorem sub_eq_norm_smul_unitDir (p q : EuclideanSpace ℝ (Fin 2)) :
    q - p = ‖q - p‖ • unitDir p q := by
  by_cases h : p = q
  · subst h; simp [unitDir]
  · have hpos : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    rw [unitDir, smul_smul, mul_inv_cancel₀ hpos, one_smul]

/-- `dirAngle p q` equals `Complex.arg (planeToComplex (unitDir p q))` when `p ≠ q`. -/
theorem dirAngle_eq_arg_unitDir {p q : EuclideanSpace ℝ (Fin 2)} (h : p ≠ q) :
    dirAngle p q = Complex.arg (planeToComplex (unitDir p q)) := by
  have hpos : 0 < (‖q - p‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm))
  rw [dirAngle, unitDir, map_smul, Complex.real_smul, Complex.arg_real_mul _ hpos]

/-- `planeToComplex (unitDir p q) = Complex.exp (dirAngle p q * I)` for `p ≠ q`. -/
theorem planeToComplex_unitDir_eq_exp {p q : EuclideanSpace ℝ (Fin 2)} (h : p ≠ q) :
    planeToComplex (unitDir p q) = Complex.exp (↑(dirAngle p q) * Complex.I) := by
  rw [dirAngle_eq_arg_unitDir h]
  have h1 := Complex.norm_mul_exp_arg_mul_I (planeToComplex (unitDir p q))
  rw [planeToComplex.norm_map, norm_unitDir h, Complex.ofReal_one, one_mul] at h1
  exact h1.symm

/-- Coordinate formulas for `unitDir p q` in terms of `dirAngle p q`. -/
theorem unitDir_coords_eq_cos_sin {p q : EuclideanSpace ℝ (Fin 2)} (h : p ≠ q) :
    unitDir p q 0 = Real.cos (dirAngle p q) ∧ unitDir p q 1 = Real.sin (dirAngle p q) := by
  have hexp := planeToComplex_unitDir_eq_exp h
  rw [Complex.exp_mul_I] at hexp
  have hre := congrArg Complex.re hexp
  have him := congrArg Complex.im hexp
  simp only [planeToComplex_re, planeToComplex_im, Complex.add_re, Complex.add_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    zero_add, add_zero] at hre him
  exact ⟨hre, him⟩

/-- Equality of unit directions is equivalent to equality of polar angles. -/
theorem unitDir_eq_iff_dirAngle_eq {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hpr : p ≠ r) :
    unitDir p q = unitDir p r ↔ dirAngle p q = dirAngle p r := by
  constructor
  · intro h; rw [dirAngle_eq_arg_unitDir hpq, dirAngle_eq_arg_unitDir hpr, h]
  · intro h
    apply planeToComplex.injective
    rw [planeToComplex_unitDir_eq_exp hpq, planeToComplex_unitDir_eq_exp hpr, h]

/-- `cross2 (unitDir p q) (unitDir p r) = sin (dirAngle p r - dirAngle p q)`. -/
theorem cross2_unitDir_eq_sin_sub {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hpr : p ≠ r) :
    cross2 (unitDir p q) (unitDir p r) = Real.sin (dirAngle p r - dirAngle p q) := by
  obtain ⟨hc1, hs1⟩ := unitDir_coords_eq_cos_sin hpq
  obtain ⟨hc2, hs2⟩ := unitDir_coords_eq_cos_sin hpr
  rw [cross2_eq, hc1, hs1, hc2, hs2, Real.sin_sub]
  ring

/-- `inner ℝ (unitDir p q) (unitDir p r) = cos (dirAngle p r - dirAngle p q)`. -/
theorem inner_unitDir_eq_cos_sub {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hpr : p ≠ r) :
    inner ℝ (unitDir p q) (unitDir p r) = Real.cos (dirAngle p r - dirAngle p q) := by
  obtain ⟨hc1, hs1⟩ := unitDir_coords_eq_cos_sin hpq
  obtain ⟨hc2, hs2⟩ := unitDir_coords_eq_cos_sin hpr
  rw [inner_fin2, hc1, hs1, hc2, hs2, Real.cos_sub]
  ring

/-- `dirAngle p q` lies strictly above `-π`. -/
theorem neg_pi_lt_dirAngle (p q : EuclideanSpace ℝ (Fin 2)) : -π < dirAngle p q :=
  Complex.neg_pi_lt_arg _

/-- `dirAngle p q` is at most `π`. -/
theorem dirAngle_le_pi (p q : EuclideanSpace ℝ (Fin 2)) : dirAngle p q ≤ π :=
  Complex.arg_le_pi _

/-- Two unit directions from `p` have zero 2D cross product iff they are equal or opposite. -/
theorem cross2_unitDir_eq_zero_iff {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hpr : p ≠ r) :
    cross2 (unitDir p q) (unitDir p r) = 0 ↔
      unitDir p r = unitDir p q ∨ unitDir p r = -unitDir p q := by
  constructor
  · intro h0
    rw [cross2_unitDir_eq_sin_sub hpq hpr] at h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    have ha1 := neg_pi_lt_dirAngle p q
    have ha2 := dirAngle_le_pi p q
    have hb1 := neg_pi_lt_dirAngle p r
    have hb2 := dirAngle_le_pi p r
    have hk_int : k = -1 ∨ k = 0 ∨ k = 1 := by
      have h1' : (-2 : ℝ) < k := by nlinarith [Real.pi_pos]
      have h2' : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
      have h1z : (-2 : ℤ) < k := by exact_mod_cast h1'
      have h2z : k < (2 : ℤ) := by exact_mod_cast h2'
      omega
    rcases hk_int with rfl | rfl | rfl
    · right
      apply planeToComplex.injective
      rw [planeToComplex_unitDir_eq_exp hpr, map_neg, planeToComplex_unitDir_eq_exp hpq]
      have hdiff : dirAngle p r = dirAngle p q - π := by push_cast at hk; linarith
      rw [hdiff]; push_cast; rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    · left
      exact (unitDir_eq_iff_dirAngle_eq hpr hpq).mpr (by push_cast at hk; linarith)
    · right
      apply planeToComplex.injective
      rw [planeToComplex_unitDir_eq_exp hpr, map_neg, planeToComplex_unitDir_eq_exp hpq]
      have hdiff : dirAngle p r = dirAngle p q + π := by push_cast at hk; linarith
      rw [hdiff]; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  · rintro (h | h) <;> rw [h, cross2_eq]
    · ring
    · simp only [PiLp.neg_apply]; ring

/-- For opposite unit directions `unitDir p s = -unitDir p q`, `dirAngle p r` lies strictly CCW
between `dirAngle p q` and `dirAngle p s` iff `0 < cross2 (unitDir p q) (unitDir p r)`. -/
theorem isCCWBetween_neg_iff {p q r s : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hneg : unitDir p s = -unitDir p q) :
    IsCCWBetween (dirAngle p q) (dirAngle p s) (dirAngle p r) ↔
      0 < cross2 (unitDir p q) (unitDir p r) := by
  rw [cross2_unitDir_eq_sin_sub hpq hpr]
  set α := dirAngle p q
  set β := dirAngle p s
  set γ := dirAngle p r
  have hα_gt : -π < α := Complex.neg_pi_lt_arg _
  have hα_le : α ≤ π := Complex.arg_le_pi _
  have hγ_gt : -π < γ := Complex.neg_pi_lt_arg _
  have hγ_le : γ ≤ π := Complex.arg_le_pi _
  have hβ_eq : β = if 0 < α then α - π else α + π := by
    have h1 : β = Complex.arg (-planeToComplex (unitDir p q)) := by
      rw [show β = dirAngle p s from rfl, dirAngle_eq_arg_unitDir hps, hneg, map_neg]
    rw [h1]
    obtain ⟨hcos, hsin⟩ := unitDir_coords_eq_cos_sin hpq
    split_ifs with hpos
    · rw [Complex.arg_neg_eq_arg_sub_pi_iff.mpr, ← dirAngle_eq_arg_unitDir hpq]
      rw [planeToComplex_im, planeToComplex_re, hsin, hcos, show dirAngle p q = α from rfl]
      rcases eq_or_lt_of_le hα_le with hEq | hlt
      · refine Or.inr ⟨by rw [hEq, Real.sin_pi], by rw [hEq, Real.cos_pi]; norm_num⟩
      · exact Or.inl (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
    · push Not at hpos
      rw [Complex.arg_neg_eq_arg_add_pi_iff.mpr, ← dirAngle_eq_arg_unitDir hpq]
      rw [planeToComplex_im, planeToComplex_re, hsin, hcos, show dirAngle p q = α from rfl]
      rcases eq_or_lt_of_le hpos with hEq | hlt
      · refine Or.inr ⟨by rw [hEq, Real.sin_zero], by rw [hEq, Real.cos_zero]; norm_num⟩
      · refine Or.inl ?_
        have : Real.sin α = -Real.sin (-α) := by rw [Real.sin_neg, neg_neg]
        rw [this]
        linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -α) (by linarith : -α < π)]
  rw [isCCWBetween_iff, hβ_eq]
  split_ifs with hpos
  · have hlt : α - π < α := by linarith [Real.pi_pos]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, hgt | hlt'⟩)
      · linarith
      · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      · have heq : Real.sin (γ - α) = Real.sin (γ - α + 2 * π) := by
          rw [Real.sin_add_two_pi]
        rw [heq]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · intro hsin
      refine Or.inr ⟨hlt, ?_⟩
      by_contra hnot; push Not at hnot
      rcases eq_or_lt_of_le hnot.1 with hEq | hlt1
      · rw [hEq, sub_self, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
      · rcases eq_or_lt_of_le hnot.2 with hEq2 | hlt2
        · have : γ - α = -π := by linarith
          rw [this, Real.sin_neg, Real.sin_pi, neg_zero] at hsin
          exact lt_irrefl 0 hsin
        · have hneg' : Real.sin (γ - α) < 0 := by
            have : Real.sin (γ - α) = -Real.sin (α - γ) := by rw [← Real.sin_neg]; ring_nf
            rw [this]
            linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α - γ)
              (by linarith : α - γ < π)]
          linarith
  · push Not at hpos
    have hlt : α < α + π := by linarith [Real.pi_pos]
    constructor
    · rintro (⟨_, h1, h2⟩ | ⟨h1, _⟩)
      · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      · linarith
    · intro hsin
      refine Or.inl ⟨hlt, ?_, ?_⟩
      · by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with hEq | hlt1
        · rw [hEq, sub_self, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
        · have : Real.sin (γ - α) < 0 := by
            have h1 : Real.sin (γ - α) = -Real.sin (α - γ) := by rw [← Real.sin_neg]; ring_nf
            rw [h1]
            linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α - γ)
              (by linarith : α - γ < π)]
          linarith
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with hEq | hgt1
        · have : γ - α = π := by linarith
          rw [this, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin
        · have : Real.sin (γ - α) < 0 := by
            have h1 : Real.sin (γ - α) = -Real.sin (γ - α - π) := by
              rw [Real.sin_sub_pi, neg_neg]
            rw [h1]
            linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < γ - α - π)
              (by linarith : γ - α - π < π)]
          linarith

/-- Two cyclic CCW arcs on a finite set of distinct reals whose open interiors contain no
endpoints from the other arc are disjoint. -/
theorem isCCWBetween_disjoint_of_not_mem {α₁ β₁ α₂ β₂ γ : ℝ}
    (hne : α₁ ≠ α₂)
    (h12a : ¬ IsCCWBetween α₁ β₁ α₂) (h12b : ¬ IsCCWBetween α₁ β₁ β₂)
    (h21a : ¬ IsCCWBetween α₂ β₂ α₁) (h21b : ¬ IsCCWBetween α₂ β₂ β₁)
    (hg1 : IsCCWBetween α₁ β₁ γ) (hg2 : IsCCWBetween α₂ β₂ γ) : False := by
  rw [isCCWBetween_iff] at h12a h12b h21a h21b hg1 hg2
  push Not at h12a h12b h21a h21b
  rcases hg1 with ⟨h1lt, h1a, h1b⟩ | ⟨h1gt, h1c⟩ <;>
  rcases hg2 with ⟨h2lt, h2a, h2b⟩ | ⟨h2gt, h2c⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · have := h12a.1 h1lt h; linarith
    · have := h21a.1 h2lt h; linarith
  · have ha := h21a.2 h2gt; have hb := h21b.2 h2gt
    rcases h2c with h | h <;> linarith
  · have ha := h12a.2 h1gt; have hb := h12b.2 h1gt
    rcases h1c with h | h <;> linarith
  · have ha := h12a.2 h1gt; have hb := h21a.2 h2gt
    exact hne (le_antisymm hb.1 ha.1)

private lemma not_isCCWBetween_both {α β γ : ℝ} (h1 : α ≠ β) (h2 : γ ≠ α) (h3 : γ ≠ β)
    (h12 : ¬ IsCCWBetween α β γ) (h21 : ¬ IsCCWBetween β α γ) : False := by
  rw [isCCWBetween_iff] at h12 h21; push Not at h12 h21
  rcases lt_or_gt_of_ne h1 with h | h
  · have hb := h21.2 h
    rcases lt_or_gt_of_ne h2 with h2' | h2'
    · linarith
    · exact h3 (le_antisymm hb.1 (h12.1 h h2'))
  · have hb := h12.2 h
    rcases lt_or_gt_of_ne h3 with h3' | h3'
    · linarith
    · exact h2 (le_antisymm hb.1 (h21.1 h h3'))

private lemma isCCWBetween_split {α β γ δ : ℝ} (had : α ≠ δ) (hdb : δ ≠ β) (hgd : γ ≠ δ)
    (hab : IsCCWBetween α β γ)
    (h1 : ¬ IsCCWBetween α δ β) (h2 : ¬ IsCCWBetween δ β α)
    (h3 : ¬ IsCCWBetween α δ γ) (h4 : ¬ IsCCWBetween δ β γ) : False := by
  rw [isCCWBetween_iff] at hab h1 h2 h3 h4; push Not at h1 h2 h3 h4
  rcases hab with ⟨h_ab, h_ag, h_gb⟩ | ⟨h_ba, h_g⟩
  · rcases lt_or_gt_of_ne had with h_ad | h_da
    · rcases lt_or_gt_of_ne hdb with h_db | h_bd
      · rcases lt_or_gt_of_ne hgd with h_gd | h_dg
        · linarith [h3.1 h_ad h_ag]
        · linarith [h4.1 h_db h_dg]
      · linarith [h1.1 h_ad h_ab]
    · linarith [h2.1 (h_da.trans h_ab) h_da]
  · rcases lt_or_gt_of_ne had with h_ad | h_da
    · have h4' := h4.2 (h_ba.trans h_ad)
      rcases h_g with h_ag | h_gb
      · exact hgd (le_antisymm h4'.1 (h3.1 h_ad h_ag))
      · linarith
    · rcases lt_or_gt_of_ne hdb with h_db | h_bd
      · have h3' := h3.2 h_da
        rcases h_g with h_ag | h_gb
        · linarith
        · rcases lt_or_gt_of_ne hgd with h_gd | h_dg
          · linarith
          · linarith [h4.1 h_db h_dg]
      · linarith [(h1.2 h_da).2]

end PlanarAngles

/-! ### Generic Cyclic Order on a Strictly Sorted List -/

section SortedCyclic

/-- Cyclic successor of an element `u` in a nonempty list `L` (defaults to `u` if `u ∉ L`). -/
def listCyclicNext {α : Type*} [DecidableEq α] (L : List α) (u : α) : α :=
  if h : u ∈ L then
    L[(L.idxOf u + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_mem h))
  else u

/-- Cyclic predecessor of an element `u` in a nonempty list `L`. -/
def listCyclicPrev {α : Type*} [DecidableEq α] (L : List α) (u : α) : α :=
  if h : u ∈ L then
    L[(L.idxOf u + L.length - 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_mem h))
  else u

theorem listCyclicNext_mem {α : Type*} [DecidableEq α] {L : List α} {u : α} (h : u ∈ L) :
    listCyclicNext L u ∈ L := by
  simp only [listCyclicNext, h, ↓reduceDIte]
  exact List.getElem_mem _

theorem listCyclicPrev_mem {α : Type*} [DecidableEq α] {L : List α} {u : α} (h : u ∈ L) :
    listCyclicPrev L u ∈ L := by
  simp only [listCyclicPrev, h, ↓reduceDIte]
  exact List.getElem_mem _

theorem listCyclicPrev_next {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {u : α} (h : u ∈ L) : listCyclicPrev L (listCyclicNext L u) = u := by
  have hmem : listCyclicNext L u ∈ L := listCyclicNext_mem h
  have hlen : 0 < L.length := List.length_pos_of_mem h
  have hidx_lt : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr h
  have hidx_next : L.idxOf (listCyclicNext L u) = (L.idxOf u + 1) % L.length := by
    simp only [listCyclicNext, h, ↓reduceDIte]
    exact hnd.idxOf_getElem ((L.idxOf u + 1) % L.length) (Nat.mod_lt _ hlen)
  simp only [listCyclicPrev, hmem, ↓reduceDIte, hidx_next]
  have hmod : ((L.idxOf u + 1) % L.length + L.length - 1) % L.length = L.idxOf u := by
    by_cases hlast : L.idxOf u + 1 = L.length
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hlt' : L.idxOf u + 1 < L.length := by omega
      rw [Nat.mod_eq_of_lt hlt']
      have : L.idxOf u + 1 + L.length - 1 = L.idxOf u + L.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hidx_lt]
  simp only [hmod, List.getElem_idxOf]

theorem listCyclicNext_prev {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {u : α} (h : u ∈ L) : listCyclicNext L (listCyclicPrev L u) = u := by
  have hmem : listCyclicPrev L u ∈ L := listCyclicPrev_mem h
  have hlen : 0 < L.length := List.length_pos_of_mem h
  have hidx_lt : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr h
  have hidx_prev : L.idxOf (listCyclicPrev L u) = (L.idxOf u + L.length - 1) % L.length := by
    simp only [listCyclicPrev, h, ↓reduceDIte]
    exact hnd.idxOf_getElem ((L.idxOf u + L.length - 1) % L.length) (Nat.mod_lt _ hlen)
  simp only [listCyclicNext, hmem, ↓reduceDIte, hidx_prev]
  have hmod : ((L.idxOf u + L.length - 1) % L.length + 1) % L.length = L.idxOf u := by
    by_cases h0 : L.idxOf u = 0
    · have hlt1 : L.length - 1 < L.length := by omega
      rw [h0, zero_add, Nat.mod_eq_of_lt hlt1, Nat.sub_add_cancel hlen, Nat.mod_self]
    · have h1 : L.idxOf u + L.length - 1 = (L.idxOf u - 1) + L.length := by omega
      have hlt2 : L.idxOf u - 1 < L.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2,
        Nat.sub_add_cancel (by omega : 1 ≤ L.idxOf u), Nat.mod_eq_of_lt hidx_lt]
  simp only [hmod, List.getElem_idxOf]

/-- Order-theoretic characterization of `listCyclicNext L u` when `L` is strictly increasing under
`f : α → ℝ`. -/
theorem listCyclicNext_eq_iff {α : Type*} [DecidableEq α] {L : List α} {f : α → ℝ}
    (hsort : L.Pairwise (fun x y ↦ f x < f y)) {u v : α} (hu : u ∈ L) (hv : v ∈ L) :
    listCyclicNext L u = v ↔
      (L.length = 1 ∧ v = u) ∨
      (v ≠ u ∧ ∀ w ∈ L, ¬ IsCCWBetween (f u) (f v) (f w)) := by
  have hnd : L.Nodup := hsort.imp (fun h hEq ↦ h.ne (congrArg f hEq))
  have hmono : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j → f (L[i]'hi) < f (L[j]'hj) :=
    fun i j hi hj hij ↦ List.pairwise_iff_getElem.mp hsort i j hi hj hij
  have hlen : 0 < L.length := List.length_pos_of_mem hu
  have hiu : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr hu
  have hiv : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hv
  have hgu : L[L.idxOf u]'hiu = u := List.getElem_idxOf hiu
  have hgv : L[L.idxOf v]'hiv = v := List.getElem_idxOf hiv
  constructor
  · intro heq
    by_cases h1 : L.length = 1
    · refine Or.inl ⟨h1, ?_⟩
      rw [← heq]; simp only [listCyclicNext, hu, ↓reduceDIte]
      have hi0 : L.idxOf u = 0 := by omega
      have hm0 : (L.idxOf u + 1) % L.length = L.idxOf u := by rw [hi0, h1]
      simp only [hm0]; exact hgu
    · have hge2 : 2 ≤ L.length := by omega
      have hne_idx : (L.idxOf u + 1) % L.length ≠ L.idxOf u := by
        by_cases hlast : L.idxOf u + 1 = L.length
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hv_idx : L.idxOf v = (L.idxOf u + 1) % L.length := by
        rw [← heq]; simp only [listCyclicNext, hu, ↓reduceDIte]
        exact hnd.idxOf_getElem _ (Nat.mod_lt _ hlen)
      refine Or.inr ⟨fun hEq ↦ hne_idx (by rw [← hv_idx, hEq]), fun w hw hbtw ↦ ?_⟩
      have hiw : L.idxOf w < L.length := List.idxOf_lt_length_iff.mpr hw
      have hgw : L[L.idxOf w]'hiw = w := List.getElem_idxOf hiw
      rw [isCCWBetween_iff] at hbtw
      by_cases hlast : L.idxOf u + 1 = L.length
      · have hv0 : L.idxOf v = 0 := by rw [hv_idx, hlast, Nat.mod_self]
        have hfv_lt_fu : f v < f u := by
          rw [← hgv, ← hgu]; exact hmono _ _ hiv hiu (by omega)
        rcases hbtw with ⟨h1', _⟩ | ⟨_, hgt | hlt⟩
        · linarith
        · have : L.idxOf u < L.idxOf w := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with hEq | hlt'
            · have : w = u := by rw [← hgw, ← hgu]; congr 1
              rw [this] at hgt; exact lt_irrefl _ hgt
            · have hfw := hmono _ _ hiw hiu hlt'; rw [hgw, hgu] at hfw; linarith
          omega
        · have : L.idxOf w < L.idxOf v := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with hEq | hlt'
            · have : v = w := by rw [← hgv, ← hgw]; congr 1
              rw [this] at hlt; exact lt_irrefl _ hlt
            · have hfw := hmono _ _ hiv hiw hlt'; rw [hgv, hgw] at hfw; linarith
          omega
      · have hv_succ : L.idxOf v = L.idxOf u + 1 := by
          rw [hv_idx, Nat.mod_eq_of_lt (by omega)]
        have hfu_lt_fv : f u < f v := by
          rw [← hgu, ← hgv]; exact hmono _ _ hiu hiv (by omega)
        rcases hbtw with ⟨_, h1', h2'⟩ | ⟨h1', _⟩
        · have h1w : L.idxOf u < L.idxOf w := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with hEq | hlt'
            · have : w = u := by rw [← hgw, ← hgu]; congr 1
              rw [this] at h1'; exact lt_irrefl _ h1'
            · have hfw := hmono _ _ hiw hiu hlt'; rw [hgw, hgu] at hfw; linarith
          have h2w : L.idxOf w < L.idxOf v := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with hEq | hlt'
            · have : v = w := by rw [← hgv, ← hgw]; congr 1
              rw [this] at h2'; exact lt_irrefl _ h2'
            · have hfw := hmono _ _ hiv hiw hlt'; rw [hgv, hgw] at hfw; linarith
          omega
        · linarith
  · rintro (⟨h1, hv_eq⟩ | ⟨hne, hno⟩)
    · rw [hv_eq]; simp only [listCyclicNext, hu, ↓reduceDIte]
      have hi0 : L.idxOf u = 0 := by omega
      have hm0 : (L.idxOf u + 1) % L.length = L.idxOf u := by rw [hi0, h1]
      simp only [hm0]; exact hgu
    · have hne_idx : L.idxOf v ≠ L.idxOf u := fun hEq ↦ hne (by rw [← hgv, ← hgu]; congr 1)
      set k := (L.idxOf u + 1) % L.length
      have hk_lt : k < L.length := Nat.mod_lt _ hlen
      have hv_eq_k : L.idxOf v = k := by
        by_contra hne_k
        have hw_mem : L[k]'hk_lt ∈ L := List.getElem_mem hk_lt
        refine hno (L[k]'hk_lt) hw_mem ?_
        rw [isCCWBetween_iff]
        rcases lt_or_gt_of_ne hne_idx with hlt | hgt
        · -- `idxOf v < idxOf u`, so `f v < f u`.
          have hfv_lt_fu : f v < f u := by rw [← hgv, ← hgu]; exact hmono _ _ hiv hiu hlt
          refine Or.inr ⟨hfv_lt_fu, ?_⟩
          by_cases hlast : L.idxOf u + 1 = L.length
          · have hk0 : k = 0 := by simp [k, hlast]
            refine Or.inr ?_
            rw [← hgv]; exact hmono _ _ hk_lt hiv (by omega)
          · have hks : k = L.idxOf u + 1 := Nat.mod_eq_of_lt (by omega)
            refine Or.inl ?_
            rw [← hgu]; exact hmono _ _ hiu hk_lt (by omega)
        · -- `idxOf u < idxOf v`, so `f u < f v` and `k = idxOf u + 1 < idxOf v`.
          have hfu_lt_fv : f u < f v := by rw [← hgu, ← hgv]; exact hmono _ _ hiu hiv hgt
          have hks : k = L.idxOf u + 1 := Nat.mod_eq_of_lt (by omega)
          refine Or.inl ⟨hfu_lt_fv, ?_, ?_⟩
          · rw [← hgu]; exact hmono _ _ hiu hk_lt (by omega)
          · rw [← hgv]; exact hmono _ _ hk_lt hiv (by omega)
      simp only [listCyclicNext, hu, ↓reduceDIte]
      rw [← hgv]; congr 1; exact hv_eq_k.symm

end SortedCyclic

/-! ### Tree Darts, Planar Euler Tour, and Single-Cycle Theorem -/

section TreeEulerTour

/-- Directed darts `(u, v)` of a geometric tree `T` (ordered pairs of adjacent vertices). -/
abbrev TreeDart {V : Type*} (T : GeometricTree V) :=
  { d : V × V // T.graph.Adj d.1 d.2 }

/-- Source vertex of a dart. -/
def TreeDart.src {V : Type*} {T : GeometricTree V} (d : TreeDart T) : V := d.1.1

/-- Target vertex of a dart. -/
def TreeDart.dst {V : Type*} {T : GeometricTree V} (d : TreeDart T) : V := d.1.2

/-- Reverse dart `(v, u)` of `(u, v)`. -/
def TreeDart.rev {V : Type*} {T : GeometricTree V} (d : TreeDart T) : TreeDart T :=
  ⟨(d.1.2, d.1.1), d.2.symm⟩

@[simp]
theorem TreeDart.rev_rev {V : Type*} {T : GeometricTree V} (d : TreeDart T) : d.rev.rev = d := by
  rfl

/-- In a noncrossing geometric tree, distinct neighbors of a vertex `v` have distinct polar angles
from `T.pos v`. -/
theorem noncrossing_dirAngle_inj {V : Type*} {T : GeometricTree V} (hnc : T.IsNoncrossing)
    {v w₁ w₂ : V} (h₁ : T.graph.Adj v w₁) (h₂ : T.graph.Adj v w₂)
    (hang : dirAngle (T.pos v) (T.pos w₁) = dirAngle (T.pos v) (T.pos w₂)) : w₁ = w₂ := by
  rw [GeometricTree.isNoncrossing_iff] at hnc
  by_contra hne
  have hv1 : T.pos v ≠ T.pos w₁ := fun h ↦ h₁.ne (hnc.2.1 h)
  have hv2 : T.pos v ≠ T.pos w₂ := fun h ↦ h₂.ne (hnc.2.1 h)
  have hu : unitDir (T.pos v) (T.pos w₁) = unitDir (T.pos v) (T.pos w₂) :=
    (unitDir_eq_iff_dirAngle_eq hv1 hv2).mpr hang
  have hnc_seg : SegmentsNoncrossing (T.pos v) (T.pos w₁) (T.pos v) (T.pos w₂) :=
    hnc.2.2 v w₁ v w₂ h₁ h₂ (fun hEq ↦ by
      have hmem : w₁ ∈ s(v, w₂) := hEq ▸ Sym2.mem_mk_right v w₁
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact h₁.ne rfl
      · exact hne rfl)
  rw [segmentsNoncrossing_iff] at hnc_seg
  have hpos1 : 0 < ‖T.pos w₁ - T.pos v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv1.symm)
  have hpos2 : 0 < ‖T.pos w₂ - T.pos v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv2.symm)
  rcases le_total ‖T.pos w₁ - T.pos v‖ ‖T.pos w₂ - T.pos v‖ with hle | hle
  · let t : ℝ := ‖T.pos w₁ - T.pos v‖ / ‖T.pos w₂ - T.pos v‖
    have ht_mem : T.pos w₁ ∈ segment ℝ (T.pos v) (T.pos w₂) := by
      refine ⟨1 - t, t, ?_, div_nonneg hpos1.le hpos2.le, by ring, ?_⟩
      · linarith [(div_le_one hpos2).mpr hle]
      · have h1 := sub_eq_norm_smul_unitDir (T.pos v) (T.pos w₁)
        have h2 := sub_eq_norm_smul_unitDir (T.pos v) (T.pos w₂)
        rw [hu] at h1
        have hcomb : T.pos w₁ - T.pos v = t • (T.pos w₂ - T.pos v) := by
          rw [h1, h2, smul_smul, div_mul_cancel₀ _ hpos2.ne']
        calc (1 - t) • T.pos v + t • T.pos w₂
            = T.pos v + t • (T.pos w₂ - T.pos v) := by module
          _ = T.pos v + (T.pos w₁ - T.pos v) := by rw [← hcomb]
          _ = T.pos w₁ := by abel
    have hmem := hnc_seg ⟨right_mem_segment ℝ (T.pos v) (T.pos w₁), ht_mem⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem.2 with hEq | hEq
    · exact hv1 hEq.symm
    · exact hne (hnc.2.1 hEq)
  · let t : ℝ := ‖T.pos w₂ - T.pos v‖ / ‖T.pos w₁ - T.pos v‖
    have ht_mem : T.pos w₂ ∈ segment ℝ (T.pos v) (T.pos w₁) := by
      refine ⟨1 - t, t, ?_, div_nonneg hpos2.le hpos1.le, by ring, ?_⟩
      · linarith [(div_le_one hpos1).mpr hle]
      · have h1 := sub_eq_norm_smul_unitDir (T.pos v) (T.pos w₁)
        have h2 := sub_eq_norm_smul_unitDir (T.pos v) (T.pos w₂)
        rw [hu] at h1
        have hcomb : T.pos w₂ - T.pos v = t • (T.pos w₁ - T.pos v) := by
          rw [h1, h2, smul_smul, div_mul_cancel₀ _ hpos1.ne']
        calc (1 - t) • T.pos v + t • T.pos w₁
            = T.pos v + t • (T.pos w₁ - T.pos v) := by module
          _ = T.pos v + (T.pos w₂ - T.pos v) := by rw [← hcomb]
          _ = T.pos w₂ := by abel
    have hmem := hnc_seg ⟨ht_mem, right_mem_segment ℝ (T.pos v) (T.pos w₂)⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem.1 with hEq | hEq
    · exact hv2 hEq.symm
    · exact hne (hnc.2.1 hEq.symm)

/-- Neighbors of `v` in `T`, sorted in strictly increasing CCW polar angle around `T.pos v`. -/
noncomputable def ccwNeighbors {V : Type*} [Fintype V] (T : GeometricTree V) (v : V) : List V := by
  classical
  exact (Finset.univ.filter (T.graph.Adj v)).toList.mergeSort
    (fun w₁ w₂ ↦ decide (dirAngle (T.pos v) (T.pos w₁) ≤ dirAngle (T.pos v) (T.pos w₂)))

theorem mem_ccwNeighbors_iff {V : Type*} [Fintype V] (T : GeometricTree V) (v w : V) :
    w ∈ ccwNeighbors T v ↔ T.graph.Adj v w := by
  classical
  rw [ccwNeighbors, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_filter]
  simp

theorem ccwNeighbors_nodup {V : Type*} [Fintype V] (T : GeometricTree V) (v : V) :
    (ccwNeighbors T v).Nodup := by
  classical
  rw [ccwNeighbors, (List.mergeSort_perm _ _).nodup_iff]
  exact Finset.nodup_toList _

theorem ccwNeighbors_pairwise_lt {V : Type*} [Fintype V] {T : GeometricTree V}
    (hnc : T.IsNoncrossing) (v : V) :
    (ccwNeighbors T v).Pairwise
      (fun w₁ w₂ ↦ dirAngle (T.pos v) (T.pos w₁) < dirAngle (T.pos v) (T.pos w₂)) := by
  classical
  have hle_b : (ccwNeighbors T v).Pairwise
      (fun w₁ w₂ ↦ decide (dirAngle (T.pos v) (T.pos w₁) ≤ dirAngle (T.pos v) (T.pos w₂)) = true) :=
    List.pairwise_mergeSort
      (fun a b c h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b ↦ by
        rcases le_total (dirAngle (T.pos v) (T.pos a)) (dirAngle (T.pos v) (T.pos b)) with h | h
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
      _
  have hle : (ccwNeighbors T v).Pairwise
      (fun w₁ w₂ ↦ dirAngle (T.pos v) (T.pos w₁) ≤ dirAngle (T.pos v) (T.pos w₂)) :=
    hle_b.imp (fun h ↦ of_decide_eq_true h)
  have hnd : (ccwNeighbors T v).Nodup := ccwNeighbors_nodup T v
  have hmem : ∀ w ∈ ccwNeighbors T v, T.graph.Adj v w :=
    fun w hw ↦ (mem_ccwNeighbors_iff T v w).mp hw
  have hmem_pw : (ccwNeighbors T v).Pairwise (fun a b ↦ T.graph.Adj v a ∧ T.graph.Adj v b) :=
    List.pairwise_iff_forall_sublist.mpr fun hab ↦
      ⟨hmem _ (hab.subset (by simp)), hmem _ (hab.subset (by simp))⟩
  exact (hle.and (hnd.and hmem_pw)).imp fun ⟨hab_le, hab_ne, ha, hb⟩ ↦
    lt_of_le_of_ne hab_le (fun hEq ↦ hab_ne (noncrossing_dirAngle_inj hnc ha hb hEq))

/-- Next neighbor of `v` in CCW order after `u` (when `T.graph.Adj v u`). -/
noncomputable def ccwNext {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    (v u : V) : V :=
  listCyclicNext (ccwNeighbors T v) u

/-- Previous neighbor of `v` in CCW order before `u`. -/
noncomputable def ccwPrev {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    (v u : V) : V :=
  listCyclicPrev (ccwNeighbors T v) u

theorem ccwNext_adj {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    {v u : V} (h : T.graph.Adj v u) : T.graph.Adj v (ccwNext T v u) :=
  (mem_ccwNeighbors_iff T v _).mp (listCyclicNext_mem ((mem_ccwNeighbors_iff T v u).mpr h))

theorem ccwPrev_adj {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    {v u : V} (h : T.graph.Adj v u) : T.graph.Adj v (ccwPrev T v u) :=
  (mem_ccwNeighbors_iff T v _).mp (listCyclicPrev_mem ((mem_ccwNeighbors_iff T v u).mpr h))

theorem ccwPrev_next {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    {v u : V} (h : T.graph.Adj v u) : ccwPrev T v (ccwNext T v u) = u :=
  listCyclicPrev_next (ccwNeighbors_nodup T v) ((mem_ccwNeighbors_iff T v u).mpr h)

theorem ccwNext_prev {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    {v u : V} (h : T.graph.Adj v u) : ccwNext T v (ccwPrev T v u) = u :=
  listCyclicNext_prev (ccwNeighbors_nodup T v) ((mem_ccwNeighbors_iff T v u).mpr h)

/-- Order-theoretic characterization of `ccwNext T v u = w`. -/
theorem ccwNext_eq_iff {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V}
    (hnc : T.IsNoncrossing) {v u w : V} (hu : T.graph.Adj v u) (hw : T.graph.Adj v w) :
    ccwNext T v u = w ↔
      ((∀ x, T.graph.Adj v x → x = u) ∧ w = u) ∨
      (w ≠ u ∧ ∀ x, T.graph.Adj v x →
        ¬ IsCCWBetween (dirAngle (T.pos v) (T.pos u)) (dirAngle (T.pos v) (T.pos w))
          (dirAngle (T.pos v) (T.pos x))) := by
  have hchar := listCyclicNext_eq_iff (ccwNeighbors_pairwise_lt hnc v)
    ((mem_ccwNeighbors_iff T v u).mpr hu) ((mem_ccwNeighbors_iff T v w).mpr hw)
  rw [ccwNext, hchar]
  have hlen1 : (ccwNeighbors T v).length = 1 ↔ ∀ x, T.graph.Adj v x → x = u := by
    have hnd := ccwNeighbors_nodup T v
    have hu_mem := (mem_ccwNeighbors_iff T v u).mpr hu
    constructor
    · intro h1 x hx
      have hx_mem := (mem_ccwNeighbors_iff T v x).mpr hx
      cases hl : ccwNeighbors T v with
      | nil => simp [hl] at h1
      | cons a tl =>
        rw [hl] at h1
        simp only [List.length_cons, Nat.add_eq_right] at h1
        have htl : tl = [] := List.eq_nil_of_length_eq_zero h1
        subst htl; simp [hl] at hu_mem hx_mem; exact hx_mem.trans hu_mem.symm
    · intro hall
      have hsub : (ccwNeighbors T v).toFinset = {u} := by
        ext x; simp only [List.mem_toFinset, mem_ccwNeighbors_iff, Finset.mem_singleton]
        exact ⟨hall x, fun hEq ↦ hEq ▸ hu⟩
      have hc := congrArg Finset.card hsub
      rw [List.toFinset_card_of_nodup hnd, Finset.card_singleton] at hc
      exact hc
  simp only [hlen1, mem_ccwNeighbors_iff]

/-- The planar Euler tour bijection `nextDart T : TreeDart T ≃ TreeDart T`, sending `(u, v)` to
`(v, ccwNext T v u)`. -/
noncomputable def nextDart {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V) :
    TreeDart T ≃ TreeDart T where
  toFun d := ⟨(d.1.2, ccwNext T d.1.2 d.1.1), ccwNext_adj T d.2.symm⟩
  invFun d := ⟨(ccwPrev T d.1.1 d.1.2, d.1.1), (ccwPrev_adj T d.2).symm⟩
  left_inv d := Subtype.ext (Prod.ext (ccwPrev_next T d.2.symm) rfl)
  right_inv d := Subtype.ext (Prod.ext rfl (ccwNext_prev T d.2))

/-- The source vertex of `nextDart T d` is the target vertex of `d`. -/
@[simp]
theorem nextDart_src {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    (d : TreeDart T) : (nextDart T d).1.1 = d.1.2 := by rfl

/-- The target vertex of `nextDart T d` is `ccwNext T d.1.2 d.1.1`. -/
@[simp]
theorem nextDart_dst {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    (d : TreeDart T) : (nextDart T d).1.2 = ccwNext T d.1.2 d.1.1 := by rfl

/-- Every finite tree on `≥ 2` vertices has a leaf (a vertex with a unique neighbor). -/
theorem exists_leaf_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ v w : V, G.Adj v w ∧ ∀ u, G.Adj v u → u = w := by
  classical
  -- Find a simple path of maximal length `≥ 1`.
  have h1_exists : ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ 1 ≤ p.length := by
    have ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    let p := (hT.connected a b).some.toPath
    refine ⟨a, b, p.1, p.2, ?_⟩
    cases h : p.1 with
    | nil => exact (hab rfl).elim
    | cons _ _ => simp
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter (fun n ↦
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = n)
  have hS_ne : S.Nonempty := by
    obtain ⟨a, b, p, hp, hlen⟩ := h1_exists
    refine ⟨p.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, a, b, p, hp, rfl⟩⟩
    have hnd : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support] at hnd; omega
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨a, b, p, hp, hplen⟩ := (Finset.mem_filter.mp hm_mem).2
  have hm_pos : 1 ≤ m := by
    obtain ⟨a₀, b₀, p₀, hp₀, hlen₀⟩ := h1_exists
    have hp₀_mem : p₀.length ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have hnd := hp₀.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support] at hnd; omega), a₀, b₀, p₀, hp₀, rfl⟩
    exact hlen₀.trans (Finset.le_max' S p₀.length hp₀_mem)
  have hp_ne_nil : ¬ p.Nil := by
    rintro ⟨⟩
    simp at hplen; omega
  refine ⟨b, p.penultimate, (p.adj_penultimate hp_ne_nil).symm, fun u hbu ↦ ?_⟩
  by_cases hu_mem : u ∈ p.support
  · exact hT.isAcyclic.eq_penultimate_of_adj_end hp hbu hu_mem
  · exfalso
    have hp' : (p.concat hbu).IsPath := hp.concat hu_mem hbu
    have hlen' : (p.concat hbu).length = m + 1 := by simp [hplen]
    have hmem' : m + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have hnd := hp'.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, hlen'] at hnd; omega), a, u, p.concat hbu, hp', hlen'⟩
    have := Finset.le_max' S (m + 1) hmem'
    omega

/-- Removing a leaf vertex `v` from a tree leaves an induced tree on `{x : V // x ≠ v}`. -/
private lemma isTree_deleteLeaf {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {v w : V} (hvw : G.Adj v w) (hdeg : ∀ u, G.Adj v u → u = w) :
    (G.induce {x : V | x ≠ v}).IsTree := by
  have : Nonempty {x : V // x ≠ v} := ⟨⟨w, hvw.ne'⟩⟩
  refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩, hT.isAcyclic.induce _⟩
  classical
  let p := (hT.connected a b).some.toPath
  have hv_not : v ∉ p.1.support := by
    intro hv
    obtain ⟨p₁, p₂, hp₁, hp₂, happ⟩ := p.2.mem_support_iff_exists_append.mp hv
    have hp1_ne : ¬ p₁.Nil := by rintro ⟨⟩; exact ha rfl
    have hp2_ne : ¬ p₂.Nil := by rintro ⟨⟩; exact hb rfl
    have hpen : p₁.penultimate = w := hdeg _ (p₁.adj_penultimate hp1_ne).symm
    have hsnd : p₂.snd = w := hdeg _ (p₂.adj_snd hp2_ne)
    have hpen_mem : w ∈ p₁.support.dropLast :=
      hpen ▸ p₁.penultimate_mem_dropLast_support hp1_ne
    have hsnd_mem : w ∈ p₂.support.tail := by
      rw [← hsnd]
      cases p₂ with
      | nil => exact (hp2_ne .nil).elim
      | cons h2 q2 => simp [SimpleGraph.Walk.snd]
    have hnd := p.2.support_nodup
    rw [happ, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
    exact hnd.2.2 w (List.dropLast_subset _ hpen_mem) w hsnd_mem rfl
  -- Lift `p.1` into `G.induce {x | x ≠ v}`.
  have liftWalk : ∀ {x y : V} (q : G.Walk x y), v ∉ q.support →
      (hx : x ≠ v) → (hy : y ≠ v) →
      (G.induce {z : V | z ≠ v}).Walk ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q
    induction q with
    | nil => intro _ hx hy; exact .nil
    | @cons x z y hxz q ih =>
      intro hnot hx hy
      have hz : z ≠ v := fun hEq ↦ hnot (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (hEq ▸ q.start_mem_support))
      have hnot' : v ∉ q.support := fun hm ↦ hnot (by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
      exact SimpleGraph.Walk.cons (show (G.induce {z : V | z ≠ v}).Adj ⟨x, hx⟩ ⟨z, hz⟩ from hxz)
        (ih hnot' hz hy)
  exact ⟨liftWalk p.1 hv_not ha hb⟩

/-- **Single-Cycle Theorem (`eulerTour_isCycle`)**: for any finite noncrossing geometric tree `T`
with at least one dart `d₀`, the Euler tour permutation `nextDart T` acts transitively on all
darts (i.e., forms a single cycle of length `Fintype.card (TreeDart T)`). -/
theorem eulerTour_isCycle.{u} {V : Type u} [Fintype V] [DecidableEq V] {T : GeometricTree V}
    (hnc : T.IsNoncrossing) (d₀ d : TreeDart T) :
    ∃ k : ℕ, (nextDart T)^[k] d₀ = d := by
  classical
  -- Strong induction on `n = Fintype.card V`.
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W] (T' : GeometricTree W),
      Fintype.card W = n → T'.IsNoncrossing →
      ∀ d₁ d₂ : TreeDart T', ∃ k : ℕ, (nextDart T')^[k] d₁ = d₂ from
    h (Fintype.card V) T rfl hnc d₀ d
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ T' hn hnc' d₁ d₂
    have hge2 : 2 ≤ n := by
      rw [← hn]
      have hne : d₁.1.1 ≠ d₁.1.2 := d₁.2.ne
      have hsub : ({d₁.1.1, d₁.1.2} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne, Finset.card_univ] at hc; exact hc
    by_cases h2 : n = 2
    · -- Single edge `{a, b}`: only 2 darts `(a, b)` and `(b, a)`, swapped by `nextDart`.
      have hcard2 : Fintype.card W = 2 := by omega
      have hpair : ∀ x : W, x = d₁.1.1 ∨ x = d₁.1.2 := by
        have hsub : ({d₁.1.1, d₁.1.2} : Finset W) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair d₁.2.ne, hcard2])
        intro x; simpa using Finset.ext_iff.mp hsub x
      have hswap : nextDart T' d₁ = d₁.rev := by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · refine (ccwNext_eq_iff hnc' d₁.2.symm d₁.2.symm).mpr (Or.inl ⟨fun x hx ↦ ?_, rfl⟩)
          rcases hpair x with rfl | rfl
          · rfl
          · exact (hx.ne rfl).elim
      rcases hpair d₂.1.1 with h1 | h1 <;> rcases hpair d₂.1.2 with h2' | h2'
      · exact (d₂.2.ne (h1.trans h2'.symm)).elim
      · exact ⟨0, Subtype.ext (Prod.ext h1.symm h2'.symm)⟩
      · exact ⟨1, by simpa [hswap] using Subtype.ext (Prod.ext h1.symm h2'.symm)⟩
      · exact (d₂.2.ne (h1.trans h2'.symm)).elim
    · -- `n ≥ 3`: peel a leaf `v` (unique neighbor `w`) and splice `(w, v) → (v, w)`!
      have hnc'_raw := (GeometricTree.isNoncrossing_iff T').mp hnc'
      obtain ⟨v, w, hvw, hdeg⟩ := exists_leaf_of_isTree hnc'_raw.1 (by omega)
      let W' := {x : W // x ≠ v}
      let Tsub : GeometricTree W' :=
        ⟨T'.graph.induce {x : W | x ≠ v}, fun x ↦ T'.pos x.1⟩
      have hnc_sub : Tsub.IsNoncrossing := by
        rw [GeometricTree.isNoncrossing_iff]
        refine ⟨isTree_deleteLeaf hnc'_raw.1 hvw hdeg,
          fun x y hEq ↦ Subtype.ext (hnc'_raw.2.1 hEq), ?_⟩
        intro u₁ v₁ u₂ v₂ h₁ h₂ hne
        exact hnc'_raw.2.2 u₁.1 v₁.1 u₂.1 v₂.1 h₁ h₂ (fun hEq ↦ hne (by
          have h1 := Sym2.mem_iff.mp (hEq ▸ Sym2.mem_mk_left u₁.1 v₁.1)
          have h2 := Sym2.mem_iff.mp (hEq ▸ Sym2.mem_mk_right u₁.1 v₁.1)
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact (h₁.ne (Subtype.ext (h1.trans h2.symm))).elim
          · rw [Subtype.ext h1, Subtype.ext h2]
          · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
          · exact (h₁.ne (Subtype.ext (h1.trans h2.symm))).elim))
      have hnc_sub_raw := (GeometricTree.isNoncrossing_iff Tsub).mp hnc_sub
      have hcard_sub : Fintype.card W' = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
      have hw_ne : w ≠ v := hvw.ne'
      let w' : W' := ⟨w, hw_ne⟩
      -- `w` has at least one neighbor `≠ v` in `T'` (since `n ≥ 3` and `T'` is connected).
      have hdeg_w : ∃ z : W', Tsub.graph.Adj w' z := by
        have hlt : 2 < Fintype.card W := by omega
        obtain ⟨z, hz1, hz2⟩ : ∃ z : W, z ≠ v ∧ z ≠ w := by
          by_contra hall; push Not at hall
          have hsub : (Finset.univ : Finset W) ⊆ {v, w} := fun x _ ↦ by
            by_cases h1 : x = v
            · simp [h1]
            · simp [hall x h1]
          have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
          rw [Finset.card_univ] at this; omega
        let p := (hnc_sub_raw.1.connected w' ⟨z, hz1⟩).some
        generalize hq : (⟨z, hz1⟩ : W') = q at p
        cases p with
        | nil => exact (hz2 (congrArg Subtype.val hq)).elim
        | cons h1 _ => exact ⟨_, h1⟩
      -- Embedding of darts of `Tsub` into darts of `T'`.
      let emb : TreeDart Tsub → TreeDart T' := fun e ↦ ⟨(e.1.1.1, e.1.2.1), e.2⟩
      have hemb_inj : Function.Injective emb := fun e₁ e₂ h ↦
        Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun d ↦ d.1.1) h))
          (Subtype.ext (congrArg (fun d ↦ d.1.2) h)))
      -- Predecessor `a` and successor `b` of `v` in `ccwNeighbors T' w`.
      let a := ccwPrev T' w v
      let b := ccwNext T' w v
      have ha_adj : T'.graph.Adj w a := ccwPrev_adj T' hvw.symm
      have hb_adj : T'.graph.Adj w b := ccwNext_adj T' hvw.symm
      have ha_ne : a ≠ v := by
        intro hEq
        obtain ⟨z, hz⟩ := hdeg_w
        have h1 : ccwNext T' w v = v := by
          have := ccwNext_prev T' hvw.symm
          rwa [show ccwPrev T' w v = a from rfl, hEq] at this
        have := (ccwNext_eq_iff hnc' hvw.symm hvw.symm).mp h1
        rcases this with ⟨hall, _⟩ | ⟨hne, _⟩
        · exact z.2 (hall z.1 hz)
        · exact hne rfl
      have hb_ne : b ≠ v := by
        intro hEq
        obtain ⟨z, hz⟩ := hdeg_w
        have := (ccwNext_eq_iff hnc' hvw.symm hvw.symm).mp hEq
        rcases this with ⟨hall, _⟩ | ⟨hne, _⟩
        · exact z.2 (hall z.1 hz)
        · exact hne rfl
      let d_aw : TreeDart Tsub := ⟨(⟨a, ha_ne⟩, w'), ha_adj.symm⟩
      let d_wb : TreeDart Tsub := ⟨(w', ⟨b, hb_ne⟩), hb_adj⟩
      let d_wv : TreeDart T' := ⟨(w, v), hvw.symm⟩
      let d_vw : TreeDart T' := ⟨(v, w), hvw⟩
      -- Check the 3 transitions around `v`:
      have hstep1 : nextDart T' (emb d_aw) = d_wv := by
        apply Subtype.ext; simp only [nextDart, Equiv.coe_fn_mk, emb, d_aw, d_wv, w']
        exact Prod.ext rfl (ccwNext_prev T' hvw.symm)
      have hstep2 : nextDart T' d_wv = d_vw := by
        apply Subtype.ext; simp only [nextDart, Equiv.coe_fn_mk, d_wv, d_vw]
        exact Prod.ext rfl ((ccwNext_eq_iff hnc' hvw hvw).mpr (Or.inl ⟨hdeg, rfl⟩))
      have hstep3 : nextDart T' d_vw = emb d_wb := Subtype.ext (Prod.ext rfl rfl)
      -- Check that `nextDart Tsub d_aw = d_wb`, and for every `e ≠ d_aw`, `nextDart T' (emb e) =
      -- emb (nextDart Tsub e)`.
      have hsub_aw : nextDart Tsub d_aw = d_wb := by
        apply Subtype.ext; simp only [nextDart, Equiv.coe_fn_mk, d_aw, d_wb]
        refine Prod.ext rfl (Subtype.ext ?_)
        change (ccwNext Tsub w' ⟨a, ha_ne⟩).1 = b
        have hccw := (ccwNext_eq_iff hnc_sub (v := w') (u := ⟨a, ha_ne⟩) (w := ⟨b, hb_ne⟩)
          ha_adj hb_adj).mpr
        have hres : ccwNext Tsub w' ⟨a, ha_ne⟩ = ⟨b, hb_ne⟩ := by
          apply hccw
          by_cases hab : a = b
          · refine Or.inl ⟨fun x hx ↦ ?_, Subtype.ext hab.symm⟩
            -- `w` has only `v` and `a` as neighbors!
            by_contra hne_x
            have hv_a := (ccwNext_eq_iff hnc' ha_adj hvw.symm).mp (ccwNext_prev T' hvw.symm)
            have hv_b := (ccwNext_eq_iff hnc' hvw.symm hb_adj).mp rfl
            rcases hv_a with ⟨_, hEq⟩ | ⟨_, hno1⟩
            · exact ha_ne hEq.symm
            · rcases hv_b with ⟨_, hEq⟩ | ⟨_, hno2⟩
              · exact hb_ne hEq
              · have h1 := hno1 x.1 hx
                have h2 := hno2 x.1 hx
                rw [← hab] at h2
                -- `x.1` is distinct from `a` and `v`, so its angle lies in either `(a, v)` or `(v,
                -- a)`!
                have hxa : dirAngle (T'.pos w) (T'.pos x.1) ≠ dirAngle (T'.pos w) (T'.pos a) :=
                  fun h ↦ hne_x (Subtype.ext (noncrossing_dirAngle_inj hnc' hx ha_adj h))
                have hxv : dirAngle (T'.pos w) (T'.pos x.1) ≠ dirAngle (T'.pos w) (T'.pos v) :=
                  fun h ↦ x.2 (noncrossing_dirAngle_inj hnc' hx hvw.symm h)
                have hav : dirAngle (T'.pos w) (T'.pos a) ≠ dirAngle (T'.pos w) (T'.pos v) :=
                  fun h ↦ ha_ne (noncrossing_dirAngle_inj hnc' ha_adj hvw.symm h)
                exact not_isCCWBetween_both hav hxa hxv h1 h2
          · refine Or.inr ⟨fun hEq ↦ hab (congrArg Subtype.val hEq).symm, fun x hx hbtw ↦ ?_⟩
            -- `x ≠ v` lies CCW between `a` and `b`, so it must lie in `(a, v)` or `(v, b)`!
            have hv_a := (ccwNext_eq_iff hnc' ha_adj hvw.symm).mp (ccwNext_prev T' hvw.symm)
            have hv_b := (ccwNext_eq_iff hnc' hvw.symm hb_adj).mp rfl
            rcases hv_a with ⟨_, hEq⟩ | ⟨_, hno1⟩
            · exact ha_ne hEq.symm
            · rcases hv_b with ⟨_, hEq⟩ | ⟨_, hno2⟩
              · exact hb_ne hEq
              · have hav : dirAngle (T'.pos w) (T'.pos a) ≠ dirAngle (T'.pos w) (T'.pos v) :=
                  fun h ↦ ha_ne (noncrossing_dirAngle_inj hnc' ha_adj hvw.symm h)
                have hvb : dirAngle (T'.pos w) (T'.pos v) ≠ dirAngle (T'.pos w) (T'.pos b) :=
                  fun h ↦ hb_ne (noncrossing_dirAngle_inj hnc' hvw.symm hb_adj h).symm
                have hxv : dirAngle (T'.pos w) (T'.pos x.1) ≠ dirAngle (T'.pos w) (T'.pos v) :=
                  fun h ↦ x.2 (noncrossing_dirAngle_inj hnc' hx hvw.symm h)
                exact isCCWBetween_split hav hvb hxv hbtw (hno1 b hb_adj) (hno2 a ha_adj)
                  (hno1 x.1 hx) (hno2 x.1 hx)
        exact congrArg Subtype.val hres
      have hsub_other : ∀ e : TreeDart Tsub, e ≠ d_aw →
          nextDart T' (emb e) = emb (nextDart Tsub e) := by
        intro e hne_e
        apply Subtype.ext; simp only [nextDart, Equiv.coe_fn_mk, emb]
        refine Prod.ext rfl ?_
        symm
        have hnext_t' : T'.graph.Adj e.1.2.1 (ccwNext T' e.1.2.1 e.1.1.1) :=
          ccwNext_adj T' e.2.symm
        have hnext_ne_v : ccwNext T' e.1.2.1 e.1.1.1 ≠ v := by
          intro hEq
          have hw_eq : e.1.2.1 = w := hdeg e.1.2.1 (hEq ▸ hnext_t').symm
          have ha_eq : e.1.1.1 = a := by
            have hpn : ccwPrev T' e.1.2.1 (ccwNext T' e.1.2.1 e.1.1.1) = e.1.1.1 :=
              ccwPrev_next T' e.2.symm
            rw [hEq, hw_eq] at hpn; exact hpn.symm
          exact hne_e (Subtype.ext (Prod.ext (Subtype.ext ha_eq) (Subtype.ext hw_eq)))
        have hchar_t' := (ccwNext_eq_iff hnc' e.2.symm hnext_t').mp rfl
        have hchar_sub := (ccwNext_eq_iff hnc_sub (v := e.1.2) (u := e.1.1)
          (w := ⟨ccwNext T' e.1.2.1 e.1.1.1, hnext_ne_v⟩) e.2.symm hnext_t').mpr
        have hres : ccwNext Tsub e.1.2 e.1.1 = ⟨ccwNext T' e.1.2.1 e.1.1.1, hnext_ne_v⟩ := by
          apply hchar_sub
          rcases hchar_t' with ⟨hall, hEq⟩ | ⟨hne', hno⟩
          · exact Or.inl ⟨fun x hx ↦ Subtype.ext (hall x.1 hx), Subtype.ext hEq⟩
          · exact Or.inr ⟨fun hEq ↦ hne' (congrArg Subtype.val hEq), fun x hx ↦ hno x.1 hx⟩
        exact congrArg Subtype.val hres
      -- Any reachability in `Tsub` lifts to reachability in `T'` (each `d_aw → d_wb` step becomes 3
      -- steps)!
      have hreach_emb : ∀ e₁ e₂ : TreeDart Tsub, ∃ k : ℕ, (nextDart T')^[k] (emb e₁) = emb e₂ := by
        intro e₁ e₂
        obtain ⟨m, hm⟩ := ih (n - 1) (by omega) Tsub hcard_sub hnc_sub e₁ e₂
        induction m generalizing e₁ with
        | zero => exact ⟨0, by simpa using congrArg emb hm⟩
        | succ m' ihm =>
          rw [Function.iterate_succ_apply] at hm
          obtain ⟨k, hk⟩ := ihm (nextDart Tsub e₁) hm
          by_cases he : e₁ = d_aw
          · subst he
            refine ⟨k + 3, ?_⟩
            rw [Function.iterate_add_apply, Function.iterate_succ_apply,
              Function.iterate_succ_apply, Function.iterate_one, hstep1, hstep2, hstep3,
              ← hsub_aw, hk]
          · refine ⟨k + 1, ?_⟩
            rw [Function.iterate_add_apply, Function.iterate_one, hsub_other e₁ he, hk]
      -- Every dart of `T'` is either `emb e`, `d_wv`, or `d_vw` — all reachable from/to `emb d_aw`!
      have hto_aw : ∀ d : TreeDart T', ∃ k : ℕ, (nextDart T')^[k] d = emb d_aw := by
        intro d
        by_cases h1 : d = d_wv
        · subst h1
          obtain ⟨k, hk⟩ := hreach_emb d_wb d_aw
          exact ⟨k + 2, by rw [Function.iterate_add_apply, Function.iterate_succ_apply,
            Function.iterate_one, hstep2, hstep3, hk]⟩
        · by_cases h2' : d = d_vw
          · subst h2'
            obtain ⟨k, hk⟩ := hreach_emb d_wb d_aw
            exact ⟨k + 1, by rw [Function.iterate_add_apply, Function.iterate_one, hstep3, hk]⟩
          · have hne1 : d.1.1 ≠ v := fun hEq ↦ h2' (Subtype.ext (Prod.ext hEq (hdeg _ (hEq ▸ d.2))))
            have hne2 : d.1.2 ≠ v :=
              fun hEq ↦ h1 (Subtype.ext (Prod.ext (hdeg _ (hEq ▸ d.2.symm)) hEq))
            exact hreach_emb ⟨(⟨d.1.1, hne1⟩, ⟨d.1.2, hne2⟩), d.2⟩ d_aw
      have hfrom_aw : ∀ d : TreeDart T', ∃ k : ℕ, (nextDart T')^[k] (emb d_aw) = d := by
        intro d
        by_cases h1 : d = d_wv
        · subst h1; exact ⟨1, by simpa using hstep1⟩
        · by_cases h2' : d = d_vw
          · subst h2'; exact ⟨2, by rw [Function.iterate_succ_apply, Function.iterate_one, hstep1,
            hstep2]⟩
          · have hne1 : d.1.1 ≠ v := fun hEq ↦ h2' (Subtype.ext (Prod.ext hEq (hdeg _ (hEq ▸ d.2))))
            have hne2 : d.1.2 ≠ v :=
              fun hEq ↦ h1 (Subtype.ext (Prod.ext (hdeg _ (hEq ▸ d.2.symm)) hEq))
            exact hreach_emb d_aw ⟨(⟨d.1.1, hne1⟩, ⟨d.1.2, hne2⟩), d.2⟩
      obtain ⟨k₁, hk₁⟩ := hto_aw d₁
      obtain ⟨k₂, hk₂⟩ := hfrom_aw d₂
      exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂]⟩

end TreeEulerTour

end Papers.arxiv_2303_04350
