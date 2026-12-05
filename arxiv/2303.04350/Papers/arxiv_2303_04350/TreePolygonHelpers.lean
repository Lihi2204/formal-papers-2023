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

public import Papers.arxiv_2303_04350.TreeCornerCount

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Corner-Tour Chains, Open Angular Wedges, and Miter Geometry (`arXiv:2303.04350`, Section 4)

This module supplies the geometric and combinatorial helper API used by `TreePolygon.lean` to
construct the simple enclosing offset polygon of **Lemma 3** (`\label{tree-polygon-lemma}`,
`main.tex:446-449`):

* `eulerTourEquiv`: bijection `Fin N ≃ TreeDart T` indexing the single Euler-tour cycle.
* `CornerTour`: cyclic sequence of corner darts `d_0, …, d_{m-1}`, straight-chain lengths,
  directions, and segment decompositions.
* `not_both_adjacent_leafToLeaf`: in a minimal partition with `2 ≤ s` segments, no leaf vertex can
  be incident to two leaf-to-leaf chains.
* `OpenWedge`, `openWedge_disjoint_of_ccwNext`, `mem_openWedge_of_cross2_in`,
  `mem_openWedge_of_cross2_out`: open CCW angular sectors around non-leaf vertices and their
  cross-product criteria.
* `miterVec` and its inner-product, cross-product, norm, and rightmost-vertex `x`-sign formulas.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-! ### Miter Vector and Ray-Separation Algebra -/

section MiterAlgebra

/-- Unified algebraic miter offset vector at a non-leaf corner with incoming ray `d_in` (pointing
from the vertex back along the incoming edge) and outgoing ray `d_out` (pointing forward along the
outgoing edge), at perpendicular offset distance `ε`. Works uniformly for convex, straight, and
reflex corners whenever `d_in ≠ d_out`. -/
noncomputable def miterVec (d_in d_out : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (ε / (1 - inner ℝ d_in d_out)) • (rot90 d_in - rot90 d_out)

/-- Coordinate `0` formula for `miterVec`. -/
theorem miterVec_zero (d_in d_out : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    miterVec d_in d_out ε 0 = (ε / (1 - inner ℝ d_in d_out)) * (d_out 1 - d_in 1) := by
  simp only [miterVec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, rot90_zero]
  ring

/-- For distinct unit vectors `d_in ≠ d_out`, `inner ℝ d_in d_out < 1`. -/
theorem inner_lt_one_of_norm_one_ne {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) : inner ℝ u v < 1 := by
  have hpos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hexp : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  rw [hu, hv] at hexp; linarith

/-- For unit vectors `u, v`, `-1 ≤ inner ℝ u v`. -/
theorem neg_one_le_inner_of_norm_one {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ inner ℝ u v := by
  have hnn : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  have hexp : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_add_sq_real u v
  rw [hu, hv] at hexp; linarith

/-- Perpendicular height of `miterVec d_in d_out ε` along the incoming right normal `rot90 d_in`. -/
theorem inner_miterVec_in {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (hout : ‖d_out‖ = 1) (hne : d_in ≠ d_out) (ε : ℝ) :
    inner ℝ (miterVec d_in d_out ε) (rot90 d_in) = ε := by
  have hden : 1 - inner ℝ d_in d_out ≠ 0 :=
    (sub_pos.mpr (inner_lt_one_of_norm_one_ne hin hout hne)).ne'
  rw [miterVec, real_inner_smul_left, inner_sub_left, inner_rot90_rot90, inner_rot90_rot90,
    real_inner_self_eq_norm_sq, hin, one_pow, real_inner_comm d_in d_out, div_mul_cancel₀ _ hden]

/-- Perpendicular height of `miterVec d_in d_out ε` along the outgoing right normal
`-rot90 d_out`. -/
theorem inner_miterVec_out {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (hout : ‖d_out‖ = 1) (hne : d_in ≠ d_out) (ε : ℝ) :
    inner ℝ (miterVec d_in d_out ε) (-rot90 d_out) = ε := by
  have hden : 1 - inner ℝ d_in d_out ≠ 0 :=
    (sub_pos.mpr (inner_lt_one_of_norm_one_ne hin hout hne)).ne'
  rw [miterVec, real_inner_smul_left, inner_neg_right, inner_sub_left, inner_rot90_rot90,
    inner_rot90_rot90, real_inner_self_eq_norm_sq, hout, one_pow]
  have hsub : -(inner ℝ d_in d_out - 1) = 1 - inner ℝ d_in d_out := by ring
  rw [hsub, div_mul_cancel₀ _ hden]

/-- `cross2 d_in (miterVec d_in d_out ε) = ε`. -/
theorem cross2_in_miterVec {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (hout : ‖d_out‖ = 1) (hne : d_in ≠ d_out) (ε : ℝ) :
    cross2 d_in (miterVec d_in d_out ε) = ε := by
  rw [← inner_rot90_left, real_inner_comm]; exact inner_miterVec_in hin hout hne ε

/-- `cross2 (miterVec d_in d_out ε) d_out = ε`. -/
theorem cross2_miterVec_out {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (hout : ‖d_out‖ = 1) (hne : d_in ≠ d_out) (ε : ℝ) :
    cross2 (miterVec d_in d_out ε) d_out = ε := by
  have h1 : cross2 (miterVec d_in d_out ε) d_out =
      inner ℝ (miterVec d_in d_out ε) (-rot90 d_out) := by
    rw [inner_neg_right, inner_rot90_right, neg_neg]
  rw [h1]; exact inner_miterVec_out hin hout hne ε

/-- Norm upper bound on `miterVec d_in d_out ε`. -/
theorem norm_miterVec_le {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (hout : ‖d_out‖ = 1) (hne : d_in ≠ d_out) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖miterVec d_in d_out ε‖ ≤ (2 / (1 - inner ℝ d_in d_out)) * ε := by
  have hden : 0 < 1 - inner ℝ d_in d_out :=
    sub_pos.mpr (inner_lt_one_of_norm_one_ne hin hout hne)
  rw [miterVec, norm_smul, Real.norm_of_nonneg (div_nonneg hε hden.le)]
  have htri : ‖rot90 d_in - rot90 d_out‖ ≤ 2 := by
    have := norm_sub_le (rot90 d_in) (rot90 d_out); rw [norm_rot90, norm_rot90, hin, hout] at this
    linarith
  exact (mul_le_mul_of_nonneg_left htri (div_nonneg hε hden.le)).trans_eq (by ring)

/-- Exact quantitative ray-separation inequality: if a point `z` lies within distance `r` of two
rays `v + t₁ • u₁` (`t₁ ≥ 0`) and `v + t₂ • u₂` (`t₂ ≥ 0`) with distinct unit directions `u₁ ≠ u₂`,
then `‖z - v‖ ≤ (1 + 2 * √(2 / (1 - inner ℝ u₁ u₂))) * r`. -/
theorem norm_sub_le_of_close_two_rays {v z u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ ≠ u₂)
    {t₁ t₂ r : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hr : 0 ≤ r)
    (h₁ : ‖z - (v + t₁ • u₁)‖ ≤ r) (h₂ : ‖z - (v + t₂ • u₂)‖ ≤ r) :
    ‖z - v‖ ≤ (1 + 2 * Real.sqrt (2 / (1 - inner ℝ u₁ u₂))) * r := by
  set c := inner ℝ u₁ u₂
  have hc_lt : c < 1 := inner_lt_one_of_norm_one_ne hu₁ hu₂ hne
  have hc_ge : -1 ≤ c := neg_one_le_inner_of_norm_one hu₁ hu₂
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  have hdiff : ‖t₁ • u₁ - t₂ • u₂‖ ≤ 2 * r := by
    rw [show t₁ • u₁ - t₂ • u₂ = (z - (v + t₂ • u₂)) - (z - (v + t₁ • u₁)) by abel]
    linarith [norm_sub_le (z - (v + t₂ • u₂)) (z - (v + t₁ • u₁))]
  have hsq : ((1 - c) / 2) * (t₁ + t₂) ^ 2 ≤ (2 * r) ^ 2 := by
    have hnorm_sq : ‖t₁ • u₁ - t₂ • u₂‖ ^ 2 = t₁ ^ 2 + t₂ ^ 2 - 2 * c * t₁ * t₂ := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, hu₁, hu₂, mul_one, mul_one,
        Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂, real_inner_smul_left,
        real_inner_smul_right]; ring
    have hnn : 0 ≤ ((1 + c) / 2) * (t₁ - t₂) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hle_sq := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    nlinarith [hnorm_sq, hnn, hle_sq]
  have ht_sum : t₁ + t₂ ≤ 2 * Real.sqrt (2 / (1 - c)) * r := by
    have hsq2 : (t₁ + t₂) ^ 2 ≤ (2 * Real.sqrt (2 / (1 - c)) * r) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) h1c_pos.le)]
      have hmul : (t₁ + t₂) ^ 2 ≤ (2 / (1 - c)) * (2 * r) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1c_pos]; linarith
      linarith
    have hnn_r : 0 ≤ 2 * Real.sqrt (2 / (1 - c)) * r :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hr
    nlinarith [sq_nonneg (t₁ + t₂ - 2 * Real.sqrt (2 / (1 - c)) * r),
      sq_nonneg (t₁ + t₂ + 2 * Real.sqrt (2 / (1 - c)) * r)]
  have htri : ‖z - v‖ ≤ t₁ + r := by
    rw [show z - v = (z - (v + t₁ • u₁)) + t₁ • u₁ by abel]
    have hadd := norm_add_le (z - (v + t₁ • u₁)) (t₁ • u₁)
    rw [norm_smul, Real.norm_of_nonneg ht₁, hu₁, mul_one] at hadd; linarith
  linarith

end MiterAlgebra

/-! ### Open Angular Wedges and Cross-Product Criteria -/

section OpenWedges

/-- Open counterclockwise angular wedge centered at `v` strictly between unit directions `d_in`
and `d_out`. -/
def OpenWedge (v d_in d_out : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { z | z ≠ v ∧ IsCCWBetween (Complex.arg (planeToComplex d_in))
    (Complex.arg (planeToComplex d_out)) (dirAngle v z) }

/-- Characterization of `OpenWedge`. -/
theorem mem_openWedge_iff (v d_in d_out z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ OpenWedge v d_in d_out ↔
      z ≠ v ∧ IsCCWBetween (Complex.arg (planeToComplex d_in))
        (Complex.arg (planeToComplex d_out)) (dirAngle v z) := by rfl

private lemma sin_sub_pos_iff_ccw {α β : ℝ} (hα1 : -π < α) (hα2 : α ≤ π)
    (hβ1 : -π < β) (hβ2 : β ≤ π) :
    0 < Real.sin (β - α) ↔
      (α < β ∧ β - α < π) ∨ (β < α ∧ β - α < -π) := by
  constructor
  · intro hsin
    by_contra hnot
    push Not at hnot
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · have hge : π ≤ β - α := hnot.1 hlt
      rcases eq_or_lt_of_le hge with hEq | hgt_pi
      · rw [← hEq, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin
      · have hneg : Real.sin (β - α) < 0 := by
          have : Real.sin (β - α) = -Real.sin (β - α - π) := by
            rw [Real.sin_sub_pi, neg_neg]
          rw [this]
          linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < β - α - π)
            (by linarith : β - α - π < π)]
        linarith
    · rw [sub_self, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
    · have hge : -π ≤ β - α := hnot.2 hgt
      rcases eq_or_lt_of_le hge with hEq | hgt_npi
      · rw [← hEq, Real.sin_neg, Real.sin_pi, neg_zero] at hsin; exact lt_irrefl 0 hsin
      · have hneg : Real.sin (β - α) < 0 := by
          have : Real.sin (β - α) = -Real.sin (α - β) := by rw [← Real.sin_neg]; ring_nf
          rw [this]
          linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α - β)
            (by linarith : α - β < π)]
        linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
    · have : Real.sin (β - α) = Real.sin (β - α + 2 * π) := (Real.sin_add_two_pi _).symm
      rw [this]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma sin_sub_neg_iff_ccw {α β : ℝ} (hα1 : -π < α) (hα2 : α ≤ π)
    (hβ1 : -π < β) (hβ2 : β ≤ π) :
    Real.sin (β - α) < 0 ↔
      (β < α ∧ α - β < π) ∨ (α < β ∧ π < β - α) := by
  have hneg : Real.sin (β - α) < 0 ↔ 0 < Real.sin (α - β) := by
    have : Real.sin (α - β) = -Real.sin (β - α) := by rw [← Real.sin_neg]; ring_nf
    rw [this]; constructor <;> intro h <;> linarith
  rw [hneg, sin_sub_pos_iff_ccw hβ1 hβ2 hα1 hα2]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by linarith⟩

private lemma dirAngle_zero_unit {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    dirAngle 0 u = Complex.arg (planeToComplex u) := by
  have hu0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ u := fun h ↦ by
    rw [← h, norm_zero] at hu; norm_num at hu
  have h1 : unitDir 0 u = u := by rw [unitDir_eq, sub_zero, hu, inv_one, one_smul]
  rw [dirAngle_eq_arg_unitDir hu0, h1]

private lemma cross2_unit_eq_sin_arg_sub {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    cross2 u v = Real.sin (Complex.arg (planeToComplex v) - Complex.arg (planeToComplex u)) := by
  have h1 : u = unitDir 0 u := by rw [unitDir_eq, sub_zero, hu, inv_one, one_smul]
  have h2 : v = unitDir 0 v := by rw [unitDir_eq, sub_zero, hv, inv_one, one_smul]
  have hu0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ u := fun h ↦ by
    rw [← h, norm_zero] at hu; norm_num at hu
  have hv0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ v := fun h ↦ by
    rw [← h, norm_zero] at hv; norm_num at hv
  conv_lhs => rw [h1, h2]
  rw [cross2_unitDir_eq_sin_sub hu0 hv0, dirAngle_zero_unit hu, dirAngle_zero_unit hv]

/-- Cross-product criterion for `OpenWedge` (incoming-ray form): for unit directions `d_in ≠ d_out`,
if `0 < cross2 d_in (z - v)` and (whenever the corner is convex, i.e., `0 < cross2 d_in d_out`)
`0 < cross2 (z - v) d_out`, then `z ∈ OpenWedge v d_in d_out`. -/
theorem mem_openWedge_of_cross2_in {v z d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (hout : ‖d_out‖ = 1) (hne : d_in ≠ d_out)
    (h1 : 0 < cross2 d_in (z - v))
    (hconv : 0 < cross2 d_in d_out → 0 < cross2 (z - v) d_out) :
    z ∈ OpenWedge v d_in d_out := by
  have hzv_ne : z ≠ v := by
    intro h; subst h; rw [sub_self, cross2_eq] at h1; simp at h1
  refine ⟨hzv_ne, ?_⟩
  set u := unitDir v z
  have hu : ‖u‖ = 1 := norm_unitDir hzv_ne.symm
  have hpos_n : 0 < ‖z - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzv_ne)
  have h1' : 0 < cross2 d_in u := by
    have hsub := sub_eq_norm_smul_unitDir v z
    have hcr : cross2 d_in (z - v) = ‖z - v‖ * cross2 d_in u := by
      conv_lhs => rw [hsub]
      rw [cross2_eq, cross2_eq]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hcr] at h1
    exact (mul_pos_iff_of_pos_left hpos_n).mp h1
  set α := Complex.arg (planeToComplex d_in)
  set β := Complex.arg (planeToComplex d_out)
  set γ := dirAngle v z
  have hγ_eq : γ = Complex.arg (planeToComplex u) := dirAngle_eq_arg_unitDir hzv_ne.symm
  have hα1 : -π < α := Complex.neg_pi_lt_arg _
  have hα2 : α ≤ π := Complex.arg_le_pi _
  have hβ1 : -π < β := Complex.neg_pi_lt_arg _
  have hβ2 : β ≤ π := Complex.arg_le_pi _
  have hγ1 : -π < γ := neg_pi_lt_dirAngle v z
  have hγ2 : γ ≤ π := dirAngle_le_pi v z
  have hsin1 : 0 < Real.sin (γ - α) := by
    rw [hγ_eq, ← cross2_unit_eq_sin_arg_sub hin hu]; exact h1'
  have hαγ := (sin_sub_pos_iff_ccw hα1 hα2 hγ1 hγ2).mp hsin1
  rw [isCCWBetween_iff]
  rcases lt_trichotomy (cross2 d_in d_out) 0 with hrefl | hstr | hcv
  · -- Reflex corner (`cross2 d_in d_out < 0`): `sin (β - α) < 0`.
    have hsin_ab : Real.sin (β - α) < 0 := by
      rw [← cross2_unit_eq_sin_arg_sub hin hout]; exact hrefl
    have hαβ := (sin_sub_neg_iff_ccw hα1 hα2 hβ1 hβ2).mp hsin_ab
    rcases hαβ with ⟨hba, hab_pi⟩ | ⟨hab, hpi_ba⟩
    · refine Or.inr ⟨hba, ?_⟩
      rcases hαγ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl h1'
      · exact Or.inr (by linarith)
    · refine Or.inl ⟨hab, ?_, ?_⟩
      · rcases hαγ with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact h1'
        · linarith
      · rcases hαγ with ⟨_, h2'⟩ | ⟨_, h2'⟩
        · linarith
        · linarith
  · -- Straight corner (`cross2 d_in d_out = 0`, `d_in ≠ d_out` ⇒ `d_out = -d_in`).
    have hdin0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_in := fun h ↦ by
      rw [← h, norm_zero] at hin; norm_num at hin
    have hdout0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_out := fun h ↦ by
      rw [← h, norm_zero] at hout; norm_num at hout
    have hneg : d_out = -d_in := by
      have h1u : unitDir 0 d_in = d_in := by rw [unitDir_eq, sub_zero, hin, inv_one, one_smul]
      have h2u : unitDir 0 d_out = d_out := by rw [unitDir_eq, sub_zero, hout, inv_one, one_smul]
      rw [← h1u, ← h2u] at hstr
      rcases (cross2_unitDir_eq_zero_iff hdin0 hdout0).mp hstr with hEq | hOpp
      · rw [h1u, h2u] at hEq; exact (hne hEq.symm).elim
      · rw [h1u, h2u] at hOpp; exact hOpp
    have h2 : IsCCWBetween (dirAngle 0 d_in) (dirAngle 0 d_out) (dirAngle 0 u) := by
      rw [isCCWBetween_neg_iff hdin0 (fun h ↦ by rw [← h, norm_zero] at hu; norm_num at hu) hdout0]
      · simpa [unitDir_eq, sub_zero, hin, hu] using h1'
      · simpa [unitDir_eq, sub_zero, hin, hout] using hneg
    have hda_in : dirAngle 0 d_in = α := dirAngle_zero_unit hin
    have hda_out : dirAngle 0 d_out = β := dirAngle_zero_unit hout
    have hda_u : dirAngle 0 u = γ := (dirAngle_zero_unit hu).trans hγ_eq.symm
    rw [hda_in, hda_out, hda_u, isCCWBetween_iff] at h2
    exact h2
  · -- Convex corner (`0 < cross2 d_in d_out`): both `sin (γ - α) > 0` and `sin (β - γ) > 0`.
    have h2' : 0 < cross2 u d_out := by
      have h2 := hconv hcv
      have hsub := sub_eq_norm_smul_unitDir v z
      have hcr : cross2 (z - v) d_out = ‖z - v‖ * cross2 u d_out := by
        conv_lhs => rw [hsub]
        rw [cross2_eq, cross2_eq]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcr] at h2
      exact (mul_pos_iff_of_pos_left hpos_n).mp h2
    have hsin_ab : 0 < Real.sin (β - α) := by
      rw [← cross2_unit_eq_sin_arg_sub hin hout]; exact hcv
    have hsin2 : 0 < Real.sin (β - γ) := by
      rw [hγ_eq, ← cross2_unit_eq_sin_arg_sub hu hout]; exact h2'
    have hαβ := (sin_sub_pos_iff_ccw hα1 hα2 hβ1 hβ2).mp hsin_ab
    have hγβ := (sin_sub_pos_iff_ccw hγ1 hγ2 hβ1 hβ2).mp hsin2
    rcases hαβ with ⟨hab, hba_pi⟩ | ⟨hba, hba_npi⟩
    · refine Or.inl ⟨hab, ?_, ?_⟩
      · rcases hαγ with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact h1'
        · rcases hγβ with ⟨_, h4'⟩ | ⟨_, h4'⟩ <;> linarith
      · rcases hγβ with ⟨h3', _⟩ | ⟨_, h4'⟩
        · exact h3'
        · rcases hαγ with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> linarith
    · refine Or.inr ⟨hba, ?_⟩
      rcases hαγ with ⟨h1', _⟩ | ⟨h1', h2'⟩
      · exact Or.inl h1'
      · rcases hγβ with ⟨h3', _⟩ | ⟨_, h4'⟩
        · exact Or.inr h3'
        · linarith

/-- Cross-product criterion for `OpenWedge` (outgoing-ray form): for unit directions `d_in ≠ d_out`,
if `0 < cross2 (z - v) d_out` and (whenever `0 < cross2 d_in d_out`) `0 < cross2 d_in (z - v)`,
then `z ∈ OpenWedge v d_in d_out`. -/
theorem mem_openWedge_of_cross2_out {v z d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (hout : ‖d_out‖ = 1) (hne : d_in ≠ d_out)
    (h2 : 0 < cross2 (z - v) d_out)
    (hconv : 0 < cross2 d_in d_out → 0 < cross2 d_in (z - v)) :
    z ∈ OpenWedge v d_in d_out := by
  have hzv_ne : z ≠ v := by
    intro h; subst h; rw [sub_self, cross2_eq] at h2; simp at h2
  rcases lt_trichotomy (cross2 d_in d_out) 0 with hrefl | hstr | hcv
  · -- Reflex corner (`cross2 d_in d_out < 0`): `sin (β - γ) > 0` suffices!
    refine ⟨hzv_ne, ?_⟩
    set u := unitDir v z
    have hu : ‖u‖ = 1 := norm_unitDir hzv_ne.symm
    have hpos_n : 0 < ‖z - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzv_ne)
    have h2' : 0 < cross2 u d_out := by
      have hsub := sub_eq_norm_smul_unitDir v z
      have hcr : cross2 (z - v) d_out = ‖z - v‖ * cross2 u d_out := by
        conv_lhs => rw [hsub]
        rw [cross2_eq, cross2_eq]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcr] at h2
      exact (mul_pos_iff_of_pos_left hpos_n).mp h2
    set α := Complex.arg (planeToComplex d_in)
    set β := Complex.arg (planeToComplex d_out)
    set γ := dirAngle v z
    have hγ_eq : γ = Complex.arg (planeToComplex u) := dirAngle_eq_arg_unitDir hzv_ne.symm
    have hα1 : -π < α := Complex.neg_pi_lt_arg _
    have hα2 : α ≤ π := Complex.arg_le_pi _
    have hβ1 : -π < β := Complex.neg_pi_lt_arg _
    have hβ2 : β ≤ π := Complex.arg_le_pi _
    have hγ1 : -π < γ := neg_pi_lt_dirAngle v z
    have hγ2 : γ ≤ π := dirAngle_le_pi v z
    have hsin_ab : Real.sin (β - α) < 0 := by
      rw [← cross2_unit_eq_sin_arg_sub hin hout]; exact hrefl
    have hsin2 : 0 < Real.sin (β - γ) := by
      rw [hγ_eq, ← cross2_unit_eq_sin_arg_sub hu hout]; exact h2'
    have hαβ := (sin_sub_neg_iff_ccw hα1 hα2 hβ1 hβ2).mp hsin_ab
    have hγβ := (sin_sub_pos_iff_ccw hγ1 hγ2 hβ1 hβ2).mp hsin2
    rw [isCCWBetween_iff]
    rcases hαβ with ⟨hba, hab_pi⟩ | ⟨hab, hpi_ba⟩
    · refine Or.inr ⟨hba, ?_⟩
      rcases hγβ with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact Or.inr h1'
      · exact Or.inl (by linarith)
    · refine Or.inl ⟨hab, ?_, ?_⟩
      · rcases hγβ with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> linarith
      · rcases hγβ with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact h1'
        · linarith
  · -- Straight corner: `d_out = -d_in`, so `cross2 d_in (z - v) = cross2 (z - v) d_out > 0`.
    have hdin0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_in := fun h ↦ by
      rw [← h, norm_zero] at hin; norm_num at hin
    have hdout0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_out := fun h ↦ by
      rw [← h, norm_zero] at hout; norm_num at hout
    have hneg : d_out = -d_in := by
      have h1u : unitDir 0 d_in = d_in := by rw [unitDir_eq, sub_zero, hin, inv_one, one_smul]
      have h2u : unitDir 0 d_out = d_out := by rw [unitDir_eq, sub_zero, hout, inv_one, one_smul]
      rw [← h1u, ← h2u] at hstr
      rcases (cross2_unitDir_eq_zero_iff hdin0 hdout0).mp hstr with hEq | hOpp
      · rw [h1u, h2u] at hEq; exact (hne hEq.symm).elim
      · rw [h1u, h2u] at hOpp; exact hOpp
    have h1 : 0 < cross2 d_in (z - v) := by
      rw [hneg, cross2_eq] at h2
      rw [cross2_eq]; simp only [PiLp.neg_apply] at h2; linarith
    exact mem_openWedge_of_cross2_in hin hout hne h1 (fun h ↦ (hstr ▸ h).false.elim)
  · exact mem_openWedge_of_cross2_in hin hout hne (hconv hcv) (fun _ ↦ h2)

/-- Disjointness of two CCW open intervals `(α₁, β₁)` and `(α₂, β₂)` when neither interval contains
the other's endpoints and `α₁ ≠ α₂`, `α₁ ≠ β₁`, `α₂ ≠ β₂`. -/
theorem not_isCCWBetween_inter_of_nonoverlap {α₁ β₁ α₂ β₂ γ : ℝ}
    (h12 : α₁ ≠ α₂) (_h1 : α₁ ≠ β₁) (_h2 : α₂ ≠ β₂)
    (hno1_a : ¬ IsCCWBetween α₁ β₁ α₂) (hno1_b : ¬ IsCCWBetween α₁ β₁ β₂)
    (hno2_a : ¬ IsCCWBetween α₂ β₂ α₁) (hno2_b : ¬ IsCCWBetween α₂ β₂ β₁)
    (hg1 : IsCCWBetween α₁ β₁ γ) (hg2 : IsCCWBetween α₂ β₂ γ) : False := by
  rw [isCCWBetween_iff] at hno1_a hno1_b hno2_a hno2_b hg1 hg2
  rcases hg1 with ⟨hab1, hga1, hgb1⟩ | ⟨hba1, hg1'⟩ <;>
  rcases hg2 with ⟨hab2, hga2, hgb2⟩ | ⟨hba2, hg2'⟩
  · rcases lt_or_gt_of_ne h12 with hlt | hgt
    · exact hno1_a (Or.inl ⟨hab1, hlt, by linarith⟩)
    · exact hno2_a (Or.inl ⟨hab2, hgt, by linarith⟩)
  · rcases hg2' with hga2 | hgb2
    · exact hno1_a (Or.inl ⟨hab1, by
        rcases lt_or_gt_of_ne h12 with h | h
        · exact h
        · exact (hno2_b (Or.inr ⟨hba2, Or.inl (by linarith)⟩)).elim,
        by linarith⟩)
    · exact hno2_a (Or.inr ⟨hba2, Or.inr (hga1.trans hgb2)⟩)
  · rcases hg1' with hga1 | hgb1
    · exact hno2_a (Or.inl ⟨hab2, by
        rcases lt_or_gt_of_ne h12.symm with h | h
        · exact h
        · exact (hno1_b (Or.inr ⟨hba1, Or.inl (by linarith)⟩)).elim,
        by linarith⟩)
    · exact hno1_a (Or.inr ⟨hba1, Or.inr (hga2.trans hgb1)⟩)
  · rcases lt_or_gt_of_ne h12 with hlt | hgt
    · exact hno1_a (Or.inr ⟨hba1, Or.inl hlt⟩)
    · exact hno2_a (Or.inr ⟨hba2, Or.inl hgt⟩)

/-- Distinct consecutive CCW angular sectors around a non-leaf vertex `v` of a noncrossing tree are
pairwise disjoint! -/
theorem openWedge_disjoint_of_ccwNext {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) {v u₁ u₂ : V}
    (hu₁ : T.graph.Adj v u₁) (hu₂ : T.graph.Adj v u₂) (hne : u₁ ≠ u₂) :
    Disjoint
      (OpenWedge (T.pos v) (unitDir (T.pos v) (T.pos u₁))
        (unitDir (T.pos v) (T.pos (ccwNext T v u₁))))
      (OpenWedge (T.pos v) (unitDir (T.pos v) (T.pos u₂))
        (unitDir (T.pos v) (T.pos (ccwNext T v u₂)))) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set w₁ := ccwNext T v u₁
  set w₂ := ccwNext T v u₂
  have hw₁ : T.graph.Adj v w₁ := ccwNext_adj T hu₁
  have hw₂ : T.graph.Adj v w₂ := ccwNext_adj T hu₂
  have hchar1 := (ccwNext_eq_iff hnc hu₁ hw₁).mp rfl
  have hchar2 := (ccwNext_eq_iff hnc hu₂ hw₂).mp rfl
  rcases hchar1 with ⟨hall, _⟩ | ⟨hw1_ne, hno1⟩
  · exact hne (hall u₂ hu₂).symm
  · rcases hchar2 with ⟨hall, _⟩ | ⟨hw2_ne, hno2⟩
    · exact hne (hall u₁ hu₁)
    · have hda_u1 : Complex.arg (planeToComplex (unitDir (T.pos v) (T.pos u₁))) =
          dirAngle (T.pos v) (T.pos u₁) :=
        (dirAngle_eq_arg_unitDir (fun h ↦ hu₁.ne (hnc_raw.2.1 h))).symm
      have hda_w1 : Complex.arg (planeToComplex (unitDir (T.pos v) (T.pos w₁))) =
          dirAngle (T.pos v) (T.pos w₁) :=
        (dirAngle_eq_arg_unitDir (fun h ↦ hw₁.ne (hnc_raw.2.1 h))).symm
      have hda_u2 : Complex.arg (planeToComplex (unitDir (T.pos v) (T.pos u₂))) =
          dirAngle (T.pos v) (T.pos u₂) :=
        (dirAngle_eq_arg_unitDir (fun h ↦ hu₂.ne (hnc_raw.2.1 h))).symm
      have hda_w2 : Complex.arg (planeToComplex (unitDir (T.pos v) (T.pos w₂))) =
          dirAngle (T.pos v) (T.pos w₂) :=
        (dirAngle_eq_arg_unitDir (fun h ↦ hw₂.ne (hnc_raw.2.1 h))).symm
      rw [mem_openWedge_iff, hda_u1, hda_w1] at hz1
      rw [mem_openWedge_iff, hda_u2, hda_w2] at hz2
      exact not_isCCWBetween_inter_of_nonoverlap
        (fun h ↦ hne (noncrossing_dirAngle_inj hnc hu₁ hu₂ h))
        (fun h ↦ hw1_ne (noncrossing_dirAngle_inj hnc hu₁ hw₁ h).symm)
        (fun h ↦ hw2_ne (noncrossing_dirAngle_inj hnc hu₂ hw₂ h).symm)
        (hno1 u₂ hu₂) (hno1 w₂ hw₂) (hno2 u₁ hu₁) (hno2 w₁ hw₁) hz1.2 hz2.2

/-- Sign of `(miterVec d_in d_out ε) 0` at a rightmost vertex (where `d_in 0 < 0` and
`d_out 0 < 0`): positive iff the CCW sector `(arg d_in, arg d_out)` contains East (`0`), and
strictly negative otherwise! -/
theorem miterVec_zero_pos_iff_ccw_east {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (hout : ‖d_out‖ = 1) (hne : d_in ≠ d_out)
    (hin_x : d_in 0 < 0) (hout_x : d_out 0 < 0) {ε : ℝ} (hε : 0 < ε) :
    (0 < miterVec d_in d_out ε 0 ↔
      IsCCWBetween (Complex.arg (planeToComplex d_in)) (Complex.arg (planeToComplex d_out)) 0) ∧
    (miterVec d_in d_out ε 0 < 0 ↔
      ¬ IsCCWBetween (Complex.arg (planeToComplex d_in)) (Complex.arg (planeToComplex d_out)) 0)
        := by
  have hden : 0 < 1 - inner ℝ d_in d_out :=
    sub_pos.mpr (inner_lt_one_of_norm_one_ne hin hout hne)
  have hscale : 0 < ε / (1 - inner ℝ d_in d_out) := div_pos hε hden
  set α := Complex.arg (planeToComplex d_in)
  set β := Complex.arg (planeToComplex d_out)
  have hα_ne_β : α ≠ β := by
    intro hEq
    have hdin0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_in := fun h ↦ by
      rw [← h, norm_zero] at hin; norm_num at hin
    have hdout0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_out := fun h ↦ by
      rw [← h, norm_zero] at hout; norm_num at hout
    have h1 : unitDir 0 d_in = d_in := by rw [unitDir_eq, sub_zero, hin, inv_one, one_smul]
    have h2 : unitDir 0 d_out = d_out := by rw [unitDir_eq, sub_zero, hout, inv_one, one_smul]
    have := (unitDir_eq_iff_dirAngle_eq hdin0 hdout0).mpr
      ((dirAngle_zero_unit hin).trans (hEq.trans (dirAngle_zero_unit hout).symm))
    rw [h1, h2] at this; exact hne this
  have hcs_in : d_in 0 = Real.cos α ∧ d_in 1 = Real.sin α := by
    have hdin0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_in := fun h ↦ by
      rw [← h, norm_zero] at hin; norm_num at hin
    have h1 := unitDir_coords_eq_cos_sin hdin0
    rw [dirAngle_zero_unit hin] at h1
    simpa [unitDir_eq, sub_zero, hin] using h1
  have hcs_out : d_out 0 = Real.cos β ∧ d_out 1 = Real.sin β := by
    have hdout0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_out := fun h ↦ by
      rw [← h, norm_zero] at hout; norm_num at hout
    have h1 := unitDir_coords_eq_cos_sin hdout0
    rw [dirAngle_zero_unit hout] at h1
    simpa [unitDir_eq, sub_zero, hout] using h1
  have hα1 : -π < α := Complex.neg_pi_lt_arg _
  have hα2 : α ≤ π := Complex.arg_le_pi _
  have hβ1 : -π < β := Complex.neg_pi_lt_arg _
  have hβ2 : β ≤ π := Complex.arg_le_pi _
  have hα_band : α < -(π / 2) ∨ π / 2 < α := by
    by_contra hnot; push Not at hnot
    have hcos : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨hnot.1, hnot.2⟩
    linarith [hcs_in.1]
  have hβ_band : β < -(π / 2) ∨ π / 2 < β := by
    by_contra hnot; push Not at hnot
    have hcos : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨hnot.1, hnot.2⟩
    linarith [hcs_out.1]
  have hsin_strict : ∀ x y : ℝ, (-π < x ∧ x < -(π / 2)) → (-π < y ∧ y < -(π / 2)) →
      x < y → Real.sin y < Real.sin x := by
    intro x y hx hy hxy
    have h1 : Real.sin x = -Real.sin (x + π) := by rw [Real.sin_add_pi, neg_neg]
    have h2 : Real.sin y = -Real.sin (y + π) := by rw [Real.sin_add_pi, neg_neg]
    rw [h1, h2]
    have hlt := Real.strictMonoOn_sin (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith⟩)
      (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith⟩) (by linarith : x + π < y + π)
    linarith
  have hsin_strict2 : ∀ x y : ℝ, (π / 2 < x ∧ x ≤ π) → (π / 2 < y ∧ y ≤ π) →
      x < y → Real.sin y < Real.sin x := by
    intro x y hx hy hxy
    have h1 : Real.sin x = Real.sin (π - x) := (Real.sin_pi_sub x).symm
    have h2 : Real.sin y = Real.sin (π - y) := (Real.sin_pi_sub y).symm
    rw [h1, h2]
    exact Real.strictMonoOn_sin (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith⟩)
      (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith⟩) (by linarith : π - y < π - x)
  have hsin_neg : ∀ x : ℝ, (-π < x ∧ x < -(π / 2)) → Real.sin x < 0 := by
    intro x hx
    have : Real.sin x = -Real.sin (x + π) := by rw [Real.sin_add_pi, neg_neg]
    rw [this]; linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x + π)
      (by linarith [Real.pi_pos] : x + π < π)]
  have hsin_nonneg : ∀ x : ℝ, (π / 2 < x ∧ x ≤ π) → 0 ≤ Real.sin x := by
    intro x hx
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hx.2
  have hmain : (IsCCWBetween α β 0 → d_in 1 < d_out 1) ∧
      (¬ IsCCWBetween α β 0 → d_out 1 < d_in 1) := by
    rw [isCCWBetween_iff, hcs_in.2, hcs_out.2]
    rcases hα_band with hαl | hαr <;> rcases hβ_band with hβl | hβr
    · -- Both in `(-π, -π/2)`.
      constructor
      · rintro (⟨_, _, h⟩ | ⟨hba, _⟩)
        · linarith [Real.pi_pos]
        · exact hsin_strict β α ⟨hβ1, hβl⟩ ⟨hα1, hαl⟩ hba
      · intro hnot
        have hab : α < β := by
          rcases lt_or_gt_of_ne hα_ne_β with h | h
          · exact h
          · exact (hnot (Or.inr ⟨h, Or.inl (by linarith [Real.pi_pos])⟩)).elim
        exact hsin_strict α β ⟨hα1, hαl⟩ ⟨hβ1, hβl⟩ hab
    · -- `α ∈ (-π, -π/2)` and `β ∈ (π/2, π]`: always `IsCCWBetween α β 0` and `sin α < 0 ≤ sin β`.
      have hccw : (α < β ∧ α < 0 ∧ 0 < β) ∨ (β < α ∧ (α < 0 ∨ 0 < β)) :=
        Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact ⟨fun _ ↦ (hsin_neg α ⟨hα1, hαl⟩).trans_le (hsin_nonneg β ⟨hβr, hβ2⟩),
        fun hnot ↦ (hnot hccw).elim⟩
    · -- `α ∈ (π/2, π]` and `β ∈ (-π, -π/2)`: never `IsCCWBetween α β 0` and `sin β < 0 ≤ sin α`.
      have hnot_ccw : ¬ ((α < β ∧ α < 0 ∧ 0 < β) ∨ (β < α ∧ (α < 0 ∨ 0 < β))) := by
        rintro (⟨_, h1, _⟩ | ⟨_, h1 | h2⟩) <;> linarith [Real.pi_pos]
      exact ⟨fun h ↦ (hnot_ccw h).elim,
        fun _ ↦ (hsin_neg β ⟨hβ1, hβl⟩).trans_le (hsin_nonneg α ⟨hαr, hα2⟩)⟩
    · -- Both in `(π/2, π]`.
      constructor
      · rintro (⟨_, h, _⟩ | ⟨hba, _⟩)
        · linarith [Real.pi_pos]
        · exact hsin_strict2 β α ⟨hβr, hβ2⟩ ⟨hαr, hα2⟩ hba
      · intro hnot
        have hab : α < β := by
          rcases lt_or_gt_of_ne hα_ne_β with h | h
          · exact h
          · exact (hnot (Or.inr ⟨h, Or.inr (by linarith [Real.pi_pos])⟩)).elim
        exact hsin_strict2 α β ⟨hαr, hα2⟩ ⟨hβr, hβ2⟩ hab
  rw [miterVec_zero]
  constructor
  · constructor
    · intro hpos
      by_contra hnot
      have hneg := mul_neg_of_pos_of_neg hscale (sub_neg.mpr (hmain.2 hnot))
      linarith
    · intro hccw
      exact mul_pos hscale (sub_pos.mpr (hmain.1 hccw))
  · constructor
    · intro hneg hccw
      have hpos := mul_pos hscale (sub_pos.mpr (hmain.1 hccw))
      linarith
    · intro hnot
      exact mul_neg_of_pos_of_neg hscale (sub_neg.mpr (hmain.2 hnot))

end OpenWedges

/-! ### Euler Tour Indexing and Corner-Chain Decomposition -/

section CornerChains

private lemma finRotate_val {n : ℕ} (k : Fin n) :
    (finRotate n k).1 = (k.1 + 1) % n := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    rw [coe_finRotate]
    by_cases h : k = Fin.last m
    · subst h; simp
    · have hne : k.1 ≠ m := fun he ↦ h (Fin.ext he)
      have hlt : k.1 + 1 < m + 1 := by have := k.2; omega
      simp [h, Nat.mod_eq_of_lt hlt]

private noncomputable def eulerTourEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) (d₀ : TreeDart T) :
    Fin (Nat.card (TreeDart T)) ≃ TreeDart T := by
  classical
  set N := Nat.card (TreeDart T)
  have hN_eq : N = Fintype.card (TreeDart T) := Nat.card_eq_fintype_card
  let f : Fin N → TreeDart T := fun k ↦ (nextDart T)^[k.1] d₀
  have hsurj : Function.Surjective f := by
    intro d
    have hex : ∃ k : ℕ, (nextDart T)^[k] d₀ = d := eulerTour_isCycle hnc d₀ d
    let k := Nat.find hex
    have hk_eq : (nextDart T)^[k] d₀ = d := Nat.find_spec hex
    have hk_lt : k < N := by
      by_contra hge; push Not at hge
      have hcard : Fintype.card (TreeDart T) < Fintype.card (Fin (N + 1)) := by
        rw [Fintype.card_fin, ← hN_eq]; omega
      obtain ⟨a, b, hab, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (N + 1) ↦ (nextDart T)^[i.1] d₀) hcard
      wlog hlt : a.1 < b.1 generalizing a b
      · exact this b a hab.symm hfeq.symm (by omega)
      have hper : (nextDart T)^[b.1 - a.1] d₀ = d₀ := by
        have h1 : (nextDart T)^[a.1] ((nextDart T)^[b.1 - a.1] d₀) = (nextDart T)^[a.1] d₀ := by
          rw [← Function.iterate_add_apply, show a.1 + (b.1 - a.1) = b.1 by omega]; exact hfeq.symm
        exact (nextDart T).injective.iterate a.1 h1
      have hsmall : (nextDart T)^[k - (b.1 - a.1)] d₀ = d := by
        have h1 : k = (k - (b.1 - a.1)) + (b.1 - a.1) := by omega
        conv_lhs at hk_eq => rw [h1]
        rwa [Function.iterate_add_apply, hper] at hk_eq
      exact Nat.find_min hex (show k - (b.1 - a.1) < k by omega) hsmall
    exact ⟨⟨k, hk_lt⟩, hk_eq⟩
  have hbij : Function.Bijective f :=
    ⟨(Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by rw [Fintype.card_fin,
      hN_eq]⟩ |>.1,
      hsurj⟩
  exact Equiv.ofBijective f hbij

private lemma eulerTourEquiv_apply {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) (d₀ : TreeDart T)
    (k : Fin (Nat.card (TreeDart T))) :
    eulerTourEquiv hnc d₀ k = (nextDart T)^[k.1] d₀ := rfl

private lemma eulerTourEquiv_finRotate {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) (d₀ : TreeDart T)
    (k : Fin (Nat.card (TreeDart T))) :
    eulerTourEquiv hnc d₀ (finRotate _ k) = nextDart T (eulerTourEquiv hnc d₀ k) := by
  classical
  have hN_eq : Nat.card (TreeDart T) = Fintype.card (TreeDart T) := Nat.card_eq_fintype_card
  have hNpos : 0 < Nat.card (TreeDart T) := hN_eq ▸ Fintype.card_pos_iff.mpr ⟨d₀⟩
  by_cases hlast : k.1 + 1 < Nat.card (TreeDart T)
  · have hrot : (finRotate (Nat.card (TreeDart T)) k).1 = k.1 + 1 := by
      rw [finRotate_val, Nat.mod_eq_of_lt hlast]
    rw [eulerTourEquiv_apply, eulerTourEquiv_apply, hrot, Function.iterate_succ_apply']
  · have hk_eq : k.1 + 1 = Nat.card (TreeDart T) := by have := k.2; omega
    have hrot : (finRotate (Nat.card (TreeDart T)) k).1 = 0 := by
      rw [finRotate_val, hk_eq, Nat.mod_self]
    rw [eulerTourEquiv_apply, eulerTourEquiv_apply, hrot, Function.iterate_zero_apply,
      ← Function.iterate_succ_apply' (nextDart T), Nat.succ_eq_add_one, hk_eq]
    obtain ⟨j, hj⟩ := (eulerTourEquiv hnc d₀).surjective ((nextDart T)^[Nat.card (TreeDart T)] d₀)
    by_cases hj0 : j.1 = 0
    · rw [← hj, eulerTourEquiv_apply, hj0, Function.iterate_zero_apply]
    · exfalso
      have h1 : (nextDart T)^[j.1 - 1] d₀ = (nextDart T)^[Nat.card (TreeDart T) - 1] d₀ := by
        apply (nextDart T).injective
        rw [← Function.iterate_succ_apply' (nextDart T),
          ← Function.iterate_succ_apply' (nextDart T), Nat.succ_eq_add_one,
          Nat.succ_eq_add_one, show j.1 - 1 + 1 = j.1 by omega,
          show Nat.card (TreeDart T) - 1 + 1 = Nat.card (TreeDart T) by omega]
        exact hj
      have h2 := (eulerTourEquiv hnc d₀).injective (a₁ := ⟨j.1 - 1, by have := j.2; omega⟩)
        (a₂ := ⟨Nat.card (TreeDart T) - 1, by omega⟩) h1
      have := congrArg Fin.val h2
      dsimp only at this; have := j.2; omega

/-- A leaf vertex in a geometric tree `T` is a vertex having a unique neighbor. -/
def IsLeafVertex {V : Type*} (T : GeometricTree V) (v : V) : Prop :=
  ∃ w : V, T.graph.Adj v w ∧ ∀ u : V, T.graph.Adj v u → u = w

/-- Characterization of `IsLeafVertex`. -/
theorem isLeafVertex_iff {V : Type*} (T : GeometricTree V) (v : V) :
    IsLeafVertex T v ↔ ∃ w : V, T.graph.Adj v w ∧ ∀ u : V, T.graph.Adj v u → u = w := by rfl

/-- At a leaf vertex, the incoming dart reverses immediately to `⟨(d.1.2, d.1.1), d.2.symm⟩`. -/
theorem nextDart_at_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) {d : TreeDart T}
    (hleaf : IsLeafVertex T d.1.2) :
    nextDart T d = ⟨(d.1.2, d.1.1), d.2.symm⟩ := by
  obtain ⟨w, _, huniq⟩ := hleaf
  have hwu : d.1.1 = w := huniq d.1.1 d.2.symm
  apply Subtype.ext; apply Prod.ext
  · exact nextDart_src T d
  · rw [nextDart_dst]
    exact (ccwNext_eq_iff hnc d.2.symm d.2.symm).mpr
      (Or.inl ⟨fun x hx ↦ (huniq x hx).trans hwu.symm, rfl⟩)

/-- Every dart ending at a leaf vertex is a corner dart (makes a `360°` U-turn, never `180°`). -/
theorem isCornerDart_of_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) {d : TreeDart T}
    (hleaf : IsLeafVertex T d.1.2) : IsCornerDart T d := by
  rw [isCornerDart_iff]
  intro hstr
  rw [isStraightCorner_iff, nextDart_at_leaf hnc hleaf] at hstr
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hne : T.pos d.1.2 ≠ T.pos d.1.1 := fun h ↦ d.2.ne' (hnc_raw.2.1 h)
  have hu : unitDir (T.pos d.1.2) (T.pos d.1.1) = 0 := by
    have h2 : (2 : ℝ) • unitDir (T.pos d.1.2) (T.pos d.1.1) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [show unitDir (T.pos d.1.2) (T.pos d.1.1) =
        -unitDir (T.pos d.1.2) (T.pos d.1.1) from hstr]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hn1 := norm_unitDir hne
  rw [hu, norm_zero] at hn1; norm_num at hn1

/-- A dart `d` satisfies `ccwNext T d.1.2 d.1.1 = d.1.1` iff `d.1.2` is a leaf vertex. -/
theorem ccwNext_eq_self_iff_isLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) {d : TreeDart T} :
    ccwNext T d.1.2 d.1.1 = d.1.1 ↔ IsLeafVertex T d.1.2 := by
  constructor
  · intro hEq
    rcases (ccwNext_eq_iff hnc d.2.symm d.2.symm).mp hEq with ⟨hall, _⟩ | ⟨hne, _⟩
    · exact ⟨d.1.1, d.2.symm, hall⟩
    · exact (hne rfl).elim
  · intro hleaf
    have h := congrArg (fun x : TreeDart T ↦ x.1.2) (nextDart_at_leaf hnc hleaf)
    rwa [nextDart_dst] at h

/-- Cyclic sequence of corner darts and straight chains obtained by collapsing straight transitions
along the Euler tour of a finite noncrossing geometric tree `T`. -/
structure CornerTour {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V) (m : ℕ) where
  /-- The `m` corner darts in cyclic CCW Euler-tour order. -/
  dart : Fin m → TreeDart T
  /-- Injectivity of `dart`. -/
  dart_injective : Function.Injective dart
  /-- Every `dart i` is a corner dart. -/
  dart_isCorner : ∀ i, IsCornerDart T (dart i)
  /-- Every corner dart of `T` appears in `dart`. -/
  dart_surj_corner : ∀ d : TreeDart T, IsCornerDart T d → ∃ i, dart i = d
  /-- Number of Euler-tour steps (`≥ 1`) along chain `i` from `dart i` to `dart (finRotate m i)`. -/
  chainLen : Fin m → ℕ
  /-- Each chain has at least one edge. -/
  chainLen_pos : ∀ i, 1 ≤ chainLen i
  /-- Advancing `chainLen i` steps along `nextDart T` reaches `dart (finRotate m i)`. -/
  chain_end : ∀ i, (nextDart T)^[chainLen i] (dart i) = dart (finRotate m i)
  /-- Every strictly intermediate dart along chain `i` is a straight corner. -/
  chain_mid_straight : ∀ i r, 1 ≤ r → r < chainLen i →
    IsStraightCorner T ((nextDart T)^[r] (dart i))
  /-- Every dart of `T` lies on a unique chain step `(i, r)` with `1 ≤ r ≤ chainLen i`. -/
  dart_mem_unique_chain : ∀ d : TreeDart T,
    ∃! p : Σ i : Fin m, { r : ℕ // 1 ≤ r ∧ r ≤ chainLen i },
      (nextDart T)^[p.2.1] (dart p.1) = d

/-- Existence of a `CornerTour` of exact size `m = Nat.card { d : TreeDart T // IsCornerDart T d }`
for any finite noncrossing tree with at least one edge (hence at least two leaves). -/
theorem exists_cornerTour {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) (d₀ : TreeDart T) :
    Nonempty (CornerTour T (Nat.card { d : TreeDart T // IsCornerDart T d })) := by
  classical
  set N := Nat.card (TreeDart T)
  have hN_eq : N = Fintype.card (TreeDart T) := Nat.card_eq_fintype_card
  have hNpos : 0 < N := hN_eq ▸ Fintype.card_pos_iff.mpr ⟨d₀⟩
  let e := eulerTourEquiv hnc d₀
  let idxList : List (Fin N) :=
    (List.finRange N).filter (fun k ↦ decide (IsCornerDart T (e k)))
  have hidx_nodup : idxList.Nodup := (List.nodup_finRange N).filter _
  have hidx_mem : ∀ k : Fin N, k ∈ idxList ↔ IsCornerDart T (e k) := by
    intro k; simp [idxList]
  have hidx_sorted : idxList.Pairwise (fun a b : Fin N ↦ a.1 < b.1) := by
    have hfin : (List.finRange N).Pairwise (fun a b : Fin N ↦ a.1 < b.1) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [hij]
    exact hfin.filter _
  set m := idxList.length
  have hm_eq : m = Nat.card { d : TreeDart T // IsCornerDart T d } := by
    rw [Nat.card_eq_fintype_card]
    have h1 : idxList.toFinset = Finset.univ.filter (fun k : Fin N ↦ IsCornerDart T (e k)) := by
      ext k; simp [idxList]
    have h2 : idxList.length =
      (Finset.univ.filter (fun k : Fin N ↦ IsCornerDart T (e k))).card := by
      rw [← h1, List.toFinset_card_of_nodup hidx_nodup]
    rw [show m = idxList.length from rfl, h2]
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩
        invFun := fun ⟨d, hd⟩ ↦ ⟨e.symm d, by simpa using hd⟩
        left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (e.symm_apply_apply k)
        right_inv := fun ⟨d, _⟩ ↦ Subtype.ext (e.apply_symm_apply d) }
  have hcardV2 : 2 ≤ Fintype.card V := by
    have hsub : ({d₀.1.1, d₀.1.2} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair d₀.2.ne, Finset.card_univ] at hc; exact hc
  have hm_pos : 0 < m := by
    obtain ⟨v, w, hvw, huniq⟩ :=
      exists_leaf_of_isTree ((GeometricTree.isNoncrossing_iff T).mp hnc).1 hcardV2
    have hcd : IsCornerDart T ⟨(w, v), hvw.symm⟩ := isCornerDart_of_leaf hnc ⟨w, hvw, huniq⟩
    have hmem : e.symm ⟨(w, v), hvw.symm⟩ ∈ idxList := (hidx_mem _).mpr (by simpa using hcd)
    exact List.length_pos_of_mem hmem
  let posFin : Fin m → Fin N := fun i ↦ idxList[i.1]'i.2
  have hpos_strict : StrictMono (fun i : Fin m ↦ (posFin i).1) := by
    intro i j hij
    exact (List.pairwise_iff_getElem.mp hidx_sorted) i.1 j.1 i.2 j.2 hij
  have hpos_inj : Function.Injective posFin := fun i j hEq ↦
    hpos_strict.injective (congrArg Fin.val hEq)
  let zeroM : Fin m := ⟨0, hm_pos⟩
  let cLen : Fin m → ℕ := fun i ↦
    if i.1 + 1 < m then (posFin (finRotate m i)).1 - (posFin i).1
    else N - (posFin i).1 + (posFin zeroM).1
  have hcLen_pos : ∀ i : Fin m, 1 ≤ cLen i := by
    intro i; dsimp only [cLen]
    split_ifs with hlt
    · have hrot : finRotate m i = ⟨i.1 + 1, hlt⟩ :=
        Fin.ext (by rw [finRotate_val, Nat.mod_eq_of_lt hlt])
      rw [hrot]
      have hlt_p : (posFin i).1 < (posFin ⟨i.1 + 1, hlt⟩).1 :=
        hpos_strict (show i < ⟨i.1 + 1, hlt⟩ from Fin.mk_lt_mk.mpr (by omega))
      omega
    · have := (posFin i).2; omega
  have hstep_mod : ∀ (k : Fin N) (r : ℕ),
      (nextDart T)^[r] (e k) = e ⟨(k.1 + r) % N, Nat.mod_lt _ hNpos⟩ := by
    intro k r
    induction r with
    | zero =>
      simp only [Function.iterate_zero_apply, add_zero]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt k.2).symm
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, ← eulerTourEquiv_finRotate hnc d₀]
      congr 1; apply Fin.ext
      rw [finRotate_val, Nat.mod_add_mod]; dsimp only; rw [add_assoc]
  have hcEnd : ∀ i : Fin m, (nextDart T)^[cLen i] (e (posFin i)) = e (posFin (finRotate m i)) := by
    intro i
    rw [hstep_mod]
    congr 1; apply Fin.ext
    dsimp only [cLen]
    split_ifs with hlt
    · have hrot : finRotate m i = ⟨i.1 + 1, hlt⟩ :=
        Fin.ext (by rw [finRotate_val, Nat.mod_eq_of_lt hlt])
      have hlt_p : (posFin i).1 < (posFin (finRotate m i)).1 :=
        hpos_strict (show i < finRotate m i by rw [hrot]; exact Fin.mk_lt_mk.mpr (by omega))
      have hadd : (posFin i).1 + ((posFin (finRotate m i)).1 - (posFin i).1) =
          (posFin (finRotate m i)).1 := by omega
      rw [hadd, Nat.mod_eq_of_lt (posFin _).2]
    · have hrot : finRotate m i = zeroM :=
        Fin.ext (by rw [finRotate_val, show i.1 + 1 = m by omega, Nat.mod_self])
      rw [hrot]
      have hadd : (posFin i).1 + (N - (posFin i).1 + (posFin zeroM).1) = N + (posFin zeroM).1 := by
        have := (posFin i).2; omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (posFin zeroM).2]
  have hmid : ∀ i r, 1 ≤ r → r < cLen i →
      IsStraightCorner T ((nextDart T)^[r] (e (posFin i))) := by
    intro i r hr1 hrlt
    rw [hstep_mod]
    by_contra hnot
    have hcor : IsCornerDart T (e ⟨((posFin i).1 + r) % N, Nat.mod_lt _ hNpos⟩) :=
      (isCornerDart_iff T _).mpr hnot
    have hmem : (⟨((posFin i).1 + r) % N, Nat.mod_lt _ hNpos⟩ : Fin N) ∈ idxList :=
      (hidx_mem _).mpr hcor
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
    let jf : Fin m := ⟨j, hj_lt⟩
    have hval : (posFin jf).1 = ((posFin i).1 + r) % N := congrArg Fin.val hj_eq
    dsimp only [cLen] at hrlt
    split_ifs at hrlt with hlt
    · have hrot : finRotate m i = ⟨i.1 + 1, hlt⟩ :=
        Fin.ext (by rw [finRotate_val, Nat.mod_eq_of_lt hlt])
      have hlt_p : (posFin i).1 < (posFin (finRotate m i)).1 :=
        hpos_strict (show i < finRotate m i by rw [hrot]; exact Fin.mk_lt_mk.mpr (by omega))
      have hmod : ((posFin i).1 + r) % N = (posFin i).1 + r := by
        apply Nat.mod_eq_of_lt; have := (posFin (finRotate m i)).2; omega
      rw [hmod] at hval
      have hij : i < jf := hpos_strict.lt_iff_lt.mp (by omega)
      have hjr : jf < finRotate m i := hpos_strict.lt_iff_lt.mp (by omega)
      rw [hrot] at hjr
      have h1 := Fin.lt_def.mp hij; have h2 := Fin.lt_def.mp hjr
      dsimp only [jf] at h1 h2; omega
    · by_cases hwrap : (posFin i).1 + r < N
      · rw [Nat.mod_eq_of_lt hwrap] at hval
        have hij : i < jf := hpos_strict.lt_iff_lt.mp (by omega)
        have := Fin.lt_def.mp hij; have := jf.2; omega
      · have hmod : ((posFin i).1 + r) % N = (posFin i).1 + r - N := by
          have h1 : (posFin i).1 + r = N + ((posFin i).1 + r - N) := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hval
        have hj0 : jf < zeroM := hpos_strict.lt_iff_lt.mp (by omega)
        have := Fin.lt_def.mp hj0; dsimp only [zeroM] at this; omega
  have huniq_chain : ∀ d : TreeDart T,
      ∃! p : Σ i : Fin m, { r : ℕ // 1 ≤ r ∧ r ≤ cLen i },
        (nextDart T)^[p.2.1] (e (posFin p.1)) = d := by
    intro d
    set k := e.symm d
    have hek : e k = d := e.apply_symm_apply d
    let L := Finset.univ.filter (fun i : Fin m ↦ (posFin i).1 < k.1)
    have hex_p : ∃ p : Σ i : Fin m, { r : ℕ // 1 ≤ r ∧ r ≤ cLen i },
        (nextDart T)^[p.2.1] (e (posFin p.1)) = d := by
      by_cases hL : L.Nonempty
      · obtain ⟨i, hiL, himax⟩ := Finset.exists_max_image L (fun i : Fin m ↦ i.1) hL
        have hik : (posFin i).1 < k.1 := (Finset.mem_filter.mp hiL).2
        have hr_le : k.1 - (posFin i).1 ≤ cLen i := by
          dsimp only [cLen]
          split_ifs with hlt
          · have hrot : finRotate m i = ⟨i.1 + 1, hlt⟩ :=
              Fin.ext (by rw [finRotate_val, Nat.mod_eq_of_lt hlt])
            by_contra hgt; push Not at hgt
            have hmem : finRotate m i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have := himax _ hmem; rw [hrot] at this; dsimp only at this; omega
          · have := k.2; omega
        refine ⟨⟨i, ⟨k.1 - (posFin i).1, by omega, hr_le⟩⟩, ?_⟩
        rw [hstep_mod]
        refine Eq.trans ?_ hek; congr 1; apply Fin.ext; dsimp only
        have hadd : (posFin i).1 + (k.1 - (posFin i).1) = k.1 := by omega
        rw [hadd, Nat.mod_eq_of_lt k.2]
      · rw [Finset.not_nonempty_iff_eq_empty] at hL
        have hk_le0 : k.1 ≤ (posFin zeroM).1 := by
          by_contra hgt; push Not at hgt
          have : zeroM ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          rw [hL] at this; simp at this
        let ilast : Fin m := ⟨m - 1, by omega⟩
        have hnot_lt : ¬ ilast.1 + 1 < m := by simp [ilast]; omega
        have hcl : cLen ilast = N - (posFin ilast).1 + (posFin zeroM).1 := by
          dsimp only [cLen]; simp [hnot_lt]
        have hr_pos : 1 ≤ N - (posFin ilast).1 + k.1 := by have := (posFin ilast).2; omega
        have hr_le : N - (posFin ilast).1 + k.1 ≤ cLen ilast := by rw [hcl]; omega
        refine ⟨⟨ilast, ⟨N - (posFin ilast).1 + k.1, hr_pos, hr_le⟩⟩, ?_⟩
        rw [hstep_mod]
        refine Eq.trans ?_ hek; congr 1; apply Fin.ext; dsimp only
        have hadd : (posFin ilast).1 + (N - (posFin ilast).1 + k.1) = N + k.1 := by
          have := (posFin ilast).2; omega
        rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt k.2]
    obtain ⟨p₀, hp₀⟩ := hex_p
    refine ⟨p₀, hp₀, fun p hp ↦ ?_⟩
    by_contra hne
    have hlt_contra : ∀ (a b : Σ i : Fin m, { r : ℕ // 1 ≤ r ∧ r ≤ cLen i }),
        (nextDart T)^[a.2.1] (e (posFin a.1)) = d →
        (nextDart T)^[b.2.1] (e (posFin b.1)) = d → a.2.1 < b.2.1 → False := by
      intro a b ha hb hlt
      have heq_mid : (nextDart T)^[b.2.1 - a.2.1] (e (posFin b.1)) = e (posFin a.1) := by
        apply (nextDart T).injective.iterate a.2.1
        rw [← Function.iterate_add_apply, show a.2.1 + (b.2.1 - a.2.1) = b.2.1 by omega, ha, hb]
      have hstr := hmid b.1 (b.2.1 - a.2.1) (by omega)
        (by have := a.2.2.1; have := b.2.2.2; omega)
      rw [heq_mid] at hstr
      exact (isCornerDart_iff T _).mp ((hidx_mem (posFin a.1)).mp (List.getElem_mem a.1.2)) hstr
    have hr_eq : p.2.1 = p₀.2.1 := by
      by_contra hr_ne
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · exact hlt_contra p p₀ hp hp₀ hlt
      · exact hlt_contra p₀ p hp₀ hp hgt
    have hi_eq : p.1 = p₀.1 := by
      have h1 : e (posFin p.1) = e (posFin p₀.1) := by
        apply (nextDart T).injective.iterate p.2.1
        rw [hp, hr_eq, hp₀]
      exact hpos_inj (e.injective h1)
    apply hne
    cases p with
    | mk i₁ r₁ =>
      cases p₀ with
      | mk i₂ r₂ =>
        dsimp only at hi_eq hr_eq
        subst hi_eq
        congr 1; exact Subtype.ext hr_eq
  let CT : CornerTour T m :=
    { dart := fun i ↦ e (posFin i)
      dart_injective := e.injective.comp hpos_inj
      dart_isCorner := fun i ↦ (hidx_mem (posFin i)).mp (List.getElem_mem i.2)
      dart_surj_corner := fun d hd ↦ by
        have hmem : e.symm d ∈ idxList := (hidx_mem _).mpr (by simpa using hd)
        obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨j, hj⟩, by dsimp only [posFin]; rw [hEq, e.apply_symm_apply]⟩
      chainLen := cLen
      chainLen_pos := hcLen_pos
      chain_end := hcEnd
      chain_mid_straight := hmid
      dart_mem_unique_chain := huniq_chain }
  exact ⟨hm_eq ▸ CT⟩

namespace CornerTour

/-- Target vertex of the `i`-th corner dart (where the `i`-th polygon vertex is placed). -/
@[expose] def vert {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (i : Fin m) : V :=
  (CT.dart i).1.2

/-- The `r`-th dart (`1 ≤ r ≤ CT.chainLen i`) along chain `i`. -/
@[expose] noncomputable def chainDart {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V}
    {m : ℕ} (CT : CornerTour T m) (i : Fin m) (r : ℕ) : TreeDart T :=
  (nextDart T)^[r] (CT.dart i)

/-- Unit travel direction of chain `i` (direction of its first outgoing dart from `CT.vert i`). -/
@[expose] noncomputable def chainDir {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V}
    {m : ℕ} (CT : CornerTour T m) (i : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  unitDir (T.pos (CT.vert i)) (T.pos (nextDart T (CT.dart i)).1.2)

/-- Closed line segment of chain `i`, joining `T.pos (CT.vert i)` to
`T.pos (CT.vert (finRotate m i))`. -/
@[expose] def chainSeg {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (i : Fin m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (T.pos (CT.vert i)) (T.pos (CT.vert (finRotate m i)))

/-- Right normal `-rot90 (CT.chainDir i)` of chain `i`. -/
@[expose] noncomputable def rightNormal {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (i : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  -rot90 (CT.chainDir i)

/-- Projection lemma for `CornerTour.vert`. -/
theorem vert_eq {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (i : Fin m) : CT.vert i = (CT.dart i).1.2 := rfl

/-- Iteration characterization for `CornerTour.chainDart`. -/
theorem chainDart_eq {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (i : Fin m) (r : ℕ) :
    CT.chainDart i r = (nextDart T)^[r] (CT.dart i) := rfl

/-- Unit-direction characterization for `CornerTour.chainDir`. -/
theorem chainDir_eq {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (i : Fin m) :
    CT.chainDir i = unitDir (T.pos (CT.vert i)) (T.pos (nextDart T (CT.dart i)).1.2) := rfl

/-- Rotation characterization for `CornerTour.rightNormal`. -/
theorem rightNormal_eq {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (i : Fin m) : CT.rightNormal i = -rot90 (CT.chainDir i) := rfl

/-- `CT.chainDir i` is a unit vector. -/
theorem norm_chainDir {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (i : Fin m) :
    ‖CT.chainDir i‖ = 1 := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hadj : T.graph.Adj (CT.vert i) (nextDart T (CT.dart i)).1.2 := by
    have h := (nextDart T (CT.dart i)).2
    rwa [nextDart_src] at h
  exact norm_unitDir (fun h ↦ hadj.ne (hnc_raw.2.1 h))

/-- `CT.rightNormal i` is a unit vector. -/
theorem norm_rightNormal {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (i : Fin m) :
    ‖CT.rightNormal i‖ = 1 := by
  rw [rightNormal, norm_neg, norm_rot90]
  exact CT.norm_chainDir hnc i

/-- Every dart `CT.chainDart i r` (`1 ≤ r ≤ CT.chainLen i`) travels in the exact same unit
direction `CT.chainDir i`. -/
theorem chainDart_unitDir {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (i : Fin m) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ CT.chainLen i) :
    unitDir (T.pos (CT.chainDart i r).1.1) (T.pos (CT.chainDart i r).1.2) = CT.chainDir i := by
  induction r with
  | zero => omega
  | succ r' ih =>
    by_cases hr0 : r' = 0
    · subst hr0
      rw [chainDart, chainDir, vert, zero_add, Function.iterate_one, nextDart_src]
    · have hstr := CT.chain_mid_straight i r' (by omega) (by omega)
      rw [isStraightCorner_iff] at hstr
      have hsrc : (CT.chainDart i (r' + 1)).1.1 = (CT.chainDart i r').1.2 := by
        rw [chainDart, Function.iterate_succ_apply', nextDart_src]; rfl
      have hdst : (CT.chainDart i (r' + 1)).1.2 = (nextDart T (CT.chainDart i r')).1.2 := by
        rw [chainDart, Function.iterate_succ_apply']; rfl
      change unitDir (T.pos (CT.chainDart i r').1.2)
          (T.pos (nextDart T (CT.chainDart i r')).1.2) =
        -unitDir (T.pos (CT.chainDart i r').1.2) (T.pos (CT.chainDart i r').1.1) at hstr
      rw [hsrc, hdst, hstr, unitDir_symm, neg_neg]
      exact ih (by omega) (by omega)

/-- Cumulative displacement along the first `r` darts (`1 ≤ r ≤ CT.chainLen i`) of chain `i` is a
strictly positive scalar multiple of `CT.chainDir i`. -/
theorem chainDart_disp {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (i : Fin m) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ CT.chainLen i) :
    ∃ L : ℝ, 0 < L ∧ T.pos (CT.chainDart i r).1.2 - T.pos (CT.vert i) = L • CT.chainDir i := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  induction r with
  | zero => omega
  | succ r' ih =>
    have hstep_ne : T.pos (CT.chainDart i (r' + 1)).1.1 ≠ T.pos (CT.chainDart i (r' + 1)).1.2 :=
      fun h ↦ (CT.chainDart i (r' + 1)).2.ne (hnc_raw.2.1 h)
    have hstep_pos : 0 < ‖T.pos (CT.chainDart i (r' + 1)).1.2 -
        T.pos (CT.chainDart i (r' + 1)).1.1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hstep_ne.symm)
    have hstep_eq : T.pos (CT.chainDart i (r' + 1)).1.2 - T.pos (CT.chainDart i (r' + 1)).1.1 =
        ‖T.pos (CT.chainDart i (r' + 1)).1.2 - T.pos (CT.chainDart i (r' + 1)).1.1‖ •
          CT.chainDir i := by
      conv_lhs => rw [sub_eq_norm_smul_unitDir]
      rw [CT.chainDart_unitDir i (by omega) hr2]
    by_cases hr0 : r' = 0
    · subst hr0
      refine ⟨‖T.pos (CT.chainDart i 1).1.2 - T.pos (CT.chainDart i 1).1.1‖, hstep_pos, ?_⟩
      have hsrc1 : (CT.chainDart i 1).1.1 = CT.vert i := by
        rw [chainDart, Function.iterate_one, nextDart_src]; rfl
      simpa only [zero_add, hsrc1] using hstep_eq
    · obtain ⟨L', hL', hdisp'⟩ := ih (by omega) (by omega)
      have hsrc : (CT.chainDart i (r' + 1)).1.1 = (CT.chainDart i r').1.2 := by
        rw [chainDart, Function.iterate_succ_apply', nextDart_src]; rfl
      refine ⟨L' + ‖T.pos (CT.chainDart i (r' + 1)).1.2 - T.pos (CT.chainDart i (r' + 1)).1.1‖,
        add_pos hL' hstep_pos, ?_⟩
      calc T.pos (CT.chainDart i (r' + 1)).1.2 - T.pos (CT.vert i)
          = (T.pos (CT.chainDart i r').1.2 - T.pos (CT.vert i)) +
            (T.pos (CT.chainDart i (r' + 1)).1.2 - T.pos (CT.chainDart i (r' + 1)).1.1) := by
            rw [hsrc]; abel
        _ = L' • CT.chainDir i +
            ‖T.pos (CT.chainDart i (r' + 1)).1.2 - T.pos (CT.chainDart i (r' + 1)).1.1‖ •
              CT.chainDir i := by conv_lhs => rw [hdisp', hstep_eq]
        _ = _ := (add_smul _ _ _).symm

/-- The endpoints `CT.vert i` and `CT.vert (finRotate m i)` of chain `i` are distinct, and
`unitDir (T.pos (CT.vert i)) (T.pos (CT.vert (finRotate m i))) = CT.chainDir i`. -/
theorem chain_endpoints_dir {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (i : Fin m) :
    T.pos (CT.vert i) ≠ T.pos (CT.vert (finRotate m i)) ∧
    unitDir (T.pos (CT.vert i)) (T.pos (CT.vert (finRotate m i))) = CT.chainDir i := by
  obtain ⟨L, hL, hdisp⟩ := CT.chainDart_disp hnc i (CT.chainLen_pos i) le_rfl
  have hend : CT.chainDart i (CT.chainLen i) = CT.dart (finRotate m i) := CT.chain_end i
  rw [hend] at hdisp
  have hnorm : ‖T.pos (CT.vert (finRotate m i)) - T.pos (CT.vert i)‖ = L := by
    rw [vert, hdisp, norm_smul, Real.norm_of_nonneg hL.le, CT.norm_chainDir hnc i, mul_one]
  have hne : T.pos (CT.vert i) ≠ T.pos (CT.vert (finRotate m i)) := fun h ↦ by
    rw [h, sub_self, norm_zero] at hnorm; linarith
  refine ⟨hne, ?_⟩
  rw [unitDir_eq, hnorm, vert, hdisp, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]

private lemma segment_subset_union_of_mem {a b c : EuclideanSpace ℝ (Fin 2)}
    (hc : c ∈ segment ℝ a b) :
    segment ℝ a b ⊆ segment ℝ a c ∪ segment ℝ c b := by
  rcases hc with ⟨sc, tc, hsc, htc, hstc, rfl⟩
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  by_cases hle : t ≤ tc
  · by_cases htc0 : tc = 0
    · left
      have ht0 : t = 0 := le_antisymm (htc0 ▸ hle) ht
      have hs1 : s = 1 := by linarith
      rw [hs1, ht0, one_smul, zero_smul, add_zero]; exact left_mem_segment ℝ _ _
    · left
      have htc_pos : 0 < tc := lt_of_le_of_ne htc (Ne.symm htc0)
      refine ⟨1 - t / tc, t / tc, by rw [sub_nonneg]; exact (div_le_one htc_pos).mpr hle,
        div_nonneg ht htc_pos.le, by ring, ?_⟩
      have h1 : (1 - t / tc) + t / tc * sc = s := by
        have hsc_eq : sc = 1 - tc := by linarith
        have hs_eq : s = 1 - t := by linarith
        rw [hsc_eq, hs_eq]; field_simp [htc_pos.ne']; ring
      have h2 : t / tc * tc = t := div_mul_cancel₀ t htc_pos.ne'
      calc (1 - t / tc) • a + (t / tc) • (sc • a + tc • b)
          = ((1 - t / tc) + t / tc * sc) • a + (t / tc * tc) • b := by module
        _ = s • a + t • b := by rw [h1, h2]
  · push Not at hle
    by_cases hsc0 : sc = 0
    · right
      have htc1 : tc = 1 := by linarith
      have : t ≤ 1 := by linarith
      linarith
    · right
      have hsc_pos : 0 < sc := lt_of_le_of_ne hsc (Ne.symm hsc0)
      have hs_le : s ≤ sc := by linarith
      refine ⟨s / sc, 1 - s / sc, div_nonneg hs hsc_pos.le,
        by rw [sub_nonneg]; exact (div_le_one hsc_pos).mpr hs_le, by ring, ?_⟩
      have h1 : s / sc * sc = s := div_mul_cancel₀ s hsc_pos.ne'
      have h2 : s / sc * tc + (1 - s / sc) = t := by
        have htc_eq : tc = 1 - sc := by linarith
        have ht_eq : t = 1 - s := by linarith
        rw [htc_eq, ht_eq]; field_simp [hsc_pos.ne']; ring
      calc (s / sc) • (sc • a + tc • b) + (1 - s / sc) • b
          = (s / sc * sc) • a + (s / sc * tc + (1 - s / sc)) • b := by module
        _ = s • a + t • b := by rw [h1, h2]

/-- The closed segment `CT.chainSeg i` equals the exact union of its constituent tree-edge
segments. -/
theorem chainSeg_eq_biUnion {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V} {m : ℕ}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (i : Fin m) :
    CT.chainSeg i = ⋃ r ∈ Finset.Icc 1 (CT.chainLen i),
      segment ℝ (T.pos (CT.chainDart i r).1.1) (T.pos (CT.chainDart i r).1.2) := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hprefix : ∀ r : ℕ, 1 ≤ r → r ≤ CT.chainLen i →
      segment ℝ (T.pos (CT.vert i)) (T.pos (CT.chainDart i r).1.2) =
        ⋃ j ∈ Finset.Icc 1 r,
          segment ℝ (T.pos (CT.chainDart i j).1.1) (T.pos (CT.chainDart i j).1.2) := by
    intro r hr1 hr2
    induction r with
    | zero => omega
    | succ r' ih =>
      by_cases hr0 : r' = 0
      · subst hr0
        have hIcc : Finset.Icc 1 1 = {1} := by decide
        rw [zero_add, hIcc]
        simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
        have hsrc1 : (CT.chainDart i 1).1.1 = CT.vert i := by
          rw [chainDart, Function.iterate_one, nextDart_src]; rfl
        rw [hsrc1]
      · have hsrc : (CT.chainDart i (r' + 1)).1.1 = (CT.chainDart i r').1.2 := by
          rw [chainDart, Function.iterate_succ_apply', nextDart_src]; rfl
        obtain ⟨L1, hL1, hdisp1⟩ := CT.chainDart_disp hnc i (by omega : 1 ≤ r') (by omega)
        have hne_s : T.pos (CT.chainDart i (r' + 1)).1.1 ≠ T.pos (CT.chainDart i (r' + 1)).1.2 :=
          fun h ↦ (CT.chainDart i (r' + 1)).2.ne (hnc_raw.2.1 h)
        set L2 := ‖T.pos (CT.chainDart i (r' + 1)).1.2 - T.pos (CT.chainDart i (r' + 1)).1.1‖
        have hL2 : 0 < L2 := norm_pos_iff.mpr (sub_ne_zero.mpr hne_s.symm)
        have hdisp2 : T.pos (CT.chainDart i (r' + 1)).1.2 - T.pos (CT.chainDart i r').1.2 =
            L2 • CT.chainDir i := by
          rw [← hsrc]; conv_lhs => rw [sub_eq_norm_smul_unitDir]
          rw [CT.chainDart_unitDir i (by omega) hr2]
        have hmid_seg : T.pos (CT.chainDart i r').1.2 ∈
            segment ℝ (T.pos (CT.vert i)) (T.pos (CT.chainDart i (r' + 1)).1.2) := by
          have htot : 0 < L1 + L2 := add_pos hL1 hL2
          refine ⟨L2 / (L1 + L2), L1 / (L1 + L2), div_nonneg hL2.le htot.le,
            div_nonneg hL1.le htot.le, by field_simp [htot.ne']; ring, ?_⟩
          have hpt1 : T.pos (CT.chainDart i r').1.2 = T.pos (CT.vert i) + L1 • CT.chainDir i := by
            rw [← hdisp1]; abel
          have hpt2 : T.pos (CT.chainDart i (r' + 1)).1.2 =
              T.pos (CT.vert i) + (L1 + L2) • CT.chainDir i := by
            rw [add_smul, ← hdisp1, ← hdisp2]; abel
          rw [hpt1, hpt2, smul_add, smul_smul, div_mul_cancel₀ _ htot.ne']
          have h1 : (L2 / (L1 + L2)) • T.pos (CT.vert i) +
              (L1 / (L1 + L2)) • T.pos (CT.vert i) = T.pos (CT.vert i) := by
            rw [← add_smul, show L2 / (L1 + L2) + L1 / (L1 + L2) = 1 by
              field_simp [htot.ne']; ring, one_smul]
          calc (L2 / (L1 + L2)) • T.pos (CT.vert i) +
                ((L1 / (L1 + L2)) • T.pos (CT.vert i) + L1 • CT.chainDir i)
              = ((L2 / (L1 + L2)) • T.pos (CT.vert i) +
                (L1 / (L1 + L2)) • T.pos (CT.vert i)) + L1 • CT.chainDir i := by abel
            _ = T.pos (CT.vert i) + L1 • CT.chainDir i := by rw [h1]
        have hunion : segment ℝ (T.pos (CT.vert i)) (T.pos (CT.chainDart i (r' + 1)).1.2) =
            segment ℝ (T.pos (CT.vert i)) (T.pos (CT.chainDart i r').1.2) ∪
            segment ℝ (T.pos (CT.chainDart i r').1.2) (T.pos (CT.chainDart i (r' + 1)).1.2) := by
          apply Subset.antisymm
          · exact segment_subset_union_of_mem hmid_seg
          · exact Set.union_subset
              ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hmid_seg)
              ((convex_segment _ _).segment_subset hmid_seg (right_mem_segment ℝ _ _))
        rw [hunion, ih (by omega) (by omega), ← hsrc]
        have hIcc : Finset.Icc 1 (r' + 1) = insert (r' + 1) (Finset.Icc 1 r') := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc]
        ext z; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop]
        constructor
        · rintro (⟨j, hj, hz⟩ | hz)
          · exact ⟨j, Or.inr hj, hz⟩
          · exact ⟨r' + 1, Or.inl rfl, hz⟩
        · rintro ⟨j, rfl | hj, hz⟩
          · exact Or.inr hz
          · exact Or.inl ⟨j, hj, hz⟩
  have hfin := hprefix (CT.chainLen i) (CT.chainLen_pos i) le_rfl
  have hend : (CT.chainDart i (CT.chainLen i)).1.2 = CT.vert (finRotate m i) := by
    rw [chainDart, CT.chain_end i]; rfl
  rw [hend] at hfin
  exact hfin

/-- Every chain segment lies inside `T.pointSet`. -/
theorem chainSeg_subset_pointSet {V : Type*} [Fintype V] [DecidableEq V] {T : GeometricTree V}
    {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing) (i : Fin m) :
    CT.chainSeg i ⊆ T.pointSet := by
  rw [CT.chainSeg_eq_biUnion hnc i]
  refine Set.iUnion₂_subset fun r _ ↦ T.segment_subset_pointSet (CT.chainDart i r).2

/-- **No-Two-Adjacent-Leaf-to-Leaf-Chains Lemma**: if `T` has a minimal segment partition `M` with
`2 ≤ s` segments, then no leaf vertex `v = CT.vert (finRotate m i)` can have BOTH its incoming
chain `i` and its outgoing chain `finRotate m i` be leaf-to-leaf. -/
theorem not_both_adjacent_leafToLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) (i : Fin m) :
    ¬ (IsLeafVertex T (CT.vert i) ∧ IsLeafVertex T (CT.vert (finRotate m i)) ∧
       IsLeafVertex T (CT.vert (finRotate m (finRotate m i)))) := by
  rintro ⟨hl0, hl1, hl2⟩
  set j := finRotate m i
  set v₁ := CT.vert j
  have hrev_start : CT.chainDart j 1 =
    ⟨((CT.dart j).1.2, (CT.dart j).1.1), (CT.dart j).2.symm⟩ := by
    rw [chainDart, Function.iterate_one]
    exact nextDart_at_leaf hnc hl1
  have hmirror : ∀ t : ℕ, t < CT.chainLen i →
      t + 1 ≤ CT.chainLen j ∧
      (CT.chainDart j (t + 1)).1.1 = (CT.chainDart i (CT.chainLen i - t)).1.2 ∧
      (CT.chainDart j (t + 1)).1.2 = (CT.chainDart i (CT.chainLen i - t)).1.1 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨CT.chainLen_pos j, ?_, ?_⟩
      · rw [Nat.sub_zero, zero_add, hrev_start, chainDart, CT.chain_end i]
      · rw [Nat.sub_zero, zero_add, hrev_start, chainDart, CT.chain_end i]
    | succ t ih =>
      intro ht
      obtain ⟨hle_t, hfst_t, hsnd_t⟩ := ih (by omega)
      set k_idx := CT.chainLen i - t
      have hk_gt1 : 1 < k_idx := by omega
      have hk_le : k_idx ≤ CT.chainLen i := by omega
      have hstr_i : IsStraightCorner T (CT.chainDart i (k_idx - 1)) :=
        CT.chain_mid_straight i (k_idx - 1) (by omega) (by omega)
      have hnext_i : nextDart T (CT.chainDart i (k_idx - 1)) = CT.chainDart i k_idx := by
        rw [chainDart, chainDart, ← Function.iterate_succ_apply' (nextDart T),
          Nat.succ_eq_add_one, show k_idx - 1 + 1 = k_idx by omega]
      have hsrc_eq : (CT.chainDart j (t + 1)).1.2 = (CT.chainDart i (k_idx - 1)).1.2 := by
        rw [hsnd_t, ← hnext_i, nextDart_src]
      have hdst_ne : (CT.chainDart i (k_idx - 1)).1.1 ≠ (CT.chainDart i k_idx).1.2 := by
        intro hEq
        have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
        rw [isStraightCorner_iff, hnext_i, ← hEq] at hstr_i
        have hne : T.pos (CT.chainDart i (k_idx - 1)).1.2 ≠
          T.pos (CT.chainDart i (k_idx - 1)).1.1 :=
          fun h ↦ (CT.chainDart i (k_idx - 1)).2.ne' (hnc_raw.2.1 h)
        have hu : unitDir (T.pos (CT.chainDart i (k_idx - 1)).1.2)
            (T.pos (CT.chainDart i (k_idx - 1)).1.1) = 0 := by
          have h2 : (2 : ℝ) • unitDir (T.pos (CT.chainDart i (k_idx - 1)).1.2)
              (T.pos (CT.chainDart i (k_idx - 1)).1.1) = 0 := by
            rw [two_smul]; conv_lhs => rhs; rw [hstr_i]
            exact add_neg_cancel _
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        have hn := norm_unitDir hne; rw [hu, norm_zero] at hn; norm_num at hn
      have hlt_j : t + 1 < CT.chainLen j := by
        rcases eq_or_lt_of_le hle_t with hEq | hlt'
        · exfalso
          have hu_leaf : IsLeafVertex T (CT.chainDart i (k_idx - 1)).1.2 := by
            rw [← hsrc_eq, hEq, chainDart, CT.chain_end j]; exact hl2
          obtain ⟨w₀, _, huniq⟩ := hu_leaf
          have h1 := huniq _ (CT.chainDart i (k_idx - 1)).2.symm
          have h2_adj : T.graph.Adj (CT.chainDart i (k_idx - 1)).1.2
              (CT.chainDart i k_idx).1.2 := by
            have h := (nextDart T (CT.chainDart i (k_idx - 1))).2
            rw [nextDart_src] at h; rwa [hnext_i] at h
          exact hdst_ne (h1.trans (huniq _ h2_adj).symm)
        · exact hlt'
      have hstr_j : IsStraightCorner T (CT.chainDart j (t + 1)) :=
        CT.chain_mid_straight j (t + 1) (by omega) hlt_j
      have hsame_dir : unitDir (T.pos (CT.chainDart i (k_idx - 1)).1.2)
          (T.pos (nextDart T (CT.chainDart j (t + 1))).1.2) =
          unitDir (T.pos (CT.chainDart i (k_idx - 1)).1.2)
            (T.pos (CT.chainDart i (k_idx - 1)).1.1) := by
        rw [isStraightCorner_iff, hsrc_eq, hfst_t] at hstr_j
        rw [isStraightCorner_iff, hnext_i] at hstr_i
        rw [hstr_j, hstr_i, neg_neg]
      have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
      have hadj_a : T.graph.Adj (CT.chainDart i (k_idx - 1)).1.2
          (nextDart T (CT.chainDart j (t + 1))).1.2 := by
        have h := (nextDart T (CT.chainDart j (t + 1))).2; rwa [nextDart_src, hsrc_eq] at h
      have hadj_b := (CT.chainDart i (k_idx - 1)).2.symm
      have hdst_eq : (nextDart T (CT.chainDart j (t + 1))).1.2 =
          (CT.chainDart i (k_idx - 1)).1.1 :=
        noncrossing_dirAngle_inj hnc hadj_a hadj_b
          ((unitDir_eq_iff_dirAngle_eq (fun h ↦ hadj_a.ne (hnc_raw.2.1 h))
            (fun h ↦ hadj_b.ne (hnc_raw.2.1 h))).mp hsame_dir)
      have hsub_eq : CT.chainLen i - (t + 1) = k_idx - 1 := by omega
      exact ⟨by omega,
        by rw [hsub_eq, chainDart, Function.iterate_succ_apply' (nextDart T), nextDart_src]
           exact hsrc_eq,
        by rw [hsub_eq, chainDart, Function.iterate_succ_apply' (nextDart T)]; exact hdst_eq⟩
  have hpos_i := CT.chainLen_pos i
  obtain ⟨hle_last, hfst_last, hsnd_last⟩ := hmirror (CT.chainLen i - 1) (by omega)
  have hsub1 : CT.chainLen i - (CT.chainLen i - 1) = 1 := by omega
  rw [hsub1] at hfst_last hsnd_last
  have hsrc1 : (CT.chainDart i 1).1.1 = CT.vert i := by
    rw [chainDart, Function.iterate_one, nextDart_src]; rfl
  have hlen_eq : CT.chainLen j = CT.chainLen i := by
    have hdst_leaf : IsLeafVertex T (CT.chainDart j (CT.chainLen i)).1.2 := by
      rw [show CT.chainLen i = (CT.chainLen i - 1) + 1 by omega, hsnd_last, hsrc1]; exact hl0
    have hcor := (isCornerDart_iff T _).mp (isCornerDart_of_leaf hnc hdst_leaf)
    rcases eq_or_lt_of_le (show CT.chainLen i ≤ CT.chainLen j by omega) with hEq | hlt
    · exact hEq.symm
    · exact (hcor (CT.chain_mid_straight j (CT.chainLen i) hpos_i hlt)).elim
  have hloop : CT.dart (finRotate m j) = CT.dart i := by
    have hd_j : CT.dart (finRotate m j) =
        ⟨((CT.chainDart i 1).1.2, (CT.chainDart i 1).1.1), (CT.chainDart i 1).2.symm⟩ := by
      rw [← CT.chain_end j, hlen_eq, show CT.chainLen i = (CT.chainLen i - 1) + 1 by omega]
      exact Subtype.ext (Prod.ext hfst_last hsnd_last)
    have hnext_j : nextDart T (CT.dart (finRotate m j)) = CT.chainDart i 1 := by
      rw [hd_j]
      exact nextDart_at_leaf hnc (d := ⟨((CT.chainDart i 1).1.2, (CT.chainDart i 1).1.1),
        (CT.chainDart i 1).2.symm⟩) (show IsLeafVertex T (CT.chainDart i 1).1.1 by
          rw [hsrc1]; exact hl0)
    exact (nextDart T).injective hnext_j
  let E_all : Finset (Sym2 V) :=
    (Finset.Icc 1 (CT.chainLen i)).image
      (fun r ↦ s((CT.chainDart i r).1.1, (CT.chainDart i r).1.2))
  have hE_eq : ∀ e ∈ T.graph.edgeSet, e ∈ E_all := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.graph.Adj u v := (SimpleGraph.mem_edgeSet ..).mp he
      obtain ⟨k, hk⟩ := eulerTour_isCycle hnc (CT.dart i) (⟨(u, v), huv⟩ : TreeDart T)
      have hper : (nextDart T)^[CT.chainLen i + CT.chainLen i] (CT.dart i) = CT.dart i := by
        rw [Function.iterate_add_apply, CT.chain_end i, ← hlen_eq, CT.chain_end j, hloop]
      have hmod : ∀ n : ℕ, (nextDart T)^[n] (CT.dart i) =
          (nextDart T)^[n % (CT.chainLen i + CT.chainLen i)] (CT.dart i) := by
        intro n
        conv_lhs =>
          rw [← Nat.div_add_mod n (CT.chainLen i + CT.chainLen i), add_comm,
            Function.iterate_add_apply]
        have hmul : ∀ q : ℕ, (nextDart T)^[(CT.chainLen i + CT.chainLen i) * q] (CT.dart i) =
            CT.dart i := by
          intro q; induction q with
          | zero => simp
          | succ q' ihq => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ihq]
        rw [hmul]
      rw [hmod] at hk
      set r := k % (CT.chainLen i + CT.chainLen i)
      have hr_lt : r < CT.chainLen i + CT.chainLen i :=
        Nat.mod_lt _ (by have := CT.chainLen_pos i; omega)
      by_cases hr0 : r = 0
      · rw [hr0, Function.iterate_zero_apply] at hk
        have h1_eq : CT.chainDart i 1 =
            ⟨((CT.dart i).1.2, (CT.dart i).1.1), (CT.dart i).2.symm⟩ := by
          rw [chainDart, Function.iterate_one]; exact nextDart_at_leaf hnc hl0
        have h1 : (CT.chainDart i 1).1.2 = u := by
          rw [h1_eq]; exact congrArg (fun x : TreeDart T ↦ x.1.1) hk
        have h2 : (CT.chainDart i 1).1.1 = v := by
          rw [h1_eq]; exact congrArg (fun x : TreeDart T ↦ x.1.2) hk
        rw [show s(u, v) = s((CT.chainDart i 1).1.1, (CT.chainDart i 1).1.2) by
          rw [← h1, ← h2, Sym2.eq_swap]]
        exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, CT.chainLen_pos i⟩, rfl⟩
      · by_cases hr_le : r ≤ CT.chainLen i
        · have h1 : (CT.chainDart i r).1.1 = u := congrArg (fun x : TreeDart T ↦ x.1.1) hk
          have h2 : (CT.chainDart i r).1.2 = v := congrArg (fun x : TreeDart T ↦ x.1.2) hk
          rw [← h1, ← h2]
          exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega, hr_le⟩, rfl⟩
        · set t := r - CT.chainLen i - 1
          have ht : t < CT.chainLen i := by omega
          have hstep : (nextDart T)^[r] (CT.dart i) = CT.chainDart j (t + 1) := by
            rw [show r = (t + 1) + CT.chainLen i by omega, Function.iterate_add_apply,
              CT.chain_end i]; rfl
          rw [hstep] at hk
          obtain ⟨_, hfst, hsnd⟩ := hmirror t ht
          have h1 : (CT.chainDart i (CT.chainLen i - t)).1.2 = u :=
            hfst.symm.trans (congrArg (fun x : TreeDart T ↦ x.1.1) hk)
          have h2 : (CT.chainDart i (CT.chainLen i - t)).1.1 = v :=
            hsnd.symm.trans (congrArg (fun x : TreeDart T ↦ x.1.2) hk)
          rw [show s(u, v) = s((CT.chainDart i (CT.chainLen i - t)).1.1,
              (CT.chainDart i (CT.chainLen i - t)).1.2) by rw [← h1, ← h2, Sym2.eq_swap]]
          exact Finset.mem_image.mpr
            ⟨CT.chainLen i - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  let seg₁ : TreeSegment V := { startV := CT.vert i, endV := CT.vert j, edges := E_all }
  have hM₁ : IsSegmentPartition T (fun _ : Fin 1 ↦ seg₁) := by
    rw [isSegmentPartition_iff]
    refine ⟨fun _ ↦ ⟨fun hEq ↦ (CT.chain_endpoints_dir hnc i).1 (congrArg T.pos hEq),
      fun e he ↦ ?_, ?_, ?_⟩, fun e he ↦ ⟨0, hE_eq e he, fun y _ ↦ Subsingleton.elim y 0⟩,
        fun a b hne ↦ (hne (Subsingleton.elim a b)).elim⟩
    · rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
      exact (SimpleGraph.mem_edgeSet ..).mpr (CT.chainDart i r).2
    · exact ⟨s((CT.chainDart i 1).1.1, (CT.chainDart i 1).1.2),
        Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, CT.chainLen_pos i⟩, rfl⟩⟩
    · change (⋃ e ∈ E_all, T.sym2Segment e) = CT.chainSeg i
      rw [CT.chainSeg_eq_biUnion hnc i]
      ext z; simp only [Set.mem_iUnion, exists_prop, E_all, Finset.mem_image]
      constructor
      · rintro ⟨e, ⟨r, hr, rfl⟩, hz⟩
        exact ⟨r, hr, by simpa [GeometricTree.sym2Segment_mk] using hz⟩
      · rintro ⟨r, hr, hz⟩
        exact ⟨s((CT.chainDart i r).1.1, (CT.chainDart i r).1.2), ⟨r, hr, rfl⟩,
          by simpa [GeometricTree.sym2Segment_mk] using hz⟩
  exact ((isMinimalSegmentPartition_iff T M).mp hmin).2 1 (by omega) (fun _ ↦ seg₁) hM₁

end CornerTour

end CornerChains

end Papers.arxiv_2303_04350
