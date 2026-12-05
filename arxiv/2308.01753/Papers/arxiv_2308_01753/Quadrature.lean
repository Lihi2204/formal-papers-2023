module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01753.Setup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Quadratures: Planar Uniform Circle and Reweighting

Formalization of the two-dimensional uniform quadrature and general grid-reweighting constructions
from Section 8 ("Approximating the mean width", `\label{sec:quadraturecomp}`) of Sande and Wind,
*"Minimal Convex Environmental Contours"* (`arXiv:2308.01753`):

- **Uniform planar circle quadrature**: `circleUniformPt`, `circleUniformPt_coe`,
  `isEpsilonAccurate_circleUniform` ($\pi / (2m)$-accuracy), and
  `dispersion_circleUniform_lt` (dispersion $2 \sin(\pi / (2m)) < \pi / m$ for $m \ge 1$).
- **Reweighting a low-dispersion grid from an accurate quadrature**: `reweightWeightsOf`,
  `isEpsilonAccurate_reweight_of_le_dispersion`, `isEpsilonAccurate_reweight_of_closest`,
  `closestIdx` (actual nearest-neighbor selector via `Finset.exists_min_image`),
  `norm_sub_closestIdx_le`, `reweightWeights`, and `isEpsilonAccurate_reweight` proving
  $(\delta + \varepsilon(1 + \delta))$-accuracy.

## Main declarations

- `circleUniformPt`, `isEpsilonAccurate_circleUniform`, `dispersion_circleUniform_eq`,
  `dispersion_circleUniform_lt`.
- `reweightWeightsOf`, `isEpsilonAccurate_reweight_of_le_dispersion`,
  `isEpsilonAccurate_reweight_of_closest`, `closestIdx`, `norm_sub_closestIdx_le`,
  `reweightWeights`, `isEpsilonAccurate_reweight`
  (all in `Papers.«arxiv-2308.01753»`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`, Section 8):

- Uniform 2D circle quadrature: `circleUniformPt`, `isEpsilonAccurate_circleUniform`,
  `dispersion_circleUniform_eq`, `dispersion_circleUniform_lt`.
- Reweighting proposition (unnumbered Proposition, lines 1543–1568): `reweightWeightsOf`,
  `isEpsilonAccurate_reweight_of_closest`, `isEpsilonAccurate_reweight_of_le_dispersion`,
  `closestIdx`, `norm_sub_closestIdx_le`, `reweightWeights`, `isEpsilonAccurate_reweight`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Real Filter
open scoped InnerProductSpace Matrix BigOperators ENNReal Topology

namespace Papers.arxiv_2308_01753

/-! ### 1. Uniform Quadrature in Two Dimensions -/

section UniformCircle

/-- The $i$-th uniform circle direction $(\cos(2\pi i / m), \sin(2\pi i / m)) \in S^1$. -/
def circleUniformPt (m : ℕ) (i : Fin m) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * (i : ℝ) / m),
      Real.sin (2 * Real.pi * (i : ℝ) / m)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩

/-- Definitional unfolding of `circleUniformPt`. -/
theorem circleUniformPt_def (m : ℕ) (i : Fin m) :
    (circleUniformPt m i : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * (i : ℝ) / m),
        Real.sin (2 * Real.pi * (i : ℝ) / m)] := rfl

/-- Coordinates of `circleUniformPt m i`. -/
@[simp, grind =]
theorem circleUniformPt_coe (m : ℕ) (i : Fin m) :
    (circleUniformPt m i : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * (i : ℝ) / m),
        Real.sin (2 * Real.pi * (i : ℝ) / m)] := rfl

private lemma circleUniformPt_eq_circleSphereHomeomorph (m : ℕ) (i : Fin m) :
    circleUniformPt m i =
      TauCeti.circleSphereHomeomorph
        ((2 * Real.pi * (i : ℝ) / m : ℝ) : AddCircle (2 * Real.pi)) := by
  ext k
  change (WithLp.toLp 2 ![Real.cos (2 * Real.pi * (i : ℝ) / m),
      Real.sin (2 * Real.pi * (i : ℝ) / m)] : EuclideanSpace ℝ (Fin 2)) k =
    ((TauCeti.circleSphereHomeomorph
        ((2 * Real.pi * (i : ℝ) / m : ℝ) : AddCircle (2 * Real.pi)) :
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2)) k
  rw [TauCeti.circleSphereHomeomorph_coe]

private lemma norm_circleSphereHomeomorph_sub_eq (a b : ℝ) :
    ‖(TauCeti.circleSphereHomeomorph (a : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2)) -
      (TauCeti.circleSphereHomeomorph (b : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2))‖ =
      2 * |Real.sin ((a - b) / 2)| := by
  have ha : (TauCeti.circleSphereHomeomorph (a : AddCircle (2 * Real.pi)) :
      EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![Real.cos a, Real.sin a] :=
    TauCeti.circleSphereHomeomorph_coe a
  have hb : (TauCeti.circleSphereHomeomorph (b : AddCircle (2 * Real.pi)) :
      EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![Real.cos b, Real.sin b] :=
    TauCeti.circleSphereHomeomorph_coe b
  rw [ha, hb, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hid : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (2 * Real.sin ((a - b) / 2)) ^ 2 := by
    have hcos : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have hsq := Real.sin_sq_eq_half_sub ((a - b) / 2)
      rw [two_mul, add_halves] at hsq
      linarith
    have hadd : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
    have haddb : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
    have hsub : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b :=
      Real.cos_sub a b
    linarith
  rw [hid, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos zero_lt_two]

private lemma norm_circleSphereHomeomorph_sub_le_abs (a b : ℝ) :
    ‖(TauCeti.circleSphereHomeomorph (a : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2)) -
      (TauCeti.circleSphereHomeomorph (b : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2))‖ ≤
      |a - b| := by
  rw [norm_circleSphereHomeomorph_sub_eq]
  calc 2 * |Real.sin ((a - b) / 2)|
      ≤ 2 * |(a - b) / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = |a - b| := by rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring

private lemma circleUniform_midpoint_bound {m : ℕ} [NeZero m] (θ : ℝ) :
    ∃ i : Fin m, ∃ k : ℤ,
      |(θ - k * (2 * Real.pi)) - 2 * Real.pi * (i : ℝ) / m| ≤ Real.pi / m := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let r : ℝ := θ * (m / (2 * Real.pi))
  let n : ℤ := round r
  have hrn : |r - n| ≤ 1 / 2 := abs_sub_round r
  let k : ℤ := n / (m : ℤ)
  let j : ℤ := n % (m : ℤ)
  have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr (NeZero.pos m)
  have hj_nonneg : 0 ≤ j := Int.emod_nonneg n hmZ.ne'
  have hj_lt : j < m := Int.emod_lt_of_pos n hmZ
  let i : Fin m := ⟨j.toNat, by omega⟩
  have hi_eq : (i : ℝ) = (j : ℝ) := by
    dsimp [i]
    exact_mod_cast Int.toNat_of_nonneg hj_nonneg
  have hn_eq : (n : ℝ) = (k : ℝ) * m + (i : ℝ) := by
    rw [hi_eq]
    have hdiv : (m : ℤ) * k + j = n := Int.mul_ediv_add_emod n m
    have hdivR : (m : ℝ) * (k : ℝ) + (j : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
    linarith
  refine ⟨i, k, ?_⟩
  have hdiff : (θ - k * (2 * Real.pi)) - 2 * Real.pi * (i : ℝ) / m =
      (2 * Real.pi / m) * (r - n) := by
    rw [hn_eq]
    dsimp [r]
    field_simp
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  calc (2 * Real.pi / m) * |r - n|
      ≤ (2 * Real.pi / m) * (1 / 2) := mul_le_mul_of_nonneg_left hrn (by positivity)
    _ = Real.pi / m := by ring

private lemma circleUniform_norm_sub_le {m : ℕ} [NeZero m]
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ i : Fin m, ‖x.1 - (circleUniformPt m i).1‖ ≤ 2 * Real.sin (Real.pi / (2 * m)) := by
  let y : AddCircle (2 * Real.pi) := TauCeti.circleSphereHomeomorph.symm x
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective y
  have hx_eq : x = TauCeti.circleSphereHomeomorph (t : AddCircle (2 * Real.pi)) := by
    rw [ht]; exact (TauCeti.circleSphereHomeomorph.apply_symm_apply x).symm
  obtain ⟨i, k, hik⟩ := circleUniform_midpoint_bound (m := m) t
  have hper : (t : AddCircle (2 * Real.pi)) =
      ((t - k * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) := by
    have hsub : ((t - k * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
        (t : AddCircle (2 * Real.pi)) - k • ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
      simp
    rw [hsub, AddCircle.coe_period, smul_zero, sub_zero]
  refine ⟨i, ?_⟩
  rw [hx_eq, hper, circleUniformPt_eq_circleSphereHomeomorph, norm_circleSphereHomeomorph_sub_eq]
  have hhalf : |(t - k * (2 * Real.pi) - 2 * Real.pi * (i : ℝ) / m) / 2| ≤
      Real.pi / (2 * m) := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    calc |t - k * (2 * Real.pi) - 2 * Real.pi * (i : ℝ) / m| / 2
        ≤ (Real.pi / m) / 2 := div_le_div_of_nonneg_right hik zero_le_two
      _ = Real.pi / (2 * m) := by ring
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos m)
  have hpi2 : Real.pi / (2 * (m : ℝ)) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hsin : |Real.sin ((t - k * (2 * Real.pi) - 2 * Real.pi * (i : ℝ) / m) / 2)| ≤
      Real.sin (Real.pi / (2 * m)) := by
    let α : ℝ := (t - k * (2 * Real.pi) - 2 * Real.pi * (i : ℝ) / m) / 2
    have hα_abs : |α| ≤ Real.pi / (2 * m) := hhalf
    have hpi_le : |α| ≤ Real.pi := hα_abs.trans (hpi2.trans (by linarith [Real.pi_pos]))
    have habs_sin : |Real.sin α| = Real.sin |α| := by
      rcases le_total 0 α with h0 | h0
      · have hα_pi : α ≤ Real.pi := (le_abs_self α).trans hpi_le
        rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hα_pi)]
      · have hα_pi : -α ≤ Real.pi := (neg_le_abs α).trans hpi_le
        rw [abs_of_nonpos h0, ← abs_neg (Real.sin α), ← Real.sin_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0) hα_pi)]
    rw [habs_sin]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, abs_nonneg α]) hpi2 hα_abs
  exact mul_le_mul_of_nonneg_left hsin zero_le_two

/-- Exact dispersion of the uniform circle quadrature is $2 \sin(\pi / (2m))$ for $m \ge 1$. -/
theorem dispersion_circleUniform_eq (m : ℕ) [NeZero m] :
    dispersion (Set.range (circleUniformPt m)) = 2 * Real.sin (Real.pi / (2 * m)) := by
  have hpi2 : Real.pi / (2 * (m : ℝ)) ≤ Real.pi / 2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos m)
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * m)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (hpi2.trans (by linarith [Real.pi_pos]))
  refine le_antisymm ?_ ?_
  · refine dispersion_le_of_forall_exists_norm_sub_le (mul_nonneg zero_le_two hsin_nn) fun x ↦ ?_
    obtain ⟨i, hi⟩ := circleUniform_norm_sub_le (m := m) x
    exact ⟨circleUniformPt m i, ⟨i, rfl⟩, hi⟩
  · let x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      TauCeti.circleSphereHomeomorph ((Real.pi / m : ℝ) : AddCircle (2 * Real.pi))
    have hle_inf : 2 * Real.sin (Real.pi / (2 * m)) ≤
        sInf ((fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ‖x.1 - v.1‖) ''
          Set.range (circleUniformPt m)) := by
      refine le_csInf ((Set.range_nonempty _).image _) ?_
      rintro _ ⟨v, ⟨i, rfl⟩, rfl⟩
      rw [circleUniformPt_eq_circleSphereHomeomorph]
      change 2 * Real.sin (Real.pi / (2 * m)) ≤
        ‖(TauCeti.circleSphereHomeomorph ((Real.pi / m : ℝ) : AddCircle (2 * Real.pi)) :
            EuclideanSpace ℝ (Fin 2)) -
          (TauCeti.circleSphereHomeomorph ((2 * Real.pi * (i : ℝ) / m : ℝ) :
            AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2))‖
      rw [norm_circleSphereHomeomorph_sub_eq]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
      have harg : (Real.pi / m - 2 * Real.pi * (i : ℝ) / m) / 2 =
          Real.pi / (2 * m) - (i : ℝ) * Real.pi / m := by ring
      rw [harg]
      have hle_sin : ∀ k : ℕ, k < m →
          Real.sin (Real.pi / (2 * m)) ≤ |Real.sin (Real.pi / (2 * m) - k * Real.pi / m)| := by
        intro k hk
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [abs_of_nonneg hsin_nn]
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
          have hk_le : (k : ℝ) ≤ (m : ℝ) - 1 := by
            have hk_nat : k ≤ m - 1 := Nat.le_pred_of_lt hk
            have hm1 : 1 ≤ m := NeZero.pos m
            have hk_cast : (k : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hk_nat
            rwa [Nat.cast_sub hm1, Nat.cast_one] at hk_cast
          let α : ℝ := k * Real.pi / m - Real.pi / (2 * m)
          have hα_pos : Real.pi / (2 * m) ≤ α := by
            dsimp [α]
            have : (1 : ℝ) * Real.pi / m ≤ k * Real.pi / m :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le) hm.le
            linarith [show (1 : ℝ) * Real.pi / m - Real.pi / (2 * m) = Real.pi / (2 * m) by ring]
          have hα_le : α ≤ Real.pi - Real.pi / (2 * m) := by
            dsimp [α]
            have h1 : (k : ℝ) * Real.pi / m ≤ ((m : ℝ) - 1) * Real.pi / m :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le Real.pi_pos.le) hm.le
            have hm_eq : ((m : ℝ) - 1) * Real.pi / m - Real.pi / (2 * m) =
                Real.pi - 3 * Real.pi / (2 * m) := by field_simp; ring
            have hpos3 : Real.pi / (2 * (m : ℝ)) ≤ 3 * Real.pi / (2 * m) := by
              have : 0 ≤ Real.pi / (2 * (m : ℝ)) := by positivity
              linarith [show 3 * Real.pi / (2 * (m : ℝ)) = 3 * (Real.pi / (2 * m)) by ring]
            linarith
          have hneg : Real.sin (Real.pi / (2 * m) - k * Real.pi / m) = -Real.sin α := by
            rw [← Real.sin_neg]; congr 1; dsimp [α]; ring
          have hpi_le : Real.pi - Real.pi / (2 * m) ≤ Real.pi := by
            linarith [show (0 : ℝ) < Real.pi / (2 * m) by positivity]
          rw [hneg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (le_trans (by positivity) hα_pos) (hα_le.trans hpi_le))]
          rcases le_or_gt α (Real.pi / 2) with hα2 | hα2
          · exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi / (2 * m) by positivity])
              hα2 hα_pos
          · rw [← Real.sin_pi_sub α]
            have hpi_sub : Real.pi / (2 * m) ≤ Real.pi - α := by linarith
            have hpi_sub_le : Real.pi - α ≤ Real.pi / 2 := by linarith
            have hneg_pi2 : -(Real.pi / 2) ≤ Real.pi / (2 * m) := by
              have : 0 ≤ Real.pi / (2 * m) := by positivity
              linarith [Real.pi_pos]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two hneg_pi2 hpi_sub_le hpi_sub
      exact hle_sin i.1 i.2
    have hbdd_top : BddAbove ((fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        sInf ((fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ‖u.1 - v.1‖) ''
          Set.range (circleUniformPt m))) '' Set.univ) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨u, -, rfl⟩
      have hbdd : BddBelow ((fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ‖u.1 - v.1‖) ''
          Set.range (circleUniformPt m)) :=
        ⟨0, by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg _⟩
      exact (csInf_le hbdd ⟨circleUniformPt m 0, ⟨0, rfl⟩, rfl⟩).trans
        ((norm_sub_le u.1 (circleUniformPt m 0).1).trans_eq (by
          rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere]; norm_num))
    rw [dispersion_def]
    exact hle_inf.trans (le_csSup hbdd_top ⟨x, mem_univ _, rfl⟩)

/-- The dispersion of the uniform circle quadrature is strictly less than $\pi / m$ for $m \ge 1$.
-/
theorem dispersion_circleUniform_lt (m : ℕ) [NeZero m] :
    dispersion (Set.range (circleUniformPt m)) < Real.pi / m := by
  rw [dispersion_circleUniform_eq]
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hx : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  calc 2 * Real.sin (Real.pi / (2 * m))
      < 2 * (Real.pi / (2 * m)) := mul_lt_mul_of_pos_left (Real.sin_lt hx) zero_lt_two
    _ = Real.pi / m := by ring

private lemma uniformSphereMeasure_finTwo_eq_integral
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (hf : Continuous f) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩
  rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable hf.aestronglyMeasurable,
    AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0]
  simp only [zero_add]

private lemma intervalIntegral_circle_split_centered {m : ℕ} [NeZero m] (g : ℝ → ℝ)
    (hg : Continuous g) (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, g θ =
      ∑ i : Fin m,
        ∫ θ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
          (2 * Real.pi * (i : ℝ) / m + Real.pi / m), g θ := by
  let a : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / m - Real.pi / m
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have ha0 : a 0 = -(Real.pi / m) := by dsimp [a]; ring
  have ham : a m = a 0 + 2 * Real.pi := by
    dsimp [a]; field_simp; ring
  have hshift := hper.intervalIntegral_add_eq 0 (a 0)
  rw [zero_add, ← ham] at hshift
  rw [hshift,
    ← intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := m)
      (fun k _ ↦ hg.intervalIntegrable _ _)]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : a k = 2 * Real.pi * (k : ℝ) / m - Real.pi / m := rfl
  have h2 : a (k + 1) = 2 * Real.pi * (k : ℝ) / m + Real.pi / m := by
    dsimp [a]; push_cast; ring
  rw [h1, h2]

private lemma abs_integral_centered_arc_sub_le (L : ℝ) (hL : 0 ≤ L)
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
    (hlip : ∀ x y, |f x - f y| ≤ L * ‖x.1 - y.1‖) (m : ℕ) [NeZero m] (i : Fin m) :
    |∫ θ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
        (2 * Real.pi * (i : ℝ) / m + Real.pi / m),
        (f (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) -
          f (circleUniformPt m i))| ≤
      2 * L * (Real.pi / (2 * m)) * (Real.pi / m) := by
  let c : ℝ := 2 * Real.pi * (i : ℝ) / m
  let h : ℝ := Real.pi / m
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hh : 0 ≤ h := by positivity
  let φ : ℝ → ℝ := fun θ ↦
    f (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) - f (circleUniformPt m i)
  have hcont : Continuous φ :=
    ((continuous_of_sphere_lipschitz hL hlip).comp
      (TauCeti.circleSphereHomeomorph.continuous.comp (AddCircle.continuous_mk' _))).sub
      continuous_const
  have hint : ∀ u v : ℝ, IntervalIntegrable φ volume u v := fun u v ↦ hcont.intervalIntegrable u v
  have hshift : ∫ θ in c - h..c + h, φ θ = ∫ t in -h..h, φ (c + t) := by
    rw [show c - h = c + (-h) by ring, ← intervalIntegral.integral_comp_add_left φ c]
  have hsplit : ∫ t in -h..h, φ (c + t) =
      (∫ t in -h..0, φ (c + t)) + ∫ t in 0..h, φ (c + t) := by
    have h1 : IntervalIntegrable (fun t ↦ φ (c + t)) volume (-h) 0 := by
      simpa using (hint (c + -h) (c + 0)).comp_add_left c
    have h2 : IntervalIntegrable (fun t ↦ φ (c + t)) volume 0 h := by
      simpa using (hint (c + 0) (c + h)).comp_add_left c
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hneg_part : ∫ t in -h..0, φ (c + t) = ∫ t in 0..h, φ (c - t) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun t ↦ φ (c + t)) (a := 0) (b := h)
    simpa [sub_eq_add_neg, neg_zero] using hcomp.symm
  have hbound_pos : ∀ t ∈ Icc (0 : ℝ) h, |φ (c + t)| ≤ L * t := fun t ht ↦ by
    dsimp [φ]
    rw [circleUniformPt_eq_circleSphereHomeomorph]
    refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    calc ‖(TauCeti.circleSphereHomeomorph ((c + t : ℝ) : AddCircle (2 * Real.pi)) :
            EuclideanSpace ℝ (Fin 2)) -
          (TauCeti.circleSphereHomeomorph ((c : ℝ) : AddCircle (2 * Real.pi)) :
            EuclideanSpace ℝ (Fin 2))‖
        ≤ |(c + t) - c| := norm_circleSphereHomeomorph_sub_le_abs (c + t) c
      _ = t := by rw [add_sub_cancel_left, abs_of_nonneg ht.1]
  have hbound_neg : ∀ t ∈ Icc (0 : ℝ) h, |φ (c - t)| ≤ L * t := fun t ht ↦ by
    dsimp [φ]
    rw [circleUniformPt_eq_circleSphereHomeomorph]
    refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    calc ‖(TauCeti.circleSphereHomeomorph ((c - t : ℝ) : AddCircle (2 * Real.pi)) :
            EuclideanSpace ℝ (Fin 2)) -
          (TauCeti.circleSphereHomeomorph ((c : ℝ) : AddCircle (2 * Real.pi)) :
            EuclideanSpace ℝ (Fin 2))‖
        ≤ |(c - t) - c| := norm_circleSphereHomeomorph_sub_le_abs (c - t) c
      _ = t := by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg ht.1]
  have hI1 : |∫ t in 0..h, φ (c + t)| ≤ L * (h ^ 2 / 2) := by
    calc |∫ t in 0..h, φ (c + t)|
        ≤ ∫ t in 0..h, |φ (c + t)| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ φ (c + t)) hh
      _ ≤ ∫ t in 0..h, L * t := by
          have hint1 : IntervalIntegrable (fun t ↦ |φ (c + t)|) volume 0 h := by
            simpa using ((hint (c + 0) (c + h)).comp_add_left c).norm
          refine intervalIntegral.integral_mono_on hh hint1
            ((continuous_const_mul L).intervalIntegrable 0 h) fun t ht ↦ hbound_pos t ht
      _ = L * ∫ t in 0..h, t := intervalIntegral.integral_const_mul L (fun t ↦ t)
      _ = L * (h ^ 2 / 2) := by simp [integral_id, sub_zero]
  have hI2 : |∫ t in 0..h, φ (c - t)| ≤ L * (h ^ 2 / 2) := by
    calc |∫ t in 0..h, φ (c - t)|
        ≤ ∫ t in 0..h, |φ (c - t)| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ φ (c - t)) hh
      _ ≤ ∫ t in 0..h, L * t := by
          refine intervalIntegral.integral_mono_on hh
            ((hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _).norm
            ((continuous_const_mul L).intervalIntegrable 0 h) fun t ht ↦ hbound_neg t ht
      _ = L * ∫ t in 0..h, t := intervalIntegral.integral_const_mul L (fun t ↦ t)
      _ = L * (h ^ 2 / 2) := by simp [integral_id, sub_zero]
  rw [hshift, hsplit, hneg_part]
  calc |(∫ t in 0..h, φ (c - t)) + ∫ t in 0..h, φ (c + t)|
      ≤ |∫ t in 0..h, φ (c - t)| + |∫ t in 0..h, φ (c + t)| := abs_add_le _ _
    _ ≤ L * (h ^ 2 / 2) + L * (h ^ 2 / 2) := add_le_add hI2 hI1
    _ = 2 * L * (Real.pi / (2 * m)) * (Real.pi / m) := by dsimp [h]; ring

/-- The uniform planar quadrature `{(circleUniformPt m i, 1 / m)}_{i=1}^m` is $\pi / (2m)$-
accurate for $m \ge 1$. -/
theorem isEpsilonAccurate_circleUniform (m : ℕ) [NeZero m] :
    IsEpsilonAccurate (circleUniformPt m) (fun _ ↦ (1 : ℝ) / m) (Real.pi / (2 * m)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨fun _ ↦ by positivity, fun L f hL hlip ↦ ?_⟩
  have hf_cont : Continuous f := continuous_of_sphere_lipschitz hL hlip
  rw [uniformSphereMeasure_finTwo_eq_integral f hf_cont]
  let g : ℝ → ℝ := fun θ ↦ f (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)))
  have hg_cont : Continuous g :=
    hf_cont.comp (TauCeti.circleSphereHomeomorph.continuous.comp (AddCircle.continuous_mk' _))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp [g]
    simp only [AddCircle.coe_period, add_zero]
  rw [intervalIntegral_circle_split_centered (m := m) g hg_cont hg_per]
  have hsum_eq : ∑ i : Fin m, f (circleUniformPt m i) * ((1 : ℝ) / m) =
      (2 * Real.pi)⁻¹ * ∑ i : Fin m,
        ∫ _ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
          (2 * Real.pi * (i : ℝ) / m + Real.pi / m), f (circleUniformPt m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : (2 * Real.pi * (i : ℝ) / m + Real.pi / m) -
        (2 * Real.pi * (i : ℝ) / m - Real.pi / m) = 2 * Real.pi / m := by ring
    rw [hlen]
    field_simp
  rw [hsum_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos),
    ← Finset.sum_sub_distrib]
  have hsub_int : ∀ i : Fin m,
      (∫ θ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
          (2 * Real.pi * (i : ℝ) / m + Real.pi / m), g θ) -
        (∫ _ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
          (2 * Real.pi * (i : ℝ) / m + Real.pi / m), f (circleUniformPt m i)) =
      ∫ θ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
        (2 * Real.pi * (i : ℝ) / m + Real.pi / m), (g θ - f (circleUniformPt m i)) := fun i ↦
    (intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)).symm
  simp_rw [hsub_int]
  have hsum_abs : |∑ i : Fin m, ∫ θ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
      (2 * Real.pi * (i : ℝ) / m + Real.pi / m), (g θ - f (circleUniformPt m i))| ≤
      ∑ i : Fin m, |∫ θ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
        (2 * Real.pi * (i : ℝ) / m + Real.pi / m), (g θ - f (circleUniformPt m i))| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ i : Fin m,
      |∫ θ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
        (2 * Real.pi * (i : ℝ) / m + Real.pi / m), (g θ - f (circleUniformPt m i))| ≤
      2 * L * (Real.pi / (2 * m)) * (Real.pi / m) := fun i ↦
    abs_integral_centered_arc_sub_le L hL f hlip m i
  calc (2 * Real.pi)⁻¹ *
        |∑ i : Fin m, ∫ θ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
          (2 * Real.pi * (i : ℝ) / m + Real.pi / m), (g θ - f (circleUniformPt m i))|
      ≤ (2 * Real.pi)⁻¹ * ∑ i : Fin m, |∫ θ in (2 * Real.pi * (i : ℝ) / m - Real.pi / m)..
          (2 * Real.pi * (i : ℝ) / m + Real.pi / m), (g θ - f (circleUniformPt m i))| := by
        gcongr
    _ ≤ (2 * Real.pi)⁻¹ * ∑ _ : Fin m, (2 * L * (Real.pi / (2 * m)) * (Real.pi / m)) := by
        gcongr with i _; exact hterm i
    _ = (Real.pi / (2 * m)) * L := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ ≤ (Real.pi / (2 * m)) * (L + sphereSupNorm f) := by
        have hsn := sphereSupNorm_nonneg f
        have : 0 ≤ Real.pi / (2 * (m : ℝ)) := by positivity
        nlinarith

end UniformCircle

/-! ### 2. Transforming Any Low-Dispersion Grid into an Accurate Quadrature -/

section Reweight

/-- Reweighted quadrature weights $w_i = \sum_{j : p_j = i} z_j$ associated with an arbitrary
index assignment $p : \mathrm{Fin}\,k \to \mathrm{Fin}\,m$. -/
def reweightWeightsOf {m k : ℕ} (p : Fin k → Fin m) (z : Fin k → ℝ) : Fin m → ℝ :=
  fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ p j = i), z j

/-- Definitional unfolding of `reweightWeightsOf`. -/
theorem reweightWeightsOf_def {m k : ℕ} (p : Fin k → Fin m) (z : Fin k → ℝ) (i : Fin m) :
    reweightWeightsOf p z i = ∑ j ∈ Finset.univ.filter (fun j ↦ p j = i), z j := rfl

/-- Reweighting an $\varepsilon$-accurate quadrature $\{(v_j, z_j)\}_{j=1}^k$ onto a grid
$(u_i)_{i=1}^m$ of dispersion $\delta$ along any assignment
$p : \mathrm{Fin}\,k \to \mathrm{Fin}\,m$ satisfying $\|v_j - u_{p_j}\| \le \delta$ yields a
$(\delta + \varepsilon(1 + \delta))$-accurate quadrature. -/
theorem isEpsilonAccurate_reweight_of_le_dispersion {N m k : ℕ} [NeZero N] [NeZero m]
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (z : Fin k → ℝ)
    (p : Fin k → Fin m) {ε : ℝ} (hz : IsEpsilonAccurate v z ε)
    (hp : ∀ j, ‖(v j).1 - (u (p j)).1‖ ≤ dispersion (Set.range u)) :
    IsEpsilonAccurate u (reweightWeightsOf p z)
      (dispersion (Set.range u) + ε * (1 + dispersion (Set.range u))) := by
  refine ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ hz.weight_nonneg j, fun L f hL hlip ↦ ?_⟩
  set δ := dispersion (Set.range u)
  have hδ : 0 ≤ δ := dispersion_nonneg (Set.range_nonempty u)
  have hε : 0 ≤ ε := hz.nonneg
  have hsplit : ∑ i : Fin m, f (u i) * reweightWeightsOf p z i =
      ∑ j : Fin k, f (v j) * z j + ∑ j : Fin k, z j * (f (u (p j)) - f (v j)) := by
    have hleft : ∑ i : Fin m, f (u i) * reweightWeightsOf p z i =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ p j = i),
          (f (v j) * z j + z j * (f (u i) - f (v j))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [reweightWeightsOf_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hinner : ∀ i : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j ↦ p j = i),
          (f (v j) * z j + z j * (f (u i) - f (v j))) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ p j = i),
          (f (v j) * z j + z j * (f (u (p j)) - f (v j))) := fun i ↦
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hleft]
    simp_rw [hinner, Finset.sum_fiberwise (Finset.univ : Finset (Fin k)) p,
      Finset.sum_add_distrib]
  have hpert : |∑ j : Fin k, z j * (f (u (p j)) - f (v j))| ≤
      δ * L * (1 + ε) := by
    calc |∑ j : Fin k, z j * (f (u (p j)) - f (v j))|
        ≤ ∑ j : Fin k, |z j * (f (u (p j)) - f (v j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, z j * (L * δ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hz.weight_nonneg j)]
          refine mul_le_mul_of_nonneg_left ?_ (hz.weight_nonneg j)
          refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
          rw [norm_sub_rev]
          exact hp j
      _ = (∑ j : Fin k, z j) * (L * δ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + ε) * (L * δ) := by
          have hz_le := hz.sum_weights_le
          have hLδ : 0 ≤ L * δ := mul_nonneg hL hδ
          exact mul_le_mul_of_nonneg_right hz_le hLδ
      _ = δ * L * (1 + ε) := by ring
  have hint_err := hz.abs_integral_sub_sum_le hL hlip
  rw [hsplit]
  have heq : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) -
      (∑ j : Fin k, f (v j) * z j +
        ∑ j : Fin k, z j * (f (u (p j)) - f (v j))) =
      (∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) -
        ∑ j : Fin k, f (v j) * z j) -
      ∑ j : Fin k, z j * (f (u (p j)) - f (v j)) := by ring
  rw [heq]
  have hsn : 0 ≤ sphereSupNorm f := sphereSupNorm_nonneg f
  calc |(∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) -
        ∑ j : Fin k, f (v j) * z j) -
        ∑ j : Fin k, z j * (f (u (p j)) - f (v j))|
      ≤ |∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) -
          ∑ j : Fin k, f (v j) * z j| +
        |∑ j : Fin k, z j * (f (u (p j)) - f (v j))| := abs_sub _ _
    _ ≤ ε * (L + sphereSupNorm f) + δ * L * (1 + ε) := add_le_add hint_err hpert
    _ = ε * (L + sphereSupNorm f) + δ * (1 + ε) * L := by ring
    _ ≤ ε * (L + sphereSupNorm f) + δ * (1 + ε) * (L + sphereSupNorm f) := by
        have hδ1 : 0 ≤ δ * (1 + ε) := mul_nonneg hδ (by linarith)
        gcongr; linarith
    _ = (δ + ε * (1 + δ)) * (L + sphereSupNorm f) := by ring

/-- **Reweighting Proposition (Section 8, `main.tex:1543–1545`)**: for any $\varepsilon$-accurate
quadrature $\{(v_j, z_j)\}_{j=1}^k$, any grid $(u_i)_{i=1}^m$ of dispersion $\delta$, and **any**
nearest-neighbor assignment $p : \mathrm{Fin}\,k \to \mathrm{Fin}\,m$ satisfying
$\|v_j - u_{p_j}\| \le \|v_j - u_i\|$ for all $j, i$, the reweighted quadrature
$\{(u_i, \sum_{j : p_j = i} z_j)\}_{i=1}^m$ is $(\delta + \varepsilon(1 + \delta))$-accurate. -/
theorem isEpsilonAccurate_reweight_of_closest {N m k : ℕ} [NeZero N] [NeZero m]
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (z : Fin k → ℝ)
    (p : Fin k → Fin m) {ε : ℝ} (hz : IsEpsilonAccurate v z ε)
    (hmin : ∀ j i, ‖(v j).1 - (u (p j)).1‖ ≤ ‖(v j).1 - (u i).1‖) :
    IsEpsilonAccurate u (reweightWeightsOf p z)
      (dispersion (Set.range u) + ε * (1 + dispersion (Set.range u))) := by
  refine isEpsilonAccurate_reweight_of_le_dispersion u v z p hz fun j ↦ ?_
  obtain ⟨i₀, hi₀⟩ := exists_norm_sub_le_dispersion u (v j)
  exact (hmin j i₀).trans hi₀

/-- Choose an index $i \in \mathrm{Fin}\,m$ minimizing $\|v - u_i\|$. -/
def closestIdx {N m : ℕ} [NeZero m] (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) : Fin m :=
  Classical.choose
    (Finset.exists_min_image (Finset.univ : Finset (Fin m))
      (fun i ↦ ‖v.1 - (u i).1‖) Finset.univ_nonempty)

/-- Definitional unfolding of `closestIdx`. -/
theorem closestIdx_def {N m : ℕ} [NeZero m] (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    closestIdx u v = Classical.choose
      (Finset.exists_min_image (Finset.univ : Finset (Fin m))
        (fun i ↦ ‖v.1 - (u i).1‖) Finset.univ_nonempty) := rfl

/-- `closestIdx u v` minimizes the Euclidean distance $\|v - u_i\|$ over all
$i \in \mathrm{Fin}\,m$. -/
theorem norm_sub_closestIdx_le {N m : ℕ} [NeZero m]
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (i : Fin m) :
    ‖v.1 - (u (closestIdx u v)).1‖ ≤ ‖v.1 - (u i).1‖ :=
  (Classical.choose_spec
    (Finset.exists_min_image (Finset.univ : Finset (Fin m))
      (fun k ↦ ‖v.1 - (u k).1‖) Finset.univ_nonempty)).2 i (Finset.mem_univ i)

/-- Distance from $v$ to $u_{\mathrm{closestIdx}(u, v)}$ is at most
$\mathrm{disp}(\mathrm{range}(u))$. -/
theorem norm_sub_closestIdx_le_dispersion {N m : ℕ} [NeZero m]
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ‖v.1 - (u (closestIdx u v)).1‖ ≤ dispersion (Set.range u) := by
  obtain ⟨i₀, hi₀⟩ := exists_norm_sub_le_dispersion u v
  exact (norm_sub_closestIdx_le u v i₀).trans hi₀

/-- Canonical nearest-neighbor reweighted quadrature weights
$w_i = \sum_{j : \mathrm{closestIdx}(u, v_j) = i} z_j$. -/
def reweightWeights {N m k : ℕ} [NeZero m]
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (z : Fin k → ℝ) : Fin m → ℝ :=
  reweightWeightsOf (fun j ↦ closestIdx u (v j)) z

/-- Definitional unfolding of `reweightWeights`. -/
theorem reweightWeights_def {N m k : ℕ} [NeZero m]
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (z : Fin k → ℝ) (i : Fin m) :
    reweightWeights u v z i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ closestIdx u (v j) = i), z j := rfl

/-- Specialization of `isEpsilonAccurate_reweight_of_closest` to `closestIdx`. -/
theorem isEpsilonAccurate_reweight {N m k : ℕ} [NeZero N] [NeZero m]
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (z : Fin k → ℝ) {ε : ℝ}
    (hz : IsEpsilonAccurate v z ε) :
    IsEpsilonAccurate u (reweightWeights u v z)
      (dispersion (Set.range u) + ε * (1 + dispersion (Set.range u))) :=
  isEpsilonAccurate_reweight_of_closest u v z (fun j ↦ closestIdx u (v j)) hz
    fun j i ↦ norm_sub_closestIdx_le u (v j) i

end Reweight

end Papers.arxiv_2308_01753

end
