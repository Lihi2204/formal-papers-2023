module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nonthaphat Wongwattanakij, Nattawut
   Phetmak, Chaiporn Jaikaeo, Jittat Fakcharoenphol, "An Improved PTAS for Covering Targets with
   Mobile Sensors", arXiv:2305.03946, https://arxiv.org/abs/2305.03946. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03946.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Geometric Lemmas for Close Sensors

This module formalizes the planar geometric lemmas of Section 5 and Appendix B of
Wongwattanakij, Phetmak, Jaikaeo, and Fakcharoenphol (`arXiv:2305.03946`):

- **Lemma 5.4 (`lemma:ring-bound`, `main.tex:589-595`)**: `ring_sensor_bound`.
- **Lemma 5.5 (`lemma:one-circle-coverage`, `main.tex:618-626, 859-917`)**: `one_circle_coverage`.
- **Lemma B.1 (`lemma:intersect-coordinate`, `main.tex:988-1014`)**: `intersect_coordinate`,
  `intersect_coordinate_norm_gt_two_delta`, `norm_gt_two_delta_of_mem_feasibleRegion`, and
  `counterexample_intersect_coordinate_closest`.
- **Lemma 5.6 (`lemma:two-regions-close`, `main.tex:662-666, 919-1067`)**: `two_regions_close`.
-/

public section

namespace Papers.arxiv_2305_03946

section RigidMotion

/-- Orthonormal frame transformation sending `p ↦ 0` and `s ↦ (dist s p, 0)`. -/
noncomputable def alignFrame (p s q : Point2) : Point2 :=
  let a := dist s p
  let ux := (s 0 - p 0) / a
  let uy := (s 1 - p 1) / a
  mkPoint (ux * (q 0 - p 0) + uy * (q 1 - p 1)) (-uy * (q 0 - p 0) + ux * (q 1 - p 1))

/-- Inverse frame transformation of `alignFrame p s`. -/
noncomputable def unalignFrame (p s w : Point2) : Point2 :=
  let a := dist s p
  let ux := (s 0 - p 0) / a
  let uy := (s 1 - p 1) / a
  mkPoint (p 0 + ux * w 0 - uy * w 1) (p 1 + uy * w 0 + ux * w 1)

/-- Reflection across the horizontal axis `(x, y) ↦ (x, -y)`. -/
noncomputable def reflectY (w : Point2) : Point2 :=
  mkPoint (w 0) (-w 1)

private theorem alignFrame_unit_sq {p s : Point2} (ha : 0 < dist s p) :
    ((s 0 - p 0) / dist s p) ^ 2 + ((s 1 - p 1) / dist s p) ^ 2 = 1 := by
  have hsq := dist_sq_eq s p
  have ha0 : dist s p ≠ 0 := ha.ne'
  field_simp
  linarith

/-- `alignFrame p s` maps `p` to the origin. -/
theorem alignFrame_self (p s : Point2) : alignFrame p s p = 0 := by
  apply point2_ext <;> simp [alignFrame]

/-- `alignFrame p s` maps `s` to `(dist s p, 0)`. -/
theorem alignFrame_s {p s : Point2} (ha : 0 < dist s p) :
    alignFrame p s s = mkPoint (dist s p) 0 := by
  have hsq := dist_sq_eq s p
  have ha0 : dist s p ≠ 0 := ha.ne'
  apply point2_ext
  · simp only [alignFrame, mkPoint_zero]
    field_simp
    linarith
  · simp only [alignFrame, mkPoint_one]
    ring

/-- First coordinate of `alignFrame p s q`. -/
theorem alignFrame_zero (p s q : Point2) :
    alignFrame p s q 0 =
      ((s 0 - p 0) * (q 0 - p 0) + (s 1 - p 1) * (q 1 - p 1)) / dist s p := by
  simp only [alignFrame, mkPoint_zero]
  ring

/-- `alignFrame p s` is an isometry. -/
theorem dist_alignFrame {p s : Point2} (ha : 0 < dist s p) (q₁ q₂ : Point2) :
    dist (alignFrame p s q₁) (alignFrame p s q₂) = dist q₁ q₂ := by
  have hu := alignFrame_unit_sq ha
  have hsq : dist (alignFrame p s q₁) (alignFrame p s q₂) ^ 2 = dist q₁ q₂ ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    simp only [alignFrame, mkPoint_zero, mkPoint_one]
    set ux := (s 0 - p 0) / dist s p
    set uy := (s 1 - p 1) / dist s p
    calc (ux * (q₁ 0 - p 0) + uy * (q₁ 1 - p 1) -
            (ux * (q₂ 0 - p 0) + uy * (q₂ 1 - p 1))) ^ 2 +
          (-uy * (q₁ 0 - p 0) + ux * (q₁ 1 - p 1) -
            (-uy * (q₂ 0 - p 0) + ux * (q₂ 1 - p 1))) ^ 2
        = (ux ^ 2 + uy ^ 2) * ((q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2) := by ring
      _ = (q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2 := by rw [hu, one_mul]
  nlinarith only [hsq, dist_nonneg (x := alignFrame p s q₁) (y := alignFrame p s q₂),
    dist_nonneg (x := q₁) (y := q₂)]

/-- `unalignFrame p s` is left inverse to `alignFrame p s`. -/
theorem unalignFrame_alignFrame {p s : Point2} (ha : 0 < dist s p) (q : Point2) :
    unalignFrame p s (alignFrame p s q) = q := by
  have hu := alignFrame_unit_sq ha
  set ux := (s 0 - p 0) / dist s p
  set uy := (s 1 - p 1) / dist s p
  apply point2_ext <;> simp only [unalignFrame, alignFrame, mkPoint_zero, mkPoint_one]
  · calc p 0 + ux * (ux * (q 0 - p 0) + uy * (q 1 - p 1)) -
          uy * (-uy * (q 0 - p 0) + ux * (q 1 - p 1))
        = p 0 + (ux ^ 2 + uy ^ 2) * (q 0 - p 0) := by ring
      _ = q 0 := by rw [hu]; ring
  · calc p 1 + uy * (ux * (q 0 - p 0) + uy * (q 1 - p 1)) +
          ux * (-uy * (q 0 - p 0) + ux * (q 1 - p 1))
        = p 1 + (ux ^ 2 + uy ^ 2) * (q 1 - p 1) := by ring
      _ = q 1 := by rw [hu]; ring

/-- `unalignFrame p s` is right inverse to `alignFrame p s`. -/
theorem alignFrame_unalignFrame {p s : Point2} (ha : 0 < dist s p) (w : Point2) :
    alignFrame p s (unalignFrame p s w) = w := by
  have hu := alignFrame_unit_sq ha
  set ux := (s 0 - p 0) / dist s p
  set uy := (s 1 - p 1) / dist s p
  apply point2_ext <;> simp only [unalignFrame, alignFrame, mkPoint_zero, mkPoint_one]
  · calc ux * (p 0 + ux * w 0 - uy * w 1 - p 0) + uy * (p 1 + uy * w 0 + ux * w 1 - p 1)
        = (ux ^ 2 + uy ^ 2) * w 0 := by ring
      _ = w 0 := by rw [hu, one_mul]
  · calc -uy * (p 0 + ux * w 0 - uy * w 1 - p 0) + ux * (p 1 + uy * w 0 + ux * w 1 - p 1)
        = (ux ^ 2 + uy ^ 2) * w 1 := by ring
      _ = w 1 := by rw [hu, one_mul]

private theorem continuous_mkPoint_pair {f g : Point2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun q ↦ mkPoint (f q) (g q)) := by
  have hpi : Continuous (fun q ↦ (![f q, g q] : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

/-- Continuity of `alignFrame p s`. -/
@[fun_prop] theorem continuous_alignFrame (p s : Point2) : Continuous (alignFrame p s) := by
  have h0 : Continuous (fun q : Point2 ↦ q 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have h1 : Continuous (fun q : Point2 ↦ q 1) :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  exact continuous_mkPoint_pair
    ((continuous_const.mul (h0.sub continuous_const)).add
      (continuous_const.mul (h1.sub continuous_const)))
    ((continuous_const.mul (h0.sub continuous_const)).add
      (continuous_const.mul (h1.sub continuous_const)))

/-- Continuity of `unalignFrame p s`. -/
@[fun_prop] theorem continuous_unalignFrame (p s : Point2) : Continuous (unalignFrame p s) := by
  have h0 : Continuous (fun q : Point2 ↦ q 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have h1 : Continuous (fun q : Point2 ↦ q 1) :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  exact continuous_mkPoint_pair
    ((continuous_const.add (continuous_const.mul h0)).sub (continuous_const.mul h1))
    ((continuous_const.add (continuous_const.mul h0)).add (continuous_const.mul h1))

/-- First coordinate of `reflectY w`. -/
@[simp] theorem reflectY_zero (w : Point2) : reflectY w 0 = w 0 := by rfl

/-- Second coordinate of `reflectY w`. -/
@[simp] theorem reflectY_one (w : Point2) : reflectY w 1 = -w 1 := by rfl

/-- `reflectY` is an involution. -/
theorem reflectY_invol (w : Point2) : reflectY (reflectY w) = w := by
  apply point2_ext <;> simp

/-- `reflectY` is an isometry. -/
theorem dist_reflectY (w₁ w₂ : Point2) :
    dist (reflectY w₁) (reflectY w₂) = dist w₁ w₂ := by
  have hsq : dist (reflectY w₁) (reflectY w₂) ^ 2 = dist w₁ w₂ ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    simp only [reflectY_zero, reflectY_one]
    ring
  nlinarith only [hsq, dist_nonneg (x := reflectY w₁) (y := reflectY w₂),
    dist_nonneg (x := w₁) (y := w₂)]

/-- Continuity of `reflectY`. -/
@[fun_prop] theorem continuous_reflectY : Continuous reflectY := by
  have h0 : Continuous (fun q : Point2 ↦ q 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have h1 : Continuous (fun q : Point2 ↦ q 1) :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  exact continuous_mkPoint_pair h0 h1.neg

end RigidMotion

section RingBound

/-- Six explicit unit directions at angles $j\pi/3$ ($j = 0, \dots, 5$). -/
private noncomputable def hexDir (j : Fin 6) : ℝ × ℝ :=
  match j.1 with
  | 0 => (1, 0)
  | 1 => (1 / 2, Real.sqrt 3 / 2)
  | 2 => (-(1 / 2), Real.sqrt 3 / 2)
  | 3 => (-1, 0)
  | 4 => (-(1 / 2), -(Real.sqrt 3 / 2))
  | _ => (1 / 2, -(Real.sqrt 3 / 2))

private theorem hexDir_unit (j : Fin 6) : (hexDir j).1 ^ 2 + (hexDir j).2 ^ 2 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases j <;> simp only [hexDir] <;> nlinarith only [h3]

/-- Every vector `(dx, dy)` in the plane has dot product at least `(√3 / 2) * √(dx² + dy²)`
with one of the six hexagonal unit directions. -/
private theorem exists_hexDir_dot_ge (dx dy : ℝ) :
    ∃ j : Fin 6, Real.sqrt 3 / 2 * Real.sqrt (dx ^ 2 + dy ^ 2) ≤
      dx * (hexDir j).1 + dy * (hexDir j).2 := by
  set ρ := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  by_cases hx : Real.sqrt 3 / 2 * ρ ≤ |dx|
  · by_cases hdx : 0 ≤ dx
    · refine ⟨0, ?_⟩
      have h0 : hexDir 0 = (1, 0) := rfl
      rw [h0]; simp only [mul_one, mul_zero, add_zero]
      rwa [abs_of_nonneg hdx] at hx
    · refine ⟨3, ?_⟩
      have h3d : hexDir 3 = (-1, 0) := rfl
      rw [h3d]; simp only [mul_neg, mul_one, mul_zero, add_zero]
      rwa [abs_of_neg (lt_of_not_ge hdx)] at hx
  · push Not at hx
    have hdx_lt : dx ^ 2 < 3 / 4 * ρ ^ 2 := by
      have h1 : |dx| ^ 2 < (Real.sqrt 3 / 2 * ρ) ^ 2 := by
        nlinarith only [hx, abs_nonneg dx, mul_nonneg h3_nn hρ_nn]
      rw [sq_abs] at h1
      nlinarith only [h1, h3]
    have hdy_gt : 1 / 4 * ρ ^ 2 < dy ^ 2 := by linarith only [hρ_sq, hdx_lt]
    have hdy_abs : ρ / 2 < |dy| := by
      have : (ρ / 2) ^ 2 < |dy| ^ 2 := by rw [sq_abs]; linarith only [hdy_gt]
      nlinarith only [this, hρ_nn, abs_nonneg dy]
    have hkey : Real.sqrt 3 / 2 * ρ ≤ 1 / 2 * |dx| + Real.sqrt 3 / 2 * |dy| := by
      have hprod : |dx| ≤ Real.sqrt 3 * |dy| := by
        nlinarith only [hx, hdy_abs, h3_nn, h3]
      have hsq : (Real.sqrt 3 / 2 * ρ) ^ 2 ≤ (1 / 2 * |dx| + Real.sqrt 3 / 2 * |dy|) ^ 2 := by
        have hdiff : (1 / 2 * |dx| + Real.sqrt 3 / 2 * |dy|) ^ 2 - (Real.sqrt 3 / 2 * ρ) ^ 2 =
            1 / 2 * |dx| * (Real.sqrt 3 * |dy| - |dx|) := by
          have hax : |dx| ^ 2 = dx ^ 2 := sq_abs dx
          have hay : |dy| ^ 2 = dy ^ 2 := sq_abs dy
          nlinarith only [hρ_sq, h3, hax, hay]
        nlinarith only [hdiff, hprod, abs_nonneg dx]
      have hlhs_nn : 0 ≤ Real.sqrt 3 / 2 * ρ := by positivity
      have hrhs_nn : 0 ≤ 1 / 2 * |dx| + Real.sqrt 3 / 2 * |dy| := by positivity
      nlinarith only [hsq, hlhs_nn, hrhs_nn]
    by_cases hdx : 0 ≤ dx <;> by_cases hdy : 0 ≤ dy
    · refine ⟨1, ?_⟩
      have hd : hexDir 1 = (1 / 2, Real.sqrt 3 / 2) := rfl
      rw [hd]
      rw [abs_of_nonneg hdx, abs_of_nonneg hdy] at hkey
      linarith only [hkey]
    · refine ⟨5, ?_⟩
      have hd : hexDir 5 = (1 / 2, -(Real.sqrt 3 / 2)) := rfl
      rw [hd]
      rw [abs_of_nonneg hdx, abs_of_neg (lt_of_not_ge hdy)] at hkey
      linarith only [hkey]
    · refine ⟨2, ?_⟩
      have hd : hexDir 2 = (-(1 / 2), Real.sqrt 3 / 2) := rfl
      rw [hd]
      rw [abs_of_neg (lt_of_not_ge hdx), abs_of_nonneg hdy] at hkey
      linarith only [hkey]
    · refine ⟨4, ?_⟩
      have hd : hexDir 4 = (-(1 / 2), -(Real.sqrt 3 / 2)) := rfl
      rw [hd]
      rw [abs_of_neg (lt_of_not_ge hdx), abs_of_neg (lt_of_not_ge hdy)] at hkey
      linarith only [hkey]

/-- **Lemma 5.4 (`lemma:ring-bound`, `main.tex:589-595`)**:
For any optimal solution `S`, station `p ∈ I.stations`, and distance `0 < a ≤ r / 2`, the number
of sensors originating from `p` whose distance from `p` lies in `[a / 2, a]` is at most `24`. -/
theorem ring_sensor_bound {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    {p : Point2} (hp : p ∈ I.stations) {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ I.radius / 2)
    {R : Finset Point2} (hRS : R ⊆ S)
    (hR : ∀ s ∈ R, stationDist I.stations I.stations_nonempty s = dist s p ∧
      a / 2 ≤ dist s p ∧ dist s p ≤ a) :
    R.card ≤ 24 := by
  classical
  by_contra hgt
  push Not at hgt
  have hcard25 : (25 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hgt
  let q (j : Fin 6) : Point2 :=
    mkPoint (p 0 + 2 * a * (hexDir j).1) (p 1 + 2 * a * (hexDir j).2)
  let Q : Finset Point2 := insert p (Finset.univ.image q)
  let S' : Finset Point2 := (S \ R) ∪ Q
  have hQ_cover : ∀ t : Point2, dist t p ≤ I.radius + a → CoversTarget I.radius Q t := by
    intro t ht
    rw [coversTarget_iff]
    by_cases hclose : dist t p ≤ I.radius
    · exact ⟨p, Finset.mem_insert_self _ _, by simpa [dist_comm] using hclose⟩
    · push Not at hclose
      set dx := t 0 - p 0
      set dy := t 1 - p 1
      set ρ := dist t p
      have hρ_eq : ρ = Real.sqrt (dx ^ 2 + dy ^ 2) := by
        have hsq : ρ ^ 2 = dx ^ 2 + dy ^ 2 := dist_sq_eq t p
        rw [← hsq, Real.sqrt_sq dist_nonneg]
      obtain ⟨j, hj⟩ := exists_hexDir_dot_ge dx dy
      rw [← hρ_eq] at hj
      refine ⟨q j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_⟩
      rw [dist_le_iff_sq_le I.radius_pos.le]
      simp only [q, mkPoint_zero, mkPoint_one]
      have hu := hexDir_unit j
      have hρ_sq : dx ^ 2 + dy ^ 2 = ρ ^ 2 := (dist_sq_eq t p).symm
      have hcalc : (p 0 + 2 * a * (hexDir j).1 - t 0) ^ 2 +
          (p 1 + 2 * a * (hexDir j).2 - t 1) ^ 2 =
          ρ ^ 2 + 4 * a ^ 2 - 4 * a * (dx * (hexDir j).1 + dy * (hexDir j).2) := by
        have h1 : p 0 + 2 * a * (hexDir j).1 - t 0 = 2 * a * (hexDir j).1 - dx := by ring
        have h2 : p 1 + 2 * a * (hexDir j).2 - t 1 = 2 * a * (hexDir j).2 - dy := by ring
        rw [h1, h2]
        nlinarith only [hu, hρ_sq]
      rw [hcalc]
      have hstep : ρ ^ 2 + 4 * a ^ 2 - 4 * a * (dx * (hexDir j).1 + dy * (hexDir j).2) ≤
          ρ ^ 2 + 4 * a ^ 2 - 2 * Real.sqrt 3 * a * ρ := by
        nlinarith only [hj, ha_pos]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
        have : (17 / 10 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [h3]; norm_num
        nlinarith only [this, Real.sqrt_nonneg 3]
      have hquad_end1 : I.radius ^ 2 + 4 * a ^ 2 - 2 * Real.sqrt 3 * a * I.radius ≤
          I.radius ^ 2 := by
        have h1 : 4 * a ^ 2 ≤ 2 * a * I.radius := by nlinarith only [ha_pos, ha_le]
        have h2 : 2 * a * I.radius ≤ 2 * Real.sqrt 3 * a * I.radius := by
          have hge : (2 : ℝ) ≤ 2 * Real.sqrt 3 := by linarith only [h3_gt]
          have := mul_le_mul_of_nonneg_right hge (mul_nonneg ha_pos.le I.radius_pos.le)
          linarith only [this]
        linarith only [h1, h2]
      have hquad_end2 : (I.radius + a) ^ 2 + 4 * a ^ 2 -
          2 * Real.sqrt 3 * a * (I.radius + a) ≤ I.radius ^ 2 := by
        have hfac : (I.radius + a) ^ 2 + 4 * a ^ 2 -
            2 * Real.sqrt 3 * a * (I.radius + a) - I.radius ^ 2 =
            a * ((5 - 2 * Real.sqrt 3) * a - (2 * Real.sqrt 3 - 2) * I.radius) := by ring
        have hbr : (5 - 2 * Real.sqrt 3) * a - (2 * Real.sqrt 3 - 2) * I.radius ≤ 0 := by
          have h5 : (5 - 2 * Real.sqrt 3) * a ≤ (8 / 5) * a := by
            nlinarith only [h3_gt, ha_pos]
          have h2 : (7 / 5) * I.radius ≤ (2 * Real.sqrt 3 - 2) * I.radius := by
            nlinarith only [h3_gt, I.radius_pos]
          linarith only [h5, h2, ha_le, I.radius_pos]
        have hmul : a * ((5 - 2 * Real.sqrt 3) * a - (2 * Real.sqrt 3 - 2) * I.radius) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ha_pos.le hbr
        linarith only [hfac, hmul]
      have hconv : ρ ^ 2 + 4 * a ^ 2 - 2 * Real.sqrt 3 * a * ρ ≤ I.radius ^ 2 := by
        have hfact : (ρ - I.radius) * (ρ - (I.radius + a)) ≤ 0 := by
          nlinarith only [hclose, ht]
        have hlin : a * (ρ ^ 2 + 4 * a ^ 2 - 2 * Real.sqrt 3 * a * ρ) =
            (I.radius + a - ρ) * (I.radius ^ 2 + 4 * a ^ 2 - 2 * Real.sqrt 3 * a * I.radius) +
            (ρ - I.radius) * ((I.radius + a) ^ 2 + 4 * a ^ 2 -
              2 * Real.sqrt 3 * a * (I.radius + a)) +
            a * ((ρ - I.radius) * (ρ - (I.radius + a))) := by ring
        nlinarith only [hlin, hquad_end1, hquad_end2, hfact, hclose, ht, ha_pos]
      linarith only [hstep, hconv]
  have hS'_feas : IsFeasible I S' := by
    rw [isFeasible_iff]
    intro t ht
    obtain ⟨s, hsS, hst⟩ := (isFeasible_iff.mp hopt.feasible) t ht
    by_cases hsR : s ∈ R
    · have hsp : dist s p ≤ a := (hR s hsR).2.2
      have htp : dist t p ≤ I.radius + a := by
        calc dist t p ≤ dist t s + dist s p := dist_triangle t s p
          _ = dist s t + dist s p := by rw [dist_comm t s]
          _ ≤ I.radius + a := add_le_add hst hsp
      obtain ⟨q', hq'Q, hq't⟩ := coversTarget_iff.mp (hQ_cover t htp)
      exact ⟨q', Finset.mem_union_right _ hq'Q, hq't⟩
    · exact ⟨s, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hsS, hsR⟩), hst⟩
  have hQ_cost : totalCost I Q ≤ 12 * a := by
    rw [totalCost_insert_station I _ hp]
    have hq_dist : ∀ j : Fin 6, stationDist I.stations I.stations_nonempty (q j) ≤ 2 * a := by
      intro j
      refine (stationDist_le hp).trans ?_
      rw [dist_le_iff_sq_le (by positivity)]
      simp only [q, mkPoint_zero, mkPoint_one]
      have hu := hexDir_unit j
      have heq : (p 0 + 2 * a * (hexDir j).1 - p 0) ^ 2 +
          (p 1 + 2 * a * (hexDir j).2 - p 1) ^ 2 = (2 * a) ^ 2 := by
        calc (p 0 + 2 * a * (hexDir j).1 - p 0) ^ 2 + (p 1 + 2 * a * (hexDir j).2 - p 1) ^ 2
            = (2 * a) ^ 2 * ((hexDir j).1 ^ 2 + (hexDir j).2 ^ 2) := by ring
          _ = (2 * a) ^ 2 := by rw [hu, mul_one]
      exact le_of_eq heq
    calc totalCost I (Finset.univ.image q)
        = ∑ s ∈ Finset.univ.image q, stationDist I.stations I.stations_nonempty s :=
          totalCost_eq_sum I _
      _ ≤ ∑ j : Fin 6, stationDist I.stations I.stations_nonempty (q j) :=
          Finset.sum_image_le_of_nonneg (fun _ _ ↦ stationDist_nonneg _)
      _ ≤ ∑ _j : Fin 6, (2 * a) := Finset.sum_le_sum (fun j _ ↦ hq_dist j)
      _ = 12 * a := by simp; ring
  have hR_cost : 25 / 2 * a ≤ totalCost I R := by
    rw [totalCost_eq_sum]
    have hsum : ∑ _s ∈ R, (a / 2) ≤ ∑ s ∈ R, stationDist I.stations I.stations_nonempty s := by
      apply Finset.sum_le_sum
      intro s hs
      rw [(hR s hs).1]
      exact (hR s hs).2.1
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith only [hsum, hcard25, ha_pos]
  have hsplit := totalCost_sdiff_add I hRS
  have hS'_cost : totalCost I S' ≤ totalCost I (S \ R) + totalCost I Q :=
    totalCost_union_le I (S \ R) Q
  have hopt_le : totalCost I S ≤ totalCost I S' := hopt.cost_le hS'_feas
  linarith only [hsplit, hS'_cost, hQ_cost, hR_cost, hopt_le, ha_pos]

end RingBound

section OneCircleCoverage

/-- **Lemma 5.5 (`lemma:one-circle-coverage`, `main.tex:618-626, 859-917`)**:
If station `p` is at `(0, 0)` and sensor `s` is at `(a, 0)` with `0 ≤ a ≤ r / 2`, then every
target at polar angle `θ ∈ [-arccos(13/20), arccos(13/20)]` and radial distance `ρ ∈ [r, r + a']`
(for `a' ≤ a / 2`) is covered by `s`. -/
theorem one_circle_coverage {r a a' ρ θ : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha : a ≤ r / 2)
    (ha' : a' ≤ a / 2) (hρ_lo : r ≤ ρ) (hρ_hi : ρ ≤ r + a')
    (hθ : |θ| ≤ Real.arccos (13 / 20)) :
    dist (mkPoint a 0) (mkPoint (ρ * Real.cos θ) (ρ * Real.sin θ)) ≤ r := by
  have hcos : (13 / 20 : ℝ) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]
    have h1 := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg θ, hθ.trans (Real.arccos_le_pi _)⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hθ
    rw [Real.cos_arccos (by norm_num) (by norm_num)] at h1
    exact h1
  rw [dist_le_iff_sq_le hr.le]
  simp only [mkPoint_zero, mkPoint_one]
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsq : (a - ρ * Real.cos θ) ^ 2 + (0 - ρ * Real.sin θ) ^ 2 =
      ρ ^ 2 - 2 * a * ρ * Real.cos θ + a ^ 2 := by
    calc (a - ρ * Real.cos θ) ^ 2 + (0 - ρ * Real.sin θ) ^ 2
        = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 2 * a * ρ * Real.cos θ + a ^ 2 := by ring
      _ = ρ ^ 2 - 2 * a * ρ * Real.cos θ + a ^ 2 := by rw [hcs, mul_one]
  rw [hsq]
  have hρ_le : ρ ≤ r + a / 2 := by linarith only [hρ_hi, ha']
  have haρ_nn : 0 ≤ a * ρ := mul_nonneg ha0 (by linarith only [hr, hρ_lo])
  have h1 : ρ ^ 2 - 2 * a * ρ * Real.cos θ + a ^ 2 ≤ ρ ^ 2 - 13 / 10 * a * ρ + a ^ 2 := by
    nlinarith only [hcos, haρ_nn]
  have h2 : (ρ - r) * (ρ - (r + a / 2)) ≤ 0 := by nlinarith only [hρ_lo, hρ_le]
  have hclean : ρ ^ 2 - 13 / 10 * a * ρ + a ^ 2 - r ^ 2 =
      (ρ - r) * (ρ - (r + a / 2)) + (2 * r - 4 / 5 * a) * (ρ - r) +
      a * (a - 13 / 10 * r) := by ring
  have hbound : (2 * r - 4 / 5 * a) * (ρ - r) + a * (a - 13 / 10 * r) ≤ 0 := by
    have hcoeff : 0 ≤ 2 * r - 4 / 5 * a := by linarith only [ha, hr]
    have hstep1 : (2 * r - 4 / 5 * a) * (ρ - r) ≤ (2 * r - 4 / 5 * a) * (a / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hρ_le]) hcoeff
    nlinarith only [hstep1, ha0, ha, hr]
  linarith only [h1, h2, hclean, hbound]

end OneCircleCoverage

section IntersectCoordinateAndTwoRegions

/-- Point $t_1$ in the proof of Lemma 5.6 / Lemma B.1 (`main.tex:1003-1006`). -/
noncomputable def quadT1 (r a δ : ℝ) : Point2 :=
  mkPoint ((δ ^ 2 + 2 * r * δ + a ^ 2) / (2 * a))
    (Real.sqrt (((2 * r + δ) ^ 2 - a ^ 2) * (a ^ 2 - δ ^ 2)) / (2 * a))

/-- Point $t_2$ in the proof of Lemma 5.6 / Lemma B.1 (`main.tex:999-1001`). -/
noncomputable def quadT2 (r a : ℝ) : Point2 :=
  mkPoint (a / 2) (-(Real.sqrt ((2 * r) ^ 2 - a ^ 2) / 2))

/-- The reflection point $s^*$ in Lemma B.1 (`lemma:intersect-coordinate`, `main.tex:988-996`),
which is the second intersection point of $\partial C_{t_1}$ and $\partial C_{t_2}$. -/
noncomputable def quadSStar (r a δ : ℝ) : Point2 :=
  mkPoint ((δ ^ 2 + 2 * r * δ + a ^ 2) / (2 * a) - a / 2)
    (Real.sqrt (((2 * r + δ) ^ 2 - a ^ 2) * (a ^ 2 - δ ^ 2)) / (2 * a) -
      Real.sqrt ((2 * r) ^ 2 - a ^ 2) / 2)

/-- Coordinates of `quadT1`, `quadT2`, and `quadSStar`: reflection identity and exact circle
distances (**Lemma B.1**, `lemma:intersect-coordinate`, `main.tex:988-1014`). -/
theorem intersect_coordinate {r a δ : ℝ} (hr : 0 < r) (ha_pos : 0 < a) (ha_le : a ≤ r / 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ a / 4) :
    dist (quadT1 r a δ) 0 = r + δ ∧
    dist (quadT1 r a δ) (mkPoint a 0) = r ∧
    dist (quadT2 r a) 0 = r ∧
    dist (quadT2 r a) (mkPoint a 0) = r ∧
    quadSStar r a δ + mkPoint a 0 = quadT1 r a δ + quadT2 r a ∧
    dist (quadSStar r a δ) (quadT1 r a δ) = r ∧
    dist (quadSStar r a δ) (quadT2 r a) = r := by
  have ha0 : a ≠ 0 := ha_pos.ne'
  have hrad1 : 0 ≤ ((2 * r + δ) ^ 2 - a ^ 2) * (a ^ 2 - δ ^ 2) := by
    have h1 : 0 ≤ (2 * r + δ) ^ 2 - a ^ 2 := by nlinarith only [hr, ha_pos, ha_le, hδ_pos]
    have h2 : 0 ≤ a ^ 2 - δ ^ 2 := by nlinarith only [ha_pos, hδ_pos, hδ_le]
    positivity
  have hrad2 : 0 ≤ (2 * r) ^ 2 - a ^ 2 := by nlinarith only [hr, ha_pos, ha_le]
  have hsq1 : Real.sqrt (((2 * r + δ) ^ 2 - a ^ 2) * (a ^ 2 - δ ^ 2)) ^ 2 =
      ((2 * r + δ) ^ 2 - a ^ 2) * (a ^ 2 - δ ^ 2) := Real.sq_sqrt hrad1
  have hsq2 : Real.sqrt ((2 * r) ^ 2 - a ^ 2) ^ 2 = (2 * r) ^ 2 - a ^ 2 := Real.sq_sqrt hrad2
  have ht1_0 : dist (quadT1 r a δ) 0 = r + δ := by
    have h : dist (quadT1 r a δ) 0 ^ 2 = (r + δ) ^ 2 := by
      rw [dist_sq_eq]; simp only [quadT1, mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
      field_simp
      rw [hsq1]
      ring
    nlinarith only [h, hr, hδ_pos, dist_nonneg (x := quadT1 r a δ) (y := 0)]
  have ht1_s : dist (quadT1 r a δ) (mkPoint a 0) = r := by
    have h : dist (quadT1 r a δ) (mkPoint a 0) ^ 2 = r ^ 2 := by
      rw [dist_sq_eq]; simp only [quadT1, mkPoint_zero, mkPoint_one, sub_zero]
      field_simp
      rw [hsq1]
      ring
    nlinarith only [h, hr, dist_nonneg (x := quadT1 r a δ) (y := mkPoint a 0)]
  have ht2_0 : dist (quadT2 r a) 0 = r := by
    have h : dist (quadT2 r a) 0 ^ 2 = r ^ 2 := by
      rw [dist_sq_eq]; simp only [quadT2, mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
      have : (-(Real.sqrt ((2 * r) ^ 2 - a ^ 2) / 2)) ^ 2 =
          Real.sqrt ((2 * r) ^ 2 - a ^ 2) ^ 2 / 4 := by ring
      rw [this, hsq2]
      ring
    nlinarith only [h, hr, dist_nonneg (x := quadT2 r a) (y := 0)]
  have ht2_s : dist (quadT2 r a) (mkPoint a 0) = r := by
    have h : dist (quadT2 r a) (mkPoint a 0) ^ 2 = r ^ 2 := by
      rw [dist_sq_eq]; simp only [quadT2, mkPoint_zero, mkPoint_one, sub_zero]
      have : (-(Real.sqrt ((2 * r) ^ 2 - a ^ 2) / 2)) ^ 2 =
          Real.sqrt ((2 * r) ^ 2 - a ^ 2) ^ 2 / 4 := by ring
      rw [this, hsq2]
      ring
    nlinarith only [h, hr, dist_nonneg (x := quadT2 r a) (y := mkPoint a 0)]
  have hrefl : quadSStar r a δ + mkPoint a 0 = quadT1 r a δ + quadT2 r a := by
    apply point2_ext
    · change quadSStar r a δ 0 + mkPoint a 0 0 = quadT1 r a δ 0 + quadT2 r a 0
      simp only [quadSStar, quadT1, quadT2, mkPoint_zero]
      ring
    · change quadSStar r a δ 1 + mkPoint a 0 1 = quadT1 r a δ 1 + quadT2 r a 1
      simp only [quadSStar, quadT1, quadT2, mkPoint_one]
      ring
  have hsstar_t1 : dist (quadSStar r a δ) (quadT1 r a δ) = r := by
    have hdiff : quadSStar r a δ - quadT1 r a δ = quadT2 r a - mkPoint a 0 := by
      apply point2_ext
      · have h0 := congrArg (fun q : Point2 ↦ q 0) hrefl
        change quadSStar r a δ 0 - quadT1 r a δ 0 = quadT2 r a 0 - mkPoint a 0 0
        change quadSStar r a δ 0 + mkPoint a 0 0 = quadT1 r a δ 0 + quadT2 r a 0 at h0
        linarith only [h0]
      · have h1 := congrArg (fun q : Point2 ↦ q 1) hrefl
        change quadSStar r a δ 1 - quadT1 r a δ 1 = quadT2 r a 1 - mkPoint a 0 1
        change quadSStar r a δ 1 + mkPoint a 0 1 = quadT1 r a δ 1 + quadT2 r a 1 at h1
        linarith only [h1]
    rw [dist_eq_norm, hdiff, ← dist_eq_norm]
    exact ht2_s
  have hsstar_t2 : dist (quadSStar r a δ) (quadT2 r a) = r := by
    have hdiff : quadSStar r a δ - quadT2 r a = quadT1 r a δ - mkPoint a 0 := by
      apply point2_ext
      · have h0 := congrArg (fun q : Point2 ↦ q 0) hrefl
        change quadSStar r a δ 0 - quadT2 r a 0 = quadT1 r a δ 0 - mkPoint a 0 0
        change quadSStar r a δ 0 + mkPoint a 0 0 = quadT1 r a δ 0 + quadT2 r a 0 at h0
        linarith only [h0]
      · have h1 := congrArg (fun q : Point2 ↦ q 1) hrefl
        change quadSStar r a δ 1 - quadT2 r a 1 = quadT1 r a δ 1 - mkPoint a 0 1
        change quadSStar r a δ 1 + mkPoint a 0 1 = quadT1 r a δ 1 + quadT2 r a 1 at h1
        linarith only [h1]
    rw [dist_eq_norm, hdiff, ← dist_eq_norm]
    exact ht1_s
  exact ⟨ht1_0, ht1_s, ht2_0, ht2_s, hrefl, hsstar_t1, hsstar_t2⟩

/-- The $x$-coordinate (and hence Euclidean norm) of `quadSStar` strictly exceeds $2\delta$
(`main.tex:1055-1065`). -/
theorem intersect_coordinate_norm_gt_two_delta {r a δ : ℝ} (hr : 0 < r) (ha_pos : 0 < a)
    (ha_le : a ≤ r / 2) (hδ_pos : 0 < δ) :
    2 * δ < quadSStar r a δ 0 ∧ 2 * δ < ‖quadSStar r a δ‖ := by
  have hx : 2 * δ < quadSStar r a δ 0 := by
    simp only [quadSStar, mkPoint_zero]
    have h1 : (δ ^ 2 + 2 * r * δ + a ^ 2) / (2 * a) - a / 2 = (δ ^ 2 + 2 * r * δ) / (2 * a) := by
      field_simp
      ring
    rw [h1]
    have h2 : (δ ^ 2 + 2 * r * δ) / r ≤ (δ ^ 2 + 2 * r * δ) / (2 * a) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [ha_le])
    have h3 : (δ ^ 2 + 2 * r * δ) / r = δ ^ 2 / r + 2 * δ := by
      field_simp
    have h4 : 0 < δ ^ 2 / r := by positivity
    linarith only [h2, h3, h4]
  have hnorm : 2 * δ < ‖quadSStar r a δ‖ := by
    have hsq := norm_sq_eq (quadSStar r a δ)
    nlinarith only [hx, hsq, norm_nonneg (quadSStar r a δ), hδ_pos]
  exact ⟨hx, hnorm⟩

/-- **Formalization note counterexample (`main.tex:983-985, 1010-1013`)**:
At `r = 1, a = 1/10, δ = 1/40`, the point `s = (1/10, 0)` lies in the feasible region
`C_{t₁} ∩ C_{t₂}` and is strictly closer to `p = 0` than `quadSStar 1 (1/10) (1/40)` is
(`‖s‖ = 1/10 < 1/4 < ‖s*‖`). Thus `s*` is not always the point in `R_f` closest to `p`. -/
theorem counterexample_intersect_coordinate_closest :
    mkPoint (1 / 10) 0 ∈
      Metric.closedBall (quadT1 1 (1 / 10) (1 / 40)) 1 ∩
      Metric.closedBall (quadT2 1 (1 / 10)) 1 ∧
    ‖mkPoint (1 / 10) 0‖ < ‖quadSStar 1 (1 / 10) (1 / 40)‖ := by
  have h := intersect_coordinate (r := 1) (a := 1 / 10) (δ := 1 / 40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_comm]; exact h.2.1.le
  · rw [Metric.mem_closedBall, dist_comm]; exact h.2.2.2.1.le
  · have hs : ‖mkPoint (1 / 10) 0‖ = 1 / 10 := by
      have hsq := norm_sq_eq (mkPoint (1 / 10) 0)
      simp only [mkPoint_zero, mkPoint_one] at hsq
      nlinarith only [hsq, norm_nonneg (mkPoint (1 / 10) 0)]
    have hx : (1 / 4 : ℝ) < quadSStar 1 (1 / 10) (1 / 40) 0 := by
      simp only [quadSStar, mkPoint_zero]
      norm_num
    have hnorm : (1 / 4 : ℝ) < ‖quadSStar 1 (1 / 10) (1 / 40)‖ := by
      have hsq := norm_sq_eq (quadSStar 1 (1 / 10) (1 / 40))
      nlinarith only [hx, hsq, norm_nonneg (quadSStar 1 (1 / 10) (1 / 40))]
    linarith only [hs, hnorm]

/-- Shared polynomial contradiction used by both `canonical_two_regions_bound` and
`norm_gt_two_delta_of_mem_feasibleRegion`. -/
private theorem two_regions_sq_contra {r a a' h D y₁ : ℝ}
    (hr : 0 < r) (ha_pos : 0 < a) (ha_le : a ≤ r / 2) (ha'_pos : 0 < a')
    (hh_pos : 0 < h) (hh_sq : h ^ 2 = r ^ 2 - a ^ 2 / 4)
    (hD_lo : r * a' + a' ^ 2 / 4 ≤ D) (hy₁_pos : 0 < y₁)
    (hy₁_form : 4 * a ^ 2 * y₁ ^ 2 = 4 * a ^ 2 * h ^ 2 + 2 * a ^ 2 * D - D ^ 2)
    (hkey : h * (D - a * a') ≤ a * a' * y₁) : False := by
  have hD_pos : 0 < D := by nlinarith only [hD_lo, hr, ha'_pos]
  have hD_gt_aa' : 0 < D - a * a' := by nlinarith only [hD_lo, ha_le, ha'_pos, hr]
  have hdiff_eq : 4 * a ^ 2 * ((h * (D - a * a')) ^ 2 - (a * a' * y₁) ^ 2) =
      a ^ 2 * D * (4 * h ^ 2 * (D - 2 * a * a') + a' ^ 2 * (D - 2 * a ^ 2)) := by
    calc 4 * a ^ 2 * ((h * (D - a * a')) ^ 2 - (a * a' * y₁) ^ 2)
        = 4 * a ^ 2 * h ^ 2 * (D - a * a') ^ 2 -
            a ^ 2 * a' ^ 2 * (4 * a ^ 2 * y₁ ^ 2) := by ring
      _ = 4 * a ^ 2 * h ^ 2 * (D - a * a') ^ 2 -
            a ^ 2 * a' ^ 2 * (4 * a ^ 2 * h ^ 2 + 2 * a ^ 2 * D - D ^ 2) := by rw [hy₁_form]
      _ = a ^ 2 * D * (4 * h ^ 2 * (D - 2 * a * a') + a' ^ 2 * (D - 2 * a ^ 2)) := by ring
  have hbracket : 0 < 4 * h ^ 2 * (D - 2 * a * a') + a' ^ 2 * (D - 2 * a ^ 2) := by
    have hD_2aa' : a' ^ 2 / 4 ≤ D - 2 * a * a' := by nlinarith only [hD_lo, ha_le, ha'_pos]
    have hh2_ge : 15 / 16 * r ^ 2 ≤ h ^ 2 := by nlinarith only [hh_sq, ha_le, ha_pos]
    have ha2_le : a ^ 2 ≤ r ^ 2 / 4 := by nlinarith only [ha_le, ha_pos]
    have hterm1 : h ^ 2 * a' ^ 2 ≤ 4 * h ^ 2 * (D - 2 * a * a') := by
      have hh2_nn : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith only [hD_2aa', hh2_nn]
    have hterm2 : 0 < a' ^ 2 * (h ^ 2 - 2 * a ^ 2 + D) :=
      mul_pos (sq_pos_of_pos ha'_pos) (by nlinarith only [hh2_ge, ha2_le, hD_pos, hr])
    linarith only [hterm1, hterm2]
  have hprod : 0 < a ^ 2 * D * (4 * h ^ 2 * (D - 2 * a * a') + a' ^ 2 * (D - 2 * a ^ 2)) :=
    mul_pos (mul_pos (sq_pos_of_pos ha_pos) hD_pos) hbracket
  have hsq_lt : (a * a' * y₁) ^ 2 < (h * (D - a * a')) ^ 2 := by
    have h4a2 : 0 < 4 * a ^ 2 := by positivity
    nlinarith only [hdiff_eq, hprod, h4a2]
  have hlhs_pos : 0 < h * (D - a * a') := mul_pos hh_pos hD_gt_aa'
  have hrhs_pos : 0 < a * a' * y₁ := mul_pos (mul_pos ha_pos ha'_pos) hy₁_pos
  nlinarith only [hkey, hsq_lt, hlhs_pos, hrhs_pos]

/-- Core algebraic inequality powering both Lemma 5.6 and the two-region replacement in
`CloseSensors.lean`: in the canonical frame `p = 0, s = (a, 0), s' = (x', y')` with `y' ≥ 0`
and `a * x' - 2 * h * y' ≥ a'²`, every point `t ∈ C_{s'} \ (C_0 ∪ C_s)` satisfies
`‖t‖ < r + a' / 2` (and if `t 1 ≤ 0`, `‖t‖² - r² < a * a'`). -/
theorem canonical_two_regions_bound {r a a' x' y' : ℝ}
    (hr : 0 < r) (ha'_pos : 0 < a') (ha'_le : a' ≤ a / 2) (ha_le : a ≤ r / 2)
    (hy' : 0 ≤ y') (hs' : x' ^ 2 + y' ^ 2 = a' ^ 2)
    (hu_minus : a' ^ 2 ≤ a * x' - 2 * Real.sqrt (r ^ 2 - a ^ 2 / 4) * y')
    {t : Point2} (ht_in : dist t (mkPoint x' y') ≤ r)
    (ht_out0 : r < dist t 0) (ht_outs : r < dist t (mkPoint a 0)) :
    dist t 0 < r + a' / 2 ∧ (t 1 ≤ 0 → dist t 0 ^ 2 - r ^ 2 < a * a') := by
  set h := Real.sqrt (r ^ 2 - a ^ 2 / 4)
  have ha_pos : 0 < a := by linarith only [ha'_pos, ha'_le]
  have hh_sq : h ^ 2 = r ^ 2 - a ^ 2 / 4 := Real.sq_sqrt (by nlinarith only [hr, ha_pos, ha_le])
  have hh_pos : 0 < h := by
    have : 0 < h ^ 2 := by nlinarith only [hh_sq, hr, ha_pos, ha_le]
    nlinarith only [this, Real.sqrt_nonneg (r ^ 2 - a ^ 2 / 4)]
  have hx'_le : x' ≤ a' := by nlinarith only [hs', ha'_pos]
  have hx'_pos : 0 < x' := by nlinarith only [hu_minus, hh_pos, hy', ha'_pos, ha_pos]
  have h1 : (t 0 - x') ^ 2 + (t 1 - y') ^ 2 ≤ r ^ 2 := by
    have h1' := (dist_le_iff_sq_le hr.le).mp ht_in
    simpa only [mkPoint_zero, mkPoint_one] using h1'
  have h2 : r ^ 2 < t 0 ^ 2 + t 1 ^ 2 := by
    have := dist_sq_eq t 0
    simp only [PiLp.zero_apply, sub_zero] at this
    nlinarith only [this, ht_out0, hr]
  have h3 : r ^ 2 < (t 0 - a) ^ 2 + t 1 ^ 2 := by
    have := dist_sq_eq t (mkPoint a 0)
    simp only [mkPoint_zero, mkPoint_one, sub_zero] at this
    nlinarith only [this, ht_outs, hr]
  set R := dist t 0
  have hR_sq : t 0 ^ 2 + t 1 ^ 2 = R ^ 2 := by
    have := dist_sq_eq t 0
    simp only [PiLp.zero_apply, sub_zero] at this
    exact this.symm
  have hR_gt : r < R := ht_out0
  have hR_le : R ≤ r + a' := by
    have htri : dist t 0 ≤ dist t (mkPoint x' y') + dist (mkPoint x' y') 0 :=
      dist_triangle _ _ _
    have hs'0 : dist (mkPoint x' y') 0 = a' := by
      have hsq' : dist (mkPoint x' y') 0 ^ 2 = a' ^ 2 := by
        rw [dist_sq_eq]; simp only [mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]; exact hs'
      nlinarith only [hsq', ha'_pos, dist_nonneg (x := mkPoint x' y') (y := 0)]
    linarith only [htri, ht_in, hs'0]
  have hineq_in : R ^ 2 - r ^ 2 + a' ^ 2 ≤ 2 * t 0 * x' + 2 * t 1 * y' := by
    nlinarith only [h1, hs', hR_sq]
  have hineq_s : 2 * a * t 0 < R ^ 2 - r ^ 2 + a ^ 2 := by
    nlinarith only [h3, hR_sq]
  have hcomb : (a - x') * (R ^ 2 - r ^ 2) < a * (a * x' - a' ^ 2 + 2 * t 1 * y') := by
    have hmul : 2 * a * t 0 * x' < (R ^ 2 - r ^ 2 + a ^ 2) * x' :=
      mul_lt_mul_of_pos_right hineq_s hx'_pos
    nlinarith only [hmul, hineq_in, ha_pos]
  have hneg_bound : t 1 ≤ 0 → R ^ 2 - r ^ 2 < a * a' := by
    intro ht1
    have h2yy : 2 * t 1 * y' ≤ 0 := by nlinarith only [ht1, hy']
    have hstep1 : (a - x') * (R ^ 2 - r ^ 2) < a * (a * x' - a' ^ 2) := by
      nlinarith only [hcomb, h2yy, ha_pos]
    have hstep2 : a * (a * x' - a' ^ 2) ≤ (a - x') * (a * a') := by
      have hfac : (a - x') * (a * a') - a * (a * x' - a' ^ 2) = a * (a + a') * (a' - x') := by
        ring
      have hnn : 0 ≤ a * (a + a') * (a' - x') :=
        mul_nonneg (by positivity) (by linarith only [hx'_le])
      linarith only [hfac, hnn]
    nlinarith only [hstep1, hstep2, ha_pos, ha'_le, hx'_le]
  refine ⟨?_, hneg_bound⟩
  by_cases ht1 : t 1 ≤ 0
  · have hlt := hneg_bound ht1
    have hsq : R ^ 2 < (r + a' / 2) ^ 2 := by nlinarith only [hlt, ha_le, ha'_pos, hr]
    nlinarith only [hsq, hR_gt, hr, ha'_pos]
  · push Not at ht1
    by_contra hge
    push Not at hge
    have helim : h * (R ^ 2 - r ^ 2) + (t 1 + h) * a' ^ 2 ≤ (a * t 1 + 2 * h * t 0) * x' := by
      have hm1 : t 1 * a' ^ 2 ≤ t 1 * (a * x' - 2 * h * y') :=
        mul_le_mul_of_nonneg_left hu_minus ht1.le
      have hm2 : h * (R ^ 2 - r ^ 2 + a' ^ 2) ≤ h * (2 * t 0 * x' + 2 * t 1 * y') :=
        mul_le_mul_of_nonneg_left hineq_in hh_pos.le
      nlinarith only [hm1, hm2]
    have hpos_coeff : 0 < a * t 1 + 2 * h * t 0 := by
      have hrhs : 0 < h * (R ^ 2 - r ^ 2) + (t 1 + h) * a' ^ 2 := by
        have : 0 < R ^ 2 - r ^ 2 := by nlinarith only [hR_gt, hr]
        nlinarith only [this, hh_pos, ht1, ha'_pos]
      nlinarith only [helim, hrhs, hx'_pos]
    have hstep1 : h * (R ^ 2 - r ^ 2) + (t 1 + h) * a' ^ 2 ≤ (a * t 1 + 2 * h * t 0) * a' := by
      nlinarith only [helim, hpos_coeff, hx'_le]
    set D := R ^ 2 - r ^ 2
    have hD_lo : r * a' + a' ^ 2 / 4 ≤ D := by
      dsimp only [D]; nlinarith only [hge, hr, ha'_pos]
    have hD_hi : D ≤ 2 * r * a' + a' ^ 2 := by
      dsimp only [D]; nlinarith only [hR_le, hR_gt, hr, ha'_pos]
    have hD_pos : 0 < D := by nlinarith only [hD_lo, hr, ha'_pos]
    set x₁ := (D + a ^ 2) / (2 * a)
    have hx_lt : t 0 < x₁ := by
      dsimp only [x₁, D]
      rw [lt_div_iff₀ (by positivity)]
      linarith only [hineq_s]
    have hx₁_le : x₁ ≤ 13 / 16 * R := by
      dsimp only [x₁]
      rw [div_le_iff₀ (by positivity)]
      have h1' : D + a ^ 2 ≤ r * a + 5 / 4 * a ^ 2 := by
        nlinarith only [hD_hi, ha'_le, ha'_pos, hr]
      have h2' : r * a + 5 / 4 * a ^ 2 ≤ 13 / 8 * a * r := by
        nlinarith only [ha_pos, ha_le, hr]
      have h3' : 13 / 8 * a * r ≤ 13 / 8 * a * R := by
        nlinarith only [ha_pos, hR_gt]
      linarith only [h1', h2', h3']
    have hy₁_rad : 0 < R ^ 2 - x₁ ^ 2 := by
      have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; positivity
      nlinarith only [hx₁_le, hx₁_pos, hR_gt, hr]
    set y₁ := Real.sqrt (R ^ 2 - x₁ ^ 2)
    have hy₁_sq : y₁ ^ 2 = R ^ 2 - x₁ ^ 2 := Real.sq_sqrt hy₁_rad.le
    have hy₁_pos : 0 < y₁ := Real.sqrt_pos.mpr hy₁_rad
    have htang : x₁ * t 0 + y₁ * t 1 ≤ x₁ ^ 2 + y₁ ^ 2 := by
      have hcs : (x₁ * t 0 + y₁ * t 1) ^ 2 ≤ (x₁ ^ 2 + y₁ ^ 2) * (t 0 ^ 2 + t 1 ^ 2) := by
        nlinarith only [sq_nonneg (x₁ * t 1 - y₁ * t 0)]
      have hxy_sq : x₁ ^ 2 + y₁ ^ 2 = R ^ 2 := by linarith only [hy₁_sq]
      rw [hxy_sq, hR_sq] at hcs
      rw [hxy_sq]
      nlinarith only [hcs, hR_gt, hr]
    have hslope : (a - a') * x₁ < 2 * h * y₁ := by
      have hsq : ((a - a') * x₁) ^ 2 < (2 * h * y₁) ^ 2 := by
        have haa' : a - a' ≤ r / 2 := by linarith only [ha_le, ha'_pos]
        have hx₁_nn : 0 ≤ x₁ := by dsimp only [x₁]; positivity
        have hlhs : ((a - a') * x₁) ^ 2 ≤ (r / 2) ^ 2 * (13 / 16 * R) ^ 2 := by
          have h1' : (a - a') ^ 2 ≤ (r / 2) ^ 2 := by nlinarith only [haa', ha'_le, ha'_pos, hr]
          have h2' : x₁ ^ 2 ≤ (13 / 16 * R) ^ 2 := by nlinarith only [hx₁_le, hx₁_nn]
          have hmul := mul_le_mul h1' h2' (sq_nonneg x₁) (by positivity)
          linarith only [hmul, (mul_pow (a - a') x₁ 2)]
        have hh2 : 15 / 16 * r ^ 2 ≤ h ^ 2 := by nlinarith only [hh_sq, ha_le, ha_pos]
        have hy₁2 : (87 / 256) * R ^ 2 ≤ y₁ ^ 2 := by nlinarith only [hy₁_sq, hx₁_le, hx₁_nn]
        have hrhs : 4 * (15 / 16 * r ^ 2) * (87 / 256 * R ^ 2) ≤ (2 * h * y₁) ^ 2 := by
          have hmul := mul_le_mul hh2 hy₁2 (by positivity) (by positivity)
          nlinarith only [hmul]
        have hpos_rR : 0 < r ^ 2 * R ^ 2 :=
          mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos (by linarith only [hR_gt, hr]))
        nlinarith only [hlhs, hrhs, hpos_rR]
      have h2hy_pos : 0 < 2 * h * y₁ := by positivity
      nlinarith only [hsq, h2hy_pos]
    have hupper : (a - a') * t 1 + 2 * h * t 0 < (a - a') * y₁ + 2 * h * x₁ := by
      have hm1 : (a - a') * (y₁ * t 1) ≤ (a - a') * (y₁ ^ 2 + x₁ * (x₁ - t 0)) := by
        have haa' : 0 < a - a' := by linarith only [ha'_le, ha'_pos]
        nlinarith only [htang, haa']
      have hm2 : (a - a') * (x₁ * (x₁ - t 0)) < 2 * h * y₁ * (x₁ - t 0) := by
        have hdiff : 0 < x₁ - t 0 := by linarith only [hx_lt]
        nlinarith only [hslope, hdiff]
      have hmul : y₁ * ((a - a') * t 1 + 2 * h * t 0) < y₁ * ((a - a') * y₁ + 2 * h * x₁) := by
        nlinarith only [hm1, hm2]
      nlinarith only [hmul, hy₁_pos]
    have hlower : h * (D + a' ^ 2) ≤ ((a - a') * t 1 + 2 * h * t 0) * a' := by
      nlinarith only [hstep1]
    have hcomb_y1 : h * (D + a' ^ 2) < ((a - a') * y₁ + 2 * h * x₁) * a' := by
      nlinarith only [hlower, hupper, ha'_pos]
    have hx₁_eq : 2 * a * x₁ = D + a ^ 2 := by dsimp only [x₁]; field_simp [ha_pos.ne']
    have hkey_y1 : h * (D - a * a') ≤ a * a' * y₁ := by
      have haa'_pos : 0 < a - a' := by linarith only [ha'_le, ha'_pos]
      have halg : a * (((a - a') * y₁ + 2 * h * x₁) * a' - h * (D + a' ^ 2)) =
          (a - a') * (a * a' * y₁ - h * (D - a * a')) := by
        calc a * (((a - a') * y₁ + 2 * h * x₁) * a' - h * (D + a' ^ 2))
            = a * (a - a') * y₁ * a' + h * (2 * a * x₁) * a' - a * h * (D + a' ^ 2) := by ring
          _ = a * (a - a') * y₁ * a' + h * (D + a ^ 2) * a' - a * h * (D + a' ^ 2) := by rw [hx₁_eq]
          _ = (a - a') * (a * a' * y₁ - h * (D - a * a')) := by ring
      have hpos_lhs : 0 < a * (((a - a') * y₁ + 2 * h * x₁) * a' - h * (D + a' ^ 2)) :=
        mul_pos ha_pos (by linarith only [hcomb_y1])
      nlinarith only [halg, hpos_lhs, haa'_pos]
    have hy₁_form : 4 * a ^ 2 * y₁ ^ 2 = 4 * a ^ 2 * h ^ 2 + 2 * a ^ 2 * D - D ^ 2 := by
      have hR2 : R ^ 2 = r ^ 2 + D := by dsimp only [D]; ring
      calc 4 * a ^ 2 * y₁ ^ 2
          = 4 * a ^ 2 * (r ^ 2 + D) - (2 * a * x₁) ^ 2 := by rw [hy₁_sq, hR2]; ring
        _ = 4 * a ^ 2 * (r ^ 2 + D) - (D + a ^ 2) ^ 2 := by rw [hx₁_eq]
        _ = 4 * a ^ 2 * (r ^ 2 - a ^ 2 / 4) + 2 * a ^ 2 * D - D ^ 2 := by ring
        _ = 4 * a ^ 2 * h ^ 2 + 2 * a ^ 2 * D - D ^ 2 := by rw [hh_sq]
    exact two_regions_sq_contra hr ha_pos ha_le ha'_pos hh_pos hh_sq hD_lo hy₁_pos hy₁_form hkey_y1

/-- **Sharp repair of Lemma B.1 (`main.tex:970-975, 988-1014`)**:
Every point `q` in the feasible region $R_f = C_{t_1} \cap C_{t_2}$ has Euclidean distance
strictly greater than $2\delta$ from `p = 0`. -/
theorem norm_gt_two_delta_of_mem_feasibleRegion {r a δ : ℝ} (hr : 0 < r) (ha_pos : 0 < a)
    (ha_le : a ≤ r / 2) (hδ_pos : 0 < δ) (hδ_le : δ ≤ a / 4) {q : Point2}
    (hq : q ∈ Metric.closedBall (quadT1 r a δ) r ∩ Metric.closedBall (quadT2 r a) r) :
    2 * δ < ‖q‖ := by
  by_contra hle
  push Not at hle
  have h1 : dist q (quadT1 r a δ) ≤ r := Metric.mem_closedBall.mp hq.1
  have h2 : dist q (quadT2 r a) ≤ r := Metric.mem_closedBall.mp hq.2
  have hnorm_pos : 0 < ‖q‖ := by
    by_contra h0
    push Not at h0
    have hq0 : q = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg q))
    rw [hq0, dist_comm] at h1
    have ht1_0 := (intersect_coordinate hr ha_pos ha_le hδ_pos hδ_le).1
    linarith only [h1, ht1_0, hδ_pos]
  set h := Real.sqrt (r ^ 2 - a ^ 2 / 4)
  have hh_sq : h ^ 2 = r ^ 2 - a ^ 2 / 4 := Real.sq_sqrt (by nlinarith only [hr, ha_pos, ha_le])
  have hh_pos : 0 < h := by
    have : 0 < h ^ 2 := by nlinarith only [hh_sq, hr, ha_pos, ha_le]
    nlinarith only [this, Real.sqrt_nonneg (r ^ 2 - a ^ 2 / 4)]
  have hrad2 : Real.sqrt ((2 * r) ^ 2 - a ^ 2) / 2 = h := by
    have hsq : (Real.sqrt ((2 * r) ^ 2 - a ^ 2) / 2) ^ 2 = h ^ 2 := by
      have h2r : Real.sqrt ((2 * r) ^ 2 - a ^ 2) ^ 2 = (2 * r) ^ 2 - a ^ 2 :=
        Real.sq_sqrt (by nlinarith only [hr, ha_pos, ha_le])
      nlinarith only [h2r, hh_sq]
    nlinarith only [hsq, hh_pos, Real.sqrt_nonneg ((2 * r) ^ 2 - a ^ 2)]
  set x₁ := quadT1 r a δ 0
  set y₁ := quadT1 r a δ 1
  have hy₁_pos : 0 < y₁ := by
    dsimp only [y₁, quadT1, mkPoint_one]
    have hnum : 0 < ((2 * r + δ) ^ 2 - a ^ 2) * (a ^ 2 - δ ^ 2) := by
      have ha1 : 0 < (2 * r + δ) ^ 2 - a ^ 2 := by nlinarith only [hr, ha_pos, ha_le, hδ_pos]
      have ha2 : 0 < a ^ 2 - δ ^ 2 := by nlinarith only [ha_pos, hδ_pos, hδ_le]
      positivity
    exact div_pos (Real.sqrt_pos.mpr hnum) (by positivity)
  have ht1_norm : x₁ ^ 2 + y₁ ^ 2 = (r + δ) ^ 2 := by
    have hdist := (intersect_coordinate hr ha_pos ha_le hδ_pos hδ_le).1
    have hsq := dist_sq_eq (quadT1 r a δ) 0
    simp only [PiLp.zero_apply, sub_zero] at hsq
    rw [hdist] at hsq
    exact hsq.symm
  have hq_sq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := (norm_sq_eq q).symm
  have hineq1 : (r + δ) ^ 2 - r ^ 2 + ‖q‖ ^ 2 ≤ 2 * x₁ * q 0 + 2 * y₁ * q 1 := by
    have hsq1 : (q 0 - x₁) ^ 2 + (q 1 - y₁) ^ 2 ≤ r ^ 2 := (dist_le_iff_sq_le hr.le).mp h1
    nlinarith only [hsq1, ht1_norm, hq_sq]
  have hineq2 : ‖q‖ ^ 2 ≤ a * q 0 - 2 * h * q 1 := by
    have hsq2 : (q 0 - a / 2) ^ 2 + (q 1 - (-h)) ^ 2 ≤ r ^ 2 := by
      have := (dist_le_iff_sq_le hr.le).mp h2
      simpa only [quadT2, mkPoint_zero, mkPoint_one, hrad2] using this
    nlinarith only [hsq2, hh_sq, hq_sq]
  have helim : h * ((r + δ) ^ 2 - r ^ 2) + (y₁ + h) * ‖q‖ ^ 2 ≤ (a * y₁ + 2 * h * x₁) * q 0 := by
    have hm1 := mul_le_mul_of_nonneg_left hineq2 hy₁_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hineq1 hh_pos.le
    nlinarith only [hm1, hm2]
  have hq0_le : q 0 ≤ ‖q‖ := by nlinarith only [hq_sq, norm_nonneg q]
  have hcoeff_pos : 0 < a * y₁ + 2 * h * x₁ := by
    have hx₁_pos : 0 < x₁ := by dsimp only [x₁, quadT1, mkPoint_zero]; positivity
    nlinarith only [ha_pos, hy₁_pos, hh_pos, hx₁_pos]
  set a' := ‖q‖
  have ha'_le : a' ≤ a / 2 := by linarith only [hle, hδ_le]
  have hstep1 : h * ((r + δ) ^ 2 - r ^ 2) + (y₁ + h) * a' ^ 2 ≤ (a * y₁ + 2 * h * x₁) * a' := by
    nlinarith only [helim, hq0_le, hcoeff_pos]
  set D := (r + δ) ^ 2 - r ^ 2
  have hD_lo : r * a' + a' ^ 2 / 4 ≤ D := by
    dsimp only [D]; nlinarith only [hle, hnorm_pos, hr, hδ_pos]
  have hx₁_eq : 2 * a * x₁ = D + a ^ 2 := by
    dsimp only [x₁, quadT1, mkPoint_zero, D]
    field_simp [ha_pos.ne']
    ring
  have hkey : h * (D - a * a') ≤ a * a' * y₁ := by
    have haa'_pos : 0 < a - a' := by linarith only [ha'_le, hnorm_pos]
    have halg : a * ((a * y₁ + 2 * h * x₁) * a' - (h * D + (y₁ + h) * a' ^ 2)) =
        (a - a') * (a * a' * y₁ - h * (D - a * a')) := by
      calc a * ((a * y₁ + 2 * h * x₁) * a' - (h * D + (y₁ + h) * a' ^ 2))
          = a ^ 2 * y₁ * a' + h * (2 * a * x₁) * a' - a * h * D - a * y₁ * a' ^ 2 -
              a * h * a' ^ 2 := by ring
        _ = a ^ 2 * y₁ * a' + h * (D + a ^ 2) * a' - a * h * D - a * y₁ * a' ^ 2 -
              a * h * a' ^ 2 := by rw [hx₁_eq]
        _ = (a - a') * (a * a' * y₁ - h * (D - a * a')) := by ring
    have hnn : 0 ≤ a * ((a * y₁ + 2 * h * x₁) * a' - (h * D + (y₁ + h) * a' ^ 2)) :=
      mul_nonneg ha_pos.le (by linarith only [hstep1])
    nlinarith only [halg, hnn, haa'_pos]
  have hy₁_form : 4 * a ^ 2 * y₁ ^ 2 = 4 * a ^ 2 * h ^ 2 + 2 * a ^ 2 * D - D ^ 2 := by
    have hR2 : (r + δ) ^ 2 = r ^ 2 + D := by dsimp only [D]; ring
    calc 4 * a ^ 2 * y₁ ^ 2
        = 4 * a ^ 2 * (x₁ ^ 2 + y₁ ^ 2) - (2 * a * x₁) ^ 2 := by ring
      _ = 4 * a ^ 2 * (r ^ 2 + D) - (D + a ^ 2) ^ 2 := by rw [ht1_norm, hR2, hx₁_eq]
      _ = 4 * a ^ 2 * (r ^ 2 - a ^ 2 / 4) + 2 * a ^ 2 * D - D ^ 2 := by ring
      _ = 4 * a ^ 2 * h ^ 2 + 2 * a ^ 2 * D - D ^ 2 := by rw [hh_sq]
  exact two_regions_sq_contra hr ha_pos ha_le hnorm_pos hh_pos hh_sq hD_lo hy₁_pos hy₁_form hkey

/-- Stereographic projection of the circle of radius `r` centered at `s'` from a point `w` on
that circle onto `ℝ`. -/
private noncomputable def stereoPt (s' w : Point2) (r τ : ℝ) : Point2 :=
  let e1x := (s' 0 - w 0) / r
  let e1y := (s' 1 - w 1) / r
  let e2x := -e1y
  let e2y := e1x
  let c1 := (1 - τ ^ 2) / (1 + τ ^ 2) * r
  let c2 := (2 * τ) / (1 + τ ^ 2) * r
  mkPoint (s' 0 + c1 * e1x + c2 * e2x) (s' 1 + c1 * e1y + c2 * e2y)

private theorem continuous_stereoPt (s' w : Point2) (r : ℝ) :
    Continuous (stereoPt s' w r) := by
  have hden : ∀ τ : ℝ, 1 + τ ^ 2 ≠ 0 := fun τ ↦ by positivity
  have hc1 : Continuous (fun τ : ℝ ↦ (1 - τ ^ 2) / (1 + τ ^ 2) * r) :=
    ((continuous_const.sub (continuous_pow 2)).div
      (continuous_const.add (continuous_pow 2)) hden).mul continuous_const
  have hc2 : Continuous (fun τ : ℝ ↦ (2 * τ) / (1 + τ ^ 2) * r) :=
    ((continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_pow 2)) hden).mul continuous_const
  have hpi : Continuous (fun τ : ℝ ↦
      (![s' 0 + (1 - τ ^ 2) / (1 + τ ^ 2) * r * ((s' 0 - w 0) / r) +
          (2 * τ) / (1 + τ ^ 2) * r * (-((s' 1 - w 1) / r)),
         s' 1 + (1 - τ ^ 2) / (1 + τ ^ 2) * r * ((s' 1 - w 1) / r) +
          (2 * τ) / (1 + τ ^ 2) * r * ((s' 0 - w 0) / r)] : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact ((continuous_const.add (hc1.mul continuous_const)).add (hc2.mul continuous_const))
    · exact ((continuous_const.add (hc1.mul continuous_const)).add (hc2.mul continuous_const))
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

/-- If `w` lies on `∂C_{s'}` and inside both `C_0` and `C_s`, while `s'` lies in the open
balls `B(0, r)` and `B(s, r)`, then `C_{s'} \ (C_0 ∪ C_s)` is preconnected. -/
private theorem isPreconnected_diff_of_witness {r : ℝ} (hr : 0 < r) {s s' w : Point2}
    (hs'0 : dist s' 0 < r) (hs's : dist s' s < r)
    (hw_s' : dist w s' = r) (hw_0 : dist w 0 ≤ r) (hw_s : dist w s ≤ r) :
    IsPreconnected (Metric.closedBall s' r \ (Metric.closedBall 0 r ∪ Metric.closedBall s r)) := by
  set E : Set Point2 := Metric.closedBall s' r \ (Metric.closedBall 0 r ∪ Metric.closedBall s r)
  set B_E : Set Point2 := {q ∈ E | dist q s' = r}
  have hr0 : r ≠ 0 := hr.ne'
  set e1x := (s' 0 - w 0) / r
  set e1y := (s' 1 - w 1) / r
  have he1_sq : e1x ^ 2 + e1y ^ 2 = 1 := by
    have hsq := dist_sq_eq w s'
    rw [hw_s'] at hsq
    dsimp only [e1x, e1y]
    field_simp
    linarith only [hsq]
  have hstereo_dist : ∀ τ : ℝ, dist (stereoPt s' w r τ) s' = r := by
    intro τ
    have hden : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have hsq : dist (stereoPt s' w r τ) s' ^ 2 = r ^ 2 := by
      rw [dist_sq_eq]; simp only [stereoPt, mkPoint_zero, mkPoint_one]
      have h1 : s' 0 + (1 - τ ^ 2) / (1 + τ ^ 2) * r * e1x +
          2 * τ / (1 + τ ^ 2) * r * -e1y - s' 0 =
          ((1 - τ ^ 2) / (1 + τ ^ 2) * r) * e1x - (2 * τ / (1 + τ ^ 2) * r) * e1y := by ring
      have h2 : s' 1 + (1 - τ ^ 2) / (1 + τ ^ 2) * r * e1y +
          2 * τ / (1 + τ ^ 2) * r * e1x - s' 1 =
          ((1 - τ ^ 2) / (1 + τ ^ 2) * r) * e1y + (2 * τ / (1 + τ ^ 2) * r) * e1x := by ring
      rw [h1, h2]
      have h3 : (((1 - τ ^ 2) / (1 + τ ^ 2) * r) * e1x - (2 * τ / (1 + τ ^ 2) * r) * e1y) ^ 2 +
          (((1 - τ ^ 2) / (1 + τ ^ 2) * r) * e1y + (2 * τ / (1 + τ ^ 2) * r) * e1x) ^ 2 =
          (e1x ^ 2 + e1y ^ 2) *
            (((1 - τ ^ 2) / (1 + τ ^ 2)) ^ 2 + (2 * τ / (1 + τ ^ 2)) ^ 2) * r ^ 2 := by ring
      rw [h3, he1_sq, one_mul]
      have h4 : ((1 - τ ^ 2) / (1 + τ ^ 2)) ^ 2 + (2 * τ / (1 + τ ^ 2)) ^ 2 = 1 := by
        field_simp [hden.ne']
        ring
      rw [h4, one_mul]
    nlinarith only [hsq, hr, dist_nonneg (x := stereoPt s' w r τ) (y := s')]
  have hconvex_out : ∀ c : Point2, dist w c ≤ r →
      Convex ℝ {τ : ℝ | r < dist (stereoPt s' w r τ) c} := by
    intro c hwc
    set dx := c 0 - s' 0
    set dy := c 1 - s' 1
    set p1 := dx * e1x + dy * e1y
    set p2 := dx * (-e1y) + dy * e1x
    set A := r ^ 2 - dist w c ^ 2
    have hA_nn : 0 ≤ A := by
      dsimp only [A]
      nlinarith only [hwc, hr, dist_nonneg (x := w) (y := c)]
    have hA_eq : A = -(dx ^ 2 + dy ^ 2) - 2 * r * p1 := by
      have hw_eq0 : w 0 - c 0 = -dx - r * e1x := by
        dsimp only [dx, e1x]; field_simp; ring
      have hw_eq1 : w 1 - c 1 = -dy - r * e1y := by
        dsimp only [dy, e1y]; field_simp; ring
      have hwsq := dist_sq_eq w c
      rw [hw_eq0, hw_eq1] at hwsq
      dsimp only [A, p1]
      nlinarith only [hwsq, he1_sq]
    have hiff : ∀ τ : ℝ, r < dist (stereoPt s' w r τ) c ↔
        A * τ ^ 2 + (4 * r * p2) * τ + (2 * r * p1 - (dx ^ 2 + dy ^ 2)) < 0 := by
      intro τ
      have hden : (0 : ℝ) < 1 + τ ^ 2 := by positivity
      have hdsq : dist (stereoPt s' w r τ) c ^ 2 =
          r ^ 2 + (dx ^ 2 + dy ^ 2) -
            2 * r * ((1 - τ ^ 2) / (1 + τ ^ 2) * p1 + (2 * τ) / (1 + τ ^ 2) * p2) := by
        have h1 : (stereoPt s' w r τ 0 - c 0) =
            (stereoPt s' w r τ 0 - s' 0) - dx := by dsimp only [dx]; ring
        have h2 : (stereoPt s' w r τ 1 - c 1) =
            (stereoPt s' w r τ 1 - s' 1) - dy := by dsimp only [dy]; ring
        have hs1 := dist_sq_eq (stereoPt s' w r τ) s'
        rw [hstereo_dist τ] at hs1
        rw [dist_sq_eq, h1, h2]
        have hdot : (stereoPt s' w r τ 0 - s' 0) * dx + (stereoPt s' w r τ 1 - s' 1) * dy =
            r * ((1 - τ ^ 2) / (1 + τ ^ 2) * p1 + (2 * τ) / (1 + τ ^ 2) * p2) := by
          simp only [stereoPt, mkPoint_zero, mkPoint_one, p1, p2]
          ring
        nlinarith only [hs1, hdot]
      have hgt_iff : r < dist (stereoPt s' w r τ) c ↔ r ^ 2 < dist (stereoPt s' w r τ) c ^ 2 := by
        constructor <;> intro h <;>
          nlinarith only [h, hr, dist_nonneg (x := stereoPt s' w r τ) (y := c)]
      rw [hgt_iff, hdsq]
      have hmul_iff : (0 : ℝ) < (dx ^ 2 + dy ^ 2) -
            2 * r * ((1 - τ ^ 2) / (1 + τ ^ 2) * p1 + (2 * τ) / (1 + τ ^ 2) * p2) ↔
          A * τ ^ 2 + (4 * r * p2) * τ + (2 * r * p1 - (dx ^ 2 + dy ^ 2)) < 0 := by
        have hident : (1 + τ ^ 2) * ((dx ^ 2 + dy ^ 2) -
            2 * r * ((1 - τ ^ 2) / (1 + τ ^ 2) * p1 + (2 * τ) / (1 + τ ^ 2) * p2)) =
            -(A * τ ^ 2 + (4 * r * p2) * τ + (2 * r * p1 - (dx ^ 2 + dy ^ 2))) := by
          rw [hA_eq]
          field_simp [hden.ne']
          ring
        constructor <;> intro h <;> nlinarith only [hident, h, hden]
      constructor
      · intro h; exact hmul_iff.mp (by linarith only [h])
      · intro h; linarith only [hmul_iff.mpr h]
    intro τ₁ hτ₁ τ₂ hτ₂ a₁ a₂ ha₁ ha₂ hsum
    rw [Set.mem_ofPred_eq, hiff] at hτ₁ hτ₂ ⊢
    simp only [smul_eq_mul]
    set B := 4 * r * p2
    set C := 2 * r * p1 - (dx ^ 2 + dy ^ 2)
    have hconv_q : A * (a₁ * τ₁ + a₂ * τ₂) ^ 2 + B * (a₁ * τ₁ + a₂ * τ₂) + C =
        a₁ * (A * τ₁ ^ 2 + B * τ₁ + C) + a₂ * (A * τ₂ ^ 2 + B * τ₂ + C) -
        A * a₁ * a₂ * (τ₁ - τ₂) ^ 2 := by
      have ha2_eq : a₂ = 1 - a₁ := by linarith only [hsum]
      rw [ha2_eq]
      ring
    have hnonpos : 0 ≤ A * a₁ * a₂ * (τ₁ - τ₂) ^ 2 := by positivity
    have hlin : a₁ * (A * τ₁ ^ 2 + B * τ₁ + C) + a₂ * (A * τ₂ ^ 2 + B * τ₂ + C) < 0 := by
      by_cases ha1z : a₁ = 0
      · have ha2 : a₂ = 1 := by linarith only [ha1z, hsum]
        rw [ha1z, ha2]; linarith only [hτ₂]
      · have ha1p : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm ha1z)
        nlinarith only [hτ₁, hτ₂, ha1p, ha₂]
    linarith only [hconv_q, hnonpos, hlin]
  let S_τ : Set ℝ := {τ | r < dist (stereoPt s' w r τ) 0} ∩ {τ | r < dist (stereoPt s' w r τ) s}
  have hS_pre : IsPreconnected S_τ :=
    ((hconvex_out 0 hw_0).inter (hconvex_out s hw_s)).isPreconnected
  have himg_eq : stereoPt s' w r '' S_τ = B_E := by
    ext q
    constructor
    · rintro ⟨τ, ⟨h0, hs⟩, rfl⟩
      refine ⟨⟨Metric.mem_closedBall.mpr (hstereo_dist τ).le, ?_⟩, hstereo_dist τ⟩
      rintro (h | h)
      · exact not_lt_of_ge (Metric.mem_closedBall.mp h) h0
      · exact not_lt_of_ge (Metric.mem_closedBall.mp h) hs
    · rintro ⟨⟨_, hout⟩, hq_s'⟩
      have hq0 : r < dist q 0 := by
        by_contra hle; push Not at hle
        exact hout (Or.inl (Metric.mem_closedBall.mpr hle))
      have hqs : r < dist q s := by
        by_contra hle; push Not at hle
        exact hout (Or.inr (Metric.mem_closedBall.mpr hle))
      have hq_ne_w : q ≠ w := by
        intro heq; rw [heq] at hq0; linarith only [hq0, hw_0]
      set c1 := (q 0 - s' 0) * e1x + (q 1 - s' 1) * e1y
      set c2 := (q 0 - s' 0) * (-e1y) + (q 1 - s' 1) * e1x
      have hc_sq : c1 ^ 2 + c2 ^ 2 = r ^ 2 := by
        have hqsq := dist_sq_eq q s'
        rw [hq_s'] at hqsq
        have hident : c1 ^ 2 + c2 ^ 2 =
            (e1x ^ 2 + e1y ^ 2) * ((q 0 - s' 0) ^ 2 + (q 1 - s' 1) ^ 2) := by
          dsimp only [c1, c2]; ring
        rw [hident, he1_sq, one_mul, ← hqsq]
      have hrc1_pos : 0 < r + c1 := by
        by_contra hle; push Not at hle
        have hc1_eq : c1 = -r := by nlinarith only [hle, hc_sq, hr]
        have hc2_eq : c2 = 0 := by rw [hc1_eq] at hc_sq; nlinarith only [hc_sq]
        apply hq_ne_w
        apply point2_ext
        · have : q 0 - s' 0 = c1 * e1x - c2 * e1y := by
            have : c1 * e1x - c2 * e1y = (e1x ^ 2 + e1y ^ 2) * (q 0 - s' 0) := by
              dsimp only [c1, c2]; ring
            rw [this, he1_sq, one_mul]
          rw [hc1_eq, hc2_eq] at this
          dsimp only [e1x] at this
          field_simp at this
          linarith only [this]
        · have : q 1 - s' 1 = c1 * e1y + c2 * e1x := by
            have : c1 * e1y + c2 * e1x = (e1x ^ 2 + e1y ^ 2) * (q 1 - s' 1) := by
              dsimp only [c1, c2]; ring
            rw [this, he1_sq, one_mul]
          rw [hc1_eq, hc2_eq] at this
          dsimp only [e1y] at this
          field_simp at this
          linarith only [this]
      let τ := c2 / (r + c1)
      have hst_eq : stereoPt s' w r τ = q := by
        have h1 : (1 - τ ^ 2) / (1 + τ ^ 2) * r = c1 := by
          dsimp only [τ]
          have hden2 : (r + c1) ^ 2 + c2 ^ 2 = 2 * r * (r + c1) := by nlinarith only [hc_sq]
          have hnum2 : (r + c1) ^ 2 - c2 ^ 2 = 2 * c1 * (r + c1) := by nlinarith only [hc_sq]
          have h1τ : 1 + (c2 / (r + c1)) ^ 2 = 2 * r / (r + c1) := by
            field_simp [hrc1_pos.ne']; linarith only [hden2]
          have h2τ : 1 - (c2 / (r + c1)) ^ 2 = 2 * c1 / (r + c1) := by
            field_simp [hrc1_pos.ne']; linarith only [hnum2]
          rw [h1τ, h2τ]
          field_simp [hrc1_pos.ne', hr0]
        have h2 : (2 * τ) / (1 + τ ^ 2) * r = c2 := by
          dsimp only [τ]
          have hden2 : (r + c1) ^ 2 + c2 ^ 2 = 2 * r * (r + c1) := by nlinarith only [hc_sq]
          have h1τ : 1 + (c2 / (r + c1)) ^ 2 = 2 * r / (r + c1) := by
            field_simp [hrc1_pos.ne']; linarith only [hden2]
          rw [h1τ]
          field_simp [hrc1_pos.ne', hr0]
        apply point2_ext <;> simp only [stereoPt, mkPoint_zero, mkPoint_one]
        · rw [h1, h2]
          have : c1 * e1x + c2 * -e1y = (e1x ^ 2 + e1y ^ 2) * (q 0 - s' 0) := by
            dsimp only [c1, c2]; ring
          rw [add_assoc, this, he1_sq, one_mul]; ring
        · rw [h1, h2]
          have : c1 * e1y + c2 * e1x = (e1x ^ 2 + e1y ^ 2) * (q 1 - s' 1) := by
            dsimp only [c1, c2]; ring
          rw [add_assoc, this, he1_sq, one_mul]; ring
      exact ⟨τ, ⟨by simpa [S_τ, hst_eq] using hq0, by simpa [S_τ, hst_eq] using hqs⟩, hst_eq⟩
  have hBE_pre : IsPreconnected B_E := by
    rw [← himg_eq]
    exact hS_pre.image (stereoPt s' w r) (continuous_stereoPt s' w r).continuousOn
  have hrad_conn : ∀ t ∈ E, ∃ b ∈ B_E, ∃ K : Set Point2,
      IsPreconnected K ∧ K ⊆ E ∧ t ∈ K ∧ b ∈ K := by
    intro t ht
    have ht_s' : dist t s' ≤ r := Metric.mem_closedBall.mp ht.1
    have ht_0 : r < dist t 0 := by
      by_contra hle; push Not at hle; exact ht.2 (Or.inl (Metric.mem_closedBall.mpr hle))
    have ht_s : r < dist t s := by
      by_contra hle; push Not at hle; exact ht.2 (Or.inr (Metric.mem_closedBall.mpr hle))
    have hts'_pos : 0 < dist t s' := by
      by_contra h0; push Not at h0
      have hts' : t = s' := dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
      rw [hts'] at ht_0; linarith only [ht_0, hs'0]
    let Λ := r / dist t s'
    have hΛ_ge : 1 ≤ Λ := (one_le_div hts'_pos).mpr ht_s'
    let ray (lam : ℝ) : Point2 := s' + lam • (t - s')
    have hray_cont : Continuous ray :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hray_sub : ray '' Set.Icc 1 Λ ⊆ E := by
      rintro _ ⟨lam, ⟨hlam1, hlam2⟩, rfl⟩
      refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
      · have hdist : dist (ray lam) s' = lam * dist t s' := by
          simp only [ray, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by linarith only [hlam1] : 0 ≤ lam)]
        rw [hdist]
        exact (le_div_iff₀ hts'_pos).mp hlam2
      · have hgrow : ∀ c : Point2, dist s' c < r → r < dist t c → r < dist (ray lam) c := by
          intro c hsc htc
          have hsq : dist (ray lam) c ^ 2 =
              dist t c ^ 2 + (lam - 1) * ((dist t c ^ 2 - dist s' c ^ 2) +
                lam * dist t s' ^ 2) := by
            rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, dist_sq_eq]
            simp only [ray, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            ring
          have hgt : r ^ 2 < dist (ray lam) c ^ 2 := by
            have h1 : r ^ 2 < dist t c ^ 2 := by nlinarith only [htc, hr]
            have h2 : dist s' c ^ 2 < r ^ 2 := by
              nlinarith only [hsc, hr, dist_nonneg (x := s') (y := c)]
            have h3 : 0 ≤ (lam - 1) * ((dist t c ^ 2 - dist s' c ^ 2) + lam * dist t s' ^ 2) := by
              have ha : 0 ≤ lam - 1 := by linarith only [hlam1]
              have hb : 0 ≤ (dist t c ^ 2 - dist s' c ^ 2) + lam * dist t s' ^ 2 := by
                nlinarith only [h1, h2, hlam1, sq_nonneg (dist t s')]
              positivity
            linarith only [hsq, h1, h3]
          nlinarith only [hgt, hr, dist_nonneg (x := ray lam) (y := c)]
        rintro (hc | hc)
        · exact not_lt_of_ge (Metric.mem_closedBall.mp hc) (hgrow 0 hs'0 ht_0)
        · exact not_lt_of_ge (Metric.mem_closedBall.mp hc) (hgrow s hs's ht_s)
    have hb_dist : dist (ray Λ) s' = r := by
      simp only [ray, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith only [hΛ_ge] : 0 ≤ Λ)]
      rw [← dist_eq_norm]
      dsimp only [Λ]; field_simp [hts'_pos.ne']
    have hb_mem : ray Λ ∈ B_E := ⟨hray_sub ⟨Λ, ⟨hΛ_ge, le_rfl⟩, rfl⟩, hb_dist⟩
    have ht_eq : ray 1 = t := by simp [ray]
    exact ⟨ray Λ, hb_mem, ray '' Set.Icc 1 Λ,
      isPreconnected_Icc.image ray hray_cont.continuousOn,
      hray_sub, ⟨1, ⟨le_rfl, hΛ_ge⟩, ht_eq⟩, ⟨Λ, ⟨hΛ_ge, le_rfl⟩, rfl⟩⟩
  intro U V hU hV hEsub hEU hEV
  obtain ⟨t₁, ht₁E, ht₁U⟩ := hEU
  obtain ⟨t₂, ht₂E, ht₂V⟩ := hEV
  obtain ⟨b₁, hb₁, K₁, hK₁_pre, hK₁_sub, ht₁K₁, hb₁K₁⟩ := hrad_conn t₁ ht₁E
  obtain ⟨b₂, hb₂, K₂, hK₂_pre, hK₂_sub, ht₂K₂, hb₂K₂⟩ := hrad_conn t₂ ht₂E
  by_cases h1 : (K₁ ∩ (U ∩ V)).Nonempty
  · obtain ⟨x, hxK, hxUV⟩ := h1; exact ⟨x, hK₁_sub hxK, hxUV⟩
  by_cases h2 : (K₂ ∩ (U ∩ V)).Nonempty
  · obtain ⟨x, hxK, hxUV⟩ := h2; exact ⟨x, hK₂_sub hxK, hxUV⟩
  have hb₁U : b₁ ∈ U := by
    rcases hEsub hb₁.1 with hU' | hV'
    · exact hU'
    · exfalso
      obtain ⟨x, hxK, hxUV⟩ := hK₁_pre U V hU hV (hK₁_sub.trans hEsub)
        ⟨t₁, ht₁K₁, ht₁U⟩ ⟨b₁, hb₁K₁, hV'⟩
      exact h1 ⟨x, hxK, hxUV⟩
  have hb₂V : b₂ ∈ V := by
    rcases hEsub hb₂.1 with hU' | hV'
    · exfalso
      obtain ⟨x, hxK, hxUV⟩ := hK₂_pre U V hU hV (hK₂_sub.trans hEsub)
        ⟨b₂, hb₂K₂, hU'⟩ ⟨t₂, ht₂K₂, ht₂V⟩
      exact h2 ⟨x, hxK, hxUV⟩
    · exact hV'
  obtain ⟨x, hxB, hxUV⟩ := hBE_pre U V hU hV (fun q hq ↦ hEsub hq.1)
    ⟨b₁, hb₁, hb₁U⟩ ⟨b₂, hb₂, hb₂V⟩
  exact ⟨x, hxB.1, hxUV⟩

/-- In the canonical frame (`p = 0, s = (a, 0), s' = (x', y')` with `y' ≥ 0`), disconnectedness
of `C_{s'} \ (C_0 ∪ C_s)` forces `a * x' - 2 * h * y' > a' ^ 2` (i.e. `u₋ ∈ int(C_{s'})`). -/
theorem u_minus_in_of_not_isPreconnected {r a a' x' y' : ℝ}
    (hr : 0 < r) (ha'_pos : 0 < a') (ha'_le : a' ≤ a / 2) (ha_le : a ≤ r / 2)
    (hs' : x' ^ 2 + y' ^ 2 = a' ^ 2)
    (hdisc : ¬ IsPreconnected (Metric.closedBall (mkPoint x' y') r \
      (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r))) :
    a' ^ 2 < a * x' - 2 * Real.sqrt (r ^ 2 - a ^ 2 / 4) * y' := by
  by_contra hle
  push Not at hle
  apply hdisc
  set s := mkPoint a 0
  set s' := mkPoint x' y'
  set h := Real.sqrt (r ^ 2 - a ^ 2 / 4)
  have ha_pos : 0 < a := by linarith only [ha'_pos, ha'_le]
  have hh_sq : h ^ 2 = r ^ 2 - a ^ 2 / 4 := Real.sq_sqrt (by nlinarith only [hr, ha_pos, ha_le])
  set u := mkPoint (a / 2) (-h)
  have hs'0 : dist s' 0 < r := by
    have hsq : dist s' 0 ^ 2 = a' ^ 2 := by
      rw [dist_sq_eq]
      simp only [s', mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
      exact hs'
    nlinarith only [hsq, ha'_pos, ha'_le, ha_le, hr, dist_nonneg (x := s') (y := 0)]
  have hs's : dist s' s < r := by
    have htri : dist s' s ≤ dist s' 0 + dist 0 s := dist_triangle _ _ _
    have hs'0_eq : dist s' 0 = a' := by
      have hsq : dist s' 0 ^ 2 = a' ^ 2 := by
        rw [dist_sq_eq]
        simp only [s', mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
        exact hs'
      nlinarith only [hsq, ha'_pos, dist_nonneg (x := s') (y := 0)]
    have h0s : dist 0 s = a := by
      have hsq : dist 0 s ^ 2 = a ^ 2 := by
        rw [dist_sq_eq]; simp only [s, mkPoint_zero, mkPoint_one, PiLp.zero_apply, zero_sub]; ring
      nlinarith only [hsq, ha_pos, dist_nonneg (x := 0) (y := s)]
    linarith only [htri, hs'0_eq, h0s, ha'_le, ha_le, hr]
  have hu0 : dist u 0 = r := by
    have hsq : dist u 0 ^ 2 = r ^ 2 := by
      rw [dist_sq_eq]; simp only [u, mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
      nlinarith only [hh_sq]
    nlinarith only [hsq, hr, dist_nonneg (x := u) (y := 0)]
  have hus : dist u s = r := by
    have hsq : dist u s ^ 2 = r ^ 2 := by
      rw [dist_sq_eq]; simp only [u, s, mkPoint_zero, mkPoint_one, sub_zero]
      nlinarith only [hh_sq]
    nlinarith only [hsq, hr, dist_nonneg (x := u) (y := s)]
  have hus' : r ≤ dist u s' := by
    have hsq : r ^ 2 ≤ dist u s' ^ 2 := by
      rw [dist_sq_eq]; simp only [u, s', mkPoint_zero, mkPoint_one]
      nlinarith only [hh_sq, hs', hle]
    nlinarith only [hsq, hr, dist_nonneg (x := u) (y := s')]
  have hus'_pos : 0 < dist u s' := lt_of_lt_of_le hr hus'
  let lam0 : ℝ := r / dist u s'
  have hlam0_pos : 0 ≤ lam0 := by positivity
  have hlam0_le : lam0 ≤ 1 := (div_le_one hus'_pos).mpr hus'
  let w : Point2 := (1 - lam0) • s' + lam0 • u
  have hw_s' : dist w s' = r := by
    have hsub : w - s' = lam0 • (u - s') := by simp only [w]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0_pos, ← dist_eq_norm]
    dsimp only [lam0]; field_simp [hus'_pos.ne']
  have hw_0 : dist w 0 ≤ r := by
    have hmem : w ∈ Metric.closedBall (0 : Point2) r :=
      convex_closedBall (0 : Point2) r
        (Metric.mem_closedBall.mpr hs'0.le) (Metric.mem_closedBall.mpr hu0.le)
        (show (0 : ℝ) ≤ 1 - lam0 by linarith only [hlam0_le]) hlam0_pos (by ring)
    exact Metric.mem_closedBall.mp hmem
  have hw_s : dist w s ≤ r := by
    have hmem : w ∈ Metric.closedBall s r :=
      convex_closedBall s r
        (Metric.mem_closedBall.mpr hs's.le) (Metric.mem_closedBall.mpr hus.le)
        (show (0 : ℝ) ≤ 1 - lam0 by linarith only [hlam0_le]) hlam0_pos (by ring)
    exact Metric.mem_closedBall.mp hmem
  exact isPreconnected_diff_of_witness hr hs'0 hs's hw_s' hw_0 hw_s

/-- **Lemma 5.6 (`lemma:two-regions-close`, `main.tex:662-666, 919-1067`)**:
Let `s` and `s'` be sensors at distances `a` and `a'` from station `p` with
`0 < a' ≤ a / 2 ≤ r / 4`. If `C_{s'} \ (C_p ∪ C_s)` contains two disjoint regions (i.e., is not
preconnected), then every point in `C_{s'} \ (C_p ∪ C_s)` lies at distance at most `r + a' / 2`
from `p`. -/
theorem two_regions_close {r : ℝ} (hr : 0 < r) {p s s' : Point2}
    (ha'_pos : 0 < dist s' p) (ha'_le : dist s' p ≤ dist s p / 2)
    (ha_le : dist s p ≤ r / 2)
    (hdisc : ¬ IsPreconnected
      (Metric.closedBall s' r \ (Metric.closedBall p r ∪ Metric.closedBall s r))) :
    ∀ t ∈ Metric.closedBall s' r \ (Metric.closedBall p r ∪ Metric.closedBall s r),
      dist t p ≤ r + dist s' p / 2 := by
  set a := dist s p
  set a' := dist s' p
  have ha_pos : 0 < a := by linarith only [ha'_pos, ha'_le]
  let Φ : Point2 → Point2 := fun q ↦
    if 0 ≤ alignFrame p s s' 1 then alignFrame p s q else reflectY (alignFrame p s q)
  let Ψ : Point2 → Point2 := fun w ↦
    if 0 ≤ alignFrame p s s' 1 then unalignFrame p s w else unalignFrame p s (reflectY w)
  have hΨ_cont : Continuous Ψ := by
    dsimp only [Ψ]; split_ifs
    · exact continuous_unalignFrame p s
    · exact (continuous_unalignFrame p s).comp continuous_reflectY
  have hΦ_dist : ∀ q₁ q₂ : Point2, dist (Φ q₁) (Φ q₂) = dist q₁ q₂ := by
    intro q₁ q₂; dsimp only [Φ]; split_ifs
    · exact dist_alignFrame ha_pos q₁ q₂
    · rw [dist_reflectY, dist_alignFrame ha_pos]
  have hΦΨ : ∀ w : Point2, Φ (Ψ w) = w := by
    intro w; dsimp only [Φ, Ψ]; split_ifs
    · exact alignFrame_unalignFrame ha_pos w
    · rw [alignFrame_unalignFrame ha_pos, reflectY_invol]
  have hΨΦ : ∀ q : Point2, Ψ (Φ q) = q := by
    intro q; dsimp only [Φ, Ψ]; split_ifs
    · exact unalignFrame_alignFrame ha_pos q
    · rw [reflectY_invol, unalignFrame_alignFrame ha_pos]
  have hΦ_p : Φ p = 0 := by
    dsimp only [Φ]; split_ifs
    · exact alignFrame_self p s
    · rw [alignFrame_self]; apply point2_ext <;> simp
  have hΦ_s : Φ s = mkPoint a 0 := by
    dsimp only [Φ]; split_ifs
    · exact alignFrame_s ha_pos
    · rw [alignFrame_s ha_pos]; apply point2_ext <;> simp [a]
  have hΦ_s'_y : 0 ≤ Φ s' 1 := by
    dsimp only [Φ]; split_ifs with h
    · exact h
    · simp only [reflectY_one]; linarith only [lt_of_not_ge h]
  set x' := Φ s' 0
  set y' := Φ s' 1
  have hs'_eq : Φ s' = mkPoint x' y' := point2_ext rfl rfl
  have hs'_sq : x' ^ 2 + y' ^ 2 = a' ^ 2 := by
    have h1 : dist (Φ s') 0 = a' := by rw [← hΦ_p, hΦ_dist]
    have h2 := dist_sq_eq (Φ s') 0
    simp only [PiLp.zero_apply, sub_zero] at h2
    rw [h1] at h2
    exact h2.symm
  have himg_E :
      Φ '' (Metric.closedBall s' r \ (Metric.closedBall p r ∪ Metric.closedBall s r)) =
      Metric.closedBall (mkPoint x' y') r \
        (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r) := by
    ext w
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
      · rw [← hs'_eq, hΦ_dist]; exact Metric.mem_closedBall.mp h1
      · rintro (hc | hc)
        · apply h2; left; rw [Metric.mem_closedBall] at hc ⊢
          rwa [← hΦ_p, hΦ_dist] at hc
        · apply h2; right; rw [Metric.mem_closedBall] at hc ⊢
          rwa [← hΦ_s, hΦ_dist] at hc
    · rintro ⟨h1, h2⟩
      refine ⟨Ψ w, ⟨Metric.mem_closedBall.mpr ?_, ?_⟩, hΦΨ w⟩
      · rw [← hΦ_dist, hΦΨ, hs'_eq]; exact Metric.mem_closedBall.mp h1
      · rintro (hc | hc)
        · apply h2; left; rw [Metric.mem_closedBall] at hc ⊢
          rw [← hΦ_dist, hΦΨ, hΦ_p] at hc; exact hc
        · apply h2; right; rw [Metric.mem_closedBall] at hc ⊢
          rw [← hΦ_dist, hΦΨ, hΦ_s] at hc; exact hc
  have hdisc' : ¬ IsPreconnected (Metric.closedBall (mkPoint x' y') r \
      (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r)) := by
    intro hpre
    apply hdisc
    have himg2 : Ψ '' (Metric.closedBall (mkPoint x' y') r \
        (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r)) =
        Metric.closedBall s' r \ (Metric.closedBall p r ∪ Metric.closedBall s r) := by
      rw [← himg_E, Set.image_image]
      simp [hΨΦ]
    rw [← himg2]
    exact hpre.image Ψ hΨ_cont.continuousOn
  have hu := u_minus_in_of_not_isPreconnected hr ha'_pos ha'_le ha_le hs'_sq hdisc'
  intro t ht
  have hΦt_mem : Φ t ∈ Metric.closedBall (mkPoint x' y') r \
      (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r) := by
    rw [← himg_E]; exact ⟨t, ht, rfl⟩
  have h1 : dist (Φ t) (mkPoint x' y') ≤ r := Metric.mem_closedBall.mp hΦt_mem.1
  have h2 : r < dist (Φ t) 0 := by
    by_contra hle; push Not at hle; exact hΦt_mem.2 (Or.inl (Metric.mem_closedBall.mpr hle))
  have h3 : r < dist (Φ t) (mkPoint a 0) := by
    by_contra hle; push Not at hle; exact hΦt_mem.2 (Or.inr (Metric.mem_closedBall.mpr hle))
  have hres := (canonical_two_regions_bound hr ha'_pos ha'_le ha_le hΦ_s'_y hs'_sq hu.le h1 h2 h3).1
  rw [← hΦ_p, hΦ_dist] at hres
  exact hres.le

end IntersectCoordinateAndTwoRegions

end Papers.arxiv_2305_03946
