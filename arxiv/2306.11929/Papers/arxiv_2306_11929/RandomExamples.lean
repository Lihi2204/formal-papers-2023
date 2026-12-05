module
/- Source paper attribution (adapted work):
George Spahn and Doron Zeilberger, "Experimenting with Discrete Dynamical Systems",
arXiv:2306.11929 (2023-06-20; manuscript dated 2023-06-21, staged without version-pinned
metadata), https://arxiv.org/abs/2306.11929.
Copyright © 2023 George Spahn and Doron Zeilberger.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_11929.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Random Rational Difference Equations and `RRT(x, 2, 1, 30)` (`arXiv:2306.11929`)

Formalizes Random Eq. (1) (`randomEq1Step`), Random Eq. (2) (`randomEq2Step`), the planar
random rational transformation `RRT(x, 2, 1, 30)` (`planarRRTMap`, `planarRRTEucMap`), and
the paper's norm-squared contraction proof strategy and multiple-equilibrium obstruction from
Spahn and Zeilberger, *Experimenting with Discrete Dynamical Systems* (`arXiv:2306.11929`).

## Main declarations

- **Random Eq. (1)**: `eq1Poly`, `randomEq1Step_const_eq_iff`, `existsUnique_eq1FixedPt`,
  `eq1FixedPt`, `eq1FixedPt_bounds`, `randomEq1Step_mem_Icc_init`,
  `randomEq1Step_mem_Icc_one`, `randomEq1Step_mem_Icc_seven_halves`,
  `delayOrbit_randomEq1Step_mem_Icc_seven_halves`, `abs_randomEq1Step_sub_eq1FixedPt_le`,
  `randomEq1_global_convergence`.
- **Random Eq. (2)**: `eq2FixedPt`, `randomEq2Step_const_eq_iff`, `eq2Quad_roots_iff`,
  `existsUnique_eq2FixedPt`, `eq2FixedPt_bounds`, `abs_randomEq2Step_sub_eq2FixedPt_le`,
  `randomEq2_global_convergence`.
- **Planar `RRT(x, 2, 1, 30)`**: `rrtPoly`, `planarRRTMap_fixedPt_iff`,
  `existsUnique_rrtPosFixedPt`, `rrtPosFixedPt`, `rrtPosFixedPt_bounds`,
  `hasFDerivAt_planarRRTMap`, `planarJacobianMatrix_planarRRTMap_isSchurStable`,
  `planarRRTMap_locallyAsymptoticallyStable`, `dist_planarRRTMap_sub_rrtPosFixedPt_le`,
  `planarRRTMap_globallyAsymptoticallyStable`.
- **Proof Strategy & Obstruction**:
  `isDiscreteGloballyAsymptoticallyStableIn_of_iterate_norm_sq_rational`,
  `rrtPosEucFixedPt`, `planarRRTEucDenom`, `planarRRTEucNumPoly`,
  `planarRRTEucMap_globallyAsymptoticallyStable`,
  `not_isDiscreteGloballyAsymptoticallyStableIn_of_two_fixedPts`,
  `not_isDiscreteGloballyAsymptoticallyStableIn_of_two_locallyStable_fixedPts`.

## Source correspondence

Corresponds to `main.tex`, lines 141–230 and 314–476.
-/

public section

open Filter PaperLib
open scoped Topology

namespace Papers.arxiv_2306_11929

private lemma abs_sum_three_div_le {a b c x y z den M K r : ℝ}
    (hden : 0 < den) (hr : 0 ≤ r) (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r)
    (hcoef : |a| + |b| + |c| ≤ M) (hM : M ≤ K * den) :
    |(a * x + b * y + c * z) / den| ≤ K * r := by
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have h1 := (abs_add_le (a * x + b * y) (c * z)).trans
    (add_le_add (abs_add_le (a * x) (b * y)) le_rfl)
  simp only [abs_mul] at h1
  have h2 : |a| * |x| + |b| * |y| + |c| * |z| ≤ (|a| + |b| + |c|) * r := by
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  nlinarith

private lemma abs_sum_two_div_le {a b x y den M K r : ℝ}
    (hden : 0 < den) (hr : 0 ≤ r) (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hcoef : |a| + |b| ≤ M) (hM : M ≤ K * den) :
    |(a * x + b * y) / den| ≤ K * r := by
  simpa using abs_sum_three_div_le (c := 0) (z := 0) hden hr hx hy
    (by simpa using hr) (by simpa using hcoef) hM

private lemma mem_Ioo_of_strictMonoOn_root {f : ℝ → ℝ} {m a b x : ℝ}
    (hmono : StrictMonoOn f (Set.Ici m)) (hma : m ≤ a) (hmb : m ≤ b) (hmx : m ≤ x)
    (ha : f a < 0) (hb : 0 < f b) (hx : f x = 0) : a < x ∧ x < b :=
  ⟨by_contra fun h ↦ absurd ((hmono.le_iff_le hmx hma).mpr (not_lt.mp h)) (by linarith),
   by_contra fun h ↦ absurd ((hmono.le_iff_le hmb hmx).mpr (not_lt.mp h)) (by linarith)⟩

/-! ### 1. Random Quadratic Third-Order Difference Equation (`randomEq1Step`) -/

section RandomEq1

/-- Cubic equilibrium polynomial `55 * x ^ 3 - 68 * x ^ 2 - 28 * x - 13` for `randomEq1Step`. -/
@[expose] def eq1Poly (x : ℝ) : ℝ := 55 * x ^ 3 - 68 * x ^ 2 - 28 * x - 13

/-- Definitional unfolding of `eq1Poly`. -/
theorem eq1Poly_def : eq1Poly = fun x : ℝ ↦ 55 * x ^ 3 - 68 * x ^ 2 - 28 * x - 13 := rfl

/-- Pointwise evaluation formula for `eq1Poly`. -/
@[simp, grind =]
theorem eq1Poly_apply (x : ℝ) : eq1Poly x = 55 * x ^ 3 - 68 * x ^ 2 - 28 * x - 13 := rfl

/-- Positive fixed-point characterization for `randomEq1Step`. -/
theorem randomEq1Step_const_eq_iff {x : ℝ} (hx : 0 < x) :
    randomEq1Step (fun _ ↦ x) = x ↔ eq1Poly x = 0 := by
  rw [randomEq1Step_apply, randomEq1Num_apply, randomEq1Den_apply, eq1Poly_apply]
  have hden : 0 < 4 * x ^ 2 + 4 * x * x + 29 * x * x + 10 * x ^ 2 + 4 * x * x +
      4 * x ^ 2 + 9 * x + 6 * x + 19 * x + 9 := by positivity
  rw [div_eq_iff hden.ne']; constructor <;> intro h <;> linarith

private lemma eq1Poly_neg_of_pos_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 2) : eq1Poly x < 0 := by
  rw [eq1Poly_apply]
  rcases le_total x 1 with h1 | h1
  · have : x ^ 3 ≤ x ^ 2 := by nlinarith
    nlinarith
  · have : (x - 1) ^ 2 ≤ 1 / 4 := by nlinarith
    have : (x - 1) ^ 3 ≤ 1 / 8 := by nlinarith
    nlinarith [show 55 * x ^ 3 - 68 * x ^ 2 - 28 * x - 13 =
      55 * (x - 1) ^ 3 + 97 * (x - 1) ^ 2 + (x - 1) - 54 by ring]

private lemma eq1Poly_strictMonoOn_Ici : StrictMonoOn eq1Poly (Set.Ici (3 / 2 : ℝ)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy; rw [eq1Poly_apply, eq1Poly_apply]
  nlinarith [sub_pos.mpr hxy, show 0 < 55 * x ^ 2 - 68 * x - 14 by nlinarith,
    show 0 < 55 * y ^ 2 - 68 * y - 14 by nlinarith, show (0 : ℝ) < 55 * x * y by positivity,
    show (55 * y ^ 3 - 68 * y ^ 2 - 28 * y - 13) - (55 * x ^ 3 - 68 * x ^ 2 - 28 * x - 13) =
      (y - x) * ((55 * y ^ 2 - 68 * y - 14) + (55 * x ^ 2 - 68 * x - 14) + 55 * x * y) by ring]

private lemma eq1Poly_root_bounds {x : ℝ} (hx : 0 < x) (heq : eq1Poly x = 0) :
    (1.635888112418626040 : ℝ) < x ∧ x < 1.635888112418626041 := by
  have hx_ge : (3 / 2 : ℝ) ≤ x := by
    by_contra hlt; exact (eq1Poly_neg_of_pos_le hx.le (not_le.mp hlt).le).ne heq
  exact mem_Ioo_of_strictMonoOn_root eq1Poly_strictMonoOn_Ici (by norm_num) (by norm_num) hx_ge
    (by rw [eq1Poly_apply]; norm_num) (by rw [eq1Poly_apply]; norm_num) heq

/-- Existence and uniqueness of the positive equilibrium of `randomEq1Step`. -/
theorem existsUnique_eq1FixedPt : ∃! x : ℝ, 0 < x ∧ randomEq1Step (fun _ ↦ x) = x := by
  have hcont : Continuous eq1Poly := by rw [eq1Poly_def]; fun_prop
  have ha : eq1Poly 1.635888112418626040 ≤ 0 := by rw [eq1Poly_apply]; norm_num
  have hb : 0 ≤ eq1Poly 1.635888112418626041 := by rw [eq1Poly_apply]; norm_num
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc
    (by norm_num : (1.635888112418626040 : ℝ) ≤ 1.635888112418626041)
    hcont.continuousOn ⟨ha, hb⟩
  have hr_pos : 0 < r := by linarith [hr_mem.1]
  refine ⟨r, ⟨hr_pos, (randomEq1Step_const_eq_iff hr_pos).mpr hr_eq⟩, ?_⟩
  intro y ⟨hy_pos, hy_fix⟩
  have hy_eq : eq1Poly y = 0 := (randomEq1Step_const_eq_iff hy_pos).mp hy_fix
  have hy_ge : (3 / 2 : ℝ) ≤ y := by linarith [(eq1Poly_root_bounds hy_pos hy_eq).1]
  exact eq1Poly_strictMonoOn_Ici.injOn (Set.mem_Ici.mpr hy_ge)
    (Set.mem_Ici.mpr (by linarith [hr_mem.1])) (hy_eq.trans hr_eq.symm)

/-- The unique positive equilibrium of `randomEq1Step`. -/
noncomputable def eq1FixedPt : ℝ := Classical.choose existsUnique_eq1FixedPt

/-- Positivity of `eq1FixedPt`. -/
theorem eq1FixedPt_pos : 0 < eq1FixedPt := (Classical.choose_spec existsUnique_eq1FixedPt).1.1

/-- Fixed-point property of `eq1FixedPt` under `randomEq1Step`. -/
theorem eq1FixedPt_fixed : randomEq1Step (fun _ ↦ eq1FixedPt) = eq1FixedPt :=
  (Classical.choose_spec existsUnique_eq1FixedPt).1.2

/-- Polynomial equation `eq1Poly eq1FixedPt = 0`. -/
theorem eq1Poly_eq1FixedPt : eq1Poly eq1FixedPt = 0 :=
  (randomEq1Step_const_eq_iff eq1FixedPt_pos).mp eq1FixedPt_fixed

/-- Uniqueness of the positive fixed point `eq1FixedPt`. -/
theorem eq1FixedPt_eq_unique {x : ℝ} (hx : 0 < x)
    (hfix : randomEq1Step (fun _ ↦ x) = x) : x = eq1FixedPt :=
  (Classical.choose_spec existsUnique_eq1FixedPt).2 x ⟨hx, hfix⟩

/-- High-precision decimal enclosure for the positive equilibrium `eq1FixedPt`. -/
theorem eq1FixedPt_bounds :
    (1.635888112418626040 : ℝ) < eq1FixedPt ∧ eq1FixedPt < 1.635888112418626041 :=
  eq1Poly_root_bounds eq1FixedPt_pos eq1Poly_eq1FixedPt

/-- Global one-step trapping of `(0, ∞)^3` into `[6 / 19, 25 / 4]` under `randomEq1Step`. -/
theorem randomEq1Step_mem_Icc_init {w : Fin 3 → ℝ} (hw : ∀ i : Fin 3, 0 < w i) :
    randomEq1Step w ∈ Set.Icc (6 / 19 : ℝ) (25 / 4) := by
  have ha := hw 2; have hb := hw 1; have hc := hw 0
  rw [Set.mem_Icc, randomEq1Step_apply, randomEq1Num_apply, randomEq1Den_apply]
  set a := w 2; set b := w 1; set c := w 0
  have hden : 0 < 4 * a ^ 2 + 4 * a * c + 29 * a * b + 10 * c ^ 2 + 4 * c * b +
      4 * b ^ 2 + 9 * a + 6 * c + 19 * b + 9 := by positivity
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · linarith [show 0 ≤ 299 * a ^ 2 + 206 * a * b + 14 * a * c + 98 * a + 299 * b ^ 2 +
      451 * b * c + 339 * c ^ 2 + 401 * c + 193 by positivity]
  · linarith [show 0 ≤ 32 * a ^ 2 + 645 * a * b + 92 * a * c + 193 * a + 32 * b ^ 2 +
      451 * b + 166 * c ^ 2 + 58 * c + 173 by positivity]

/-- Second-stage trapping from `[6 / 19, 25 / 4]^3` into `[1, 25 / 4]` under `randomEq1Step`. -/
theorem randomEq1Step_mem_Icc_one {w : Fin 3 → ℝ}
    (hw : ∀ i : Fin 3, w i ∈ Set.Icc (6 / 19 : ℝ) (25 / 4)) :
    randomEq1Step w ∈ Set.Icc (1 : ℝ) (25 / 4) := by
  have ha := (hw 2).1; have hb := (hw 1).1; have hc := (hw 0).1
  refine ⟨?_, (randomEq1Step_mem_Icc_init fun i ↦ lt_of_lt_of_le (by norm_num) (hw i).1).2⟩
  rw [randomEq1Step_apply, randomEq1Num_apply, randomEq1Den_apply]
  set a := w 2; set b := w 1; set c := w 0
  have hden : 0 < 4 * a ^ 2 + 4 * a * c + 29 * a * b + 10 * c ^ 2 + 4 * c * b +
      4 * b ^ 2 + 9 * a + 6 * c + 19 * b + 9 := by positivity
  rw [one_le_div hden]
  linarith [mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ 15 / 4 * a - 1),
    mul_nonneg (by linarith : 0 ≤ b) (by linarith : 0 ≤ 3 * a + 21 * c - 5),
    show 0 ≤ (3 * a - 2 * b) ^ 2 + (2 * b - 2) ^ 2 + (a / 2 - 2 * c) ^ 2 +
      5 * b ^ 2 + 7 * c ^ 2 + 17 * c by positivity,
    show (17 * a ^ 2 + 2 * a * c + 20 * a * b + 21 * c ^ 2 + 25 * c * b + 17 * b ^ 2 +
      8 * a + 23 * c + 6 * b + 13) - (4 * a ^ 2 + 4 * a * c + 29 * a * b + 10 * c ^ 2 +
      4 * c * b + 4 * b ^ 2 + 9 * a + 6 * c + 19 * b + 9) = (3 * a - 2 * b) ^ 2 +
      (2 * b - 2) ^ 2 + (a / 2 - 2 * c) ^ 2 + a * (15 / 4 * a - 1) + 5 * b ^ 2 +
      b * (3 * a + 21 * c - 5) + 7 * c ^ 2 + 17 * c by ring]

/-- Third-stage trapping from `[1, 25 / 4]^3` into `[1, 7 / 2]` under `randomEq1Step`. -/
theorem randomEq1Step_mem_Icc_seven_halves {w : Fin 3 → ℝ}
    (hw : ∀ i : Fin 3, w i ∈ Set.Icc (1 : ℝ) (25 / 4)) :
    randomEq1Step w ∈ Set.Icc (1 : ℝ) (7 / 2) := by
  refine ⟨(randomEq1Step_mem_Icc_one fun i ↦ ⟨le_trans (by norm_num) (hw i).1, (hw i).2⟩).1, ?_⟩
  rw [randomEq1Step_apply, randomEq1Num_apply, randomEq1Den_apply]
  set a := w 2; set b := w 1; set c := w 0
  have ha1 := (hw 2).1; have ha2 := (hw 2).2; have hb1 := (hw 1).1; have hb2 := (hw 1).2
  have hc1 := (hw 0).1; have hc2 := (hw 0).2
  have hden : 0 < 4 * a ^ 2 + 4 * a * c + 29 * a * b + 10 * c ^ 2 + 4 * c * b +
      4 * b ^ 2 + 9 * a + 6 * c + 19 * b + 9 := by positivity
  rw [div_le_iff₀ hden]
  let u : ℝ := a - 1; let v : ℝ := b - 1; let z : ℝ := c - 1
  have hu0 : 0 ≤ u := sub_nonneg.mpr ha1; have hv0 : 0 ≤ v := sub_nonneg.mpr hb1
  have hz0 : 0 ≤ z := sub_nonneg.mpr hc1
  linarith [mul_nonneg hu0 (by dsimp [u]; linarith : 0 ≤ 111 - 3 * u),
    mul_nonneg hv0 (by dsimp [v, z]; linarith : 0 ≤ 125 - 3 * v - 11 * z),
    show 0 ≤ (163 / 2 : ℝ) * u * v + 12 * u * z + 14 * z ^ 2 + 27 * z + 191 by positivity,
    show (7 / 2 : ℝ) * (4 * a ^ 2 + 4 * a * c + 29 * a * b + 10 * c ^ 2 + 4 * c * b +
      4 * b ^ 2 + 9 * a + 6 * c + 19 * b + 9) - (17 * a ^ 2 + 2 * a * c + 20 * a * b +
      21 * c ^ 2 + 25 * c * b + 17 * b ^ 2 + 8 * a + 23 * c + 6 * b + 13) =
      u * (111 - 3 * u) + v * (125 - 3 * v - 11 * z) + (163 / 2 : ℝ) * u * v +
      12 * u * z + 14 * z ^ 2 + 27 * z + 191 by dsimp only [u, v, z]; ring]

/-- Forward invariance of `[1, 7 / 2]^3` into `[1, 7 / 2]` under `randomEq1Step`. -/
theorem randomEq1Step_mapsTo_Icc_seven_halves :
    Set.MapsTo randomEq1Step
      (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (1 : ℝ) (7 / 2)) (Set.Icc (1 : ℝ) (7 / 2)) :=
  fun _ hw ↦ randomEq1Step_mem_Icc_seven_halves fun i ↦
    ⟨(hw i trivial).1, (hw i trivial).2.trans (by norm_num)⟩

/-- Every positive orbit of `randomEq1Step` enters and remains in `[1, 7 / 2]` for `n ≥ 9`. -/
theorem delayOrbit_randomEq1Step_mem_Icc_seven_halves {init : Fin 3 → ℝ}
    (hinit : ∀ i : Fin 3, 0 < init i) :
    ∀ n ≥ 9, Dynamics.delayOrbit randomEq1Step init n ∈ Set.Icc (1 : ℝ) (7 / 2) := by
  let y : ℕ → ℝ := Dynamics.delayOrbit randomEq1Step init
  have hstep : ∀ n, y (n + 3) = randomEq1Step fun i : Fin 3 ↦ y (n + i.1) :=
    Dynamics.delayOrbit_add randomEq1Step init
  have lift : ∀ {I J : Set ℝ} {m : ℕ},
      (∀ w : Fin 3 → ℝ, (∀ i, w i ∈ I) → randomEq1Step w ∈ J) →
      (∀ n ≥ m, y n ∈ I) → ∀ n ≥ m + 3, y n ∈ J := fun hF hI n hn ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [hstep k]; exact hF _ fun i ↦ hI (k + i.1) (by omega)
  have h3 := lift (I := Set.Ioi 0) (m := 0) (fun _ hw ↦ randomEq1Step_mem_Icc_init hw)
    (fun n _ ↦ delayOrbit_randomEq1Step_pos hinit n)
  exact lift (m := 6) (fun _ hw ↦ randomEq1Step_mem_Icc_seven_halves hw)
    (lift (m := 3) (fun _ hw ↦ randomEq1Step_mem_Icc_one hw) h3)

private lemma abs_add_abs_add_abs_le_of_signs {x y z M : ℝ}
    (h1 : x + y + z ≤ M) (h2 : x + y - z ≤ M) (h3 : x - y + z ≤ M) (h4 : x - y - z ≤ M)
    (h5 : -x + y + z ≤ M) (h6 : -x + y - z ≤ M) (h7 : -x - y + z ≤ M) (h8 : -x - y - z ≤ M) :
    |x| + |y| + |z| ≤ M := by
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rcases abs_cases z with ⟨hz, _⟩ | ⟨hz, _⟩ <;> linarith

private lemma nonneg_shifted_quad {E u v z Q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hQ : 0 ≤ Q) (c0 cu cv cz : ℝ) (hc0 : 0 ≤ c0) (hcu : 0 ≤ cu) (hcv : 0 ≤ cv)
    (hcz : 0 ≤ cz) (hid : E = c0 + cu * u + cv * v + cz * z + Q) : 0 ≤ E := by
  rw [hid]; positivity

private lemma eq1_sub_abs_le {a b c r d : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hr1 : 1.635 < r) (hr2 : r < 1.636)
    (hpoly : 55 * r ^ 3 - 68 * r ^ 2 - 28 * r - 13 = 0)
    (hd : 0 ≤ d) (ha_d : |a - r| ≤ d) (hb_d : |b - r| ≤ d) (hc_d : |c - r| ≤ d) :
    |randomEq1Num a b c / randomEq1Den a b c - r| ≤ (4 / 5 : ℝ) * d := by
  have hden : 0 < randomEq1Den a b c := by rw [randomEq1Den_apply]; positivity
  let L1 : ℝ := (17 - 4 * r) * (a + r) + (1 / 2 : ℝ) * (20 - 29 * r) * (b + r) +
    (1 / 2 : ℝ) * (2 - 4 * r) * (c + r) + (8 - 9 * r)
  let L2 : ℝ := (17 - 4 * r) * (b + r) + (1 / 2 : ℝ) * (20 - 29 * r) * (a + r) +
    (1 / 2 : ℝ) * (25 - 4 * r) * (c + r) + (6 - 19 * r)
  let L3 : ℝ := (21 - 10 * r) * (c + r) + (1 / 2 : ℝ) * (2 - 4 * r) * (a + r) +
    (1 / 2 : ℝ) * (25 - 4 * r) * (b + r) + (23 - 6 * r)
  let u : ℝ := a - 1; let v : ℝ := b - 1; let z : ℝ := c - 1
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb; have hz : 0 ≤ z := sub_nonneg.mpr hc
  let Q : ℝ := (16 / 5 : ℝ) * u ^ 2 + (116 / 5 : ℝ) * u * v + (16 / 5 : ℝ) * u * z +
    (16 / 5 : ℝ) * v ^ 2 + (16 / 5 : ℝ) * v * z + 8 * z ^ 2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hLsum : |L1| + |L2| + |L3| ≤ (4 / 5 : ℝ) * randomEq1Den a b c := by
    rw [randomEq1Den_apply]
    refine abs_add_abs_add_abs_le_of_signs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← sub_nonneg]
    · refine nonneg_shifted_quad hu hv hz hQ (55 * r ^ 2 - 13 * r - 303 / 5) (41 / 2 * r + 12)
        (41 / 2 * r + 17 / 2) (14 * r - 73 / 10) (by nlinarith) ?_ ?_ ?_ ?_ <;>
        first | linarith | (dsimp only [L1, L2, L3, u, v, z, Q]; ring)
    · refine nonneg_shifted_quad hu hv hz hQ (27 * r ^ 2 + 16 * r + 272 / 5) (33 / 2 * r + 14)
        (33 / 2 * r + 67 / 2) (347 / 10 - 6 * r) (by nlinarith) ?_ ?_ ?_ ?_ <;>
        first | linarith | (dsimp only [L1, L2, L3, u, v, z, Q]; ring)
    · refine nonneg_shifted_quad hu hv hz hQ (14 * r ^ 2 - 13 * r + 152 / 5) (32 - 17 / 2 * r)
        (25 / 2 * r + 85 / 2) (10 * r + 177 / 10) (by nlinarith) ?_ ?_ ?_ ?_ <;>
        first | linarith | (dsimp only [L1, L2, L3, u, v, z, Q]; ring)
    · refine nonneg_shifted_quad hu hv hz hQ (-14 * r ^ 2 + 16 * r + 727 / 5) (34 - 25 / 2 * r)
        (17 / 2 * r + 135 / 2) (597 / 10 - 10 * r) (by nlinarith) ?_ ?_ ?_ ?_ <;>
        first | linarith | (dsimp only [L1, L2, L3, u, v, z, Q]; ring)
    · refine nonneg_shifted_quad hu hv hz hQ (14 * r ^ 2 - 16 * r + 57 / 5) (25 / 2 * r + 46)
        (57 / 2 - 17 / 2 * r) (10 * r - 53 / 10) (by nlinarith) ?_ ?_ ?_ ?_ <;>
        first | linarith | (dsimp only [L1, L2, L3, u, v, z, Q]; ring)
    · refine nonneg_shifted_quad hu hv hz hQ (-14 * r ^ 2 + 13 * r + 632 / 5) (17 / 2 * r + 48)
        (107 / 2 - 25 / 2 * r) (367 / 10 - 10 * r) (by nlinarith) ?_ ?_ ?_ ?_ <;>
        first | linarith | (dsimp only [L1, L2, L3, u, v, z, Q]; ring)
    · refine nonneg_shifted_quad hu hv hz hQ (-27 * r ^ 2 - 16 * r + 512 / 5) (66 - 33 / 2 * r)
        (125 / 2 - 33 / 2 * r) (6 * r + 197 / 10) (by nlinarith) ?_ ?_ ?_ ?_ <;>
        first | linarith | (dsimp only [L1, L2, L3, u, v, z, Q]; ring)
    · refine nonneg_shifted_quad hu hv hz hQ (-55 * r ^ 2 + 13 * r + 1087 / 5) (68 - 41 / 2 * r)
        (175 / 2 - 41 / 2 * r) (617 / 10 - 14 * r) (by nlinarith) ?_ ?_ ?_ ?_ <;>
        first | linarith | (dsimp only [L1, L2, L3, u, v, z, Q]; ring)
  have hdiv : randomEq1Num a b c / randomEq1Den a b c - r =
      (L1 * (a - r) + L2 * (b - r) + L3 * (c - r)) / randomEq1Den a b c := by
    rw [div_sub' hden.ne', randomEq1Num_apply, randomEq1Den_apply]
    congr 1; linear_combination -hpoly
  rw [hdiv]; exact abs_sum_three_div_le hden hd ha_d hb_d hc_d hLsum le_rfl

/-- One-step `L^∞` contraction of `randomEq1Step` around `eq1FixedPt` on `[1, 7 / 2]^3`. -/
theorem abs_randomEq1Step_sub_eq1FixedPt_le :
    ∀ w : Fin 3 → ℝ, (∀ i, w i ∈ Set.Icc (1 : ℝ) (7 / 2)) → ∀ r ≥ 0,
      (∀ i, |w i - eq1FixedPt| ≤ r) → |randomEq1Step w - eq1FixedPt| ≤ (4 / 5 : ℝ) * r := by
  intro w hw d hd hdist
  rw [randomEq1Step_apply]
  exact eq1_sub_abs_le (hw 2).1 (hw 1).1 (hw 0).1 (by linarith [eq1FixedPt_bounds.1])
    (by linarith [eq1FixedPt_bounds.2])
    (by simpa [eq1Poly_apply] using eq1Poly_eq1FixedPt) hd (hdist 2) (hdist 1) (hdist 0)

/-- Every positive trajectory of `randomEq1Step` converges to `eq1FixedPt`. -/
theorem randomEq1_global_convergence {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    Tendsto (Dynamics.delayOrbit randomEq1Step init) atTop (𝓝 eq1FixedPt) := by
  let y : ℕ → ℝ := Dynamics.delayOrbit randomEq1Step init
  have htend : Tendsto (Dynamics.delayOrbit randomEq1Step fun i : Fin 3 ↦ y (9 + i.1))
      atTop (𝓝 eq1FixedPt) :=
    (Dynamics.tendsto_delayOrbit_of_abs_sub_le (m := 3) (by decide) (by norm_num) (by norm_num)
      randomEq1Step_mapsTo_Icc_seven_halves abs_randomEq1Step_sub_eq1FixedPt_le
      fun i ↦ delayOrbit_randomEq1Step_mem_Icc_seven_halves hinit (9 + i.1) (by omega)).2
  rw [← Dynamics.eq_delayOrbit_of_isDelaySolution
    ((Dynamics.isDelaySolution_delayOrbit randomEq1Step init).shift 9)] at htend
  exact (tendsto_add_atTop_iff_nat 9).mp (by simpa only [Nat.add_comm] using htend)

end RandomEq1

/-! ### 2. Random Linear-Fractional Third-Order Difference Equation (`randomEq2Step`) -/

section RandomEq2

/-- Exact positive equilibrium `(11 + √546) / 25` of `randomEq2Step`. -/
@[expose] noncomputable def eq2FixedPt : ℝ := (11 + Real.sqrt 546) / 25

/-- Definitional unfolding of `eq2FixedPt`. -/
theorem eq2FixedPt_def : eq2FixedPt = (11 + Real.sqrt 546) / 25 := rfl

/-- Fixed-point characterization for `randomEq2Step` when `23 + 25 * x ≠ 0`. -/
theorem randomEq2Step_const_eq_iff {x : ℝ} (hx : 23 + 25 * x ≠ 0) :
    randomEq2Step (fun _ ↦ x) = x ↔ 25 * x ^ 2 - 22 * x - 17 = 0 := by
  rw [randomEq2Step_apply]
  have hden : 23 + 4 * x + 19 * x + 2 * x ≠ 0 := fun h ↦ hx (by linarith)
  rw [div_eq_iff hden]; constructor <;> intro h <;> linarith

/-- Exact roots of the quadratic equilibrium equation `25 * x ^ 2 - 22 * x - 17 = 0`. -/
theorem eq2Quad_roots_iff (x : ℝ) :
    25 * x ^ 2 - 22 * x - 17 = 0 ↔
      x = (11 + Real.sqrt 546) / 25 ∨ x = (11 - Real.sqrt 546) / 25 := by
  have hsq : Real.sqrt 546 ^ 2 = 546 := Real.sq_sqrt (by norm_num)
  have hid : (25 * x - 11 - Real.sqrt 546) * (25 * x - 11 + Real.sqrt 546) =
      25 * (25 * x ^ 2 - 22 * x - 17) := by linear_combination -hsq
  refine ⟨fun h ↦ (mul_eq_zero.mp (by rw [hid, h, mul_zero])).imp
    (fun h1 ↦ by linarith) (fun h2 ↦ by linarith), ?_⟩
  rintro (rfl | rfl) <;> linarith [hsq]

/-- Decimal enclosure for the positive equilibrium `eq2FixedPt`. -/
theorem eq2FixedPt_bounds : (1.374665715 : ℝ) < eq2FixedPt ∧ eq2FixedPt < 1.374665716 := by
  rw [eq2FixedPt_def]
  have h1 : (23.366642875 : ℝ) < Real.sqrt 546 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 546 < (23.3666429 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Positivity of `eq2FixedPt`. -/
theorem eq2FixedPt_pos : 0 < eq2FixedPt := by linarith [eq2FixedPt_bounds.1]

/-- Fixed-point property of `eq2FixedPt` under `randomEq2Step`. -/
theorem eq2FixedPt_fixed : randomEq2Step (fun _ ↦ eq2FixedPt) = eq2FixedPt := by
  rw [randomEq2Step_const_eq_iff (by linarith [eq2FixedPt_pos]), eq2Quad_roots_iff]
  exact Or.inl eq2FixedPt_def

/-- Uniqueness of the positive fixed point `eq2FixedPt`. -/
theorem eq2FixedPt_eq_unique {x : ℝ} (hx : 0 < x)
    (hfix : randomEq2Step (fun _ ↦ x) = x) : x = eq2FixedPt := by
  rcases (eq2Quad_roots_iff x).mp ((randomEq2Step_const_eq_iff (by positivity)).mp hfix) with
    h1 | h2
  · exact h1.trans eq2FixedPt_def.symm
  · exfalso; linarith [Real.lt_sqrt_of_sq_lt (show (11 : ℝ) ^ 2 < 546 by norm_num)]

/-- Existence and uniqueness of the positive equilibrium of `randomEq2Step`. -/
theorem existsUnique_eq2FixedPt : ∃! x : ℝ, 0 < x ∧ randomEq2Step (fun _ ↦ x) = x :=
  ⟨eq2FixedPt, ⟨eq2FixedPt_pos, eq2FixedPt_fixed⟩, fun _ hx ↦ eq2FixedPt_eq_unique hx.1 hx.2⟩

/-- Direct one-step `L^∞` contraction of `randomEq2Step` around `eq2FixedPt` on `(0, ∞)^3`. -/
theorem abs_randomEq2Step_sub_eq2FixedPt_le :
    ∀ w : Fin 3 → ℝ, (∀ i, w i ∈ Set.Ioi (0 : ℝ)) → ∀ r ≥ 0,
      (∀ i, |w i - eq2FixedPt| ≤ r) → |randomEq2Step w - eq2FixedPt| ≤ (4 / 5 : ℝ) * r := by
  intro w hw d hd hdist
  set a := w 2; set b := w 1; set c := w 0; let x : ℝ := eq2FixedPt
  have ha : 0 < a := hw 2; have hb : 0 < b := hw 1; have hc : 0 < c := hw 0
  have hden : 0 < 23 + 4 * a + 19 * b + 2 * c := by positivity
  have hdiv : randomEq2Step w - x =
      ((5 - 4 * x) * (a - x) + (24 - 19 * x) * (b - x) + (16 - 2 * x) * (c - x)) /
        (23 + 4 * a + 19 * b + 2 * c) := by
    rw [randomEq2Step_apply, div_sub' hden.ne']; congr 1
    linear_combination -((eq2Quad_roots_iff x).mpr (Or.inl eq2FixedPt_def))
  have hsum : |5 - 4 * x| + |24 - 19 * x| + |16 - 2 * x| ≤ (4 / 5 : ℝ) * 23 := by
    rw [abs_of_neg (by linarith [eq2FixedPt_bounds.1]),
      abs_of_neg (by linarith [eq2FixedPt_bounds.1]),
      abs_of_pos (by linarith [eq2FixedPt_bounds.2])]
    linarith [eq2FixedPt_bounds.2]
  change |randomEq2Step w - x| ≤ (4 / 5 : ℝ) * d; rw [hdiv]
  exact abs_sum_three_div_le hden hd (hdist 2) (hdist 1) (hdist 0) hsum (by nlinarith)

/-- Global convergence for `randomEq2Step`: every positive trajectory converges to
`eq2FixedPt = (11 + √546) / 25`. -/
theorem randomEq2_global_convergence {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    Tendsto (Dynamics.delayOrbit randomEq2Step init) atTop (𝓝 eq2FixedPt) :=
  (Dynamics.tendsto_delayOrbit_of_abs_sub_le (m := 3) (by decide) (by norm_num) (by norm_num)
    (fun w hw ↦ by
      have : 0 < w 2 := hw 2 trivial; have : 0 < w 1 := hw 1 trivial
      have : 0 < w 0 := hw 0 trivial; rw [Set.mem_Ioi, randomEq2Step_apply]; positivity)
    abs_randomEq2Step_sub_eq2FixedPt_le hinit).2

end RandomEq2

/-! ### 3. Planar Random Rational Transformation `RRT(x, 2, 1, 30)` (`planarRRTMap`) -/

section PlanarRRT

/-- Quartic fixed-point polynomial `152 * x^4 + 15222 * x^3 - 11653 * x^2 - 14514 * x + 9576`
for the first coordinate of fixed points of `planarRRTMap`. -/
@[expose] def rrtPoly (x : ℝ) : ℝ :=
  152 * x ^ 4 + 15222 * x ^ 3 - 11653 * x ^ 2 - 14514 * x + 9576

/-- Definitional unfolding of `rrtPoly`. -/
theorem rrtPoly_def :
    rrtPoly = fun x : ℝ ↦ 152 * x ^ 4 + 15222 * x ^ 3 - 11653 * x ^ 2 - 14514 * x + 9576 := rfl

/-- Pointwise evaluation formula for `rrtPoly`. -/
@[simp, grind =]
theorem rrtPoly_apply (x : ℝ) :
    rrtPoly x = 152 * x ^ 4 + 15222 * x ^ 3 - 11653 * x ^ 2 - 14514 * x + 9576 := rfl

private lemma rrt_elim_identity {x₁ : ℝ} (h24 : 24 - 25 * x₁ ≠ 0) :
    let n : ℝ := 19 * x₁ ^ 2 - 9 * x₁ - 18
    let d : ℝ := 24 - 25 * x₁
    (n / d) * (29 + 14 * x₁ + 18 * (n / d)) - (26 + 29 * x₁ + 28 * (n / d)) =
      -(152 * x₁ ^ 4 + 15222 * x₁ ^ 3 - 11653 * x₁ ^ 2 - 14514 * x₁ + 9576) / d ^ 2 := by
  intro n d; rw [eq_div_iff (pow_ne_zero 2 h24)]
  have h : (n / d) * d = n := div_mul_cancel₀ n h24
  calc ((n / d) * (29 + 14 * x₁ + 18 * (n / d)) - (26 + 29 * x₁ + 28 * (n / d))) * d ^ 2
      = ((n / d) * d) * ((29 + 14 * x₁) * d + 18 * ((n / d) * d)) -
          ((26 + 29 * x₁) * d + 28 * ((n / d) * d)) * d := by ring
    _ = n * ((29 + 14 * x₁) * d + 18 * n) - ((26 + 29 * x₁) * d + 28 * n) * d := by rw [h]
    _ = -(152 * x₁ ^ 4 + 15222 * x₁ ^ 3 - 11653 * x₁ ^ 2 - 14514 * x₁ + 9576) := by
        dsimp only [n, d]; ring

/-- Algebraic fixed-point characterization for `planarRRTMap` on `(0, ∞)^2`. -/
theorem planarRRTMap_fixedPt_iff {z : ℝ × ℝ} (hx₁ : 0 < z.1) (hx₂ : 0 < z.2) :
    planarRRTMap z = z ↔
      24 - 25 * z.1 ≠ 0 ∧ z.2 = (19 * z.1 ^ 2 - 9 * z.1 - 18) / (24 - 25 * z.1) ∧
        rrtPoly z.1 = 0 := by
  rcases z with ⟨x₁, x₂⟩; dsimp only at hx₁ hx₂ ⊢
  have hd1 : 0 < 11 + 19 * x₁ + 25 * x₂ := by positivity
  have hd2 : 0 < 29 + 14 * x₁ + 18 * x₂ := by positivity
  rw [planarRRTMap_apply, Prod.ext_iff]; dsimp only
  rw [div_eq_iff hd1.ne', div_eq_iff hd2.ne', rrtPoly_apply]
  constructor
  · rintro ⟨heq1, heq2⟩
    have h24 : 24 - 25 * x₁ ≠ 0 := fun h0 ↦ by
      have : x₁ = 24 / 25 := by linarith
      rw [this] at heq1; linarith
    have hx2_eq : x₂ = (19 * x₁ ^ 2 - 9 * x₁ - 18) / (24 - 25 * x₁) :=
      (eq_div_iff h24).mpr (by linarith)
    refine ⟨h24, hx2_eq, ?_⟩
    have h0 := rrt_elim_identity h24; dsimp only at h0
    rw [hx2_eq] at heq2; rw [heq2, sub_self] at h0
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right (pow_ne_zero 2 h24))
  · rintro ⟨h24, hx2_eq, hpoly⟩
    refine ⟨by have := (eq_div_iff h24).mp hx2_eq; linarith, ?_⟩
    rw [hx2_eq, ← sub_eq_zero]
    have h0 := rrt_elim_identity h24; dsimp only at h0
    rw [hpoly, neg_zero, zero_div] at h0; linarith

private lemma rrtPoly_strictMonoOn_Ici : StrictMonoOn rrtPoly (Set.Ici (24 / 25 : ℝ)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy; rw [rrtPoly_apply, rrtPoly_apply]
  have hx0 : 0 ≤ x - 24 / 25 := sub_nonneg.mpr hx
  have hy0 : 0 ≤ y - 24 / 25 := sub_nonneg.mpr hy
  nlinarith [sub_pos.mpr hxy, show 0 ≤ 152 * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) by
      positivity,
    show 0 ≤ 15222 * (x - 24 / 25) ^ 2 + 17573 * (x - 24 / 25) by positivity,
    show 0 ≤ 15222 * (y - 24 / 25) ^ 2 + 17573 * (y - 24 / 25) by positivity,
    show (14028 : ℝ) ≤ 15222 * x * y by nlinarith,
    show (152 * y ^ 4 + 15222 * y ^ 3 - 11653 * y ^ 2 - 14514 * y + 9576) -
      (152 * x ^ 4 + 15222 * x ^ 3 - 11653 * x ^ 2 - 14514 * x + 9576) = (y - x) *
        (152 * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) + (15222 * y ^ 2 - 11653 * y) +
          (15222 * x ^ 2 - 11653 * x) + 15222 * x * y - 14514) by ring]

private lemma rrt_fst_mem_Ioo_of_fixed {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (h24 : 24 - 25 * x₁ ≠ 0) (hx₂_eq : x₂ = (19 * x₁ ^ 2 - 9 * x₁ - 18) / (24 - 25 * x₁)) :
    24 / 25 < x₁ ∧ x₁ < 5 / 4 := by
  rw [hx₂_eq] at hx₂; refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · have hlt : x₁ < 24 / 25 := lt_of_le_of_ne (not_lt.mp h) (fun e ↦ h24 (by linarith))
    have hnum : 19 * x₁ ^ 2 - 9 * x₁ - 18 < 0 := by
      have hid : 19 * x₁ ^ 2 - 9 * x₁ - 18 =
          19 * x₁ * (x₁ - 24 / 25) + (231 / 25) * x₁ - 18 := by ring
      nlinarith
    exact absurd (div_neg_of_neg_of_pos hnum (by linarith)) (not_lt.mpr hx₂.le)
  · have hge : 5 / 4 ≤ x₁ := not_lt.mp h
    have hnum : 0 < 19 * x₁ ^ 2 - 9 * x₁ - 18 := by
      have hid : 19 * x₁ ^ 2 - 9 * x₁ - 18 =
          19 * (x₁ - 5 / 4) ^ 2 + (77 / 2) * (x₁ - 5 / 4) + 7 / 16 := by ring
      nlinarith [sq_nonneg (x₁ - 5 / 4)]
    exact absurd (div_neg_of_pos_of_neg hnum (by linarith)) (not_lt.mpr hx₂.le)

private lemma rrt_snd_bounds_of_fst_mem {x₁ : ℝ}
    (ha : (1.100408318 : ℝ) ≤ x₁) (hb : x₁ ≤ 1.100408319) :
    (1.3949612 : ℝ) < (19 * x₁ ^ 2 - 9 * x₁ - 18) / (24 - 25 * x₁) ∧
      (19 * x₁ ^ 2 - 9 * x₁ - 18) / (24 - 25 * x₁) < 1.3949613 := by
  have h24 : 24 - 25 * x₁ ≠ 0 := by linarith
  have hden : 0 < 25 * x₁ - 24 := by linarith
  rw [show (19 * x₁ ^ 2 - 9 * x₁ - 18) / (24 - 25 * x₁) =
    (-19 * x₁ ^ 2 + 9 * x₁ + 18) / (25 * x₁ - 24) by rw [div_eq_div_iff h24 hden.ne']; ring]
  have : x₁ ^ 2 ≤ (1.100408319 : ℝ) ^ 2 := by nlinarith
  have : (1.100408318 : ℝ) ^ 2 ≤ x₁ ^ 2 := by nlinarith
  exact ⟨(lt_div_iff₀ hden).mpr (by nlinarith [show (1.3949612 : ℝ) * (25 * 1.100408319 - 24) <
      -19 * (1.100408319 : ℝ) ^ 2 + 9 * 1.100408318 + 18 by norm_num]),
    (div_lt_iff₀ hden).mpr (by nlinarith [show -19 * (1.100408318 : ℝ) ^ 2 +
      9 * 1.100408319 + 18 < (1.3949613 : ℝ) * (25 * 1.100408318 - 24) by norm_num])⟩

/-- Existence and uniqueness of the positive equilibrium of `planarRRTMap`. -/
theorem existsUnique_rrtPosFixedPt :
    ∃! z : ℝ × ℝ, (0 < z.1 ∧ 0 < z.2) ∧ Function.IsFixedPt planarRRTMap z := by
  have hcont : Continuous rrtPoly := by rw [rrtPoly_def]; fun_prop
  have ha : rrtPoly 1.100408318 ≤ 0 := by rw [rrtPoly_apply]; norm_num
  have hb : 0 ≤ rrtPoly 1.100408319 := by rw [rrtPoly_apply]; norm_num
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc
    (by norm_num : (1.100408318 : ℝ) ≤ 1.100408319) hcont.continuousOn ⟨ha, hb⟩
  have hr₁_pos : 0 < r₁ := by linarith [hr₁_mem.1]
  have h24 : 24 - 25 * r₁ ≠ 0 := by linarith [hr₁_mem.1]
  let r₂ : ℝ := (19 * r₁ ^ 2 - 9 * r₁ - 18) / (24 - 25 * r₁)
  have hr₂_pos : 0 < r₂ := by linarith [(rrt_snd_bounds_of_fst_mem hr₁_mem.1 hr₁_mem.2).1]
  refine ⟨(r₁, r₂), ⟨⟨hr₁_pos, hr₂_pos⟩, (planarRRTMap_fixedPt_iff hr₁_pos hr₂_pos).mpr
    ⟨h24, rfl, hr₁_eq⟩⟩, ?_⟩
  rintro ⟨y₁, y₂⟩ ⟨⟨hy₁, hy₂⟩, hyfix⟩
  obtain ⟨hy24, hy₂_eq, hy_poly⟩ := (planarRRTMap_fixedPt_iff hy₁ hy₂).mp hyfix
  obtain ⟨hy_gt, _⟩ := rrt_fst_mem_Ioo_of_fixed hy₁ hy₂ hy24 hy₂_eq
  have hy₁_eq : y₁ = r₁ := rrtPoly_strictMonoOn_Ici.injOn hy_gt.le
    (le_trans (by norm_num) hr₁_mem.1) (hy_poly.trans hr₁_eq.symm)
  rw [Prod.ext_iff]; exact ⟨hy₁_eq, by rw [hy₂_eq, hy₁_eq]⟩

/-- The unique positive equilibrium of `planarRRTMap`. -/
noncomputable def rrtPosFixedPt : ℝ × ℝ := Classical.choose existsUnique_rrtPosFixedPt

/-- Strict positivity of both coordinates of `rrtPosFixedPt`. -/
theorem rrtPosFixedPt_pos : 0 < rrtPosFixedPt.1 ∧ 0 < rrtPosFixedPt.2 :=
  (Classical.choose_spec existsUnique_rrtPosFixedPt).1.1

/-- Fixed-point property of `rrtPosFixedPt` under `planarRRTMap`. -/
theorem rrtPosFixedPt_fixed : Function.IsFixedPt planarRRTMap rrtPosFixedPt :=
  (Classical.choose_spec existsUnique_rrtPosFixedPt).1.2

/-- Uniqueness of `rrtPosFixedPt` in `(0, ∞) × (0, ∞)`. -/
theorem rrtPosFixedPt_eq_unique {z : ℝ × ℝ} (hz : 0 < z.1 ∧ 0 < z.2)
    (hfix : Function.IsFixedPt planarRRTMap z) : z = rrtPosFixedPt :=
  (Classical.choose_spec existsUnique_rrtPosFixedPt).2 z ⟨hz, hfix⟩

/-- Tight enclosure for the first coordinate of `rrtPosFixedPt`. -/
theorem rrtPosFixedPt_fst_tight :
    (1.100408318 : ℝ) < rrtPosFixedPt.1 ∧ rrtPosFixedPt.1 < 1.100408319 := by
  obtain ⟨h24, h2_eq, hpoly⟩ :=
    (planarRRTMap_fixedPt_iff rrtPosFixedPt_pos.1 rrtPosFixedPt_pos.2).mp rrtPosFixedPt_fixed
  exact mem_Ioo_of_strictMonoOn_root rrtPoly_strictMonoOn_Ici (by norm_num) (by norm_num)
    (rrt_fst_mem_Ioo_of_fixed rrtPosFixedPt_pos.1 rrtPosFixedPt_pos.2 h24 h2_eq).1.le
    (by rw [rrtPoly_apply]; norm_num) (by rw [rrtPoly_apply]; norm_num) hpoly

/-- Coordinate bounds for the positive fixed point `rrtPosFixedPt`. -/
theorem rrtPosFixedPt_bounds :
    (1.1004083 : ℝ) < rrtPosFixedPt.1 ∧ rrtPosFixedPt.1 < 1.1004084 ∧
      (1.3949612 : ℝ) < rrtPosFixedPt.2 ∧ rrtPosFixedPt.2 < 1.3949613 := by
  have ht := rrtPosFixedPt_fst_tight
  obtain ⟨_, h2_eq, _⟩ :=
    (planarRRTMap_fixedPt_iff rrtPosFixedPt_pos.1 rrtPosFixedPt_pos.2).mp rrtPosFixedPt_fixed
  have hsnd := rrt_snd_bounds_of_fst_mem ht.1.le ht.2.le; rw [← h2_eq] at hsnd
  exact ⟨by linarith [ht.1], by linarith [ht.2], hsnd.1, hsnd.2⟩

private lemma hasFDerivAt_planarRat (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) {z : ℝ × ℝ}
    (hd : b₀ + b₁ * z.1 + b₂ * z.2 ≠ 0) :
    let d : ℝ := b₀ + b₁ * z.1 + b₂ * z.2; let n : ℝ := a₀ + a₁ * z.1 + a₂ * z.2
    HasFDerivAt (fun w : ℝ × ℝ ↦ (a₀ + a₁ * w.1 + a₂ * w.2) / (b₀ + b₁ * w.1 + b₂ * w.2))
      (((a₁ * d - n * b₁) / d ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((a₂ * d - n * b₂) / d ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  intro d n
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  convert (((hfst.const_mul a₁).const_add a₀).add (hsnd.const_mul a₂)).mul
    ((hasFDerivAt_inv hd).comp z (((hfst.const_mul b₁).const_add b₀).add
      (hsnd.const_mul b₂))) using 1
  · funext w; exact div_eq_mul_inv _ _
  · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Function.comp_apply, Pi.add_apply, smul_eq_mul, d, n]
    field_simp [hd]; ring

/-- Fréchet derivative of `planarRRTMap` at any point where both denominators are nonzero. -/
theorem hasFDerivAt_planarRRTMap {z : ℝ × ℝ}
    (hd1 : 11 + 19 * z.1 + 25 * z.2 ≠ 0) (hd2 : 29 + 14 * z.1 + 18 * z.2 ≠ 0) :
    let d1 : ℝ := 11 + 19 * z.1 + 25 * z.2
    let d2 : ℝ := 29 + 14 * z.1 + 18 * z.2
    let L1 : (ℝ × ℝ) →L[ℝ] ℝ :=
      ((44 * z.2 - 122) / d1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((-44 * z.1 - 186) / d1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    let L2 : (ℝ × ℝ) →L[ℝ] ℝ :=
      ((130 * z.2 + 477) / d2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((-130 * z.1 + 344) / d2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    HasFDerivAt planarRRTMap (L1.prod L2) z := by
  intro d1 d2 L1 L2
  have hf1 := hasFDerivAt_planarRat 18 20 24 11 19 25 hd1
  have hf2 := hasFDerivAt_planarRat 26 29 28 29 14 18 hd2
  dsimp only at hf1 hf2; rw [planarRRTMap_def]
  convert hf1.prodMk hf2 using 1
  congr 1 <;> (dsimp only [L1, L2, d1, d2]; congr 3 <;> ring)

private lemma abs_div_sq_lt {num d C B : ℝ} (hd : d ≠ 0) (hC : 0 < C) (hd_sq : C < d ^ 2)
    (hnum : |num| < B * C) : |num / d ^ 2| < B := by
  rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hd), div_lt_iff₀ (sq_pos_of_ne_zero hd)]
  nlinarith [pos_of_mul_pos_left (lt_of_le_of_lt (abs_nonneg _) hnum) hC.le]

/-- Schur stability of the Jacobian of `planarRRTMap` at `rrtPosFixedPt` via the `2 × 2`
Jury trace–determinant inequalities. -/
theorem planarJacobianMatrix_planarRRTMap_isSchurStable :
    (Dynamics.planarJacobianMatrix planarRRTMap rrtPosFixedPt).IsSchurStable := by
  have hz1 := rrtPosFixedPt_pos.1; have hz2 := rrtPosFixedPt_pos.2
  have hb := rrtPosFixedPt_bounds
  have hd1 : 11 + 19 * rrtPosFixedPt.1 + 25 * rrtPosFixedPt.2 ≠ 0 := by positivity
  have hd2 : 29 + 14 * rrtPosFixedPt.1 + 18 * rrtPosFixedPt.2 ≠ 0 := by positivity
  have hderiv := hasFDerivAt_planarRRTMap hd1 hd2
  set d1 := 11 + 19 * rrtPosFixedPt.1 + 25 * rrtPosFixedPt.2
  set d2 := 29 + 14 * rrtPosFixedPt.1 + 18 * rrtPosFixedPt.2
  set j00 := (44 * rrtPosFixedPt.2 - 122) / d1 ^ 2
  set j01 := (-44 * rrtPosFixedPt.1 - 186) / d1 ^ 2
  set j10 := (130 * rrtPosFixedPt.2 + 477) / d2 ^ 2
  set j11 := (-130 * rrtPosFixedPt.1 + 344) / d2 ^ 2
  have htr :
      Matrix.trace (Dynamics.planarJacobianMatrix planarRRTMap rrtPosFixedPt) = j00 + j11 := by
    rw [Dynamics.trace_planarJacobianMatrix_of_hasFDerivAt hderiv]; simp [j00, j11]
  have hdet : Matrix.det (Dynamics.planarJacobianMatrix planarRRTMap rrtPosFixedPt) =
      j00 * j11 - j01 * j10 := by
    rw [Dynamics.det_planarJacobianMatrix_of_hasFDerivAt hderiv]; simp [j00, j01, j10, j11]
  have hd1_sq : (3600 : ℝ) < d1 ^ 2 := by nlinarith [hb.1, hb.2.2.1]
  have hd2_sq : (3600 : ℝ) < d2 ^ 2 := by nlinarith [hb.1, hb.2.2.1]
  have := abs_lt.mp (abs_div_sq_lt hd1 (by norm_num) hd1_sq
    (abs_lt.mpr ⟨by linarith [hb], by linarith [hb]⟩) : |j00| < 1 / 10)
  have := abs_lt.mp (abs_div_sq_lt hd1 (by norm_num) hd1_sq
    (abs_lt.mpr ⟨by linarith [hb], by linarith [hb]⟩) : |j01| < 1 / 10)
  have := abs_lt.mp (abs_div_sq_lt hd2 (by norm_num) hd2_sq
    (abs_lt.mpr ⟨by linarith [hb], by linarith [hb]⟩) : |j10| < 1 / 5)
  have := abs_lt.mp (abs_div_sq_lt hd2 (by norm_num) hd2_sq
    (abs_lt.mpr ⟨by linarith [hb], by linarith [hb]⟩) : |j11| < 1 / 10)
  rw [Matrix.isSchurStable_finTwo_iff_jury, htr, hdet]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Local asymptotic stability of `rrtPosFixedPt` under `planarRRTMap`. -/
theorem planarRRTMap_locallyAsymptoticallyStable :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable planarRRTMap rrtPosFixedPt := by
  have hz1 := rrtPosFixedPt_pos.1; have hz2 := rrtPosFixedPt_pos.2
  have hdiff : DifferentiableAt ℝ planarRRTMap rrtPosFixedPt :=
    (hasFDerivAt_planarRRTMap (by positivity) (by positivity)).differentiableAt
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt
    ((Dynamics.isSchurStable_planarJacobianMatrix_iff rrtPosFixedPt_fixed hdiff).mp
      planarJacobianMatrix_planarRRTMap_isSchurStable)

private lemma planarRRTMap_sub_eq (z : ℝ × ℝ)
    (hd1 : 11 + 19 * z.1 + 25 * z.2 ≠ 0) (hd2 : 29 + 14 * z.1 + 18 * z.2 ≠ 0) :
    (planarRRTMap z).1 - rrtPosFixedPt.1 =
        ((20 - 19 * rrtPosFixedPt.1) * (z.1 - rrtPosFixedPt.1) +
          (24 - 25 * rrtPosFixedPt.1) * (z.2 - rrtPosFixedPt.2)) /
          (11 + 19 * z.1 + 25 * z.2) ∧
      (planarRRTMap z).2 - rrtPosFixedPt.2 =
        ((29 - 14 * rrtPosFixedPt.2) * (z.1 - rrtPosFixedPt.1) +
          (28 - 18 * rrtPosFixedPt.2) * (z.2 - rrtPosFixedPt.2)) /
          (29 + 14 * z.1 + 18 * z.2) := by
  have hz1 := rrtPosFixedPt_pos.1; have hz2 := rrtPosFixedPt_pos.2
  have hfix : planarRRTMap rrtPosFixedPt = rrtPosFixedPt := rrtPosFixedPt_fixed
  rw [planarRRTMap_apply, Prod.ext_iff] at hfix
  refine ⟨?_, ?_⟩ <;> rw [planarRRTMap_apply] <;> dsimp only
  · rw [div_sub' hd1]; congr 1; linear_combination (div_eq_iff (by positivity :
      11 + 19 * rrtPosFixedPt.1 + 25 * rrtPosFixedPt.2 ≠ 0)).mp hfix.1
  · rw [div_sub' hd2]; congr 1; linear_combination (div_eq_iff (by positivity :
      29 + 14 * rrtPosFixedPt.1 + 18 * rrtPosFixedPt.2 ≠ 0)).mp hfix.2

private lemma planarRRTMap_coord_sub_le (z : ℝ × ℝ) (hz1 : 0 < z.1) (hz2 : 0 < z.2) :
    |(planarRRTMap z).1 - rrtPosFixedPt.1| ≤ (1 / 2 : ℝ) * dist z rrtPosFixedPt ∧
      |(planarRRTMap z).2 - rrtPosFixedPt.2| ≤ (1 / 2 : ℝ) * dist z rrtPosFixedPt := by
  set y₁ := rrtPosFixedPt.1; set y₂ := rrtPosFixedPt.2
  have hd1 : 0 < 11 + 19 * z.1 + 25 * z.2 := by positivity
  have hd2 : 0 < 29 + 14 * z.1 + 18 * z.2 := by positivity
  obtain ⟨hsub1, hsub2⟩ := planarRRTMap_sub_eq z hd1.ne' hd2.ne'
  have hb := rrtPosFixedPt_bounds
  change 1.1004083 < y₁ ∧ y₁ < 1.1004084 ∧ 1.3949612 < y₂ ∧ y₂ < 1.3949613 at hb
  have hc1 : |20 - 19 * y₁| + |24 - 25 * y₁| ≤ (1 / 2 : ℝ) * 11 := by
    rw [abs_of_neg (by linarith [hb.1]), abs_of_neg (by linarith [hb.1])]; linarith [hb.2.1]
  have hc2 : |29 - 14 * y₂| + |28 - 18 * y₂| ≤ (1 / 2 : ℝ) * 29 := by
    rw [abs_of_pos (by linarith [hb.2.2.2]), abs_of_pos (by linarith [hb.2.2.2])]
    linarith [hb.2.2.1]
  have hdz : |z.1 - y₁| ≤ dist z rrtPosFixedPt ∧ |z.2 - y₂| ≤ dist z rrtPosFixedPt := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  exact ⟨hsub1 ▸ abs_sum_two_div_le hd1 dist_nonneg hdz.1 hdz.2 hc1 (by linarith),
    hsub2 ▸ abs_sum_two_div_le hd2 dist_nonneg hdz.1 hdz.2 hc2 (by linarith)⟩

/-- Global one-step `L^∞` contraction of `planarRRTMap` on `(0, ∞)^2` around `rrtPosFixedPt`. -/
theorem dist_planarRRTMap_sub_rrtPosFixedPt_le {z : ℝ × ℝ} (hz1 : 0 < z.1) (hz2 : 0 < z.2) :
    dist (planarRRTMap z) rrtPosFixedPt ≤ (1 / 2 : ℝ) * dist z rrtPosFixedPt := by
  have h := planarRRTMap_coord_sub_le z hz1 hz2
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le h.1 h.2

/-- Global asymptotic stability of `rrtPosFixedPt` in `(0, ∞)^2` under `planarRRTMap`. -/
theorem planarRRTMap_globallyAsymptoticallyStable :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn planarRRTMap
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} rrtPosFixedPt :=
  Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_dist_le (by norm_num) (by norm_num)
    planarRRTMap_mapsTo_pos fun z hz ↦ dist_planarRRTMap_sub_rrtPosFixedPt_le hz.1 hz.2

end PlanarRRT

/-! ### 4. Norm-Squared Contraction Proof Strategy and Multiple-Equilibrium Obstruction -/

section ProofStrategy

/-- Rational-denominator Hogan–Zeilberger global stability criterion: if `0 < r`, `1 < α`, `s`
is forward invariant under `T`, `T xstar = xstar`, `ContinuousAt T xstar`, and
`‖x - xstar‖ ^ 2 - α * ‖T^[r] x - xstar‖ ^ 2 = P x / (D x) ^ 2` with `D x ≠ 0` and `0 ≤ P x`
for all `x ∈ s`, then `xstar` is globally asymptotically stable in `s` under `T`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_iterate_norm_sq_rational
    {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} {s : Set E} {xstar : E} {r : ℕ} {α : ℝ} {P D : E → ℝ}
    (hr : 0 < r) (hα : 1 < α) (hmaps : Set.MapsTo T s s)
    (hfix : T xstar = xstar) (hcont : ContinuousAt T xstar)
    (hD_ne : ∀ x ∈ s, D x ≠ 0) (hP_nonneg : ∀ x ∈ s, 0 ≤ P x)
    (hid : ∀ x ∈ s, ‖x - xstar‖ ^ 2 - α * ‖T^[r] x - xstar‖ ^ 2 = P x / (D x) ^ 2) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn T s xstar :=
  Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_iterate_norm_sq_le hr hα hmaps hfix hcont
    fun x hx ↦ by
      have hnn : 0 ≤ P x / (D x) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_ne_zero (hD_ne x hx))).mpr (by simpa using hP_nonneg x hx)
      linarith [hid x hx]

/-- Euclidean `PiLp 2` formulation of `rrtPosFixedPt` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def rrtPosEucFixedPt : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![rrtPosFixedPt.1, rrtPosFixedPt.2]

/-- Definitional unfolding of `rrtPosEucFixedPt`. -/
theorem rrtPosEucFixedPt_def :
    rrtPosEucFixedPt = WithLp.toLp 2 ![rrtPosFixedPt.1, rrtPosFixedPt.2] := rfl

/-- First coordinate of `rrtPosEucFixedPt`. -/
@[simp, grind =] theorem rrtPosEucFixedPt_apply_zero : rrtPosEucFixedPt 0 = rrtPosFixedPt.1 := rfl

/-- Second coordinate of `rrtPosEucFixedPt`. -/
@[simp, grind =] theorem rrtPosEucFixedPt_apply_one : rrtPosEucFixedPt 1 = rrtPosFixedPt.2 := rfl

/-- Strict positivity of `rrtPosEucFixedPt` in the positive orthant. -/
theorem rrtPosEucFixedPt_pos : ∀ i : Fin 2, 0 < rrtPosEucFixedPt i := fun i ↦ by
  fin_cases i <;> [exact rrtPosFixedPt_pos.1; exact rrtPosFixedPt_pos.2]

/-- Fixed-point property of `rrtPosEucFixedPt` under `planarRRTEucMap`. -/
theorem rrtPosEucFixedPt_fixed : planarRRTEucMap rrtPosEucFixedPt = rrtPosEucFixedPt := by
  have hfix : planarRRTMap rrtPosFixedPt = rrtPosFixedPt := rrtPosFixedPt_fixed
  rw [planarRRTMap_apply, Prod.ext_iff] at hfix; dsimp only at hfix
  ext i; fin_cases i; exacts [by simpa using hfix.1, by simpa using hfix.2]

/-- Continuity of `planarRRTEucMap` on the positive orthant. -/
theorem continuousAt_planarRRTEucMap_of_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < x i) : ContinuousAt planarRRTEucMap x := by
  have hx0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt (x := x)
  have hx1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt (x := x)
  have := hx 0; have := hx 1
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.comp (continuousAt_pi.mpr ?_)
  intro i; fin_cases i <;> exact ContinuousAt.div
    ((continuousAt_const.add (continuousAt_const.mul hx0)).add (continuousAt_const.mul hx1))
    ((continuousAt_const.add (continuousAt_const.mul hx0)).add (continuousAt_const.mul hx1))
    (by positivity)

/-- Common denominator polynomial `D(x)` for the one-step (`r = 1`) Proof Strategy identity on
`planarRRTEucMap`. -/
@[expose] noncomputable def planarRRTEucDenom (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (11 + 19 * x 0 + 25 * x 1) * (29 + 14 * x 0 + 18 * x 1)

/-- Definitional unfolding of `planarRRTEucDenom`. -/
theorem planarRRTEucDenom_def :
    planarRRTEucDenom = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (11 + 19 * x 0 + 25 * x 1) * (29 + 14 * x 0 + 18 * x 1) := rfl

/-- Pointwise evaluation formula for `planarRRTEucDenom`. -/
@[simp, grind =]
theorem planarRRTEucDenom_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarRRTEucDenom x = (11 + 19 * x 0 + 25 * x 1) * (29 + 14 * x 0 + 18 * x 1) := rfl

/-- Numerator polynomial `P(x)` for
`‖x - x*‖^2 - (101 / 100) * ‖T x - x*‖^2 = P / D^2`. -/
@[expose] noncomputable def planarRRTEucNumPoly (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let y₁ := rrtPosFixedPt.1; let y₂ := rrtPosFixedPt.2
  let d1 := 11 + 19 * x 0 + 25 * x 1; let d2 := 29 + 14 * x 0 + 18 * x 1
  let n1 := (20 - 19 * y₁) * (x 0 - y₁) + (24 - 25 * y₁) * (x 1 - y₂)
  let n2 := (29 - 14 * y₂) * (x 0 - y₁) + (28 - 18 * y₂) * (x 1 - y₂)
  (d1 * d2) ^ 2 * ((x 0 - y₁) ^ 2 + (x 1 - y₂) ^ 2) -
    (101 / 100 : ℝ) * ((n1 * d2) ^ 2 + (n2 * d1) ^ 2)

/-- Definitional unfolding of `planarRRTEucNumPoly`. -/
theorem planarRRTEucNumPoly_def :
    planarRRTEucNumPoly = fun x : EuclideanSpace ℝ (Fin 2) ↦
      let y₁ := rrtPosFixedPt.1; let y₂ := rrtPosFixedPt.2
      let d1 := 11 + 19 * x 0 + 25 * x 1; let d2 := 29 + 14 * x 0 + 18 * x 1
      let n1 := (20 - 19 * y₁) * (x 0 - y₁) + (24 - 25 * y₁) * (x 1 - y₂)
      let n2 := (29 - 14 * y₂) * (x 0 - y₁) + (28 - 18 * y₂) * (x 1 - y₂)
      (d1 * d2) ^ 2 * ((x 0 - y₁) ^ 2 + (x 1 - y₂) ^ 2) -
        (101 / 100 : ℝ) * ((n1 * d2) ^ 2 + (n2 * d1) ^ 2) := rfl

/-- Pointwise evaluation formula for `planarRRTEucNumPoly`. -/
@[simp, grind =]
theorem planarRRTEucNumPoly_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarRRTEucNumPoly x =
      let y₁ := rrtPosFixedPt.1; let y₂ := rrtPosFixedPt.2
      let d1 := 11 + 19 * x 0 + 25 * x 1; let d2 := 29 + 14 * x 0 + 18 * x 1
      let n1 := (20 - 19 * y₁) * (x 0 - y₁) + (24 - 25 * y₁) * (x 1 - y₂)
      let n2 := (29 - 14 * y₂) * (x 0 - y₁) + (28 - 18 * y₂) * (x 1 - y₂)
      (d1 * d2) ^ 2 * ((x 0 - y₁) ^ 2 + (x 1 - y₂) ^ 2) -
        (101 / 100 : ℝ) * ((n1 * d2) ^ 2 + (n2 * d1) ^ 2) := rfl

private lemma planarRRTEucMap_sub_coord (x : EuclideanSpace ℝ (Fin 2))
    (hx : ∀ i : Fin 2, 0 < x i) :
    planarRRTEucMap x 0 - rrtPosFixedPt.1 =
        ((20 - 19 * rrtPosFixedPt.1) * (x 0 - rrtPosFixedPt.1) +
          (24 - 25 * rrtPosFixedPt.1) * (x 1 - rrtPosFixedPt.2)) /
          (11 + 19 * x 0 + 25 * x 1) ∧
      planarRRTEucMap x 1 - rrtPosFixedPt.2 =
        ((29 - 14 * rrtPosFixedPt.2) * (x 0 - rrtPosFixedPt.1) +
          (28 - 18 * rrtPosFixedPt.2) * (x 1 - rrtPosFixedPt.2)) /
          (29 + 14 * x 0 + 18 * x 1) := by
  have := hx 0; have := hx 1
  obtain ⟨h1, h2⟩ := planarRRTMap_sub_eq (x 0, x 1) (by positivity) (by positivity)
  exact ⟨by simpa [planarRRTEucMap_apply_zero, planarRRTMap_apply] using h1,
    by simpa [planarRRTEucMap_apply_one, planarRRTMap_apply] using h2⟩

/-- Instantiation of the `α = 101 / 100`, `r = 1` norm-squared contraction proof strategy for
`planarRRTEucMap` on the positive orthant via
`isDiscreteGloballyAsymptoticallyStableIn_of_iterate_norm_sq_rational`. -/
theorem planarRRTEucMap_globallyAsymptoticallyStable :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn planarRRTEucMap
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i} rrtPosEucFixedPt := by
  refine isDiscreteGloballyAsymptoticallyStableIn_of_iterate_norm_sq_rational
    (r := 1) (α := 101 / 100) (P := planarRRTEucNumPoly) (D := planarRRTEucDenom)
    one_pos (by norm_num) planarRRTEucMap_mapsTo_pos rrtPosEucFixedPt_fixed
    (continuousAt_planarRRTEucMap_of_pos rrtPosEucFixedPt_pos) ?_ ?_ ?_
  · intro x hx; have := hx 0; have := hx 1; rw [planarRRTEucDenom_apply]; positivity
  · intro x hx
    have hcoord := planarRRTMap_coord_sub_le (x 0, x 1) (hx 0) (hx 1)
    obtain ⟨he1, he2⟩ := planarRRTEucMap_sub_coord x hx
    let y₁ := rrtPosFixedPt.1; let y₂ := rrtPosFixedPt.2
    let d1 := 11 + 19 * x 0 + 25 * x 1; let d2 := 29 + 14 * x 0 + 18 * x 1
    let n1 := (20 - 19 * y₁) * (x 0 - y₁) + (24 - 25 * y₁) * (x 1 - y₂)
    let n2 := (29 - 14 * y₂) * (x 0 - y₁) + (28 - 18 * y₂) * (x 1 - y₂)
    have hd1 : 0 < d1 := by have := hx 0; have := hx 1; dsimp only [d1]; positivity
    have hd2 : 0 < d2 := by have := hx 0; have := hx 1; dsimp only [d2]; positivity
    have hdist_sq : dist (x 0, x 1) rrtPosFixedPt ^ 2 ≤ (x 0 - y₁) ^ 2 + (x 1 - y₂) ^ 2 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      rcases max_cases |x 0 - y₁| |x 1 - y₂| with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        [rw [hm, sq_abs]; rw [hm, sq_abs]] <;>
        nlinarith [sq_nonneg (x 0 - y₁), sq_nonneg (x 1 - y₂)]
    have hsq : ∀ t : ℝ, |t| ≤ (1 / 2 : ℝ) * dist (x 0, x 1) rrtPosFixedPt →
        t ^ 2 ≤ (1 / 4 : ℝ) * dist (x 0, x 1) rrtPosFixedPt ^ 2 := fun t ht ↦ by
      nlinarith [sq_abs t, abs_nonneg t, dist_nonneg (x := (x 0, x 1)) (y := rrtPosFixedPt)]
    have hnn : 0 ≤ (x 0 - y₁) ^ 2 + (x 1 - y₂) ^ 2 -
        (101 / 100 : ℝ) * ((n1 / d1) ^ 2 + (n2 / d2) ^ 2) := by
      have := hsq (n1 / d1) (by rw [← he1]; exact hcoord.1)
      have := hsq (n2 / d2) (by rw [← he2]; exact hcoord.2)
      linarith [sq_nonneg (dist (x 0, x 1) rrtPosFixedPt)]
    rw [show planarRRTEucNumPoly x = (d1 * d2) ^ 2 * ((x 0 - y₁) ^ 2 + (x 1 - y₂) ^ 2 -
        (101 / 100 : ℝ) * ((n1 / d1) ^ 2 + (n2 / d2) ^ 2)) by
      rw [planarRRTEucNumPoly_apply]; dsimp only; field_simp [hd1.ne', hd2.ne']; ring]
    exact mul_nonneg (sq_nonneg _) hnn
  · intro x hx
    have := hx 0; have := hx 1
    obtain ⟨he1, he2⟩ := planarRRTEucMap_sub_coord x hx
    rw [Function.iterate_one, Dynamics.euclideanSpace_norm_sq_sub,
      Dynamics.euclideanSpace_norm_sq_sub, Fin.sum_univ_two, Fin.sum_univ_two,
      rrtPosEucFixedPt_apply_zero, rrtPosEucFixedPt_apply_one, he1, he2,
      planarRRTEucNumPoly_apply, planarRRTEucDenom_apply]
    dsimp only
    field_simp [show 11 + 19 * x 0 + 25 * x 1 ≠ 0 by positivity,
      show 29 + 14 * x 0 + 18 * x 1 ≠ 0 by positivity]

/-- Multiple-equilibrium obstruction: if `s` contains a fixed point `x₂ ≠ x₁` of `f`, then
`x₁` cannot be globally asymptotically stable in `s` under `f`. -/
theorem not_isDiscreteGloballyAsymptoticallyStableIn_of_two_fixedPts
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : X → X} {s : Set X} {x₁ x₂ : X}
    (hx₂ : x₂ ∈ s) (hne : x₁ ≠ x₂) (hfix₂ : Function.IsFixedPt f x₂) :
    ¬ Dynamics.IsDiscreteGloballyAsymptoticallyStableIn f s x₁ :=
  Dynamics.not_isDiscreteGloballyAsymptoticallyStableIn_of_exists_ne_fixedPt hx₂ hne hfix₂

/-- Multiple locally stable equilibria obstruction: if `s` contains two distinct locally
asymptotically stable fixed points `x₁ ≠ x₂` of `f`, then neither is globally asymptotically
stable in `s` under `f`. -/
theorem not_isDiscreteGloballyAsymptoticallyStableIn_of_two_locallyStable_fixedPts
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : X → X} {s : Set X} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (hne : x₁ ≠ x₂)
    (hloc₁ : Dynamics.IsDiscreteLocallyAsymptoticallyStable f x₁)
    (hloc₂ : Dynamics.IsDiscreteLocallyAsymptoticallyStable f x₂) :
    ¬ Dynamics.IsDiscreteGloballyAsymptoticallyStableIn f s x₁ ∧
      ¬ Dynamics.IsDiscreteGloballyAsymptoticallyStableIn f s x₂ :=
  ⟨Dynamics.not_isDiscreteGloballyAsymptoticallyStableIn_of_exists_ne_fixedPt hx₂ hne
      hloc₂.isDiscreteLyapunovStable.isFixedPt,
    Dynamics.not_isDiscreteGloballyAsymptoticallyStableIn_of_exists_ne_fixedPt hx₁ hne.symm
      hloc₁.isDiscreteLyapunovStable.isFixedPt⟩

end ProofStrategy

end Papers.arxiv_2306_11929
