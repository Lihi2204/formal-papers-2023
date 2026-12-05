module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Budd, Rachel Kuske, "Dynamic tipping
   and cyclic folds, in a one-dimensional non-smooth dynamical system linked to climate models",
   arXiv:2305.09902, https://arxiv.org/abs/2305.09902v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09902.CyclicFoldBifurcation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Cyclic Fold Asymptotics: Lemma B(ii) and Lemma 2(i)–(ii)

Formalization of Section 1.4 (Lemma B(ii)) and Section 3.1 (Lemma 2(i)–(ii)) of Budd and Kuske
(`arXiv:2305.09902v1`) for
`dx/dt = 2|x| - μ + A cos(ω t)`. Physical crossing orbits, Lemma 3, Lemma 4, Section 3.4, and
Appendices B–C are formalized in `CyclicFoldCrossings.lean`, `CyclicFoldLargeOmega.lean`,
`CyclicFoldLemma3.lean`, and `CyclicFoldSmallOmega.lean`.

## Main results

* **Exact large-`ω` second-order coefficient**: `cyclicFoldLargeOmegaCoeff = 4 - π²/3`,
  `cyclicFoldLargeOmegaCoeff_bounds` (`0.70 < L < 0.72`), `cyclicFoldLargeOmegaCoeff_pos`.
* **Lemma B(ii) and Lemma 2(i)**:
  `cyclicFoldMu_large_omega_isBigO`, `cyclicFoldMu_large_omega_isLittleO`,
  `cyclicFoldMu_isEquivalent_atTop`, `cyclicFoldMu_rel_defect_isBigO`.
* **Lemma B(ii) and Lemma 2(ii)**: `cyclicFoldMu_gt_small_omega_approx`,
  `cyclicFoldMu_small_omega_isBigO_exp`, `cyclicFoldMu_small_omega_isLittleO_pow`,
  `cyclicFoldMu_small_omega_isEquivalent`.

## Source correspondence

* `final1D.tex`, Section 1.4 (Lemma B(ii)) and Section 3.1 (Lemma 2(i)–(ii)).

## Formalization notes

None in this module (see `CyclicFoldLargeOmega.lean`, `CyclicFoldLemma3.lean`, and
`CyclicFoldSmallOmega.lean` for Section 3.3–3.4 and Appendix B formalization notes).
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology Asymptotics

private lemma hasDerivAt_mul_sin (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t :=
  ((Real.hasDerivAt_sin (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)).congr_deriv
    (by ring)

private lemma hasDerivAt_mul_cos (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t :=
  ((Real.hasDerivAt_cos (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)).congr_deriv
    (by ring)

private lemma hasDerivAt_mul_exp (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  ((Real.hasDerivAt_exp (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)).congr_deriv
    (by ring)

private lemma nonneg_of_hasDerivAt_nonneg_on {f f' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf0 : f 0 = 0) (hd : ∀ u ∈ Icc 0 b, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Icc 0 b, 0 ≤ f' u) : ∀ u ∈ Icc 0 b, 0 ≤ f u := by
  intro u hu
  have hmono : MonotoneOn f (Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ by rw [(hd r (interior_subset hr)).deriv]; exact hf' r (interior_subset hr)
  simpa only [hf0] using hmono ⟨le_rfl, hb⟩ hu hu.1

/-! ### 1. Lemma B(ii) and Lemma 2(i)–(ii): Large and Small `ω` Asymptotics -/

/-- Exact large-frequency second-order coefficient `L = 4 - π² / 3 ≈ 0.71013`
(`final1D.tex`, Lemma B(ii), Lemma 2(i)). -/
noncomputable def cyclicFoldLargeOmegaCoeff : ℝ :=
  4 - Real.pi ^ 2 / 3

theorem cyclicFoldLargeOmegaCoeff_def :
    cyclicFoldLargeOmegaCoeff = 4 - Real.pi ^ 2 / 3 := by rfl

/-- Numerical bounds `0.70 < 4 - π² / 3 < 0.72` matching the paper's `L ≈ 0.7...`. -/
theorem cyclicFoldLargeOmegaCoeff_bounds :
    (0.70 : ℝ) < cyclicFoldLargeOmegaCoeff ∧ cyclicFoldLargeOmegaCoeff < 0.72 := by
  rw [cyclicFoldLargeOmegaCoeff_def]
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsq_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hsq_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  constructor <;> linarith

/-- Positivity `0 < cyclicFoldLargeOmegaCoeff`. -/
theorem cyclicFoldLargeOmegaCoeff_pos : 0 < cyclicFoldLargeOmegaCoeff :=
  lt_trans (by norm_num) cyclicFoldLargeOmegaCoeff_bounds.1

private lemma cosh_le_two_of_mem_Icc {u : ℝ} (hu : u ∈ Icc 0 1) : Real.cosh u ≤ 2 := by
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hle : Real.cosh u ≤ Real.cosh 1 := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      Real.continuous_cosh.continuousOn Real.differentiable_cosh.differentiableOn
      (fun r hr ↦ by
        rw [Real.deriv_cosh]
        exact (Real.sinh_nonneg_iff.mpr (interior_subset hr).1)) hu ⟨zero_le_one, le_rfl⟩ hu.2
  have hcosh1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have hinv : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact hle.trans hcosh1

private lemma sinh_ge_poly {u : ℝ} (hu : 0 ≤ u) : u + u ^ 3 / 6 ≤ Real.sinh u := by
  have h1 : ∀ r ∈ Icc 0 u, 0 ≤ Real.sinh r - r :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ Real.sinh r - r)
      (f' := fun r ↦ Real.cosh r - 1) hu (by simp)
      (fun r _ ↦ (Real.hasDerivAt_sinh r).sub (hasDerivAt_id r))
      (fun r _ ↦ by
        have h : 1 ≤ Real.cosh r := by
          have := Real.cosh_sq_sub_sinh_sq r
          nlinarith [Real.cosh_pos r, sq_nonneg (Real.sinh r)]
        linarith)
  have h2 : ∀ r ∈ Icc 0 u, 0 ≤ Real.cosh r - (1 + r ^ 2 / 2) :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ Real.cosh r - (1 + r ^ 2 / 2))
      (f' := fun r ↦ Real.sinh r - r) hu (by simp)
      (fun r _ ↦ ((Real.hasDerivAt_cosh r).sub
        ((hasDerivAt_const r 1).add ((hasDerivAt_pow 2 r).div_const 2))).congr_deriv
        (by norm_num))
      (fun r hr ↦ by linarith [h1 r hr])
  have h3 : ∀ r ∈ Icc 0 u, 0 ≤ Real.sinh r - (r + r ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ Real.sinh r - (r + r ^ 3 / 6))
      (f' := fun r ↦ Real.cosh r - (1 + r ^ 2 / 2)) hu (by simp)
      (fun r _ ↦ ((Real.hasDerivAt_sinh r).sub
        ((hasDerivAt_id r).add ((hasDerivAt_pow 3 r).div_const 6))).congr_deriv
        (by ring))
      (fun r hr ↦ by linarith [h2 r hr])
  linarith [h3 u ⟨hu, le_rfl⟩]

private lemma cosh_ge_poly {u : ℝ} (hu : 0 ≤ u) :
    1 + u ^ 2 / 2 + u ^ 4 / 24 ≤ Real.cosh u := by
  have h4 : ∀ r ∈ Icc 0 u, 0 ≤ Real.cosh r - (1 + r ^ 2 / 2 + r ^ 4 / 24) :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ Real.cosh r - (1 + r ^ 2 / 2 + r ^ 4 / 24))
      (f' := fun r ↦ Real.sinh r - (r + r ^ 3 / 6)) hu (by simp)
      (fun r _ ↦ ((Real.hasDerivAt_cosh r).sub
        (((hasDerivAt_const r 1).add ((hasDerivAt_pow 2 r).div_const 2)).add
          ((hasDerivAt_pow 4 r).div_const 24))).congr_deriv (by norm_num; ring))
      (fun r hr ↦ by linarith [sinh_ge_poly hr.1])
  linarith [h4 u ⟨hu, le_rfl⟩]

private lemma sinh_ge_poly5 {u : ℝ} (hu : 0 ≤ u) :
    u + u ^ 3 / 6 + u ^ 5 / 120 ≤ Real.sinh u := by
  have h5 : ∀ r ∈ Icc 0 u, 0 ≤ Real.sinh r - (r + r ^ 3 / 6 + r ^ 5 / 120) :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ Real.sinh r - (r + r ^ 3 / 6 + r ^ 5 / 120))
      (f' := fun r ↦ Real.cosh r - (1 + r ^ 2 / 2 + r ^ 4 / 24)) hu (by simp)
      (fun r _ ↦ ((Real.hasDerivAt_sinh r).sub
        (((hasDerivAt_id r).add ((hasDerivAt_pow 3 r).div_const 6)).add
          ((hasDerivAt_pow 5 r).div_const 120))).congr_deriv (by norm_num; ring))
      (fun r hr ↦ by linarith [cosh_ge_poly hr.1])
  linarith [h5 u ⟨hu, le_rfl⟩]

private lemma cosh_le_poly {u : ℝ} (hu : u ∈ Icc 0 1) :
    Real.cosh u ≤ 1 + u ^ 2 / 2 + u ^ 4 / 12 := by
  have h1 : ∀ r ∈ Icc 0 u, 0 ≤ 2 * r - Real.sinh r :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ 2 * r - Real.sinh r)
      (f' := fun r ↦ 2 - Real.cosh r) hu.1 (by simp)
      (fun r _ ↦ (((hasDerivAt_id r).const_mul 2).sub (Real.hasDerivAt_sinh r)).congr_deriv
        (by ring))
      (fun r hr ↦ by linarith [cosh_le_two_of_mem_Icc ⟨hr.1, hr.2.trans hu.2⟩])
  have h2 : ∀ r ∈ Icc 0 u, 0 ≤ 1 + r ^ 2 - Real.cosh r :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ 1 + r ^ 2 - Real.cosh r)
      (f' := fun r ↦ 2 * r - Real.sinh r) hu.1 (by simp)
      (fun r _ ↦ (((hasDerivAt_const r 1).add (hasDerivAt_pow 2 r)).sub
        (Real.hasDerivAt_cosh r)).congr_deriv (by norm_num))
      (fun r hr ↦ by linarith [h1 r hr])
  have h3 : ∀ r ∈ Icc 0 u, 0 ≤ r + r ^ 3 / 3 - Real.sinh r :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ r + r ^ 3 / 3 - Real.sinh r)
      (f' := fun r ↦ 1 + r ^ 2 - Real.cosh r) hu.1 (by simp)
      (fun r _ ↦ (((hasDerivAt_id r).add ((hasDerivAt_pow 3 r).div_const 3)).sub
        (Real.hasDerivAt_sinh r)).congr_deriv (by norm_num))
      (fun r hr ↦ by linarith [h2 r hr])
  have h4 : ∀ r ∈ Icc 0 u, 0 ≤ 1 + r ^ 2 / 2 + r ^ 4 / 12 - Real.cosh r :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ 1 + r ^ 2 / 2 + r ^ 4 / 12 - Real.cosh r)
      (f' := fun r ↦ r + r ^ 3 / 3 - Real.sinh r) hu.1 (by simp)
      (fun r _ ↦ ((((hasDerivAt_const r 1).add ((hasDerivAt_pow 2 r).div_const 2)).add
        ((hasDerivAt_pow 4 r).div_const 12)).sub (Real.hasDerivAt_cosh r)).congr_deriv
        (by norm_num; ring))
      (fun r hr ↦ by linarith [h3 r hr])
  linarith [h4 u ⟨hu.1, le_rfl⟩]

private lemma sinh_le_poly {u : ℝ} (hu : u ∈ Icc 0 1) :
    Real.sinh u ≤ u + u ^ 3 / 6 + u ^ 5 / 60 := by
  have h5 : ∀ r ∈ Icc 0 u, 0 ≤ r + r ^ 3 / 6 + r ^ 5 / 60 - Real.sinh r :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ r + r ^ 3 / 6 + r ^ 5 / 60 - Real.sinh r)
      (f' := fun r ↦ 1 + r ^ 2 / 2 + r ^ 4 / 12 - Real.cosh r) hu.1 (by simp)
      (fun r _ ↦ ((((hasDerivAt_id r).add ((hasDerivAt_pow 3 r).div_const 6)).add
        ((hasDerivAt_pow 5 r).div_const 60)).sub (Real.hasDerivAt_sinh r)).congr_deriv
        (by norm_num; ring))
      (fun r hr ↦ by linarith [cosh_le_poly ⟨hr.1, hr.2.trans hu.2⟩])
  linarith [h5 u ⟨hu.1, le_rfl⟩]

private lemma cosh_le_poly6 {u : ℝ} (hu : u ∈ Icc 0 1) :
    Real.cosh u ≤ 1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 360 := by
  have h6 : ∀ r ∈ Icc 0 u, 0 ≤ 1 + r ^ 2 / 2 + r ^ 4 / 24 + r ^ 6 / 360 - Real.cosh r :=
    nonneg_of_hasDerivAt_nonneg_on
      (f := fun r ↦ 1 + r ^ 2 / 2 + r ^ 4 / 24 + r ^ 6 / 360 - Real.cosh r)
      (f' := fun r ↦ r + r ^ 3 / 6 + r ^ 5 / 60 - Real.sinh r) hu.1 (by simp)
      (fun r _ ↦ (((((hasDerivAt_const r 1).add ((hasDerivAt_pow 2 r).div_const 2)).add
        ((hasDerivAt_pow 4 r).div_const 24)).add ((hasDerivAt_pow 6 r).div_const 360)).sub
        (Real.hasDerivAt_cosh r)).congr_deriv (by norm_num; ring))
      (fun r hr ↦ by linarith [sinh_le_poly ⟨hr.1, hr.2.trans hu.2⟩])
  linarith [h6 u ⟨hu.1, le_rfl⟩]

private lemma u_coth_taylor_bound {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ 1) :
    -(u ^ 4 / 20) ≤ u * Real.cosh u / Real.sinh u - (1 + u ^ 2 / 3) ∧
      u * Real.cosh u / Real.sinh u - (1 + u ^ 2 / 3) ≤ 0 := by
  have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
  have hsh_lo : u + u ^ 3 / 6 + u ^ 5 / 120 ≤ Real.sinh u := sinh_ge_poly5 hu_pos.le
  have hsh_hi : Real.sinh u ≤ u + u ^ 3 / 6 + u ^ 5 / 60 := sinh_le_poly ⟨hu_pos.le, hu_le⟩
  have hch_lo : 1 + u ^ 2 / 2 + u ^ 4 / 24 ≤ Real.cosh u := cosh_ge_poly hu_pos.le
  have hch_hi : Real.cosh u ≤ 1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 360 :=
    cosh_le_poly6 ⟨hu_pos.le, hu_le⟩
  have hnum_hi : u * Real.cosh u - (1 + u ^ 2 / 3) * Real.sinh u ≤ 0 := by
    have hpow : 0 ≤ u ^ 5 := pow_nonneg hu_pos.le 5
    have hmul_ch : u * Real.cosh u ≤ u * (1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 360) :=
      mul_le_mul_of_nonneg_left hch_hi hu_pos.le
    have hmul_sh : (1 + u ^ 2 / 3) * (u + u ^ 3 / 6 + u ^ 5 / 120) ≤
        (1 + u ^ 2 / 3) * Real.sinh u :=
      mul_le_mul_of_nonneg_left hsh_lo (by positivity)
    nlinarith [show u * (1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 360) -
        (1 + u ^ 2 / 3) * (u + u ^ 3 / 6 + u ^ 5 / 120) = -(u ^ 5 / 45) by ring]
  have hnum_lo : -(u ^ 5 / 20) ≤ u * Real.cosh u - (1 + u ^ 2 / 3) * Real.sinh u := by
    have hpow5 : 0 ≤ u ^ 5 := pow_nonneg hu_pos.le 5
    have hu7 : u ^ 7 ≤ u ^ 5 := by
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hmul_ch : u * (1 + u ^ 2 / 2 + u ^ 4 / 24) ≤ u * Real.cosh u :=
      mul_le_mul_of_nonneg_left hch_lo hu_pos.le
    have hmul_sh : (1 + u ^ 2 / 3) * Real.sinh u ≤
        (1 + u ^ 2 / 3) * (u + u ^ 3 / 6 + u ^ 5 / 60) :=
      mul_le_mul_of_nonneg_left hsh_hi (by positivity)
    nlinarith [show u * (1 + u ^ 2 / 2 + u ^ 4 / 24) -
        (1 + u ^ 2 / 3) * (u + u ^ 3 / 6 + u ^ 5 / 60) =
        -(11 * u ^ 5 / 360) - u ^ 7 / 180 by ring]
  have hdiff : u * Real.cosh u / Real.sinh u - (1 + u ^ 2 / 3) =
      (u * Real.cosh u - (1 + u ^ 2 / 3) * Real.sinh u) / Real.sinh u := by
    field_simp [hsh_pos.ne']
  constructor
  · rw [hdiff]
    have hsh_ge_u : u ≤ Real.sinh u := by
      have := sinh_ge_poly hu_pos.le
      linarith [pow_pos hu_pos 3]
    calc -(u ^ 4 / 20) = -(u ^ 5 / 20) / u := by field_simp [hu_pos.ne']
      _ ≤ -(u ^ 5 / 20) / Real.sinh u := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (by positivity) hu_pos hsh_ge_u
      _ ≤ (u * Real.cosh u - (1 + u ^ 2 / 3) * Real.sinh u) / Real.sinh u :=
          div_le_div_of_nonneg_right hnum_lo hsh_pos.le
  · rw [hdiff]
    exact div_nonpos_of_nonpos_of_nonneg hnum_hi hsh_pos.le

/-- **Lemma 2(i) / Lemma B(ii)** (`final1D.tex`): for `0 < A`,
`μ_CF(A, ω) = (4 A / (π ω)) (1 - L / ω²) + O(1 / ω⁵)` as `ω → ∞`, where
`L = cyclicFoldLargeOmegaCoeff = 4 - π² / 3`. -/
theorem cyclicFoldMu_large_omega_isBigO {A : ℝ} (hA : 0 < A) :
    (fun ω ↦ cyclicFoldMu A ω -
        (4 * A / (Real.pi * ω)) * (1 - cyclicFoldLargeOmegaCoeff / ω ^ 2)) =O[atTop]
      fun ω ↦ 1 / ω ^ 5 := by
  let C : ℝ := 4 * A / Real.pi * (16 * (1 + Real.pi ^ 2 / 3) + 4 * Real.pi ^ 2 / 3 +
    Real.pi ^ 4 / 20)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop Real.pi] with ω hω
  have hω_pos : 0 < ω := Real.pi_pos.trans_le hω
  have hu_pos : 0 < Real.pi / ω := div_pos Real.pi_pos hω_pos
  have hu_le : Real.pi / ω ≤ 1 := (div_le_one hω_pos).mpr hω
  obtain ⟨hR_lo, hR_hi⟩ := u_coth_taylor_bound hu_pos hu_le
  set u := Real.pi / ω
  set R := u * Real.cosh u / Real.sinh u - (1 + u ^ 2 / 3)
  have hsh_ne : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu_pos).ne'
  have h4ω : 4 + ω ^ 2 ≠ 0 := by positivity
  have hcf : cyclicFoldMu A ω = (4 * A / (4 + ω ^ 2)) * (ω / Real.pi) *
      (1 + Real.pi ^ 2 / (3 * ω ^ 2) + R) := by
    rw [cyclicFoldMu_eq hA hω_pos]
    dsimp only [R, u]
    field_simp [hω_pos.ne', Real.pi_ne_zero, h4ω, hsh_ne]
    ring
  have hid : cyclicFoldMu A ω -
      (4 * A / (Real.pi * ω)) * (1 - cyclicFoldLargeOmegaCoeff / ω ^ 2) =
      (4 * A / Real.pi) * (16 / (ω ^ 3 * (4 + ω ^ 2)) * (1 + Real.pi ^ 2 / (3 * ω ^ 2)) -
        4 * Real.pi ^ 2 / (3 * ω ^ 5) + ω / (4 + ω ^ 2) * R) := by
    rw [hcf, cyclicFoldLargeOmegaCoeff_def]
    field_simp [hω_pos.ne', Real.pi_ne_zero, h4ω]
    ring
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (pow_pos hω_pos 5))]
  have h1 : |16 / (ω ^ 3 * (4 + ω ^ 2)) * (1 + Real.pi ^ 2 / (3 * ω ^ 2))| ≤
      16 * (1 + Real.pi ^ 2 / 3) * (1 / ω ^ 5) := by
    have hpiω : 1 ≤ ω ^ 2 := by nlinarith [show (1 : ℝ) < Real.pi by linarith [Real.pi_gt_d4]]
    have hnn : 0 ≤ 16 / (ω ^ 3 * (4 + ω ^ 2)) * (1 + Real.pi ^ 2 / (3 * ω ^ 2)) := by positivity
    rw [abs_of_nonneg hnn]
    have h1a : 16 / (ω ^ 3 * (4 + ω ^ 2)) ≤ 16 / ω ^ 5 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hω_pos 5) (by nlinarith [pow_pos hω_pos 3])
    have h1b : 1 + Real.pi ^ 2 / (3 * ω ^ 2) ≤ 1 + Real.pi ^ 2 / 3 := by
      have : Real.pi ^ 2 / (3 * ω ^ 2) ≤ Real.pi ^ 2 / 3 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
      linarith
    calc 16 / (ω ^ 3 * (4 + ω ^ 2)) * (1 + Real.pi ^ 2 / (3 * ω ^ 2))
        ≤ (16 / ω ^ 5) * (1 + Real.pi ^ 2 / 3) := mul_le_mul h1a h1b (by positivity) (by positivity)
      _ = 16 * (1 + Real.pi ^ 2 / 3) * (1 / ω ^ 5) := by ring
  have h2 : |4 * Real.pi ^ 2 / (3 * ω ^ 5)| ≤ 4 * Real.pi ^ 2 / 3 * (1 / ω ^ 5) := by
    rw [abs_of_pos (by positivity)]
    exact le_of_eq (by ring)
  have h3 : |ω / (4 + ω ^ 2) * R| ≤ Real.pi ^ 4 / 20 * (1 / ω ^ 5) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hω_pos.le (by positivity)), abs_of_nonpos hR_hi]
    have h3a : ω / (4 + ω ^ 2) ≤ 1 / ω := by
      rw [div_le_div_iff₀ (by positivity) hω_pos]; nlinarith
    have h3b : -R ≤ Real.pi ^ 4 / (20 * ω ^ 4) := by
      rw [show Real.pi ^ 4 / (20 * ω ^ 4) = u ^ 4 / 20 by dsimp only [u]; ring]
      linarith
    calc ω / (4 + ω ^ 2) * (-R) ≤ (1 / ω) * (Real.pi ^ 4 / (20 * ω ^ 4)) :=
          mul_le_mul h3a h3b (neg_nonneg.mpr hR_hi) (by positivity)
      _ = Real.pi ^ 4 / 20 * (1 / ω ^ 5) := by ring
  have htri : |16 / (ω ^ 3 * (4 + ω ^ 2)) * (1 + Real.pi ^ 2 / (3 * ω ^ 2)) -
      4 * Real.pi ^ 2 / (3 * ω ^ 5) + ω / (4 + ω ^ 2) * R| ≤
      (16 * (1 + Real.pi ^ 2 / 3) + 4 * Real.pi ^ 2 / 3 + Real.pi ^ 4 / 20) * (1 / ω ^ 5) := by
    have ht := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
    linarith
  rw [abs_mul, abs_of_pos (div_pos (by positivity) Real.pi_pos)]
  calc 4 * A / Real.pi * |16 / (ω ^ 3 * (4 + ω ^ 2)) * (1 + Real.pi ^ 2 / (3 * ω ^ 2)) -
        4 * Real.pi ^ 2 / (3 * ω ^ 5) + ω / (4 + ω ^ 2) * R|
      ≤ 4 * A / Real.pi * ((16 * (1 + Real.pi ^ 2 / 3) + 4 * Real.pi ^ 2 / 3 +
          Real.pi ^ 4 / 20) * (1 / ω ^ 5)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = C * (1 / ω ^ 5) := by dsimp only [C]; ring

/-- Little-`o` form of Lemma 2(i):
`μ_CF(A, ω) - (4 A / (π ω)) (1 - L / ω²) = o(1 / ω³)` as `ω → ∞`. -/
theorem cyclicFoldMu_large_omega_isLittleO {A : ℝ} (hA : 0 < A) :
    (fun ω ↦ cyclicFoldMu A ω -
        (4 * A / (Real.pi * ω)) * (1 - cyclicFoldLargeOmegaCoeff / ω ^ 2)) =o[atTop]
      fun ω ↦ 1 / ω ^ 3 := by
  refine (cyclicFoldMu_large_omega_isBigO hA).trans_isLittleO ?_
  rw [isLittleO_iff_tendsto']
  · have hev : (fun ω : ℝ ↦ (1 / ω ^ 5) / (1 / ω ^ 3)) =ᶠ[atTop] fun ω ↦ 1 / ω ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
      field_simp [hω.ne']
    refine (tendsto_congr' hev).mpr ?_
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω h0
    exact absurd h0 (div_pos one_pos (pow_pos hω 3)).ne'

/-- Leading averaging asymptotic (`final1D.tex`):
`cyclicFoldMu A · ~[atTop] fun ω ↦ 4 * A / (Real.pi * ω)`. -/
theorem cyclicFoldMu_isEquivalent_atTop {A : ℝ} (hA : 0 < A) :
    cyclicFoldMu A ~[atTop] fun ω ↦ 4 * A / (Real.pi * ω) := by
  rw [IsEquivalent]
  have hsub : (fun ω ↦ cyclicFoldMu A ω - 4 * A / (Real.pi * ω)) =
      (fun ω ↦ cyclicFoldMu A ω -
          (4 * A / (Real.pi * ω)) * (1 - cyclicFoldLargeOmegaCoeff / ω ^ 2)) -
        fun ω ↦ (4 * A * cyclicFoldLargeOmegaCoeff / Real.pi) * (1 / ω ^ 3) := by
    ext ω; dsimp; ring
  have h1 : (fun ω ↦ cyclicFoldMu A ω -
      (4 * A / (Real.pi * ω)) * (1 - cyclicFoldLargeOmegaCoeff / ω ^ 2)) =o[atTop]
      fun ω ↦ 4 * A / (Real.pi * ω) := by
    refine (cyclicFoldMu_large_omega_isLittleO hA).trans_isBigO ?_
    refine IsBigO.of_bound (Real.pi / (4 * A)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω hω
    have hω_pos : 0 < ω := zero_lt_one.trans_le hω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (pow_pos hω_pos 3)),
      abs_of_pos (div_pos (by positivity) (mul_pos Real.pi_pos hω_pos))]
    have hpow : 1 / ω ^ 3 ≤ 1 / ω :=
      div_le_div_of_nonneg_left zero_le_one hω_pos (le_self_pow₀ hω (by norm_num))
    calc 1 / ω ^ 3 ≤ 1 / ω := hpow
      _ = Real.pi / (4 * A) * (4 * A / (Real.pi * ω)) := by
          field_simp [hA.ne', Real.pi_ne_zero]
  have h2 : (fun ω ↦ (4 * A * cyclicFoldLargeOmegaCoeff / Real.pi) * (1 / ω ^ 3)) =o[atTop]
      fun ω ↦ 4 * A / (Real.pi * ω) := by
    rw [isLittleO_iff_tendsto']
    · have hev : (fun ω : ℝ ↦
          (4 * A * cyclicFoldLargeOmegaCoeff / Real.pi) * (1 / ω ^ 3) / (4 * A / (Real.pi * ω)))
          =ᶠ[atTop] fun ω ↦ cyclicFoldLargeOmegaCoeff / ω ^ 2 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
        field_simp [hA.ne', Real.pi_ne_zero, hω.ne']
      refine (tendsto_congr' hev).mpr ?_
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))).const_mul
          cyclicFoldLargeOmegaCoeff
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω h0
      exact absurd h0 (div_pos (by positivity) (mul_pos Real.pi_pos hω)).ne'
  change (fun ω ↦ cyclicFoldMu A ω - 4 * A / (Real.pi * ω)) =o[atTop]
    fun ω ↦ 4 * A / (Real.pi * ω)
  rw [hsub]
  exact h1.sub h2

/-- Relative log-log defect asymptotic (`final1D.tex`):
`(1 - π ω μ_CF(A, ω) / (4 A)) - L / ω² = O(1 / ω⁴)` as `ω → ∞`. -/
theorem cyclicFoldMu_rel_defect_isBigO {A : ℝ} (hA : 0 < A) :
    (fun ω ↦ (1 - Real.pi * ω * cyclicFoldMu A ω / (4 * A)) -
        cyclicFoldLargeOmegaCoeff / ω ^ 2) =O[atTop]
      fun ω ↦ 1 / ω ^ 4 := by
  have hid : (fun ω ↦ (1 - Real.pi * ω * cyclicFoldMu A ω / (4 * A)) -
      cyclicFoldLargeOmegaCoeff / ω ^ 2) =ᶠ[atTop]
      fun ω ↦ -(Real.pi / (4 * A)) * (ω * (cyclicFoldMu A ω -
        (4 * A / (Real.pi * ω)) * (1 - cyclicFoldLargeOmegaCoeff / ω ^ 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    field_simp [hA.ne', Real.pi_ne_zero, hω.ne']
    ring
  refine IsBigO.congr' ?_ hid.symm EventuallyEq.rfl
  refine (((isBigO_refl (fun ω : ℝ ↦ ω) atTop).mul
    (cyclicFoldMu_large_omega_isBigO hA)).const_mul_left (-(Real.pi / (4 * A)))).trans ?_
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos hω, abs_of_pos (div_pos one_pos (pow_pos hω 5)),
    abs_of_pos (div_pos one_pos (pow_pos hω 4))]
  exact le_of_eq (by field_simp [hω.ne'])

/-- Strict lower bound in **Lemma 2(ii)** (`final1D.tex`): for all `0 < A` and
`0 < ω`, `A / (1 + ω² / 4) < cyclicFoldMu A ω`. -/
theorem cyclicFoldMu_gt_small_omega_approx {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    A / (1 + ω ^ 2 / 4) < cyclicFoldMu A ω := by
  rw [cyclicFoldMu_eq hA hω]
  set u := Real.pi / ω
  have hu : 0 < u := div_pos Real.pi_pos hω
  have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hlt : Real.sinh u < Real.cosh u := by
    linarith [Real.sinh_sub_cosh u, Real.exp_pos (-u)]
  have h1 : 1 < Real.cosh u / Real.sinh u := (one_lt_div hsh).mpr hlt
  have h4 : 0 < 4 * A / (4 + ω ^ 2) := div_pos (by positivity) (by positivity)
  have h4ω : 4 + ω ^ 2 ≠ 0 := by positivity
  calc A / (1 + ω ^ 2 / 4) = 4 * A / (4 + ω ^ 2) * 1 := by field_simp [h4ω]
    _ < 4 * A / (4 + ω ^ 2) * (Real.cosh u / Real.sinh u) :=
        mul_lt_mul_of_pos_left h1 h4
    _ = 4 * A / (4 + ω ^ 2) * Real.cosh u / Real.sinh u := by ring

/-- Exponential error bound in **Lemma 2(ii)** (`final1D.tex`):
`cyclicFoldMu A ω - A / (1 + ω² / 4) = O(exp(-2π / ω))` as `ω → 0⁺`. -/
theorem cyclicFoldMu_small_omega_isBigO_exp {A : ℝ} (hA : 0 < A) :
    (fun ω ↦ cyclicFoldMu A ω - A / (1 + ω ^ 2 / 4)) =O[𝓝[>] 0]
      fun ω ↦ Real.exp (-2 * Real.pi / ω) := by
  refine IsBigO.of_bound (4 * A) ?_
  have hev : ∀ᶠ ω in 𝓝[>] (0 : ℝ), ω ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [hev] with ω hω
  have hω_pos : 0 < ω := hω.1
  have hu_pos : 0 < Real.pi / ω := div_pos Real.pi_pos hω_pos
  have hu_ge : 1 ≤ Real.pi / ω :=
    (one_le_div hω_pos).mpr (hω.2.le.trans (by linarith [Real.pi_gt_d4]))
  have hsh_pos : 0 < Real.sinh (Real.pi / ω) := Real.sinh_pos_iff.mpr hu_pos
  set u := Real.pi / ω
  have hid : cyclicFoldMu A ω - A / (1 + ω ^ 2 / 4) =
      (4 * A / (4 + ω ^ 2)) * (2 * Real.exp (-2 * u) / (1 - Real.exp (-2 * u))) := by
    rw [cyclicFoldMu_eq hA hω_pos]
    have h1m : 1 - Real.exp (-2 * u) ≠ 0 := by
      have : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    rw [Real.cosh_eq, Real.sinh_eq]
    have he1 : Real.exp u + Real.exp (-u) = Real.exp u * (1 + Real.exp (-2 * u)) := by
      rw [mul_add, mul_one, ← Real.exp_add, show u + -2 * u = -u by ring]
    have he2 : Real.exp u - Real.exp (-u) = Real.exp u * (1 - Real.exp (-2 * u)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show u + -2 * u = -u by ring]
    rw [he1, he2]
    have h4ω : 4 + ω ^ 2 ≠ 0 := by positivity
    have heu : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have hquot :
        (Real.exp u * (1 + Real.exp (-2 * u)) / 2) /
            (Real.exp u * (1 - Real.exp (-2 * u)) / 2) =
          (1 + Real.exp (-2 * u)) / (1 - Real.exp (-2 * u)) := by
      field_simp [heu, h1m]
    have hfrac :
        (1 + Real.exp (-2 * u)) / (1 - Real.exp (-2 * u)) - 1 =
          2 * Real.exp (-2 * u) / (1 - Real.exp (-2 * u)) := by
      rw [div_sub_one h1m]
      ring
    have h4eq : A / (1 + ω ^ 2 / 4) = 4 * A / (4 + ω ^ 2) := by
      field_simp [h4ω]
    calc (4 * A / (4 + ω ^ 2)) * (Real.exp u * (1 + Real.exp (-2 * u)) / 2) /
          (Real.exp u * (1 - Real.exp (-2 * u)) / 2) - A / (1 + ω ^ 2 / 4)
        = (4 * A / (4 + ω ^ 2)) *
            ((Real.exp u * (1 + Real.exp (-2 * u)) / 2) /
              (Real.exp u * (1 - Real.exp (-2 * u)) / 2) - 1) := by
            rw [h4eq]; ring
      _ = (4 * A / (4 + ω ^ 2)) * ((1 + Real.exp (-2 * u)) / (1 - Real.exp (-2 * u)) - 1) := by
            rw [hquot]
      _ = (4 * A / (4 + ω ^ 2)) * (2 * Real.exp (-2 * u) / (1 - Real.exp (-2 * u))) := by
            rw [hfrac]
  have hden : 1 / 2 ≤ 1 - Real.exp (-2 * u) := by
    have he2 : Real.exp (-2 * u) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h4 : (2 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  have hdiff_nn : 0 ≤ cyclicFoldMu A ω - A / (1 + ω ^ 2 / 4) :=
    sub_nonneg.mpr (cyclicFoldMu_gt_small_omega_approx hA hω_pos).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdiff_nn,
    abs_of_pos (Real.exp_pos _), hid]
  have h4A : 4 * A / (4 + ω ^ 2) ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ω]
  have hdiv : 2 * Real.exp (-2 * u) / (1 - Real.exp (-2 * u)) ≤ 4 * Real.exp (-2 * u) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-2 * u)]
  have hmul := mul_le_mul h4A hdiv (by positivity) hA.le
  have h_eq : A * (4 * Real.exp (-2 * u)) = 4 * A * Real.exp (-2 * Real.pi / ω) := by
    dsimp only [u]; rw [show -2 * (Real.pi / ω) = -2 * Real.pi / ω by ring]; ring
  exact hmul.trans_eq h_eq

/-- Every-order little-`o` bound in **Lemma 2(ii)**: for all `0 < A` and `k : ℕ`,
`cyclicFoldMu A ω - A / (1 + ω² / 4) = o(ω^k)` as `ω → 0⁺`. -/
theorem cyclicFoldMu_small_omega_isLittleO_pow {A : ℝ} (hA : 0 < A) (k : ℕ) :
    (fun ω ↦ cyclicFoldMu A ω - A / (1 + ω ^ 2 / 4)) =o[𝓝[>] 0] fun ω ↦ ω ^ k := by
  refine (cyclicFoldMu_small_omega_isBigO_exp hA).trans_isLittleO ?_
  rw [isLittleO_iff_tendsto']
  · have hev : (fun ω : ℝ ↦ Real.exp (-2 * Real.pi / ω) / ω ^ k) =ᶠ[𝓝[>] 0]
        fun ω ↦ (1 / (2 * Real.pi) ^ k) *
          ((2 * Real.pi / ω) ^ k * Real.exp (-(2 * Real.pi / ω))) := by
      filter_upwards [self_mem_nhdsWithin] with ω hω
      have hω_pos : 0 < ω := mem_Ioi.mp hω
      rw [div_pow, show -2 * Real.pi / ω = -(2 * Real.pi / ω) by ring]
      field_simp [hω_pos.ne', Real.pi_ne_zero]
    refine (tendsto_congr' hev).mpr ?_
    have ht : Tendsto (fun ω : ℝ ↦ 2 * Real.pi / ω) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (mul_pos two_pos Real.pi_pos) tendsto_inv_nhdsGT_zero
    simpa only [mul_zero, Function.comp_def] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul (1 / (2 * Real.pi) ^ k)
  · filter_upwards [self_mem_nhdsWithin] with ω hω h0
    exact absurd h0 (pow_pos (mem_Ioi.mp hω) k).ne'

/-- **Lemma 2(ii) / Lemma B(ii)** (`final1D.tex`):
`cyclicFoldMu A ~[𝓝[>] 0] fun ω ↦ A / (1 + ω² / 4)`. -/
theorem cyclicFoldMu_small_omega_isEquivalent {A : ℝ} (hA : 0 < A) :
    cyclicFoldMu A ~[𝓝[>] 0] fun ω ↦ A / (1 + ω ^ 2 / 4) := by
  rw [IsEquivalent]
  refine (cyclicFoldMu_small_omega_isLittleO_pow hA 0).trans_isBigO ?_
  refine IsBigO.of_bound (2 / A) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ω hω
  have hden : 1 + ω ^ 2 / 4 ≤ 2 := by nlinarith [hω.1, hω.2]
  have hval : A / 2 ≤ A / (1 + ω ^ 2 / 4) :=
    div_le_div_of_nonneg_left hA.le (by positivity) hden
  rw [pow_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
    abs_of_pos (div_pos hA (by positivity))]
  calc (1 : ℝ) = (2 / A) * (A / 2) := by field_simp [hA.ne']
    _ ≤ (2 / A) * (A / (1 + ω ^ 2 / 4)) := mul_le_mul_of_nonneg_left hval (by positivity)

end Papers.arxiv_2305_09902

