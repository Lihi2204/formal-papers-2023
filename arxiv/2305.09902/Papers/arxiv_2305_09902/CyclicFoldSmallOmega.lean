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

public import Papers.arxiv_2305_09902.CyclicFoldCrossings
public import Papers.arxiv_2305_09902.CyclicFoldAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Small-Frequency Analysis, Crossing-Angle Branch Discrepancy, and Numerical Table Bounds

Formalization of Section 3.4 (`final1D.tex`, `\label{nov2}`–`\label{nov9}`, lines 494–609) and
Appendix C numerical table enclosures (`final1D.tex`, lines 1327–1361) of Budd and Kuske
(`arXiv:2305.09902v1`) for `dx/dt = 2|x| - μ + A cos(ω t)`.

## Main results

* **Phase-angle form of `Q⁺`, `Q⁻` and exact `\label{nov3}`–`\label{nov4}` equations**:
  `phaseShift`, `Qplus_eq_neg_cos_add_phaseShift`, `Qminus_eq_cos_sub_phaseShift`,
  `nov3_exact`, `nov4_exact`, and the exponentially small remainder bound
  `nov4_remainder_bounds`.
* **Physical crossing-angle bounds & `\label{nov5}` #1 counterexample + repair**:
  `crossing_angle_lt_phaseShift` proves `a < phaseShift ω < b` for every physical sign-changing
  orbit on `[0, π]`, refuting the `+ arccos(...)` branch printed in `\label{nov5}` #1
  (`nov5_plus_branch_counterexample`, `nov5_plus_branch_counterexample_at_cf`) and establishing the
  sharp repaired branch identity `nov5_minus_branch_exact` and `nov5_cos_sub_phaseShift_approx`.
* **Small-frequency identities (`\label{nov5}` #2)**: `nov5_Cp_identities`, `nov7_leading_Cp_neg`,
  `nov7_of_isPhysicalSignChangingOrbit`, `nov88_leading_cos_equation`,
  `no_pos_sol_one_add_eq_exp_two_mul`, `sin_eq_zero_of_leading_order_omega`, `smallOmegaCoeff`,
  `smallOmegaResidual`, `smallOmega_residual_expansion`, `smallOmega_residual_isBigO_pow_three`,
  `smallOmegaCoeff_isEquivalent_atTop`, `div_cyclicFoldMu_sub_one_isBigO`, and
  `tendsto_div_cyclicFoldMu_nhdsGT_zero`.
* **Appendix C numerical table enclosures (`A = 1`)**: rigorous rational brackets for
  `cyclicFoldMu 1 ω` and `grazingMu 1 ω` at `ω ∈ {20, 10, 5, 2, 1, 1/2, 1/5, 1/10}`.

## Source correspondence

* `final1D.tex`, Section 3.4 (lines 494–609): `\label{nov2}`–`\label{nov9}`.
* `final1D.tex`, Appendix C (lines 1327–1361): numerical table for `A = 1`.

## Formalization notes

* In `final1D.tex` Section 3.4 (`\label{nov5}` #1, line 552), the crossing angle formula is
  printed as `a = φ + arccos(μ √(1 + ω² / 4) / A)` instead of `φ - arccos(...)`. Because every
  physical sign-changing orbit with `0 ≤ a < b ≤ π` satisfies `a < φ < b`
  (`crossing_angle_lt_phaseShift`), the `+` branch never holds
  (`nov5_plus_branch_counterexample`); the sharp exact branch is `nov5_minus_branch_exact`.
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology Asymptotics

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

/-! ### 1. Phase-Angle Form of `Q⁺`, `Q⁻` and Exact System -/

/-- Phase-lag angle `φ(ω) = arctan(ω / 2)` for the sinusoidal particular solutions `Q⁺` and `Q⁻`. -/
noncomputable def phaseShift (ω : ℝ) : ℝ :=
  Real.arctan (ω / 2)

theorem phaseShift_def : phaseShift = fun ω ↦ Real.arctan (ω / 2) := by rfl

@[simp, grind =]
theorem phaseShift_apply (ω : ℝ) : phaseShift ω = Real.arctan (ω / 2) := by rfl

/-- Tangent identity `tan(phaseShift ω) = ω / 2`. -/
theorem tan_phaseShift (ω : ℝ) : Real.tan (phaseShift ω) = ω / 2 := by
  rw [phaseShift_apply, Real.tan_arctan]

private lemma sqrt_one_add_half_sq (ω : ℝ) :
    Real.sqrt (1 + (ω / 2) ^ 2) = Real.sqrt (4 + ω ^ 2) / 2 := by
  have hpos : 0 < 4 + ω ^ 2 := by positivity
  rw [show 1 + (ω / 2) ^ 2 = (4 + ω ^ 2) / 4 by ring, Real.sqrt_div hpos.le,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Sine identity `sin(phaseShift ω) = ω / √(4 + ω²)`. -/
theorem sin_phaseShift (ω : ℝ) :
    Real.sin (phaseShift ω) = ω / Real.sqrt (4 + ω ^ 2) := by
  have hpos : 0 < 4 + ω ^ 2 := by positivity
  rw [phaseShift_apply, Real.sin_arctan, sqrt_one_add_half_sq]
  field_simp [Real.sqrt_ne_zero'.mpr hpos]

/-- Cosine identity `cos(phaseShift ω) = 2 / √(4 + ω²)`. -/
theorem cos_phaseShift (ω : ℝ) :
    Real.cos (phaseShift ω) = 2 / Real.sqrt (4 + ω ^ 2) := by
  have hpos : 0 < 4 + ω ^ 2 := by positivity
  rw [phaseShift_apply, Real.cos_arctan, sqrt_one_add_half_sq]
  field_simp [Real.sqrt_ne_zero'.mpr hpos]

/-- Strict positivity `0 < phaseShift ω` for `0 < ω`. -/
theorem phaseShift_pos {ω : ℝ} (hω : 0 < ω) : 0 < phaseShift ω := by
  rw [phaseShift_apply, Real.arctan_pos]
  linarith

/-- Strict upper bound `phaseShift ω < π / 2`. -/
theorem phaseShift_lt_pi_div_two (ω : ℝ) : phaseShift ω < Real.pi / 2 := by
  rw [phaseShift_apply]
  exact Real.arctan_lt_pi_div_two (ω / 2)

/-- Phase-amplitude form of `Qplus` evaluated at `a / ω` for `ω ≠ 0`. -/
theorem Qplus_eq_neg_cos_add_phaseShift {ω : ℝ} (hω : ω ≠ 0) (A a : ℝ) :
    Qplus A ω (a / ω) = -(A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a + phaseShift ω) := by
  have hpos : 0 < 4 + ω ^ 2 := by positivity
  rw [Qplus_apply, mul_div_cancel₀ a hω, Real.cos_add, cos_phaseShift, sin_phaseShift]
  field_simp [Real.sqrt_ne_zero'.mpr hpos]
  rw [Real.sq_sqrt hpos.le]
  ring

/-- Phase-amplitude form of `Qminus` evaluated at `a / ω` for `ω ≠ 0`. -/
theorem Qminus_eq_cos_sub_phaseShift {ω : ℝ} (hω : ω ≠ 0) (A a : ℝ) :
    Qminus A ω (a / ω) = (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a - phaseShift ω) := by
  rw [Qminus_eq_cos, mul_div_cancel₀ a hω, phaseShift_apply]

private lemma two_le_sqrt_four_add_sq (ω : ℝ) : (2 : ℝ) ≤ Real.sqrt (4 + ω ^ 2) := by
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Exact phase-angle form of the positive-branch compatibility equation at `a / ω`. -/
theorem nov3_exact {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    μ / 2 + Cp - (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a + phaseShift ω) = 0 := by
  have hω : 0 < ω := (isPhysicalSignChangingOrbit_iff.mp hOrb).1
  have h1 := (isPhysicalSignChangingOrbit_algebraic_system hOrb).2.1.1
  rw [Qplus_eq_neg_cos_add_phaseShift hω.ne'] at h1
  linarith

/-- Exact phase-angle form of the negative-branch compatibility equation at `a / ω`. -/
theorem nov4_exact {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    -μ / 2 + Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) +
      (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a - phaseShift ω) = 0 := by
  have hω : 0 < ω := (isPhysicalSignChangingOrbit_iff.mp hOrb).1
  have h4 := (isPhysicalSignChangingOrbit_algebraic_system hOrb).2.1.2.2.2
  rw [Qminus_eq_cos_sub_phaseShift hω.ne'] at h4
  exact h4

/-- Positivity and exponential smallness of the remainder term in the negative-branch
compatibility equation for a physical sign-changing orbit with `0 ≤ a` and `b ≤ π`. -/
theorem nov4_remainder_bounds {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hA : 0 < A) (ha : 0 ≤ a) (hb : b ≤ Real.pi)
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    0 < Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) ∧
      Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) ≤ A * Real.exp (-2 * Real.pi / ω) := by
  have hω : 0 < ω := (isPhysicalSignChangingOrbit_iff.mp hOrb).1
  have hsys := isPhysicalSignChangingOrbit_algebraic_system hOrb
  have hCm_pos : 0 < Cm := hsys.2.2.2.2.1
  have h3 : -μ / 2 + Cm + Qminus A ω (b / ω) = 0 := hsys.2.1.2.2.1
  have hμ_lt : μ < grazingMu A ω :=
    (cyclicFoldMu_le_and_lt_grazingMu_of_isPhysicalSignChangingOrbit hA hOrb).2
  have hrt_ge : (2 : ℝ) ≤ Real.sqrt (4 + ω ^ 2) := two_le_sqrt_four_add_sq ω
  have hrt_pos : 0 < Real.sqrt (4 + ω ^ 2) := by linarith
  have hgraz : grazingMu A ω = 2 * A / Real.sqrt (4 + ω ^ 2) :=
    grazingMu_eq_two_mul_div_sqrt A ω
  have hQ_ge : -(A / Real.sqrt (4 + ω ^ 2)) ≤ Qminus A ω (b / ω) := by
    rw [Qminus_eq_cos_sub_phaseShift hω.ne']
    have hcos : -1 ≤ Real.cos (b - phaseShift ω) := Real.neg_one_le_cos _
    have hcoeff : 0 ≤ A / Real.sqrt (4 + ω ^ 2) := div_nonneg hA.le hrt_pos.le
    nlinarith
  have hCm_le_A : Cm ≤ A := by
    have h2div : 2 * A / Real.sqrt (4 + ω ^ 2) ≤ A := by
      rw [div_le_iff₀ hrt_pos]
      nlinarith
    have hμ_half : μ / 2 < A / Real.sqrt (4 + ω ^ 2) := by
      rw [hgraz] at hμ_lt
      linarith [show 2 * A / Real.sqrt (4 + ω ^ 2) = 2 * (A / Real.sqrt (4 + ω ^ 2)) by ring]
    have hCm_eq : Cm = μ / 2 - Qminus A ω (b / ω) := by linarith
    have hCm_lt : Cm < 2 * A / Real.sqrt (4 + ω ^ 2) := by
      have : 2 * A / Real.sqrt (4 + ω ^ 2) = A / Real.sqrt (4 + ω ^ 2) +
          A / Real.sqrt (4 + ω ^ 2) := by ring
      linarith
    exact hCm_lt.le.trans h2div
  have hexp_le : Real.exp (-2 * (2 * Real.pi + a - b) / ω) ≤ Real.exp (-2 * Real.pi / ω) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) hω.le
  refine ⟨mul_pos hCm_pos (Real.exp_pos _),
    mul_le_mul hCm_le_A hexp_le (Real.exp_pos _).le hA.le⟩

/-! ### 2. Physical Crossing-Angle Bounds and Branch Discrepancy (`\label{nov5}` #1) -/

/-- Every physical sign-changing orbit with `0 ≤ a` and `b ≤ π` satisfies
`a < phaseShift ω < b`, because the orbit lies strictly above `negPeriodicOrbit`, which is
positive at `t = phaseShift ω / ω` whenever `μ < grazingMu A ω`. -/
theorem crossing_angle_lt_phaseShift {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hA : 0 < A) (ha : 0 ≤ a) (hb : b ≤ Real.pi)
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    a < phaseShift ω ∧ phaseShift ω < b := by
  have hμ_lt : μ < grazingMu A ω :=
    (cyclicFoldMu_le_and_lt_grazingMu_of_isPhysicalSignChangingOrbit hA hOrb).2
  rcases isPhysicalSignChangingOrbit_iff.mp hOrb with
    ⟨hω, hab, hba, hx_per, hxa, hxb, hx_pos, hx_neg, _, _⟩
  have hper_ode := ODE.isNonautPeriodicODESol_iff.mp hx_per
  let y : ℝ → ℝ := negPeriodicOrbit μ A ω
  let g : ℝ → ℝ := fun t ↦ (x t - y t) * Real.exp (2 * t)
  have hg_d : ∀ t : ℝ, HasDerivAt g (2 * (|x t| + x t) * Real.exp (2 * t)) t := fun t ↦ by
    have hx_d : HasDerivAt x (2 * |x t| - μ + oscForcing A ω t) t := by
      simpa only [nonSmoothVF_apply] using hper_ode.2 t
    have hy_d : HasDerivAt y (-2 * y t - μ + oscForcing A ω t) t :=
      hasDerivAt_negPeriodicOrbit μ A ω t
    refine (((hx_d.sub hy_d).mul (hasDerivAt_mul_exp 2 t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg_d t).continuousAt
  have hg_mono : Monotone g :=
    monotone_of_deriv_nonneg (fun t ↦ (hg_d t).differentiableAt) fun t ↦ by
      rw [(hg_d t).deriv]
      have hnn : 0 ≤ |x t| + x t := by linarith [neg_le_abs (x t)]
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hφ_pos : 0 < phaseShift ω := phaseShift_pos hω
  have hφ_lt : phaseShift ω < Real.pi / 2 := phaseShift_lt_pi_div_two ω
  let t₀ : ℝ := phaseShift ω / ω
  have ht₀_pos : 0 < t₀ := div_pos hφ_pos hω
  have ht₀_lt_pi2 : t₀ < Real.pi / (2 * ω) := by
    dsimp only [t₀]
    rw [div_lt_div_iff₀ hω (mul_pos two_pos hω)]
    nlinarith
  have hg_strict : g t₀ < g (t₀ + 2 * Real.pi / ω) := by
    by_cases htb : t₀ < b / ω
    · let p : ℝ := max t₀ (a / ω)
      have hp_lt : p < b / ω := max_lt htb (div_lt_div_of_pos_right hab hω)
      have hstr : StrictMonoOn g (Icc p (b / ω)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont.continuousOn fun t ht ↦ by
          rw [(hg_d t).deriv, interior_Icc] at *
          have hxt : 0 < x t := hx_pos t ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩
          rw [abs_of_pos hxt]
          exact mul_pos (by linarith) (Real.exp_pos _)
      have h1 : g t₀ ≤ g p := hg_mono (le_max_left _ _)
      have h2 : g p < g (b / ω) := hstr ⟨le_rfl, hp_lt.le⟩ ⟨hp_lt.le, le_rfl⟩ hp_lt
      have hb_le : b / ω ≤ t₀ + 2 * Real.pi / ω := by
        have : b / ω ≤ Real.pi / ω := div_le_div_of_nonneg_right hb hω.le
        have : Real.pi / ω < 2 * Real.pi / ω :=
          div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω
        linarith
      exact h1.trans_lt (h2.trans_le (hg_mono hb_le))
    · push Not at htb
      let p : ℝ := a / ω + 2 * Real.pi / ω
      let q : ℝ := b / ω + 2 * Real.pi / ω
      have hpq : p < q := by
        dsimp only [p, q]
        linarith [div_lt_div_of_pos_right hab hω]
      have hstr : StrictMonoOn g (Icc p q) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont.continuousOn fun t ht ↦ by
          rw [(hg_d t).deriv, interior_Icc] at *
          have hper_t : x t = x (t - 2 * Real.pi / ω) := by
            have := hper_ode.1 (t - 2 * Real.pi / ω)
            simpa only [sub_add_cancel] using this
          have hxt : 0 < x t := by
            rw [hper_t]
            exact hx_pos (t - 2 * Real.pi / ω) ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [abs_of_pos hxt]
          exact mul_pos (by linarith) (Real.exp_pos _)
      have ht₀_le_p : t₀ ≤ p := by
        have h1 : Real.pi / (2 * ω) < 2 * Real.pi / ω := by
          rw [div_lt_div_iff₀ (mul_pos two_pos hω) hω]
          nlinarith [Real.pi_pos]
        have ha0 : 0 ≤ a / ω := div_nonneg ha hω.le
        dsimp only [p]
        linarith
      have hq_le : q ≤ t₀ + 2 * Real.pi / ω := by dsimp only [q]; linarith
      exact (hg_mono ht₀_le_p).trans_lt
        ((hstr ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq).trans_le (hg_mono hq_le))
  have hg_shift : g (t₀ + 2 * Real.pi / ω) = g t₀ * Real.exp (4 * Real.pi / ω) := by
    dsimp only [g, y]
    rw [hper_ode.1 t₀, periodic_negPeriodicOrbit μ A hω.ne' t₀, mul_assoc, ← Real.exp_add,
      show 2 * (t₀ + 2 * Real.pi / ω) = 2 * t₀ + 4 * Real.pi / ω by ring]
  have hg_pos : 0 < g t₀ := by
    rw [hg_shift] at hg_strict
    have hexp1 : 1 < Real.exp (4 * Real.pi / ω) :=
      Real.one_lt_exp_iff.mpr (div_pos (by linarith [Real.pi_pos]) hω)
    nlinarith
  have hy_lt_x : y t₀ < x t₀ := by
    dsimp only [g] at hg_pos
    have hdiff : 0 < x t₀ - y t₀ := pos_of_mul_pos_left hg_pos (Real.exp_pos _).le
    linarith
  have hy_val : y t₀ = (grazingMu A ω - μ) / 2 := by
    dsimp only [y, t₀]
    rw [negPeriodicOrbit_apply, Qminus_eq_cos_sub_phaseShift hω.ne', sub_self, Real.cos_zero,
      mul_one, grazingMu_eq_two_mul_div_sqrt]
    ring
  have hxt₀_pos : 0 < x t₀ := by linarith
  have hta_lt : a < phaseShift ω := by
    by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact absurd hxa (by linarith)
    · have hmem : t₀ + 2 * Real.pi / ω ∈ Ioo (b / ω) (a / ω + 2 * Real.pi / ω) := by
        refine ⟨?_, ?_⟩
        · have hb_le : b / ω ≤ Real.pi / ω := div_le_div_of_nonneg_right hb hω.le
          have hpi : Real.pi / ω < 2 * Real.pi / ω :=
            div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω
          linarith
        · dsimp only [t₀]
          linarith [div_lt_div_of_pos_right hlt hω]
      have hneg := hx_neg (t₀ + 2 * Real.pi / ω) hmem
      rw [hper_ode.1 t₀] at hneg
      linarith
  have htb_gt : phaseShift ω < b := by
    by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact absurd hxb (by linarith)
    · have hmem : t₀ ∈ Ioo (b / ω) (a / ω + 2 * Real.pi / ω) := by
        refine ⟨div_lt_div_of_pos_right hlt hω, ?_⟩
        rw [← add_div]
        exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω
      linarith [hx_neg t₀ hmem]
  exact ⟨hta_lt, htb_gt⟩

/-- Disproof of the `+ arccos(...)` branch for the crossing angle `a`: for every physical
sign-changing orbit with `0 ≤ a` and `b ≤ π`, `a` is strictly smaller than `phaseShift ω` and
therefore strictly smaller than `phaseShift ω + arccos(μ √(1 + ω² / 4) / A)`. -/
theorem nov5_plus_branch_counterexample {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hA : 0 < A) (ha : 0 ≤ a) (hb : b ≤ Real.pi)
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    a < phaseShift ω + Real.arccos (μ * Real.sqrt (1 + ω ^ 2 / 4) / A) ∧
      a ≠ phaseShift ω + Real.arccos (μ * Real.sqrt (1 + ω ^ 2 / 4) / A) := by
  have hlt : a < phaseShift ω := (crossing_angle_lt_phaseShift hA ha hb hOrb).1
  have hnn : 0 ≤ Real.arccos (μ * Real.sqrt (1 + ω ^ 2 / 4) / A) := Real.arccos_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- Explicit non-vacuous witness of the `+ arccos(...)` branch disproof at the symmetric cyclic
fold orbit (`μ = cyclicFoldMu A ω`, `a = 0`, `b = π`), where the argument of `arccos` lies
strictly in `(0, 1)`. -/
theorem nov5_plus_branch_counterexample_at_cf {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    let μ := cyclicFoldMu A ω
    let Cp := 2 * A / (4 + ω ^ 2) - μ / 2
    let Cm := μ / 2 + 2 * A / (4 + ω ^ 2)
    IsPhysicalSignChangingOrbit μ A ω 0 Real.pi Cp Cm (nonSmoothSol μ 0 A ω 0) ∧
      (0 : ℝ) < μ * Real.sqrt (1 + ω ^ 2 / 4) / A ∧
      μ * Real.sqrt (1 + ω ^ 2 / 4) / A < 1 ∧
      (0 : ℝ) ≠ phaseShift ω + Real.arccos (μ * Real.sqrt (1 + ω ^ 2 / 4) / A) := by
  intro μ Cp Cm
  have hOrb : IsPhysicalSignChangingOrbit μ A ω 0 Real.pi Cp Cm (nonSmoothSol μ 0 A ω 0) :=
    isPhysicalSignChangingOrbit_symmetric_at_cf hA hω
  have hμ_pos : 0 < μ := cyclicFoldMu_pos hA hω.ne'
  have hμ_lt : μ < grazingMu A ω := cyclicFoldMu_lt_grazingMu hA hω.ne'
  have hrt_pos : 0 < Real.sqrt (1 + ω ^ 2 / 4) := Real.sqrt_pos.mpr (by positivity)
  have harg_pos : 0 < μ * Real.sqrt (1 + ω ^ 2 / 4) / A := div_pos (mul_pos hμ_pos hrt_pos) hA
  have harg_lt : μ * Real.sqrt (1 + ω ^ 2 / 4) / A < 1 := by
    rw [div_lt_one hA]
    rw [grazingMu_apply] at hμ_lt
    exact (lt_div_iff₀ hrt_pos).mp hμ_lt
  have hne := (nov5_plus_branch_counterexample hA le_rfl le_rfl hOrb).2
  exact ⟨hOrb, harg_pos, harg_lt, hne⟩

/-- Sharp repaired crossing-angle branch identity: for every physical sign-changing orbit with
`0 ≤ a` and `b ≤ π`, `a` lies on the `phaseShift ω - arccos(...)` branch. -/
theorem nov5_minus_branch_exact {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hA : 0 < A) (ha : 0 ≤ a) (hb : b ≤ Real.pi)
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    a = phaseShift ω -
      Real.arccos ((μ / 2 - Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω)) *
        Real.sqrt (4 + ω ^ 2) / A) := by
  have hlt : a < phaseShift ω := (crossing_angle_lt_phaseShift hA ha hb hOrb).1
  have hφ_lt : phaseShift ω < Real.pi / 2 := phaseShift_lt_pi_div_two ω
  have h4 := nov4_exact hOrb
  have hrt_pos : 0 < Real.sqrt (4 + ω ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos_eq : Real.cos (phaseShift ω - a) =
      (μ / 2 - Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω)) *
        Real.sqrt (4 + ω ^ 2) / A := by
    rw [← Real.cos_neg (phaseShift ω - a), neg_sub]
    have h1 : (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a - phaseShift ω) =
        μ / 2 - Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) := by linarith
    field_simp [hA.ne', hrt_pos.ne']
    have h2 := congrArg (· * Real.sqrt (4 + ω ^ 2)) h1
    field_simp [hrt_pos.ne'] at h2
    linarith
  rw [← hcos_eq, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
  ring

/-- Cosine-form approximation for `a - phaseShift ω`, showing `cos(a - φ) = μ / μ_G - O(e^{-2π/ω})`
for every physical sign-changing orbit with `0 ≤ a` and `b ≤ π`. -/
theorem nov5_cos_sub_phaseShift_approx {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hA : 0 < A) (ha : 0 ≤ a) (hb : b ≤ Real.pi)
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    Real.cos (a - phaseShift ω) =
        μ / grazingMu A ω -
          Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) * Real.sqrt (4 + ω ^ 2) / A ∧
      |Real.cos (a - phaseShift ω) - μ / grazingMu A ω| ≤
        Real.sqrt (4 + ω ^ 2) * Real.exp (-2 * Real.pi / ω) := by
  have h4 := nov4_exact hOrb
  have hrem := nov4_remainder_bounds hA ha hb hOrb
  have hrt_pos : 0 < Real.sqrt (4 + ω ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos (a - phaseShift ω) =
      μ / grazingMu A ω -
        Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) * Real.sqrt (4 + ω ^ 2) / A := by
    rw [grazingMu_eq_two_mul_div_sqrt]
    have h1 : (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a - phaseShift ω) =
        μ / 2 - Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) := by linarith
    have h2 := congrArg (· * Real.sqrt (4 + ω ^ 2)) h1
    field_simp [hA.ne', hrt_pos.ne'] at h2 ⊢
    linarith
  refine ⟨hcos, ?_⟩
  rw [hcos, sub_sub_cancel_left, abs_neg,
    abs_of_pos (div_pos (mul_pos hrem.1 hrt_pos) hA)]
  rw [div_le_iff₀ hA]
  calc Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) * Real.sqrt (4 + ω ^ 2)
      ≤ (A * Real.exp (-2 * Real.pi / ω)) * Real.sqrt (4 + ω ^ 2) :=
        mul_le_mul_of_nonneg_right hrem.2 hrt_pos.le
    _ = Real.sqrt (4 + ω ^ 2) * Real.exp (-2 * Real.pi / ω) * A := by ring

/-! ### 3. Small-Frequency Identities (`\label{nov5}`, `\label{nov7}`–`\label{nov9}`) -/

/-- Exact sum and difference identities for `Cp` obtained by adding and subtracting the two
compatibility equations at `a / ω`. -/
theorem nov5_Cp_identities {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    let R := Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω)
    Cp = -(2 * A * ω * Real.sin a) / (4 + ω ^ 2) - R ∧
      Cp = (4 * A * Real.cos a) / (4 + ω ^ 2) - μ + R := by
  intro R
  have hω : ω ≠ 0 := (isPhysicalSignChangingOrbit_iff.mp hOrb).1.ne'
  have hsys := (isPhysicalSignChangingOrbit_algebraic_system hOrb).2.1
  have h1 : μ / 2 + Cp + (A / (4 + ω ^ 2)) * (ω * Real.sin a - 2 * Real.cos a) = 0 := by
    have := hsys.1
    rw [Qplus_apply, mul_div_cancel₀ a hω] at this
    exact this
  have h4 : -μ / 2 + R + (A / (4 + ω ^ 2)) * (ω * Real.sin a + 2 * Real.cos a) = 0 := by
    have := hsys.2.2.2
    rw [Qminus_apply, mul_div_cancel₀ a hω] at this
    exact this
  have hden : 4 + ω ^ 2 ≠ 0 := by positivity
  constructor <;> (field_simp [hden] at h1 h4 ⊢; linarith)

/-- Leading-order sufficient condition for `C⁺ < 0`: whenever `0 < A` and `A < (1 + ω² / 4) μ`,
the leading-order amplitude `4 A cos(a) / (4 + ω²) - μ` is strictly negative for all `a`. -/
theorem nov7_leading_Cp_neg {μ A ω : ℝ} (hA : 0 < A) (hμ : A < (1 + ω ^ 2 / 4) * μ) (a : ℝ) :
    (4 * A * Real.cos a) / (4 + ω ^ 2) - μ < 0 := by
  have hden : 0 < 4 + ω ^ 2 := by positivity
  have hcos : 4 * A * Real.cos a ≤ 4 * A := by
    nlinarith [Real.cos_le_one a]
  have hlt : 4 * A < (4 + ω ^ 2) * μ := by linarith
  have hdiv : (4 * A * Real.cos a) / (4 + ω ^ 2) < μ := by
    rw [div_lt_iff₀ hden]
    linarith
  linarith

/-- For the exact physical system, every `IsPhysicalSignChangingOrbit` with `0 < A` automatically
satisfies both the sufficient condition `A < (1 + ω² / 4) μ` and `Cp < 0`. -/
theorem nov7_of_isPhysicalSignChangingOrbit {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hA : 0 < A) (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    A < (1 + ω ^ 2 / 4) * μ ∧ Cp < 0 := by
  have hω : 0 < ω := (isPhysicalSignChangingOrbit_iff.mp hOrb).1
  have hcf_le : cyclicFoldMu A ω ≤ μ :=
    (cyclicFoldMu_le_and_lt_grazingMu_of_isPhysicalSignChangingOrbit hA hOrb).1
  have hgt : A / (1 + ω ^ 2 / 4) < cyclicFoldMu A ω :=
    cyclicFoldMu_gt_small_omega_approx hA hω
  have hden : 0 < 1 + ω ^ 2 / 4 := by positivity
  have hlt : A < (1 + ω ^ 2 / 4) * μ := by
    have := (div_lt_iff₀ hden).mp (hgt.trans_le hcf_le)
    linarith
  exact ⟨hlt, (isPhysicalSignChangingOrbit_algebraic_system hOrb).2.2.2.1⟩

/-- Leading-order cosine compatibility equation in the scaled variable `b - a = ω Δ`. -/
theorem nov88_leading_cos_equation {μ A ω a Cp Δ : ℝ} (hA : A ≠ 0)
    (h4 : -μ / 2 + (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a - phaseShift ω) = 0)
    (hCp : Cp = -(2 * A * ω * Real.sin a) / (4 + ω ^ 2))
    (h8 : μ / 2 + Cp * Real.exp (2 * Δ) -
      (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a + phaseShift ω + ω * Δ) = 0) :
    Real.cos (a - phaseShift ω) =
      Real.cos (a + phaseShift ω + ω * Δ) +
        2 * ω * Real.sin a * Real.exp (2 * Δ) / Real.sqrt (ω ^ 2 + 4) := by
  have hpos : 0 < 4 + ω ^ 2 := by positivity
  have hrt_ne : Real.sqrt (4 + ω ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : Real.sqrt (4 + ω ^ 2) ^ 2 = 4 + ω ^ 2 := Real.sq_sqrt hpos.le
  have hcomm : Real.sqrt (ω ^ 2 + 4) = Real.sqrt (4 + ω ^ 2) := by rw [add_comm]
  rw [hcomm]
  rw [hCp, neg_div] at h8
  have hsum : (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a - phaseShift ω) -
      (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a + phaseShift ω + ω * Δ) -
      (2 * A * ω * Real.sin a / (4 + ω ^ 2)) * Real.exp (2 * Δ) = 0 := by
    linarith
  have hscaled := congrArg (· * (Real.sqrt (4 + ω ^ 2) / A)) hsum
  rw [zero_mul] at hscaled
  have hmul_eq :
      ((A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a - phaseShift ω) -
          (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (a + phaseShift ω + ω * Δ) -
          (2 * A * ω * Real.sin a / (4 + ω ^ 2)) * Real.exp (2 * Δ)) *
        (Real.sqrt (4 + ω ^ 2) / A) =
      Real.cos (a - phaseShift ω) - Real.cos (a + phaseShift ω + ω * Δ) -
        2 * ω * Real.sin a * Real.exp (2 * Δ) / Real.sqrt (4 + ω ^ 2) := by
    set r := Real.sqrt (4 + ω ^ 2)
    rw [← hsq]
    field_simp [hA, hrt_ne]
  rw [hmul_eq] at hscaled
  linarith

/-- Strict inequality `1 + Δ < exp(2 Δ)` for all `Δ > 0`, ruling out positive solutions of
`1 + Δ = exp(2 Δ)`. -/
theorem no_pos_sol_one_add_eq_exp_two_mul {Δ : ℝ} (hΔ : 0 < Δ) :
    1 + Δ < Real.exp (2 * Δ) := by
  linarith [Real.add_one_le_exp (2 * Δ)]

/-- The leading `O(ω)` balance forces `sin(a) = 0` whenever `Δ > 0`. -/
theorem sin_eq_zero_of_leading_order_omega {Δ a : ℝ} (hΔ : 0 < Δ)
    (heq : Real.sin a / 2 =
      -Real.sin a * (1 / 2 + Δ) + Real.sin a * Real.exp (2 * Δ)) :
    Real.sin a = 0 := by
  have hpos : 0 < Real.exp (2 * Δ) - 1 - Δ := by
    linarith [no_pos_sol_one_add_eq_exp_two_mul hΔ]
  have hprod : (Real.exp (2 * Δ) - 1 - Δ) * Real.sin a = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left hpos.ne'

/-- Small-frequency crossing-angle coefficient `a₁(Δ) = (Δ² + Δ) / (2 (exp(2 Δ) - 1 - Δ))`. -/
noncomputable def smallOmegaCoeff (Δ : ℝ) : ℝ :=
  (Δ ^ 2 + Δ) / (2 * (Real.exp (2 * Δ) - 1 - Δ))

theorem smallOmegaCoeff_def :
    smallOmegaCoeff = fun Δ ↦ (Δ ^ 2 + Δ) / (2 * (Real.exp (2 * Δ) - 1 - Δ)) := by rfl

@[simp, grind =]
theorem smallOmegaCoeff_apply (Δ : ℝ) :
    smallOmegaCoeff Δ = (Δ ^ 2 + Δ) / (2 * (Real.exp (2 * Δ) - 1 - Δ)) := by rfl

/-- Strict positivity `0 < smallOmegaCoeff Δ` for all `Δ > 0`. -/
theorem smallOmegaCoeff_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < smallOmegaCoeff Δ := by
  rw [smallOmegaCoeff_apply]
  have hden : 0 < Real.exp (2 * Δ) - 1 - Δ := by
    linarith [no_pos_sol_one_add_eq_exp_two_mul hΔ]
  exact div_pos (by positivity) (by positivity)

/-- Small-frequency leading-order residual after substituting `a = ω a₁` and `φ ≈ ω / 2`. -/
noncomputable def smallOmegaResidual (Δ a₁ ω : ℝ) : ℝ :=
  Real.cos (ω * (a₁ - 1 / 2)) - Real.cos (ω * (a₁ + 1 / 2 + Δ)) -
    2 * ω * Real.sin (ω * a₁) * Real.exp (2 * Δ) / Real.sqrt (ω ^ 2 + 4)

theorem smallOmegaResidual_def (Δ a₁ : ℝ) :
    smallOmegaResidual Δ a₁ = fun ω ↦
      Real.cos (ω * (a₁ - 1 / 2)) - Real.cos (ω * (a₁ + 1 / 2 + Δ)) -
        2 * ω * Real.sin (ω * a₁) * Real.exp (2 * Δ) / Real.sqrt (ω ^ 2 + 4) := by rfl

@[simp, grind =]
theorem smallOmegaResidual_apply (Δ a₁ ω : ℝ) :
    smallOmegaResidual Δ a₁ ω =
      Real.cos (ω * (a₁ - 1 / 2)) - Real.cos (ω * (a₁ + 1 / 2 + Δ)) -
        2 * ω * Real.sin (ω * a₁) * Real.exp (2 * Δ) / Real.sqrt (ω ^ 2 + 4) := by rfl

private lemma sin_taylor_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.sin u ∧
      0 ≤ Real.cos u - (1 - u ^ 2 / 2) ∧
      0 ≤ Real.sin u - (u - u ^ 3 / 6) ∧
      0 ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u := by
  have h1 : ∀ r ∈ Icc 0 u, 0 ≤ r - Real.sin r :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ r - Real.sin r) (f' := fun r ↦ 1 - Real.cos r)
      hu (by simp) (fun r _ ↦ (hasDerivAt_id r).sub (Real.hasDerivAt_sin r))
      (fun r _ ↦ by linarith [Real.cos_le_one r])
  have h2 : ∀ r ∈ Icc 0 u, 0 ≤ Real.cos r - (1 - r ^ 2 / 2) :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ Real.cos r - (1 - r ^ 2 / 2))
      (f' := fun r ↦ r - Real.sin r) hu (by simp)
      (fun r _ ↦ ((Real.hasDerivAt_cos r).sub
        ((hasDerivAt_const r 1).sub ((hasDerivAt_pow 2 r).div_const 2))).congr_deriv
        (by norm_num; ring))
      (fun r hr ↦ h1 r hr)
  have h3 : ∀ r ∈ Icc 0 u, 0 ≤ Real.sin r - (r - r ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ Real.sin r - (r - r ^ 3 / 6))
      (f' := fun r ↦ Real.cos r - (1 - r ^ 2 / 2)) hu (by simp)
      (fun r _ ↦ ((Real.hasDerivAt_sin r).sub
        ((hasDerivAt_id r).sub ((hasDerivAt_pow 3 r).div_const 6))).congr_deriv
        (by norm_num; ring))
      (fun r hr ↦ h2 r hr)
  have h4 : ∀ r ∈ Icc 0 u, 0 ≤ 1 - r ^ 2 / 2 + r ^ 4 / 24 - Real.cos r :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ 1 - r ^ 2 / 2 + r ^ 4 / 24 - Real.cos r)
      (f' := fun r ↦ Real.sin r - (r - r ^ 3 / 6)) hu (by simp)
      (fun r _ ↦ ((((hasDerivAt_const r 1).sub ((hasDerivAt_pow 2 r).div_const 2)).add
        ((hasDerivAt_pow 4 r).div_const 24)).sub (Real.hasDerivAt_cos r)).congr_deriv
        (by norm_num; ring))
      (fun r hr ↦ h3 r hr)
  exact ⟨h1 u ⟨hu, le_rfl⟩, h2 u ⟨hu, le_rfl⟩, h3 u ⟨hu, le_rfl⟩, h4 u ⟨hu, le_rfl⟩⟩

private lemma abs_cos_sub_quad_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  have h := sin_taylor_nonneg (abs_nonneg x)
  rw [Real.cos_abs, sq_abs, show |x| ^ 4 = x ^ 4 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h
  exact abs_le.mpr ⟨by linarith [h.2.1, show 0 ≤ x ^ 4 / 24 by positivity], by linarith [h.2.2.2]⟩

private lemma abs_sin_sub_id_le (x : ℝ) :
    |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · have h := sin_taylor_nonneg hx
    rw [abs_of_nonneg hx]
    exact abs_le.mpr ⟨by linarith [h.2.2.1], by linarith [h.1, show 0 ≤ x ^ 3 / 6 by positivity]⟩
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have h := sin_taylor_nonneg hnx
    rw [abs_of_nonpos hx]
    rw [Real.sin_neg] at h
    exact abs_le.mpr
      ⟨by linarith [h.1, show 0 ≤ (-x) ^ 3 / 6 by positivity], by linarith [h.2.2.1]⟩

private lemma abs_inv_sqrt_sub_half_le (ω : ℝ) :
    |1 / Real.sqrt (ω ^ 2 + 4) - 1 / 2| ≤ ω ^ 2 / 16 := by
  have hpos : 0 < ω ^ 2 + 4 := by positivity
  have hrt_ge : (2 : ℝ) ≤ Real.sqrt (ω ^ 2 + 4) := by
    rw [add_comm]; exact two_le_sqrt_four_add_sq ω
  have hrt_pos : 0 < Real.sqrt (ω ^ 2 + 4) := by linarith
  have hdiff : 1 / 2 - 1 / Real.sqrt (ω ^ 2 + 4) =
      ω ^ 2 / (2 * Real.sqrt (ω ^ 2 + 4) * (Real.sqrt (ω ^ 2 + 4) + 2)) := by
    have hsum : Real.sqrt (ω ^ 2 + 4) + 2 ≠ 0 := by linarith
    field_simp [hrt_pos.ne', hsum]
    have hsq : Real.sqrt (ω ^ 2 + 4) ^ 2 = ω ^ 2 + 4 := Real.sq_sqrt hpos.le
    nlinarith
  rw [abs_sub_comm, hdiff, abs_of_nonneg (by positivity)]
  have hden : (16 : ℝ) ≤ 2 * Real.sqrt (ω ^ 2 + 4) * (Real.sqrt (ω ^ 2 + 4) + 2) := by
    nlinarith
  exact div_le_div_of_nonneg_left (sq_nonneg ω) (by norm_num) hden

/-- Quadratic small-frequency expansion of `smallOmegaResidual Δ a₁` as `ω → 0⁺`. -/
theorem smallOmega_residual_expansion {Δ : ℝ} (a₁ : ℝ) :
    (fun ω ↦ smallOmegaResidual Δ a₁ ω -
      (Δ ^ 2 + Δ - 2 * a₁ * (Real.exp (2 * Δ) - 1 - Δ)) * ω ^ 2 / 2) =O[𝓝[>] 0]
      fun ω ↦ ω ^ 3 := by
  let c₁ : ℝ := a₁ - 1 / 2
  let c₂ : ℝ := a₁ + 1 / 2 + Δ
  let M : ℝ := c₁ ^ 4 / 24 + c₂ ^ 4 / 24 +
    Real.exp (2 * Δ) * (|a₁| ^ 3 / 6 + |a₁| / 8)
  refine IsBigO.of_bound M ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ω hω
  have hω_pos : 0 < ω := hω.1
  have hω_le : ω ≤ 1 := hω.2.le
  have hω4_le : ω ^ 4 ≤ ω ^ 3 := by
    have h3 : 0 ≤ ω ^ 3 := pow_nonneg hω_pos.le 3
    calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ ≤ ω ^ 3 * 1 := mul_le_mul_of_nonneg_left hω_le h3
      _ = ω ^ 3 := mul_one _
  have hrt_ge : (2 : ℝ) ≤ Real.sqrt (ω ^ 2 + 4) := by
    rw [add_comm]; exact two_le_sqrt_four_add_sq ω
  have hrt_pos : 0 < Real.sqrt (ω ^ 2 + 4) := by linarith
  have halg :
      smallOmegaResidual Δ a₁ ω -
        (Δ ^ 2 + Δ - 2 * a₁ * (Real.exp (2 * Δ) - 1 - Δ)) * ω ^ 2 / 2 =
      (Real.cos (ω * c₁) - (1 - (ω * c₁) ^ 2 / 2)) -
        (Real.cos (ω * c₂) - (1 - (ω * c₂) ^ 2 / 2)) -
        2 * Real.exp (2 * Δ) *
          (ω * (Real.sin (ω * a₁) - ω * a₁) / Real.sqrt (ω ^ 2 + 4) +
            ω ^ 2 * a₁ * (1 / Real.sqrt (ω ^ 2 + 4) - 1 / 2)) := by
    rw [smallOmegaResidual_apply]
    dsimp only [c₁, c₂]
    field_simp [hrt_pos.ne']
    ring
  rw [halg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hω_pos 3)]
  have hb1 : |Real.cos (ω * c₁) - (1 - (ω * c₁) ^ 2 / 2)| ≤ c₁ ^ 4 / 24 * ω ^ 3 := by
    calc |Real.cos (ω * c₁) - (1 - (ω * c₁) ^ 2 / 2)|
        ≤ (ω * c₁) ^ 4 / 24 := abs_cos_sub_quad_le (ω * c₁)
      _ = c₁ ^ 4 / 24 * ω ^ 4 := by ring
      _ ≤ c₁ ^ 4 / 24 * ω ^ 3 := mul_le_mul_of_nonneg_left hω4_le (by positivity)
  have hb2 : |Real.cos (ω * c₂) - (1 - (ω * c₂) ^ 2 / 2)| ≤ c₂ ^ 4 / 24 * ω ^ 3 := by
    calc |Real.cos (ω * c₂) - (1 - (ω * c₂) ^ 2 / 2)|
        ≤ (ω * c₂) ^ 4 / 24 := abs_cos_sub_quad_le (ω * c₂)
      _ = c₂ ^ 4 / 24 * ω ^ 4 := by ring
      _ ≤ c₂ ^ 4 / 24 * ω ^ 3 := mul_le_mul_of_nonneg_left hω4_le (by positivity)
  have hb3 : |ω * (Real.sin (ω * a₁) - ω * a₁) / Real.sqrt (ω ^ 2 + 4)| ≤
      |a₁| ^ 3 / 12 * ω ^ 3 := by
    rw [abs_div, abs_mul, abs_of_pos hω_pos, abs_of_pos hrt_pos]
    have hsin := abs_sin_sub_id_le (ω * a₁)
    rw [abs_mul, abs_of_pos hω_pos, mul_pow] at hsin
    have hnum : ω * |Real.sin (ω * a₁) - ω * a₁| ≤ |a₁| ^ 3 / 6 * ω ^ 4 := by
      calc ω * |Real.sin (ω * a₁) - ω * a₁|
          ≤ ω * (ω ^ 3 * |a₁| ^ 3 / 6) := mul_le_mul_of_nonneg_left hsin hω_pos.le
        _ = |a₁| ^ 3 / 6 * ω ^ 4 := by ring
    calc ω * |Real.sin (ω * a₁) - ω * a₁| / Real.sqrt (ω ^ 2 + 4)
        ≤ (|a₁| ^ 3 / 6 * ω ^ 4) / 2 :=
          div_le_div₀ (by positivity) hnum two_pos hrt_ge
      _ = |a₁| ^ 3 / 12 * ω ^ 4 := by ring
      _ ≤ |a₁| ^ 3 / 12 * ω ^ 3 := mul_le_mul_of_nonneg_left hω4_le (by positivity)
  have hb4 : |ω ^ 2 * a₁ * (1 / Real.sqrt (ω ^ 2 + 4) - 1 / 2)| ≤
      |a₁| / 16 * ω ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hω_pos 2)]
    calc ω ^ 2 * |a₁| * |1 / Real.sqrt (ω ^ 2 + 4) - 1 / 2|
        ≤ ω ^ 2 * |a₁| * (ω ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left (abs_inv_sqrt_sub_half_le ω) (by positivity)
      _ = |a₁| / 16 * ω ^ 4 := by ring
      _ ≤ |a₁| / 16 * ω ^ 3 := mul_le_mul_of_nonneg_left hω4_le (by positivity)
  have hb34 :
      |2 * Real.exp (2 * Δ) *
        (ω * (Real.sin (ω * a₁) - ω * a₁) / Real.sqrt (ω ^ 2 + 4) +
          ω ^ 2 * a₁ * (1 / Real.sqrt (ω ^ 2 + 4) - 1 / 2))| ≤
      Real.exp (2 * Δ) * (|a₁| ^ 3 / 6 + |a₁| / 8) * ω ^ 3 := by
    rw [abs_mul, abs_of_pos (mul_pos two_pos (Real.exp_pos (2 * Δ)))]
    have htri := (abs_add_le _ _).trans (add_le_add hb3 hb4)
    have hmul := mul_le_mul_of_nonneg_left htri (mul_pos two_pos (Real.exp_pos (2 * Δ))).le
    linarith
  have htri_all := (abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hb1 hb2)) hb34)
  dsimp only [M]
  linarith

/-- For every fixed `Δ > 0`, the small-frequency residual vanishes to order `O(ω³)` as `ω → 0⁺`
if and only if `a₁ = smallOmegaCoeff Δ`. -/
theorem smallOmega_residual_isBigO_pow_three {Δ : ℝ} (hΔ : 0 < Δ) (a₁ : ℝ) :
    (smallOmegaResidual Δ a₁ =O[𝓝[>] 0] fun ω ↦ ω ^ 3) ↔ a₁ = smallOmegaCoeff Δ := by
  have hden_pos : 0 < Real.exp (2 * Δ) - 1 - Δ := by
    linarith [no_pos_sol_one_add_eq_exp_two_mul hΔ]
  let c : ℝ := (Δ ^ 2 + Δ - 2 * a₁ * (Real.exp (2 * Δ) - 1 - Δ)) / 2
  have hexp : (fun ω ↦ smallOmegaResidual Δ a₁ ω - c * ω ^ 2) =O[𝓝[>] 0] fun ω ↦ ω ^ 3 := by
    simpa only [c, div_mul_eq_mul_div] using smallOmega_residual_expansion (Δ := Δ) a₁
  constructor
  · intro hO
    have hcO : (fun ω : ℝ ↦ c * ω ^ 2) =O[𝓝[>] 0] fun ω ↦ ω ^ 3 := by
      have heq : (fun ω : ℝ ↦ c * ω ^ 2) =
          (fun ω ↦ smallOmegaResidual Δ a₁ ω) -
            fun ω ↦ smallOmegaResidual Δ a₁ ω - c * ω ^ 2 := by
        ext ω; simp
      rw [heq]
      exact hO.sub hexp
    have hc0 : c = 0 := by
      by_contra hne
      obtain ⟨C, hC⟩ := hcO.bound
      have hev : ∀ᶠ ω in 𝓝[>] (0 : ℝ), ω ∈ Ioo 0 (|c| / (|C| + 1)) :=
        Ioo_mem_nhdsGT (div_pos (abs_pos.mpr hne) (by linarith [abs_nonneg C]))
      obtain ⟨ω, hω_mem, hω_bd⟩ := (hev.and hC).frequently.exists
      have hω_pos : 0 < ω := hω_mem.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hω_pos 2),
        abs_of_pos (pow_pos hω_pos 3)] at hω_bd
      have hdiv : |c| ≤ C * ω := by
        have hpos2 : 0 < ω ^ 2 := pow_pos hω_pos 2
        nlinarith [show C * ω ^ 3 = (C * ω) * ω ^ 2 by ring]
      have hlt : C * ω < |c| := by
        have hleC : C ≤ |C| := le_abs_self C
        have h1 : C * ω ≤ (|C| + 1) * ω := by nlinarith
        have h2 : (|C| + 1) * ω < |c| := by
          have := (lt_div_iff₀ (by linarith [abs_nonneg C] : 0 < |C| + 1)).mp hω_mem.2
          linarith
        linarith
      linarith
    dsimp only [c] at hc0
    rw [smallOmegaCoeff_apply]
    have h2 : 2 * (Real.exp (2 * Δ) - 1 - Δ) ≠ 0 := by positivity
    rw [eq_div_iff h2]
    linarith
  · rintro rfl
    have hc0 : c = 0 := by
      dsimp only [c]
      rw [smallOmegaCoeff_apply]
      have h2 : 2 * (Real.exp (2 * Δ) - 1 - Δ) ≠ 0 := by positivity
      have hcancel :
          2 * ((Δ ^ 2 + Δ) / (2 * (Real.exp (2 * Δ) - 1 - Δ))) *
            (Real.exp (2 * Δ) - 1 - Δ) = Δ ^ 2 + Δ := by
        calc 2 * ((Δ ^ 2 + Δ) / (2 * (Real.exp (2 * Δ) - 1 - Δ))) *
              (Real.exp (2 * Δ) - 1 - Δ)
            = (Δ ^ 2 + Δ) / (2 * (Real.exp (2 * Δ) - 1 - Δ)) *
                (2 * (Real.exp (2 * Δ) - 1 - Δ)) := by ring
          _ = Δ ^ 2 + Δ := div_mul_cancel₀ _ h2
      linarith
    simpa only [hc0, zero_mul, sub_zero] using hexp

/-- Large-`Δ` exponential decay equivalence
`smallOmegaCoeff ~[atTop] fun Δ ↦ Δ² * exp(-2 Δ) / 2`. -/
theorem smallOmegaCoeff_isEquivalent_atTop :
    smallOmegaCoeff ~[atTop] fun Δ ↦ Δ ^ 2 * Real.exp (-2 * Δ) / 2 := by
  rw [isEquivalent_iff_tendsto_one]
  · have hev : (fun Δ : ℝ ↦ smallOmegaCoeff Δ / (Δ ^ 2 * Real.exp (-2 * Δ) / 2)) =ᶠ[atTop]
        fun Δ ↦ (1 + 1 / Δ) / (1 - (1 + Δ) * Real.exp (-2 * Δ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δ hΔ
      have hden_pos : 0 < Real.exp (2 * Δ) - 1 - Δ := by
        linarith [no_pos_sol_one_add_eq_exp_two_mul hΔ]
      have hexp_pos : 0 < Real.exp (-2 * Δ) := Real.exp_pos _
      have hexp_mul : Real.exp (2 * Δ) * Real.exp (-2 * Δ) = 1 := by
        rw [← Real.exp_add, show 2 * Δ + -2 * Δ = 0 by ring, Real.exp_zero]
      have hden_eq : (Real.exp (2 * Δ) - 1 - Δ) * Real.exp (-2 * Δ) =
          1 - (1 + Δ) * Real.exp (-2 * Δ) := by
        linear_combination hexp_mul
      have hden2 : 1 - (1 + Δ) * Real.exp (-2 * Δ) ≠ 0 := by
        rw [← hden_eq]
        exact (mul_pos hden_pos hexp_pos).ne'
      have h2den : 2 * (Real.exp (2 * Δ) - 1 - Δ) ≠ 0 := by positivity
      have hright : Δ ^ 2 * Real.exp (-2 * Δ) / 2 ≠ 0 :=
        (div_pos (mul_pos (pow_pos hΔ 2) hexp_pos) two_pos).ne'
      rw [smallOmegaCoeff_apply, div_eq_div_iff hright hden2]
      rw [← hden_eq]
      have h1 : (Δ ^ 2 + Δ) / (2 * (Real.exp (2 * Δ) - 1 - Δ)) *
          ((Real.exp (2 * Δ) - 1 - Δ) * Real.exp (-2 * Δ)) =
          (Δ ^ 2 + Δ) * Real.exp (-2 * Δ) / 2 := by
        set d := Real.exp (2 * Δ) - 1 - Δ
        have hd : d ≠ 0 := hden_pos.ne'
        field_simp [hd]
      have h2 : (1 + 1 / Δ) * (Δ ^ 2 * Real.exp (-2 * Δ) / 2) =
          (Δ ^ 2 + Δ) * Real.exp (-2 * Δ) / 2 := by
        field_simp [hΔ.ne']
      rw [h1, h2]
    refine (tendsto_congr' hev).mpr ?_
    have ht_inv : Tendsto (fun Δ : ℝ ↦ 1 / Δ) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.congr fun Δ ↦ (one_div Δ).symm
    have ht_num : Tendsto (fun Δ : ℝ ↦ 1 + 1 / Δ) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add ht_inv
    have h2top : Tendsto (fun Δ : ℝ ↦ 2 * Δ) atTop atTop :=
      Tendsto.const_mul_atTop two_pos tendsto_id
    have ht_e0 : Tendsto (fun Δ : ℝ ↦ Real.exp (-2 * Δ)) atTop (𝓝 0) := by
      simpa only [pow_zero, one_mul, Function.comp_def, neg_mul] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h2top
    have ht_e1 : Tendsto (fun Δ : ℝ ↦ Δ * Real.exp (-2 * Δ)) atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h2top).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at h
      refine h.congr fun Δ ↦ ?_
      simp only [Function.comp_def, pow_one, neg_mul]
      ring
    have ht_prod : Tendsto (fun Δ : ℝ ↦ (1 + Δ) * Real.exp (-2 * Δ)) atTop (𝓝 (0 + 0)) :=
      (ht_e0.add ht_e1).congr fun Δ ↦ by ring
    have ht_den : Tendsto (fun Δ : ℝ ↦ 1 - (1 + Δ) * Real.exp (-2 * Δ)) atTop (𝓝 (1 - 0)) := by
      simpa only [add_zero] using tendsto_const_nhds.sub ht_prod
    have hdiv := ht_num.div ht_den (by norm_num)
    rw [add_zero, sub_zero, div_one] at hdiv
    exact hdiv
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δ hΔ
    exact (div_pos (mul_pos (pow_pos hΔ 2) (Real.exp_pos _)) two_pos).ne'

/-- Exact two-sided small-frequency enclosure `0 < A / cyclicFoldMu A ω - 1 < ω² / 4` for all
`0 < A` and `0 < ω`. -/
theorem div_cyclicFoldMu_sub_one_bounds {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    0 < A / cyclicFoldMu A ω - 1 ∧ A / cyclicFoldMu A ω - 1 < ω ^ 2 / 4 := by
  have hcf_pos : 0 < cyclicFoldMu A ω := cyclicFoldMu_pos hA hω.ne'
  have hcf_lt_A : cyclicFoldMu A ω < A := cyclicFoldMu_lt_self hA hω.ne'
  have hcf_gt : A / (1 + ω ^ 2 / 4) < cyclicFoldMu A ω :=
    cyclicFoldMu_gt_small_omega_approx hA hω
  constructor
  · have h1 : 1 < A / cyclicFoldMu A ω := (one_lt_div hcf_pos).mpr hcf_lt_A
    linarith
  · have h2 : A / cyclicFoldMu A ω < 1 + ω ^ 2 / 4 := by
      rw [div_lt_iff₀ hcf_pos]
      have hden : 0 < 1 + ω ^ 2 / 4 := by positivity
      have := (div_lt_iff₀ hden).mp hcf_gt
      linarith
    linarith

/-- Quasi-steady quadratic error bound `A / cyclicFoldMu A ω - 1 = O(ω²)` as `ω → 0⁺`. -/
theorem div_cyclicFoldMu_sub_one_isBigO {A : ℝ} (hA : 0 < A) :
    (fun ω ↦ A / cyclicFoldMu A ω - 1) =O[𝓝[>] 0] fun ω ↦ ω ^ 2 := by
  refine IsBigO.of_bound (1 / 4) ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hω_pos : 0 < ω := mem_Ioi.mp hω
  obtain ⟨hlo, hhi⟩ := div_cyclicFoldMu_sub_one_bounds hA hω_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlo, abs_of_pos (pow_pos hω_pos 2)]
  linarith

/-- Quasi-steady small-frequency limit `A / cyclicFoldMu A ω → 1` as `ω → 0⁺`. -/
theorem tendsto_div_cyclicFoldMu_nhdsGT_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (fun ω ↦ A / cyclicFoldMu A ω) (𝓝[>] 0) (𝓝 1) := by
  have hsub : Tendsto (fun ω ↦ A / cyclicFoldMu A ω - 1) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ω : ℝ ↦ ω ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ω : ℝ ↦ ω ^ 2) := continuous_pow 2
      have ht : Tendsto (fun ω : ℝ ↦ ω ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
        hc.continuousAt.tendsto
      rw [zero_pow (by norm_num)] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    exact (div_cyclicFoldMu_sub_one_isBigO hA).trans_tendsto h0
  simpa only [sub_add_cancel, zero_add] using hsub.add_const (1 : ℝ)

/-! ### 4. Appendix C Numerical Table Bounds (`A = 1`) -/

private lemma grazingMu_one_bounds_of_sq {ω lo hi : ℝ} (hhi_pos : 0 < hi)
    (hlo : lo ^ 2 * (4 + ω ^ 2) < 4) (hhi : 4 < hi ^ 2 * (4 + ω ^ 2)) :
    lo < grazingMu 1 ω ∧ grazingMu 1 ω < hi := by
  rw [grazingMu_eq_two_mul_div_sqrt, mul_one]
  have hpos : 0 < 4 + ω ^ 2 := by positivity
  have hrt_pos : 0 < Real.sqrt (4 + ω ^ 2) := Real.sqrt_pos.mpr hpos
  constructor
  · rw [lt_div_iff₀ hrt_pos]
    have hsq : (lo * Real.sqrt (4 + ω ^ 2)) ^ 2 < 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
      linarith
    nlinarith
  · rw [div_lt_iff₀ hrt_pos]
    have hsq : 2 ^ 2 < (hi * Real.sqrt (4 + ω ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
      linarith
    nlinarith [mul_pos hhi_pos hrt_pos]

private lemma cyclicFoldMu_one_eq_exp {ω : ℝ} (hω : 0 < ω) :
    cyclicFoldMu 1 ω =
      (4 / (4 + ω ^ 2)) * (Real.exp (2 * Real.pi / ω) + 1) /
        (Real.exp (2 * Real.pi / ω) - 1) := by
  rw [cyclicFoldMu_eq one_pos hω, mul_one]
  set u := Real.pi / ω
  have hu : 0 < u := div_pos Real.pi_pos hω
  have h2u : 2 * u = 2 * Real.pi / ω := by dsimp only [u]; ring
  rw [Real.cosh_eq, Real.sinh_eq]
  have he1 : Real.exp u + Real.exp (-u) = Real.exp (-u) * (Real.exp (2 * u) + 1) := by
    rw [mul_add, mul_one, ← Real.exp_add, show -u + 2 * u = u by ring]
  have he2 : Real.exp u - Real.exp (-u) = Real.exp (-u) * (Real.exp (2 * u) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show -u + 2 * u = u by ring]
  rw [he1, he2, h2u]
  have hpos : 0 < 4 + ω ^ 2 := by positivity
  have hne : Real.exp (-u) ≠ 0 := Real.exp_ne_zero _
  have hgt : 1 < Real.exp (2 * Real.pi / ω) :=
    Real.one_lt_exp_iff.mpr (div_pos (by linarith [Real.pi_pos]) hω)
  have hsub : Real.exp (2 * Real.pi / ω) - 1 ≠ 0 := by linarith
  field_simp [hpos.ne', hne, hsub]

private lemma cyclicFoldMu_one_bounds_of_exp {ω Elo Ehi lo hi : ℝ}
    (hω : 0 < ω) (hElo_gt : 1 < Elo)
    (hElo : Elo ≤ Real.exp (2 * Real.pi / ω)) (hEhi : Real.exp (2 * Real.pi / ω) ≤ Ehi)
    (hlo : lo * ((4 + ω ^ 2) * (Ehi - 1)) < 4 * (Ehi + 1))
    (hhi : 4 * (Elo + 1) < hi * ((4 + ω ^ 2) * (Elo - 1))) :
    lo < cyclicFoldMu 1 ω ∧ cyclicFoldMu 1 ω < hi := by
  rw [cyclicFoldMu_one_eq_exp hω]
  set E := Real.exp (2 * Real.pi / ω)
  have hE_gt : 1 < E := lt_of_lt_of_le hElo_gt hElo
  have hEhi_gt : 1 < Ehi := lt_of_lt_of_le hE_gt hEhi
  have h4 : 0 < 4 + ω ^ 2 := by positivity
  have hfrac_hi : (Ehi + 1) / (Ehi - 1) ≤ (E + 1) / (E - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hfrac_lo : (E + 1) / (E - 1) ≤ (Elo + 1) / (Elo - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlo' : lo < (4 / (4 + ω ^ 2)) * (Ehi + 1) / (Ehi - 1) := by
    rw [div_mul_eq_mul_div, div_div, lt_div_iff₀ (mul_pos h4 (by linarith))]
    linarith
  have hhi' : (4 / (4 + ω ^ 2)) * (Elo + 1) / (Elo - 1) < hi := by
    rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (mul_pos h4 (by linarith))]
    linarith
  have hmono1 : (4 / (4 + ω ^ 2)) * ((Ehi + 1) / (Ehi - 1)) ≤
      (4 / (4 + ω ^ 2)) * ((E + 1) / (E - 1)) :=
    mul_le_mul_of_nonneg_left hfrac_hi (by positivity)
  have hmono2 : (4 / (4 + ω ^ 2)) * ((E + 1) / (E - 1)) ≤
      (4 / (4 + ω ^ 2)) * ((Elo + 1) / (Elo - 1)) :=
    mul_le_mul_of_nonneg_left hfrac_lo (by positivity)
  constructor
  · exact hlo'.trans_le (by simpa only [mul_div_assoc] using hmono1)
  · exact (by simpa only [mul_div_assoc] using hmono2 : _ ≤ _).trans_lt hhi'

private lemma cyclicFoldMu_one_bounds_large_exp {ω Elo lo hi : ℝ}
    (hω : 0 < ω) (hElo_gt : 1 < Elo) (hElo : Elo ≤ Real.exp (2 * Real.pi / ω))
    (hlo : lo * (4 + ω ^ 2) < 4)
    (hhi : 4 * (Elo + 1) < hi * ((4 + ω ^ 2) * (Elo - 1))) :
    lo < cyclicFoldMu 1 ω ∧ cyclicFoldMu 1 ω < hi := by
  have h4 : 0 < 4 + ω ^ 2 := by positivity
  have hgt : 4 / (4 + ω ^ 2) < cyclicFoldMu 1 ω := by
    have h := cyclicFoldMu_gt_small_omega_approx one_pos hω
    have heq : 1 / (1 + ω ^ 2 / 4) = 4 / (4 + ω ^ 2) := by field_simp [h4.ne']
    rwa [heq] at h
  have hlo' : lo < 4 / (4 + ω ^ 2) := (lt_div_iff₀ h4).mpr hlo
  refine ⟨hlo'.trans hgt, ?_⟩
  rw [cyclicFoldMu_one_eq_exp hω]
  set E := Real.exp (2 * Real.pi / ω)
  have hE_gt : 1 < E := lt_of_lt_of_le hElo_gt hElo
  have hfrac : (E + 1) / (E - 1) ≤ (Elo + 1) / (Elo - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hhi' : (4 / (4 + ω ^ 2)) * (Elo + 1) / (Elo - 1) < hi := by
    rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (mul_pos h4 (by linarith))]
    linarith
  have hmono : (4 / (4 + ω ^ 2)) * ((E + 1) / (E - 1)) ≤
      (4 / (4 + ω ^ 2)) * ((Elo + 1) / (Elo - 1)) :=
    mul_le_mul_of_nonneg_left hfrac (by positivity)
  exact (by simpa only [mul_div_assoc] using hmono : _ ≤ _).trans_lt hhi'

private lemma exp_ge_poly5 {r : ℝ} (hr : 0 ≤ r) :
    1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 ≤ Real.exp r := by
  have h := Real.sum_le_exp_of_nonneg hr 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, div_one, zero_add, pow_one, Nat.cast_mul] at h
  linarith

private lemma exp_le_poly6 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 240 := by
  have habs : |r| ≤ 1 := by rw [abs_of_nonneg hr0]; exact hr1
  have h := Real.exp_bound habs (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, div_one, zero_add, pow_one, Nat.cast_ofNat, Nat.cast_mul, abs_of_nonneg hr0] at h
  have hle := (abs_le.mp h).2
  have hpow6 : 0 ≤ r ^ 6 := pow_nonneg hr0 6
  linarith

private lemma exp_add_nat_bounds {k : ℕ} {x rlo rhi : ℝ}
    (hrlo0 : 0 ≤ rlo) (hrhi1 : rhi ≤ 1)
    (hxlo : (k : ℝ) + rlo ≤ x) (hxhi : x ≤ (k : ℝ) + rhi) :
    (2.7182818283 : ℝ) ^ k *
        (1 + rlo + rlo ^ 2 / 2 + rlo ^ 3 / 6 + rlo ^ 4 / 24 + rlo ^ 5 / 120) ≤ Real.exp x ∧
      Real.exp x ≤
        (2.7182818286 : ℝ) ^ k *
          (1 + rhi + rhi ^ 2 / 2 + rhi ^ 3 / 6 + rhi ^ 4 / 24 + rhi ^ 5 / 120 + rhi ^ 6 / 240) := by
  have he_lo : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  have he_hi : Real.exp 1 ≤ (2.7182818286 : ℝ) := Real.exp_one_lt_d9.le
  have hrhi0 : 0 ≤ rhi := hrlo0.trans (by linarith)
  constructor
  · calc (2.7182818283 : ℝ) ^ k *
            (1 + rlo + rlo ^ 2 / 2 + rlo ^ 3 / 6 + rlo ^ 4 / 24 + rlo ^ 5 / 120)
        ≤ Real.exp 1 ^ k * Real.exp rlo :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) he_lo k) (exp_ge_poly5 hrlo0)
            (by positivity) (by positivity)
      _ = Real.exp ((k : ℝ) + rlo) := by rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hxlo
  · calc Real.exp x
        ≤ Real.exp ((k : ℝ) + rhi) := Real.exp_le_exp.mpr hxhi
      _ = Real.exp 1 ^ k * Real.exp rhi := by rw [Real.exp_add, ← mul_one (k : ℝ), Real.exp_nat_mul]
      _ ≤ (2.7182818286 : ℝ) ^ k *
            (1 + rhi + rhi ^ 2 / 2 + rhi ^ 3 / 6 + rhi ^ 4 / 24 + rhi ^ 5 / 120 + rhi ^ 6 / 240) :=
          mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le he_hi k) (exp_le_poly6 hrhi0 hrhi1)
            (Real.exp_pos _).le (by positivity)

/-- Appendix C numerical enclosure at `ω = 20`, `A = 1`. -/
theorem appendixC_omega_20 :
    (0.0635 : ℝ) < cyclicFoldMu 1 20 ∧ cyclicFoldMu 1 20 < 0.0636 ∧
      (0.0995 : ℝ) < grazingMu 1 20 ∧ grazingMu 1 20 < 0.0996 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have ⟨hElo, hEhi⟩ := exp_add_nat_bounds (k := 0) (x := 2 * Real.pi / 20)
    (rlo := 0.31415) (rhi := 0.31416) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hcf := cyclicFoldMu_one_bounds_of_exp (ω := 20) (lo := 0.0635) (hi := 0.0636)
    (by norm_num) (by norm_num) hElo hEhi (by norm_num) (by norm_num)
  have hg := grazingMu_one_bounds_of_sq (ω := 20) (lo := 0.0995) (hi := 0.0996)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcf.1, hcf.2, hg.1, hg.2⟩

/-- Appendix C numerical enclosure at `ω = 10`, `A = 1`. -/
theorem appendixC_omega_10 :
    (0.1264 : ℝ) < cyclicFoldMu 1 10 ∧ cyclicFoldMu 1 10 < 0.1265 ∧
      (0.1961 : ℝ) < grazingMu 1 10 ∧ grazingMu 1 10 < 0.1962 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have ⟨hElo, hEhi⟩ := exp_add_nat_bounds (k := 0) (x := 2 * Real.pi / 10)
    (rlo := 0.6283) (rhi := 0.62832) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hcf := cyclicFoldMu_one_bounds_of_exp (ω := 10) (lo := 0.1264) (hi := 0.1265)
    (by norm_num) (by norm_num) hElo hEhi (by norm_num) (by norm_num)
  have hg := grazingMu_one_bounds_of_sq (ω := 10) (lo := 0.1961) (hi := 0.1962)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcf.1, hcf.2, hg.1, hg.2⟩

/-- Appendix C numerical enclosure at `ω = 5`, `A = 1`. -/
theorem appendixC_omega_5 :
    (0.2476 : ℝ) < cyclicFoldMu 1 5 ∧ cyclicFoldMu 1 5 < 0.2477 ∧
      (0.3713 : ℝ) < grazingMu 1 5 ∧ grazingMu 1 5 < 0.3714 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have ⟨hElo, hEhi⟩ := exp_add_nat_bounds (k := 1) (x := 2 * Real.pi / 5)
    (rlo := 0.2566) (rhi := 0.25664) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hcf := cyclicFoldMu_one_bounds_of_exp (ω := 5) (lo := 0.2476) (hi := 0.2477)
    (by norm_num) (by norm_num) hElo hEhi (by norm_num) (by norm_num)
  have hg := grazingMu_one_bounds_of_sq (ω := 5) (lo := 0.3713) (hi := 0.3714)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcf.1, hcf.2, hg.1, hg.2⟩

/-- Appendix C numerical enclosure at `ω = 2`, `A = 1`. -/
theorem appendixC_omega_2 :
    (0.5451 : ℝ) < cyclicFoldMu 1 2 ∧ cyclicFoldMu 1 2 < 0.5452 ∧
      (0.7071 : ℝ) < grazingMu 1 2 ∧ grazingMu 1 2 < 0.7072 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have ⟨hElo, hEhi⟩ := exp_add_nat_bounds (k := 3) (x := 2 * Real.pi / 2)
    (rlo := 0.1415) (rhi := 0.1416) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hcf := cyclicFoldMu_one_bounds_of_exp (ω := 2) (lo := 0.5451) (hi := 0.5452)
    (by norm_num) (by norm_num) hElo hEhi (by norm_num) (by norm_num)
  have hg := grazingMu_one_bounds_of_sq (ω := 2) (lo := 0.7071) (hi := 0.7072)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcf.1, hcf.2, hg.1, hg.2⟩

/-- Appendix C numerical enclosure at `ω = 1`, `A = 1`. -/
theorem appendixC_omega_1 :
    (0.8029 : ℝ) < cyclicFoldMu 1 1 ∧ cyclicFoldMu 1 1 < 0.8031 ∧
      (0.8944 : ℝ) < grazingMu 1 1 ∧ grazingMu 1 1 < 0.8945 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have ⟨hElo, hEhi⟩ := exp_add_nat_bounds (k := 6) (x := 2 * Real.pi / 1)
    (rlo := 0.283) (rhi := 0.2832) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hcf := cyclicFoldMu_one_bounds_of_exp (ω := 1) (lo := 0.8029) (hi := 0.8031)
    (by norm_num) (by norm_num) hElo hEhi (by norm_num) (by norm_num)
  have hg := grazingMu_one_bounds_of_sq (ω := 1) (lo := 0.8944) (hi := 0.8945)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcf.1, hcf.2, hg.1, hg.2⟩

private lemma exp_twelve_gt : (150000 : ℝ) ≤ Real.exp 12 := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  calc (150000 : ℝ) ≤ (2.7 : ℝ) ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) he 12
    _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num

/-- Appendix C numerical enclosure at `ω = 1 / 2`, `A = 1`. -/
theorem appendixC_omega_half :
    (0.9411 : ℝ) < cyclicFoldMu 1 (1 / 2) ∧ cyclicFoldMu 1 (1 / 2) < 0.9412 ∧
      (0.9701 : ℝ) < grazingMu 1 (1 / 2) ∧ grazingMu 1 (1 / 2) < 0.9702 := by
  have hElo : (150000 : ℝ) ≤ Real.exp (2 * Real.pi / (1 / 2)) :=
    exp_twelve_gt.trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d4]))
  have hcf := cyclicFoldMu_one_bounds_large_exp (ω := 1 / 2) (Elo := 150000)
    (lo := 0.9411) (hi := 0.9412) (by norm_num) (by norm_num) hElo (by norm_num) (by norm_num)
  have hg := grazingMu_one_bounds_of_sq (ω := 1 / 2) (lo := 0.9701) (hi := 0.9702)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcf.1, hcf.2, hg.1, hg.2⟩

/-- Appendix C numerical enclosure at `ω = 1 / 5`, `A = 1`. -/
theorem appendixC_omega_fifth :
    (0.9900 : ℝ) < cyclicFoldMu 1 (1 / 5) ∧ cyclicFoldMu 1 (1 / 5) < 0.9902 ∧
      (0.9950 : ℝ) < grazingMu 1 (1 / 5) ∧ grazingMu 1 (1 / 5) < 0.9951 := by
  have hElo : (150000 : ℝ) ≤ Real.exp (2 * Real.pi / (1 / 5)) :=
    exp_twelve_gt.trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d4]))
  have hcf := cyclicFoldMu_one_bounds_large_exp (ω := 1 / 5) (Elo := 150000)
    (lo := 0.9900) (hi := 0.9902) (by norm_num) (by norm_num) hElo (by norm_num) (by norm_num)
  have hg := grazingMu_one_bounds_of_sq (ω := 1 / 5) (lo := 0.9950) (hi := 0.9951)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcf.1, hcf.2, hg.1, hg.2⟩

/-- Appendix C numerical enclosure at `ω = 1 / 10`, `A = 1`. -/
theorem appendixC_omega_tenth :
    (0.9975 : ℝ) < cyclicFoldMu 1 (1 / 10) ∧ cyclicFoldMu 1 (1 / 10) < 0.9976 ∧
      (0.9987 : ℝ) < grazingMu 1 (1 / 10) ∧ grazingMu 1 (1 / 10) < 0.9988 := by
  have hElo : (150000 : ℝ) ≤ Real.exp (2 * Real.pi / (1 / 10)) :=
    exp_twelve_gt.trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d4]))
  have hcf := cyclicFoldMu_one_bounds_large_exp (ω := 1 / 10) (Elo := 150000)
    (lo := 0.9975) (hi := 0.9976) (by norm_num) (by norm_num) hElo (by norm_num) (by norm_num)
  have hg := grazingMu_one_bounds_of_sq (ω := 1 / 10) (lo := 0.9987) (hi := 0.9988)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcf.1, hcf.2, hg.1, hg.2⟩

end Papers.arxiv_2305_09902
