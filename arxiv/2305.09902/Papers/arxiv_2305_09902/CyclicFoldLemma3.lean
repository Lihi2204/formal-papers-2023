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

public import Papers.arxiv_2305_09902.CyclicFoldLargeOmega
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Large-Frequency Crossing Asymptotics: Lemma 3(i)–(iii) and Appendix B Counterexamples

Formalization of Section 3.3 Lemma 3(i)–(iii) (`final1D.tex:445-462`) and Appendix B counterexamples
(`\label{35}` at `final1D.tex:1293` and the quadratic vertex slip at `final1D.tex:1313-1317`) of
Budd and Kuske (`arXiv:2305.09902v1`) for `dx/dt = 2|x| - μ + A cos(ω t)` in the large-`ω` regime
with `A > 0` fixed.

## Main results

* **Lemma 3(i)–(iii)** (`lemma3_i_crossing_angle_order`, `lemma3_ii_crossing_angle_at_cf`,
  `lemma3_iii_amplitudes_and_mean`, `lemma3_iii_sum_counterexample_at_cf`): crossing-angle order
  estimates, exact `a = 0` at `μ = cyclicFoldMu A ω`, uniform amplitude and mean bounds, and the
  counterexample to literal `C⁻ + C⁺ = O(a / ω)` at `μ = μ_CF`.
* **Appendix B formalization notes** (`appendixB_eq35_missing_A_counterexample`,
  `appendixB_quadratic_vertex_identity`, `appendixB_quadratic_vertex_counterexample`): refutation of
  the missing factor `A` in `\label{35}` and the `-P² / 2` vertex slip in completing
  `a₁² + P a₁ + Q`.
* **Joint witness** (`lemma3_physical_orbit_nonvacuous`): unconditional non-degenerate physical
  sign-changing orbit strictly between `cyclicFoldMu A ω` and `grazingMu A ω` with `0 < a < b < π`.

## Source correspondence

* `final1D.tex`, Section 3.3 (lines 445–465) and Appendix B (lines 1291–1325).

## Formalization notes

* In `final1D.tex` Section 3.3 (Lemma 3(iii), line 459), `C⁻ + C⁺ = O(a / ω)` fails at
  `μ = μ_CF`, where `a = 0` while `C⁻ + C⁺ = 4 A / (4 + ω²) > 0`; the sharp bound is
  `O(a / ω + 1 / ω²)`.
* In `final1D.tex` Appendix B, `\label{35}` (line 1293) omits the factor `A` in `-π A sin(a)`,
  and line 1317 writes `-P² / 2 + Q` instead of `Q - P² / 4` when minimizing `a₁² + P a₁ + Q`.
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology Asymptotics

private lemma abs_sin_sub_sin_le_delta (a b : ℝ) :
    |Real.sin b - Real.sin a| ≤ |b - (Real.pi - a)| := by
  rw [← Real.sin_pi_sub a]; exact Real.abs_sin_sub_sin_le _ _

/-! ### 1. Lemma 3(i)–(iii) and Counterexample at `μ = μ_CF` (`final1D.tex:445-462`) -/

/-- **Lemma 3(i)** (`final1D.tex:449`): for `0 < A`, every normalized physical orbit with
`cyclicFoldMu A ω < μ` satisfies `0 < a < π / 2`; moreover, for every `δ > 0`, uniformly for
sufficiently large `ω` and all physical orbits with `4 A / π + δ ≤ ω μ`, `a` is bounded below by
a positive constant `c > 0` independent of `ω` (`c ≤ a < π / 2`, i.e., `a = Θ(1)`). -/
theorem lemma3_i_crossing_angle_order {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    (∀ ω μ a b Cp Cm x, 0 < ω → cyclicFoldMu A ω < μ → 0 ≤ a → b ≤ Real.pi →
      IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x → 0 < a ∧ a < Real.pi / 2) ∧
    (∃ c ω₀ : ℝ, 0 < c ∧ 0 < ω₀ ∧
      ∀ ω ≥ ω₀, ∀ μ a b Cp Cm x, 0 ≤ a → b ≤ Real.pi →
        4 * A / Real.pi + δ ≤ ω * μ →
        IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x → c ≤ a ∧ a < Real.pi / 2) := by
  have hlt_pi2 : ∀ {ω μ a b Cp Cm : ℝ} {x : ℝ → ℝ}, 0 ≤ a → b ≤ Real.pi →
      IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x → a < Real.pi / 2 := by
    intro ω μ a b Cp Cm x ha hb hOrb
    have halg := isPhysicalSignChangingOrbit_algebraic_system hOrb
    have hcos_pos : 0 < Real.cos a := by nlinarith [halg.2.2.1.1, halg.2.2.2.2.2]
    by_contra! hge
    have hcos_np := Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (by linarith [(isPhysicalSignChangingOrbit_iff.mp hOrb).2.1.le, hb, Real.pi_pos])
    linarith
  constructor
  · intro ω μ a b Cp Cm x hω hgt ha hb hOrb
    refine ⟨lt_of_le_of_ne ha fun ha0 ↦ ?_, hlt_pi2 ha hb hOrb⟩
    rcases isPhysicalSignChangingOrbit_iff.mp hOrb with ⟨_, _, _, hx_per, hxa, _, _, _, _, _⟩
    have hx0 : x 0 = 0 := by rw [← ha0, zero_div] at hxa; exact hxa
    have hx_sol : ∀ t : ℝ, x t = nonSmoothSol μ 0 A ω 0 t := fun t ↦
      eq_nonSmoothSol_of_hasDerivAt hx0 (fun s ↦ by
        rw [driftParam_def]; simpa only [zero_mul, sub_zero] using
          (ODE.isNonautPeriodicODESol_iff.mp hx_per).2 s) t
    have hfix0 : poincareMap μ A ω 0 = 0 := by
      rw [poincareMap_apply, ← hx_sol]
      simpa only [zero_add, hx0] using (ODE.isNonautPeriodicODESol_iff.mp hx_per).1 0
    obtain ⟨z_s, hz_s_neg, _, _, huniq, _, _, _⟩ :=
      exists_stable_periodic_orbit_of_gt_cyclicFoldMu hA hω hgt
    rcases huniq 0 hfix0 with h1 | h2 <;> linarith
  · obtain ⟨C, ω₁, hC, _, hlem4⟩ := lemma4_large_omega_crossing_relation hA
    let c : ℝ := Real.sqrt (Real.pi * δ / (8 * A))
    let ω₀ : ℝ := max (max ω₁ 1) (2 * C * (Real.pi + 1) / (Real.pi * δ))
    refine ⟨c, ω₀, Real.sqrt_pos.mpr (by positivity), by positivity, ?_⟩
    intro ω hω μ a b Cp Cm x ha hb hμ_lo hOrb
    have hω1 : ω₁ ≤ ω := ((le_max_left _ _).trans (le_max_left _ _)).trans hω
    have hω_ge1 : 1 ≤ ω := ((le_max_right _ _).trans (le_max_left _ _)).trans hω
    have hω_big : 2 * C * (Real.pi + 1) / (Real.pi * δ) ≤ ω := (le_max_right _ _).trans hω
    have hω_pos : 0 < ω := zero_lt_one.trans_le hω_ge1
    have ha_lt : a < Real.pi / 2 := hlt_pi2 ha hb hOrb
    have hmul := mul_le_mul_of_nonneg_left (hlem4 ω hω1 μ a b Cp Cm x hOrb ha hb) hω_pos.le
    have hrew : ω * |Real.pi * μ - (4 * A / ω) * (a * Real.sin a + Real.cos a)| =
        |Real.pi * (ω * μ) - 4 * A * (a * Real.sin a + Real.cos a)| := by
      nth_rw 1 [← abs_of_pos hω_pos]
      rw [← abs_mul]; congr 1; field_simp [hω_pos.ne']
    rw [hrew] at hmul
    have hrem : ω * (C * (a / ω ^ 2 + 1 / ω ^ 3)) ≤ Real.pi * δ / 2 := by
      rw [show ω * (C * (a / ω ^ 2 + 1 / ω ^ 3)) = C * (a / ω + 1 / ω ^ 2) by
        field_simp [hω_pos.ne']]
      have h2 : a / ω + 1 / ω ^ 2 ≤ (Real.pi + 1) / ω := by
        have hsq : 1 / ω ^ 2 ≤ 1 / ω :=
          div_le_div_of_nonneg_left zero_le_one hω_pos (by nlinarith)
        have ha_pi : a / ω ≤ Real.pi / ω :=
          div_le_div_of_nonneg_right (by linarith) hω_pos.le
        linarith [show (Real.pi + 1) / ω = Real.pi / ω + 1 / ω by ring]
      have h3 : C * ((Real.pi + 1) / ω) ≤ Real.pi * δ / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hω_pos]
        linarith [(div_le_iff₀ (mul_pos Real.pi_pos hδ)).mp hω_big]
      exact (mul_le_mul_of_nonneg_left h2 hC.le).trans h3
    have htrig : a * Real.sin a + Real.cos a ≤ a ^ 2 + 1 := by
      nlinarith [Real.sin_le ha, Real.cos_le_one a]
    have hpiμ : 4 * A + Real.pi * δ ≤ Real.pi * (ω * μ) := by
      have := mul_le_mul_of_nonneg_left hμ_lo Real.pi_pos.le
      linarith [show Real.pi * (4 * A / Real.pi + δ) = 4 * A + Real.pi * δ by
        field_simp [Real.pi_ne_zero]]
    have ha2 : Real.pi * δ / (8 * A) ≤ a ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(abs_le.mp hmul).2]
    refine ⟨?_, ha_lt⟩
    rw [← Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt ha2

/-- **Lemma 3(ii)** (`final1D.tex:453`): at `μ = cyclicFoldMu A ω` (`0 < A, 0 < ω`), every
normalized `IsPhysicalSignChangingOrbit` (`0 ≤ a < b < 2π`) has `a = 0`, `b = π`, and coincides
with the unique symmetric cyclic-fold orbit (hence trivially `a = O(1 / ω)`). -/
theorem lemma3_ii_crossing_angle_at_cf {A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hA : 0 < A) (hω : 0 < ω) (ha : 0 ≤ a) (hb : b < 2 * Real.pi)
    (hOrb : IsPhysicalSignChangingOrbit (cyclicFoldMu A ω) A ω a b Cp Cm x) :
    a = 0 ∧ b = Real.pi ∧
      Cp = 2 * A / (4 + ω ^ 2) - cyclicFoldMu A ω / 2 ∧
      Cm = cyclicFoldMu A ω / 2 + 2 * A / (4 + ω ^ 2) ∧
      x = nonSmoothSol (cyclicFoldMu A ω) 0 A ω 0 := by
  have hx_per := (isPhysicalSignChangingOrbit_iff.mp hOrb).2.2.2.1
  have hx_sol : ∀ t : ℝ, x t = nonSmoothSol (cyclicFoldMu A ω) 0 A ω (x 0) t := fun t ↦
    eq_nonSmoothSol_of_hasDerivAt rfl (fun s ↦ by
      rw [driftParam_def]; simpa only [zero_mul, sub_zero] using
        (ODE.isNonautPeriodicODESol_iff.mp hx_per).2 s) t
  have hfix : poincareMap (cyclicFoldMu A ω) A ω (x 0) = x 0 := by
    rw [poincareMap_apply, ← hx_sol]
    simpa only [zero_add] using (ODE.isNonautPeriodicODESol_iff.mp hx_per).1 0
  have hx0 : x 0 = 0 := (semi_stable_periodic_orbit_at_cyclicFoldMu hA hω).2.1 (x 0) hfix
  have hxe : x = nonSmoothSol (cyclicFoldMu A ω) 0 A ω 0 :=
    funext fun t ↦ by rw [hx_sol t, hx0]
  obtain ⟨ha0, hbpi, hCp, hCm⟩ := physicalSignChangingOrbit_unique_on_Ico (hxe ▸ hOrb)
    (isPhysicalSignChangingOrbit_symmetric_at_cf hA hω) ha hb le_rfl (by linarith [Real.pi_pos])
  exact ⟨ha0, hbpi, hCp, hCm, hxe⟩

/-- **Lemma 3(iii)** (`final1D.tex:457-461`, with repaired `C⁻ + C⁺` bound): uniformly for fixed
`0 < A`, all `ω ≥ ω₀`, and every normalized `IsPhysicalSignChangingOrbit` (`0 ≤ a < b ≤ π`),
1. `|C⁻ - C⁺ - μ| ≤ C (a / ω²)`,
2. `|C⁻ + C⁺ - (-2 A sin a / ω)| ≤ C / ω²` and `|C⁻ + C⁺| ≤ C (a / ω + 1 / ω²)`,
3. `|⟨x⟩| ≤ C (a / ω)`. -/
theorem lemma3_iii_amplitudes_and_mean {A : ℝ} (hA : 0 < A) :
    ∃ C ω₀ : ℝ, 0 < C ∧ 0 < ω₀ ∧
      ∀ ω ≥ ω₀, ∀ μ a b Cp Cm x,
        IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x →
        0 ≤ a → b ≤ Real.pi →
        |Cm - Cp - μ| ≤ C * (a / ω ^ 2) ∧
          |Cm + Cp - (-2 * A * Real.sin a / ω)| ≤ C / ω ^ 2 ∧
          |Cm + Cp| ≤ C * (a / ω + 1 / ω ^ 2) ∧
          |orbitMean ω x| ≤ C * (a / ω) := by
  obtain ⟨Cδ, ω₁, hCδ, _, hδ_bnd⟩ := large_omega_crossing_sum_bound hA
  obtain ⟨Cs, ω₂, hCs, _, hs_bnd⟩ := large_omega_rescaled_sum_bound hA
  obtain ⟨Cd, ω₃, hCd, _, hd_bnd⟩ := large_omega_rescaled_diff_bound hA
  let Cmean : ℝ := (4 * A + 3 * A * Cδ) / (2 * Real.pi)
  let C : ℝ := max (max Cd (max Cs (2 * A))) Cmean
  refine ⟨C, max (max ω₁ (max ω₂ ω₃)) 1,
    lt_of_lt_of_le (by positivity : 0 < Cmean) (le_max_right _ _), by positivity, ?_⟩
  intro ω hω μ a b Cp Cm x hOrb ha hb
  have hω1 : ω₁ ≤ ω := ((le_max_left _ _).trans (le_max_left _ _)).trans hω
  have hω2 : ω₂ ≤ ω :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hω
  have hω3 : ω₃ ≤ ω :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hω
  have hω_ge1 : 1 ≤ ω := (le_max_right _ _).trans hω
  have hω_pos : 0 < ω := zero_lt_one.trans_le hω_ge1
  have hCd_le : Cd ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCs_le : Cs ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have h2A_le : 2 * A ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have h1 : |Cm - Cp - μ| ≤ C * (a / ω ^ 2) := by
    rw [show Cm - Cp - μ = (ω * Cm - ω * Cp - ω * μ) / ω by field_simp [hω_pos.ne'],
      abs_div, abs_of_pos hω_pos]
    calc |ω * Cm - ω * Cp - ω * μ| / ω ≤ (Cd * (a / ω)) / ω :=
          div_le_div_of_nonneg_right (hd_bnd ω hω3 μ a b Cp Cm x hOrb ha hb) hω_pos.le
      _ = Cd * (a / ω ^ 2) := by ring
      _ ≤ C * (a / ω ^ 2) := mul_le_mul_of_nonneg_right hCd_le (by positivity)
  have h2 : |Cm + Cp - (-2 * A * Real.sin a / ω)| ≤ C / ω ^ 2 := by
    rw [show Cm + Cp - (-2 * A * Real.sin a / ω) =
        (ω * Cm + ω * Cp + 2 * A * Real.sin a) / ω by field_simp [hω_pos.ne']; ring,
      abs_div, abs_of_pos hω_pos]
    calc |ω * Cm + ω * Cp + 2 * A * Real.sin a| / ω ≤ (Cs / ω) / ω :=
          div_le_div_of_nonneg_right (hs_bnd ω hω2 μ a b Cp Cm x hOrb ha hb) hω_pos.le
      _ = Cs / ω ^ 2 := by ring
      _ ≤ C / ω ^ 2 := div_le_div_of_nonneg_right hCs_le (by positivity)
  have h3 : |Cm + Cp| ≤ C * (a / ω + 1 / ω ^ 2) := by
    rw [show Cm + Cp = (Cm + Cp - (-2 * A * Real.sin a / ω)) + (-2 * A * Real.sin a / ω) by ring]
    have hsin : |-2 * A * Real.sin a / ω| ≤ 2 * A * (a / ω) := by
      rw [abs_div, abs_of_pos hω_pos, neg_mul, neg_mul, abs_neg, abs_mul,
        abs_of_pos (by positivity)]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg ha)) (by positivity)) hω_pos.le).trans_eq
        (by ring)
    have htri := (abs_add_le _ _).trans (add_le_add h2 hsin)
    have h2A : 2 * A * (a / ω) ≤ C * (a / ω) := mul_le_mul_of_nonneg_right h2A_le (by positivity)
    linarith [show C * (a / ω + 1 / ω ^ 2) = C / ω ^ 2 + C * (a / ω) by ring]
  have h4 : |orbitMean ω x| ≤ C * (a / ω) := by
    rw [orbitMean_eq_of_isPhysicalSignChangingOrbit hOrb, abs_div,
      abs_of_pos (mul_pos two_pos Real.pi_pos)]
    obtain ⟨hν_pos, hν_lt, _, _⟩ := abs_rescaled_bounds_of_isPhysical hA hOrb
    have hδ := hδ_bnd ω hω1 μ a b Cp Cm x hOrb ha hb
    have hba_le : |b - a - Real.pi| ≤ (2 + Cδ) * a := by
      rw [show b - a - Real.pi = -(2 * a) + (b - (Real.pi - a)) by ring]
      have h1 := abs_add_le (-(2 * a)) (b - (Real.pi - a))
      rw [abs_neg, abs_of_nonneg (mul_nonneg two_pos.le ha)] at h1
      nlinarith [div_le_self ha hω_ge1, hCδ]
    have hμ_le : |μ| ≤ 2 * A / ω := by
      rw [abs_of_pos (pos_of_mul_pos_right hν_pos hω_pos.le)]
      exact (le_div_iff₀' hω_pos).mpr hν_lt.le
    have hnum : |μ * (b - a - Real.pi) - A * (Real.sin b - Real.sin a)| ≤
        (4 * A + 3 * A * Cδ) * (a / ω) := by
      have htri := abs_sub (μ * (b - a - Real.pi)) (A * (Real.sin b - Real.sin a))
      rw [abs_mul, abs_mul, abs_of_pos hA] at htri
      have hm1 := mul_le_mul hμ_le hba_le (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left ((abs_sin_sub_sin_le_delta a b).trans hδ) hA.le
      linarith [show (2 * A / ω) * ((2 + Cδ) * a) + A * (Cδ * (a / ω)) =
        (4 * A + 3 * A * Cδ) * (a / ω) by ring]
    calc |μ * (b - a - Real.pi) - A * (Real.sin b - Real.sin a)| / (2 * Real.pi)
        ≤ ((4 * A + 3 * A * Cδ) * (a / ω)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = Cmean * (a / ω) := by dsimp only [Cmean]; ring
      _ ≤ C * (a / ω) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact ⟨h1, h2, h3, h4⟩

/-- **Counterexample to literal `C⁻ + C⁺ = O(a / ω)` in Lemma 3(iii)** (`final1D.tex:459`):
for every `0 < A` and `0 < ω`, the physical orbit at `μ = cyclicFoldMu A ω` has `a = 0` and
`C⁻ + C⁺ = 4 A / (4 + ω²) > 0`, refuting `|C⁻ + C⁺| ≤ C (a / ω)` for every constant `C`. -/
theorem lemma3_iii_sum_counterexample_at_cf {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    ∃ a b Cp Cm : ℝ, ∃ x : ℝ → ℝ,
      0 ≤ a ∧ a < b ∧ b ≤ Real.pi ∧
      IsPhysicalSignChangingOrbit (cyclicFoldMu A ω) A ω a b Cp Cm x ∧
      a = 0 ∧
      Cm + Cp = 4 * A / (4 + ω ^ 2) ∧
      0 < Cm + Cp ∧
      ∀ C : ℝ, ¬ |Cm + Cp| ≤ C * (a / ω) := by
  let μ := cyclicFoldMu A ω
  let Cp := 2 * A / (4 + ω ^ 2) - μ / 2
  let Cm := μ / 2 + 2 * A / (4 + ω ^ 2)
  have hsum : Cm + Cp = 4 * A / (4 + ω ^ 2) := by dsimp only [Cp, Cm]; ring
  have hpos : 0 < Cm + Cp := by rw [hsum]; positivity
  refine ⟨0, Real.pi, Cp, Cm, nonSmoothSol μ 0 A ω 0, le_rfl, Real.pi_pos, le_rfl,
    isPhysicalSignChangingOrbit_symmetric_at_cf hA hω, rfl, hsum, hpos, fun C hle ↦ ?_⟩
  rw [zero_div, mul_zero, abs_of_pos hpos] at hle
  linarith

/-- Unconditional non-degenerate witness for `IsPhysicalSignChangingOrbit` in Lemma 3 and Lemma 4:
at `A = 1`, `ω = 10`, and `μ = (cyclicFoldMu 1 10 + grazingMu 1 10) / 2`, there exists a physical
sign-changing periodic orbit with strictly interior crossing angles `0 < a < b < π`. -/
theorem lemma3_physical_orbit_nonvacuous :
    let A : ℝ := 1
    let ω : ℝ := 10
    let μ : ℝ := (cyclicFoldMu A ω + grazingMu A ω) / 2
    ∃ a b Cp Cm : ℝ, ∃ x : ℝ → ℝ,
      0 < a ∧ a < b ∧ b < Real.pi ∧
      cyclicFoldMu A ω < μ ∧ μ < grazingMu A ω ∧
      IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x := by
  intro A ω μ
  have hlt : cyclicFoldMu A ω < grazingMu A ω := cyclicFoldMu_lt_grazingMu one_pos (by norm_num)
  have hlo : cyclicFoldMu A ω < μ := by dsimp only [μ]; linarith
  have hhi : μ < grazingMu A ω := by dsimp only [μ]; linarith
  obtain ⟨a, b, Cp, Cm, x, _, hab, _, hstrict, hOrb⟩ :=
    exists_physicalSignChangingOrbit_of_mem_Ico (μ := μ) one_pos (by norm_num) ⟨hlo.le, hhi⟩
  obtain ⟨ha0, hbpi⟩ := hstrict hlo
  exact ⟨a, b, Cp, Cm, x, ha0, hab, hbpi, hlo, hhi, hOrb⟩

/-! ### 2. Appendix B Algebraic Counterexamples (`final1D.tex:1293, 1313-1317`) -/

/-- **Appendix B `\label{35}` discrepancy** (`final1D.tex:1293`): the printed expression omits the
factor `A` in `-π A sin(a)`, which disagrees with the true term at `A = 2, a = π / 4` and renders
the printed `O(1 / ω²)` asymptotic false for every `0 < A` with `A ≠ 1`. -/
theorem appendixB_eq35_missing_A_counterexample :
    (-Real.pi * (2 : ℝ) * Real.sin (Real.pi / 4) ≠ -Real.pi * Real.sin (Real.pi / 4)) ∧
      ∀ {A : ℝ}, 0 < A → A ≠ 1 →
        ¬ ∃ C ω₀ : ℝ, 0 < ω₀ ∧
          ∀ ω ≥ ω₀, ∀ μ a b Cp Cm x, 0 ≤ a → b ≤ Real.pi →
            IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x →
            |ω * Cm - ω * Cp - (ω * μ + (2 / ω) * (-Real.pi * Real.sin a + a * (ω * μ)))| ≤
              C / ω ^ 2 := by
  refine ⟨fun heq ↦ ?_, fun {A} hA hA1 ⟨C, ω₀, _, hwrong⟩ ↦ ?_⟩
  · have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    exact mul_ne_zero Real.pi_ne_zero hsin.ne' (by linarith)
  · obtain ⟨Crep, ω₁, hCrep, _, hrep⟩ := appendixB_eq35_repaired hA
    obtain ⟨c, ω₂, hc, _, hlow⟩ :=
      (lemma3_i_crossing_angle_order hA (show 0 < A / 2 by positivity)).2
    have hcf_ev : ∀ᶠ ω in atTop, cyclicFoldMu A ω < (4 * A / Real.pi + A / 2) / ω := by
      have hbd := (cyclicFoldMu_isEquivalent_atTop hA).bound (show (0 : ℝ) < Real.pi / 16 by
        positivity)
      filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with ω hle hω
      rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (div_pos (by positivity) (mul_pos Real.pi_pos hω))] at hle
      have hup := (abs_le.mp hle).2
      have h1 : (Real.pi / 16) * (4 * A / (Real.pi * ω)) = A / (4 * ω) := by
        field_simp [Real.pi_ne_zero, hω.ne']; ring
      have h2 : 4 * A / (Real.pi * ω) + A / (4 * ω) < (4 * A / Real.pi + A / 2) / ω := by
        have : 0 < A / (4 * ω) := by positivity
        linarith [show (4 * A / Real.pi + A / 2) / ω = 4 * A / (Real.pi * ω) + 2 * (A / (4 * ω))
          by ring]
      linarith
    obtain ⟨ω₃, hω₃⟩ := eventually_atTop.mp hcf_ev
    have hA1_pos : 0 < |A - 1| := abs_pos.mpr (sub_ne_zero.mpr hA1)
    set ω : ℝ := max (max (max ω₀ ω₁) (max ω₂ (max ω₃ 10)))
      ((|C| + Crep + 1) / (4 * |A - 1| * c))
    have hωL : max (max ω₀ ω₁) (max ω₂ (max ω₃ 10)) ≤ ω := le_max_left _ _
    have hωR : (|C| + Crep + 1) / (4 * |A - 1| * c) ≤ ω := le_max_right _ _
    have hω_10 : 10 ≤ ω :=
      (le_max_right ω₃ 10).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hωL))
    have hω_pos : 0 < ω := by linarith
    let μ : ℝ := (4 * A / Real.pi + A / 2) / ω
    have hμ_lt_g : μ < grazingMu A ω := by
      rw [grazingMu_eq_two_mul_div_sqrt]
      have hcoef : 4 / Real.pi + 1 / 2 < 1.8 := by
        linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) (by norm_num) Real.pi_gt_d4]
      have hsq : 1.8 * Real.sqrt (4 + ω ^ 2) < 2 * ω := by
        have : (1.8 * Real.sqrt (4 + ω ^ 2)) ^ 2 < (2 * ω) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
        nlinarith [Real.sqrt_nonneg (4 + ω ^ 2)]
      have hrat : 1.8 / ω < 2 / Real.sqrt (4 + ω ^ 2) :=
        (div_lt_div_iff₀ hω_pos (Real.sqrt_pos.mpr (by positivity))).mpr (by linarith)
      calc μ = A * ((4 / Real.pi + 1 / 2) / ω) := by dsimp only [μ]; ring
        _ < A * (1.8 / ω) := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hcoef hω_pos) hA
        _ < A * (2 / Real.sqrt (4 + ω ^ 2)) := mul_lt_mul_of_pos_left hrat hA
        _ = 2 * A / Real.sqrt (4 + ω ^ 2) := by ring
    obtain ⟨a, b, Cp, Cm, x, ha, _, hb, _, hOrb⟩ := exists_physicalSignChangingOrbit_of_mem_Ico hA
      hω_pos ⟨(hω₃ ω ((le_max_left ω₃ 10).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hωL)))).le, hμ_lt_g⟩
    have hωμ : ω * μ = 4 * A / Real.pi + A / 2 := mul_div_cancel₀ _ hω_pos.ne'
    obtain ⟨ha_ge, ha_lt⟩ := hlow ω
      ((le_max_left _ _).trans ((le_max_right _ _).trans hωL)) μ a b Cp Cm x ha hb hωμ.ge hOrb
    have hsin_ge : 2 / Real.pi * c ≤ Real.sin a :=
      (mul_le_mul_of_nonneg_left ha_ge (by positivity)).trans (Real.mul_le_sin ha ha_lt.le)
    have h1 := hwrong ω ((le_max_left _ _).trans ((le_max_left _ _).trans hωL))
      μ a b Cp Cm x ha hb hOrb
    have h2 := hrep ω ((le_max_right _ _).trans ((le_max_left _ _).trans hωL))
      μ a b Cp Cm x hOrb ha hb
    have hdiff_eq : (2 / ω) * Real.pi * (A - 1) * Real.sin a =
        (ω * Cm - ω * Cp - (ω * μ + (2 / ω) * (-Real.pi * A * Real.sin a + a * (ω * μ)))) -
        (ω * Cm - ω * Cp - (ω * μ + (2 / ω) * (-Real.pi * Real.sin a + a * (ω * μ)))) := by
      ring
    have habs_le : |(2 / ω) * Real.pi * (A - 1) * Real.sin a| ≤ (|C| + Crep) / ω ^ 2 := by
      rw [hdiff_eq]
      have htri := (abs_sub _ _).trans (add_le_add h2 h1)
      have hC : C / ω ^ 2 ≤ |C| / ω ^ 2 :=
        div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
      linarith [show (|C| + Crep) / ω ^ 2 = Crep / ω ^ 2 + |C| / ω ^ 2 by ring]
    have hsin_pos : 0 < Real.sin a := lt_of_lt_of_le (by positivity) hsin_ge
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos two_pos hω_pos), abs_of_pos Real.pi_pos,
      abs_of_pos hsin_pos] at habs_le
    have hlo : 4 * |A - 1| * c / ω ≤ (2 / ω) * Real.pi * |A - 1| * Real.sin a :=
      (show 4 * |A - 1| * c / ω = (2 / ω) * Real.pi * |A - 1| * (2 / Real.pi * c) by
        field_simp [Real.pi_ne_zero, hω_pos.ne']; ring).le.trans
        (mul_le_mul_of_nonneg_left hsin_ge (by positivity))
    have hcontra : 4 * |A - 1| * c * ω ≤ |C| + Crep := by
      have hmul := mul_le_mul_of_nonneg_right (hlo.trans habs_le) (pow_pos hω_pos 2).le
      rw [show 4 * |A - 1| * c / ω * ω ^ 2 = 4 * |A - 1| * c * ω by field_simp [hω_pos.ne'],
        show (|C| + Crep) / ω ^ 2 * ω ^ 2 = |C| + Crep by field_simp [hω_pos.ne']] at hmul
      exact hmul
    linarith [(div_le_iff₀ (by positivity : 0 < 4 * |A - 1| * c)).mp hωR]

/-- Completing the square for the Appendix B quadratic `a₁² + P a₁ + Q`
(`final1D.tex:1315-1317`). -/
theorem appendixB_quadratic_vertex_identity (P Q a₁ : ℝ) :
    a₁ ^ 2 + P * a₁ + Q = (a₁ + P / 2) ^ 2 + (Q - P ^ 2 / 4) := by
  ring

/-- **Appendix B vertex counterexample** (`final1D.tex:1317`): the quadratic `a₁² + P a₁ + Q`
attains its global minimum `Q - P² / 4` at `a₁ = -P / 2`, which strictly exceeds the printed
`-P² / 2 + Q` whenever `P ≠ 0`. -/
theorem appendixB_quadratic_vertex_counterexample {P Q : ℝ} (hP : P ≠ 0) :
    (∀ a₁ : ℝ, Q - P ^ 2 / 4 ≤ a₁ ^ 2 + P * a₁ + Q) ∧
      (-P / 2) ^ 2 + P * (-P / 2) + Q = Q - P ^ 2 / 4 ∧
      -P ^ 2 / 2 + Q < Q - P ^ 2 / 4 := by
  refine ⟨fun a₁ ↦ ?_, by ring, by linarith [sq_pos_of_ne_zero hP]⟩
  rw [appendixB_quadratic_vertex_identity]; linarith [sq_nonneg (a₁ + P / 2)]

end Papers.arxiv_2305_09902
