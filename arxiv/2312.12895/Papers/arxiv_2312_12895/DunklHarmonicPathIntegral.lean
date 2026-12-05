module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.DunklHarmonicPropagator
public import Papers.arxiv_2312_12895.DunklOperators

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_2312_12895.DunklKernelAsymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Wigner-Dunkl Harmonic Oscillator Path Integral and Schrödinger PDE

Formalization of the exact and short-time Wigner-Dunkl harmonic oscillator path-integral
iterations (`\eqref{KPIHO2}`, `\eqref{KPIHO}`), their `N → ∞` limit (`\eqref{KHO}`), and the
time-dependent Dunkl-Schrödinger PDE satisfied by `K^{HO}(x, y; t)` from Section 4 of Georg
Junker, *"On the Path Integral Formulation of Wigner-Dunkl Quantum Mechanics"*
(`arXiv:2312.12895v1`), under standard Lean axioms.

## Main declarations

* `dunklHOExactIterKernel`, `dunklHOExactIterKernel_eq`, `tendsto_dunklHOExactIterKernel`:
  `N`-step iterated exact harmonic oscillator kernel and its `N → ∞` limit (`\eqref{KPIHO2}`).
* `dunklHOPathStepKernel`, `dunklHO_shortTime_step_eq`, `sin_div_omega_approx`,
  `cos_quadratic_approx`, `dunklHOPathIterKernel`, `dunklHOPathKernelN`,
  `dunklHOPathIterKernel_eq`, `tendsto_dunklHOPathKernelN`: short-time step kernel,
  midpoint-approximation path-integral kernel, and `N → ∞` convergence (`\eqref{KPIHO}`).
* `dunklHOKernel_schrodinger_pde`: time-dependent Dunkl-Schrödinger PDE for `dunklHOKernel`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2312_12895

private lemma cpow_div_I_factor {a : ℝ} (ha : 0 ≤ a) (m c : ℂ) :
    (m * (a : ℂ) / Complex.I) ^ c = ((a : ℂ) ^ c) * (m / Complex.I) ^ c := by
  rw [show m * (a : ℂ) / Complex.I = (a : ℂ) * (m / Complex.I) by ring,
    TauCeti.ofReal_mul_cpow ha]

/-! ### 3. Exact Semigroup Iteration and Short-Time Path Integral (`\eqref{KPIHO2}`,
  `\eqref{KPIHO}`) -/

/-- `N`-step iterated exact harmonic oscillator kernel against `dunklMeasure ν`
(`\eqref{KPIHO2}`). -/
def dunklHOExactIterKernel (ν ħ ω ε : ℝ) (m : ℂ) : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 0
  | 1, x, y => dunklHOKernel ν ħ ω ε m x y
  | n + 2, x, y =>
    ∫ z, dunklHOKernel ν ħ ω ε m x z * dunklHOExactIterKernel ν ħ ω ε m (n + 1) z y
      ∂(dunklMeasure ν)

/-- Definitional unfolding of `dunklHOExactIterKernel`. -/
theorem dunklHOExactIterKernel_def (ν ħ ω ε : ℝ) (m : ℂ) (n : ℕ) (x y : ℝ) :
    dunklHOExactIterKernel ν ħ ω ε m n x y =
      match n with
      | 0 => 0
      | 1 => dunklHOKernel ν ħ ω ε m x y
      | k + 2 =>
        ∫ z, dunklHOKernel ν ħ ω ε m x z * dunklHOExactIterKernel ν ħ ω ε m (k + 1) z y
          ∂(dunklMeasure ν) := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

private lemma dunklHOExactIterKernel_mul_eq {ν : ℝ} (hν : -1 / 2 < ν) {ħ ω ε : ℝ} (hħ : 0 < ħ)
    (hω : 0 < ω) (hε : 0 < ε) {m : ℂ} (hm : 0 < m.im) :
    ∀ {n : ℕ}, 1 ≤ n → (n : ℝ) * (ω * ε) < Real.pi → ∀ x y : ℝ,
      dunklHOExactIterKernel ν ħ ω ε m n x y = dunklHOKernel ν ħ ω ((n : ℝ) * ε) m x y
  | 0, hn, _, _, _ => absurd hn (by decide)
  | 1, _, _, x, y => by rw [dunklHOExactIterKernel_def, Nat.cast_one, one_mul]
  | n + 2, _, hlt, x, y => by
      have hωε : 0 < ω * ε := mul_pos hω hε
      have hlt' : ((n + 1 : ℕ) : ℝ) * (ω * ε) < Real.pi := by push_cast at hlt ⊢; linarith
      have ih := dunklHOExactIterKernel_mul_eq hν hħ hω hε hm (Nat.succ_le_succ n.zero_le) hlt'
      rw [dunklHOExactIterKernel_def]
      simp_rw [ih]
      have ht₁ : 0 < ((n + 1 : ℕ) : ℝ) * ε := mul_pos (Nat.cast_pos.mpr n.succ_pos) hε
      have hsum : ω * (((n + 1 : ℕ) : ℝ) * ε + ε) < Real.pi := by push_cast at hlt ⊢; linarith
      rw [← dunklHOKernel_add hν hħ hω ht₁ hε hsum hm x y]
      congr 1; push_cast; ring

/-- Exact `N`-step evaluation of `\eqref{KPIHO2}`: for every `N ≥ 1` and `0 < ω * t < π`,
the `N`-fold convolution of `K^{HO}(·, ·; t / N)` equals `K^{HO}(x, y; t)`. -/
theorem dunklHOExactIterKernel_eq {ν : ℝ} (hν : -1 / 2 < ν) {ħ ω t : ℝ} (hħ : 0 < ħ)
    (hω : 0 < ω) (ht : 0 < t) (hωt : ω * t < Real.pi) {m : ℂ} (hm : 0 < m.im) {N : ℕ}
    (hN : 1 ≤ N) (x y : ℝ) :
    dunklHOExactIterKernel ν ħ ω (t / (N : ℝ)) m N x y = dunklHOKernel ν ħ ω t m x y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hε : 0 < t / (N : ℝ) := div_pos ht hNpos
  have hlt : (N : ℝ) * (ω * (t / (N : ℝ))) < Real.pi := by
    rwa [show (N : ℝ) * (ω * (t / (N : ℝ))) = ω * t by field_simp [hNpos.ne']]
  rw [dunklHOExactIterKernel_mul_eq hν hħ hω hε hm hN hlt x y,
    mul_div_cancel₀ t hNpos.ne']

/-- Exact `N → ∞` limit of the exact-step path integral (`\eqref{KPIHO2}`). -/
theorem tendsto_dunklHOExactIterKernel {ν : ℝ} (hν : -1 / 2 < ν) {ħ ω t : ℝ} (hħ : 0 < ħ)
    (hω : 0 < ω) (ht : 0 < t) (hωt : ω * t < Real.pi) {m : ℂ} (hm : 0 < m.im) (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ dunklHOExactIterKernel ν ħ ω (t / (N : ℝ)) m N x y) atTop
      (𝓝 (dunklHOKernel ν ħ ω t m x y)) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun _ hN ↦
    (dunklHOExactIterKernel_eq hν hħ hω ht hωt hm hN x y).symm⟩)

/-- Short-time arithmetic-mean harmonic oscillator step kernel (LHS of `\eqref{Khoshort}`). -/
def dunklHOPathStepKernel (ν ħ ω ε : ℝ) (m : ℂ) (x y : ℝ) : ℂ :=
  dunklFreeKernel ν ħ ε m x y *
    Complex.exp (-(Complex.I * m * (ω : ℂ) ^ 2 / (4 * (ħ : ℂ))) *
      ((x ^ 2 + y ^ 2 : ℝ) : ℂ) * (ε : ℂ))

/-- Definitional unfolding of `dunklHOPathStepKernel`. -/
theorem dunklHOPathStepKernel_def (ν ħ ω ε : ℝ) (m : ℂ) (x y : ℝ) :
    dunklHOPathStepKernel ν ħ ω ε m x y =
      dunklFreeKernel ν ħ ε m x y *
        Complex.exp (-(Complex.I * m * (ω : ℂ) ^ 2 / (4 * (ħ : ℂ))) *
          ((x ^ 2 + y ^ 2 : ℝ) : ℂ) * (ε : ℂ)) := by rfl

/-- Exact algebraic short-time step identity (`\eqref{Khoshort}`). -/
theorem dunklHO_shortTime_step_eq (ν : ℝ) {ħ ε : ℝ} (hħ : 0 < ħ) (hε : 0 < ε) (ω : ℝ)
    {m : ℂ} (hm : m ≠ 0) (x y : ℝ) :
    dunklHOPathStepKernel ν ħ ω ε m x y =
      ((dunklNormConst ν)⁻¹ : ℂ) *
        (m / (Complex.I * (ħ : ℂ) * (ε : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I / (ħ : ℂ) * (m / (2 * (ε : ℂ))) *
          ((x ^ 2 + y ^ 2 : ℝ) : ℂ) * ((1 - ω ^ 2 * ε ^ 2 / 2 : ℝ) : ℂ)) *
        dunklKernel ν (m * ((x * y : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (ε : ℂ))) := by
  have hħε : 0 < ħ * ε := mul_pos hħ hε
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  rw [dunklHOPathStepKernel_def, dunklFreeKernel_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hħε, hm⟩ h]
  have h1 : Complex.I * ((ħ * ε : ℝ) : ℂ) = Complex.I * (ħ : ℂ) * (ε : ℂ) := by push_cast; ring
  have hexp :
      -m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * ε : ℝ) : ℂ)) +
        -(Complex.I * m * (ω : ℂ) ^ 2 / (4 * (ħ : ℂ))) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) * (ε : ℂ) =
      Complex.I / (ħ : ℂ) * (m / (2 * (ε : ℂ))) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) *
        ((1 - ω ^ 2 * ε ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.I_ne_zero, hħC, hεC]; rw [Complex.I_sq]; ring
  rw [h1]
  calc _ = ((dunklNormConst ν)⁻¹ : ℂ) *
        (m / (Complex.I * (ħ : ℂ) * (ε : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
        (Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * ε : ℝ) : ℂ))) *
          Complex.exp (-(Complex.I * m * (ω : ℂ) ^ 2 / (4 * (ħ : ℂ))) *
            ((x ^ 2 + y ^ 2 : ℝ) : ℂ) * (ε : ℂ))) *
        dunklKernel ν (m * ((x * y : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (ε : ℂ))) := by ring
    _ = _ := by rw [← Complex.exp_add, hexp]

/-- First short-time trigonometric approximation in `\eqref{stappox}`:
`ε / (sin (ω ε) / ω) - 1 = O(ε^2)` as `ε → 0⁺`. -/
theorem sin_div_omega_approx {ω : ℝ} (hω : 0 < ω) :
    (fun ε : ℝ ↦ ε / (Real.sin (ω * ε) / ω) - 1) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (ω ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos zero_lt_one hω)] with ε ⟨hε, hεlt⟩
  have hu : 0 < ω * ε := mul_pos hω hε
  have hu1 : ω * ε < 1 := (lt_div_iff₀' hω).mp hεlt
  have hbd := Real.sin_bound (x := ω * ε) (by rw [abs_of_pos hu]; exact hu1.le)
  have hsin_lt : Real.sin (ω * ε) ≤ ω * ε := (Real.sin_lt hu).le
  have hdiff : |ω * ε - Real.sin (ω * ε)| ≤ (ω * ε) ^ 3 / 4 := by
    have h1 : |Real.sin (ω * ε) - (ω * ε - (ω * ε) ^ 3 / 6)| ≤ (ω * ε) ^ 5 / 100 := by
      simpa [abs_of_pos hu] using hbd
    have h2 : (ω * ε) ^ 5 / 100 ≤ (ω * ε) ^ 3 / 12 := by
      have : (ω * ε) ^ 5 ≤ (ω * ε) ^ 3 :=
        pow_le_pow_of_le_one hu.le hu1.le (by norm_num)
      have hpos : 0 ≤ (ω * ε) ^ 3 := by positivity
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hsin_lt)]
    linarith [(abs_le.mp h1).1]
  have hsin_lb : ω * ε / 2 ≤ Real.sin (ω * ε) := by
    have h3 : (ω * ε) ^ 3 / 4 ≤ ω * ε / 2 := by nlinarith [sq_nonneg (ω * ε)]
    linarith [abs_of_nonneg (sub_nonneg.mpr hsin_lt) ▸ hdiff]
  have hsin_pos : 0 < Real.sin (ω * ε) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε),
    show ε / (Real.sin (ω * ε) / ω) - 1 = (ω * ε - Real.sin (ω * ε)) / Real.sin (ω * ε) by
      rw [div_div_eq_mul_div, div_sub_one hsin_pos.ne']; ring,
    abs_div, abs_of_pos hsin_pos, div_le_iff₀ hsin_pos]
  calc |ω * ε - Real.sin (ω * ε)| ≤ (ω * ε) ^ 3 / 4 := hdiff
    _ = ω ^ 2 * ε ^ 2 * (ω * ε / 4) := by ring
    _ ≤ ω ^ 2 * ε ^ 2 * (ω * ε / 2) := by gcongr; linarith
    _ ≤ ω ^ 2 * ε ^ 2 * Real.sin (ω * ε) := by gcongr

/-- Second short-time trigonometric approximation in `\eqref{stappox}`:
`(1 - ω^2 ε^2 / 2) / cos (ω ε) - 1 = O(ε^2)` as `ε → 0⁺`. -/
theorem cos_quadratic_approx {ω : ℝ} (hω : 0 < ω) :
    (fun ε : ℝ ↦ (1 - ω ^ 2 * ε ^ 2 / 2) / Real.cos (ω * ε) - 1) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (ω ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos (show (0 : ℝ) < 1 / 2 by norm_num) hω)] with ε ⟨hε, hεlt⟩
  have hu : 0 < ω * ε := mul_pos hω hε
  have hu1 : ω * ε < 1 / 2 := (lt_div_iff₀' hω).mp hεlt
  have hbd := Real.cos_bound (x := ω * ε) (by rw [abs_of_pos hu]; linarith)
  have h1 : |Real.cos (ω * ε) - (1 - (ω * ε) ^ 2 / 2)| ≤ (ω * ε) ^ 4 * (5 / 96) := by
    simpa [abs_of_pos hu] using hbd
  have hcos_lb : 1 / 2 ≤ Real.cos (ω * ε) := by
    have hlo := (abs_le.mp h1).1
    have h2 : (ω * ε) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hu.le hu1.le 2
    have h4 : (ω * ε) ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ hu.le hu1.le 4
    linarith
  have hcos_pos : 0 < Real.cos (ω * ε) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε),
    show (1 - ω ^ 2 * ε ^ 2 / 2) / Real.cos (ω * ε) - 1 =
      -(Real.cos (ω * ε) - (1 - (ω * ε) ^ 2 / 2)) / Real.cos (ω * ε) by
      field_simp [hcos_pos.ne']; ring,
    abs_div, abs_neg, abs_of_pos hcos_pos, div_le_iff₀ hcos_pos]
  calc |Real.cos (ω * ε) - (1 - (ω * ε) ^ 2 / 2)| ≤ (ω * ε) ^ 4 * (5 / 96) := h1
    _ = ω ^ 2 * ε ^ 2 * ((ω * ε) ^ 2 * (5 / 96)) := by ring
    _ ≤ ω ^ 2 * ε ^ 2 * (1 / 2) := by gcongr; nlinarith
    _ ≤ ω ^ 2 * ε ^ 2 * Real.cos (ω * ε) := by gcongr

/-- `n`-step iterated integral of the arithmetic-mean harmonic oscillator step kernel against
`dunklMeasure ν` (`\eqref{KPIHO}`). -/
def dunklHOPathIterKernel (ν ħ ω ε : ℝ) (m : ℂ) : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 0
  | 1, x, y => dunklHOPathStepKernel ν ħ ω ε m x y
  | n + 2, x, y =>
    ∫ z, dunklHOPathStepKernel ν ħ ω ε m x z *
      dunklHOPathIterKernel ν ħ ω ε m (n + 1) z y ∂(dunklMeasure ν)

/-- Definitional unfolding of `dunklHOPathIterKernel`. -/
theorem dunklHOPathIterKernel_def (ν ħ ω ε : ℝ) (m : ℂ) (n : ℕ) (x y : ℝ) :
    dunklHOPathIterKernel ν ħ ω ε m n x y =
      match n with
      | 0 => 0
      | 1 => dunklHOPathStepKernel ν ħ ω ε m x y
      | k + 2 =>
        ∫ z, dunklHOPathStepKernel ν ħ ω ε m x z *
          dunklHOPathIterKernel ν ħ ω ε m (k + 1) z y ∂(dunklMeasure ν) := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- `N`-slice time-sliced Feynman path integral kernel for the harmonic oscillator
(`\eqref{KPIHO}`) with slice duration `ε = t / N`. -/
def dunklHOPathKernelN (ν ħ ω t : ℝ) (m : ℂ) (N : ℕ) (x y : ℝ) : ℂ :=
  dunklHOPathIterKernel ν ħ ω (t / (N : ℝ)) m N x y

/-- Definitional unfolding of `dunklHOPathKernelN`. -/
theorem dunklHOPathKernelN_def (ν ħ ω t : ℝ) (m : ℂ) (N : ℕ) (x y : ℝ) :
    dunklHOPathKernelN ν ħ ω t m N x y = dunklHOPathIterKernel ν ħ ω (t / (N : ℝ)) m N x y := by
  rfl

/-- **Exact finite-`n` closed form for the arithmetic-mean path integral**: for `0 < ω * ε < 2`,
letting `θ = arccos (1 - ω^2 ε^2 / 2)`, `ω' = sin θ / ε`, and `τ' = θ / ω'`, every `n ≥ 1` with
`n * θ < π` satisfies `dunklHOPathIterKernel ν ħ ω ε m n x y = dunklHOKernel ν ħ ω' (n * τ') m x y`.
-/
theorem dunklHOPathIterKernel_eq {ν : ℝ} (hν : -1 / 2 < ν) {ħ ω ε : ℝ} (hħ : 0 < ħ) (hω : 0 < ω)
    (hε : 0 < ε) (hωε : ω * ε < 2) {m : ℂ} (hm : 0 < m.im) :
    ∀ {n : ℕ}, 1 ≤ n →
      (n : ℝ) * Real.arccos (1 - ω ^ 2 * ε ^ 2 / 2) < Real.pi → ∀ x y : ℝ,
      let θ : ℝ := Real.arccos (1 - ω ^ 2 * ε ^ 2 / 2)
      let ω' : ℝ := Real.sin θ / ε
      let τ' : ℝ := θ / ω'
      dunklHOPathIterKernel ν ħ ω ε m n x y = dunklHOKernel ν ħ ω' ((n : ℝ) * τ') m x y
  | 0, hn, _, _, _ => absurd hn (by decide)
  | 1, _, _, x, y => by
      dsimp only
      have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
      have hsq : 0 < ω ^ 2 * ε ^ 2 ∧ ω ^ 2 * ε ^ 2 < 4 := by
        have h1 : 0 < ω * ε := mul_pos hω hε
        exact ⟨by nlinarith, by nlinarith⟩
      have harg : -1 < 1 - ω ^ 2 * ε ^ 2 / 2 ∧ 1 - ω ^ 2 * ε ^ 2 / 2 < 1 := by
        constructor <;> linarith
      set θ : ℝ := Real.arccos (1 - ω ^ 2 * ε ^ 2 / 2)
      have hθ_pos : 0 < θ := by
        rw [← Real.arccos_one]; exact Real.arccos_lt_arccos harg.1.le harg.2 le_rfl
      have hθ_lt : θ < Real.pi := by
        rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl harg.1 harg.2.le
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      set ω' : ℝ := Real.sin θ / ε
      have hω' : 0 < ω' := div_pos hsin hε
      set τ' : ℝ := θ / ω'
      have hτ' : 0 < τ' := div_pos hθ_pos hω'
      have hω'τ' : ω' * τ' = θ := mul_div_cancel₀ θ hω'.ne'
      have hsin_div : Real.sin θ / ω' = ε := div_div_cancel₀ hsin.ne'
      simp only [dunklHOPathIterKernel_def, Nat.cast_one, one_mul]
      rw [dunklHOPathStepKernel_def,
        dunklHOKernel_eq_rescaled_free ν hħ hω' hτ' (hω'τ'.symm ▸ hsin) hm0 x y,
        hω'τ', hsin_div, Real.cos_arccos harg.1.le harg.2.le, mul_comm]
      congr 2
      have halg : ω' * ((1 - ω ^ 2 * ε ^ 2 / 2 - 1) / Real.sin θ) = -(ω ^ 2 * ε / 2) := by
        dsimp only [ω']; field_simp [hε.ne', hsin.ne']; ring
      have halgC : (ω' : ℂ) * (((1 - ω ^ 2 * ε ^ 2 / 2 - 1) / Real.sin θ : ℝ) : ℂ) =
          -((ω : ℂ) ^ 2 * (ε : ℂ) / 2) := by
        exact_mod_cast halg
      refine Eq.symm ?_
      calc Complex.I * m * (ω' : ℂ) / (2 * (ħ : ℂ)) *
            (((1 - ω ^ 2 * ε ^ 2 / 2 - 1) / Real.sin θ : ℝ) : ℂ) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)
          = Complex.I * m / (2 * (ħ : ℂ)) *
              ((ω' : ℂ) * (((1 - ω ^ 2 * ε ^ 2 / 2 - 1) / Real.sin θ : ℝ) : ℂ)) *
              ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by ring
        _ = _ := by rw [halgC]; ring
  | n + 2, _, hlt, x, y => by
      dsimp only
      have hsq : 0 < ω ^ 2 * ε ^ 2 ∧ ω ^ 2 * ε ^ 2 < 4 := by
        have h1 : 0 < ω * ε := mul_pos hω hε
        exact ⟨by nlinarith, by nlinarith⟩
      have harg : -1 < 1 - ω ^ 2 * ε ^ 2 / 2 ∧ 1 - ω ^ 2 * ε ^ 2 / 2 < 1 := by
        constructor <;> linarith
      set θ : ℝ := Real.arccos (1 - ω ^ 2 * ε ^ 2 / 2)
      have hθ_pos : 0 < θ := by
        rw [← Real.arccos_one]; exact Real.arccos_lt_arccos harg.1.le harg.2 le_rfl
      have hθ_lt : θ < Real.pi := by
        rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl harg.1 harg.2.le
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      set ω' : ℝ := Real.sin θ / ε
      have hω' : 0 < ω' := div_pos hsin hε
      set τ' : ℝ := θ / ω'
      have hτ' : 0 < τ' := div_pos hθ_pos hω'
      have h1 := dunklHOPathIterKernel_eq hν hħ hω hε hωε hm (n := 1) le_rfl
        (by simpa using hθ_lt)
      have hlt' : ((n + 1 : ℕ) : ℝ) * θ < Real.pi := by push_cast at hlt ⊢; linarith
      have ih := dunklHOPathIterKernel_eq hν hħ hω hε hωε hm (Nat.succ_le_succ n.zero_le) hlt'
      rw [dunklHOPathIterKernel_def]
      have hcongr : ∀ z : ℝ, dunklHOPathStepKernel ν ħ ω ε m x z *
          dunklHOPathIterKernel ν ħ ω ε m (n + 1) z y =
          dunklHOKernel ν ħ ω' τ' m x z *
            dunklHOKernel ν ħ ω' (((n + 1 : ℕ) : ℝ) * τ') m z y := fun z ↦ by
        have hs1 := h1 x z; dsimp only at hs1
        simp only [dunklHOPathIterKernel_def, Nat.cast_one, one_mul] at hs1
        have hsn := ih z y; dsimp only at hsn; rw [hs1, hsn]
      simp_rw [hcongr]
      have hsum : ω' * (((n + 1 : ℕ) : ℝ) * τ' + τ') < Real.pi := by
        have : ω' * (((n + 1 : ℕ) : ℝ) * τ' + τ') = ((n + 2 : ℕ) : ℝ) * θ := by
          dsimp [τ']; push_cast; field_simp [hω'.ne']; ring
        rwa [this]
      rw [← dunklHOKernel_add hν hħ hω' (mul_pos (Nat.cast_pos.mpr n.succ_pos) hτ') hτ' hsum hm
        x y]
      congr 1; push_cast; ring

/-- **Exact `N → ∞` convergence of the Feynman path integral (`\eqref{KPIHO}`)** for the
Wigner-Dunkl harmonic oscillator: for ALL `-1 / 2 < ν`, `0 < ħ`, `0 < ω`, `0 < t`,
`ω * t < π`, `0 < m.im`, and ALL `x, y : ℝ`,
`dunklHOPathKernelN ν ħ ω t m N x y → dunklHOKernel ν ħ ω t m x y`. -/
theorem tendsto_dunklHOPathKernelN {ν : ℝ} (hν : -1 / 2 < ν) {ħ ω t : ℝ} (hħ : 0 < ħ)
    (hω : 0 < ω) (ht : 0 < t) (hωt : ω * t < Real.pi) {m : ℂ} (hm : 0 < m.im) (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ dunklHOPathKernelN ν ħ ω t m N x y) atTop
      (𝓝 (dunklHOKernel ν ħ ω t m x y)) := by
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  let ε : ℕ → ℝ := fun N ↦ t / (N : ℝ)
  let θ : ℕ → ℝ := fun N ↦ Real.arccos (1 - ω ^ 2 * (ε N) ^ 2 / 2)
  let ω' : ℕ → ℝ := fun N ↦ Real.sin (θ N) / ε N
  let T' : ℕ → ℝ := fun N ↦ (N : ℝ) * (θ N / ω' N)
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul t
  have hωε_small : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 0 < ε N ∧ ω * ε N < 2 := by
    have hlt2 : ∀ᶠ N : ℕ in atTop, ω * ε N < 2 :=
      (by simpa using hε0.const_mul ω : Tendsto (fun N ↦ ω * ε N) atTop (𝓝 0)).eventually
        (Iio_mem_nhds two_pos)
    filter_upwards [eventually_ge_atTop 1, hlt2] with N hN h2
    exact ⟨hN, div_pos ht (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)), h2⟩
  have hsin_eq : ∀ᶠ N : ℕ in atTop,
      Real.sin (θ N) = ω * ε N * Real.sqrt (1 - ω ^ 2 * (ε N) ^ 2 / 4) := by
    filter_upwards [hωε_small] with N ⟨_, hεN, h2⟩
    have hsq : 0 < ω ^ 2 * (ε N) ^ 2 ∧ ω ^ 2 * (ε N) ^ 2 < 4 := by
      have h1 : 0 < ω * ε N := mul_pos hω hεN
      exact ⟨by nlinarith, by nlinarith⟩
    have harg : -1 < 1 - ω ^ 2 * (ε N) ^ 2 / 2 ∧ 1 - ω ^ 2 * (ε N) ^ 2 / 2 < 1 := by
      constructor <;> linarith
    have hθ_pos : 0 < θ N := by
      rw [← Real.arccos_one]; exact Real.arccos_lt_arccos harg.1.le harg.2 le_rfl
    have hθ_lt : θ N < Real.pi := by
      rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl harg.1 harg.2.le
    have hs_pos : 0 < Real.sin (θ N) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    refine (sq_eq_sq₀ hs_pos.le (by positivity)).mp ?_
    rw [Real.sin_sq, Real.cos_arccos harg.1.le harg.2.le, mul_pow,
      Real.sq_sqrt (by linarith)]; ring
  have hω'_lim : Tendsto ω' atTop (𝓝 ω) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 - ω ^ 2 * (ε N) ^ 2 / 4) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (((hε0.pow 2).const_mul (ω ^ 2)).div_const 4)
    have hlim : Tendsto (fun N : ℕ ↦ ω * Real.sqrt (1 - ω ^ 2 * (ε N) ^ 2 / 4)) atTop (𝓝 ω) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h1).const_mul ω
    refine hlim.congr' ?_
    filter_upwards [hωε_small, hsin_eq] with N ⟨_, hεN, _⟩ hseq
    dsimp only [ω']; rw [hseq]; field_simp [hεN.ne']
  have hθ0 : Tendsto θ atTop (𝓝[>] 0) := by
    have harg : Tendsto (fun N : ℕ ↦ 1 - ω ^ 2 * (ε N) ^ 2 / 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (((hε0.pow 2).const_mul (ω ^ 2)).div_const 2)
    have hθ_lim : Tendsto θ atTop (𝓝 0) := by
      simpa [θ, Real.arccos_one, Function.comp_def] using
        Real.continuous_arccos.continuousAt.tendsto.comp harg
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_lim ?_
    filter_upwards [hωε_small] with N ⟨_, hεN, h2⟩
    have h1 : 0 < ω * ε N := mul_pos hω hεN
    have harg_ge : -1 ≤ 1 - ω ^ 2 * (ε N) ^ 2 / 2 := by nlinarith
    have harg_lt : 1 - ω ^ 2 * (ε N) ^ 2 / 2 < 1 := by nlinarith
    rw [← Real.arccos_one]; exact Real.arccos_lt_arccos harg_ge harg_lt le_rfl
  have hslope : Tendsto (fun N : ℕ ↦ Real.sin (θ N) / θ N) atTop (𝓝 1) := by
    have hsin_slope : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
      rw [Real.cos_zero] at h
      exact h.congr fun u ↦ by simp [slope_def_field, Real.sin_zero]
    exact hsin_slope.comp (hθ0.mono_right (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))
  have hT'_lim : Tendsto T' atTop (𝓝 t) := by
    have hq : Tendsto (fun N : ℕ ↦ t / (Real.sin (θ N) / θ N)) atTop (𝓝 t) := by
      simpa [Pi.div_def, div_one] using (tendsto_const_nhds (x := t)).div hslope one_ne_zero
    refine hq.congr' ?_
    filter_upwards [hωε_small] with N ⟨hN, hεN, h2⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have h1 : 0 < ω * ε N := mul_pos hω hεN
    have harg : -1 < 1 - ω ^ 2 * (ε N) ^ 2 / 2 ∧ 1 - ω ^ 2 * (ε N) ^ 2 / 2 < 1 := by
      constructor <;> nlinarith
    have hθN : 0 < θ N := by
      rw [← Real.arccos_one]; exact Real.arccos_lt_arccos harg.1.le harg.2 le_rfl
    have hsN : 0 < Real.sin (θ N) :=
      Real.sin_pos_of_pos_of_lt_pi hθN (by
        rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl harg.1 harg.2.le)
    dsimp only [T', ω', ε]; field_simp [hN_pos.ne', hθN.ne', hsN.ne']
  have hNθ_lt : ∀ᶠ N : ℕ in atTop, (N : ℝ) * θ N < Real.pi := by
    have hprod_lim : Tendsto (fun N : ℕ ↦ ω' N * T' N) atTop (𝓝 (ω * t)) :=
      hω'_lim.mul hT'_lim
    filter_upwards [hprod_lim.eventually (Iio_mem_nhds hωt), hωε_small] with N hlt ⟨_, hεN, h2⟩
    have h1 : 0 < ω * ε N := mul_pos hω hεN
    have harg : -1 < 1 - ω ^ 2 * (ε N) ^ 2 / 2 ∧ 1 - ω ^ 2 * (ε N) ^ 2 / 2 < 1 := by
      constructor <;> nlinarith
    have hsN : 0 < Real.sin (θ N) := Real.sin_pos_of_pos_of_lt_pi
      (by rw [← Real.arccos_one]; exact Real.arccos_lt_arccos harg.1.le harg.2 le_rfl)
      (by rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl harg.1 harg.2.le)
    have hω'N : 0 < ω' N := div_pos hsN hεN
    have heq : ω' N * T' N = (N : ℝ) * θ N := by dsimp [T']; field_simp [hω'N.ne']
    rwa [heq] at hlt
  have hker_lim := (continuousAt_dunklHOKernel_param hν hħ hω ht hωt hm0 x y).tendsto.comp
    (hω'_lim.prodMk_nhds hT'_lim)
  refine hker_lim.congr' ?_
  filter_upwards [hωε_small, hNθ_lt] with N ⟨hN, hεN, h2⟩ hlt
  exact (dunklHOPathIterKernel_eq hν hħ hω hεN h2 hm hN hlt x y).symm

/-! ### 4. Real-Time Dunkl-HO Schrödinger PDE (`\eqref{KHO}`) -/


private lemma dunklDeriv_exp_sq_mul_dunklKernel {ν : ℝ} (hν : -1 / 2 < ν) (α β : ℂ) (z : ℝ) :
    dunklDeriv ν (fun r : ℝ ↦ Complex.exp (α * (r : ℂ) ^ 2) * dunklKernel ν (β * (r : ℂ))) z =
      (2 * α * (z : ℂ) + β) * (Complex.exp (α * (z : ℂ) ^ 2) * dunklKernel ν (β * (z : ℂ))) := by
  have he : HasDerivAt (fun r : ℝ ↦ Complex.exp (α * (r : ℂ) ^ 2))
      (2 * α * (z : ℂ) * Complex.exp (α * (z : ℂ) ^ 2)) z := by
    have h1 : HasDerivAt (fun r : ℝ ↦ α * (r : ℂ) ^ 2) (2 * α * (z : ℂ)) z := by
      have h2 := ((hasDerivAt_pow 2 (z : ℂ)).comp_ofReal).const_mul α
      exact h2.congr_deriv (by ring)
    exact h1.cexp.congr_deriv (by ring)
  have hk : DifferentiableAt ℝ (fun r : ℝ ↦ dunklKernel ν (β * (r : ℂ))) z :=
    (((differentiable_dunklKernel hν (β * (z : ℂ))).comp (z : ℂ)
      (differentiableAt_id.const_mul β)).hasDerivAt.comp_ofReal).differentiableAt
  have hmul : deriv (fun r : ℝ ↦ Complex.exp (α * (r : ℂ) ^ 2) * dunklKernel ν (β * (r : ℂ))) z =
      2 * α * (z : ℂ) * Complex.exp (α * (z : ℂ) ^ 2) * dunklKernel ν (β * (z : ℂ)) +
        Complex.exp (α * (z : ℂ) ^ 2) * deriv (fun r : ℝ ↦ dunklKernel ν (β * (r : ℂ))) z :=
    (he.mul hk.hasDerivAt).deriv
  by_cases hz : z = 0
  · subst hz
    rw [dunklDeriv_zero, hmul, Complex.ofReal_zero, mul_zero, zero_mul, zero_mul, zero_add,
      zero_pow two_ne_zero, mul_zero, Complex.exp_zero, one_mul, one_mul, zero_add]
    have h0 := dunklDiff_dunklKernel_real_zero hν β
    push_cast; exact h0
  · rw [dunklDeriv_of_ne_zero ν _ hz, hmul, Complex.ofReal_neg, neg_sq]
    have heig := dunklDiff_dunklKernel_real hν β hz
    rw [Complex.ofReal_neg] at heig
    linear_combination Complex.exp (α * (z : ℂ) ^ 2) * heig

/-- **Real-time Dunkl harmonic oscillator Schrödinger PDE (`\eqref{KHO}`)**: for `-1 / 2 < ν`,
`0 < ħ`, `0 < ω`, `0 < t`, `ω * t < π`, `m ≠ 0`, `x ≠ 0`, and all `y : ℝ`,
`i ħ ∂_t K^{HO} = H_ν K^{HO} + (m ω^2 x^2 / 2) K^{HO}`. -/
theorem dunklHOKernel_schrodinger_pde {ν : ℝ} (hν : -1 / 2 < ν) {ħ ω t m : ℝ}
    (hħ : 0 < ħ) (hω : 0 < ω) (ht : 0 < t) (hωt : ω * t < Real.pi) (hm : m ≠ 0)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    Complex.I * (ħ : ℂ) * deriv (fun s ↦ dunklHOKernel ν ħ ω s (m : ℂ) x y) t =
      dunklFreeHamExpr ħ m ν (fun z ↦ dunklHOKernel ν ħ ω t (m : ℂ) z y) x +
        ((m : ℂ) / 2) * ((ω : ℂ) ^ 2 * (x : ℂ) ^ 2) * dunklHOKernel ν ħ ω t (m : ℂ) x y := by
  have hs : 0 < Real.sin (ω * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ht) hωt
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hsC : (Real.sin (ω * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let s0 : ℝ := Real.sin (ω * t); let c0 : ℝ := Real.cos (ω * t)
  let κ : ℂ := (m : ℂ) * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (s0 : ℂ))
  let α : ℂ := Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ)) * ((c0 / s0 : ℝ) : ℂ)
  let β : ℂ := κ * (y : ℂ)
  let C_x : ℂ := ((dunklNormConst ν)⁻¹ : ℂ) * κ ^ ((ν + 1 / 2 : ℝ) : ℂ) *
    Complex.exp (α * (y : ℂ) ^ 2)
  have hKx : (fun z : ℝ ↦ dunklHOKernel ν ħ ω t (m : ℂ) z y) =
      fun z : ℝ ↦ C_x * (Complex.exp (α * (z : ℂ) ^ 2) * dunklKernel ν (β * (z : ℂ))) := by
    ext z
    rw [dunklHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hħ, hω, ht, hs, hmC⟩ h]
    dsimp only [C_x, α, β, κ, s0, c0]
    have h1 : Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ)) *
          ((z ^ 2 + y ^ 2 : ℝ) : ℂ) * ((Real.cos (ω * t) / Real.sin (ω * t) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ)) *
            ((Real.cos (ω * t) / Real.sin (ω * t) : ℝ) : ℂ) * (y : ℂ) ^ 2) *
          Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ)) *
            ((Real.cos (ω * t) / Real.sin (ω * t) : ℝ) : ℂ) * (z : ℂ) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, show (m : ℂ) * (ω : ℂ) * ((z * y : ℝ) : ℂ) /
        (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ)) =
        (m : ℂ) * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ)) * (y : ℂ) * (z : ℂ) by
        push_cast; ring]
    ring
  let u : ℝ → ℂ := fun z ↦ Complex.exp (α * (z : ℂ) ^ 2) * dunklKernel ν (β * (z : ℂ))
  have hD1 : dunklDeriv ν (fun z : ℝ ↦ dunklHOKernel ν ħ ω t (m : ℂ) z y) =
      fun z : ℝ ↦ C_x * ((2 * α * (z : ℂ) + β) * u z) := by
    rw [hKx]; change dunklDeriv ν (C_x • u) = _; rw [dunklDeriv_smul]
    ext z; exact congrArg (C_x * ·) (dunklDeriv_exp_sq_mul_dunklKernel hν α β z)
  have hu_diff : DifferentiableAt ℝ u x :=
    ((by fun_prop : Differentiable ℝ fun z : ℝ ↦ Complex.exp (α * (z : ℂ) ^ 2)) x).mul
      ((((differentiable_dunklKernel hν (β * (x : ℂ))).comp (x : ℂ)
        (differentiableAt_id.const_mul β)).hasDerivAt.comp_ofReal).differentiableAt)
  have hD2 : dunklDeriv ν (dunklDeriv ν (fun z : ℝ ↦ dunklHOKernel ν ħ ω t (m : ℂ) z y)) x =
      C_x * (((2 * α * (x : ℂ) + β) ^ 2 + 2 * α) * u x + 4 * (ν : ℂ) * α * u (-x)) := by
    rw [hD1]
    have hmul : HasDerivAt (fun z : ℝ ↦ (2 * α * (z : ℂ) + β) * u z)
        (2 * α * u x + (2 * α * (x : ℂ) + β) * deriv u x) x :=
      (((Complex.ofRealCLM.hasDerivAt.const_mul (2 * α)).add_const β).congr_deriv
        (by simp)).mul hu_diff.hasDerivAt
    have hD_u : deriv u x + (ν : ℂ) / (x : ℂ) * (u x - u (-x)) =
        (2 * α * (x : ℂ) + β) * u x := by
      rw [← dunklDeriv_of_ne_zero ν u hx]; exact dunklDeriv_exp_sq_mul_dunklKernel hν α β x
    change dunklDeriv ν (C_x • fun z : ℝ ↦ (2 * α * (z : ℂ) + β) * u z) x = _
    rw [dunklDeriv_smul, Pi.smul_apply, smul_eq_mul, dunklDeriv_of_ne_zero ν _ hx, hmul.deriv,
      Complex.ofReal_neg]
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hD_u' : (x : ℂ) * deriv u x + (ν : ℂ) * (u x - u (-x)) =
        (x : ℂ) * ((2 * α * (x : ℂ) + β) * u x) := by
      have h1 := congrArg ((x : ℂ) * ·) hD_u
      rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hxC] at h1
    congr 1; field_simp [hxC]; linear_combination (2 * α * (x : ℂ) + β) * hD_u'
  have hdt : deriv (fun r ↦ dunklHOKernel ν ħ ω r (m : ℂ) x y) t =
      C_x * ((-(ν + 1 / 2 : ℂ) * (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) -
        Complex.I * (m : ℂ) * (ω : ℂ) ^ 2 / (2 * (ħ : ℂ) * (s0 : ℂ) ^ 2) *
          ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) * u x -
        (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) * (β * (x : ℂ) * deriv (dunklKernel ν) (β * (x : ℂ))) *
          Complex.exp (α * (x : ℂ) ^ 2)) := by
    have hpos0 : 0 < ω / (ħ * s0) := div_pos hω (mul_pos hħ hs)
    let P_const : ℂ := ((dunklNormConst ν)⁻¹ : ℂ) * ((m : ℂ) / Complex.I) ^ ((ν + 1 / 2 : ℝ) : ℂ)
    let f_pow : ℝ → ℂ := fun r ↦ (((ω / (ħ * Real.sin (ω * r))) ^ (ν + 1 / 2) : ℝ) : ℂ)
    let f_exp : ℝ → ℂ := fun r ↦ Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ)) *
      ((x ^ 2 + y ^ 2 : ℝ) : ℂ) * ((Real.cos (ω * r) / Real.sin (ω * r) : ℝ) : ℂ))
    let f_ker : ℝ → ℂ := fun r ↦ dunklKernel ν ((m : ℂ) * (ω : ℂ) * ((x * y : ℝ) : ℂ) /
      (Complex.I * (ħ : ℂ) * (Real.sin (ω * r) : ℂ)))
    have hopen : IsOpen {r : ℝ | 0 < r ∧ ω * r < Real.pi} :=
      isOpen_Ioi.inter (isOpen_lt (continuous_const.mul continuous_id) continuous_const)
    have hev : (fun r ↦ dunklHOKernel ν ħ ω r (m : ℂ) x y) =ᶠ[𝓝 t]
        fun r ↦ P_const * f_pow r * f_exp r * f_ker r := by
      filter_upwards [hopen.mem_nhds ⟨ht, hωt⟩] with r ⟨hr, hωr⟩
      have hsr : 0 < Real.sin (ω * r) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hω hr) hωr
      have hpr : 0 < ω / (ħ * Real.sin (ω * r)) := div_pos hω (mul_pos hħ hsr)
      rw [dunklHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hħ, hω, hr, hsr, hmC⟩ h]
      dsimp only [P_const, f_pow, f_exp, f_ker]
      rw [show (m : ℂ) * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * r) : ℂ)) =
          (m : ℂ) * ((ω / (ħ * Real.sin (ω * r)) : ℝ) : ℂ) / Complex.I by push_cast; ring,
        cpow_div_I_factor hpr.le, ← Complex.ofReal_cpow hpr.le]; ring
    have hs_d : HasDerivAt (fun r ↦ Real.sin (ω * r)) (ω * c0) t :=
      ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)).congr_deriv
        (by dsimp [c0]; ring)
    have hc_d : HasDerivAt (fun r ↦ Real.cos (ω * r)) (-(ω * s0)) t :=
      ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)).congr_deriv
        (by dsimp [s0]; ring)
    have hrat_d : HasDerivAt (fun r ↦ ω / (ħ * Real.sin (ω * r)))
        (-(ω / (ħ * s0)) * (ω * (c0 / s0))) t :=
      ((hasDerivAt_const t ω).div (hs_d.const_mul ħ) (mul_ne_zero hħ.ne' hs.ne')).congr_deriv
        (by dsimp [s0]; field_simp [hħ.ne', hs.ne']; ring)
    have hpow_d : HasDerivAt f_pow
        ((-(ν + 1 / 2 : ℂ) * (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ)) * f_pow t) t := by
      have hr : HasDerivAt (fun r ↦ (ω / (ħ * Real.sin (ω * r))) ^ (ν + 1 / 2))
          ((ν + 1 / 2) * (ω / (ħ * s0)) ^ (ν + 1 / 2 - 1) *
            (-(ω / (ħ * s0)) * (ω * (c0 / s0)))) t :=
        (hrat_d.rpow_const (Or.inl hpos0.ne')).congr_deriv (by ring)
      have hr' : (ν + 1 / 2) * (ω / (ħ * s0)) ^ (ν + 1 / 2 - 1) *
          (-(ω / (ħ * s0)) * (ω * (c0 / s0))) =
          (-(ν + 1 / 2) * ω * (c0 / s0)) * (ω / (ħ * s0)) ^ (ν + 1 / 2) := by
        have h1 : (ω / (ħ * s0)) ^ (ν + 1 / 2 - 1) * (ω / (ħ * s0)) =
            (ω / (ħ * s0)) ^ (ν + 1 / 2) := by
          rw [← Real.rpow_add_one hpos0.ne']; congr 1; ring
        linear_combination -(ν + 1 / 2) * (ω * (c0 / s0)) * h1
      exact (hr.congr_deriv hr').ofReal_comp.congr_deriv (by dsimp [f_pow, s0]; push_cast; ring)
    have hcot_d : HasDerivAt (fun r ↦ Real.cos (ω * r) / Real.sin (ω * r)) (-(ω / s0 ^ 2)) t := by
      refine (hc_d.div hs_d hs.ne').congr_deriv ?_
      have hcs := Real.cos_sq_add_sin_sq (ω * t)
      change (-(ω * s0) * s0 - c0 * (ω * c0)) / s0 ^ 2 = -(ω / s0 ^ 2)
      have hnum : -(ω * s0) * s0 - c0 * (ω * c0) = -ω * (c0 ^ 2 + s0 ^ 2) := by ring
      rw [hnum, hcs]; ring
    have hexp_d : HasDerivAt f_exp
        ((-(Complex.I * (m : ℂ) * (ω : ℂ) ^ 2 / (2 * (ħ : ℂ) * (s0 : ℂ) ^ 2) *
          ((x ^ 2 + y ^ 2 : ℝ) : ℂ))) * f_exp t) t := by
      have harg_d := hcot_d.ofReal_comp.const_mul
        (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ))
      exact harg_d.cexp.congr_deriv (by dsimp [f_exp]; push_cast; field_simp [hħC, hsC])
    have hker_d : HasDerivAt f_ker
        (-((ω : ℂ) * ((c0 / s0 : ℝ) : ℂ)) * (β * (x : ℂ) * deriv (dunklKernel ν) (β * (x : ℂ))))
        t := by
      have hs0C : (s0 : ℂ) ≠ 0 := hsC
      have harg_d : HasDerivAt (fun r ↦ (m : ℂ) * (ω : ℂ) * ((x * y : ℝ) : ℂ) /
          (Complex.I * (ħ : ℂ) * (Real.sin (ω * r) : ℂ)))
          (-((ω : ℂ) * ((c0 / s0 : ℝ) : ℂ)) * (β * (x : ℂ))) t := by
        have h1 : (fun r ↦ (m : ℂ) * (ω : ℂ) * ((x * y : ℝ) : ℂ) /
            (Complex.I * (ħ : ℂ) * (Real.sin (ω * r) : ℂ))) =
            fun r ↦ ((m : ℂ) * ((x * y : ℝ) : ℂ) / Complex.I) *
              ((ω / (ħ * Real.sin (ω * r)) : ℝ) : ℂ) := by
          ext r; push_cast; ring
        rw [h1]
        exact (hrat_d.ofReal_comp.const_mul _).congr_deriv
          (by dsimp [β, κ]; push_cast; field_simp [Complex.I_ne_zero, hħC, hs0C])
      have harg0 : (m : ℂ) * (ω : ℂ) * ((x * y : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (s0 : ℂ)) =
          β * (x : ℂ) := by dsimp [β, κ]; push_cast; ring
      have hd := ((differentiable_dunklKernel hν _).hasDerivAt).comp t harg_d
      rw [harg0] at hd
      exact hd.congr_deriv (by ring)
    have hprod := (((hpow_d.const_mul P_const).mul hexp_d).mul hker_d).deriv
    rw [hev.deriv_eq,
      show (fun r ↦ P_const * f_pow r * f_exp r * f_ker r) =
        (fun y ↦ P_const * f_pow y) * f_exp * f_ker from rfl,
      hprod]
    have hPf : P_const * f_pow t * f_exp t = C_x * Complex.exp (α * (x : ℂ) ^ 2) := by
      dsimp only [P_const, f_pow, f_exp, C_x, α, κ, s0, c0]
      rw [show (m : ℂ) * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ)) =
          (m : ℂ) * ((ω / (ħ * Real.sin (ω * t)) : ℝ) : ℂ) / Complex.I by push_cast; ring,
        cpow_div_I_factor hpos0.le, ← Complex.ofReal_cpow hpos0.le,
        mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      dsimp only [s0]
      congr 1
      · ring
      · congr 1; push_cast; ring
    have hft : f_ker t = dunklKernel ν (β * (x : ℂ)) := by
      dsimp [f_ker, β, κ, s0]; congr 1; push_cast; ring
    have hu_eq : u x = Complex.exp (α * (x : ℂ) ^ 2) * dunklKernel ν (β * (x : ℂ)) := rfl
    rw [hft]
    calc ((P_const * ((-(ν + 1 / 2 : ℂ) * (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ)) * f_pow t) * f_exp t +
            P_const * f_pow t *
              ((-(Complex.I * (m : ℂ) * (ω : ℂ) ^ 2 / (2 * (ħ : ℂ) * (s0 : ℂ) ^ 2) *
                ((x ^ 2 + y ^ 2 : ℝ) : ℂ))) * f_exp t)) * dunklKernel ν (β * (x : ℂ)) +
          P_const * f_pow t * f_exp t *
            (-((ω : ℂ) * ((c0 / s0 : ℝ) : ℂ)) *
              (β * (x : ℂ) * deriv (dunklKernel ν) (β * (x : ℂ)))))
        = (P_const * f_pow t * f_exp t) *
          ((-(ν + 1 / 2 : ℂ) * (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) -
            Complex.I * (m : ℂ) * (ω : ℂ) ^ 2 / (2 * (ħ : ℂ) * (s0 : ℂ) ^ 2) *
              ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) * dunklKernel ν (β * (x : ℂ)) -
            (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) * (β * (x : ℂ) * deriv (dunklKernel ν) (β * (x : ℂ))))
              := by
          ring
      _ = _ := by rw [hPf, hu_eq]; ring
  have hE_rel : β * (x : ℂ) * deriv (dunklKernel ν) (β * (x : ℂ)) =
      (β * (x : ℂ) - (ν : ℂ)) * dunklKernel ν (β * (x : ℂ)) +
        (ν : ℂ) * dunklKernel ν (-(β * (x : ℂ))) :=
    by linear_combination mul_deriv_dunklKernel_add hν (β * (x : ℂ))
  have huneg : Complex.exp (α * (x : ℂ) ^ 2) * dunklKernel ν (-(β * (x : ℂ))) = u (-x) := by
    dsimp [u]; rw [Complex.ofReal_neg, neg_sq, mul_neg]
  have hKval : dunklHOKernel ν ħ ω t (m : ℂ) x y = C_x * u x := congrFun hKx x
  have hcs : ((c0 : ℂ) ^ 2 + (s0 : ℂ) ^ 2) = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (ω * t)
  rw [hdt, dunklFreeHamExpr_apply, hD2, hKval, hE_rel]
  have hrel1 : (β * (x : ℂ) - (ν : ℂ)) * dunklKernel ν (β * (x : ℂ)) *
      Complex.exp (α * (x : ℂ) ^ 2) = (β * (x : ℂ) - (ν : ℂ)) * u x := by dsimp [u]; ring
  have hrel2 : (ν : ℂ) * dunklKernel ν (-(β * (x : ℂ))) *
      Complex.exp (α * (x : ℂ) ^ 2) = (ν : ℂ) * u (-x) := by
    rw [mul_assoc, mul_comm _ (Complex.exp _), huneg]
  rw [mul_assoc ((ω : ℂ) * ((c0 / s0 : ℝ) : ℂ)) _ (Complex.exp _), add_mul, hrel1, hrel2]
  have hs0C : (s0 : ℂ) ≠ 0 := hsC
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; ring
  have hcoeff1 : Complex.I * (ħ : ℂ) * (-(ν + 1 / 2 : ℂ) * (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) -
        Complex.I * (m : ℂ) * (ω : ℂ) ^ 2 / (2 * (ħ : ℂ) * (s0 : ℂ) ^ 2) *
          ((x ^ 2 + y ^ 2 : ℝ) : ℂ) -
        (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) * (β * (x : ℂ) - (ν : ℂ))) =
      -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * ((2 * α * (x : ℂ) + β) ^ 2 + 2 * α) +
        ((m : ℂ) / 2) * ((ω : ℂ) ^ 2 * (x : ℂ) ^ 2) := by
    dsimp [α, β, κ]; push_cast
    field_simp [Complex.I_ne_zero, hħC, hmC, hs0C]
    ring_nf; rw [hI4, Complex.I_sq]
    linear_combination ((ω : ℂ) * (m : ℂ) * (x : ℂ) ^ 2) * hcs
  have hcoeff2 : Complex.I * (ħ : ℂ) * (-((ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) * (ν : ℂ))) =
      -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * (4 * (ν : ℂ) * α) := by
    dsimp [α]; push_cast; field_simp [hħC, hmC, hs0C]; ring
  linear_combination C_x * u x * hcoeff1 + C_x * u (-x) * hcoeff2

end Papers.arxiv_2312_12895

end
