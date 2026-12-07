module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Miranda, Mattia Frasca, Ernesto
   Estrada, "Topologically-induced suppression of explosive synchronization", arXiv:2301.08000
   (v2), https://arxiv.org/abs/2301.08000, DOI: https://doi.org/10.1063/5.0142418. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_08000.Model
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Ott–Antonsen Reduction, Critical Thresholds, and Hysteresis Gap

This module formalizes Theorem III.3 (`teor:odes`, Eqs. `(3.6)`–`(3.9)`) and Remarks III.4 and III.5
of Miranda, Frasca, and Estrada (`arXiv:2301.08000v2`, Section III): the leaf-to-hub and
hub-to-leaf phase-difference ODEs on a star graph, the finite-`n` empirical moment bridge to
`meanFieldVelocity`, the continuum Ott–Antonsen complex amplitude ODE, the polar decoupling into
`(r, ψ)` equations, the coherent and incoherent equilibrium branches with critical thresholds `σ_c`
and `σ_s`, the identification of the ODE critical threshold `σ_c` with the analytic threshold from
Theorems III.1 and III.2, and the ordering and `n → ∞` asymptotics of the hysteresis width
`σ_s - σ_c`.

## Main declarations

* `Papers.arxiv_2301_08000.star_leaf_hub_phase_diff_deriv` and
  `Papers.arxiv_2301_08000.star_hub_leaf_phase_diff_deriv`: relative-phase ODEs on
  `SimpleGraph.starGraph c` for `θ_j - θ_c` (`Δω = 2 - n`) and `θ_c - θ_j` (`Δω = n - 2`).
* `Papers.arxiv_2301_08000.empiricalRelativeMode`,
  `Papers.arxiv_2301_08000.star_hub_leaf_phase_diff_eq_meanFieldVelocity`,
  `Papers.arxiv_2301_08000.star_empirical_complex_ode`, and
  `Papers.arxiv_2301_08000.star_empirical_polar_ode_of_closure`: exact finite-`n` empirical
  Fourier moment bridge connecting `IsKuramotoSolution (starGraph c)` to `meanFieldVelocity`,
  the complex Ott–Antonsen equation, and the Eq. `(3.6)` polar ODEs under closure.
* `Papers.arxiv_2301_08000.fourierMode`, `Papers.arxiv_2301_08000.meanFieldVelocity`, and
  `Papers.arxiv_2301_08000.ott_antonsen_complex_ode`: continuum Ott–Antonsen complex amplitude
  ODE for the first Fourier mode `z` under explicit continuity-equation (`hz`), unit normalization
  (`hnorm`), and Ott–Antonsen closure (`hz2`) hypotheses.
* `Papers.arxiv_2301_08000.polarAmplitudeRHS`, `Papers.arxiv_2301_08000.polarPhaseRHS`, and
  `Papers.arxiv_2301_08000.ott_antonsen_polar_ode`: polar decoupling into `(r, ψ)` ODEs
  (Eq. `3.6`, `eqs:Rpsi`) at `Δω = n - 2`.
* `Papers.arxiv_2301_08000.odeCriticalCoupling`,
  `Papers.arxiv_2301_08000.odeForwardCoupling`,
  `Papers.arxiv_2301_08000.polar_coherent_equilibrium_iff`, and
  `Papers.arxiv_2301_08000.polar_incoherent_branch_iff`: equilibrium branches and critical
  thresholds `σ_c` and `σ_s` (Eqs. `3.7`–`3.9`).
* `Papers.arxiv_2301_08000.analyticCriticalCoupling_eq_odeCriticalCoupling`: Remark III.4 showing
  that `σ_c` from Theorems III.1–III.2 coincides with `odeCriticalCoupling`.
* `Papers.arxiv_2301_08000.hysteresisGap`,
  `Papers.arxiv_2301_08000.odeCriticalCoupling_lt_odeForwardCoupling`,
  `Papers.arxiv_2301_08000.hysteresisGap_ordering`, and asymptotic limits: Remark III.5 on the
  hysteresis width `σ_s - σ_c` for `α ∈ {-1, 0, 1}`.

## Orientation and continuum-limit notes

* **Relative-phase orientation switch**: `star_leaf_hub_phase_diff_deriv` uses the leaf-minus-hub
  orientation `ϕ_j = θ_j - θ_c`, which has frequency difference `ω_j - ω_c = 2 - n`. In contrast,
  Eq. `(3.6)` (`eqs:Rpsi`) in `DraftCayley.tex` has `+(n - 2)` in `dψ/dt`, corresponding to the
  reversed hub-minus-leaf orientation `θ_c - θ_j` (`Δω = ω_c - ω_j = n - 2`, formalized in
  `star_hub_leaf_phase_diff_deriv`). Accordingly, `ott_antonsen_complex_ode` is parameterized by
  an arbitrary `Δω : ℝ`, and `ott_antonsen_polar_ode` specializes `Δω = n - 2`.
* **Continuum limit and Ott–Antonsen closure**: `star_empirical_complex_ode` derives the exact
  finite-`n` moment ODE for `empiricalRelativeMode c 1 (θ t)` directly from
  `IsKuramotoSolution (starGraph c)`, matching the continuum Riccati ODE under the closure
  `z₂ = z₁ ^ 2` (`star_empirical_complex_ode_of_closure`). In the continuum regime,
  `ott_antonsen_complex_ode` takes a continuum phase density `ρ` satisfying weak continuity
  evolution (`hz`), unit normalization (`hnorm`), `hz1 : z t = fourierMode 1 (ρ t)`, and the
  Ott–Antonsen ansatz `hz2 : fourierMode 2 (ρ t) = z t ^ 2`.

## Source correspondence

* Section III (`DraftCayley.tex`): Theorem III.3 (`teor:odes`, Eqs. `(3.6)`–`(3.9)`), Remark
  III.4, and Remark III.5. See `README.md#formalization-notes` for notes on intermediate proof
  typos.
-/

public section

open Filter Finset MeasureTheory SimpleGraph Topology

namespace Papers.arxiv_2301_08000

section StarPhaseDifference

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma star_neighborFinset_center (c : V) :
    (starGraph c).neighborFinset c = Finset.univ.erase c := by
  ext j
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, ne_comm]

private lemma star_neighborFinset_leaf {c j : V} (hj : j ≠ c) :
    (starGraph c).neighborFinset j = {c} := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_singleton]
  grind

private lemma star_degree_center_real (c : V) (hn : 1 ≤ Fintype.card V) :
    ((starGraph c).degree c : ℝ) = (Fintype.card V : ℝ) - 1 := by
  rw [SimpleGraph.degree_starGraph_center, Nat.cast_sub hn, Nat.cast_one]

private lemma star_degree_leaf_real {c j : V} (hj : j ≠ c) :
    ((starGraph c).degree j : ℝ) = 1 := by
  rw [SimpleGraph.degree_starGraph_of_ne_center hj, Nat.cast_one]

private lemma star_leaf_div_center_rpow {c j : V} (hj : j ≠ c) (hn : 2 ≤ Fintype.card V)
    (α : ℝ) :
    (((starGraph c).degree j : ℝ) / ((starGraph c).degree c : ℝ)) ^ α =
      ((Fintype.card V : ℝ) - 1) ^ (-α) := by
  have hn1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [star_degree_leaf_real hj, star_degree_center_real c (by omega),
    one_div, Real.inv_rpow hn1, ← Real.rpow_neg hn1]

private lemma star_center_div_leaf_rpow {c j : V} (hj : j ≠ c) (hn : 1 ≤ Fintype.card V)
    (α : ℝ) :
    (((starGraph c).degree c : ℝ) / ((starGraph c).degree j : ℝ)) ^ α =
      ((Fintype.card V : ℝ) - 1) ^ α := by
  rw [star_degree_center_real c hn, star_degree_leaf_real hj, div_one]

/-- Leaf-to-hub phase difference ODE (`DraftCayley.tex` Section III, proof of Theorem III.3, with
`ω_j - ω_c = 2 - n` and exponents matching Eqs. `3.3` and `3.4`) for `ϕ_j(t) = θ_j(t) - θ_c(t)`
on `SimpleGraph.starGraph c` with `ω_i = k_i`. -/
theorem star_leaf_hub_phase_diff_deriv {c j : V} (hj : j ≠ c) (hn : 2 ≤ Fintype.card V)
    {α σ : ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ (degreeFrequency (starGraph c)) θ)
    (t : ℝ) :
    HasDerivAt (fun s ↦ θ s j - θ s c)
      ((2 - (Fintype.card V : ℝ)) -
        σ * ((Fintype.card V : ℝ) - 1) ^ α * Real.sin (θ t j - θ t c) -
        σ * ((Fintype.card V : ℝ) - 1) ^ (-α) *
          ∑ l ∈ Finset.univ.erase c, Real.sin (θ t l - θ t c)) t := by
  have hleaf := (isKuramotoSolution_iff ..).mp hsol t j
  have hhub := (isKuramotoSolution_iff ..).mp hsol t c
  have hsub := HasDerivAt.sub hleaf hhub
  convert hsub using 1
  rw [kuramotoRHS_eq_sum_neighbors, kuramotoRHS_eq_sum_neighbors,
    star_neighborFinset_leaf hj, Finset.sum_singleton, star_neighborFinset_center,
    star_center_div_leaf_rpow hj (by omega) α, degreeFrequency_apply,
    degreeFrequency_apply, star_degree_leaf_real hj]
  have hsin : Real.sin (θ t c - θ t j) = -Real.sin (θ t j - θ t c) := by
    rw [← Real.sin_neg, neg_sub]
  have hsum :
      ∑ l ∈ Finset.univ.erase c,
        (((starGraph c).degree l : ℝ) / ((starGraph c).degree c : ℝ)) ^ α *
          Real.sin (θ t l - θ t c) =
      ((Fintype.card V : ℝ) - 1) ^ (-α) *
        ∑ l ∈ Finset.univ.erase c, Real.sin (θ t l - θ t c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [star_leaf_div_center_rpow (Finset.ne_of_mem_erase hl) hn α]
  rw [hsin, hsum, star_degree_center_real c (by omega)]
  ring

/-- Hub-minus-leaf phase difference ODE (`θ_c - θ_j`, yielding natural-frequency difference
`ω_c - ω_j = n - 2` matching Eq. `3.6`) on `SimpleGraph.starGraph c` with `ω_i = k_i`. -/
theorem star_hub_leaf_phase_diff_deriv {c j : V} (hj : j ≠ c) (hn : 2 ≤ Fintype.card V)
    {α σ : ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ (degreeFrequency (starGraph c)) θ)
    (t : ℝ) :
    HasDerivAt (fun s ↦ θ s c - θ s j)
      (((Fintype.card V : ℝ) - 2) -
        σ * ((Fintype.card V : ℝ) - 1) ^ α * Real.sin (θ t c - θ t j) -
        σ * ((Fintype.card V : ℝ) - 1) ^ (-α) *
          ∑ l ∈ Finset.univ.erase c, Real.sin (θ t c - θ t l)) t := by
  have hsub := (star_leaf_hub_phase_diff_deriv hj hn hsol t).neg
  convert hsub using 1
  · ext s; simp only [Pi.neg_apply]; ring
  · have hsinj : Real.sin (θ t j - θ t c) = -Real.sin (θ t c - θ t j) := by
      rw [← Real.sin_neg, neg_sub]
    have hsum :
        ∑ l ∈ Finset.univ.erase c, Real.sin (θ t l - θ t c) =
          -∑ l ∈ Finset.univ.erase c, Real.sin (θ t c - θ t l) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Real.sin_neg, neg_sub]
    rw [hsinj, hsum]
    ring

end StarPhaseDifference

section OttAntonsenContinuum

/-- The `m`-th Fourier mode `∫_0^{2π} ρ(φ) e^{i m φ} dφ` of a complex-valued density `ρ` on
`[0, 2π]`. -/
noncomputable def fourierMode (m : ℤ) (ρ : ℝ → ℂ) : ℂ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), ρ φ * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

/-- Unfolding lemma for `fourierMode`. -/
theorem fourierMode_def (m : ℤ) (ρ : ℝ → ℂ) :
    fourierMode m ρ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ρ φ * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rw [fourierMode]

@[simp]
theorem fourierMode_apply (m : ℤ) (ρ : ℝ → ℂ) :
    fourierMode m ρ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ρ φ * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rw [fourierMode]

/-- Continuum mean-field angular velocity `v(φ, z) = Δω - σ (n - 1)^α sin φ - σ (n - 1)^{1 - α}
Im(z)` (`DraftCayley.tex` Section III, proof of Theorem III.3). -/
noncomputable def meanFieldVelocity (n : ℕ) (α σ Δω φ : ℝ) (z : ℂ) : ℝ :=
  Δω - σ * ((n : ℝ) - 1) ^ α * Real.sin φ - σ * ((n : ℝ) - 1) ^ (1 - α) * z.im

/-- Unfolding lemma for `meanFieldVelocity`. -/
theorem meanFieldVelocity_def (n : ℕ) (α σ Δω φ : ℝ) (z : ℂ) :
    meanFieldVelocity n α σ Δω φ z =
      Δω - σ * ((n : ℝ) - 1) ^ α * Real.sin φ - σ * ((n : ℝ) - 1) ^ (1 - α) * z.im := by
  rw [meanFieldVelocity]

@[simp]
theorem meanFieldVelocity_apply (n : ℕ) (α σ Δω φ : ℝ) (z : ℂ) :
    meanFieldVelocity n α σ Δω φ z =
      Δω - σ * ((n : ℝ) - 1) ^ α * Real.sin φ - σ * ((n : ℝ) - 1) ^ (1 - α) * z.im := by
  rw [meanFieldVelocity]

private lemma complex_I_mul_sin_mul_exp_I (φ : ℝ) :
    Complex.I * (Real.sin φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ)) - 1) := by
  have h1 : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
  have h2 : Complex.I * (2 : ℂ) * (φ : ℂ) = (2 * (φ : ℂ)) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_sin,
    Complex.cos_two_mul', Complex.sin_two_mul]
  have hpyth : Complex.sin (φ : ℂ) ^ 2 + Complex.cos (φ : ℂ) ^ 2 = 1 :=
    Complex.sin_sq_add_cos_sq (φ : ℂ)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(1 / 2 : ℂ) * hpyth + Complex.sin (φ : ℂ) ^ 2 * hI2

private lemma complex_I_mul_im_mul_self (z : ℂ) :
    Complex.I * (z.im : ℂ) * z =
      (1 / 2 : ℂ) * z ^ 2 - (1 / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext <;>
    simp [sq] <;>
    ring

private lemma ott_antonsen_integral_eq {n : ℕ} {α σ Δω : ℝ} {ρ : ℝ → ℂ} {z : ℂ}
    (hint : IntervalIntegrable ρ MeasureTheory.volume 0 (2 * Real.pi))
    (hnorm : ∫ φ in (0 : ℝ)..(2 * Real.pi), ρ φ = 1)
    (hz1 : z = fourierMode 1 ρ)
    (hz2 : fourierMode 2 ρ = z ^ 2) :
    Complex.I * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ρ φ * (meanFieldVelocity n α σ Δω φ z : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) =
      (((σ / 2) * ((n : ℝ) - 1) ^ α : ℝ) : ℂ) + Complex.I * (Δω : ℂ) * z -
        (((σ / 2) * (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) : ℝ) : ℂ) * z ^ 2 +
        (((σ / 2) * ((n : ℝ) - 1) ^ (1 - α) : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  set A : ℝ := σ * ((n : ℝ) - 1) ^ α
  set B : ℝ := σ * ((n : ℝ) - 1) ^ (1 - α)
  have hint1 : IntervalIntegrable
      (fun φ ↦ ρ φ * Complex.exp (Complex.I * (φ : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    hint.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have hint2 : IntervalIntegrable
      (fun φ ↦ ρ φ * Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    hint.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      ρ φ * Complex.exp (Complex.I * (φ : ℂ))) = z := by
    simpa [fourierMode_apply] using hz1.symm
  have h2 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      ρ φ * Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ))) = z ^ 2 := by
    simpa [fourierMode_apply] using hz2
  have hpt :
      (fun φ ↦ Complex.I * (ρ φ * (meanFieldVelocity n α σ Δω φ z : ℂ) *
        Complex.exp (Complex.I * (φ : ℂ)))) =
      (fun φ ↦
        (Complex.I * (Δω : ℂ)) * (ρ φ * Complex.exp (Complex.I * (φ : ℂ))) +
        ((-(A / 2 : ℝ) : ℂ) * (ρ φ * Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ))) +
        (((A / 2 : ℝ) : ℂ) * ρ φ +
        (-Complex.I * (B : ℂ) * (z.im : ℂ)) *
          (ρ φ * Complex.exp (Complex.I * (φ : ℂ)))))) := by
    ext φ
    simp only [meanFieldVelocity_apply]
    have hv :
        ((Δω - σ * ((n : ℝ) - 1) ^ α * Real.sin φ -
            σ * ((n : ℝ) - 1) ^ (1 - α) * z.im : ℝ) : ℂ) =
          (Δω : ℂ) - (A : ℂ) * (Real.sin φ : ℂ) - (B : ℂ) * (z.im : ℂ) := by
      simp only [A, B]; push_cast; ring
    have hA2' : ((A / 2 : ℝ) : ℂ) = (A : ℂ) / 2 := by push_cast; ring
    rw [hv, hA2']
    have hsin := complex_I_mul_sin_mul_exp_I φ
    calc Complex.I * (ρ φ * ((Δω : ℂ) -
            (A : ℂ) * (Real.sin φ : ℂ) - (B : ℂ) * (z.im : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ)))
        = (Complex.I * (Δω : ℂ)) * (ρ φ * Complex.exp (Complex.I * (φ : ℂ))) -
            (A : ℂ) * ρ φ *
              (Complex.I * (Real.sin φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) +
            (-Complex.I * (B : ℂ) * (z.im : ℂ)) *
              (ρ φ * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = (Complex.I * (Δω : ℂ)) * (ρ φ * Complex.exp (Complex.I * (φ : ℂ))) -
            (A : ℂ) * ρ φ *
              ((1 / 2 : ℂ) * (Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ)) - 1)) +
            (-Complex.I * (B : ℂ) * (z.im : ℂ)) *
              (ρ φ * Complex.exp (Complex.I * (φ : ℂ))) := by rw [hsin]
      _ = (Complex.I * (Δω : ℂ)) * (ρ φ * Complex.exp (Complex.I * (φ : ℂ))) +
            ((-((A : ℂ) / 2)) *
              (ρ φ * Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ))) +
            (((A : ℂ) / 2) * ρ φ +
            (-Complex.I * (B : ℂ) * (z.im : ℂ)) *
              (ρ φ * Complex.exp (Complex.I * (φ : ℂ))))) := by ring
  rw [← intervalIntegral.integral_const_mul, hpt]
  have hi1 := hint1.const_mul (Complex.I * (Δω : ℂ))
  have hi2 := hint2.const_mul (-(A / 2 : ℝ) : ℂ)
  have hi3 := hint.const_mul ((A / 2 : ℝ) : ℂ)
  have hi4 := hint1.const_mul (-Complex.I * (B : ℂ) * (z.im : ℂ))
  rw [intervalIntegral.integral_add hi1 (hi2.add (hi3.add hi4)),
    intervalIntegral.integral_add hi2 (hi3.add hi4),
    intervalIntegral.integral_add hi3 hi4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    h1, h2, hnorm]
  have him := complex_I_mul_im_mul_self z
  have him' : (-Complex.I * (B : ℂ) * (z.im : ℂ)) * z =
      -(B : ℂ) * (Complex.I * (z.im : ℂ) * z) := by ring
  rw [him', him]
  simp only [A, B]
  push_cast
  ring

/-- Continuum Ott–Antonsen complex amplitude ODE (`DraftCayley.tex` Section III, proof of
Theorem III.3): rather than deriving a finite-`n` to `n → ∞` continuum limit, this lemma takes as
explicit hypotheses the weak continuity-equation evolution `hz` of `z(t) = fourierMode 1 (ρ t)`
(`hz1`), unit normalization `∫_0^{2π} ρ(t, φ) dφ = 1` (`hnorm`), and the Ott–Antonsen closure
ansatz `hz2 : fourierMode 2 (ρ t) = z(t)^2`, and deduces the complex Riccati-type ODE in `z` and
`‖z‖^2` for an arbitrary frequency offset `Δω`. -/
theorem ott_antonsen_complex_ode {n : ℕ} {α σ Δω : ℝ} {ρ : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {t : ℝ}
    (hz : HasDerivAt z
      (Complex.I * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ρ t φ * (meanFieldVelocity n α σ Δω φ (z t) : ℂ) *
          Complex.exp (Complex.I * (φ : ℂ))) t)
    (hint : IntervalIntegrable (ρ t) MeasureTheory.volume 0 (2 * Real.pi))
    (hnorm : ∫ φ in (0 : ℝ)..(2 * Real.pi), ρ t φ = 1)
    (hz1 : z t = fourierMode 1 (ρ t))
    (hz2 : fourierMode 2 (ρ t) = z t ^ 2) :
    HasDerivAt z
      ((((σ / 2) * ((n : ℝ) - 1) ^ α : ℝ) : ℂ) + Complex.I * (Δω : ℂ) * z t -
        (((σ / 2) * (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) : ℝ) : ℂ) * z t ^ 2 +
        (((σ / 2) * ((n : ℝ) - 1) ^ (1 - α) : ℝ) : ℂ) * ((‖z t‖ ^ 2 : ℝ) : ℂ)) t := by
  rw [ott_antonsen_integral_eq hint hnorm hz1 hz2] at hz
  exact hz

end OttAntonsenContinuum

section PolarDecoupling

/-- Right-hand side of the radial Ott–Antonsen ODE for `dr/dt` (`DraftCayley.tex` Eq. `3.6`,
`eqs:Rpsi`). -/
noncomputable def polarAmplitudeRHS (n : ℕ) (α σ r ψ : ℝ) : ℝ :=
  (σ / 2) * (((n : ℝ) - 1) ^ α - ((n : ℝ) - 1) ^ α * r ^ 2) * Real.cos ψ

/-- Unfolding lemma for `polarAmplitudeRHS`. -/
theorem polarAmplitudeRHS_def (n : ℕ) (α σ r ψ : ℝ) :
    polarAmplitudeRHS n α σ r ψ =
      (σ / 2) * (((n : ℝ) - 1) ^ α - ((n : ℝ) - 1) ^ α * r ^ 2) * Real.cos ψ := by
  rw [polarAmplitudeRHS]

@[simp]
theorem polarAmplitudeRHS_apply (n : ℕ) (α σ r ψ : ℝ) :
    polarAmplitudeRHS n α σ r ψ =
      (σ / 2) * (((n : ℝ) - 1) ^ α - ((n : ℝ) - 1) ^ α * r ^ 2) * Real.cos ψ := by
  rw [polarAmplitudeRHS]

/-- Right-hand side of the angular Ott–Antonsen ODE for `dψ/dt` (`DraftCayley.tex` Eq. `3.6`,
`eqs:Rpsi`). -/
noncomputable def polarPhaseRHS (n : ℕ) (α σ r ψ : ℝ) : ℝ :=
  -(σ / (2 * r)) * ((2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * r ^ 2 +
    ((n : ℝ) - 1) ^ α) * Real.sin ψ + ((n : ℝ) - 2)

/-- Unfolding lemma for `polarPhaseRHS`. -/
theorem polarPhaseRHS_def (n : ℕ) (α σ r ψ : ℝ) :
    polarPhaseRHS n α σ r ψ =
      -(σ / (2 * r)) * ((2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * r ^ 2 +
        ((n : ℝ) - 1) ^ α) * Real.sin ψ + ((n : ℝ) - 2) := by
  rw [polarPhaseRHS]

@[simp]
theorem polarPhaseRHS_apply (n : ℕ) (α σ r ψ : ℝ) :
    polarPhaseRHS n α σ r ψ =
      -(σ / (2 * r)) * ((2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * r ^ 2 +
        ((n : ℝ) - 1) ^ α) * Real.sin ψ + ((n : ℝ) - 2) := by
  rw [polarPhaseRHS]

private lemma hasDerivAt_polar_mul_exp_neg {z : ℝ → ℂ} {r ψ : ℝ → ℝ} {dr dψ t : ℝ}
    (hpolar : ∀ s, z s = (r s : ℂ) * Complex.exp (Complex.I * (ψ s : ℂ)))
    (hr : HasDerivAt r dr t) (hψ : HasDerivAt ψ dψ t) :
    HasDerivAt z
      (((dr : ℂ) + Complex.I * (r t : ℂ) * (dψ : ℂ)) *
        Complex.exp (Complex.I * (ψ t : ℂ))) t := by
  have hrC : HasDerivAt (fun s ↦ (r s : ℂ)) (dr : ℂ) t := hr.ofReal_comp
  have hψC : HasDerivAt (fun s ↦ Complex.I * (ψ s : ℂ)) (Complex.I * (dψ : ℂ)) t := by
    simpa using (hψ.ofReal_comp).const_mul Complex.I
  have hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (ψ s : ℂ)))
      (Complex.exp (Complex.I * (ψ t : ℂ)) * (Complex.I * (dψ : ℂ))) t :=
    HasDerivAt.comp t (Complex.hasDerivAt_exp _) hψC
  have hprod := HasDerivAt.mul hrC hexp
  have heq : ((fun s ↦ (r s : ℂ)) * fun s ↦ Complex.exp (Complex.I * (ψ s : ℂ))) = z := by
    ext s
    exact (hpolar s).symm
  rw [heq] at hprod
  convert hprod using 1
  ring

private lemma polar_exp_algebra (r ψ : ℝ) (hrPos : 0 < r) :
    let z := (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))
    z * Complex.exp (-Complex.I * (ψ : ℂ)) = (r : ℂ) ∧
      z ^ 2 * Complex.exp (-Complex.I * (ψ : ℂ)) =
        (r ^ 2 : ℂ) * ((Real.cos ψ : ℂ) + Complex.I * (Real.sin ψ : ℂ)) ∧
      Complex.exp (-Complex.I * (ψ : ℂ)) = (Real.cos ψ : ℂ) - Complex.I * (Real.sin ψ : ℂ) ∧
      ‖z‖ = r := by
  intro z
  have hexpCancel : Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * (ψ : ℂ) + -Complex.I * (ψ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hexpNeg : Complex.exp (-Complex.I * (ψ : ℂ)) =
      (Real.cos ψ : ℂ) - Complex.I * (Real.sin ψ : ℂ) := by
    have harg : -Complex.I * (ψ : ℂ) = (-(ψ : ℂ)) * Complex.I := by ring
    rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hexpPos : Complex.exp (Complex.I * (ψ : ℂ)) =
      (Real.cos ψ : ℂ) + Complex.I * (Real.sin ψ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  refine ⟨?_, ?_, hexpNeg, ?_⟩
  · calc z * Complex.exp (-Complex.I * (ψ : ℂ))
        = (r : ℂ) * (Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ))) := by
            simp only [z, mul_assoc]
      _ = (r : ℂ) := by rw [hexpCancel, mul_one]
  · calc z ^ 2 * Complex.exp (-Complex.I * (ψ : ℂ))
        = (r ^ 2 : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) *
            (Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ))) := by
            simp only [z]
            ring
      _ = (r ^ 2 : ℂ) * ((Real.cos ψ : ℂ) + Complex.I * (Real.sin ψ : ℂ)) := by
            rw [hexpCancel, mul_one, hexpPos]
  · simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrPos.le]
    have h1 : ‖Complex.exp (Complex.I * (ψ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [h1, mul_one]

/-- Polar decoupling (`DraftCayley.tex` Eq. `3.6`, `eqs:Rpsi`): when `z(t) = r(t) e^{i ψ(t)}`
with `r(t) > 0` solves the continuum Ott–Antonsen complex ODE (`ott_antonsen_complex_ode`) at
`Δω = n - 2` (matching the hub-minus-leaf orientation `θ_c - θ_j`, opposite to the `2 - n`
leaf-minus-hub orientation of `star_leaf_hub_phase_diff_deriv`), `(r, ψ)` solves
`dr/dt = polarAmplitudeRHS n α σ r ψ` and `dψ/dt = polarPhaseRHS n α σ r ψ`. -/
theorem ott_antonsen_polar_ode {n : ℕ} {α σ dr dψ t : ℝ} {r ψ : ℝ → ℝ} {z : ℝ → ℂ}
    (hpolar : ∀ s, z s = (r s : ℂ) * Complex.exp (Complex.I * (ψ s : ℂ)))
    (hrPos : 0 < r t) (hr : HasDerivAt r dr t) (hψ : HasDerivAt ψ dψ t)
    (hz : HasDerivAt z
      ((((σ / 2) * ((n : ℝ) - 1) ^ α : ℝ) : ℂ) +
        Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) * z t -
        (((σ / 2) * (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) : ℝ) : ℂ) * z t ^ 2 +
        (((σ / 2) * ((n : ℝ) - 1) ^ (1 - α) : ℝ) : ℂ) * ((‖z t‖ ^ 2 : ℝ) : ℂ)) t) :
    dr = polarAmplitudeRHS n α σ (r t) (ψ t) ∧
      dψ = polarPhaseRHS n α σ (r t) (ψ t) := by
  have heq := (hasDerivAt_polar_mul_exp_neg hpolar hr hψ).unique hz
  have hmul := congrArg (· * Complex.exp (-Complex.I * (ψ t : ℂ))) heq
  obtain ⟨hz1, hz2, hexpNeg, hznorm⟩ := polar_exp_algebra (r t) (ψ t) hrPos
  rw [← hpolar t] at hz1 hz2 hznorm
  have hexpCancel :
      Complex.exp (Complex.I * (ψ t : ℂ)) * Complex.exp (-Complex.I * (ψ t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * (ψ t : ℂ) + -Complex.I * (ψ t : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hL :
      (((dr : ℂ) + Complex.I * (r t : ℂ) * (dψ : ℂ)) *
        Complex.exp (Complex.I * (ψ t : ℂ))) * Complex.exp (-Complex.I * (ψ t : ℂ)) =
      (dr : ℂ) + Complex.I * (r t : ℂ) * (dψ : ℂ) := by
    rw [mul_assoc, hexpCancel, mul_one]
  set A : ℝ := σ * ((n : ℝ) - 1) ^ α
  set B : ℝ := σ * ((n : ℝ) - 1) ^ (1 - α)
  have h1c : (((σ / 2) * ((n : ℝ) - 1) ^ α : ℝ) : ℂ) = ((A / 2 : ℝ) : ℂ) := by
    congr 1; simp only [A]; ring
  have h2c : (((σ / 2) * (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) : ℝ) : ℂ) =
      (((A + B) / 2 : ℝ) : ℂ) := by
    congr 1; simp only [A, B]; ring
  have h3c : (((σ / 2) * ((n : ℝ) - 1) ^ (1 - α) : ℝ) : ℂ) = ((B / 2 : ℝ) : ℂ) := by
    congr 1; simp only [B]; ring
  have hR :
      ((((σ / 2) * ((n : ℝ) - 1) ^ α : ℝ) : ℂ) +
        Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) * z t -
        (((σ / 2) * (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) : ℝ) : ℂ) * z t ^ 2 +
        (((σ / 2) * ((n : ℝ) - 1) ^ (1 - α) : ℝ) : ℂ) * ((‖z t‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (ψ t : ℂ)) =
      ((A / 2 : ℝ) : ℂ) * ((Real.cos (ψ t) : ℂ) - Complex.I * (Real.sin (ψ t) : ℂ)) +
        Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) * (r t : ℂ) -
        (((A + B) / 2 : ℝ) : ℂ) * ((r t : ℂ) ^ 2 *
          ((Real.cos (ψ t) : ℂ) + Complex.I * (Real.sin (ψ t) : ℂ))) +
        ((B / 2 : ℝ) : ℂ) * (r t : ℂ) ^ 2 *
          ((Real.cos (ψ t) : ℂ) - Complex.I * (Real.sin (ψ t) : ℂ)) := by
    have hdistrib :
        ((((σ / 2) * ((n : ℝ) - 1) ^ α : ℝ) : ℂ) +
          Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) * z t -
          (((σ / 2) * (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) : ℝ) : ℂ) * z t ^ 2 +
          (((σ / 2) * ((n : ℝ) - 1) ^ (1 - α) : ℝ) : ℂ) * ((‖z t‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (ψ t : ℂ)) =
        (((σ / 2) * ((n : ℝ) - 1) ^ α : ℝ) : ℂ) * Complex.exp (-Complex.I * (ψ t : ℂ)) +
          Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) * (z t * Complex.exp (-Complex.I * (ψ t : ℂ))) -
          (((σ / 2) * (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) : ℝ) : ℂ) *
            (z t ^ 2 * Complex.exp (-Complex.I * (ψ t : ℂ))) +
          (((σ / 2) * ((n : ℝ) - 1) ^ (1 - α) : ℝ) : ℂ) * ((‖z t‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ψ t : ℂ)) := by ring
    rw [hdistrib, hz1, hz2, hexpNeg, hznorm, h1c, h2c, h3c]
    push_cast
    ring
  rw [hL, hR] at hmul
  have hre := congrArg Complex.re hmul
  have him := congrArg Complex.im hmul
  simp only [← Complex.ofReal_pow, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.sub_im, Complex.mul_im] at hre him
  refine ⟨?_, ?_⟩
  · simp only [polarAmplitudeRHS_apply, A, B] at hre ⊢
    linarith
  · have hrψ : r t * dψ = polarPhaseRHS n α σ (r t) (ψ t) * r t := by
      simp only [polarPhaseRHS_apply, A, B] at him ⊢
      have hdiv : -(σ / (2 * r t)) *
          ((2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * r t ^ 2 +
            ((n : ℝ) - 1) ^ α) * Real.sin (ψ t) * r t =
          -(σ / 2) * ((2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * r t ^ 2 +
            ((n : ℝ) - 1) ^ α) * Real.sin (ψ t) := by
        field_simp [hrPos.ne']
      linarith
    exact mul_left_cancel₀ hrPos.ne' (by linarith)

end PolarDecoupling

section EquilibriaAndThresholds

/-- Backward critical coupling threshold `σ_c = (n - 2) / ((n - 1)^{1 - α} + (n - 1)^α)` from
the Ott–Antonsen equilibrium analysis (`DraftCayley.tex` Eq. `3.7`, `sigmas`). -/
noncomputable def odeCriticalCoupling (n : ℕ) (α : ℝ) : ℝ :=
  ((n : ℝ) - 2) / (((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α)

/-- Unfolding lemma for `odeCriticalCoupling`. -/
theorem odeCriticalCoupling_def (n : ℕ) (α : ℝ) :
    odeCriticalCoupling n α =
      ((n : ℝ) - 2) / (((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) := by
  rw [odeCriticalCoupling]

@[simp]
theorem odeCriticalCoupling_apply (n : ℕ) (α : ℝ) :
    odeCriticalCoupling n α =
      ((n : ℝ) - 2) / (((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) := by
  rw [odeCriticalCoupling]

/-- Forward critical coupling threshold `σ_s = (n - 2) / √((n - 1)^{2α} + 2n - 2)` from the
Ott–Antonsen equilibrium analysis (`DraftCayley.tex` Eq. `3.7`, `sigmas`). -/
noncomputable def odeForwardCoupling (n : ℕ) (α : ℝ) : ℝ :=
  ((n : ℝ) - 2) / Real.sqrt (((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2)

/-- Unfolding lemma for `odeForwardCoupling`. -/
theorem odeForwardCoupling_def (n : ℕ) (α : ℝ) :
    odeForwardCoupling n α =
      ((n : ℝ) - 2) / Real.sqrt (((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2) := by
  rw [odeForwardCoupling]

@[simp]
theorem odeForwardCoupling_apply (n : ℕ) (α : ℝ) :
    odeForwardCoupling n α =
      ((n : ℝ) - 2) / Real.sqrt (((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2) := by
  rw [odeForwardCoupling]

theorem odeCriticalCoupling_pos {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    0 < odeCriticalCoupling n α := by
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [odeCriticalCoupling_apply]
  exact div_pos (by linarith)
    (add_pos (Real.rpow_pos_of_pos hmPos _) (Real.rpow_pos_of_pos hmPos _))

theorem odeForwardCoupling_pos {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    0 < odeForwardCoupling n α := by
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [odeForwardCoupling_apply]
  refine div_pos (by linarith) (Real.sqrt_pos.mpr ?_)
  have hpow := Real.rpow_pos_of_pos hmPos (2 * α)
  linarith

/-- Coherent equilibrium condition at `r = 1` (`DraftCayley.tex` Eq. `3.9`, `coherent`):
for `n ≥ 3` and `σ > 0`, `(1, ψ)` is an equilibrium of Eq. `(3.6)` if and only if
`sin ψ = σ_c / σ`. -/
theorem polar_coherent_equilibrium_iff {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ : 0 < σ) (α ψ : ℝ) :
    (polarAmplitudeRHS n α σ 1 ψ = 0 ∧ polarPhaseRHS n α σ 1 ψ = 0) ↔
      Real.sin ψ = odeCriticalCoupling n α / σ := by
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdenPos : (0 : ℝ) < ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α :=
    add_pos (Real.rpow_pos_of_pos hmPos _) (Real.rpow_pos_of_pos hmPos _)
  have hamp : polarAmplitudeRHS n α σ 1 ψ = 0 := by
    simp only [polarAmplitudeRHS_apply]
    ring
  simp only [hamp, true_and, polarPhaseRHS_apply, odeCriticalCoupling_apply]
  have hsimp :
      -(σ / (2 * 1)) * ((2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * 1 ^ 2 +
        ((n : ℝ) - 1) ^ α) * Real.sin ψ + ((n : ℝ) - 2) =
      ((n : ℝ) - 2) - σ * (((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * Real.sin ψ := by
    ring
  rw [hsimp, sub_eq_zero, div_div, eq_div_iff (mul_pos hdenPos hσ).ne']
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Existence of a coherent equilibrium angle `ψ` at `r = 1` (`DraftCayley.tex` Section III,
proof of Theorem III.3): for `n ≥ 3` and `σ > 0`, a coherent equilibrium `(1, ψ)` exists if and
only if `σ_c ≤ σ`. -/
theorem exists_polar_coherent_equilibrium_iff {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (α : ℝ) :
    (∃ ψ : ℝ, polarAmplitudeRHS n α σ 1 ψ = 0 ∧ polarPhaseRHS n α σ 1 ψ = 0) ↔
      odeCriticalCoupling n α ≤ σ := by
  simp only [polar_coherent_equilibrium_iff hn hσ]
  constructor
  · rintro ⟨ψ, hψ⟩
    have hle : odeCriticalCoupling n α / σ ≤ 1 := hψ ▸ Real.sin_le_one ψ
    exact (div_le_one hσ).mp hle
  · intro hle
    refine ⟨Real.arcsin (odeCriticalCoupling n α / σ), Real.sin_arcsin ?_ ?_⟩
    · have hnonneg : 0 ≤ odeCriticalCoupling n α / σ :=
        div_nonneg (odeCriticalCoupling_pos hn α).le hσ.le
      linarith
    · exact (div_le_one hσ).mpr hle

/-- Incoherent equilibrium branch at `ψ = π / 2` (`DraftCayley.tex` Eq. `3.8`,
`incoherent`): for `n ≥ 3`, `σ > 0`, and `r ≠ 0`, `(r, π / 2)` is an equilibrium of Eq.
`(3.6)` if and only if `r` satisfies the quadratic equation
`σ (2 (n - 1)^{1 - α} + (n - 1)^α) r^2 - 2 (n - 2) r + σ (n - 1)^α = 0`. -/
theorem polar_incoherent_branch_iff {n : ℕ} (hn : 3 ≤ n) {σ r : ℝ} (hσ : 0 < σ) (hr : r ≠ 0)
    (α : ℝ) :
    (polarAmplitudeRHS n α σ r (Real.pi / 2) = 0 ∧
      polarPhaseRHS n α σ r (Real.pi / 2) = 0) ↔
    σ * (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * r ^ 2 -
      2 * ((n : ℝ) - 2) * r + σ * ((n : ℝ) - 1) ^ α = 0 := by
  have _ := hn
  have _ := hσ
  have hamp : polarAmplitudeRHS n α σ r (Real.pi / 2) = 0 := by
    simp [polarAmplitudeRHS_apply]
  simp only [hamp, true_and, polarPhaseRHS_apply, Real.sin_pi_div_two, mul_one]
  have hmul :
      (-(σ / (2 * r)) * ((2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * r ^ 2 +
        ((n : ℝ) - 1) ^ α) + ((n : ℝ) - 2)) * (-2 * r) =
      σ * (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * r ^ 2 -
        2 * ((n : ℝ) - 2) * r + σ * ((n : ℝ) - 1) ^ α := by
    field_simp [hr]
    ring
  have h2r : -2 * r ≠ 0 := mul_ne_zero (by norm_num) hr
  constructor
  · intro h
    rw [← hmul, h, zero_mul]
  · intro h
    rw [← hmul] at h
    exact (mul_eq_zero.mp h).resolve_right h2r

/-- Non-negativity of the discriminant `Δ = 4 (n - 2)^2 - 4 σ^2 (n - 1)^α (2 (n - 1)^{1 - α} +
(n - 1)^α)` of the incoherent equilibrium quadratic (`DraftCayley.tex` Section III, proof of
Theorem III.3) is equivalent to `σ ≤ σ_s`. -/
theorem incoherent_discriminant_nonneg_iff {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    0 ≤ 4 * ((n : ℝ) - 2) ^ 2 -
      4 * σ ^ 2 * ((n : ℝ) - 1) ^ α *
        (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) ↔
    σ ≤ odeForwardCoupling n α := by
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hradPos : (0 : ℝ) < ((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2 := by
    have hpow := Real.rpow_pos_of_pos hmPos (2 * α)
    linarith
  have hpow1 : ((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) ^ (1 - α) = (n : ℝ) - 1 := by
    rw [← Real.rpow_add hmPos, add_sub_cancel, Real.rpow_one]
  have hpow2 : ((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) ^ α = ((n : ℝ) - 1) ^ (2 * α) := by
    rw [← Real.rpow_add hmPos, two_mul]
  have hdiscEq :
      4 * ((n : ℝ) - 2) ^ 2 -
        4 * σ ^ 2 * ((n : ℝ) - 1) ^ α *
          (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) =
      4 * (((n : ℝ) - 2) ^ 2 - σ ^ 2 * (((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2)) := by
    calc 4 * ((n : ℝ) - 2) ^ 2 -
          4 * σ ^ 2 * ((n : ℝ) - 1) ^ α *
            (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α)
        = 4 * (((n : ℝ) - 2) ^ 2 -
            σ ^ 2 * (2 * (((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) ^ (1 - α)) +
              ((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) ^ α)) := by ring
      _ = 4 * (((n : ℝ) - 2) ^ 2 - σ ^ 2 * (((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2)) := by
            rw [hpow1, hpow2]
            ring
  rw [hdiscEq, odeForwardCoupling_apply, le_div_iff₀ (Real.sqrt_pos.mpr hradPos)]
  constructor
  · intro h
    have hsq : (σ * Real.sqrt (((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2)) ^ 2 ≤
        ((n : ℝ) - 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hradPos.le]
      linarith
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (mul_nonneg hσ.le (Real.sqrt_nonneg _)), abs_of_nonneg (by linarith)] at habs
    exact habs
  · intro h
    have hsq : (σ * Real.sqrt (((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2)) ^ 2 ≤
        ((n : ℝ) - 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hσ.le (Real.sqrt_nonneg _)) h 2
    rw [mul_pow, Real.sq_sqrt hradPos.le] at hsq
    linarith

/-- Closed-form quadratic roots for the incoherent equilibrium branch (`DraftCayley.tex` Eq.
`3.8`, `incoherent`) when `σ ≤ σ_s`. -/
theorem polar_incoherent_roots_iff {n : ℕ} (hn : 3 ≤ n) {σ r : ℝ} (hσ : 0 < σ) (hr : r ≠ 0)
    (α : ℝ)
    (hdisc : 0 ≤ 4 * ((n : ℝ) - 2) ^ 2 -
      4 * σ ^ 2 * ((n : ℝ) - 1) ^ α *
        (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α)) :
    (polarAmplitudeRHS n α σ r (Real.pi / 2) = 0 ∧
      polarPhaseRHS n α σ r (Real.pi / 2) = 0) ↔
    let disc := 4 * ((n : ℝ) - 2) ^ 2 -
      4 * σ ^ 2 * ((n : ℝ) - 1) ^ α *
        (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α)
    let den := 2 * σ * (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α)
    r = (2 * ((n : ℝ) - 2) + Real.sqrt disc) / den ∨
      r = (2 * ((n : ℝ) - 2) - Real.sqrt disc) / den := by
  rw [polar_incoherent_branch_iff hn hσ hr]
  set disc := 4 * ((n : ℝ) - 2) ^ 2 -
    4 * σ ^ 2 * ((n : ℝ) - 1) ^ α *
      (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α)
  set den := 2 * σ * (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α)
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdenPos : 0 < den := by
    dsimp [den]
    have h1 := Real.rpow_pos_of_pos hmPos (1 - α)
    have h2 := Real.rpow_pos_of_pos hmPos α
    positivity
  have hcomplete :
      4 * σ * (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) *
        (σ * (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) * r ^ 2 -
          2 * ((n : ℝ) - 2) * r + σ * ((n : ℝ) - 1) ^ α) =
      (den * r - 2 * ((n : ℝ) - 2)) ^ 2 - Real.sqrt disc ^ 2 := by
    rw [Real.sq_sqrt hdisc]
    dsimp [den, disc]
    ring
  have hfac : (0 : ℝ) < 4 * σ * (2 * ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) := by
    have h1 := Real.rpow_pos_of_pos hmPos (1 - α)
    have h2 := Real.rpow_pos_of_pos hmPos α
    positivity
  rw [← mul_eq_zero_iff_left hfac.ne', hcomplete, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left
      rw [eq_div_iff hdenPos.ne']
      linarith
    · right
      rw [eq_div_iff hdenPos.ne']
      linarith
  · rintro (h | h)
    · left
      rw [eq_div_iff hdenPos.ne'] at h
      linarith
    · right
      rw [eq_div_iff hdenPos.ne'] at h
      linarith

end EquilibriaAndThresholds

section RemarkIdentities

/-- Remark III.4 (`DraftCayley.tex` Section III): substituting the synchronized star frequency `Ω`
from Theorem III.2 into the analytic threshold `σ_c = |ω_l - Ω| (k_1 / k_l)^{-α}` from
Theorem III.1 recovers `odeCriticalCoupling n α`. -/
theorem analyticCriticalCoupling_eq_odeCriticalCoupling {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    |1 - (((n : ℝ) - 1) ^ (α + 1) + ((n : ℝ) - 1) ^ (1 - α)) /
        (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α))| *
      ((n : ℝ) - 1) ^ (-α) =
    odeCriticalCoupling n α := by
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have haPos : (0 : ℝ) < ((n : ℝ) - 1) ^ α := Real.rpow_pos_of_pos hmPos α
  have hbPos : (0 : ℝ) < ((n : ℝ) - 1) ^ (1 - α) := Real.rpow_pos_of_pos hmPos (1 - α)
  have hdenPos : (0 : ℝ) < ((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α) := add_pos haPos hbPos
  have hpow1 : ((n : ℝ) - 1) ^ (α + 1) = ((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) := by
    rw [Real.rpow_add hmPos, Real.rpow_one]
  have hpowInv : ((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) ^ (-α) = 1 := by
    rw [← Real.rpow_add hmPos, add_neg_cancel, Real.rpow_zero]
  have hdiff :
      1 - (((n : ℝ) - 1) ^ (α + 1) + ((n : ℝ) - 1) ^ (1 - α)) /
          (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) =
      -((((n : ℝ) - 1) ^ α * ((n : ℝ) - 2)) /
          (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α))) := by
    rw [one_sub_div hdenPos.ne', hpow1]
    ring
  have hposQuot :
      0 < (((n : ℝ) - 1) ^ α * ((n : ℝ) - 2)) /
        (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) :=
    div_pos (mul_pos haPos (by linarith)) hdenPos
  rw [hdiff, abs_neg, abs_of_pos hposQuot, odeCriticalCoupling_apply]
  calc (((n : ℝ) - 1) ^ α * ((n : ℝ) - 2)) /
          (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) *
        ((n : ℝ) - 1) ^ (-α)
      = (((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) ^ (-α)) * ((n : ℝ) - 2) /
          (((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) := by ring
    _ = ((n : ℝ) - 2) / (((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) := by
          rw [hpowInv, one_mul]

/-- Hysteresis width `σ_s - σ_c` between the forward and backward critical couplings
(`DraftCayley.tex` Section III, Remark III.5). -/
noncomputable def hysteresisGap (n : ℕ) (α : ℝ) : ℝ :=
  odeForwardCoupling n α - odeCriticalCoupling n α

/-- Unfolding lemma for `hysteresisGap`. -/
theorem hysteresisGap_def (n : ℕ) (α : ℝ) :
    hysteresisGap n α = odeForwardCoupling n α - odeCriticalCoupling n α := by
  rw [hysteresisGap]

@[simp]
theorem hysteresisGap_apply (n : ℕ) (α : ℝ) :
    hysteresisGap n α = odeForwardCoupling n α - odeCriticalCoupling n α := by
  rw [hysteresisGap]

/-- Strict ordering `σ_c < σ_s` (`0 < hysteresisGap n α`) for every star graph with `n ≥ 3` and
every bias `α : ℝ`. -/
theorem odeCriticalCoupling_lt_odeForwardCoupling {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    odeCriticalCoupling n α < odeForwardCoupling n α := by
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnumPos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hradPos : (0 : ℝ) < ((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2 := by
    have hpow := Real.rpow_pos_of_pos hmPos (2 * α)
    linarith
  have hdenCritPos : (0 : ℝ) < ((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α :=
    add_pos (Real.rpow_pos_of_pos hmPos _) (Real.rpow_pos_of_pos hmPos _)
  rw [odeCriticalCoupling_apply, odeForwardCoupling_apply]
  refine div_lt_div_of_pos_left hnumPos (Real.sqrt_pos.mpr hradPos) ?_
  have hsq : (Real.sqrt (((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2)) ^ 2 <
      (((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) ^ 2 := by
    rw [Real.sq_sqrt hradPos.le]
    have hcross : ((n : ℝ) - 1) ^ (1 - α) * ((n : ℝ) - 1) ^ α = (n : ℝ) - 1 := by
      rw [← Real.rpow_add hmPos, sub_add_cancel, Real.rpow_one]
    have hsq1 : (((n : ℝ) - 1) ^ α) ^ 2 = ((n : ℝ) - 1) ^ (2 * α) := by
      rw [← Real.rpow_natCast (((n : ℝ) - 1) ^ α) 2, ← Real.rpow_mul hmPos.le]
      congr 1
      push_cast
      ring
    have hsq2 : 0 < (((n : ℝ) - 1) ^ (1 - α)) ^ 2 :=
      sq_pos_of_pos (Real.rpow_pos_of_pos hmPos _)
    calc ((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2
        = (((n : ℝ) - 1) ^ α) ^ 2 + 2 * (((n : ℝ) - 1) ^ (1 - α) * ((n : ℝ) - 1) ^ α) := by
            rw [hsq1, hcross]
            ring
      _ < (((n : ℝ) - 1) ^ (1 - α)) ^ 2 +
            2 * (((n : ℝ) - 1) ^ (1 - α) * ((n : ℝ) - 1) ^ α) +
            (((n : ℝ) - 1) ^ α) ^ 2 := by linarith
      _ = (((n : ℝ) - 1) ^ (1 - α) + ((n : ℝ) - 1) ^ α) ^ 2 := by ring
  nlinarith [Real.sqrt_nonneg (((n : ℝ) - 1) ^ (2 * α) + 2 * (n : ℝ) - 2), hdenCritPos]

theorem hysteresisGap_pos {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    0 < hysteresisGap n α :=
  sub_pos.mpr (odeCriticalCoupling_lt_odeForwardCoupling hn α)

/-- Closed-form thresholds and hysteresis gap for the classical Laplacian (`α = 0`). -/
theorem odeCoupling_classical {n : ℕ} (hn : 3 ≤ n) :
    odeCriticalCoupling n 0 = ((n : ℝ) - 2) / (n : ℝ) ∧
      odeForwardCoupling n 0 = ((n : ℝ) - 2) / Real.sqrt (2 * (n : ℝ) - 1) ∧
      hysteresisGap n 0 =
        ((n : ℝ) - 2) / Real.sqrt (2 * (n : ℝ) - 1) - ((n : ℝ) - 2) / (n : ℝ) := by
  have _ := hn
  have hc : odeCriticalCoupling n 0 = ((n : ℝ) - 2) / (n : ℝ) := by
    rw [odeCriticalCoupling_apply]
    simp only [sub_zero, Real.rpow_one, Real.rpow_zero]
    congr 1
    ring
  have hf : odeForwardCoupling n 0 = ((n : ℝ) - 2) / Real.sqrt (2 * (n : ℝ) - 1) := by
    rw [odeForwardCoupling_apply]
    simp only [mul_zero, Real.rpow_zero]
    congr 2
    ring
  refine ⟨hc, hf, ?_⟩
  rw [hysteresisGap_apply, hc, hf]

/-- Closed-form thresholds and hysteresis gap for the hubs-attracting Laplacian (`α = 1`). -/
theorem odeCoupling_hubsAttracting {n : ℕ} (hn : 3 ≤ n) :
    odeCriticalCoupling n 1 = ((n : ℝ) - 2) / (n : ℝ) ∧
      odeForwardCoupling n 1 = ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) ^ 2 - 1) ∧
      hysteresisGap n 1 =
        ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) ^ 2 - 1) - ((n : ℝ) - 2) / (n : ℝ) := by
  have _ := hn
  have hc : odeCriticalCoupling n 1 = ((n : ℝ) - 2) / (n : ℝ) := by
    rw [odeCriticalCoupling_apply]
    simp only [sub_self, Real.rpow_zero, Real.rpow_one]
    congr 1
    ring
  have hf : odeForwardCoupling n 1 = ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) ^ 2 - 1) := by
    rw [odeForwardCoupling_apply]
    have h2 : (2 : ℝ) * 1 = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast]
    congr 2
    ring
  refine ⟨hc, hf, ?_⟩
  rw [hysteresisGap_apply, hc, hf]

/-- Closed-form thresholds and hysteresis gap for the hubs-repelling Laplacian (`α = -1`). -/
theorem odeCoupling_hubsRepelling {n : ℕ} (hn : 3 ≤ n) :
    odeCriticalCoupling n (-1) =
        (((n : ℝ) - 1) * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 + 1) ∧
      odeForwardCoupling n (-1) =
        ((n : ℝ) - 2) / Real.sqrt ((((n : ℝ) - 1) ^ 2)⁻¹ + 2 * (n : ℝ) - 2) ∧
      hysteresisGap n (-1) =
        ((n : ℝ) - 2) / Real.sqrt ((((n : ℝ) - 1) ^ 2)⁻¹ + 2 * (n : ℝ) - 2) -
          (((n : ℝ) - 1) * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 + 1) := by
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hc : odeCriticalCoupling n (-1) =
      (((n : ℝ) - 1) * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 + 1) := by
    rw [odeCriticalCoupling_apply]
    have h1 : (1 : ℝ) - (-1 : ℝ) = (2 : ℕ) := by norm_num
    rw [h1, Real.rpow_natCast, Real.rpow_neg_one]
    field_simp [hmPos.ne']
  have hf : odeForwardCoupling n (-1) =
      ((n : ℝ) - 2) / Real.sqrt ((((n : ℝ) - 1) ^ 2)⁻¹ + 2 * (n : ℝ) - 2) := by
    rw [odeForwardCoupling_apply]
    have h2 : (2 : ℝ) * (-1 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_neg hmPos.le, Real.rpow_natCast]
  refine ⟨hc, hf, ?_⟩
  rw [hysteresisGap_apply, hc, hf]

/-- Strict ordering of hysteresis gaps across the three Laplacians for `n ≥ 3`:
`hysteresisGap n 1 < hysteresisGap n 0 < hysteresisGap n (-1)` (`DraftCayley.tex` Remark III.5). -/
theorem hysteresisGap_ordering {n : ℕ} (hn : 3 ≤ n) :
    hysteresisGap n 1 < hysteresisGap n 0 ∧ hysteresisGap n 0 < hysteresisGap n (-1) := by
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnumPos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  obtain ⟨hc0, hf0, hg0⟩ := odeCoupling_classical hn
  obtain ⟨hc1, hf1, hg1⟩ := odeCoupling_hubsAttracting hn
  obtain ⟨hcm1, hfm1, hgm1⟩ := odeCoupling_hubsRepelling hn
  have hf1_lt_hf0 : odeForwardCoupling n 1 < odeForwardCoupling n 0 := by
    rw [hf1, hf0]
    refine div_lt_div_of_pos_left hnumPos (Real.sqrt_pos.mpr (by linarith)) ?_
    refine Real.sqrt_lt_sqrt (by linarith) ?_
    nlinarith [sq_nonneg ((n : ℝ) - 3)]
  have hf0_lt_hfm1 : odeForwardCoupling n 0 < odeForwardCoupling n (-1) := by
    rw [hf0, hfm1]
    have hradPos : (0 : ℝ) < (((n : ℝ) - 1) ^ 2)⁻¹ + 2 * (n : ℝ) - 2 := by
      have hinv : 0 < (((n : ℝ) - 1) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hmPos)
      linarith
    refine div_lt_div_of_pos_left hnumPos (Real.sqrt_pos.mpr hradPos) ?_
    refine Real.sqrt_lt_sqrt hradPos.le ?_
    have hinvLtOne : (((n : ℝ) - 1) ^ 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      nlinarith
    linarith
  have hcm1_lt_hc0 : odeCriticalCoupling n (-1) < odeCriticalCoupling n 0 := by
    rw [hcm1, hc0, div_lt_div_iff₀ (by positivity) (by linarith)]
    nlinarith [sq_nonneg ((n : ℝ) - 3)]
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

/-- Classical Laplacian (`α = 0`): `σ_c(n, 0) → 1` as `n → ∞` (`DraftCayley.tex` Remark III.5). -/
theorem tendsto_odeCriticalCoupling_zero :
    Tendsto (fun n : ℕ ↦ odeCriticalCoupling n 0) atTop (nhds 1) := by
  have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hNat
  have hlim : Tendsto (fun n : ℕ ↦ 1 - 2 * (n : ℝ)⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul 2)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [(odeCoupling_classical hn).1]
  field_simp [hnPos.ne']

/-- Classical Laplacian (`α = 0`): `σ_s(n, 0) → ∞` as `n → ∞` (`DraftCayley.tex` Remark III.5). -/
theorem tendsto_odeForwardCoupling_zero :
    Tendsto (fun n : ℕ ↦ odeForwardCoupling n 0) atTop atTop := by
  have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / 4) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) (Real.tendsto_sqrt_atTop.comp hNat)
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hnReal : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [(odeCoupling_classical (by omega)).2.1]
  have hradPos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hsqrtLe : Real.sqrt (2 * (n : ℝ) - 1) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    calc Real.sqrt (2 * (n : ℝ) - 1)
        ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (2 ^ 2 * (n : ℝ)) := by rw [h4]
      _ = 2 * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hnum : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by linarith
  calc Real.sqrt (n : ℝ) / 4
      = ((n : ℝ) / 2) / (2 * Real.sqrt (n : ℝ)) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (by linarith)
          calc Real.sqrt (n : ℝ) / 4
              = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) / 2) / (2 * Real.sqrt (n : ℝ)) := by
                  field_simp [hsqrtPos.ne']
                  norm_num
            _ = ((n : ℝ) / 2) / (2 * Real.sqrt (n : ℝ)) := by rw [hsq]
    _ ≤ ((n : ℝ) - 2) / (2 * Real.sqrt (n : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((n : ℝ) - 2) / Real.sqrt (2 * (n : ℝ) - 1) :=
          div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hradPos) hsqrtLe

/-- Hubs-attracting Laplacian (`α = 1`): `σ_c(n, 1) → 1` as `n → ∞` (`DraftCayley.tex`
Remark III.5). -/
theorem tendsto_odeCriticalCoupling_one :
    Tendsto (fun n : ℕ ↦ odeCriticalCoupling n 1) atTop (nhds 1) := by
  refine tendsto_odeCriticalCoupling_zero.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [(odeCoupling_hubsAttracting hn).1, (odeCoupling_classical hn).1]

/-- Hubs-attracting Laplacian (`α = 1`): `σ_s(n, 1) → 1` as `n → ∞` (`DraftCayley.tex`
Remark III.5). -/
theorem tendsto_odeForwardCoupling_one :
    Tendsto (fun n : ℕ ↦ odeForwardCoupling n 1) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_odeCriticalCoupling_one tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (odeCriticalCoupling_lt_odeForwardCoupling hn 1).le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    rw [(odeCoupling_hubsAttracting hn).2.1]
    have hradPos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
    rw [div_le_one (Real.sqrt_pos.mpr hradPos)]
    have hsq : ((n : ℝ) - 2) ^ 2 ≤ (Real.sqrt ((n : ℝ) ^ 2 - 1)) ^ 2 := by
      rw [Real.sq_sqrt hradPos.le]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((n : ℝ) ^ 2 - 1)]

/-- Hubs-attracting Laplacian (`α = 1`): the hysteresis gap `σ_s(n, 1) - σ_c(n, 1) → 0` as
`n → ∞` (`DraftCayley.tex` Remark III.5). -/
theorem tendsto_hysteresisGap_one :
    Tendsto (fun n : ℕ ↦ hysteresisGap n 1) atTop (nhds 0) := by
  simpa [hysteresisGap_apply] using
    tendsto_odeForwardCoupling_one.sub tendsto_odeCriticalCoupling_one

/-- Hubs-repelling Laplacian (`α = -1`): `σ_c(n, -1) → 0` as `n → ∞` (`DraftCayley.tex`
Remark III.5). -/
theorem tendsto_odeCriticalCoupling_neg_one :
    Tendsto (fun n : ℕ ↦ odeCriticalCoupling n (-1)) atTop (nhds 0) := by
  have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hNat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (odeCriticalCoupling_pos hn (-1)).le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [(odeCoupling_hubsRepelling hn).1]
    have hdenPos : (0 : ℝ) < ((n : ℝ) - 1) ^ 3 + 1 := add_pos (pow_pos hmPos 3) zero_lt_one
    have hcmp : (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤ ((n : ℝ) - 1) ^ 3 + 1 := by
      nlinarith [sq_nonneg ((n : ℝ) - 3)]
    rw [div_le_iff₀ hdenPos]
    calc ((n : ℝ) - 1) * ((n : ℝ) - 2)
        = (n : ℝ)⁻¹ * ((n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
            field_simp [show (n : ℝ) ≠ 0 by linarith]
      _ ≤ (n : ℝ)⁻¹ * (((n : ℝ) - 1) ^ 3 + 1) :=
            mul_le_mul_of_nonneg_left hcmp (inv_nonneg.mpr (by linarith))

/-- Hubs-repelling Laplacian (`α = -1`): `σ_s(n, -1) → ∞` as `n → ∞` (`DraftCayley.tex`
Remark III.5). -/
theorem tendsto_odeForwardCoupling_neg_one :
    Tendsto (fun n : ℕ ↦ odeForwardCoupling n (-1)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_odeForwardCoupling_zero
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnumPos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  obtain ⟨_, hf0, _⟩ := odeCoupling_classical hn
  obtain ⟨_, hfm1, _⟩ := odeCoupling_hubsRepelling hn
  rw [hf0, hfm1]
  have hradPos : (0 : ℝ) < (((n : ℝ) - 1) ^ 2)⁻¹ + 2 * (n : ℝ) - 2 := by
    have hinv : 0 < (((n : ℝ) - 1) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hmPos)
    linarith
  refine div_le_div_of_nonneg_left hnumPos.le (Real.sqrt_pos.mpr hradPos) ?_
  refine Real.sqrt_le_sqrt ?_
  have hinvLeOne : (((n : ℝ) - 1) ^ 2)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    nlinarith
  linarith

/-- Hubs-repelling Laplacian (`α = -1`): the hysteresis gap `σ_s(n, -1) - σ_c(n, -1) → ∞` as
`n → ∞` (`DraftCayley.tex` Remark III.5). -/
theorem tendsto_hysteresisGap_neg_one :
    Tendsto (fun n : ℕ ↦ hysteresisGap n (-1)) atTop atTop := by
  have hneg : Tendsto (fun n : ℕ ↦ -odeCriticalCoupling n (-1)) atTop (nhds 0) := by
    simpa using tendsto_odeCriticalCoupling_neg_one.neg
  simpa [hysteresisGap_apply, sub_eq_add_neg] using
    tendsto_odeForwardCoupling_neg_one.atTop_add hneg

end RemarkIdentities

section FiniteNEmpiricalBridge

/-- `m`-th empirical Fourier moment `(1 / (n - 1)) ∑_{l ≠ c} exp(i m (θ_c - θ_l))` of the
hub-minus-leaf relative phases on `starGraph c`. -/
noncomputable def empiricalRelativeMode {V : Type*} [Fintype V] [DecidableEq V]
    (c : V) (m : ℤ) (θ : V → ℝ) : ℂ :=
  (((Fintype.card V : ℝ) - 1) : ℂ)⁻¹ *
    ∑ l ∈ Finset.univ.erase c,
      Complex.exp (Complex.I * (m : ℂ) * ((θ c - θ l : ℝ) : ℂ))

/-- Unfolding lemma for `empiricalRelativeMode`. -/
theorem empiricalRelativeMode_def {V : Type*} [Fintype V] [DecidableEq V]
    (c : V) (m : ℤ) (θ : V → ℝ) :
    empiricalRelativeMode c m θ =
      (((Fintype.card V : ℝ) - 1) : ℂ)⁻¹ *
        ∑ l ∈ Finset.univ.erase c,
          Complex.exp (Complex.I * (m : ℂ) * ((θ c - θ l : ℝ) : ℂ)) := by
  rw [empiricalRelativeMode]

private lemma empiricalRelativeMode_one_im {V : Type*} [Fintype V] [DecidableEq V]
    (c : V) (θ : V → ℝ) :
    (empiricalRelativeMode c 1 θ).im =
      ((Fintype.card V : ℝ) - 1)⁻¹ *
        ∑ l ∈ Finset.univ.erase c, Real.sin (θ c - θ l) := by
  have hcast : (((Fintype.card V : ℝ) - 1 : ℂ))⁻¹ = ((((Fintype.card V : ℝ) - 1)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [empiricalRelativeMode_def, hcast, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have harg : Complex.I * ((1 : ℤ) : ℂ) * ((θ c - θ l : ℝ) : ℂ) =
      ((θ c - θ l : ℝ) : ℂ) * Complex.I := by simp; ring
  rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, zero_add, Complex.mul_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The finite-`n` hub-minus-leaf relative-phase ODE `θ_c - θ_j` equals the continuum velocity
`meanFieldVelocity n α σ (n - 2)` evaluated at the empirical order parameter
`z_N = empiricalRelativeMode c 1 (θ t)`. -/
theorem star_hub_leaf_phase_diff_eq_meanFieldVelocity {V : Type*} [Fintype V] [DecidableEq V]
    {c j : V} (hj : j ≠ c) (hn : 2 ≤ Fintype.card V) {α σ : ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ (degreeFrequency (starGraph c)) θ)
    (t : ℝ) :
    HasDerivAt (fun s ↦ θ s c - θ s j)
      (meanFieldVelocity (Fintype.card V) α σ ((Fintype.card V : ℝ) - 2)
        (θ t c - θ t j) (empiricalRelativeMode c 1 (θ t))) t := by
  convert star_hub_leaf_phase_diff_deriv hj hn hsol t using 1
  have hnReal : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hpow :
      ((Fintype.card V : ℝ) - 1) ^ (1 - α) * ((Fintype.card V : ℝ) - 1)⁻¹ =
        ((Fintype.card V : ℝ) - 1) ^ (-α) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hmPos]
    congr 1
    ring
  rw [meanFieldVelocity_apply, empiricalRelativeMode_one_im]
  linear_combination -σ * (∑ l ∈ Finset.univ.erase c, Real.sin (θ t c - θ t l)) * hpow

/-- Exact finite-`n` empirical Ott–Antonsen moment equation for
`z₁(t) = empiricalRelativeMode c 1 (θ t)` along any solution `θ` of the Kuramoto model on
`starGraph c` (`ω_i = k_i`). -/
theorem star_empirical_complex_ode {V : Type*} [Fintype V] [DecidableEq V]
    {c : V} (hn : 2 ≤ Fintype.card V) {α σ : ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ (degreeFrequency (starGraph c)) θ)
    (t : ℝ) :
    let n := Fintype.card V
    let z₁ := empiricalRelativeMode c 1 (θ t)
    let z₂ := empiricalRelativeMode c 2 (θ t)
    HasDerivAt (fun s ↦ empiricalRelativeMode c 1 (θ s))
      ((((σ / 2) * ((n : ℝ) - 1) ^ α : ℝ) : ℂ) +
        Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) * z₁ -
        (((σ / 2) * ((n : ℝ) - 1) ^ α : ℝ) : ℂ) * z₂ -
        (((σ / 2) * ((n : ℝ) - 1) ^ (1 - α) : ℝ) : ℂ) * z₁ ^ 2 +
        (((σ / 2) * ((n : ℝ) - 1) ^ (1 - α) : ℝ) : ℂ) * ((‖z₁‖ ^ 2 : ℝ) : ℂ)) t := by
  intro n z₁ z₂
  have hnReal : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hmC : (((Fintype.card V : ℝ) - 1 : ℂ)) = (((n : ℝ) - 1 : ℝ) : ℂ) := by
    simp only [n]; push_cast; rfl
  have hterm : ∀ l ∈ Finset.univ.erase c,
      HasDerivAt (fun s ↦ Complex.exp (Complex.I * ((θ s c - θ s l : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ)) *
          (Complex.I * (meanFieldVelocity n α σ ((n : ℝ) - 2)
            (θ t c - θ t l) z₁ : ℂ))) t := by
    intro l hl
    have hlne : l ≠ c := Finset.ne_of_mem_erase hl
    have hd := (star_hub_leaf_phase_diff_eq_meanFieldVelocity hlne hn hsol t).ofReal_comp
    have hdI : HasDerivAt (fun s ↦ Complex.I * ((θ s c - θ s l : ℝ) : ℂ))
        (Complex.I * (meanFieldVelocity n α σ ((n : ℝ) - 2) (θ t c - θ t l) z₁ : ℂ)) t :=
      hd.const_mul Complex.I
    exact HasDerivAt.comp t (Complex.hasDerivAt_exp _) hdI
  have hsum := HasDerivAt.sum hterm
  have hmul := hsum.const_mul ((((n : ℝ) - 1 : ℝ) : ℂ)⁻¹)
  have hfn : (fun s ↦ (((n : ℝ) - 1 : ℝ) : ℂ)⁻¹ *
      (∑ l ∈ Finset.univ.erase c,
        fun y ↦ Complex.exp (Complex.I * ((θ y c - θ y l : ℝ) : ℂ))) s) =
      fun s ↦ empiricalRelativeMode c 1 (θ s) := by
    ext s
    rw [Finset.sum_apply, empiricalRelativeMode_def, hmC]
    simp only [Int.cast_one, mul_one]
  rw [hfn] at hmul
  convert hmul using 1
  set A : ℝ := σ * ((n : ℝ) - 1) ^ α
  set B : ℝ := σ * ((n : ℝ) - 1) ^ (1 - α)
  have hsum_terms :
      ∑ l ∈ Finset.univ.erase c,
        Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ)) *
          (Complex.I * (meanFieldVelocity n α σ ((n : ℝ) - 2) (θ t c - θ t l) z₁ : ℂ)) =
      ∑ l ∈ Finset.univ.erase c,
        (Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ)) -
          ((A / 2 : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (2 : ℂ) * ((θ t c - θ t l : ℝ) : ℂ)) - 1) -
          Complex.I * (B : ℂ) * (z₁.im : ℂ) *
            Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ))) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [meanFieldVelocity_apply]
    have hv :
        ((((n : ℝ) - 2) - σ * ((n : ℝ) - 1) ^ α * Real.sin (θ t c - θ t l) -
            σ * ((n : ℝ) - 1) ^ (1 - α) * z₁.im : ℝ) : ℂ) =
          (((n : ℝ) - 2 : ℝ) : ℂ) - (A : ℂ) * (Real.sin (θ t c - θ t l) : ℂ) -
            (B : ℂ) * (z₁.im : ℂ) := by
      simp only [A, B]; push_cast; ring
    have hsin := complex_I_mul_sin_mul_exp_I (θ t c - θ t l)
    have hA2 : ((A / 2 : ℝ) : ℂ) = (A : ℂ) / 2 := by push_cast; ring
    rw [hv, hA2]
    calc Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ)) *
            (Complex.I * ((((n : ℝ) - 2 : ℝ) : ℂ) -
              (A : ℂ) * (Real.sin (θ t c - θ t l) : ℂ) - (B : ℂ) * (z₁.im : ℂ)))
        = Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ)) -
            (A : ℂ) * (Complex.I * (Real.sin (θ t c - θ t l) : ℂ) *
              Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ))) -
            Complex.I * (B : ℂ) * (z₁.im : ℂ) *
              Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ)) := by ring
      _ = Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ)) -
            (A : ℂ) / 2 *
              (Complex.exp (Complex.I * (2 : ℂ) * ((θ t c - θ t l : ℝ) : ℂ)) - 1) -
            Complex.I * (B : ℂ) * (z₁.im : ℂ) *
              Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ)) := by rw [hsin]; ring
  have hcard : (((Finset.univ.erase c).card : ℕ) : ℂ) = (((n : ℝ) - 1 : ℝ) : ℂ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
      Nat.cast_sub (by omega), Nat.cast_one]
    simp only [n]; push_cast; rfl
  rw [hsum_terms, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    hcard]
  have hne : (((n : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmPos.ne'
  have hz1_sum :
      ∑ l ∈ Finset.univ.erase c, Complex.exp (Complex.I * ((θ t c - θ t l : ℝ) : ℂ)) =
        (((n : ℝ) - 1 : ℝ) : ℂ) * z₁ := by
    have hdef := empiricalRelativeMode_def c 1 (θ t)
    rw [hmC] at hdef
    have hmul' := congrArg ((((n : ℝ) - 1 : ℝ) : ℂ) * ·) hdef
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, Int.cast_one, mul_one] at hmul'
    exact hmul'.symm
  have hz2_sum :
      ∑ l ∈ Finset.univ.erase c,
          Complex.exp (Complex.I * (2 : ℂ) * ((θ t c - θ t l : ℝ) : ℂ)) =
        (((n : ℝ) - 1 : ℝ) : ℂ) * z₂ := by
    have hdef := empiricalRelativeMode_def c 2 (θ t)
    rw [hmC] at hdef
    have hmul' := congrArg ((((n : ℝ) - 1 : ℝ) : ℂ) * ·) hdef
    have h2 : ((2 : ℤ) : ℂ) = 2 := by norm_num
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, h2] at hmul'
    exact hmul'.symm
  have him := complex_I_mul_im_mul_self z₁
  rw [hz1_sum, hz2_sum]
  have hmul_sub :
      (((n : ℝ) - 1 : ℝ) : ℂ)⁻¹ *
          (Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) * ((((n : ℝ) - 1 : ℝ) : ℂ) * z₁) -
            ((A / 2 : ℝ) : ℂ) * ((((n : ℝ) - 1 : ℝ) : ℂ) * z₂ -
              ((((n : ℝ) - 1 : ℝ) : ℂ) * 1)) -
            Complex.I * (B : ℂ) * (z₁.im : ℂ) * ((((n : ℝ) - 1 : ℝ) : ℂ) * z₁)) =
        ((A / 2 : ℝ) : ℂ) + Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) * z₁ -
          ((A / 2 : ℝ) : ℂ) * z₂ -
          (B : ℂ) * (Complex.I * (z₁.im : ℂ) * z₁) := by
    field_simp [hne]
    ring
  rw [hmul_sub, him]
  simp only [A, B]
  push_cast
  ring

/-- Under the Ott–Antonsen closure `z₂ = z₁ ^ 2` on the finite-`n` empirical moments,
`star_empirical_complex_ode` coincides with the continuum complex ODE (`ott_antonsen_complex_ode`)
at `Δω = n - 2`. -/
theorem star_empirical_complex_ode_of_closure {V : Type*} [Fintype V] [DecidableEq V]
    {c : V} (hn : 2 ≤ Fintype.card V) {α σ : ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ (degreeFrequency (starGraph c)) θ)
    {t : ℝ}
    (hclosure : empiricalRelativeMode c 2 (θ t) = empiricalRelativeMode c 1 (θ t) ^ 2) :
    let n := Fintype.card V
    let z₁ := empiricalRelativeMode c 1 (θ t)
    HasDerivAt (fun s ↦ empiricalRelativeMode c 1 (θ s))
      ((((σ / 2) * ((n : ℝ) - 1) ^ α : ℝ) : ℂ) +
        Complex.I * (((n : ℝ) - 2 : ℝ) : ℂ) * z₁ -
        (((σ / 2) * (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) : ℝ) : ℂ) * z₁ ^ 2 +
        (((σ / 2) * ((n : ℝ) - 1) ^ (1 - α) : ℝ) : ℂ) * ((‖z₁‖ ^ 2 : ℝ) : ℂ)) t := by
  intro n z₁
  have hd := star_empirical_complex_ode hn hsol t
  rw [show empiricalRelativeMode c 2 (θ t) = z₁ ^ 2 from hclosure] at hd
  convert hd using 1
  push_cast
  ring

/-- Combining the finite-`n` empirical moment equation under closure with polar decoupling yields
the Eq. `(3.6)` polar ODEs directly for `empiricalRelativeMode c 1 (θ s) = r(s) e^{i ψ(s)}`. -/
theorem star_empirical_polar_ode_of_closure {V : Type*} [Fintype V] [DecidableEq V]
    {c : V} (hn : 2 ≤ Fintype.card V) {α σ dr dψ t : ℝ} {r ψ : ℝ → ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ (degreeFrequency (starGraph c)) θ)
    (hpolar : ∀ s, empiricalRelativeMode c 1 (θ s) =
      (r s : ℂ) * Complex.exp (Complex.I * (ψ s : ℂ)))
    (hrPos : 0 < r t) (hr : HasDerivAt r dr t) (hψ : HasDerivAt ψ dψ t)
    (hclosure : empiricalRelativeMode c 2 (θ t) = empiricalRelativeMode c 1 (θ t) ^ 2) :
    dr = polarAmplitudeRHS (Fintype.card V) α σ (r t) (ψ t) ∧
      dψ = polarPhaseRHS (Fintype.card V) α σ (r t) (ψ t) :=
  ott_antonsen_polar_ode hpolar hrPos hr hψ
    (star_empirical_complex_ode_of_closure hn hsol hclosure)

end FiniteNEmpiricalBridge

section ContinuumWitness

private lemma intervalIntegral_exp_int_mul_I (k : ℤ) (hk : k ≠ 0) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) = 0 := by
  have hc : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  have hfn :
      (fun φ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) =
        fun φ : ℝ ↦ Complex.exp ((Complex.I * (k : ℂ)) * (φ : ℂ)) := rfl
  rw [hfn, integral_exp_mul_complex hc]
  have h2pi : Complex.exp ((Complex.I * (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have harg : (Complex.I * (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
        ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [h2pi]
  simp

private lemma intervalIntegral_fourier_shift (z : ℂ) (k : ℤ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        z * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) =
      if k = 0 then z * ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [intervalIntegral.integral_const_mul]
  by_cases hk : k = 0
  · subst hk; simp [Complex.real_smul]
  · simp [hk, intervalIntegral_exp_int_mul_I k hk]

private lemma fourierMode_exp_neg (z₀ z₁ z₂ : ℂ) (m : ℤ) (hm : m = 0 ∨ m = 1 ∨ m = 2) :
    fourierMode m (fun φ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (z₀ + z₁ * Complex.exp (-Complex.I * (φ : ℂ)) +
        z₂ * Complex.exp (-2 * Complex.I * (φ : ℂ)))) =
      match m with | 0 => z₀ | 1 => z₁ | 2 => z₂ | _ => 0 := by
  have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hintC : ∀ (w : ℂ) (k : ℤ), IntervalIntegrable
      (fun φ : ℝ ↦ w * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) := fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hfn :
      (fun φ : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (z₀ + z₁ * Complex.exp (-Complex.I * (φ : ℂ)) +
          z₂ * Complex.exp (-2 * Complex.I * (φ : ℂ))) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) =
      fun φ : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (z₀ * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) +
          z₁ * Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (φ : ℂ)) +
          z₂ * Complex.exp (Complex.I * ((m - 2 : ℤ) : ℂ) * (φ : ℂ))) := by
    ext φ
    have h1 : Complex.exp (-Complex.I * (φ : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) =
        Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-2 * Complex.I * (φ : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) =
        Complex.exp (Complex.I * ((m - 2 : ℤ) : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (z₁ * h1 + z₂ * h2) * ((2 * Real.pi : ℝ) : ℂ)⁻¹
  rw [fourierMode_apply, hfn, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hintC z₀ m).add (hintC z₁ (m - 1))) (hintC z₂ (m - 2)),
    intervalIntegral.integral_add (hintC z₀ m) (hintC z₁ (m - 1)),
    intervalIntegral_fourier_shift z₀ m,
    intervalIntegral_fourier_shift z₁ (m - 1),
    intervalIntegral_fourier_shift z₂ (m - 2)]
  have hne1 : (-1 : ℤ) ≠ 0 := by omega
  have hne2 : (-2 : ℤ) ≠ 0 := by omega
  have hne02 : (2 : ℤ) ≠ 0 := by omega
  rcases hm with rfl | rfl | rfl <;>
  · simp only [sub_self, ↓reduceIte, zero_sub, hne1, hne2, one_ne_zero, hne02,
      show (1 : ℤ) - 2 = -1 by omega, show (2 : ℤ) - 1 = 1 by omega,
      add_zero, zero_add]
    field_simp [hpiC]

/-- Unconditional non-vacuity witness for `ott_antonsen_complex_ode` and `ott_antonsen_polar_ode`
at `n = 3`, `α = 0`, `σ = 3`, `Δω = 1`, `r = 1`, `ψ = arcsin(1 / 9)`. -/
example (t : ℝ) :
    let ψ₀ : ℝ := Real.arcsin (1 / 9)
    let r : ℝ → ℝ := fun _ ↦ 1
    let ψ : ℝ → ℝ := fun _ ↦ ψ₀
    0 = polarAmplitudeRHS 3 0 3 (r t) (ψ t) ∧
      0 = polarPhaseRHS 3 0 3 (r t) (ψ t) := by
  intro ψ₀ r ψ
  let z₀ : ℂ := Complex.exp (Complex.I * (ψ₀ : ℂ))
  let ρ : ℝ → ℝ → ℂ := fun _ φ ↦
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (1 + z₀ * Complex.exp (-Complex.I * (φ : ℂ)) +
        z₀ ^ 2 * Complex.exp (-2 * Complex.I * (φ : ℂ)))
  let z : ℝ → ℂ := fun _ ↦ z₀
  have hint : IntervalIntegrable (ρ t) MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hnorm : ∫ φ in (0 : ℝ)..(2 * Real.pi), ρ t φ = 1 := by
    simpa [ρ, fourierMode_apply] using fourierMode_exp_neg 1 z₀ (z₀ ^ 2) 0 (Or.inl rfl)
  have hz1 : z t = fourierMode 1 (ρ t) :=
    (fourierMode_exp_neg 1 z₀ (z₀ ^ 2) 1 (Or.inr (Or.inl rfl))).symm
  have hz2 : fourierMode 2 (ρ t) = z t ^ 2 :=
    fourierMode_exp_neg 1 z₀ (z₀ ^ 2) 2 (Or.inr (Or.inr rfl))
  have hz0_norm : ‖z₀‖ = 1 := by
    rw [show z₀ = Complex.exp ((ψ₀ : ℂ) * Complex.I) by simp [z₀, mul_comm],
      Complex.norm_exp_ofReal_mul_I]
  have hsinψ : Real.sin ψ₀ = 1 / 9 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hEq0 :
      ((((3 / 2 : ℝ) * ((3 : ℕ) - 1 : ℝ) ^ (0 : ℝ) : ℝ) : ℂ) +
        Complex.I * ((1 : ℝ) : ℂ) * z t -
        (((3 / 2 : ℝ) * (((3 : ℕ) - 1 : ℝ) ^ (0 : ℝ) + ((3 : ℕ) - 1 : ℝ) ^ (1 - (0 : ℝ))) : ℝ) :
          ℂ) * z t ^ 2 +
        (((3 / 2 : ℝ) * ((3 : ℕ) - 1 : ℝ) ^ (1 - (0 : ℝ)) : ℝ) : ℂ) *
          ((‖z t‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    rw [show ((3 : ℕ) - 1 : ℝ) ^ (0 : ℝ) = 1 by norm_num,
      show ((3 : ℕ) - 1 : ℝ) ^ (1 - (0 : ℝ)) = 2 by norm_num]
    simp only [z, hz0_norm, one_pow, Complex.ofReal_one, mul_one]
    have hz_eq : z₀ = (Real.cos ψ₀ : ℂ) + Complex.I * (Real.sin ψ₀ : ℂ) := by
      rw [show z₀ = Complex.exp ((ψ₀ : ℂ) * Complex.I) by simp [z₀, mul_comm],
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have hz_inv : Complex.exp (-Complex.I * (ψ₀ : ℂ)) =
        (Real.cos ψ₀ : ℂ) - Complex.I * (Real.sin ψ₀ : ℂ) := by
      rw [show -Complex.I * (ψ₀ : ℂ) = ((-ψ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    apply mul_right_cancel₀ (Complex.exp_ne_zero (-Complex.I * (ψ₀ : ℂ)))
    have hcancel : z₀ * Complex.exp (-Complex.I * (ψ₀ : ℂ)) = 1 := by
      rw [show z₀ = Complex.exp (Complex.I * (ψ₀ : ℂ)) from rfl, ← Complex.exp_add]
      simp
    rw [zero_mul]
    calc ((((3 / 2 : ℝ) : ℂ) + Complex.I * z₀ -
            (((3 / 2 : ℝ) * (1 + 2) : ℝ) : ℂ) * z₀ ^ 2 +
            (((3 / 2 : ℝ) * 2 : ℝ) : ℂ)) * Complex.exp (-Complex.I * (ψ₀ : ℂ)))
        = (9 / 2 : ℂ) * Complex.exp (-Complex.I * (ψ₀ : ℂ)) +
            Complex.I * (z₀ * Complex.exp (-Complex.I * (ψ₀ : ℂ))) -
            (9 / 2 : ℂ) * z₀ * (z₀ * Complex.exp (-Complex.I * (ψ₀ : ℂ))) := by
            push_cast; ring
      _ = (9 / 2 : ℂ) * Complex.exp (-Complex.I * (ψ₀ : ℂ)) + Complex.I -
            (9 / 2 : ℂ) * z₀ := by rw [hcancel]; ring
      _ = 0 := by rw [hz_eq, hz_inv, hsinψ]; push_cast; ring
  have hz_deriv : HasDerivAt z
      (Complex.I * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ρ t φ * (meanFieldVelocity 3 0 3 1 φ (z t) : ℂ) *
          Complex.exp (Complex.I * (φ : ℂ))) t := by
    rw [ott_antonsen_integral_eq hint hnorm hz1 hz2, hEq0]
    exact hasDerivAt_const t z₀
  have hcomplex := ott_antonsen_complex_ode hz_deriv hint hnorm hz1 hz2
  have hcomplex' : HasDerivAt z
      ((((3 / 2 : ℝ) * ((3 : ℕ) - 1 : ℝ) ^ (0 : ℝ) : ℝ) : ℂ) +
        Complex.I * (((3 : ℕ) - 2 : ℝ) : ℂ) * z t -
        (((3 / 2 : ℝ) * (((3 : ℕ) - 1 : ℝ) ^ (0 : ℝ) + ((3 : ℕ) - 1 : ℝ) ^ (1 - (0 : ℝ))) : ℝ) :
          ℂ) * z t ^ 2 +
        (((3 / 2 : ℝ) * ((3 : ℕ) - 1 : ℝ) ^ (1 - (0 : ℝ)) : ℝ) : ℂ) *
          ((‖z t‖ ^ 2 : ℝ) : ℂ)) t := by
    convert hcomplex using 2
    norm_num
  exact ott_antonsen_polar_ode (r := r) (ψ := ψ)
    (fun _ ↦ by simp [r, ψ, z, z₀]) (by norm_num : (0 : ℝ) < r t)
    (hasDerivAt_const t 1) (hasDerivAt_const t ψ₀) hcomplex'

end ContinuumWitness

end Papers.arxiv_2301_08000
