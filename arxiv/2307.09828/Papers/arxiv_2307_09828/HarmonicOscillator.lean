module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Meljanac, S. Mignemi, "Realizations of
   the Yang-Poisson model on canonical phase space", arXiv:2307.09828 (v2),
   https://arxiv.org/abs/2307.09828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# One-dimensional harmonic oscillator in the Yang-Poisson model

This module formalizes the one-dimensional harmonic oscillator dynamics in the classical
Yang-Poisson model on canonical phase space (`arXiv:2307.09828v2`, Section 4).

## Main declarations

* `oscillatorHFactor`: the scalar deformation factor `√(1 - α² x² - β² p²)` in one dimension.
* `oscillatorHamiltonian`: the standard harmonic oscillator Hamiltonian `(1 / 2) (p² + ω² x²)`.
* `ypBracket1D`: the deformed one-dimensional Yang-Poisson bracket on `ℝ × ℝ`, with bracket
  identities `ypBracket1D_fst_snd`, `ypBracket1D_fst_hamiltonian`, and
  `ypBracket1D_snd_hamiltonian`.
* `IsOscillatorSolution`: the Hamiltonian equations of motion `ẋ = h p` and `ṗ = -h ω² x`
  together with the phase-space domain condition `1 - α² x² - β² p² ≥ 0`.
* `oscillatorHamiltonian_const_of_isOscillatorSolution`,
  `deriv_div_eq_neg_inv_sq_of_isOscillatorSolution`, `counterexample_quotient_eq`: conservation
  of `p² + ω² x²` along any solution, intermediate quotient `ẋ / p = -(1 / ω²) ṗ / x`, and
  counterexample to placing `ω²` in the numerator.
* `abs_le_iff_exists_momentum_energy`, `not_abs_gt_of_energy_eq`, `counterexample_allowed_region`,
  and `one_sub_sq_nonneg_of_energy_eq`: exact characterization of the classically allowed region
  `|x| ≤ √(2 E) / ω` and counterexample to the reversed inequality `|x| > √(2 E) / ω`.
* `oscillatorParam`, `oscillatorX`, `oscillatorP`, `isOscillatorSolution_oscillatorX_oscillatorP`,
  `hasDerivAt_oscillatorX_eq_sqrt`, and `intervalIntegral_oscillatorX_eq`: exact Jacobi elliptic
  solution in terms of `sn` and `cn`, reduced first-order differential equation, and elliptic
  integral inversion on the half-period.
* `oscillatorPeriod`, `isLeast_oscillatorX_period`, `not_periodic_paperPeriod`, and
  `counterexample_paperPeriod`: minimal positive period `4 K(√m) / (ω √(1 - 2 E β²))` and
  disproof of periodicity for the expression with `2 π` in place of `4`.
* `oscillatorPeriodSeries`, `hasDerivAt_oscillatorPeriodSeries_zero`,
  `oscillatorPeriodSeries_asymptotic`, `hasDerivWithinAt_oscillatorPeriod_zero`, and
  `oscillatorPeriod_asymptotic_within`: first-order expansion of the period around `E = 0`.

## Source correspondence

From `main.tex` (Section 4, eqs. (38)-(44)):
- Hamiltonian and field equations (eqs. (38)-(39)): `oscillatorHamiltonian`, `ypBracket1D`,
  `IsOscillatorSolution`.
- Energy conservation and reduced ODE/elliptic integral (eqs. (40)-(42)):
  `oscillatorHamiltonian_const_of_isOscillatorSolution`, `hasDerivAt_oscillatorX_eq_sqrt`,
  `intervalIntegral_oscillatorX_eq`.
- Jacobi elliptic trajectory, minimal period, and small-`E` asymptotic (eqs. (43)-(44)):
  `oscillatorX`, `oscillatorP`, `isOscillatorSolution_oscillatorX_oscillatorP`,
  `isLeast_oscillatorX_period`, `oscillatorPeriod_asymptotic_within`.
-/

@[expose] public section

namespace Papers.arxiv_2307_09828

open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

/-! ### 1D Yang-Poisson structure, Hamiltonian, and equations of motion -/

/-- The one-dimensional Yang-Poisson scalar factor `h(x, p) = √(1 - α² x² - β² p²)`. -/
noncomputable def oscillatorHFactor (α β x p : ℝ) : ℝ :=
  √(1 - α ^ 2 * x ^ 2 - β ^ 2 * p ^ 2)

/-- Definitional unfolding lemma for `oscillatorHFactor`. -/
theorem oscillatorHFactor_def (α β x p : ℝ) :
    oscillatorHFactor α β x p = √(1 - α ^ 2 * x ^ 2 - β ^ 2 * p ^ 2) := (rfl)

/-- The one-dimensional harmonic oscillator Hamiltonian `H(x, p) = (1 / 2) (p² + ω² x²)`. -/
noncomputable def oscillatorHamiltonian (ω x p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p ^ 2 + ω ^ 2 * x ^ 2)

/-- Definitional unfolding lemma for `oscillatorHamiltonian`. -/
theorem oscillatorHamiltonian_def (ω x p : ℝ) :
    oscillatorHamiltonian ω x p = (1 / 2 : ℝ) * (p ^ 2 + ω ^ 2 * x ^ 2) := (rfl)

/-- The one-dimensional Yang-Poisson bracket on `ℝ × ℝ`, defined by
`{F, G}(x, p) = h(x, p) (∂_x F ∂_p G - ∂_p F ∂_x G)`. -/
noncomputable def ypBracket1D (α β : ℝ) (F G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  oscillatorHFactor α β z.1 z.2 *
    (fderiv ℝ F z (1, 0) * fderiv ℝ G z (0, 1) -
     fderiv ℝ F z (0, 1) * fderiv ℝ G z (1, 0))

/-- Definitional unfolding lemma for `ypBracket1D`. -/
theorem ypBracket1D_def (α β : ℝ) (F G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    ypBracket1D α β F G z =
      oscillatorHFactor α β z.1 z.2 *
        (fderiv ℝ F z (1, 0) * fderiv ℝ G z (0, 1) -
         fderiv ℝ F z (0, 1) * fderiv ℝ G z (1, 0)) := (rfl)

/-- Antisymmetry of the one-dimensional Yang-Poisson bracket. -/
theorem ypBracket1D_antisymm (α β : ℝ) (F G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    ypBracket1D α β F G z = -ypBracket1D α β G F z := by
  simp only [ypBracket1D_def]
  ring

/-- Vanishing of the self-bracket `{F, F}`. -/
@[simp]
theorem ypBracket1D_self (α β : ℝ) (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    ypBracket1D α β F F z = 0 := by
  simp only [ypBracket1D_def]
  ring

/-- The fundamental canonical bracket `{x, p} = h(x, p)` in one dimension. -/
theorem ypBracket1D_fst_snd (α β : ℝ) (z : ℝ × ℝ) :
    ypBracket1D α β Prod.fst Prod.snd z = oscillatorHFactor α β z.1 z.2 := by
  have hfst : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) z = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    hasFDerivAt_fst.fderiv
  have hsnd : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) z = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    hasFDerivAt_snd.fderiv
  rw [ypBracket1D_def, hfst, hsnd]
  simp

/-- Total derivative of the harmonic oscillator Hamiltonian on `ℝ × ℝ`. -/
theorem hasFDerivAt_oscillatorHamiltonian (ω : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ oscillatorHamiltonian ω q.1 q.2)
      ((ω ^ 2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hx := (hfst.pow 2).const_mul (ω ^ 2)
  have hp := hsnd.pow 2
  have hsum := (hp.add hx).const_mul (1 / 2 : ℝ)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [oscillatorHamiltonian_def]
  · ext <;> simp
    ring

/-- Bracket of position with the Hamiltonian: `{x, H} = h(x, p) p`. -/
theorem ypBracket1D_fst_hamiltonian (ω α β : ℝ) (z : ℝ × ℝ) :
    ypBracket1D α β Prod.fst (fun q : ℝ × ℝ ↦ oscillatorHamiltonian ω q.1 q.2) z =
      oscillatorHFactor α β z.1 z.2 * z.2 := by
  have hfst : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) z = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    hasFDerivAt_fst.fderiv
  rw [ypBracket1D_def, hfst, (hasFDerivAt_oscillatorHamiltonian ω z).fderiv]
  simp

/-- Bracket of momentum with the Hamiltonian: `{p, H} = -h(x, p) ω² x`. -/
theorem ypBracket1D_snd_hamiltonian (ω α β : ℝ) (z : ℝ × ℝ) :
    ypBracket1D α β Prod.snd (fun q : ℝ × ℝ ↦ oscillatorHamiltonian ω q.1 q.2) z =
      -oscillatorHFactor α β z.1 z.2 * ω ^ 2 * z.1 := by
  have hsnd : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) z = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    hasFDerivAt_snd.fderiv
  rw [ypBracket1D_def, hsnd, (hasFDerivAt_oscillatorHamiltonian ω z).fderiv]
  simp
  ring

/-- Predicate characterizing global solutions `(x, p)` to the one-dimensional Yang-Poisson
harmonic oscillator equations of motion on `ℝ`. -/
def IsOscillatorSolution (ω α β : ℝ) (x p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    0 ≤ 1 - α ^ 2 * x t ^ 2 - β ^ 2 * p t ^ 2 ∧
    HasDerivAt x (oscillatorHFactor α β (x t) (p t) * p t) t ∧
    HasDerivAt p (-oscillatorHFactor α β (x t) (p t) * ω ^ 2 * x t) t

/-- Definitional unfolding lemma for `IsOscillatorSolution`. -/
theorem isOscillatorSolution_def (ω α β : ℝ) (x p : ℝ → ℝ) :
    IsOscillatorSolution ω α β x p ↔
      ∀ t : ℝ,
        0 ≤ 1 - α ^ 2 * x t ^ 2 - β ^ 2 * p t ^ 2 ∧
        HasDerivAt x (oscillatorHFactor α β (x t) (p t) * p t) t ∧
        HasDerivAt p (-oscillatorHFactor α β (x t) (p t) * ω ^ 2 * x t) t := Iff.rfl

/-- Equivalence between `IsOscillatorSolution` and the Poisson-bracket equations of motion
`ẋ = {x, H}` and `ṗ = {p, H}`. -/
theorem isOscillatorSolution_iff_ypBracket1D (ω α β : ℝ) (x p : ℝ → ℝ) :
    IsOscillatorSolution ω α β x p ↔
      ∀ t : ℝ,
        0 ≤ 1 - α ^ 2 * x t ^ 2 - β ^ 2 * p t ^ 2 ∧
        HasDerivAt x (ypBracket1D α β Prod.fst
          (fun q : ℝ × ℝ ↦ oscillatorHamiltonian ω q.1 q.2) (x t, p t)) t ∧
        HasDerivAt p (ypBracket1D α β Prod.snd
          (fun q : ℝ × ℝ ↦ oscillatorHamiltonian ω q.1 q.2) (x t, p t)) t := by
  simp only [isOscillatorSolution_def, ypBracket1D_fst_hamiltonian, ypBracket1D_snd_hamiltonian]

/-! ### Conservation of energy and classically allowed region -/

/-- Conservation of energy along any solution: `p(t)² + ω² x(t)²` is constant in time. -/
theorem oscillatorHamiltonian_const_of_isOscillatorSolution {ω α β : ℝ} {x p : ℝ → ℝ}
    (hsol : IsOscillatorSolution ω α β x p) (t : ℝ) :
    p t ^ 2 + ω ^ 2 * x t ^ 2 = p 0 ^ 2 + ω ^ 2 * x 0 ^ 2 := by
  refine is_const_of_deriv_eq_zero (f := fun s ↦ p s ^ 2 + ω ^ 2 * x s ^ 2)
    (fun s ↦ ?_) (fun s ↦ ?_) t 0
  · obtain ⟨_, hx, hp⟩ := hsol s
    exact ((hp.pow 2).add ((hx.pow 2).const_mul (ω ^ 2))).differentiableAt
  · obtain ⟨_, hx, hp⟩ := hsol s
    have hd : HasDerivAt (fun u ↦ p u ^ 2 + ω ^ 2 * x u ^ 2)
        (2 * p s ^ (2 - 1) * (-oscillatorHFactor α β (x s) (p s) * ω ^ 2 * x s) +
         ω ^ 2 * (2 * x s ^ (2 - 1) * (oscillatorHFactor α β (x s) (p s) * p s))) s :=
      (hp.pow 2).add ((hx.pow 2).const_mul (ω ^ 2))
    rw [hd.deriv]
    ring

/-- The Hamiltonian `oscillatorHamiltonian ω (x t) (p t)` is conserved along any solution. -/
theorem oscillatorHamiltonian_eq_of_isOscillatorSolution {ω α β : ℝ} {x p : ℝ → ℝ}
    (hsol : IsOscillatorSolution ω α β x p) (t : ℝ) :
    oscillatorHamiltonian ω (x t) (p t) = oscillatorHamiltonian ω (x 0) (p 0) := by
  simp only [oscillatorHamiltonian_def,
    oscillatorHamiltonian_const_of_isOscillatorSolution hsol t]

/-- Quotient identity along an oscillator trajectory: whenever `ω ≠ 0`, `x t ≠ 0`, and `p t ≠ 0`,
`ẋ(t) / p(t) = -(1 / ω²) (ṗ(t) / x(t))` (both sides equal `h(x t, p t)`). -/
theorem deriv_div_eq_neg_inv_sq_of_isOscillatorSolution {ω α β : ℝ} {x p : ℝ → ℝ}
    (hsol : IsOscillatorSolution ω α β x p) (hω : ω ≠ 0) {t : ℝ}
    (hx : x t ≠ 0) (hp : p t ≠ 0) :
    deriv x t / p t = -(1 / ω ^ 2) * (deriv p t / x t) := by
  obtain ⟨_, hdx, hdp⟩ := hsol t
  rw [hdx.deriv, hdp.deriv]
  field_simp

/-- Concrete counterexample at `ω = 2, α = 0, β = 0` (`x(t) = sin(2t), p(t) = 2 cos(2t)` at
`t = π / 8`) showing that the equations of motion yield `ẋ / p = 1` whereas `-ω² ṗ / x = 16 ≠ 1`. -/
theorem counterexample_quotient_eq :
    let ω : ℝ := 2
    let x : ℝ → ℝ := fun t ↦ Real.sin (ω * t)
    let p : ℝ → ℝ := fun t ↦ ω * Real.cos (ω * t)
    IsOscillatorSolution ω 0 0 x p ∧ x (π / 8) ≠ 0 ∧ p (π / 8) ≠ 0 ∧
      deriv x (π / 8) / p (π / 8) ≠ -ω ^ 2 * (deriv p (π / 8) / x (π / 8)) := by
  intro ω x p
  have hsol : IsOscillatorSolution ω 0 0 x p := by
    intro t
    have hfac : oscillatorHFactor 0 0 (x t) (p t) = 1 := by
      simp [oscillatorHFactor_def]
    have ht : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hx : HasDerivAt x (oscillatorHFactor 0 0 (x t) (p t) * p t) t := by
      refine ((Real.hasDerivAt_sin (ω * t)).comp t ht).congr_deriv ?_
      rw [hfac]
      simp [p, mul_comm]
    have hp : HasDerivAt p (-oscillatorHFactor 0 0 (x t) (p t) * ω ^ 2 * x t) t := by
      refine (((Real.hasDerivAt_cos (ω * t)).comp t ht).const_mul ω).congr_deriv ?_
      simp only [x, hfac]
      ring
    exact ⟨by norm_num, hx, hp⟩
  have harg : ω * (π / 8) = π / 4 := by
    dsimp [ω]
    ring
  have hx0 : x (π / 8) ≠ 0 := by
    dsimp [x]
    rw [harg, Real.sin_pi_div_four]
    positivity
  have hp0 : p (π / 8) ≠ 0 := by
    dsimp [p]
    rw [harg, Real.cos_pi_div_four]
    norm_num [ω]
  refine ⟨hsol, hx0, hp0, ?_⟩
  obtain ⟨_, hdx, hdp⟩ := hsol (π / 8)
  have hfac : oscillatorHFactor 0 0 (x (π / 8)) (p (π / 8)) = 1 := by
    simp [oscillatorHFactor_def]
  rw [hdx.deriv, hdp.deriv, hfac]
  field_simp [hx0, hp0]
  norm_num [ω]

/-- Impossibility of the reversed strict inequality `|x| > √(2 E) / ω` on the energy shell
`p² + ω² x² = 2 E`. -/
theorem not_abs_gt_of_energy_eq {ω E x p : ℝ} (hω : 0 < ω) (hE : 0 ≤ E)
    (hp : p ^ 2 + ω ^ 2 * x ^ 2 = 2 * E) : ¬ (|x| > √(2 * E) / ω) := by
  intro hgt
  have h1 : √(2 * E) < ω * |x| := (div_lt_iff₀' hω).1 hgt
  have h2 : 2 * E < (ω * |x|) ^ 2 := by
    calc 2 * E = √(2 * E) ^ 2 := (sq_sqrt (by positivity)).symm
      _ < (ω * |x|) ^ 2 := pow_lt_pow_left₀ h1 (sqrt_nonneg _) two_ne_zero
  have h3 : (ω * |x|) ^ 2 = ω ^ 2 * x ^ 2 := by
    rw [mul_pow, sq_abs]
  linarith [sq_nonneg p]

/-- Concrete witness at `ω = 1, E = 1 / 2, x = 2` showing that `|x| > √(2 E) / ω` holds while
no real momentum `p` satisfies `p² + ω² x² = 2 E`. -/
theorem counterexample_allowed_region :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧ |(2 : ℝ)| > √(2 * (1 / 2)) / 1 ∧
      ¬ ∃ p : ℝ, p ^ 2 + (1 : ℝ) ^ 2 * (2 : ℝ) ^ 2 = 2 * (1 / 2) := by
  refine ⟨one_pos, by norm_num, by norm_num, ?_⟩
  rintro ⟨p, hp⟩
  nlinarith [sq_nonneg p]

/-- Characterization of the classically allowed region: for `ω > 0` and `E ≥ 0`,
`|x| ≤ √(2 E) / ω` if and only if there exists `p : ℝ` with `p² + ω² x² = 2 E`. -/
theorem abs_le_iff_exists_momentum_energy {ω E x : ℝ} (hω : 0 < ω) (hE : 0 ≤ E) :
    |x| ≤ √(2 * E) / ω ↔ ∃ p : ℝ, p ^ 2 + ω ^ 2 * x ^ 2 = 2 * E := by
  constructor
  · intro hx
    have h1 : ω * |x| ≤ √(2 * E) := (le_div_iff₀' hω).1 hx
    have h2 : ω ^ 2 * x ^ 2 ≤ 2 * E := by
      calc ω ^ 2 * x ^ 2 = (ω * |x|) ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ √(2 * E) ^ 2 := pow_le_pow_left₀ (mul_nonneg hω.le (abs_nonneg x)) h1 2
        _ = 2 * E := sq_sqrt (by positivity)
    refine ⟨√(2 * E - ω ^ 2 * x ^ 2), ?_⟩
    rw [sq_sqrt (sub_nonneg.2 h2), sub_add_cancel]
  · rintro ⟨p, hp⟩
    rw [le_div_iff₀' hω]
    have h1 : ω ^ 2 * x ^ 2 ≤ 2 * E := by linarith [sq_nonneg p]
    calc ω * |x| = √((ω * |x|) ^ 2) := (sqrt_sq (mul_nonneg hω.le (abs_nonneg x))).symm
      _ = √(ω ^ 2 * x ^ 2) := by rw [mul_pow, sq_abs]
      _ ≤ √(2 * E) := sqrt_le_sqrt h1

/-- Within the physical parameter regime `1 - 2 β² E ≥ 0` and `2 α² E ≤ ω²`, every point on
the energy shell `p² + ω² x² = 2 E` satisfies `1 - α² x² - β² p² ≥ 0`. -/
theorem one_sub_sq_nonneg_of_energy_eq {ω E α β x p : ℝ} (hω : 0 < ω)
    (hβ : 0 ≤ 1 - 2 * β ^ 2 * E) (hα : 2 * α ^ 2 * E ≤ ω ^ 2)
    (hp : p ^ 2 + ω ^ 2 * x ^ 2 = 2 * E) :
    0 ≤ 1 - α ^ 2 * x ^ 2 - β ^ 2 * p ^ 2 := by
  have hp2 : p ^ 2 = 2 * E - ω ^ 2 * x ^ 2 := by linarith
  have hrew : 1 - α ^ 2 * x ^ 2 - β ^ 2 * p ^ 2 =
      (1 - 2 * β ^ 2 * E) - (α ^ 2 - β ^ 2 * ω ^ 2) * x ^ 2 := by
    rw [hp2]
    ring
  rw [hrew]
  rcases le_or_gt (α ^ 2 - β ^ 2 * ω ^ 2) 0 with hle | hgt
  · nlinarith [sq_nonneg x]
  · have hx2 : ω ^ 2 * x ^ 2 ≤ 2 * E := by linarith [sq_nonneg p]
    have hmul : (α ^ 2 - β ^ 2 * ω ^ 2) * (ω ^ 2 * x ^ 2) ≤
        (α ^ 2 - β ^ 2 * ω ^ 2) * (2 * E) :=
      mul_le_mul_of_nonneg_left hx2 hgt.le
    have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
    have hle_ω : ((α ^ 2 - β ^ 2 * ω ^ 2) * x ^ 2) * ω ^ 2 ≤
        (1 - 2 * β ^ 2 * E) * ω ^ 2 := by
      calc ((α ^ 2 - β ^ 2 * ω ^ 2) * x ^ 2) * ω ^ 2
          = (α ^ 2 - β ^ 2 * ω ^ 2) * (ω ^ 2 * x ^ 2) := by ring
        _ ≤ (α ^ 2 - β ^ 2 * ω ^ 2) * (2 * E) := hmul
        _ = 2 * α ^ 2 * E - 2 * β ^ 2 * E * ω ^ 2 := by ring
        _ ≤ ω ^ 2 - 2 * β ^ 2 * E * ω ^ 2 := by linarith
        _ = (1 - 2 * β ^ 2 * E) * ω ^ 2 := by ring
    have hbound : (α ^ 2 - β ^ 2 * ω ^ 2) * x ^ 2 ≤ 1 - 2 * β ^ 2 * E :=
      le_of_mul_le_mul_right hle_ω hω2
    linarith

/-- For every `x` in the classically allowed region `|x| ≤ √(2 E) / ω` within the physical
parameter regime `1 - 2 β² E ≥ 0` and `2 α² E ≤ ω²`, there exists a real momentum `p` satisfying
both `p² + ω² x² = 2 E` and `1 - α² x² - β² p² ≥ 0`. -/
theorem exists_momentum_energy_and_one_sub_sq_nonneg {ω E α β x : ℝ}
    (hω : 0 < ω) (hE : 0 ≤ E) (hβ : 0 ≤ 1 - 2 * β ^ 2 * E)
    (hα : 2 * α ^ 2 * E ≤ ω ^ 2) (hx : |x| ≤ √(2 * E) / ω) :
    ∃ p : ℝ, p ^ 2 + ω ^ 2 * x ^ 2 = 2 * E ∧ 0 ≤ 1 - α ^ 2 * x ^ 2 - β ^ 2 * p ^ 2 := by
  obtain ⟨p, hp⟩ := (abs_le_iff_exists_momentum_energy hω hE).1 hx
  exact ⟨p, hp, one_sub_sq_nonneg_of_energy_eq hω hβ hα hp⟩

/-! ### Exact Jacobi elliptic solution, reduced first-order ODE, and inversion -/

/-- Elliptic parameter `m = k² = 2 E (α² - β² ω²) / (ω² (1 - 2 E β²))` of the deformed
oscillator. -/
noncomputable def oscillatorParam (ω E α β : ℝ) : ℝ :=
  2 * E * (α ^ 2 - β ^ 2 * ω ^ 2) / (ω ^ 2 * (1 - 2 * E * β ^ 2))

/-- Definitional unfolding lemma for `oscillatorParam`. -/
theorem oscillatorParam_def (ω E α β : ℝ) :
    oscillatorParam ω E α β =
      2 * E * (α ^ 2 - β ^ 2 * ω ^ 2) / (ω ^ 2 * (1 - 2 * E * β ^ 2)) := (rfl)

/-- Exact position trajectory `x(t) = (√(2 E) / ω) sn(√(1 - 2 E β²) ω t, √m)`. -/
noncomputable def oscillatorX (ω E α β t : ℝ) : ℝ :=
  (√(2 * E) / ω) *
    TauCeti.Real.jacobiSn (√(oscillatorParam ω E α β)) (√(1 - 2 * E * β ^ 2) * ω * t)

/-- Definitional unfolding lemma for `oscillatorX`. -/
theorem oscillatorX_def (ω E α β t : ℝ) :
    oscillatorX ω E α β t =
      (√(2 * E) / ω) *
        TauCeti.Real.jacobiSn (√(oscillatorParam ω E α β))
          (√(1 - 2 * E * β ^ 2) * ω * t) := (rfl)

/-- Exact momentum trajectory `p(t) = √(2 E) cn(√(1 - 2 E β²) ω t, √m)`. -/
noncomputable def oscillatorP (ω E α β t : ℝ) : ℝ :=
  √(2 * E) *
    TauCeti.Real.jacobiCn (√(oscillatorParam ω E α β)) (√(1 - 2 * E * β ^ 2) * ω * t)

/-- Definitional unfolding lemma for `oscillatorP`. -/
theorem oscillatorP_def (ω E α β t : ℝ) :
    oscillatorP ω E α β t =
      √(2 * E) *
        TauCeti.Real.jacobiCn (√(oscillatorParam ω E α β))
          (√(1 - 2 * E * β ^ 2) * ω * t) := (rfl)

/-- Positivity of `oscillatorParam` in the elliptic regime. -/
theorem oscillatorParam_pos {ω E α β : ℝ} (hω : 0 < ω) (hE : 0 < E)
    (h1 : 0 < 1 - 2 * β ^ 2 * E) (h2 : 0 < α ^ 2 - β ^ 2 * ω ^ 2) :
    0 < oscillatorParam ω E α β := by
  rw [oscillatorParam_def]
  have hden : 0 < ω ^ 2 * (1 - 2 * E * β ^ 2) := mul_pos (sq_pos_of_pos hω) (by linarith)
  exact div_pos (mul_pos (mul_pos two_pos hE) h2) hden

/-- Strict upper bound `oscillatorParam ω E α β < 1` in the elliptic regime. -/
theorem oscillatorParam_lt_one {ω E α β : ℝ} (hω : 0 < ω)
    (h1 : 0 < 1 - 2 * β ^ 2 * E) (h3 : 2 * α ^ 2 * E < ω ^ 2) :
    oscillatorParam ω E α β < 1 := by
  rw [oscillatorParam_def]
  have hden : 0 < ω ^ 2 * (1 - 2 * E * β ^ 2) := mul_pos (sq_pos_of_pos hω) (by linarith)
  rw [div_lt_one hden]
  linarith

/-- The elliptic modulus `k = √(oscillatorParam ω E α β)` satisfies `k² < 1`. -/
theorem sqrt_oscillatorParam_sq_lt_one {ω E α β : ℝ} (hω : 0 < ω) (hE : 0 < E)
    (h1 : 0 < 1 - 2 * β ^ 2 * E) (h2 : 0 < α ^ 2 - β ^ 2 * ω ^ 2)
    (h3 : 2 * α ^ 2 * E < ω ^ 2) :
    √(oscillatorParam ω E α β) ^ 2 < 1 := by
  rw [sq_sqrt (oscillatorParam_pos hω hE h1 h2).le]
  exact oscillatorParam_lt_one hω h1 h3

/-- Energy identity `p(t)² + ω² x(t)² = 2 E` along the Jacobi elliptic trajectory. -/
theorem oscillatorP_sq_add_omega_sq_mul_oscillatorX_sq {ω E α β : ℝ}
    (hω : ω ≠ 0) (hE : 0 ≤ E) (t : ℝ) :
    oscillatorP ω E α β t ^ 2 + ω ^ 2 * oscillatorX ω E α β t ^ 2 = 2 * E := by
  rw [oscillatorX_def, oscillatorP_def]
  set k := √(oscillatorParam ω E α β)
  set u := √(1 - 2 * E * β ^ 2) * ω * t
  have hsq : √(2 * E) ^ 2 = 2 * E := sq_sqrt (by positivity)
  calc (√(2 * E) * TauCeti.Real.jacobiCn k u) ^ 2 +
        ω ^ 2 * ((√(2 * E) / ω) * TauCeti.Real.jacobiSn k u) ^ 2
      = √(2 * E) ^ 2 * (TauCeti.Real.jacobiSn k u ^ 2 + TauCeti.Real.jacobiCn k u ^ 2) := by
          field_simp
          ring
    _ = 2 * E * 1 := by rw [hsq, TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq]
    _ = 2 * E := mul_one _

/-- The Jacobi elliptic trajectory has constant Hamiltonian equal to `E`. -/
theorem oscillatorHamiltonian_oscillatorX_oscillatorP {ω E α β : ℝ}
    (hω : ω ≠ 0) (hE : 0 ≤ E) (t : ℝ) :
    oscillatorHamiltonian ω (oscillatorX ω E α β t) (oscillatorP ω E α β t) = E := by
  rw [oscillatorHamiltonian_def, oscillatorP_sq_add_omega_sq_mul_oscillatorX_sq hω hE t]
  ring

private theorem one_sub_sq_oscillatorX_oscillatorP_eq {ω E α β : ℝ}
    (hω : 0 < ω) (hE : 0 < E) (h1 : 0 < 1 - 2 * β ^ 2 * E) (h2 : 0 < α ^ 2 - β ^ 2 * ω ^ 2)
    (t : ℝ) :
    1 - α ^ 2 * oscillatorX ω E α β t ^ 2 - β ^ 2 * oscillatorP ω E α β t ^ 2 =
      (1 - 2 * E * β ^ 2) *
        (1 - √(oscillatorParam ω E α β) ^ 2 *
          TauCeti.Real.jacobiSn (√(oscillatorParam ω E α β))
            (√(1 - 2 * E * β ^ 2) * ω * t) ^ 2) := by
  set m := oscillatorParam ω E α β
  set s := TauCeti.Real.jacobiSn (√m) (√(1 - 2 * E * β ^ 2) * ω * t)
  have hp2 : oscillatorP ω E α β t ^ 2 =
      2 * E - ω ^ 2 * oscillatorX ω E α β t ^ 2 := by
    linarith [@oscillatorP_sq_add_omega_sq_mul_oscillatorX_sq ω E α β hω.ne' hE.le t]
  have hx2 : oscillatorX ω E α β t ^ 2 = (2 * E / ω ^ 2) * s ^ 2 := by
    rw [oscillatorX_def, mul_pow, div_pow, sq_sqrt (by positivity)]
  have hm_sq : (√m) ^ 2 = m := sq_sqrt (oscillatorParam_pos hω hE h1 h2).le
  have h1' : 1 - 2 * E * β ^ 2 ≠ 0 := by linarith
  have hω2 : ω ^ 2 ≠ 0 := (sq_pos_of_pos hω).ne'
  rw [hp2, hx2, hm_sq]
  dsimp only [m]
  rw [oscillatorParam_def]
  field_simp
  ring

/-- Expression for `oscillatorHFactor` along `(oscillatorX, oscillatorP)` in terms of `dn`. -/
theorem oscillatorHFactor_oscillatorX_oscillatorP {ω E α β : ℝ}
    (hω : 0 < ω) (hE : 0 < E) (h1 : 0 < 1 - 2 * β ^ 2 * E)
    (h2 : 0 < α ^ 2 - β ^ 2 * ω ^ 2) (t : ℝ) :
    oscillatorHFactor α β (oscillatorX ω E α β t) (oscillatorP ω E α β t) =
      √(1 - 2 * E * β ^ 2) *
        TauCeti.Real.jacobiDn (√(oscillatorParam ω E α β))
          (√(1 - 2 * E * β ^ 2) * ω * t) := by
  rw [oscillatorHFactor_def, TauCeti.Real.jacobiDn_def,
    one_sub_sq_oscillatorX_oscillatorP_eq hω hE h1 h2 t,
    sqrt_mul (by linarith)]

/-- The Jacobi elliptic functions `(oscillatorX, oscillatorP)` solve the one-dimensional
Yang-Poisson harmonic oscillator equations of motion on all of `ℝ`. -/
theorem isOscillatorSolution_oscillatorX_oscillatorP {ω E α β : ℝ}
    (hω : 0 < ω) (hE : 0 < E) (h1 : 0 < 1 - 2 * β ^ 2 * E)
    (h2 : 0 < α ^ 2 - β ^ 2 * ω ^ 2) (h3 : 2 * α ^ 2 * E < ω ^ 2) :
    IsOscillatorSolution ω α β (oscillatorX ω E α β) (oscillatorP ω E α β) := by
  intro t
  set k := √(oscillatorParam ω E α β)
  set Ω := √(1 - 2 * E * β ^ 2) * ω
  have hk : k ^ 2 < 1 := sqrt_oscillatorParam_sq_lt_one hω hE h1 h2 h3
  have hu : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω t := by
    simpa using (hasDerivAt_id t).const_mul Ω
  have hnonneg : 0 ≤ 1 - α ^ 2 * oscillatorX ω E α β t ^ 2 -
      β ^ 2 * oscillatorP ω E α β t ^ 2 := by
    rw [one_sub_sq_oscillatorX_oscillatorP_eq hω hE h1 h2 t]
    exact mul_nonneg (by linarith)
      (TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_nonneg hk.le (Ω * t))
  have hx : HasDerivAt (oscillatorX ω E α β)
      (oscillatorHFactor α β (oscillatorX ω E α β t) (oscillatorP ω E α β t) *
        oscillatorP ω E α β t) t := by
    have hsn := ((TauCeti.Real.hasDerivAt_jacobiSn hk (Ω * t)).comp t hu).const_mul
      (√(2 * E) / ω)
    refine hsn.congr_deriv ?_
    rw [oscillatorHFactor_oscillatorX_oscillatorP hω hE h1 h2 t, oscillatorP_def]
    have hω0 : ω ≠ 0 := hω.ne'
    dsimp only [Ω, k]
    field_simp
  have hp : HasDerivAt (oscillatorP ω E α β)
      (-oscillatorHFactor α β (oscillatorX ω E α β t) (oscillatorP ω E α β t) * ω ^ 2 *
        oscillatorX ω E α β t) t := by
    have hcn := ((TauCeti.Real.hasDerivAt_jacobiCn hk (Ω * t)).comp t hu).const_mul
      (√(2 * E))
    refine hcn.congr_deriv ?_
    rw [oscillatorHFactor_oscillatorX_oscillatorP hω hE h1 h2 t, oscillatorX_def]
    have hω0 : ω ≠ 0 := hω.ne'
    dsimp only [Ω, k]
    field_simp
  exact ⟨hnonneg, hx, hp⟩

private theorem jacobiCn_nonneg_of_abs_le {k u : ℝ}
    (hk : k ^ 2 < 1) (hu : |u| ≤ TauCeti.Real.legendreK k) :
    0 ≤ TauCeti.Real.jacobiCn k u := by
  rw [TauCeti.Real.jacobiCn_def]
  have hmono := (TauCeti.Real.strictMono_jacobiAm k).monotone
  have hle1 : -(π / 2) ≤ TauCeti.Real.jacobiAm k u := by
    calc -(π / 2) = -TauCeti.Real.jacobiAm k (TauCeti.Real.legendreK k) := by
          rw [TauCeti.Real.jacobiAm_legendreK hk]
      _ = TauCeti.Real.jacobiAm k (-TauCeti.Real.legendreK k) :=
          (TauCeti.Real.jacobiAm_neg k _).symm
      _ ≤ TauCeti.Real.jacobiAm k u := hmono (neg_le_of_abs_le hu)
  have hle2 : TauCeti.Real.jacobiAm k u ≤ π / 2 := by
    calc TauCeti.Real.jacobiAm k u
        ≤ TauCeti.Real.jacobiAm k (TauCeti.Real.legendreK k) := hmono (le_of_abs_le hu)
      _ = π / 2 := TauCeti.Real.jacobiAm_legendreK hk
  exact cos_nonneg_of_mem_Icc ⟨hle1, hle2⟩

private theorem abs_jacobiSn_lt_one_of_abs_lt {k u : ℝ}
    (hk : k ^ 2 < 1) (hu : |u| < TauCeti.Real.legendreK k) :
    |TauCeti.Real.jacobiSn k u| < 1 := by
  rw [TauCeti.Real.jacobiSn_def]
  have hmono := TauCeti.Real.strictMono_jacobiAm k
  have hlt1 : -(π / 2) < TauCeti.Real.jacobiAm k u := by
    calc -(π / 2) = -TauCeti.Real.jacobiAm k (TauCeti.Real.legendreK k) := by
          rw [TauCeti.Real.jacobiAm_legendreK hk]
      _ = TauCeti.Real.jacobiAm k (-TauCeti.Real.legendreK k) :=
          (TauCeti.Real.jacobiAm_neg k _).symm
      _ < TauCeti.Real.jacobiAm k u := hmono (neg_lt_of_abs_lt hu)
  have hlt2 : TauCeti.Real.jacobiAm k u < π / 2 := by
    calc TauCeti.Real.jacobiAm k u
        < TauCeti.Real.jacobiAm k (TauCeti.Real.legendreK k) := hmono (lt_of_abs_lt hu)
      _ = π / 2 := TauCeti.Real.jacobiAm_legendreK hk
  exact (sq_lt_one_iff_abs_lt_one _).1
    (TauCeti.sin_sq_lt_one_of_abs_lt (abs_lt.2 ⟨hlt1, hlt2⟩))

/-- Reduced first-order differential equation on the half-period
`|t| ≤ K(√m) / (ω √(1 - 2 E β²))`. -/
theorem hasDerivAt_oscillatorX_eq_sqrt {ω E α β t : ℝ}
    (hω : 0 < ω) (hE : 0 < E) (h1 : 0 < 1 - 2 * β ^ 2 * E)
    (h2 : 0 < α ^ 2 - β ^ 2 * ω ^ 2) (h3 : 2 * α ^ 2 * E < ω ^ 2)
    (ht : |t| ≤ TauCeti.Real.legendreK (√(oscillatorParam ω E α β)) /
      (ω * √(1 - 2 * E * β ^ 2))) :
    HasDerivAt (oscillatorX ω E α β)
      (√((1 - 2 * E * β ^ 2 - (α ^ 2 - β ^ 2 * ω ^ 2) * oscillatorX ω E α β t ^ 2) *
        (2 * E - ω ^ 2 * oscillatorX ω E α β t ^ 2))) t := by
  obtain ⟨hnonneg, hx, _⟩ := isOscillatorSolution_oscillatorX_oscillatorP hω hE h1 h2 h3 t
  have hk : √(oscillatorParam ω E α β) ^ 2 < 1 :=
    sqrt_oscillatorParam_sq_lt_one hω hE h1 h2 h3
  have hΩ : 0 < ω * √(1 - 2 * E * β ^ 2) := mul_pos hω (sqrt_pos.2 (by linarith))
  have hu : |√(1 - 2 * E * β ^ 2) * ω * t| ≤
      TauCeti.Real.legendreK (√(oscillatorParam ω E α β)) := by
    rw [abs_mul, abs_of_pos (mul_pos (sqrt_pos.2 (by linarith)) hω)]
    have hle := (le_div_iff₀' hΩ).1 ht
    rwa [mul_comm ω _] at hle
  have hp_nonneg : 0 ≤ oscillatorP ω E α β t := by
    rw [oscillatorP_def]
    exact mul_nonneg (sqrt_nonneg _) (jacobiCn_nonneg_of_abs_le hk hu)
  have hprod_nonneg : 0 ≤ oscillatorHFactor α β (oscillatorX ω E α β t)
      (oscillatorP ω E α β t) * oscillatorP ω E α β t :=
    mul_nonneg (sqrt_nonneg _) hp_nonneg
  refine hx.congr_deriv ?_
  rw [← sqrt_sq hprod_nonneg, mul_pow, oscillatorHFactor_def, sq_sqrt hnonneg]
  have hp2 : oscillatorP ω E α β t ^ 2 =
      2 * E - ω ^ 2 * oscillatorX ω E α β t ^ 2 := by
    linarith [@oscillatorP_sq_add_omega_sq_mul_oscillatorX_sq ω E α β hω.ne' hE.le t]
  have hrad : (1 - α ^ 2 * oscillatorX ω E α β t ^ 2 -
        β ^ 2 * oscillatorP ω E α β t ^ 2) * oscillatorP ω E α β t ^ 2 =
      (1 - 2 * E * β ^ 2 - (α ^ 2 - β ^ 2 * ω ^ 2) * oscillatorX ω E α β t ^ 2) *
        (2 * E - ω ^ 2 * oscillatorX ω E α β t ^ 2) := by
    rw [hp2]
    ring
  rw [hrad]

private theorem eq_zero_of_hasDerivAt_zero_of_abs_lt {F : ℝ → ℝ} {R : ℝ}
    (hF0 : F 0 = 0) (hderiv : ∀ u : ℝ, |u| < R → HasDerivAt F 0 u)
    {t : ℝ} (ht : |t| < R) : F t = 0 := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hcont : ContinuousOn F (Icc t 0) := by
      intro u hu
      have hu_abs : |u| < R := by
        rw [abs_of_nonpos hu.2]
        have habs : -u ≤ |t| := by
          rw [abs_of_neg ht_neg]
          linarith [hu.1]
        exact habs.trans_lt ht
      exact (hderiv u hu_abs).continuousAt.continuousWithinAt
    have hd : ∀ u ∈ Ioo t 0, HasDerivAt F ((fun _ ↦ (0 : ℝ)) u) u := by
      intro u hu
      have hu_abs : |u| < R := by
        rw [abs_of_neg hu.2]
        have habs : -u < |t| := by
          rw [abs_of_neg ht_neg]
          linarith [hu.1]
        exact habs.trans ht
      exact hderiv u hu_abs
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ (0 : ℝ)) ht_neg hcont hd
    have hsub : F 0 - F t = 0 :=
      (div_eq_zero_iff.1 hc.symm).resolve_right (sub_ne_zero.2 ht_neg.ne')
    linarith
  · exact hF0
  · have hcont : ContinuousOn F (Icc 0 t) := by
      intro u hu
      have hu_abs : |u| < R := by
        rw [abs_of_nonneg hu.1]
        have habs : u ≤ |t| := by
          rw [abs_of_pos ht_pos]
          exact hu.2
        exact habs.trans_lt ht
      exact (hderiv u hu_abs).continuousAt.continuousWithinAt
    have hd : ∀ u ∈ Ioo 0 t, HasDerivAt F ((fun _ ↦ (0 : ℝ)) u) u := by
      intro u hu
      have hu_abs : |u| < R := by
        rw [abs_of_pos hu.1]
        have habs : u < |t| := by
          rw [abs_of_pos ht_pos]
          exact hu.2
        exact habs.trans ht
      exact hderiv u hu_abs
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ (0 : ℝ)) ht_pos hcont hd
    have hsub : F t - F 0 = 0 :=
      (div_eq_zero_iff.1 hc.symm).resolve_right (sub_ne_zero.2 ht_pos.ne')
    linarith

/-- Elliptic integral inversion on the open half-period
`|t| < K(√m) / (ω √(1 - 2 E β²))`. -/
theorem intervalIntegral_oscillatorX_eq {ω E α β t : ℝ}
    (hω : 0 < ω) (hE : 0 < E) (h1 : 0 < 1 - 2 * β ^ 2 * E)
    (h2 : 0 < α ^ 2 - β ^ 2 * ω ^ 2) (h3 : 2 * α ^ 2 * E < ω ^ 2)
    (ht : |t| < TauCeti.Real.legendreK (√(oscillatorParam ω E α β)) /
      (ω * √(1 - 2 * E * β ^ 2))) :
    ∫ y in (0 : ℝ)..oscillatorX ω E α β t,
      ((1 - 2 * E * β ^ 2 - (α ^ 2 - β ^ 2 * ω ^ 2) * y ^ 2) *
        (2 * E - ω ^ 2 * y ^ 2)) ^ (-1 / 2 : ℝ) = t := by
  set k := √(oscillatorParam ω E α β)
  have hk : k ^ 2 < 1 := sqrt_oscillatorParam_sq_lt_one hω hE h1 h2 h3
  set A := √(2 * E) / ω
  have hA : 0 < A := div_pos (sqrt_pos.2 (by positivity)) hω
  set P : ℝ → ℝ := fun y ↦
    (1 - 2 * E * β ^ 2 - (α ^ 2 - β ^ 2 * ω ^ 2) * y ^ 2) * (2 * E - ω ^ 2 * y ^ 2)
  set g : ℝ → ℝ := fun y ↦ P y ^ (-1 / 2 : ℝ)
  set F : ℝ → ℝ := fun y ↦ ∫ z in (0 : ℝ)..y, g z
  have hP_pos : ∀ y ∈ Ioo (-A) A, 0 < P y := by
    intro y hy
    have hy_abs : |y| < A := abs_lt.2 hy
    have hy2 : ω ^ 2 * y ^ 2 < 2 * E := by
      have hsq1 : (ω * |y|) ^ 2 < √(2 * E) ^ 2 :=
        pow_lt_pow_left₀ ((lt_div_iff₀' hω).1 hy_abs) (mul_nonneg hω.le (abs_nonneg y)) two_ne_zero
      rw [mul_pow, sq_abs, sq_sqrt (by positivity)] at hsq1
      exact hsq1
    have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
    have hfac1 : 0 < 1 - 2 * E * β ^ 2 - (α ^ 2 - β ^ 2 * ω ^ 2) * y ^ 2 := by
      have hmul : (α ^ 2 - β ^ 2 * ω ^ 2) * (ω ^ 2 * y ^ 2) <
          (α ^ 2 - β ^ 2 * ω ^ 2) * (2 * E) :=
        mul_lt_mul_of_pos_left hy2 h2
      have hlt_ω : ((α ^ 2 - β ^ 2 * ω ^ 2) * y ^ 2) * ω ^ 2 <
          (1 - 2 * E * β ^ 2) * ω ^ 2 := by
        calc ((α ^ 2 - β ^ 2 * ω ^ 2) * y ^ 2) * ω ^ 2
            = (α ^ 2 - β ^ 2 * ω ^ 2) * (ω ^ 2 * y ^ 2) := by ring
          _ < (α ^ 2 - β ^ 2 * ω ^ 2) * (2 * E) := hmul
          _ = 2 * α ^ 2 * E - 2 * E * β ^ 2 * ω ^ 2 := by ring
          _ < ω ^ 2 - 2 * E * β ^ 2 * ω ^ 2 := by linarith
          _ = (1 - 2 * E * β ^ 2) * ω ^ 2 := by ring
      have hlt' : (α ^ 2 - β ^ 2 * ω ^ 2) * y ^ 2 < 1 - 2 * E * β ^ 2 :=
        lt_of_mul_lt_mul_right hlt_ω hω2.le
      linarith
    exact mul_pos hfac1 (sub_pos.2 hy2)
  have hg_cont : ContinuousOn g (Ioo (-A) A) := by
    have hP_cont : Continuous P := by fun_prop
    exact hP_cont.continuousOn.rpow_const fun y hy ↦ Or.inl (hP_pos y hy).ne'
  have hF_deriv : ∀ y ∈ Ioo (-A) A, HasDerivAt F (g y) y := by
    intro y hy
    have hsub : uIcc (0 : ℝ) y ⊆ Ioo (-A) A := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [uIcc_of_le hy0]
        exact Icc_subset_Ioo (neg_lt_zero.2 hA) hy.2
      · rw [uIcc_of_ge hy0.le]
        exact Icc_subset_Ioo hy.1 hA
    have hint : IntervalIntegrable g volume 0 y := (hg_cont.mono hsub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hy))
  have hX_mem : ∀ s : ℝ,
      |s| < TauCeti.Real.legendreK k / (ω * √(1 - 2 * E * β ^ 2)) →
      oscillatorX ω E α β s ∈ Ioo (-A) A := by
    intro s hs
    have hΩ : 0 < ω * √(1 - 2 * E * β ^ 2) := mul_pos hω (sqrt_pos.2 (by linarith))
    have hu : |√(1 - 2 * E * β ^ 2) * ω * s| < TauCeti.Real.legendreK k := by
      rw [abs_mul, abs_of_pos (mul_pos (sqrt_pos.2 (by linarith)) hω)]
      have hlt := (lt_div_iff₀' hΩ).1 hs
      rwa [mul_comm ω _] at hlt
    rw [mem_Ioo, ← abs_lt, oscillatorX_def, abs_mul, abs_of_pos hA]
    exact mul_lt_of_lt_one_right hA (abs_jacobiSn_lt_one_of_abs_lt hk hu)
  have hcomp_deriv : ∀ s : ℝ,
      |s| < TauCeti.Real.legendreK k / (ω * √(1 - 2 * E * β ^ 2)) →
      HasDerivAt (fun u ↦ F (oscillatorX ω E α β u) - u) 0 s := by
    intro s hs
    have hXs := hX_mem s hs
    have h1d := hF_deriv (oscillatorX ω E α β s) hXs
    have h2d := hasDerivAt_oscillatorX_eq_sqrt hω hE h1 h2 h3 hs.le
    have hcomp := (h1d.comp s h2d).sub (hasDerivAt_id s)
    refine hcomp.congr_deriv ?_
    have hPs : 0 < P (oscillatorX ω E α β s) := hP_pos _ hXs
    have hmul1 : g (oscillatorX ω E α β s) * √(P (oscillatorX ω E α β s)) = 1 := by
      dsimp only [g]
      rw [← inv_sqrt_eq_rpow, inv_mul_cancel₀ (sqrt_pos.2 hPs).ne']
    linarith
  have hX0 : oscillatorX ω E α β 0 = 0 := by
    simp [oscillatorX_def]
  have hF0 : F (oscillatorX ω E α β 0) - 0 = 0 := by
    simp [F, hX0]
  have hsub := eq_zero_of_hasDerivAt_zero_of_abs_lt
    (F := fun u ↦ F (oscillatorX ω E α β u) - u) hF0 hcomp_deriv ht
  exact sub_eq_zero.1 hsub

/-! ### Minimal positive period, counterexample, and first-order energy expansion -/

/-- Exact minimal positive period `T = 4 K(√m) / (ω √(1 - 2 E β²))` of the deformed harmonic
oscillator. -/
noncomputable def oscillatorPeriod (ω E α β : ℝ) : ℝ :=
  4 * TauCeti.Real.legendreK (√(oscillatorParam ω E α β)) / (ω * √(1 - 2 * E * β ^ 2))

/-- Definitional unfolding lemma for `oscillatorPeriod`. -/
theorem oscillatorPeriod_def (ω E α β : ℝ) :
    oscillatorPeriod ω E α β =
      4 * TauCeti.Real.legendreK (√(oscillatorParam ω E α β)) /
        (ω * √(1 - 2 * E * β ^ 2)) := (rfl)

/-- Hypergeometric parameter-form period
`(2 π / ω) ₂F₁(1/2, 1/2; 1; m(E)) / √(1 - 2 E β²)`, providing the smooth continuation across
`E = 0`. -/
noncomputable def oscillatorPeriodSeries (ω E α β : ℝ) : ℝ :=
  (2 * π / ω) *
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (oscillatorParam ω E α β) /
      √(1 - 2 * E * β ^ 2)

/-- Definitional unfolding lemma for `oscillatorPeriodSeries`. -/
theorem oscillatorPeriodSeries_def (ω E α β : ℝ) :
    oscillatorPeriodSeries ω E α β =
      (2 * π / ω) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (oscillatorParam ω E α β) /
          √(1 - 2 * E * β ^ 2) := (rfl)

/-- Agreement between `oscillatorPeriod` and `oscillatorPeriodSeries` for nonnegative energies
`E ≥ 0` with `0 ≤ α² - β² ω²`, `2 β² E < 1`, and `2 α² E < ω²`. -/
theorem oscillatorPeriod_eq_oscillatorPeriodSeries {ω E α β : ℝ}
    (hω : 0 < ω) (hE : 0 ≤ E) (h1 : 0 < 1 - 2 * β ^ 2 * E)
    (h2 : 0 ≤ α ^ 2 - β ^ 2 * ω ^ 2) (h3 : 2 * α ^ 2 * E < ω ^ 2) :
    oscillatorPeriod ω E α β = oscillatorPeriodSeries ω E α β := by
  have hm_nonneg : 0 ≤ oscillatorParam ω E α β := by
    rw [oscillatorParam_def]
    exact div_nonneg (mul_nonneg (mul_nonneg two_pos.le hE) h2)
      (mul_nonneg (sq_nonneg ω) (by linarith))
  have hm_lt : oscillatorParam ω E α β < 1 := oscillatorParam_lt_one hω h1 h3
  have hk_sq : √(oscillatorParam ω E α β) ^ 2 = oscillatorParam ω E α β :=
    sq_sqrt hm_nonneg
  have hK := TauCeti.Real.legendreK_eq_ordinaryHypergeometric
    (k := √(oscillatorParam ω E α β)) (by rwa [hk_sq])
  rw [hk_sq] at hK
  rw [oscillatorPeriod_def, oscillatorPeriodSeries_def, hK]
  ring

private theorem periodic_oscillatorX_iff {ω E α β : ℝ}
    (hω : 0 < ω) (hE : 0 < E) (h1 : 0 < 1 - 2 * β ^ 2 * E) (T : ℝ) :
    Function.Periodic (oscillatorX ω E α β) T ↔
      Function.Periodic (TauCeti.Real.jacobiSn (√(oscillatorParam ω E α β)))
        (√(1 - 2 * E * β ^ 2) * ω * T) := by
  set k := √(oscillatorParam ω E α β)
  set A := √(2 * E) / ω
  set Ω := √(1 - 2 * E * β ^ 2) * ω
  have hA : A ≠ 0 := (div_pos (sqrt_pos.2 (by positivity)) hω).ne'
  have hΩ : Ω ≠ 0 := (mul_pos (sqrt_pos.2 (by linarith)) hω).ne'
  simp only [Function.Periodic, oscillatorX_def]
  constructor
  · intro h u
    have hu := h (u / Ω)
    have hmul1 : Ω * (u / Ω + T) = u + Ω * T := by
      field_simp
    have hmul2 : Ω * (u / Ω) = u := mul_div_cancel₀ u hΩ
    rw [hmul1, hmul2] at hu
    exact mul_left_cancel₀ hA hu
  · intro h t
    rw [mul_add, h (Ω * t)]

/-- `oscillatorPeriod ω E α β` is the least positive period of `oscillatorX ω E α β`. -/
theorem isLeast_oscillatorX_period {ω E α β : ℝ}
    (hω : 0 < ω) (hE : 0 < E) (h1 : 0 < 1 - 2 * β ^ 2 * E)
    (h2 : 0 < α ^ 2 - β ^ 2 * ω ^ 2) (h3 : 2 * α ^ 2 * E < ω ^ 2) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (oscillatorX ω E α β) T}
      (oscillatorPeriod ω E α β) := by
  set k := √(oscillatorParam ω E α β)
  set Ω := √(1 - 2 * E * β ^ 2) * ω
  have hk : k ^ 2 < 1 := sqrt_oscillatorParam_sq_lt_one hω hE h1 h2 h3
  have hΩ : 0 < Ω := mul_pos (sqrt_pos.2 (by linarith)) hω
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk
  have hleast := TauCeti.Real.isLeast_jacobiSn_period hk
  have hΩT : Ω * oscillatorPeriod ω E α β = 4 * TauCeti.Real.legendreK k := by
    rw [oscillatorPeriod_def]
    have hΩ0 : Ω ≠ 0 := hΩ.ne'
    have hs0 : √(1 - 2 * E * β ^ 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
    dsimp only [Ω, k]
    field_simp
  refine ⟨⟨?_, ?_⟩, fun T ⟨hT, hper⟩ ↦ ?_⟩
  · rw [oscillatorPeriod_def]
    have hden : 0 < ω * √(1 - 2 * E * β ^ 2) := mul_pos hω (sqrt_pos.2 (by linarith))
    exact div_pos (mul_pos (by norm_num) hK) hden
  · rw [periodic_oscillatorX_iff hω hE h1, hΩT]
    exact hleast.1.2
  · rw [periodic_oscillatorX_iff hω hE h1] at hper
    have hle : 4 * TauCeti.Real.legendreK k ≤ Ω * T :=
      hleast.2 ⟨mul_pos hΩ hT, hper⟩
    rw [← hΩT] at hle
    exact le_of_mul_le_mul_left hle hΩ

/-- The candidate period `2 π K(√m) / (ω √(1 - 2 E β²))` is never a period of
`oscillatorX ω E α β` anywhere in the elliptic regime. -/
theorem not_periodic_paperPeriod {ω E α β : ℝ}
    (hω : 0 < ω) (hE : 0 < E) (h1 : 0 < 1 - 2 * β ^ 2 * E)
    (h2 : 0 < α ^ 2 - β ^ 2 * ω ^ 2) (h3 : 2 * α ^ 2 * E < ω ^ 2) :
    ¬ Function.Periodic (oscillatorX ω E α β)
      (2 * π * TauCeti.Real.legendreK (√(oscillatorParam ω E α β)) /
        (ω * √(1 - 2 * E * β ^ 2))) := by
  intro hper
  set k := √(oscillatorParam ω E α β)
  set Ω := √(1 - 2 * E * β ^ 2) * ω
  have hk : k ^ 2 < 1 := sqrt_oscillatorParam_sq_lt_one hω hE h1 h2 h3
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk
  rw [periodic_oscillatorX_iff hω hE h1] at hper
  have hΩP : Ω * (2 * π * TauCeti.Real.legendreK k / (ω * √(1 - 2 * E * β ^ 2))) =
      2 * π * TauCeti.Real.legendreK k := by
    have hω0 : ω ≠ 0 := hω.ne'
    have hs0 : √(1 - 2 * E * β ^ 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
    dsimp only [Ω]
    field_simp
  rw [hΩP] at hper
  have hval : TauCeti.Real.jacobiSn k
      (TauCeti.Real.legendreK k + 2 * π * TauCeti.Real.legendreK k) = 1 := by
    rw [hper (TauCeti.Real.legendreK k), TauCeti.Real.jacobiSn_legendreK hk]
  obtain ⟨n, hn⟩ := (TauCeti.Real.jacobiSn_eq_one_iff hk).1 hval
  have hpi : 2 * (n : ℝ) = π := by
    have hmul : (2 * (n : ℝ) - π) * (2 * TauCeti.Real.legendreK k) = 0 := by linarith
    have hne : 2 * TauCeti.Real.legendreK k ≠ 0 := (mul_pos two_pos hK).ne'
    linarith [(mul_eq_zero.1 hmul).resolve_right hne]
  have hlt1 : ((1 : ℤ) : ℝ) < (n : ℝ) := by
    push_cast
    linarith [Real.pi_gt_three]
  have hlt2 : (n : ℝ) < ((2 : ℤ) : ℝ) := by
    push_cast
    linarith [Real.pi_lt_four]
  have hn1 : (1 : ℤ) < n := Int.cast_lt.1 hlt1
  have hn2 : n < (2 : ℤ) := Int.cast_lt.1 hlt2
  omega

/-- Concrete counterexample at `ω = 1, E = 1 / 4, α = 1, β = 1 / 2` verifying all regime
hypotheses and showing that `2 π K(√m) / (ω √(1 - 2 E β²))` is not a period. -/
theorem counterexample_paperPeriod :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 4 ∧
      (0 : ℝ) < 1 - 2 * (1 / 2 : ℝ) ^ 2 * (1 / 4) ∧
      (0 : ℝ) < (1 : ℝ) ^ 2 - (1 / 2) ^ 2 * 1 ^ 2 ∧
      2 * (1 : ℝ) ^ 2 * (1 / 4) < 1 ^ 2 ∧
      ¬ Function.Periodic (oscillatorX 1 (1 / 4) 1 (1 / 2))
        (2 * π * TauCeti.Real.legendreK (√(oscillatorParam 1 (1 / 4) 1 (1 / 2))) /
          (1 * √(1 - 2 * (1 / 4) * (1 / 2) ^ 2))) := by
  refine ⟨one_pos, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact not_periodic_paperPeriod one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Value of `oscillatorPeriod` at zero energy: `T(0) = 2 π / ω`. -/
@[simp]
theorem oscillatorPeriod_zero (ω α β : ℝ) : oscillatorPeriod ω 0 α β = 2 * π / ω := by
  simp [oscillatorPeriod_def, oscillatorParam_def]
  ring

/-- Value of `oscillatorPeriodSeries` at zero energy: `T_series(0) = 2 π / ω`. -/
@[simp]
theorem oscillatorPeriodSeries_zero (ω α β : ℝ) :
    oscillatorPeriodSeries ω 0 α β = 2 * π / ω := by
  simp [oscillatorPeriodSeries_def, oscillatorParam_def]

private theorem hasDerivAt_ordinaryHypergeometric_half_half_one_zero :
    HasDerivAt (fun m : ℝ ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 m) (1 / 4) 0 := by
  have hrad : 0 < (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 / 2) 1).radius :=
    zero_lt_one.trans_le (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ (1 / 2) (1 / 2) 1)
  have hps : HasFPowerSeriesAt
      (fun m : ℝ ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 m)
      (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 / 2) 1) 0 :=
    ((ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 / 2) 1).hasFPowerSeriesOnBall
      hrad).hasFPowerSeriesAt
  refine hps.hasDerivAt.congr_deriv ?_
  rw [ordinaryHypergeometricSeries_apply_eq (1 / 2 : ℝ) (1 / 2) 1 1 1]
  simp [ascPochhammer_one]
  norm_num

private theorem hasDerivAt_one_sub_two_mul_sq_zero (β : ℝ) :
    HasDerivAt (fun E : ℝ ↦ 1 - 2 * E * β ^ 2) (-2 * β ^ 2) 0 := by
  have hid := ((hasDerivAt_id (0 : ℝ)).mul_const (2 * β ^ 2)).const_sub 1
  refine (hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun E ↦ ?_)).congr_deriv ?_
  · simp only [id_eq]
    ring
  · ring

private theorem hasDerivAt_oscillatorParam_zero {ω : ℝ} (hω : 0 < ω) (α β : ℝ) :
    HasDerivAt (fun E ↦ oscillatorParam ω E α β)
      (2 * (α ^ 2 - β ^ 2 * ω ^ 2) / ω ^ 2) 0 := by
  have hnum : HasDerivAt (fun E : ℝ ↦ 2 * E * (α ^ 2 - β ^ 2 * ω ^ 2))
      (2 * (α ^ 2 - β ^ 2 * ω ^ 2)) 0 := by
    have hid := (hasDerivAt_id (0 : ℝ)).mul_const (2 * (α ^ 2 - β ^ 2 * ω ^ 2))
    refine (hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun E ↦ ?_)).congr_deriv ?_
    · simp only [id_eq]
      ring
    · ring
  have hden : HasDerivAt (fun E : ℝ ↦ ω ^ 2 * (1 - 2 * E * β ^ 2))
      (ω ^ 2 * (-2 * β ^ 2)) 0 :=
    (hasDerivAt_one_sub_two_mul_sq_zero β).const_mul (ω ^ 2)
  have hden0 : ω ^ 2 * (1 - 2 * (0 : ℝ) * β ^ 2) ≠ 0 := by
    simpa using (sq_pos_of_pos hω).ne'
  have hdiv := hnum.div hden hden0
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun E ↦ ?_)).congr_deriv ?_
  · rfl
  · have hω0 : ω ≠ 0 := hω.ne'
    field_simp
    ring

/-- First-order derivative of `oscillatorPeriodSeries ω · α β` at `E = 0`. -/
theorem hasDerivAt_oscillatorPeriodSeries_zero {ω : ℝ} (hω : 0 < ω) (α β : ℝ) :
    HasDerivAt (fun E ↦ oscillatorPeriodSeries ω E α β)
      ((2 * π / ω) * ((1 / 2) * (β ^ 2 + α ^ 2 / ω ^ 2))) 0 := by
  have hm := hasDerivAt_oscillatorParam_zero hω α β
  have hm0 : oscillatorParam ω 0 α β = 0 := by simp [oscillatorParam_def]
  have hF0 : HasDerivAt (fun m : ℝ ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 m)
      (1 / 4) (oscillatorParam ω 0 α β) := by
    simpa [hm0] using hasDerivAt_ordinaryHypergeometric_half_half_one_zero
  have hF : HasDerivAt
      (fun E ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (oscillatorParam ω E α β))
      ((1 / 4) * (2 * (α ^ 2 - β ^ 2 * ω ^ 2) / ω ^ 2)) 0 :=
    hF0.comp 0 hm
  have hS : HasDerivAt (fun E : ℝ ↦ √(1 - 2 * E * β ^ 2)) (-β ^ 2) 0 := by
    have hsq := (hasDerivAt_one_sub_two_mul_sq_zero β).sqrt
      (by norm_num : (1 : ℝ) - 2 * 0 * β ^ 2 ≠ 0)
    refine hsq.congr_deriv ?_
    norm_num
    ring
  have hS0 : √(1 - 2 * (0 : ℝ) * β ^ 2) ≠ 0 := by norm_num
  have hQ := (hF.div hS hS0).const_mul (2 * π / ω)
  refine (hQ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun E ↦ ?_)).congr_deriv ?_
  · rw [oscillatorPeriodSeries_def]
    simp only [Pi.div_apply]
    ring
  · have hω0 : ω ≠ 0 := hω.ne'
    rw [hm0, ordinaryHypergeometric_zero]
    norm_num
    field_simp
    exact Or.inl (by ring)

/-- First-order asymptotic expansion of `oscillatorPeriodSeries ω E α β` as `E → 0`:
`T_series(E) = (2 π / ω) (1 + (1 / 2) (β² + α² / ω²) E) + o(E)`. -/
theorem oscillatorPeriodSeries_asymptotic {ω : ℝ} (hω : 0 < ω) (α β : ℝ) :
    (fun E ↦ oscillatorPeriodSeries ω E α β -
      (2 * π / ω) * (1 + (1 / 2) * (β ^ 2 + α ^ 2 / ω ^ 2) * E)) =o[𝓝 0] id := by
  have h := (hasDerivAt_oscillatorPeriodSeries_zero hω α β).isLittleO
  simp only [sub_zero, smul_eq_mul, oscillatorPeriodSeries_zero] at h
  refine h.congr_left fun E ↦ ?_
  ring

private theorem eventually_oscillatorPeriod_eq_series {ω α β : ℝ}
    (hω : 0 < ω) (h2 : 0 ≤ α ^ 2 - β ^ 2 * ω ^ 2) :
    ∀ᶠ E in 𝓝[≥] (0 : ℝ), oscillatorPeriod ω E α β = oscillatorPeriodSeries ω E α β := by
  have h1_ev : ∀ᶠ E in 𝓝 (0 : ℝ), 0 < 1 - 2 * β ^ 2 * E :=
    (isOpen_lt continuous_const
      (by fun_prop : Continuous fun E : ℝ ↦ 1 - 2 * β ^ 2 * E)).eventually_mem (by norm_num)
  have h3_ev : ∀ᶠ E in 𝓝 (0 : ℝ), 2 * α ^ 2 * E < ω ^ 2 :=
    (isOpen_lt (by fun_prop : Continuous fun E : ℝ ↦ 2 * α ^ 2 * E)
      continuous_const).eventually_mem (by simpa using sq_pos_of_pos hω)
  have h1_nhds : ∀ᶠ E in 𝓝[≥] (0 : ℝ), 0 < 1 - 2 * β ^ 2 * E := nhdsWithin_le_nhds h1_ev
  have h3_nhds : ∀ᶠ E in 𝓝[≥] (0 : ℝ), 2 * α ^ 2 * E < ω ^ 2 := nhdsWithin_le_nhds h3_ev
  filter_upwards [self_mem_nhdsWithin, h1_nhds, h3_nhds] with E hE h1 h3
  exact oscillatorPeriod_eq_oscillatorPeriodSeries hω hE h1 h2 h3

/-- Right-hand derivative of `oscillatorPeriod ω · α β` at `E = 0` on `E ≥ 0`. -/
theorem hasDerivWithinAt_oscillatorPeriod_zero {ω α β : ℝ}
    (hω : 0 < ω) (h2 : 0 ≤ α ^ 2 - β ^ 2 * ω ^ 2) :
    HasDerivWithinAt (fun E ↦ oscillatorPeriod ω E α β)
      ((2 * π / ω) * ((1 / 2) * (β ^ 2 + α ^ 2 / ω ^ 2))) (Set.Ici 0) 0 := by
  have hd := (hasDerivAt_oscillatorPeriodSeries_zero hω α β).hasDerivWithinAt
    (s := Set.Ici 0)
  exact hd.congr_of_eventuallyEq (eventually_oscillatorPeriod_eq_series hω h2)
    (by simp)

/-- First-order asymptotic expansion of `oscillatorPeriod ω E α β` as `E → 0⁺` (`E ≥ 0`):
`T(E) = (2 π / ω) (1 + (1 / 2) (β² + α² / ω²) E) + o(E)`. -/
theorem oscillatorPeriod_asymptotic_within {ω α β : ℝ}
    (hω : 0 < ω) (h2 : 0 ≤ α ^ 2 - β ^ 2 * ω ^ 2) :
    (fun E ↦ oscillatorPeriod ω E α β -
      (2 * π / ω) * (1 + (1 / 2) * (β ^ 2 + α ^ 2 / ω ^ 2) * E)) =o[𝓝[≥] 0] id := by
  have h := (hasDerivWithinAt_oscillatorPeriod_zero hω h2).isLittleO
  simp only [sub_zero, smul_eq_mul, oscillatorPeriod_zero] at h
  refine h.congr_left fun E ↦ ?_
  ring

/-- When `α² = β² ω²`, the elliptic parameter `m` vanishes identically and `oscillatorPeriod`
is two-sided differentiable at `E = 0`. -/
theorem hasDerivAt_oscillatorPeriod_zero_of_eq {ω α β : ℝ}
    (hω : 0 < ω) (h2 : α ^ 2 = β ^ 2 * ω ^ 2) :
    HasDerivAt (fun E ↦ oscillatorPeriod ω E α β)
      ((2 * π / ω) * ((1 / 2) * (β ^ 2 + α ^ 2 / ω ^ 2))) 0 := by
  have hd := hasDerivAt_oscillatorPeriodSeries_zero hω α β
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun E ↦ ?_)
  have hm : oscillatorParam ω E α β = 0 := by
    simp [oscillatorParam_def, h2]
  simp [oscillatorPeriod_def, oscillatorPeriodSeries_def, hm]
  ring

/-- Two-sided first-order asymptotic expansion of `oscillatorPeriod` at `E = 0` when
`α² = β² ω²`. -/
theorem oscillatorPeriod_asymptotic_of_eq {ω α β : ℝ}
    (hω : 0 < ω) (h2 : α ^ 2 = β ^ 2 * ω ^ 2) :
    (fun E ↦ oscillatorPeriod ω E α β -
      (2 * π / ω) * (1 + (1 / 2) * (β ^ 2 + α ^ 2 / ω ^ 2) * E)) =o[𝓝 0] id := by
  have h := (hasDerivAt_oscillatorPeriod_zero_of_eq hω h2).isLittleO
  simp only [sub_zero, smul_eq_mul, oscillatorPeriod_zero] at h
  refine h.congr_left fun E ↦ ?_
  ring

/-- When `α² - β² ω² > 0`, `oscillatorPeriod` is not two-sided differentiable at `E = 0`
because `√m` is totalized to `0` for `m < 0` (`E < 0`). -/
theorem not_differentiableAt_oscillatorPeriod_zero {ω α β : ℝ}
    (hω : 0 < ω) (h2 : 0 < α ^ 2 - β ^ 2 * ω ^ 2) :
    ¬ DifferentiableAt ℝ (fun E ↦ oscillatorPeriod ω E α β) 0 := by
  intro hdiff
  have hright := hasDerivWithinAt_oscillatorPeriod_zero hω h2.le
  have hleft : HasDerivWithinAt (fun E ↦ oscillatorPeriod ω E α β)
      ((2 * π / ω) * β ^ 2) (Set.Iic 0) 0 := by
    have hsq := (hasDerivAt_one_sub_two_mul_sq_zero β).sqrt
      (by norm_num : (1 : ℝ) - 2 * 0 * β ^ 2 ≠ 0)
    have hinv := (hsq.inv (by norm_num)).const_mul (2 * π / ω)
    have hd_within : HasDerivWithinAt
        (fun E : ℝ ↦ (2 * π / ω) * (√(1 - 2 * E * β ^ 2))⁻¹)
        ((2 * π / ω) * β ^ 2) (Set.Iic 0) 0 := by
      refine (hinv.congr_deriv ?_).hasDerivWithinAt
      norm_num
      ring
    have h1_ev : ∀ᶠ E in 𝓝 (0 : ℝ), 0 < 1 - 2 * E * β ^ 2 :=
      (isOpen_lt continuous_const
        (by fun_prop : Continuous fun E : ℝ ↦ 1 - 2 * E * β ^ 2)).eventually_mem (by norm_num)
    have h1_nhds : ∀ᶠ E in 𝓝[≤] (0 : ℝ), 0 < 1 - 2 * E * β ^ 2 := nhdsWithin_le_nhds h1_ev
    refine hd_within.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin, h1_nhds] with E hE h1
    have hm_nonpos : oscillatorParam ω E α β ≤ 0 := by
      rw [oscillatorParam_def]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos two_pos.le hE) h2.le)
        (mul_nonneg (sq_nonneg ω) h1.le)
    rw [oscillatorPeriod_def, sqrt_eq_zero_of_nonpos hm_nonpos,
      TauCeti.Real.legendreK_zero]
    ring
  have h1_eq : (2 * π / ω) * ((1 / 2) * (β ^ 2 + α ^ 2 / ω ^ 2)) =
      deriv (fun E ↦ oscillatorPeriod ω E α β) 0 := by
    rw [← hright.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)),
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))]
  have h2_eq : (2 * π / ω) * β ^ 2 =
      deriv (fun E ↦ oscillatorPeriod ω E α β) 0 := by
    rw [← hleft.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ)),
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))]
  have heq : (2 * π / ω) * ((1 / 2) * (β ^ 2 + α ^ 2 / ω ^ 2)) = (2 * π / ω) * β ^ 2 :=
    h1_eq.trans h2_eq.symm
  have h2pi : 2 * π / ω ≠ 0 := (div_pos (mul_pos two_pos Real.pi_pos) hω).ne'
  have hinner := mul_left_cancel₀ h2pi heq
  have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
  have hmul := congrArg (fun x ↦ ω ^ 2 * x) hinner
  have hω0 : ω ≠ 0 := hω.ne'
  field_simp at hmul
  linarith

end Papers.arxiv_2307_09828
