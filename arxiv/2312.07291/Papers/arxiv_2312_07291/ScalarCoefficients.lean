module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Khoroshikh, V. G. Kurbatov, "An
   approximation of matrix exponential by a truncated Laguerre series", arXiv:2312.07291,
   https://arxiv.org/abs/2312.07291. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2312_07291.LaguerreFunctions

import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Scalar Laguerre Coefficients of Exponential Functions

Defines the scalar exponential kernel $h_\lambda(t) = e^{\lambda t}$
($\mathrm{Re}\lambda < 0$) and its generalized Laguerre coefficients
$s_{n,\tau,\alpha,\lambda}$ as well as polynomial-weighted moments $q_{n,\tau,\alpha,j,\lambda}$.
Establishes the hypergeometric closed-form representation via Gauss's ${}_2F_1$, polynomial
termination for negative integer first parameter, Schwarz reflection conjugation symmetry, the
$\alpha = 0$ closed form and recurrence, and complex analyticity with higher derivatives in
$\lambda$.

## Main declarations

- `Papers.arxiv_2312_07291.expKernel`: scalar exponential $h_\lambda(t) = e^{\lambda t}$.
- `Papers.arxiv_2312_07291.norm_expKernel_sq_Ioi`:
  $\int_0^\infty |h_\lambda(t)|^2\,dt = (-2\mathrm{Re}\lambda)^{-1}$.
- `Papers.arxiv_2312_07291.scalarLaguerreCoeff`:
  $s_{n,\tau,\alpha,\lambda} = \int_0^\infty e^{\lambda t} l_{n,\tau}^\alpha(t)\,dt$.
- `Papers.arxiv_2312_07291.weightedLaguerreCoeff`:
  $q_{n,\tau,\alpha,j,\lambda} = \int_0^\infty t^j e^{\lambda t} l_{n,\tau}^\alpha(t)\,dt$.
- `Papers.arxiv_2312_07291.star_scalarLaguerreCoeff`:
  $\overline{s_{n,\tau,\alpha,\lambda}} = s_{n,\tau,\alpha,\bar{\lambda}}$.
- `Papers.arxiv_2312_07291.scalarLaguerreCoeff_eq_hypergeometric`,
  `Papers.arxiv_2312_07291.scalarLaguerreCoeff_zero_alpha`: hypergeometric and $\alpha = 0$
  formulas for $s_{n,\tau,\alpha,\lambda}$.
- `Papers.arxiv_2312_07291.isPolynomial_hypergeometric_coeff`,
  `Papers.arxiv_2312_07291.weightedLaguerreCoeff_eq_hypergeometric`: polynomial termination of
  ${}_2F_1(-n, \cdot, \cdot, z)$ and moment formula.
- `Papers.arxiv_2312_07291.scalarLaguerreCoeff_zero_alpha_zero`,
  `Papers.arxiv_2312_07291.scalarLaguerreCoeff_zero_alpha_succ`: recurrence for $\alpha = 0$.
- `Papers.arxiv_2312_07291.analyticAt_scalarLaguerreCoeff`,
  `Papers.arxiv_2312_07291.iteratedDeriv_scalarLaguerreCoeff`: holomorphicity and higher
  derivatives in $\lambda$.

## Source correspondence

Corresponds to Section 3 (`\label{s:coeff}`, lines 211–324) and Section 6 (`\label{s:alpha=0}`,
lines 596–605) of `LO.tex` (`arXiv:2312.07291`).

## Formalization Notes

- In `LO.tex` line 237, the integrand writes $h_{\alpha,\lambda}(t)$
  instead of $h_\lambda(t)$; formalized with `expKernel lam t`.
- In `LO.tex` line 300, the denominator of $q_{n,\tau,\alpha,\lambda}$
  is printed as $(\tau/2 - \lambda)^{\alpha/2 + 1}$ instead of
  $(\tau/2 - \lambda)^{\alpha/2 + j + 1}$; formalized with exponent $\alpha/2 + j + 1$.
-/

public section

open MeasureTheory Set Filter Topology Complex
open scoped Nat

namespace Papers.arxiv_2312_07291

/-! ### Exponential kernel and Laguerre coefficients -/

/-- The scalar exponential kernel `h_λ(t) = exp(λ * t)`. -/
noncomputable def expKernel (lam : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (lam * (t : ℂ))

/-- Definitional unfolding of `expKernel`. -/
lemma expKernel_def (lam : ℂ) (t : ℝ) : expKernel lam t = Complex.exp (lam * (t : ℂ)) := by
  unfold expKernel; rfl

/-- Squared `L₂(0, ∞)` norm of `expKernel lam` for `Re(λ) < 0`:
`∫ t in Ioi 0, ‖exp(λ t)‖^2 = 1 / (-2 * Re(λ))`. -/
theorem norm_expKernel_sq_Ioi {lam : ℂ} (hlam : lam.re < 0) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), ‖expKernel lam t‖ ^ 2 = 1 / (-2 * lam.re) := by
  have hr : 0 < -2 * lam.re := by linarith
  have hnorm : ∀ t : ℝ, ‖expKernel lam t‖ ^ 2 = Real.exp (-((-2 * lam.re) * t)) := by
    intro t
    rw [expKernel_def, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hnorm]
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr
  simpa [Real.Gamma_one] using hint

/-- The Laguerre coefficient `s_{n,τ,α,λ} = ∫_0^∞ e^{λ t} l_{n,τ}^α(t) dt`. -/
noncomputable def scalarLaguerreCoeff (n : ℕ) (τ α : ℝ) (lam : ℂ) : ℂ :=
  ∫ t : ℝ in Set.Ioi (0 : ℝ), expKernel lam t * ((genLaguerreFun n τ α t : ℝ) : ℂ)

/-- Definitional unfolding of `scalarLaguerreCoeff`. -/
lemma scalarLaguerreCoeff_def (n : ℕ) (τ α : ℝ) (lam : ℂ) :
    scalarLaguerreCoeff n τ α lam =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), expKernel lam t * ((genLaguerreFun n τ α t : ℝ) : ℂ) := by
  unfold scalarLaguerreCoeff; rfl

/-- The polynomial-weighted Laguerre coefficient
`q_{n,τ,α,j,λ} = ∫_0^∞ t^j e^{λ t} l_{n,τ}^α(t) dt`. -/
noncomputable def weightedLaguerreCoeff (n : ℕ) (τ α : ℝ) (j : ℕ) (lam : ℂ) : ℂ :=
  ∫ t : ℝ in Set.Ioi (0 : ℝ),
    (t : ℂ) ^ j * expKernel lam t * ((genLaguerreFun n τ α t : ℝ) : ℂ)

/-- Definitional unfolding of `weightedLaguerreCoeff`. -/
lemma weightedLaguerreCoeff_def (n : ℕ) (τ α : ℝ) (j : ℕ) (lam : ℂ) :
    weightedLaguerreCoeff n τ α j lam =
      ∫ t : ℝ in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ j * expKernel lam t * ((genLaguerreFun n τ α t : ℝ) : ℂ) := by
  unfold weightedLaguerreCoeff; rfl

@[simp]
lemma weightedLaguerreCoeff_zero (n : ℕ) (τ α : ℝ) (lam : ℂ) :
    weightedLaguerreCoeff n τ α 0 lam = scalarLaguerreCoeff n τ α lam := by
  simp [weightedLaguerreCoeff_def, scalarLaguerreCoeff_def]

/-- Schwarz reflection symmetry `star (s_{n,τ,α,λ}) = s_{n,τ,α,star λ}`. -/
theorem star_scalarLaguerreCoeff (n : ℕ) (τ α : ℝ) (lam : ℂ) :
    star (scalarLaguerreCoeff n τ α lam) = scalarLaguerreCoeff n τ α (star lam) := by
  rw [scalarLaguerreCoeff_def, scalarLaguerreCoeff_def, Complex.star_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [expKernel_def, ← Complex.exp_conj]

/-! ### Polynomial termination of `${}_2F_1(-n, b, c, z)` -/

/-- For a natural number `n`, the ordinary hypergeometric function `₂F₁ (-n) b c z` reduces to a
finite polynomial sum of degree at most `n`. -/
theorem isPolynomial_hypergeometric_coeff (n : ℕ) (b c z : ℂ) :
    ₂F₁ (-(n : ℂ)) b c z =
      ∑ k ∈ Finset.range (n + 1),
        ordinaryHypergeometricCoefficient (-(n : ℂ)) b c k * z ^ k := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hnk : n < k := Nat.lt_of_not_ge (fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
  have hzero := ordinaryHypergeometricSeries_eq_zero_of_neg_nat (𝔸 := ℂ) (a := -(n : ℂ))
    (b := b) (c := c) (n := k) (k := n) (Or.inl (neg_neg (n : ℂ)).symm) hnk
  have happ : ordinaryHypergeometricSeries ℂ (-(n : ℂ)) b c k (fun _ ↦ z) = 0 := by
    rw [hzero]; rfl
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul] at happ
  exact happ

/-! ### Closed-form hypergeometric and `α = 0` formulas -/

private lemma integrable_finset_sum_complex {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ t, ∑ i ∈ s, f i t ∂μ = ∑ i ∈ s, ∫ t, f i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_complex s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma ascPochhammer_eval_neg_nat {n k : ℕ} (hkn : k ≤ n) :
    (ascPochhammer ℂ k).eval (-(n : ℂ)) =
      (-1 : ℂ) ^ k * (n.choose k : ℂ) * (k ! : ℂ) := by
  induction k generalizing n with
  | zero => simp
  | succ m ih =>
    have hmn : m ≤ n := Nat.le_of_succ_le hkn
    have hsub : 1 ≤ n - m := Nat.le_sub_of_add_le (by omega)
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih hmn]
    have hch : (n.choose (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) =
        (n.choose m : ℂ) * ((n - m : ℕ) : ℂ) := by
      exact_mod_cast Nat.choose_succ_right_eq n m
    have hcast : ((n - m : ℕ) : ℂ) = (n : ℂ) - (m : ℂ) := Nat.cast_sub hmn
    rw [hcast] at hch
    calc
      (-1 : ℂ) ^ m * (n.choose m : ℂ) * (m ! : ℂ) * (-(n : ℂ) + (m : ℂ))
        = (-1 : ℂ) ^ (m + 1) * ((n.choose m : ℂ) * ((n : ℂ) - (m : ℂ))) * (m ! : ℂ) := by
            rw [pow_succ]; ring
      _ = (-1 : ℂ) ^ (m + 1) * ((n.choose (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ)) * (m ! : ℂ) := by
            rw [← hch]
      _ = (-1 : ℂ) ^ (m + 1) * (n.choose (m + 1) : ℂ) * (((m + 1)! : ℕ) : ℂ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring

private lemma ascPochhammer_eval_one (k : ℕ) :
    (ascPochhammer ℂ k).eval (1 : ℂ) = (k ! : ℂ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma ascPochhammer_eval_ofReal (x : ℝ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (x : ℂ) = (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast
    ring

private lemma ascPochhammer_real_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    have hpos : 0 < x + (m : ℝ) := by positivity
    exact mul_pos ih hpos

private lemma gamma_add_nat_real {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + (k : ℝ)) = (ascPochhammer ℝ k).eval x * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : x + ((m + 1 : ℕ) : ℝ) = (x + (m : ℝ)) + 1 := by push_cast; ring
    have hne : x + (m : ℝ) ≠ 0 := by positivity
    rw [h1, Real.Gamma_add_one hne, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    ring

private lemma choose_add_self_mul_fac (x : ℝ) (k : ℕ) :
    Ring.choose (x + (k : ℝ)) k * (k ! : ℝ) = (ascPochhammer ℝ k).eval (x + 1) := by
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    have hsmul := Ring.choose_smul_choose (x + ((m + 1 : ℕ) : ℝ)) (Nat.le_add_left 1 m)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
      Nat.add_sub_cancel] at hsmul
    have hsub : x + ((m + 1 : ℕ) : ℝ) - (1 : ℕ) = x + (m : ℝ) := by push_cast; ring
    rw [hsub] at hsmul
    calc
      Ring.choose (x + ((m + 1 : ℕ) : ℝ)) (m + 1) * (((m + 1)! : ℕ) : ℝ)
        = (((m + 1 : ℕ) : ℝ) * Ring.choose (x + ((m + 1 : ℕ) : ℝ)) (m + 1)) * (m ! : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ = (x + ((m + 1 : ℕ) : ℝ)) * (Ring.choose (x + (m : ℝ)) m * (m ! : ℝ)) := by
            rw [hsmul]; ring
      _ = Polynomial.eval (x + 1) (ascPochhammer ℝ (m + 1)) := by
            rw [ih x, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_X, Polynomial.eval_natCast]
            push_cast; ring

private lemma choose_add_mul_ascPochhammer_real (α : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    Ring.choose ((n : ℝ) + α) (n - k) * (ascPochhammer ℝ k).eval (α + 1) =
      (n.choose k : ℝ) * Ring.choose ((n : ℝ) + α) n * (k ! : ℝ) := by
  have h1 := Ring.choose_smul_choose ((n : ℝ) + α) (Nat.sub_le n k)
  rw [Nat.sub_sub_self hkn, Nat.choose_symm hkn, nsmul_eq_mul] at h1
  have harg : (n : ℝ) + α - ((n - k : ℕ) : ℝ) = α + (k : ℝ) := by
    rw [Nat.cast_sub hkn]; ring
  have h2 := choose_add_self_mul_fac α k
  rw [← harg] at h2
  calc
    Ring.choose ((n : ℝ) + α) (n - k) * (ascPochhammer ℝ k).eval (α + 1)
      = Ring.choose ((n : ℝ) + α) (n - k) *
          (Ring.choose ((n : ℝ) + α - ((n - k : ℕ) : ℝ)) k * (k ! : ℝ)) := by rw [h2]
    _ = (Ring.choose ((n : ℝ) + α) (n - k) *
          Ring.choose ((n : ℝ) + α - ((n - k : ℕ) : ℝ)) k) * (k ! : ℝ) := by ring
    _ = (n.choose k : ℝ) * Ring.choose ((n : ℝ) + α) n * (k ! : ℝ) := by rw [← h1]

private lemma integrableOn_cpow_mul_exp_neg_mul {z c : ℂ} (hz : 0 < z.re) (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-c * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-c * (t : ℂ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (Set.Ioi (0 : ℝ)) := by
      refine ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun t ht ↦ ?_
      exact Or.inl (by simpa using ht)
    have h2 : ContinuousOn (fun t : ℝ ↦ Complex.exp (-c * (t : ℂ))) (Set.Ioi (0 : ℝ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    exact h1.mul h2
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  have hbound : IntegrableOn (fun t : ℝ ↦ t ^ (z.re - 1) * Real.exp (-(c.re * t)))
      (Set.Ioi (0 : ℝ)) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hz hc
  refine hbound.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
  simp only [sub_re, one_re, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

/-- Closed-form representation of the weighted Laguerre moment `q_{n,τ,α,j,λ}` in terms of
Gauss's hypergeometric function `₂F₁` (Remark `\ref{r:Mavromatis}` with corrected exponent). -/
theorem weightedLaguerreCoeff_eq_hypergeometric {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (n j : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    weightedLaguerreCoeff n τ α j lam =
      ((Real.Gamma (α / 2 + (j : ℝ) + 1) : ℝ) : ℂ) /
        (((τ / 2 : ℝ) : ℂ) - lam) ^ ((α / 2 + (j : ℝ) + 1 : ℝ) : ℂ) *
      ((τ ^ ((α + 1) / 2) * Ring.choose ((n : ℝ) + α) n *
        Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) : ℝ) : ℂ) *
      ₂F₁ (-(n : ℂ)) (((α / 2 + (j : ℝ) + 1 : ℝ) : ℂ)) (((α + 1 : ℝ) : ℂ))
        (((τ : ℝ) : ℂ) / (((τ / 2 : ℝ) : ℂ) - lam)) := by
  let c : ℂ := ((τ / 2 : ℝ) : ℂ) - lam
  have hc_re : 0 < c.re := by simp [c]; linarith
  have hc_ne : c ≠ 0 := fun h ↦ by simp [h] at hc_re
  let pre : ℝ := Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) * τ ^ ((α + 1) / 2)
  let termCoeff : ℕ → ℂ := fun k ↦
    ((pre * ((-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) * (τ ^ k / (k ! : ℝ))) : ℝ) : ℂ)
  have hexpand : weightedLaguerreCoeff n τ α j lam =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (n + 1),
        termCoeff k * ((t : ℂ) ^ (((α / 2 + (j : ℝ) + (k : ℝ) + 1 : ℝ) : ℂ) - 1) *
          Complex.exp (-c * (t : ℂ))) := by
    rw [weightedLaguerreCoeff_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    simp only [genLaguerreFun_def, genLaguerrePoly_def, expKernel_def, termCoeff, pre]
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcpow : (t : ℂ) ^ (((α / 2 + (j : ℝ) + (k : ℝ) + 1 : ℝ) : ℂ) - 1) =
        (t : ℂ) ^ (j : ℕ) * (((t ^ (α / 2) : ℝ) : ℂ)) * (t : ℂ) ^ (k : ℕ) := by
      have heq : (((α / 2 + (j : ℝ) + (k : ℝ) + 1 : ℝ) : ℂ) - 1) =
          ((α / 2 : ℝ) : ℂ) + (j : ℂ) + (k : ℂ) := by push_cast; ring
      rw [heq, Complex.cpow_add _ _ ht_ne, Complex.cpow_add _ _ ht_ne,
        Complex.cpow_natCast, Complex.cpow_natCast, Complex.ofReal_cpow ht0.le]
      ring
    have hexp : Complex.exp (lam * (t : ℂ)) * Complex.exp (-((τ : ℂ) * (t : ℂ) / 2)) =
        Complex.exp (-c * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [c]
      push_cast
      ring
    have hneg : -((τ : ℂ) * (t : ℂ) / 2) = -(τ : ℂ) * (t : ℂ) / 2 := by ring
    rw [hcpow]
    push_cast
    rw [← hexp, hneg]
    ring
  rw [hexpand, integral_finset_sum_complex]
  swap
  · intro k _
    have hz : 0 < (((α / 2 + (j : ℝ) + (k : ℝ) + 1 : ℝ) : ℂ)).re := by
      simp only [ofReal_re]
      linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
    exact (integrableOn_cpow_mul_exp_neg_mul hz hc_re).const_mul _
  rw [isPolynomial_hypergeometric_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hz : 0 < (((α / 2 + (j : ℝ) + (k : ℝ) + 1 : ℝ) : ℂ)).re := by
    simp only [ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
  rw [integral_const_mul, Complex.integral_Ioi_cpow_mul_exp_neg_mul hz hc_re]
  have hcpow_c : c ^ (-((α / 2 + (j : ℝ) + (k : ℝ) + 1 : ℝ) : ℂ)) =
      (c ^ ((α / 2 + (j : ℝ) + 1 : ℝ) : ℂ))⁻¹ * (c⁻¹) ^ k := by
    have heq : -((α / 2 + (j : ℝ) + (k : ℝ) + 1 : ℝ) : ℂ) =
        -((α / 2 + (j : ℝ) + 1 : ℝ) : ℂ) + -(k : ℂ) := by push_cast; ring
    rw [heq, Complex.cpow_add _ _ hc_ne, Complex.cpow_neg, Complex.cpow_neg,
      Complex.cpow_natCast, inv_pow]
  have hgam_k : Complex.Gamma ((α / 2 + (j : ℝ) + (k : ℝ) + 1 : ℝ) : ℂ) =
      (((ascPochhammer ℝ k).eval (α / 2 + (j : ℝ) + 1) *
        Real.Gamma (α / 2 + (j : ℝ) + 1) : ℝ) : ℂ) := by
    have heq : α / 2 + (j : ℝ) + (k : ℝ) + 1 = (α / 2 + (j : ℝ) + 1) + (k : ℝ) := by ring
    rw [Complex.Gamma_ofReal, heq,
      gamma_add_nat_real (by linarith [Nat.cast_nonneg (α := ℝ) j]) k]
  have hpoch_c_ne : (((ascPochhammer ℝ k).eval (α + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ascPochhammer_real_pos (by linarith) k).ne'
  have hfac_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch_rel : ((Ring.choose ((n : ℝ) + α) (n - k) : ℝ) : ℂ) =
      (n.choose k : ℂ) * ((Ring.choose ((n : ℝ) + α) n : ℝ) : ℂ) * (k ! : ℂ) *
        (((ascPochhammer ℝ k).eval (α + 1) : ℝ) : ℂ)⁻¹ := by
    have hr : ((Ring.choose ((n : ℝ) + α) (n - k) *
        (ascPochhammer ℝ k).eval (α + 1) : ℝ) : ℂ) =
        (((n.choose k : ℝ) * Ring.choose ((n : ℝ) + α) n * (k ! : ℝ) : ℝ) : ℂ) := by
      rw [choose_add_mul_ascPochhammer_real α hkn]
    push_cast at hr
    rw [← hr, mul_inv_cancel_right₀ hpoch_c_ne]
  have hc_div : ((τ : ℝ) : ℂ) / (((τ / 2 : ℝ) : ℂ) - lam) = ((τ : ℝ) : ℂ) * c⁻¹ := rfl
  rw [hcpow_c, hgam_k, hc_div]
  simp only [termCoeff, pre, ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_nat hkn,
    ascPochhammer_eval_ofReal, div_eq_mul_inv, mul_pow]
  push_cast
  rw [hch_rel]
  field_simp [hfac_ne, hpoch_c_ne]
  congr 1
  simp only [c]; push_cast; ring

/-- Proposition `\ref{p:s_n}` (`\eqref{e:s_{n,tau,alpha,lambda}}`): closed-form formula for the
scalar Laguerre coefficient `s_{n,τ,α,λ}` in terms of `₂F₁`. -/
theorem scalarLaguerreCoeff_eq_hypergeometric {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (n : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    scalarLaguerreCoeff n τ α lam =
      ((Real.Gamma (α / 2 + 1) : ℝ) : ℂ) /
        (((τ / 2 : ℝ) : ℂ) - lam) ^ ((α / 2 + 1 : ℝ) : ℂ) *
      ((τ ^ ((α + 1) / 2) * Ring.choose ((n : ℝ) + α) n *
        Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) : ℝ) : ℂ) *
      ₂F₁ (-(n : ℂ)) (((α / 2 + 1 : ℝ) : ℂ)) (((α + 1 : ℝ) : ℂ))
        (((τ : ℝ) : ℂ) / (((τ / 2 : ℝ) : ℂ) - lam)) := by
  simpa using weightedLaguerreCoeff_eq_hypergeometric hτ hα n 0 hlam

/-- Proposition `\ref{p:s_n}` (special case `α = 0`):
`s_{n,τ,0,λ} = - 2 * √τ * (2λ + τ)^n / (2λ - τ)^{n+1}`. -/
theorem scalarLaguerreCoeff_zero_alpha {τ : ℝ} (hτ : 0 < τ) (n : ℕ) {lam : ℂ}
    (hlam : lam.re < 0) :
    scalarLaguerreCoeff n τ 0 lam =
      -(2 * ((Real.sqrt τ : ℝ) : ℂ) * (2 * lam + (τ : ℂ)) ^ n /
        (2 * lam - (τ : ℂ)) ^ (n + 1)) := by
  rw [scalarLaguerreCoeff_eq_hypergeometric hτ (by norm_num : (-1 : ℝ) < 0) n hlam,
    isPolynomial_hypergeometric_coeff]
  have hgam_n : Real.Gamma ((n : ℝ) + 0 + 1) = (n ! : ℝ) := by
    rw [add_zero]
    induction n with
    | zero => simp
    | succ m ih =>
      have h1 : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 := by push_cast; ring
      rw [h1, Real.Gamma_add_one (by positivity), ih, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
  have hch_n : Ring.choose ((n : ℝ) + 0) n = 1 := by
    rw [add_zero, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  rw [hgam_n, hch_n]
  simp only [zero_div, zero_add, Real.Gamma_one, ofReal_one]
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_self hfac, Real.sqrt_one]
  have hτ_sqrt : τ ^ ((1 : ℝ) / 2) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
  have hcpow_one : (((τ / 2 : ℝ) : ℂ) - lam) ^ (1 : ℂ) = ((τ / 2 : ℝ) : ℂ) - lam :=
    Complex.cpow_one _
  rw [hcpow_one, hτ_sqrt]
  set z : ℂ := ((τ : ℝ) : ℂ) / (((τ / 2 : ℝ) : ℂ) - lam)
  have hsum : ∑ k ∈ Finset.range (n + 1),
      ordinaryHypergeometricCoefficient (-(n : ℂ)) 1 1 k * z ^ k = (1 - z) ^ n := by
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ordinaryHypergeometricCoefficient (-(n : ℂ)) 1 1 k * z ^ k =
          (-z) ^ k * (1 : ℂ) ^ (n - k) * (n.choose k : ℂ) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnegz : (-z) ^ k = (-1 : ℂ) ^ k * z ^ k := by
        rw [neg_eq_neg_one_mul, mul_pow]
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_nat hkn,
        ascPochhammer_eval_one, one_pow, hnegz]
      field_simp [hk_ne]
    rw [Finset.sum_congr rfl hterm, ← add_pow (-z) (1 : ℂ) n, neg_add_eq_sub]
  rw [hsum]
  have hsub_ne : (τ : ℂ) - 2 * lam ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have h2lam_ne : 2 * lam - (τ : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have h1z : 1 - z = (2 * lam + (τ : ℂ)) / (2 * lam - (τ : ℂ)) := by
    simp only [z]
    push_cast
    field_simp [hsub_ne, h2lam_ne]
    ring
  rw [h1z, div_pow, pow_succ (2 * lam - (τ : ℂ))]
  push_cast
  field_simp [hsub_ne, h2lam_ne]
  ring

/-- Proposition `\ref{p:reccur r_n}` (base case `n = 0`):
`s_{0,τ,0,λ} = - 2 * √τ / (2λ - τ)`. -/
theorem scalarLaguerreCoeff_zero_alpha_zero {τ : ℝ} (hτ : 0 < τ) {lam : ℂ} (hlam : lam.re < 0) :
    scalarLaguerreCoeff 0 τ 0 lam = -(2 * ((Real.sqrt τ : ℝ) : ℂ) / (2 * lam - (τ : ℂ))) := by
  rw [scalarLaguerreCoeff_zero_alpha hτ 0 hlam]
  simp

/-- Proposition `\ref{p:reccur r_n}` (recurrence step):
`s_{n+1,τ,0,λ} = ((2λ + τ) / (2λ - τ)) * s_{n,τ,0,λ}`. -/
theorem scalarLaguerreCoeff_zero_alpha_succ {τ : ℝ} (hτ : 0 < τ) (n : ℕ) {lam : ℂ}
    (hlam : lam.re < 0) :
    scalarLaguerreCoeff (n + 1) τ 0 lam =
      ((2 * lam + (τ : ℂ)) / (2 * lam - (τ : ℂ))) * scalarLaguerreCoeff n τ 0 lam := by
  have hne : 2 * lam - (τ : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  rw [scalarLaguerreCoeff_zero_alpha hτ (n + 1) hlam, scalarLaguerreCoeff_zero_alpha hτ n hlam,
    pow_succ (2 * lam + (τ : ℂ)), pow_succ (2 * lam - (τ : ℂ))]
  field_simp [hne]

/-! ### Complex analyticity and derivatives in `λ` -/

private lemma integrable_finset_sum_real {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_pow_mul_exp_neg_mul_abs_genLaguerreFun {τ α : ℝ} (hτ : 0 < τ)
    (hα : -1 < α) {c : ℝ} (hc : 0 < c) (n j : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ j * Real.exp (-c * t) * |genLaguerreFun n τ α t|)
      (Set.Ioi (0 : ℝ)) := by
  let pre : ℝ :=
    |Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1))| * |τ ^ ((α + 1) / 2)|
  have hdom : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      (pre * (|(-1 : ℝ) ^ k| * |Ring.choose ((n : ℝ) + α) (n - k)| * |τ ^ k / (k ! : ℝ)|)) *
        (t ^ ((α / 2 + (j : ℝ) + (k : ℝ) + 1) - 1) * Real.exp (-((c + τ / 2) * t))))
      (Set.Ioi (0 : ℝ)) := by
    refine integrable_finset_sum_real (Finset.range (n + 1)) fun k _ ↦ ?_
    have ha : 0 < α / 2 + (j : ℝ) + (k : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
    have hrate : 0 < c + τ / 2 := by linarith
    exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hrate).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ j * Real.exp (-c * t) * |genLaguerreFun n τ α t|)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((continuous_pow j).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
      (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable.norm
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [genLaguerreFun_def, genLaguerrePoly_def, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos ht0 _), pre]
  calc
    t ^ j * Real.exp (-c * t) *
        (|Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1))| * |τ ^ ((α + 1) / 2)| *
          t ^ (α / 2) * Real.exp (-τ * t / 2) *
          |∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) * ((τ * t) ^ k / (k ! : ℝ))|)
      ≤ t ^ j * Real.exp (-c * t) *
          (|Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1))| * |τ ^ ((α + 1) / 2)| *
            t ^ (α / 2) * Real.exp (-τ * t / 2) *
            ∑ k ∈ Finset.range (n + 1),
              |(-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) * ((τ * t) ^ k / (k ! : ℝ))|) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (n + 1),
          (|Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1))| * |τ ^ ((α + 1) / 2)| *
            (|(-1 : ℝ) ^ k| * |Ring.choose ((n : ℝ) + α) (n - k)| * |τ ^ k / (k ! : ℝ)|)) *
            (t ^ ((α / 2 + (j : ℝ) + (k : ℝ) + 1) - 1) * Real.exp (-((c + τ / 2) * t))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hrpow : t ^ ((α / 2 + (j : ℝ) + (k : ℝ) + 1) - 1) =
              t ^ (α / 2) * t ^ j * t ^ k := by
            have heq : (α / 2 + (j : ℝ) + (k : ℝ) + 1) - 1 = α / 2 + (j : ℝ) + (k : ℝ) := by ring
            rw [heq, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_natCast, Real.rpow_natCast]
          have hexp : Real.exp (-c * t) * Real.exp (-τ * t / 2) =
              Real.exp (-((c + τ / 2) * t)) := by
            rw [← Real.exp_add]
            congr 1; ring
          have habs_k : |(-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) *
              ((τ * t) ^ k / (k ! : ℝ))| =
              (|(-1 : ℝ) ^ k| * |Ring.choose ((n : ℝ) + α) (n - k)| * |τ ^ k / (k ! : ℝ)|) *
                t ^ k := by
            have htk : 0 ≤ t ^ k := pow_nonneg ht0.le k
            have hrew : (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) *
                ((τ * t) ^ k / (k ! : ℝ)) =
                ((-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) * (τ ^ k / (k ! : ℝ))) *
                  t ^ k := by
              rw [mul_pow]; ring
            rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg htk]
          rw [hrpow, ← hexp, habs_k]
          ring

private lemma integrableOn_weightedLaguerre_integrand {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (n j : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    IntegrableOn (fun t : ℝ ↦
      (t : ℂ) ^ j * expKernel lam t * ((genLaguerreFun n τ α t : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ j * expKernel lam t * ((genLaguerreFun n τ α t : ℝ) : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (((Complex.continuous_ofReal.pow j).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable)
  have hdom := integrableOn_pow_mul_exp_neg_mul_abs_genLaguerreFun hτ hα (c := -lam.re)
    (by linarith) n j
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le,
    expKernel_def, Complex.norm_exp, Complex.norm_real]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_neg, mul_comm lam.re t]
  exact le_rfl

private lemma hasDerivAt_weightedLaguerreCoeff {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (n j : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    HasDerivAt (weightedLaguerreCoeff n τ α j)
      (weightedLaguerreCoeff n τ α (j + 1) lam) lam := by
  let r : ℝ := (-lam.re) / 2
  have hr : 0 < r := by simp [r]; linarith
  let F : ℂ → ℝ → ℂ := fun z t ↦
    (t : ℂ) ^ j * expKernel z t * ((genLaguerreFun n τ α t : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (t : ℂ) ^ (j + 1) * expKernel z t * ((genLaguerreFun n τ α t : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun t ↦ t ^ (j + 1) * Real.exp ((lam.re / 2) * t) * |genLaguerreFun n τ α t|
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (s := Metric.ball lam r) (x₀ := lam)
    (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds lam hr)
    (Filter.Eventually.of_forall fun z ↦
      (((Complex.continuous_ofReal.pow j).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable))
    (integrableOn_weightedLaguerre_integrand hτ hα n j hlam)
    ((((Complex.continuous_ofReal.pow (j + 1)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : 0 < t := ht
      have hz_re : z.re ≤ lam.re / 2 := by
        have hdist : ‖z - lam‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
        have habs : |z.re - lam.re| ≤ ‖z - lam‖ := by
          simpa using Complex.abs_re_le_norm (z - lam)
        have hlt : z.re - lam.re < r := (le_abs_self _).trans_lt (habs.trans_lt hdist)
        simp only [r] at hlt
        linarith
      simp only [F', bound, expKernel_def, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero,
        sub_zero, Real.norm_eq_abs]
      gcongr)
    (by
      have hdom := integrableOn_pow_mul_exp_neg_mul_abs_genLaguerreFun hτ hα
        (c := -lam.re / 2) (by linarith) n (j + 1)
      refine hdom.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [bound]
      ring_nf)
    (Filter.Eventually.of_forall fun t z _ ↦ by
      have hd1 : HasDerivAt (fun w : ℂ ↦ w * (t : ℂ)) (t : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (t : ℂ)
      have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * (t : ℂ)))
          (Complex.exp (z * (t : ℂ)) * (t : ℂ)) z :=
        Complex.hasDerivAt_exp (z * (t : ℂ)) |>.comp z hd1
      have hd3 : HasDerivAt (F · t)
          (((t : ℂ) ^ j * (Complex.exp (z * (t : ℂ)) * (t : ℂ))) *
            ((genLaguerreFun n τ α t : ℝ) : ℂ)) z :=
        (hd2.const_mul ((t : ℂ) ^ j)).mul_const _
      convert hd3 using 1
      simp only [F', expKernel_def, pow_succ]
      ring)
  exact hres.2

/-- For `0 < τ` and `-1 < α`, the map `λ ↦ s_{n,τ,α,λ}` is complex-analytic on the open left
half-plane `{λ : ℂ | λ.re < 0}`. -/
theorem analyticAt_scalarLaguerreCoeff {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (n : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    AnalyticAt ℂ (scalarLaguerreCoeff n τ α) lam := by
  have hopen : IsOpen {z : ℂ | z.re < 0} := isOpen_lt continuous_re continuous_const
  have heq : scalarLaguerreCoeff n τ α = weightedLaguerreCoeff n τ α 0 := by
    ext w
    exact (weightedLaguerreCoeff_zero n τ α w).symm
  rw [heq]
  have hdiff : DifferentiableOn ℂ (weightedLaguerreCoeff n τ α 0) {z : ℂ | z.re < 0} := by
    intro z hz
    exact (hasDerivAt_weightedLaguerreCoeff hτ hα n 0 hz).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hlam)

/-- Differentiating `s_{n,τ,α,λ}` `j` times with respect to `λ` yields `q_{n,τ,α,j,λ}`. -/
theorem iteratedDeriv_scalarLaguerreCoeff {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (n j : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    iteratedDeriv j (scalarLaguerreCoeff n τ α) lam = weightedLaguerreCoeff n τ α j lam := by
  induction j generalizing lam with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (scalarLaguerreCoeff n τ α) =ᶠ[𝓝 lam]
        weightedLaguerreCoeff n τ α m := by
      have hopen : IsOpen {z : ℂ | z.re < 0} := isOpen_lt continuous_re continuous_const
      filter_upwards [hopen.mem_nhds hlam] with z hz
      exact ih hz
    rw [hev.deriv_eq]
    exact (hasDerivAt_weightedLaguerreCoeff hτ hα n m hlam).deriv

/-! ### Truncated scalar Laguerre series and squared approximation error -/

/-- The `N`-truncated Laguerre series `h_{N,τ,α,λ}(t) = ∑_{n=0}^N s_{n,τ,α,λ} l_{n,τ}^α(t)`
approximating `h_λ(t) = e^{λ t}`. -/
noncomputable def scalarExpApprox (N : ℕ) (τ α : ℝ) (lam : ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1),
    scalarLaguerreCoeff n τ α lam * ((genLaguerreFun n τ α t : ℝ) : ℂ)

/-- Definitional unfolding of `scalarExpApprox`. -/
lemma scalarExpApprox_def (N : ℕ) (τ α : ℝ) (lam : ℂ) (t : ℝ) :
    scalarExpApprox N τ α lam t =
      ∑ n ∈ Finset.range (N + 1),
        scalarLaguerreCoeff n τ α lam * ((genLaguerreFun n τ α t : ℝ) : ℂ) := by
  unfold scalarExpApprox; rfl

/-- The squared `L₂(0, ∞)` approximation error (`\eqref{e:func zeta}`)
`ζ(N, τ, α, λ) = ∫_0^∞ ‖e^{λ t} - ∑_{n=0}^N s_{n,τ,α,λ} l_{n,τ}^α(t)‖^2 dt`. -/
noncomputable def scalarApproxErrorSq (N : ℕ) (τ α : ℝ) (lam : ℂ) : ℝ :=
  ∫ t : ℝ in Set.Ioi (0 : ℝ), ‖expKernel lam t - scalarExpApprox N τ α lam t‖ ^ 2

/-- Definitional unfolding of `scalarApproxErrorSq`. -/
lemma scalarApproxErrorSq_def (N : ℕ) (τ α : ℝ) (lam : ℂ) :
    scalarApproxErrorSq N τ α lam =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), ‖expKernel lam t - scalarExpApprox N τ α lam t‖ ^ 2 := by
  unfold scalarApproxErrorSq; rfl

end Papers.arxiv_2312_07291
