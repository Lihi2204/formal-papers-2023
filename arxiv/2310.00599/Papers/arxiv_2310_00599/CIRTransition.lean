module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2310_00599.Defs
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Cox–Ingersoll–Ross Diffusion, Reversible Transition Density, and Birth-and-Death Duality

Formalization of the Cox–Ingersoll–Ross (CIR) diffusion generator, stationary Gamma density,
Poisson–Gamma mixture transition density, reversibility, birth-and-death (B&D) generator duality,
Tavaré's linear B&D-with-immigration transition law, and semigroup expectation duality under
standard Lean axioms, from Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, and Matteo
Ruggiero, *Approximate filtering via discrete dual processes* (`arXiv:2310.00599`, Section 4).

## Main declarations

* `cirDomain`, `cirGenerator`, `cirPriorDensity`, `cirScaleRate`, `cirPoissonParam`,
  `cirTransitionDensity`, `cir_isReversibleSignalDensity`: CIR state space $[0, \infty)$,
  generator, stationary $\mathrm{Ga}(\delta/2, \gamma/\sigma^2)$ law, Poisson–Gamma transition
  density, and `IsReversibleSignalDensity` (Assumption 1).
* `cirDualityFun`, `cirDualityFun_mul_prior_eq_gammaPDFReal`, `cirBirthRate`, `cirDeathRate`,
  `cirBDGenerator`, `cir_generator_duality`: CIR duality function $h(x, m, \theta)$, product
  identity $h\pi = \mathrm{Ga}(\delta/2 + m, \theta)$, B&D rates, and generator duality.
* `cirPerCapitaBirth`, `cirImmigrationRate`, `cirPerCapitaDeath`, `cirTavareH`, `cirTavareG`,
  `cirBDTransitionProb`: linear B&D-with-immigration rates and Tavaré's transition law.
* `CIRParam`, `CIRStrictParam`, `prop_cir_duality`, `cir_isDiscreteDualProcess`,
  `cir_isDiscreteDualProcess_strict`: parameter domains, Proposition 4.1, and Assumption 3.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Section 4,
  L597–648 and L754–790):
  - `\eqref{SDE}` and generator display (L598–601, L614): `cirDomain`, `cirGenerator`,
    `cirPriorDensity`, `cirTransitionDensity`, `cir_isReversibleSignalDensity`.
  - `\eqref{CIR duality function}` (L607): `cirDualityFun`,
    `cirDualityFun_mul_prior_eq_gammaPDFReal`.
  - Proposition `\ref{prop: CIR duality}` and proof displays (L604–646): `cirBirthRate`,
    `cirDeathRate`, `cirBirthRate_add_cirDeathRate`, `cirBDGenerator`, `cir_generator_duality`,
    `CIRParam`, `CIRStrictParam`, `prop_cir_duality`, `cir_isDiscreteDualProcess`,
    `cir_isDiscreteDualProcess_strict`.
  - `\eqref{algrates}` and `\eqref{tav18}` (L761–790): `cirPerCapitaBirth`, `cirImmigrationRate`,
    `cirPerCapitaDeath`, `cirTavareH`, `cirTavareG`, `cirTavareH_eq_tavare_formula`,
    `cirBDTransitionProb`.

## Formalization Notes

In Proposition 4.1 (`\label{prop: CIR duality}`, L604–610), nonnegativity of the birth rate
$\lambda_m = 2\sigma^2(\delta/2 + m)(\theta - \gamma/\sigma^2)$ and non-explosion of the dual
birth-and-death process require $\theta \ge \gamma/\sigma^2$, which holds throughout the filtering
and smoothing recursions initialized at $\gamma/\sigma^2$ (`CIRParam`). The algebraic generator
identity `cir_generator_duality` holds for all $\theta > 0$, while `cirBDTransitionProb` and
`prop_cir_duality` are established for all $\theta \ge \gamma/\sigma^2$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2310_00599

/-! ### CIR generator, stationary Gamma law, and reversible transition density -/

section CIRSignal

/-- State domain $[0, \infty)$ of the Cox–Ingersoll–Ross diffusion. -/
def cirDomain : Set ℝ := Set.Ici 0

/-- Definitional equality for `cirDomain`. -/
lemma cirDomain_def : cirDomain = Set.Ici 0 := by rfl

/-- Membership characterization for `cirDomain`. -/
@[simp, grind =] lemma mem_cirDomain (x : ℝ) : x ∈ cirDomain ↔ 0 ≤ x := by rfl

/-- Measurability of `cirDomain`. -/
lemma measurableSet_cirDomain : MeasurableSet cirDomain := measurableSet_Ici

/-- Infinitesimal generator
$\mathcal{A} f(x) = (\delta\sigma^2 - 2\gamma x) f'(x) + 2\sigma^2 x f''(x)$
of the CIR diffusion, expressed via `ProbabilityTheory.diffusionGenerator`. -/
def cirGenerator (δ γ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.diffusionGenerator (fun y ↦ δ * σ ^ 2 - 2 * γ * y)
    (fun y ↦ 4 * σ ^ 2 * y) f x

/-- Definitional equality for `cirGenerator`. -/
lemma cirGenerator_def (δ γ σ : ℝ) (f : ℝ → ℝ) :
    cirGenerator δ γ σ f = ProbabilityTheory.diffusionGenerator
      (fun y ↦ δ * σ ^ 2 - 2 * γ * y) (fun y ↦ 4 * σ ^ 2 * y) f := by rfl

/-- Explicit differential expression for `cirGenerator`. -/
@[simp, grind =] theorem cirGenerator_apply (δ γ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    cirGenerator δ γ σ f x =
      (δ * σ ^ 2 - 2 * γ * x) * deriv f x + 2 * σ ^ 2 * x * deriv (deriv f) x := by
  rw [cirGenerator, ProbabilityTheory.diffusionGenerator_apply]; ring

/-- Stationary Gamma prior density $\pi(x) = \mathrm{Ga}(x; \delta/2, \gamma/\sigma^2)$ of the CIR
diffusion. -/
def cirPriorDensity (δ γ σ x : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal (δ / 2) (γ / σ ^ 2) x

/-- Definitional equality for `cirPriorDensity`. -/
lemma cirPriorDensity_def (δ γ σ : ℝ) :
    cirPriorDensity δ γ σ = ProbabilityTheory.gammaPDFReal (δ / 2) (γ / σ ^ 2) := by rfl

/-- Pointwise evaluation of `cirPriorDensity`. -/
@[simp, grind =] lemma cirPriorDensity_apply (δ γ σ x : ℝ) :
    cirPriorDensity δ γ σ x = ProbabilityTheory.gammaPDFReal (δ / 2) (γ / σ ^ 2) x := by rfl

/-- Scale-rate parameter $c(t) = \frac{\gamma}{\sigma^2(1 - e^{-2\gamma t})}$ of the CIR
transition Gamma mixture at horizon $t$. -/
def cirScaleRate (γ σ t : ℝ) : ℝ := γ / (σ ^ 2 * (1 - Real.exp (-2 * γ * t)))

/-- Definitional equality for `cirScaleRate`. -/
lemma cirScaleRate_def :
    cirScaleRate = fun γ σ t ↦ γ / (σ ^ 2 * (1 - Real.exp (-2 * γ * t))) := by rfl

/-- Pointwise evaluation of `cirScaleRate`. -/
@[simp, grind =] lemma cirScaleRate_apply (γ σ t : ℝ) :
    cirScaleRate γ σ t = γ / (σ ^ 2 * (1 - Real.exp (-2 * γ * t))) := by rfl

/-- Positivity of `cirScaleRate γ σ t` for $\gamma, \sigma, t > 0$. -/
lemma cirScaleRate_pos {γ σ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t) :
    0 < cirScaleRate γ σ t := by
  rw [cirScaleRate_apply]
  exact div_pos hγ (mul_pos (pow_pos hσ 2) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))))

/-- For $t > 0$, `cirScaleRate γ σ t` strictly exceeds the stationary rate $\gamma / \sigma^2$. -/
lemma priorRate_lt_cirScaleRate {γ σ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t) :
    γ / σ ^ 2 < cirScaleRate γ σ t := by
  rw [cirScaleRate_apply]
  have hexp0 : 0 < Real.exp (-2 * γ * t) := Real.exp_pos _
  have h1 : 0 < 1 - Real.exp (-2 * γ * t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  exact div_lt_div_of_pos_left hγ (mul_pos (pow_pos hσ 2) h1)
    (mul_lt_of_lt_one_right (pow_pos hσ 2) (by linarith))

/-- Fundamental identity $c(t) - c(t) e^{-2\gamma t} = \gamma / \sigma^2$ relating `cirScaleRate`
to the stationary rate. -/
lemma cirScaleRate_sub_mul_exp {γ σ t : ℝ} (hγ : 0 < γ) (_hσ : 0 < σ) (ht : 0 < t) :
    cirScaleRate γ σ t - cirScaleRate γ σ t * Real.exp (-2 * γ * t) = γ / σ ^ 2 := by
  have h1 : 1 - Real.exp (-2 * γ * t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  rw [cirScaleRate_apply]
  calc γ / (σ ^ 2 * (1 - Real.exp (-2 * γ * t))) -
        γ / (σ ^ 2 * (1 - Real.exp (-2 * γ * t))) * Real.exp (-2 * γ * t)
      = γ * (1 - Real.exp (-2 * γ * t)) / (σ ^ 2 * (1 - Real.exp (-2 * γ * t))) := by ring
    _ = γ / σ ^ 2 := mul_div_mul_right γ (σ ^ 2) h1

/-- Nonnegative Poisson mixing parameter $\Lambda(t, x) = \max(0, x \, c(t) e^{-2\gamma t})$ of
the CIR transition kernel. -/
def cirPoissonParam (γ σ t x : ℝ) : ℝ≥0 :=
  ⟨max 0 (x * cirScaleRate γ σ t * Real.exp (-2 * γ * t)), le_max_left _ _⟩

/-- Definitional equality for `cirPoissonParam`. -/
lemma cirPoissonParam_def : cirPoissonParam = fun γ σ t x ↦
    (⟨max 0 (x * cirScaleRate γ σ t * Real.exp (-2 * γ * t)), le_max_left _ _⟩ : ℝ≥0) := by rfl

/-- Pointwise evaluation of `cirPoissonParam`. -/
@[simp, grind =] lemma cirPoissonParam_apply (γ σ t x : ℝ) : cirPoissonParam γ σ t x =
    ⟨max 0 (x * cirScaleRate γ σ t * Real.exp (-2 * γ * t)), le_max_left _ _⟩ := by rfl

/-- Coercion of `cirPoissonParam` to `ℝ` on `0 ≤ x` for `t > 0`. -/
lemma coe_cirPoissonParam_of_nonneg {γ σ t x : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t)
    (hx : 0 ≤ x) :
    (cirPoissonParam γ σ t x : ℝ) = x * cirScaleRate γ σ t * Real.exp (-2 * γ * t) :=
  max_eq_right (mul_nonneg (mul_nonneg hx (cirScaleRate_pos hγ hσ ht).le) (Real.exp_nonneg _))

/-- Transition density
$P_t(x' \mid x) = \sum_{k=0}^\infty \mathrm{Po}(k; \Lambda(t, x))\,
\mathrm{Ga}(x'; \delta/2 + k, c(t))$ of the CIR diffusion on $[0, \infty)$ for $t > 0$. -/
def cirTransitionDensity (δ γ σ t x x' : ℝ) : ℝ :=
  if 0 < t ∧ 0 ≤ x then
    ∑' k : ℕ, (ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
      ProbabilityTheory.gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x'
  else 0

/-- Definitional equality for `cirTransitionDensity`. -/
lemma cirTransitionDensity_def (δ γ σ : ℝ) : cirTransitionDensity δ γ σ = fun t x x' ↦
    if 0 < t ∧ 0 ≤ x then
      ∑' k : ℕ, (ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
        ProbabilityTheory.gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x'
    else 0 := by rfl

/-- Pointwise evaluation of `cirTransitionDensity`. -/
@[simp, grind =] lemma cirTransitionDensity_apply (δ γ σ t x x' : ℝ) :
    cirTransitionDensity δ γ σ t x x' =
      if 0 < t ∧ 0 ≤ x then
        ∑' k : ℕ, (ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
          ProbabilityTheory.gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x'
      else 0 := by rfl

private lemma gammaPDFReal_of_neg {a r x : ℝ} (hx : x < 0) :
    ProbabilityTheory.gammaPDFReal a r x = 0 := by
  simp only [ProbabilityTheory.gammaPDFReal, not_le.mpr hx, ↓reduceIte]

private lemma integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, ProbabilityTheory.gammaPDFReal a r x = 1 := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure a r) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  have heq := TauCeti.Probability.integral_gammaMeasure_eq ha hr (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at heq
  exact heq.symm

private lemma pow_mul_rpow_sub_one {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) (m : ℕ) :
    x ^ m * x ^ (α - 1) = x ^ (α + m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hexp_ne : α + ((m + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
        linarith
      rw [zero_pow (Nat.succ_ne_zero m), zero_mul, Real.zero_rpow hexp_ne]
    · rw [← Real.rpow_natCast x (m + 1), ← Real.rpow_add hx_pos]; congr 1; ring

private lemma gamma_add_nat_ge_min {a : ℝ} (ha : 0 < a) (k : ℕ) :
    min (Real.Gamma a) (Real.Gamma (a + 1)) ≤ Real.Gamma (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hak_pos : 0 < a + k := by positivity
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      rw [show a + (k + 1 : ℕ) = (a + k) + 1 by push_cast; ring, Real.Gamma_add_one hak_pos.ne']
      exact ih.trans (le_mul_of_one_le_left (Real.Gamma_pos_of_pos hak_pos).le (by linarith))

private lemma summable_cirTransitionTerm {δ γ σ t : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (ht : 0 < t) (x x' : ℝ) :
    Summable fun k : ℕ ↦ (poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
      gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x' := by
  by_cases hx' : x' ≤ 0
  · rcases lt_or_eq_of_le hx' with hneg | rfl
    · exact summable_zero.congr fun k ↦ by rw [gammaPDFReal_of_neg hneg, mul_zero]
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      have hk_pos : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (by simpa using hk))
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl,
        zero_rpow (by linarith : δ / 2 + (k : ℝ) - 1 ≠ 0)]; ring
  · push Not at hx'
    let r : ℝ := (cirPoissonParam γ σ t x : ℝ); let c : ℝ := cirScaleRate γ σ t
    have hc : 0 < c := cirScaleRate_pos hγ hσ ht
    have ha : 0 < δ / 2 := half_pos hδ
    let m₀ : ℝ := min (Gamma (δ / 2)) (Gamma (δ / 2 + 1))
    have hm₀ : 0 < m₀ := lt_min (Gamma_pos_of_pos ha) (Gamma_pos_of_pos (by linarith))
    let K : ℝ := exp (-r) * c ^ (δ / 2) * x' ^ (δ / 2 - 1) * exp (-(c * x')) / m₀
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (gammaPDFReal_nonneg (by positivity) hc x'))
      (fun k ↦ ?_) ((Real.summable_pow_div_factorial (r * c * x')).mul_left K)
    rw [poissonMeasure_real_singleton, TauCeti.Probability.gammaPDFReal_of_nonneg hx'.le,
      rpow_add hc, rpow_natCast, show δ / 2 + (k : ℝ) - 1 = (δ / 2 - 1) + k by ring,
      rpow_add hx', rpow_natCast]
    have hinv : (Gamma (δ / 2 + k))⁻¹ ≤ m₀⁻¹ := inv_anti₀ hm₀ (gamma_add_nat_ge_min ha k)
    have hr_nn : 0 ≤ r := (cirPoissonParam γ σ t x).2
    have hfac_nn : 0 ≤ exp (-r) * c ^ (δ / 2) * x' ^ (δ / 2 - 1) *
        exp (-(c * x')) * ((r * c * x') ^ k / (k.factorial : ℝ)) := by positivity
    calc exp (-r) * r ^ k / (k.factorial : ℝ) * (c ^ (δ / 2) * c ^ k / Gamma (δ / 2 + k) *
            (x' ^ (δ / 2 - 1) * x' ^ k) * exp (-(c * x')))
        = (exp (-r) * c ^ (δ / 2) * x' ^ (δ / 2 - 1) * exp (-(c * x')) *
            ((r * c * x') ^ k / (k.factorial : ℝ))) * (Gamma (δ / 2 + k))⁻¹ := by
              rw [mul_pow, mul_pow]; ring
      _ ≤ (exp (-r) * c ^ (δ / 2) * x' ^ (δ / 2 - 1) * exp (-(c * x')) *
            ((r * c * x') ^ k / (k.factorial : ℝ))) * m₀⁻¹ :=
              mul_le_mul_of_nonneg_left hinv hfac_nn
      _ = K * ((r * c * x') ^ k / (k.factorial : ℝ)) := by dsimp [K]; ring

private lemma cir_detailed_balance_term {δ γ σ t x x' : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (ht : 0 < t) (hx : 0 ≤ x) (hx' : 0 ≤ x') (k : ℕ) :
    cirPriorDensity δ γ σ x *
      ((ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
        ProbabilityTheory.gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x') =
    cirPriorDensity δ γ σ x' *
      ((ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x')).real {k} *
        ProbabilityTheory.gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x) := by
  let α : ℝ := δ / 2; let β : ℝ := γ / σ ^ 2
  let q : ℝ := Real.exp (-2 * γ * t); let c : ℝ := cirScaleRate γ σ t
  have hβ_add : β + c * q = c := by dsimp [β, c, q]; linarith [cirScaleRate_sub_mul_exp hγ hσ ht]
  have hexp : ∀ u v : ℝ, Real.exp (-(β * u)) * Real.exp (-(u * c * q)) * Real.exp (-(c * v)) =
      Real.exp (-(c * (u + v))) := fun u v ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    calc -(β * u) + -(u * c * q) + -(c * v) = -(u * (β + c * q) + c * v) := by ring
      _ = -(c * (u + v)) := by rw [hβ_add]; ring
  rw [cirPriorDensity_apply, cirPriorDensity_apply,
    ProbabilityTheory.poissonMeasure_real_singleton,
    ProbabilityTheory.poissonMeasure_real_singleton,
    coe_cirPoissonParam_of_nonneg hγ hσ ht hx, coe_cirPoissonParam_of_nonneg hγ hσ ht hx',
    TauCeti.Probability.gammaPDFReal_of_nonneg hx, TauCeti.Probability.gammaPDFReal_of_nonneg hx',
    TauCeti.Probability.gammaPDFReal_of_nonneg hx', TauCeti.Probability.gammaPDFReal_of_nonneg hx]
  change (β ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(β * x))) *
      ((Real.exp (-(x * c * q)) * (x * c * q) ^ k / (k.factorial : ℝ)) *
        (c ^ (α + k) / Real.Gamma (α + k) * x' ^ (α + k - 1) * Real.exp (-(c * x')))) =
    (β ^ α / Real.Gamma α * x' ^ (α - 1) * Real.exp (-(β * x'))) *
      ((Real.exp (-(x' * c * q)) * (x' * c * q) ^ k / (k.factorial : ℝ)) *
        (c ^ (α + k) / Real.Gamma (α + k) * x ^ (α + k - 1) * Real.exp (-(c * x))))
  have hx_pow : x ^ (α - 1) * x ^ k = x ^ (α + k - 1) := by
    rw [mul_comm, pow_mul_rpow_sub_one hx (half_pos hδ) k]
  have hx'_pow : x' ^ (α - 1) * x' ^ k = x' ^ (α + k - 1) := by
    rw [mul_comm, pow_mul_rpow_sub_one hx' (half_pos hδ) k]
  have hR := (hexp x' x).trans (by rw [add_comm x' x])
  rw [show (x * c * q) ^ k = x ^ k * (c * q) ^ k by ring,
    show (x' * c * q) ^ k = x' ^ k * (c * q) ^ k by ring]
  calc β ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(β * x)) *
        (Real.exp (-(x * c * q)) * (x ^ k * (c * q) ^ k) / (k.factorial : ℝ) *
          (c ^ (α + k) / Real.Gamma (α + k) * x' ^ (α + k - 1) * Real.exp (-(c * x'))))
      = (β ^ α / Real.Gamma α) * (c ^ (α + k) / Real.Gamma (α + k)) *
          ((c * q) ^ k / (k.factorial : ℝ)) * (x ^ (α - 1) * x ^ k) * x' ^ (α + k - 1) *
          (Real.exp (-(β * x)) * Real.exp (-(x * c * q)) * Real.exp (-(c * x'))) := by ring
    _ = (β ^ α / Real.Gamma α) * (c ^ (α + k) / Real.Gamma (α + k)) *
          ((c * q) ^ k / (k.factorial : ℝ)) * x ^ (α + k - 1) * (x' ^ (α - 1) * x' ^ k) *
          (Real.exp (-(β * x')) * Real.exp (-(x' * c * q)) * Real.exp (-(c * x))) := by
            rw [hx_pow, hx'_pow, hexp x x', hR]
    _ = _ := by ring

private lemma lintegral_mul_gammaPDFReal_eq_ofReal {a r w : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hw : 0 ≤ w) :
    (∫⁻ x', ‖w * ProbabilityTheory.gammaPDFReal a r x'‖ₑ) = ENNReal.ofReal w := by
  have hcongr : ∀ x', ‖w * ProbabilityTheory.gammaPDFReal a r x'‖ₑ =
      ENNReal.ofReal w * ProbabilityTheory.gammaPDF a r x' := fun x' ↦ by
    rw [Real.eNorm_eq_ofReal (mul_nonneg hw (ProbabilityTheory.gammaPDFReal_nonneg ha hr x')),
      ENNReal.ofReal_mul hw, ProbabilityTheory.gammaPDF]
  simp_rw [hcongr]
  rw [lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF _ _),
    ProbabilityTheory.lintegral_gammaPDF_eq_one ha hr, mul_one]

private lemma tsum_lintegral_cirTransitionTerm_eq_one {δ γ σ t : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (ht : 0 < t) (x : ℝ) :
    (∑' k : ℕ, ∫⁻ x', ‖(ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
      ProbabilityTheory.gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x'‖ₑ) = 1 := by
  have hc : 0 < cirScaleRate γ σ t := cirScaleRate_pos hγ hσ ht
  have hterm : ∀ k : ℕ,
      (∫⁻ x', ‖(ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
        ProbabilityTheory.gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x'‖ₑ) =
      ENNReal.ofReal ((ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x)).real {k}) :=
    fun k ↦ lintegral_mul_gammaPDFReal_eq_ofReal (by positivity) hc ENNReal.toReal_nonneg
  simp_rw [hterm, ProbabilityTheory.poissonMeasure_real_singleton]
  have hpo := ProbabilityTheory.hasSum_one_poissonMeasure (cirPoissonParam γ σ t x)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hpo.summable,
    hpo.tsum_eq, ENNReal.ofReal_one]

private lemma integrable_tsum_of_nonneg {F : ℕ → ℝ → ℝ} (hmeas : ∀ k, Measurable (F k))
    (hnn : ∀ k x', 0 ≤ F k x') (hsum : ∀ x', Summable fun k ↦ F k x')
    (hlint : (∑' k, ∫⁻ x', ‖F k x'‖ₑ) < ⊤) :
    Integrable fun x' ↦ ∑' k, F k x' := by
  refine ⟨(measurable_of_tendsto_metrizable (f := fun N x' ↦ ∑ k ∈ Finset.range N, F k x')
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hmeas k)
    (tendsto_pi_nhds.mpr fun x' ↦ (hsum x').hasSum.tendsto_sum_nat)).aestronglyMeasurable, ?_⟩
  change (∫⁻ x', ‖∑' k, F k x'‖ₑ) < ⊤
  have hpoint : ∀ x', ‖∑' k, F k x'‖ₑ = ∑' k, ‖F k x'‖ₑ := fun x' ↦ by
    rw [Real.eNorm_eq_ofReal (tsum_nonneg fun k ↦ hnn k x'),
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hnn k x') (hsum x')]
    exact tsum_congr fun k ↦ (Real.eNorm_eq_ofReal (hnn k x')).symm
  simp_rw [hpoint]; rwa [lintegral_tsum fun k ↦ (hmeas k).eNorm.aemeasurable]

private lemma cirTransitionDensity_eq_of_pos {δ γ σ t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    cirTransitionDensity δ γ σ t x = fun x' ↦ ∑' k : ℕ,
      (ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
        ProbabilityTheory.gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x' := by
  ext x'; simp only [cirTransitionDensity_apply, ht, hx, and_self, ↓reduceIte]

/-- Reversibility and probability-kernel properties (`IsReversibleSignalDensity`) for
`cirPriorDensity δ γ σ` and `cirTransitionDensity δ γ σ` on `cirDomain = [0, ∞)` with respect to
Lebesgue measure for all $\delta, \gamma, \sigma > 0$. -/
theorem cir_isReversibleSignalDensity {δ γ σ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ) :
    IsReversibleSignalDensity volume cirDomain (cirPriorDensity δ γ σ)
      (cirTransitionDensity δ γ σ) where
  measurable_dom := measurableSet_cirDomain
  measurable_pi := ProbabilityTheory.measurable_gammaPDFReal (δ / 2) (γ / σ ^ 2)
  nonneg_pi x := ProbabilityTheory.gammaPDFReal_nonneg (half_pos hδ) (div_pos hγ (pow_pos hσ 2)) x
  pi_eq_zero_of_notMem x hx := gammaPDFReal_of_neg (not_le.mp hx)
  integrable_pi := TauCeti.Probability.integrable_gammaPDFReal (half_pos hδ)
    (div_pos hγ (pow_pos hσ 2))
  integral_pi := integral_gammaPDFReal_eq_one (half_pos hδ) (div_pos hγ (pow_pos hσ 2))
  measurable_trans t ht := by
    let term : ℕ → ℝ × ℝ → ℝ := fun k p ↦
      (ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t p.1)).real {k} *
        ProbabilityTheory.gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) p.2
    have hterm_meas : ∀ k : ℕ, Measurable (term k) := fun k ↦ by
      have hp1 : Measurable fun p : ℝ × ℝ ↦ (cirPoissonParam γ σ t p.1 : ℝ) :=
        measurable_const.max ((measurable_fst.mul_const _).mul_const _)
      have hpo : Measurable fun p : ℝ × ℝ ↦
          (ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t p.1)).real {k} := by
        simp_rw [ProbabilityTheory.poissonMeasure_real_singleton]
        exact (hp1.neg.exp.mul (hp1.pow_const k)).div_const _
      exact hpo.mul ((ProbabilityTheory.measurable_gammaPDFReal _ _).comp measurable_snd)
    have htsum_meas : Measurable fun p : ℝ × ℝ ↦ ∑' k : ℕ, term k p :=
      measurable_of_tendsto_metrizable (f := fun N p ↦ ∑ k ∈ Finset.range N, term k p)
        (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hterm_meas k)
        (tendsto_pi_nhds.mpr fun p ↦
          (summable_cirTransitionTerm hδ hγ hσ ht p.1 p.2).hasSum.tendsto_sum_nat)
    have heq : Function.uncurry (cirTransitionDensity δ γ σ t) = fun p : ℝ × ℝ ↦
        if 0 ≤ p.1 then ∑' k : ℕ, term k p else 0 := by
      ext ⟨x, x'⟩; simp [Function.uncurry, cirTransitionDensity_apply, ht, term]
    exact heq ▸ Measurable.ite (measurableSet_Ici.preimage measurable_fst) htsum_meas
      measurable_const
  nonneg_trans t ht x x' := by
    rw [cirTransitionDensity_apply]; split_ifs
    · exact tsum_nonneg fun k ↦ mul_nonneg ENNReal.toReal_nonneg
        (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) (cirScaleRate_pos hγ hσ ht) x')
    · exact le_rfl
  trans_eq_zero_of_notMem t ht x x' hx' := by
    rw [cirTransitionDensity_apply]; split_ifs
    · simp_rw [gammaPDFReal_of_neg (not_le.mp hx'), mul_zero, tsum_zero]
    · rfl
  integrable_trans t ht x hx := by
    have hc : 0 < cirScaleRate γ σ t := cirScaleRate_pos hγ hσ ht
    rw [cirTransitionDensity_eq_of_pos ht hx]
    refine integrable_tsum_of_nonneg
      (fun _ ↦ (ProbabilityTheory.measurable_gammaPDFReal _ _).const_mul _)
      (fun k x' ↦ mul_nonneg ENNReal.toReal_nonneg
        (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) hc x'))
      (fun x' ↦ summable_cirTransitionTerm hδ hγ hσ ht x x') ?_
    rw [tsum_lintegral_cirTransitionTerm_eq_one hδ hγ hσ ht x]; exact ENNReal.one_lt_top
  integral_trans t ht x hx := by
    have hc : 0 < cirScaleRate γ σ t := cirScaleRate_pos hγ hσ ht
    rw [cirTransitionDensity_eq_of_pos ht hx, MeasureTheory.integral_tsum]
    · have hterm : ∀ k : ℕ, ∫ x', (poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
          gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x' =
          (poissonMeasure (cirPoissonParam γ σ t x)).real {k} := fun k ↦ by
        rw [integral_const_mul, integral_gammaPDFReal_eq_one (by positivity) hc, mul_one]
      simp_rw [hterm, poissonMeasure_real_singleton]
      exact (hasSum_one_poissonMeasure (cirPoissonParam γ σ t x)).tsum_eq
    · exact fun _ ↦ (measurable_const.mul (measurable_gammaPDFReal _ _)).aestronglyMeasurable
    · rw [tsum_lintegral_cirTransitionTerm_eq_one hδ hγ hσ ht x]; exact ENNReal.one_ne_top
  reversible t ht x hx x' hx' := by
    have hx0 : 0 ≤ x := hx; have hx'0 : 0 ≤ x' := hx'
    simp only [cirTransitionDensity_apply, ht, hx0, hx'0, and_self, ↓reduceIte]
    rw [← (summable_cirTransitionTerm hδ hγ hσ ht x x').tsum_mul_left,
      ← (summable_cirTransitionTerm hδ hγ hσ ht x' x).tsum_mul_left]
    exact tsum_congr fun k ↦ cir_detailed_balance_term hδ hγ hσ ht hx0 hx'0 k

end CIRSignal

/-! ### CIR duality function, birth-and-death generator, and generator duality -/

section CIRGeneratorDuality

/-- CIR duality function $h(x, m, \theta) = \frac{\Gamma(\delta/2)}{\Gamma(\delta/2 + m)}
(\gamma/\sigma^2)^{-\delta/2} \theta^{\delta/2 + m} x^m e^{-(\theta - \gamma/\sigma^2)x}$. -/
def cirDualityFun (δ γ σ x : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + m)) * (γ / σ ^ 2) ^ (-(δ / 2)) *
    θ ^ (δ / 2 + m) * x ^ m * Real.exp (-((θ - γ / σ ^ 2) * x))

/-- Definitional equality for `cirDualityFun`. -/
lemma cirDualityFun_def (δ γ σ : ℝ) : cirDualityFun δ γ σ = fun x (m : ℕ) θ ↦
    (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + m)) * (γ / σ ^ 2) ^ (-(δ / 2)) *
      θ ^ (δ / 2 + m) * x ^ m * Real.exp (-((θ - γ / σ ^ 2) * x)) := by rfl

/-- Pointwise evaluation of `cirDualityFun`. -/
@[simp, grind =] lemma cirDualityFun_apply (δ γ σ x : ℝ) (m : ℕ) (θ : ℝ) :
    cirDualityFun δ γ σ x m θ = (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + m)) *
      (γ / σ ^ 2) ^ (-(δ / 2)) * θ ^ (δ / 2 + m) * x ^ m *
      Real.exp (-((θ - γ / σ ^ 2) * x)) := by rfl

/-- Exact product identity $h(x, m, \theta)\pi(x) = \mathrm{Ga}(x; \delta/2 + m, \theta)$ holding
for all $\theta, x \in \mathbb{R}$ (including $x < 0$ and $x = 0$). -/
theorem cirDualityFun_mul_prior_eq_gammaPDFReal {δ γ σ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (θ : ℝ) (m : ℕ) (x : ℝ) :
    cirDualityFun δ γ σ x m θ * cirPriorDensity δ γ σ x =
      ProbabilityTheory.gammaPDFReal (δ / 2 + m) θ x := by
  by_cases hx : 0 ≤ x
  · rw [cirDualityFun_apply, cirPriorDensity_apply,
      TauCeti.Probability.gammaPDFReal_of_nonneg hx,
      TauCeti.Probability.gammaPDFReal_of_nonneg hx]
    have hβ_cancel : (γ / σ ^ 2) ^ (-(δ / 2)) * (γ / σ ^ 2) ^ (δ / 2) = 1 := by
      rw [← Real.rpow_add (div_pos hγ (pow_pos hσ 2)), neg_add_cancel, Real.rpow_zero]
    have hgam_ne : Real.Gamma (δ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hδ)).ne'
    have hexp : Real.exp (-((θ - γ / σ ^ 2) * x)) * Real.exp (-(γ / σ ^ 2 * x)) =
        Real.exp (-(θ * x)) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + m) * (γ / σ ^ 2) ^ (-(δ / 2)) *
          θ ^ (δ / 2 + m) * x ^ m * Real.exp (-((θ - γ / σ ^ 2) * x)) *
          ((γ / σ ^ 2) ^ (δ / 2) / Real.Gamma (δ / 2) * x ^ (δ / 2 - 1) *
            Real.exp (-(γ / σ ^ 2 * x)))
        = (Real.Gamma (δ / 2) / Real.Gamma (δ / 2)) *
            ((γ / σ ^ 2) ^ (-(δ / 2)) * (γ / σ ^ 2) ^ (δ / 2)) *
            (θ ^ (δ / 2 + m) / Real.Gamma (δ / 2 + m)) * (x ^ m * x ^ (δ / 2 - 1)) *
            (Real.exp (-((θ - γ / σ ^ 2) * x)) * Real.exp (-(γ / σ ^ 2 * x))) := by ring
      _ = _ := by
        rw [div_self hgam_ne, hβ_cancel, pow_mul_rpow_sub_one hx (half_pos hδ) m, hexp]; ring
  · rw [cirPriorDensity_apply, gammaPDFReal_of_neg (not_le.mp hx),
      gammaPDFReal_of_neg (not_le.mp hx), mul_zero]

/-- Birth rate $\lambda_m = 2\sigma^2(\delta/2 + m)(\theta - \gamma/\sigma^2)$ from $m$ to
$m + 1$. -/
def cirBirthRate (δ γ σ θ : ℝ) (m : ℕ) : ℝ := 2 * σ ^ 2 * (δ / 2 + m) * (θ - γ / σ ^ 2)

/-- Definitional equality for `cirBirthRate`. -/
lemma cirBirthRate_def (δ γ σ θ : ℝ) :
    cirBirthRate δ γ σ θ = fun (m : ℕ) ↦ 2 * σ ^ 2 * (δ / 2 + m) * (θ - γ / σ ^ 2) := by rfl

/-- Pointwise evaluation of `cirBirthRate`. -/
@[simp, grind =] lemma cirBirthRate_apply (δ γ σ θ : ℝ) (m : ℕ) :
    cirBirthRate δ γ σ θ m = 2 * σ ^ 2 * (δ / 2 + m) * (θ - γ / σ ^ 2) := by rfl

/-- Death rate $\mu_m = 2\sigma^2 \theta m$ of the dual B&D process from state $m$ to $m - 1$. -/
def cirDeathRate (σ θ : ℝ) (m : ℕ) : ℝ := 2 * σ ^ 2 * θ * m

/-- Definitional equality for `cirDeathRate`. -/
lemma cirDeathRate_def (σ θ : ℝ) : cirDeathRate σ θ = fun (m : ℕ) ↦ 2 * σ ^ 2 * θ * m := by rfl

/-- Pointwise evaluation of `cirDeathRate`. -/
@[simp, grind =] lemma cirDeathRate_apply (σ θ : ℝ) (m : ℕ) :
    cirDeathRate σ θ m = 2 * σ ^ 2 * θ * m := by rfl

/-- Total jump rate identity
$\lambda_m + \mu_m = 2\gamma m + \sigma^2(\delta + 4m)(\theta - \gamma/\sigma^2)$. -/
theorem cirBirthRate_add_cirDeathRate {σ : ℝ} (δ γ θ : ℝ) (hσ : 0 < σ) (m : ℕ) :
    cirBirthRate δ γ σ θ m + cirDeathRate σ θ m =
      2 * γ * m + σ ^ 2 * (δ + 4 * m) * (θ - γ / σ ^ 2) := by
  rw [cirBirthRate_apply, cirDeathRate_apply]; field_simp [(pow_pos hσ 2).ne']; ring

/-- Infinitesimal generator $\mathcal{B} g(m) = \lambda_m [g(m + 1) - g(m)] +
\mu_m [g(m - 1) - g(m)]$ of the CIR dual birth-and-death process on $\mathbb{N}$. -/
def cirBDGenerator (δ γ σ θ : ℝ) (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  cirBirthRate δ γ σ θ m * (g (m + 1) - g m) + cirDeathRate σ θ m * (g (m - 1) - g m)

/-- Definitional equality for `cirBDGenerator`. -/
lemma cirBDGenerator_def (δ γ σ θ : ℝ) (g : ℕ → ℝ) : cirBDGenerator δ γ σ θ g = fun m ↦
    cirBirthRate δ γ σ θ m * (g (m + 1) - g m) + cirDeathRate σ θ m * (g (m - 1) - g m) := by rfl

/-- Pointwise evaluation of `cirBDGenerator`. -/
@[simp, grind =] lemma cirBDGenerator_apply (δ γ σ θ : ℝ) (g : ℕ → ℝ) (m : ℕ) :
    cirBDGenerator δ γ σ θ g m = cirBirthRate δ γ σ θ m * (g (m + 1) - g m) +
      cirDeathRate σ θ m * (g (m - 1) - g m) := by rfl

private lemma cirDualityCoeff_succ {δ γ σ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (k : ℕ) :
    (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + (k + 1 : ℕ))) * (γ / σ ^ 2) ^ (-(δ / 2)) *
        θ ^ (δ / 2 + (k + 1 : ℕ)) =
      ((Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + k)) * (γ / σ ^ 2) ^ (-(δ / 2)) *
        θ ^ (δ / 2 + k)) * (θ / (δ / 2 + k)) := by
  have hk_pos : 0 < δ / 2 + k := by positivity
  rw [show δ / 2 + (k + 1 : ℕ) = (δ / 2 + k) + 1 by push_cast; ring,
    Real.Gamma_add_one hk_pos.ne', Real.rpow_add_one hθ.ne']
  field_simp [hk_pos.ne', (Real.Gamma_pos_of_pos hk_pos).ne']

/-- **CIR Generator Duality**: for all $\delta, \sigma, \theta > 0$, $\gamma, x \in \mathbb{R}$,
and $m \in \mathbb{N}$, the CIR diffusion generator acting on $y \mapsto h(y, m, \theta)$ at $x$
equals the dual B&D generator acting on $n \mapsto h(x, n, \theta)$ at $m$. -/
theorem cir_generator_duality {δ γ σ θ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hθ : 0 < θ) (m : ℕ) (x : ℝ) :
    cirGenerator δ γ σ (fun y ↦ cirDualityFun δ γ σ y m θ) x =
      cirBDGenerator δ γ σ θ (fun n ↦ cirDualityFun δ γ σ x n θ) m := by
  let c : ℝ := θ - γ / σ ^ 2
  have hc_rel : γ = σ ^ 2 * (θ - c) := by dsimp [c]; field_simp [(pow_pos hσ 2).ne']; ring
  let coeff : ℕ → ℝ := fun k ↦
    (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + k)) * (γ / σ ^ 2) ^ (-(δ / 2)) * θ ^ (δ / 2 + k)
  have hfun : ∀ k y, cirDualityFun δ γ σ y k θ = coeff k * (y ^ k * Real.exp (-(c * y))) := by
    intro k y; rw [cirDualityFun_apply]; dsimp [coeff, c]; ring
  have he : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.exp (-(c * z))) (-c * Real.exp (-(c * y))) y :=
    fun y ↦ by simpa [mul_comm] using (((hasDerivAt_id y).const_mul c).neg).exp
  have hderiv1 : deriv (fun y ↦ cirDualityFun δ γ σ y m θ) =
      fun y ↦ coeff m * (((m : ℝ) * y ^ (m - 1) - c * y ^ m) * Real.exp (-(c * y))) := by
    ext y; simp_rw [hfun m]
    exact ((((hasDerivAt_pow m y).mul (he y)).const_mul (coeff m)).congr_deriv (by ring)).deriv
  have hd2 : HasDerivAt
      (fun y ↦ coeff m * (((m : ℝ) * y ^ (m - 1) - c * y ^ m) * Real.exp (-(c * y))))
      (coeff m * (((m : ℝ) * ((m - 1 : ℕ) : ℝ) * x ^ (m - 2) -
        2 * (m : ℝ) * c * x ^ (m - 1) + c ^ 2 * x ^ m) * Real.exp (-(c * x)))) x := by
    have hp1 := (hasDerivAt_pow (m - 1) x).const_mul (m : ℝ)
    rw [Nat.sub_sub] at hp1
    exact (((hp1.fun_sub ((hasDerivAt_pow m x).const_mul c)).mul (he x)).const_mul
      (coeff m)).congr_deriv (by ring)
  rw [cirGenerator_apply, hderiv1, hd2.deriv, cirBDGenerator_apply,
    cirBirthRate_apply, cirDeathRate_apply]
  cases m with
  | zero =>
    simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, zero_mul, zero_sub, sub_self,
      add_zero, pow_zero, mul_one]
    have hc1 : coeff 1 = coeff 0 * (θ / (δ / 2 + (0 : ℕ))) := cirDualityCoeff_succ hδ hθ 0
    rw [hfun 1 x, hfun 0 x, hc1, hc_rel]
    push_cast; field_simp [(half_pos hδ).ne']; ring
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [hfun (k + 1 + 1) x, hfun (k + 1) x, hfun k x]
    have hc_up : coeff (k + 1 + 1) = coeff (k + 1) * (θ / (δ / 2 + (k + 1 : ℕ))) :=
      cirDualityCoeff_succ hδ hθ (k + 1)
    have hc_mid : coeff (k + 1) = coeff k * (θ / (δ / 2 + (k : ℕ))) :=
      cirDualityCoeff_succ hδ hθ k
    have hpoly : x * (((k + 1 : ℕ) : ℝ) * (k : ℝ) * x ^ (k + 1 - 2) -
        2 * ((k + 1 : ℕ) : ℝ) * c * x ^ k + c ^ 2 * x ^ (k + 1)) =
        ((k + 1 : ℕ) : ℝ) * (k : ℝ) * x ^ k -
          2 * ((k + 1 : ℕ) : ℝ) * c * x ^ (k + 1) + c ^ 2 * x ^ (k + 2) := by
      cases k with
      | zero => simp; ring
      | succ j => rw [show j + 1 + 1 - 2 = j by omega]; ring
    have hrew : 2 * σ ^ 2 * x * (coeff (k + 1) * ((((k + 1 : ℕ) : ℝ) * (k : ℝ) *
        x ^ (k + 1 - 2) - 2 * ((k + 1 : ℕ) : ℝ) * c * x ^ k + c ^ 2 * x ^ (k + 1)) *
        Real.exp (-(c * x)))) = 2 * σ ^ 2 * coeff (k + 1) * ((((k + 1 : ℕ) : ℝ) * (k : ℝ) *
          x ^ k - 2 * ((k + 1 : ℕ) : ℝ) * c * x ^ (k + 1) + c ^ 2 * x ^ (k + 2)) *
          Real.exp (-(c * x))) := by rw [← hpoly]; ring
    rw [hrew, hc_up, hc_mid, hc_rel]
    have hδ0_ne : δ / 2 + (k : ℝ) ≠ 0 := (by positivity : 0 < δ / 2 + (k : ℝ)).ne'
    have hδ1_ne : δ / 2 + (k : ℝ) + 1 ≠ 0 := (by positivity : 0 < δ / 2 + (k : ℝ) + 1).ne'
    push_cast; field_simp [hδ0_ne, hδ1_ne]; ring

end CIRGeneratorDuality

/-! ### Tavaré's linear birth-and-death with immigration transition law -/

section CIRTavareTransition

/-- Per-capita birth rate $\lambda = 2\sigma^2(\theta - \gamma/\sigma^2)$ of the dual process. -/
def cirPerCapitaBirth (γ σ θ : ℝ) : ℝ := 2 * σ ^ 2 * (θ - γ / σ ^ 2)

/-- Definitional equality for `cirPerCapitaBirth`. -/
lemma cirPerCapitaBirth_def :
    cirPerCapitaBirth = fun γ σ θ ↦ 2 * σ ^ 2 * (θ - γ / σ ^ 2) := by rfl

/-- Pointwise evaluation of `cirPerCapitaBirth`. -/
@[simp, grind =] lemma cirPerCapitaBirth_apply (γ σ θ : ℝ) :
    cirPerCapitaBirth γ σ θ = 2 * σ ^ 2 * (θ - γ / σ ^ 2) := by rfl

/-- Immigration rate $\beta_{\mathrm{imm}} = \sigma^2 \delta (\theta - \gamma/\sigma^2)$ of the
linear B&D dual. -/
def cirImmigrationRate (δ γ σ θ : ℝ) : ℝ := σ ^ 2 * δ * (θ - γ / σ ^ 2)

/-- Definitional equality for `cirImmigrationRate`. -/
lemma cirImmigrationRate_def :
    cirImmigrationRate = fun δ γ σ θ ↦ σ ^ 2 * δ * (θ - γ / σ ^ 2) := by rfl

/-- Pointwise evaluation of `cirImmigrationRate`. -/
@[simp, grind =] lemma cirImmigrationRate_apply (δ γ σ θ : ℝ) :
    cirImmigrationRate δ γ σ θ = σ ^ 2 * δ * (θ - γ / σ ^ 2) := by rfl

/-- Per-capita death rate $\mu = 2\sigma^2 \theta$ of the linear B&D dual. -/
def cirPerCapitaDeath (σ θ : ℝ) : ℝ := 2 * σ ^ 2 * θ

/-- Definitional equality for `cirPerCapitaDeath`. -/
lemma cirPerCapitaDeath_def : cirPerCapitaDeath = fun σ θ ↦ 2 * σ ^ 2 * θ := by rfl

/-- Pointwise evaluation of `cirPerCapitaDeath`. -/
@[simp, grind =] lemma cirPerCapitaDeath_apply (σ θ : ℝ) :
    cirPerCapitaDeath σ θ = 2 * σ ^ 2 * θ := by rfl

/-- Linear decomposition $\lambda_m = \lambda m + \beta_{\mathrm{imm}}$ of `cirBirthRate`. -/
theorem cirBirthRate_eq_linear (δ γ σ θ : ℝ) (m : ℕ) :
    cirBirthRate δ γ σ θ m = cirPerCapitaBirth γ σ θ * m + cirImmigrationRate δ γ σ θ := by
  rw [cirBirthRate_apply, cirPerCapitaBirth_apply, cirImmigrationRate_apply]; ring

/-- Linear decomposition $\mu_m = \mu m$ of `cirDeathRate`. -/
theorem cirDeathRate_eq_linear (σ θ : ℝ) (m : ℕ) :
    cirDeathRate σ θ m = cirPerCapitaDeath σ θ * m := by
  rw [cirDeathRate_apply, cirPerCapitaDeath_apply]

/-- Net per-capita growth rate $\lambda - \mu = -2\gamma$ independent of $\theta$. -/
lemma cirPerCapitaBirth_sub_cirPerCapitaDeath {σ : ℝ} (γ θ : ℝ) (hσ : 0 < σ) :
    cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ = -2 * γ := by
  rw [cirPerCapitaBirth_apply, cirPerCapitaDeath_apply]; field_simp [(pow_pos hσ 2).ne']; ring

/-- Tavaré's negative-binomial parameter
$h(t) = \frac{\lambda - \mu}{\lambda e^{(\lambda - \mu) t} - \mu}$ for $t > 0$ (and $1$ for
$t \le 0$). -/
def cirTavareH (γ σ θ t : ℝ) : ℝ := if t ≤ 0 then 1
  else (cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) /
    (cirPerCapitaBirth γ σ θ *
      Real.exp ((cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) * t) - cirPerCapitaDeath σ θ)

/-- Definitional equality for `cirTavareH`. -/
lemma cirTavareH_def (γ σ θ : ℝ) : cirTavareH γ σ θ = fun t ↦ if t ≤ 0 then 1
    else (cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) / (cirPerCapitaBirth γ σ θ *
      Real.exp ((cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) * t) -
      cirPerCapitaDeath σ θ) := by rfl

/-- Pointwise evaluation of `cirTavareH`. -/
@[simp, grind =] lemma cirTavareH_apply (γ σ θ t : ℝ) : cirTavareH γ σ θ t = if t ≤ 0 then 1
    else (cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) / (cirPerCapitaBirth γ σ θ *
      Real.exp ((cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) * t) -
      cirPerCapitaDeath σ θ) := by rfl

/-- Tavaré's formula $h(t) = \frac{\lambda - \mu}{\lambda e^{(\lambda - \mu)t} - \mu}$ for
$t > 0$. -/
theorem cirTavareH_eq_tavare_formula (γ σ θ : ℝ) {t : ℝ} (ht : 0 < t) :
    cirTavareH γ σ θ t = (cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) /
      (cirPerCapitaBirth γ σ θ *
        Real.exp ((cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) * t) -
        cirPerCapitaDeath σ θ) := by
  simp only [cirTavareH_apply, not_le.mpr ht, ↓reduceIte]

/-- Tavaré's ancestral survival parameter $g(t) = h(t) e^{(\lambda - \mu)t}$ for $t > 0$ (and $1$
for $t \le 0$). -/
def cirTavareG (γ σ θ t : ℝ) : ℝ := if t ≤ 0 then 1
  else cirTavareH γ σ θ t * Real.exp ((cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) * t)

/-- Definitional equality for `cirTavareG`. -/
lemma cirTavareG_def (γ σ θ : ℝ) : cirTavareG γ σ θ = fun t ↦ if t ≤ 0 then 1
    else cirTavareH γ σ θ t *
      Real.exp ((cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) * t) := by rfl

/-- Pointwise evaluation of `cirTavareG`. -/
@[simp, grind =] lemma cirTavareG_apply (γ σ θ t : ℝ) : cirTavareG γ σ θ t = if t ≤ 0 then 1
    else cirTavareH γ σ θ t *
      Real.exp ((cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) * t) := by rfl

/-- Tavaré's formula $g(t) = h(t) e^{(\lambda - \mu)t}$ for $t > 0$. -/
theorem cirTavareG_eq_tavare_formula (γ σ θ : ℝ) {t : ℝ} (ht : 0 < t) : cirTavareG γ σ θ t =
    cirTavareH γ σ θ t * Real.exp ((cirPerCapitaBirth γ σ θ - cirPerCapitaDeath σ θ) * t) := by
  simp only [cirTavareG_apply, not_le.mpr ht, ↓reduceIte]

/-- Algebraic identity $h(t) = \frac{c(t)}{c(t) + \theta - \gamma/\sigma^2}$ for $t > 0$ and
$\theta \ge \gamma/\sigma^2$. -/
theorem cirTavareH_eq_cirScaleRate_div {γ σ θ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t)
    (_hθ : γ / σ ^ 2 ≤ θ) :
    cirTavareH γ σ θ t = cirScaleRate γ σ t / (cirScaleRate γ σ t + θ - γ / σ ^ 2) := by
  rw [cirTavareH_eq_tavare_formula γ σ θ ht, cirPerCapitaBirth_sub_cirPerCapitaDeath γ θ hσ]
  let q : ℝ := Real.exp (-2 * γ * t); let c : ℝ := cirScaleRate γ σ t
  have h1q : 0 < 1 - q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
  have hc_sub : c - c * q = γ / σ ^ 2 := cirScaleRate_sub_mul_exp hγ hσ ht
  have hγ_eq : γ = σ ^ 2 * (1 - q) * c := by
    rw [show σ ^ 2 * (1 - q) * c = σ ^ 2 * (c - c * q) by ring, hc_sub, mul_div_cancel₀ _ hσ2.ne']
  change -2 * γ / (cirPerCapitaBirth γ σ θ * q - cirPerCapitaDeath σ θ) = c / (c + θ - γ / σ ^ 2)
  rw [cirPerCapitaBirth_apply, cirPerCapitaDeath_apply,
    show -2 * γ = (-2 * σ ^ 2 * (1 - q)) * c by rw [hγ_eq]; ring,
    show 2 * σ ^ 2 * (θ - γ / σ ^ 2) * q - 2 * σ ^ 2 * θ =
      (-2 * σ ^ 2 * (1 - q)) * (c + θ - γ / σ ^ 2) by rw [← hc_sub]; ring]
  exact mul_div_mul_left c (c + θ - γ / σ ^ 2) (by nlinarith)

/-- Identity $1 - h(t) = \frac{\theta - \gamma/\sigma^2}{c(t) + \theta - \gamma/\sigma^2}$. -/
theorem one_sub_cirTavareH_eq {γ σ θ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t)
    (hθ : γ / σ ^ 2 ≤ θ) :
    1 - cirTavareH γ σ θ t = (θ - γ / σ ^ 2) / (cirScaleRate γ σ t + θ - γ / σ ^ 2) := by
  rw [cirTavareH_eq_cirScaleRate_div hγ hσ ht hθ]
  have hD : cirScaleRate γ σ t + θ - γ / σ ^ 2 ≠ 0 := by linarith [cirScaleRate_pos hγ hσ ht]
  rw [← div_self hD, ← sub_div]; congr 1; ring

/-- Strict positivity $0 < h(t)$ of `cirTavareH` for $t > 0$ and $\theta \ge \gamma/\sigma^2$. -/
lemma cirTavareH_pos {γ σ θ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t)
    (hθ : γ / σ ^ 2 ≤ θ) : 0 < cirTavareH γ σ θ t := by
  rw [cirTavareH_eq_cirScaleRate_div hγ hσ ht hθ]
  have hc := cirScaleRate_pos hγ hσ ht; exact div_pos hc (by linarith)

/-- Upper bound $h(t) \le 1$ of `cirTavareH` for $t > 0$ and $\theta \ge \gamma/\sigma^2$. -/
lemma cirTavareH_le_one {γ σ θ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t)
    (hθ : γ / σ ^ 2 ≤ θ) : cirTavareH γ σ θ t ≤ 1 := by
  have hc := cirScaleRate_pos hγ hσ ht
  have h1 : 0 ≤ 1 - cirTavareH γ σ θ t := by
    rw [one_sub_cirTavareH_eq hγ hσ ht hθ]; exact div_nonneg (sub_nonneg.mpr hθ) (by linarith)
  linarith

/-- Algebraic identity $g(t) = \frac{c(t) e^{-2\gamma t}}{c(t) + \theta - \gamma/\sigma^2}$ for
$t > 0$ and $\theta \ge \gamma/\sigma^2$. -/
theorem cirTavareG_eq_cirScaleRate_mul_exp_div {γ σ θ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (ht : 0 < t) (hθ : γ / σ ^ 2 ≤ θ) : cirTavareG γ σ θ t =
      (cirScaleRate γ σ t * Real.exp (-2 * γ * t)) / (cirScaleRate γ σ t + θ - γ / σ ^ 2) := by
  rw [cirTavareG_eq_tavare_formula γ σ θ ht, cirPerCapitaBirth_sub_cirPerCapitaDeath γ θ hσ,
    cirTavareH_eq_cirScaleRate_div hγ hσ ht hθ, div_mul_eq_mul_div]

/-- Identity $1 - g(t) = \frac{\theta}{c(t) + \theta - \gamma/\sigma^2}$ for $t > 0$. -/
theorem one_sub_cirTavareG_eq {γ σ θ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t)
    (hθ : γ / σ ^ 2 ≤ θ) :
    1 - cirTavareG γ σ θ t = θ / (cirScaleRate γ σ t + θ - γ / σ ^ 2) := by
  rw [cirTavareG_eq_cirScaleRate_mul_exp_div hγ hσ ht hθ]
  have hc := cirScaleRate_pos hγ hσ ht
  have hD : cirScaleRate γ σ t + θ - γ / σ ^ 2 ≠ 0 := by linarith
  rw [← div_self hD, ← sub_div]; congr 1; linarith [cirScaleRate_sub_mul_exp hγ hσ ht]

/-- Strict positivity $0 < g(t)$ of `cirTavareG` for $t > 0$ and $\theta \ge \gamma/\sigma^2$. -/
lemma cirTavareG_pos {γ σ θ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t)
    (hθ : γ / σ ^ 2 ≤ θ) : 0 < cirTavareG γ σ θ t := by
  rw [cirTavareG_eq_cirScaleRate_mul_exp_div hγ hσ ht hθ]
  have hc := cirScaleRate_pos hγ hσ ht; exact div_pos (mul_pos hc (Real.exp_pos _)) (by linarith)

/-- Strict upper bound $g(t) < 1$ of `cirTavareG` for $t > 0$ and $\theta \ge \gamma/\sigma^2$. -/
lemma cirTavareG_lt_one {γ σ θ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t)
    (hθ : γ / σ ^ 2 ≤ θ) : cirTavareG γ σ θ t < 1 := by
  have hc := cirScaleRate_pos hγ hσ ht
  have h1 : 0 < 1 - cirTavareG γ σ θ t := by
    rw [one_sub_cirTavareG_eq hγ hσ ht hθ]
    exact div_pos (lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) hθ) (by linarith)
  linarith

/-- Transition probability $p_{m, n}(t; \theta)$ of the linear B&D dual with immigration for
$t > 0$ and $\theta \ge \gamma/\sigma^2$, and Kronecker delta $\delta_{m, n}$ at $t \le 0$. -/
def cirBDTransitionProb (δ γ σ t θ : ℝ) (m n : ℕ) : ℝ :=
  if t ≤ 0 then if m = n then 1 else 0
  else if γ / σ ^ 2 ≤ θ then ∑ f ∈ Finset.range (min m n + 1),
    ((m.choose f : ℝ) * cirTavareG γ σ θ t ^ f * (1 - cirTavareG γ σ θ t) ^ (m - f)) *
      (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f) (cirTavareH γ σ θ t)).real {n - f}
  else 0

/-- Definitional equality for `cirBDTransitionProb`. -/
lemma cirBDTransitionProb_def (δ γ σ : ℝ) : cirBDTransitionProb δ γ σ = fun t θ m n ↦
    if t ≤ 0 then if m = n then 1 else 0
    else if γ / σ ^ 2 ≤ θ then ∑ f ∈ Finset.range (min m n + 1),
      ((m.choose f : ℝ) * cirTavareG γ σ θ t ^ f * (1 - cirTavareG γ σ θ t) ^ (m - f)) *
        (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f)
          (cirTavareH γ σ θ t)).real {n - f}
    else 0 := by rfl

/-- Pointwise evaluation of `cirBDTransitionProb`. -/
@[simp, grind =] lemma cirBDTransitionProb_apply (δ γ σ t θ : ℝ) (m n : ℕ) :
    cirBDTransitionProb δ γ σ t θ m n = if t ≤ 0 then if m = n then 1 else 0
      else if γ / σ ^ 2 ≤ θ then ∑ f ∈ Finset.range (min m n + 1),
        ((m.choose f : ℝ) * cirTavareG γ σ θ t ^ f * (1 - cirTavareG γ σ θ t) ^ (m - f)) *
          (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f)
            (cirTavareH γ σ θ t)).real {n - f}
      else 0 := by rfl

/-- Explicit Tavaré decomposition $M_t = F + (A_t - F) + B_t$ as a Binomial mixture of convolved
`negativeBinomialMeasure f h(t)` and `negativeBinomialMeasure (δ / 2) h(t)` laws. -/
theorem cirBDTransitionProb_eq_binomial_conv_negativeBinomial {δ γ σ t θ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t) (hθ : γ / σ ^ 2 ≤ θ) (m n : ℕ) :
    cirBDTransitionProb δ γ σ t θ m n = ∑ f ∈ Finset.range (min m n + 1),
      (ProbabilityTheory.binomial m
        ⟨cirTavareG γ σ θ t, (cirTavareG_pos hγ hσ ht hθ).le,
          (cirTavareG_lt_one hγ hσ ht hθ).le⟩).real {f} *
        (TauCeti.Probability.negativeBinomialMeasure (f : ℝ) (cirTavareH γ σ θ t) ∗
          TauCeti.Probability.negativeBinomialMeasure (δ / 2)
            (cirTavareH γ σ θ t)).real {n - f} := by
  simp only [cirBDTransitionProb_apply, not_le.mpr ht, hθ, ↓reduceIte]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [ProbabilityTheory.binomial_real_singleton,
    TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
      (Nat.cast_nonneg f) (half_pos hδ).le, add_comm (f : ℝ) (δ / 2)]

private lemma hasSum_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (fun k : ℕ ↦ μ.real {k}) 1 := by
  have htsum : ∑' k : ℕ, μ {k} = 1 := by
    rw [← MeasureTheory.measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun k ↦ measurableSet_singleton k), show (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ by ext; simp,
      measure_univ]
  have hsum : Summable fun k : ℕ ↦ μ.real {k} :=
    ENNReal.summable_toReal (htsum ▸ ENNReal.one_ne_top)
  have hofReal : ENNReal.ofReal (∑' k : ℕ, μ.real {k}) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (f := fun k : ℕ ↦ μ.real {k})
      (fun _ ↦ ENNReal.toReal_nonneg) hsum]
    have hcongr : (fun k : ℕ ↦ ENNReal.ofReal (μ.real {k})) = fun k : ℕ ↦ μ {k} :=
      funext fun k ↦ ENNReal.ofReal_toReal (measure_ne_top μ {k})
    rw [hcongr, htsum]
  have hval : ∑' k : ℕ, μ.real {k} = 1 :=
    ((ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)).symm.trans
      (congrArg ENNReal.toReal hofReal)).trans ENNReal.toReal_one
  exact hval ▸ hsum.hasSum

private lemma hasSum_ite_le_sub {φ : ℕ → ℝ} {S : ℝ} (f : ℕ) (hφ : HasSum φ S) :
    HasSum (fun n ↦ if f ≤ n then φ (n - f) else 0) S := by
  rw [← hasSum_nat_add_iff' f, Finset.sum_eq_zero (fun i hi ↦ ite_eq_right_iff.mpr fun hle ↦
    absurd (Finset.mem_range.mp hi) (not_lt.mpr hle)), sub_zero]
  simpa only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] using hφ

private lemma sum_range_min_eq_sum_range_ite {m n : ℕ} (ψ : ℕ → ℝ) :
    ∑ f ∈ Finset.range (min m n + 1), ψ f =
      ∑ f ∈ Finset.range (m + 1), if f ≤ n then ψ f else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext f; simp only [Finset.mem_range, Finset.mem_filter]; omega)
    fun _ _ ↦ rfl

/-- Nonnegativity of `cirBDTransitionProb` for $t \ge 0$ and $\theta \ge \gamma/\sigma^2$. -/
theorem cirBDTransitionProb_nonneg {δ γ σ t θ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hθ : γ / σ ^ 2 ≤ θ) (m n : ℕ) : 0 ≤ cirBDTransitionProb δ γ σ t θ m n := by
  rw [cirBDTransitionProb_apply]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [le_rfl, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [not_le.mpr ht_pos, hθ, ↓reduceIte]
    have hg0 := (cirTavareG_pos hγ hσ ht_pos hθ).le
    have hg1 := sub_nonneg.mpr (cirTavareG_lt_one hγ hσ ht_pos hθ).le
    exact Finset.sum_nonneg fun f _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hg0 _)) (pow_nonneg hg1 _)) ENNReal.toReal_nonneg

/-- `HasSum` normalization $\sum_{n=0}^\infty p_{m, n}(t; \theta) = 1$ for $t \ge 0$ and
$\theta \ge \gamma/\sigma^2$. -/
theorem hasSum_cirBDTransitionProb {δ γ σ t θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (ht : 0 ≤ t) (hθ : γ / σ ^ 2 ≤ θ) (m : ℕ) :
    HasSum (fun n ↦ cirBDTransitionProb δ γ σ t θ m n) 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have heq : (fun n ↦ cirBDTransitionProb δ γ σ 0 θ m n) = fun n ↦ if n = m then 1 else 0 := by
      ext n; simp only [cirBDTransitionProb_apply, le_rfl, ↓reduceIte, eq_comm]
    exact heq ▸ hasSum_ite_eq m 1
  · let g : ℝ := cirTavareG γ σ θ t; let h : ℝ := cirTavareH γ σ θ t
    let bw : ℕ → ℝ := fun f ↦ (m.choose f : ℝ) * g ^ f * (1 - g) ^ (m - f)
    let term : ℕ → ℕ → ℝ := fun f n ↦ if f ≤ n then
      bw f * (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f) h).real {n - f} else 0
    have hpoint : (fun n ↦ cirBDTransitionProb δ γ σ t θ m n) =
        fun n ↦ ∑ f ∈ Finset.range (m + 1), term f n := by
      ext n; simp only [cirBDTransitionProb_apply, not_le.mpr ht_pos, hθ, ↓reduceIte]
      exact sum_range_min_eq_sum_range_ite _
    rw [hpoint]
    have hterm_sum : ∀ f ∈ Finset.range (m + 1), HasSum (fun n ↦ term f n) (bw f) := fun f _ ↦ by
      have _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f) h) :=
        TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by positivity)
          (cirTavareH_pos hγ hσ ht_pos hθ) (cirTavareH_le_one hγ hσ ht_pos hθ)
      exact hasSum_ite_le_sub f (by simpa only [mul_one] using
        (hasSum_measureReal_singleton
          (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f) h)).mul_left (bw f))
    have hbinom : ∑ f ∈ Finset.range (m + 1), bw f = 1 := by
      have hpow := add_pow g (1 - g) m; rw [add_sub_cancel, one_pow] at hpow
      exact (Finset.sum_congr rfl fun f _ ↦ by dsimp [bw]; ring).trans hpow.symm
    exact hbinom ▸ hasSum_sum hterm_sum

/-- Summability of `cirBDTransitionProb` in $n \in \mathbb{N}$ for $t \ge 0$ and
$\theta \ge \gamma/\sigma^2$. -/
theorem summable_cirBDTransitionProb {δ γ σ t θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (ht : 0 ≤ t) (hθ : γ / σ ^ 2 ≤ θ) (m : ℕ) :
    Summable fun n ↦ cirBDTransitionProb δ γ σ t θ m n :=
  (hasSum_cirBDTransitionProb hδ hγ hσ ht hθ m).summable

/-- Total probability $\sum_{n=0}^\infty p_{m, n}(t; \theta) = 1$ for $t \ge 0$,
$\theta \ge \gamma/\sigma^2$. -/
theorem tsum_cirBDTransitionProb {δ γ σ t θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (ht : 0 ≤ t) (hθ : γ / σ ^ 2 ≤ θ) (m : ℕ) : ∑' n, cirBDTransitionProb δ γ σ t θ m n = 1 :=
  (hasSum_cirBDTransitionProb hδ hγ hσ ht hθ m).tsum_eq

end CIRTavareTransition

/-! ### Semigroup expectation duality -/

section CIRSemigroupDuality

/-- Rising-factorial Chu–Vandermonde identity for
$\frac{\Gamma(\alpha + k + m)}{\Gamma(\alpha + k)}$ in the falling-factorial basis
$k^{\underline{f}}$. -/
theorem gamma_add_add_div_gamma_add_eq_sum {α : ℝ} (hα : 0 < α) (k m : ℕ) :
    Real.Gamma (α + k + m) / Real.Gamma (α + k) =
      ∑ f ∈ Finset.range (m + 1), (m.choose f : ℝ) * (k.descFactorial f : ℝ) *
        (Real.Gamma (α + m) / Real.Gamma (α + f)) := by
  induction m generalizing α with
  | zero =>
    have hpos : 0 < α + k := by positivity
    simp [div_self (Real.Gamma_pos_of_pos hpos).ne', div_self (Real.Gamma_pos_of_pos hα).ne']
  | succ m ih =>
    have hk_pos : 0 < α + k := by positivity
    have hstep_lhs : Real.Gamma (α + k + (m + 1 : ℕ)) / Real.Gamma (α + k) =
        (α + k) * (Real.Gamma ((α + 1) + k + m) / Real.Gamma ((α + 1) + k)) := by
      rw [show α + k + ((m + 1 : ℕ) : ℝ) = (α + 1) + k + m by push_cast; ring,
        show (α + 1) + (k : ℝ) = (α + k) + 1 by ring, Real.Gamma_add_one hk_pos.ne']
      field_simp [hk_pos.ne']
    rw [hstep_lhs, ih (by positivity : 0 < α + 1), Finset.mul_sum]
    let G : ℕ → ℝ := fun f ↦
      (k.descFactorial f : ℝ) * (Real.Gamma (α + (m + 1 : ℕ)) / Real.Gamma (α + f))
    have hterm : ∀ f : ℕ, (α + k) * ((m.choose f : ℝ) * (k.descFactorial f : ℝ) *
          (Real.Gamma (α + 1 + m) / Real.Gamma (α + 1 + f))) =
        (m.choose f : ℝ) * G f + (m.choose f : ℝ) * G (f + 1) := fun f ↦ by
      have hf_pos : 0 < α + f := by positivity
      have hdesc : ((k : ℝ) - f) * (k.descFactorial f : ℝ) = (k.descFactorial (f + 1) : ℝ) := by
        rcases le_or_gt f k with hfk | hkf
        · rw [← Nat.cast_sub hfk]; exact_mod_cast (Nat.descFactorial_succ k f).symm
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkf,
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero]
      rw [show α + 1 + (m : ℝ) = α + (m + 1 : ℕ) by push_cast; ring,
        show α + 1 + (f : ℝ) = α + (f + 1 : ℕ) by push_cast; ring,
        show (α + (k : ℝ)) = (α + f) + ((k : ℝ) - f) by ring, add_mul]
      congr 1
      · dsimp only [G]; rw [show α + ((f + 1 : ℕ) : ℝ) = (α + f) + 1 by push_cast; ring,
          Real.Gamma_add_one hf_pos.ne']; field_simp [hf_pos.ne']
      · dsimp only [G]; rw [← hdesc]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hrhs : (∑ f ∈ Finset.range (m + 1 + 1), ((m + 1).choose f : ℝ) *
          (k.descFactorial f : ℝ) * (Real.Gamma (α + (m + 1 : ℕ)) / Real.Gamma (α + f))) =
        ∑ f ∈ Finset.range (m + 1 + 1), ((m + 1).choose f : ℝ) * G f :=
      Finset.sum_congr rfl fun f _ ↦ by dsimp only [G]; ring
    have hsum1 : ∑ f ∈ Finset.range (m + 1), (m.choose f : ℝ) * G f =
        (∑ f ∈ Finset.range (m + 1), (m.choose (f + 1) : ℝ) * G (f + 1)) + G 0 := by
      rw [Finset.sum_range_succ' (fun f ↦ (m.choose f : ℝ) * G f) m,
        Finset.sum_range_succ (fun f ↦ (m.choose (f + 1) : ℝ) * G (f + 1)) m]
      simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul]
    rw [hrhs, hsum1, add_right_comm, ← Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun f ↦ ((m + 1).choose f : ℝ) * G f) (m + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact congrArg (· + G 0) (Finset.sum_congr rfl fun f _ ↦ by
      rw [Nat.choose_succ_succ' m f, Nat.cast_add]; ring)

private def cirGammaMomentConst (δ γ σ θ c : ℝ) (m k : ℕ) : ℝ :=
  (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + m)) * (γ / σ ^ 2) ^ (-(δ / 2)) *
    θ ^ (δ / 2 + m) * (c ^ (δ / 2 + k) / (c + θ - γ / σ ^ 2) ^ (δ / 2 + k + m)) *
    (Real.Gamma (δ / 2 + k + m) / Real.Gamma (δ / 2 + k))

private lemma cirGammaMomentConst_nonneg {δ γ σ θ c : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (hθ : 0 ≤ θ) (hc : 0 ≤ c) (hD : 0 ≤ c + θ - γ / σ ^ 2) (m k : ℕ) :
    0 ≤ cirGammaMomentConst δ γ σ θ c m k := by
  have := Real.rpow_nonneg (div_pos hγ (pow_pos hσ 2)).le (-(δ / 2))
  have := Real.rpow_nonneg hθ (δ / 2 + m); have := Real.rpow_nonneg hc (δ / 2 + k)
  have := Real.rpow_nonneg hD (δ / 2 + k + m); have := Real.Gamma_pos_of_pos (half_pos hδ)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < δ / 2 + (m : ℝ))
  have := Real.Gamma_pos_of_pos (by positivity : 0 < δ / 2 + (k : ℝ) + m)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < δ / 2 + (k : ℝ))
  dsimp [cirGammaMomentConst]; positivity

private lemma cirDualityFun_mul_gammaPDFReal_eq {δ γ σ θ c : ℝ} (hδ : 0 < δ)
    (_hc : 0 < c) (hD : 0 < c + θ - γ / σ ^ 2) (m k : ℕ) (x' : ℝ) :
    cirDualityFun δ γ σ x' m θ * ProbabilityTheory.gammaPDFReal (δ / 2 + k) c x' =
      cirGammaMomentConst δ γ σ θ c m k *
        ProbabilityTheory.gammaPDFReal (δ / 2 + k + m) (c + θ - γ / σ ^ 2) x' := by
  by_cases hx' : 0 ≤ x'
  · rw [cirDualityFun_apply, TauCeti.Probability.gammaPDFReal_of_nonneg hx',
      TauCeti.Probability.gammaPDFReal_of_nonneg hx']
    dsimp [cirGammaMomentConst]
    have hgam_k : Real.Gamma (δ / 2 + k) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgam_km : Real.Gamma (δ / 2 + k + m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hD_pow : (c + θ - γ / σ ^ 2) ^ (δ / 2 + k + m) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    have hx_pow := pow_mul_rpow_sub_one hx' (by positivity : 0 < δ / 2 + (k : ℝ)) m
    have hexp : Real.exp (-((θ - γ / σ ^ 2) * x')) * Real.exp (-(c * x')) =
        Real.exp (-((c + θ - γ / σ ^ 2) * x')) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + m) * (γ / σ ^ 2) ^ (-(δ / 2)) *
          θ ^ (δ / 2 + m) * x' ^ m * Real.exp (-((θ - γ / σ ^ 2) * x')) *
          (c ^ (δ / 2 + k) / Real.Gamma (δ / 2 + k) * x' ^ (δ / 2 + k - 1) *
            Real.exp (-(c * x')))
        = Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + m) * (γ / σ ^ 2) ^ (-(δ / 2)) *
            θ ^ (δ / 2 + m) * (c ^ (δ / 2 + k) / Real.Gamma (δ / 2 + k)) *
            (x' ^ m * x' ^ (δ / 2 + k - 1)) *
            (Real.exp (-((θ - γ / σ ^ 2) * x')) * Real.exp (-(c * x'))) := by ring
      _ = _ := by rw [hx_pow, hexp]; field_simp [hgam_k, hgam_km, hD_pow]
  · rw [gammaPDFReal_of_neg (not_le.mp hx'), gammaPDFReal_of_neg (not_le.mp hx'),
      mul_zero, mul_zero]

private lemma hasSum_pow_div_factorial (z : ℝ) :
    HasSum (fun l : ℕ ↦ z ^ l / (l.factorial : ℝ)) (Real.exp z) :=
  (congrFun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) z) ▸
    (Real.summable_pow_div_factorial z).hasSum

private def cirDualityCommonTerm (δ γ σ t θ x : ℝ) (m f : ℕ) : ℝ :=
  (m.choose f : ℝ) * (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + f)) *
    (γ / σ ^ 2) ^ (-(δ / 2)) * θ ^ (δ / 2 + m) *
    (cirScaleRate γ σ t ^ (δ / 2 + 2 * (f : ℝ)) * Real.exp (-2 * γ * t) ^ f * x ^ f /
      (cirScaleRate γ σ t + θ - γ / σ ^ 2) ^ (δ / 2 + m + f)) *
    Real.exp (-(x * cirScaleRate γ σ t * Real.exp (-2 * γ * t) *
      (θ - γ / σ ^ 2) / (cirScaleRate γ σ t + θ - γ / σ ^ 2)))

private lemma hasSum_cirTransition_moment_eq_commonSum {δ γ σ t θ x : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t) (hθ : γ / σ ^ 2 ≤ θ) (hx : 0 ≤ x) (m : ℕ) :
    HasSum (fun k : ℕ ↦
      (ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
        cirGammaMomentConst δ γ σ θ (cirScaleRate γ σ t) m k)
      (∑ f ∈ Finset.range (m + 1), cirDualityCommonTerm δ γ σ t θ x m f) := by
  let c : ℝ := cirScaleRate γ σ t; let q : ℝ := Real.exp (-2 * γ * t)
  let D : ℝ := c + θ - γ / σ ^ 2; let r : ℝ := x * c * q
  have hc : 0 < c := cirScaleRate_pos hγ hσ ht
  have hD : 0 < D := by dsimp [D]; linarith
  have hgam_m : Real.Gamma (δ / 2 + m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  let term : ℕ → ℕ → ℝ := fun f k ↦ (Real.exp (-r) * r ^ k / (k.factorial : ℝ)) *
    ((m.choose f : ℝ) * (k.descFactorial f : ℝ) *
      (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + f)) * (γ / σ ^ 2) ^ (-(δ / 2)) *
      θ ^ (δ / 2 + m) * (c ^ (δ / 2 + k) / D ^ (δ / 2 + k + m)))
  have hpoint : (fun k : ℕ ↦
      (ProbabilityTheory.poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
        cirGammaMomentConst δ γ σ θ c m k) = fun k ↦ ∑ f ∈ Finset.range (m + 1), term f k := by
    ext k; rw [ProbabilityTheory.poissonMeasure_real_singleton,
      coe_cirPoissonParam_of_nonneg hγ hσ ht hx]
    dsimp [cirGammaMomentConst, D, r]
    rw [gamma_add_add_div_gamma_add_eq_sum (half_pos hδ) k m, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    dsimp [term, D, r, c, q]
    have hgam_f : Real.Gamma (δ / 2 + f) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hD_km : (cirScaleRate γ σ t + θ - γ / σ ^ 2) ^ (δ / 2 + (k : ℝ) + m) ≠ 0 :=
      (Real.rpow_pos_of_pos hD _).ne'
    have hfk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hgam_m, hgam_f, hD_km, hfk_ne]
  rw [hpoint]; refine hasSum_sum fun f _ ↦ ?_
  rw [← hasSum_nat_add_iff' f, Finset.sum_eq_zero (fun i hi ↦ by
    dsimp [term]; rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]
    push_cast; ring), sub_zero]
  let pre : ℝ := (m.choose f : ℝ) * (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + f)) *
    (γ / σ ^ 2) ^ (-(δ / 2)) * θ ^ (δ / 2 + m) *
    (c ^ (δ / 2 + 2 * (f : ℝ)) * q ^ f * x ^ f / D ^ (δ / 2 + m + f)) * Real.exp (-r)
  have hshift_eq : (fun l : ℕ ↦ term f (l + f)) =
      fun l ↦ pre * ((r * c / D) ^ l / (l.factorial : ℝ)) := by
    ext l; dsimp [term, pre]
    have hfac_nat := Nat.factorial_mul_descFactorial (Nat.le_add_left f l)
    rw [Nat.add_sub_cancel] at hfac_nat
    have hfac : ((l + f).factorial : ℝ) = (l.factorial : ℝ) * ((l + f).descFactorial f : ℝ) := by
      exact_mod_cast hfac_nat.symm
    have hdesc_ne : ((l + f).descFactorial f : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero fun h0 ↦
        (not_lt_of_ge (Nat.le_add_left f l)) (Nat.descFactorial_eq_zero_iff_lt.mp h0)).ne'
    have hl_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hc_split : c ^ (δ / 2 + ((l + f : ℕ) : ℝ)) = c ^ (δ / 2 + f) * c ^ l := by
      rw [show δ / 2 + ((l + f : ℕ) : ℝ) = (δ / 2 + f) + l by push_cast; ring,
        Real.rpow_add hc, Real.rpow_natCast]
    have hc_2f : c ^ (δ / 2 + 2 * (f : ℝ)) = c ^ (δ / 2 + f) * c ^ f := by
      rw [show δ / 2 + 2 * (f : ℝ) = (δ / 2 + f) + f by ring, Real.rpow_add hc, Real.rpow_natCast]
    have hD_split : D ^ (δ / 2 + ((l + f : ℕ) : ℝ) + m) = D ^ (δ / 2 + m + f) * D ^ l := by
      rw [show δ / 2 + ((l + f : ℕ) : ℝ) + m = (δ / 2 + m + f) + l by push_cast; ring,
        Real.rpow_add hD, Real.rpow_natCast]
    have hr_split : r ^ (l + f) = r ^ l * (x ^ f * c ^ f * q ^ f) := by
      rw [pow_add]; dsimp [r]; ring
    rw [hfac, hc_split, hc_2f, hD_split, hr_split, div_pow, mul_pow]
    have hD_pow1 : D ^ (δ / 2 + m + f) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    field_simp [hdesc_ne, hl_ne, hD_pow1, pow_ne_zero l hD.ne']; dsimp [r]; ring
  rw [hshift_eq]
  have hlim : pre * Real.exp (r * c / D) = cirDualityCommonTerm δ γ σ t θ x m f := by
    have hexp : Real.exp (-r) * Real.exp (r * c / D) =
        Real.exp (-(x * c * q * (θ - γ / σ ^ 2) / D)) := by
      rw [← Real.exp_add]; congr 1
      rw [← neg_div, eq_div_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne']; dsimp [D, r]; ring
    dsimp only [pre, cirDualityCommonTerm, c, q, D, r] at hexp ⊢; rw [mul_assoc, hexp]
  exact hlim ▸ (hasSum_pow_div_factorial (r * c / D)).mul_left pre

private lemma hasSum_cirBDTransitionProb_mul_cirDualityFun_eq_commonSum {δ γ σ t θ x : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t) (hθ : γ / σ ^ 2 ≤ θ) (m : ℕ) :
    HasSum (fun n : ℕ ↦ cirBDTransitionProb δ γ σ t θ m n * cirDualityFun δ γ σ x n θ)
      (∑ f ∈ Finset.range (m + 1), cirDualityCommonTerm δ γ σ t θ x m f) := by
  let c : ℝ := cirScaleRate γ σ t; let q : ℝ := Real.exp (-2 * γ * t)
  let D : ℝ := c + θ - γ / σ ^ 2
  let g : ℝ := cirTavareG γ σ θ t; let h : ℝ := cirTavareH γ σ θ t
  have hc : 0 < c := cirScaleRate_pos hγ hσ ht
  have hD : 0 < D := by dsimp [D]; linarith
  have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) hθ
  let term : ℕ → ℕ → ℝ := fun f n ↦
    if f ≤ n then ((m.choose f : ℝ) * g ^ f * (1 - g) ^ (m - f)) *
      (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f) h).real {n - f} *
      cirDualityFun δ γ σ x n θ
    else 0
  have hpoint : (fun n : ℕ ↦ cirBDTransitionProb δ γ σ t θ m n * cirDualityFun δ γ σ x n θ) =
      fun n ↦ ∑ f ∈ Finset.range (m + 1), term f n := by
    ext n; simp only [cirBDTransitionProb_apply, not_le.mpr ht, hθ, ↓reduceIte, Finset.sum_mul]
    exact sum_range_min_eq_sum_range_ite _
  rw [hpoint]; refine hasSum_sum fun f hf ↦ ?_
  have hfm : f ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hf)
  let pre : ℝ := (m.choose f : ℝ) * (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + f)) *
    (γ / σ ^ 2) ^ (-(δ / 2)) * θ ^ (δ / 2 + m) *
    (c ^ (δ / 2 + 2 * (f : ℝ)) * q ^ f * x ^ f / D ^ (δ / 2 + m + f)) *
    Real.exp (-((θ - γ / σ ^ 2) * x))
  let φ : ℕ → ℝ := fun j ↦ ((m.choose f : ℝ) * g ^ f * (1 - g) ^ (m - f)) *
    (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f) h).real {j} *
    cirDualityFun δ γ σ x (j + f) θ
  have hφ_eq : φ = fun j ↦ pre * ((((θ - γ / σ ^ 2) * θ * x / D) ^ j) / (j.factorial : ℝ)) := by
    ext j
    have hr_nn : 0 ≤ δ / 2 + (f : ℝ) := by positivity
    have hr_ne : δ / 2 + (f : ℝ) ≠ 0 := (by positivity : 0 < δ / 2 + (f : ℝ)).ne'
    dsimp only [φ, g, h]
    rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton hr_nn
        (cirTavareH_pos hγ hσ ht hθ) (cirTavareH_le_one hγ hσ ht hθ),
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr_ne,
      one_sub_cirTavareG_eq hγ hσ ht hθ, cirTavareG_eq_cirScaleRate_mul_exp_div hγ hσ ht hθ,
      one_sub_cirTavareH_eq hγ hσ ht hθ, cirTavareH_eq_cirScaleRate_div hγ hσ ht hθ,
      cirDualityFun_apply]
    simp only [show cirScaleRate γ σ t = c from rfl, show Real.exp (-2 * γ * t) = q from rfl,
      show c + θ - γ / σ ^ 2 = D from rfl]
    dsimp [pre]
    rw [Real.div_rpow hc.le hD.le,
      show (j : ℝ) + (δ / 2 + f) = δ / 2 + ((j + f : ℕ) : ℝ) by push_cast; ring]
    have hθ_jf : θ ^ (δ / 2 + ((j + f : ℕ) : ℝ)) = θ ^ (δ / 2 + m) * θ ^ j / θ ^ (m - f) := by
      rw [eq_div_iff (pow_ne_zero (m - f) hθ_pos.ne'), ← Real.rpow_natCast θ j,
        ← Real.rpow_natCast θ (m - f), ← Real.rpow_add hθ_pos, ← Real.rpow_add hθ_pos]
      congr 1; push_cast [Nat.cast_sub hfm]; ring
    have hc_2f : c ^ (δ / 2 + 2 * (f : ℝ)) = c ^ f * c ^ (δ / 2 + f) := by
      rw [← Real.rpow_natCast c f, ← Real.rpow_add hc]; congr 1; ring
    have hD_all : D ^ (δ / 2 + m + f) = D ^ f * D ^ (m - f) * D ^ (δ / 2 + f) := by
      rw [← Real.rpow_natCast D f, ← Real.rpow_natCast D (m - f),
        ← Real.rpow_add hD, ← Real.rpow_add hD]
      congr 1; push_cast [Nat.cast_sub hfm]; ring
    have hgam_jf : Real.Gamma (δ / 2 + ((j + f : ℕ) : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgam_f : Real.Gamma (δ / 2 + f) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hθ_jf, div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, hc_2f, hD_all,
      pow_add x j f]
    field_simp [hgam_jf, hgam_f, hj_ne, pow_ne_zero (m - f) hθ_pos.ne', pow_ne_zero f hD.ne',
      pow_ne_zero (m - f) hD.ne', (Real.rpow_pos_of_pos hD (δ / 2 + f)).ne', pow_ne_zero j hD.ne']
  have hφ_sum : HasSum φ (cirDualityCommonTerm δ γ σ t θ x m f) := by
    rw [hφ_eq]
    have hlim : pre * Real.exp ((θ - γ / σ ^ 2) * θ * x / D) =
        cirDualityCommonTerm δ γ σ t θ x m f := by
      have hexp : Real.exp (-((θ - γ / σ ^ 2) * x)) * Real.exp ((θ - γ / σ ^ 2) * θ * x / D) =
          Real.exp (-(x * c * q * (θ - γ / σ ^ 2) / D)) := by
        rw [← Real.exp_add]; congr 1
        have hDq : D - θ = c * q := by
          dsimp [D, c, q]; linarith [cirScaleRate_sub_mul_exp hγ hσ ht]
        rw [← neg_div, eq_div_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne']
        calc -((θ - γ / σ ^ 2) * x) * D + (θ - γ / σ ^ 2) * θ * x
            = -((θ - γ / σ ^ 2) * x * (D - θ)) := by ring
          _ = -(x * c * q * (θ - γ / σ ^ 2)) := by rw [hDq]; ring
      dsimp only [pre, cirDualityCommonTerm, c, q, D] at hexp ⊢; rw [mul_assoc, hexp]
    exact hlim ▸ (hasSum_pow_div_factorial ((θ - γ / σ ^ 2) * θ * x / D)).mul_left pre
  refine (hasSum_ite_le_sub f hφ_sum).congr_fun fun n ↦ ?_
  dsimp [term, φ]; split_ifs with hfn
  · rw [Nat.sub_add_cancel hfn]
  · rfl

private lemma cirDualityFun_mul_cirTransitionDensity_eq_tsum {δ γ σ t θ x : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hσ : 0 < σ) (hθ : γ / σ ^ 2 ≤ θ) (ht : 0 < t) (hx : 0 ≤ x) (m : ℕ)
    (x' : ℝ) : cirDualityFun δ γ σ x' m θ * cirTransitionDensity δ γ σ t x x' =
      ∑' k : ℕ, (poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
        cirGammaMomentConst δ γ σ θ (cirScaleRate γ σ t) m k *
        gammaPDFReal (δ / 2 + k + m) (cirScaleRate γ σ t + θ - γ / σ ^ 2) x' := by
  have hc : 0 < cirScaleRate γ σ t := cirScaleRate_pos hγ hσ ht
  have hD : 0 < cirScaleRate γ σ t + θ - γ / σ ^ 2 := by linarith
  simp only [cirTransitionDensity_apply, ht, hx, and_self, ↓reduceIte]
  rw [← (summable_cirTransitionTerm hδ hγ hσ ht x x').tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  calc cirDualityFun δ γ σ x' m θ * ((poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
          gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x')
      = (poissonMeasure (cirPoissonParam γ σ t x)).real {k} * (cirDualityFun δ γ σ x' m θ *
          gammaPDFReal (δ / 2 + k) (cirScaleRate γ σ t) x') := by ring
    _ = _ := by rw [cirDualityFun_mul_gammaPDFReal_eq hδ hc hD m k x']; ring

private lemma tsum_lintegral_cirDualityTerm_lt_top {δ γ σ t θ x : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hσ : 0 < σ) (hθ : γ / σ ^ 2 ≤ θ) (ht : 0 < t) (hx : 0 ≤ x) (m : ℕ) :
    (∑' k : ℕ, ∫⁻ x', ‖(poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
      cirGammaMomentConst δ γ σ θ (cirScaleRate γ σ t) m k *
      gammaPDFReal (δ / 2 + k + m) (cirScaleRate γ σ t + θ - γ / σ ^ 2) x'‖ₑ) < ⊤ := by
  let c : ℝ := cirScaleRate γ σ t; let D : ℝ := c + θ - γ / σ ^ 2
  have hc : 0 < c := cirScaleRate_pos hγ hσ ht
  have hD : 0 < D := by dsimp [D]; linarith
  have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) hθ
  let w : ℕ → ℝ := fun k ↦
    (poissonMeasure (cirPoissonParam γ σ t x)).real {k} * cirGammaMomentConst δ γ σ θ c m k
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg ENNReal.toReal_nonneg
    (cirGammaMomentConst_nonneg hδ hγ hσ hθ_pos.le hc.le hD.le m k)
  calc (∑' k : ℕ, ∫⁻ x', ‖w k * gammaPDFReal (δ / 2 + k + m) D x'‖ₑ)
      = ∑' k : ℕ, ENNReal.ofReal (w k) := tsum_congr fun k ↦
          lintegral_mul_gammaPDFReal_eq_ofReal (by positivity) hD (hw_nn k)
    _ = ENNReal.ofReal (∑' k : ℕ, w k) := (ENNReal.ofReal_tsum_of_nonneg (f := w) hw_nn
          (hasSum_cirTransition_moment_eq_commonSum hδ hγ hσ ht hθ hx m).summable).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Integrability of $x' \mapsto h(x', m, \theta) P_t(x' \mid x)$ on $\mathbb{R}$ for $t > 0$,
$x \in \mathrm{cirDomain}$, and $\theta \ge \gamma/\sigma^2$. -/
theorem integrable_cirDualityFun_mul_cirTransitionDensity {δ γ σ t θ x : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hσ : 0 < σ) (hθ : γ / σ ^ 2 ≤ θ) (ht : 0 < t) (hx : x ∈ cirDomain)
    (m : ℕ) :
    Integrable (fun x' ↦ cirDualityFun δ γ σ x' m θ * cirTransitionDensity δ γ σ t x x') := by
  have hx0 : 0 ≤ x := hx
  let c : ℝ := cirScaleRate γ σ t; let D : ℝ := c + θ - γ / σ ^ 2
  have hc : 0 < c := cirScaleRate_pos hγ hσ ht
  have hD : 0 < D := by dsimp [D]; linarith
  have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) hθ
  let F : ℕ → ℝ → ℝ := fun k x' ↦ (poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
    cirGammaMomentConst δ γ σ θ c m k * gammaPDFReal (δ / 2 + k + m) D x'
  have hF_sum : ∀ x', Summable fun k ↦ F k x' := fun x' ↦
    ((summable_cirTransitionTerm hδ hγ hσ ht x x').mul_left
      (cirDualityFun δ γ σ x' m θ)).congr fun k ↦ by
        calc cirDualityFun δ γ σ x' m θ * ((poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
              gammaPDFReal (δ / 2 + k) c x')
            = (poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
                (cirDualityFun δ γ σ x' m θ * gammaPDFReal (δ / 2 + k) c x') := by ring
          _ = F k x' := by
            rw [cirDualityFun_mul_gammaPDFReal_eq hδ hc hD m k x']; dsimp [F, D]; ring
  simp_rw [cirDualityFun_mul_cirTransitionDensity_eq_tsum hδ hγ hσ hθ ht hx0 m]
  exact integrable_tsum_of_nonneg (fun _ ↦ (measurable_gammaPDFReal _ _).const_mul _)
    (fun k x' ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (cirGammaMomentConst_nonneg hδ hγ hσ hθ_pos.le hc.le hD.le m k))
      (gammaPDFReal_nonneg (by positivity) hD x'))
    hF_sum (tsum_lintegral_cirDualityTerm_lt_top hδ hγ hσ hθ ht hx0 m)

/-- Summability of $\sum_{n=0}^\infty p_{m, n}(t; \theta) h(x, n, \theta)$ for $t > 0$ and
$\theta \ge \gamma/\sigma^2$. -/
theorem summable_cirBDTransitionProb_mul_cirDualityFun {δ γ σ t θ x : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hσ : 0 < σ) (hθ : γ / σ ^ 2 ≤ θ) (ht : 0 < t) (m : ℕ) :
    Summable fun n : ℕ ↦ cirBDTransitionProb δ γ σ t θ m n * cirDualityFun δ γ σ x n θ :=
  (hasSum_cirBDTransitionProb_mul_cirDualityFun_eq_commonSum hδ hγ hσ ht hθ m).summable

/-- **CIR Semigroup Expectation Duality**: for $\delta, \gamma, \sigma, t > 0$,
$\theta \ge \gamma/\sigma^2$, $x \in \mathrm{cirDomain}$, and $m \in \mathbb{N}$,
$\int_{\mathbb{R}} h(x', m, \theta) P_t(x' \mid x)\,\mathrm{d}x' =
\sum_{n=0}^\infty p_{m, n}(t; \theta) h(x, n, \theta)$. -/
theorem prop_cir_duality {δ γ σ t θ x : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hθ : γ / σ ^ 2 ≤ θ) (ht : 0 < t) (hx : x ∈ cirDomain) (m : ℕ) :
    ∫ x', cirDualityFun δ γ σ x' m θ * cirTransitionDensity δ γ σ t x x' =
      ∑' n, cirBDTransitionProb δ γ σ t θ m n * cirDualityFun δ γ σ x n θ := by
  have hx0 : 0 ≤ x := hx
  have hD : 0 < cirScaleRate γ σ t + θ - γ / σ ^ 2 := by linarith [cirScaleRate_pos hγ hσ ht]
  simp_rw [cirDualityFun_mul_cirTransitionDensity_eq_tsum hδ hγ hσ hθ ht hx0 m]
  rw [MeasureTheory.integral_tsum]
  · have hint : ∀ k : ℕ, ∫ x', (poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
          cirGammaMomentConst δ γ σ θ (cirScaleRate γ σ t) m k *
          gammaPDFReal (δ / 2 + k + m) (cirScaleRate γ σ t + θ - γ / σ ^ 2) x' =
        (poissonMeasure (cirPoissonParam γ σ t x)).real {k} *
          cirGammaMomentConst δ γ σ θ (cirScaleRate γ σ t) m k := fun k ↦ by
      rw [integral_const_mul, integral_gammaPDFReal_eq_one (by positivity) hD, mul_one]
    simp_rw [hint]
    exact (hasSum_cirTransition_moment_eq_commonSum hδ hγ hσ ht hθ hx0 m).tsum_eq.trans
      (hasSum_cirBDTransitionProb_mul_cirDualityFun_eq_commonSum hδ hγ hσ ht hθ m).tsum_eq.symm
  · exact fun _ ↦ (measurable_const.mul (measurable_gammaPDFReal _ _)).aestronglyMeasurable
  · exact (tsum_lintegral_cirDualityTerm_lt_top hδ hγ hσ hθ ht hx0 m).ne

/-- Admissible rate parameter domain $\Theta_{\mathrm{CIR}} = [\gamma/\sigma^2, \infty)$ for the
CIR dual birth-and-death process, including the stationary prior rate $\gamma/\sigma^2$. -/
abbrev CIRParam (γ σ : ℝ) : Type := {θ : ℝ // γ / σ ^ 2 ≤ θ}

/-- Definitional equality for `CIRParam`. -/
lemma CIRParam_def (γ σ : ℝ) : CIRParam γ σ = {θ : ℝ // γ / σ ^ 2 ≤ θ} := by rfl

/-- Strictly post-prior rate parameter domain $\Theta_{\mathrm{CIR}}^\circ = (\gamma/\sigma^2,
\infty)$ where `cirDualityFun` is uniformly bounded on $[0, \infty)$. -/
abbrev CIRStrictParam (γ σ : ℝ) : Type := {θ : ℝ // γ / σ ^ 2 < θ}

/-- Definitional equality for `CIRStrictParam`. -/
lemma CIRStrictParam_def (γ σ : ℝ) : CIRStrictParam γ σ = {θ : ℝ // γ / σ ^ 2 < θ} := by rfl

/-- Canonical inclusion of `CIRStrictParam γ σ` into `CIRParam γ σ`. -/
def CIRStrictParam.toCIRParam {γ σ : ℝ} (θ : CIRStrictParam γ σ) : CIRParam γ σ := ⟨θ.1, θ.2.le⟩

/-- Underlying real rate of `CIRStrictParam.toCIRParam`. -/
@[simp, grind =] lemma CIRStrictParam.coe_toCIRParam {γ σ : ℝ} (θ : CIRStrictParam γ σ) :
    (θ.toCIRParam : ℝ) = θ.1 := by rfl

/-- Discrete-dual process verification (`IsDiscreteDualProcess`) on `CIRParam`: the linear B&D
process with immigration and constant parameter flow $\Theta_t(\theta) = \theta$ is dual to the
CIR diffusion for all $\delta, \gamma, \sigma > 0$. -/
theorem cir_isDiscreteDualProcess {δ γ σ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ) :
    IsDiscreteDualProcess volume cirDomain (cirTransitionDensity δ γ σ)
      (fun x m (θ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1) (fun _ θ ↦ θ)
      (fun t θ m n ↦ cirBDTransitionProb δ γ σ t θ.1 m n) where
  nonneg_pDual _ ht θ m n := cirBDTransitionProb_nonneg hγ hσ ht θ.2 m n
  summable_pDual _ ht θ m := summable_cirBDTransitionProb hδ hγ hσ ht θ.2 m
  tsum_pDual _ ht θ m := tsum_cirBDTransitionProb hδ hγ hσ ht θ.2 m
  integrable_h_mul_trans _ ht _ hx m θ :=
    integrable_cirDualityFun_mul_cirTransitionDensity hδ hγ hσ θ.2 ht hx m
  summable_pDual_mul_h _ ht _ _ m θ :=
    summable_cirBDTransitionProb_mul_cirDualityFun hδ hγ hσ θ.2 ht m
  duality_identity _ ht _ hx m θ := prop_cir_duality hδ hγ hσ θ.2 ht hx m

/-- Discrete-dual process verification (`IsDiscreteDualProcess`) on `CIRStrictParam`: restriction
of `cir_isDiscreteDualProcess` to strictly post-prior parameters $\theta > \gamma/\sigma^2$. -/
theorem cir_isDiscreteDualProcess_strict {δ γ σ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ) :
    IsDiscreteDualProcess volume cirDomain (cirTransitionDensity δ γ σ)
      (fun x m (θ : CIRStrictParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1) (fun _ θ ↦ θ)
      (fun t θ m n ↦ cirBDTransitionProb δ γ σ t θ.1 m n) where
  nonneg_pDual _ ht θ m n := cirBDTransitionProb_nonneg hγ hσ ht θ.2.le m n
  summable_pDual _ ht θ m := summable_cirBDTransitionProb hδ hγ hσ ht θ.2.le m
  tsum_pDual _ ht θ m := tsum_cirBDTransitionProb hδ hγ hσ ht θ.2.le m
  integrable_h_mul_trans _ ht _ hx m θ :=
    integrable_cirDualityFun_mul_cirTransitionDensity hδ hγ hσ θ.2.le ht hx m
  summable_pDual_mul_h _ ht _ _ m θ :=
    summable_cirBDTransitionProb_mul_cirDualityFun hδ hγ hσ θ.2.le ht m
  duality_identity _ ht _ hx m θ := prop_cir_duality hδ hγ hσ θ.2.le ht hx m

end CIRSemigroupDuality

end Papers.arxiv_2310_00599

end
