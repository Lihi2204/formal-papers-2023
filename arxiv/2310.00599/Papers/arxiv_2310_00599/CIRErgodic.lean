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

public import Papers.arxiv_2310_00599.CIRTransition

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Cox–Ingersoll–Ross Embedded Jump Chain, Stationary Ergodicity, and Pure-Death Dual

Formalization of the Cox–Ingersoll–Ross (CIR) dual birth-and-death embedded jump chain and
sample-mean reversion equivalences, Negative Binomial stationary ergodic limit, detailed balance,
and ergodic mean, together with the Papaspiliopoulos–Ruggiero (2014) pure-death CIR dual Riccati
ODE, Binomial duality, and $L^1$ ergodic convergence to the Gamma prior under standard Lean axioms,
from Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate
filtering via discrete dual processes* (`arXiv:2310.00599`, Sections 4 and 6).

## Main declarations

* `cirEmbeddedUpProb`, `cirEmbeddedDownProb`, `cirEmbeddedUpProb_eq_birth_div_total`,
  `cirEmbeddedUpProb_lt_downProb_iff`, `cirEmbeddedDownProb_lt_upProb_iff`,
  `cirEmbeddedUpProb_eq_downProb_iff`: embedded jump-chain probabilities of the CIR B&D dual and
  sample-mean reversion characterizations toward $\alpha/\beta$.
* `tendsto_cirBDTransitionProb_atTop`, `cir_stationary_detailed_balance`, `cir_stationary_mean`,
  `cir_stationary_sampleMean`: long-time convergence of `cirBDTransitionProb` to
  $\mathrm{NBin}(\delta/2, (\gamma/\sigma^2)/(\gamma/\sigma^2 + k))$, detailed balance, and
  ergodic mean $k\alpha/\beta$.
* `cirPR14ThetaFlow`, `cirPR14ThetaFlow_bounds`, `cirPR14ThetaFlow_zero`,
  `hasDerivAt_cirPR14ThetaFlow`, `tendsto_cirPR14ThetaFlow_atTop`, `cirPR14TransitionProb`,
  `cir_pr14_duality`, `cir_pr14_isDiscreteDualProcess`, `cir_propOp_gammaPDFReal_eq_pr14_sum`,
  `tendsto_l1_propOp_gammaPDFReal_cirPriorDensity`: PR14 pure-death CIR dual parameter flow ODE,
  Binomial expectation duality, `IsDiscreteDualProcess`, finite Gamma-mixture propagation, and
  strong $L^1$ ergodic convergence $\psi_t(\mathrm{Ga}(\delta/2 + m, \theta)) \to \pi$.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Sections 4 and 6):
  - L692–730 (embedded chain, mean reversion, and Negative Binomial stationary limit):
    `cirEmbeddedUpProb`, `cirEmbeddedDownProb`, `cirEmbeddedDownProb_eq_div`,
    `cirEmbeddedUpProb_eq_birth_div_total`, `cirEmbeddedUpProb_lt_downProb_iff`,
    `cirEmbeddedDownProb_lt_upProb_iff`, `cirEmbeddedUpProb_eq_downProb_iff`,
    `tendsto_cirBDTransitionProb_atTop`, `cir_stationary_detailed_balance`, `cir_stationary_mean`,
    `cir_stationary_sampleMean`.
  - L731–733 and L1028–1035 (PR14 pure-death dual ODE, Binomial transitions, and ergodic
    forgetting): `cirPR14ThetaFlow`, `cirPR14ThetaFlow_bounds`, `cirPR14ThetaFlow_zero`,
    `hasDerivAt_cirPR14ThetaFlow`, `tendsto_cirPR14ThetaFlow_atTop`, `cirPR14TransitionProb`,
    `cir_pr14_duality`, `cir_pr14_isDiscreteDualProcess`, `cir_propOp_gammaPDFReal_eq_pr14_sum`,
    `tendsto_l1_propOp_gammaPDFReal_cirPriorDensity`.

## Formalization Notes

None in this module (the standing rate condition $\theta \ge \gamma/\sigma^2$ from
`CIRTransition` is preserved by `cirPR14ThetaFlow`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2310_00599

private lemma gammaPDFReal_of_neg' {a r x : ℝ} (hx : x < 0) :
    gammaPDFReal a r x = 0 := by
  simp only [gammaPDFReal, not_le.mpr hx, ↓reduceIte]

private lemma integral_gammaPDFReal_eq_one' {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have heq := TauCeti.Probability.integral_gammaMeasure_eq ha hr (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at heq
  exact heq.symm

/-! ### Embedded jump chain, mean reversion, and stationary Negative Binomial limit -/

section CIREmbeddedAndErgodic

/-- Upward jump probability $p_{m, m+1} = \frac{k(\alpha + m)}{k(\alpha + m) + m(\beta + k)}$ of
the embedded Markov chain of the CIR birth-and-death dual. -/
def cirEmbeddedUpProb (α β k : ℝ) (m : ℕ) : ℝ :=
  (k * (α + m)) / (k * (α + m) + m * (β + k))

/-- Definitional equality for `cirEmbeddedUpProb`. -/
lemma cirEmbeddedUpProb_def (α β k : ℝ) : cirEmbeddedUpProb α β k =
    fun (m : ℕ) ↦ (k * (α + m)) / (k * (α + m) + m * (β + k)) := by rfl

/-- Pointwise evaluation of `cirEmbeddedUpProb`. -/
@[simp, grind =] lemma cirEmbeddedUpProb_apply (α β k : ℝ) (m : ℕ) :
    cirEmbeddedUpProb α β k m = (k * (α + m)) / (k * (α + m) + m * (β + k)) := by rfl

/-- Downward jump probability $p_{m, m-1} = 1 - p_{m, m+1}$ of the embedded Markov chain of the
CIR birth-and-death dual. -/
def cirEmbeddedDownProb (α β k : ℝ) (m : ℕ) : ℝ := 1 - cirEmbeddedUpProb α β k m

/-- Definitional equality for `cirEmbeddedDownProb`. -/
lemma cirEmbeddedDownProb_def (α β k : ℝ) :
    cirEmbeddedDownProb α β k = fun (m : ℕ) ↦ 1 - cirEmbeddedUpProb α β k m := by rfl

/-- Pointwise evaluation of `cirEmbeddedDownProb`. -/
@[simp, grind =] lemma cirEmbeddedDownProb_apply (α β k : ℝ) (m : ℕ) :
    cirEmbeddedDownProb α β k m = 1 - cirEmbeddedUpProb α β k m := by rfl

/-- Explicit rational form $p_{m, m-1} = \frac{m(\beta + k)}{k(\alpha + m) + m(\beta + k)}$ for
$\alpha, k > 0$ and $\beta \ge 0$. -/
lemma cirEmbeddedDownProb_eq_div {α β k : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hk : 0 < k) (m : ℕ) :
    cirEmbeddedDownProb α β k m = (m * (β + k)) / (k * (α + m) + m * (β + k)) := by
  have hD : 0 < k * (α + m) + m * (β + k) := by positivity
  rw [cirEmbeddedDownProb_apply, cirEmbeddedUpProb_apply, ← div_self hD.ne', ← sub_div]
  congr 1; ring

/-- Identification of `cirEmbeddedUpProb` and `cirEmbeddedDownProb` with the normalized jump rates
$\lambda_m / (\lambda_m + \mu_m)$ and $\mu_m / (\lambda_m + \mu_m)$ under the canonical scaling
$\delta = 2\alpha$, $\gamma = \beta/2$, $\sigma = \sqrt{1/2}$, $\theta = \beta + k$. -/
theorem cirEmbeddedUpProb_eq_birth_div_total {α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (m : ℕ) :
    cirEmbeddedUpProb α β k m =
      cirBirthRate (2 * α) (β / 2) (Real.sqrt (1 / 2)) (β + k) m /
        (cirBirthRate (2 * α) (β / 2) (Real.sqrt (1 / 2)) (β + k) m +
          cirDeathRate (Real.sqrt (1 / 2)) (β + k) m) ∧
    cirEmbeddedDownProb α β k m =
      cirDeathRate (Real.sqrt (1 / 2)) (β + k) m /
        (cirBirthRate (2 * α) (β / 2) (Real.sqrt (1 / 2)) (β + k) m +
          cirDeathRate (Real.sqrt (1 / 2)) (β + k) m) := by
  have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hb : cirBirthRate (2 * α) (β / 2) (Real.sqrt (1 / 2)) (β + k) m = k * (α + m) := by
    rw [cirBirthRate_apply, hsq]; ring
  have hd : cirDeathRate (Real.sqrt (1 / 2)) (β + k) m = m * (β + k) := by
    rw [cirDeathRate_apply, hsq]; ring
  rw [hb, hd, cirEmbeddedUpProb_apply, cirEmbeddedDownProb_eq_div hα hβ.le hk]
  exact ⟨rfl, rfl⟩

/-- Mean-reversion downward drift characterization: $p_{m, m+1} < p_{m, m-1}$ holds if and only if
the empirical sample mean $m / k$ exceeds the prior mean $\alpha / \beta$. -/
theorem cirEmbeddedUpProb_lt_downProb_iff {α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (m : ℕ) :
    cirEmbeddedUpProb α β k m < cirEmbeddedDownProb α β k m ↔ α / β < (m : ℝ) / k := by
  have hD : 0 < k * (α + m) + m * (β + k) := by positivity
  rw [cirEmbeddedUpProb_apply, cirEmbeddedDownProb_eq_div hα hβ.le hk,
    div_lt_div_iff_of_pos_right hD, div_lt_div_iff₀ hβ hk]
  constructor <;> intro h <;> linarith

/-- Mean-reversion upward drift characterization: $p_{m, m-1} < p_{m, m+1}$ holds if and only if
the empirical sample mean $m / k$ lies below the prior mean $\alpha / \beta$. -/
theorem cirEmbeddedDownProb_lt_upProb_iff {α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (m : ℕ) :
    cirEmbeddedDownProb α β k m < cirEmbeddedUpProb α β k m ↔ (m : ℝ) / k < α / β := by
  have hD : 0 < k * (α + m) + m * (β + k) := by positivity
  rw [cirEmbeddedUpProb_apply, cirEmbeddedDownProb_eq_div hα hβ.le hk,
    div_lt_div_iff_of_pos_right hD, div_lt_div_iff₀ hk hβ]
  constructor <;> intro h <;> linarith

/-- Mean-reversion equilibrium characterization: $p_{m, m+1} = p_{m, m-1}$ holds if and only if
the empirical sample mean $m / k$ equals the prior mean $\alpha / \beta$. -/
theorem cirEmbeddedUpProb_eq_downProb_iff {α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (m : ℕ) :
    cirEmbeddedUpProb α β k m = cirEmbeddedDownProb α β k m ↔ (m : ℝ) / k = α / β := by
  have hD : 0 < k * (α + m) + m * (β + k) := by positivity
  rw [cirEmbeddedUpProb_apply, cirEmbeddedDownProb_eq_div hα hβ.le hk,
    div_eq_div_iff hD.ne' hD.ne', div_eq_div_iff hk.ne' hβ.ne']
  constructor <;> intro h
  · have hsub : (m * (β + k) - k * (α + m)) = 0 := by nlinarith
    linarith
  · nlinarith

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_exp_neg_two_mul_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-2 * γ * t)) atTop (nhds 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ -(2 * γ * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id)
  exact (Real.tendsto_exp_atBot.comp hlin).congr fun t ↦ congrArg Real.exp (by ring)

private lemma tendsto_cirScaleRate_atTop {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    Tendsto (fun t ↦ cirScaleRate γ σ t) atTop (nhds (γ / σ ^ 2)) := by
  have hden : Tendsto (fun t ↦ σ ^ 2 * (1 - Real.exp (-2 * γ * t))) atTop (nhds (σ ^ 2)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_exp_neg_two_mul_atTop hγ)
    have h2 := (tendsto_const_nhds (x := σ ^ 2)).mul h1
    rwa [sub_zero, mul_one] at h2
  simp_rw [cirScaleRate_apply]
  exact (tendsto_const_nhds (x := γ)).div hden (pow_pos hσ 2).ne'

private lemma tendsto_cirTavareG_atTop {γ σ θ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hθ : γ / σ ^ 2 ≤ θ) : Tendsto (fun t ↦ cirTavareG γ σ θ t) atTop (nhds 0) := by
  have hβ : 0 < γ / σ ^ 2 := div_pos hγ (pow_pos hσ 2)
  have hlim_D : γ / σ ^ 2 + θ - γ / σ ^ 2 ≠ 0 := by linarith
  have hnum : Tendsto (fun t ↦ cirScaleRate γ σ t * Real.exp (-2 * γ * t)) atTop (nhds 0) := by
    have h := (tendsto_cirScaleRate_atTop hγ hσ).mul (tendsto_exp_neg_two_mul_atTop hγ)
    rwa [mul_zero] at h
  have hden : Tendsto (fun t ↦ cirScaleRate γ σ t + θ - γ / σ ^ 2) atTop
      (nhds (γ / σ ^ 2 + θ - γ / σ ^ 2)) :=
    ((tendsto_cirScaleRate_atTop hγ hσ).add (tendsto_const_nhds (x := θ))).sub
      (tendsto_const_nhds (x := γ / σ ^ 2))
  have hquot := hnum.div hden hlim_D
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (cirTavareG_eq_cirScaleRate_mul_exp_div hγ hσ ht hθ).symm

private lemma tendsto_cirTavareH_atTop {γ σ k : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hk : 0 ≤ k) :
    Tendsto (fun t ↦ cirTavareH γ σ (γ / σ ^ 2 + k) t) atTop
      (nhds ((γ / σ ^ 2) / (γ / σ ^ 2 + k))) := by
  have hβ : 0 < γ / σ ^ 2 := div_pos hγ (pow_pos hσ 2)
  have hθ : γ / σ ^ 2 ≤ γ / σ ^ 2 + k := by linarith
  have hden : Tendsto (fun t ↦ cirScaleRate γ σ t + (γ / σ ^ 2 + k) - γ / σ ^ 2) atTop
      (nhds (γ / σ ^ 2 + k)) := by
    have h := ((tendsto_cirScaleRate_atTop hγ hσ).add
      (tendsto_const_nhds (x := γ / σ ^ 2 + k))).sub (tendsto_const_nhds (x := γ / σ ^ 2))
    rwa [show γ / σ ^ 2 + (γ / σ ^ 2 + k) - γ / σ ^ 2 = γ / σ ^ 2 + k by ring] at h
  have hquot := (tendsto_cirScaleRate_atTop hγ hσ).div hden (by linarith)
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (cirTavareH_eq_cirScaleRate_div hγ hσ ht hθ).symm

/-- Ergodic convergence of the CIR dual transition probabilities: as $t \to \infty$,
$p_{m, n}(t; \gamma/\sigma^2 + k) \to \mathrm{NBin}(n; \delta/2,
(\gamma/\sigma^2) / (\gamma/\sigma^2 + k))$ from every initial count $m \in \mathbb{N}$. -/
theorem tendsto_cirBDTransitionProb_atTop {δ γ σ k : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (hk : 0 < k) (m n : ℕ) :
    Tendsto (fun t ↦ cirBDTransitionProb δ γ σ t (γ / σ ^ 2 + k) m n) atTop
      (nhds ((TauCeti.Probability.negativeBinomialMeasure
        (δ / 2) ((γ / σ ^ 2) / (γ / σ ^ 2 + k))).real {n})) := by
  let β : ℝ := γ / σ ^ 2
  let θ : ℝ := β + k
  let p : ℝ := β / (β + k)
  have hβ : 0 < β := div_pos hγ (pow_pos hσ 2)
  have hθ : β ≤ θ := by dsimp [θ]; linarith
  have hp_pos : 0 < p := div_pos hβ (by linarith)
  have hp_lt : p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hg_lim : Tendsto (fun t ↦ cirTavareG γ σ θ t) atTop (nhds 0) :=
    tendsto_cirTavareG_atTop hγ hσ hθ
  have hh_lim : Tendsto (fun t ↦ cirTavareH γ σ θ t) atTop (nhds p) :=
    tendsto_cirTavareH_atTop hγ hσ hk.le
  let summand : ℕ → ℝ → ℝ := fun f t ↦
    ((m.choose f : ℝ) * cirTavareG γ σ θ t ^ f * (1 - cirTavareG γ σ θ t) ^ (m - f)) *
      (Gamma ((n - f : ℕ) + (δ / 2 + f)) / (((n - f).factorial : ℝ) * Gamma (δ / 2 + f)) *
        cirTavareH γ σ θ t ^ (δ / 2 + f) * (1 - cirTavareH γ σ θ t) ^ (n - f))
  let limTerm : ℕ → ℝ := fun f ↦
    if f = 0 then (TauCeti.Probability.negativeBinomialMeasure (δ / 2) p).real {n} else 0
  have hterm_lim : ∀ f ∈ Finset.range (min m n + 1),
      Tendsto (summand f) atTop (nhds (limTerm f)) := fun f _ ↦ by
    have hnb_lim : Tendsto (fun t ↦
        Gamma ((n - f : ℕ) + (δ / 2 + f)) / (((n - f).factorial : ℝ) * Gamma (δ / 2 + f)) *
          cirTavareH γ σ θ t ^ (δ / 2 + f) * (1 - cirTavareH γ σ θ t) ^ (n - f))
        atTop (nhds (Gamma ((n - f : ℕ) + (δ / 2 + f)) /
          (((n - f).factorial : ℝ) * Gamma (δ / 2 + f)) *
          p ^ (δ / 2 + f) * (1 - p) ^ (n - f))) :=
      (((tendsto_const_nhds.mul (hh_lim.rpow_const (Or.inl hp_pos.ne'))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hh_lim).pow (n - f))))
    rcases Nat.eq_zero_or_pos f with rfl | hf_pos
    · have hbin0 : Tendsto (fun t ↦ (m.choose 0 : ℝ) * cirTavareG γ σ θ t ^ 0 *
          (1 - cirTavareG γ σ θ t) ^ (m - 0)) atTop (nhds 1) := by
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hg_lim).pow m
        rw [sub_zero, one_pow] at h1
        exact h1.congr fun t ↦ by simp
      have hnb0_eq : (TauCeti.Probability.negativeBinomialMeasure (δ / 2) p).real {n} =
          Gamma ((n - 0 : ℕ) + (δ / 2 + (0 : ℕ))) /
            (((n - 0).factorial : ℝ) * Gamma (δ / 2 + (0 : ℕ))) *
            p ^ (δ / 2 + (0 : ℕ)) * (1 - p) ^ (n - 0) := by
        rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton
          (half_pos hδ).le hp_pos hp_lt.le,
          TauCeti.Probability.negativeBinomialWeightReal_eq_gamma (half_pos hδ).ne',
          Real.rpow_eq_pow]
        simp
      have hmul := hbin0.mul hnb_lim
      rwa [one_mul, ← hnb0_eq] at hmul
    · have hbin_f : Tendsto (fun t ↦ (m.choose f : ℝ) * cirTavareG γ σ θ t ^ f *
          (1 - cirTavareG γ σ θ t) ^ (m - f)) atTop (nhds 0) := by
        have hpow0 := hg_lim.pow f
        rw [zero_pow hf_pos.ne'] at hpow0
        have h := ((tendsto_const_nhds (x := (m.choose f : ℝ))).mul hpow0).mul
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hg_lim).pow (m - f))
        rwa [mul_zero, zero_mul] at h
      have hmul := hbin_f.mul hnb_lim
      rw [zero_mul] at hmul
      simpa only [limTerm, hf_pos.ne', ↓reduceIte] using hmul
  have hsum_lim : Tendsto (fun t ↦ ∑ f ∈ Finset.range (min m n + 1), summand f t) atTop
      (nhds ((TauCeti.Probability.negativeBinomialMeasure (δ / 2) p).real {n})) := by
    have hsum_eq : ∑ f ∈ Finset.range (min m n + 1), limTerm f =
        (TauCeti.Probability.negativeBinomialMeasure (δ / 2) p).real {n} := by simp [limTerm]
    exact hsum_eq ▸ tendsto_finset_sum_atTop _ hterm_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [summand, θ, β] at hθ ⊢
  simp only [cirBDTransitionProb_apply, not_le.mpr ht, hθ, ↓reduceIte]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  congr 1
  rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton (by positivity)
      (cirTavareH_pos hγ hσ ht hθ) (cirTavareH_le_one hγ hσ ht hθ),
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma
      (by positivity : 0 < δ / 2 + (f : ℝ)).ne',
    Real.rpow_eq_pow]

/-- Detailed balance of the stationary Negative Binomial distribution
$\mathrm{NBin}(\delta/2, (\gamma/\sigma^2)/(\gamma/\sigma^2 + k))$ with respect to `cirBirthRate`
and `cirDeathRate` at $\theta = \gamma/\sigma^2 + k$. -/
theorem cir_stationary_detailed_balance {δ γ σ k : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hk : 0 < k) (m : ℕ) :
    (TauCeti.Probability.negativeBinomialMeasure
        (δ / 2) ((γ / σ ^ 2) / (γ / σ ^ 2 + k))).real {m} *
      cirBirthRate δ γ σ (γ / σ ^ 2 + k) m =
    (TauCeti.Probability.negativeBinomialMeasure
        (δ / 2) ((γ / σ ^ 2) / (γ / σ ^ 2 + k))).real {m + 1} *
      cirDeathRate σ (γ / σ ^ 2 + k) (m + 1) := by
  let α : ℝ := δ / 2
  let β : ℝ := γ / σ ^ 2
  let p : ℝ := β / (β + k)
  have hα : 0 < α := half_pos hδ
  have hβ : 0 < β := div_pos hγ (pow_pos hσ 2)
  have hβk : 0 < β + k := by linarith
  have hp_pos : 0 < p := div_pos hβ hβk
  have hp_lt : p < 1 := (div_lt_one hβk).mpr (by linarith)
  rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton hα.le hp_pos hp_lt.le,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton hα.le hp_pos hp_lt.le,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hα.ne',
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hα.ne',
    Real.rpow_eq_pow, cirBirthRate_apply, cirDeathRate_apply]
  change (Gamma ((m : ℝ) + α) / ((m.factorial : ℝ) * Gamma α) * p ^ α * (1 - p) ^ m) *
      (2 * σ ^ 2 * (α + m) * (β + k - β)) =
    (Gamma (((m + 1 : ℕ) : ℝ) + α) / (((m + 1).factorial : ℝ) * Gamma α) *
      p ^ α * (1 - p) ^ (m + 1)) * (2 * σ ^ 2 * (β + k) * ((m + 1 : ℕ) : ℝ))
  have h1p : 1 - p = k / (β + k) := by dsimp [p]; field_simp [hβk.ne']; ring
  have hma_pos : 0 < (m : ℝ) + α := by positivity
  have hgam_succ : Gamma (((m + 1 : ℕ) : ℝ) + α) = ((m : ℝ) + α) * Gamma ((m : ℝ) + α) := by
    rw [show ((m + 1 : ℕ) : ℝ) + α = ((m : ℝ) + α) + 1 by push_cast; ring,
      Real.Gamma_add_one hma_pos.ne']
  have hfac_succ : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hgam_ne : Gamma α ≠ 0 := (Gamma_pos_of_pos hα).ne'
  rw [hgam_succ, hfac_succ, pow_succ (1 - p) m, h1p]
  field_simp [hm1_ne, hmfac_ne, hgam_ne, hβk.ne']; ring

/-- Ergodic mean $\mathbb{E}[\mathrm{NBin}(\alpha, \beta / (\beta + k))] = k\alpha / \beta$ of the
CIR stationary Negative Binomial dual distribution. -/
theorem cir_stationary_mean {α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) :
    (∫ m : ℕ, (m : ℝ) ∂TauCeti.Probability.negativeBinomialMeasure α (β / (β + k))) =
      k * α / β := by
  have hβk : 0 < β + k := by linarith
  have hp0 : 0 < β / (β + k) := div_pos hβ hβk
  have hp1 : β / (β + k) ≤ 1 := (div_lt_one hβk).mpr (by linarith) |>.le
  have hmap := integral_map (μ := TauCeti.Probability.negativeBinomialMeasure α (β / (β + k)))
    (φ := (Nat.cast : ℕ → ℝ)) Measurable.of_discrete.aemeasurable
    (f := (id : ℝ → ℝ)) aestronglyMeasurable_id
  dsimp only [id] at hmap
  rw [← hmap, TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hα.le hp0 hp1]
  field_simp [hβ.ne', hβk.ne']; ring

/-- Ergodic sample-mean identity $\mathbb{E}[M / k] = \alpha / \beta$ under
$M \sim \mathrm{NBin}(\alpha, \beta / (\beta + k))$, matching the stationary CIR prior mean. -/
theorem cir_stationary_sampleMean {α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) :
    (∫ m : ℕ, (m : ℝ) / k ∂TauCeti.Probability.negativeBinomialMeasure α (β / (β + k))) =
      α / β := by
  simp_rw [show ∀ m : ℕ, (m : ℝ) / k = (m : ℝ) * k⁻¹ from fun m ↦ div_eq_mul_inv (m : ℝ) k]
  rw [integral_mul_const, cir_stationary_mean hα hβ hk]
  field_simp [hβ.ne', hk.ne']

end CIREmbeddedAndErgodic

/-! ### PR14 pure-death CIR dual Riccati ODE, Binomial duality, and $L^1$ ergodic convergence -/

section CIRPR14PureDeath

/-- Deterministic rate parameter trajectory
$\Theta_t(\theta) = \frac{(\gamma/\sigma^2)\theta}{\theta - (\theta - \gamma/\sigma^2)
e^{-2\gamma t}}$ of the Papaspiliopoulos–Ruggiero (2014) pure-death CIR dual. -/
def cirPR14ThetaFlow (γ σ t θ : ℝ) : ℝ :=
  ((γ / σ ^ 2) * θ) / (θ - (θ - γ / σ ^ 2) * Real.exp (-2 * γ * t))

/-- Definitional equality for `cirPR14ThetaFlow`. -/
lemma cirPR14ThetaFlow_def (γ σ : ℝ) : cirPR14ThetaFlow γ σ = fun t θ ↦
    ((γ / σ ^ 2) * θ) / (θ - (θ - γ / σ ^ 2) * Real.exp (-2 * γ * t)) := by rfl

/-- Pointwise evaluation of `cirPR14ThetaFlow`. -/
@[simp, grind =] lemma cirPR14ThetaFlow_apply (γ σ t θ : ℝ) :
    cirPR14ThetaFlow γ σ t θ =
      ((γ / σ ^ 2) * θ) / (θ - (θ - γ / σ ^ 2) * Real.exp (-2 * γ * t)) := by rfl

private lemma cirPR14Denom_bounds {γ σ t θ : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) (hθ : γ / σ ^ 2 ≤ θ) :
    γ / σ ^ 2 ≤ θ - (θ - γ / σ ^ 2) * Real.exp (-2 * γ * t) ∧
      θ - (θ - γ / σ ^ 2) * Real.exp (-2 * γ * t) ≤ θ := by
  have hq0 : 0 < Real.exp (-2 * γ * t) := Real.exp_pos _
  have hq1 : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsub : 0 ≤ θ - γ / σ ^ 2 := sub_nonneg.mpr hθ
  constructor
  · have : (θ - γ / σ ^ 2) * Real.exp (-2 * γ * t) ≤ (θ - γ / σ ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hq1 hsub
    linarith
  · have : 0 ≤ (θ - γ / σ ^ 2) * Real.exp (-2 * γ * t) := mul_nonneg hsub hq0.le
    linarith

/-- Range bounds $\gamma/\sigma^2 \le \Theta_t(\theta) \le \theta$ for all $t \ge 0$ and
$\theta \ge \gamma/\sigma^2$. -/
lemma cirPR14ThetaFlow_bounds {γ σ t θ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hθ : γ / σ ^ 2 ≤ θ) :
    γ / σ ^ 2 ≤ cirPR14ThetaFlow γ σ t θ ∧ cirPR14ThetaFlow γ σ t θ ≤ θ := by
  have hβ : 0 < γ / σ ^ 2 := div_pos hγ (pow_pos hσ 2)
  obtain ⟨hd_lo, hd_hi⟩ := cirPR14Denom_bounds hγ ht hθ
  have hd_pos : 0 < θ - (θ - γ / σ ^ 2) * Real.exp (-2 * γ * t) := lt_of_lt_of_le hβ hd_lo
  rw [cirPR14ThetaFlow_apply]
  exact ⟨(le_div_iff₀ hd_pos).mpr (mul_le_mul_of_nonneg_left hd_hi hβ.le),
    (div_le_iff₀ hd_pos).mpr (by nlinarith)⟩

/-- Initial condition $\Theta_0(\theta) = \theta$ for $\gamma, \sigma > 0$. -/
theorem cirPR14ThetaFlow_zero {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (θ : ℝ) :
    cirPR14ThetaFlow γ σ 0 θ = θ := by
  have hβ : γ / σ ^ 2 ≠ 0 := (div_pos hγ (pow_pos hσ 2)).ne'
  rw [cirPR14ThetaFlow_apply]; simp [mul_div_cancel_left₀ θ hβ]

/-- Logistic Riccati ODE $\frac{\mathrm{d}}{\mathrm{d}t} \Theta_t(\theta) =
-2\sigma^2 \Theta_t(\theta)\bigl(\Theta_t(\theta) - \gamma/\sigma^2\bigr)$ satisfied by
`cirPR14ThetaFlow` for all $t \ge 0$ and $\theta \ge \gamma/\sigma^2$. -/
theorem hasDerivAt_cirPR14ThetaFlow {γ σ t θ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hθ : γ / σ ^ 2 ≤ θ) :
    HasDerivAt (fun s ↦ cirPR14ThetaFlow γ σ s θ)
      (-2 * σ ^ 2 * cirPR14ThetaFlow γ σ t θ * (cirPR14ThetaFlow γ σ t θ - γ / σ ^ 2)) t := by
  let β : ℝ := γ / σ ^ 2
  have hβ : 0 < β := div_pos hγ (pow_pos hσ 2)
  obtain ⟨hd_lo, _⟩ := cirPR14Denom_bounds hγ ht hθ
  have hd_ne : θ - (θ - β) * Real.exp (-2 * γ * t) ≠ 0 := (lt_of_lt_of_le hβ hd_lo).ne'
  have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * γ * s))
      ((-2 * γ) * Real.exp (-2 * γ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 * γ)).exp
  have hden : HasDerivAt (fun s ↦ θ - (θ - β) * Real.exp (-2 * γ * s))
      (2 * γ * (θ - β) * Real.exp (-2 * γ * t)) t :=
    ((hasDerivAt_const t θ).fun_sub (hexp.const_mul (θ - β))).congr_deriv (by ring)
  have hquot : HasDerivAt (fun s ↦ cirPR14ThetaFlow γ σ s θ)
      ((β * θ) * (-(2 * γ * (θ - β) * Real.exp (-2 * γ * t)) /
        (θ - (θ - β) * Real.exp (-2 * γ * t)) ^ 2)) t := by
    have hinv := (hden.inv hd_ne).const_mul (β * θ)
    exact hinv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only; rw [cirPR14ThetaFlow_apply]; dsimp [β]; rw [div_eq_mul_inv])
  refine hquot.congr_deriv ?_
  rw [cirPR14ThetaFlow_apply]
  have hσ2 : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
  set E : ℝ := Real.exp (-2 * γ * t)
  set D : ℝ := θ - (θ - γ / σ ^ 2) * E
  have hD_ne : D ≠ 0 := hd_ne
  dsimp [β]
  change (γ / σ ^ 2 * θ) * (-(2 * γ * (θ - γ / σ ^ 2) * E) / D ^ 2) =
    -2 * σ ^ 2 * ((γ / σ ^ 2 * θ) / D) * ((γ / σ ^ 2 * θ) / D - γ / σ ^ 2)
  have hdiff : γ / σ ^ 2 * θ - D * (γ / σ ^ 2) = γ / σ ^ 2 * (θ - γ / σ ^ 2) * E := by
    dsimp [D]; ring
  calc (γ / σ ^ 2 * θ) * (-(2 * γ * (θ - γ / σ ^ 2) * E) / D ^ 2)
      = -2 * σ ^ 2 * (γ / σ ^ 2 * θ) * (γ / σ ^ 2 * (θ - γ / σ ^ 2) * E) / D ^ 2 := by
          field_simp [hσ2]
    _ = -2 * σ ^ 2 * (γ / σ ^ 2 * θ) * (γ / σ ^ 2 * θ - D * (γ / σ ^ 2)) / D ^ 2 := by
          rw [hdiff]
    _ = -2 * σ ^ 2 * ((γ / σ ^ 2 * θ) / D) * ((γ / σ ^ 2 * θ) / D - γ / σ ^ 2) := by
          field_simp [hD_ne, hσ2]

/-- Long-time convergence $\Theta_t(\theta) \to \gamma/\sigma^2$ as $t \to \infty$ for all
$\gamma, \sigma > 0$ and $\theta > 0$. -/
theorem tendsto_cirPR14ThetaFlow_atTop {γ σ θ : ℝ} (hγ : 0 < γ) (_hσ : 0 < σ) (hθ : 0 < θ) :
    Tendsto (fun t ↦ cirPR14ThetaFlow γ σ t θ) atTop (nhds (γ / σ ^ 2)) := by
  have hden : Tendsto (fun t ↦ θ - (θ - γ / σ ^ 2) * Real.exp (-2 * γ * t)) atTop (nhds θ) := by
    have h := (tendsto_const_nhds (x := θ)).sub
      ((tendsto_const_nhds (x := θ - γ / σ ^ 2)).mul (tendsto_exp_neg_two_mul_atTop hγ))
    rwa [mul_zero, sub_zero] at h
  simp_rw [cirPR14ThetaFlow_apply]
  have hq := (tendsto_const_nhds (x := (γ / σ ^ 2) * θ)).div hden hθ.ne'
  rwa [mul_div_cancel_right₀ (γ / σ ^ 2) hθ.ne'] at hq

/-- Binomial pure-death transition probability $p_{m, f}^{\mathrm{PD}}(t; \theta) =
\binom{m}{f} g(t)^f (1 - g(t))^{m - f}$ for $t > 0$ and $\theta \ge \gamma/\sigma^2$ (and
Kronecker delta at $t \le 0$) of the PR14 pure-death CIR dual. -/
def cirPR14TransitionProb (γ σ t θ : ℝ) (m f : ℕ) : ℝ :=
  if t ≤ 0 then if m = f then 1 else 0
  else if γ / σ ^ 2 ≤ θ then
    (m.choose f : ℝ) * cirTavareG γ σ θ t ^ f * (1 - cirTavareG γ σ θ t) ^ (m - f)
  else 0

/-- Definitional equality for `cirPR14TransitionProb`. -/
lemma cirPR14TransitionProb_def (γ σ : ℝ) : cirPR14TransitionProb γ σ = fun t θ m f ↦
    if t ≤ 0 then if m = f then 1 else 0
    else if γ / σ ^ 2 ≤ θ then
      (m.choose f : ℝ) * cirTavareG γ σ θ t ^ f * (1 - cirTavareG γ σ θ t) ^ (m - f)
    else 0 := by rfl

/-- Pointwise evaluation of `cirPR14TransitionProb`. -/
@[simp, grind =] lemma cirPR14TransitionProb_apply (γ σ t θ : ℝ) (m f : ℕ) :
    cirPR14TransitionProb γ σ t θ m f =
      if t ≤ 0 then if m = f then 1 else 0
      else if γ / σ ^ 2 ≤ θ then
        (m.choose f : ℝ) * cirTavareG γ σ θ t ^ f * (1 - cirTavareG γ σ θ t) ^ (m - f)
      else 0 := by rfl

private lemma cirPR14TransitionProb_eq_zero_of_lt (γ σ t θ : ℝ) {m f : ℕ} (hmf : m < f) :
    cirPR14TransitionProb γ σ t θ m f = 0 := by
  rw [cirPR14TransitionProb_apply]; split_ifs
  · omega
  · rfl
  · rw [Nat.choose_eq_zero_of_lt hmf, Nat.cast_zero, zero_mul, zero_mul]
  · rfl

private lemma cirPR14ThetaFlow_eq_mul_cirTavareH {γ σ t θ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (ht : 0 < t) (hθ : γ / σ ^ 2 ≤ θ) :
    cirPR14ThetaFlow γ σ t θ = θ * cirTavareH γ σ θ t := by
  let q : ℝ := Real.exp (-2 * γ * t)
  let c : ℝ := cirScaleRate γ σ t
  have hc : 0 < c := cirScaleRate_pos hγ hσ ht
  have hD : 0 < c + θ - γ / σ ^ 2 := by linarith
  have hc_sub : c - c * q = γ / σ ^ 2 := cirScaleRate_sub_mul_exp hγ hσ ht
  obtain ⟨hd_lo, _⟩ := cirPR14Denom_bounds hγ ht.le hθ
  have hd_ne : θ - (θ - γ / σ ^ 2) * q ≠ 0 :=
    (lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) hd_lo).ne'
  rw [cirPR14ThetaFlow_apply, cirTavareH_eq_cirScaleRate_div hγ hσ ht hθ]
  change ((γ / σ ^ 2) * θ) / (θ - (θ - γ / σ ^ 2) * q) = θ * (c / (c + θ - γ / σ ^ 2))
  rw [mul_div_assoc', div_eq_div_iff hd_ne hD.ne', ← hc_sub]; ring

private lemma hasSum_negativeBinomial_mul_cirDualityFun {δ γ σ t θ : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t) (hθ : γ / σ ^ 2 ≤ θ) (f : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ ↦
      (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f) (cirTavareH γ σ θ t)).real {j} *
        cirDualityFun δ γ σ x (j + f) θ)
      (cirDualityFun δ γ σ x f (cirPR14ThetaFlow γ σ t θ)) := by
  let h : ℝ := cirTavareH γ σ θ t
  have hh0 : 0 < h := cirTavareH_pos hγ hσ ht hθ
  have hh1 : h ≤ 1 := cirTavareH_le_one hγ hσ ht hθ
  have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) hθ
  have hr_nn : 0 ≤ δ / 2 + (f : ℝ) := by positivity
  have hr_ne : δ / 2 + (f : ℝ) ≠ 0 := (by positivity : 0 < δ / 2 + (f : ℝ)).ne'
  let pre : ℝ := (Gamma (δ / 2) / Gamma (δ / 2 + f)) * (γ / σ ^ 2) ^ (-(δ / 2)) *
    (θ * h) ^ (δ / 2 + f) * x ^ f * exp (-((θ - γ / σ ^ 2) * x))
  have hterm : (fun j : ℕ ↦
      (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f) h).real {j} *
        cirDualityFun δ γ σ x (j + f) θ) =
      fun j ↦ pre * ((((1 - h) * θ * x) ^ j) / (j.factorial : ℝ)) := by
    ext j
    rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton hr_nn hh0 hh1,
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr_ne, Real.rpow_eq_pow,
      cirDualityFun_apply]
    dsimp [pre]
    have hgam_eq : Gamma ((j : ℝ) + (δ / 2 + f)) = Gamma (δ / 2 + ((j + f : ℕ) : ℝ)) := by
      congr 1; push_cast; ring
    have hθ_split : θ ^ (δ / 2 + ((j + f : ℕ) : ℝ)) = θ ^ (δ / 2 + f) * θ ^ j := by
      rw [show δ / 2 + ((j + f : ℕ) : ℝ) = (δ / 2 + f) + j by push_cast; ring,
        rpow_add hθ_pos, rpow_natCast]
    have hth : (θ * h) ^ (δ / 2 + f) = θ ^ (δ / 2 + f) * h ^ (δ / 2 + f) :=
      mul_rpow hθ_pos.le hh0.le
    have hgf_ne : Gamma (δ / 2 + f) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have hgjf_ne : Gamma (δ / 2 + ((j + f : ℕ) : ℝ)) ≠ 0 :=
      (Gamma_pos_of_pos (by positivity)).ne'
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hgam_eq, hθ_split, hth, pow_add x j f, mul_pow ((1 - h) * θ) x j, mul_pow (1 - h) θ j]
    field_simp [hgf_ne, hgjf_ne, hj_ne]
  rw [hterm]
  have hexp_sum : HasSum (fun j : ℕ ↦ (((1 - h) * θ * x) ^ j) / (j.factorial : ℝ))
      (exp ((1 - h) * θ * x)) :=
    (congrFun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) ((1 - h) * θ * x)) ▸
      (Real.summable_pow_div_factorial ((1 - h) * θ * x)).hasSum
  have hlim : pre * exp ((1 - h) * θ * x) =
      cirDualityFun δ γ σ x f (cirPR14ThetaFlow γ σ t θ) := by
    rw [cirPR14ThetaFlow_eq_mul_cirTavareH hγ hσ ht hθ, cirDualityFun_apply]
    dsimp [pre, h]; rw [mul_assoc, ← exp_add]; congr 2; ring
  exact hlim ▸ hexp_sum.mul_left pre

/-- **PR14 Pure-Death Semigroup Expectation Duality**: for $\delta, \gamma, \sigma, t > 0$,
$\theta \ge \gamma/\sigma^2$, $x \in \mathrm{cirDomain}$, and $m \in \mathbb{N}$,
$\int_{\mathbb{R}} h(x', m, \theta) P_t(x' \mid x)\,\mathrm{d}x' = \sum_{f=0}^m
\binom{m}{f} g(t)^f (1 - g(t))^{m - f} h(x, f, \Theta_t(\theta))$. -/
theorem cir_pr14_duality {δ γ σ t θ x : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hθ : γ / σ ^ 2 ≤ θ) (ht : 0 < t) (hx : x ∈ cirDomain) (m : ℕ) :
    ∫ x', cirDualityFun δ γ σ x' m θ * cirTransitionDensity δ γ σ t x x' =
      ∑ f ∈ Finset.range (m + 1),
        cirPR14TransitionProb γ σ t θ m f *
          cirDualityFun δ γ σ x f (cirPR14ThetaFlow γ σ t θ) := by
  rw [prop_cir_duality hδ hγ hσ hθ ht hx m]
  let g : ℝ := cirTavareG γ σ θ t
  let h : ℝ := cirTavareH γ σ θ t
  let term : ℕ → ℕ → ℝ := fun f n ↦ if f ≤ n then
    ((m.choose f : ℝ) * g ^ f * (1 - g) ^ (m - f)) *
      ((TauCeti.Probability.negativeBinomialMeasure (δ / 2 + f) h).real {n - f} *
        cirDualityFun δ γ σ x n θ) else 0
  have hpoint : (fun n : ℕ ↦ cirBDTransitionProb δ γ σ t θ m n * cirDualityFun δ γ σ x n θ) =
      fun n ↦ ∑ f ∈ Finset.range (m + 1), term f n := by
    ext n
    simp only [cirBDTransitionProb_apply, not_le.mpr ht, hθ, ↓reduceIte, Finset.sum_mul]
    symm
    dsimp only [term]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext f; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun f _ ↦ by dsimp [g, h]; ring
  have hterm_sum : ∀ f ∈ Finset.range (m + 1), HasSum (fun n ↦ term f n)
      (cirPR14TransitionProb γ σ t θ m f *
        cirDualityFun δ γ σ x f (cirPR14ThetaFlow γ σ t θ)) := fun f _ ↦ by
    have hnb := (hasSum_negativeBinomial_mul_cirDualityFun hδ hγ hσ ht hθ f x).mul_left
      ((m.choose f : ℝ) * g ^ f * (1 - g) ^ (m - f))
    rw [← hasSum_nat_add_iff' f, Finset.sum_eq_zero (fun i hi ↦ by
      dsimp [term]; simp only [not_le.mpr (Finset.mem_range.mp hi), ↓reduceIte]), sub_zero]
    simp only [cirPR14TransitionProb_apply, not_le.mpr ht, hθ, ↓reduceIte]
    refine hnb.congr_fun fun j ↦ ?_
    dsimp [term, g, h]
    simp only [Nat.le_add_left f j, ↓reduceIte, Nat.add_sub_cancel]
  rw [hpoint, (hasSum_sum hterm_sum).tsum_eq]

/-- Discrete-dual process verification (`IsDiscreteDualProcess`) for the PR14 pure-death CIR dual
$(M_t^{\mathrm{PD}}, \Theta_t)$ on `CIRParam γ σ`. -/
theorem cir_pr14_isDiscreteDualProcess {δ γ σ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ) :
    IsDiscreteDualProcess volume cirDomain (cirTransitionDensity δ γ σ)
      (fun x m (θ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1)
      (fun t θ ↦ if ht : 0 ≤ t then
        ⟨cirPR14ThetaFlow γ σ t θ.1, (cirPR14ThetaFlow_bounds hγ hσ ht θ.2).1⟩ else θ)
      (fun t θ m f ↦ cirPR14TransitionProb γ σ t θ.1 m f) where
  nonneg_pDual t ht θ m f := by
    rw [cirPR14TransitionProb_apply]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [le_rfl, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [not_le.mpr ht_pos, θ.2, ↓reduceIte]
      have hg0 := (cirTavareG_pos hγ hσ ht_pos θ.2).le
      have hg1 := sub_nonneg.mpr (cirTavareG_lt_one hγ hσ ht_pos θ.2).le
      positivity
  summable_pDual t _ θ m :=
    summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun f hf ↦
      cirPR14TransitionProb_eq_zero_of_lt γ σ t θ.1
        (by simp only [Finset.mem_range, not_lt] at hf; omega)
  tsum_pDual t ht θ m := by
    rw [tsum_eq_sum (s := Finset.range (m + 1)) fun f hf ↦
      cirPR14TransitionProb_eq_zero_of_lt γ σ t θ.1
        (by simp only [Finset.mem_range, not_lt] at hf; omega)]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [cirPR14TransitionProb_apply]
    · simp only [cirPR14TransitionProb_apply, not_le.mpr ht_pos, θ.2, ↓reduceIte]
      have hpow := add_pow (cirTavareG γ σ θ.1 t) (1 - cirTavareG γ σ θ.1 t) m
      rw [add_sub_cancel, one_pow] at hpow
      exact (Finset.sum_congr rfl fun f _ ↦ by ring).trans hpow.symm
  integrable_h_mul_trans t ht x hx m θ :=
    integrable_cirDualityFun_mul_cirTransitionDensity hδ hγ hσ θ.2 ht hx m
  summable_pDual_mul_h t _ x _ m θ :=
    summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun f hf ↦ by
      rw [cirPR14TransitionProb_eq_zero_of_lt γ σ t θ.1
        (by simp only [Finset.mem_range, not_lt] at hf; omega), zero_mul]
  duality_identity t ht x hx m θ := by
    simp only [ht.le, ↓reduceDIte, cir_pr14_duality hδ hγ hσ θ.2 ht hx m]
    symm
    exact tsum_eq_sum fun f hf ↦ by
      rw [cirPR14TransitionProb_eq_zero_of_lt γ σ t θ.1
        (by simp only [Finset.mem_range, not_lt] at hf; omega), zero_mul]

/-- Finite Gamma-mixture propagation identity under the PR14 pure-death dual: for $t > 0$ and
$\theta \ge \gamma/\sigma^2$, $\psi_t(\mathrm{Ga}(\delta/2 + m, \theta))$ is a finite mixture of
$m + 1$ Gamma densities $\mathrm{Ga}(\delta/2 + f, \Theta_t(\theta))$. -/
theorem cir_propOp_gammaPDFReal_eq_pr14_sum {δ γ σ t θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (ht : 0 < t) (hθ : γ / σ ^ 2 ≤ θ) (m : ℕ) (x' : ℝ) :
    propOp volume (cirTransitionDensity δ γ σ) t
      (ProbabilityTheory.gammaPDFReal (δ / 2 + m) θ) x' =
      ∑ f ∈ Finset.range (m + 1),
        cirPR14TransitionProb γ σ t θ m f *
          ProbabilityTheory.gammaPDFReal (δ / 2 + f) (cirPR14ThetaFlow γ σ t θ) x' := by
  let ϑ : CIRParam γ σ := ⟨θ, hθ⟩
  have hfam : ∀ j : ℕ, ∀ r : CIRParam γ σ,
      (fun x ↦ dualityFamilyDensity
        (fun x n (p : CIRParam γ σ) ↦ cirDualityFun δ γ σ x n p.1)
        (cirPriorDensity δ γ σ) x j r) =
      ProbabilityTheory.gammaPDFReal (δ / 2 + j) r.1 := fun j r ↦ by
    ext x; rw [dualityFamilyDensity_apply]
    exact cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ r.1 j x
  rw [← hfam m ϑ, propOp_dualityFamilyDensity (cir_isReversibleSignalDensity hδ hγ hσ)
    (cir_pr14_isDiscreteDualProcess hδ hγ hσ) ht m ϑ x']
  simp only [ht.le, ↓reduceDIte]
  let ϑt : CIRParam γ σ := ⟨cirPR14ThetaFlow γ σ t θ, (cirPR14ThetaFlow_bounds hγ hσ ht.le hθ).1⟩
  rw [tsum_eq_sum (s := Finset.range (m + 1)) fun f hf ↦ by
    rw [cirPR14TransitionProb_eq_zero_of_lt γ σ t θ
      (by simp only [Finset.mem_range, not_lt] at hf; omega), zero_mul]]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [congrFun (hfam f ϑt) x']

private lemma tendsto_l1_gammaPDFReal_cirPR14ThetaFlow {δ γ σ θ : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hσ : 0 < σ) (hθ : γ / σ ^ 2 ≤ θ) :
    Tendsto (fun t ↦ ∫ x',
      |ProbabilityTheory.gammaPDFReal (δ / 2) (cirPR14ThetaFlow γ σ t θ) x' -
        cirPriorDensity δ γ σ x'|) atTop (nhds 0) := by
  let α : ℝ := δ / 2
  let β : ℝ := γ / σ ^ 2
  have hα : 0 < α := half_pos hδ
  have hβ : 0 < β := div_pos hγ (pow_pos hσ 2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le hβ hθ
  let bound : ℝ → ℝ := fun x' ↦ ((θ / β) ^ α + 1) * gammaPDFReal α β x'
  have hbound_int : Integrable bound :=
    (TauCeti.Probability.integrable_gammaPDFReal hα hβ).const_mul _
  have hmeas : ∀ᶠ t in atTop, AEStronglyMeasurable (fun x' ↦
      |gammaPDFReal α (cirPR14ThetaFlow γ σ t θ) x' - cirPriorDensity δ γ σ x'|) volume :=
    Eventually.of_forall fun t ↦ by
      simp_rw [cirPriorDensity_apply]
      exact (continuous_abs.measurable.comp
        ((measurable_gammaPDFReal α _).sub (measurable_gammaPDFReal α β))).aestronglyMeasurable
  have hdom : ∀ᶠ t in atTop, ∀ᵐ x' ∂volume,
      ‖|gammaPDFReal α (cirPR14ThetaFlow γ σ t θ) x' - cirPriorDensity δ γ σ x'|‖ ≤ bound x' := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine Eventually.of_forall fun x' ↦ ?_
    obtain ⟨hΘ_lo, hΘ_hi⟩ := cirPR14ThetaFlow_bounds hγ hσ ht hθ
    have hΘ_pos : 0 < cirPR14ThetaFlow γ σ t θ := lt_of_lt_of_le hβ hΘ_lo
    rw [Real.norm_eq_abs, abs_abs, cirPriorDensity_apply]
    by_cases hx' : 0 ≤ x'
    · have hg_le : gammaPDFReal α (cirPR14ThetaFlow γ σ t θ) x' ≤
          (θ / β) ^ α * gammaPDFReal α β x' := by
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx',
          TauCeti.Probability.gammaPDFReal_of_nonneg hx', div_rpow hθ_pos.le hβ.le]
        have hr_le : (cirPR14ThetaFlow γ σ t θ) ^ α ≤ θ ^ α :=
          rpow_le_rpow hΘ_pos.le hΘ_hi hα.le
        have hexp_le : exp (-(cirPR14ThetaFlow γ σ t θ * x')) ≤ exp (-(β * x')) :=
          exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hΘ_lo hx'))
        have hx_nn : 0 ≤ x' ^ (α - 1) / Gamma α :=
          div_nonneg (rpow_nonneg hx' _) (Gamma_pos_of_pos hα).le
        have hβ_ne : β ^ α ≠ 0 := (rpow_pos_of_pos hβ α).ne'
        calc (cirPR14ThetaFlow γ σ t θ) ^ α / Gamma α * x' ^ (α - 1) *
              exp (-(cirPR14ThetaFlow γ σ t θ * x'))
            = ((cirPR14ThetaFlow γ σ t θ) ^ α * exp (-(cirPR14ThetaFlow γ σ t θ * x'))) *
                (x' ^ (α - 1) / Gamma α) := by ring
          _ ≤ (θ ^ α * exp (-(β * x'))) * (x' ^ (α - 1) / Gamma α) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hr_le hexp_le (exp_nonneg _) (rpow_nonneg hθ_pos.le α)) hx_nn
          _ = θ ^ α / β ^ α * (β ^ α / Gamma α * x' ^ (α - 1) * exp (-(β * x'))) := by
                field_simp [hβ_ne]
      have hg1_nn := gammaPDFReal_nonneg hα hΘ_pos x'
      have hg2_nn := gammaPDFReal_nonneg hα hβ x'
      dsimp [bound]
      calc |gammaPDFReal α (cirPR14ThetaFlow γ σ t θ) x' - gammaPDFReal α β x'|
          ≤ gammaPDFReal α (cirPR14ThetaFlow γ σ t θ) x' + gammaPDFReal α β x' := by
              rw [abs_le]; constructor <;> linarith
        _ ≤ ((θ / β) ^ α + 1) * gammaPDFReal α β x' := by linarith
    · simp [gammaPDFReal_of_neg' (not_le.mp hx'), bound]
  have hae_lim : ∀ᵐ x' ∂volume, Tendsto (fun t ↦
      |gammaPDFReal α (cirPR14ThetaFlow γ σ t θ) x' - cirPriorDensity δ γ σ x'|) atTop
      (nhds (0 : ℝ)) := by
    have hne0 : ∀ᵐ x' : ℝ ∂volume, x' ≠ 0 := by
      rw [ae_iff, show {x' : ℝ | ¬x' ≠ 0} = {0} by ext; simp]; exact measure_singleton 0
    filter_upwards [hne0] with x' hx'0
    rcases lt_or_gt_of_ne hx'0 with hx'_neg | hx'_pos
    · simp [cirPriorDensity_apply, gammaPDFReal_of_neg' hx'_neg]
    · have hΘ_lim := tendsto_cirPR14ThetaFlow_atTop hγ hσ hθ_pos
      have hg_lim : Tendsto (fun t ↦ gammaPDFReal α (cirPR14ThetaFlow γ σ t θ) x') atTop
          (nhds (cirPriorDensity δ γ σ x')) := by
        simp_rw [cirPriorDensity_apply, TauCeti.Probability.gammaPDFReal_of_nonneg hx'_pos.le]
        exact (((hΘ_lim.rpow_const (Or.inl hβ.ne')).div_const (Gamma α)).mul
          tendsto_const_nhds).mul (Real.continuous_exp.tendsto _ |>.comp
            (hΘ_lim.mul tendsto_const_nhds).neg)
      have hsub := (hg_lim.sub (tendsto_const_nhds (x := cirPriorDensity δ γ σ x'))).abs
      rwa [sub_self, abs_zero] at hsub
  have hconv := tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int
    hae_lim
  rwa [integral_zero] at hconv

/-- **Strong $L^1$ Ergodic Convergence of CIR Forward Propagation**: for all
$\delta, \gamma, \sigma > 0$, $\theta \ge \gamma/\sigma^2$, and $m \in \mathbb{N}$,
$\int_{\mathbb{R}} |\psi_t(\mathrm{Ga}(\delta/2 + m, \theta))(x') - \pi(x')|\,\mathrm{d}x' \to 0$
as $t \to \infty$, quantifying the forgetting of initial conditioning data at long horizons. -/
theorem tendsto_l1_propOp_gammaPDFReal_cirPriorDensity {δ γ σ θ : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hσ : 0 < σ) (hθ : γ / σ ^ 2 ≤ θ) (m : ℕ) :
    Tendsto (fun t ↦ ∫ x', |propOp volume (cirTransitionDensity δ γ σ) t
      (ProbabilityTheory.gammaPDFReal (δ / 2 + m) θ) x' - cirPriorDensity δ γ σ x'|)
      atTop (nhds 0) := by
  let β : ℝ := γ / σ ^ 2
  have hβ : 0 < β := div_pos hγ (pow_pos hσ 2)
  let upper : ℝ → ℝ := fun t ↦
    (∫ x', |gammaPDFReal (δ / 2) (cirPR14ThetaFlow γ σ t θ) x' - cirPriorDensity δ γ σ x'|) +
    ∑ f ∈ (Finset.range (m + 1)).erase 0, 2 * cirPR14TransitionProb γ σ t θ m f
  have hupper_lim : Tendsto upper atTop (nhds 0) := by
    have h0 := tendsto_l1_gammaPDFReal_cirPR14ThetaFlow hδ hγ hσ hθ
    have htail : Tendsto (fun t ↦ ∑ f ∈ (Finset.range (m + 1)).erase 0,
        2 * cirPR14TransitionProb γ σ t θ m f) atTop (nhds 0) := by
      have hg_lim := tendsto_cirTavareG_atTop hγ hσ hθ
      have hterm : ∀ f ∈ (Finset.range (m + 1)).erase 0,
          Tendsto (fun t ↦ 2 * cirPR14TransitionProb γ σ t θ m f) atTop (nhds (0 : ℝ)) := by
        intro f hf
        have hf0 : f ≠ 0 := (Finset.mem_erase.mp hf).1
        have hpow0 := hg_lim.pow f
        rw [zero_pow hf0] at hpow0
        have hbin := (tendsto_const_nhds (x := (2 : ℝ))).mul
          (((tendsto_const_nhds (x := (m.choose f : ℝ))).mul hpow0).mul
            (((tendsto_const_nhds (x := (1 : ℝ))).sub hg_lim).pow (m - f)))
        rw [mul_zero, zero_mul, mul_zero] at hbin
        refine hbin.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        simp [cirPR14TransitionProb_apply, not_le.mpr ht, hθ]
      have hsum := tendsto_finset_sum_atTop _ hterm
      rwa [Finset.sum_const_zero] at hsum
    have hadd := h0.add htail
    rwa [add_zero] at hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun t ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let w : ℕ → ℝ := fun f ↦ cirPR14TransitionProb γ σ t θ m f
  let Θt : ℝ := cirPR14ThetaFlow γ σ t θ
  have hΘt : 0 < Θt := lt_of_lt_of_le hβ (cirPR14ThetaFlow_bounds hγ hσ ht.le hθ).1
  have hw_nn : ∀ f, 0 ≤ w f :=
    (cir_pr14_isDiscreteDualProcess hδ hγ hσ).nonneg_pDual t ht.le ⟨θ, hθ⟩ m
  have hw_sum1 : ∑ f ∈ Finset.range (m + 1), w f = 1 := by
    rw [← (cir_pr14_isDiscreteDualProcess hδ hγ hσ).tsum_pDual t ht.le ⟨θ, hθ⟩ m]
    symm
    exact tsum_eq_sum fun f hf ↦ cirPR14TransitionProb_eq_zero_of_lt γ σ t θ
      (by simp only [Finset.mem_range, not_lt] at hf; omega)
  have hw0_le : w 0 ≤ 1 := by
    rw [← hw_sum1]
    exact Finset.single_le_sum (fun f _ ↦ hw_nn f) (Finset.mem_range.mpr (Nat.succ_pos m))
  have hpoint_le : ∀ x' : ℝ, |propOp volume (cirTransitionDensity δ γ σ) t
        (gammaPDFReal (δ / 2 + m) θ) x' - cirPriorDensity δ γ σ x'| ≤
      |gammaPDFReal (δ / 2) Θt x' - cirPriorDensity δ γ σ x'| +
        ∑ f ∈ (Finset.range (m + 1)).erase 0,
          w f * (gammaPDFReal (δ / 2 + f) Θt x' + cirPriorDensity δ γ σ x') := by
    intro x'
    have hdiff : propOp volume (cirTransitionDensity δ γ σ) t
          (gammaPDFReal (δ / 2 + m) θ) x' - cirPriorDensity δ γ σ x' =
        ∑ f ∈ Finset.range (m + 1),
          w f * (gammaPDFReal (δ / 2 + f) Θt x' - cirPriorDensity δ γ σ x') := by
      rw [cir_propOp_gammaPDFReal_eq_pr14_sum hδ hγ hσ ht hθ m x']
      conv_lhs => rw [← one_mul (cirPriorDensity δ γ σ x'), ← hw_sum1, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ (mul_sub _ _ _).symm
    rw [hdiff, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos m))]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hw_nn 0), Nat.cast_zero, add_zero]
      exact mul_le_of_le_one_left (abs_nonneg _) hw0_le
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hw_nn f)]
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn f)
      have h1 := gammaPDFReal_nonneg (by positivity : 0 < δ / 2 + (f : ℝ)) hΘt x'
      have h2 := gammaPDFReal_nonneg (half_pos hδ) hβ x'
      rw [cirPriorDensity_apply]; dsimp only [β] at h2
      rw [abs_le]; constructor <;> linarith
  have hprior_int : Integrable (cirPriorDensity δ γ σ) := by
    rw [cirPriorDensity_def]; exact TauCeti.Probability.integrable_gammaPDFReal (half_pos hδ) hβ
  have hint_lhs : Integrable (fun x' ↦ |propOp volume (cirTransitionDensity δ γ σ) t
      (gammaPDFReal (δ / 2 + m) θ) x' - cirPriorDensity δ γ σ x'|) := by
    have hprop_int : Integrable (propOp volume (cirTransitionDensity δ γ σ) t
        (gammaPDFReal (δ / 2 + m) θ)) := by
      have heq : propOp volume (cirTransitionDensity δ γ σ) t (gammaPDFReal (δ / 2 + m) θ) =
          fun x' ↦ ∑ f ∈ Finset.range (m + 1), w f * gammaPDFReal (δ / 2 + f) Θt x' := by
        ext x'; exact cir_propOp_gammaPDFReal_eq_pr14_sum hδ hγ hσ ht hθ m x'
      rw [heq]
      exact integrable_finsetSum _ fun f _ ↦
        (TauCeti.Probability.integrable_gammaPDFReal
          (by positivity : 0 < δ / 2 + (f : ℝ)) hΘt).const_mul (w f)
    exact (hprop_int.sub hprior_int).norm
  have hint_0 : Integrable (fun x' ↦
      |gammaPDFReal (δ / 2) Θt x' - cirPriorDensity δ γ σ x'|) :=
    ((TauCeti.Probability.integrable_gammaPDFReal (half_pos hδ) hΘt).sub hprior_int).norm
  have hint_tail : ∀ f ∈ (Finset.range (m + 1)).erase 0, Integrable (fun x' ↦
      w f * (gammaPDFReal (δ / 2 + f) Θt x' + cirPriorDensity δ γ σ x')) :=
    fun f _ ↦ ((TauCeti.Probability.integrable_gammaPDFReal
      (by positivity : 0 < δ / 2 + (f : ℝ)) hΘt).add hprior_int).const_mul (w f)
  calc ∫ x', |propOp volume (cirTransitionDensity δ γ σ) t
          (gammaPDFReal (δ / 2 + m) θ) x' - cirPriorDensity δ γ σ x'|
      ≤ ∫ x', (|gammaPDFReal (δ / 2) Θt x' - cirPriorDensity δ γ σ x'| +
          ∑ f ∈ (Finset.range (m + 1)).erase 0,
            w f * (gammaPDFReal (δ / 2 + f) Θt x' + cirPriorDensity δ γ σ x')) :=
          integral_mono hint_lhs (hint_0.add (integrable_finsetSum _ hint_tail)) hpoint_le
    _ = upper t := by
        rw [integral_add hint_0 (integrable_finsetSum _ hint_tail),
          integral_finsetSum _ hint_tail]
        dsimp [upper]; congr 1
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [integral_const_mul, integral_add
          (TauCeti.Probability.integrable_gammaPDFReal (by positivity : 0 < δ / 2 + (f : ℝ)) hΘt)
          hprior_int, integral_gammaPDFReal_eq_one' (by positivity : 0 < δ / 2 + (f : ℝ)) hΘt,
          cirPriorDensity_def, integral_gammaPDFReal_eq_one' (half_pos hδ) hβ]
        ring

end CIRPR14PureDeath

end Papers.arxiv_2310_00599

end
