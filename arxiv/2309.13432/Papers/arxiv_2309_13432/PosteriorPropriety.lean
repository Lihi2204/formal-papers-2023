module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aojun Li, Keying Ye, Min Wang, "Objective
   Bayesian analysis for the generalized exponential distribution", arXiv:2309.13432 (v1),
   https://arxiv.org/abs/2309.13432. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13432.Basic
public import Papers.arxiv_2309_13432.PosteriorBounds
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Posterior Propriety Under Vague and Independence Jeffreys Priors

Formalizes the marginal and joint posterior propriety theorems, normalized posterior probability
measures, marginal pushforward identification, and boundary counterexamples from Aojun Li, Keying
Ye, and Min Wang, *Objective Bayesian analysis for the generalized exponential distribution*
(`arXiv:2309.13432v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations
- Marginal & joint propriety on $(0, \infty)$ and $(0, \infty)^2$ (`a ≥ 1` with `n ≥ 2`,
  non-constant $x_i$, and `a > 1` with any $n \ge 1$): `integrableOn_marginalPosterior_Ioi`,
  `integrableOn_marginalPosterior_Ioi_of_lt`, `integrableOn_marginalPosterior_Ioi_of_one_lt`,
  `integral_marginalPosterior_Ioi_pos`, `integral_marginalPosterior_Ioi_pos_of_one_lt`,
  `measurable_jointPosterior_uncurry`, `integrableOn_jointPosterior_Ioi_prod`,
  `integrableOn_jointPosterior_Ioi_prod_of_one_lt`, `integral_jointPosterior_Ioi_prod`,
  `integral_jointPosterior_Ioi_prod_of_one_lt`, `integrableOn_marginalPosterior_indepJeffreys`,
  `integrableOn_jointPosterior_indepJeffreys`.
- Normalized posterior measures and marginal pushforward identification:
  `marginalPosteriorMeasure`, `jointPosteriorMeasure`,
  `isProbabilityMeasure_marginalPosteriorMeasure`,
  `isProbabilityMeasure_marginalPosteriorMeasure_of_one_lt`,
  `isProbabilityMeasure_jointPosteriorMeasure`,
  `isProbabilityMeasure_jointPosteriorMeasure_of_one_lt`,
  `map_snd_jointPosteriorMeasure_eq_marginalPosteriorMeasure`.
- Boundary counterexamples ($b = 1, n = a$ and constant samples):
  `not_integrableOn_marginalPosterior_b_one_n_eq_a`, `not_integrableOn_marginalPosterior_of_all_eq`,
  `not_integrableOn_jointPosterior_b_one_n_eq_a`, `not_integrableOn_jointPosterior_of_all_eq`.

## Source correspondence (`Version_1.tex`, `arXiv:2309.13432v1`)
- `\label{theorem_proper}` (Theorem 2.1, lines 184–189, 388–411): propriety theorems,
  probability measures, and marginal pushforward identification.

## Formalization Notes
- Theorem 2.1 (`\label{theorem_proper}`, line 186) writes $n > a - 1, a \ge 1, b \le 1$, whereas
  line 410 notes that $b = 1$ requires $n > a$ and Lemma A.2 (line 380) assumes $n \ge 2$ and
  non-constant $x_i$; see the four boundary counterexamples in Section 3.
-/

public section
noncomputable section

namespace Papers.arxiv_2309_13432
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Main posterior propriety theorems and independence Jeffreys corollary -/

/-- Measurability of the uncurried joint posterior kernel on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_jointPosterior_uncurry {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ jointPosterior x a b p.1 p.2) := by
  simp only [jointPosterior_def]; fun_prop
private theorem Ioi_zero_eq_Ioc_union_Ici : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ici 1 := by
  ext t; simp only [mem_Ioi, mem_union, mem_Ioc, mem_Ici]
  exact ⟨fun ht ↦ (le_or_gt t 1).imp (fun h ↦ ⟨ht, h⟩) le_of_lt,
    by rintro (⟨ht, _⟩ | ht) <;> linarith⟩
/-- Strict positivity of $\int_0^\infty \pi(\lambda \mid \bm{X})\,d\lambda$ from integrability.
-/
private theorem integral_marginalPosterior_Ioi_pos_of_integrable {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    0 < ∫ lam in Ioi 0, marginalPosterior x a b lam := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦ (marginalPosterior_pos hx hna hlam).le)
    h_int]
  have h_sub : Ioc (0 : ℝ) 1 ⊆ Function.support (marginalPosterior x a b) ∩ Ioi 0 :=
    fun lam hlam ↦ ⟨(marginalPosterior_pos hx hna hlam.1).ne', hlam.1⟩
  exact (by simp : (0 : ℝ≥0∞) < volume (Ioc (0 : ℝ) 1)).trans_le (measure_mono h_sub)
/-- Joint posterior integrability on $(0, \infty)^2$ deduced from marginal propriety. -/
private theorem integrableOn_jointPosterior_Ioi_prod_of_marginal {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ jointPosterior x a b p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  have h_meas_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) :=
    (Measure.prod_restrict (Ioi (0 : ℝ)) (Ioi (0 : ℝ))).symm
  rw [IntegrableOn, h_meas_eq]
  refine (integrable_prod_iff'
    (measurable_jointPosterior_uncurry x a b).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    exact integrableOn_jointPosterior_alpha hx hna hlam
  · refine h_int.congr_fun ?_ measurableSet_Ioi
    intro lam hlam; dsimp only
    rw [setIntegral_congr_fun measurableSet_Ioi fun α hα ↦
      Real.norm_of_nonneg (jointPosterior_pos hx hα hlam).le,
      integral_jointPosterior_alpha hx hna hlam]
/-- Tonelli/Fubini total mass identity deduced from marginal propriety. -/
private theorem integral_jointPosterior_Ioi_prod_of_integrable {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int_marg : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    (∫ p in Ioi 0 ×ˢ Ioi 0, jointPosterior x a b p.1 p.2) =
      ∫ lam in Ioi 0, marginalPosterior x a b lam := by
  have h_meas_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) :=
    (Measure.prod_restrict (μ := volume) (ν := volume) (Ioi (0 : ℝ)) (Ioi (0 : ℝ))).symm
  have h_int := integrableOn_jointPosterior_Ioi_prod_of_marginal hx hna h_int_marg
  rw [IntegrableOn, h_meas_eq] at h_int
  change ∫ p, jointPosterior x a b p.1 p.2
    ∂(volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) = _
  rw [h_meas_eq, integral_prod_symm _ h_int]
  exact setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦
    integral_jointPosterior_alpha hx hna hlam
/-- Main marginal posterior propriety theorem on $(0, \infty)$. -/
theorem integrableOn_marginalPosterior_Ioi {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IntegrableOn (marginalPosterior x a b) (Ioi 0) := by
  have : NeZero n := ⟨by omega⟩
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  rw [Ioi_zero_eq_Ioc_union_Ici]
  exact (integrableOn_marginalPosterior_Ioc hx h_cond zero_lt_one).union
    (integrableOn_marginalPosterior_Ici hn hx hne ha hna b zero_lt_one)
/-- Corollary of `integrableOn_marginalPosterior_Ioi` under $a < n$, $a \ge 1$, and $b \le 1$. -/
theorem integrableOn_marginalPosterior_Ioi_of_lt {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ 1)
    (ha_lt : a < (n : ℝ)) : IntegrableOn (marginalPosterior x a b) (Ioi 0) :=
  integrableOn_marginalPosterior_Ioi hn hx hne ha
    (hb.lt_or_eq.imp (fun hlt ↦ ⟨hlt, by linarith⟩) (fun heq ↦ ⟨heq, ha_lt⟩))
/-- Marginal posterior propriety theorem on $(0, \infty)$ for $a > 1$ without requiring $n \ge 2$
or non-constant observations. -/
theorem integrableOn_marginalPosterior_Ioi_of_one_lt {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a)
    (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IntegrableOn (marginalPosterior x a b) (Ioi 0) := by
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  rw [Ioi_zero_eq_Ioc_union_Ici]
  exact (integrableOn_marginalPosterior_Ioc hx h_cond zero_lt_one).union
    (integrableOn_marginalPosterior_Ici_of_one_lt hx ha hna b zero_lt_one)
/-- Strict positivity of $\int_0^\infty \pi(\lambda \mid \bm{X})\,d\lambda > 0$. -/
theorem integral_marginalPosterior_Ioi_pos {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    0 < ∫ lam in Ioi 0, marginalPosterior x a b lam := by
  have : NeZero n := ⟨by omega⟩
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact integral_marginalPosterior_Ioi_pos_of_integrable hx hna
    (integrableOn_marginalPosterior_Ioi hn hx hne ha h_cond)
/-- Strict positivity of $\int_0^\infty \pi(\lambda \mid \bm{X})\,d\lambda > 0$ for $a > 1$
without requiring $n \ge 2$ or non-constant observations. -/
theorem integral_marginalPosterior_Ioi_pos_of_one_lt {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a)
    (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    0 < ∫ lam in Ioi 0, marginalPosterior x a b lam := by
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact integral_marginalPosterior_Ioi_pos_of_integrable hx hna
    (integrableOn_marginalPosterior_Ioi_of_one_lt hx ha h_cond)
/-- Main joint posterior propriety theorem on $(0, \infty) \times (0, \infty)$. -/
theorem integrableOn_jointPosterior_Ioi_prod {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IntegrableOn (fun p : ℝ × ℝ ↦ jointPosterior x a b p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  have : NeZero n := ⟨by omega⟩
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact integrableOn_jointPosterior_Ioi_prod_of_marginal hx hna
    (integrableOn_marginalPosterior_Ioi hn hx hne ha h_cond)
/-- Joint posterior propriety theorem on $(0, \infty) \times (0, \infty)$ for $a > 1$ without
requiring $n \ge 2$ or non-constant observations. -/
theorem integrableOn_jointPosterior_Ioi_prod_of_one_lt {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a)
    (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IntegrableOn (fun p : ℝ × ℝ ↦ jointPosterior x a b p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact integrableOn_jointPosterior_Ioi_prod_of_marginal hx hna
    (integrableOn_marginalPosterior_Ioi_of_one_lt hx ha h_cond)
/-- Tonelli/Fubini identity for the total posterior mass on $(0, \infty) \times (0, \infty)$. -/
theorem integral_jointPosterior_Ioi_prod {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    (∫ p in Ioi 0 ×ˢ Ioi 0, jointPosterior x a b p.1 p.2) =
      ∫ lam in Ioi 0, marginalPosterior x a b lam := by
  have : NeZero n := ⟨by omega⟩
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact integral_jointPosterior_Ioi_prod_of_integrable hx hna
    (integrableOn_marginalPosterior_Ioi hn hx hne ha h_cond)
/-- Tonelli/Fubini identity for the total posterior mass on $(0, \infty) \times (0, \infty)$
for $a > 1$ without requiring $n \ge 2$ or non-constant observations. -/
theorem integral_jointPosterior_Ioi_prod_of_one_lt {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a)
    (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    (∫ p in Ioi 0 ×ˢ Ioi 0, jointPosterior x a b p.1 p.2) =
      ∫ lam in Ioi 0, marginalPosterior x a b lam := by
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact integral_jointPosterior_Ioi_prod_of_integrable hx hna
    (integrableOn_marginalPosterior_Ioi_of_one_lt hx ha h_cond)
/-- Under the independence Jeffreys prior $(a, b) = (1, 1)$, $\pi(\lambda \mid \bm{X})$ is
integrable on $(0, \infty)$ for any $n \ge 2$ and non-constant positive sample $x_i > 0$. -/
theorem integrableOn_marginalPosterior_indepJeffreys {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) :
    IntegrableOn (marginalPosterior x 1 1) (Ioi 0) :=
  integrableOn_marginalPosterior_Ioi_of_lt hn hx hne le_rfl le_rfl
    (by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hn))
/-- Under the independence Jeffreys prior $(a, b) = (1, 1)$, $\pi(\alpha, \lambda \mid \bm{X})$
is integrable on $(0, \infty) \times (0, \infty)$ for any $n \ge 2$ and non-constant $x_i > 0$.
-/
theorem integrableOn_jointPosterior_indepJeffreys {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) :
    IntegrableOn (fun p : ℝ × ℝ ↦ jointPosterior x 1 1 p.1 p.2) (Ioi 0 ×ˢ Ioi 0) :=
  integrableOn_jointPosterior_Ioi_prod hn hx hne le_rfl
    (Or.inr ⟨rfl, by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hn)⟩)

/-! ### Section 2: Normalized posterior probability measures and marginal identification -/

/-- Normalized marginal posterior probability measure of $\lambda$ on $(0, \infty)$. -/
def marginalPosteriorMeasure {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond ((volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun lam ↦ ENNReal.ofReal (marginalPosterior x a b lam))) Set.univ
/-- Definitional unfolding of `marginalPosteriorMeasure`. -/
theorem marginalPosteriorMeasure_def {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    marginalPosteriorMeasure x a b =
      ProbabilityTheory.cond ((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun lam ↦ ENNReal.ofReal (marginalPosterior x a b lam))) Set.univ := (rfl)
/-- Normalized joint posterior probability measure of $(\alpha, \lambda)$ on $(0, \infty)^2$. -/
def jointPosteriorMeasure {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) : Measure (ℝ × ℝ) :=
  ProbabilityTheory.cond ((volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).withDensity
    (fun p ↦ ENNReal.ofReal (jointPosterior x a b p.1 p.2))) Set.univ
/-- Definitional unfolding of `jointPosteriorMeasure`. -/
theorem jointPosteriorMeasure_def {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    jointPosteriorMeasure x a b = ProbabilityTheory.cond
      ((volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).withDensity
        (fun p ↦ ENNReal.ofReal (jointPosterior x a b p.1 p.2))) Set.univ := (rfl)
private theorem unnormMarginal_univ {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun lam ↦ ENNReal.ofReal (marginalPosterior x a b lam))) Set.univ =
      ENNReal.ofReal (∫ lam in Ioi 0, marginalPosterior x a b lam) := by
  have h_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] marginalPosterior x a b :=
    (ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦ (marginalPosterior_pos hx hna hlam).le
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h_int h_nn]
private theorem unnormJoint_univ {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    ((volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).withDensity
      (fun p ↦ ENNReal.ofReal (jointPosterior x a b p.1 p.2))) Set.univ =
      ENNReal.ofReal (∫ lam in Ioi 0, marginalPosterior x a b lam) := by
  have h_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))]
      (fun p : ℝ × ℝ ↦ jointPosterior x a b p.1 p.2) :=
    (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun p hp ↦
      (jointPosterior_pos hx hp.1 hp.2).le
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_jointPosterior_Ioi_prod_of_marginal hx hna h_int) h_nn,
    integral_jointPosterior_Ioi_prod_of_integrable hx hna h_int]
private theorem isProbabilityMeasure_marginalPosteriorMeasure_of_integrable {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    IsProbabilityMeasure (marginalPosteriorMeasure x a b) := by
  rw [marginalPosteriorMeasure_def]
  have h_mass := unnormMarginal_univ hx hna h_int
  have h_pos := integral_marginalPosterior_Ioi_pos_of_integrable hx hna h_int
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [h_mass]; exact (ENNReal.ofReal_pos.mpr h_pos).ne')
    (by rw [h_mass]; exact ENNReal.ofReal_ne_top)
/-- `marginalPosteriorMeasure x a b` is a probability measure under $n \ge 2$, non-constant
positive sample $x_i > 0$, $a \ge 1$, and $(b < 1 \land a - 1 < n) \lor (b = 1 \land a < n)$. -/
theorem isProbabilityMeasure_marginalPosteriorMeasure {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IsProbabilityMeasure (marginalPosteriorMeasure x a b) := by
  have : NeZero n := ⟨by omega⟩
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact isProbabilityMeasure_marginalPosteriorMeasure_of_integrable hx hna
    (integrableOn_marginalPosterior_Ioi hn hx hne ha h_cond)
/-- `marginalPosteriorMeasure x a b` is a probability measure for $a > 1$, any $n \ge 1$,
positive sample $x_i > 0$, and $(b < 1 \land a - 1 < n) \lor (b = 1 \land a < n)$. -/
theorem isProbabilityMeasure_marginalPosteriorMeasure_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a)
    (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IsProbabilityMeasure (marginalPosteriorMeasure x a b) := by
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact isProbabilityMeasure_marginalPosteriorMeasure_of_integrable hx hna
    (integrableOn_marginalPosterior_Ioi_of_one_lt hx ha h_cond)
private theorem isProbabilityMeasure_jointPosteriorMeasure_of_integrable {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    IsProbabilityMeasure (jointPosteriorMeasure x a b) := by
  rw [jointPosteriorMeasure_def]
  have h_mass := unnormJoint_univ hx hna h_int
  have h_pos := integral_marginalPosterior_Ioi_pos_of_integrable hx hna h_int
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [h_mass]; exact (ENNReal.ofReal_pos.mpr h_pos).ne')
    (by rw [h_mass]; exact ENNReal.ofReal_ne_top)
/-- `jointPosteriorMeasure x a b` is a probability measure under $n \ge 2$, non-constant positive
sample $x_i > 0$, $a \ge 1$, and $(b < 1 \land a - 1 < n) \lor (b = 1 \land a < n)$. -/
theorem isProbabilityMeasure_jointPosteriorMeasure {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IsProbabilityMeasure (jointPosteriorMeasure x a b) := by
  have : NeZero n := ⟨by omega⟩
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact isProbabilityMeasure_jointPosteriorMeasure_of_integrable hx hna
    (integrableOn_marginalPosterior_Ioi hn hx hne ha h_cond)
/-- `jointPosteriorMeasure x a b` is a probability measure for $a > 1$, any $n \ge 1$, positive
sample $x_i > 0$, and $(b < 1 \land a - 1 < n) \lor (b = 1 \land a < n)$. -/
theorem isProbabilityMeasure_jointPosteriorMeasure_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a)
    (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IsProbabilityMeasure (jointPosteriorMeasure x a b) := by
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact isProbabilityMeasure_jointPosteriorMeasure_of_integrable hx hna
    (integrableOn_marginalPosterior_Ioi_of_one_lt hx ha h_cond)
/-- Under posterior propriety, the marginal pushforward of `jointPosteriorMeasure x a b` along
the second coordinate $\lambda$ equals `marginalPosteriorMeasure x a b`. -/
theorem map_snd_jointPosteriorMeasure_eq_marginalPosteriorMeasure {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    (jointPosteriorMeasure x a b).map Prod.snd = marginalPosteriorMeasure x a b := by
  let μM : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun lam ↦ ENNReal.ofReal (marginalPosterior x a b lam))
  let μJ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).withDensity
    (fun p ↦ ENNReal.ofReal (jointPosterior x a b p.1 p.2))
  have h_int_J := integrableOn_jointPosterior_Ioi_prod_of_marginal hx hna h_int
  have h_univ : μJ Set.univ = μM Set.univ :=
    (unnormJoint_univ hx hna h_int).trans (unnormMarginal_univ hx hna h_int).symm
  ext s hs
  rw [Measure.map_apply measurable_snd hs, jointPosteriorMeasure_def, marginalPosteriorMeasure_def]
  change (ProbabilityTheory.cond μJ Set.univ) (Prod.snd ⁻¹' s) =
    (ProbabilityTheory.cond μM Set.univ) s
  rw [ProbabilityTheory.cond_apply MeasurableSet.univ,
    ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter, Set.univ_inter, h_univ]
  congr 1; dsimp [μJ, μM]
  rw [withDensity_apply _ (measurable_snd hs), withDensity_apply _ hs]
  have h_set_eq : Prod.snd ⁻¹' s ∩ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = Ioi 0 ×ˢ (s ∩ Ioi 0) := by
    ext p; simp only [mem_inter_iff, mem_preimage, mem_prod]; tauto
  rw [Measure.restrict_restrict (measurable_snd hs), h_set_eq, Measure.restrict_restrict hs]
  have h_int_sub_J : IntegrableOn (fun p : ℝ × ℝ ↦ jointPosterior x a b p.1 p.2)
      (Ioi 0 ×ˢ (s ∩ Ioi 0)) := h_int_J.mono_set (Set.prod_mono_right Set.inter_subset_right)
  have h_nn_sub_J : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ (s ∩ Ioi (0 : ℝ)))]
      (fun p : ℝ × ℝ ↦ jointPosterior x a b p.1 p.2) :=
    (ae_restrict_mem (measurableSet_Ioi.prod (hs.inter measurableSet_Ioi))).mono fun p hp ↦
      (jointPosterior_pos hx hp.1 hp.2.2).le
  have h_nn_sub_M : 0 ≤ᵐ[volume.restrict (s ∩ Ioi (0 : ℝ))] marginalPosterior x a b :=
    (ae_restrict_mem (hs.inter measurableSet_Ioi)).mono fun lam hlam ↦
      (marginalPosterior_pos hx hna hlam.2).le
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_sub_J h_nn_sub_J,
    ← ofReal_integral_eq_lintegral_ofReal (h_int.mono_set Set.inter_subset_right) h_nn_sub_M]
  congr 1
  have h_meas_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ (s ∩ Ioi 0)) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (s ∩ Ioi (0 : ℝ))) :=
    (Measure.prod_restrict (μ := volume) (ν := volume) (Ioi (0 : ℝ)) (s ∩ Ioi (0 : ℝ))).symm
  rw [IntegrableOn, h_meas_eq] at h_int_sub_J
  change ∫ p, jointPosterior x a b p.1 p.2
    ∂(volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ (s ∩ Ioi 0)) = _
  rw [h_meas_eq, integral_prod_symm _ h_int_sub_J]
  exact setIntegral_congr_fun (hs.inter measurableSet_Ioi) fun lam hlam ↦
    integral_jointPosterior_alpha hx hna hlam.2

/-! ### Section 3: Boundary counterexamples at $b = 1, n = a$ and constant samples -/

/-- At the boundary $b = 1$ and $n = a = 2$, $x = (1, 2)$ satisfies $n \ge 2, x_i > 0, x_0 \neq
x_1, a \ge 1, b \le 1, n > a - 1$, yet $\pi(\lambda \mid \bm{X})$ is not integrable on
$(0, \infty)$. -/
theorem not_integrableOn_marginalPosterior_b_one_n_eq_a :
    ¬ IntegrableOn (marginalPosterior ![(1 : ℝ), 2] 2 1) (Ioi 0) := by
  intro h_int
  have hx : ∀ i : Fin 2, 0 < (![(1 : ℝ), 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hna : (0 : ℝ) < (2 : ℕ) - (2 : ℝ) + 1 := by norm_num
  have h_pointwise : ∀ {lam : ℝ}, lam ∈ Ioc (0 : ℝ) (1 / 4) →
      (exp (-1) / 8) * (1 / (lam * (-log lam))) ≤
        marginalPosterior ![(1 : ℝ), 2] 2 1 lam := fun {lam} ⟨hlam, hlam_le⟩ ↦ by
    have hlog_neg : log lam < 0 := log_neg hlam (by linarith)
    have h_neg_log_pos : 0 < -log lam := neg_pos.mpr hlog_neg
    have h_sq1 : lam ^ 2 < 1 - exp (-lam * 1) := by
      rw [mul_one]; exact (by nlinarith : lam ^ 2 < lam - lam ^ 2 / 2).trans
        (sub_half_sq_lt_one_sub_exp_neg hlam)
    have h_sq2 : lam ^ 2 < 1 - exp (-lam * 2) := by
      rw [show -lam * 2 = -(2 * lam) by ring]
      exact (by nlinarith : lam ^ 2 < 2 * lam - (2 * lam) ^ 2 / 2).trans
        (sub_half_sq_lt_one_sub_exp_neg (mul_pos zero_lt_two hlam))
    have h_rate_lt : posteriorAlphaRate ![(1 : ℝ), 2] lam < 4 * (-log lam) := by
      rw [posteriorAlphaRate_eq_sum_neg_log, Fin.sum_univ_two]
      have h_log_sq : log (lam ^ 2) = 2 * log lam := by rw [sq, log_mul hlam.ne' hlam.ne']; ring
      have h1 := log_lt_log (sq_pos_of_pos hlam) h_sq1
      have h2 := log_lt_log (sq_pos_of_pos hlam) h_sq2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have h_prod_ge :
        1 / (2 * lam ^ 2) ≤ ∏ i : Fin 2, (1 - exp (-lam * ![(1 : ℝ), 2] i))⁻¹ := by
      rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : 1 - exp (-lam * 1) < lam := by simpa using one_sub_exp_neg_lt hlam
      have h2 : 1 - exp (-lam * 2) < 2 * lam := by
        have h := one_sub_exp_neg_lt (mul_pos zero_lt_two hlam)
        rwa [show -(2 * lam) = -lam * 2 by ring] at h
      have hi1 : lam⁻¹ ≤ (1 - exp (-lam * 1))⁻¹ :=
        ((inv_lt_inv₀ hlam (one_sub_exp_neg_mul_pos hlam zero_lt_one)).mpr h1).le
      have hi2 : (2 * lam)⁻¹ ≤ (1 - exp (-lam * 2))⁻¹ := ((inv_lt_inv₀ (mul_pos zero_lt_two hlam)
          (one_sub_exp_neg_mul_pos hlam zero_lt_two)).mpr h2).le
      have h_mul := mul_le_mul hi1 hi2 (by positivity)
        (inv_nonneg.mpr (one_sub_exp_neg_mul_pos hlam zero_lt_one).le)
      refine le_trans (le_of_eq ?_) h_mul; field_simp [hlam.ne']
    have h_exp_ge : exp (-1) ≤ exp (-lam * ∑ i : Fin 2, ![(1 : ℝ), 2] i) := by
      rw [Fin.sum_univ_two, exp_le_exp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    rw [marginalPosterior_def, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
      show ((2 : ℕ) : ℝ) - 2 + 1 = 1 by norm_num, rpow_one, rpow_one, Gamma_one]
    have h_rate_inv : 1 / (4 * (-log lam)) ≤ 1 / posteriorAlphaRate ![(1 : ℝ), 2] lam :=
      one_div_le_one_div_of_le (posteriorAlphaRate_pos hx hlam) h_rate_lt.le
    have h_prod_nonneg : 0 ≤ ∏ i : Fin 2, (1 - exp (-lam * ![(1 : ℝ), 2] i))⁻¹ :=
      Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (one_sub_exp_neg_mul_pos hlam (hx i)).le
    have h_first := mul_le_mul (mul_le_mul_of_nonneg_left h_exp_ge hlam.le) h_prod_ge
      (by positivity) (mul_nonneg hlam.le (exp_pos _).le)
    have h_m := mul_le_mul h_first h_rate_inv (by positivity)
      (mul_nonneg (mul_nonneg hlam.le (exp_pos _).le) h_prod_nonneg)
    refine le_trans (le_of_eq ?_) h_m; field_simp [hlam.ne', h_neg_log_pos.ne']; ring
  let I : ℝ := ∫ lam in Ioi 0, marginalPosterior ![(1 : ℝ), 2] 2 1 lam
  let c : ℝ := exp (-1) / 8
  have hc_pos : 0 < c := by positivity
  have hlog4_pos : 0 < -log (1 / 4 : ℝ) := neg_pos.mpr (log_neg (by norm_num) (by norm_num))
  let R : ℝ := |I| / c + 1 + log (-log (1 / 4 : ℝ))
  let ε : ℝ := exp (-exp R)
  have hε_pos : 0 < ε := exp_pos _
  have hR_gt : log (-log (1 / 4 : ℝ)) < R := by
    dsimp [R]; have : 0 ≤ |I| / c := div_nonneg (abs_nonneg I) hc_pos.le; linarith
  have hε_lt : ε < 1 / 4 := by
    have h1 : -log (1 / 4 : ℝ) < exp R := (log_lt_iff_lt_exp hlog4_pos).mp hR_gt
    have h2 : exp (-exp R) < exp (log (1 / 4 : ℝ)) := exp_lt_exp.mpr (by linarith)
    dsimp [ε]; rwa [exp_log (by norm_num)] at h2
  have h_deriv : ∀ t ∈ Icc ε (1 / 4),
      HasDerivAt (fun u : ℝ ↦ -log (-log u)) (1 / (t * (-log t))) t := fun t ht ↦ by
    have ht_pos : 0 < t := hε_pos.trans_le ht.1
    have hlog_neg : log t < 0 := log_neg ht_pos (ht.2.trans_lt (by norm_num))
    have h_inner : HasDerivAt (fun u : ℝ ↦ -log u) (-t⁻¹) t := (hasDerivAt_log ht_pos.ne').neg
    convert (h_inner.log (neg_pos.mpr hlog_neg).ne').neg using 1
    field_simp [ht_pos.ne', (neg_pos.mpr hlog_neg).ne']
  have h_F_cont : ContinuousOn (fun u : ℝ ↦ -log (-log u)) (Icc ε (1 / 4)) :=
    fun t ht ↦ (h_deriv t ht).continuousAt.continuousWithinAt
  have h_g_cont : ContinuousOn (fun u : ℝ ↦ 1 / (u * (-log u))) (Icc ε (1 / 4)) :=
    continuousOn_const.div (continuousOn_id.mul
      (continuousOn_log.mono fun t (ht : t ∈ Icc ε (1 / 4)) ↦ (hε_pos.trans_le ht.1).ne').neg)
      fun t ht ↦ mul_ne_zero (hε_pos.trans_le ht.1).ne'
        (neg_pos.mpr (log_neg (hε_pos.trans_le ht.1) (ht.2.trans_lt (by norm_num)))).ne'
  have h_ftc : ∫ t in Ioc ε (1 / 4), 1 / (t * (-log t)) = |I| / c + 1 := by
    rw [← intervalIntegral.integral_of_le hε_lt.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε_lt.le h_F_cont
        (fun t ht ↦ h_deriv t (Ioo_subset_Icc_self ht))
        (h_g_cont.intervalIntegrable_of_Icc hε_lt.le)]
    have h_log_ε : -log (-log ε) = -R := by dsimp [ε]; rw [log_exp, neg_neg, log_exp]
    rw [h_log_ε]; dsimp [R]; ring
  have h_sub_Ioi_ε : Ioc ε (1 / 4) ⊆ Ioi (0 : ℝ) :=
    Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hε_pos.le)
  have h_int_lower : |I| + c ≤ ∫ t in Ioc ε (1 / 4), marginalPosterior ![(1 : ℝ), 2] 2 1 t := by
    have h_mono : ∫ t in Ioc ε (1 / 4), c * (1 / (t * (-log t))) ≤
        ∫ t in Ioc ε (1 / 4), marginalPosterior ![(1 : ℝ), 2] 2 1 t :=
      setIntegral_mono_on ((h_g_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul c)
        (h_int.mono_set h_sub_Ioi_ε) measurableSet_Ioc fun t ht ↦
          h_pointwise ⟨hε_pos.trans ht.1, ht.2⟩
    rw [integral_const_mul, h_ftc] at h_mono
    have h_eq : c * (|I| / c + 1) = |I| + c := by field_simp [hc_pos.ne']
    linarith
  have h_int_upper : ∫ t in Ioc ε (1 / 4), marginalPosterior ![(1 : ℝ), 2] 2 1 t ≤ I :=
    setIntegral_mono_set h_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (marginalPosterior_pos hx hna ht).le)
      h_sub_Ioi_ε.eventuallySubset
  linarith [le_abs_self I]
/-- When all sample observations are equal ($x_i = c > 0$ for all $i \in \mathrm{Fin}\,n$), $a =
1$, and $b \le 1$, $\pi(\lambda \mid \bm{X})$ is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_marginalPosterior_of_all_eq {n : ℕ} [NeZero n]
    {c : ℝ} (hc : 0 < c) {b : ℝ} (hb : b ≤ 1) :
    ¬ IntegrableOn (marginalPosterior (fun _ : Fin n ↦ c) 1 b) (Ioi 0) := by
  intro h_int
  have hx : ∀ i : Fin n, 0 < (fun _ : Fin n ↦ c) i := fun _ ↦ hc
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hna : 0 < (n : ℝ) - 1 + 1 := by linarith
  let K : ℝ := Gamma (n : ℝ) / (n : ℝ) ^ (n : ℝ)
  have hK_pos : 0 < K := div_pos (Gamma_pos_of_pos hn_pos) (rpow_pos_of_pos hn_pos _)
  have h_lower : ∀ {lam : ℝ}, 1 ≤ lam → K ≤ marginalPosterior (fun _ : Fin n ↦ c) 1 b lam :=
    fun {lam} hlam_ge ↦ by
    have hlam : 0 < lam := zero_lt_one.trans_le hlam_ge
    let y : ℝ := -log (1 - exp (-lam * c))
    have hy_le : y ≤ exp (-lam * c) / (1 - exp (-lam * c)) := by
      have h_exp_y : exp y = (1 - exp (-lam * c))⁻¹ := by
        dsimp [y]; rw [exp_neg, exp_log (one_sub_exp_neg_mul_pos hlam hc)]
      have h1 : y + 1 ≤ (1 - exp (-lam * c))⁻¹ := h_exp_y ▸ add_one_le_exp y
      have h_pos : 0 < 1 - exp (-lam * c) := one_sub_exp_neg_mul_pos hlam hc
      rw [le_div_iff₀ h_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 h_pos.le; rw [inv_mul_cancel₀ h_pos.ne'] at h2
      linarith
    have h_rate_le : posteriorAlphaRate (fun _ : Fin n ↦ c) lam ≤
        (n : ℝ) * (exp (-lam * c) / (1 - exp (-lam * c))) := by
      rw [posteriorAlphaRate_eq_sum_neg_log, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left hy_le hn_pos.le
    rw [marginalPosterior_def, sub_add_cancel]
    have h_sum_c : (∑ _i : Fin n, c) = (n : ℝ) * c := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h_prod_c : (∏ _i : Fin n, (1 - exp (-lam * c))⁻¹) =
        ((1 - exp (-lam * c)) ^ (n : ℝ))⁻¹ := by
      rw [Finset.prod_const, Finset.card_fin, inv_pow, rpow_natCast]
    have h_exp_rpow : exp (-lam * ((n : ℝ) * c)) = (exp (-lam * c)) ^ (n : ℝ) := by
      rw [← exp_mul]; congr 1; ring
    rw [h_sum_c, h_prod_c, h_exp_rpow]
    have h_rpow_rate : (posteriorAlphaRate (fun _ : Fin n ↦ c) lam) ^ (n : ℝ) ≤
        (n : ℝ) ^ (n : ℝ) * ((exp (-lam * c)) ^ (n : ℝ) / (1 - exp (-lam * c)) ^ (n : ℝ)) := by
      have h_rhs : ((n : ℝ) * (exp (-lam * c) / (1 - exp (-lam * c)))) ^ (n : ℝ) =
          (n : ℝ) ^ (n : ℝ) * ((exp (-lam * c)) ^ (n : ℝ) / (1 - exp (-lam * c)) ^ (n : ℝ)) := by
        rw [mul_rpow hn_pos.le (div_nonneg (exp_pos _).le (one_sub_exp_neg_mul_pos hlam hc).le),
          div_rpow (exp_pos _).le (one_sub_exp_neg_mul_pos hlam hc).le]
      rw [← h_rhs]; exact rpow_le_rpow (posteriorAlphaRate_pos hx hlam).le h_rate_le hn_pos.le
    have h_lam_ge_one : 1 ≤ lam ^ ((n : ℝ) - b) := one_le_rpow hlam_ge (by linarith)
    have h_div_ge := div_le_div_of_nonneg_left (Gamma_pos_of_pos hn_pos).le
      (rpow_pos_of_pos (posteriorAlphaRate_pos hx hlam) (n : ℝ)) h_rpow_rate
    let E : ℝ := (exp (-lam * c)) ^ (n : ℝ)
    let D : ℝ := (1 - exp (-lam * c)) ^ (n : ℝ)
    have hE_pos : 0 < E := rpow_pos_of_pos (exp_pos _) _
    have hD_pos : 0 < D := rpow_pos_of_pos (one_sub_exp_neg_mul_pos hlam hc) _
    have hN_pos : 0 < (n : ℝ) ^ (n : ℝ) := rpow_pos_of_pos hn_pos _
    have h_cancel : E * D⁻¹ * (Gamma (n : ℝ) / ((n : ℝ) ^ (n : ℝ) * (E / D))) = K := by
      dsimp [K]; field_simp [hE_pos.ne', hD_pos.ne', hN_pos.ne']
    have h_rhs_ge := mul_le_mul_of_nonneg_left h_div_ge (by positivity : 0 ≤ E * D⁻¹)
    have h_m := mul_le_mul h_lam_ge_one h_rhs_ge (by positivity) (by positivity)
    rw [one_mul, h_cancel] at h_m; linarith
  let I : ℝ := ∫ lam in Ioi 0, marginalPosterior (fun _ : Fin n ↦ c) 1 b lam
  let M : ℝ := max 1 (|I| / K + 2)
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_gt : |I| / K + 1 ≤ M - 1 := by have : |I| / K + 2 ≤ M := le_max_right _ _; linarith
  have h_sub_Ioi : Ioc 1 M ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)
  have h_int_lower :
      |I| + K ≤ ∫ lam in Ioc 1 M, marginalPosterior (fun _ : Fin n ↦ c) 1 b lam := by
    have h_mono : ∫ _lam in Ioc 1 M, K ≤
        ∫ lam in Ioc 1 M, marginalPosterior (fun _ : Fin n ↦ c) 1 b lam :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (h_int.mono_set h_sub_Ioi) measurableSet_Ioc fun lam hlam ↦ h_lower hlam.1.le
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hM_ge_one, smul_eq_mul] at h_mono
    have h_mul := mul_le_mul_of_nonneg_right hM_gt hK_pos.le
    have h_eq : (|I| / K + 1) * K = |I| + K := by field_simp [hK_pos.ne']
    linarith
  have h_int_upper : ∫ lam in Ioc 1 M, marginalPosterior (fun _ : Fin n ↦ c) 1 b lam ≤ I :=
    setIntegral_mono_set h_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦
        (marginalPosterior_pos hx hna hlam).le)
      h_sub_Ioi.eventuallySubset
  linarith [le_abs_self I]
/-- Marginal integrability deduced from joint posterior integrability on $(0, \infty)^2$. -/
private theorem integrableOn_marginalPosterior_of_joint {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (fun p : ℝ × ℝ ↦ jointPosterior x a b p.1 p.2) (Ioi 0 ×ˢ Ioi 0)) :
    IntegrableOn (marginalPosterior x a b) (Ioi 0) := by
  have h_meas_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) :=
    (Measure.prod_restrict (Ioi (0 : ℝ)) (Ioi (0 : ℝ))).symm
  rw [IntegrableOn, h_meas_eq] at h_int
  have h_prod := (integrable_prod_iff'
    (measurable_jointPosterior_uncurry x a b).aestronglyMeasurable).mp h_int
  have h_outer : IntegrableOn
      (fun lam ↦ ∫ α in Ioi 0, ‖jointPosterior x a b α lam‖) (Ioi 0) :=
    ⟨h_prod.2.1, h_prod.2.2⟩
  refine h_outer.congr_fun ?_ measurableSet_Ioi
  intro lam hlam; dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioi fun α hα ↦
    Real.norm_of_nonneg (jointPosterior_pos hx hα hlam).le,
    integral_jointPosterior_alpha hx hna hlam]
/-- 2D joint posterior counterexample at $b = 1$ and $n = a = 2$ with $x = (1, 2)$:
$\pi(\alpha, \lambda \mid \bm{X})$ is not integrable on $(0, \infty) \times (0, \infty)$. -/
theorem not_integrableOn_jointPosterior_b_one_n_eq_a :
    ¬ IntegrableOn (fun p : ℝ × ℝ ↦ jointPosterior ![(1 : ℝ), 2] 2 1 p.1 p.2)
      (Ioi 0 ×ˢ Ioi 0) := by
  intro h_int
  have hx : ∀ i : Fin 2, 0 < (![(1 : ℝ), 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hna : (0 : ℝ) < (2 : ℕ) - (2 : ℝ) + 1 := by norm_num
  exact not_integrableOn_marginalPosterior_b_one_n_eq_a
    (integrableOn_marginalPosterior_of_joint hx hna h_int)
/-- 2D joint posterior counterexample for constant samples $x_i = c > 0$, $a = 1$, and $b \le 1$:
$\pi(\alpha, \lambda \mid \bm{X})$ is not integrable on $(0, \infty) \times (0, \infty)$. -/
theorem not_integrableOn_jointPosterior_of_all_eq {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 < c)
    {b : ℝ} (hb : b ≤ 1) :
    ¬ IntegrableOn (fun p : ℝ × ℝ ↦ jointPosterior (fun _ : Fin n ↦ c) 1 b p.1 p.2)
      (Ioi 0 ×ˢ Ioi 0) := by
  intro h_int
  have hx : ∀ _i : Fin n, 0 < c := fun _ ↦ hc
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hna : 0 < (n : ℝ) - 1 + 1 := by linarith
  exact not_integrableOn_marginalPosterior_of_all_eq hc hb
    (integrableOn_marginalPosterior_of_joint hx hna h_int)

end Papers.arxiv_2309_13432
