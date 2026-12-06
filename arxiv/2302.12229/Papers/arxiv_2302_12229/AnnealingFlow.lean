module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Domingo-Enrich, Aram-Alexandre
   Pooladian, "An Explicit Expansion of the Kullback-Leibler Divergence along its Fisher-Rao
   Gradient Flow", arXiv:2302.12229 (v1), https://arxiv.org/abs/2302.12229v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12229.GibbsFirstVariation

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Simulated Annealing and Fisher–Rao Gradient Flow of the Kullback–Leibler Divergence

This module formalizes the linear-scaling simulated annealing path $(\mu_\tau)_{\tau \in [0, 1]}$
and the existence, explicit reparameterization, and uniqueness of the Fisher–Rao gradient flow of
the Kullback–Leibler divergence on `EuclideanSpace ℝ (Fin d)` from Sections 2.2.2, 2.3, and
Appendix A of Domingo-Enrich and Pooladian (`arXiv:2302.12229v1`).

## Main declarations

* `Papers.arxiv_2302_12229.annealedPotential`, `Papers.arxiv_2302_12229.annealedPartition`,
  `Papers.arxiv_2302_12229.annealedDensity`, `Papers.arxiv_2302_12229.annealedMeasure`,
  `Papers.arxiv_2302_12229.hasDerivAt_annealedDensity`,
  `Papers.arxiv_2302_12229.hasDerivAt_annealedDensity_eq_div_one_sub`: simulated annealing path
  with linear scaling and its time-derivative identities.
* `Papers.arxiv_2302_12229.IsFisherRaoKLFlow`,
  `Papers.arxiv_2302_12229.klDiv_withDensity_gibbsMeasure_ne_top`,
  `Papers.arxiv_2302_12229.log_div_gibbsDensity_sub_toReal_klDiv`,
  `Papers.arxiv_2302_12229.IsFisherRaoKLFlow.hasDerivAt_birthDeath`,
  `Papers.arxiv_2302_12229.fisherRaoDensity`, `Papers.arxiv_2302_12229.fisherRaoMeasure`,
  `Papers.arxiv_2302_12229.isFisherRaoKLFlow_fisherRaoDensity`,
  `Papers.arxiv_2302_12229.IsFisherRaoKLFlow.eq_of_nonneg`,
  `Papers.arxiv_2302_12229.IsFisherRaoKLFlow.eqOn_Ici`,
  `Papers.arxiv_2302_12229.fisherRaoKLFlow_eq_fisherRaoDensity`,
  `Papers.arxiv_2302_12229.fisherRaoKLFlow_eq_annealedDensity`,
  `Papers.arxiv_2302_12229.withDensity_fisherRaoKLFlow_eq_fisherRaoMeasure`: existence, explicit
  simulated-annealing representation, and uniqueness of the Fisher–Rao gradient flow of KL
  divergence.

## Source correspondence

* Section 2.2.2 (`main.tex:188-206`) in `main.tex`.
* Section 2.3 (`main.tex:221-267`, Proposition 1) in `main.tex`.
* Appendix A Proposition 4 (`main.tex:462-485`) in `main.tex`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_12229

/-! ### Simulated annealing dynamics with linear scaling -/

section SimulatedAnnealing

/-- Linearly interpolated potential $V_\tau(x) = \tau (V_*(x) - V_0(x)) + V_0(x)$ along the
simulated annealing path. -/
@[expose]
def annealedPotential {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  τ * (Vstar x - V₀ x) + V₀ x

/-- Partition function $Z_\tau = \int_{\mathbb{R}^d} e^{-V_\tau(x)} \, dx$ along the simulated
annealing path. -/
@[expose]
noncomputable def annealedPartition {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) : ℝ :=
  gibbsPartition (annealedPotential V₀ Vstar τ)

/-- Normalized probability density $\mu_\tau(x) = e^{-V_\tau(x)} / Z_\tau$ along the simulated
annealing path. -/
@[expose]
noncomputable def annealedDensity {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gibbsDensity (annealedPotential V₀ Vstar τ) x

/-- Simulated annealing probability measure $\mu_\tau \propto e^{-V_\tau}$ on $\mathbb{R}^d$. -/
@[expose]
noncomputable def annealedMeasure {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  gibbsMeasure (annealedPotential V₀ Vstar τ)

/-- Definitional unfolding of `annealedPotential`. -/
theorem annealedPotential_def {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annealedPotential V₀ Vstar τ x = τ * (Vstar x - V₀ x) + V₀ x := rfl

/-- Definitional unfolding of `annealedPartition`. -/
theorem annealedPartition_def {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) :
    annealedPartition V₀ Vstar τ = gibbsPartition (annealedPotential V₀ Vstar τ) := rfl

/-- Definitional unfolding of `annealedDensity`. -/
theorem annealedDensity_def {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annealedDensity V₀ Vstar τ x = gibbsDensity (annealedPotential V₀ Vstar τ) x := rfl

/-- Definitional unfolding of `annealedMeasure`. -/
theorem annealedMeasure_def {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) :
    annealedMeasure V₀ Vstar τ = gibbsMeasure (annealedPotential V₀ Vstar τ) := rfl

@[simp, grind =]
theorem annealedPotential_zero {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    annealedPotential V₀ Vstar 0 x = V₀ x := by
  simp [annealedPotential_def]

@[simp, grind =]
theorem annealedPotential_one {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    annealedPotential V₀ Vstar 1 x = Vstar x := by
  simp [annealedPotential_def]

@[simp, grind =]
theorem annealedPartition_zero {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    annealedPartition V₀ Vstar 0 = gibbsPartition V₀ := by
  simp [annealedPartition_def, gibbsPartition_def]

@[simp, grind =]
theorem annealedPartition_one {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    annealedPartition V₀ Vstar 1 = gibbsPartition Vstar := by
  simp [annealedPartition_def, gibbsPartition_def]

@[simp, grind =]
theorem annealedDensity_zero {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    annealedDensity V₀ Vstar 0 x = gibbsDensity V₀ x := by
  simp [annealedDensity_def, gibbsDensity_def, ← annealedPartition_def]

@[simp, grind =]
theorem annealedDensity_one {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    annealedDensity V₀ Vstar 1 x = gibbsDensity Vstar x := by
  simp [annealedDensity_def, gibbsDensity_def, ← annealedPartition_def]

@[simp, grind =]
theorem annealedMeasure_zero {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    annealedMeasure V₀ Vstar 0 = gibbsMeasure V₀ := by
  simp [annealedMeasure_def, gibbsMeasure_def]

@[simp, grind =]
theorem annealedMeasure_one {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    annealedMeasure V₀ Vstar 1 = gibbsMeasure Vstar := by
  simp [annealedMeasure_def, gibbsMeasure_def]

/-- Convexity bound for the unnormalized annealed Boltzmann weight along $\tau \in [0, 1]$:
`exp (-annealedPotential V₀ Vstar τ x) ≤ (1 - τ) * exp (-V₀ x) + τ * exp (-Vstar x)`. -/
theorem exp_neg_annealedPotential_le {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-annealedPotential V₀ Vstar τ x) ≤
      (1 - τ) * Real.exp (-V₀ x) + τ * Real.exp (-Vstar x) := by
  have heq : -annealedPotential V₀ Vstar τ x = (1 - τ) • (-V₀ x) + τ • (-Vstar x) := by
    rw [annealedPotential_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [heq]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _)
    (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)

/-- Uniform $\tau$-independent upper bound along $\tau \in [0, 1]$:
`exp (-annealedPotential V₀ Vstar τ x) ≤ exp (-V₀ x) + exp (-Vstar x)`. -/
theorem exp_neg_annealedPotential_le_add {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-annealedPotential V₀ Vstar τ x) ≤ Real.exp (-V₀ x) + Real.exp (-Vstar x) := by
  refine (exp_neg_annealedPotential_le V₀ Vstar hτ x).trans ?_
  have h1 : (1 - τ) * Real.exp (-V₀ x) ≤ 1 * Real.exp (-V₀ x) :=
    mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (Real.exp_pos _).le
  have h2 : τ * Real.exp (-Vstar x) ≤ 1 * Real.exp (-Vstar x) :=
    mul_le_mul_of_nonneg_right hτ.2 (Real.exp_pos _).le
  linarith

/-- Lebesgue integrability of the annealed Boltzmann weight
`x ↦ exp (-annealedPotential V₀ Vstar τ x)` for every $\tau \in [0, 1]$. -/
theorem integrable_exp_neg_annealedPotential {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    Integrable (fun x ↦ Real.exp (-annealedPotential V₀ Vstar τ x)) volume := by
  have hV₀_m := aemeasurable_of_integrable_exp_neg hV₀
  have hVstar_m := aemeasurable_of_integrable_exp_neg hVstar
  have hae : AEStronglyMeasurable (fun x ↦ Real.exp (-annealedPotential V₀ Vstar τ x)) volume := by
    have hpot : AEMeasurable (fun x ↦ -annealedPotential V₀ Vstar τ x) volume :=
      ((aemeasurable_const.mul (hVstar_m.sub hV₀_m)).add hV₀_m).neg
    exact hpot.exp.aestronglyMeasurable
  refine (hV₀.add hVstar).mono' hae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_annealedPotential_le_add V₀ Vstar hτ x

/-- Positivity of the annealed partition function `annealedPartition V₀ Vstar τ` for
$\tau \in [0, 1]$. -/
theorem annealedPartition_pos {d : ℕ} {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    0 < annealedPartition V₀ Vstar τ := by
  rw [annealedPartition_def]
  exact gibbsPartition_pos (integrable_exp_neg_annealedPotential hV₀ hVstar hτ)

/-- Positivity of the annealed density `annealedDensity V₀ Vstar τ x` for $\tau \in [0, 1]$. -/
theorem annealedDensity_pos {d : ℕ} {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    0 < annealedDensity V₀ Vstar τ x := by
  rw [annealedDensity_def]
  exact gibbsDensity_pos (integrable_exp_neg_annealedPotential hV₀ hVstar hτ) x

/-- `annealedMeasure V₀ Vstar τ` is a probability measure for every $\tau \in [0, 1]$. -/
theorem isProbabilityMeasure_annealedMeasure {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (annealedMeasure V₀ Vstar τ) := by
  rw [annealedMeasure_def]
  exact isProbabilityMeasure_gibbsMeasure (integrable_exp_neg_annealedPotential hV₀ hVstar hτ)

/-- Log-density identity along the simulated annealing path for $\tau \in [0, 1]$. -/
theorem log_annealedDensity {d : ℕ} {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (annealedDensity V₀ Vstar τ x) =
      -τ * (Vstar x - V₀ x) - V₀ x - Real.log (annealedPartition V₀ Vstar τ) := by
  rw [annealedDensity_def, log_gibbsDensity (integrable_exp_neg_annealedPotential hV₀ hVstar hτ),
    annealedPotential_def, annealedPartition_def]
  ring

/-- Continuity of the annealed partition function $\tau \mapsto Z_\tau$ on $[0, 1]$. -/
theorem continuousOn_annealedPartition {d : ℕ} {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume) :
    ContinuousOn (fun τ ↦ annealedPartition V₀ Vstar τ) (Set.Icc 0 1) := by
  simp_rw [annealedPartition_def, gibbsPartition_def]
  refine continuousOn_of_dominated (bound := fun x ↦ Real.exp (-V₀ x) + Real.exp (-Vstar x))
    (fun τ hτ ↦ (integrable_exp_neg_annealedPotential hV₀ hVstar hτ).aestronglyMeasurable)
    (fun τ hτ ↦ Filter.Eventually.of_forall fun x ↦ ?_) (hV₀.add hVstar)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_neg_annealedPotential_le_add V₀ Vstar hτ x
  · refine Continuous.continuousOn ?_
    simp_rw [annealedPotential_def]
    fun_prop

/-- Continuity of the annealed density $\tau \mapsto \mu_\tau(x)$ on $[0, 1]$ at every point $x$.
-/
theorem continuousOn_annealedDensity {d : ℕ} {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun τ ↦ annealedDensity V₀ Vstar τ x) (Set.Icc 0 1) := by
  simp_rw [annealedDensity_def, gibbsDensity_def, ← annealedPartition_def]
  refine ContinuousOn.div ?_ (continuousOn_annealedPartition hV₀ hVstar)
    (fun τ hτ ↦ (annealedPartition_pos hV₀ hVstar hτ).ne')
  refine Continuous.continuousOn ?_
  simp_rw [annealedPotential_def]
  fun_prop

private lemma abs_sub_mul_exp_neg_annealedPotential_le {d : ℕ}
    (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    let η : ℝ := min τ (1 - τ) / 2
    0 < η ∧
      Metric.ball τ η ⊆ Set.Icc 0 1 ∧
      ∀ s ∈ Metric.ball τ η, ∀ x,
        |(Vstar x - V₀ x) * Real.exp (-annealedPotential V₀ Vstar s x)| ≤
          2 * η⁻¹ * (Real.exp (-V₀ x) + Real.exp (-Vstar x)) := by
  intro η
  have hη : 0 < η := by
    dsimp [η]
    exact half_pos (lt_min hτ.1 (sub_pos.2 hτ.2))
  have hball_sub : Metric.ball τ η ⊆ Set.Icc 0 1 := by
    intro s hs
    have hs_abs : |s - τ| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hη_le1 : η ≤ τ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hη_le2 : η ≤ (1 - τ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [neg_abs_le (s - τ)], by linarith [le_abs_self (s - τ)]⟩
  refine ⟨hη, hball_sub, fun s hs x ↦ ?_⟩
  have hs_abs : |s - τ| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  have hη_le1 : η ≤ τ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hη_le2 : η ≤ (1 - τ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hs_lo : s - η ∈ Set.Icc 0 1 :=
    ⟨by linarith [neg_abs_le (s - τ)], by linarith [le_abs_self (s - τ), hτ.2]⟩
  have hs_hi : s + η ∈ Set.Icc 0 1 :=
    ⟨by linarith [neg_abs_le (s - τ), hτ.1], by linarith [le_abs_self (s - τ)]⟩
  set u : ℝ := Vstar x - V₀ x
  have hu_le : |η * u| ≤ Real.exp (η * u) + Real.exp (-η * u) := by
    rcases le_total (η * u) 0 with h | h
    · rw [abs_of_nonpos h]
      linarith [Real.add_one_le_exp (-η * u), Real.exp_pos (η * u)]
    · rw [abs_of_nonneg h]
      linarith [Real.add_one_le_exp (η * u), Real.exp_pos (-η * u)]
  have hmul_eq : |u| * Real.exp (-annealedPotential V₀ Vstar s x) =
      η⁻¹ * (|η * u| * Real.exp (-annealedPotential V₀ Vstar s x)) := by
    rw [abs_mul, abs_of_pos hη]
    field_simp [hη.ne']
  have hexp_split1 : Real.exp (η * u) * Real.exp (-annealedPotential V₀ Vstar s x) =
      Real.exp (-annealedPotential V₀ Vstar (s - η) x) := by
    rw [← Real.exp_add]
    congr 1
    simp only [annealedPotential_def, u]
    ring
  have hexp_split2 : Real.exp (-η * u) * Real.exp (-annealedPotential V₀ Vstar s x) =
      Real.exp (-annealedPotential V₀ Vstar (s + η) x) := by
    rw [← Real.exp_add]
    congr 1
    simp only [annealedPotential_def, u]
    ring
  rw [abs_mul, abs_of_pos (Real.exp_pos _), hmul_eq]
  calc η⁻¹ * (|η * u| * Real.exp (-annealedPotential V₀ Vstar s x))
      ≤ η⁻¹ * ((Real.exp (η * u) + Real.exp (-η * u)) *
          Real.exp (-annealedPotential V₀ Vstar s x)) := by
        gcongr
    _ = η⁻¹ * (Real.exp (-annealedPotential V₀ Vstar (s - η) x) +
          Real.exp (-annealedPotential V₀ Vstar (s + η) x)) := by
        rw [add_mul, hexp_split1, hexp_split2]
    _ ≤ η⁻¹ * ((Real.exp (-V₀ x) + Real.exp (-Vstar x)) +
          (Real.exp (-V₀ x) + Real.exp (-Vstar x))) := by
        gcongr
        · exact exp_neg_annealedPotential_le_add V₀ Vstar hs_lo x
        · exact exp_neg_annealedPotential_le_add V₀ Vstar hs_hi x
    _ = 2 * η⁻¹ * (Real.exp (-V₀ x) + Real.exp (-Vstar x)) := by ring

/-- Integrability of the potential difference `x ↦ Vstar x - V₀ x` under
`annealedMeasure V₀ Vstar τ` for every interior parameter $\tau \in (0, 1)$, requiring only
integrability of $e^{-V_0}$ and $e^{-V_*}$. -/
theorem integrable_sub_potential_annealedMeasure {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Integrable (fun x ↦ Vstar x - V₀ x) (annealedMeasure V₀ Vstar τ) := by
  obtain ⟨hη, hball, hbnd⟩ := abs_sub_mul_exp_neg_annealedPotential_le V₀ Vstar hτ
  have hτ_mem : τ ∈ Set.Icc 0 1 := ⟨hτ.1.le, hτ.2.le⟩
  rw [annealedMeasure_def, gibbsMeasure_def,
    integrable_tilted_iff (integrable_exp_neg_annealedPotential hV₀ hVstar hτ_mem)]
  have hV₀_m := aemeasurable_of_integrable_exp_neg hV₀
  have hVstar_m := aemeasurable_of_integrable_exp_neg hVstar
  have hae : AEStronglyMeasurable
      (fun x ↦ Real.exp (-annealedPotential V₀ Vstar τ x) • (Vstar x - V₀ x)) volume := by
    have hpot : AEMeasurable (fun x ↦ -annealedPotential V₀ Vstar τ x) volume :=
      ((aemeasurable_const.mul (hVstar_m.sub hV₀_m)).add hV₀_m).neg
    exact (hpot.exp.mul (hVstar_m.sub hV₀_m)).aestronglyMeasurable
  refine ((hV₀.add hVstar).const_mul (2 * (min τ (1 - τ) / 2)⁻¹)).mono' hae ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [smul_eq_mul, Real.norm_eq_abs, mul_comm]
  exact hbnd τ (Metric.mem_ball_self hη) x

/-- Integrability of `x ↦ log (annealedDensity V₀ Vstar τ x) + Vstar x` under
`annealedMeasure V₀ Vstar τ` for every $\tau \in (0, 1)$. -/
theorem integrable_log_add_potential_annealedMeasure {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Integrable (fun x ↦ Real.log (annealedDensity V₀ Vstar τ x) + Vstar x)
      (annealedMeasure V₀ Vstar τ) := by
  have hτ_mem : τ ∈ Set.Icc 0 1 := ⟨hτ.1.le, hτ.2.le⟩
  have : IsProbabilityMeasure (annealedMeasure V₀ Vstar τ) :=
    isProbabilityMeasure_annealedMeasure hV₀ hVstar hτ_mem
  have heq : (fun x ↦ Real.log (annealedDensity V₀ Vstar τ x) + Vstar x) =
      fun x ↦ (1 - τ) * (Vstar x - V₀ x) - Real.log (annealedPartition V₀ Vstar τ) := by
    ext x
    rw [log_annealedDensity hV₀ hVstar hτ_mem x]
    ring
  rw [heq]
  exact ((integrable_sub_potential_annealedMeasure hV₀ hVstar hτ).const_mul (1 - τ)).sub
    (integrable_const _)

/-- Derivative of the annealed partition function $\tau \mapsto Z_\tau$ for $\tau \in (0, 1)$. -/
theorem hasDerivAt_annealedPartition {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    HasDerivAt (fun s ↦ annealedPartition V₀ Vstar s)
      (-annealedPartition V₀ Vstar τ *
        ∫ x, (Vstar x - V₀ x) ∂annealedMeasure V₀ Vstar τ) τ := by
  obtain ⟨hη, hball, hbnd⟩ := abs_sub_mul_exp_neg_annealedPotential_le V₀ Vstar hτ
  let η : ℝ := min τ (1 - τ) / 2
  have hτ_mem : τ ∈ Set.Icc 0 1 := ⟨hτ.1.le, hτ.2.le⟩
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    Real.exp (-annealedPotential V₀ Vstar s x)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    -(Vstar x - V₀ x) * Real.exp (-annealedPotential V₀ Vstar s x)
  have hV₀_m := aemeasurable_of_integrable_exp_neg hV₀
  have hVstar_m := aemeasurable_of_integrable_exp_neg hVstar
  have hF_meas : ∀ᶠ s in nhds τ, AEStronglyMeasurable (F s) volume := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hpot : AEMeasurable (fun x ↦ -annealedPotential V₀ Vstar s x) volume :=
      ((aemeasurable_const.mul (hVstar_m.sub hV₀_m)).add hV₀_m).neg
    exact hpot.exp.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' τ) volume := by
    have hpot : AEMeasurable (fun x ↦ -annealedPotential V₀ Vstar τ x) volume :=
      ((aemeasurable_const.mul (hVstar_m.sub hV₀_m)).add hV₀_m).neg
    exact ((hVstar_m.sub hV₀_m).neg.mul hpot.exp).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball τ η,
      ‖F' s x‖ ≤ 2 * η⁻¹ * (Real.exp (-V₀ x) + Real.exp (-Vstar x)) := by
    refine Filter.Eventually.of_forall fun x s hs ↦ ?_
    rw [Real.norm_eq_abs]
    have heq : |-(Vstar x - V₀ x) * Real.exp (-annealedPotential V₀ Vstar s x)| =
        |(Vstar x - V₀ x) * Real.exp (-annealedPotential V₀ Vstar s x)| := by
      rw [neg_mul, abs_neg]
    dsimp [F']
    rw [heq]
    exact hbnd s hs x
  have h_diff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball τ η,
      HasDerivAt (fun r ↦ F r x) (F' s x) s := by
    refine Filter.Eventually.of_forall fun x s _ ↦ ?_
    have hpot : HasDerivAt (fun r ↦ -annealedPotential V₀ Vstar r x) (-(Vstar x - V₀ x)) s := by
      have heq : (fun r ↦ -annealedPotential V₀ Vstar r x) =
          fun r ↦ -(r * (Vstar x - V₀ x) + V₀ x) := rfl
      rw [heq]
      convert (((hasDerivAt_id s).mul_const (Vstar x - V₀ x)).add_const (V₀ x)).neg using 1
      · ext r; simp
      · ring
    simpa [F, F', mul_comm] using hpot.exp
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ hη)
    hF_meas (integrable_exp_neg_annealedPotential hV₀ hVstar hτ_mem) hF'_meas h_bound
    ((hV₀.add hVstar).const_mul (2 * η⁻¹)) h_diff
  have hint_eq : ∫ x, F' τ x ∂volume =
      -annealedPartition V₀ Vstar τ * ∫ x, (Vstar x - V₀ x) ∂annealedMeasure V₀ Vstar τ := by
    rw [annealedMeasure_def, integral_gibbsMeasure]
    have hZ : annealedPartition V₀ Vstar τ ≠ 0 :=
      (annealedPartition_pos hV₀ hVstar hτ_mem).ne'
    have hrew : (fun x ↦ F' τ x) =
        fun x ↦ -annealedPartition V₀ Vstar τ *
          ((Vstar x - V₀ x) * gibbsDensity (annealedPotential V₀ Vstar τ) x) := by
      ext x
      dsimp [F']
      rw [gibbsDensity_def, ← annealedPartition_def]
      field_simp [hZ]
    rw [hrew, integral_const_mul]
  simpa [F, annealedPartition_def, gibbsPartition_def, hint_eq] using hmain.2

/-- Logarithmic derivative of the annealed partition function for $\tau \in (0, 1)$:
`HasDerivAt (fun s ↦ log (annealedPartition V₀ Vstar s))` at `τ`. -/
theorem hasDerivAt_log_annealedPartition {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    HasDerivAt (fun s ↦ Real.log (annealedPartition V₀ Vstar s))
      (-∫ x, (Vstar x - V₀ x) ∂annealedMeasure V₀ Vstar τ) τ := by
  have hτ_mem : τ ∈ Set.Icc 0 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hZ : annealedPartition V₀ Vstar τ ≠ 0 :=
    (annealedPartition_pos hV₀ hVstar hτ_mem).ne'
  convert (hasDerivAt_annealedPartition hV₀ hVstar hτ).log hZ using 1
  field_simp [hZ]

/-- **Eq. (16)** (`main.tex:234`): pointwise $\tau$-derivative of the annealed
density for $\tau \in (0, 1)$,
$\partial_\tau \mu_\tau(x) =
-(V_*(x) - V_0(x) - \langle V_* - V_0 \rangle_{\mu_\tau}) \mu_\tau(x)$. -/
theorem hasDerivAt_annealedDensity {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ annealedDensity V₀ Vstar s x)
      (-(Vstar x - V₀ x - ∫ y, (Vstar y - V₀ y) ∂annealedMeasure V₀ Vstar τ) *
        annealedDensity V₀ Vstar τ x) τ := by
  have hτ_mem : τ ∈ Set.Icc 0 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hZ_ne : annealedPartition V₀ Vstar τ ≠ 0 :=
    (annealedPartition_pos hV₀ hVstar hτ_mem).ne'
  have hnum : HasDerivAt (fun s ↦ Real.exp (-annealedPotential V₀ Vstar s x))
      (-(Vstar x - V₀ x) * Real.exp (-annealedPotential V₀ Vstar τ x)) τ := by
    have hpot : HasDerivAt (fun s ↦ -annealedPotential V₀ Vstar s x) (-(Vstar x - V₀ x)) τ := by
      have heq : (fun s ↦ -annealedPotential V₀ Vstar s x) =
          fun s ↦ -(s * (Vstar x - V₀ x) + V₀ x) := rfl
      rw [heq]
      convert (((hasDerivAt_id τ).mul_const (Vstar x - V₀ x)).add_const (V₀ x)).neg using 1
      · ext s; simp
      · ring
    simpa [mul_comm] using hpot.exp
  have hdiv := hnum.div (hasDerivAt_annealedPartition hV₀ hVstar hτ) hZ_ne
  convert hdiv using 1
  · ext s; simp [annealedDensity_def, gibbsDensity_def, annealedPartition_def]
  · rw [annealedDensity_def, gibbsDensity_def, ← annealedPartition_def]
    field_simp [hZ_ne]
    ring

/-- **Eq. (17)** (`main.tex:239-245`): centered log-density identity along the simulated
annealing path:
$\log \mu_\tau(x) + V_*(x) - \langle \log \mu_\tau + V_* \rangle_{\mu_\tau}
= (1 - \tau)(V_*(x) - V_0(x) - \langle V_* - V_0 \rangle_{\mu_\tau})$. -/
theorem log_annealedDensity_add_potential_sub_integral {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (annealedDensity V₀ Vstar τ x) + Vstar x -
        ∫ y, (Real.log (annealedDensity V₀ Vstar τ y) + Vstar y)
          ∂annealedMeasure V₀ Vstar τ =
      (1 - τ) * (Vstar x - V₀ x -
        ∫ y, (Vstar y - V₀ y) ∂annealedMeasure V₀ Vstar τ) := by
  have hτ_mem : τ ∈ Set.Icc 0 1 := ⟨hτ.1.le, hτ.2.le⟩
  have : IsProbabilityMeasure (annealedMeasure V₀ Vstar τ) :=
    isProbabilityMeasure_annealedMeasure hV₀ hVstar hτ_mem
  have hint_sub : Integrable (fun y ↦ Vstar y - V₀ y) (annealedMeasure V₀ Vstar τ) :=
    integrable_sub_potential_annealedMeasure hV₀ hVstar hτ
  have heq_y : (fun y ↦ Real.log (annealedDensity V₀ Vstar τ y) + Vstar y) =
      fun y ↦ (1 - τ) * (Vstar y - V₀ y) - Real.log (annealedPartition V₀ Vstar τ) := by
    ext y
    rw [log_annealedDensity hV₀ hVstar hτ_mem y]
    ring
  rw [heq_y, integral_sub (hint_sub.const_mul (1 - τ)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    log_annealedDensity hV₀ hVstar hτ_mem x]
  ring

/-- **Eq. (18)** (`main.tex:248-249`): Fisher–Rao-form $\tau$-derivative of the
annealed density for $\tau \in (0, 1)$:
$\partial_\tau \mu_\tau(x) = -\frac{1}{1-\tau} (\log \mu_\tau(x) + V_*(x) -
\langle \log \mu_\tau + V_* \rangle_{\mu_\tau}) \mu_\tau(x)$. -/
theorem hasDerivAt_annealedDensity_eq_div_one_sub {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ annealedDensity V₀ Vstar s x)
      (-(1 / (1 - τ)) * (Real.log (annealedDensity V₀ Vstar τ x) + Vstar x -
        ∫ y, (Real.log (annealedDensity V₀ Vstar τ y) + Vstar y)
          ∂annealedMeasure V₀ Vstar τ) * annealedDensity V₀ Vstar τ x) τ := by
  have h1τ : 1 - τ ≠ 0 := sub_ne_zero.2 hτ.2.ne'
  convert hasDerivAt_annealedDensity hV₀ hVstar hτ x using 1
  rw [log_annealedDensity_add_potential_sub_integral hV₀ hVstar hτ x]
  field_simp [h1τ]

end SimulatedAnnealing

/-! ### Fisher–Rao gradient flow of the Kullback–Leibler divergence -/

section FisherRaoFlow

/-- Predicate expressing that a time-indexed family of densities `ρ : ℝ → ℝ^d → ℝ` is a
solution of the Fisher–Rao gradient flow of the Kullback–Leibler divergence
with initial density `ρ₀` and target potential `V_*`. -/
@[expose]
def IsFisherRaoKLFlow {d : ℕ} (Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ρ 0 = ρ₀ ∧
  (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x, 0 < ρ t x) ∧
  (∀ ⦃t : ℝ⦄, 0 ≤ t → Integrable (ρ t) volume) ∧
  (∀ ⦃t : ℝ⦄, 0 ≤ t → ∫ x, ρ t x ∂volume = 1) ∧
  (∀ x, ContinuousOn (fun t ↦ ρ t x) (Set.Ici 0)) ∧
  (∀ ⦃t : ℝ⦄, 0 < t → Integrable (fun y ↦ (Real.log (ρ t y) + Vstar y) * ρ t y) volume) ∧
  (∀ ⦃t : ℝ⦄, 0 < t → ∀ x,
    HasDerivAt (fun s ↦ ρ s x)
      (-(Real.log (ρ t x) + Vstar x -
        ∫ y, (Real.log (ρ t y) + Vstar y) * ρ t y ∂volume) * ρ t x) t)

/-- Definitional unfolding of `IsFisherRaoKLFlow`. -/
theorem isFisherRaoKLFlow_def {d : ℕ} (Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFisherRaoKLFlow Vstar ρ₀ ρ ↔
      ρ 0 = ρ₀ ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x, 0 < ρ t x) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → Integrable (ρ t) volume) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∫ x, ρ t x ∂volume = 1) ∧
      (∀ x, ContinuousOn (fun t ↦ ρ t x) (Set.Ici 0)) ∧
      (∀ ⦃t : ℝ⦄, 0 < t → Integrable (fun y ↦ (Real.log (ρ t y) + Vstar y) * ρ t y) volume) ∧
      (∀ ⦃t : ℝ⦄, 0 < t → ∀ x,
        HasDerivAt (fun s ↦ ρ s x)
          (-(Real.log (ρ t x) + Vstar x -
            ∫ y, (Real.log (ρ t y) + Vstar y) * ρ t y ∂volume) * ρ t x) t) :=
  Iff.rfl

theorem IsFisherRaoKLFlow.eq_init {d : ℕ} {Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsFisherRaoKLFlow Vstar ρ₀ ρ) :
    ρ 0 = ρ₀ := h.1

theorem IsFisherRaoKLFlow.pos {d : ℕ} {Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsFisherRaoKLFlow Vstar ρ₀ ρ)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ρ t x := h.2.1 ht x

theorem IsFisherRaoKLFlow.integrable {d : ℕ} {Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsFisherRaoKLFlow Vstar ρ₀ ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (ρ t) volume := h.2.2.1 ht

theorem IsFisherRaoKLFlow.integral_eq_one {d : ℕ} {Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsFisherRaoKLFlow Vstar ρ₀ ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, ρ t x ∂volume = 1 := h.2.2.2.1 ht

theorem IsFisherRaoKLFlow.continuousOn {d : ℕ} {Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsFisherRaoKLFlow Vstar ρ₀ ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t ↦ ρ t x) (Set.Ici 0) := h.2.2.2.2.1 x

theorem IsFisherRaoKLFlow.integrable_log_add_mul {d : ℕ}
    {Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsFisherRaoKLFlow Vstar ρ₀ ρ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ (Real.log (ρ t y) + Vstar y) * ρ t y) volume := h.2.2.2.2.2.1 ht

theorem IsFisherRaoKLFlow.hasDerivAt {d : ℕ} {Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsFisherRaoKLFlow Vstar ρ₀ ρ)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ ρ s x)
      (-(Real.log (ρ t x) + Vstar x -
        ∫ y, (Real.log (ρ t y) + Vstar y) * ρ t y ∂volume) * ρ t x) t :=
  h.2.2.2.2.2.2 ht x

private lemma klDiv_withDensity_gibbsMeasure_aux {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ y, 0 < ρ y)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ y, ρ y ∂volume = 1)
    (hlog_int : Integrable (fun y ↦ (Real.log (ρ y) + Vstar y) * ρ y) volume) :
    let μ := volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y))
    IsProbabilityMeasure μ ∧
      μ ≪ gibbsMeasure Vstar ∧
      Integrable (llr μ (gibbsMeasure Vstar)) μ ∧
      ∫ y, llr μ (gibbsMeasure Vstar) y ∂μ =
        (∫ y, (Real.log (ρ y) + Vstar y) * ρ y ∂volume) + Real.log (gibbsPartition Vstar) := by
  intro μ
  have hρ_aem : AEMeasurable ρ volume := hρ_int.aemeasurable
  have hofReal_aem : AEMeasurable (fun y ↦ ENNReal.ofReal (ρ y)) volume := hρ_aem.ennreal_ofReal
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ fun y ↦ (hρ_pos y).le),
      hρ_one, ENNReal.ofReal_one]
  have hμ_ac_vol : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hμ_ac_π : μ ≪ gibbsMeasure Vstar :=
    hμ_ac_vol.trans (volume_absolutelyContinuous_gibbsMeasure hVstar)
  have hprobstar : IsProbabilityMeasure (gibbsMeasure Vstar) :=
    isProbabilityMeasure_gibbsMeasure hVstar
  have hrn_μ : μ.rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (ρ y) :=
    Measure.rnDeriv_withDensity₀ volume hofReal_aem
  have hrn_π : (gibbsMeasure Vstar).rnDeriv volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (gibbsDensity Vstar y) := by
    refine (rnDeriv_tilted_left_self (aemeasurable_of_integrable_exp_neg hVstar).neg).trans ?_
    filter_upwards [Measure.rnDeriv_self volume] with y _
    rfl
  have hdiv : μ.rnDeriv (gibbsMeasure Vstar) =ᵐ[volume]
      fun y ↦ μ.rnDeriv volume y / (gibbsMeasure Vstar).rnDeriv volume y :=
    (volume_absolutelyContinuous_gibbsMeasure hVstar).ae_le
      (Measure.rnDeriv_eq_div hμ_ac_vol (gibbsMeasure_absolutelyContinuous_volume Vstar))
  have hllr_vol : llr μ (gibbsMeasure Vstar) =ᵐ[volume]
      fun y ↦ Real.log (ρ y) + Vstar y + Real.log (gibbsPartition Vstar) := by
    filter_upwards [hdiv, hrn_μ, hrn_π] with y hy hy1 hy2
    rw [llr, hy, hy1, hy2, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (hρ_pos y).le,
      ENNReal.toReal_ofReal (gibbsDensity_pos hVstar y).le,
      Real.log_div (hρ_pos y).ne' (gibbsDensity_pos hVstar y).ne',
      log_gibbsDensity hVstar y]
    ring
  have hllr_μ : llr μ (gibbsMeasure Vstar) =ᵐ[μ]
      fun y ↦ Real.log (ρ y) + Vstar y + Real.log (gibbsPartition Vstar) :=
    hμ_ac_vol.ae_le hllr_vol
  have hprod_int : Integrable
      (fun y ↦ ρ y * (Real.log (ρ y) + Vstar y + Real.log (gibbsPartition Vstar))) volume := by
    have heq : (fun y ↦ ρ y * (Real.log (ρ y) + Vstar y + Real.log (gibbsPartition Vstar))) =
        fun y ↦ (Real.log (ρ y) + Vstar y) * ρ y + Real.log (gibbsPartition Vstar) * ρ y := by
      ext y; ring
    rw [heq]
    exact hlog_int.add (hρ_int.const_mul _)
  have h_int_llr : Integrable (llr μ (gibbsMeasure Vstar)) μ := by
    rw [integrable_congr hllr_μ]
    dsimp [μ]
    rw [integrable_withDensity_iff_integrable_smul₀' hofReal_aem
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hprod_int.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_pos y).le]
  have hint_eq : ∫ y, llr μ (gibbsMeasure Vstar) y ∂μ =
      (∫ y, (Real.log (ρ y) + Vstar y) * ρ y ∂volume) + Real.log (gibbsPartition Vstar) := by
    rw [integral_congr_ae hllr_μ]
    dsimp [μ]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hofReal_aem
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [smul_eq_mul]
    have hcongr : (fun y ↦ (ENNReal.ofReal (ρ y)).toReal *
        (Real.log (ρ y) + Vstar y + Real.log (gibbsPartition Vstar))) =
        fun y ↦ (Real.log (ρ y) + Vstar y) * ρ y + Real.log (gibbsPartition Vstar) * ρ y := by
      ext y
      rw [ENNReal.toReal_ofReal (hρ_pos y).le]
      ring
    rw [integral_congr_ae (ae_of_all _ fun y ↦ congrFun hcongr y),
      integral_add hlog_int (hρ_int.const_mul _), integral_const_mul, hρ_one, mul_one]
  exact ⟨hμ_prob, hμ_ac_π, h_int_llr, hint_eq⟩

/-- Finiteness of `klDiv (volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) (gibbsMeasure Vstar)`
under the regularity conditions of `IsFisherRaoKLFlow`. -/
theorem klDiv_withDensity_gibbsMeasure_ne_top {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ y, 0 < ρ y)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ y, ρ y ∂volume = 1)
    (hlog_int : Integrable (fun y ↦ (Real.log (ρ y) + Vstar y) * ρ y) volume) :
    klDiv (volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) (gibbsMeasure Vstar) ≠ ⊤ := by
  obtain ⟨_, hac, hint, _⟩ :=
    klDiv_withDensity_gibbsMeasure_aux hVstar hρ_pos hρ_int hρ_one hlog_int
  exact klDiv_ne_top hac hint

/-- **Birth–Death / Fisher–Rao velocity-field equivalence**: the Birth–Death rate
$\alpha_t(x) = \log(\rho_t(x)/\pi(x)) - \mathrm{KL}(\rho_t \Vert \pi)$ (Section 2.2.2) agrees
pointwise with $\log(\rho_t(x)) + V_*(x) - \langle \log \rho_t + V_* \rangle_{\rho_t}$ in
Eq. (12) (`main.tex:201`). -/
theorem log_div_gibbsDensity_sub_toReal_klDiv {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ y, 0 < ρ y)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ y, ρ y ∂volume = 1)
    (hlog_int : Integrable (fun y ↦ (Real.log (ρ y) + Vstar y) * ρ y) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (ρ x / gibbsDensity Vstar x) -
        (klDiv (volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) (gibbsMeasure Vstar)).toReal =
      Real.log (ρ x) + Vstar x - ∫ y, (Real.log (ρ y) + Vstar y) * ρ y ∂volume := by
  obtain ⟨hμ_prob, hac, hint, hint_eq⟩ :=
    klDiv_withDensity_gibbsMeasure_aux hVstar hρ_pos hρ_int hρ_one hlog_int
  have hπ_prob : IsProbabilityMeasure (gibbsMeasure Vstar) :=
    isProbabilityMeasure_gibbsMeasure hVstar
  rw [toReal_klDiv hac hint, probReal_univ, probReal_univ, add_sub_cancel_right, hint_eq,
    Real.log_div (hρ_pos x).ne' (gibbsDensity_pos hVstar x).ne', log_gibbsDensity hVstar x]
  ring

/-- Birth–Death form of the Fisher–Rao gradient flow: any solution `ρ`
satisfies $\partial_t \rho_t(x) = -(\log(\rho_t(x)/\pi(x)) - \mathrm{KL}(\rho_t \Vert \pi))
\rho_t(x)$ for every `t > 0`. -/
theorem IsFisherRaoKLFlow.hasDerivAt_birthDeath {d : ℕ}
    {Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar ρ₀ ρ)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ ρ s x)
      (-(Real.log (ρ t x / gibbsDensity Vstar x) -
        (klDiv (volume.withDensity (fun y ↦ ENNReal.ofReal (ρ t y)))
          (gibbsMeasure Vstar)).toReal) * ρ t x) t := by
  rw [log_div_gibbsDensity_sub_toReal_klDiv hVstar (hρ.pos ht.le) (hρ.integrable ht.le)
    (hρ.integral_eq_one ht.le) (hρ.integrable_log_add_mul ht) x]
  exact hρ.hasDerivAt ht x

/-- Explicit Fisher–Rao gradient flow density $\rho_t^{\mathrm{FR}}(x) = \mu_{1 - e^{-t}}(x)$
from **Proposition 1**. -/
@[expose]
noncomputable def fisherRaoDensity {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  annealedDensity V₀ Vstar (1 - Real.exp (-t)) x

/-- Explicit Fisher–Rao gradient flow probability measure $\mu_{1 - e^{-t}}$ on $\mathbb{R}^d$. -/
@[expose]
noncomputable def fisherRaoMeasure {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  annealedMeasure V₀ Vstar (1 - Real.exp (-t))

/-- Definitional unfolding of `fisherRaoDensity`. -/
theorem fisherRaoDensity_def {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fisherRaoDensity V₀ Vstar t x = annealedDensity V₀ Vstar (1 - Real.exp (-t)) x := rfl

/-- Definitional unfolding of `fisherRaoMeasure`. -/
theorem fisherRaoMeasure_def {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    fisherRaoMeasure V₀ Vstar t = annealedMeasure V₀ Vstar (1 - Real.exp (-t)) := rfl

@[simp, grind =]
theorem fisherRaoDensity_zero {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    fisherRaoDensity V₀ Vstar 0 = gibbsDensity V₀ := by
  ext x
  simp [fisherRaoDensity_def]

@[simp, grind =]
theorem fisherRaoMeasure_zero {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    fisherRaoMeasure V₀ Vstar 0 = gibbsMeasure V₀ := by
  simp [fisherRaoMeasure_def]

/-- Representation of `fisherRaoMeasure V₀ Vstar t` as Lebesgue measure weighted by
`fisherRaoDensity V₀ Vstar t`. -/
theorem fisherRaoMeasure_eq_withDensity {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) :
    fisherRaoMeasure V₀ Vstar t =
      volume.withDensity (fun x ↦ ENNReal.ofReal (fisherRaoDensity V₀ Vstar t x)) := by
  rw [fisherRaoMeasure_def, annealedMeasure_def, gibbsMeasure_eq_withDensity]
  rfl

/-- `fisherRaoMeasure V₀ Vstar t` is a probability measure for all `t ≥ 0`. -/
theorem isProbabilityMeasure_fisherRaoMeasure {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (fisherRaoMeasure V₀ Vstar t) := by
  rw [fisherRaoMeasure_def]
  have hτ : 1 - Real.exp (-t) ∈ Set.Icc 0 1 :=
    ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)),
      sub_le_self 1 (Real.exp_pos _).le⟩
  exact isProbabilityMeasure_annealedMeasure hV₀ hVstar hτ

/-- **Proposition 1**: the time-reparameterized simulated annealing
density `fisherRaoDensity V₀ Vstar` solves the Fisher–Rao gradient flow equation
starting from `gibbsDensity V₀`. -/
theorem isFisherRaoKLFlow_fisherRaoDensity {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume) :
    IsFisherRaoKLFlow Vstar (gibbsDensity V₀) (fisherRaoDensity V₀ Vstar) := by
  have hτ_Icc : ∀ ⦃t : ℝ⦄, 0 ≤ t → 1 - Real.exp (-t) ∈ Set.Icc 0 1 := fun t ht ↦
    ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)),
      sub_le_self 1 (Real.exp_pos _).le⟩
  have hτ_Ioo : ∀ ⦃t : ℝ⦄, 0 < t → 1 - Real.exp (-t) ∈ Set.Ioo 0 1 := fun t ht ↦
    ⟨sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)),
      sub_lt_self 1 (Real.exp_pos _)⟩
  refine ⟨fisherRaoDensity_zero V₀ Vstar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    exact annealedDensity_pos hV₀ hVstar (hτ_Icc ht) x
  · intro t ht
    rw [show fisherRaoDensity V₀ Vstar t =
        gibbsDensity (annealedPotential V₀ Vstar (1 - Real.exp (-t))) from
      funext (annealedDensity_def V₀ Vstar (1 - Real.exp (-t)))]
    exact integrable_gibbsDensity (integrable_exp_neg_annealedPotential hV₀ hVstar (hτ_Icc ht))
  · intro t ht
    rw [show fisherRaoDensity V₀ Vstar t =
        gibbsDensity (annealedPotential V₀ Vstar (1 - Real.exp (-t))) from
      funext (annealedDensity_def V₀ Vstar (1 - Real.exp (-t)))]
    exact integral_gibbsDensity (integrable_exp_neg_annealedPotential hV₀ hVstar (hτ_Icc ht))
  · intro x
    refine (continuousOn_annealedDensity hV₀ hVstar x).comp ?_ (fun t ht ↦ hτ_Icc ht)
    exact Continuous.continuousOn (by fun_prop)
  · intro t ht
    have hτ := hτ_Ioo ht
    have hint := integrable_log_add_potential_annealedMeasure hV₀ hVstar hτ
    rw [annealedMeasure_def, gibbsMeasure_def,
      integrable_tilted_iff
        (integrable_exp_neg_annealedPotential hV₀ hVstar (hτ_Icc ht.le))] at hint
    have hsmul := hint.const_mul (annealedPartition V₀ Vstar (1 - Real.exp (-t)))⁻¹
    refine hsmul.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, fisherRaoDensity_def, annealedDensity_def, gibbsDensity_def,
      ← annealedPartition_def]
    ring
  · intro t ht x
    have hτ := hτ_Ioo ht
    have houter := hasDerivAt_annealedDensity_eq_div_one_sub hV₀ hVstar hτ x
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      convert (hasDerivAt_const t (1 : ℝ)).sub hneg using 1
      ring
    have hcomp := houter.comp t hinner
    have hint_eq : ∫ y, (Real.log (annealedDensity V₀ Vstar (1 - Real.exp (-t)) y) + Vstar y)
          ∂annealedMeasure V₀ Vstar (1 - Real.exp (-t)) =
        ∫ y, (Real.log (fisherRaoDensity V₀ Vstar t y) + Vstar y) *
          fisherRaoDensity V₀ Vstar t y ∂volume := by
      rw [annealedMeasure_def, integral_gibbsMeasure]
      simp_rw [← annealedDensity_def, ← fisherRaoDensity_def]
    have hexp_ne : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
    have h1τ : 1 - (1 - Real.exp (-t)) = Real.exp (-t) := by ring
    convert hcomp using 1
    · rfl
    · rw [hint_eq, fisherRaoDensity_def, h1τ]
      field_simp [hexp_ne]

/-- **Proposition 4**: uniqueness of solutions to the Fisher–Rao
gradient flow (Eq. (12), `main.tex:201`) for any `t ≥ 0`. -/
theorem IsFisherRaoKLFlow.eq_of_nonneg {d : ℕ}
    {Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρa ρb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : IsFisherRaoKLFlow Vstar ρ₀ ρa)
    (hb : IsFisherRaoKLFlow Vstar ρ₀ ρb)
    {t : ℝ} (ht : 0 ≤ t) :
    ρa t = ρb t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [ha.eq_init, hb.eq_init]
  · have hratio : ∀ x y : EuclideanSpace ℝ (Fin d),
        ρa t x / ρb t x = ρa t y / ρb t y := by
      intro x y
      let f : ℝ → ℝ := fun s ↦ Real.exp s *
        ((Real.log (ρa s x) - Real.log (ρb s x)) - (Real.log (ρa s y) - Real.log (ρb s y)))
      have hcont_f : ContinuousOn f (Set.Icc 0 t) := by
        refine (Continuous.continuousOn continuous_exp).mul ?_
        refine ((ContinuousOn.log (ha.continuousOn x |>.mono (Set.Icc_subset_Ici_self))
            (fun s hs ↦ (ha.pos hs.1 x).ne')).sub
          (ContinuousOn.log (hb.continuousOn x |>.mono (Set.Icc_subset_Ici_self))
            (fun s hs ↦ (hb.pos hs.1 x).ne'))).sub ?_
        exact (ContinuousOn.log (ha.continuousOn y |>.mono (Set.Icc_subset_Ici_self))
            (fun s hs ↦ (ha.pos hs.1 y).ne')).sub
          (ContinuousOn.log (hb.continuousOn y |>.mono (Set.Icc_subset_Ici_self))
            (fun s hs ↦ (hb.pos hs.1 y).ne'))
      have hderiv_f : ∀ s ∈ Set.Ioo 0 t, HasDerivAt f 0 s := by
        intro s hs
        have hax := (ha.hasDerivAt hs.1 x).log (ha.pos hs.1.le x).ne'
        have hbx := (hb.hasDerivAt hs.1 x).log (hb.pos hs.1.le x).ne'
        have hay := (ha.hasDerivAt hs.1 y).log (ha.pos hs.1.le y).ne'
        have hby := (hb.hasDerivAt hs.1 y).log (hb.pos hs.1.le y).ne'
        have hax_eq : -(Real.log (ρa s x) + Vstar x -
            ∫ z, (Real.log (ρa s z) + Vstar z) * ρa s z ∂volume) * ρa s x / ρa s x =
            -(Real.log (ρa s x) + Vstar x -
              ∫ z, (Real.log (ρa s z) + Vstar z) * ρa s z ∂volume) := by
          field_simp [(ha.pos hs.1.le x).ne']
        have hbx_eq : -(Real.log (ρb s x) + Vstar x -
            ∫ z, (Real.log (ρb s z) + Vstar z) * ρb s z ∂volume) * ρb s x / ρb s x =
            -(Real.log (ρb s x) + Vstar x -
              ∫ z, (Real.log (ρb s z) + Vstar z) * ρb s z ∂volume) := by
          field_simp [(hb.pos hs.1.le x).ne']
        have hay_eq : -(Real.log (ρa s y) + Vstar y -
            ∫ z, (Real.log (ρa s z) + Vstar z) * ρa s z ∂volume) * ρa s y / ρa s y =
            -(Real.log (ρa s y) + Vstar y -
              ∫ z, (Real.log (ρa s z) + Vstar z) * ρa s z ∂volume) := by
          field_simp [(ha.pos hs.1.le y).ne']
        have hby_eq : -(Real.log (ρb s y) + Vstar y -
            ∫ z, (Real.log (ρb s z) + Vstar z) * ρb s z ∂volume) * ρb s y / ρb s y =
            -(Real.log (ρb s y) + Vstar y -
              ∫ z, (Real.log (ρb s z) + Vstar z) * ρb s z ∂volume) := by
          field_simp [(hb.pos hs.1.le y).ne']
        rw [hax_eq] at hax
        rw [hbx_eq] at hbx
        rw [hay_eq] at hay
        rw [hby_eq] at hby
        have hdiff_inner := (hax.sub hbx).sub (hay.sub hby)
        have hmul := (Real.hasDerivAt_exp s).mul hdiff_inner
        convert hmul using 1
        dsimp only [Pi.sub_apply]
        ring
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) ht_pos hcont_f hderiv_f
      have hft0 : f t = f 0 := by
        have hne : t - 0 ≠ 0 := sub_ne_zero.2 ht_pos.ne'
        exact sub_eq_zero.1 ((div_eq_zero_iff.1 hc.symm).resolve_right hne)
      have hf0 : f 0 = 0 := by
        simp [f, ha.eq_init, hb.eq_init]
      rw [hf0] at hft0
      have hsub_zero : (Real.log (ρa t x) - Real.log (ρb t x)) -
          (Real.log (ρa t y) - Real.log (ρb t y)) = 0 :=
        (mul_eq_zero.1 hft0).resolve_left (Real.exp_pos t).ne'
      have hlog_eq : Real.log (ρa t x / ρb t x) = Real.log (ρa t y / ρb t y) := by
        rw [Real.log_div (ha.pos ht x).ne' (hb.pos ht x).ne',
          Real.log_div (ha.pos ht y).ne' (hb.pos ht y).ne']
        linarith
      exact (Real.log_injOn_pos (div_pos (ha.pos ht x) (hb.pos ht x))
        (div_pos (ha.pos ht y) (hb.pos ht y)) hlog_eq)
    let x₀ : EuclideanSpace ℝ (Fin d) := 0
    set c : ℝ := ρa t x₀ / ρb t x₀
    have ha_eq_mul : ρa t = fun x ↦ c * ρb t x := by
      ext x
      have hbx : ρb t x ≠ 0 := (hb.pos ht x).ne'
      have hr := hratio x x₀
      dsimp [c] at hr ⊢
      exact (div_eq_iff hbx).1 hr
    have hc_eq_one : c = 1 := by
      have h1 : ∫ x, ρa t x ∂volume = 1 := ha.integral_eq_one ht
      have h2 : ∫ x, ρb t x ∂volume = 1 := hb.integral_eq_one ht
      rw [ha_eq_mul, integral_const_mul, h2, mul_one] at h1
      exact h1
    rw [ha_eq_mul, hc_eq_one]
    ext x
    simp

/-- Uniqueness of solutions to the Fisher–Rao KL gradient flow on `[0, ∞)`. -/
theorem IsFisherRaoKLFlow.eqOn_Ici {d : ℕ}
    {Vstar ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρa ρb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : IsFisherRaoKLFlow Vstar ρ₀ ρa)
    (hb : IsFisherRaoKLFlow Vstar ρ₀ ρb) :
    Set.EqOn ρa ρb (Set.Ici 0) :=
  fun _ ht ↦ ha.eq_of_nonneg hb ht

/-- Combined **Propositions 1 and 4**: any Fisher–Rao KL gradient flow initialized at
`gibbsDensity V₀` coincides with `fisherRaoDensity V₀ Vstar` for all `t ≥ 0`. -/
theorem fisherRaoKLFlow_eq_fisherRaoDensity {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    ρ t = fisherRaoDensity V₀ Vstar t :=
  hρ.eq_of_nonneg (isFisherRaoKLFlow_fisherRaoDensity hV₀ hVstar) ht

/-- Explicit simulated-annealing representation of any Fisher–Rao KL gradient flow initialized at
`gibbsDensity V₀`: $\rho_t = \mu_{1 - e^{-t}}$ for all `t ≥ 0`. -/
theorem fisherRaoKLFlow_eq_annealedDensity {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    ρ t = annealedDensity V₀ Vstar (1 - Real.exp (-t)) :=
  fisherRaoKLFlow_eq_fisherRaoDensity hV₀ hVstar hρ ht

/-- Measure-level corollary of **Propositions 1 and 4**: for any Fisher–Rao KL gradient flow
initialized at `gibbsDensity V₀`, the weighted measure `volume.withDensity (fun x ↦ ofReal (ρ t x))`
equals `fisherRaoMeasure V₀ Vstar t` for all `t ≥ 0`. -/
theorem withDensity_fisherRaoKLFlow_eq_fisherRaoMeasure {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)) = fisherRaoMeasure V₀ Vstar t := by
  rw [fisherRaoKLFlow_eq_fisherRaoDensity hV₀ hVstar hρ ht, fisherRaoMeasure_eq_withDensity]

end FisherRaoFlow

end Papers.arxiv_2302_12229
