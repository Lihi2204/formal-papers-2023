module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.Transductive

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Independence.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Transductive Localization Errata Counterexamples

This module formalizes the two compiling counterexamples demonstrating necessary corrections to the
transductive section of *"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`)
under standard Lean axioms:

1. `exchangable_priors_non_swap_invariant_counterexample`: refutes the unguarded statement of
   Theorem 5 (`\label{thm:exchangablepriors}`, `main.tex` line 1034) when $\pi$ is allowed to be an
   arbitrary sample-dependent prior without pairwise coordinate-swap invariance, for every pair of
   universal constants $c_1, c > 0$.
2. `transductiveVarTerm3_three_b_counterexample`: refutes the linear-in-$b$ Term 3 remainder bound
   $\frac{1}{2} V_n(\gamma) - V'_n(\gamma) \le \frac{3 b \log(3/\delta)}{n}$ in Appendix A.6
   (`main.tex` line 2885) at $n = 1, b = 100, \delta = 1/8$.

## Main declarations

- `Papers.arxiv_2306_17151.exchangable_priors_non_swap_invariant_counterexample`,
  `Papers.arxiv_2306_17151.transductiveVarTerm3_three_b_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.4, Theorem 5 (`\label{thm:exchangablepriors}`, lines 1032–1045): missing
  swap-invariance condition on $\pi$.
- Appendix A.6 (lines 2875–2886): missing factor of $b$ in the Term 3 bound.

## Formalization Notes

1. Without pairwise coordinate-swap invariance of $\pi$ (`∀ ε p, π (coordSwap ε p) = π p`),
   putting $9/10$ prior mass on a predictor indicator supported on the evaluation covariates
   $X'_0, \dots, X'_{n-1}$ makes the training-half $Q$-aggregation estimator predict $9/10$ on the
   evaluation half while a fixed reference predictor $\theta_0 \equiv 0$ achieves zero risk.
2. In Appendix A.6 line 2885, $|g(X)| \le 4 b^2$ requires scaling $h$ as $1 / (6 b^2)$ rather than
   $1 / (3 b)$, giving a $6 b^2 \log(3/\delta) / n$ tail rather than $3 b \log(3/\delta) / n$.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### Source Discrepancy Counterexamples -/

section TransductiveErrata

/-- **Counterexample to unguarded Theorem 5 without pairwise coordinate-swap invariance**:
for every pair of universal constants $c_1, c > 0$, choosing $n$ sufficiently large and
$\mathcal{X} = \mathrm{Fin}(16 n^2)$, $\Theta = \mathrm{Fin}(16 n^2) \to \mathrm{Bool}$,
$P = \mathrm{Unif}(\mathcal{X}) \otimes \delta_0$, $f_\theta(x) = \mathbf{1}_{\theta(x)}$,
$\pi(p) = \frac{1}{10}\delta_0 + \frac{9}{10}\delta_{\theta_1(p)}$ (where $\theta_1(p)$
is the indicator of the second-half unlabeled points $\{X'_0, \dots, X'_{n-1}\}$), and
$\gamma = \delta_0$, the unguarded Theorem 5 bound holds with probability at most $1/16 < 1/2$
at $\delta = 1/2$. -/
private lemma exchangable_priors_non_swap_invariant_aux :
    ∀ c₁ c : ℝ, 0 < c₁ → 0 < c →
    ∃ (n : ℕ) (𝒳 Θ : Type) (_ : MeasurableSpace 𝒳) (_ : MeasurableSpace Θ) (b : ℝ)
      (P : Measure (𝒳 × ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Z : Fin (2 * n) → Ω → 𝒳 × ℝ)
      (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
      (f : Θ → 𝒳 → ℝ) (γ : Measure Θ) (δ : ℝ),
      0 < n ∧ 0 < b ∧ IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, |z.2| ≤ b) ∧
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, HasLaw (Z i) P μ) ∧
      (∀ p, IsProbabilityMeasure (π p)) ∧
      (∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
        Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p))) ∧
      (∀ p q, (∀ i, (p.1 i).1 = (q.1 i).1 ∧ (p.2 i).1 = (q.2 i).1) → π p = π q) ∧
      Measurable (Function.uncurry f) ∧ (∀ θ x, |f θ x| ≤ b) ∧
      IsProbabilityMeasure γ ∧ 0 < δ ∧ δ < 1 ∧
      let β : ℝ := c₁ * (n : ℝ) / b ^ 2
      (∀ p, klDiv γ (transductiveLocalizedPrior β π f p) ≠ ⊤) ∧
      μ {ω |
        let p := splitSampleZ Z ω
        let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
        let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
        let ν := transductiveLocalizedPrior β π f p
        klDiv γ ν ≠ ⊤ ∧
        empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
          (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ) +
            (3 * b ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ ν).toReal +
            c * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} < ENNReal.ofReal (1 - δ) := by
  intro c₁ c hc₁ hc
  have hM_exists : ∃ n : ℕ, 0 < n ∧
      (3 / (2 * c₁)) * Real.log 10 + c * Real.log 6 < (1 / 2 : ℝ) * (n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) * ((3 / (2 * c₁)) * Real.log 10 + c * Real.log 6) + 1)
    refine ⟨n, ?_, ?_⟩
    · have hnn : (0 : ℝ) ≤ (3 / (2 * c₁)) * Real.log 10 + c * Real.log 6 := by
        have h1 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
        have h2 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
        positivity
      exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
    · linarith
  obtain ⟨n, hn, hn_bd⟩ := hM_exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : ℕ := 16 * n ^ 2
  have hM_pos : 0 < M := by positivity
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let 𝒳 := Fin M
  let Θ := Fin M → Bool
  let P𝒳 : Measure 𝒳 := (M : ℝ≥0∞)⁻¹ • Measure.count
  have hP𝒳_prob : IsProbabilityMeasure P𝒳 := ⟨by
    have hcard : (ENat.card 𝒳 : ℝ≥0∞) = M := by simp [𝒳]
    simp only [P𝒳, smul_apply, Measure.count_univ, hcard, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM_pos.ne') (ENNReal.natCast_ne_top M)⟩
  let P : Measure (𝒳 × ℝ) := P𝒳.prod (Measure.dirac 0)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let Ω := Fin (2 * n) → 𝒳 × ℝ
  let μ : Measure Ω := Measure.pi fun _ : Fin (2 * n) ↦ P
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let Z : Fin (2 * n) → Ω → 𝒳 × ℝ := fun i ω ↦ ω i
  let θ₀ : Θ := fun _ ↦ false
  let θ₁ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ := fun p x ↦ by
    classical exact decide (∃ j : Fin n, (p.2 j).1 = x)
  let π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ := fun p ↦
    ENNReal.ofReal (1 / 10) • Measure.dirac θ₀ + ENNReal.ofReal (9 / 10) • Measure.dirac (θ₁ p)
  let f : Θ → 𝒳 → ℝ := fun θ x ↦ if θ x then 1 else 0
  let γ : Measure Θ := Measure.dirac θ₀
  refine ⟨n, 𝒳, Θ, inferInstance, inferInstance, 1, P, Ω, inferInstance, μ, Z, π, f, γ, 1 / 2,
    hn, zero_lt_one, hP_prob, ?_, hμ_prob, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inferInstance,
    by norm_num, by norm_num, ?_, ?_⟩
  · -- ∀ᵐ z ∂P, |z.2| ≤ 1:
    rw [ae_iff]
    have hsub : {z : 𝒳 × ℝ | ¬ |z.2| ≤ (1 : ℝ)} ⊆ {z : 𝒳 × ℝ | z.2 ≠ 0} := fun z hz ↦ by
      rw [Set.mem_ofPred] at hz ⊢; intro h0; apply hz; simp [h0]
    refine measure_mono_null hsub ?_
    have hmeas : MeasurableSet {z : 𝒳 × ℝ | z.2 ≠ (0 : ℝ)} :=
      (measurableSet_singleton (0 : ℝ)).compl.preimage measurable_snd
    dsimp only [P]
    rw [Measure.prod_apply hmeas]
    simp
  · exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  · intro i
    exact ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (2 * n) ↦ P) i).map_eq⟩
  · intro p
    refine ⟨by simp only [π, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
               rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  · intro G hG
    classical
    have hθ₁_meas : Measurable θ₁ := by
      rw [measurable_pi_iff]; intro x s _
      let A : Set ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) := ⋃ j : Fin n, {p | (p.2 j).1 = x}
      have hA_meas : MeasurableSet A := MeasurableSet.iUnion fun j ↦
        (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
          (measurableSet_singleton x)
      have hpre : (fun p ↦ θ₁ p x) ⁻¹' s =
          (if true ∈ s then A else ∅) ∪ (if false ∈ s then Aᶜ else ∅) := by
        ext p; simp only [Set.mem_preimage, Set.mem_union]
        have htrue : θ₁ p x = true ↔ p ∈ A := by simp [θ₁, A]
        cases hval : θ₁ p x
        · have hnot : p ∉ A := fun h ↦ by
            have := htrue.mpr h; rw [hval] at this; exact Bool.false_ne_true this
          by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;> simp [h1, h2, hnot]
        · have hmem : p ∈ A := htrue.mp hval
          by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;> simp [h1, h2, hmem]
      rw [hpre]
      by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;>
        simp [h1, h2, hA_meas, hA_meas.compl]
    have h_eq : (fun p ↦ ∫⁻ θ, G p θ ∂(π p)) =
        fun p ↦ ENNReal.ofReal (1 / 10) * G p θ₀ + ENNReal.ofReal (9 / 10) * G p (θ₁ p) := by
      ext p; simp [π, lintegral_add_measure, lintegral_smul_measure]
    rw [h_eq]
    exact ((hG.comp (measurable_id.prodMk measurable_const)).const_mul _).add
      ((hG.comp (measurable_id.prodMk hθ₁_meas)).const_mul _)
  · intro p q hpq
    have hθ₁ : θ₁ p = θ₁ q := by
      ext x
      dsimp only [θ₁]
      congr 1
      exact propext ⟨fun ⟨j, hj⟩ ↦ ⟨j, (hpq j).2 ▸ hj⟩,
        fun ⟨j, hj⟩ ↦ ⟨j, (hpq j).2.symm ▸ hj⟩⟩
    dsimp only [π]
    rw [hθ₁]
  · exact measurable_of_countable _
  · intro θ x; dsimp only [f]; split_ifs <;> norm_num
  · intro p
    have : IsProbabilityMeasure (π p) := ⟨by
      simp only [π, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
    have h_sing_le : ENNReal.ofReal (1 / 10) ≤ (π p) {θ₀} := calc
      ENNReal.ofReal (1 / 10)
          = (ENNReal.ofReal (1 / 10) • Measure.dirac θ₀) {θ₀} := by simp
      _ ≤ (π p) {θ₀} := le_self_add
    have h_ac : γ ≪ π p := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
      by_cases hmem : θ₀ ∈ s
      · exfalso
        have hle : ENNReal.ofReal (1 / 10) ≤ 0 :=
          h_sing_le.trans ((measure_mono (Set.singleton_subset_iff.mpr hmem)).trans hs.le)
        exact absurd hle (not_le_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))
      · simp [γ, Measure.dirac_apply, hmem]
    have hkl_π : klDiv γ (π p) ≠ ⊤ := klDiv_ne_top h_ac (integrable_dirac eNorm_lt_top)
    let β : ℝ := c₁ * (n : ℝ) / 1 ^ 2
    let pot : Θ → ℝ := fun θ ↦
      (β / 6) * (empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f θ) +
        empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f θ))
    have hβ : 0 < β := by positivity
    have hpot_nn : ∀ θ, 0 ≤ pot θ := fun _ ↦
      mul_nonneg (by positivity)
        (add_nonneg (empiricalRisk_nonneg _ _ _) (empiricalRisk_nonneg _ _ _))
    have h_tilt_eq : transductiveLocalizedPrior β π f p = (π p).tilted (fun θ ↦ -pot θ) := by
      dsimp only [pot]; rw [transductiveLocalizedPrior_def]
      congr 1; ext θ; ring
    rw [h_tilt_eq]
    exact klDiv_tilted_neg_ne_top_of_nonneg (measurable_of_countable _).aemeasurable
      hpot_nn (integrable_dirac eNorm_lt_top) hkl_π
  · dsimp only
    let β : ℝ := c₁ * (n : ℝ) / 1 ^ 2
    have hβ : 0 < β := by positivity
    let good : Set Ω := {ω | (∀ i j : Fin n, (Z ⟨i.1, by omega⟩ ω).1 ≠
        (Z ⟨n + j.1, by omega⟩ ω).1) ∧ (∀ j : Fin (2 * n), (Z j ω).2 = 0)}
    have h_good_fail : {ω |
        let p := splitSampleZ Z ω
        let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
        let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
        let ν := transductiveLocalizedPrior β π f p
        klDiv γ ν ≠ ⊤ ∧
        empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
          (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ) +
            (3 * 1 ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ ν).toReal +
            c * 1 ^ 2 * Real.log (3 / (1 / 2)) / (n : ℝ)} ⊆ goodᶜ := by
      intro ω hω hgood
      rcases hω with ⟨_, hle⟩
      let p := splitSampleZ Z ω
      let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
      let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
      let ν := transductiveLocalizedPrior β π f p
      have hπ_prob : IsProbabilityMeasure (π p) :=
        ⟨by simp only [π, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
      have hY1 : ∀ i : Fin n, Y₁ i = 0 := fun i ↦ by
        dsimp only [Y₁, p]; rw [splitSampleZ_fst]; exact hgood.2 ⟨i.1, by omega⟩
      have hY2 : ∀ i : Fin n, Y₂ i = 0 := fun i ↦ by
        dsimp only [Y₂, p]; rw [splitSampleZ_snd]; exact hgood.2 ⟨n + i.1, by omega⟩
      have hθ_ne : θ₀ ≠ θ₁ p := fun heq ↦ by
        have hval := congrFun heq (X₂ ⟨0, hn⟩)
        have htrue : θ₁ p (X₂ ⟨0, hn⟩) = true := by
          dsimp only [θ₁, X₂, p]; rw [decide_eq_true_eq]; exact ⟨⟨0, hn⟩, rfl⟩
        have hfalse : θ₀ (X₂ ⟨0, hn⟩) = false := rfl
        rw [htrue, hfalse] at hval; cases hval
      have hf0_X1 : ∀ i, f θ₀ (X₁ i) = 0 := fun _ ↦ rfl
      have hf0_X2 : ∀ i, f θ₀ (X₂ i) = 0 := fun _ ↦ rfl
      have hf1_X1 : ∀ i, f (θ₁ p) (X₁ i) = 0 := fun i ↦ by
        have hnot : ¬ ∃ j : Fin n, (p.2 j).1 = X₁ i := by
          rintro ⟨j, hj⟩
          dsimp only [X₁, p] at hj
          rw [splitSampleZ_snd, splitSampleZ_fst] at hj
          exact hgood.1 i j hj.symm
        simp [f, θ₁, hnot]
      have hf1_X2 : ∀ i, f (θ₁ p) (X₂ i) = 1 := fun i ↦ by
        have hex : ∃ j : Fin n, (p.2 j).1 = X₂ i := ⟨i, rfl⟩
        simp [f, θ₁, hex]
      have hR0_1 : empiricalRisk X₁ Y₁ (f θ₀) = 0 := by
        simp [empiricalRisk_def, hf0_X1, hY1]
      have hR0_2 : empiricalRisk X₂ Y₂ (f θ₀) = 0 := by
        simp [empiricalRisk_def, hf0_X2, hY2]
      have hR1_1 : empiricalRisk X₁ Y₁ (f (θ₁ p)) = 0 := by
        simp [empiricalRisk_def, hf1_X1, hY1]
      have hR1_2 : empiricalRisk X₂ Y₂ (f (θ₁ p)) = 1 := by
        simp [empiricalRisk_def, hf1_X2, hY2, div_self hn_pos.ne']
      have h_int_π (g : Θ → ℝ) :
          ∫ θ, g θ ∂(π p) = (1 / 10 : ℝ) * g θ₀ + (9 / 10 : ℝ) * g (θ₁ p) := by
        have h1 : Integrable g (ENNReal.ofReal (1 / 10) • Measure.dirac θ₀) :=
          (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
        have h2 : Integrable g (ENNReal.ofReal (9 / 10) • Measure.dirac (θ₁ p)) :=
          (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
        rw [show π p = ENNReal.ofReal (1 / 10) • Measure.dirac θ₀ +
            ENNReal.ofReal (9 / 10) • Measure.dirac (θ₁ p) from rfl,
          integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
          integral_dirac, integral_dirac,
          ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
        simp [smul_eq_mul]
      have h_mix_X1 : ∀ i, mixturePredictor f (π p) (X₁ i) = 0 := fun i ↦ by
        rw [mixturePredictor_apply, h_int_π, hf0_X1 i, hf1_X1 i]; ring
      have h_mix_X2 : ∀ i, mixturePredictor f (π p) (X₂ i) = (9 / 10 : ℝ) := fun i ↦ by
        rw [mixturePredictor_apply, h_int_π, hf0_X2 i, hf1_X2 i]; ring
      have h_obj_zero : qAggObjective β (π p) X₁ Y₁ f (π p) = 0 := by
        rw [qAggObjective_def, qAggObjectiveAlpha_def, klDiv_self, ENNReal.toReal_zero,
          mul_zero, add_zero, h_int_π, hR0_1, hR1_1, empiricalRisk_def]
        simp_rw [h_mix_X1, hY1]
        simp
      have h_post_eq : qAggPosterior β (π p) X₁ Y₁ f = π p := by
        symm
        rw [eq_qAggPosterior_iff_qAggObjective_le hβ Y₁ (fun _ ↦ measurable_of_countable _)
          Integrable.of_finite (by simp)]
        rw [h_obj_zero, qAggObjective_def, qAggObjectiveAlpha_def]
        have h_er1 : 0 ≤ ∫ θ, empiricalRisk X₁ Y₁ (f θ) ∂(qAggPosterior β (π p) X₁ Y₁ f) :=
          integral_nonneg fun _ ↦ empiricalRisk_nonneg _ _ _
        have h_er2 : 0 ≤ empiricalRisk X₁ Y₁
            (mixturePredictor f (qAggPosterior β (π p) X₁ Y₁ f)) :=
          empiricalRisk_nonneg _ _ _
        have h_kl : 0 ≤ (1 / β) * (klDiv (qAggPosterior β (π p) X₁ Y₁ f) (π p)).toReal :=
          mul_nonneg (by positivity) ENNReal.toReal_nonneg
        linarith
      have h_est_risk :
          empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) = (81 / 100 : ℝ) := by
        rw [qAggEstimator_def, h_post_eq, empiricalRisk_def]
        simp_rw [h_mix_X2, hY2, sub_zero]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : ((n : ℝ) * (9 / 10 : ℝ) ^ 2) / (n : ℝ) = (81 / 100 : ℝ) := by
          field_simp [hn_pos.ne']; norm_num
        exact this
      have h_gamma_risk : ∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ = 0 := by
        rw [integral_dirac, hR0_2]
      have hπ_sing : (π p) {θ₀} = ENNReal.ofReal (1 / 10) := by
        simp only [π, add_apply, smul_apply, Measure.dirac_apply' _
          (measurableSet_singleton _)]
        rw [Set.indicator_of_mem (Set.mem_singleton θ₀),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hθ_ne.symm)]
        simp
      have h_ac : γ ≪ π p := by
        refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
        by_cases hmem : θ₀ ∈ s
        · exfalso
          have h0 : (π p) s = 0 := hs
          have hle1 : ENNReal.ofReal (1 / 10) ≤ (π p) {θ₀} := hπ_sing.ge
          have hle2 : (π p) {θ₀} ≤ (π p) s := measure_mono (Set.singleton_subset_iff.mpr hmem)
          have hle3 : ENNReal.ofReal (1 / 10) ≤ 0 := hle1.trans (hle2.trans h0.le)
          have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 10) := ENNReal.ofReal_pos.mpr (by norm_num)
          exact absurd hle3 (not_le_of_gt hpos)
        · simp [γ, Measure.dirac_apply, hmem]
      have h_llr_int : Integrable (llr γ (π p)) γ := integrable_dirac eNorm_lt_top
      have hkl_π_ne : klDiv γ (π p) ≠ ⊤ := klDiv_ne_top h_ac h_llr_int
      have hkl_π_val : (klDiv γ (π p)).toReal = Real.log 10 := by
        rw [toReal_klDiv h_ac h_llr_int, integral_dirac, probReal_univ, probReal_univ,
          add_sub_cancel_right, Measure.llr_eq_log_real_div_real_singleton _ _ θ₀
            (by rw [hπ_sing]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
            (measure_ne_top (π p) _)]
        have hd : γ.real {θ₀} = 1 := by simp [γ, Measure.real]
        have hπs : (π p).real {θ₀} = (1 / 10 : ℝ) := by
          simp [Measure.real, hπ_sing]
        rw [hd, hπs]; norm_num
      let pot : Θ → ℝ := fun θ ↦
        (β / 6) * (empiricalRisk X₁ Y₁ (f θ) + empiricalRisk X₂ Y₂ (f θ))
      have hpot_nn : ∀ θ, 0 ≤ pot θ := fun _ ↦
        mul_nonneg (by positivity)
          (add_nonneg (empiricalRisk_nonneg _ _ _) (empiricalRisk_nonneg _ _ _))
      have h_tilt_eq : ν = (π p).tilted (fun θ ↦ -pot θ) := by
        dsimp only [ν, pot]; rw [transductiveLocalizedPrior_def]
        congr 1; ext θ; ring
      have h_kl_loc := toReal_klDiv_tilted_neg_of_nonneg (π := π p) (γ := γ)
        (measurable_of_countable _).aemeasurable hpot_nn (integrable_dirac eNorm_lt_top) hkl_π_ne
      rw [← h_tilt_eq] at h_kl_loc
      have h_pot_int : ∫ θ, pot θ ∂γ = 0 := by
        rw [integral_dirac]; dsimp only [pot]; rw [hR0_1, hR0_2]; simp
      have h_exp_le : Real.log (∫ θ, Real.exp (-pot θ) ∂(π p)) ≤ 0 := by
        have hint : Integrable (fun θ ↦ Real.exp (-pot θ)) (π p) :=
          Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
            (.of_forall fun θ ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              linarith [hpot_nn θ])
        have h_pos : 0 < ∫ θ, Real.exp (-pot θ) ∂(π p) := integral_exp_pos hint
        have h_le1 : ∫ θ, Real.exp (-pot θ) ∂(π p) ≤ 1 :=
          (integral_mono hint (integrable_const 1) fun θ ↦
            Real.exp_le_one_iff.mpr (by linarith [hpot_nn θ])).trans_eq (by simp)
        exact Real.log_nonpos h_pos.le h_le1
      have hkl_ν_le : (klDiv γ ν).toReal ≤ Real.log 10 := by linarith
      have h_log32 : Real.log (3 / (1 / 2 : ℝ)) = Real.log 6 := by norm_num
      have h_rhs_le : (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ) +
          (3 * 1 ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ ν).toReal +
          c * 1 ^ 2 * Real.log (3 / (1 / 2)) / (n : ℝ) ≤
          ((3 / (2 * c₁)) * Real.log 10 + c * Real.log 6) / (n : ℝ) := by
        rw [h_gamma_risk, h_log32, zero_add]
        have h1 : (3 * 1 ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ ν).toReal ≤
            ((3 / (2 * c₁)) * Real.log 10) / (n : ℝ) := by
          have : (3 * 1 ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ ν).toReal =
              ((3 / (2 * c₁)) * (klDiv γ ν).toReal) / (n : ℝ) := by
            field_simp [hc₁.ne', hn_pos.ne']
          rw [this]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hkl_ν_le (by positivity)) hn_pos.le
        have h2 : c * 1 ^ 2 * Real.log 6 / (n : ℝ) = (c * Real.log 6) / (n : ℝ) := by ring
        rw [h2, add_div]
        linarith
      have h_lt_half : ((3 / (2 * c₁)) * Real.log 10 + c * Real.log 6) / (n : ℝ) < 1 / 2 := by
        rwa [div_lt_iff₀ hn_pos]
      rw [h_est_risk] at hle
      linarith
    have hZ_indep : iIndepFun Z μ :=
      ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have hZ_law : ∀ i, HasLaw (Z i) P μ := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin (2 * n) ↦ P) i).map_eq⟩
    have h_good_c : μ goodᶜ ≤ (1 / 16 : ℝ≥0∞) := by
      have hsub : goodᶜ ⊆
          (⋃ i : Fin n, ⋃ j : Fin n,
            {ω | (Z ⟨i.1, by omega⟩ ω).1 = (Z ⟨n + j.1, by omega⟩ ω).1}) ∪
          (⋃ j : Fin (2 * n), {ω | (Z j ω).2 ≠ 0}) := by
        intro ω hω
        rw [Set.mem_compl_iff, Set.mem_ofPred, not_and_or] at hω
        rcases hω with h1 | h2
        · refine Or.inl ?_
          push Not at h1
          rcases h1 with ⟨i, j, hij⟩
          exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hij⟩⟩
        · refine Or.inr ?_
          push Not at h2
          rcases h2 with ⟨j, hj⟩
          exact Set.mem_iUnion.mpr ⟨j, hj⟩
      have h_zero (j : Fin (2 * n)) : μ {ω | (Z j ω).2 ≠ 0} = 0 := by
        have hS : MeasurableSet {z : 𝒳 × ℝ | z.2 ≠ (0 : ℝ)} :=
          (measurableSet_singleton (0 : ℝ)).compl.preimage measurable_snd
        rw [show {ω | (Z j ω).2 ≠ 0} = Z j ⁻¹' {z : 𝒳 × ℝ | z.2 ≠ (0 : ℝ)} from rfl,
          ← Measure.map_apply_of_aemeasurable (hZ_law j).aemeasurable hS, (hZ_law j).map_eq]
        dsimp only [P]
        rw [Measure.prod_apply hS]
        simp
      have h_pair (i j : Fin n) :
          μ {ω | (Z ⟨i.1, by omega⟩ ω).1 = (Z ⟨n + j.1, by omega⟩ ω).1} ≤ (M : ℝ≥0∞)⁻¹ := by
        let a : Fin (2 * n) := ⟨i.1, by omega⟩
        let c' : Fin (2 * n) := ⟨n + j.1, by omega⟩
        have hne : a ≠ c' := fun h ↦ by
          have := congrArg Fin.val h
          dsimp only [a, c'] at this
          omega
        have hsub_eq :
            {ω | (Z a ω).1 = (Z c' ω).1} ⊆
              ⋃ x : 𝒳, (Z a ⁻¹' ({x} ×ˢ Set.univ) ∩ Z c' ⁻¹' ({x} ×ˢ Set.univ)) := by
          intro ω hω
          exact Set.mem_iUnion.mpr ⟨(Z a ω).1, ⟨⟨rfl, trivial⟩, ⟨hω.symm, trivial⟩⟩⟩
        have hSx (x : 𝒳) : MeasurableSet (({x} : Set 𝒳) ×ˢ (Set.univ : Set ℝ)) :=
          (show MeasurableSet ({x} : Set (Fin M)) from measurableSet_singleton x).prod
            MeasurableSet.univ
        have h_one (k : Fin (2 * n)) (x : 𝒳) :
            μ (Z k ⁻¹' ({x} ×ˢ Set.univ)) = (M : ℝ≥0∞)⁻¹ := by
          rw [← Measure.map_apply_of_aemeasurable (hZ_law k).aemeasurable (hSx x),
            (hZ_law k).map_eq]
          dsimp only [P, P𝒳]
          rw [Measure.prod_prod, smul_apply, Measure.count_singleton,
            measure_univ, smul_eq_mul, mul_one, mul_one]
        calc μ {ω | (Z a ω).1 = (Z c' ω).1}
            ≤ μ (⋃ x : 𝒳, (Z a ⁻¹' ({x} ×ˢ Set.univ) ∩ Z c' ⁻¹' ({x} ×ˢ Set.univ))) :=
              measure_mono hsub_eq
          _ ≤ ∑ x : 𝒳, μ (Z a ⁻¹' ({x} ×ˢ Set.univ) ∩ Z c' ⁻¹' ({x} ×ˢ Set.univ)) :=
              (measure_iUnion_le _).trans_eq (tsum_fintype _)
          _ = ∑ x : 𝒳, μ (Z a ⁻¹' ({x} ×ˢ Set.univ)) * μ (Z c' ⁻¹' ({x} ×ˢ Set.univ)) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              exact (hZ_indep.indepFun hne).measure_inter_preimage_eq_mul _ _ (hSx x) (hSx x)
          _ = (M : ℝ≥0∞) * ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹) := by
              simp_rw [h_one]; simp [𝒳, M]
          _ = (M : ℝ≥0∞)⁻¹ := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hM_pos.ne')
                (ENNReal.natCast_ne_top M), one_mul]
      calc μ goodᶜ
          ≤ μ ((⋃ i : Fin n, ⋃ j : Fin n,
                {ω | (Z ⟨i.1, by omega⟩ ω).1 = (Z ⟨n + j.1, by omega⟩ ω).1}) ∪
              (⋃ j : Fin (2 * n), {ω | (Z j ω).2 ≠ 0})) := measure_mono hsub
        _ ≤ μ (⋃ i : Fin n, ⋃ j : Fin n,
                {ω | (Z ⟨i.1, by omega⟩ ω).1 = (Z ⟨n + j.1, by omega⟩ ω).1}) +
              μ (⋃ j : Fin (2 * n), {ω | (Z j ω).2 ≠ 0}) := measure_union_le _ _
        _ ≤ (∑ i : Fin n, ∑ j : Fin n,
                μ {ω | (Z ⟨i.1, by omega⟩ ω).1 = (Z ⟨n + j.1, by omega⟩ ω).1}) +
              ∑ j : Fin (2 * n), μ {ω | (Z j ω).2 ≠ 0} :=
            add_le_add ((measure_iUnion_le _).trans ((tsum_fintype _).le.trans
              (Finset.sum_le_sum fun i _ ↦ (measure_iUnion_le _).trans_eq (tsum_fintype _))))
              ((measure_iUnion_le _).trans_eq (tsum_fintype _))
        _ ≤ (∑ _i : Fin n, ∑ _j : Fin n, (M : ℝ≥0∞)⁻¹) + 0 := by
            simp_rw [h_zero, Finset.sum_const_zero]
            exact add_le_add (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ h_pair i j) le_rfl
        _ = ((n : ℝ≥0∞) * (n : ℝ≥0∞)) * (16 * ((n : ℝ≥0∞) * (n : ℝ≥0∞)))⁻¹ := by
            simp only [add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, M]
            rw [← mul_assoc]; congr 2; push_cast; ring
        _ = (16 : ℝ≥0∞)⁻¹ := by
            have hnn_ne : (n : ℝ≥0∞) * (n : ℝ≥0∞) ≠ 0 :=
              mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hn.ne')
            have hnn_top : (n : ℝ≥0∞) * (n : ℝ≥0∞) ≠ ⊤ :=
              ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top n)
            rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ← mul_assoc, mul_comm ((n : ℝ≥0∞) * (n : ℝ≥0∞)), mul_assoc,
              ENNReal.mul_inv_cancel hnn_ne hnn_top, mul_one]
        _ = (1 / 16 : ℝ≥0∞) := by rw [one_div]
    calc μ {ω |
          let p := splitSampleZ Z ω
          let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
          let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
          let ν := transductiveLocalizedPrior β π f p
          klDiv γ ν ≠ ⊤ ∧
          empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
            (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ) +
              (3 * 1 ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ ν).toReal +
              c * 1 ^ 2 * Real.log (3 / (1 / 2)) / (n : ℝ)}
        ≤ μ goodᶜ := measure_mono h_good_fail
      _ ≤ (1 / 16 : ℝ≥0∞) := h_good_c
      _ < ENNReal.ofReal (1 - 1 / 2) := by
          rw [show (1 - 1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num,
            ENNReal.ofReal_coe_nnreal]
          norm_num

/-- **Counterexample to unguarded Theorem 5 without pairwise coordinate-swap invariance**:
for every pair of universal constants $c_1, c > 0$, choosing $n$ sufficiently large and
$\mathcal{X} = \mathrm{Fin}(16 n^2)$, $\Theta = \mathrm{Fin}(16 n^2) \to \mathrm{Bool}$,
$P = \mathrm{Unif}(\mathcal{X}) \otimes \delta_0$, $f_\theta(x) = \mathbf{1}_{\theta(x)}$,
$\pi(p) = \frac{1}{10}\delta_0 + \frac{9}{10}\delta_{\theta_1(p)}$ (where $\theta_1(p)$
is the indicator of the second-half unlabeled points $\{X'_0, \dots, X'_{n-1}\}$), and
$\gamma = \delta_0$, the unguarded Theorem 5 bound holds with probability at most $1/16 < 1/2$
at $\delta = 1/2$. -/
theorem exchangable_priors_non_swap_invariant_counterexample :
    ∀ c₁ c : ℝ, 0 < c₁ → 0 < c →
    ∃ (n : ℕ) (𝒳 Θ : Type) (_ : MeasurableSpace 𝒳) (_ : MeasurableSpace Θ) (b : ℝ)
      (P : Measure (𝒳 × ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Z : Fin (2 * n) → Ω → 𝒳 × ℝ)
      (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
      (f : Θ → 𝒳 → ℝ) (γ : Measure Θ) (δ : ℝ),
      0 < n ∧ 0 < b ∧ IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, |z.2| ≤ b) ∧
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, HasLaw (Z i) P μ) ∧
      (∀ p, IsProbabilityMeasure (π p)) ∧
      (∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
        Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p))) ∧
      (∀ p q, (∀ i, (p.1 i).1 = (q.1 i).1 ∧ (p.2 i).1 = (q.2 i).1) → π p = π q) ∧
      Measurable (Function.uncurry f) ∧ (∀ θ x, |f θ x| ≤ b) ∧
      IsProbabilityMeasure γ ∧ 0 < δ ∧ δ < 1 ∧
      let β : ℝ := c₁ * (n : ℝ) / b ^ 2
      μ {ω |
        let p := splitSampleZ Z ω
        let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
        let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
        let ν := transductiveLocalizedPrior β π f p
        klDiv γ ν ≠ ⊤ ∧
        empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
          (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ) +
            (3 * b ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ ν).toReal +
            c * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} < ENNReal.ofReal (1 - δ) := by
  intro c₁ c hc₁ hc
  obtain ⟨n, 𝒳, Θ, h𝒳, hΘ, b, P, Ω, hΩ, μ, Z, π, f, γ, δ,
    hn, hb, hP, hP_Y, hμ, hZ_indep, hZ_law, hπ_prob, hπ_meas, hπ_obs, hf_meas, hf_bdd,
    hγ, hδ0, hδ1, _, hlt⟩ := exchangable_priors_non_swap_invariant_aux c₁ c hc₁ hc
  exact ⟨n, 𝒳, Θ, h𝒳, hΘ, b, P, Ω, hΩ, μ, Z, π, f, γ, δ,
    hn, hb, hP, hP_Y, hμ, hZ_indep, hZ_law, hπ_prob, hπ_meas, hπ_obs, hf_meas, hf_bdd,
    hγ, hδ0, hδ1, hlt⟩

/-- **Literal `⨅`-form counterexample to unguarded Theorem 5 without pairwise coordinate-swap
invariance**: using the same construction as `exchangable_priors_non_swap_invariant_counterexample`,
the literal infimum form $\inf_{\gamma \in \mathcal{P}(\Theta)} \{ \langle \gamma, R'_n\rangle
+ \frac{3 b^2}{2 c_1 n} D_{\mathrm{KL}}(\gamma, \nu_p) \}$ fails with probability at least $15/16$
at $\delta = 1/2$. -/
theorem exchangable_priors_non_swap_invariant_counterexample_iInf :
    ∀ c₁ c : ℝ, 0 < c₁ → 0 < c →
    ∃ (n : ℕ) (𝒳 Θ : Type) (_ : MeasurableSpace 𝒳) (_ : MeasurableSpace Θ) (b : ℝ)
      (P : Measure (𝒳 × ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Z : Fin (2 * n) → Ω → 𝒳 × ℝ)
      (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
      (f : Θ → 𝒳 → ℝ) (δ : ℝ),
      0 < n ∧ 0 < b ∧ IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, |z.2| ≤ b) ∧
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, HasLaw (Z i) P μ) ∧
      (∀ p, IsProbabilityMeasure (π p)) ∧
      (∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
        Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p))) ∧
      (∀ p q, (∀ i, (p.1 i).1 = (q.1 i).1 ∧ (p.2 i).1 = (q.2 i).1) → π p = π q) ∧
      Measurable (Function.uncurry f) ∧ (∀ θ x, |f θ x| ≤ b) ∧
      0 < δ ∧ δ < 1 ∧
      let β : ℝ := c₁ * (n : ℝ) / b ^ 2
      μ {ω |
        let p := splitSampleZ Z ω
        let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
        let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
        let ν := transductiveLocalizedPrior β π f p
        empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
          (⨅ γ : {γ : Measure Θ // IsProbabilityMeasure γ ∧ klDiv γ ν ≠ ⊤},
            (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ.1) +
              (3 * b ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ.1 ν).toReal) +
            c * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} < ENNReal.ofReal (1 - δ) := by
  intro c₁ c hc₁ hc
  obtain ⟨n, 𝒳, Θ, h𝒳, hΘ, b, P, Ω, hΩ, μ, Z, π, f, γ₀, δ,
    hn, hb, hP, hP_Y, hμ, hZ_indep, hZ_law, hπ_prob, hπ_meas, hπ_obs, hf_meas, hf_bdd,
    hγ₀_prob, hδ0, hδ1, hkl_top, hlt⟩ := exchangable_priors_non_swap_invariant_aux c₁ c hc₁ hc
  refine ⟨n, 𝒳, Θ, h𝒳, hΘ, b, P, Ω, hΩ, μ, Z, π, f, δ,
    hn, hb, hP, hP_Y, hμ, hZ_indep, hZ_law, hπ_prob, hπ_meas, hπ_obs, hf_meas, hf_bdd, hδ0, hδ1, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb_pos : 0 < b := hb
  let β : ℝ := c₁ * (n : ℝ) / b ^ 2
  have hsub :
      {ω |
        let p := splitSampleZ Z ω
        let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
        let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
        let ν := transductiveLocalizedPrior β π f p
        empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
          (⨅ γ : {γ : Measure Θ // IsProbabilityMeasure γ ∧ klDiv γ ν ≠ ⊤},
            (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ.1) +
              (3 * b ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ.1 ν).toReal) +
            c * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} ⊆
      {ω |
        let p := splitSampleZ Z ω
        let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
        let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
        let ν := transductiveLocalizedPrior β π f p
        klDiv γ₀ ν ≠ ⊤ ∧
        empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
          (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ₀) +
            (3 * b ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ₀ ν).toReal +
            c * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} := by
    intro ω hω
    let p := splitSampleZ Z ω
    let X₂ := fun i ↦ (p.2 i).1
    let Y₂ := fun i ↦ (p.2 i).2
    let ν := transductiveLocalizedPrior β π f p
    have hkl₀ : klDiv γ₀ ν ≠ ⊤ := hkl_top p
    have hbdd : BddBelow (Set.range fun γ : {γ : Measure Θ // IsProbabilityMeasure γ ∧
      klDiv γ ν ≠ ⊤} ↦
        (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ.1) +
          (3 * b ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ.1 ν).toReal) :=
      ⟨0, Set.forall_mem_range.mpr fun γ ↦ add_nonneg
        (integral_nonneg fun _ ↦ empiricalRisk_nonneg _ _ _)
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)⟩
    have hci : (⨅ γ : {γ : Measure Θ // IsProbabilityMeasure γ ∧ klDiv γ ν ≠ ⊤},
        (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ.1) +
          (3 * b ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ.1 ν).toReal) ≤
        (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ₀) +
          (3 * b ^ 2 / (2 * c₁ * (n : ℝ))) * (klDiv γ₀ ν).toReal :=
      ciInf_le hbdd ⟨γ₀, hγ₀_prob, hkl₀⟩
    exact ⟨hkl₀, hω.trans (add_le_add hci le_rfl)⟩
  exact (measure_mono hsub).trans_lt hlt

/-- **Counterexample to the linear-in-$b$ Term 3 bound in Appendix A.6 line 2885**: at $n = 1$,
$b = 100$, $\delta = 1 / 8$, $\mathcal{X} = \Theta = \mathrm{Bool}$,
$P = \mathrm{Unif}(\mathrm{Bool}) \otimes \delta_0$,
$f_\theta(x) = \mathbf{1}_x (2 \mathbf{1}_\theta - 1) b$, and
$\gamma(p) = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$, all
exchangeable-kernel hypotheses of Appendix A.6 hold while
$\mu\{\frac{1}{2} V_n(\gamma) - V'_n(\gamma) \le \frac{3 b \log(3/\delta)}{n}\} \le \frac{3}{4}
< \frac{23}{24} = 1 - \frac{\delta}{3}$. -/
theorem transductiveVarTerm3_three_b_counterexample :
    ∃ (n : ℕ) (𝒳 Θ : Type) (_ : MeasurableSpace 𝒳) (_ : MeasurableSpace Θ) (b : ℝ)
      (P : Measure (𝒳 × ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Z : Fin (2 * n) → Ω → 𝒳 × ℝ)
      (γ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
      (f : Θ → 𝒳 → ℝ) (δ : ℝ),
      0 < n ∧ 0 < b ∧ IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, |z.2| ≤ b) ∧
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, HasLaw (Z i) P μ) ∧
      (∀ p, IsProbabilityMeasure (γ p)) ∧
      (∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
        Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(γ p))) ∧
      (∀ ε p, γ (coordSwap ε p) = γ p) ∧
      Measurable (Function.uncurry f) ∧ (∀ θ x, |f θ x| ≤ b) ∧
      0 < δ ∧ δ < 1 ∧
      μ {ω | transductiveVarTerm3 f γ (splitSampleZ Z ω) ≤ 3 * b * Real.log (3 / δ) / (n : ℝ)} <
        ENNReal.ofReal (1 - δ / 3) := by
  let P𝒳 : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hP𝒳_prob : IsProbabilityMeasure P𝒳 :=
    ⟨by simp only [P𝒳, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let P : Measure (Bool × ℝ) := P𝒳.prod (Measure.dirac 0)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let Ω := Fin (2 * 1) → Bool × ℝ
  let μ : Measure Ω := Measure.pi fun _ : Fin (2 * 1) ↦ P
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let Z : Fin (2 * 1) → Ω → Bool × ℝ := fun i ω ↦ ω i
  let γ₀ : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hγ₀_prob : IsProbabilityMeasure γ₀ :=
    ⟨by simp only [γ₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let γ : ((Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ)) → Measure Bool := fun _ ↦ γ₀
  let f : Bool → Bool → ℝ := fun θ x ↦ if x then (if θ then (100 : ℝ) else -100) else 0
  refine ⟨1, Bool, Bool, inferInstance, inferInstance, 100, P, Ω, inferInstance, μ, Z, γ, f,
    1 / 8, one_pos, by norm_num, hP_prob, ?_, hμ_prob, ?_, ?_, fun _ ↦ hγ₀_prob,
    fun _ hG ↦ hG.lintegral_prod_right', fun _ _ ↦ rfl, measurable_of_countable _, ?_,
    by norm_num, by norm_num, ?_⟩
  · rw [ae_iff]
    have hsub : {z : Bool × ℝ | ¬ |z.2| ≤ (100 : ℝ)} ⊆ {z : Bool × ℝ | z.2 ≠ 0} := fun z hz ↦ by
      rw [Set.mem_ofPred] at hz ⊢; intro h0; apply hz; norm_num [h0]
    refine measure_mono_null hsub ?_
    have hmeas : MeasurableSet {z : Bool × ℝ | z.2 ≠ (0 : ℝ)} :=
      (measurableSet_singleton (0 : ℝ)).compl.preimage measurable_snd
    dsimp only [P]
    rw [Measure.prod_apply hmeas]
    simp
  · exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  · intro i
    exact ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (2 * 1) ↦ P) i).map_eq⟩
  · intro θ x; dsimp only [f]; cases x <;> cases θ <;> norm_num
  · have h_int_γ₀ (g : Bool → ℝ) :
        ∫ θ, g θ ∂γ₀ = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
      have h1 : Integrable g (ENNReal.ofReal (1 / 2) • Measure.dirac true) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
      have h2 : Integrable g (ENNReal.ofReal (1 / 2) • Measure.dirac false) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
      rw [show γ₀ = ENNReal.ofReal (1 / 2) • Measure.dirac true +
          ENNReal.ofReal (1 / 2) • Measure.dirac false from rfl,
        integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
      simp [smul_eq_mul]
    have hmix_true : mixturePredictor f γ₀ true = 0 := by
      rw [mixturePredictor_apply, h_int_γ₀]; dsimp only [f]; norm_num
    have hmix_false : mixturePredictor f γ₀ false = 0 := by
      rw [mixturePredictor_apply, h_int_γ₀]; dsimp only [f]; norm_num
    have hvar_true (X : Fin 1 → Bool) (hX : X 0 = true) :
        empiricalVariance X f γ₀ = 10000 := by
      rw [empiricalVariance_def]
      simp_rw [empiricalNormSq_def, Fin.sum_univ_one, hX, hmix_true]
      rw [h_int_γ₀]; dsimp only [f]; norm_num
    have hvar_false (X : Fin 1 → Bool) (hX : X 0 = false) :
        empiricalVariance X f γ₀ = 0 := by
      rw [empiricalVariance_def]
      simp_rw [empiricalNormSq_def, Fin.sum_univ_one, hX, hmix_false]
      rw [h_int_γ₀]; dsimp only [f]; norm_num
    have hlog24 : Real.log (3 / (1 / 8 : ℝ)) < 4 := by
      have h52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hs
        linarith
      have he4 : (24 : ℝ) < Real.exp 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (24 : ℝ) < (5 / 2 : ℝ) ^ 4 := by norm_num
          _ ≤ Real.exp 1 ^ 4 := by gcongr
      calc Real.log (3 / (1 / 8 : ℝ)) = Real.log 24 := by norm_num
        _ < Real.log (Real.exp 4) := Real.log_lt_log (by norm_num) he4
        _ = 4 := Real.log_exp 4
    let bad : Set Ω := {ω | (Z ⟨0, by decide⟩ ω).1 = true ∧ (Z ⟨1, by decide⟩ ω).1 = false}
    have hsub_compl :
        {ω | transductiveVarTerm3 f γ (splitSampleZ Z ω) ≤
          3 * 100 * Real.log (3 / (1 / 8)) / ((1 : ℕ) : ℝ)} ⊆ badᶜ := by
      intro ω hω hbad
      rw [Set.mem_ofPred] at hω
      dsimp only [bad] at hbad
      have h1 : (fun i : Fin 1 ↦ ((splitSampleZ Z ω).1 i).1) 0 = true := by
        dsimp only; rw [splitSampleZ_fst]; exact hbad.1
      have h2 : (fun i : Fin 1 ↦ ((splitSampleZ Z ω).2 i).1) 0 = false := by
        dsimp only; rw [splitSampleZ_snd]; exact hbad.2
      have hterm : transductiveVarTerm3 f γ (splitSampleZ Z ω) = 5000 := by
        rw [transductiveVarTerm3_def]
        change (1 / 2 : ℝ) * empiricalVariance (fun i : Fin 1 ↦ ((splitSampleZ Z ω).1 i).1) f γ₀ -
          empiricalVariance (fun i : Fin 1 ↦ ((splitSampleZ Z ω).2 i).1) f γ₀ = 5000
        rw [hvar_true _ h1, hvar_false _ h2]; norm_num
      rw [hterm] at hω
      linarith
    have hZ_indep : iIndepFun Z μ :=
      ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have hZ_law : ∀ i, HasLaw (Z i) P μ := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin (2 * 1) ↦ P) i).map_eq⟩
    have hbad_eq : bad =
        (Z ⟨0, by decide⟩ ⁻¹' (({true} : Set Bool) ×ˢ Set.univ)) ∩
        (Z ⟨1, by decide⟩ ⁻¹' (({false} : Set Bool) ×ˢ Set.univ)) := by
      ext ω; simp [bad]
    have hS1 : MeasurableSet (({true} : Set Bool) ×ˢ (Set.univ : Set ℝ)) :=
      (measurableSet_singleton true).prod MeasurableSet.univ
    have hS2 : MeasurableSet (({false} : Set Bool) ×ˢ (Set.univ : Set ℝ)) :=
      (measurableSet_singleton false).prod MeasurableSet.univ
    have hbad_meas : MeasurableSet bad := by
      rw [hbad_eq]
      exact (hS1.preimage (measurable_pi_apply _)).inter (hS2.preimage (measurable_pi_apply _))
    have hP_bool (b₀ : Bool) : P (({b₀} : Set Bool) ×ˢ Set.univ) = ENNReal.ofReal (1 / 2) := by
      dsimp only [P, P𝒳]
      rw [Measure.prod_prod, add_apply, smul_apply, smul_apply]
      cases b₀ <;> simp
    have hbad_meas_val : μ bad = ENNReal.ofReal (1 / 4) := by
      rw [hbad_eq, (hZ_indep.indepFun (by decide :
          (⟨0, by decide⟩ : Fin (2 * 1)) ≠ ⟨1, by decide⟩)).measure_inter_preimage_eq_mul
          _ _ hS1 hS2,
        ← Measure.map_apply_of_aemeasurable (hZ_law _).aemeasurable hS1, (hZ_law _).map_eq,
        ← Measure.map_apply_of_aemeasurable (hZ_law _).aemeasurable hS2, (hZ_law _).map_eq,
        hP_bool true, hP_bool false, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hbad_c_val : μ badᶜ = ENNReal.ofReal (3 / 4) := by
      rw [measure_compl hbad_meas (measure_ne_top μ bad), measure_univ, hbad_meas_val,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    calc μ {ω | transductiveVarTerm3 f γ (splitSampleZ Z ω) ≤
          3 * 100 * Real.log (3 / (1 / 8)) / ((1 : ℕ) : ℝ)}
        ≤ μ badᶜ := measure_mono hsub_compl
      _ = ENNReal.ofReal (3 / 4) := hbad_c_val
      _ < ENNReal.ofReal (1 - (1 / 8) / 3) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
          norm_num

end TransductiveErrata

end Papers.arxiv_2306_17151
