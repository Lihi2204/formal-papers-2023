module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ali Devran Kara and Serdar Yuksel, "Q-Learning for Stochastic Control under General Information
Structures and Non-Markovian Environments", arXiv:2311.00123 (2023),
https://arxiv.org/abs/2311.00123v2. Original paper copyright (c) 2023 Ali Devran Kara and Serdar
Yuksel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_00123.QuantizedMDP
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Quantitative Wasserstein-Lipschitz and Weak-Feller Bounds for Quantized MDPs

Formalization of the quantitative Wasserstein-Lipschitz error bound, weak-Feller asymptotic
near-optimality, erratum counterexample for the omitted contraction condition $\beta \alpha_T < 1$,
and intended-domain non-vacuity witness on $[0, 1]$ from Section 3.2 (`\label{wass_assmpt}` and
Theorem, lines 621–648) of Kara and Yüksel (`arXiv:2311.00123`).

## Main declarations

* `Papers.arxiv_2311_00123.isWeakFellerKernel_of_wasserstein_lipschitz`,
  `Papers.arxiv_2311_00123.lipschitzWith_mdpOptValueBCF`,
  `Papers.arxiv_2311_00123.quantizedMDP_lipschitz_gap_bound`,
  `Papers.arxiv_2311_00123.quantizedMDP_lipschitz_iSup_gap_bound`:
  Wasserstein-Lipschitz quantitative error bounds.
* `Papers.arxiv_2311_00123.quantizedMDP_weakFeller_nearOptimal`,
  `Papers.arxiv_2311_00123.quantizedMDP_weakFeller_tendsto_zero`:
  weak Feller asymptotic near-optimality.
* `Papers.arxiv_2311_00123.quantizedMDP_counterexample_without_beta_alphaT_lt_one`,
  `Papers.arxiv_2311_00123.quantizedMDP_unitInterval_witness`:
  erratum counterexample and positive witness on $[0, 1]$.

## Source correspondence

* `NonMarkov_arxiv2.tex` (`arXiv:2311.00123`, lines 621–648):
  * `\label{wass_assmpt}` and Theorem (part (a), citing Corollary 12 of Kara–Saldi–Yüksel):
    `isWeakFellerKernel_of_wasserstein_lipschitz`, `lipschitzWith_mdpOptValueBCF`,
    `quantizedMDP_lipschitz_gap_bound`, `quantizedMDP_lipschitz_iSup_gap_bound`,
    `quantizedMDP_counterexample_without_beta_alphaT_lt_one`.
  * Theorem (part (b), weak Feller asymptotic optimality):
    `quantizedMDP_weakFeller_nearOptimal`, `quantizedMDP_weakFeller_tendsto_zero`.

## Formalization Notes

* In `\label{wass_assmpt}` and part (a) of the quantized MDP near-optimality theorem
  (`arXiv:2311.00123`, lines 621–638), the condition $\beta \alpha_T < 1$ is omitted from the
  stated hypotheses despite $(1 - \beta \alpha_T)^{-1}$ appearing in the Lipschitz modulus and
  gap bound. When $\beta \alpha_T > 1$, the stated RHS is strictly negative while the LHS is
  nonnegative (`quantizedMDP_counterexample_without_beta_alphaT_lt_one`). Adding
  $\beta \alpha_T < 1$ restores the bound (`quantizedMDP_lipschitz_gap_bound`,
  `quantizedMDP_lipschitz_iSup_gap_bound`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2311_00123

public section

private lemma abs_inf'_sub_inf'_le_local {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) {C : ℝ} (h : ∀ i ∈ s, |f i - g i| ≤ C) :
    |s.inf' hs f - s.inf' hs g| ≤ C := by
  rw [abs_sub_le_iff]
  have h1 : ∀ a b : ι → ℝ, (∀ i ∈ s, |a i - b i| ≤ C) → s.inf' hs a - s.inf' hs b ≤ C := by
    intro a b hab
    obtain ⟨i, hi, hbi⟩ := Finset.exists_mem_eq_inf' hs b
    calc
      s.inf' hs a - s.inf' hs b = s.inf' hs a - b i := by rw [← hbi]
      _ ≤ a i - b i := sub_le_sub_right (Finset.inf'_le a hi) _
      _ ≤ |a i - b i| := le_abs_self _
      _ ≤ C := hab i hi
  exact ⟨h1 f g h, h1 g f (fun i hi ↦ by rw [abs_sub_comm]; exact h i hi)⟩

/-! ### Part 5: Theorem 3.1(a) — Wasserstein–Lipschitz Quantitative Error Bound -/

section WassersteinLipschitzBound

variable {X U : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

private lemma abs_integral_sub_integral_le_mul_wasserstein
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (L : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (TauCeti.hasFiniteMoment_of_boundedSpace μ)).mp (TauCeti.hasFiniteMoment_of_boundedSpace ν)
  by_cases hL0 : L = 0
  · subst hL0
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hf_eq : f = fun _ ↦ f x₀ := funext fun x ↦ by
      have h := hf.dist_le_mul x x₀
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at h; exact h
    rw [hf_eq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, abs_zero,
      NNReal.coe_zero, zero_mul, le_refl]
  · have hLpos : (0 : ℝ) < L := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
    have h_one_side : ∀ (ρ₁ ρ₂ : Measure X) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
        TauCeti.wassersteinEDist 1 ρ₁ ρ₂ ≠ ∞ →
        ∫ x, f x ∂ρ₁ - ∫ x, f x ∂ρ₂ ≤ (L : ℝ) * (TauCeti.wassersteinEDist 1 ρ₁ ρ₂).toReal := by
      intro ρ₁ ρ₂ _ _ hne
      let g : X → ℝ := fun x ↦ (L : ℝ)⁻¹ * f x
      have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp only [g, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hLpos)]
        rw [inv_mul_le_iff₀ hLpos]
        simpa only [Real.dist_eq] using hf.dist_le_mul x y
      have hint_g : ∀ ρ : Measure X, [IsProbabilityMeasure ρ] → Integrable g ρ := fun ρ _ ↦
        hg_lip.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
        (hint_g ρ₁) (hint_g ρ₂)
      have htoReal := ENNReal.toReal_mono hne hkr
      have hdiff_le : ∫ x, g x ∂ρ₁ - ∫ x, g x ∂ρ₂ ≤ (TauCeti.wassersteinEDist 1 ρ₁ ρ₂).toReal := by
        by_cases hneg : 0 ≤ ∫ x, g x ∂ρ₁ - ∫ x, g x ∂ρ₂
        · rwa [ENNReal.toReal_ofReal hneg] at htoReal
        · exact (le_of_not_ge hneg).trans ENNReal.toReal_nonneg
      have hg_int : ∫ x, g x ∂ρ₁ - ∫ x, g x ∂ρ₂ = (L : ℝ)⁻¹ * (∫ x, f x ∂ρ₁ - ∫ x, f x ∂ρ₂) := by
        simp only [g, integral_const_mul, mul_sub]
      rw [hg_int, inv_mul_le_iff₀ hLpos] at hdiff_le; exact hdiff_le
    rw [abs_sub_le_iff]
    refine ⟨h_one_side μ ν hW_ne_top, ?_⟩
    have hcomm := TauCeti.wassersteinEDist_comm measurable_edist 1 ν μ
    rw [← hcomm]; exact h_one_side ν μ (hcomm ▸ hW_ne_top)

/-- Every $W_1$-Lipschitz Markov transition kernel on a compact metric space is weakly Feller. -/
theorem isWeakFellerKernel_of_wasserstein_lipschitz (κ : Kernel X X) [IsMarkovKernel κ]
    {αT : ℝ} (hαT₀ : 0 ≤ αT)
    (hW : ∀ x x' : X, (TauCeti.wassersteinEDist 1 (κ x) (κ x')).toReal ≤ αT * dist x x') :
    IsWeakFellerKernel κ := by
  rw [isWeakFellerKernel_iff_forall_continuous]
  have _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let μκ : X → ProbabilityMeasure X := fun x ↦ ⟨κ x, inferInstance⟩
  let Φ : X → TauCeti.WassersteinSpace 1 X := fun x ↦
    TauCeti.WassersteinSpace.mk (μκ x) (TauCeti.hasFiniteMoment_of_boundedSpace (μκ x : Measure X))
  have hΦ_coe : ∀ x : X, ((TauCeti.WassersteinSpace.toProbabilityMeasure (Φ x) :
      ProbabilityMeasure X) : Measure X) = κ x := fun x ↦ by
    have h1 : TauCeti.WassersteinSpace.toProbabilityMeasure (Φ x) = μκ x :=
      TauCeti.WassersteinSpace.coe_mk (μκ x) _
    rw [h1]; rfl
  have hΦ_cont : Continuous Φ := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / (αT + 1), div_pos hε (by linarith), fun x' hx' ↦ by
      rw [TauCeti.WassersteinSpace.dist_def (Φ x') (Φ x), hΦ_coe x', hΦ_coe x]
      calc
        (TauCeti.wassersteinEDist 1 (κ x') (κ x)).toReal ≤ αT * dist x' x := hW x' x
        _ ≤ (αT + 1) * dist x' x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (αT + 1) * (ε / (αT + 1)) := mul_lt_mul_of_pos_left hx' (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)⟩
  have hprob_cont : Continuous (fun x : X ↦ TauCeti.WassersteinSpace.toProbabilityMeasure (Φ x)) :=
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp hΦ_cont
  intro f
  have hcomp := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hprob_cont
  have heq : (fun x : X ↦ ∫ y, f y ∂(κ x)) =
      (fun μ : ProbabilityMeasure X ↦ ∫ y, f y ∂(μ : Measure X)) ∘
        (fun x : X ↦ TauCeti.WassersteinSpace.toProbabilityMeasure (Φ x)) := by
    ext x; simp only [Function.comp_apply, hΦ_coe]
  rw [heq]; exact hcomp

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
/-- Every Lipschitz-in-state cost function $c : X \to U \to \mathbb{R}$ is continuous in $x$ for
each fixed action $u$. -/
lemma continuous_of_lipschitz_bound {c : X → U → ℝ} {αc : ℝ} (hαc₀ : 0 ≤ αc)
    (hc_lip : ∀ x x' u, |c x u - c x' u| ≤ αc * dist x x') (u : U) :
    Continuous (fun x ↦ c x u) :=
  (LipschitzWith.of_dist_le_mul (K := (⟨αc, hαc₀⟩ : ℝ≥0)) fun x x' ↦ by
    change |c x u - c x' u| ≤ αc * dist x x'; exact hc_lip x x' u).continuous

variable [Fintype U] [Nonempty U]

omit [Fintype U] [Nonempty U] in
private lemma abs_mdpQOpBCF_sub_le_of_lipschitz (T : U → Kernel X X)
    (hT_markov : ∀ u, IsMarkovKernel (T u)) (hT_wf : ∀ u, IsWeakFellerKernel (T u))
    (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u))
    {β αc αT : ℝ} (hβ₀ : 0 ≤ β) {L : ℝ≥0} {v : X →ᵇ ℝ} (hv : LipschitzWith L v)
    (hc_lip : ∀ x x' u, |c x u - c x' u| ≤ αc * dist x x')
    (hT_lip : ∀ x x' u, (TauCeti.wassersteinEDist 1 (T u x) (T u x')).toReal ≤ αT * dist x x')
    (x x' : X) (u : U) :
    |mdpQOpBCF T hT_markov hT_wf c hc β v u x - mdpQOpBCF T hT_markov hT_wf c hc β v u x'| ≤
      (αc + β * ((L : ℝ) * αT)) * dist x x' := by
  have _ : IsMarkovKernel (T u) := hT_markov u
  simp only [mdpQOpBCF_apply]
  have hsplit : c x u + β * ∫ y, v y ∂(T u x) - (c x' u + β * ∫ y, v y ∂(T u x')) =
      (c x u - c x' u) + β * (∫ y, v y ∂(T u x) - ∫ y, v y ∂(T u x')) := by ring
  rw [hsplit]
  have hW := abs_integral_sub_integral_le_mul_wasserstein (μ := T u x) (ν := T u x') hv
  calc
    |(c x u - c x' u) + β * (∫ y, v y ∂(T u x) - ∫ y, v y ∂(T u x'))|
        ≤ |c x u - c x' u| + |β * (∫ y, v y ∂(T u x) - ∫ y, v y ∂(T u x'))| := abs_add_le _ _
    _ = |c x u - c x' u| + β * |∫ y, v y ∂(T u x) - ∫ y, v y ∂(T u x')| := by
      rw [abs_mul, abs_of_nonneg hβ₀]
    _ ≤ αc * dist x x' + β * ((L : ℝ) * (TauCeti.wassersteinEDist 1 (T u x) (T u x')).toReal) :=
      add_le_add (hc_lip x x' u) (mul_le_mul_of_nonneg_left hW hβ₀)
    _ ≤ αc * dist x x' + β * ((L : ℝ) * (αT * dist x x')) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hT_lip x x' u) L.coe_nonneg) hβ₀) _
    _ = (αc + β * ((L : ℝ) * αT)) * dist x x' := by ring

/-- Spatial Lipschitz propagation: under $\alpha_c$-Lipschitz cost, $\alpha_T$-$W_1$-Lipschitz
transition kernels, $0 \le \beta < 1$, and $\beta \alpha_T < 1$, the optimal discounted cost
function $J_\beta^*$ is Lipschitz with constant $\alpha_c / (1 - \beta \alpha_T)$. -/
theorem lipschitzWith_mdpOptValueBCF (T : U → Kernel X X)
    (hT_markov : ∀ u, IsMarkovKernel (T u)) (hT_wf : ∀ u, IsWeakFellerKernel (T u))
    (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u))
    {β αc αT : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαc₀ : 0 ≤ αc) (hβαT : β * αT < 1)
    (hc_lip : ∀ x x' u, |c x u - c x' u| ≤ αc * dist x x')
    (hT_lip : ∀ x x' u, (TauCeti.wassersteinEDist 1 (T u x) (T u x')).toReal ≤ αT * dist x x') :
    LipschitzWith ⟨αc / (1 - β * αT), div_nonneg hαc₀ (sub_pos.mpr hβαT).le⟩
      (mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁) := by
  let LJ : ℝ≥0 := ⟨αc / (1 - β * αT), div_nonneg hαc₀ (sub_pos.mpr hβαT).le⟩
  have h1βαT : 0 < 1 - β * αT := sub_pos.mpr hβαT
  have hLJ_eq : αc + β * ((LJ : ℝ) * αT) = (LJ : ℝ) := by
    change αc + β * (αc / (1 - β * αT) * αT) = αc / (1 - β * αT)
    field_simp [h1βαT.ne']; ring
  have hInv : ∀ v : X →ᵇ ℝ, LipschitzWith LJ v →
      LipschitzWith LJ (mdpBellmanOpBCF T hT_markov hT_wf c hc β v) := fun v hv ↦ by
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    rw [Real.dist_eq, mdpBellmanOpBCF_apply, mdpBellmanOpBCF_apply]
    refine abs_inf'_sub_inf'_le_local Finset.univ Finset.univ_nonempty _ _ fun u _ ↦ ?_
    exact (abs_mdpQOpBCF_sub_le_of_lipschitz T hT_markov hT_wf c hc hβ₀ hv hc_lip hT_lip
      x x' u).trans (by rw [hLJ_eq])
  have hiter : ∀ n : ℕ, LipschitzWith LJ ((mdpBellmanOpBCF T hT_markov hT_wf c hc β)^[n] 0) := by
    intro n
    induction n with
    | zero => rw [Function.iterate_zero_apply]; exact (LipschitzWith.const (0 : ℝ)).weaken zero_le
    | succ n ih => rw [Function.iterate_succ_apply']; exact hInv _ ih
  have hpt : ∀ x : X, Tendsto (fun n : ℕ ↦ ((mdpBellmanOpBCF T hT_markov hT_wf c hc β)^[n] 0) x)
      atTop (𝓝 (mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x)) := fun x ↦
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto _).comp
      (tendsto_iterate_mdpBellmanOpBCF T hT_markov hT_wf c hc hβ₀ hβ₁ 0)
  exact LipschitzWith.of_dist_le_mul fun x x' ↦
    le_of_tendsto ((hpt x).dist (hpt x')) (Eventually.of_forall fun n ↦
      (hiter n).dist_le_mul x x')

/-- Quantitative near-optimality bound for quantized Q-learning (pointwise form): under
$\alpha_c$-Lipschitz cost, $\alpha_T$-$W_1$-Lipschitz transitions, $0 \le \beta < 1$, and
$\beta \alpha_T < 1$, for every state $x_0 \in X$,
$|J_\beta(x_0, \hat{\gamma}) - J_\beta^*(x_0)| \le
\frac{2 \alpha_c}{(1 - \beta)^2 (1 - \beta \alpha_T)} \bar{L}$. -/
theorem quantizedMDP_lipschitz_gap_bound
    {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
    (c : X → U → ℝ) {g : X → S} (hg : Measurable g)
    (ν : S → U → Measure X) (hν_prob : ∀ s u, IsProbabilityMeasure (ν s u))
    (hν_supp : ∀ s u, (ν s u) (g ⁻¹' {s})ᶜ = 0)
    {β αc αT : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαc₀ : 0 ≤ αc) (hαT₀ : 0 ≤ αT)
    (hβαT : β * αT < 1)
    (hc_lip : ∀ x x' u, |c x u - c x' u| ≤ αc * dist x x')
    (hT_lip : ∀ x x' u, (TauCeti.wassersteinEDist 1 (T u x) (T u x')).toReal ≤ αT * dist x x')
    (x₀ : X) :
    let hc := continuous_of_lipschitz_bound hαc₀ hc_lip
    let hT_wf : ∀ u, IsWeakFellerKernel (T u) := fun u ↦
      let _ : IsMarkovKernel (T u) := hT_markov u
      isWeakFellerKernel_of_wasserstein_lipschitz (T u) hαT₀ (fun x x' ↦ hT_lip x x' u)
    |mdpPolicyValue T c β (quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁) x₀ -
      mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x₀| ≤
      (2 * αc / ((1 - β) ^ 2 * (1 - β * αT))) * quantizerRadius g := by
  intro hc hT_wf
  have h1βαT : 0 < 1 - β * αT := sub_pos.mpr hβαT
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let LJ : ℝ≥0 := ⟨αc / (1 - β * αT), div_nonneg hαc₀ h1βαT.le⟩
  have hJ_lip := lipschitzWith_mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ hαc₀ hβαT hc_lip hT_lip
  have hLJ_eq : αc + β * ((LJ : ℝ) * αT) = (LJ : ℝ) := by
    change αc + β * (αc / (1 - β * αT) * αT) = αc / (1 - β * αT)
    field_simp [h1βαT.ne']; ring
  have hQ_osc : ∀ (x x' : X) (u : U), g x = g x' →
      |mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x -
        mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x'| ≤
        (LJ : ℝ) * quantizerRadius g := fun x x' u hgx ↦ by
    have h1 := abs_mdpQOpBCF_sub_le_of_lipschitz T hT_markov hT_wf c hc hβ₀ hJ_lip hc_lip hT_lip
      x x' u
    rw [hLJ_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (dist_le_quantizerRadius_of_eq g hgx) LJ.coe_nonneg)
  have hmain := quantizedMDP_gap_le_of_cell_oscillation T hT_markov hT_wf c hc hg ν hν_prob
    hν_supp hβ₀ hβ₁ hQ_osc x₀
  have hring : 2 * ((LJ : ℝ) * quantizerRadius g) / (1 - β) ^ 2 =
      (2 * αc / ((1 - β) ^ 2 * (1 - β * αT))) * quantizerRadius g := by
    change 2 * (αc / (1 - β * αT) * quantizerRadius g) / (1 - β) ^ 2 = _
    field_simp [h1β.ne', h1βαT.ne']
  exact hring ▸ hmain

/-- Quantitative near-optimality bound for quantized Q-learning (supremum form):
$\sup_{x_0 \in X} |J_\beta(x_0, \hat{\gamma}) - J_\beta^*(x_0)| \le
\frac{2 \alpha_c}{(1 - \beta)^2 (1 - \beta \alpha_T)} \bar{L}$. -/
theorem quantizedMDP_lipschitz_iSup_gap_bound
    {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
    (c : X → U → ℝ) {g : X → S} (hg : Measurable g)
    (ν : S → U → Measure X) (hν_prob : ∀ s u, IsProbabilityMeasure (ν s u))
    (hν_supp : ∀ s u, (ν s u) (g ⁻¹' {s})ᶜ = 0)
    {β αc αT : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαc₀ : 0 ≤ αc) (hαT₀ : 0 ≤ αT)
    (hβαT : β * αT < 1)
    (hc_lip : ∀ x x' u, |c x u - c x' u| ≤ αc * dist x x')
    (hT_lip : ∀ x x' u, (TauCeti.wassersteinEDist 1 (T u x) (T u x')).toReal ≤ αT * dist x x') :
    let hc := continuous_of_lipschitz_bound hαc₀ hc_lip
    let hT_wf : ∀ u, IsWeakFellerKernel (T u) := fun u ↦
      let _ : IsMarkovKernel (T u) := hT_markov u
      isWeakFellerKernel_of_wasserstein_lipschitz (T u) hαT₀ (fun x x' ↦ hT_lip x x' u)
    (⨆ x₀ : X, |mdpPolicyValue T c β (quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁) x₀ -
      mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x₀|) ≤
      (2 * αc / ((1 - β) ^ 2 * (1 - β * αT))) * quantizerRadius g :=
  ciSup_le fun x₀ ↦
    quantizedMDP_lipschitz_gap_bound T hT_markov c hg ν hν_prob hν_supp hβ₀ hβ₁ hαc₀ hαT₀
      hβαT hc_lip hT_lip x₀

end WassersteinLipschitzBound

/-! ### Part 6: Theorem 3.1(b) — Weak Feller Asymptotic Near-Optimality -/

section WeakFellerAsymptotic

variable {X U : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype U] [Nonempty U] [MeasurableSpace U] [DiscreteMeasurableSpace U]

/-- Weak Feller near-optimality: assuming only compact metric $X$, finite $U$, continuous cost
$c(\cdot, u)$, weakly Feller Markov kernels $T(u)$, and $\beta \in [0, 1)$, for every $\varepsilon
> 0$ there exists $\delta > 0$ such that every measurable quantizer $g : X \to S$ onto a finite
nonempty space with $\bar{L}(g) \le \delta$ and every cell-supported probability weighting $\nu$
yields $|J_\beta(x_0, \hat{\gamma}) - J_\beta^*(x_0)| \le \varepsilon$ for all $x_0 \in X$. -/
theorem quantizedMDP_weakFeller_nearOptimal (T : U → Kernel X X)
    (hT_markov : ∀ u, IsMarkovKernel (T u)) (hT_wf : ∀ u, IsWeakFellerKernel (T u))
    (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : Type) [Fintype S] [Nonempty S] [MeasurableSpace S]
      [DiscreteMeasurableSpace S] (g : X → S) (hg : Measurable g)
      (ν : S → U → Measure X) (hν_prob : ∀ s u, IsProbabilityMeasure (ν s u))
      (_hν_supp : ∀ s u, (ν s u) (g ⁻¹' {s})ᶜ = 0),
      quantizerRadius g ≤ δ →
      ∀ x₀ : X,
        |mdpPolicyValue T c β (quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁) x₀ -
          mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x₀| ≤ ε := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let η : ℝ := ε * (1 - β) ^ 2 / 2
  have hη : 0 < η := by positivity
  have hδu : ∀ u : U, ∃ δu > 0, ∀ x x' : X, dist x x' < δu →
      |mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x -
        mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x'| < η := fun u ↦ by
    have huc := CompactSpace.uniformContinuous_of_continuous
      (mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u).continuous
    obtain ⟨δu, hδu_pos, hδu_prop⟩ := Metric.uniformContinuous_iff.mp huc η hη
    exact ⟨δu, hδu_pos, fun x x' hxx' ↦ by simpa only [Real.dist_eq] using hδu_prop hxx'⟩
  choose δu hδu_pos hδu_prop using hδu
  let δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty δu
  have hδmin_pos : 0 < δmin := by
    rw [Finset.lt_inf'_iff]
    exact fun u _ ↦ hδu_pos u
  refine ⟨δmin / 2, half_pos hδmin_pos, ?_⟩
  intro S _ _ _ _ g hg ν hν_prob hν_supp hrad x₀
  have hQ_osc : ∀ (x x' : X) (u : U), g x = g x' →
      |mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x -
        mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x'| ≤ η := fun x x' u hgx ↦ by
    have hdist : dist x x' < δu u :=
      (dist_le_quantizerRadius_of_eq g hgx).trans_lt <|
        hrad.trans_lt <| (half_lt_self hδmin_pos).trans_le (Finset.inf'_le δu (Finset.mem_univ u))
    exact (hδu_prop u x x' hdist).le
  have hgap := quantizedMDP_gap_le_of_cell_oscillation T hT_markov hT_wf c hc hg ν hν_prob
    hν_supp hβ₀ hβ₁ hQ_osc x₀
  have hη_eq : 2 * η / (1 - β) ^ 2 = ε := by dsimp only [η]; field_simp [h1β.ne']
  exact hη_eq ▸ hgap

/-- Sequential weak Feller asymptotic optimality: for any sequence of finite quantizers
$(S_n, g_n, \nu_n)$ with $\bar{L}(g_n) \to 0$, the worst-case optimality gap
$\sup_{x_0 \in X} |J_\beta(x_0, \hat{\gamma}_n) - J_\beta^*(x_0)|$ converges to $0$. -/
theorem quantizedMDP_weakFeller_tendsto_zero [Nonempty X] (T : U → Kernel X X)
    (hT_markov : ∀ u, IsMarkovKernel (T u)) (hT_wf : ∀ u, IsWeakFellerKernel (T u))
    (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (S : ℕ → Type) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, DiscreteMeasurableSpace (S n)]
    (g : ∀ n, X → S n) (hg : ∀ n, Measurable (g n))
    (ν : ∀ n, S n → U → Measure X) (hν_prob : ∀ n s u, IsProbabilityMeasure (ν n s u))
    (hν_supp : ∀ n s u, (ν n s u) ((g n) ⁻¹' {s})ᶜ = 0)
    (hrad : Tendsto (fun n ↦ quantizerRadius (g n)) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ ⨆ x₀ : X,
        |mdpPolicyValue T c β
            (quantizedGreedyPolicy T hT_markov (hg n) (ν n) (hν_prob n) c hβ₀ hβ₁) x₀ -
          mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x₀|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := quantizedMDP_weakFeller_nearOptimal T hT_markov hT_wf c hc hβ₀ hβ₁
    (half_pos hε)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrad) δ hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hrad_n : quantizerRadius (g n) ≤ δ := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (quantizerRadius_nonneg (g n))] at h; exact h.le
  let err := fun x₀ : X ↦ |mdpPolicyValue T c β
    (quantizedGreedyPolicy T hT_markov (hg n) (ν n) (hν_prob n) c hβ₀ hβ₁) x₀ -
    mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x₀|
  have hpt : ∀ x₀ : X, err x₀ ≤ ε / 2 := hδ (S n) (g n) (hg n) (ν n) (hν_prob n) (hν_supp n) hrad_n
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hsup_nonneg : 0 ≤ ⨆ x, err x :=
    (abs_nonneg _).trans (le_ciSup ⟨ε / 2, by rintro _ ⟨x, rfl⟩; exact hpt x⟩ x₀)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  exact (ciSup_le hpt).trans_lt (half_lt_self hε)

end WeakFellerAsymptotic

/-! ### Part 7: Erratum Counterexample and Intended-Domain Non-Vacuity Witness -/

section CounterexampleAndWitness

/-- Sharpness counterexample for the omitted condition $\beta \alpha_T < 1$ in the quantitative
near-optimality bound: on the compact metric space $X = [0, 1]$ with $U = \mathrm{Unit}$,
$\beta = 1/2$, $c(x, ()) = x$, deterministic identity dynamics $T(())(x) = \delta_x$,
$\alpha_c = 1 > 0$, $\alpha_T = 3 > 0$, and trivial single-bin quantization $g \equiv ()$
($\bar{L} = 1$), all Lipschitz and Wasserstein assumptions hold, yet the stated upper bound
$\frac{2 \alpha_c}{(1 - \beta)^2 (1 - \beta \alpha_T)} \bar{L} = -16 < 0$ is strictly smaller
than the nonnegative optimality gap $\sup_{x_0} |J_\beta(x_0, \hat{\gamma}) - J_\beta^*(x_0)|$. -/
theorem quantizedMDP_counterexample_without_beta_alphaT_lt_one :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (U : Type) (_ : Fintype U) (_ : Nonempty U)
      (_ : MeasurableSpace U) (_ : DiscreteMeasurableSpace U)
      (S : Type) (_ : Fintype S) (_ : Nonempty S)
      (_ : MeasurableSpace S) (_ : DiscreteMeasurableSpace S)
      (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
      (hT_wf : ∀ u, IsWeakFellerKernel (T u))
      (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u))
      (g : X → S) (hg : Measurable g)
      (ν : S → U → Measure X) (hν_prob : ∀ s u, IsProbabilityMeasure (ν s u))
      (β αc αT : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1),
      0 < αc ∧ 0 < αT ∧
      (∀ s u, (ν s u) (g ⁻¹' {s})ᶜ = 0) ∧
      (∀ x x' u, |c x u - c x' u| ≤ αc * dist x x') ∧
      (∀ x x' u, (TauCeti.wassersteinEDist 1 (T u x) (T u x')).toReal ≤ αT * dist x x') ∧
      (2 * αc / ((1 - β) ^ 2 * (1 - β * αT))) * quantizerRadius g <
        ⨆ x₀ : X,
          |mdpPolicyValue T c β (quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁) x₀ -
            mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x₀| := by
  let X := Set.Icc (0 : ℝ) 1
  let x₀ : X := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : X := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let T : Unit → Kernel X X := fun _ ↦ Kernel.deterministic id measurable_id
  have hT_markov : ∀ u : Unit, IsMarkovKernel (T u) := fun _ ↦ inferInstance
  have hT_wf : ∀ u : Unit, IsWeakFellerKernel (T u) := fun _ ↦
    isWeakFellerKernel_deterministic continuous_id
  let c : X → Unit → ℝ := fun x _ ↦ (x : ℝ)
  have hc : ∀ u : Unit, Continuous (fun x : X ↦ c x u) := fun _ ↦ continuous_subtype_val
  let g : X → Unit := fun _ ↦ ()
  have hg : Measurable g := measurable_const
  let ν : Unit → Unit → Measure X := fun _ _ ↦ Measure.dirac x₀
  have hν_prob : ∀ s u : Unit, IsProbabilityMeasure (ν s u) := fun _ _ ↦ inferInstance
  have hν_supp : ∀ s u : Unit, (ν s u) (g ⁻¹' {s})ᶜ = 0 := fun s u ↦ by
    have hpre : g ⁻¹' {s} = Set.univ := by ext x; simp [g]
    simp [hpre]
  have hc_lip : ∀ (x x' : X) (u : Unit), |c x u - c x' u| ≤ (1 : ℝ) * dist x x' := fun _ _ _ ↦ by
    simp only [c, one_mul, Subtype.dist_eq, Real.dist_eq, le_refl]
  have hT_lip : ∀ (x x' : X) (u : Unit),
      (TauCeti.wassersteinEDist 1 (T u x) (T u x')).toReal ≤ (3 : ℝ) * dist x x' := fun x x' _ ↦ by
    simp only [T, Kernel.deterministic_apply, id_eq]
    rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num) x x', edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
    linarith [dist_nonneg (x := x) (y := x')]
  have hrad : quantizerRadius g = 1 := by
    rw [quantizerRadius_def]
    have hpre : g ⁻¹' {()} = Set.univ := by ext x; simp [g]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sup'_singleton, hpre]
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ ?_) ?_
    · rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩
    · have hdist : dist x₀ x₁ = 1 := by simp [x₀, x₁, Subtype.dist_eq, Real.dist_eq]
      exact hdist ▸ Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (Set.mem_univ _) (Set.mem_univ _)
  have hβ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨X, inferInstance, inferInstance, ⟨x₀⟩, inferInstance, inferInstance,
    Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    T, hT_markov, hT_wf, c, hc, g, hg, ν, hν_prob, 1 / 2, 1, 3, hβ₀, hβ₁,
    by norm_num, by norm_num, hν_supp, hc_lip, hT_lip, ?_⟩
  rw [show (2 * (1 : ℝ) / ((1 - 1 / 2) ^ 2 * (1 - 1 / 2 * 3))) * quantizerRadius g = -16 by
    rw [hrad]; norm_num]
  have hnonneg : 0 ≤ ⨆ x : X, |mdpPolicyValue T c (1 / 2)
      (quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁) x -
      mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x| := by
    let γhat := quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁
    obtain ⟨_, B, _, hB⟩ := measurable_and_bounded_mdpPolicyValue T hT_markov c hc hβ₀ hβ₁
      (measurable_quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁)
    let Jstar := mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁
    exact (abs_nonneg _).trans (le_ciSup ⟨B + ‖Jstar‖, by
      rintro _ ⟨x, rfl⟩; exact (abs_sub _ _).trans (add_le_add (hB x) (Jstar.norm_coe_le_norm x))⟩
      x₀)
  linarith

/-- Intended-domain non-vacuity witness on the compact interval $X = [0, 1]$ with binary actions
$U = \mathrm{Bool}$, nontrivial contraction dynamics $x \mapsto \frac{1}{2} x$ (for `false`) and
$x \mapsto \frac{1}{2} x + \frac{1}{2}$ (for `true`), cost
$c(x, u) = x + \mathbf{1}_{u = \mathrm{true}}$, discount factor $\beta = 1 / 2$, Lipschitz
constants $\alpha_c = 1$, $\alpha_T = 1 / 2$ satisfying $\beta \alpha_T = 1 / 4 < 1$, and a
two-bin midpoint quantizer $g : [0, 1] \to \mathrm{Bool}$ with $\bar{L}(g) \le 1 / 2$, verifying
all hypotheses and the quantitative optimality gap bound simultaneously. -/
theorem quantizedMDP_unitInterval_witness :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (U : Type) (_ : Fintype U) (_ : Nonempty U)
      (_ : MeasurableSpace U) (_ : DiscreteMeasurableSpace U)
      (S : Type) (_ : Fintype S) (_ : Nonempty S)
      (_ : MeasurableSpace S) (_ : DiscreteMeasurableSpace S)
      (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
      (hT_wf : ∀ u, IsWeakFellerKernel (T u))
      (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u))
      (g : X → S) (hg : Measurable g)
      (ν : S → U → Measure X) (hν_prob : ∀ s u, IsProbabilityMeasure (ν s u))
      (β αc αT : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1),
      0 < αc ∧ 0 < αT ∧ β * αT < 1 ∧
      (∀ s u, (ν s u) (g ⁻¹' {s})ᶜ = 0) ∧
      (∀ x x' u, |c x u - c x' u| ≤ αc * dist x x') ∧
      (∀ x x' u, (TauCeti.wassersteinEDist 1 (T u x) (T u x')).toReal ≤ αT * dist x x') ∧
      quantizerRadius g ≤ 1 / 2 ∧
      ∀ x₀ : X,
        |mdpPolicyValue T c β (quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁) x₀ -
          mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x₀| ≤
          (2 * αc / ((1 - β) ^ 2 * (1 - β * αT))) * quantizerRadius g := by
  let X := Set.Icc (0 : ℝ) 1
  let f : Bool → X → X := fun u x ↦
    if u then ⟨(x : ℝ) / 2 + 1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
    else ⟨(x : ℝ) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
  have hf_cont : ∀ u : Bool, Continuous (f u) := fun u ↦ by
    cases u
    · exact Continuous.subtype_mk (continuous_subtype_val.div_const 2) _
    · exact Continuous.subtype_mk ((continuous_subtype_val.div_const 2).add continuous_const) _
  let T : Bool → Kernel X X := fun u ↦ Kernel.deterministic (f u) (hf_cont u).measurable
  have hT_markov : ∀ u : Bool, IsMarkovKernel (T u) := fun _ ↦ inferInstance
  have hT_wf : ∀ u : Bool, IsWeakFellerKernel (T u) := fun u ↦
    isWeakFellerKernel_deterministic (hf_cont u)
  let c : X → Bool → ℝ := fun x u ↦ (x : ℝ) + if u then 1 else 0
  have hc : ∀ u : Bool, Continuous (fun x : X ↦ c x u) := fun _ ↦
    continuous_subtype_val.add continuous_const
  let g : X → Bool := fun x ↦ decide ((1 / 2 : ℝ) ≤ (x : ℝ))
  have hg : Measurable g := by
    have heq : g = fun x : X ↦ if (1 / 2 : ℝ) ≤ (x : ℝ) then true else false := by
      ext x; by_cases h : (1 / 2 : ℝ) ≤ (x : ℝ) <;> simp [g]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const continuous_subtype_val.measurable)
      measurable_const measurable_const
  let xLo : X := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let xHi : X := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let ν : Bool → Bool → Measure X := fun s _ ↦ if s then Measure.dirac xHi else Measure.dirac xLo
  have hν_prob : ∀ s u : Bool, IsProbabilityMeasure (ν s u) := fun s _ ↦ by
    cases s <;> dsimp only [ν] <;> infer_instance
  have hν_supp : ∀ s u : Bool, (ν s u) (g ⁻¹' {s})ᶜ = 0 := fun s _ ↦ by
    cases s
    · have hxLo : xLo ∈ g ⁻¹' {false} := by change g xLo = false; simp [g, xLo]
      simp [ν, hxLo]
    · have hxHi : xHi ∈ g ⁻¹' {true} := by
        change g xHi = true; simp only [g, xHi, decide_eq_true_eq]; norm_num
      simp [ν, hxHi]
  have hc_lip : ∀ (x x' : X) (u : Bool), |c x u - c x' u| ≤ (1 : ℝ) * dist x x' := fun _ _ _ ↦ by
    simp only [c, add_sub_add_right_eq_sub, one_mul, Subtype.dist_eq, Real.dist_eq, le_refl]
  have hT_lip : ∀ (x x' : X) (u : Bool),
      (TauCeti.wassersteinEDist 1 (T u x) (T u x')).toReal ≤ (1 / 2 : ℝ) * dist x x' := by
    intro x x' u
    simp only [T, Kernel.deterministic_apply]
    rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
    cases u
    · simp only [f, Bool.false_eq_true, ↓reduceIte, Subtype.dist_eq, Real.dist_eq]
      rw [show (x : ℝ) / 2 - (x' : ℝ) / 2 = (1 / 2 : ℝ) * ((x : ℝ) - (x' : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · simp only [f, ↓reduceIte, Subtype.dist_eq, Real.dist_eq]
      rw [show ((x : ℝ) / 2 + 1 / 2) - ((x' : ℝ) / 2 + 1 / 2) =
          (1 / 2 : ℝ) * ((x : ℝ) - (x' : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hrad : quantizerRadius g ≤ 1 / 2 := by
    rw [quantizerRadius_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun a ha b hb ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    cases s
    · have ha' : (a : ℝ) < 1 / 2 := lt_of_not_ge (of_decide_eq_false (ha : g a = false))
      have hb' : (b : ℝ) < 1 / 2 := lt_of_not_ge (of_decide_eq_false (hb : g b = false))
      exact ⟨by linarith [a.2.1, hb'], by linarith [b.2.1, ha']⟩
    · have ha' : (1 / 2 : ℝ) ≤ (a : ℝ) := of_decide_eq_true (ha : g a = true)
      have hb' : (1 / 2 : ℝ) ≤ (b : ℝ) := of_decide_eq_true (hb : g b = true)
      exact ⟨by linarith [ha', b.2.2], by linarith [hb', a.2.2]⟩
  exact ⟨X, inferInstance, inferInstance, ⟨xLo⟩, inferInstance, inferInstance,
    Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    T, hT_markov, hT_wf, c, hc, g, hg, ν, hν_prob, 1 / 2, 1, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hν_supp, hc_lip, hT_lip, hrad, fun x₀ ↦
      quantizedMDP_lipschitz_gap_bound T hT_markov c hg ν hν_prob hν_supp
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc_lip hT_lip x₀⟩

end CounterexampleAndWitness

end

end Papers.arxiv_2311_00123
