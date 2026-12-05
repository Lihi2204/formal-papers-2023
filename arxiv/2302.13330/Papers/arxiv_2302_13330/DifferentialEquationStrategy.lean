module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.DifferentialEquationMethod

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Edge-History Filtration Bridge for the Differential Equation Method

Edge-history filtration `SemiRandomStrategy.edgeFiltration`, exact one-step PMF conditional
expectation formula `SemiRandomStrategy.oneStepExp`, and specialization of the non-asymptotic
differential equation method to `SemiRandomStrategy` trajectories under standard Lean axioms for
*Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh
(`arXiv:2302.13330`).

## Main declarations

* `SemiRandomStrategy.trajEdgePrefix`, `SemiRandomStrategy.edgeFiltration`,
  `SemiRandomStrategy.stronglyAdapted_edgeFiltration_of_hist`: natural edge-history filtration on
  infinite sample trajectories.
* `SemiRandomStrategy.oneStepExp`, `SemiRandomStrategy.condExp_edgeFiltration_ae_eq`,
  `SemiRandomStrategy.prob_differential_equation_method`: exact one-step conditional expectation on
  `S.trajMeasure` and strategy-level differential equation method.

## Source correspondence

Source file: `main.tex`:
* Section 2.3 (`\label{thm:differential_equation_method}`, lines 210--239): strategy-level
  specialization of Theorem 2.1 on `S.trajMeasure`.

## Formalization Notes

* See `Papers.arxiv_2302_13330.DifferentialEquationMethod` and
  `Papers.arxiv_2302_13330.DifferentialEquationErratum` regarding the good-step truncation in the
  Trend Hypothesis when $\gamma > 0$.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section StrategyBridge

namespace SemiRandomStrategy

/-- Edge-history prefix of length `t` extracted from an infinite sample trajectory `ω`. -/
def trajEdgePrefix {n k : ℕ} (t : ℕ) (ω : ℕ → StepSample n k) : Fin t → Fin n × Fin n :=
  fun s ↦ trajEdges ω s

@[simp, grind =]
theorem trajEdgePrefix_apply {n k : ℕ} (t : ℕ) (ω : ℕ → StepSample n k) (s : Fin t) :
    trajEdgePrefix t ω s = trajEdges ω s := (rfl)

/-- Natural edge-history filtration `ℱ_t = σ(trajEdges ω 0, …, trajEdges ω (t - 1))` on the
infinite trajectory space `ℕ → StepSample n k`. -/
def edgeFiltration (n k : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → StepSample n k)) where
  seq t := MeasurableSpace.comap (trajEdgePrefix (n := n) (k := k) t) inferInstance
  mono' t₁ t₂ ht := by
    intro s hs
    obtain ⟨A, _, rfl⟩ := hs
    let trunc : (Fin t₂ → Fin n × Fin n) → (Fin t₁ → Fin n × Fin n) :=
      fun hist i ↦ hist (Fin.castLE ht i)
    refine ⟨trunc ⁻¹' A, MeasurableSet.of_discrete, ?_⟩
    rfl
  le' t := (measurable_trajEdges_prefix t).comap_le

/-- Any history-dependent observable `ω ↦ f t (trajEdgePrefix t ω)` is
`edgeFiltration`-adapted. -/
theorem stronglyAdapted_edgeFiltration_of_hist {n k : ℕ}
    (f : ∀ t : ℕ, (Fin t → Fin n × Fin n) → ℝ) :
    StronglyAdapted (edgeFiltration n k) (fun t ω ↦ f t (trajEdgePrefix t ω)) := fun t ↦ by
  have hm : Measurable[edgeFiltration n k t] (trajEdgePrefix (n := n) (k := k) t) :=
    measurable_iff_comap_le.mpr le_rfl
  exact (Measurable.of_discrete (f := f t)).stronglyMeasurable.comp_measurable hm

/-- One-step PMF conditional expectation of a history-dependent function
`g : (Fin (t + 1) → Fin n × Fin n) → ℝ` given the `t`-round edge history `hist`. -/
noncomputable def oneStepExp {n k : ℕ} (S : SemiRandomStrategy n k) {t : ℕ}
    (g : (Fin (t + 1) → Fin n × Fin n) → ℝ) (hist : Fin t → Fin n × Fin n) : ℝ :=
  ∑ sq : Fin k → Fin n, ((n : ℝ) ^ k)⁻¹ *
    ∑ iv : Fin k × Fin n, (S.choose t hist sq iv).toReal *
      g (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq iv.1, iv.2))

/-- Defining equation of `SemiRandomStrategy.oneStepExp`. -/
theorem oneStepExp_def {n k : ℕ} (S : SemiRandomStrategy n k) {t : ℕ}
    (g : (Fin (t + 1) → Fin n × Fin n) → ℝ) (hist : Fin t → Fin n × Fin n) :
    S.oneStepExp g hist =
      ∑ sq : Fin k → Fin n, ((n : ℝ) ^ k)⁻¹ *
        ∑ iv : Fin k × Fin n, (S.choose t hist sq iv).toReal *
          g (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq iv.1, iv.2)) := (rfl)

/-- **Exact one-step conditional expectation on the edge-history filtration**: for any
`(t + 1)`-round history observable `g`, the conditional expectation under `S.trajMeasure` given
`edgeFiltration n k t` agrees `S.trajMeasure`-a.e. with `S.oneStepExp g (trajEdgePrefix t ω)`. -/
theorem condExp_edgeFiltration_ae_eq {n k : ℕ} [NeZero n] (S : SemiRandomStrategy n k) {t : ℕ}
    (g : (Fin (t + 1) → Fin n × Fin n) → ℝ) :
    S.trajMeasure[fun ω ↦ g (trajEdgePrefix (t + 1) ω) | edgeFiltration n k t] =ᵐ[S.trajMeasure]
      fun ω ↦ S.oneStepExp g (trajEdgePrefix t ω) := by
  have hg_int : Integrable (fun ω ↦ g (trajEdgePrefix (t + 1) ω)) S.trajMeasure := by
    have hmeas : Measurable (fun ω : ℕ → StepSample n k ↦ g (trajEdgePrefix (t + 1) ω)) :=
      (Measurable.of_discrete (f := g)).comp (measurable_trajEdges_prefix (t + 1))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (∑ h : Fin (t + 1) → Fin n × Fin n, |g h|) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun h _ ↦ abs_nonneg (g h)) (Finset.mem_univ _)
  have hfib_eq : ∀ hist : Fin t → Fin n × Fin n,
      S.trajMeasure (trajEdgePrefix (n := n) (k := k) t ⁻¹' {hist}) ≠ 0 →
      (S.trajMeasure.real (trajEdgePrefix (n := n) (k := k) t ⁻¹' {hist}))⁻¹ *
          (∫ ω in trajEdgePrefix (n := n) (k := k) t ⁻¹' {hist},
            g (trajEdgePrefix (t + 1) ω) ∂S.trajMeasure) =
        S.oneStepExp g hist := by
    intro hist hne
    let trunc : (Fin (t + 1) → Fin n × Fin n) → (Fin t → Fin n × Fin n) :=
      fun h i ↦ h i.castSucc
    have hpre : trajEdgePrefix (n := n) (k := k) t ⁻¹' {hist} =
        trajEdgePrefix (n := n) (k := k) (t + 1) ⁻¹' (trunc ⁻¹' {hist}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, trunc]
      constructor
      · intro h; funext i; exact congrFun h i
      · intro h; funext i; exact congrFun h i
    have hm_t : Measurable (trajEdgePrefix (n := n) (k := k) t) := measurable_trajEdges_prefix t
    have hm_t1 : Measurable (trajEdgePrefix (n := n) (k := k) (t + 1)) :=
      measurable_trajEdges_prefix (t + 1)
    have hmap_t : Measure.map (trajEdgePrefix (n := n) (k := k) t) S.trajMeasure =
        (S.historyPMF t).toMeasure := S.map_trajEdges_trajMeasure t
    have hmap_t1 : Measure.map (trajEdgePrefix (n := n) (k := k) (t + 1)) S.trajMeasure =
        (S.historyPMF (t + 1)).toMeasure := S.map_trajEdges_trajMeasure (t + 1)
    have hμ_fib : S.trajMeasure.real (trajEdgePrefix (n := n) (k := k) t ⁻¹' {hist}) =
        (S.historyPMF t hist).toReal := by
      rw [Measure.real_def,
        ← Measure.map_apply hm_t MeasurableSet.of_discrete, hmap_t,
        PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
    have hpos : 0 < (S.historyPMF t hist).toReal := by
      rw [← hμ_fib]
      exact ENNReal.toReal_pos hne (measure_ne_top _ _)
    have hint_eq : ∫ ω in trajEdgePrefix (n := n) (k := k) t ⁻¹' {hist},
        g (trajEdgePrefix (t + 1) ω) ∂S.trajMeasure =
        ∫ h in trunc ⁻¹' {hist}, g h ∂(S.historyPMF (t + 1)).toMeasure := by
      rw [hpre, ← hmap_t1,
        setIntegral_map MeasurableSet.of_discrete Measurable.of_discrete.aestronglyMeasurable
          hm_t1.aemeasurable]
    have hg_fin_int : Integrable g
        ((S.historyPMF (t + 1)).toMeasure.restrict (trunc ⁻¹' {hist})) := by
      refine Integrable.of_finite
    rw [hμ_fib, hint_eq, integral_fintype hg_fin_int]
    have hmass_t1 : ∀ h : Fin (t + 1) → Fin n × Fin n,
        ((S.historyPMF (t + 1)).toMeasure.restrict (trunc ⁻¹' {hist})).real {h} =
          if trunc h = hist then (S.historyPMF (t + 1) h).toReal else 0 := fun h ↦ by
      rw [Measure.real_def, Measure.restrict_apply MeasurableSet.of_discrete]
      by_cases hth : trunc h = hist
      · have heq : {h} ∩ trunc ⁻¹' {hist} = {h} := by ext h'; simp [hth]
        simp only [hth, ↓reduceIte]
        rw [heq, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
      · have heq : {h} ∩ trunc ⁻¹' {hist} = ∅ := by
          ext h'; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl; exact hth
        simp only [hth, ↓reduceIte]
        rw [heq, measure_empty, ENNReal.toReal_zero]
    simp_rw [smul_eq_mul, hmass_t1, ite_mul, zero_mul]
    have hbij : ∑ h : Fin (t + 1) → Fin n × Fin n,
        (if trunc h = hist then (S.historyPMF (t + 1) h).toReal * g h else 0) =
        ∑ uv : Fin n × Fin n,
          (S.historyPMF (t + 1) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)).toReal *
            g (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) := by
      rw [← Finset.sum_filter (p := fun h : Fin (t + 1) → Fin n × Fin n ↦ trunc h = hist)]
      refine Finset.sum_bij (fun h _ ↦ h (Fin.last t)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro h₁ hh₁ h₂ hh₂ heq
        have ht1 := (Finset.mem_filter.mp hh₁).2
        have ht2 := (Finset.mem_filter.mp hh₂).2
        funext i
        refine Fin.lastCases heq (fun j ↦ ?_) i
        exact (congrFun ht1 j).trans (congrFun ht2 j).symm
      · intro uv _
        refine ⟨Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, trunc]
        funext j; simp
      · intro h hh
        have hsnoc : Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (h (Fin.last t)) = h := by
          funext i
          refine Fin.lastCases (by simp) (fun j ↦ ?_) i
          simpa [trunc] using (congrFun (Finset.mem_filter.mp hh).2 j).symm
        rw [hsnoc]
    rw [hbij]
    have hpmf_snoc : ∀ uv : Fin n × Fin n,
        (S.historyPMF (t + 1) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)).toReal =
          (S.historyPMF t hist).toReal *
            ∑ sq : Fin k → Fin n, ((n : ℝ) ^ k)⁻¹ *
              ∑ iv : Fin k × Fin n,
                if (sq iv.1, iv.2) = uv then (S.choose t hist sq iv).toReal else 0 := fun uv ↦ by
      rw [historyPMF_succ, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      have honly : ∀ h' : Fin t → Fin n × Fin n, h' ≠ hist →
          (S.historyPMF t h' * ((uniformSquaresPMF n k).bind fun sq ↦
            (S.choose t h' sq).map fun iv ↦
              Fin.snoc (α := fun _ ↦ Fin n × Fin n) h' (sq iv.1, iv.2))
            (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)).toReal = 0 := fun h' hne' ↦ by
        suffices h0 : ((uniformSquaresPMF n k).bind fun sq ↦
            (S.choose t h' sq).map fun iv ↦
              Fin.snoc (α := fun _ ↦ Fin n × Fin n) h' (sq iv.1, iv.2))
            (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) = 0 by simp [h0]
        rw [PMF.bind_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun sq _ ↦ ?_
        suffices hmap0 : ((S.choose t h' sq).map fun iv ↦
            Fin.snoc (α := fun _ ↦ Fin n × Fin n) h' (sq iv.1, iv.2))
            (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) = 0 by simp [hmap0]
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun iv _ ↦ ?_
        have hneq : Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv ≠
            Fin.snoc (α := fun _ ↦ Fin n × Fin n) h' (sq iv.1, iv.2) := by
          intro h; exact hne' ((Fin.snoc_inj.mp h).1.symm)
        simp [hneq]
      rw [Finset.sum_eq_single hist (fun h' _ hne' ↦ honly h' hne')
        (fun h ↦ (h (Finset.mem_univ _)).elim), ENNReal.toReal_mul]
      congr 1
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun sq _ ↦ ?_
      rw [uniformSquaresPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Nat.cast_pow]
      congr 1
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun iv _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun iv _ ↦ ?_
      have heq_iff : (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv =
          Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq iv.1, iv.2)) ↔
          (sq iv.1, iv.2) = uv := by
        rw [Fin.snoc_inj]; simp [eq_comm]
      by_cases h : (sq iv.1, iv.2) = uv
      · simp only [heq_iff.mpr h, h, ↓reduceIte]
      · simp only [mt heq_iff.mp h, h, ↓reduceIte, ENNReal.toReal_zero]
    simp_rw [hpmf_snoc]
    have hcancel : ∀ uv : Fin n × Fin n,
        (S.historyPMF t hist).toReal⁻¹ *
            (((S.historyPMF t hist).toReal *
              ∑ sq : Fin k → Fin n, ((n : ℝ) ^ k)⁻¹ *
                ∑ iv : Fin k × Fin n,
                  if (sq iv.1, iv.2) = uv then (S.choose t hist sq iv).toReal else 0) *
            g (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)) =
          ∑ sq : Fin k → Fin n, ((n : ℝ) ^ k)⁻¹ *
            ∑ iv : Fin k × Fin n,
              (if (sq iv.1, iv.2) = uv then (S.choose t hist sq iv).toReal else 0) *
                g (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) := fun uv ↦ by
      rw [← mul_assoc (S.historyPMF t hist).toReal⁻¹,
        ← mul_assoc (S.historyPMF t hist).toReal⁻¹,
        inv_mul_cancel₀ hpos.ne', one_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun sq _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.mul_sum]
    simp_rw [hcancel]
    rw [oneStepExp_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun sq _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iv _ ↦ ?_
    simp
  have hae_ne : ∀ᵐ ω ∂S.trajMeasure,
      S.trajMeasure (trajEdgePrefix (n := n) (k := k) t ⁻¹' {trajEdgePrefix t ω}) ≠ 0 := by
    rw [ae_iff]
    let Z : Finset (Fin t → Fin n × Fin n) :=
      Finset.univ.filter fun hist ↦
        S.trajMeasure (trajEdgePrefix (n := n) (k := k) t ⁻¹' {hist}) = 0
    have hsub : {ω | ¬ S.trajMeasure (trajEdgePrefix (n := n) (k := k) t ⁻¹'
        {trajEdgePrefix t ω}) ≠ 0} ⊆
        ⋃ hist ∈ Z, trajEdgePrefix (n := n) (k := k) t ⁻¹' {hist} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_not] at hω
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩) rfl
    exact measure_mono_null hsub
      ((measure_biUnion_null_iff Z.countable_toSet).mpr fun h hh ↦ (Finset.mem_filter.mp hh).2)
  filter_upwards [condExp_comap_fintype_ae_eq (measurable_trajEdges_prefix t) hg_int, hae_ne] with
    ω hce hne
  exact hce.trans (hfib_eq (trajEdgePrefix t ω) hne)

/-- **Strategy-level Differential Equation Method on `S.trajMeasure`** (Theorem 2.1 specialized to
edge-history observables under `S : SemiRandomStrategy n k` via `oneStepExp`). -/
theorem prob_differential_equation_method {n k a : ℕ} [NeZero n] (S : SemiRandomStrategy n k)
    {𝒟 : Set (ℝ × (Fin a → ℝ))} (h𝒟_open : IsOpen 𝒟) (h𝒟_bdd : Bornology.IsBounded 𝒟)
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} {L R S_hor : ℝ}
    (hL : 0 ≤ L) (hR : 1 ≤ R) (hS : 0 < S_hor)
    (hF_lip : ∀ j : Fin a, ∀ p ∈ 𝒟, ∀ q ∈ 𝒟, |F j p - F j q| ≤ L * dist p q)
    (hF_bdd : ∀ j : Fin a, ∀ p ∈ 𝒟, p.1 ∈ Set.Icc 0 S_hor → |F j p| ≤ R)
    (Y_hist : Fin a → ∀ t : ℕ, (Fin t → Fin n × Fin n) → ℝ)
    {T : (ℕ → StepSample n k) → WithTop ℕ} (hT : IsStoppingTime (edgeFiltration n k) T)
    {δ β γ lam : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hlam : δ * (if 0 < L then min S_hor L⁻¹ else S_hor) + R / n ≤ lam)
    {y₀ : Fin a → ℝ} (hinit : ∀ j : Fin a, |Y_hist j 0 Fin.elim0 - y₀ j * n| ≤ lam * n)
    (B_hist : ∀ t : ℕ, (Fin (t + 1) → Fin n × Fin n) → Prop)
    (hB_bdd : ∀ t j hist uv,
      B_hist t (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) →
      |Y_hist j (t + 1) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) - Y_hist j t hist| ≤ β)
    {Good : Set (ℕ → StepSample n k)} (hGood_prob : S.trajMeasure.real Goodᶜ ≤ γ)
    (hGood_sub : ∀ ω ∈ Good, ∀ t : ℕ,
      (t : WithTop ℕ) ≤ T ω →
      (t : WithTop ℕ) < domainExitTime n 𝒟 (fun j s ω' ↦ Y_hist j s (trajEdgePrefix s ω')) ω →
      B_hist t (trajEdgePrefix (t + 1) ω))
    (htrend : ∀ t : ℕ, ∀ j : Fin a, ∀ hist : Fin t → Fin n × Fin n,
      (∃ ω, trajEdgePrefix t ω = hist ∧ (t : WithTop ℕ) ≤ T ω ∧
        (t : WithTop ℕ) < domainExitTime n 𝒟
          (fun i s ω' ↦ Y_hist i s (trajEdgePrefix s ω')) ω) →
      |S.oneStepExp (fun h1 ↦ ({h | B_hist t h}.indicator
          (fun h' ↦ Y_hist j (t + 1) h' - Y_hist j t hist)) h1) hist -
        F j ((t : ℝ) / n, fun i ↦ Y_hist i t hist / n)| ≤ δ)
    {σ₀ : ℝ} (hσ0 : 0 ≤ σ₀) (hσS : σ₀ ≤ S_hor)
    {y : ℝ → Fin a → ℝ} (hy : IsODESystemSolOn F 𝒟 y₀ σ₀ y)
    (hdist : ∀ s ∈ Set.Ico 0 σ₀,
      3 * lam * Real.exp (L * S_hor) ≤ Metric.infDist (s, y s) (frontier 𝒟)) :
    1 - 2 * (a : ℝ) * Real.exp (-(n : ℝ) * lam ^ 2 / (8 * S_hor * β ^ 2)) - γ ≤
      S.trajMeasure.real {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ T ω → t ≤ ⌊σ₀ * n⌋₊ →
        ∀ j : Fin a, |Y_hist j t (trajEdgePrefix t ω) - y ((t : ℝ) / n) j * n| <
          3 * lam * Real.exp (L * S_hor) * n} := by
  classical
  let Y : Fin a → ℕ → (ℕ → StepSample n k) → ℝ := fun j t ω ↦ Y_hist j t (trajEdgePrefix t ω)
  let B : ℕ → Set (ℕ → StepSample n k) := fun t ↦ {ω | B_hist t (trajEdgePrefix (t + 1) ω)}
  have hB_meas : ∀ t, MeasurableSet[edgeFiltration n k (t + 1)] (B t) := fun t ↦
    ⟨{h | B_hist t h}, MeasurableSet.of_discrete, rfl⟩
  have hB_bdd' : ∀ t j ω, ω ∈ B t → |Y j (t + 1) ω - Y j t ω| ≤ β := fun t j ω hω ↦ by
    have hsnoc : trajEdgePrefix (t + 1) ω =
        Fin.snoc (α := fun _ ↦ Fin n × Fin n) (trajEdgePrefix t ω) (trajEdges ω t) := by
      funext s; exact Fin.lastCases (by simp) (fun _ ↦ by simp) s
    change |Y_hist j (t + 1) (trajEdgePrefix (t + 1) ω) - Y_hist j t (trajEdgePrefix t ω)| ≤ β
    rw [hsnoc]
    exact hB_bdd t j (trajEdgePrefix t ω) (trajEdges ω t) (hsnoc ▸ hω)
  have hinit' : ∀ ω, ∀ j : Fin a, |Y j 0 ω - y₀ j * n| ≤ lam * n := fun ω j ↦ by
    have h0 : trajEdgePrefix 0 ω = Fin.elim0 := funext fun s ↦ s.elim0
    simpa [Y, h0] using hinit j
  have htrend' : ∀ t : ℕ, ∀ j : Fin a, ∀ᵐ ω ∂S.trajMeasure,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω →
      |S.trajMeasure[(B t).indicator (fun ω' ↦ Y j (t + 1) ω' - Y j t ω') |
          edgeFiltration n k t] ω - F j (scaledState n Y t ω)| ≤ δ := fun t j ↦ by
    let g : (Fin (t + 1) → Fin n × Fin n) → ℝ := fun h1 ↦
      ({h | B_hist t h}.indicator (fun h' ↦ Y_hist j (t + 1) h' -
        Y_hist j t (fun s ↦ h' s.castSucc))) h1
    have hind_eq : (B t).indicator (fun ω' ↦ Y j (t + 1) ω' - Y j t ω') =
        fun ω' ↦ g (trajEdgePrefix (t + 1) ω') := by
      funext ω'
      by_cases hB : B_hist t (trajEdgePrefix (t + 1) ω')
      · simp only [B, g, Y, Set.mem_ofPred_eq, hB, Set.indicator_of_mem]
        congr 2
      · simp [B, g, hB]
    rw [hind_eq]
    filter_upwards [S.condExp_edgeFiltration_ae_eq g] with ω hce htT htD
    rw [hce]
    have hexp_eq : S.oneStepExp g (trajEdgePrefix t ω) =
        S.oneStepExp (fun h1 ↦ ({h | B_hist t h}.indicator
          (fun h' ↦ Y_hist j (t + 1) h' - Y_hist j t (trajEdgePrefix t ω))) h1)
          (trajEdgePrefix t ω) := by
      simp only [oneStepExp_def, g, Set.indicator_apply]
      refine Finset.sum_congr rfl fun sq _ ↦ congrArg _ (Finset.sum_congr rfl fun iv _ ↦ ?_)
      have htrunc : (fun s : Fin t ↦
          Fin.snoc (α := fun _ ↦ Fin n × Fin n)
            (trajEdgePrefix t ω) (sq iv.1, iv.2) s.castSucc) =
          trajEdgePrefix t ω := funext fun s ↦ by simp
      simp only [htrunc]
    rw [hexp_eq]
    have ht := htrend t j (trajEdgePrefix t ω) ⟨ω, rfl, htT, htD⟩
    simpa only [scaledState_apply] using ht
  exact differential_equation_method (Nat.pos_of_ne_zero (NeZero.ne n)) h𝒟_open h𝒟_bdd hL hR hS
    hF_lip hF_bdd (fun j ↦ stronglyAdapted_edgeFiltration_of_hist (Y_hist j)) hT hδ hβ hγ hlam
    hinit' hB_meas hB_bdd' hGood_prob hGood_sub htrend' hσ0 hσS hy hdist

end SemiRandomStrategy

end StrategyBridge

end Papers.arxiv_2302_13330
