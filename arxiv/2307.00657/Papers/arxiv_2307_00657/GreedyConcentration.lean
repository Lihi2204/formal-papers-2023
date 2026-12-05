module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Colin Cooper, Alan Frieze,
   "Rainbow Greedy Matching Algorithms", arXiv:2307.00657, https://arxiv.org/abs/2307.00657.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_00657.Algorithm
public import Papers.arxiv_2307_00657.GreedyODE

import PaperLib.Probability.Combinatorics.DifferentialEquationMethod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic
import Papers.arxiv_2307_00657.CombinatorialBounds
import Papers.arxiv_2307_00657.DeferredDecisions

/-!
# Trajectory and Final-Matching Concentration for GREEDY

This module applies Warnke's differential equation method
(`ProbabilityTheory.warnke_differential_equation_method`) to the one-dimensional edge-count
process `edgeCount ω t` of the GREEDY rainbow matching algorithm under the deferred-decisions
filtration `exposedFiltration n (qOf κ n)` (`main.tex:347, 374-398`).

## Main results

- `greedy_trajectory_whp`: uniform `O(n ^ (9 / 10))` trajectory concentration (`\eqref{sol1}`,
  `main.tex:395-398`) of `edgeCount ω t` around `greedyM c κ (t / n) * n` for `t ≤ ⌊σ * n⌋₊`.
- `greedy_finalMatchingSize_whp`: convergence in probability `finalMatchingSize ω / n →
  greedyTau0 c κ` (`main.tex:347, 398`).
- `greedy_finalMatchingSize_ratio_whp`: multiplicative `μ ~ greedyTau0 c κ * n` form of GREEDY
  concentration.
-/

public section

namespace Papers.arxiv_2307_00657

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Domain Regularity for the GREEDY ODE Vector Field -/

/-- Fixed open box `D ⊆ ℝ × (Fin 1 → ℝ)` around the GREEDY ODE trajectory on `[0, σ]`. -/
private noncomputable def greedyDomain (c κ σ : ℝ) : Set (ℝ × (Fin 1 → ℝ)) :=
  let α := min (1 / 2 - σ) (κ - σ)
  let M_min := greedyM c κ σ / 2
  {z | -α / 4 < z.1 ∧ z.1 < σ + α / 4 ∧ M_min < z.2 0 ∧ z.2 0 < c}

/-- One-dimensional vector field associated with the GREEDY ODE. -/
private noncomputable def greedyVecField (κ : ℝ) (z : ℝ × (Fin 1 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ greedyODEF κ z.1 (z.2 0)

private lemma greedyDomain_bounds {c κ σ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hσ0 : 0 < σ) (hσ : σ < greedyTau0 c κ) {z : ℝ × (Fin 1 → ℝ)}
    (hz : z ∈ greedyDomain c κ σ) :
    let α := min (1 / 2 - σ) (κ - σ)
    let M_min := greedyM c κ σ / 2
    0 < α ∧ α / 2 ≤ 1 - 2 * z.1 ∧ α / 2 ≤ κ - z.1 ∧ 0 < M_min ∧ M_min < z.2 0 ∧ z.2 0 < c := by
  have hτ_half : greedyTau0 c κ < 1 / 2 := greedyTau0_lt_half hc hκ
  have hτ_κ : greedyTau0 c κ < κ := greedyTau0_lt_kappa hc hκ
  have hα_pos : 0 < min (1 / 2 - σ) (κ - σ) := lt_min (by linarith) (by linarith)
  have hM_pos : 0 < greedyM c κ σ / 2 :=
    half_pos (greedyM_pos_of_lt_greedyTau0 hc hκ hσ0.le hσ)
  rcases hz with ⟨_, h1, h2, h3⟩
  have hα1 : min (1 / 2 - σ) (κ - σ) ≤ 1 / 2 - σ := min_le_left _ _
  have hα2 : min (1 / 2 - σ) (κ - σ) ≤ κ - σ := min_le_right _ _
  exact ⟨hα_pos, by linarith, by linarith, hM_pos, h2, h3⟩

private lemma greedyVecField_bound {c κ σ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hσ0 : 0 < σ) (hσ : σ < greedyTau0 c κ) :
    let α := min (1 / 2 - σ) (κ - σ)
    ∀ z ∈ greedyDomain c κ σ, ∀ k : Fin 1,
      |greedyVecField κ z k| ≤ 1 + 10 * c / α := by
  intro α z hz k
  obtain ⟨hα, h12, hκz, hMmin, hMlo, hMhi⟩ := greedyDomain_bounds hc hκ hσ0 hσ hz
  have hMpos : 0 < z.2 0 := lt_trans hMmin hMlo
  have h12_pos : 0 < 1 - 2 * z.1 := by linarith
  have hκz_pos : 0 < κ - z.1 := by linarith
  have hterm1 : 4 * z.2 0 / (1 - 2 * z.1) ≤ 8 * c / α := by
    rw [div_le_div_iff₀ h12_pos hα]
    nlinarith
  have hterm2 : z.2 0 / (κ - z.1) ≤ 2 * c / α := by
    rw [div_le_div_iff₀ hκz_pos hα]
    nlinarith
  have h1pos : 0 ≤ 4 * z.2 0 / (1 - 2 * z.1) := by positivity
  have h2pos : 0 ≤ z.2 0 / (κ - z.1) := by positivity
  simp only [greedyVecField, greedyODEF_apply]
  rw [abs_of_neg (by linarith)]
  linarith [show 8 * c / α + 2 * c / α = 10 * c / α by ring]

private lemma greedyVecField_lipschitz {c κ σ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hσ0 : 0 < σ) (hσ : σ < greedyTau0 c κ) :
    let α := min (1 / 2 - σ) (κ - σ)
    let L := 10 / α + 36 * c / α ^ 2
    ∀ k : Fin 1, LipschitzOnWith (Real.toNNReal L)
      (fun z ↦ greedyVecField κ z k) (greedyDomain c κ σ) := by
  intro α L k
  have hτ_half : greedyTau0 c κ < 1 / 2 := greedyTau0_lt_half hc hκ
  have hτ_κ : greedyTau0 c κ < κ := greedyTau0_lt_kappa hc hκ
  have hα : 0 < α := lt_min (by linarith) (by linarith)
  have hL : 0 < L := by positivity
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z₁ hz₁ z₂ hz₂
  rw [Real.coe_toNNReal L hL.le, Real.dist_eq]
  obtain ⟨_, h12_1, hκ_1, hMmin, _, _⟩ := greedyDomain_bounds hc hκ hσ0 hσ hz₁
  obtain ⟨_, h12_2, hκ_2, _, hMlo2, hMhi2⟩ := greedyDomain_bounds hc hκ hσ0 hσ hz₂
  have hM2_pos : 0 < z₂.2 0 := lt_trans hMmin hMlo2
  have h12_1pos : 0 < 1 - 2 * z₁.1 := by linarith
  have h12_2pos : 0 < 1 - 2 * z₂.1 := by linarith
  have hκ_1pos : 0 < κ - z₁.1 := by linarith
  have hκ_2pos : 0 < κ - z₂.1 := by linarith
  set d := dist z₁ z₂
  have hd_nn : 0 ≤ d := dist_nonneg
  have hd_τ : |z₁.1 - z₂.1| ≤ d := by
    rw [← Real.dist_eq]
    exact (le_max_left _ _).trans_eq (Prod.dist_eq (x := z₁) (y := z₂)).symm
  have hd_M : |z₁.2 0 - z₂.2 0| ≤ d := by
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist z₁.2 z₂.2 0).trans (le_max_right _ _)).trans_eq
      (Prod.dist_eq (x := z₁) (y := z₂)).symm
  have hdiff1 : |z₁.2 0 / (1 - 2 * z₁.1) - z₂.2 0 / (1 - 2 * z₂.1)| ≤
      (2 / α + 8 * c / α ^ 2) * d := by
    have hid : z₁.2 0 / (1 - 2 * z₁.1) - z₂.2 0 / (1 - 2 * z₂.1) =
        (z₁.2 0 - z₂.2 0) / (1 - 2 * z₁.1) +
        2 * z₂.2 0 * (z₁.1 - z₂.1) / ((1 - 2 * z₁.1) * (1 - 2 * z₂.1)) := by
      field_simp [h12_1pos.ne', h12_2pos.ne']
      ring
    rw [hid]
    have ha : |(z₁.2 0 - z₂.2 0) / (1 - 2 * z₁.1)| ≤ (2 / α) * d := by
      rw [abs_div, abs_of_pos h12_1pos, div_le_iff₀ h12_1pos]
      have : d ≤ (2 / α * d) * (α / 2) := by
        have heq : 2 / α * d * (α / 2) = d := by field_simp [hα.ne']
        linarith
      exact hd_M.trans (this.trans (mul_le_mul_of_nonneg_left h12_1 (by positivity)))
    have hb : |2 * z₂.2 0 * (z₁.1 - z₂.1) / ((1 - 2 * z₁.1) * (1 - 2 * z₂.1))| ≤
        (8 * c / α ^ 2) * d := by
      have hden_pos : 0 < (1 - 2 * z₁.1) * (1 - 2 * z₂.1) := mul_pos h12_1pos h12_2pos
      rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hM2_pos, div_le_iff₀ hden_pos]
      have hnum : 2 * z₂.2 0 * |z₁.1 - z₂.1| ≤ 2 * c * d := by
        have h1 : 2 * z₂.2 0 * |z₁.1 - z₂.1| ≤ 2 * c * |z₁.1 - z₂.1| := by
          nlinarith [abs_nonneg (z₁.1 - z₂.1)]
        have h2 : 2 * c * |z₁.1 - z₂.1| ≤ 2 * c * d := by nlinarith
        linarith
      have hden : α ^ 2 / 4 ≤ (1 - 2 * z₁.1) * (1 - 2 * z₂.1) := by nlinarith
      have heq : 8 * c / α ^ 2 * d * (α ^ 2 / 4) = 2 * c * d := by
        field_simp [hα.ne']
        ring
      exact hnum.trans (heq.symm.le.trans (mul_le_mul_of_nonneg_left hden (by positivity)))
    exact (abs_add_le _ _).trans (by linarith)
  have hdiff2 : |z₁.2 0 / (κ - z₁.1) - z₂.2 0 / (κ - z₂.1)| ≤
      (2 / α + 4 * c / α ^ 2) * d := by
    have hid : z₁.2 0 / (κ - z₁.1) - z₂.2 0 / (κ - z₂.1) =
        (z₁.2 0 - z₂.2 0) / (κ - z₁.1) +
        z₂.2 0 * (z₁.1 - z₂.1) / ((κ - z₁.1) * (κ - z₂.1)) := by
      field_simp [hκ_1pos.ne', hκ_2pos.ne']
      ring
    rw [hid]
    have ha : |(z₁.2 0 - z₂.2 0) / (κ - z₁.1)| ≤ (2 / α) * d := by
      rw [abs_div, abs_of_pos hκ_1pos, div_le_iff₀ hκ_1pos]
      have : d ≤ (2 / α * d) * (α / 2) := by
        have heq : 2 / α * d * (α / 2) = d := by field_simp [hα.ne']
        linarith
      exact hd_M.trans (this.trans (mul_le_mul_of_nonneg_left hκ_1 (by positivity)))
    have hb : |z₂.2 0 * (z₁.1 - z₂.1) / ((κ - z₁.1) * (κ - z₂.1))| ≤
        (4 * c / α ^ 2) * d := by
      have hden_pos : 0 < (κ - z₁.1) * (κ - z₂.1) := mul_pos hκ_1pos hκ_2pos
      rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos hM2_pos, div_le_iff₀ hden_pos]
      have hnum : z₂.2 0 * |z₁.1 - z₂.1| ≤ c * d := by
        have h1 : z₂.2 0 * |z₁.1 - z₂.1| ≤ c * |z₁.1 - z₂.1| := by
          nlinarith [abs_nonneg (z₁.1 - z₂.1)]
        have h2 : c * |z₁.1 - z₂.1| ≤ c * d := by nlinarith
        linarith
      have hden : α ^ 2 / 4 ≤ (κ - z₁.1) * (κ - z₂.1) := by nlinarith
      have heq : 4 * c / α ^ 2 * d * (α ^ 2 / 4) = c * d := by
        field_simp [hα.ne']
      exact hnum.trans (heq.symm.le.trans (mul_le_mul_of_nonneg_left hden (by positivity)))
    exact (abs_add_le _ _).trans (by linarith)
  simp only [greedyVecField, greedyODEF_apply]
  have hsub : -1 - 4 * z₁.2 0 / (1 - 2 * z₁.1) - z₁.2 0 / (κ - z₁.1) -
      (-1 - 4 * z₂.2 0 / (1 - 2 * z₂.1) - z₂.2 0 / (κ - z₂.1)) =
      -(4 * (z₁.2 0 / (1 - 2 * z₁.1) - z₂.2 0 / (1 - 2 * z₂.1)) +
        (z₁.2 0 / (κ - z₁.1) - z₂.2 0 / (κ - z₂.1))) := by ring
  rw [hsub, abs_neg]
  have htri := abs_add_le (4 * (z₁.2 0 / (1 - 2 * z₁.1) - z₂.2 0 / (1 - 2 * z₂.1)))
    (z₁.2 0 / (κ - z₁.1) - z₂.2 0 / (κ - z₂.1))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
  have hL_eq : 4 * ((2 / α + 8 * c / α ^ 2) * d) + (2 / α + 4 * c / α ^ 2) * d = L * d := by
    dsimp only [L]; ring
  linarith

/-! ### 2. Deterministic Support Bounds and Conditional Expectation Freezing -/

private lemma card_edges_le_choose_verts {n q : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Fin q} {s : AlgState n q} (hvalid : ValidState G col s) :
    s.edges.card ≤ s.verts.card.choose 2 := by
  have hsub : s.edges ⊆ pairsOn s.verts := fun e he ↦
    mem_pairsOn.mpr ⟨G.not_isDiag_of_mem_edgeSet (hvalid.edges_subset e he),
      hvalid.endpoints_mem e he⟩
  exact (Finset.card_le_card hsub).trans_eq (card_pairsOn s.verts)

private lemma greedy_edgeCount_antitone_step {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (greedyRunPMF n m q hm hq).support) (t : ℕ) :
    edgeCount ω (t + 1) ≤ edgeCount ω t := by
  by_cases ht : t < n
  · have ⟨_, _, hstep⟩ := greedy_support_props hω
    rcases mem_support_greedyStepPMF (hstep t ht) with ⟨_, heq⟩ | ⟨e, _, heq⟩
    · simp [edgeCount_eq, heq]
    · simp only [edgeCount_eq, heq, removeEdgeAndColor_edges]
      exact Finset.card_filter_le _ _
  · have h1 : min (t + 1) n = n := Nat.min_eq_right (by omega)
    have h2 : min t n = n := Nat.min_eq_right (by omega)
    simp [edgeCount_eq, runState_def, h1, h2]

private lemma greedy_edgeCount_le_m {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (greedyRunPMF n m q hm hq).support) (t : ℕ) :
    edgeCount ω t ≤ m := by
  induction t with
  | zero =>
    have ⟨hcard, h0, _⟩ := greedy_support_props hω
    simp [edgeCount_eq, h0, hcard]
  | succ k ih =>
    exact (greedy_edgeCount_antitone_step hω k).trans ih

private lemma greedy_edgeCount_zero_eq {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (greedyRunPMF n m q hm hq).support) :
    edgeCount ω 0 = m := by
  have ⟨hcard, h0, _⟩ := greedy_support_props hω
  simp [edgeCount_eq, h0, hcard]

private lemma measurableSet_edgeCount_eq {n q : ℕ} (t m₀ : ℕ) :
    MeasurableSet[exposedFiltration n q t] {ω : AlgRun n q | edgeCount ω t = m₀} := by
  have heq : {ω : AlgRun n q | edgeCount ω t = m₀} =
      (fun ω : AlgRun n q ↦ (edgeCount ω t : ℝ)) ⁻¹' {(m₀ : ℝ)} := by
    ext ω
    simp [Nat.cast_inj]
  rw [heq]
  exact (stronglyMeasurable_edgeCount_exposed t).measurable (measurableSet_singleton (m₀ : ℝ))

private lemma greedy_condExp_tail_eq_avg {n m q t : ℕ} (hm : m ≤ n.choose 2) (hq : 0 < q)
    (ht : t < n) (φ : ℝ) :
    ∀ᵐ ω ∂(greedyMeasure n m q), 0 < edgeCount ω t →
      (greedyMeasure n m q)[
        {ω' : AlgRun n q | φ < |(edgeCount ω' (t + 1) : ℝ) - (edgeCount ω' t : ℝ)|}.indicator
          (fun _ ↦ (1 : ℝ)) | exposedFiltration n q t] ω =
        greedyStepAvg (runState ω t).verts (runState ω t).colors (edgeCount ω t)
          (fun μ' ↦ if φ < |(μ' : ℝ) - (edgeCount ω t : ℝ)| then (1 : ℝ) else 0) := by
  set μ := greedyMeasure n m q
  set ℱ := exposedFiltration n q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_greedyMeasure hm hq
  let g : AlgRun n q → ℝ :=
    {ω' : AlgRun n q | φ < |(edgeCount ω' (t + 1) : ℝ) - (edgeCount ω' t : ℝ)|}.indicator
      (fun _ ↦ (1 : ℝ))
  let Φ : ℕ → ℕ → ℝ := fun m₀ μ' ↦ if φ < |(μ' : ℝ) - (m₀ : ℝ)| then (1 : ℝ) else 0
  have hfreeze : ∀ m₀ : ℕ, ∀ᵐ ω ∂μ, edgeCount ω t = m₀ →
      μ[g | ℱ t] ω = μ[fun ω' ↦ Φ m₀ (edgeCount ω' (t + 1)) | ℱ t] ω := fun m₀ ↦ by
    set S : Set (AlgRun n q) := {ω | edgeCount ω t = m₀}
    have hS : MeasurableSet[ℱ t] S := measurableSet_edgeCount_eq t m₀
    have hind_eq : S.indicator g = S.indicator (fun ω' ↦ Φ m₀ (edgeCount ω' (t + 1))) := by
      ext ω'
      by_cases hω' : ω' ∈ S
      · have heq : edgeCount ω' t = m₀ := hω'
        simp only [Set.indicator_of_mem hω', g, Φ, heq, Set.indicator_apply, Set.mem_ofPred_eq]
      · simp [Set.indicator_of_notMem hω']
    have h1 := condExp_indicator (integrable_greedyMeasure hm hq g) hS
    have h2 := condExp_indicator (integrable_greedyMeasure hm hq
      (fun ω' ↦ Φ m₀ (edgeCount ω' (t + 1)))) hS
    filter_upwards [h1, h2] with ω h1ω h2ω hmem
    have heq := congr_fun (congr_arg (fun f ↦ μ[f | ℱ t]) hind_eq) ω
    have h1' : μ[S.indicator g | ℱ t] ω = μ[g | ℱ t] ω := by
      simpa [Set.indicator_of_mem (show ω ∈ S from hmem)] using h1ω
    have h2' : μ[S.indicator (fun ω' ↦ Φ m₀ (edgeCount ω' (t + 1))) | ℱ t] ω =
        μ[fun ω' ↦ Φ m₀ (edgeCount ω' (t + 1)) | ℱ t] ω := by
      simpa [Set.indicator_of_mem (show ω ∈ S from hmem)] using h2ω
    linarith
  have hstep : ∀ m₀ : ℕ, ∀ᵐ ω ∂μ, 0 < edgeCount ω t →
      μ[fun ω' ↦ Φ m₀ (edgeCount ω' (t + 1)) | ℱ t] ω =
        greedyStepAvg (runState ω t).verts (runState ω t).colors (edgeCount ω t) (Φ m₀) :=
    fun m₀ ↦ by
      filter_upwards [greedy_condExp_step_eq hm hq ht (Φ m₀)] with ω hω hpos
      simpa only [greedyStepAvg_def, pairsOn_def] using hω hpos
  filter_upwards [ae_all_iff.mpr hfreeze, ae_all_iff.mpr hstep] with ω hfr hst hpos
  rw [hfr (edgeCount ω t) rfl, hst (edgeCount ω t) hpos]

/-! ### 3. Asymptotic, Parameter, and Drift-Error Helpers -/

private lemma eventually_mOf_le_choose {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, mOf c n ≤ n.choose 2 := by
  filter_upwards [eventually_ge_atTop (⌈c⌉₊ + 2)] with n hn
  have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have h2R : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have := congrArg (fun k : ℕ ↦ (k : ℝ)) h2
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
      exact this
    linarith
  have hc_le : c ≤ (n : ℝ) - 1 := by
    have h1 : (⌈c⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.le_ceil c]
  have hleR : (mOf c n : ℝ) ≤ (n.choose 2 : ℝ) := by
    rw [mOf_def]
    calc (⌊c * (n : ℝ) / 2⌋₊ : ℝ) ≤ c * (n : ℝ) / 2 := Nat.floor_le (by positivity)
      _ ≤ ((n : ℝ) - 1) * (n : ℝ) / 2 := by nlinarith
      _ = (n.choose 2 : ℝ) := by rw [hchoose]; ring
  exact_mod_cast hleR

private lemma eventually_qOf_pos {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, 0 < qOf κ n := by
  filter_upwards [eventually_ge_atTop (⌈κ⁻¹⌉₊ + 1)] with n hn
  have h1 : κ⁻¹ ≤ (n : ℝ) :=
    (Nat.le_ceil κ⁻¹).trans (by exact_mod_cast (by omega : ⌈κ⁻¹⌉₊ ≤ n))
  have h1' : 1 ≤ κ * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hκ.le
    rwa [mul_inv_cancel₀ hκ.ne'] at this
  rw [qOf_def]
  exact Nat.floor_pos.mpr h1'

private lemma tendsto_rpow_mul_half_pow_ceil {r : ℝ} :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊)
      atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun x : ℝ ↦ x ^ (10 * r) * Real.exp (-Real.log 2 * x)) atTop (nhds 0) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * r) (Real.log 2) hlog2
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ (hexp.comp hpow)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 10)
  have hx_le : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hhalf_le : (1 / 2 : ℝ) ^ ⌈x⌉₊ ≤ Real.exp (-Real.log 2 * x) := by
    rw [show (1 / 2 : ℝ) ^ ⌈x⌉₊ = Real.exp (-(Real.log 2) * (⌈x⌉₊ : ℝ)) by
      rw [neg_mul, Real.exp_neg, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.rpow_natCast, one_div, inv_pow]]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have hnr : (n : ℝ) ^ r = x ^ (10 * r) := by
    dsimp only [x]
    rw [← Real.rpow_mul hn_pos.le]
    congr 1
    ring
  rw [Function.comp_apply, ← hnr]
  exact mul_le_mul_of_nonneg_left hhalf_le (by positivity)

private lemma greedy_drift_error_bound {c κ α : ℝ} {n t m_t ν_t q_t : ℕ}
    (hc : 0 < c) (hα : 0 < α) (hn : 0 < n)
    (hm1 : 1 ≤ m_t) (hmc : (m_t : ℝ) < c * (n : ℝ))
    (hν_eq : ν_t + 2 * t = n) (hq_eq : q_t + t = qOf κ n)
    (hν_lo : α / 2 * (n : ℝ) ≤ (ν_t : ℝ))
    (hκ_lo : α / 2 * (n : ℝ) ≤ κ * (n : ℝ) - (t : ℝ))
    (hq_lo : α / 4 * (n : ℝ) ≤ (q_t : ℝ)) :
    |(((m_t : ℝ) - 1 - 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1)) * (1 - 1 / (q_t : ℝ)) -
        (m_t : ℝ)) -
      greedyODEF κ ((t : ℝ) / (n : ℝ)) ((m_t : ℝ) / (n : ℝ))| ≤
      (16 * (c + 1) / α ^ 2 + 8 * c / α ^ 2 + (4 / α + 32 * c / α ^ 2)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hν_pos : (0 : ℝ) < ν_t := lt_of_lt_of_le (by positivity) hν_lo
  have hν1_pos : (0 : ℝ) < (ν_t : ℝ) + 1 := by linarith
  have hq_pos : (0 : ℝ) < q_t := lt_of_lt_of_le (by positivity) hq_lo
  have hκt_pos : (0 : ℝ) < κ * (n : ℝ) - (t : ℝ) := lt_of_lt_of_le (by positivity) hκ_lo
  have hν_cast : (ν_t : ℝ) = (n : ℝ) - 2 * (t : ℝ) := by
    have h : (ν_t : ℝ) + 2 * (t : ℝ) = (n : ℝ) := by exact_mod_cast hν_eq
    linarith
  have hν_le_n : (ν_t : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hq_cast : (q_t : ℝ) = (qOf κ n : ℝ) - (t : ℝ) := by
    have h : (q_t : ℝ) + (t : ℝ) = (qOf κ n : ℝ) := by exact_mod_cast hq_eq
    linarith
  have h12_eq : 1 - 2 * ((t : ℝ) / (n : ℝ)) = (ν_t : ℝ) / (n : ℝ) := by
    rw [hν_cast]; field_simp [hn_pos.ne']
  have hκ_eq : κ - (t : ℝ) / (n : ℝ) = (κ * (n : ℝ) - (t : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  have hode : greedyODEF κ ((t : ℝ) / (n : ℝ)) ((m_t : ℝ) / (n : ℝ)) =
      -1 - 4 * (m_t : ℝ) / (ν_t : ℝ) - (m_t : ℝ) / (κ * (n : ℝ) - (t : ℝ)) := by
    rw [greedyODEF_apply, h12_eq, hκ_eq]
    field_simp [hn_pos.ne', hν_pos.ne', hκt_pos.ne']
  have hsplit : (((m_t : ℝ) - 1 - 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1)) * (1 - 1 / (q_t : ℝ)) -
        (m_t : ℝ)) - greedyODEF κ ((t : ℝ) / (n : ℝ)) ((m_t : ℝ) / (n : ℝ)) =
      (4 * (m_t : ℝ) / (ν_t : ℝ) - 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1)) +
      ((m_t : ℝ) / (κ * (n : ℝ) - (t : ℝ)) - (m_t : ℝ) / (q_t : ℝ)) +
      (1 + 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1)) / (q_t : ℝ) := by
    rw [hode]
    ring
  rw [hsplit]
  have hb1 : |4 * (m_t : ℝ) / (ν_t : ℝ) - 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1)| ≤
      (16 * (c + 1) / α ^ 2) / (n : ℝ) := by
    have heq : 4 * (m_t : ℝ) / (ν_t : ℝ) - 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1) =
        4 * ((m_t : ℝ) + (ν_t : ℝ)) / ((ν_t : ℝ) * ((ν_t : ℝ) + 1)) := by
      field_simp [hν_pos.ne', hν1_pos.ne']
      ring
    rw [heq, abs_of_pos (by positivity)]
    have hden_pos : 0 < (ν_t : ℝ) * ((ν_t : ℝ) + 1) := mul_pos hν_pos hν1_pos
    rw [div_le_iff₀ hden_pos]
    have hden_lo : α ^ 2 / 4 * (n : ℝ) ^ 2 ≤ (ν_t : ℝ) * ((ν_t : ℝ) + 1) := by
      calc α ^ 2 / 4 * (n : ℝ) ^ 2 = (α / 2 * (n : ℝ)) * (α / 2 * (n : ℝ)) := by ring
        _ ≤ (ν_t : ℝ) * ((ν_t : ℝ) + 1) :=
          mul_le_mul hν_lo (by linarith) (by positivity) (by positivity)
    have hnum_hi : 4 * ((m_t : ℝ) + (ν_t : ℝ)) ≤ 4 * (c + 1) * (n : ℝ) := by nlinarith
    have heq2 : 16 * (c + 1) / α ^ 2 / (n : ℝ) * (α ^ 2 / 4 * (n : ℝ) ^ 2) =
        4 * (c + 1) * (n : ℝ) := by
      field_simp [hα.ne', hn_pos.ne']
      ring
    exact hnum_hi.trans (heq2.symm.le.trans (mul_le_mul_of_nonneg_left hden_lo (by positivity)))
  have hb2 : |(m_t : ℝ) / (κ * (n : ℝ) - (t : ℝ)) - (m_t : ℝ) / (q_t : ℝ)| ≤
      (8 * c / α ^ 2) / (n : ℝ) := by
    have heq : (m_t : ℝ) / (κ * (n : ℝ) - (t : ℝ)) - (m_t : ℝ) / (q_t : ℝ) =
        (m_t : ℝ) * ((q_t : ℝ) - (κ * (n : ℝ) - (t : ℝ))) /
          ((κ * (n : ℝ) - (t : ℝ)) * (q_t : ℝ)) := by
      field_simp [hκt_pos.ne', hq_pos.ne']
    have hq_diff : |(q_t : ℝ) - (κ * (n : ℝ) - (t : ℝ))| ≤ 1 := by
      rw [hq_cast, qOf_def]
      have hκn_nn : 0 ≤ κ * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hfl1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le hκn_nn
      have hfl2 : κ * (n : ℝ) < (⌊κ * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (κ * (n : ℝ))
      rw [abs_le]
      constructor <;> linarith
    have hden_pos : 0 < (κ * (n : ℝ) - (t : ℝ)) * (q_t : ℝ) := mul_pos hκt_pos hq_pos
    rw [heq, abs_div, abs_of_pos hden_pos, abs_mul, abs_of_nonneg (Nat.cast_nonneg m_t),
      div_le_iff₀ hden_pos]
    have hnum_hi : (m_t : ℝ) * |(q_t : ℝ) - (κ * (n : ℝ) - (t : ℝ))| ≤ c * (n : ℝ) := by
      calc (m_t : ℝ) * |(q_t : ℝ) - (κ * (n : ℝ) - (t : ℝ))|
          ≤ (m_t : ℝ) * 1 := mul_le_mul_of_nonneg_left hq_diff (Nat.cast_nonneg m_t)
        _ ≤ c * (n : ℝ) := by linarith
    have hden_lo : α ^ 2 / 8 * (n : ℝ) ^ 2 ≤ (κ * (n : ℝ) - (t : ℝ)) * (q_t : ℝ) := by
      calc α ^ 2 / 8 * (n : ℝ) ^ 2 = (α / 2 * (n : ℝ)) * (α / 4 * (n : ℝ)) := by ring
        _ ≤ (κ * (n : ℝ) - (t : ℝ)) * (q_t : ℝ) :=
          mul_le_mul hκ_lo hq_lo (by positivity) (by positivity)
    have heq2 : 8 * c / α ^ 2 / (n : ℝ) * (α ^ 2 / 8 * (n : ℝ) ^ 2) = c * (n : ℝ) := by
      field_simp [hα.ne', hn_pos.ne']
    exact hnum_hi.trans (heq2.symm.le.trans (mul_le_mul_of_nonneg_left hden_lo (by positivity)))
  have hb3 : |(1 + 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1)) / (q_t : ℝ)| ≤
      (4 / α + 32 * c / α ^ 2) / (n : ℝ) := by
    have hm1R : (1 : ℝ) ≤ (m_t : ℝ) := by exact_mod_cast hm1
    have h4_nn : 0 ≤ 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1) := by positivity
    rw [abs_of_pos (by positivity), div_le_iff₀ hq_pos]
    have h4_hi : 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1) ≤ 8 * c / α := by
      rw [div_le_iff₀ hν1_pos]
      have h1 : 8 * c / α * (α / 2 * (n : ℝ)) = 4 * c * (n : ℝ) := by
        field_simp [hα.ne']
        ring
      have h2 : 4 * c * (n : ℝ) ≤ 8 * c / α * ((ν_t : ℝ) + 1) := by
        rw [← h1]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hnum_hi : 1 + 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1) ≤ 1 + 8 * c / α := by linarith
    have heq2 : (4 / α + 32 * c / α ^ 2) / (n : ℝ) * (α / 4 * (n : ℝ)) = 1 + 8 * c / α := by
      field_simp [hα.ne', hn_pos.ne']
      ring
    exact hnum_hi.trans (heq2.symm.le.trans (mul_le_mul_of_nonneg_left hq_lo (by positivity)))
  have htri1 := abs_add_le
    ((4 * (m_t : ℝ) / (ν_t : ℝ) - 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1)) +
      ((m_t : ℝ) / (κ * (n : ℝ) - (t : ℝ)) - (m_t : ℝ) / (q_t : ℝ)))
    ((1 + 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1)) / (q_t : ℝ))
  have htri2 := abs_add_le
    (4 * (m_t : ℝ) / (ν_t : ℝ) - 4 * ((m_t : ℝ) - 1) / ((ν_t : ℝ) + 1))
    ((m_t : ℝ) / (κ * (n : ℝ) - (t : ℝ)) - (m_t : ℝ) / (q_t : ℝ))
  linarith [show (16 * (c + 1) / α ^ 2 + 8 * c / α ^ 2 + (4 / α + 32 * c / α ^ 2)) / (n : ℝ) =
    (16 * (c + 1) / α ^ 2) / (n : ℝ) + (8 * c / α ^ 2) / (n : ℝ) +
      (4 / α + 32 * c / α ^ 2) / (n : ℝ) by ring]

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) :
    μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

/-! ### 4. Per-Step Verification of Warnke's Differential Equation Method -/

private lemma greedyDomain_step_info {c κ σ : ℝ} {n t : ℕ}
    (hc : 0 < c) (hκ : 0 < κ) (hσ0 : 0 < σ) (hσ : σ < greedyTau0 c κ)
    (hn : 0 < n) (hm : mOf c n ≤ n.choose 2) (hq : 0 < qOf κ n)
    (hMmin_n : 1 ≤ greedyM c κ σ / 2 * (n : ℝ))
    (hα_n : 8 ≤ min (1 / 2 - σ) (κ - σ) * (n : ℝ))
    {ω : AlgRun n (qOf κ n)}
    (hω : ω ∈ (greedyRunPMF n (mOf c n) (qOf κ n) hm hq).support)
    (hmem : ((t : ℝ) / (n : ℝ), fun _ : Fin 1 ↦ (edgeCount ω t : ℝ) / (n : ℝ)) ∈
      greedyDomain c κ σ) :
    let α := min (1 / 2 - σ) (κ - σ)
    t < n ∧ 1 ≤ edgeCount ω t ∧ (edgeCount ω t : ℝ) < c * (n : ℝ) ∧
    vertCount ω t + 2 * t = n ∧ colorCount ω t + t = qOf κ n ∧
    α / 2 * (n : ℝ) ≤ (vertCount ω t : ℝ) ∧
    α / 2 * (n : ℝ) ≤ κ * (n : ℝ) - (t : ℝ) ∧
    α / 4 * (n : ℝ) ≤ (colorCount ω t : ℝ) := by
  intro α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hα, h12, hκt, _, hMlo, hMhi⟩ := greedyDomain_bounds hc hκ hσ0 hσ hmem
  have ht_lt_n : t < n := by
    have : (t : ℝ) < (n : ℝ) := by
      have h2 : 2 * ((t : ℝ) / (n : ℝ)) < 1 := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hn_pos] at h2
      linarith
    exact_mod_cast this
  have hm_lo : greedyM c κ σ / 2 * (n : ℝ) < (edgeCount ω t : ℝ) := by
    have h : greedyM c κ σ / 2 < (edgeCount ω t : ℝ) / (n : ℝ) := hMlo
    rwa [lt_div_iff₀ hn_pos] at h
  have hm1 : 1 ≤ edgeCount ω t := by
    have : (1 : ℝ) < (edgeCount ω t : ℝ) := lt_of_le_of_lt hMmin_n hm_lo
    exact_mod_cast this.le
  have hmc : (edgeCount ω t : ℝ) < c * (n : ℝ) := by
    have h : (edgeCount ω t : ℝ) / (n : ℝ) < c := hMhi
    rwa [div_lt_iff₀ hn_pos] at h
  have hne : (runState ω t).edges.Nonempty := Finset.card_pos.mp (by rw [← edgeCount_eq]; omega)
  have ⟨hν, _, hcol⟩ := greedy_before_stop hω ht_lt_n.le hne
  have hν_lo : α / 2 * (n : ℝ) ≤ (vertCount ω t : ℝ) := by
    have hcast : (vertCount ω t : ℝ) + 2 * (t : ℝ) = (n : ℝ) := by exact_mod_cast hν
    have hmul := mul_le_mul_of_nonneg_right h12 hn_pos.le
    have heq : (1 - 2 * ((t : ℝ) / (n : ℝ))) * (n : ℝ) = (n : ℝ) - 2 * (t : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hκ_lo : α / 2 * (n : ℝ) ≤ κ * (n : ℝ) - (t : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hκt hn_pos.le
    have heq : (κ - (t : ℝ) / (n : ℝ)) * (n : ℝ) = κ * (n : ℝ) - (t : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hq_lo : α / 4 * (n : ℝ) ≤ (colorCount ω t : ℝ) := by
    have hcast : (colorCount ω t : ℝ) + (t : ℝ) = (qOf κ n : ℝ) := by exact_mod_cast hcol
    have hfl : κ * (n : ℝ) - 1 < (qOf κ n : ℝ) := by
      rw [qOf_def]
      linarith [Nat.lt_floor_add_one (κ * (n : ℝ))]
    linarith
  exact ⟨ht_lt_n, hm1, hmc, hν, hcol, hν_lo, hκ_lo, hq_lo⟩

private lemma greedy_trend_ae {c κ σ : ℝ} {n : ℕ}
    (hc : 0 < c) (hκ : 0 < κ) (hσ0 : 0 < σ) (hσ : σ < greedyTau0 c κ)
    (hn : 0 < n) (hm : mOf c n ≤ n.choose 2) (hq : 0 < qOf κ n)
    (hMmin_n : 1 ≤ greedyM c κ σ / 2 * (n : ℝ))
    (hα_n : 8 ≤ min (1 / 2 - σ) (κ - σ) * (n : ℝ)) :
    let α := min (1 / 2 - σ) (κ - σ)
    let C_trend := 16 * (c + 1) / α ^ 2 + 8 * c / α ^ 2 + (4 / α + 32 * c / α ^ 2)
    let μ := greedyMeasure n (mOf c n) (qOf κ n)
    let ℱ := exposedFiltration n (qOf κ n)
    let Y : Fin 1 → ℕ → AlgRun n (qOf κ n) → ℝ := fun _ t ω ↦ (edgeCount ω t : ℝ)
    ∀ (t : ℕ) (k : Fin 1), ∀ᵐ ω ∂μ,
      ((t : ℝ) / (n : ℝ), fun j ↦ Y j t ω / (n : ℝ)) ∈ greedyDomain c κ σ →
      |μ[fun ω' ↦ Y k (t + 1) ω' - Y k t ω' | ℱ t] ω -
        greedyVecField κ ((t : ℝ) / (n : ℝ), fun j ↦ Y j t ω / (n : ℝ)) k| ≤
        C_trend / (n : ℝ) := by
  intro α C_trend μ ℱ Y t k
  have : IsProbabilityMeasure μ := isProbabilityMeasure_greedyMeasure hm hq
  have hτ_half : greedyTau0 c κ < 1 / 2 := greedyTau0_lt_half hc hκ
  have hτ_κ : greedyTau0 c κ < κ := greedyTau0_lt_kappa hc hκ
  have hα : 0 < α := lt_min (by linarith) (by linarith)
  by_cases ht : t < n
  · have hsub := condExp_sub (integrable_edgeCount hm hq (t + 1)).1
      (integrable_edgeCount hm hq t).1 (ℱ t)
    have hself := condExp_of_stronglyMeasurable (ℱ.le t)
      (stronglyMeasurable_edgeCount_exposed (n := n) (q := qOf κ n) t)
      (integrable_edgeCount hm hq t).1
    filter_upwards [greedy_support_ae hm hq, hsub,
      greedy_condExp_step_eq hm hq ht (fun r ↦ (r : ℝ))] with ω hω hsubω hceω hmem
    obtain ⟨_, hm1, hmc, hν, hcol, hν_lo, hκ_lo, hq_lo⟩ :=
      greedyDomain_step_info hc hκ hσ0 hσ hn hm hq hMmin_n hα_n hω hmem
    have hV2 : 2 ≤ (runState ω t).verts.card := by
      have : (4 : ℝ) ≤ (vertCount ω t : ℝ) := by linarith
      rw [vertCount_eq] at this
      exact_mod_cast (by linarith : (2 : ℝ) ≤ ((runState ω t).verts.card : ℝ))
    have hC1 : 1 ≤ (runState ω t).colors.card := by
      have : (2 : ℝ) ≤ (colorCount ω t : ℝ) := by linarith
      rw [colorCount_eq] at this
      exact_mod_cast (by linarith : (1 : ℝ) ≤ ((runState ω t).colors.card : ℝ))
    have hm2 : edgeCount ω t ≤ (runState ω t).verts.card.choose 2 := by
      rw [edgeCount_eq]
      exact card_edges_le_choose_verts (greedy_validState hω t)
    have hce_val : μ[fun ω' ↦ Y k (t + 1) ω' - Y k t ω' | ℱ t] ω =
        ((edgeCount ω t : ℝ) - 1 - 4 * ((edgeCount ω t : ℝ) - 1) /
          ((vertCount ω t : ℝ) + 1)) * (1 - 1 / (colorCount ω t : ℝ)) -
        (edgeCount ω t : ℝ) := by
      have hsub' : μ[fun ω' ↦ Y k (t + 1) ω' - Y k t ω' | ℱ t] ω =
          μ[Y k (t + 1) | ℱ t] ω - μ[Y k t | ℱ t] ω := hsubω
      rw [hsub', hself]
      have hstep_eq : μ[Y k (t + 1) | ℱ t] ω =
          greedyStepAvg (runState ω t).verts (runState ω t).colors (edgeCount ω t)
            (fun r ↦ (r : ℝ)) := by
        simpa only [greedyStepAvg_def, pairsOn_def, Y] using hceω (by omega)
      rw [hstep_eq, greedyStepAvg_id _ _ _ hV2 hm1 hm2 hC1]
      simp [vertCount_eq, colorCount_eq]
    rw [hce_val]
    simpa [greedyVecField, Y] using
      greedy_drift_error_bound hc hα hn hm1 hmc hν hcol hν_lo hκ_lo hq_lo
  · filter_upwards [greedy_support_ae hm hq] with ω hω hmem
    exact absurd (greedyDomain_step_info hc hκ hσ0 hσ hn hm hq hMmin_n hα_n hω hmem).1 ht

private lemma greedy_tail_bases_le {c α : ℝ} {n k v_c c_c m_t : ℕ}
    (hc : 0 < c) (hα : 0 < α) (hn : 0 < n)
    (hV4 : 4 ≤ v_c) (hV_le_n : (v_c : ℝ) ≤ (n : ℝ))
    (hV_lo : α / 2 * (n : ℝ) ≤ (v_c : ℝ)) (hC_lo : α / 4 * (n : ℝ) ≤ (c_c : ℝ))
    (hmc : (m_t : ℝ) < c * (n : ℝ))
    (hk_ge : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ)) (hk_le_2n : (k : ℝ) ≤ 2 * (n : ℝ))
    (hk_choose : 2 * (n : ℝ) + 2 < α ^ 2 / 32 * (n : ℝ) ^ 2)
    (htail1 : 64 * c * Real.exp 1 / α ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 10))
    (htail2 : 8 * c * Real.exp 1 / α ≤ (n : ℝ) ^ ((1 : ℝ) / 10)) :
    k + 1 < v_c.choose 2 ∧
      ((((v_c - 2 : ℕ) : ℝ) * (m_t : ℝ) * Real.exp 1) /
        ((k : ℝ) * (((v_c.choose 2 : ℕ) : ℝ) - 1 - (k : ℝ)))) ^ k ≤ (1 / 2 : ℝ) ^ k ∧
      (((m_t : ℝ) * Real.exp 1) / ((k : ℝ) * (c_c : ℝ))) ^ k ≤ (1 / 2 : ℝ) ^ k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hk_ge
  have hchoose_lo : α ^ 2 / 16 * (n : ℝ) ^ 2 ≤ (v_c.choose 2 : ℝ) := by
    have h2 : 2 * v_c.choose 2 = v_c * (v_c - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self v_c).two_dvd
    have h2R : (2 : ℝ) * (v_c.choose 2 : ℝ) = (v_c : ℝ) * ((v_c : ℝ) - 1) := by
      have := congrArg (fun r : ℕ ↦ (r : ℝ)) h2
      push_cast [Nat.cast_sub (by omega : 1 ≤ v_c)] at this
      exact this
    have hV1 : (v_c : ℝ) / 2 ≤ (v_c : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (v_c : ℝ) := by exact_mod_cast hV4
      linarith
    have hsq : α ^ 2 / 4 * (n : ℝ) ^ 2 ≤ (v_c : ℝ) * (v_c : ℝ) := by
      calc α ^ 2 / 4 * (n : ℝ) ^ 2 = (α / 2 * (n : ℝ)) * (α / 2 * (n : ℝ)) := by ring
        _ ≤ (v_c : ℝ) * (v_c : ℝ) := mul_le_mul hV_lo hV_lo (by positivity) (by positivity)
    nlinarith
  have hden_lo : α ^ 2 / 32 * (n : ℝ) ^ 2 ≤ (v_c.choose 2 : ℝ) - 1 - (k : ℝ) := by linarith
  have hk2 : k + 1 < v_c.choose 2 := by
    have hltR : ((k + 1 : ℕ) : ℝ) < (v_c.choose 2 : ℝ) := by
      push_cast
      have hpos : (0 : ℝ) < α ^ 2 / 32 * (n : ℝ) ^ 2 := by positivity
      linarith
    exact_mod_cast hltR
  have hden1_pos : 0 < (k : ℝ) * ((v_c.choose 2 : ℝ) - 1 - (k : ℝ)) :=
    mul_pos hk_pos (lt_of_lt_of_le (by positivity) hden_lo)
  have hbase1 : (((v_c - 2 : ℕ) : ℝ) * (m_t : ℝ) * Real.exp 1) /
      ((k : ℝ) * (((v_c.choose 2 : ℕ) : ℝ) - 1 - (k : ℝ))) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden1_pos]
    have hV2_le : ((v_c - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : ((v_c - 2 : ℕ) : ℝ) ≤ (v_c : ℝ) := by exact_mod_cast Nat.sub_le v_c 2
      linarith
    have hnum_le : ((v_c - 2 : ℕ) : ℝ) * (m_t : ℝ) * Real.exp 1 ≤
        c * Real.exp 1 * (n : ℝ) ^ 2 := by
      have h1 : ((v_c - 2 : ℕ) : ℝ) * (m_t : ℝ) ≤ (n : ℝ) * (c * (n : ℝ)) :=
        mul_le_mul hV2_le hmc.le (Nat.cast_nonneg m_t) hn_pos.le
      calc ((v_c - 2 : ℕ) : ℝ) * (m_t : ℝ) * Real.exp 1
          ≤ (n : ℝ) * (c * (n : ℝ)) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
        _ = c * Real.exp 1 * (n : ℝ) ^ 2 := by ring
    have hden_ge : (n : ℝ) ^ ((1 : ℝ) / 10) * (α ^ 2 / 32 * (n : ℝ) ^ 2) ≤
        (k : ℝ) * ((v_c.choose 2 : ℝ) - 1 - (k : ℝ)) :=
      mul_le_mul hk_ge hden_lo (by positivity) (by positivity)
    have h64 : c * Real.exp 1 * (n : ℝ) ^ 2 ≤
        (1 / 2) * ((n : ℝ) ^ ((1 : ℝ) / 10) * (α ^ 2 / 32 * (n : ℝ) ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_right htail1
        (by positivity : 0 ≤ α ^ 2 / 64 * (n : ℝ) ^ 2)
      have heq1 : 64 * c * Real.exp 1 / α ^ 2 * (α ^ 2 / 64 * (n : ℝ) ^ 2) =
          c * Real.exp 1 * (n : ℝ) ^ 2 := by
        field_simp [hα.ne']
      linarith
    linarith
  have hden2_pos : 0 < (k : ℝ) * (c_c : ℝ) :=
    mul_pos hk_pos (lt_of_lt_of_le (by positivity) hC_lo)
  have hbase2 : ((m_t : ℝ) * Real.exp 1) / ((k : ℝ) * (c_c : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden2_pos]
    have hden_ge : (n : ℝ) ^ ((1 : ℝ) / 10) * (α / 4 * (n : ℝ)) ≤ (k : ℝ) * (c_c : ℝ) :=
      mul_le_mul hk_ge hC_lo (by positivity) (by positivity)
    have h8 : c * Real.exp 1 * (n : ℝ) ≤
        (1 / 2) * ((n : ℝ) ^ ((1 : ℝ) / 10) * (α / 4 * (n : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_right htail2 (by positivity : 0 ≤ α / 8 * (n : ℝ))
      have heq1 : 8 * c * Real.exp 1 / α * (α / 8 * (n : ℝ)) = c * Real.exp 1 * (n : ℝ) := by
        field_simp [hα.ne']
      linarith
    have hnum_le : (m_t : ℝ) * Real.exp 1 ≤ c * Real.exp 1 * (n : ℝ) := by
      calc (m_t : ℝ) * Real.exp 1 ≤ (c * (n : ℝ)) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right hmc.le (Real.exp_pos 1).le
        _ = c * Real.exp 1 * (n : ℝ) := by ring
    linarith
  refine ⟨hk2, pow_le_pow_left₀ (div_nonneg (by positivity) hden1_pos.le) hbase1 k,
    pow_le_pow_left₀ (div_nonneg (by positivity) hden2_pos.le) hbase2 k⟩

private lemma greedy_step_prob_ae {c κ σ : ℝ} {n : ℕ}
    (hc : 0 < c) (hκ : 0 < κ) (hσ0 : 0 < σ) (hσ : σ < greedyTau0 c κ)
    (hn : 0 < n) (hm : mOf c n ≤ n.choose 2) (hq : 0 < qOf κ n)
    (hMmin_n : 1 ≤ greedyM c κ σ / 2 * (n : ℝ))
    (hα_n : 8 ≤ min (1 / 2 - σ) (κ - σ) * (n : ℝ))
    (hk_choose : 2 * (n : ℝ) + 2 < (min (1 / 2 - σ) (κ - σ)) ^ 2 / 32 * (n : ℝ) ^ 2)
    (htail1 : 64 * c * Real.exp 1 / (min (1 / 2 - σ) (κ - σ)) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 10))
    (htail2 : 8 * c * Real.exp 1 / min (1 / 2 - σ) (κ - σ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10)) :
    let k := ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊
    let μ := greedyMeasure n (mOf c n) (qOf κ n)
    let ℱ := exposedFiltration n (qOf κ n)
    let Y : Fin 1 → ℕ → AlgRun n (qOf κ n) → ℝ := fun _ t ω ↦ (edgeCount ω t : ℝ)
    ∀ (t : ℕ) (j : Fin 1), ∀ᵐ ω ∂μ,
      ((t : ℝ) / (n : ℝ), fun i ↦ Y i t ω / (n : ℝ)) ∈ greedyDomain c κ σ →
      μ[{ω' | 3 * (k : ℝ) < |Y j (t + 1) ω' - Y j t ω'|}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω ≤
        3 * (1 / 2 : ℝ) ^ k := by
  intro k μ ℱ Y t j
  have : IsProbabilityMeasure μ := isProbabilityMeasure_greedyMeasure hm hq
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set α : ℝ := min (1 / 2 - σ) (κ - σ)
  have hτ_half : greedyTau0 c κ < 1 / 2 := greedyTau0_lt_half hc hκ
  have hτ_κ : greedyTau0 c κ < κ := greedyTau0_lt_kappa hc hκ
  have hα : 0 < α := lt_min (by linarith) (by linarith)
  have hx1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow hn1R (by norm_num)
  have hk_ge : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) := Nat.le_ceil _
  have hk1 : 1 ≤ k := by exact_mod_cast hx1.trans hk_ge
  have hx_le_n : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn1R (by norm_num)).trans_eq (Real.rpow_one _)
  have hk_le_2n : (k : ℝ) ≤ 2 * (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10))
    linarith
  by_cases ht : t < n
  · filter_upwards [greedy_support_ae hm hq, greedy_condExp_tail_eq_avg hm hq ht (3 * (k : ℝ))]
      with ω hω hceω hmem
    obtain ⟨_, hm1, hmc, hν, _, hν_lo, _, hq_lo⟩ :=
      greedyDomain_step_info hc hκ hσ0 hσ hn hm hq hMmin_n hα_n hω hmem
    change α / 2 * (n : ℝ) ≤ (vertCount ω t : ℝ) at hν_lo
    change α / 4 * (n : ℝ) ≤ (colorCount ω t : ℝ) at hq_lo
    set V := (runState ω t).verts
    set Col := (runState ω t).colors
    set m_t := edgeCount ω t
    have hV_lo : α / 2 * (n : ℝ) ≤ (V.card : ℝ) := by rwa [vertCount_eq] at hν_lo
    have hC_lo : α / 4 * (n : ℝ) ≤ (Col.card : ℝ) := by rwa [colorCount_eq] at hq_lo
    have hV4 : 4 ≤ V.card := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (V.card : ℝ))
    have hC1 : 1 ≤ Col.card := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Col.card : ℝ))
    have hm2 : m_t ≤ V.card.choose 2 := by
      change edgeCount ω t ≤ V.card.choose 2
      rw [edgeCount_eq]
      exact card_edges_le_choose_verts (greedy_validState hω t)
    have hV_le_n : (V.card : ℝ) ≤ (n : ℝ) := by
      have hcast : (V.card : ℝ) + 2 * (t : ℝ) = (n : ℝ) := by
        simpa [vertCount_eq, V] using congrArg (fun r : ℕ ↦ (r : ℝ)) hν
      linarith [Nat.cast_nonneg (α := ℝ) t]
    obtain ⟨hk2, hpow1, hpow2⟩ := greedy_tail_bases_le hc hα hn hV4 hV_le_n hV_lo hC_lo hmc
      hk_ge hk_le_2n hk_choose htail1 htail2
    have htail := greedyStepAvg_tail_le V Col m_t k (3 * (k : ℝ)) (by omega) hm1 hm2 hC1 hk1
      le_rfl hk2
    calc μ[{ω' | 3 * (k : ℝ) < |Y j (t + 1) ω' - Y j t ω'|}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω
        = greedyStepAvg V Col m_t
            (fun μ' ↦ if 3 * (k : ℝ) < |(μ' : ℝ) - (m_t : ℝ)| then (1 : ℝ) else 0) :=
          hceω (by omega)
      _ ≤ 2 * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by linarith
      _ = 3 * (1 / 2 : ℝ) ^ k := by ring
  · filter_upwards [greedy_support_ae hm hq] with ω hω hmem
    exact absurd (greedyDomain_step_info hc hκ hσ0 hσ hn hm hq hMmin_n hα_n hω hmem).1 ht

private lemma greedy_init_ae {c κ : ℝ} {n : ℕ} (hc : 0 < c) (hn : 0 < n)
    (hm : mOf c n ≤ n.choose 2) (hq : 0 < qOf κ n) :
    ∀ᵐ ω ∂(greedyMeasure n (mOf c n) (qOf κ n)), ∀ _ : Fin 1,
      |(edgeCount ω 0 : ℝ) - (c / 2) * (n : ℝ)| ≤ (n : ℝ) ^ (-(1 : ℝ) / 10) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  filter_upwards [greedy_support_ae hm hq] with ω hω _
  rw [greedy_edgeCount_zero_eq hω, mOf_def]
  have hfl1 : (⌊c * (n : ℝ) / 2⌋₊ : ℝ) ≤ c * (n : ℝ) / 2 := Nat.floor_le (by positivity)
  have hfl2 : c * (n : ℝ) / 2 < (⌊c * (n : ℝ) / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have habs : |(⌊c * (n : ℝ) / 2⌋₊ : ℝ) - c / 2 * (n : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hrp : (n : ℝ) ^ (-(1 : ℝ) / 10) * (n : ℝ) = (n : ℝ) ^ ((9 : ℝ) / 10) := by
    rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
  have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 10) := Real.one_le_rpow hn1R (by norm_num)
  linarith

private lemma greedy_warnke_lb_tendsto :
    Tendsto (fun n : ℕ ↦
      1 - 2 * (1 : ℝ) *
        Real.exp (-((n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2) /
          (8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2)) -
        (1 : ℝ) * 1 * (n : ℝ) * (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊))
      atTop (nhds 1) := by
  have hpow6 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((6 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 6 / 10)).comp tendsto_natCast_atTop_atTop
  have hexp0 : Tendsto (fun n : ℕ ↦
      Real.exp (-((n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2) /
        (8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2))) atTop (nhds 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ ((6 : ℝ) / 10) / 288)))
        atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (hpow6.atTop_div_const (by norm_num : (0 : ℝ) < 288)))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow hn1 (by norm_num)
    set φn : ℝ := 3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)
    have hφ_le : φn ≤ 6 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10))
      dsimp only [φn]; linarith
    have hφ_pos : 0 < φn := by
      have : (1 : ℝ) ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ) := le_trans hx1 (Nat.le_ceil _)
      dsimp only [φn]; linarith
    have hφ2_le : 8 * 1 * φn ^ 2 ≤ 288 * (n : ℝ) ^ ((2 : ℝ) / 10) := by
      have hsq : φn ^ 2 ≤ 36 * ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 := by nlinarith
      have hrp : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 10) := by
        rw [sq, ← Real.rpow_add hn_pos]; congr 1; norm_num
      linarith
    have hnum_eq : (n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2 = (n : ℝ) ^ ((8 : ℝ) / 10) := by
      rw [sq, ← Real.rpow_add hn_pos, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
      congr 1; norm_num
    have hratio : (n : ℝ) ^ ((6 : ℝ) / 10) / 288 ≤
        ((n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2) / (8 * 1 * φn ^ 2) := by
      rw [hnum_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
      have hrp : (n : ℝ) ^ ((6 : ℝ) / 10) * (n : ℝ) ^ ((2 : ℝ) / 10) =
          (n : ℝ) ^ ((8 : ℝ) / 10) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      calc (n : ℝ) ^ ((6 : ℝ) / 10) * (8 * 1 * φn ^ 2)
          ≤ (n : ℝ) ^ ((6 : ℝ) / 10) * (288 * (n : ℝ) ^ ((2 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left hφ2_le (by positivity)
        _ = (n : ℝ) ^ ((8 : ℝ) / 10) * 288 := by rw [← hrp]; ring
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    linarith
  have hγ0 : Tendsto (fun n : ℕ ↦
      (1 : ℝ) * 1 * (n : ℝ) * (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊))
      atTop (nhds 0) := by
    have h1 := tendsto_rpow_mul_half_pow_ceil (r := 1) |>.const_mul 3
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [Real.rpow_one]; ring
  have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hexp0.const_mul (2 * 1))).sub hγ0
  simpa using hsub

private lemma eventually_greedy_hε {c L R C_trend : ℝ} (hc : 0 < c) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop,
      (C_trend / (n : ℝ) +
        3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ * (mOf c n : ℝ)) * min 1 L⁻¹ +
        R / (n : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / 10) := by
  have hterm1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 10) *
      (C_trend / (n : ℝ) * min 1 L⁻¹ + R / (n : ℝ))) atTop (nhds 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(9 : ℝ) / 10)) atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
        tendsto_natCast_atTop_atTop
      exact h.congr fun n ↦ by simp only [Function.comp_apply, neg_div]
    have h0 := hneg.const_mul (C_trend * min 1 L⁻¹ + R)
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow_eq : (n : ℝ) ^ ((1 : ℝ) / 10) / (n : ℝ) = (n : ℝ) ^ (-(9 : ℝ) / 10) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    calc (C_trend * min 1 L⁻¹ + R) * (n : ℝ) ^ (-(9 : ℝ) / 10)
        = (C_trend * min 1 L⁻¹ + R) * ((n : ℝ) ^ ((1 : ℝ) / 10) / (n : ℝ)) := by rw [hpow_eq]
      _ = (n : ℝ) ^ ((1 : ℝ) / 10) * (C_trend / (n : ℝ) * min 1 L⁻¹ + R / (n : ℝ)) := by ring
  have hterm2 : Tendsto (fun n : ℕ ↦
      (3 * c * min 1 L⁻¹) *
        ((n : ℝ) ^ ((11 : ℝ) / 10) * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊))
      atTop (nhds 0) := by
    have h := (tendsto_rpow_mul_half_pow_ceil (r := (11 : ℝ) / 10)).const_mul (3 * c * min 1 L⁻¹)
    rwa [mul_zero] at h
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  filter_upwards [hsum.eventually (Iio_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hlt hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hn_pos _
  have hm_le : (mOf c n : ℝ) ≤ c * (n : ℝ) := by
    rw [mOf_def]
    have hcn_nn : 0 ≤ c * (n : ℝ) := by positivity
    exact (Nat.floor_le (by positivity)).trans (by linarith)
  have hmin_nn : 0 ≤ min (1 : ℝ) L⁻¹ := le_min zero_le_one (inv_nonneg.mpr hL.le)
  have hstep : (n : ℝ) ^ ((1 : ℝ) / 10) *
      (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ * (mOf c n : ℝ) * min 1 L⁻¹) ≤
      (3 * c * min 1 L⁻¹) *
        ((n : ℝ) ^ ((11 : ℝ) / 10) * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊) := by
    have hrp : (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) = (n : ℝ) ^ ((11 : ℝ) / 10) := by
      rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 10) *
        (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ * (mOf c n : ℝ) * min 1 L⁻¹) ≤
        (n : ℝ) ^ ((1 : ℝ) / 10) *
        (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ * (c * (n : ℝ)) * min 1 L⁻¹) := by
      gcongr
    refine h1.trans_eq ?_
    rw [← hrp]; ring
  have hmul_le : (n : ℝ) ^ ((1 : ℝ) / 10) *
      ((C_trend / (n : ℝ) +
        3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ * (mOf c n : ℝ)) * min 1 L⁻¹ +
        R / (n : ℝ)) < 1 := by
    have hrew : (n : ℝ) ^ ((1 : ℝ) / 10) *
        ((C_trend / (n : ℝ) +
          3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ * (mOf c n : ℝ)) * min 1 L⁻¹ +
          R / (n : ℝ)) =
        (n : ℝ) ^ ((1 : ℝ) / 10) * (C_trend / (n : ℝ) * min 1 L⁻¹ + R / (n : ℝ)) +
        (n : ℝ) ^ ((1 : ℝ) / 10) *
          (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ * (mOf c n : ℝ) * min 1 L⁻¹) := by ring
    linarith
  have hε_eq : (n : ℝ) ^ (-(1 : ℝ) / 10) = 1 / (n : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring, Real.rpow_neg hn_pos.le, ← one_div]
  rw [hε_eq, lt_div_iff₀ hx_pos, mul_comm]
  exact hmul_le

/-! ### 5. Trajectory Concentration for GREEDY (`\eqref{sol1}`) -/

/-- Trajectory concentration (`\eqref{sol1}`, `main.tex:395-398`): for any `c > 0`, `κ > 0`, and
`0 < σ < greedyTau0 c κ`, there exists `C > 0` such that with high probability
`|edgeCount ω t - greedyM c κ (t / n) * n| < C * n ^ (9 / 10)` uniformly for `t ≤ ⌊σ * n⌋₊`. -/
theorem greedy_trajectory_whp {c κ σ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hσ0 : 0 < σ) (hσ : σ < greedyTau0 c κ) :
    ∃ C > 0, Filter.Tendsto
      (fun n ↦ (greedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(edgeCount ω t : ℝ) - greedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10)})
      Filter.atTop (nhds 1) := by
  have hτ_half : greedyTau0 c κ < 1 / 2 := greedyTau0_lt_half hc hκ
  have hτ_κ : greedyTau0 c κ < κ := greedyTau0_lt_kappa hc hκ
  set α : ℝ := min (1 / 2 - σ) (κ - σ)
  have hα : 0 < α := lt_min (by linarith) (by linarith)
  set M_min : ℝ := greedyM c κ σ / 2
  have hMmin : 0 < M_min := half_pos (greedyM_pos_of_lt_greedyTau0 hc hκ hσ0.le hσ)
  set D : Set (ℝ × (Fin 1 → ℝ)) := greedyDomain c κ σ
  set F : ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ := greedyVecField κ
  set L : ℝ := 10 / α + 36 * c / α ^ 2
  set R : ℝ := 1 + 10 * c / α
  set C_trend : ℝ := 16 * (c + 1) / α ^ 2 + 8 * c / α ^ 2 + (4 / α + 32 * c / α ^ 2)
  have hL : 0 < L := by positivity
  have hR : 1 ≤ R := by linarith [show (0 : ℝ) ≤ 10 * c / α by positivity]
  set C : ℝ := 3 * Real.exp L
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  set y : ℝ → Fin 1 → ℝ := fun τ _ ↦ greedyM c κ τ
  set yHat : Fin 1 → ℝ := fun _ ↦ c / 2
  have hy0 : y 0 = yHat := funext fun _ ↦ greedyM_zero hc hκ
  have hy_deriv : ∀ τ ∈ Set.Icc 0 σ, HasDerivWithinAt y (F (τ, y τ)) (Set.Icc 0 σ) τ :=
    fun τ hτ ↦ by
      have hτ1 : τ < 1 / 2 := lt_of_le_of_lt hτ.2 (lt_trans hσ hτ_half)
      have hτ2 : τ < κ := lt_of_le_of_lt hτ.2 (lt_trans hσ hτ_κ)
      have hd := (hasDerivAt_greedyM hc hκ hτ1 hτ2).smul_const (fun _ : Fin 1 ↦ (1 : ℝ))
      have hfun : (fun t ↦ greedyM c κ t • fun _ : Fin 1 ↦ (1 : ℝ)) = y := by
        ext t _; simp [y]
      have hval : greedyODEF κ τ (greedyM c κ τ) • (fun _ : Fin 1 ↦ (1 : ℝ)) = F (τ, y τ) := by
        ext _; simp [F, greedyVecField, y]
      rw [hfun, hval] at hd
      exact hd.hasDerivWithinAt
  have hLip : ∀ k : Fin 1, LipschitzOnWith (Real.toNNReal L) (fun z ↦ F z k) D :=
    greedyVecField_lipschitz hc hκ hσ0 hσ
  have hF_bound : ∀ z ∈ D, ∀ k : Fin 1, |F z k| ≤ R :=
    greedyVecField_bound hc hκ hσ0 hσ
  have hε_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 10)) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop
    exact h.congr fun n ↦ by simp only [Function.comp_apply, neg_div]
  have hpow10 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  have hev_tube : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-(1 : ℝ) / 10) < min M_min (c / 2) :=
    (hε_tendsto.const_mul C).eventually (Iio_mem_nhds (by
      simpa [mul_zero] using lt_min hMmin (half_pos hc)))
  have hev_Mmin : ∀ᶠ n : ℕ in atTop, 1 ≤ M_min * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈M_min⁻¹⌉₊ + 1)] with n hn
    have h1 : M_min⁻¹ ≤ (n : ℝ) :=
      (Nat.le_ceil M_min⁻¹).trans (by exact_mod_cast (by omega : ⌈M_min⁻¹⌉₊ ≤ n))
    have := mul_le_mul_of_nonneg_left h1 hMmin.le
    rwa [mul_inv_cancel₀ hMmin.ne'] at this
  have hev_α : ∀ᶠ n : ℕ in atTop, 8 ≤ α * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈8 / α⌉₊ + 1)] with n hn
    have h1 : 8 / α ≤ (n : ℝ) :=
      (Nat.le_ceil (8 / α)).trans (by exact_mod_cast (by omega : ⌈8 / α⌉₊ ≤ n))
    have := mul_le_mul_of_nonneg_left h1 hα.le
    rwa [mul_div_cancel₀ _ hα.ne'] at this
  have hev_k_choose : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) + 2 < α ^ 2 / 32 * (n : ℝ) ^ 2 := by
    have ht : Tendsto (fun n : ℕ ↦ (α ^ 2 / 32) * (n : ℝ) - 2 - 2 / (n : ℝ)) atTop atTop := by
      have hlin : Tendsto (fun n : ℕ ↦ (α ^ 2 / 32) * (n : ℝ) - 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun n : ℕ ↦ -(2 / (n : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).neg
      simpa [sub_eq_add_neg] using hlin.atTop_add hinv
    filter_upwards [ht.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hpos hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hmul := mul_pos hpos hn_pos
    have heq : (α ^ 2 / 32 * (n : ℝ) - 2 - 2 / (n : ℝ)) * (n : ℝ) =
        α ^ 2 / 32 * (n : ℝ) ^ 2 - (2 * (n : ℝ) + 2) := by
      field_simp [hn_pos.ne']; ring
    linarith
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      (1 - 2 * (1 : ℝ) *
        Real.exp (-((n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2) /
          (8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2)) -
        (1 : ℝ) * 1 * (n : ℝ) * (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊)) ≤
      (greedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(edgeCount ω t : ℝ) - greedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10)} := by
    filter_upwards [eventually_ge_atTop 1, eventually_mOf_le_choose hc, eventually_qOf_pos hκ,
      hev_tube, hev_Mmin, hev_α, hev_k_choose,
      hpow10.eventually_ge_atTop (64 * c * Real.exp 1 / α ^ 2),
      hpow10.eventually_ge_atTop (8 * c * Real.exp 1 / α),
      eventually_greedy_hε (R := R) (C_trend := C_trend) hc hL] with
      n hn1 hm hq htube hMmin_n hα_n hk_choose htail1 htail2 hhε
    have hn : 0 < n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hφ_pos : 0 < 3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ) := by
      have : (1 : ℝ) ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ) :=
        (Real.one_le_rpow hn1R (by norm_num)).trans (Nat.le_ceil _)
      linarith
    have : IsProbabilityMeasure (greedyMeasure n (mOf c n) (qOf κ n)) :=
      isProbabilityMeasure_greedyMeasure hm hq
    set μ := greedyMeasure n (mOf c n) (qOf κ n)
    set ℱ := exposedFiltration n (qOf κ n)
    let Y : Fin 1 → ℕ → AlgRun n (qOf κ n) → ℝ := fun _ t ω ↦ (edgeCount ω t : ℝ)
    have hStep_abs : ∀ (t : ℕ) (k : Fin 1), ∀ᵐ ω ∂μ,
        ((t : ℝ) / (n : ℝ), fun j ↦ Y j t ω / (n : ℝ)) ∈ D →
        |Y k (t + 1) ω - Y k t ω| ≤ (mOf c n : ℝ) := fun t _ ↦ by
      filter_upwards [greedy_support_ae hm hq] with ω hω _
      have hle1 : (edgeCount ω (t + 1) : ℝ) ≤ (edgeCount ω t : ℝ) := by
        exact_mod_cast greedy_edgeCount_antitone_step hω t
      have hle2 : (edgeCount ω t : ℝ) ≤ (mOf c n : ℝ) := by
        exact_mod_cast greedy_edgeCount_le_m hω t
      dsimp only [Y]
      rw [abs_of_nonpos (by linarith)]
      linarith [Nat.cast_nonneg (α := ℝ) (edgeCount ω (t + 1))]
    have hy_dist : ∀ τ ∈ Set.Ico 0 σ, ∀ w : Fin 1 → ℝ,
        (∀ k, |w k - y τ k| < 3 * Real.exp (L * 1) * (n : ℝ) ^ (-(1 : ℝ) / 10)) →
        (τ, w) ∈ D := fun τ hτ w hw ↦ by
      have hanti := greedyM_strictAntiOn hc hκ
      have hM_lo : 2 * M_min ≤ greedyM c κ τ := by
        have h1 : greedyM c κ σ ≤ greedyM c κ τ :=
          hanti.antitoneOn ⟨hτ.1, hτ.2.le.trans hσ.le⟩ ⟨hσ0.le, hσ.le⟩ hτ.2.le
        dsimp only [M_min]; linarith
      have hM_hi : greedyM c κ τ ≤ c / 2 := greedyM_le_c_half hc hκ hτ.1 (hτ.2.le.trans hσ.le)
      have hw0 : |w 0 - greedyM c κ τ| < C * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
        simpa [C, y, mul_one] using hw 0
      have h1 := abs_lt.mp (hw0.trans (htube.trans_le (min_le_left _ _)))
      have h2 := abs_lt.mp (hw0.trans (htube.trans_le (min_le_right _ _)))
      refine ⟨by linarith [hτ.1], by linarith [hτ.2], ?_, by linarith⟩
      change M_min < w 0
      linarith
    have hdem := warnke_differential_equation_method (μ := μ) (ℱ := ℱ) (Y := Y)
      (D := D) (F := F) (L := L) (R := R) (T := 1) (δ := C_trend / (n : ℝ))
      (θ := (mOf c n : ℝ)) (φ := 3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ))
      (γ := 3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊)
      (ε := (n : ℝ) ^ (-(1 : ℝ) / 10)) (σ := σ)
      hn hL hR zero_lt_one (by positivity) (Nat.cast_nonneg _) hφ_pos (by positivity)
      hσ0.le (by linarith : σ ≤ 1) hLip hF_bound
      (fun _ t ↦ stronglyMeasurable_edgeCount_exposed t)
      (fun _ t ↦ (integrable_edgeCount hm hq t).1)
      (greedy_trend_ae hc hκ hσ0 hσ hn hm hq hMmin_n hα_n)
      hStep_abs
      (greedy_step_prob_ae hc hκ hσ0 hσ hn hm hq hMmin_n hα_n hk_choose htail1 htail2)
      (greedy_init_ae hc hn hm hq)
      hy0 hy_deriv hy_dist hhε
    have hrp_eq : 3 * Real.exp (L * 1) * (n : ℝ) ^ (-(1 : ℝ) / 10) * (n : ℝ) =
        C * (n : ℝ) ^ ((9 : ℝ) / 10) := by
      dsimp only [C]
      rw [mul_one, mul_assoc, ← Real.rpow_add_one hn_pos.ne']
      congr 2; norm_num
    have hset_eq : {ω : AlgRun n (qOf κ n) | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊, ∀ k : Fin 1,
        |Y k t ω - y ((t : ℝ) / (n : ℝ)) k * (n : ℝ)| <
          3 * Real.exp (L * 1) * (n : ℝ) ^ (-(1 : ℝ) / 10) * (n : ℝ)} =
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(edgeCount ω t : ℝ) - greedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Y, y, hrp_eq]
      exact ⟨fun h t ht ↦ h t ht 0, fun h t ht _ ↦ h t ht⟩
    simpa only [hset_eq, Nat.cast_one] using hdem
  have hev_ub : ∀ᶠ n : ℕ in atTop,
      (greedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(edgeCount ω t : ℝ) - greedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10)} ≤ 1 := by
    filter_upwards [eventually_mOf_le_choose hc, eventually_qOf_pos hκ] with n hm hq
    have : IsProbabilityMeasure (greedyMeasure n (mOf c n) (qOf κ n)) :=
      isProbabilityMeasure_greedyMeasure hm hq
    exact measureReal_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' greedy_warnke_lb_tendsto tendsto_const_nhds
    hev_lb hev_ub

/-! ### 6. Concentration of the Final GREEDY Rainbow Matching Size -/

/-- Final matching size concentration for GREEDY (`main.tex:347, 398`): for all `c > 0`, `κ > 0`,
and `η > 0`, with high probability `|finalMatchingSize ω / n - greedyTau0 c κ| < η`. -/
theorem greedy_finalMatchingSize_whp {c κ η : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hη : 0 < η) :
    Filter.Tendsto
      (fun n ↦ (greedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | |(finalMatchingSize ω : ℝ) / (n : ℝ) - greedyTau0 c κ| < η})
      Filter.atTop (nhds 1) := by
  set τ₀ : ℝ := greedyTau0 c κ
  have hτ₀_pos : 0 < τ₀ := greedyTau0_pos hc hκ
  have hτ₀_half : τ₀ < 1 / 2 := greedyTau0_lt_half hc hκ
  have hτ₀_κ : τ₀ < κ := greedyTau0_lt_kappa hc hκ
  have hcont : ContinuousAt (greedyM c κ) τ₀ :=
    (hasDerivAt_greedyM hc hκ hτ₀_half hτ₀_κ).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (η / 3) (by positivity)
  set Δ : ℝ := min (τ₀ / 2) (min (η / 3) (δ / 2))
  have hΔ_pos : 0 < Δ := lt_min (half_pos hτ₀_pos) (lt_min (by positivity) (half_pos hδ_pos))
  set σ : ℝ := τ₀ - Δ
  have hσ0 : 0 < σ := by linarith [show Δ ≤ τ₀ / 2 from min_le_left _ _]
  have hσ : σ < τ₀ := by linarith
  have hτ_sub_σ : τ₀ - σ ≤ η / 3 := by
    linarith [show Δ ≤ η / 3 from (min_le_right _ _).trans (min_le_left _ _)]
  have hτ_sub_δ : τ₀ - σ ≤ δ / 2 := by
    linarith [show Δ ≤ δ / 2 from (min_le_right _ _).trans (min_le_right _ _)]
  have hMσ_pos : 0 < greedyM c κ σ := greedyM_pos_of_lt_greedyTau0 hc hκ hσ0.le hσ
  obtain ⟨C, hC_pos, htraj⟩ := greedy_trajectory_whp hc hκ hσ0 hσ
  have hCn0 : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 : ℝ) / 10)) atTop (nhds 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 10)) atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        tendsto_natCast_atTop_atTop
      exact h.congr fun n ↦ by simp only [Function.comp_apply, neg_div]
    simpa [mul_zero] using hneg.const_mul C
  have hinv0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      (greedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(edgeCount ω t : ℝ) - greedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10)} ≤
      (greedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | |(finalMatchingSize ω : ℝ) / (n : ℝ) - τ₀| < η} := by
    filter_upwards [eventually_ge_atTop 1, eventually_mOf_le_choose hc, eventually_qOf_pos hκ,
      hCn0.eventually (Iio_mem_nhds (lt_min hMσ_pos (by positivity : 0 < η / 3))),
      hinv0.eventually (Iio_mem_nhds (lt_min (by positivity : 0 < η / 3) (half_pos hδ_pos)))] with
      n hn1 hm hq hCn hinv
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have : IsProbabilityMeasure (greedyMeasure n (mOf c n) (qOf κ n)) :=
      isProbabilityMeasure_greedyMeasure hm hq
    refine measureReal_mono_ae ?_
    filter_upwards [greedy_support_ae hm hq] with ω hω hgood
    set t : ℕ := ⌊σ * (n : ℝ)⌋₊
    have ht_le_σn : (t : ℝ) ≤ σ * (n : ℝ) := Nat.floor_le (by positivity)
    have hσn_lt : σ * (n : ℝ) < (t : ℝ) + 1 := Nat.lt_floor_add_one (σ * (n : ℝ))
    have ht_div_le : (t : ℝ) / (n : ℝ) ≤ σ := (div_le_iff₀ hn_pos).mpr ht_le_σn
    have ht_div_gt : σ - 1 / (n : ℝ) < (t : ℝ) / (n : ℝ) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn_pos]
      linarith
    have ht_le_n : t ≤ n := by
      have : (t : ℝ) ≤ (n : ℝ) := ht_le_σn.trans (by nlinarith)
      exact_mod_cast this
    have hgood_t := hgood t le_rfl
    have hgood_div : |(edgeCount ω t : ℝ) / (n : ℝ) - greedyM c κ ((t : ℝ) / (n : ℝ))| <
        C * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
      have heq : (edgeCount ω t : ℝ) / (n : ℝ) - greedyM c κ ((t : ℝ) / (n : ℝ)) =
          ((edgeCount ω t : ℝ) - greedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      have hrp : C * (n : ℝ) ^ ((9 : ℝ) / 10) / (n : ℝ) = C * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
        rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
        congr 2; norm_num
      rw [heq, abs_div, abs_of_pos hn_pos, ← hrp]
      exact div_lt_div_of_pos_right hgood_t hn_pos
    have hMt_ge : greedyM c κ σ ≤ greedyM c κ ((t : ℝ) / (n : ℝ)) :=
      (greedyM_strictAntiOn hc hκ).antitoneOn
        ⟨div_nonneg (Nat.cast_nonneg t) hn_pos.le, ht_div_le.trans hσ.le⟩
        ⟨hσ0.le, hσ.le⟩ ht_div_le
    have hMt_lt : greedyM c κ ((t : ℝ) / (n : ℝ)) < η / 3 := by
      have hdist : dist ((t : ℝ) / (n : ℝ)) τ₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have hinv_δ : 1 / (n : ℝ) < δ / 2 := hinv.trans_le (min_le_right _ _)
        linarith
      have hMdist := hδ hdist
      rw [Real.dist_eq, greedyM_greedyTau0 hc hκ, sub_zero] at hMdist
      exact (le_abs_self _).trans_lt hMdist
    have hCn_M : C * (n : ℝ) ^ (-(1 : ℝ) / 10) < greedyM c κ σ :=
      hCn.trans_le (min_le_left _ _)
    have hCn_η : C * (n : ℝ) ^ (-(1 : ℝ) / 10) < η / 3 :=
      hCn.trans_le (min_le_right _ _)
    have hinv_η : 1 / (n : ℝ) < η / 3 := hinv.trans_le (min_le_left _ _)
    have hedge_pos : 0 < (edgeCount ω t : ℝ) / (n : ℝ) := by
      linarith [(abs_lt.mp hgood_div).1]
    have hne : (runState ω t).edges.Nonempty := by
      rw [← Finset.card_pos, ← edgeCount_eq]
      have : (0 : ℝ) < (edgeCount ω t : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp hedge_pos
      exact_mod_cast this
    have ⟨hlo, hhi⟩ := greedy_finalMatchingSize_bounds hω ht_le_n hne
    have hloR : (t : ℝ) / (n : ℝ) ≤ (finalMatchingSize ω : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) hn_pos.le
    have hhiR : (finalMatchingSize ω : ℝ) / (n : ℝ) ≤
        (t : ℝ) / (n : ℝ) + (edgeCount ω t : ℝ) / (n : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) hn_pos.le
    have hedge_hi : (edgeCount ω t : ℝ) / (n : ℝ) < η / 3 + η / 3 := by
      linarith [(abs_lt.mp hgood_div).2]
    rw [abs_lt]
    constructor <;> linarith
  have hev_ub : ∀ᶠ n : ℕ in atTop,
      (greedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | |(finalMatchingSize ω : ℝ) / (n : ℝ) - τ₀| < η} ≤ 1 := by
    filter_upwards [eventually_mOf_le_choose hc, eventually_qOf_pos hκ] with n hm hq
    have : IsProbabilityMeasure (greedyMeasure n (mOf c n) (qOf κ n)) :=
      isProbabilityMeasure_greedyMeasure hm hq
    exact measureReal_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htraj tendsto_const_nhds hev_lb hev_ub

/-- Multiplicative `μ ~ greedyTau0 c κ * n` form of GREEDY concentration. -/
theorem greedy_finalMatchingSize_ratio_whp {c κ η : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hη : 0 < η) :
    Filter.Tendsto
      (fun n ↦ (greedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | |(finalMatchingSize ω : ℝ) / (greedyTau0 c κ * (n : ℝ)) - 1| < η})
      Filter.atTop (nhds 1) := by
  have hτ₀ : 0 < greedyTau0 c κ := greedyTau0_pos hc hκ
  have hmain := greedy_finalMatchingSize_whp hc hκ (mul_pos hη hτ₀)
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have heq : (finalMatchingSize ω : ℝ) / (greedyTau0 c κ * (n : ℝ)) - 1 =
      ((finalMatchingSize ω : ℝ) / (n : ℝ) - greedyTau0 c κ) / greedyTau0 c κ := by
    field_simp [hτ₀.ne', hn_pos.ne']
  rw [heq, abs_div, abs_of_pos hτ₀, div_lt_iff₀ hτ₀]

end Papers.arxiv_2307_00657
