module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11812.Model
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi
import PaperLib.Probability.Independence.KolmogorovWeakLaw

/-!
# Consistency of Partial Identification Intervals and Manski Bounds

General consistency of plug-in partial identification intervals, weak-law consistency of the
inverse-probability weighted (IPW) estimator on the overlap region, and exact population bounds,
empirical estimators, consistency, and intended-domain non-vacuity for the bounded-outcome Manski
class for Khan, Saveski, and Ugander (2023), "Off-policy evaluation beyond overlap: partial
identification through smoothness" (`arXiv:2305.11812v1`).

## Main declarations

- `Papers.«arxiv-2305.11812».interval_consistency`,
  `Papers.«arxiv-2305.11812».interval_consistency_measure`:
  asymptotic validity of the partial identification interval
  $[\hat{\psi}_1 + \hat{\psi}_2^- - \epsilon, \hat{\psi}_1 + \hat{\psi}_2^+ + \epsilon]$
  under consistency of the three plug-in estimators (`P.real` and `P` forms).
- `Papers.«arxiv-2305.11812».ipwSeqEstimator`,
  `Papers.«arxiv-2305.11812».integrable_ipwScore_obsLaw`,
  `Papers.«arxiv-2305.11812».ipwSeqEstimator_tendstoInMeasure`:
  coordinate-process IPW estimator on `Measure.infinitePi` and its convergence in probability to
  $\psi_1(P_0)$.
- `Papers.«arxiv-2305.11812».manskiLowerEst`, `Papers.«arxiv-2305.11812».manskiUpperEst`,
  `Papers.«arxiv-2305.11812».manskiSeqLowerEst`, `Papers.«arxiv-2305.11812».manskiSeqUpperEst`,
  `Papers.«arxiv-2305.11812».obsLaw_map_fst`,
  `Papers.«arxiv-2305.11812».psi2Inf_boundedFamily_eq`,
  `Papers.«arxiv-2305.11812».psi2Sup_boundedFamily_eq`,
  `Papers.«arxiv-2305.11812».manskiSeqLowerEst_tendstoInMeasure`,
  `Papers.«arxiv-2305.11812».manskiSeqUpperEst_tendstoInMeasure`,
  `Papers.«arxiv-2305.11812».manski_interval_consistency`:
  exact Manski population bounds for $\mathcal{P}_{\ell, u}^{\mathrm{bdd}}$, weak-law
  consistency of sample Manski estimators, and consistency of the resulting interval.
- `Papers.«arxiv-2305.11812».unifBoundedWitnessLaw`,
  `Papers.«arxiv-2305.11812».unifBehaviorPolicy`,
  `Papers.«arxiv-2305.11812».unifBoundedWitness_manski_nonvacuity`:
  non-degenerate `Unif[0, 1]` witness showing `boundedFamily` is inhabited with strict separation
  $\psi_2^- < \psi_2(P_0) < \psi_2^+$ and joint satisfaction of all Manski interval hypotheses.

## Source correspondence

- `contents/estimator.tex`: Section 3 (`\label{eq:psi_1_hat}`, `\label{eq:pid_interval}`,
  `\label{thm:interval_consistency}`, `\label{eq:interval_consistency}`), Section 3.1
  (`\label{eq:bdd_fam}`, `\label{eq:manski_inf}`).
- `contents/proofs.tex`: Appendix A.1 (`\label{eq:union_bound}`,
  `\label{eq:consistency_bounds}`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2305_11812

public section

/-! ### General consistency of partial identification intervals (Section 3) -/

section IntervalConsistency

private lemma tendsto_measureReal_lower_violation_zero {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {fam : Set (Measure (𝒳 × ℝ))} {P₀ : Measure (𝒳 × ℝ)} {π_b π_e : 𝒳 → ℝ}
    {ψ₁_hat ψ₂_inf_hat : ℕ → Ω → ℝ}
    (hP₀ : P₀ ∈ fam) (hbdd : BddBelow ((fun Q ↦ psi2 Q π_b π_e) '' fam))
    (hπ_meas : Measurable π_b) (hπ_nonneg : ∀ x, 0 ≤ π_b x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) P₀)
    (hψ₁ : TendstoInMeasure P ψ₁_hat atTop (fun _ ↦ psi1 P₀ π_b π_e))
    (hψ₂ : TendstoInMeasure P ψ₂_inf_hat atTop (fun _ ↦ psi2Inf fam π_b π_e))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | psi P₀ π_e < ψ₁_hat n ω + ψ₂_inf_hat n ω - ε})
      atTop (𝓝 0) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 := (tendstoInMeasure_iff_measureReal_norm.mp hψ₁) (ε / 2) hε2
  have h2 := (tendstoInMeasure_iff_measureReal_norm.mp hψ₂) (ε / 2) hε2
  simp only [Real.norm_eq_abs] at h1 h2
  have hpsi : psi P₀ π_e = psi1 P₀ π_b π_e + psi2 P₀ π_b π_e :=
    psi_eq_psi1_add_psi2 hπ_meas hπ_nonneg hint
  have hinf : psi2Inf fam π_b π_e ≤ psi2 P₀ π_b π_e := by
    rw [psi2Inf_def]
    exact csInf_le hbdd ⟨P₀, hP₀, rfl⟩
  have hsub (n : ℕ) :
      {ω | psi P₀ π_e < ψ₁_hat n ω + ψ₂_inf_hat n ω - ε} ⊆
        {ω | ε / 2 ≤ |ψ₁_hat n ω - psi1 P₀ π_b π_e|} ∪
          {ω | ε / 2 ≤ |ψ₂_inf_hat n ω - psi2Inf fam π_b π_e|} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have ha1 := (abs_lt.mp hnot.1).2
    have ha2 := (abs_lt.mp hnot.2).2
    rw [mem_ofPred_eq, hpsi] at hω
    linarith
  have hle (n : ℕ) :
      P.real {ω | psi P₀ π_e < ψ₁_hat n ω + ψ₂_inf_hat n ω - ε} ≤
        P.real {ω | ε / 2 ≤ |ψ₁_hat n ω - psi1 P₀ π_b π_e|} +
          P.real {ω | ε / 2 ≤ |ψ₂_inf_hat n ω - psi2Inf fam π_b π_e|} :=
    (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)
  have hsum : Tendsto
      (fun n ↦ P.real {ω | ε / 2 ≤ |ψ₁_hat n ω - psi1 P₀ π_b π_e|} +
        P.real {ω | ε / 2 ≤ |ψ₂_inf_hat n ω - psi2Inf fam π_b π_e|})
      atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) hle

private lemma tendsto_measureReal_upper_violation_zero {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {fam : Set (Measure (𝒳 × ℝ))} {P₀ : Measure (𝒳 × ℝ)} {π_b π_e : 𝒳 → ℝ}
    {ψ₁_hat ψ₂_sup_hat : ℕ → Ω → ℝ}
    (hP₀ : P₀ ∈ fam) (hbdd : BddAbove ((fun Q ↦ psi2 Q π_b π_e) '' fam))
    (hπ_meas : Measurable π_b) (hπ_nonneg : ∀ x, 0 ≤ π_b x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) P₀)
    (hψ₁ : TendstoInMeasure P ψ₁_hat atTop (fun _ ↦ psi1 P₀ π_b π_e))
    (hψ₂ : TendstoInMeasure P ψ₂_sup_hat atTop (fun _ ↦ psi2Sup fam π_b π_e))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ψ₁_hat n ω + ψ₂_sup_hat n ω + ε < psi P₀ π_e})
      atTop (𝓝 0) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 := (tendstoInMeasure_iff_measureReal_norm.mp hψ₁) (ε / 2) hε2
  have h2 := (tendstoInMeasure_iff_measureReal_norm.mp hψ₂) (ε / 2) hε2
  simp only [Real.norm_eq_abs] at h1 h2
  have hpsi : psi P₀ π_e = psi1 P₀ π_b π_e + psi2 P₀ π_b π_e :=
    psi_eq_psi1_add_psi2 hπ_meas hπ_nonneg hint
  have hsup : psi2 P₀ π_b π_e ≤ psi2Sup fam π_b π_e := by
    rw [psi2Sup_def]
    exact le_csSup hbdd ⟨P₀, hP₀, rfl⟩
  have hsub (n : ℕ) :
      {ω | ψ₁_hat n ω + ψ₂_sup_hat n ω + ε < psi P₀ π_e} ⊆
        {ω | ε / 2 ≤ |ψ₁_hat n ω - psi1 P₀ π_b π_e|} ∪
          {ω | ε / 2 ≤ |ψ₂_sup_hat n ω - psi2Sup fam π_b π_e|} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have ha1 := (abs_lt.mp hnot.1).1
    have ha2 := (abs_lt.mp hnot.2).1
    rw [mem_ofPred_eq, hpsi] at hω
    linarith
  have hle (n : ℕ) :
      P.real {ω | ψ₁_hat n ω + ψ₂_sup_hat n ω + ε < psi P₀ π_e} ≤
        P.real {ω | ε / 2 ≤ |ψ₁_hat n ω - psi1 P₀ π_b π_e|} +
          P.real {ω | ε / 2 ≤ |ψ₂_sup_hat n ω - psi2Sup fam π_b π_e|} :=
    (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)
  have hsum : Tendsto
      (fun n ↦ P.real {ω | ε / 2 ≤ |ψ₁_hat n ω - psi1 P₀ π_b π_e|} +
        P.real {ω | ε / 2 ≤ |ψ₂_sup_hat n ω - psi2Sup fam π_b π_e|})
      atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) hle

/-- Plug-in partial identification intervals $[\hat{\psi}_1 + \hat{\psi}_2^- - \epsilon,
\hat{\psi}_1 + \hat{\psi}_2^+ + \epsilon]$ asymptotically contain $\psi(P_0)$ with probability
tending to $1$ whenever $\hat{\psi}_1$, $\hat{\psi}_2^-$, and $\hat{\psi}_2^+$ converge in
measure to $\psi_1(P_0)$, $\psi_2^-$, and $\psi_2^+$ respectively (`P.real` formulation). -/
theorem interval_consistency {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {fam : Set (Measure (𝒳 × ℝ))} {P₀ : Measure (𝒳 × ℝ)} {π_b π_e : 𝒳 → ℝ}
    {ψ₁_hat ψ₂_inf_hat ψ₂_sup_hat : ℕ → Ω → ℝ}
    (hP₀ : P₀ ∈ fam)
    (hbdd_below : BddBelow ((fun Q ↦ psi2 Q π_b π_e) '' fam))
    (hbdd_above : BddAbove ((fun Q ↦ psi2 Q π_b π_e) '' fam))
    (hπ_meas : Measurable π_b) (hπ_nonneg : ∀ x, 0 ≤ π_b x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) P₀)
    (hψ₁ : TendstoInMeasure P ψ₁_hat atTop (fun _ ↦ psi1 P₀ π_b π_e))
    (hψ₂_inf : TendstoInMeasure P ψ₂_inf_hat atTop (fun _ ↦ psi2Inf fam π_b π_e))
    (hψ₂_sup : TendstoInMeasure P ψ₂_sup_hat atTop (fun _ ↦ psi2Sup fam π_b π_e))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω |
      ψ₁_hat n ω + ψ₂_inf_hat n ω - ε ≤ psi P₀ π_e ∧
        psi P₀ π_e ≤ ψ₁_hat n ω + ψ₂_sup_hat n ω + ε}) atTop (𝓝 1) := by
  have hlow := tendsto_measureReal_lower_violation_zero hP₀ hbdd_below hπ_meas hπ_nonneg hint
    hψ₁ hψ₂_inf hε
  have hupp := tendsto_measureReal_upper_violation_zero hP₀ hbdd_above hπ_meas hπ_nonneg hint
    hψ₁ hψ₂_sup hε
  have hlb (n : ℕ) :
      1 - P.real {ω | psi P₀ π_e < ψ₁_hat n ω + ψ₂_inf_hat n ω - ε} -
          P.real {ω | ψ₁_hat n ω + ψ₂_sup_hat n ω + ε < psi P₀ π_e} ≤
        P.real {ω | ψ₁_hat n ω + ψ₂_inf_hat n ω - ε ≤ psi P₀ π_e ∧
          psi P₀ π_e ≤ ψ₁_hat n ω + ψ₂_sup_hat n ω + ε} := by
    let S : Set Ω := {ω | ψ₁_hat n ω + ψ₂_inf_hat n ω - ε ≤ psi P₀ π_e ∧
      psi P₀ π_e ≤ ψ₁_hat n ω + ψ₂_sup_hat n ω + ε}
    let L : Set Ω := {ω | psi P₀ π_e < ψ₁_hat n ω + ψ₂_inf_hat n ω - ε}
    let U : Set Ω := {ω | ψ₁_hat n ω + ψ₂_sup_hat n ω + ε < psi P₀ π_e}
    have hcompl : Sᶜ = L ∪ U := by
      ext ω
      simp only [S, L, U, mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_le]
    have huniv : (1 : ℝ) ≤ P.real S + (P.real L + P.real U) := by
      calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
        _ = P.real (S ∪ Sᶜ) := by rw [Set.union_compl_self]
        _ ≤ P.real S + P.real Sᶜ := measureReal_union_le S Sᶜ
        _ = P.real S + P.real (L ∪ U) := by rw [hcompl]
        _ ≤ P.real S + (P.real L + P.real U) := add_le_add le_rfl (measureReal_union_le L U)
    linarith
  have hub (n : ℕ) :
      P.real {ω | ψ₁_hat n ω + ψ₂_inf_hat n ω - ε ≤ psi P₀ π_e ∧
        psi P₀ π_e ≤ ψ₁_hat n ω + ψ₂_sup_hat n ω + ε} ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := P) (Set.subset_univ _)
  have hlim_lb : Tendsto
      (fun n ↦ 1 - P.real {ω | psi P₀ π_e < ψ₁_hat n ω + ψ₂_inf_hat n ω - ε} -
        P.real {ω | ψ₁_hat n ω + ψ₂_sup_hat n ω + ε < psi P₀ π_e})
      atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hlow).sub hupp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lb tendsto_const_nhds hlb hub

/-- `ℝ≥0∞`-measure formulation of `interval_consistency`: the probability measure of the
coverage event converges to `(1 : ℝ≥0∞)`. -/
theorem interval_consistency_measure {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {fam : Set (Measure (𝒳 × ℝ))} {P₀ : Measure (𝒳 × ℝ)} {π_b π_e : 𝒳 → ℝ}
    {ψ₁_hat ψ₂_inf_hat ψ₂_sup_hat : ℕ → Ω → ℝ}
    (hP₀ : P₀ ∈ fam)
    (hbdd_below : BddBelow ((fun Q ↦ psi2 Q π_b π_e) '' fam))
    (hbdd_above : BddAbove ((fun Q ↦ psi2 Q π_b π_e) '' fam))
    (hπ_meas : Measurable π_b) (hπ_nonneg : ∀ x, 0 ≤ π_b x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) P₀)
    (hψ₁ : TendstoInMeasure P ψ₁_hat atTop (fun _ ↦ psi1 P₀ π_b π_e))
    (hψ₂_inf : TendstoInMeasure P ψ₂_inf_hat atTop (fun _ ↦ psi2Inf fam π_b π_e))
    (hψ₂_sup : TendstoInMeasure P ψ₂_sup_hat atTop (fun _ ↦ psi2Sup fam π_b π_e))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω |
      ψ₁_hat n ω + ψ₂_inf_hat n ω - ε ≤ psi P₀ π_e ∧
        psi P₀ π_e ≤ ψ₁_hat n ω + ψ₂_sup_hat n ω + ε}) atTop (𝓝 1) := by
  have hreal := interval_consistency hP₀ hbdd_below hbdd_above hπ_meas hπ_nonneg hint
    hψ₁ hψ₂_inf hψ₂_sup hε
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (P.real {ω |
      ψ₁_hat n ω + ψ₂_inf_hat n ω - ε ≤ psi P₀ π_e ∧
        psi P₀ π_e ≤ ψ₁_hat n ω + ψ₂_sup_hat n ω + ε})) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine hof.congr fun n ↦ ?_
  exact ENNReal.ofReal_toReal (measure_ne_top P _)

end IntervalConsistency

/-! ### IPW weak law consistency on `Measure.infinitePi` (Section 3) -/

section IPWConsistency

variable {𝒳 : Type*}

/-- Coordinate-process IPW estimator evaluated on the first `n` i.i.d. observations of a
sequence `ω : ℕ → 𝒳 × Bool × ℝ`. -/
noncomputable def ipwSeqEstimator (π_b π_e : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) : ℝ :=
  ipwEstimator π_b π_e (fun i : Fin n ↦ ω i)

/-- Definitional unfolding of `ipwSeqEstimator`. -/
theorem ipwSeqEstimator_def (π_b π_e : 𝒳 → ℝ) (n : ℕ) :
    ipwSeqEstimator π_b π_e n = fun ω ↦ ipwEstimator π_b π_e (fun i : Fin n ↦ ω i) := by rfl

/-- Pointwise evaluation of `ipwSeqEstimator`. -/
@[simp]
theorem ipwSeqEstimator_apply (π_b π_e : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) :
    ipwSeqEstimator π_b π_e n ω = ipwEstimator π_b π_e (fun i : Fin n ↦ ω i) := by rfl

/-- Expression of `ipwSeqEstimator` as a `Finset.range n` sample average divided by `n`. -/
theorem ipwSeqEstimator_eq_sum_range (π_b π_e : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) :
    ipwSeqEstimator π_b π_e n ω = (∑ i ∈ Finset.range n, ipwScore π_b π_e (ω i)) / n := by
  rw [ipwSeqEstimator_apply, ipwEstimator_def,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ipwScore π_b π_e (ω k)) n, mul_comm, div_eq_mul_inv]

/-- Integrability of `ipwScore π_b π_e` under the observed-data law `obsLaw π_b P`. -/
theorem integrable_ipwScore_obsLaw [MeasurableSpace 𝒳] {π_b π_e : 𝒳 → ℝ} {P : Measure (𝒳 × ℝ)}
    (hπb : Measurable π_b) (hπe : Measurable π_e) (hπ_nonneg : ∀ x, 0 ≤ π_b x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1 * overlapInd π_b z.1) P) :
    Integrable (ipwScore π_b π_e) (obsLaw π_b P) := by
  have hm₁ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, true, z.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hm₂ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, false, (0 : ℝ))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_const)
  have hf_ipw : Measurable (ipwScore π_b π_e) := by
    rw [ipwScore_def]
    exact (((measurable_snd.comp measurable_snd).mul measurable_trtInd).mul
      ((hπe.div hπb).comp measurable_fst)).mul
      ((measurable_overlapInd hπb).comp measurable_fst)
  have hf₁' : Measurable (fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (π_b w.1)) :=
    ENNReal.measurable_ofReal.comp (hπb.comp measurable_fst)
  have hμ₁_int : Integrable (ipwScore π_b π_e)
      ((P.map fun z ↦ (z.1, true, z.2)).withDensity fun w ↦ ENNReal.ofReal (π_b w.1)) := by
    rw [integrable_withDensity_iff_integrable_smul' hf₁'
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_map_measure ?_ hm₁.aemeasurable).mpr ?_
    · refine ((ENNReal.measurable_ofReal.comp (hπb.comp measurable_fst)).ennreal_toReal.smul
        hf_ipw).aestronglyMeasurable
    · refine hint.congr (Eventually.of_forall fun z ↦ ?_)
      simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (hπ_nonneg z.1),
        ipwScore_apply, trtInd_true, mul_one]
      classical
      by_cases hpos : 0 < π_b z.1
      · simp only [overlapInd_of_pos hpos, mul_one]
        field_simp [hpos.ne']
      · have hz0 : π_b z.1 = 0 := le_antisymm (not_lt.mp hpos) (hπ_nonneg z.1)
        simp [hz0]
  have hzero_ae : ∀ᵐ w ∂(P.map fun z ↦ (z.1, false, (0 : ℝ))), ipwScore π_b π_e w = 0 := by
    rw [ae_map_iff hm₂.aemeasurable (measurableSet_eq_fun hf_ipw measurable_const)]
    exact Eventually.of_forall fun z ↦ by simp [ipwScore_apply]
  have hzero_wd : ipwScore π_b π_e =ᵐ[(P.map fun z ↦ (z.1, false, (0 : ℝ))).withDensity
      fun w ↦ ENNReal.ofReal (1 - π_b w.1)] 0 :=
    (withDensity_absolutelyContinuous _ _).ae_eq hzero_ae
  have hμ₂_int : Integrable (ipwScore π_b π_e)
      ((P.map fun z ↦ (z.1, false, (0 : ℝ))).withDensity
        fun w ↦ ENNReal.ofReal (1 - π_b w.1)) :=
    (integrable_zero _ _ _).congr hzero_wd.symm
  rw [obsLaw_def]
  exact hμ₁_int.add_measure hμ₂_int

/-- Helper deriving `Integrable (fun z ↦ z.2 * π_e z.1 * overlapInd π_b z.1) P` from
integrability of `z.2 * π_e z.1`. -/
theorem integrable_mul_overlapInd [MeasurableSpace 𝒳] {π_b π_e : 𝒳 → ℝ} {P : Measure (𝒳 × ℝ)}
    (hπb : Measurable π_b) (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) P) :
    Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1 * overlapInd π_b z.1) P := by
  refine (hint.bdd_mul (c := (1 : ℝ))
    ((measurable_overlapInd hπb).comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)).congr (Eventually.of_forall fun z ↦ by
      simp only [Function.comp_apply, mul_comm])
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (overlapInd_nonneg π_b z.1)]
  exact overlapInd_le_one π_b z.1

/-- Weak law consistency of the sample IPW estimator `ipwSeqEstimator π_b π_e` for
$\psi_1(P_0)$ under the infinite i.i.d. observed-data law `Measure.infinitePi`. -/
theorem ipwSeqEstimator_tendstoInMeasure [MeasurableSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₀] {π_b π_e : 𝒳 → ℝ} (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1 * overlapInd π_b z.1) P₀) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      (ipwSeqEstimator π_b π_e) atTop (fun _ ↦ psi1 P₀ π_b π_e) := by
  have hπ_nonneg : ∀ x, 0 ≤ π_b x := fun x ↦ (hπ_Icc x).1
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  let μ : Measure (𝒳 × Bool × ℝ) := obsLaw π_b P₀
  let P_inf : Measure (ℕ → 𝒳 × Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → 𝒳 × Bool × ℝ) → ℝ := fun i ω ↦ ipwScore π_b π_e (ω i)
  have hf_ipw : Measurable (ipwScore π_b π_e) := by
    rw [ipwScore_def]
    exact (((measurable_snd.comp measurable_snd).mul measurable_trtInd).mul
      ((hπe.div hπb).comp measurable_fst)).mul
      ((measurable_overlapInd hπb).comp measurable_fst)
  have hi_eval : iIndepFun (fun i (ω : ℕ → 𝒳 × Bool × ℝ) ↦ ω i) P_inf :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P_inf :=
    fun i j hij ↦ (hi_eval.indepFun hij).comp hf_ipw hf_ipw
  have hident : ∀ n, IdentDistrib (X n) (X 0) P_inf P_inf :=
    fun n ↦ (Measure.identDistrib_eval_infinitePi μ n 0).comp hf_ipw
  have hmap0 : P_inf.map (fun ω : ℕ → 𝒳 × Bool × ℝ ↦ ω 0) = μ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
  have hint_μ : Integrable (ipwScore π_b π_e) μ :=
    integrable_ipwScore_obsLaw hπb hπe hπ_nonneg hint
  have hint0 : Integrable (X 0) P_inf := by
    refine (integrable_map_measure hf_ipw.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp ?_
    rwa [hmap0]
  have heq_mean : ∫ ω, X 0 ω ∂P_inf = psi1 P₀ π_b π_e := by
    have h1 : ∫ ω, X 0 ω ∂P_inf = ∫ w, ipwScore π_b π_e w ∂(P_inf.map fun ω ↦ ω 0) :=
      (integral_map (measurable_pi_apply 0).aemeasurable hf_ipw.aestronglyMeasurable).symm
    rw [h1, hmap0]
    exact integral_ipwScore_obsLaw_eq_psi1 hπb hπe hπ_nonneg hint
  have hwlln := tendsto_average_in_prob_of_integrable hind hident hint0
  rw [heq_mean] at hwlln
  refine (tendstoInMeasure_const_iff_measureReal_abs_lt _ _).mpr ?_
  intro ε hε
  refine (hwlln ε hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [X, ipwSeqEstimator_eq_sum_range]

end IPWConsistency

/-! ### Bounded-outcome Manski bounds (Section 3.1) -/

section ManskiBounds

variable {𝒳 : Type*}

/-- Sample Manski lower bound estimator
$\hat{\psi}_2^- = \frac{\ell}{n} \sum_{i=1}^n \pi_e(X_i) \mathbf{1}\{\pi_b(X_i) = 0\}$
(\eqref{eq:manski_inf}). -/
noncomputable def manskiLowerEst {n : ℕ} (l : ℝ) (π_e π_b : 𝒳 → ℝ) (X : Fin n → 𝒳) : ℝ :=
  l * (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * noOverlapInd π_b (X i)

/-- Definitional unfolding of `manskiLowerEst`. -/
theorem manskiLowerEst_def {n : ℕ} (l : ℝ) (π_e π_b : 𝒳 → ℝ) :
    manskiLowerEst (n := n) l π_e π_b =
      fun X ↦ l * (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * noOverlapInd π_b (X i) := by rfl

/-- Pointwise evaluation of `manskiLowerEst`. -/
@[simp]
theorem manskiLowerEst_apply {n : ℕ} (l : ℝ) (π_e π_b : 𝒳 → ℝ) (X : Fin n → 𝒳) :
    manskiLowerEst l π_e π_b X =
      l * (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * noOverlapInd π_b (X i) := by rfl

/-- Sample Manski upper bound estimator
$\hat{\psi}_2^+ = \frac{u}{n} \sum_{i=1}^n \pi_e(X_i) \mathbf{1}\{\pi_b(X_i) = 0\}$. -/
noncomputable def manskiUpperEst {n : ℕ} (u : ℝ) (π_e π_b : 𝒳 → ℝ) (X : Fin n → 𝒳) : ℝ :=
  u * (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * noOverlapInd π_b (X i)

/-- Definitional unfolding of `manskiUpperEst`. -/
theorem manskiUpperEst_def {n : ℕ} (u : ℝ) (π_e π_b : 𝒳 → ℝ) :
    manskiUpperEst (n := n) u π_e π_b =
      fun X ↦ u * (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * noOverlapInd π_b (X i) := by rfl

/-- Pointwise evaluation of `manskiUpperEst`. -/
@[simp]
theorem manskiUpperEst_apply {n : ℕ} (u : ℝ) (π_e π_b : 𝒳 → ℝ) (X : Fin n → 𝒳) :
    manskiUpperEst u π_e π_b X =
      u * (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * noOverlapInd π_b (X i) := by rfl

/-- Coordinate-process Manski lower estimator on the first `n` observations of
`ω : ℕ → 𝒳 × Bool × ℝ`. -/
noncomputable def manskiSeqLowerEst (l : ℝ) (π_e π_b : 𝒳 → ℝ) (n : ℕ)
    (ω : ℕ → 𝒳 × Bool × ℝ) : ℝ :=
  manskiLowerEst l π_e π_b (fun i : Fin n ↦ (ω i).1)

/-- Definitional unfolding of `manskiSeqLowerEst`. -/
theorem manskiSeqLowerEst_def (l : ℝ) (π_e π_b : 𝒳 → ℝ) (n : ℕ) :
    manskiSeqLowerEst l π_e π_b n =
      fun ω ↦ manskiLowerEst l π_e π_b (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Pointwise evaluation of `manskiSeqLowerEst`. -/
@[simp]
theorem manskiSeqLowerEst_apply (l : ℝ) (π_e π_b : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) :
    manskiSeqLowerEst l π_e π_b n ω = manskiLowerEst l π_e π_b (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Expression of `manskiSeqLowerEst` as a `Finset.range n` sample average divided by `n`. -/
theorem manskiSeqLowerEst_eq_sum_range (l : ℝ) (π_e π_b : 𝒳 → ℝ) (n : ℕ)
    (ω : ℕ → 𝒳 × Bool × ℝ) :
    manskiSeqLowerEst l π_e π_b n ω =
      (∑ i ∈ Finset.range n, l * π_e (ω i).1 * noOverlapInd π_b (ω i).1) / n := by
  rw [manskiSeqLowerEst_apply, manskiLowerEst_apply,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ π_e (ω k).1 * noOverlapInd π_b (ω k).1) n,
    div_eq_mul_inv, mul_assoc, mul_comm (n : ℝ)⁻¹, ← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm

/-- Coordinate-process Manski upper estimator on the first `n` observations of
`ω : ℕ → 𝒳 × Bool × ℝ`. -/
noncomputable def manskiSeqUpperEst (u : ℝ) (π_e π_b : 𝒳 → ℝ) (n : ℕ)
    (ω : ℕ → 𝒳 × Bool × ℝ) : ℝ :=
  manskiUpperEst u π_e π_b (fun i : Fin n ↦ (ω i).1)

/-- Definitional unfolding of `manskiSeqUpperEst`. -/
theorem manskiSeqUpperEst_def (u : ℝ) (π_e π_b : 𝒳 → ℝ) (n : ℕ) :
    manskiSeqUpperEst u π_e π_b n =
      fun ω ↦ manskiUpperEst u π_e π_b (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Pointwise evaluation of `manskiSeqUpperEst`. -/
@[simp]
theorem manskiSeqUpperEst_apply (u : ℝ) (π_e π_b : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) :
    manskiSeqUpperEst u π_e π_b n ω = manskiUpperEst u π_e π_b (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Expression of `manskiSeqUpperEst` as a `Finset.range n` sample average divided by `n`. -/
theorem manskiSeqUpperEst_eq_sum_range (u : ℝ) (π_e π_b : 𝒳 → ℝ) (n : ℕ)
    (ω : ℕ → 𝒳 × Bool × ℝ) :
    manskiSeqUpperEst u π_e π_b n ω =
      (∑ i ∈ Finset.range n, u * π_e (ω i).1 * noOverlapInd π_b (ω i).1) / n := by
  rw [manskiSeqUpperEst_apply, manskiUpperEst_apply,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ π_e (ω k).1 * noOverlapInd π_b (ω k).1) n,
    div_eq_mul_inv, mul_assoc, mul_comm (n : ℝ)⁻¹, ← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm

/-- The covariate marginal of `obsLaw π_b P` equals the covariate marginal `P.map Prod.fst`
whenever `π_b` is measurable and takes values in `[0, 1]`. -/
theorem obsLaw_map_fst [MeasurableSpace 𝒳] {π_b : 𝒳 → ℝ} {P : Measure (𝒳 × ℝ)}
    (hπb : Measurable π_b) (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) :
    (obsLaw π_b P).map Prod.fst = P.map Prod.fst := by
  ext s hs
  have hm₁ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, true, z.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hm₂ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, false, (0 : ℝ))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_const)
  have hf₁ : Measurable (fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (π_b w.1)) :=
    ENNReal.measurable_ofReal.comp (hπb.comp measurable_fst)
  have hf₂ : Measurable (fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (1 - π_b w.1)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (hπb.comp measurable_fst))
  have hpre : MeasurableSet (Prod.fst ⁻¹' s : Set (𝒳 × Bool × ℝ)) := hs.preimage measurable_fst
  rw [Measure.map_apply measurable_fst hs, obsLaw_def, add_apply,
    withDensity_apply _ hpre, withDensity_apply _ hpre,
    ← lintegral_indicator hpre, ← lintegral_indicator hpre,
    lintegral_map (hf₁.indicator hpre) hm₁, lintegral_map (hf₂.indicator hpre) hm₂]
  have hf₁_ind : Measurable
      (fun z : 𝒳 × ℝ ↦ (Prod.fst ⁻¹' s : Set (𝒳 × Bool × ℝ)).indicator
        (fun w ↦ ENNReal.ofReal (π_b w.1)) (z.1, true, z.2)) :=
    (hf₁.indicator hpre).comp hm₁
  change (∫⁻ z : 𝒳 × ℝ, (Prod.fst ⁻¹' s : Set (𝒳 × Bool × ℝ)).indicator
      (fun w ↦ ENNReal.ofReal (π_b w.1)) (z.1, true, z.2) ∂P) +
    (∫⁻ z : 𝒳 × ℝ, (Prod.fst ⁻¹' s : Set (𝒳 × Bool × ℝ)).indicator
      (fun w ↦ ENNReal.ofReal (1 - π_b w.1)) (z.1, false, (0 : ℝ)) ∂P) =
      (P.map Prod.fst) s
  rw [← lintegral_add_left hf₁_ind, Measure.map_apply measurable_fst hs]
  have hsum : (fun z : 𝒳 × ℝ ↦
      (Prod.fst ⁻¹' s : Set (𝒳 × Bool × ℝ)).indicator
        (fun w ↦ ENNReal.ofReal (π_b w.1)) (z.1, true, z.2) +
      (Prod.fst ⁻¹' s : Set (𝒳 × Bool × ℝ)).indicator
        (fun w ↦ ENNReal.ofReal (1 - π_b w.1)) (z.1, false, (0 : ℝ))) =
      (Prod.fst ⁻¹' s : Set (𝒳 × ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext z
    by_cases hz : z.1 ∈ s
    · have hm1 : (z.1, true, z.2) ∈ (Prod.fst ⁻¹' s : Set (𝒳 × Bool × ℝ)) := hz
      have hm2 : (z.1, false, (0 : ℝ)) ∈ (Prod.fst ⁻¹' s : Set (𝒳 × Bool × ℝ)) := hz
      have hmz : z ∈ (Prod.fst ⁻¹' s : Set (𝒳 × ℝ)) := hz
      simp only [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hmz]
      rw [← ENNReal.ofReal_add (hπ_Icc z.1).1 (sub_nonneg.mpr (hπ_Icc z.1).2),
        add_sub_cancel, ENNReal.ofReal_one]
    · have hm1 : (z.1, true, z.2) ∉ (Prod.fst ⁻¹' s : Set (𝒳 × Bool × ℝ)) := hz
      have hm2 : (z.1, false, (0 : ℝ)) ∉ (Prod.fst ⁻¹' s : Set (𝒳 × Bool × ℝ)) := hz
      have hmz : z ∉ (Prod.fst ⁻¹' s : Set (𝒳 × ℝ)) := hz
      simp only [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2,
        Set.indicator_of_notMem hmz, add_zero]
  rw [hsum, lintegral_indicator (hs.preimage measurable_fst), lintegral_one,
    Measure.restrict_apply_univ]

private noncomputable def manskiWitnessMeasure [MeasurableSpace 𝒳] (π_b : 𝒳 → ℝ)
    (P₀ : Measure (𝒳 × ℝ)) (c : ℝ) : Measure (𝒳 × ℝ) :=
  P₀.restrict (overlapSet π_b ×ˢ Set.univ) +
    ((P₀.map Prod.fst).restrict (noOverlapSet π_b)).map (fun x ↦ (x, c))

private lemma isProbabilityMeasure_manskiWitnessMeasure [MeasurableSpace 𝒳]
    {π_b : 𝒳 → ℝ} {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀]
    (hπb : Measurable π_b) (hπ_nonneg : ∀ x, 0 ≤ π_b x) (c : ℝ) :
    IsProbabilityMeasure (manskiWitnessMeasure π_b P₀ c) := by
  refine ⟨?_⟩
  have hov : MeasurableSet (overlapSet π_b ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_overlapSet hπb).prod MeasurableSet.univ
  have hm : Measurable (fun x : 𝒳 ↦ (x, c)) := measurable_id.prodMk measurable_const
  have hpre : Prod.fst ⁻¹' noOverlapSet π_b = (overlapSet π_b ×ˢ (Set.univ : Set ℝ))ᶜ := by
    ext z
    simp only [mem_preimage, mem_noOverlapSet_iff, mem_compl_iff, mem_prod, mem_overlapSet_iff,
      mem_univ, and_true, not_lt]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (hπ_nonneg z.1)⟩
  rw [manskiWitnessMeasure, add_apply, Measure.restrict_apply_univ,
    Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
    Measure.map_apply measurable_fst (measurableSet_noOverlapSet hπb), hpre,
    measure_add_measure_compl hov, measure_univ]

private lemma isConsistentWith_manskiWitnessMeasure [MeasurableSpace 𝒳]
    {π_b : 𝒳 → ℝ} {P₀ : Measure (𝒳 × ℝ)} (hπb : Measurable π_b) (c : ℝ) :
    IsConsistentWith π_b (manskiWitnessMeasure π_b P₀ c) P₀ := by
  have hm : Measurable (fun x : 𝒳 ↦ (x, c)) := measurable_id.prodMk measurable_const
  have hov : MeasurableSet (overlapSet π_b ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_overlapSet hπb).prod MeasurableSet.univ
  rw [isConsistentWith_iff]
  refine ⟨?_, ?_⟩
  · rw [manskiWitnessMeasure, Measure.restrict_add,
      Measure.restrict_restrict_of_subset Subset.rfl]
    have hzero : (((P₀.map Prod.fst).restrict (noOverlapSet π_b)).map (fun x ↦ (x, c))).restrict
        (overlapSet π_b ×ˢ (Set.univ : Set ℝ)) = 0 := by
      rw [Measure.restrict_eq_zero, Measure.map_apply hm hov]
      have hpre : (fun x : 𝒳 ↦ (x, c)) ⁻¹' (overlapSet π_b ×ˢ (Set.univ : Set ℝ)) =
          overlapSet π_b := by ext x; simp
      rw [hpre, Measure.restrict_apply (measurableSet_overlapSet hπb)]
      have hinter : overlapSet π_b ∩ noOverlapSet π_b = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_overlapSet_iff, mem_noOverlapSet_iff, mem_empty_iff_false,
          iff_false, not_and]
        exact fun hpos ↦ ne_of_gt hpos
      rw [hinter, measure_empty]
    rw [hzero, add_zero]
  · rw [manskiWitnessMeasure, Measure.map_add _ _ measurable_fst,
      Measure.map_map measurable_fst hm]
    have hcomp : Prod.fst ∘ (fun x : 𝒳 ↦ (x, c)) = id := rfl
    rw [hcomp, Measure.map_id, Measure.restrict_add,
      Measure.restrict_restrict_of_subset Subset.rfl]
    have hzero : ((P₀.restrict (overlapSet π_b ×ˢ (Set.univ : Set ℝ))).map Prod.fst).restrict
        (noOverlapSet π_b) = 0 := by
      rw [Measure.restrict_eq_zero,
        Measure.map_apply measurable_fst (measurableSet_noOverlapSet hπb),
        Measure.restrict_apply ((measurableSet_noOverlapSet hπb).preimage measurable_fst)]
      have hinter : Prod.fst ⁻¹' noOverlapSet π_b ∩ (overlapSet π_b ×ˢ (Set.univ : Set ℝ)) = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_noOverlapSet_iff, mem_prod,
          mem_overlapSet_iff, mem_univ, and_true, mem_empty_iff_false, iff_false, not_and]
        intro h0 hpos
        exact hpos.ne' h0
      rw [hinter, measure_empty]
    rw [hzero, zero_add]

private lemma ae_snd_mem_Icc_manskiWitnessMeasure [MeasurableSpace 𝒳]
    {π_b : 𝒳 → ℝ} {P₀ : Measure (𝒳 × ℝ)} {l u c : ℝ}
    (hP₀_ae : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc l u) (hc : c ∈ Set.Icc l u) :
    ∀ᵐ z ∂manskiWitnessMeasure π_b P₀ c, z.2 ∈ Set.Icc l u := by
  rw [manskiWitnessMeasure, ae_add_measure_iff]
  refine ⟨ae_restrict_of_ae hP₀_ae, ?_⟩
  have hm : Measurable (fun x : 𝒳 ↦ (x, c)) := measurable_id.prodMk measurable_const
  have hs : MeasurableSet {z : 𝒳 × ℝ | z.2 ∈ Set.Icc l u} :=
    measurableSet_Icc.preimage measurable_snd
  rw [ae_map_iff hm.aemeasurable hs]
  exact Eventually.of_forall fun _ ↦ hc

private lemma psi2_manskiWitnessMeasure [MeasurableSpace 𝒳] {π_b π_e : 𝒳 → ℝ}
    {P₀ : Measure (𝒳 × ℝ)} (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) (c : ℝ) :
    psi2 (manskiWitnessMeasure π_b P₀ c) π_b π_e =
      ∫ z : 𝒳 × ℝ, c * π_e z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  let f : 𝒳 × ℝ → ℝ := fun z ↦ z.2 * π_e z.1 * noOverlapInd π_b z.1
  let μ₁ := P₀.restrict (overlapSet π_b ×ˢ (Set.univ : Set ℝ))
  let μ₂ := ((P₀.map Prod.fst).restrict (noOverlapSet π_b)).map (fun x ↦ (x, c))
  have hf_meas : Measurable f :=
    (measurable_snd.mul (hπe.comp measurable_fst)).mul ((measurable_noOverlapInd hπb).comp
      measurable_fst)
  have hm : Measurable (fun x : 𝒳 ↦ (x, c)) := measurable_id.prodMk measurable_const
  have hov_prod : MeasurableSet (overlapSet π_b ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_overlapSet hπb).prod MeasurableSet.univ
  have h1_zero : f =ᵐ[μ₁] 0 := by
    have hae : ∀ᵐ z ∂μ₁, z ∈ overlapSet π_b ×ˢ (Set.univ : Set ℝ) := ae_restrict_mem hov_prod
    filter_upwards [hae] with z hz
    simp only [f, Pi.zero_apply]
    have hpos : 0 < π_b z.1 := mem_overlapSet_iff.mp hz.1
    rw [noOverlapInd_of_ne_zero hpos.ne', mul_zero]
  have h1_int : Integrable f μ₁ := (integrable_zero _ _ _).congr h1_zero.symm
  have h1_val : ∫ z, f z ∂μ₁ = 0 := integral_eq_zero_of_ae h1_zero
  have hint_fst : Integrable (fun x ↦ π_e x * noOverlapInd π_b x) (P₀.map Prod.fst) :=
    (integrable_map_measure ((hπe.mul (measurable_noOverlapInd hπb)).aestronglyMeasurable)
      measurable_fst.aemeasurable).mpr hint
  have hint_c : Integrable (fun x ↦ c * π_e x * noOverlapInd π_b x) (P₀.map Prod.fst) := by
    simpa only [mul_assoc] using hint_fst.const_mul c
  have h2_int : Integrable f μ₂ := by
    rw [integrable_map_measure hf_meas.aestronglyMeasurable hm.aemeasurable]
    exact hint_c.integrableOn
  rw [psi2_def, manskiWitnessMeasure]
  change ∫ z, f z ∂(μ₁ + μ₂) = _
  rw [integral_add_measure h1_int h2_int, h1_val, zero_add,
    integral_map hm.aemeasurable hf_meas.aestronglyMeasurable]
  have hzero_off : ∀ x ∉ noOverlapSet π_b, c * π_e x * noOverlapInd π_b x = 0 := by
    intro x hx
    rw [mem_noOverlapSet_iff] at hx
    simp [noOverlapInd_of_ne_zero hx]
  have hf_comp : (fun x : 𝒳 ↦ f (x, c)) = fun x ↦ c * π_e x * noOverlapInd π_b x := rfl
  have hg_x : Measurable (fun x : 𝒳 ↦ c * π_e x * noOverlapInd π_b x) :=
    (measurable_const.mul hπe).mul (measurable_noOverlapInd hπb)
  rw [hf_comp, setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off,
    ← integral_comp_fst_eq hg_x]

private lemma integrable_noOverlap_of_consistent [MeasurableSpace 𝒳] {π_b π_e : 𝒳 → ℝ}
    {Q P₀ : Measure (𝒳 × ℝ)} (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_nonneg : ∀ x, 0 ≤ π_b x) (hcons : IsConsistentWith π_b Q P₀)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) :
    Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) Q := by
  have hg_meas : Measurable (fun x : 𝒳 ↦ π_e x * noOverlapInd π_b x) :=
    hπe.mul (measurable_noOverlapInd hπb)
  have hint_fst : Integrable (fun x ↦ π_e x * noOverlapInd π_b x) (P₀.map Prod.fst) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable measurable_fst.aemeasurable).mpr hint
  rw [← hcons.map_fst_eq hπb hπ_nonneg] at hint_fst
  exact (integrable_map_measure hg_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp
    hint_fst

private lemma psi2_ge_of_mem_boundedFamily [MeasurableSpace 𝒳] {π_b π_e : 𝒳 → ℝ}
    {P₀ Q : Measure (𝒳 × ℝ)} {l u : ℝ}
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀)
    (hQ : Q ∈ boundedFamily π_b P₀ l u) :
    ∫ z : 𝒳 × ℝ, l * π_e z.1 * noOverlapInd π_b z.1 ∂P₀ ≤ psi2 Q π_b π_e := by
  rw [mem_boundedFamily_iff] at hQ
  rcases hQ with ⟨_, hcons, hIcc⟩
  have hint_Q : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) Q :=
    integrable_noOverlap_of_consistent hπb hπe hπ_nonneg hcons hint
  have hint_lQ : Integrable (fun z : 𝒳 × ℝ ↦ l * π_e z.1 * noOverlapInd π_b z.1) Q := by
    simpa only [mul_assoc] using hint_Q.const_mul l
  have hint_zQ : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1 * noOverlapInd π_b z.1) Q := by
    have hbdd : ∀ᵐ z ∂Q, ‖z.2‖ ≤ max |l| |u| := by
      filter_upwards [hIcc] with z hz
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le l, le_max_left |l| |u|, hz.1],
        hz.2.trans ((le_abs_self u).trans (le_max_right _ _))⟩
    simpa only [mul_assoc] using hint_Q.bdd_mul measurable_snd.aestronglyMeasurable hbdd
  have h_ae_le : ∀ᵐ z ∂Q,
      l * π_e z.1 * noOverlapInd π_b z.1 ≤ z.2 * π_e z.1 * noOverlapInd π_b z.1 := by
    filter_upwards [hIcc] with z hz
    have hnonneg : 0 ≤ π_e z.1 * noOverlapInd π_b z.1 :=
      mul_nonneg (hπe_nonneg z.1) (noOverlapInd_nonneg π_b z.1)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hz.1 hnonneg
  have hg_meas : Measurable (fun x : 𝒳 ↦ l * π_e x * noOverlapInd π_b x) :=
    (measurable_const.mul hπe).mul (measurable_noOverlapInd hπb)
  have heq : ∫ z : 𝒳 × ℝ, l * π_e z.1 * noOverlapInd π_b z.1 ∂P₀ =
      ∫ z : 𝒳 × ℝ, l * π_e z.1 * noOverlapInd π_b z.1 ∂Q := by
    rw [integral_comp_fst_eq hg_meas, ← hcons.map_fst_eq hπb hπ_nonneg,
      ← integral_comp_fst_eq hg_meas]
  rw [heq, psi2_def]
  exact integral_mono_ae hint_lQ hint_zQ h_ae_le

private lemma psi2_le_of_mem_boundedFamily [MeasurableSpace 𝒳] {π_b π_e : 𝒳 → ℝ}
    {P₀ Q : Measure (𝒳 × ℝ)} {l u : ℝ}
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀)
    (hQ : Q ∈ boundedFamily π_b P₀ l u) :
    psi2 Q π_b π_e ≤ ∫ z : 𝒳 × ℝ, u * π_e z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  rw [mem_boundedFamily_iff] at hQ
  rcases hQ with ⟨_, hcons, hIcc⟩
  have hint_Q : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) Q :=
    integrable_noOverlap_of_consistent hπb hπe hπ_nonneg hcons hint
  have hint_uQ : Integrable (fun z : 𝒳 × ℝ ↦ u * π_e z.1 * noOverlapInd π_b z.1) Q := by
    simpa only [mul_assoc] using hint_Q.const_mul u
  have hint_zQ : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1 * noOverlapInd π_b z.1) Q := by
    have hbdd : ∀ᵐ z ∂Q, ‖z.2‖ ≤ max |l| |u| := by
      filter_upwards [hIcc] with z hz
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le l, le_max_left |l| |u|, hz.1],
        hz.2.trans ((le_abs_self u).trans (le_max_right _ _))⟩
    simpa only [mul_assoc] using hint_Q.bdd_mul measurable_snd.aestronglyMeasurable hbdd
  have h_ae_le : ∀ᵐ z ∂Q,
      z.2 * π_e z.1 * noOverlapInd π_b z.1 ≤ u * π_e z.1 * noOverlapInd π_b z.1 := by
    filter_upwards [hIcc] with z hz
    have hnonneg : 0 ≤ π_e z.1 * noOverlapInd π_b z.1 :=
      mul_nonneg (hπe_nonneg z.1) (noOverlapInd_nonneg π_b z.1)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hz.2 hnonneg
  have hg_meas : Measurable (fun x : 𝒳 ↦ u * π_e x * noOverlapInd π_b x) :=
    (measurable_const.mul hπe).mul (measurable_noOverlapInd hπb)
  have heq : ∫ z : 𝒳 × ℝ, u * π_e z.1 * noOverlapInd π_b z.1 ∂P₀ =
      ∫ z : 𝒳 × ℝ, u * π_e z.1 * noOverlapInd π_b z.1 ∂Q := by
    rw [integral_comp_fst_eq hg_meas, ← hcons.map_fst_eq hπb hπ_nonneg,
      ← integral_comp_fst_eq hg_meas]
  rw [heq, psi2_def]
  exact integral_mono_ae hint_zQ hint_uQ h_ae_le

/-- Lower boundedness of `psi2` over the bounded-outcome family `boundedFamily π_b P₀ l u`. -/
theorem bddBelow_psi2_boundedFamily [MeasurableSpace 𝒳] {π_b π_e : 𝒳 → ℝ}
    {P₀ : Measure (𝒳 × ℝ)} {l u : ℝ}
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) :
    BddBelow ((fun Q ↦ psi2 Q π_b π_e) '' boundedFamily π_b P₀ l u) := by
  refine ⟨∫ z : 𝒳 × ℝ, l * π_e z.1 * noOverlapInd π_b z.1 ∂P₀, ?_⟩
  rintro y ⟨Q, hQ, rfl⟩
  exact psi2_ge_of_mem_boundedFamily hπb hπe hπ_nonneg hπe_nonneg hint hQ

/-- Upper boundedness of `psi2` over the bounded-outcome family `boundedFamily π_b P₀ l u`. -/
theorem bddAbove_psi2_boundedFamily [MeasurableSpace 𝒳] {π_b π_e : 𝒳 → ℝ}
    {P₀ : Measure (𝒳 × ℝ)} {l u : ℝ}
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) :
    BddAbove ((fun Q ↦ psi2 Q π_b π_e) '' boundedFamily π_b P₀ l u) := by
  refine ⟨∫ z : 𝒳 × ℝ, u * π_e z.1 * noOverlapInd π_b z.1 ∂P₀, ?_⟩
  rintro y ⟨Q, hQ, rfl⟩
  exact psi2_le_of_mem_boundedFamily hπb hπe hπ_nonneg hπe_nonneg hint hQ

/-- Exact population lower Manski bound for the bounded-outcome class
$\mathcal{P}_{\ell, u}^{\mathrm{bdd}}$:
$\psi_2^- = \mathbb{E}_{P_0}[\ell \pi_e(X) \mathbf{1}\{\pi_b(X) = 0\}]$
(\eqref{eq:bdd_fam}, \eqref{eq:manski_inf}). -/
theorem psi2Inf_boundedFamily_eq [MeasurableSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₀] {π_b π_e : 𝒳 → ℝ} {l u : ℝ}
    (hP₀ : P₀ ∈ boundedFamily π_b P₀ l u)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) :
    psi2Inf (boundedFamily π_b P₀ l u) π_b π_e =
      ∫ z : 𝒳 × ℝ, l * π_e z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  have hP₀_ae : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc l u := (mem_boundedFamily_iff.mp hP₀).2.2
  have hlu : l ≤ u := by
    rcases hP₀_ae.exists with ⟨z, hz⟩
    exact hz.1.trans hz.2
  let Q_low := manskiWitnessMeasure π_b P₀ l
  have hQ_mem : Q_low ∈ boundedFamily π_b P₀ l u := by
    rw [mem_boundedFamily_iff]
    exact ⟨isProbabilityMeasure_manskiWitnessMeasure hπb hπ_nonneg l,
      isConsistentWith_manskiWitnessMeasure hπb l,
      ae_snd_mem_Icc_manskiWitnessMeasure hP₀_ae ⟨le_rfl, hlu⟩⟩
  have hQ_val : psi2 Q_low π_b π_e =
      ∫ z : 𝒳 × ℝ, l * π_e z.1 * noOverlapInd π_b z.1 ∂P₀ :=
    psi2_manskiWitnessMeasure hπb hπe hint l
  have hbdd : BddBelow ((fun Q ↦ psi2 Q π_b π_e) '' boundedFamily π_b P₀ l u) :=
    bddBelow_psi2_boundedFamily hπb hπe hπ_nonneg hπe_nonneg hint
  rw [psi2Inf_def]
  refine le_antisymm ?_ ?_
  · rw [← hQ_val]
    exact csInf_le hbdd ⟨Q_low, hQ_mem, rfl⟩
  · refine le_csInf ⟨psi2 Q_low π_b π_e, Q_low, hQ_mem, rfl⟩ ?_
    rintro y ⟨Q, hQ, rfl⟩
    exact psi2_ge_of_mem_boundedFamily hπb hπe hπ_nonneg hπe_nonneg hint hQ

/-- Exact population upper Manski bound for the bounded-outcome class
$\mathcal{P}_{\ell, u}^{\mathrm{bdd}}$:
$\psi_2^+ = \mathbb{E}_{P_0}[u \pi_e(X) \mathbf{1}\{\pi_b(X) = 0\}]$ (\eqref{eq:bdd_fam}). -/
theorem psi2Sup_boundedFamily_eq [MeasurableSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₀] {π_b π_e : 𝒳 → ℝ} {l u : ℝ}
    (hP₀ : P₀ ∈ boundedFamily π_b P₀ l u)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) :
    psi2Sup (boundedFamily π_b P₀ l u) π_b π_e =
      ∫ z : 𝒳 × ℝ, u * π_e z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  have hP₀_ae : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc l u := (mem_boundedFamily_iff.mp hP₀).2.2
  have hlu : l ≤ u := by
    rcases hP₀_ae.exists with ⟨z, hz⟩
    exact hz.1.trans hz.2
  let Q_high := manskiWitnessMeasure π_b P₀ u
  have hQ_mem : Q_high ∈ boundedFamily π_b P₀ l u := by
    rw [mem_boundedFamily_iff]
    exact ⟨isProbabilityMeasure_manskiWitnessMeasure hπb hπ_nonneg u,
      isConsistentWith_manskiWitnessMeasure hπb u,
      ae_snd_mem_Icc_manskiWitnessMeasure hP₀_ae ⟨hlu, le_rfl⟩⟩
  have hQ_val : psi2 Q_high π_b π_e =
      ∫ z : 𝒳 × ℝ, u * π_e z.1 * noOverlapInd π_b z.1 ∂P₀ :=
    psi2_manskiWitnessMeasure hπb hπe hint u
  have hbdd : BddAbove ((fun Q ↦ psi2 Q π_b π_e) '' boundedFamily π_b P₀ l u) :=
    bddAbove_psi2_boundedFamily hπb hπe hπ_nonneg hπe_nonneg hint
  rw [psi2Sup_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨psi2 Q_high π_b π_e, Q_high, hQ_mem, rfl⟩ ?_
    rintro y ⟨Q, hQ, rfl⟩
    exact psi2_le_of_mem_boundedFamily hπb hπe hπ_nonneg hπe_nonneg hint hQ
  · rw [← hQ_val]
    exact le_csSup hbdd ⟨Q_high, hQ_mem, rfl⟩

private lemma manski_average_tendstoInMeasure [MeasurableSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₀] {π_b π_e : 𝒳 → ℝ} (c : ℝ)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      (fun n ω ↦ (∑ i ∈ Finset.range n, c * π_e (ω i).1 * noOverlapInd π_b (ω i).1) / n)
      atTop (fun _ ↦ ∫ z : 𝒳 × ℝ, c * π_e z.1 * noOverlapInd π_b z.1 ∂P₀) := by
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  let μ : Measure (𝒳 × Bool × ℝ) := obsLaw π_b P₀
  let P_inf : Measure (ℕ → 𝒳 × Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let g : 𝒳 × Bool × ℝ → ℝ := fun w ↦ c * π_e w.1 * noOverlapInd π_b w.1
  let X : ℕ → (ℕ → 𝒳 × Bool × ℝ) → ℝ := fun i ω ↦ g (ω i)
  have hg_x : Measurable (fun x : 𝒳 ↦ c * π_e x * noOverlapInd π_b x) :=
    (measurable_const.mul hπe).mul (measurable_noOverlapInd hπb)
  have hg : Measurable g := hg_x.comp measurable_fst
  have hi_eval : iIndepFun (fun i (ω : ℕ → 𝒳 × Bool × ℝ) ↦ ω i) P_inf :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P_inf :=
    fun i j hij ↦ (hi_eval.indepFun hij).comp hg hg
  have hident : ∀ n, IdentDistrib (X n) (X 0) P_inf P_inf :=
    fun n ↦ (Measure.identDistrib_eval_infinitePi μ n 0).comp hg
  have hmap0 : P_inf.map (fun ω : ℕ → 𝒳 × Bool × ℝ ↦ ω 0) = μ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
  have hint_P0 : Integrable (fun z : 𝒳 × ℝ ↦ c * π_e z.1 * noOverlapInd π_b z.1) P₀ := by
    simpa only [mul_assoc] using hint.const_mul c
  have hint_fst : Integrable (fun x : 𝒳 ↦ c * π_e x * noOverlapInd π_b x) (P₀.map Prod.fst) :=
    (integrable_map_measure hg_x.aestronglyMeasurable measurable_fst.aemeasurable).mpr hint_P0
  have hint_μ : Integrable g μ := by
    rw [← obsLaw_map_fst hπb hπ_Icc] at hint_fst
    exact (integrable_map_measure hg_x.aestronglyMeasurable measurable_fst.aemeasurable).mp
      hint_fst
  have hint0 : Integrable (X 0) P_inf := by
    refine (integrable_map_measure hg.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp ?_
    rwa [hmap0]
  have heq_mean : ∫ ω, X 0 ω ∂P_inf = ∫ z : 𝒳 × ℝ, c * π_e z.1 * noOverlapInd π_b z.1 ∂P₀ := by
    have h1 : ∫ ω, g (ω 0) ∂P_inf = ∫ w, g w ∂(P_inf.map fun ω ↦ ω 0) :=
      (integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable).symm
    change ∫ ω, g (ω 0) ∂P_inf = _
    rw [h1, hmap0]
    change ∫ w, (fun x : 𝒳 ↦ c * π_e x * noOverlapInd π_b x) w.1 ∂(obsLaw π_b P₀) = _
    rw [← integral_map measurable_fst.aemeasurable hg_x.stronglyMeasurable.aestronglyMeasurable,
      obsLaw_map_fst hπb hπ_Icc, ← integral_comp_fst_eq hg_x]
  have hwlln := tendsto_average_in_prob_of_integrable hind hident hint0
  rw [heq_mean] at hwlln
  exact (tendstoInMeasure_const_iff_measureReal_abs_lt _ _).mpr hwlln

/-- Weak law consistency of `manskiSeqLowerEst l π_e π_b` toward
$\mathbb{E}_{P_0}[\ell \pi_e(X) \mathbf{1}\{\pi_b(X) = 0\}]$. -/
theorem manskiSeqLowerEst_tendstoInMeasure [MeasurableSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₀] (l : ℝ) {π_e π_b : 𝒳 → ℝ}
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      (manskiSeqLowerEst l π_e π_b) atTop
      (fun _ ↦ ∫ z : 𝒳 × ℝ, l * π_e z.1 * noOverlapInd π_b z.1 ∂P₀) := by
  have h := manski_average_tendstoInMeasure l hπb hπe hπ_Icc hint
  refine h.congr' (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    EventuallyEq.rfl
  exact (manskiSeqLowerEst_eq_sum_range l π_e π_b n ω).symm

/-- Weak law consistency of `manskiSeqUpperEst u π_e π_b` toward
$\mathbb{E}_{P_0}[u \pi_e(X) \mathbf{1}\{\pi_b(X) = 0\}]$. -/
theorem manskiSeqUpperEst_tendstoInMeasure [MeasurableSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₀] (u : ℝ) {π_e π_b : 𝒳 → ℝ}
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      (manskiSeqUpperEst u π_e π_b) atTop
      (fun _ ↦ ∫ z : 𝒳 × ℝ, u * π_e z.1 * noOverlapInd π_b z.1 ∂P₀) := by
  have h := manski_average_tendstoInMeasure u hπb hπe hπ_Icc hint
  refine h.congr' (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    EventuallyEq.rfl
  exact (manskiSeqUpperEst_eq_sum_range u π_e π_b n ω).symm

/-- Consistency of the Manski partial identification interval formed from `ipwSeqEstimator`,
`manskiSeqLowerEst`, and `manskiSeqUpperEst` under `boundedFamily π_b P₀ l u`. -/
theorem manski_interval_consistency [MeasurableSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₀] {π_b π_e : 𝒳 → ℝ} {l u : ℝ}
    (hP₀ : P₀ ∈ boundedFamily π_b P₀ l u)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) P₀)
    (hint_noov : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real {ω |
      ipwSeqEstimator π_b π_e n ω + manskiSeqLowerEst l π_e π_b n ω - ε ≤ psi P₀ π_e ∧
        psi P₀ π_e ≤
          ipwSeqEstimator π_b π_e n ω + manskiSeqUpperEst u π_e π_b n ω + ε})
      atTop (𝓝 1) := by
  have hπ_nonneg : ∀ x, 0 ≤ π_b x := fun x ↦ (hπ_Icc x).1
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  have hψ₁ := ipwSeqEstimator_tendstoInMeasure hπb hπe hπ_Icc
    (integrable_mul_overlapInd hπb hint)
  have hψ₂_inf := manskiSeqLowerEst_tendstoInMeasure l hπb hπe hπ_Icc hint_noov
  have hψ₂_sup := manskiSeqUpperEst_tendstoInMeasure u hπb hπe hπ_Icc hint_noov
  rw [← psi2Inf_boundedFamily_eq hP₀ hπb hπe hπ_nonneg hπe_nonneg hint_noov] at hψ₂_inf
  rw [← psi2Sup_boundedFamily_eq hP₀ hπb hπe hπ_nonneg hπe_nonneg hint_noov] at hψ₂_sup
  exact interval_consistency hP₀
    (bddBelow_psi2_boundedFamily hπb hπe hπ_nonneg hπe_nonneg hint_noov)
    (bddAbove_psi2_boundedFamily hπb hπe hπ_nonneg hπe_nonneg hint_noov)
    hπb hπ_nonneg hint hψ₁ hψ₂_inf hψ₂_sup hε

end ManskiBounds

/-! ### Intended-domain non-vacuity check on `Unif[0, 1]` -/

section NonVacuity

/-- Uniform covariate law on `[0, 1]` paired with deterministic outcome `Y = X`. -/
noncomputable def unifBoundedWitnessLaw : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun x : ℝ ↦ (x, x))

/-- Definitional unfolding of `unifBoundedWitnessLaw`. -/
theorem unifBoundedWitnessLaw_def :
    unifBoundedWitnessLaw =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun x : ℝ ↦ (x, x)) := by rfl

/-- Behavior policy equal to `1 / 2` on `(-∞, 1 / 2]` and `0` on `(1 / 2, ∞)`. -/
noncomputable def unifBehaviorPolicy (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 1 / 2 else 0

/-- Definitional unfolding of `unifBehaviorPolicy`. -/
theorem unifBehaviorPolicy_def (x : ℝ) :
    unifBehaviorPolicy x = if x ≤ 1 / 2 then 1 / 2 else 0 := by rfl

/-- `unifBoundedWitnessLaw` is a probability measure. -/
theorem isProbabilityMeasure_unifBoundedWitnessLaw :
    IsProbabilityMeasure unifBoundedWitnessLaw := by
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hunit : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hunit

/-- Non-vacuity and non-degeneracy check: on `𝒳 = ℝ` with `X ~ Unif[0, 1]`, `Y = X`, behavior
policy `1 / 2` on `[0, 1 / 2]` and `0` on `(1 / 2, 1]`, and constant target policy `1`,
`boundedFamily` is inhabited, exhibits strict partial identification
`psi2Inf = 0 < psi2 P₀ < 1 / 2 = psi2Sup`, and satisfies all hypotheses of
`manski_interval_consistency`. -/
theorem unifBoundedWitness_manski_nonvacuity :
    unifBoundedWitnessLaw ∈ boundedFamily unifBehaviorPolicy unifBoundedWitnessLaw 0 1 ∧
      psi2Inf (boundedFamily unifBehaviorPolicy unifBoundedWitnessLaw 0 1)
        unifBehaviorPolicy (fun _ ↦ 1) = 0 ∧
      psi2Sup (boundedFamily unifBehaviorPolicy unifBoundedWitnessLaw 0 1)
        unifBehaviorPolicy (fun _ ↦ 1) = 1 / 2 ∧
      0 < psi2 unifBoundedWitnessLaw unifBehaviorPolicy (fun _ ↦ 1) ∧
      psi2 unifBoundedWitnessLaw unifBehaviorPolicy (fun _ ↦ 1) < 1 / 2 ∧
      ∀ ε > 0, Tendsto (fun n ↦
        (Measure.infinitePi fun _ : ℕ ↦ obsLaw unifBehaviorPolicy unifBoundedWitnessLaw).real
          {ω | ipwSeqEstimator unifBehaviorPolicy (fun _ ↦ 1) n ω +
              manskiSeqLowerEst 0 (fun _ ↦ 1) unifBehaviorPolicy n ω - ε ≤
              psi unifBoundedWitnessLaw (fun _ ↦ 1) ∧
            psi unifBoundedWitnessLaw (fun _ ↦ 1) ≤
              ipwSeqEstimator unifBehaviorPolicy (fun _ ↦ 1) n ω +
                manskiSeqUpperEst 1 (fun _ ↦ 1) unifBehaviorPolicy n ω + ε})
        atTop (𝓝 1) := by
  have : IsProbabilityMeasure unifBoundedWitnessLaw :=
    isProbabilityMeasure_unifBoundedWitnessLaw
  have hm_diag : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hπb_meas : Measurable unifBehaviorPolicy :=
    Measurable.ite (measurableSet_Iic) measurable_const measurable_const
  have hπe_meas : Measurable (fun _ : ℝ ↦ (1 : ℝ)) := measurable_const
  have hπ_Icc : ∀ x, unifBehaviorPolicy x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    rw [unifBehaviorPolicy_def]
    split_ifs <;> constructor <;> norm_num
  have hπ_nonneg : ∀ x, 0 ≤ unifBehaviorPolicy x := fun x ↦ (hπ_Icc x).1
  have hπe_nonneg : ∀ _ : ℝ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hae_Icc : ∀ᵐ z ∂unifBoundedWitnessLaw, z.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unifBoundedWitnessLaw_def, ae_map_iff hm_diag.aemeasurable
      (measurableSet_Icc.preimage measurable_snd)]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hx
  have hmem : unifBoundedWitnessLaw ∈
      boundedFamily unifBehaviorPolicy unifBoundedWitnessLaw 0 1 := by
    rw [mem_boundedFamily_iff]
    exact ⟨this, isConsistentWith_refl _ _, hae_Icc⟩
  have hint : Integrable (fun z : ℝ × ℝ ↦ z.2 * (fun _ : ℝ ↦ (1 : ℝ)) z.1)
      unifBoundedWitnessLaw := by
    refine Integrable.of_mem_Icc (0 : ℝ) 1
      (measurable_snd.mul (hπe_meas.comp measurable_fst)).aemeasurable ?_
    filter_upwards [hae_Icc] with z hz
    simpa only [mul_one] using hz
  have hint_noov : Integrable
      (fun z : ℝ × ℝ ↦ (fun _ : ℝ ↦ (1 : ℝ)) z.1 * noOverlapInd unifBehaviorPolicy z.1)
      unifBoundedWitnessLaw := by
    refine Integrable.of_mem_Icc (0 : ℝ) 1
      ((hπe_meas.comp measurable_fst).mul
        ((measurable_noOverlapInd hπb_meas).comp measurable_fst)).aemeasurable ?_
    filter_upwards with z
    simpa only [one_mul] using ⟨noOverlapInd_nonneg _ _, noOverlapInd_le_one _ _⟩
  have hinf : psi2Inf (boundedFamily unifBehaviorPolicy unifBoundedWitnessLaw 0 1)
      unifBehaviorPolicy (fun _ ↦ 1) = 0 := by
    rw [psi2Inf_boundedFamily_eq hmem hπb_meas hπe_meas hπ_nonneg hπe_nonneg hint_noov]
    simp
  have hnoov_eq : ∀ x : ℝ, noOverlapInd unifBehaviorPolicy x =
      (Set.Ioi (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ≤ 1 / 2
    · have hpos : unifBehaviorPolicy x ≠ 0 := by
        rw [unifBehaviorPolicy_def]
        split_ifs
        norm_num
      rw [noOverlapInd_of_ne_zero hpos, Set.indicator_of_notMem (not_lt.mpr hx)]
    · have hzero : unifBehaviorPolicy x = 0 := by
        rw [unifBehaviorPolicy_def]
        split_ifs
        rfl
      rw [noOverlapInd_of_eq_zero hzero, Set.indicator_of_mem (not_le.mp hx)]
  have hsub_Ioc : Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 / 2 : ℝ) 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · intro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    · intro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  have hsup : psi2Sup (boundedFamily unifBehaviorPolicy unifBoundedWitnessLaw 0 1)
      unifBehaviorPolicy (fun _ ↦ 1) = 1 / 2 := by
    rw [psi2Sup_boundedFamily_eq hmem hπb_meas hπe_meas hπ_nonneg hπe_nonneg hint_noov,
      unifBoundedWitnessLaw_def]
    have hf_s : StronglyMeasurable (fun z : ℝ × ℝ ↦
        (1 : ℝ) * (fun _ : ℝ ↦ (1 : ℝ)) z.1 * noOverlapInd unifBehaviorPolicy z.1) :=
      ((measurable_const.mul (hπe_meas.comp measurable_fst)).mul
        ((measurable_noOverlapInd hπb_meas).comp measurable_fst)).stronglyMeasurable
    rw [integral_map hm_diag.aemeasurable hf_s.aestronglyMeasurable]
    simp only [one_mul, hnoov_eq, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hsub_Ioc, setIntegral_const,
      smul_eq_mul, mul_one, Real.volume_real_Ioc]
    norm_num
  have hpsi2_eq : psi2 unifBoundedWitnessLaw unifBehaviorPolicy (fun _ ↦ 1) =
      ∫ x in Set.Ioc (1 / 2 : ℝ) 1, x := by
    rw [psi2_def, unifBoundedWitnessLaw_def]
    have hf_s : StronglyMeasurable (fun z : ℝ × ℝ ↦
        z.2 * (fun _ : ℝ ↦ (1 : ℝ)) z.1 * noOverlapInd unifBehaviorPolicy z.1) :=
      ((measurable_snd.mul (hπe_meas.comp measurable_fst)).mul
        ((measurable_noOverlapInd hπb_meas).comp measurable_fst)).stronglyMeasurable
    rw [integral_map hm_diag.aemeasurable hf_s.aestronglyMeasurable]
    simp only [mul_one, hnoov_eq]
    have heq_ind : (fun x : ℝ ↦ x * (Set.Ioi (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x) =
        (Set.Ioi (1 / 2 : ℝ)).indicator (fun x ↦ x) := by
      ext x
      rw [Set.indicator_apply]
      split_ifs with hx
      · rw [mul_one, Set.indicator_of_mem hx]
      · rw [mul_zero, Set.indicator_of_notMem hx]
    rw [heq_ind, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hsub_Ioc]
  have hint_id : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioc (1 / 2 : ℝ) 1) volume :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpos_psi2 : 0 < psi2 unifBoundedWitnessLaw unifBehaviorPolicy (fun _ ↦ 1) := by
    rw [hpsi2_eq]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_id).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp only [Pi.zero_apply]
      linarith [hx.1]
    · have hsupp : Function.support (fun x : ℝ ↦ x) ∩ Set.Ioc (1 / 2 : ℝ) 1 =
          Set.Ioc (1 / 2 : ℝ) 1 := by
        ext x
        simp only [mem_inter_iff, Function.mem_support, ne_eq, mem_Ioc, and_iff_right_iff_imp]
        intro ⟨h1, _⟩; linarith
      rw [hsupp, Real.volume_Ioc]
      norm_num
  have hlt_psi2 : psi2 unifBoundedWitnessLaw unifBehaviorPolicy (fun _ ↦ 1) < 1 / 2 := by
    have hdiff_pos : 0 < ∫ x in Set.Ioc (1 / 2 : ℝ) 1, (1 - x) := by
      have hint_diff : IntegrableOn (fun x : ℝ ↦ 1 - x) (Set.Ioc (1 / 2 : ℝ) 1) volume :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub hint_id
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_diff).mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        simp only [Pi.zero_apply]
        linarith [hx.2]
      · have hsub_mem : Set.Ioc (1 / 2 : ℝ) (3 / 4 : ℝ) ⊆
            Function.support (fun x : ℝ ↦ 1 - x) ∩ Set.Ioc (1 / 2 : ℝ) 1 := by
          intro x ⟨h1, h2⟩
          exact ⟨sub_ne_zero.mpr (by linarith), h1, by linarith⟩
        refine lt_of_lt_of_le ?_ (measure_mono hsub_mem)
        rw [Real.volume_Ioc]
        norm_num
    have h1_eq : ∫ _ in Set.Ioc (1 / 2 : ℝ) 1, (1 : ℝ) = 1 / 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc]
      norm_num
    rw [integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_id, h1_eq,
      ← hpsi2_eq] at hdiff_pos
    linarith
  refine ⟨hmem, hinf, hsup, hpos_psi2, hlt_psi2, ?_⟩
  intro ε hε
  exact manski_interval_consistency hmem hπb_meas hπe_meas hπ_Icc hπe_nonneg hint hint_noov hε

end NonVacuity

end

end Papers.arxiv_2305_11812
