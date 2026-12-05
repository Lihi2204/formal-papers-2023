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

public import Papers.arxiv_2305_11812.ConsistencyLemmas

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Independence.InfinitePi
import PaperLib.Probability.Independence.KolmogorovWeakLaw

/-!
# Consistency of Lipschitz Partial Identification Estimators and Asymptotic Interval Validity

Proofs of consistency in probability for the unbounded and bounded-outcome Lipschitz partial
identification estimators (Theorems 2(c) and 5(c)), asymptotic coverage of the plug-in and
nearest-neighbor conservative partial identification intervals, and concrete data-dependent
instantiation for Khan, Saveski, and Ugander (2023), "Off-policy evaluation beyond overlap:
partial identification through smoothness" (`arXiv:2305.11812v1`).

## Main declarations

- `Papers.«arxiv-2305.11812».psi2SeqLip`, `Papers.«arxiv-2305.11812».psi2SeqLipUpper`,
  `Papers.«arxiv-2305.11812».psi2SeqLipBounded`,
  `Papers.«arxiv-2305.11812».psi2SeqLipBoundedUpper`:
  coordinate-process LP estimators on `ℕ → 𝒳 × Bool × ℝ`.
- `Papers.«arxiv-2305.11812».psi2SeqLipBounded_tendstoInMeasure`,
  `Papers.«arxiv-2305.11812».psi2SeqLipBoundedUpper_tendstoInMeasure`:
  Theorem 5(c) lower and upper consistency for
  $\mathcal{P}_L^{\mathrm{Lip}} \cap \mathcal{P}_{\ell, u}^{\mathrm{bdd}}$ without compactness or
  supremum attainment.
- `Papers.«arxiv-2305.11812».psi2SeqLip_tendstoInMeasure`,
  `Papers.«arxiv-2305.11812».psi2SeqLipUpper_tendstoInMeasure`:
  Theorem 2(c) lower and upper consistency for $\mathcal{P}_L^{\mathrm{Lip}}$ without compactness
  or supremum attainment.
- `Papers.«arxiv-2305.11812».bddBelow_psi2_lipBoundedFamily`,
  `Papers.«arxiv-2305.11812».bddAbove_psi2_lipBoundedFamily`,
  `Papers.«arxiv-2305.11812».bddBelow_psi2_lipschitzFamily`,
  `Papers.«arxiv-2305.11812».bddAbove_psi2_lipschitzFamily`,
  `Papers.«arxiv-2305.11812».lipBounded_interval_consistency`,
  `Papers.«arxiv-2305.11812».lip_interval_consistency`,
  `Papers.«arxiv-2305.11812».nnCons_interval_consistency`:
  asymptotic validity of exact and nearest-neighbor conservative partial identification intervals.
- `Papers.«arxiv-2305.11812».unitRampLaw`, `Papers.«arxiv-2305.11812».unitHalfPolicy`,
  `Papers.«arxiv-2305.11812».ipwShiftEst`,
  `Papers.«arxiv-2305.11812».unitRampLaw_satisfiesOverlapDensity`,
  `Papers.«arxiv-2305.11812».ipwShiftEst_satisfiesOverlapConsistency`,
  `Papers.«arxiv-2305.11812».lip_consistency_nonvacuity`:
  data-dependent regression estimator on $\mathrm{Unif}([0, 1])$ jointly satisfying all
  consistency and interval-coverage hypotheses.

## Source correspondence

- `contents/estimator.tex`: Section 3.2 (`\label{thm:mu_hat_lip}`(c)).
- `contents/proofs.tex`: Appendix A.2 (`\label{thm:mu_hat_lip_gen}`(c),
  `\label{eq:oracle_equivalence}`, `\label{eq:max_hat_vs_sup_mu}`).
- `contents/nn.tex`: Appendix B (asymptotic coverage of conservative nearest-neighbor bounds).

## Formalization notes

- Theorems 2(c) and 5(c) use the repaired overlap-density assumption `SatisfiesOverlapDensity`
  in place of literal Assumption 3(b); see `Papers.«arxiv-2305.11812».ConsistencyLemmas` for the
  counterexample `lemma3_literal_counterexample`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2305_11812

public section

/-! ### Sequence estimators and negation duality -/

section SequenceEstimators

variable {𝒳 : Type*} [PseudoMetricSpace 𝒳]

/-- Sequence estimator $\hat{\psi}_{2,n}^-$ on `ℕ → 𝒳 × Bool × ℝ` for the unbounded Lipschitz LP. -/
noncomputable def psi2SeqLip (π_b π_e : 𝒳 → ℝ)
    (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ) (L : ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) : ℝ :=
  psi2HatLip π_b π_e (μ_hat n ω) L (fun i : Fin n ↦ (ω i).1)

/-- Definitional unfolding of `psi2SeqLip`. -/
theorem psi2SeqLip_def (π_b π_e : 𝒳 → ℝ) (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ)
    (L : ℝ) (n : ℕ) :
    psi2SeqLip π_b π_e μ_hat L n =
      fun ω ↦ psi2HatLip π_b π_e (μ_hat n ω) L (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Pointwise evaluation of `psi2SeqLip`. -/
@[simp]
theorem psi2SeqLip_apply (π_b π_e : 𝒳 → ℝ) (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ)
    (L : ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) :
    psi2SeqLip π_b π_e μ_hat L n ω =
      psi2HatLip π_b π_e (μ_hat n ω) L (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Sequence estimator $\hat{\psi}_{2,n}^+$ on `ℕ → 𝒳 × Bool × ℝ` for the unbounded Lipschitz LP. -/
noncomputable def psi2SeqLipUpper (π_b π_e : 𝒳 → ℝ)
    (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ) (L : ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) : ℝ :=
  psi2HatLipUpper π_b π_e (μ_hat n ω) L (fun i : Fin n ↦ (ω i).1)

/-- Definitional unfolding of `psi2SeqLipUpper`. -/
theorem psi2SeqLipUpper_def (π_b π_e : 𝒳 → ℝ) (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ)
    (L : ℝ) (n : ℕ) :
    psi2SeqLipUpper π_b π_e μ_hat L n =
      fun ω ↦ psi2HatLipUpper π_b π_e (μ_hat n ω) L (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Pointwise evaluation of `psi2SeqLipUpper`. -/
@[simp]
theorem psi2SeqLipUpper_apply (π_b π_e : 𝒳 → ℝ) (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ)
    (L : ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) :
    psi2SeqLipUpper π_b π_e μ_hat L n ω =
      psi2HatLipUpper π_b π_e (μ_hat n ω) L (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Sequence estimator $\hat{\psi}_{2,n}^-$ on `ℕ → 𝒳 × Bool × ℝ` for the bounded Lipschitz LP. -/
noncomputable def psi2SeqLipBounded (π_b π_e : 𝒳 → ℝ)
    (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ) (L l : ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) : ℝ :=
  psi2HatLipBounded π_b π_e (μ_hat n ω) L l (fun i : Fin n ↦ (ω i).1)

/-- Definitional unfolding of `psi2SeqLipBounded`. -/
theorem psi2SeqLipBounded_def (π_b π_e : 𝒳 → ℝ) (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ)
    (L l : ℝ) (n : ℕ) :
    psi2SeqLipBounded π_b π_e μ_hat L l n =
      fun ω ↦ psi2HatLipBounded π_b π_e (μ_hat n ω) L l (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Pointwise evaluation of `psi2SeqLipBounded`. -/
@[simp]
theorem psi2SeqLipBounded_apply (π_b π_e : 𝒳 → ℝ) (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ)
    (L l : ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) :
    psi2SeqLipBounded π_b π_e μ_hat L l n ω =
      psi2HatLipBounded π_b π_e (μ_hat n ω) L l (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Sequence estimator $\hat{\psi}_{2,n}^+$ on `ℕ → 𝒳 × Bool × ℝ` for the bounded Lipschitz LP. -/
noncomputable def psi2SeqLipBoundedUpper (π_b π_e : 𝒳 → ℝ)
    (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ) (L u : ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) : ℝ :=
  psi2HatLipBoundedUpper π_b π_e (μ_hat n ω) L u (fun i : Fin n ↦ (ω i).1)

/-- Definitional unfolding of `psi2SeqLipBoundedUpper`. -/
theorem psi2SeqLipBoundedUpper_def (π_b π_e : 𝒳 → ℝ) (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ)
    (L u : ℝ) (n : ℕ) :
    psi2SeqLipBoundedUpper π_b π_e μ_hat L u n =
      fun ω ↦ psi2HatLipBoundedUpper π_b π_e (μ_hat n ω) L u (fun i : Fin n ↦ (ω i).1) := by rfl

/-- Pointwise evaluation of `psi2SeqLipBoundedUpper`. -/
@[simp]
theorem psi2SeqLipBoundedUpper_apply (π_b π_e : 𝒳 → ℝ)
    (μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ) (L u : ℝ) (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) :
    psi2SeqLipBoundedUpper π_b π_e μ_hat L u n ω =
      psi2HatLipBoundedUpper π_b π_e (μ_hat n ω) L u (fun i : Fin n ↦ (ω i).1) := by rfl

omit [PseudoMetricSpace 𝒳] in
private lemma fin_sInf_eq_neg_sSup {n : ℕ} (S : Set (Fin n)) (f g : Fin n → ℝ)
    (hfg : ∀ j, f j = -g j) :
    sInf (f '' S) = -sSup (g '' S) := by
  by_cases hS : S.Nonempty
  · rcases hS with ⟨j₀, hj₀⟩
    refine le_antisymm ?_ ?_
    · rw [le_neg]
      refine csSup_le ⟨_, ⟨j₀, hj₀, rfl⟩⟩ fun _ ⟨j, hj, h⟩ ↦ h ▸ ?_
      have h1 : sInf (f '' S) ≤ f j := csInf_le (Set.Finite.bddBelow (Set.toFinite _)) ⟨j, hj, rfl⟩
      rw [hfg j] at h1; linarith
    · refine le_csInf ⟨_, ⟨j₀, hj₀, rfl⟩⟩ fun _ ⟨j, hj, h⟩ ↦ h ▸ ?_
      have h1 : g j ≤ sSup (g '' S) := le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨j, hj, rfl⟩
      rw [hfg j]; linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty, Set.image_empty,
      Real.sInf_empty, Real.sSup_empty, neg_zero]

private lemma psi2HatLipUpper_eq_neg (π_b π_e μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    psi2HatLipUpper π_b π_e μ_hat L X = -psi2HatLip π_b π_e (fun x ↦ -μ_hat x) L X := by
  rw [psi2HatLipUpper_def, psi2HatLip_def, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : lpPointwiseUpper π_b μ_hat L X i =
      -lpPointwiseLower π_b (fun x ↦ -μ_hat x) L X i := by
    rw [lpPointwiseUpper_def, lpPointwiseLower_def]
    exact fin_sInf_eq_neg_sSup _ _ _ fun j ↦ by ring
  rw [heq]; ring

private lemma psi2HatLipBoundedUpper_eq_neg (π_b π_e μ_hat : 𝒳 → ℝ) (L u : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) :
    psi2HatLipBoundedUpper π_b π_e μ_hat L u X =
      -psi2HatLipBounded π_b π_e (fun x ↦ -μ_hat x) L (-u) X := by
  rw [psi2HatLipBoundedUpper_def, psi2HatLipBounded_def, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : lpPointwiseBoundedUpper π_b μ_hat L u X i =
      -lpPointwiseBoundedLower π_b (fun x ↦ -μ_hat x) L (-u) X i := by
    rw [lpPointwiseBoundedUpper_def, lpPointwiseBoundedLower_def, lpPointwiseUpper_def,
      lpPointwiseLower_def,
      fin_sInf_eq_neg_sSup {j | 0 < π_b (X j)}
        (fun j ↦ μ_hat (X j) + L * dist (X i) (X j))
        (fun j ↦ -μ_hat (X j) - L * dist (X i) (X j)) (fun j ↦ by ring),
      ← min_neg_neg, neg_neg]
  rw [heq]; ring

end SequenceEstimators

/-! ### Weak-law sandwich and proofs of Theorems 2(c) and 5(c) -/

section ConsistencyProofs

variable {𝒳 : Type*} [PseudoMetricSpace 𝒳]

omit [PseudoMetricSpace 𝒳] in
private lemma obsLaw_covar_avg_tendsto [MeasurableSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₀] {π_b : 𝒳 → ℝ} (hπb : Measurable π_b)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) {f : 𝒳 → ℝ} (hf : Measurable f)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ f z.1) P₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real
      {ω | ε ≤ |(∑ i ∈ Finset.range n, f (ω i).1) / n - ∫ z, f z.1 ∂P₀|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  let μ := obsLaw π_b P₀
  let P_inf : Measure (ℕ → 𝒳 × Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let g : 𝒳 × Bool × ℝ → ℝ := fun w ↦ f w.1
  have hg : Measurable g := hf.comp measurable_fst
  let X : ℕ → (ℕ → 𝒳 × Bool × ℝ) → ℝ := fun i ω ↦ g (ω i)
  have hi_eval : iIndepFun (fun i (ω : ℕ → 𝒳 × Bool × ℝ) ↦ ω i) P_inf :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P_inf :=
    fun i j hij ↦ (hi_eval.indepFun hij).comp hg hg
  have hident : ∀ n, IdentDistrib (X n) (X 0) P_inf P_inf :=
    fun n ↦ (Measure.identDistrib_eval_infinitePi μ n 0).comp hg
  have hmap0 : P_inf.map (fun ω : ℕ → 𝒳 × Bool × ℝ ↦ ω 0) = μ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
  have hint_fst : Integrable f (P₀.map Prod.fst) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mpr hint
  have hint_μ : Integrable g μ := by
    rw [← obsLaw_map_fst hπb hπ_Icc] at hint_fst
    exact (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp hint_fst
  have hint0 : Integrable (X 0) P_inf := by
    refine (integrable_map_measure hg.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp ?_
    rwa [hmap0]
  have heq_mean : ∫ ω, X 0 ω ∂P_inf = ∫ z, f z.1 ∂P₀ := by
    have h1 : ∫ ω, g (ω 0) ∂P_inf = ∫ w, g w ∂(P_inf.map fun ω ↦ ω 0) :=
      (integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable).symm
    change ∫ ω, g (ω 0) ∂P_inf = _
    rw [h1, hmap0]
    change ∫ w, f w.1 ∂(obsLaw π_b P₀) = _
    rw [← integral_map measurable_fst.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable,
      obsLaw_map_fst hπb hπ_Icc, ← integral_comp_fst_eq hf]
  have htim : TendstoInMeasure P_inf
      (fun n ω ↦ (∑ i ∈ Finset.range n, f (ω i).1) / n) atTop (fun _ ↦ ∫ z, f z.1 ∂P₀) :=
    (tendstoInMeasure_const_iff_measureReal_abs_lt _ _).mpr fun δ hδ ↦ by
      have hw := tendsto_average_in_prob_of_integrable hind hident hint0 δ hδ
      rwa [heq_mean] at hw
  simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp htim) ε hε

omit [PseudoMetricSpace 𝒳] in
private lemma tendstoInMeasure_of_wlln_sandwich [MeasurableSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₀] {π_b : 𝒳 → ℝ} (hπb : Measurable π_b)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) {target w : 𝒳 → ℝ}
    (htarget_meas : Measurable target) (htarget_int : Integrable (fun z : 𝒳 × ℝ ↦ target z.1) P₀)
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_int : Integrable (fun z : 𝒳 × ℝ ↦ w z.1) P₀)
    {est : ℕ → (ℕ → 𝒳 × Bool × ℝ) → ℝ}
    (happrox : ∀ δ > 0, ∃ (rem : 𝒳 → ℝ) (Bad : ℕ → Set (ℕ → 𝒳 × Bool × ℝ)),
      Measurable rem ∧ (∀ x, 0 ≤ rem x) ∧ Integrable (fun z : 𝒳 × ℝ ↦ rem z.1) P₀ ∧
      ∫ z, rem z.1 ∂P₀ < δ ∧
      Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real (Bad n)) atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ω, ω ∉ Bad n →
        |est n ω - (∑ i ∈ Finset.range n, target (ω i).1) / n| ≤
          (∑ i ∈ Finset.range n, rem (ω i).1) / n +
            δ * ((∑ i ∈ Finset.range n, w (ω i).1) / n)) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀) est atTop
      (fun _ ↦ ∫ z, target z.1 ∂P₀) := by
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  let P_inf : Measure (ℕ → 𝒳 × Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀
  refine (tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε ↦ ?_)
  simp only [Real.norm_eq_abs]
  let Iw : ℝ := ∫ z, w z.1 ∂P₀
  have hIw_nn : 0 ≤ Iw := integral_nonneg fun z ↦ hw_nn z.1
  let Mw : ℝ := Iw + 1
  have hMw_pos : 0 < Mw := by linarith
  let δ : ℝ := ε / (4 * (Mw + 2))
  have hδ_pos : 0 < δ := by positivity
  rcases happrox δ hδ_pos with ⟨rem, Bad, hrem_m, hrem_nn, hrem_int, hrem_lt, hBad, hbound⟩
  have hsum_eps : 2 * δ + δ * Mw < ε / 2 := by
    have h1 : 2 * δ + δ * Mw = δ * (Mw + 2) := by ring
    have h2 : δ * (Mw + 2) = ε / 4 := by
      dsimp only [δ]; field_simp [show Mw + 2 ≠ 0 by linarith]
    linarith
  have ht1 := obsLaw_covar_avg_tendsto hπb hπ_Icc htarget_meas htarget_int (half_pos hε)
  have ht2 := obsLaw_covar_avg_tendsto hπb hπ_Icc hrem_m hrem_int hδ_pos
  have ht3 := obsLaw_covar_avg_tendsto hπb hπ_Icc hw_meas hw_int zero_lt_one
  let E1 (n : ℕ) : Set (ℕ → 𝒳 × Bool × ℝ) :=
    {ω | ε / 2 ≤ |(∑ i ∈ Finset.range n, target (ω i).1) / n - ∫ z, target z.1 ∂P₀|}
  let E2 (n : ℕ) : Set (ℕ → 𝒳 × Bool × ℝ) :=
    {ω | δ ≤ |(∑ i ∈ Finset.range n, rem (ω i).1) / n - ∫ z, rem z.1 ∂P₀|}
  let E3 (n : ℕ) : Set (ℕ → 𝒳 × Bool × ℝ) :=
    {ω | 1 ≤ |(∑ i ∈ Finset.range n, w (ω i).1) / n - Iw|}
  have hsub (n : ℕ) (hn : 1 ≤ n) :
      {ω | ε ≤ |est n ω - ∫ z, target z.1 ∂P₀|} ⊆ ((Bad n ∪ E1 n) ∪ E2 n) ∪ E3 n := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨hnb, hn1⟩, hn2⟩, hn3⟩
    simp only [E1, E2, E3, Set.mem_ofPred_eq, not_le] at hn1 hn2 hn3
    have hbd := hbound n hn ω hnb
    have hrem_avg : (∑ i ∈ Finset.range n, rem (ω i).1) / n < 2 * δ := by
      linarith [(abs_lt.mp hn2).2, hrem_lt]
    have hw_avg : (∑ i ∈ Finset.range n, w (ω i).1) / n < Mw := by
      linarith [(abs_lt.mp hn3).2]
    have hmul : δ * ((∑ i ∈ Finset.range n, w (ω i).1) / n) ≤ δ * Mw :=
      mul_le_mul_of_nonneg_left hw_avg.le hδ_pos.le
    have htri := abs_sub_le (est n ω) ((∑ i ∈ Finset.range n, target (ω i).1) / n)
      (∫ z, target z.1 ∂P₀)
    have hω' : ε ≤ |est n ω - ∫ z, target z.1 ∂P₀| := hω
    linarith
  have hlim_rhs : Tendsto (fun n ↦ P_inf.real (Bad n) + P_inf.real (E1 n) +
      P_inf.real (E2 n) + P_inf.real (E3 n)) atTop (𝓝 0) := by
    simpa using ((hBad.add ht1).add ht2).add ht3
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hlim_rhs.comp (tendsto_add_atTop_nat 1)) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  dsimp only [Function.comp_apply]
  calc P_inf.real {ω | ε ≤ |est (n + 1) ω - ∫ z, target z.1 ∂P₀|}
      ≤ P_inf.real (((Bad (n + 1) ∪ E1 (n + 1)) ∪ E2 (n + 1)) ∪ E3 (n + 1)) :=
        measureReal_mono (hsub (n + 1) (by omega))
    _ ≤ P_inf.real ((Bad (n + 1) ∪ E1 (n + 1)) ∪ E2 (n + 1)) + P_inf.real (E3 (n + 1)) :=
        measureReal_union_le _ _
    _ ≤ P_inf.real (Bad (n + 1) ∪ E1 (n + 1)) + P_inf.real (E2 (n + 1)) +
          P_inf.real (E3 (n + 1)) :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ P_inf.real (Bad (n + 1)) + P_inf.real (E1 (n + 1)) + P_inf.real (E2 (n + 1)) +
          P_inf.real (E3 (n + 1)) :=
        add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl

private lemma finset_balls_miss_tendsto_zero [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀] {π_b : 𝒳 → ℝ} (hπb : Measurable π_b)
    (hπ_Icc : ∀ y, π_b y ∈ Set.Icc (0 : ℝ) 1)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b) {q : ℕ → 𝒳}
    (hq_ov : ∀ m, q m ∈ overlapSet π_b) (M : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real
      {ω | ∃ m ∈ Finset.range (M + 1), ∀ j : Fin n,
        ¬ (0 < π_b (ω j).1 ∧ dist (q m) (ω j).1 ≤ r)}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  let P_inf : Measure (ℕ → 𝒳 × Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀
  induction M with
  | zero =>
    have heq : (fun n : ℕ ↦ P_inf.real {ω | ∃ m ∈ Finset.range 1, ∀ j : Fin n,
        ¬ (0 < π_b (ω j).1 ∧ dist (q m) (ω j).1 ≤ r)}) =
        fun n ↦ P_inf.real {ω | ∀ j : Fin n, ¬ (0 < π_b (ω j).1 ∧ dist (q 0) (ω j).1 ≤ r)} := by
      ext n; simp
    rw [heq]
    exact overlap_ball_miss_prob_tendsto_zero hπb hπ_Icc hdens (hq_ov 0) hr
  | succ M ih =>
    have hlast := overlap_ball_miss_prob_tendsto_zero hπb hπ_Icc hdens (hq_ov (M + 1)) hr
    have hsum : Tendsto (fun n : ℕ ↦
        P_inf.real {ω | ∀ j : Fin n, ¬ (0 < π_b (ω j).1 ∧ dist (q (M + 1)) (ω j).1 ≤ r)} +
        P_inf.real {ω | ∃ m ∈ Finset.range (M + 1), ∀ j : Fin n,
          ¬ (0 < π_b (ω j).1 ∧ dist (q m) (ω j).1 ≤ r)}) atTop (𝓝 0) := by
      simpa using hlast.add ih
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hsub : {ω : ℕ → 𝒳 × Bool × ℝ | ∃ m ∈ Finset.range (M + 2), ∀ j : Fin n,
        ¬ (0 < π_b (ω j).1 ∧ dist (q m) (ω j).1 ≤ r)} ⊆
        {ω | ∀ j : Fin n, ¬ (0 < π_b (ω j).1 ∧ dist (q (M + 1)) (ω j).1 ≤ r)} ∪
        {ω | ∃ m ∈ Finset.range (M + 1), ∀ j : Fin n,
          ¬ (0 < π_b (ω j).1 ∧ dist (q m) (ω j).1 ≤ r)} := by
      rintro ω ⟨m, hm, h⟩
      rw [show M + 2 = (M + 1) + 1 from rfl, Finset.mem_range_succ_iff] at hm
      rcases hm.eq_or_lt with rfl | hlt
      · exact Or.inl h
      · exact Or.inr ⟨m, Finset.mem_range.mpr hlt, h⟩
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

omit [PseudoMetricSpace 𝒳] in
private lemma sample_avg_diff_bound {n : ℕ} {π_b π_e : 𝒳 → ℝ} (hπe_nn : ∀ x, 0 ≤ π_e x)
    {X : Fin n → 𝒳} {a b r : Fin n → ℝ} {δ : ℝ}
    (hpt : ∀ i : Fin n, |a i - b i| ≤ r i + δ) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * a i * noOverlapInd π_b (X i) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * b i * noOverlapInd π_b (X i)| ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * noOverlapInd π_b (X i) * r i +
        δ * ((n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * noOverlapInd π_b (X i)) := by
  have hrew : (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * a i * noOverlapInd π_b (X i) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * b i * noOverlapInd π_b (X i) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i)) * (a i - b i) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hsum_abs : |∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i)) * (a i - b i)| ≤
      ∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i)) * r i +
        δ * ∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i)) := by
    calc |∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i)) * (a i - b i)|
        ≤ ∑ i : Fin n, |(π_e (X i) * noOverlapInd π_b (X i)) * (a i - b i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i)) * (r i + δ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hwi : 0 ≤ π_e (X i) * noOverlapInd π_b (X i) :=
            mul_nonneg (hπe_nn (X i)) (noOverlapInd_nonneg π_b (X i))
          rw [abs_mul, abs_of_nonneg hwi]
          exact mul_le_mul_of_nonneg_left (hpt i) hwi
      _ = ∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i)) * r i +
            δ * ∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i)) * (a i - b i)|
      ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i)) * r i +
          δ * ∑ i : Fin n, (π_e (X i) * noOverlapInd π_b (X i))) :=
        mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * noOverlapInd π_b (X i) * r i +
          δ * ((n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * noOverlapInd π_b (X i)) := by ring

private lemma psi2SeqLipBounded_tendsto_integral [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀] {π_b π_e μ₀ : 𝒳 → ℝ}
    {μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ} {L l u : ℝ}
    (hLipOn₀ : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    (hlu : l ≤ u) (hμ₀_ub : ∀ y ∈ overlapSet π_b, μ₀ y ≤ u)
    (hcons : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b μ₀ μ_hat)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint_πe : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1) P₀) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      (psi2SeqLipBounded π_b π_e μ_hat L l) atTop
      (fun _ ↦ ∫ z, π_e z.1 * mcShaneBoundedLower π_b μ₀ L l z.1 * noOverlapInd π_b z.1 ∂P₀) := by
  have hPX_prob : IsProbabilityMeasure (P₀.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  rcases hov with ⟨y₀, hy₀⟩
  rcases exists_countable_dense_overlap hπb ⟨y₀, hy₀⟩ hdens with ⟨q, hq_ov, hq_dense⟩
  let w : 𝒳 → ℝ := fun x ↦ π_e x * noOverlapInd π_b x
  have hw_meas : Measurable w := hπe.mul (measurable_noOverlapInd hπb)
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ mul_nonneg (hπe_nonneg x) (noOverlapInd_nonneg π_b x)
  have hw_int : Integrable (fun z : 𝒳 × ℝ ↦ w z.1) P₀ :=
    (hint_πe.bdd_mul ((measurable_noOverlapInd hπb).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (noOverlapInd_nonneg π_b z.1)]
        exact noOverlapInd_le_one π_b z.1)).congr
      (Eventually.of_forall fun z ↦ by dsimp only [w, Function.comp_apply]; ring)
  let target : 𝒳 → ℝ := fun x ↦ π_e x * mcShaneBoundedLower π_b μ₀ L l x * noOverlapInd π_b x
  have hmc_meas : Measurable (mcShaneBoundedLower π_b μ₀ L l) :=
    measurable_mcShaneBoundedLower l ⟨y₀, hy₀⟩ hL hLipOn₀
  have htarget_meas : Measurable target := (hπe.mul hmc_meas).mul (measurable_noOverlapInd hπb)
  have hmc_Icc : ∀ x, mcShaneBoundedLower π_b μ₀ L l x ∈ Set.Icc l u :=
    mcShaneBoundedLower_mem_Icc ⟨y₀, hy₀⟩ hL hlu hμ₀_ub
  have htarget_int : Integrable (fun z : 𝒳 × ℝ ↦ target z.1) P₀ := by
    refine (hw_int.const_mul (max |l| |u|)).mono'
      ((htarget_meas.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have hm := hmc_Icc z.1
    have habs : |mcShaneBoundedLower π_b μ₀ L l z.1| ≤ max |l| |u| :=
      abs_le.mpr ⟨by linarith [neg_abs_le l, le_max_left |l| |u|, hm.1],
        by linarith [le_abs_self u, le_max_right |l| |u|, hm.2]⟩
    dsimp only [target, w]
    have hrew : π_e z.1 * mcShaneBoundedLower π_b μ₀ L l z.1 * noOverlapInd π_b z.1 =
        (π_e z.1 * noOverlapInd π_b z.1) * mcShaneBoundedLower π_b μ₀ L l z.1 := by ring
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_nonneg (hw_nn z.1)]
    calc (π_e z.1 * noOverlapInd π_b z.1) * |mcShaneBoundedLower π_b μ₀ L l z.1|
        ≤ (π_e z.1 * noOverlapInd π_b z.1) * max |l| |u| :=
          mul_le_mul_of_nonneg_left habs (hw_nn z.1)
      _ = max |l| |u| * (π_e z.1 * noOverlapInd π_b z.1) := mul_comm _ _
  refine tendstoInMeasure_of_wlln_sandwich hπb hπ_Icc htarget_meas htarget_int hw_meas hw_nn
    hw_int fun δ hδ ↦ ?_
  let F_M (M : ℕ) (z : 𝒳 × ℝ) : ℝ :=
    w z.1 * (mcShaneBoundedLower π_b μ₀ L l z.1 - max l (finMcShaneLower q μ₀ L M z.1))
  have hFM_nn (M : ℕ) (z : 𝒳 × ℝ) : 0 ≤ F_M M z := by
    refine mul_nonneg (hw_nn z.1) (sub_nonneg.mpr ?_)
    rw [mcShaneBoundedLower_def]
    exact max_le_max_left l (finMcShaneLower_le_mcShaneLower hq_ov hL hLipOn₀ M z.1)
  have hFM_le (M : ℕ) (z : 𝒳 × ℝ) : ‖F_M M z‖ ≤ (u - l) * w z.1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hFM_nn M z)]
    dsimp only [F_M]
    rw [mul_comm (u - l)]
    exact mul_le_mul_of_nonneg_left
      (by linarith [(hmc_Icc z.1).2, le_max_left l (finMcShaneLower q μ₀ L M z.1)]) (hw_nn z.1)
  have hFM_meas (M : ℕ) : AEStronglyMeasurable (F_M M) P₀ :=
    ((hw_meas.mul (hmc_meas.sub (measurable_const.max
      (measurable_finMcShaneLower q μ₀ L M)))).comp measurable_fst).aestronglyMeasurable
  have hFM_tend (z : 𝒳 × ℝ) : Tendsto (fun M ↦ F_M M z) atTop (𝓝 0) := by
    have ht : Tendsto (fun M ↦ F_M M z) atTop
        (𝓝 (w z.1 * (mcShaneBoundedLower π_b μ₀ L l z.1 -
          max l (mcShaneLower π_b μ₀ L z.1)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (tendsto_const_nhds.max (tendsto_finMcShaneLower hq_ov hq_dense hL hLipOn₀ z.1)))
    rw [← mcShaneBoundedLower_def] at ht
    simpa only [sub_self, mul_zero] using ht
  have hdct : Tendsto (fun M ↦ ∫ z, F_M M z ∂P₀) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun z ↦ (u - l) * w z.1)
      hFM_meas (hw_int.const_mul (u - l)) (fun M ↦ Eventually.of_forall (hFM_le M))
      (Eventually.of_forall hFM_tend)
  rcases (Metric.tendsto_atTop.mp hdct) δ hδ with ⟨M₀, hM₀⟩
  have hIM₀ : ∫ z, F_M M₀ z ∂P₀ < δ := by
    have h := hM₀ M₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hFM_nn M₀))] at h
  let r : ℝ := δ / (4 * (L + 1))
  have hr_pos : 0 < r := by positivity
  let rem : 𝒳 → ℝ := fun x ↦
    w x * (mcShaneBoundedLower π_b μ₀ L l x - max l (finMcShaneLower q μ₀ L M₀ x))
  let Bad (n : ℕ) : Set (ℕ → 𝒳 × Bool × ℝ) :=
    {ω | ∃ x ∈ overlapSet π_b, δ / 2 ≤ |μ_hat n ω x - μ₀ x|} ∪
    {ω | ∃ m ∈ Finset.range (M₀ + 1), ∀ j : Fin n,
      ¬ (0 < π_b (ω j).1 ∧ dist (q m) (ω j).1 ≤ r)}
  have hBad_tend : Tendsto (fun n ↦
      (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real (Bad n)) atTop (𝓝 0) := by
    have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
    rw [satisfiesOverlapConsistency_def] at hcons
    have hsum : Tendsto (fun n ↦
        (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real
          {ω | ∃ x ∈ overlapSet π_b, δ / 2 ≤ |μ_hat n ω x - μ₀ x|} +
        (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real
          {ω | ∃ m ∈ Finset.range (M₀ + 1), ∀ j : Fin n,
            ¬ (0 < π_b (ω j).1 ∧ dist (q m) (ω j).1 ≤ r)}) atTop (𝓝 0) := by
      simpa using (hcons (δ / 2) (half_pos hδ)).add
        (finset_balls_miss_tendsto_zero hπb hπ_Icc hdens hq_ov M₀ hr_pos)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_union_le _ _
  have hrem_meas : Measurable rem :=
    hw_meas.mul (hmc_meas.sub (measurable_const.max (measurable_finMcShaneLower q μ₀ L M₀)))
  have hrem_int : Integrable (fun z : 𝒳 × ℝ ↦ rem z.1) P₀ :=
    (hw_int.const_mul (u - l)).mono'
      ((hrem_meas.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall (hFM_le M₀))
  refine ⟨rem, Bad, hrem_meas, fun x ↦ hFM_nn M₀ (x, 0), hrem_int, hIM₀, hBad_tend,
    fun n hn ω hnotBad ↦ ?_⟩
  simp only [Bad, Set.mem_union, not_or, Set.mem_ofPred_eq] at hnotBad
  rcases hnotBad with ⟨hgood_mu, hgood_balls⟩
  push Not at hgood_mu hgood_balls
  let Xn : Fin n → 𝒳 := fun i ↦ (ω i).1
  rcases hgood_balls 0 (Finset.mem_range.mpr (by omega)) with ⟨j₀, hj₀_pos, _⟩
  have hov_n : ∃ j : Fin n, 0 < π_b (Xn j) := ⟨j₀, hj₀_pos⟩
  have hpt (i : Fin n) :
      |lpPointwiseBoundedLower π_b (μ_hat n ω) L l Xn i -
          mcShaneBoundedLower π_b μ₀ L l (Xn i)| ≤
        (mcShaneBoundedLower π_b μ₀ L l (Xn i) - max l (finMcShaneLower q μ₀ L M₀ (Xn i))) +
          δ := by
    have h1 : |lpPointwiseBoundedLower π_b (μ_hat n ω) L l Xn i -
        lpPointwiseBoundedLower π_b μ₀ L l Xn i| ≤ δ / 2 :=
      abs_lpPointwiseBoundedLower_sub_le hov_n i fun j hj ↦
        (hgood_mu (Xn j) (mem_overlapSet_iff.mpr hj)).le
    have hle_mc : lpPointwiseBoundedLower π_b μ₀ L l Xn i ≤
        mcShaneBoundedLower π_b μ₀ L l (Xn i) := by
      rw [lpPointwiseBoundedLower_def, mcShaneBoundedLower_def]
      exact max_le_max_left l (lpPointwiseLower_le hov_n fun j hj ↦
        le_mcShaneLower ⟨y₀, hy₀⟩ hL hLipOn₀ (mem_overlapSet_iff.mpr hj))
    have hge_fin : max l (finMcShaneLower q μ₀ L M₀ (Xn i)) - 2 * L * r ≤
        lpPointwiseBoundedLower π_b μ₀ L l Xn i := by
      rw [lpPointwiseBoundedLower_def]
      have hfin := finMcShaneLower_le_lpPointwiseLower_of_balls (X := Xn) hq_ov hL hLipOn₀
        hgood_balls i
      have h2Lr_nn : 0 ≤ 2 * L * r := by positivity
      exact sub_le_iff_le_add.mpr (max_le
        (by linarith [le_max_left l (lpPointwiseLower π_b μ₀ L Xn i)])
        (by linarith [le_max_right l (lpPointwiseLower π_b μ₀ L Xn i)]))
    have h2Lr_le : 2 * L * r ≤ δ / 2 := by
      calc 2 * L * r = 2 * L * (δ / (4 * (L + 1))) := rfl
        _ ≤ 2 * (L + 1) * (δ / (4 * (L + 1))) := by gcongr; linarith
        _ = δ / 2 := by field_simp; ring
    have h2 : |lpPointwiseBoundedLower π_b μ₀ L l Xn i -
        mcShaneBoundedLower π_b μ₀ L l (Xn i)| ≤
        (mcShaneBoundedLower π_b μ₀ L l (Xn i) - max l (finMcShaneLower q μ₀ L M₀ (Xn i))) +
          δ / 2 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_mc)]
      linarith
    linarith [abs_sub_le (lpPointwiseBoundedLower π_b (μ_hat n ω) L l Xn i)
      (lpPointwiseBoundedLower π_b μ₀ L l Xn i) (mcShaneBoundedLower π_b μ₀ L l (Xn i))]
  have h1 : (∑ i ∈ Finset.range n, target (ω i).1) / n =
      (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (Xn i) * mcShaneBoundedLower π_b μ₀ L l (Xn i) *
        noOverlapInd π_b (Xn i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ target (ω k).1) n, div_eq_inv_mul]
  have h2 : (∑ i ∈ Finset.range n, rem (ω i).1) / n =
      (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (Xn i) * noOverlapInd π_b (Xn i) *
        (mcShaneBoundedLower π_b μ₀ L l (Xn i) - max l (finMcShaneLower q μ₀ L M₀ (Xn i))) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ rem (ω k).1) n, div_eq_inv_mul]
  have h3 : (∑ i ∈ Finset.range n, w (ω i).1) / n =
      (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (Xn i) * noOverlapInd π_b (Xn i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ w (ω k).1) n, div_eq_inv_mul]
  rw [psi2SeqLipBounded_apply, psi2HatLipBounded_def, h1, h2, h3]
  exact sample_avg_diff_bound hπe_nonneg hpt

/-- Theorem 5(c), lower bound (`\label{thm:mu_hat_lip_gen}`(c), `contents/proofs.tex:49`):
under Assumptions 2 (`SatisfiesOverlapConsistency`) and 3 (`SatisfiesOverlapDensity`), the
bounded-Lipschitz LP estimator `psi2SeqLipBounded` converges in probability to the sharp
population partial identification bound $\psi_2^-$ on
$\mathcal{P}_L^{\mathrm{Lip}} \cap \mathcal{P}_{\ell, u}^{\mathrm{bdd}}$, without assuming
compactness or supremum attainment. -/
theorem psi2SeqLipBounded_tendstoInMeasure [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀] {π_b π_e μ₀ : 𝒳 → ℝ}
    {μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ} {L l u : ℝ}
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hY₀ : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc l u)
    (hcons : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b μ₀ μ_hat)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint_πe : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1) P₀) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      (psi2SeqLipBounded π_b π_e μ_hat L l) atTop
      (fun _ ↦ psi2Inf (lipBoundedFamily π_b P₀ L l u) π_b π_e) := by
  have hπb_nn : ∀ x, 0 ≤ π_b x := fun x ↦ (hπ_Icc x).1
  rw [psi2Inf_lipBoundedFamily_eq hLip₀ hμ₀ hY₀ hdens hov hL hπb hπe hπb_nn hπe_nonneg hint_πe]
  have hLipOn₀ : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y :=
    fun x _ y _ ↦ by simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul x y
  have hIcc := eqOn_Icc_overlap_of_boundedFamily hπb hdens hμ₀ hLip₀.continuous.continuousOn hY₀
  rcases hov with ⟨y₀, hy₀⟩
  exact psi2SeqLipBounded_tendsto_integral hLipOn₀ ((hIcc y₀ hy₀).1.trans (hIcc y₀ hy₀).2)
    (fun y hy ↦ (hIcc y hy).2) hcons hdens ⟨y₀, hy₀⟩ hL hπb hπe hπ_Icc hπe_nonneg hint_πe

/-- Theorem 5(c), upper bound: `psi2SeqLipBoundedUpper` converges in probability to the sharp
population upper partial identification bound $\psi_2^+$ on
$\mathcal{P}_L^{\mathrm{Lip}} \cap \mathcal{P}_{\ell, u}^{\mathrm{bdd}}$. -/
theorem psi2SeqLipBoundedUpper_tendstoInMeasure [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀] {π_b π_e μ₀ : 𝒳 → ℝ}
    {μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ} {L l u : ℝ}
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hY₀ : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc l u)
    (hcons : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b μ₀ μ_hat)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint_πe : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1) P₀) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      (psi2SeqLipBoundedUpper π_b π_e μ_hat L u) atTop
      (fun _ ↦ psi2Sup (lipBoundedFamily π_b P₀ L l u) π_b π_e) := by
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  have hπb_nn : ∀ x, 0 ≤ π_b x := fun x ↦ (hπ_Icc x).1
  rw [psi2Sup_lipBoundedFamily_eq hLip₀ hμ₀ hY₀ hdens hov hL hπb hπe hπb_nn hπe_nonneg hint_πe]
  have hLipOn_neg : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b,
      |(-μ₀ x) - (-μ₀ y)| ≤ L * dist x y := fun x _ y _ ↦ by
    rw [show (-μ₀ x) - (-μ₀ y) = -(μ₀ x - μ₀ y) by ring, abs_neg]
    simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul x y
  have hIcc := eqOn_Icc_overlap_of_boundedFamily hπb hdens hμ₀ hLip₀.continuous.continuousOn hY₀
  rcases hov with ⟨y₀, hy₀⟩
  have hlu : -u ≤ -l := neg_le_neg ((hIcc y₀ hy₀).1.trans (hIcc y₀ hy₀).2)
  have hcons_neg : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b (fun x ↦ -μ₀ x) (fun n ω x ↦ -μ_hat n ω x) := by
    rw [satisfiesOverlapConsistency_def] at hcons ⊢
    intro ε hε
    refine (hcons ε hε).congr fun n ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [show -μ_hat n ω x - -μ₀ x = -(μ_hat n ω x - μ₀ x) by ring, abs_neg]
  have hlow := psi2SeqLipBounded_tendsto_integral hLipOn_neg hlu
    (fun y hy ↦ neg_le_neg (hIcc y hy).1) hcons_neg hdens ⟨y₀, hy₀⟩ hL hπb hπe hπ_Icc
    hπe_nonneg hint_πe
  have hint_eq : ∫ z, π_e z.1 * mcShaneBoundedUpper π_b μ₀ L u z.1 * noOverlapInd π_b z.1 ∂P₀ =
      -∫ z, π_e z.1 * mcShaneBoundedLower π_b (fun x ↦ -μ₀ x) L (-u) z.1 *
        noOverlapInd π_b z.1 ∂P₀ := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [mcShaneBoundedUpper_eq_neg_mcShaneBoundedLower]; ring
  rw [hint_eq]
  refine (tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε ↦ ?_)
  have ht := (tendstoInMeasure_iff_measureReal_norm.mp hlow) ε hε
  refine ht.congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, psi2SeqLipBoundedUpper_apply,
    psi2HatLipBoundedUpper_eq_neg, psi2SeqLipBounded_apply]
  rw [show -psi2HatLipBounded π_b π_e (fun x ↦ -μ_hat n ω x) L (-u) (fun i ↦ (ω i).1) -
      -∫ z, π_e z.1 * mcShaneBoundedLower π_b (fun x ↦ -μ₀ x) L (-u) z.1 *
        noOverlapInd π_b z.1 ∂P₀ =
      -(psi2HatLipBounded π_b π_e (fun x ↦ -μ_hat n ω x) L (-u) (fun i ↦ (ω i).1) -
        ∫ z, π_e z.1 * mcShaneBoundedLower π_b (fun x ↦ -μ₀ x) L (-u) z.1 *
          noOverlapInd π_b z.1 ∂P₀) by ring, abs_neg]

private lemma psi2SeqLip_tendsto_integral [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀] {π_b π_e μ₀ : 𝒳 → ℝ}
    {μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ} {L : ℝ}
    (hLipOn₀ : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    (hcons : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b μ₀ μ_hat)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hdist : ∃ y₁ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₁) P₀) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      (psi2SeqLip π_b π_e μ_hat L) atTop
      (fun _ ↦ ∫ z, π_e z.1 * mcShaneLower π_b μ₀ L z.1 * noOverlapInd π_b z.1 ∂P₀) := by
  have hPX_prob : IsProbabilityMeasure (P₀.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  rcases hπe_bdd with ⟨C_raw, hC_raw⟩
  let C : ℝ := max C_raw 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC_bdd : ∀ x, π_e x ≤ C := fun x ↦ (hC_raw x).trans (le_max_left _ _)
  rcases hdist with ⟨y₁, hy₁_int⟩
  rcases hov with ⟨y₀, hy₀⟩
  rcases exists_countable_dense_overlap hπb ⟨y₀, hy₀⟩ hdens with ⟨q, hq_ov, hq_dense⟩
  let w : 𝒳 → ℝ := fun x ↦ π_e x * noOverlapInd π_b x
  have hw_meas : Measurable w := hπe.mul (measurable_noOverlapInd hπb)
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ mul_nonneg (hπe_nonneg x) (noOverlapInd_nonneg π_b x)
  have hw_le (x : 𝒳) : w x ≤ C := by
    calc π_e x * noOverlapInd π_b x ≤ C * 1 :=
          mul_le_mul (hC_bdd x) (noOverlapInd_le_one π_b x) (noOverlapInd_nonneg π_b x) hC_nn
      _ = C := mul_one C
  have hw_int : Integrable (fun z : 𝒳 × ℝ ↦ w z.1) P₀ :=
    (integrable_const C).mono'
      ((hw_meas.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn z.1)]; exact hw_le z.1)
  have hdist_q0 : Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 (q 0)) P₀ := by
    refine (hy₁_int.add (integrable_const (dist y₁ (q 0)))).mono'
      (((continuous_id.dist continuous_const).measurable.comp
        measurable_fst).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
        exact dist_triangle z.1 y₁ (q 0))
  let target : 𝒳 → ℝ := fun x ↦ π_e x * mcShaneLower π_b μ₀ L x * noOverlapInd π_b x
  have hmc_meas : Measurable (mcShaneLower π_b μ₀ L) :=
    measurable_mcShaneLower ⟨y₀, hy₀⟩ hL hLipOn₀
  have hmc_lip : LipschitzWith L.toNNReal (mcShaneLower π_b μ₀ L) :=
    lipschitzWith_mcShaneLower ⟨y₀, hy₀⟩ hL hLipOn₀
  have htarget_meas : Measurable target := (hπe.mul hmc_meas).mul (measurable_noOverlapInd hπb)
  have htarget_int : Integrable (fun z : 𝒳 × ℝ ↦ target z.1) P₀ := by
    refine (((integrable_const |mcShaneLower π_b μ₀ L (q 0)|).add
      (hdist_q0.const_mul L)).const_mul C).mono'
      ((htarget_meas.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have h1 : |mcShaneLower π_b μ₀ L z.1 - mcShaneLower π_b μ₀ L (q 0)| ≤ L * dist z.1 (q 0) := by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hmc_lip.dist_le_mul z.1 (q 0)
    have h2 : |mcShaneLower π_b μ₀ L z.1| ≤ |mcShaneLower π_b μ₀ L (q 0)| + L * dist z.1 (q 0) :=
      by linarith [abs_sub_abs_le_abs_sub (mcShaneLower π_b μ₀ L z.1) (mcShaneLower π_b μ₀ L (q 0))]
    dsimp only [target, Pi.add_apply]
    have hrew : π_e z.1 * mcShaneLower π_b μ₀ L z.1 * noOverlapInd π_b z.1 =
        w z.1 * mcShaneLower π_b μ₀ L z.1 := by dsimp [w]; ring
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_nonneg (hw_nn z.1)]
    exact mul_le_mul (hw_le z.1) h2 (abs_nonneg _) hC_nn
  refine tendstoInMeasure_of_wlln_sandwich hπb hπ_Icc htarget_meas htarget_int hw_meas hw_nn
    hw_int fun δ hδ ↦ ?_
  let F_M (M : ℕ) (z : 𝒳 × ℝ) : ℝ :=
    w z.1 * (mcShaneLower π_b μ₀ L z.1 - finMcShaneLower q μ₀ L M z.1)
  have hFM_nn (M : ℕ) (z : 𝒳 × ℝ) : 0 ≤ F_M M z :=
    mul_nonneg (hw_nn z.1) (sub_nonneg.mpr (finMcShaneLower_le_mcShaneLower hq_ov hL hLipOn₀ M z.1))
  have hmc_q0 : mcShaneLower π_b μ₀ L (q 0) = μ₀ (q 0) :=
    mcShaneLower_eqOn hL hLipOn₀ (hq_ov 0)
  have hFM_le (M : ℕ) (z : 𝒳 × ℝ) : ‖F_M M z‖ ≤ C * (2 * L * dist z.1 (q 0)) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hFM_nn M z)]
    have h1 : mcShaneLower π_b μ₀ L z.1 ≤ μ₀ (q 0) + L * dist z.1 (q 0) := by
      have hlip : |mcShaneLower π_b μ₀ L z.1 - mcShaneLower π_b μ₀ L (q 0)| ≤
          L * dist z.1 (q 0) := by
        simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hmc_lip.dist_le_mul z.1 (q 0)
      rw [hmc_q0] at hlip
      linarith [(abs_sub_le_iff.mp hlip).1]
    have h2 : μ₀ (q 0) - L * dist z.1 (q 0) ≤ finMcShaneLower q μ₀ L M z.1 :=
      le_finMcShaneLower (Nat.zero_le M) z.1
    exact mul_le_mul (hw_le z.1) (by linarith)
      (sub_nonneg.mpr (finMcShaneLower_le_mcShaneLower hq_ov hL hLipOn₀ M z.1)) hC_nn
  have hFM_meas (M : ℕ) : AEStronglyMeasurable (F_M M) P₀ :=
    ((hw_meas.mul (hmc_meas.sub (measurable_finMcShaneLower q μ₀ L M))).comp
      measurable_fst).aestronglyMeasurable
  have hFM_tend (z : 𝒳 × ℝ) : Tendsto (fun M ↦ F_M M z) atTop (𝓝 0) := by
    have ht : Tendsto (fun M ↦ F_M M z) atTop
        (𝓝 (w z.1 * (mcShaneLower π_b μ₀ L z.1 - mcShaneLower π_b μ₀ L z.1))) :=
      tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (tendsto_finMcShaneLower hq_ov hq_dense hL hLipOn₀ z.1))
    simpa only [sub_self, mul_zero] using ht
  have hdom_int : Integrable (fun z : 𝒳 × ℝ ↦ C * (2 * L * dist z.1 (q 0))) P₀ :=
    (hdist_q0.const_mul (2 * L)).const_mul C
  have hdct : Tendsto (fun M ↦ ∫ z, F_M M z ∂P₀) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence
      (fun z ↦ C * (2 * L * dist z.1 (q 0))) hFM_meas hdom_int
      (fun M ↦ Eventually.of_forall (hFM_le M)) (Eventually.of_forall hFM_tend)
  rcases (Metric.tendsto_atTop.mp hdct) δ hδ with ⟨M₀, hM₀⟩
  have hIM₀ : ∫ z, F_M M₀ z ∂P₀ < δ := by
    have h := hM₀ M₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hFM_nn M₀))] at h
  let r : ℝ := δ / (4 * (L + 1))
  have hr_pos : 0 < r := by positivity
  let rem : 𝒳 → ℝ := fun x ↦ w x * (mcShaneLower π_b μ₀ L x - finMcShaneLower q μ₀ L M₀ x)
  let Bad (n : ℕ) : Set (ℕ → 𝒳 × Bool × ℝ) :=
    {ω | ∃ x ∈ overlapSet π_b, δ / 2 ≤ |μ_hat n ω x - μ₀ x|} ∪
    {ω | ∃ m ∈ Finset.range (M₀ + 1), ∀ j : Fin n,
      ¬ (0 < π_b (ω j).1 ∧ dist (q m) (ω j).1 ≤ r)}
  have hBad_tend : Tendsto (fun n ↦
      (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real (Bad n)) atTop (𝓝 0) := by
    have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
    rw [satisfiesOverlapConsistency_def] at hcons
    have hsum : Tendsto (fun n ↦
        (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real
          {ω | ∃ x ∈ overlapSet π_b, δ / 2 ≤ |μ_hat n ω x - μ₀ x|} +
        (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real
          {ω | ∃ m ∈ Finset.range (M₀ + 1), ∀ j : Fin n,
            ¬ (0 < π_b (ω j).1 ∧ dist (q m) (ω j).1 ≤ r)}) atTop (𝓝 0) := by
      simpa using (hcons (δ / 2) (half_pos hδ)).add
        (finset_balls_miss_tendsto_zero hπb hπ_Icc hdens hq_ov M₀ hr_pos)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_union_le _ _
  have hrem_meas : Measurable rem :=
    hw_meas.mul (hmc_meas.sub (measurable_finMcShaneLower q μ₀ L M₀))
  have hrem_int : Integrable (fun z : 𝒳 × ℝ ↦ rem z.1) P₀ :=
    hdom_int.mono' ((hrem_meas.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall (hFM_le M₀))
  refine ⟨rem, Bad, hrem_meas, fun x ↦ hFM_nn M₀ (x, 0), hrem_int, hIM₀, hBad_tend,
    fun n hn ω hnotBad ↦ ?_⟩
  simp only [Bad, Set.mem_union, not_or, Set.mem_ofPred_eq] at hnotBad
  rcases hnotBad with ⟨hgood_mu, hgood_balls⟩
  push Not at hgood_mu hgood_balls
  let Xn : Fin n → 𝒳 := fun i ↦ (ω i).1
  rcases hgood_balls 0 (Finset.mem_range.mpr (by omega)) with ⟨j₀, hj₀_pos, _⟩
  have hov_n : ∃ j : Fin n, 0 < π_b (Xn j) := ⟨j₀, hj₀_pos⟩
  have hpt (i : Fin n) :
      |lpPointwiseLower π_b (μ_hat n ω) L Xn i - mcShaneLower π_b μ₀ L (Xn i)| ≤
        (mcShaneLower π_b μ₀ L (Xn i) - finMcShaneLower q μ₀ L M₀ (Xn i)) + δ := by
    have h1 : |lpPointwiseLower π_b (μ_hat n ω) L Xn i - lpPointwiseLower π_b μ₀ L Xn i| ≤ δ / 2 :=
      abs_lpPointwiseLower_sub_le hov_n i fun j hj ↦
        (hgood_mu (Xn j) (mem_overlapSet_iff.mpr hj)).le
    have hle_mc : lpPointwiseLower π_b μ₀ L Xn i ≤ mcShaneLower π_b μ₀ L (Xn i) :=
      lpPointwiseLower_le hov_n fun j hj ↦
        le_mcShaneLower ⟨y₀, hy₀⟩ hL hLipOn₀ (mem_overlapSet_iff.mpr hj)
    have hge_fin := finMcShaneLower_le_lpPointwiseLower_of_balls (X := Xn) hq_ov hL hLipOn₀
      hgood_balls i
    have h2Lr_le : 2 * L * r ≤ δ / 2 := by
      calc 2 * L * r = 2 * L * (δ / (4 * (L + 1))) := rfl
        _ ≤ 2 * (L + 1) * (δ / (4 * (L + 1))) := by gcongr; linarith
        _ = δ / 2 := by field_simp; ring
    have h2 : |lpPointwiseLower π_b μ₀ L Xn i - mcShaneLower π_b μ₀ L (Xn i)| ≤
        (mcShaneLower π_b μ₀ L (Xn i) - finMcShaneLower q μ₀ L M₀ (Xn i)) + δ / 2 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_mc)]
      linarith
    linarith [abs_sub_le (lpPointwiseLower π_b (μ_hat n ω) L Xn i)
      (lpPointwiseLower π_b μ₀ L Xn i) (mcShaneLower π_b μ₀ L (Xn i))]
  have h1 : (∑ i ∈ Finset.range n, target (ω i).1) / n =
      (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (Xn i) * mcShaneLower π_b μ₀ L (Xn i) *
        noOverlapInd π_b (Xn i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ target (ω k).1) n, div_eq_inv_mul]
  have h2 : (∑ i ∈ Finset.range n, rem (ω i).1) / n =
      (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (Xn i) * noOverlapInd π_b (Xn i) *
        (mcShaneLower π_b μ₀ L (Xn i) - finMcShaneLower q μ₀ L M₀ (Xn i)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ rem (ω k).1) n, div_eq_inv_mul]
  have h3 : (∑ i ∈ Finset.range n, w (ω i).1) / n =
      (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (Xn i) * noOverlapInd π_b (Xn i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ w (ω k).1) n, div_eq_inv_mul]
  rw [psi2SeqLip_apply, psi2HatLip_def, h1, h2, h3]
  exact sample_avg_diff_bound hπe_nonneg hpt

/-- Theorem 2(c), lower bound (`\label{thm:mu_hat_lip}`(c), `contents/estimator.tex:180`):
under Assumptions 2 (`SatisfiesOverlapConsistency`) and 3 (`SatisfiesOverlapDensity`), the
Lipschitz LP estimator `psi2SeqLip` converges in probability to the sharp population partial
identification bound $\psi_2^-$ on $\mathcal{P}_L^{\mathrm{Lip}}$, without assuming compactness or
supremum attainment. -/
theorem psi2SeqLip_tendstoInMeasure [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀] {π_b π_e μ₀ : 𝒳 → ℝ}
    {μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ} {L : ℝ}
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hcons : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b μ₀ μ_hat)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hdist : ∃ y₀ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₀) P₀) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      (psi2SeqLip π_b π_e μ_hat L) atTop
      (fun _ ↦ psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) := by
  have hπb_nn : ∀ x, 0 ≤ π_b x := fun x ↦ (hπ_Icc x).1
  rw [psi2Inf_lipschitzFamily_eq hLip₀ hμ₀ hdens hov hL hπb hπe hπb_nn hπe_nonneg hπe_bdd hdist]
  have hLipOn₀ : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y :=
    fun x _ y _ ↦ by simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul x y
  exact psi2SeqLip_tendsto_integral hLipOn₀ hcons hdens hov hL hπb hπe hπ_Icc hπe_nonneg hπe_bdd
    hdist

/-- Theorem 2(c), upper bound: `psi2SeqLipUpper` converges in probability to the sharp population
upper partial identification bound $\psi_2^+$ on $\mathcal{P}_L^{\mathrm{Lip}}$. -/
theorem psi2SeqLipUpper_tendstoInMeasure [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀] {π_b π_e μ₀ : 𝒳 → ℝ}
    {μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ} {L : ℝ}
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hcons : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b μ₀ μ_hat)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hdist : ∃ y₀ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₀) P₀) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      (psi2SeqLipUpper π_b π_e μ_hat L) atTop
      (fun _ ↦ psi2Sup (lipschitzFamily π_b P₀ L) π_b π_e) := by
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  have hπb_nn : ∀ x, 0 ≤ π_b x := fun x ↦ (hπ_Icc x).1
  rw [psi2Sup_lipschitzFamily_eq hLip₀ hμ₀ hdens hov hL hπb hπe hπb_nn hπe_nonneg hπe_bdd hdist]
  have hLipOn_neg : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b,
      |(-μ₀ x) - (-μ₀ y)| ≤ L * dist x y := fun x _ y _ ↦ by
    rw [show (-μ₀ x) - (-μ₀ y) = -(μ₀ x - μ₀ y) by ring, abs_neg]
    simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul x y
  have hcons_neg : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b (fun x ↦ -μ₀ x) (fun n ω x ↦ -μ_hat n ω x) := by
    rw [satisfiesOverlapConsistency_def] at hcons ⊢
    intro ε hε
    refine (hcons ε hε).congr fun n ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [show -μ_hat n ω x - -μ₀ x = -(μ_hat n ω x - μ₀ x) by ring, abs_neg]
  have hlow := psi2SeqLip_tendsto_integral hLipOn_neg hcons_neg hdens hov hL hπb hπe hπ_Icc
    hπe_nonneg hπe_bdd hdist
  have hint_eq : ∫ z, π_e z.1 * mcShaneUpper π_b μ₀ L z.1 * noOverlapInd π_b z.1 ∂P₀ =
      -∫ z, π_e z.1 * mcShaneLower π_b (fun x ↦ -μ₀ x) L z.1 * noOverlapInd π_b z.1 ∂P₀ := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [mcShaneUpper_eq_neg_mcShaneLower]; ring
  rw [hint_eq]
  refine (tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε ↦ ?_)
  have ht := (tendstoInMeasure_iff_measureReal_norm.mp hlow) ε hε
  refine ht.congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, psi2SeqLipUpper_apply, psi2HatLipUpper_eq_neg,
    psi2SeqLip_apply]
  rw [show -psi2HatLip π_b π_e (fun x ↦ -μ_hat n ω x) L (fun i ↦ (ω i).1) -
      -∫ z, π_e z.1 * mcShaneLower π_b (fun x ↦ -μ₀ x) L z.1 * noOverlapInd π_b z.1 ∂P₀ =
      -(psi2HatLip π_b π_e (fun x ↦ -μ_hat n ω x) L (fun i ↦ (ω i).1) -
        ∫ z, π_e z.1 * mcShaneLower π_b (fun x ↦ -μ₀ x) L z.1 * noOverlapInd π_b z.1 ∂P₀)
      by ring, abs_neg]

end ConsistencyProofs

/-! ### Boundedness of partial identification families and asymptotic interval coverage -/

section IntervalCoverage

variable {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]

omit [BorelSpace 𝒳] in
/-- `BddBelow` for $\psi_2$ over `lipBoundedFamily`. -/
theorem bddBelow_psi2_lipBoundedFamily {P₀ : Measure (𝒳 × ℝ)} {π_b π_e : 𝒳 → ℝ} {L l u : ℝ}
    (hπb : Measurable π_b) (hπe : Measurable π_e) (hπb_nn : ∀ x, 0 ≤ π_b x)
    (hπe_nn : ∀ x, 0 ≤ π_e x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) :
    BddBelow ((fun Q ↦ psi2 Q π_b π_e) '' lipBoundedFamily π_b P₀ L l u) :=
  (bddBelow_psi2_boundedFamily (l := l) (u := u) hπb hπe hπb_nn hπe_nn hint).mono
    (Set.image_mono fun _ hQ ↦ (mem_lipBoundedFamily_iff.mp hQ).2)

omit [BorelSpace 𝒳] in
/-- `BddAbove` for $\psi_2$ over `lipBoundedFamily`. -/
theorem bddAbove_psi2_lipBoundedFamily {P₀ : Measure (𝒳 × ℝ)} {π_b π_e : 𝒳 → ℝ} {L l u : ℝ}
    (hπb : Measurable π_b) (hπe : Measurable π_e) (hπb_nn : ∀ x, 0 ≤ π_b x)
    (hπe_nn : ∀ x, 0 ≤ π_e x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀) :
    BddAbove ((fun Q ↦ psi2 Q π_b π_e) '' lipBoundedFamily π_b P₀ L l u) :=
  (bddAbove_psi2_boundedFamily (l := l) (u := u) hπb hπe hπb_nn hπe_nn hint).mono
    (Set.image_mono fun _ hQ ↦ (mem_lipBoundedFamily_iff.mp hQ).2)

private lemma psi2_lipschitzFamily_bounds {P₀ P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀]
    {π_b π_e μ₀ : 𝒳 → ℝ} {L : ℝ} (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L) (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπb_nn : ∀ x, 0 ≤ π_b x) (hπe_nn : ∀ x, 0 ≤ π_e x) (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hdist : ∃ y₀ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₀) P₀)
    (hP : P ∈ lipschitzFamily π_b P₀ L) :
    ∫ z, π_e z.1 * mcShaneLower π_b μ₀ L z.1 * noOverlapInd π_b z.1 ∂P₀ ≤ psi2 P π_b π_e ∧
      psi2 P π_b π_e ≤ ∫ z, π_e z.1 * mcShaneUpper π_b μ₀ L z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  rcases hπe_bdd with ⟨C_raw, hC_raw⟩
  let C : ℝ := max C_raw 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC : ∀ x, π_e x ≤ C := fun x ↦ (hC_raw x).trans (le_max_left _ _)
  rcases hdist with ⟨y₁, hy₁_int⟩
  rcases hov with ⟨y₀, hy₀⟩
  rcases mem_lipschitzFamily_iff.mp hP with ⟨hP_prob, hP_cons, μ_P, hμP_lip, hμP_cm⟩
  have : IsProbabilityMeasure P := hP_prob
  rcases Eq.mp (hasCondMean_def P μ_P) hμP_cm with ⟨hμP_meas, hμP_snd, hμP_ce⟩
  have hfst := hP_cons.map_fst_eq hπb hπb_nn
  have hov_eq := eqOn_overlap_of_isConsistentWith hπb hP_cons hdens hμP_cm hμ₀
    hμP_lip.continuous.continuousOn hLip₀.continuous.continuousOn
  have hLipOn₀ : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y :=
    fun x _ y _ ↦ by simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul x y
  have hlow_meas := measurable_mcShaneLower ⟨y₀, hy₀⟩ hL hLipOn₀
  have hupp_meas := measurable_mcShaneUpper ⟨y₀, hy₀⟩ hL hLipOn₀
  have hlow_lip := lipschitzWith_mcShaneLower ⟨y₀, hy₀⟩ hL hLipOn₀
  have hupp_lip := lipschitzWith_mcShaneUpper ⟨y₀, hy₀⟩ hL hLipOn₀
  have hint_lip_P₀ {μ : 𝒳 → ℝ} (hm : Measurable μ) (hl : LipschitzWith L.toNNReal μ) :
      Integrable (fun z : 𝒳 × ℝ ↦ μ z.1) P₀ := by
    refine ((integrable_const (|μ y₀| + L * dist y₁ y₀)).add (hy₁_int.const_mul L)).mono'
      ((hm.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have h1 : |μ z.1 - μ y₀| ≤ L * dist z.1 y₀ := by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hl.dist_le_mul z.1 y₀
    have h2 := mul_le_mul_of_nonneg_left (dist_triangle z.1 y₁ y₀) hL
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    linarith [(abs_sub_abs_le_abs_sub (μ z.1) (μ y₀)).trans h1]
  have hw_bd (z : 𝒳 × ℝ) : π_e z.1 * noOverlapInd π_b z.1 ≤ C := by
    simpa only [mul_one] using
      mul_le_mul (hC z.1) (noOverlapInd_le_one π_b z.1) (noOverlapInd_nonneg π_b z.1) hC_nn
  have hint_fst_P {μ : 𝒳 → ℝ} (hm : Measurable μ) (hi : Integrable (fun z : 𝒳 × ℝ ↦ μ z.1) P₀) :
      Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * μ z.1 * noOverlapInd π_b z.1) P := by
    have hi_fst : Integrable μ (P₀.map Prod.fst) :=
      (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mpr hi
    rw [← hfst] at hi_fst
    have hi_P : Integrable (fun z : 𝒳 × ℝ ↦ μ z.1) P :=
      (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp hi_fst
    refine (hi_P.norm.const_mul C).mono'
      (((hπe.mul hm).mul (measurable_noOverlapInd hπb)).comp measurable_fst
        |>.stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show π_e z.1 * μ z.1 * noOverlapInd π_b z.1 =
      (π_e z.1 * noOverlapInd π_b z.1) * μ z.1 by ring, abs_mul,
      abs_of_nonneg (mul_nonneg (hπe_nn z.1) (noOverlapInd_nonneg π_b z.1))]
    exact mul_le_mul (hw_bd z) le_rfl (abs_nonneg _) hC_nn
  have hint_Y_P : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * (π_e z.1 * noOverlapInd π_b z.1)) P := by
    refine (hμP_snd.norm.const_mul C).mono'
      ((measurable_snd.mul ((hπe.mul (measurable_noOverlapInd hπb)).comp
        measurable_fst)).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm z.2 _, abs_mul,
      abs_of_nonneg (mul_nonneg (hπe_nn z.1) (noOverlapInd_nonneg π_b z.1))]
    exact mul_le_mul (hw_bd z) le_rfl (abs_nonneg _) hC_nn
  have hpsi2_eq : psi2 P π_b π_e =
      ∫ z, π_e z.1 * μ_P z.1 * noOverlapInd π_b z.1 ∂P := by
    rw [psi2_def]
    have hrew1 : (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1 * noOverlapInd π_b z.1) =
        fun z ↦ z.2 * (π_e z.1 * noOverlapInd π_b z.1) := by ext z; ring
    have hrew2 : (fun z : 𝒳 × ℝ ↦ μ_P z.1 * (π_e z.1 * noOverlapInd π_b z.1)) =
        fun z ↦ π_e z.1 * μ_P z.1 * noOverlapInd π_b z.1 := by ext z; ring
    rw [hrew1, hμP_cm.integral_mul_eq (g := fun x ↦ π_e x * noOverlapInd π_b x)
      (hπe.mul (measurable_noOverlapInd hπb)) hint_Y_P, hrew2]
  have hint_μP : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * μ_P z.1 * noOverlapInd π_b z.1) P := by
    have hce_int : Integrable (fun z : 𝒳 × ℝ ↦ μ_P z.1) P := integrable_condExp.congr hμP_ce
    refine (hce_int.norm.const_mul C).mono'
      (((hπe.mul hμP_meas).mul (measurable_noOverlapInd hπb)).comp
        measurable_fst |>.stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show π_e z.1 * μ_P z.1 * noOverlapInd π_b z.1 =
      (π_e z.1 * noOverlapInd π_b z.1) * μ_P z.1 by ring, abs_mul,
      abs_of_nonneg (mul_nonneg (hπe_nn z.1) (noOverlapInd_nonneg π_b z.1))]
    exact mul_le_mul (hw_bd z) le_rfl (abs_nonneg _) hC_nn
  have htr {μ : 𝒳 → ℝ} (hm : Measurable μ) :
      ∫ z, π_e z.1 * μ z.1 * noOverlapInd π_b z.1 ∂P₀ =
        ∫ z, π_e z.1 * μ z.1 * noOverlapInd π_b z.1 ∂P := by
    have hm_g : Measurable (fun x : 𝒳 ↦ π_e x * μ x * noOverlapInd π_b x) :=
      (hπe.mul hm).mul (measurable_noOverlapInd hπb)
    rw [integral_comp_fst_eq hm_g, ← hfst, ← integral_comp_fst_eq hm_g]
  rw [hpsi2_eq, htr hlow_meas, htr hupp_meas]
  refine ⟨integral_mono (hint_fst_P hlow_meas (hint_lip_P₀ hlow_meas hlow_lip)) hint_μP
      fun z ↦ ?_,
    integral_mono hint_μP (hint_fst_P hupp_meas (hint_lip_P₀ hupp_meas hupp_lip))
      fun z ↦ ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hπe_nn z.1))
      (noOverlapInd_nonneg π_b z.1)
    refine mcShaneLower_le ⟨y₀, hy₀⟩ fun y hy ↦ ?_
    have h1 : |μ_P y - μ_P z.1| ≤ L * dist y z.1 := by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hμP_lip.dist_le_mul y z.1
    rw [hov_eq hy, dist_comm] at h1
    linarith [(abs_sub_le_iff.mp h1).1]
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hπe_nn z.1))
      (noOverlapInd_nonneg π_b z.1)
    refine le_mcShaneUpper ⟨y₀, hy₀⟩ fun y hy ↦ ?_
    have h1 : |μ_P z.1 - μ_P y| ≤ L * dist z.1 y := by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hμP_lip.dist_le_mul z.1 y
    rw [hov_eq hy] at h1
    linarith [(abs_sub_le_iff.mp h1).1]

/-- `BddBelow` for $\psi_2$ over `lipschitzFamily`. -/
theorem bddBelow_psi2_lipschitzFamily {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀]
    {π_b π_e μ₀ : 𝒳 → ℝ} {L : ℝ} (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L) (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπb_nn : ∀ x, 0 ≤ π_b x) (hπe_nn : ∀ x, 0 ≤ π_e x) (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hdist : ∃ y₀ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₀) P₀) :
    BddBelow ((fun Q ↦ psi2 Q π_b π_e) '' lipschitzFamily π_b P₀ L) :=
  ⟨_, by rintro _ ⟨P, hP, rfl⟩; exact (psi2_lipschitzFamily_bounds hLip₀ hμ₀ hdens hov hL hπb hπe
    hπb_nn hπe_nn hπe_bdd hdist hP).1⟩

/-- `BddAbove` for $\psi_2$ over `lipschitzFamily`. -/
theorem bddAbove_psi2_lipschitzFamily {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀]
    {π_b π_e μ₀ : 𝒳 → ℝ} {L : ℝ} (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L) (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπb_nn : ∀ x, 0 ≤ π_b x) (hπe_nn : ∀ x, 0 ≤ π_e x) (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hdist : ∃ y₀ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₀) P₀) :
    BddAbove ((fun Q ↦ psi2 Q π_b π_e) '' lipschitzFamily π_b P₀ L) :=
  ⟨_, by rintro _ ⟨P, hP, rfl⟩; exact (psi2_lipschitzFamily_bounds hLip₀ hμ₀ hdens hov hL hπb hπe
    hπb_nn hπe_nn hπe_bdd hdist hP).2⟩

/-- Asymptotic coverage of the bounded-Lipschitz partial identification interval
$[\hat{\psi}_1 + \hat{\psi}_2^- - \epsilon, \hat{\psi}_1 + \hat{\psi}_2^+ + \epsilon]$ combining
Theorem 1 (`interval_consistency`), IPW consistency, and Theorem 5(b,c). -/
theorem lipBounded_interval_consistency {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀]
    {π_b π_e μ₀ : 𝒳 → ℝ} {μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ} {L l u : ℝ}
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hY₀ : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc l u)
    (hcons : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b μ₀ μ_hat)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) P₀)
    (hint_πe : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1) P₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real {ω |
      ipwSeqEstimator π_b π_e n ω + psi2SeqLipBounded π_b π_e μ_hat L l n ω - ε ≤
          psi P₀ π_e ∧
        psi P₀ π_e ≤
          ipwSeqEstimator π_b π_e n ω + psi2SeqLipBoundedUpper π_b π_e μ_hat L u n ω + ε})
      atTop (𝓝 1) := by
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  have hπb_nn : ∀ x, 0 ≤ π_b x := fun x ↦ (hπ_Icc x).1
  have hP₀_mem : P₀ ∈ lipBoundedFamily π_b P₀ L l u :=
    mem_lipBoundedFamily_iff.mpr ⟨mem_lipschitzFamily_iff.mpr
      ⟨inferInstance, isConsistentWith_refl π_b P₀, ⟨μ₀, hLip₀, hμ₀⟩⟩,
      mem_boundedFamily_iff.mpr ⟨inferInstance, isConsistentWith_refl π_b P₀, hY₀⟩⟩
  have hint_noov : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * noOverlapInd π_b z.1) P₀ :=
    (hint_πe.bdd_mul ((measurable_noOverlapInd hπb).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (noOverlapInd_nonneg π_b z.1)]
        exact noOverlapInd_le_one π_b z.1)).congr
      (Eventually.of_forall fun z ↦ by simp only [Function.comp_apply]; ring)
  exact interval_consistency hP₀_mem
    (bddBelow_psi2_lipBoundedFamily hπb hπe hπb_nn hπe_nonneg hint_noov)
    (bddAbove_psi2_lipBoundedFamily hπb hπe hπb_nn hπe_nonneg hint_noov)
    hπb hπb_nn hint
    (ipwSeqEstimator_tendstoInMeasure hπb hπe hπ_Icc (integrable_mul_overlapInd hπb hint))
    (psi2SeqLipBounded_tendstoInMeasure hLip₀ hμ₀ hY₀ hcons hdens hov hL hπb hπe hπ_Icc
      hπe_nonneg hint_πe)
    (psi2SeqLipBoundedUpper_tendstoInMeasure hLip₀ hμ₀ hY₀ hcons hdens hov hL hπb hπe hπ_Icc
      hπe_nonneg hint_πe)
    hε

/-- Asymptotic coverage of the unbounded Lipschitz partial identification interval
$[\hat{\psi}_1 + \hat{\psi}_2^- - \epsilon, \hat{\psi}_1 + \hat{\psi}_2^+ + \epsilon]$ combining
Theorem 1 (`interval_consistency`), IPW consistency, and Theorem 2(b,c). -/
theorem lip_interval_consistency {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀]
    {π_b π_e μ₀ : 𝒳 → ℝ} {μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ} {L : ℝ}
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hcons : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b μ₀ μ_hat)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) P₀)
    (hdist : ∃ y₀ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₀) P₀)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real {ω |
      ipwSeqEstimator π_b π_e n ω + psi2SeqLip π_b π_e μ_hat L n ω - ε ≤ psi P₀ π_e ∧
        psi P₀ π_e ≤
          ipwSeqEstimator π_b π_e n ω + psi2SeqLipUpper π_b π_e μ_hat L n ω + ε})
      atTop (𝓝 1) := by
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  have hπb_nn : ∀ x, 0 ≤ π_b x := fun x ↦ (hπ_Icc x).1
  have hP₀_mem : P₀ ∈ lipschitzFamily π_b P₀ L :=
    mem_lipschitzFamily_iff.mpr ⟨inferInstance, isConsistentWith_refl π_b P₀, ⟨μ₀, hLip₀, hμ₀⟩⟩
  exact interval_consistency hP₀_mem
    (bddBelow_psi2_lipschitzFamily hLip₀ hμ₀ hdens hov hL hπb hπe hπb_nn hπe_nonneg hπe_bdd hdist)
    (bddAbove_psi2_lipschitzFamily hLip₀ hμ₀ hdens hov hL hπb hπe hπb_nn hπe_nonneg hπe_bdd hdist)
    hπb hπb_nn hint
    (ipwSeqEstimator_tendstoInMeasure hπb hπe hπ_Icc (integrable_mul_overlapInd hπb hint))
    (psi2SeqLip_tendstoInMeasure hLip₀ hμ₀ hcons hdens hov hL hπb hπe hπ_Icc hπe_nonneg hπe_bdd
      hdist)
    (psi2SeqLipUpper_tendstoInMeasure hLip₀ hμ₀ hcons hdens hov hL hπb hπe hπ_Icc hπe_nonneg
      hπe_bdd hdist)
    hε

/-- Appendix B (`contents/nn.tex:17`) asymptotic validity of the nearest-neighbor conservative
partial identification interval: replacing `psi2HatLip` by `nnConsEst` (and `psi2HatLipUpper` by
its upper nearest-neighbor counterpart) widens the interval whenever at least one overlap point is
observed, hence still covers $\psi(P_0)$ with probability tending to $1$. -/
theorem nnCons_interval_consistency {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀]
    {π_b π_e μ₀ : 𝒳 → ℝ} {μ_hat : ℕ → (ℕ → 𝒳 × Bool × ℝ) → 𝒳 → ℝ} {L : ℝ}
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hcons : SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
      π_b μ₀ μ_hat)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) P₀)
    (hdist : ∃ y₀ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₀) P₀)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real {ω |
      ipwSeqEstimator π_b π_e n ω +
          nnConsEst π_b π_e (μ_hat n ω) L (fun i : Fin n ↦ (ω i).1) - ε ≤ psi P₀ π_e ∧
        psi P₀ π_e ≤
          ipwSeqEstimator π_b π_e n ω -
            nnConsEst π_b π_e (fun x ↦ -μ_hat n ω x) L (fun i : Fin n ↦ (ω i).1) + ε})
      atTop (𝓝 1) := by
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  let P_inf : Measure (ℕ → 𝒳 × Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀
  have hexact := lip_interval_consistency hLip₀ hμ₀ hcons hdens hov hL hπb hπe hπ_Icc hπe_nonneg
    hπe_bdd hint hdist hε
  rcases hov with ⟨y₀, hy₀⟩
  have hmiss := overlap_ball_miss_prob_tendsto_zero hπb hπ_Icc hdens hy₀ zero_lt_one
  let E_cov (n : ℕ) : Set (ℕ → 𝒳 × Bool × ℝ) := {ω |
    ipwSeqEstimator π_b π_e n ω + psi2SeqLip π_b π_e μ_hat L n ω - ε ≤ psi P₀ π_e ∧
      psi P₀ π_e ≤ ipwSeqEstimator π_b π_e n ω + psi2SeqLipUpper π_b π_e μ_hat L n ω + ε}
  let E_miss (n : ℕ) : Set (ℕ → 𝒳 × Bool × ℝ) :=
    {ω | ∀ j : Fin n, ¬ (0 < π_b (ω j).1 ∧ dist y₀ (ω j).1 ≤ 1)}
  let E_nn (n : ℕ) : Set (ℕ → 𝒳 × Bool × ℝ) := {ω |
    ipwSeqEstimator π_b π_e n ω +
        nnConsEst π_b π_e (μ_hat n ω) L (fun i : Fin n ↦ (ω i).1) - ε ≤ psi P₀ π_e ∧
      psi P₀ π_e ≤ ipwSeqEstimator π_b π_e n ω -
        nnConsEst π_b π_e (fun x ↦ -μ_hat n ω x) L (fun i : Fin n ↦ (ω i).1) + ε}
  have hsub (n : ℕ) : E_cov n \ E_miss n ⊆ E_nn n := by
    rintro ω ⟨⟨hlow, hupp⟩, hnot_miss⟩
    simp only [E_miss, Set.mem_ofPred_eq] at hnot_miss
    push Not at hnot_miss
    rcases hnot_miss with ⟨j₀, hj₀_pos, _⟩
    have hov_n : ∃ j : Fin n, 0 < π_b (ω j).1 := ⟨j₀, hj₀_pos⟩
    have hnn_low := nnConsEst_le_psi2HatLip (μ_hat := μ_hat n ω) (L := L) hπe_nonneg hov_n
    have hnn_upp := nnConsEst_le_psi2HatLip (μ_hat := fun x ↦ -μ_hat n ω x) (L := L)
      hπe_nonneg hov_n
    simp only [psi2SeqLip_apply, psi2SeqLipUpper_apply, psi2HatLipUpper_eq_neg] at hlow hupp
    exact ⟨by linarith, by linarith⟩
  have hlb (n : ℕ) : P_inf.real (E_cov n) - P_inf.real (E_miss n) ≤ P_inf.real (E_nn n) := by
    have hsub_u : E_cov n ⊆ (E_cov n \ E_miss n) ∪ E_miss n :=
      fun ω hω ↦ by by_cases h : ω ∈ E_miss n <;> simp [hω, h]
    have h1 : P_inf.real (E_cov n) ≤ P_inf.real (E_cov n \ E_miss n) + P_inf.real (E_miss n) :=
      (measureReal_mono hsub_u).trans (measureReal_union_le _ _)
    linarith [measureReal_mono (μ := P_inf) (hsub n)]
  have hub (n : ℕ) : P_inf.real (E_nn n) ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := P_inf) (Set.subset_univ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hexact.sub hmiss) tendsto_const_nhds hlb hub

end IntervalCoverage

/-! ### Unconditional data-dependent estimator instantiation and joint non-vacuity -/

section ConcreteInstantiation

/-- Uniform covariate law on $[0, 1]$ paired with Lipschitz outcome $Y = X$. -/
noncomputable def unitRampLaw : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun x : ℝ ↦ (x, x))

/-- Definitional unfolding of `unitRampLaw`. -/
theorem unitRampLaw_def :
    unitRampLaw = (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun x : ℝ ↦ (x, x)) := by rfl

/-- Behavior policy equal to $1 / 2$ on $[0, 1 / 2]$ and $0$ elsewhere on $\mathbb{R}$. -/
noncomputable def unitHalfPolicy (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) (1 / 2) then 1 / 2 else 0

/-- Definitional unfolding of `unitHalfPolicy`. -/
theorem unitHalfPolicy_def (x : ℝ) :
    unitHalfPolicy x = if x ∈ Set.Icc (0 : ℝ) (1 / 2) then 1 / 2 else 0 := by rfl

/-- `unitRampLaw` is a probability measure. -/
theorem isProbabilityMeasure_unitRampLaw : IsProbabilityMeasure unitRampLaw := by
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  have h01 : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr h01

/-- Data-dependent clipped regression estimator on $[0, 1]$ shifting $x \mapsto x$ by the sample
IPW residual $4 \hat{\psi}_{1,n} - 1 / 2$. -/
noncomputable def ipwShiftEst (n : ℕ) (ω : ℕ → ℝ × Bool × ℝ) (x : ℝ) : ℝ :=
  max 0 (min 1 (x + (4 * ipwSeqEstimator unitHalfPolicy (fun _ ↦ 1) n ω - 1 / 2)))

/-- Definitional unfolding of `ipwShiftEst`. -/
theorem ipwShiftEst_def (n : ℕ) (ω : ℕ → ℝ × Bool × ℝ) (x : ℝ) :
    ipwShiftEst n ω x =
      max 0 (min 1 (x + (4 * ipwSeqEstimator unitHalfPolicy (fun _ ↦ 1) n ω - 1 / 2))) := by rfl

/-- Unconditional verification of `SatisfiesOverlapDensity` for `unitRampLaw` and
`unitHalfPolicy`. -/
theorem unitRampLaw_satisfiesOverlapDensity :
    SatisfiesOverlapDensity (unitRampLaw.map Prod.fst) unitHalfPolicy := by
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hfst : unitRampLaw.map Prod.fst = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [unitRampLaw_def, Measure.map_map measurable_fst hm,
      show (Prod.fst ∘ fun x : ℝ ↦ (x, x)) = id from rfl, Measure.map_id]
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  rw [hfst, satisfiesOverlapDensity_def]
  intro x hx
  right
  intro ε hε
  have hx_mem : x ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    rw [unitHalfPolicy_def] at hx
    split_ifs at hx with h
    · exact h
    · exact absurd hx (lt_irrefl 0)
  let δ := min (1 / 4) ε
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  have hstep (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a + δ ≤ 1 / 2)
      (hax : ∀ y ∈ Set.Icc a (a + δ), dist y x ≤ ε) :
      δ / 2 < (volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {y : ℝ | dist y x ≤ ε ∧ 0 < unitHalfPolicy y} := by
    have hsub_ov : Set.Icc a (a + δ) ⊆ {y : ℝ | dist y x ≤ ε ∧ 0 < unitHalfPolicy y} :=
      fun y hy ↦ by
        have hy_Icc : y ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        refine ⟨hax y hy, ?_⟩
        rw [unitHalfPolicy_def]; split_ifs; norm_num
    have hsub_01 : Set.Icc a (a + δ) ⊆ Set.Icc (0 : ℝ) 1 :=
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hvol : (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Icc a (a + δ)) = δ := by
      rw [measureReal_def, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr hsub_01, Real.volume_Icc, add_sub_cancel_left,
        ENNReal.toReal_ofReal hδ_pos.le]
    calc δ / 2 < δ := half_lt_self hδ_pos
      _ = (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Icc a (a + δ)) := hvol.symm
      _ ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real
            {y : ℝ | dist y x ≤ ε ∧ 0 < unitHalfPolicy y} := measureReal_mono hsub_ov
  by_cases hx_q : x ≤ 1 / 4
  · exact hstep x hx_mem.1 (by linarith [min_le_left (1 / 4) ε]) fun y hy ↦ by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2, min_le_right (1 / 4) ε]
  · exact hstep (x - δ) (by linarith [min_le_left (1 / 4) ε]) (by linarith [hx_mem.2]) fun y hy ↦ by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hy.2])]
      linarith [hy.1, min_le_right (1 / 4) ε]

/-- Unconditional verification of `SatisfiesOverlapConsistency` for the data-dependent estimator
`ipwShiftEst` under `unitRampLaw` and `unitHalfPolicy`. -/
theorem ipwShiftEst_satisfiesOverlapConsistency :
    SatisfiesOverlapConsistency
      (Measure.infinitePi fun _ : ℕ ↦ obsLaw unitHalfPolicy unitRampLaw)
      unitHalfPolicy id ipwShiftEst := by
  rw [satisfiesOverlapConsistency_def]
  have : IsProbabilityMeasure unitRampLaw := isProbabilityMeasure_unitRampLaw
  have hπb_meas : Measurable unitHalfPolicy :=
    Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hπb_Icc : ∀ x, unitHalfPolicy x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    rw [unitHalfPolicy_def]; split_ifs <;> constructor <;> norm_num
  have : IsProbabilityMeasure (obsLaw unitHalfPolicy unitRampLaw) :=
    isProbabilityMeasure_obsLaw hπb_meas hπb_Icc
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hf1 : Measurable (fun z : ℝ × ℝ ↦ z.2 * (1 : ℝ)) := measurable_snd.mul_const 1
  have hint_snd : Integrable (fun z : ℝ × ℝ ↦ z.2 * (1 : ℝ)) unitRampLaw := by
    rw [unitRampLaw_def, integrable_map_measure hf1.aestronglyMeasurable hm.aemeasurable]
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_id.mul_const (1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Function.comp_apply, mul_one, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hpsi1 : psi1 unitRampLaw unitHalfPolicy (fun _ ↦ 1) = 1 / 8 := by
    have hf2 : Measurable (fun z : ℝ × ℝ ↦ z.2 * (1 : ℝ) * overlapInd unitHalfPolicy z.1) :=
      hf1.mul ((measurable_overlapInd hπb_meas).comp measurable_fst)
    rw [psi1_def, unitRampLaw_def, integral_map hm.aemeasurable hf2.aestronglyMeasurable]
    have heq : ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        x * 1 * overlapInd unitHalfPolicy x =
          (Set.Icc (0 : ℝ) (1 / 2)).indicator id x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
      by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)
      · have hpos : 0 < unitHalfPolicy x := by rw [unitHalfPolicy_def]; split_ifs; norm_num
        rw [mul_one, overlapInd_of_pos hpos, mul_one, Set.indicator_of_mem hx, id_eq]
      · have h0 : unitHalfPolicy x ≤ 0 := by rw [unitHalfPolicy_def]; split_ifs; norm_num
        rw [overlapInd_of_nonpos h0, mul_zero, Set.indicator_of_notMem hx]
    have hIcc_sub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 :=
      fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    rw [integral_congr_ae heq, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hIcc_sub]
    dsimp only [id_eq]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_id]
    norm_num
  have hipw := ipwSeqEstimator_tendstoInMeasure hπb_meas measurable_const hπb_Icc
    (integrable_mul_overlapInd (π_e := fun _ ↦ (1 : ℝ)) hπb_meas hint_snd)
  rw [hpsi1] at hipw
  intro ε hε
  have ht := (tendstoInMeasure_iff_measureReal_norm.mp hipw) (ε / 4) (by positivity)
  simp only [Real.norm_eq_abs] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_
  rintro ω ⟨x, hx_ov, hx_err⟩
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [mem_overlapSet_iff, unitHalfPolicy_def] at hx_ov
    split_ifs at hx_ov with h
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact absurd hx_ov (lt_irrefl 0)
  let δ_n := 4 * ipwSeqEstimator unitHalfPolicy (fun _ ↦ 1) n ω - 1 / 2
  have hclamp : |max 0 (min 1 (x + δ_n)) - x| ≤ |δ_n| := by
    have hmin_ge : min 1 (x + δ_n) - x ≥ -|δ_n| := by
      rcases le_total 1 (x + δ_n) with h | h
      · rw [min_eq_left h]; linarith [hx_Icc.2, abs_nonneg δ_n]
      · rw [min_eq_right h]; linarith [neg_abs_le δ_n]
    have hmin_le : min 1 (x + δ_n) - x ≤ |δ_n| :=
      by linarith [min_le_right 1 (x + δ_n), le_abs_self δ_n]
    rcases le_total 0 (min 1 (x + δ_n)) with h0 | h0
    · rw [max_eq_right h0]; exact abs_le.mpr ⟨hmin_ge, hmin_le⟩
    · rw [max_eq_left h0]; exact abs_le.mpr ⟨by linarith, by linarith [hx_Icc.1]⟩
  have hδ_eq : |δ_n| = 4 * |ipwSeqEstimator unitHalfPolicy (fun _ ↦ 1) n ω - 1 / 8| := by
    dsimp only [δ_n]
    rw [show 4 * ipwSeqEstimator unitHalfPolicy (fun _ ↦ 1) n ω - 1 / 2 =
      4 * (ipwSeqEstimator unitHalfPolicy (fun _ ↦ 1) n ω - 1 / 8) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  rw [ipwShiftEst_def, id_eq] at hx_err
  simp only [Set.mem_ofPred_eq]
  linarith

/-- Joint non-vacuity check verifying that `unitRampLaw`, `unitHalfPolicy`, and the data-dependent
estimator `ipwShiftEst` simultaneously satisfy all hypotheses of `lip_interval_consistency`,
`lipBounded_interval_consistency`, and `nnCons_interval_consistency`, with non-empty overlap and
no-overlap regions and asymptotic coverage tending to $1$. -/
theorem lip_consistency_nonvacuity :
    let P₀ := unitRampLaw
    let π_b := unitHalfPolicy
    let π_e : ℝ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P₀ ∧
      P₀ ∈ lipBoundedFamily π_b P₀ 1 0 1 ∧
      P₀ ∈ lipschitzFamily π_b P₀ 1 ∧
      (overlapSet π_b).Nonempty ∧
      (noOverlapSet π_b).Nonempty ∧
      SatisfiesOverlapDensity (P₀.map Prod.fst) π_b ∧
      SatisfiesOverlapConsistency (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀)
        π_b id ipwShiftEst ∧
      (∀ n ω, SatisfiesOverlapLipschitz π_b (ipwShiftEst n ω) 1
        (fun i : Fin n ↦ (ω i).1)) ∧
      Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real {ω |
        ipwSeqEstimator π_b π_e n ω + psi2SeqLipBounded π_b π_e ipwShiftEst 1 0 n ω - 1 / 10 ≤
            psi P₀ π_e ∧
          psi P₀ π_e ≤
            ipwSeqEstimator π_b π_e n ω +
              psi2SeqLipBoundedUpper π_b π_e ipwShiftEst 1 1 n ω + 1 / 10})
        atTop (𝓝 1) := by
  intro P₀ π_b π_e
  have hprob : IsProbabilityMeasure P₀ := isProbabilityMeasure_unitRampLaw
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hLip₀ : LipschitzWith (1 : ℝ).toNNReal (id : ℝ → ℝ) := by
    simpa using LipschitzWith.id
  have hsnd_int : Integrable Prod.snd P₀ := by
    dsimp only [P₀]
    rw [unitRampLaw_def, integrable_map_measure measurable_snd.aestronglyMeasurable
      hm.aemeasurable]
    refine (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hsnd_eq : Prod.snd =ᵐ[P₀] Prod.fst := by
    change ∀ᵐ z : ℝ × ℝ ∂P₀, z.2 = z.1
    dsimp only [P₀]
    rw [unitRampLaw_def, ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_fst)]
    exact Eventually.of_forall fun _ ↦ rfl
  have hcm₀ : HasCondMean P₀ id := by
    rw [hasCondMean_def]
    have hf_sm : StronglyMeasurable[covarSigma ℝ] (Prod.fst : ℝ × ℝ → ℝ) := by
      rw [covarSigma_def]; exact (comap_measurable Prod.fst).stronglyMeasurable
    have hf_int : Integrable Prod.fst P₀ := hsnd_int.congr hsnd_eq
    have hce : P₀[Prod.snd | covarSigma ℝ] =ᵐ[P₀] Prod.fst :=
      (condExp_congr_ae hsnd_eq).trans (EventuallyEq.of_eq (condExp_of_stronglyMeasurable
        covarSigma_le hf_sm hf_int))
    exact ⟨measurable_id, hsnd_int, hce⟩
  have hY₀ : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [P₀]
    rw [unitRampLaw_def, ae_map_iff hm.aemeasurable (measurableSet_Icc.preimage measurable_snd)]
    exact ae_restrict_mem measurableSet_Icc
  have hlip_mem : P₀ ∈ lipschitzFamily π_b P₀ 1 :=
    mem_lipschitzFamily_iff.mpr ⟨hprob, isConsistentWith_refl π_b P₀, ⟨id, hLip₀, hcm₀⟩⟩
  have hlb_mem : P₀ ∈ lipBoundedFamily π_b P₀ 1 0 1 :=
    mem_lipBoundedFamily_iff.mpr ⟨hlip_mem,
      mem_boundedFamily_iff.mpr ⟨hprob, isConsistentWith_refl π_b P₀, hY₀⟩⟩
  have hov : (overlapSet π_b).Nonempty := ⟨1 / 4, by
    rw [mem_overlapSet_iff]; dsimp [π_b]; rw [unitHalfPolicy_def]; split_ifs <;> norm_num at *⟩
  have hnoov : (noOverlapSet π_b).Nonempty := ⟨3 / 4, by
    rw [mem_noOverlapSet_iff]; dsimp [π_b]; rw [unitHalfPolicy_def]; split_ifs <;> norm_num at *⟩
  have hπb_meas : Measurable π_b :=
    Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp only [π_b]; rw [unitHalfPolicy_def]; split_ifs <;> constructor <;> norm_num
  have hclamp_sub (u v : ℝ) : max 0 (min 1 u) - max 0 (min 1 v) ≤ |u - v| := by
    refine sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left 0 (min 1 v), abs_nonneg (u - v)]) ?_)
    rcases le_total 1 v with hv | hv
    · rw [min_eq_left hv]; linarith [min_le_left 1 u, le_max_right (0 : ℝ) 1, abs_nonneg (u - v)]
    · rw [min_eq_right hv]; linarith [min_le_right 1 u, le_max_right (0 : ℝ) v, le_abs_self (u - v)]
  have hhat_lip : ∀ n ω, SatisfiesOverlapLipschitz π_b (ipwShiftEst n ω) 1
      (fun i : Fin n ↦ (ω i).1) := fun n ω ↦
    satisfiesOverlapLipschitz_iff.mpr fun i j _ _ ↦ by
      rw [ipwShiftEst_def, ipwShiftEst_def, one_mul, Real.dist_eq]
      let c := 4 * ipwSeqEstimator unitHalfPolicy (fun _ ↦ 1) n ω - 1 / 2
      have h1 := hclamp_sub ((ω i).1 + c) ((ω j).1 + c)
      have h2 := hclamp_sub ((ω j).1 + c) ((ω i).1 + c)
      rw [add_sub_add_right_eq_sub] at h1 h2
      rw [abs_sub_comm] at h2
      exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ z.2 * π_e z.1) P₀ := by
    simpa [π_e] using hsnd_int
  have hcov := lipBounded_interval_consistency hLip₀ hcm₀ hY₀
    ipwShiftEst_satisfiesOverlapConsistency unitRampLaw_satisfiesOverlapDensity hov zero_le_one
    hπb_meas measurable_const hπb_Icc (fun _ ↦ zero_le_one) hint_prod (integrable_const 1)
    (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨hprob, hlb_mem, hlip_mem, hov, hnoov, unitRampLaw_satisfiesOverlapDensity,
    ipwShiftEst_satisfiesOverlapConsistency, hhat_lip, hcov⟩

end ConcreteInstantiation

end

end Papers.arxiv_2305_11812
