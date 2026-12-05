module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.SeralmPerturbation
public import Papers.arxiv_2306_16763.MultigridAsymptotics
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# S-ERALM Uniform-Coupled Sampling Space, Filtration Product Bound, and Asymptotic Rates

Probability-space, adapted-filtration, degree-concentration, and asymptotic-rate infrastructure on
`[0, 1]` under standard Lean axioms.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):
* Section 4, Theorem 2 and Corollary 2, & Appendix B: `unif01Measure`, `unifStepMeasure`,
  `SeralmSampleSpace`, `seralmMeasure`, `seralmMeasure_forall_ge_prod`, `seralmUpperBound`,
  `unifStepMeasure_exists_dualMin_prob_ge`, `seralm_asymptotic_rhs_tendsto_zero`,
  `seralm_asymptotic_prob_tendsto_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2306_16763

/-! ### Canonical `[0, 1]` uniform-coupled Poisson sampling space -/
/-- Uniform probability measure on `[0, 1] ⊆ ℝ`, defined as `volume.restrict (Set.Icc 0 1)`. -/
noncomputable def unif01Measure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
theorem unif01Measure_def : unif01Measure = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl
theorem isProbabilityMeasure_unif01Measure : IsProbabilityMeasure unif01Measure :=
  ⟨by rw [unif01Measure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
scoped instance instIsProbabilityMeasureUnif01Measure : IsProbabilityMeasure unif01Measure :=
  isProbabilityMeasure_unif01Measure
private lemma unif01Measure_Iio {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    unif01Measure (Set.Iio p) = ENNReal.ofReal p := by
  rw [unif01Measure_def, Measure.restrict_apply measurableSet_Iio, show Set.Iio p ∩
    Set.Icc (0 : ℝ) 1 = Set.Ico 0 p from Set.ext fun u ↦ ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hp.2⟩⟩, Real.volume_Ico, sub_zero]
/-- Threshold `{0, 1}` indicator `1_{u < p}` coupling `[0, 1]` to `bernoulli01Measure p`. -/
noncomputable def thresholdIndicator (p u : ℝ) : ℝ := if u < p then 1 else 0
theorem thresholdIndicator_def (p u : ℝ) : thresholdIndicator p u = if u < p then 1 else 0 := rfl
theorem measurable_thresholdIndicator (p : ℝ) : Measurable (thresholdIndicator p) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const
/-- Pushing `unif01Measure` forward along `thresholdIndicator p` yields `bernoulli01Measure p`. -/
theorem measurePreserving_thresholdIndicator {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    MeasurePreserving (thresholdIndicator p) unif01Measure (bernoulli01Measure p) where
  measurable := measurable_thresholdIndicator p
  map_eq := Measure.ext fun s hs ↦ by
    have hIci : unif01Measure (Set.Ici p) = ENNReal.ofReal (1 - p) := by
      rw [unif01Measure_def, Measure.restrict_apply measurableSet_Ici, show Set.Ici p ∩
        Set.Icc (0 : ℝ) 1 = Set.Icc p 1 from Set.ext fun u ↦ ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, hp.1.trans h1, h2⟩⟩, Real.volume_Icc]
    rw [Measure.map_apply (measurable_thresholdIndicator p) hs, bernoulli01Measure_def,
      add_apply, smul_apply, smul_apply, Measure.dirac_apply' 0 hs, Measure.dirac_apply' 1 hs]
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s
    · rw [show thresholdIndicator p ⁻¹' s = Set.univ from Set.ext fun u ↦ by
        simp only [Set.mem_preimage, thresholdIndicator_def, Set.mem_univ, iff_true]
        split_ifs <;> assumption, measure_univ, Set.indicator_of_mem h0, Set.indicator_of_mem h1]
      simp [← ENNReal.ofReal_add (sub_nonneg.2 hp.2) hp.1]
    · rw [show thresholdIndicator p ⁻¹' s = Set.Ici p from Set.ext fun u ↦ by
        simp only [Set.mem_preimage, thresholdIndicator_def, Set.mem_Ici]; split_ifs with hlt
        exacts [⟨fun h ↦ absurd h h1, fun h ↦ absurd (lt_of_lt_of_le hlt h) (lt_irrefl _)⟩,
          ⟨fun _ ↦ not_lt.1 hlt, fun _ ↦ h0⟩],
        hIci, Set.indicator_of_mem h0, Set.indicator_of_notMem h1]; simp
    · rw [show thresholdIndicator p ⁻¹' s = Set.Iio p from Set.ext fun u ↦ by
        simp only [Set.mem_preimage, thresholdIndicator_def, Set.mem_Iio]; split_ifs with hlt
        exacts [⟨fun _ ↦ hlt, fun _ ↦ h1⟩, ⟨fun h ↦ absurd h h0, fun h ↦ absurd h hlt⟩],
        unif01Measure_Iio hp, Set.indicator_of_notMem h0, Set.indicator_of_mem h1]; simp
    · rw [show thresholdIndicator p ⁻¹' s = ∅ from Set.ext fun u ↦ by
        simp only [Set.mem_preimage, thresholdIndicator_def, Set.mem_empty_iff_false]
        split_ifs <;> simp [h0, h1],
        measure_empty, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]; simp
/-- Product measure of independent `unif01Measure` draws across `Fin m × Fin n`. -/
noncomputable def unifStepMeasure (m n : ℕ) : Measure (Fin m × Fin n → ℝ) :=
  Measure.pi fun _ ↦ unif01Measure
theorem unifStepMeasure_def (m n : ℕ) :
    unifStepMeasure m n = Measure.pi fun _ ↦ unif01Measure := rfl
theorem isProbabilityMeasure_unifStepMeasure (m n : ℕ) :
    IsProbabilityMeasure (unifStepMeasure m n) := by rw [unifStepMeasure_def]; infer_instance
scoped instance instIsProbabilityMeasureUnifStepMeasure (m n : ℕ) :
    IsProbabilityMeasure (unifStepMeasure m n) := isProbabilityMeasure_unifStepMeasure m n
/-- Coordinatewise threshold coupling map `(u_q)_{q} ↦ (1_{u_q < p*_{q.1, q.2}})_{q}`. -/
noncomputable def thresholdDraw {m n : ℕ} (pStar : Fin m → Fin n → ℝ)
    (u : Fin m × Fin n → ℝ) : Fin m × Fin n → ℝ :=
  fun q ↦ thresholdIndicator (pStar q.1 q.2) (u q)
theorem thresholdDraw_def {m n : ℕ} (pStar : Fin m → Fin n → ℝ) (u : Fin m × Fin n → ℝ) :
    thresholdDraw pStar u = fun q ↦ thresholdIndicator (pStar q.1 q.2) (u q) := rfl
/-- `thresholdDraw pStar` pushes `unifStepMeasure m n` to the Bernoulli product measure. -/
theorem measurePreserving_thresholdDraw {m n : ℕ} {pStar : Fin m → Fin n → ℝ}
    (hp : ∀ j k, pStar j k ∈ Set.Icc 0 1) :
    MeasurePreserving (thresholdDraw pStar) (unifStepMeasure m n)
      (Measure.pi fun q : Fin m × Fin n ↦ bernoulli01Measure (pStar q.1 q.2)) := by
  let _inst := fun q : Fin m × Fin n ↦ isProbabilityMeasure_bernoulli01Measure (hp q.1 q.2)
  exact MeasureTheory.measurePreserving_pi (fun _ : Fin m × Fin n ↦ unif01Measure)
    (fun q : Fin m × Fin n ↦ bernoulli01Measure (pStar q.1 q.2))
    (fun q ↦ measurePreserving_thresholdIndicator (hp q.1 q.2))
/-- Sampled index support `{q | u q < pStar q.1 q.2}` coupled to a uniform coordinate draw `u`. -/
noncomputable def unifSampledSupport {m n : ℕ} (pStar : Fin m → Fin n → ℝ)
    (u : Fin m × Fin n → ℝ) : Finset (Fin m × Fin n) := sampledSupport (thresholdDraw pStar u)
theorem unifSampledSupport_def {m n : ℕ} (pStar : Fin m → Fin n → ℝ) (u : Fin m × Fin n → ℝ) :
    unifSampledSupport pStar u = sampledSupport (thresholdDraw pStar u) := rfl
@[simp, grind =] theorem mem_unifSampledSupport_iff {m n : ℕ} {pStar : Fin m → Fin n → ℝ}
    {u : Fin m × Fin n → ℝ} {q : Fin m × Fin n} :
    q ∈ unifSampledSupport pStar u ↔ u q < pStar q.1 q.2 := by
  rw [unifSampledSupport_def, mem_sampledSupport_iff, thresholdDraw_def]
  dsimp only [thresholdIndicator_def]; split_ifs with h
  exacts [⟨fun _ ↦ h, fun _ ↦ by norm_num⟩,
    ⟨fun h0 ↦ absurd h0 (by norm_num), fun h' ↦ absurd h' h⟩]
/-- Any predicate `P` factoring through `unifSampledSupport pStar` defines a measurable set. -/
theorem measurableSet_unifSampledSupport_pred {m n : ℕ} (pStar : Fin m → Fin n → ℝ)
    (P : Finset (Fin m × Fin n) → Prop) :
    MeasurableSet {u : Fin m × Fin n → ℝ | P (unifSampledSupport pStar u)} := by
  classical
  have hfib : ∀ S, MeasurableSet {u : Fin m × Fin n → ℝ | unifSampledSupport pStar u = S} :=
    fun S ↦ by
      rw [show {u : Fin m × Fin n → ℝ | unifSampledSupport pStar u = S} = ⋂ q : Fin m × Fin n,
          if q ∈ S then {u | u q < pStar q.1 q.2} else {u | ¬ u q < pStar q.1 q.2} by
        ext u; simp only [Set.mem_ofPred, Finset.ext_iff, mem_unifSampledSupport_iff,
          Set.mem_iInter]
        exact ⟨fun h q ↦ by specialize h q; split_ifs with hq <;> dsimp <;> tauto,
          fun h q ↦ by specialize h q; split_ifs at h with hq <;> dsimp at h <;> tauto⟩]
      refine MeasurableSet.iInter fun q ↦ ?_
      have hq_m : MeasurableSet {u : Fin m × Fin n → ℝ | u q < pStar q.1 q.2} :=
        measurableSet_Iio.preimage (measurable_pi_apply q)
      split_ifs; exacts [hq_m, hq_m.compl]
  exact (show {u : Fin m × Fin n → ℝ | P (unifSampledSupport pStar u)} =
      ⋃ S ∈ Finset.univ.filter P, {u | unifSampledSupport pStar u = S} by
    ext u; simp only [Set.mem_ofPred, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hP, hS⟩ ↦ hS ▸ hP⟩) ▸
    Finset.measurableSet_biUnion _ fun S _ ↦ hfib S
/-- **Hoeffding tail bound on `|unifSampledSupport pStar u|` under `unifStepMeasure m n`**. -/
theorem unifSampledSupport_card_tail_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {iota n_s_real : ℝ} (hiota : 0 < iota) {pStar : Fin m → Fin n → ℝ}
    (hp : ∀ j k, pStar j k ∈ Set.Icc 0 1)
    (hsum_p : ∑ j : Fin m, ∑ k : Fin n, pStar j k ≤ n_s_real) :
    (unifStepMeasure m n).real
      {u | n_s_real + iota * ((m : ℝ) * (n : ℝ)) ≤ ((unifSampledSupport pStar u).card : ℝ)} ≤
      Real.exp (-2 * iota ^ 2 * ((m : ℝ) * (n : ℝ))) := by
  have hmp := measurePreserving_thresholdDraw hp
  have hmeas_card : Measurable (fun x : Fin m × Fin n → ℝ ↦ ((sampledSupport x).card : ℝ)) :=
    funext card_sampledSupport_eq_sum ▸ Finset.measurable_sum Finset.univ fun q _ ↦
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const).comp
        (measurable_pi_apply q)
  have hmeas_ev : MeasurableSet {x : Fin m × Fin n → ℝ |
      n_s_real + iota * ((m : ℝ) * (n : ℝ)) ≤ ((sampledSupport x).card : ℝ)} :=
    measurableSet_Ici.preimage hmeas_card
  have hpre_eq : (unifStepMeasure m n).real
      {u | n_s_real + iota * ((m : ℝ) * (n : ℝ)) ≤ ((unifSampledSupport pStar u).card : ℝ)} =
      (Measure.pi fun q : Fin m × Fin n ↦ bernoulli01Measure (pStar q.1 q.2)).real
        {x | n_s_real + iota * ((m : ℝ) * (n : ℝ)) ≤ ((sampledSupport x).card : ℝ)} := by
    simp only [Measure.real, unifSampledSupport_def]
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable hmeas_ev]; rfl
  exact hpre_eq ▸ poissonSampleSet_card_tail_le hm hn hiota (fun q ↦ hp q.1 q.2)
    ((Fintype.sum_prod_type _).trans_le hsum_p)

/-! ### Multi-step S-ERALM product sample space and adapted product probability bound -/
/-- Sample space of `[0, 1]` uniform draws across `tMax` outer steps and `N` blocks. -/
abbrev SeralmSampleSpace {N : ℕ} (m n : Fin N → ℕ) (tMax : ℕ) : Type :=
  ∀ (_ : Fin tMax) (i : Fin N), Fin (m i) × Fin (n i) → ℝ
/-- Product probability measure on `SeralmSampleSpace m n tMax`. -/
noncomputable def seralmMeasure {N : ℕ} (m n : Fin N → ℕ) (tMax : ℕ) :
    Measure (SeralmSampleSpace m n tMax) :=
  Measure.pi fun _ : Fin tMax ↦ Measure.pi fun i : Fin N ↦ unifStepMeasure (m i) (n i)
theorem seralmMeasure_def {N : ℕ} (m n : Fin N → ℕ) (tMax : ℕ) : seralmMeasure m n tMax =
    Measure.pi fun _ : Fin tMax ↦ Measure.pi fun i : Fin N ↦ unifStepMeasure (m i) (n i) := rfl
theorem isProbabilityMeasure_seralmMeasure {N : ℕ} (m n : Fin N → ℕ) (tMax : ℕ) :
    IsProbabilityMeasure (seralmMeasure m n tMax) := by rw [seralmMeasure_def]; infer_instance
scoped instance instIsProbabilityMeasureSeralmMeasure {N : ℕ} (m n : Fin N → ℕ) (tMax : ℕ) :
    IsProbabilityMeasure (seralmMeasure m n tMax) := isProbabilityMeasure_seralmMeasure m n tMax
private lemma measurable_update_pi {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (x : ∀ i, α i) (k : ι) :
    Measurable (fun z : α k ↦ Function.update x k z) := by
  refine measurable_pi_iff.2 fun j ↦ ?_; by_cases hjk : j = k
  · subst hjk; simpa only [Function.update_self] using measurable_id'
  · simpa only [Function.update_of_ne hjk] using measurable_const
/-- **1D adapted product probability lower bound on `Fin K`** via Fubini integration. -/
theorem pi_measureReal_forall_ge_prod {K : ℕ} {Ω : Fin K → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    {E : Fin K → (∀ j : Fin K, Ω j) → Prop} (hmeas : ∀ k, MeasurableSet {x | E k x})
    (hadapt : ∀ k (x y : ∀ j : Fin K, Ω j), (∀ j ≤ k, x j = y j) → (E k x ↔ E k y))
    {θ : Fin K → ℝ} (hθ : ∀ k, 0 ≤ θ k) (hcond : ∀ k (x : ∀ j : Fin K, Ω j), (∀ j < k, E j x) →
      θ k ≤ (μ k).real {z : Ω k | E k (Function.update x k z)}) :
    ∏ k : Fin K, θ k ≤ (Measure.pi μ).real {x : ∀ j : Fin K, Ω j | ∀ k : Fin K, E k x} := by
  induction K with
  | zero =>
    rw [show {x : ∀ j : Fin 0, Ω j | ∀ k : Fin 0, E k x} = Set.univ by ext x; simp]
    simp [Measure.real]
  | succ K ih =>
    have hne : Nonempty (Ω (Fin.last K)) := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have h0 : μ (Fin.last K) Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.2 hempty, measure_empty]
      exact zero_ne_one (h0.symm.trans (measure_univ (μ := μ (Fin.last K))))
    let e := MeasurableEquiv.piFinSuccAbove Ω (Fin.last K); let emb := (Fin.last K).succAbove
    let μ' : ∀ j : Fin K, Measure (Ω (emb j)) := fun j ↦ μ (emb j)
    let lift : (∀ j, Ω (emb j)) → ∀ i, Ω i := fun y ↦ e.symm (Classical.choice hne, y)
    have hlift_meas : Measurable lift :=
      e.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have hlift_emb : ∀ y (j : Fin K), lift y (emb j) = y j := fun y j ↦ by simp [lift, e, emb]
    have hemb_eq : ∀ j : Fin K, emb j = j.castSucc := congrFun Fin.succAbove_last
    have hlt_emb : ∀ {i : Fin (K + 1)}, i < Fin.last K → ∃ j : Fin K, emb j = i ∧
        ∀ k, i ≤ emb k → j ≤ k := fun {i} hi ↦ by
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi.ne
      exact ⟨j, hemb_eq j, fun k hk ↦ Fin.castSucc_le_castSucc_iff.1 (hemb_eq k ▸ hk)⟩
    let E' : Fin K → (∀ j : Fin K, Ω (emb j)) → Prop := fun k y ↦ E (emb k) (lift y)
    have hmeas' : ∀ k, MeasurableSet {y | E' k y} := fun k ↦ (hmeas (emb k)).preimage hlift_meas
    have hadapt' : ∀ k y₁ y₂, (∀ j ≤ k, y₁ j = y₂ j) → (E' k y₁ ↔ E' k y₂) :=
      fun k y₁ y₂ hy ↦ hadapt (emb k) (lift y₁) (lift y₂) fun i hi ↦ by
        obtain ⟨j, rfl, hjk⟩ := hlt_emb (lt_of_le_of_lt hi (hemb_eq k ▸ Fin.castSucc_lt_last k))
        rw [hlift_emb, hlift_emb, hy j (hjk k hi)]
    have hcond' : ∀ k y, (∀ j < k, E' j y) →
        θ (emb k) ≤ (μ' k).real {w | E' k (Function.update y k w)} := fun k y hprev ↦ by
      have hprev_lift : ∀ i < emb k, E i (lift y) := fun i hi ↦ by
        obtain ⟨j, rfl, _⟩ := hlt_emb (hi.trans (hemb_eq k ▸ Fin.castSucc_lt_last k))
        exact hprev j (Fin.castSucc_lt_castSucc_iff.1 (by rwa [← hemb_eq j, ← hemb_eq k]))
      refine (hcond (emb k) (lift y) hprev_lift).trans_eq (congrArg _ (Set.ext fun w ↦
        hadapt (emb k) _ _ fun i hi ↦ ?_))
      obtain ⟨j, rfl, _⟩ := hlt_emb (lt_of_le_of_lt hi (hemb_eq k ▸ Fin.castSucc_lt_last k))
      rw [hlift_emb]; by_cases hjk : j = k
      · subst hjk; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (fun h ↦ hjk (Fin.succAbove_right_injective.eq_iff.1 h)),
          Function.update_of_ne hjk, hlift_emb]
    have hprev_bound := ih μ' hmeas' hadapt' (fun k ↦ hθ (emb k)) hcond'
    let S : Set (∀ i, Ω i) := {x | ∀ i, E i x}
    let A_prev : Set (∀ j, Ω (emb j)) := {y | ∀ j, E' j y}
    have hS_meas : MeasurableSet S :=
      (show S = ⋂ i, {x | E i x} by ext x; simp [S]) ▸ MeasurableSet.iInter hmeas
    have hA_meas : MeasurableSet A_prev :=
      (show A_prev = ⋂ j, {y | E' j y} by ext y; simp [A_prev]) ▸ MeasurableSet.iInter hmeas'
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove μ (Fin.last K)).symm e
    have hS_prod : Measure.pi μ S =
        ∫⁻ y, μ (Fin.last K) ((fun z ↦ (z, y)) ⁻¹' (e.symm ⁻¹' S)) ∂(Measure.pi μ') := by
      rw [← hmp.map_eq, Measure.map_apply e.symm.measurable hS_meas,
        Measure.prod_apply_symm (hS_meas.preimage e.symm.measurable)]
    have hlast_eq : ∀ z y, e.symm (z, y) = Function.update (lift y) (Fin.last K) z := fun z y ↦ by
      ext i; refine Fin.lastCases (by simp [e]) (fun j ↦ ?_) i
      rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne, ← hemb_eq j, hlift_emb]
      simp [e, emb]
    have hfiber : ∀ y ∈ A_prev, ENNReal.ofReal (θ (Fin.last K)) ≤
        μ (Fin.last K) ((fun z ↦ (z, y)) ⁻¹' (e.symm ⁻¹' S)) := fun y hy ↦ by
      have hprev_y : ∀ i < Fin.last K, E i (lift y) := fun i hi ↦ by
        obtain ⟨j, rfl, _⟩ := hlt_emb hi; exact hy j
      have hslice_eq : (fun z ↦ (z, y)) ⁻¹' (e.symm ⁻¹' S) =
          {z | E (Fin.last K) (Function.update (lift y) (Fin.last K) z)} := by
        ext z; simp only [Set.mem_preimage, S, Set.mem_ofPred, hlast_eq z y, Fin.forall_fin_succ']
        exact ⟨And.right, fun hl ↦ ⟨fun j ↦
          (hadapt j.castSucc (Function.update (lift y) (Fin.last K) z) (lift y) fun i hi ↦
            Function.update_of_ne (lt_of_le_of_lt hi (Fin.castSucc_lt_last j)).ne z (lift y)).2
              (hprev_y _ (Fin.castSucc_lt_last j)), hl⟩⟩
      rw [hslice_eq, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      exact hcond (Fin.last K) (lift y) hprev_y
    have hlint : ENNReal.ofReal (θ (Fin.last K)) * (Measure.pi μ') A_prev ≤ Measure.pi μ S :=
      hS_prod ▸ setLIntegral_const A_prev (ENNReal.ofReal (θ (Fin.last K))) ▸
        (setLIntegral_mono' hA_meas hfiber).trans
          (lintegral_mono' Measure.restrict_le_self le_rfl)
    have hih_enn : ENNReal.ofReal (∏ j : Fin K, θ j.castSucc) ≤ (Measure.pi μ') A_prev := by
      simpa only [hemb_eq] using
        (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hprev_bound
    refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ?_
    rw [Fin.prod_univ_castSucc, mul_comm, ENNReal.ofReal_mul (hθ (Fin.last K))]
    exact (mul_le_mul_right hih_enn _).trans hlint

/-- **Multi-step adapted product lower bound on `SeralmSampleSpace`**. -/
theorem seralmMeasure_forall_ge_prod {N : ℕ} {m n : Fin N → ℕ} {tMax : ℕ}
    {E : Fin tMax → Fin N → SeralmSampleSpace m n tMax → Prop}
    (hmeas : ∀ t i, MeasurableSet {ω : SeralmSampleSpace m n tMax | E t i ω})
    (hadapt : ∀ t i (ω₁ ω₂ : SeralmSampleSpace m n tMax),
      (∀ t' i', (t' < t ∨ (t' = t ∧ i' ≤ i)) → ω₁ t' i' = ω₂ t' i') → (E t i ω₁ ↔ E t i ω₂))
    {θ : Fin N → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hcond : ∀ t i (ω : SeralmSampleSpace m n tMax),
      (∀ t' i', (t' < t ∨ (t' = t ∧ i' < i)) → E t' i' ω) → θ i ≤
        (unifStepMeasure (m i) (n i)).real
          {u | E t i (Function.update ω t (Function.update (ω t) i u))}) :
    ∏ i : Fin N, (θ i) ^ tMax ≤ (seralmMeasure m n tMax).real {ω | ∀ t i, E t i ω} := by
  let F : Fin tMax → SeralmSampleSpace m n tMax → Prop := fun t ω ↦ ∀ i : Fin N, E t i ω
  have hF_meas : ∀ t, MeasurableSet {ω | F t ω} := fun t ↦
    (show {ω | F t ω} = ⋂ i, {ω | E t i ω} by ext ω; simp [F]) ▸ MeasurableSet.iInter (hmeas t)
  have hF_adapt : ∀ t ω₁ ω₂, (∀ t' ≤ t, ω₁ t' = ω₂ t') → (F t ω₁ ↔ F t ω₂) :=
    fun t ω₁ ω₂ hle ↦ forall_congr' fun i ↦ hadapt t i ω₁ ω₂ fun t' i' hlex ↦
      congrFun (hle t' (hlex.elim le_of_lt fun h ↦ h.1.le)) i'
  have hF_cond : ∀ t ω, (∀ t' < t, F t' ω) → ∏ i : Fin N, θ i ≤
      (Measure.pi fun i : Fin N ↦ unifStepMeasure (m i) (n i)).real
        {step | F t (Function.update ω t step)} := fun t ω hprev_t ↦ by
    let G : Fin N → (∀ i : Fin N, Fin (m i) × Fin (n i) → ℝ) → Prop :=
      fun i step ↦ E t i (Function.update ω t step)
    have hG_adapt : ∀ i s₁ s₂, (∀ j ≤ i, s₁ j = s₂ j) → (G i s₁ ↔ G i s₂) :=
      fun i s₁ s₂ hs ↦ hadapt t i _ _ fun t' i' hlex ↦ by
        rcases hlex with hlt | ⟨rfl, hle⟩
        · rw [Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne]
        · rw [Function.update_self, Function.update_self, hs i' hle]
    have hG_cond : ∀ i step, (∀ j < i, G j step) →
        θ i ≤ (unifStepMeasure (m i) (n i)).real {u | G i (Function.update step i u)} :=
      fun i step hprev_i ↦ by
        let ω' : SeralmSampleSpace m n tMax := Function.update ω t step
        have hprev_all : ∀ t' i', (t' < t ∨ (t' = t ∧ i' < i)) → E t' i' ω' := fun t' i' hx ↦ by
          rcases hx with hlt | ⟨rfl, hilt⟩
          · refine (hadapt t' i' ω ω' fun t'' i'' hlex'' ↦ ?_).1 (hprev_t t' hlt i')
            have ht''_lt : t'' < t := hlex''.elim (fun h1 ↦ h1.trans hlt) (fun h2 ↦ h2.1 ▸ hlt)
            change ω t'' i'' = Function.update ω t step t'' i''
            rw [Function.update_of_ne ht''_lt.ne]
          · exact hprev_i i' hilt
        have hupd : ∀ u, Function.update ω t (Function.update step i u) =
            Function.update ω' t (Function.update (ω' t) i u) :=
          fun u ↦ by simp [ω', Function.update_idem]
        simpa only [G, hupd] using hcond t i ω' hprev_all
    exact pi_measureReal_forall_ge_prod (fun i ↦ unifStepMeasure (m i) (n i))
      (fun i ↦ (hmeas t i).preimage (measurable_update_pi ω t)) hG_adapt hθ hG_cond
  have houter := pi_measureReal_forall_ge_prod
    (fun _ : Fin tMax ↦ Measure.pi fun i : Fin N ↦ unifStepMeasure (m i) (n i))
    hF_meas hF_adapt (fun _ ↦ Finset.prod_nonneg fun i _ ↦ hθ i) hF_cond
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_pow] at houter
/-! ### High-probability row/column degree and dual attainment on `unifStepMeasure K K` -/
private lemma line_low_degree_prob_le {K : ℕ} (hK : 1 ≤ K) {p_min : ℝ} (hp_min : 5 / 8 < p_min)
    {pLine : Fin K → ℝ} (hpLine : ∀ l : Fin K, pLine l ∈ Set.Icc p_min 1)
    (e : Fin K ↪ Fin K × Fin K) : (unifStepMeasure K K).real {u : Fin K × Fin K → ℝ |
        ¬ ((5 * K) / 8 + 1 ≤ (Finset.univ.filter fun l : Fin K ↦ u (e l) < pLine l).card)} ≤
      Real.exp (-2 * (p_min - 5 / 8) ^ 2 * (K : ℝ)) := by
  classical
  have hp01 : ∀ l, pLine l ∈ Set.Icc (0 : ℝ) 1 :=
    fun l ↦ ⟨by linarith [(hpLine l).1], (hpLine l).2⟩
  let negInd : Fin K → ℝ → ℝ := fun l b ↦ if b < pLine l then -1 else 0
  have hneg_m : ∀ l, Measurable (negInd l) :=
    fun _ ↦ Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hint : ∀ l, ∫ b, negInd l b ∂unif01Measure = -pLine l := fun l ↦ by
    rw [show negInd l = (Set.Iio (pLine l)).indicator (fun _ ↦ (-1 : ℝ)) by
      ext b; simp [negInd, Set.indicator], integral_indicator measurableSet_Iio]
    simp [Measure.real, unif01Measure_Iio (hp01 l), ENNReal.toReal_ofReal (hp01 l).1]
  let g : Fin K → ℝ → ℝ := fun l b ↦ negInd l b - ∫ v, negInd l v ∂unif01Measure
  let Y : Fin K → (Fin K × Fin K → ℝ) → ℝ := fun l u ↦ g l (u (e l))
  have hindep : iIndepFun Y (unifStepMeasure K K) :=
    ((ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin K × Fin K ↦ unif01Measure)
      fun _ ↦ aemeasurable_id).precomp e.injective).comp g fun l ↦ (hneg_m l).sub_const _
  have hc_eq : ((‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; simp; norm_num
  have hsubG : ∀ l ∈ (Finset.univ : Finset (Fin K)),
      HasSubgaussianMGF (Y l) (1 / 4 : ℝ≥0) (unifStepMeasure K K) := fun l _ ↦ by
    have hIcc : ∀ᵐ b ∂unif01Measure, negInd l b ∈ Set.Icc (-1 : ℝ) 0 :=
      Eventually.of_forall fun b ↦ by dsimp only [negInd]; split_ifs <;> constructor <;> norm_num
    have hbase :=
      hc_eq ▸ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hneg_m l).aemeasurable hIcc
    change HasSubgaussianMGF ((g l) ∘ Function.eval (e l)) (1 / 4 : ℝ≥0)
      (Measure.pi fun _ : Fin K × Fin K ↦ unif01Measure)
    refine HasSubgaussianMGF.of_map (measurable_pi_apply (e l)).aemeasurable ?_
    rwa [(MeasureTheory.measurePreserving_eval
      (fun _ : Fin K × Fin K ↦ unif01Measure) (e l)).map_eq]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG
    (mul_nonneg (sub_pos.2 hp_min).le hK_pos.le : 0 ≤ (p_min - 5 / 8) * (K : ℝ))
  have hsub : {u : Fin K × Fin K → ℝ |
      ¬ ((5 * K) / 8 + 1 ≤ (Finset.univ.filter fun l : Fin K ↦ u (e l) < pLine l).card)} ⊆
      {u | (p_min - 5 / 8) * (K : ℝ) ≤ ∑ l : Fin K, Y l u} := fun u hu ↦ by
    let du := (Finset.univ.filter fun l : Fin K ↦ u (e l) < pLine l).card
    have h8 : 8 * (du : ℝ) ≤ 5 * (K : ℝ) := by
      exact_mod_cast (show 8 * du ≤ 5 * K by change ¬ ((5 * K) / 8 + 1 ≤ du) at hu; omega)
    have hs_neg : ∑ l : Fin K, negInd l (u (e l)) = -(du : ℝ) := by
      rw [show (du : ℝ) = ∑ l : Fin K, (if u (e l) < pLine l then (1 : ℝ) else 0) by
        dsimp only [du]; rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [negInd]; split_ifs <;> ring
    have hs_Y : ∑ l : Fin K, Y l u = (∑ l : Fin K, pLine l) - (du : ℝ) := by
      simp only [Y, g, hint, sub_neg_eq_add, Finset.sum_add_distrib, hs_neg]; ring
    have hs_p : (K : ℝ) * p_min ≤ ∑ l : Fin K, pLine l := by
      simpa using Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ (hpLine l).1
    change (p_min - 5 / 8) * (K : ℝ) ≤ ∑ l : Fin K, Y l u; rw [hs_Y]; linarith
  refine (measureReal_mono hsub).trans (htail.trans_eq (congrArg Real.exp ?_))
  rw [show (↑(∑ _l : Fin K, (1 / 4 : ℝ≥0)) : ℝ) = (K : ℝ) / 4 by simp [div_eq_mul_inv]]
  field_simp [hK_pos.ne']; ring
/-- **High-probability strict-support feasibility, dual attainment, and `dualScalingFactor` bound
on `unifStepMeasure K K`**. -/
theorem unifStepMeasure_exists_dualMin_prob_ge {K : ℕ} (hK : 1 ≤ K)
    {lam ψ_min p_min p_max : ℝ} (hlam : 0 < lam) (hψ_min : 0 < ψ_min) (hp_min : 5 / 8 < p_min)
    (hp_max : p_max ≤ 1) {C : Matrix (Fin K) (Fin K) ℝ}
    (hΨ : ∀ j k, gibbsKernel C lam j k ∈ Set.Icc ψ_min 1)
    {pStar : Fin K → Fin K → ℝ} (hpStar : ∀ j k, pStar j k ∈ Set.Icc p_min p_max) :
    let a : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K; let b : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    1 - 2 * (K : ℝ) * Real.exp (-2 * (p_min - 5 / 8) ^ 2 * (K : ℝ)) ≤
      (unifStepMeasure K K).real {u : Fin K × Fin K → ℝ |
        let I := unifSampledSupport pStar u; let Ψhat := sampledKernel (gibbsKernel C lam) pStar I
        Matrix.HasStrictSupportFeasible I a b ∧ (∃ uStar vStar,
          IsMinOn (Function.uncurry (dualObj a b lam Ψhat)) Set.univ (uStar, vStar) ∧
          dualScalingFactor lam Ψhat uStar vStar ≤ 4 * (p_max / p_min) ^ 2 / ψ_min ^ 2) ∧
        (∀ uDual vDual,
          IsMinOn (Function.uncurry (dualObj a b lam Ψhat)) Set.univ (uDual, vDual) →
          dualScalingFactor lam Ψhat uDual vDual ≤ 4 * (p_max / p_min) ^ 2 / ψ_min ^ 2)} := by
  classical intro a b; let deg := (5 * K) / 8 + 1
  have hp01 : ∀ j k, pStar j k ∈ Set.Icc p_min 1 :=
    fun j k ↦ ⟨(hpStar j k).1, (hpStar j k).2.trans hp_max⟩
  let H : Set (Fin K × Fin K → ℝ) := {u |
    (∀ j : Fin K, deg ≤ (Finset.univ.filter fun k ↦ (j, k) ∈ unifSampledSupport pStar u).card) ∧
    (∀ k : Fin K, deg ≤ (Finset.univ.filter fun j ↦ (j, k) ∈ unifSampledSupport pStar u).card)}
  have hH_meas : MeasurableSet H := measurableSet_unifSampledSupport_pred pStar fun I ↦
    (∀ j : Fin K, deg ≤ (Finset.univ.filter fun k : Fin K ↦ (j, k) ∈ I).card) ∧
    (∀ k : Fin K, deg ≤ (Finset.univ.filter fun j : Fin K ↦ (j, k) ∈ I).card)
  let B_row : Fin K → Set (Fin K × Fin K → ℝ) :=
    fun j ↦ {u | ¬ (deg ≤ (Finset.univ.filter fun k : Fin K ↦ u (j, k) < pStar j k).card)}
  let B_col : Fin K → Set (Fin K × Fin K → ℝ) :=
    fun k ↦ {u | ¬ (deg ≤ (Finset.univ.filter fun j : Fin K ↦ u (j, k) < pStar j k).card)}
  have hcompl_sub : Hᶜ ⊆ (⋃ j ∈ (Finset.univ : Finset (Fin K)), B_row j) ∪
      (⋃ k ∈ (Finset.univ : Finset (Fin K)), B_col k) := fun u hu ↦ by
    simp only [H, Set.mem_compl_iff, Set.mem_ofPred, mem_unifSampledSupport_iff,
      not_and_or, not_forall] at hu
    exact hu.elim (fun ⟨j, hj⟩ ↦ Or.inl (Set.mem_biUnion (Finset.mem_univ j) hj))
      (fun ⟨k, hk⟩ ↦ Or.inr (Set.mem_biUnion (Finset.mem_univ k) hk))
  let tail := Real.exp (-2 * (p_min - 5 / 8) ^ 2 * (K : ℝ))
  have hcompl_le : (unifStepMeasure K K).real Hᶜ ≤ 2 * (K : ℝ) * tail :=
    (((measureReal_mono hcompl_sub).trans (measureReal_union_le _ _)).trans
      (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _))).trans
      ((add_le_add (Finset.sum_le_sum fun j _ ↦ line_low_degree_prob_le hK hp_min
          (fun k ↦ hp01 j k) ⟨fun k ↦ (j, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
        (Finset.sum_le_sum fun k _ ↦ line_low_degree_prob_le hK hp_min
          (fun j ↦ hp01 j k) ⟨fun j ↦ (j, k), fun _ _ h ↦ (Prod.mk.inj h).1⟩)).trans_eq
        (by dsimp only [tail]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring))
  have hsum_one : (unifStepMeasure K K).real H + (unifStepMeasure K K).real Hᶜ = 1 := by
    simpa [Measure.real] using
      measureReal_add_measureReal_compl (μ := unifStepMeasure K K) hH_meas
  refine (show 1 - 2 * (K : ℝ) * tail ≤ (unifStepMeasure K K).real H by linarith).trans
    (measureReal_mono fun u ⟨hrow, hcol⟩ ↦ ?_)
  obtain ⟨⟨uStar, vStar, hmin⟩, hall⟩ :=
    exists_dualMin_and_dualScalingFactor_le_of_high_degree hK (by omega) hrow hcol
      hlam hψ_min (by linarith) hΨ hpStar
  exact ⟨hasStrictSupportFeasible_of_high_degree hK (by omega) hrow hcol,
    ⟨uStar, vStar, hmin, hall uStar vStar hmin⟩, hall⟩

/-! ### Asymptotic rate lemmas under mesh refinement -/
/-- Deterministic non-asymptotic stationarity upper bound in S-ERALM. -/
noncomputable def seralmUpperBound {N : ℕ} {m n : Fin N → ℕ}
    (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) (L fInit fLow : ℝ) (tMax : ℕ)
    (lamHat gamma iota c2_hat c3 : ℝ) (n_s : Fin N → ℕ) : ℝ :=
  2 * maxDiamBound a b * (2 * (N : ℝ) + 1) * Real.sqrt (L * (fInit - fLow) / (tMax : ℝ)) +
    2 * (N : ℝ) * lamHat * maxNegEntropyOuterProd a b + lamHat * maxDiamBound a b *
      (∑ i : Fin N, Real.sqrt ((n_s i : ℝ) + iota * ((m i : ℝ) * (n i : ℝ))) *
        Real.log (1 / ((1 - gamma) * minMarginWeight (a i) (b i) * (n_s i : ℝ)))) +
    lamHat * ∑ i : Fin N, (c2_hat * c3) / ((Real.log ((m i + n i : ℕ) : ℝ)) ^ 2 - c3)
theorem seralmUpperBound_def {N : ℕ} {m n : Fin N → ℕ}
    (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) (L fInit fLow : ℝ) (tMax : ℕ)
    (lamHat gamma iota c2_hat c3 : ℝ) (n_s : Fin N → ℕ) :
    seralmUpperBound a b L fInit fLow tMax lamHat gamma iota c2_hat c3 n_s =
      2 * maxDiamBound a b * (2 * (N : ℝ) + 1) * Real.sqrt (L * (fInit - fLow) / (tMax : ℝ)) +
        2 * (N : ℝ) * lamHat * maxNegEntropyOuterProd a b + lamHat * maxDiamBound a b *
          (∑ i : Fin N, Real.sqrt ((n_s i : ℝ) + iota * ((m i : ℝ) * (n i : ℝ))) *
            Real.log (1 / ((1 - gamma) * minMarginWeight (a i) (b i) * (n_s i : ℝ)))) +
        lamHat * ∑ i : Fin N, (c2_hat * c3) / ((Real.log ((m i + n i : ℕ) : ℝ)) ^ 2 - c3) := rfl
private lemma sum_rpow_le_of_balanced {N : ℕ} {m n : ℕ → Fin N → ℕ} {xi p : ℝ}
    (hxi : 0 ≤ xi) (hp : 0 ≤ p) (hbal : HasBalancedBlockSizes m n xi) (k : ℕ) (i : Fin N) :
    ∑ j : Fin N, ((m k j + n k j : ℕ) : ℝ) ^ p ≤
      (N : ℝ) * xi ^ p * ((m k i + n k i : ℕ) : ℝ) ^ p :=
  (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (Nat.cast_nonneg _) (hbal.2 k j i) hp).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.mul_rpow hxi (Nat.cast_nonneg _), ← mul_assoc])
/-- Under `HasBalancedBlockSizes`, positive block dimensions, and `∑ i, (m k i + n k i) → ∞`,
we have `0 < xi` and every block dimension `(m k i + n k i : ℝ)` tends to `+∞`. -/
theorem balanced_block_dim_tendsto_atTop {N : ℕ} (hN : 0 < N)
    {m n : ℕ → Fin N → ℕ} (hmn : ∀ k i, 1 ≤ m k i ∧ 1 ≤ n k i) {xi : ℝ}
    (hbal : HasBalancedBlockSizes m n xi)
    (hdiv : Tendsto (fun k ↦ ∑ i : Fin N, (m k i + n k i)) atTop atTop) :
    0 < xi ∧ ∀ i : Fin N, Tendsto (fun k ↦ ((m k i + n k i : ℕ) : ℝ)) atTop atTop := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hxi_pos : 0 < xi := by
    have h2 : (2 : ℝ) ≤ ((m 0 i₀ + n 0 i₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add (hmn 0 i₀).1 (hmn 0 i₀).2
    by_contra hnp; push Not at hnp; nlinarith [hbal.2 0 i₀ i₀]
  refine ⟨hxi_pos, fun i ↦ ?_⟩
  have hS_atTop : Tendsto (fun k ↦ ∑ j : Fin N, ((m k j + n k j : ℕ) : ℝ)) atTop atTop :=
    (show (fun k ↦ ∑ j : Fin N, ((m k j + n k j : ℕ) : ℝ)) =
      fun k ↦ ((∑ j : Fin N, (m k j + n k j) : ℕ) : ℝ) by ext k; simp) ▸
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp hdiv
  have hNxi_pos : 0 < (N : ℝ) * xi := mul_pos (Nat.cast_pos.2 hN) hxi_pos
  refine tendsto_atTop_mono (fun k ↦ ?_) (hS_atTop.atTop_div_const hNxi_pos)
  rw [div_le_iff₀ hNxi_pos]
  exact (Finset.sum_le_sum fun j _ ↦ hbal.2 k j i).trans_eq (by simp; ring)
/-- **Vanishing of the S-ERALM deterministic upper bound** as total block dimension diverges. -/
theorem seralm_asymptotic_rhs_tendsto_zero {N : ℕ} (hN : 0 < N) {m n : ℕ → Fin N → ℕ}
    {a : ∀ k i, Fin (m k i) → ℝ} {b : ∀ k i, Fin (n k i) → ℝ} {L : ℕ → ℝ}
    {f : ∀ k, BlockMatrix (m k) (n k) → ℝ}
    {grad : ∀ k i, BlockMatrix (m k) (n k) → Matrix (Fin (m k i)) (Fin (n k i)) ℝ}
    {fLow q theta C_L xi nu gamma eta iota c2_hat c3 M c_t c_ns C_ns : ℝ}
    (hdisc : HasDiscretizationScaling m n a b L f grad fLow q theta C_L)
    (hbal : HasBalancedBlockSizes m n xi)
    (hdiv : Tendsto (fun k ↦ ∑ i : Fin N, (m k i + n k i)) atTop atTop)
    (hnu : 1 / 2 < nu ∧ nu ≤ 1) (hgamma : 0 ≤ gamma ∧ gamma < 1) (heta : theta < eta)
    (hiota : 0 < iota) (hc2_hat : 0 ≤ c2_hat) (hc3 : 0 ≤ c3) (hct : 0 < c_t) (hc_ns : 0 < c_ns)
    (hC_ns : 0 < C_ns) {fInit : ℕ → ℝ} {tMax : ℕ → ℕ} {lamHat : ℕ → ℝ} {n_s : ℕ → Fin N → ℕ}
    (hf_lo : ∀ᶠ k in atTop, fLow ≤ fInit k) (hf_hi : ∀ᶠ k in atTop, fInit k ≤ M)
    (htMax_lo : ∀ᶠ k in atTop,
      c_t * (∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ eta) ≤ (tMax k : ℝ))
    (hns_lo : ∀ᶠ k in atTop, ∀ i : Fin N,
      c_ns * (((m k i : ℝ) * (n k i : ℝ) * (Real.log ((m k i + n k i : ℕ) : ℝ)) ^ 4) /
        (((m k i + n k i : ℕ) : ℝ) ^ (2 * nu - 1))) ≤ (n_s k i : ℝ))
    (hns_hi : ∀ᶠ k in atTop, ∀ i : Fin N, (n_s k i : ℝ) ≤
      C_ns * (((m k i : ℝ) * (n k i : ℝ) * (Real.log ((m k i + n k i : ℕ) : ℝ)) ^ 4) /
        (((m k i + n k i : ℕ) : ℝ) ^ (2 * nu - 1))))
    (hlam_nn : ∀ᶠ k in atTop, 0 ≤ lamHat k)
    (hlam_o : Tendsto (fun k ↦ lamHat k * ∑ i : Fin N, Real.sqrt ((m k i : ℝ) * (n k i : ℝ)) *
        Real.log ((m k i + n k i : ℕ) : ℝ)) atTop (nhds 0)) :
    Tendsto (fun k ↦ seralmUpperBound (a k) (b k) (L k) (fInit k) fLow (tMax k)
        (lamHat k) gamma iota c2_hat c3 (n_s k)) atTop (nhds 0) := by
  obtain ⟨hq, htheta, hCL, hmn_ge1, _, ha_nn, hb_nn, ha1, hb1, hqa, hqb, hLip⟩ := hdisc
  obtain ⟨hxi_pos, hD_atTop⟩ := balanced_block_dim_tendsto_atTop hN hmn_ge1 hbal hdiv
  let i₀ : Fin N := ⟨0, hN⟩; let D : ℕ → Fin N → ℝ := fun k i ↦ ((m k i + n k i : ℕ) : ℝ)
  let r : ℕ → Fin N → ℝ := fun k i ↦ Real.sqrt ((m k i : ℝ) * (n k i : ℝ)) * Real.log (D k i)
  let g3 : ℕ → Fin N → ℝ := fun k i ↦
    Real.sqrt ((n_s k i : ℝ) + iota * ((m k i : ℝ) * (n k i : ℝ))) *
      Real.log (1 / ((1 - gamma) * minMarginWeight (a k i) (b k i) * (n_s k i : ℝ)))
  have h1mg_pos : 0 < 1 - gamma := sub_pos.2 hgamma.2
  have hdBar_le : ∀ k, maxDiamBound (a k) (b k) ≤ q := fun k ↦ (maxDiamBound_le_iff hq.le).2
    fun i ↦ diamBound_le_of_quasiUniform (hmn_ge1 k i).1 (b k i)
      (ha_nn k i) (ha1 k i) hq (hqa k i)
  have hmn_sqrt1 : ∀ k i, (1 : ℝ) ≤ Real.sqrt ((m k i : ℝ) * (n k i : ℝ)) := fun k i ↦
    Real.sqrt_one ▸ Real.sqrt_le_sqrt
      (by exact_mod_cast Nat.mul_le_mul (hmn_ge1 k i).1 (hmn_ge1 k i).2)
  have hev_D : ∀ᶠ k in atTop, ∀ i : Fin N, Real.exp 1 ≤ D k i ∧
      c3 + 1 ≤ (Real.log (D k i)) ^ 2 ∧
      C_ns * ((Real.log (D k i)) ^ 4 / (D k i) ^ (2 * nu - 1)) ≤ 1 := by
    rw [Filter.eventually_all]; intro i
    have hpoly := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ)
      (by linarith [hnu.1] : 0 < 2 * nu - 1)).tendsto_div_nhds_zero).comp (hD_atTop i)
    filter_upwards [(hD_atTop i).eventually_ge_atTop (Real.exp 1),
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Real.tendsto_log_atTop.comp (hD_atTop i))).eventually_ge_atTop (c3 + 1),
      hpoly.eventually (gt_mem_nhds (one_div_pos.2 hC_ns))] with k hk1 hk2 hk3
    have hk3' : (Real.log (D k i)) ^ 4 / (D k i) ^ (2 * nu - 1) < 1 / C_ns :=
      (Real.rpow_ofNat (Real.log (D k i)) 4) ▸ hk3
    exact ⟨hk1, hk2, (le_div_iff₀' hC_ns).1 hk3'.le⟩
  have hlog1_of : ∀ k i, Real.exp 1 ≤ D k i → 1 ≤ Real.log (D k i) := fun k i hk ↦ by
    have h := Real.log_le_log (Real.exp_pos 1) hk; rwa [Real.log_exp] at h
  have hT1 : Tendsto (fun k ↦ 2 * maxDiamBound (a k) (b k) * (2 * (N : ℝ) + 1) *
      Real.sqrt (L k * (fInit k - fLow) / (tMax k : ℝ))) atTop (nhds 0) := by
    let C1 : ℝ := C_L * (N : ℝ) * xi ^ theta * max 0 (M - fLow) / c_t
    have hmaj : Tendsto (fun k ↦ 2 * q * (2 * (N : ℝ) + 1) *
        Real.sqrt (C1 * ((D k i₀) ^ (-(eta - theta))))) atTop (nhds 0) := by
      have hm := ((tendsto_rpow_neg_atTop (sub_pos.2 heta)).comp (hD_atTop i₀)).const_mul C1
      rw [mul_zero] at hm
      have hs := ((Real.continuous_sqrt.tendsto 0).comp hm).const_mul (2 * q * (2 * (N : ℝ) + 1))
      rwa [Real.sqrt_zero, mul_zero] at hs
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg
      (mul_nonneg zero_le_two (maxDiamBound_nonneg _ _)) (by positivity)) (Real.sqrt_nonneg _))
      ?_ hmaj
    filter_upwards [hf_lo, hf_hi, htMax_lo, hev_D] with k hfl hfh htlo hkD
    have hD0_pos : 0 < D k i₀ := lt_of_lt_of_le (Real.exp_pos 1) (hkD i₀).1
    have hL_ub : L k ≤ C_L * (N : ℝ) * xi ^ theta * (D k i₀) ^ theta := (hLip k).2.2.trans
      ((mul_le_mul_of_nonneg_left (sum_rpow_le_of_balanced hxi_pos.le htheta hbal k i₀)
        hCL.le).trans_eq (by ring))
    have ht_lb : c_t * (D k i₀) ^ eta ≤ (tMax k : ℝ) :=
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i : Fin N ↦ (D k i) ^ eta)
        (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) eta)
        (Finset.mem_univ i₀)) hct.le).trans htlo
    have hnum : L k * (fInit k - fLow) ≤
        (C_L * (N : ℝ) * xi ^ theta * max 0 (M - fLow)) * (D k i₀) ^ theta := by
      linarith [mul_le_mul hL_ub ((sub_le_sub_right hfh fLow).trans (le_max_right 0 _))
        (sub_nonneg.2 hfl) (by positivity)]
    have hquot : L k * (fInit k - fLow) / (tMax k : ℝ) ≤ C1 * ((D k i₀) ^ (-(eta - theta))) := by
      refine ((div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity)
          (mul_pos hct (Real.rpow_pos_of_pos hD0_pos eta)) ht_lb)).trans_eq ?_
      dsimp only [C1]; rw [show (D k i₀) ^ (-(eta - theta)) = (D k i₀) ^ theta / (D k i₀) ^ eta by
        rw [← Real.rpow_sub hD0_pos]; congr 1; ring]
      field_simp [hct.ne', (Real.rpow_pos_of_pos hD0_pos eta).ne']
    exact mul_le_mul (by nlinarith [hdBar_le k]) (Real.sqrt_le_sqrt hquot)
      (Real.sqrt_nonneg _) (by positivity)
  let C_log : ℝ := |Real.log (q / ((1 - gamma) * c_ns))| + 1
  let C_tot : ℝ := 2 * (N : ℝ) * (3 + 2 * |Real.log q|) +
    q * Real.sqrt (1 + iota) * C_log + (N : ℝ) * (c2_hat * c3)
  let tailSum : ℕ → ℝ := fun k ↦ 2 * (N : ℝ) * maxNegEntropyOuterProd (a k) (b k) +
    maxDiamBound (a k) (b k) * (∑ i : Fin N, g3 k i) +
    ∑ i : Fin N, (c2_hat * c3) / ((Real.log (D k i)) ^ 2 - c3)
  have hT234 : Tendsto (fun k ↦ lamHat k * tailSum k) atTop (nhds 0) := by
    have hmaj : Tendsto (fun k ↦ C_tot * (lamHat k * ∑ i : Fin N, r k i)) atTop (nhds 0) := by
      have h := hlam_o.const_mul C_tot; rwa [mul_zero] at h
    have hev_ts : ∀ᶠ k in atTop, 0 ≤ tailSum k ∧ tailSum k ≤ C_tot * ∑ i : Fin N, r k i := by
      filter_upwards [hns_lo, hns_hi, hev_D] with k hnsk_lo hnsk_hi hkD
      have hr_nn : ∀ i, 0 ≤ r k i := fun i ↦
        mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (hlog1_of k i (hkD i).1))
      have hr_ge1 : 1 ≤ ∑ i : Fin N, r k i :=
        (one_le_mul_of_one_le_of_one_le (hmn_sqrt1 k i₀) (hlog1_of k i₀ (hkD i₀).1)).trans
          (Finset.single_le_sum (fun i _ ↦ hr_nn i) (Finset.mem_univ i₀))
      have hh_nn : 0 ≤ maxNegEntropyOuterProd (a k) (b k) := by
        have hent0 := neg_nonneg.2 (negEntropy_nonpos (ha1 k i₀)
          (outerProd_mem_transportPolytope (ha_nn k i₀) (hb_nn k i₀) (ha1 k i₀) (hb1 k i₀)))
        simp only [maxNegEntropyOuterProd_def, hN, ↓reduceDIte]
        exact hent0.trans ((Finset.le_fold_max _).2 (Or.inl le_rfl))
      have hh_ub : maxNegEntropyOuterProd (a k) (b k) ≤
          (3 + 2 * |Real.log q|) * ∑ i : Fin N, r k i := by
        have hbd : ∀ i : Fin N, -negEntropy (outerProd (a k i) (b k i)) ≤
            (3 + 2 * |Real.log q|) * ∑ i' : Fin N, r k i' := fun i ↦ by
          have h1 := neg_negEntropy_outerProd_le_of_quasiUniform (hmn_ge1 k i).1 (hmn_ge1 k i).2
            (ha_nn k i) (hb_nn k i) (ha1 k i) (hb1 k i) hq (hqa k i) (hqb k i)
          have hmn_pos : 0 < (m k i : ℝ) * (n k i : ℝ) :=
            mul_pos (by exact_mod_cast (hmn_ge1 k i).1) (by exact_mod_cast (hmn_ge1 k i).2)
          have hlog_mn : Real.log ((m k i : ℝ) * (n k i : ℝ)) ≤ 2 * Real.log (D k i) :=
            (Real.log_le_log hmn_pos (show (m k i : ℝ) * (n k i : ℝ) ≤ (D k i) ^ 2 by
              dsimp only [D]; rw [Nat.cast_add]; nlinarith)).trans_eq
              (by rw [Real.log_pow, Nat.cast_ofNat])
          have hle_s : Real.log (D k i) ≤ ∑ i' : Fin N, r k i' :=
            (le_mul_of_one_le_left (zero_le_one.trans (hlog1_of k i (hkD i).1))
              (hmn_sqrt1 k i)).trans (Finset.single_le_sum (fun i' _ ↦ hr_nn i')
                (Finset.mem_univ i))
          nlinarith [le_abs_self (Real.log q), abs_nonneg (Real.log q), hr_ge1]
        simp only [maxNegEntropyOuterProd_def, hN, ↓reduceDIte]
        exact (Finset.fold_max_le _).2 ⟨hbd i₀, fun i _ ↦ hbd i⟩
      have hg3 : ∀ i, 0 ≤ g3 k i ∧ g3 k i ≤ (Real.sqrt (1 + iota) * C_log) * r k i := fun i ↦ by
        have hm_pos : 0 < m k i := lt_of_lt_of_le Nat.zero_lt_one (hmn_ge1 k i).1
        have hn_pos : 0 < n k i := lt_of_lt_of_le Nat.zero_lt_one (hmn_ge1 k i).2
        have hmn_r : 0 < (m k i : ℝ) * (n k i : ℝ) :=
          mul_pos (Nat.cast_pos.2 hm_pos) (Nat.cast_pos.2 hn_pos)
        have ha_pos : ∀ j, 0 < a k i j := fun j ↦ lt_of_lt_of_le (by positivity)
          (marginal_quasiUniform_bounds (hmn_ge1 k i).1 (ha1 k i) hq (hqa k i) j).2.1
        have hb_pos : ∀ l, 0 < b k i l := fun l ↦ lt_of_lt_of_le (by positivity)
          (marginal_quasiUniform_bounds (hmn_ge1 k i).2 (hb1 k i) hq (hqb k i) l).2.1
        have hw_lo := minMarginWeight_ge_of_quasiUniform hm_pos hn_pos ha_pos hb_pos
          (hqa k i) (hqb k i)
        have hw_hi := minMarginWeight_le_inv_card ⟨⟨0, hm_pos⟩, ha_pos _⟩ ⟨⟨0, hn_pos⟩, hb_pos _⟩
        have hD_pos : 0 < D k i := lt_of_lt_of_le (Real.exp_pos 1) (hkD i).1
        have hD_ge1 : 1 ≤ D k i := le_trans (by linarith [Real.add_one_le_exp 1]) (hkD i).1
        have hlog1 : 1 ≤ Real.log (D k i) := hlog1_of k i (hkD i).1
        have hns_le_mn : (n_s k i : ℝ) ≤ (m k i : ℝ) * (n k i : ℝ) := by
          have heq_ns : C_ns * (((m k i : ℝ) * (n k i : ℝ) * (Real.log (D k i)) ^ 4) /
              (D k i) ^ (2 * nu - 1)) = ((m k i : ℝ) * (n k i : ℝ)) *
              (C_ns * ((Real.log (D k i)) ^ 4 / (D k i) ^ (2 * nu - 1))) := by ring
          exact (heq_ns ▸ hnsk_hi i).trans
            ((mul_le_mul_of_nonneg_left (hkD i).2.2 hmn_r.le).trans_eq (mul_one _))
        let den := (1 - gamma) * minMarginWeight (a k i) (b k i) * (n_s k i : ℝ)
        have hprod_le1 : den ≤ 1 := by
          have hw_ns : minMarginWeight (a k i) (b k i) * (n_s k i : ℝ) ≤ 1 :=
            (mul_le_mul hw_hi hns_le_mn (Nat.cast_nonneg _) (by positivity)).trans_eq
              (one_div_mul_cancel hmn_r.ne')
          have hmw_nn : 0 ≤ minMarginWeight (a k i) (b k i) * (n_s k i : ℝ) :=
            mul_nonneg (le_trans (by positivity) hw_lo) (Nat.cast_nonneg _)
          dsimp only [den]; nlinarith [hgamma.1]
        have hprod_ge : (((1 - gamma) * c_ns) / q) / D k i ≤ den := by
          have hpow_le : (D k i) ^ (2 * nu - 1) ≤ D k i :=
            (Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith [hnu.2])).trans_eq
              (Real.rpow_one _)
          have hns_ge' : c_ns * ((m k i : ℝ) * (n k i : ℝ)) / D k i ≤ (n_s k i : ℝ) := by
            refine (div_le_div_of_nonneg_left (by positivity)
              (Real.rpow_pos_of_pos hD_pos _) hpow_le).trans (le_trans ?_ (hnsk_lo i))
            dsimp only [D]; rw [mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hD_pos.le _)
            nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hlog1 (n := 4))
              (show 0 ≤ c_ns * ((m k i : ℝ) * (n k i : ℝ)) by positivity)]
          refine le_of_eq_of_le ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hw_lo h1mg_pos.le)
            hns_ge' (by positivity) (mul_nonneg h1mg_pos.le (le_trans (by positivity) hw_lo)))
          field_simp [hq.ne', hmn_r.ne', hD_pos.ne']
        have hden_pos : 0 < den := lt_of_lt_of_le (by positivity) hprod_ge
        have hlog_nn : 0 ≤ Real.log (1 / den) :=
          Real.log_nonneg ((one_le_div hden_pos).2 hprod_le1)
        have hlog_ub : Real.log (1 / den) ≤ C_log * Real.log (D k i) := by
          have hinv : 1 / den ≤ (q / ((1 - gamma) * c_ns)) * D k i :=
            (one_div_le_one_div_of_le (by positivity) hprod_ge).trans_eq
              (by field_simp [h1mg_pos.ne', hc_ns.ne', hq.ne', hD_pos.ne'])
          refine (Real.log_le_log (one_div_pos.2 hden_pos) hinv).trans ?_
          rw [Real.log_mul (by positivity) hD_pos.ne']; dsimp only [C_log]
          linarith [le_abs_self (Real.log (q / ((1 - gamma) * c_ns))),
            le_mul_of_one_le_right (abs_nonneg (Real.log (q / ((1 - gamma) * c_ns)))) hlog1]
        have hsqrt_ub : Real.sqrt ((n_s k i : ℝ) + iota * ((m k i : ℝ) * (n k i : ℝ))) ≤
            Real.sqrt (1 + iota) * Real.sqrt ((m k i : ℝ) * (n k i : ℝ)) :=
          Real.sqrt_mul (by positivity : 0 ≤ 1 + iota) _ ▸ Real.sqrt_le_sqrt (by linarith)
        exact ⟨mul_nonneg (Real.sqrt_nonneg _) hlog_nn, (mul_le_mul hsqrt_ub hlog_ub
          hlog_nn (by positivity)).trans_eq (by dsimp only [r]; ring)⟩
      have hsum_g3_nn : 0 ≤ ∑ i : Fin N, g3 k i := Finset.sum_nonneg fun i _ ↦ (hg3 i).1
      have hsum_g3_ub : maxDiamBound (a k) (b k) * (∑ i : Fin N, g3 k i) ≤
          (q * Real.sqrt (1 + iota) * C_log) * ∑ i : Fin N, r k i := by
        have hs : (∑ i : Fin N, g3 k i) ≤
            (Real.sqrt (1 + iota) * C_log) * ∑ i : Fin N, r k i := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hg3 i).2
        exact (mul_le_mul (hdBar_le k) hs hsum_g3_nn hq.le).trans_eq (by ring)
      have h4_nn : 0 ≤ ∑ i : Fin N, (c2_hat * c3) / ((Real.log (D k i)) ^ 2 - c3) :=
        Finset.sum_nonneg fun i _ ↦
          div_nonneg (mul_nonneg hc2_hat hc3) (by linarith [(hkD i).2.1])
      have h4_ub : (∑ i : Fin N, (c2_hat * c3) / ((Real.log (D k i)) ^ 2 - c3)) ≤
          ((N : ℝ) * (c2_hat * c3)) * ∑ i : Fin N, r k i :=
        ((Finset.sum_le_sum fun i _ ↦ div_le_self (mul_nonneg hc2_hat hc3)
          (by linarith [(hkD i).2.1])).trans_eq (by simp)).trans
          (le_mul_of_one_le_right (by positivity) hr_ge1)
      refine ⟨add_nonneg (add_nonneg (mul_nonneg (by positivity) hh_nn)
        (mul_nonneg (maxDiamBound_nonneg _ _) hsum_g3_nn)) h4_nn, ?_⟩
      dsimp only [tailSum, C_tot]
      linarith [mul_le_mul_of_nonneg_left hh_ub (show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity)]
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [hlam_nn, hev_ts] with k hlk hts; exact mul_nonneg hlk hts.1
    · filter_upwards [hlam_nn, hev_ts] with k hlk hts
      exact (mul_le_mul_of_nonneg_left hts.2 hlk).trans_eq (by ring)
  have hsum := hT1.add hT234; rw [add_zero] at hsum
  exact hsum.congr fun k ↦ by rw [seralmUpperBound_def]; dsimp only [tailSum, D, g3]; ring

/-- **Convergence of S-ERALM multi-step success probability to `1`** as total block dimension
diverges. -/
theorem seralm_asymptotic_prob_tendsto_one {N : ℕ} (hN : 0 < N)
    {m n : ℕ → Fin N → ℕ} (hmn : ∀ k i, 1 ≤ m k i ∧ 1 ≤ n k i) {xi : ℝ}
    (hbal : HasBalancedBlockSizes m n xi)
    (hdiv : Tendsto (fun k ↦ ∑ i : Fin N, (m k i + n k i)) atTop atTop)
    {eta eps zeta iota C_t : ℝ} (heta : 0 ≤ eta) (heps : 0 < eps)
    (hzeta : Real.sqrt eta * eps ^ 2 / 4 < zeta) (hiota : 0 < iota) (hCt : 0 < C_t)
    {tMax : ℕ → ℕ} (htMax_hi : ∀ᶠ k in atTop,
      (tMax k : ℝ) ≤ C_t * ∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ eta) :
    Tendsto (fun k ↦ ∏ i : Fin N, (max 0 (1 -
      2 * Real.exp (-16 * zeta ^ 2 * (Real.log ((m k i + n k i : ℕ) : ℝ)) ^ 4 / eps ^ 4) -
      Real.exp (-2 * iota ^ 2 * (m k i : ℝ) * (n k i : ℝ)))) ^ (tMax k)) atTop (nhds 1) := by
  obtain ⟨hxi_pos, hD_atTop⟩ := balanced_block_dim_tendsto_atTop hN hmn hbal hdiv
  let D : ℕ → Fin N → ℝ := fun k i ↦ ((m k i + n k i : ℕ) : ℝ)
  let d1 : ℕ → Fin N → ℝ :=
    fun k i ↦ 2 * Real.exp (-16 * zeta ^ 2 * (Real.log (D k i)) ^ 4 / eps ^ 4)
  let d2 : ℕ → Fin N → ℝ := fun k i ↦ Real.exp (-2 * iota ^ 2 * (m k i : ℝ) * (n k i : ℝ))
  let β : ℝ := 16 * zeta ^ 2 / eps ^ 4; let K_bal : ℝ := C_t * (N : ℝ) * xi ^ eta
  have heta_lt_β : eta < β := by
    have hsq := pow_lt_pow_left₀ hzeta (by positivity) (by norm_num : 2 ≠ 0)
    rw [div_pow, mul_pow, Real.sq_sqrt heta] at hsq
    dsimp only [β]; rw [lt_div_iff₀ (pow_pos heps 4)]; linarith
  suffices hprod : Tendsto (fun k ↦ ∏ i : Fin N, (max 0 (1 - d1 k i - d2 k i)) ^ (tMax k))
      atTop (nhds (∏ _i : Fin N, (1 : ℝ))) by simpa [d1, d2, D] using hprod
  refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
  have ht_ub_ev : ∀ᶠ k in atTop, Real.exp 1 ≤ D k i ∧ (tMax k : ℝ) ≤ K_bal * (D k i) ^ eta := by
    filter_upwards [htMax_hi, (hD_atTop i).eventually_ge_atTop (Real.exp 1)] with k htk hkD
    exact ⟨hkD, (htk.trans (mul_le_mul_of_nonneg_left
      (sum_rpow_le_of_balanced hxi_pos.le heta hbal k i) hCt.le)).trans_eq
      (by dsimp only [K_bal]; ring)⟩
  have hz1 : Tendsto (fun k ↦ (tMax k : ℝ) * d1 k i) atTop (nhds 0) := by
    have hrpow := ((tendsto_rpow_neg_atTop (sub_pos.2 heta_lt_β)).comp (hD_atTop i)).const_mul
      (2 * K_bal)
    rw [mul_zero] at hrpow
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by dsimp only [d1]; positivity) ?_ hrpow
    filter_upwards [ht_ub_ev] with k ⟨hkD, ht_ub⟩
    have hD_pos : 0 < D k i := lt_of_lt_of_le (Real.exp_pos 1) hkD
    have hlog1 : 1 ≤ Real.log (D k i) := by
      have h := Real.log_le_log (Real.exp_pos 1) hkD; rwa [Real.log_exp] at h
    have hexp1 : Real.exp (-16 * zeta ^ 2 * (Real.log (D k i)) ^ 4 / eps ^ 4) ≤
        (D k i) ^ (-β) := by
      rw [Real.rpow_def_of_pos hD_pos]; refine Real.exp_le_exp.2 ?_
      rw [show -16 * zeta ^ 2 * (Real.log (D k i)) ^ 4 / eps ^ 4 =
        -β * (Real.log (D k i)) ^ 4 by dsimp only [β]; ring]
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log (D k i) ≤ (Real.log (D k i)) ^ 4 by
        nlinarith [one_le_pow₀ hlog1 (n := 3)]) (lt_of_le_of_lt heta heta_lt_β).le]
    calc (tMax k : ℝ) * d1 k i
        ≤ (K_bal * (D k i) ^ eta) * (2 * (D k i) ^ (-β)) :=
          mul_le_mul ht_ub (mul_le_mul_of_nonneg_left hexp1 zero_le_two)
            (by dsimp only [d1]; positivity) (by positivity)
      _ = 2 * K_bal * ((D k i) ^ (-(β - eta))) := by
          rw [show (K_bal * (D k i) ^ eta) * (2 * (D k i) ^ (-β)) =
            2 * K_bal * ((D k i) ^ eta * (D k i) ^ (-β)) by ring, ← Real.rpow_add hD_pos]
          congr 2; ring
  have hz2 : Tendsto (fun k ↦ (tMax k : ℝ) * d2 k i) atTop (nhds 0) := by
    have hexp := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero eta (iota ^ 2)
      (sq_pos_of_pos hiota)).comp (hD_atTop i)).const_mul K_bal
    rw [mul_zero] at hexp
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by dsimp only [d2]; positivity) ?_ hexp
    filter_upwards [ht_ub_ev] with k ⟨_, ht_ub⟩
    have hmn_ge : D k i ≤ 2 * ((m k i : ℝ) * (n k i : ℝ)) := by
      have hm1 : (1 : ℝ) ≤ (m k i : ℝ) := by exact_mod_cast (hmn k i).1
      have hn1 : (1 : ℝ) ≤ (n k i : ℝ) := by exact_mod_cast (hmn k i).2
      dsimp only [D]; rw [Nat.cast_add]; nlinarith
    have hexp2 : d2 k i ≤ Real.exp (-iota ^ 2 * D k i) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg iota])
    refine (mul_le_mul ht_ub hexp2 (by dsimp only [d2]; positivity) (by positivity)).trans_eq ?_
    dsimp only [D, Function.comp_def]; ring
  let d : ℕ → ℝ := fun k ↦ d1 k i + d2 k i
  have htd : Tendsto (fun k ↦ (tMax k : ℝ) * d k) atTop (nhds 0) := by
    have h := hz1.add hz2; rw [add_zero] at h; exact h.congr fun _ ↦ (mul_add _ _ _).symm
  have hlow : Tendsto (fun k ↦ 1 - (tMax k : ℝ) * d k) atTop (nhds 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).sub htd; rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
  · let u := max 0 (1 - d k)
    have hbern := one_add_mul_le_pow (a := u - 1)
      (by dsimp only [u]; linarith [le_max_left 0 (1 - d k)]) (tMax k)
    rw [add_sub_cancel] at hbern; rw [sub_sub]
    exact (show 1 - (tMax k : ℝ) * d k ≤ 1 + (tMax k : ℝ) * (u - 1) by
      nlinarith [le_max_right 0 (1 - d k), Nat.cast_nonneg (α := ℝ) (tMax k)]).trans hbern
  · have hd0 : 0 ≤ d k := by dsimp only [d, d1, d2]; positivity
    rw [sub_sub]; exact pow_le_one₀ (le_max_left 0 _) (max_le zero_le_one (by linarith))

end Papers.arxiv_2306_16763
