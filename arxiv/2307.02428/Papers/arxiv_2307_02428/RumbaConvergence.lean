module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miles Bakenhus, Sonja Petrović, "Sampling
   lattice points in a polytope: a Bayesian biased algorithm with random updates",
   arXiv:2307.02428 (v1), https://arxiv.org/abs/2307.02428, DOI:
   https://doi.org/10.2140/astat.2024.15.61. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02428.SampleConvergence

/-!
# RUMBA Outer-Loop Selection and `T → ∞` Convergence

Under standard Lean axioms, this module formalizes the outer loop of the Random Updating Moving
Bayesian Algorithm (\textsc{RUMBA}), the adaptive next-point selection rule with mixture weight
$\pi = \mathbf{1}_{\{\mathcal{F}_{t-1}^* \ne \emptyset\}}$, its `T → ∞` convergence in
probability to the full fiber, and the default initial hyperparameters
$\alpha^\pm_{0,k} = 1/K, \beta^\pm_{0,k} = 1$.

## Main declarations

- `uniformFinsetMeasure`, `isProbabilityMeasure_uniformFinsetMeasure`,
  `uniformFinsetMeasure_apply_compl_eq_zero`, `mixtureSelectMeasure`, `rumbaSelectMeasure`,
  `rumbaSelectMeasure_of_sdiff_nonempty`, `rumbaSelectMeasure_of_sdiff_empty`,
  `isProbabilityMeasure_rumbaSelectMeasure`, `rumbaSelectMeasure_mem_ae`
- `RumbaState`, `rumbaInitSampleState`, `rumbaSelectKernel`, `rumbaStepKernel`, `rumbaChainLaw`,
  `tendsto_rumbaChain_discovered_eq_fiber`
- `defaultAlpha`, `defaultBeta`, `defaultAlpha_pos`, `defaultBeta_pos`, `defaultInitialRate`,
  `tendsto_rumbaChain_defaultParams`

## Source correspondence

Formalizes the adaptive selection rule (Equation `(1)`), Algorithm 2.3, Theorem 2.3
(`\label{T:conv}`, Section 2 Subsection 2.1), and the default
initial hyperparameter specification from Section 4, Subsection 4.1 of `arXiv:2307.02428v1`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2307_02428

section SelectionRule

/-- Discrete measurable space on integer vectors `n → ℤ`. -/
scoped instance instMeasurableSpaceIntVec {n : Type*} :
    MeasurableSpace (n → ℤ) := ⊤

/-- Singleton measurability on `n → ℤ`. -/
scoped instance instMeasurableSingletonClassIntVec {n : Type*} :
    MeasurableSingletonClass (n → ℤ) :=
  ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space on finite sets `Finset (n → ℤ)`. -/
scoped instance instMeasurableSpaceFinsetIntVec {n : Type*} :
    MeasurableSpace (Finset (n → ℤ)) := ⊤

/-- Singleton measurability on `Finset (n → ℤ)`. -/
scoped instance instMeasurableSingletonClassFinsetIntVec {n : Type*} :
    MeasurableSingletonClass (Finset (n → ℤ)) :=
  ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on a nonempty finite set `S : Finset α` (and `0` when `S = ∅`). -/
noncomputable def uniformFinsetMeasure {α : Type*} [MeasurableSpace α] (S : Finset α) :
    Measure α :=
  if S.Nonempty then ((S.card : ℝ≥0∞))⁻¹ • ∑ x ∈ S, Measure.dirac x else 0

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) (U : Set α) :
    (∑ x ∈ S, μ x) U = ∑ x ∈ S, μ x U :=
  Finset.cons_induction (by simp) (fun a S ha ih ↦ by simp [ih]) S

/-- `uniformFinsetMeasure S` is a probability measure whenever `S` is nonempty. -/
lemma isProbabilityMeasure_uniformFinsetMeasure {α : Type*} [MeasurableSpace α]
    {S : Finset α} (hS : S.Nonempty) :
    IsProbabilityMeasure (uniformFinsetMeasure S) := by
  classical
  refine ⟨?_⟩
  rw [uniformFinsetMeasure]
  split_ifs
  simp only [FunLike.coe_smul, Pi.smul_apply, finset_sum_measure_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne')
    (ENNReal.natCast_ne_top S.card)

/-- `uniformFinsetMeasure S` assigns zero mass to the complement of `S`. -/
lemma uniformFinsetMeasure_apply_compl_eq_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) :
    uniformFinsetMeasure S ((S : Set α)ᶜ) = 0 := by
  classical
  rw [uniformFinsetMeasure]
  split_ifs with hS
  · simp only [FunLike.coe_smul, Pi.smul_apply, finset_sum_measure_apply, smul_eq_mul]
    have hsum : ∑ x ∈ S, Measure.dirac x ((S : Set α)ᶜ) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Measure.dirac_apply' _ (Finset.measurableSet S).compl]
      simp [Finset.mem_coe.mpr hx]
    rw [hsum, mul_zero]
  · simp

/-- Mixture selection distribution `P(x | F, F_star) = π * Unif(F_star) + (1 - π) * Unif(F)`
combining the uniform distribution on newly discovered elements `F_star` with weight `π` and the
uniform distribution on `F` with weight `1 - π`. -/
noncomputable def mixtureSelectMeasure {α : Type*} [MeasurableSpace α]
    (π : ℝ≥0) (F_star F : Finset α) : Measure α :=
  (π : ℝ≥0∞) • uniformFinsetMeasure F_star +
    ((1 - π : ℝ≥0) : ℝ≥0∞) • uniformFinsetMeasure F

/-- Adaptive next-starting-point selection measure with `π = 1` when `F_curr \ F_prev` is
nonempty and `π = 0` when `F_curr \ F_prev = ∅` (defaulting to `Measure.dirac 0` on the
unreachable empty finset `F_curr = ∅`). -/
noncomputable def rumbaSelectMeasure {n : Type*} [Fintype n]
    (F_prev F_curr : Finset (n → ℤ)) : Measure (n → ℤ) :=
  if F_curr.Nonempty then
    mixtureSelectMeasure (if (F_curr \ F_prev).Nonempty then 1 else 0)
      (F_curr \ F_prev) F_curr
  else
    Measure.dirac 0

/-- When `F_curr \ F_prev` is nonempty, `rumbaSelectMeasure` is uniform on `F_curr \ F_prev`. -/
lemma rumbaSelectMeasure_of_sdiff_nonempty {n : Type*} [Fintype n]
    {F_prev F_curr : Finset (n → ℤ)} (hstar : (F_curr \ F_prev).Nonempty) :
    rumbaSelectMeasure F_prev F_curr = uniformFinsetMeasure (F_curr \ F_prev) := by
  have hcurr : F_curr.Nonempty := hstar.mono Finset.sdiff_subset
  simp [rumbaSelectMeasure, hcurr, mixtureSelectMeasure, hstar]

/-- When `F_curr` is nonempty and `F_curr \ F_prev = ∅`, `rumbaSelectMeasure` is uniform on
`F_curr`. -/
lemma rumbaSelectMeasure_of_sdiff_empty {n : Type*} [Fintype n]
    {F_prev F_curr : Finset (n → ℤ)} (hcurr : F_curr.Nonempty) (hstar : F_curr \ F_prev = ∅) :
    rumbaSelectMeasure F_prev F_curr = uniformFinsetMeasure F_curr := by
  have hnot : ¬ (F_curr \ F_prev).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hstar
  simp [rumbaSelectMeasure, hcurr, mixtureSelectMeasure, hnot]

/-- `rumbaSelectMeasure F_prev F_curr` is always a probability measure. -/
noncomputable instance isProbabilityMeasure_rumbaSelectMeasure {n : Type*} [Fintype n]
    (F_prev F_curr : Finset (n → ℤ)) :
    IsProbabilityMeasure (rumbaSelectMeasure F_prev F_curr) := by
  by_cases hcurr : F_curr.Nonempty
  · by_cases hstar : (F_curr \ F_prev).Nonempty
    · rw [rumbaSelectMeasure_of_sdiff_nonempty hstar]
      exact isProbabilityMeasure_uniformFinsetMeasure hstar
    · rw [Finset.not_nonempty_iff_eq_empty] at hstar
      rw [rumbaSelectMeasure_of_sdiff_empty hcurr hstar]
      exact isProbabilityMeasure_uniformFinsetMeasure hcurr
  · rw [rumbaSelectMeasure]
    split_ifs
    infer_instance

/-- Whenever `F_curr` is nonempty, a sample from `rumbaSelectMeasure F_prev F_curr` belongs to
`F_curr` almost surely. -/
lemma rumbaSelectMeasure_mem_ae {n : Type*} [Fintype n]
    {F_prev F_curr : Finset (n → ℤ)} (hcurr : F_curr.Nonempty) :
    ∀ᵐ x ∂(rumbaSelectMeasure F_prev F_curr), x ∈ F_curr := by
  rw [ae_iff]
  change rumbaSelectMeasure F_prev F_curr ((F_curr : Set (n → ℤ))ᶜ) = 0
  by_cases hstar : (F_curr \ F_prev).Nonempty
  · rw [rumbaSelectMeasure_of_sdiff_nonempty hstar]
    refine measure_mono_null (fun x hx ↦ ?_)
      (uniformFinsetMeasure_apply_compl_eq_zero (F_curr \ F_prev))
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff] at hx ⊢
    exact fun h ↦ hx h.1
  · rw [Finset.not_nonempty_iff_eq_empty] at hstar
    rw [rumbaSelectMeasure_of_sdiff_empty hcurr hstar]
    exact uniformFinsetMeasure_apply_compl_eq_zero F_curr

end SelectionRule

section RumbaChain

/-- State `(x_t, 𝓕_t)` of the outer \textsc{RUMBA} loop, recording the active base point
`x_t : n → ℤ` and the discovered fiber subset `𝓕_t`. -/
abbrev RumbaState (n : Type*) := (n → ℤ) × Finset (n → ℤ)

/-- Discrete measurable space on `RumbaState n`. -/
scoped instance instMeasurableSpaceRumbaState {n : Type*} :
    MeasurableSpace (RumbaState n) := ⊤

/-- Singleton measurability on `RumbaState n`. -/
scoped instance instMeasurableSingletonClassRumbaState {n : Type*} :
    MeasurableSingletonClass (RumbaState n) :=
  ⟨fun _ ↦ trivial⟩

/-- Initial inner \textsc{Update} state at the start of outer step `t`, resetting the Gamma
hyperparameters to `(α₀Plus, α₀Minus, β₀Plus, β₀Minus)` while retaining `insert x_t F_prev`. -/
noncomputable def rumbaInitSampleState {n k : Type*}
    (α₀Plus α₀Minus β₀Plus β₀Minus : k → ℝ)
    (x_t : n → ℤ) (F_prev : Finset (n → ℤ)) : SampleState n k where
  discovered := by classical exact insert x_t F_prev
  alphaPlus := α₀Plus
  alphaMinus := α₀Minus
  betaPlus := β₀Plus
  betaMinus := β₀Minus

/-- Markov kernel selecting `x_{t+1} ~ P^{(t)}(· | 𝓕_t, 𝓕_{t-1})` given `𝓕_{t-1}` and `𝓕_t`. -/
noncomputable def rumbaSelectKernel {n : Type*} [Fintype n]
    (F_prev : Finset (n → ℤ)) : Kernel (Finset (n → ℤ)) (n → ℤ) where
  toFun F_curr := rumbaSelectMeasure F_prev F_curr
  measurable' := measurable_from_top

/-- `rumbaSelectKernel F_prev` is a Markov kernel. -/
noncomputable instance {n : Type*} [Fintype n] (F_prev : Finset (n → ℤ)) :
    IsMarkovKernel (rumbaSelectKernel F_prev) :=
  ⟨fun F_curr ↦ isProbabilityMeasure_rumbaSelectMeasure F_prev F_curr⟩

/-- One outer-step Markov transition kernel on `RumbaState n` for \textsc{RUMBA}: from
`(x_t, 𝓕_{t-1})`, run `I` iterations of \textsc{Update} to obtain `𝓕_t`, then draw `x_{t+1}`
from `rumbaSelectMeasure 𝓕_{t-1} 𝓕_t`. -/
noncomputable def rumbaStepKernel {n k : Type*} [Fintype n] [Fintype k]
    (B : Matrix n k ℤ) (I J : ℕ) (α₀Plus α₀Minus β₀Plus β₀Minus : k → ℝ) :
    Kernel (RumbaState n) (RumbaState n) where
  toFun s :=
    (((updateChainLaw s.1 B J
          (rumbaInitSampleState α₀Plus α₀Minus β₀Plus β₀Minus s.1 s.2)).map
        (fun w ↦ (w I).discovered)) ⊗ₘ
      rumbaSelectKernel s.2).map Prod.swap
  measurable' := measurable_from_top

/-- `rumbaStepKernel` is a Markov kernel. -/
noncomputable instance {n k : Type*} [Fintype n] [Fintype k]
    (B : Matrix n k ℤ) (I J : ℕ) (α₀Plus α₀Minus β₀Plus β₀Minus : k → ℝ) :
    IsMarkovKernel (rumbaStepKernel B I J α₀Plus α₀Minus β₀Plus β₀Minus) :=
  ⟨fun s ↦ by
    dsimp only [rumbaStepKernel, Kernel.coe_mk]
    have hmeas_evalI : Measurable fun w : ℕ → SampleState n k ↦ (w I).discovered :=
      Measurable.of_discrete.comp (measurable_pi_apply I)
    have : IsProbabilityMeasure
        ((updateChainLaw s.1 B J
            (rumbaInitSampleState α₀Plus α₀Minus β₀Plus β₀Minus s.1 s.2)).map
          (fun w ↦ (w I).discovered)) :=
      ⟨by rw [Measure.map_apply hmeas_evalI MeasurableSet.univ]; simp⟩
    exact ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩⟩

/-- Path law on `ℕ → RumbaState n` of the outer \textsc{RUMBA} Markov chain initialized at
`(x₀, {x₀})`. -/
noncomputable def rumbaChainLaw {n k : Type*} [Fintype n] [Fintype k]
    (B : Matrix n k ℤ) (I J : ℕ) (α₀Plus α₀Minus β₀Plus β₀Minus : k → ℝ)
    (x₀ : n → ℤ) : Measure (ℕ → RumbaState n) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (x₀, {x₀}))
    (rumbaStepKernel B I J α₀Plus α₀Minus β₀Plus β₀Minus)

/-- `rumbaChainLaw` is a probability measure. -/
noncomputable instance {n k : Type*} [Fintype n] [Fintype k]
    (B : Matrix n k ℤ) (I J : ℕ) (α₀Plus α₀Minus β₀Plus β₀Minus : k → ℝ)
    (x₀ : n → ℤ) :
    IsProbabilityMeasure (rumbaChainLaw B I J α₀Plus α₀Minus β₀Plus β₀Minus x₀) := by
  dsimp only [rumbaChainLaw]
  infer_instance

private lemma rumbaStepKernel_discovered_stay_lt_one {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ}
    (hB : IsLatticeBasis A B) {I J : ℕ} (hI : 0 < I) (hJ : 0 < J)
    (α₀Plus α₀Minus β₀Plus β₀Minus : k → ℝ)
    (hαP₀ : ∀ r, 0 < α₀Plus r) (hαM₀ : ∀ r, 0 < α₀Minus r)
    (hβP₀ : ∀ r, 0 < β₀Plus r) (hβM₀ : ∀ r, 0 < β₀Minus r)
    {F : Finset (n → ℤ)} {x_t : n → ℤ} (hx_t : x_t ∈ F)
    (hF_sub : ∀ x ∈ F, x ∈ fiber A u) (hF_ne : (F : Set (n → ℤ)) ≠ fiber A u) :
    rumbaStepKernel B I J α₀Plus α₀Minus β₀Plus β₀Minus (x_t, F)
      {s' : RumbaState n | s'.2 = F} < 1 := by
  have hmeas_fin : ∀ S : Set (Finset (n → ℤ)), MeasurableSet S := fun _ ↦ trivial
  have hmeas_vec : ∀ S : Set (n → ℤ), MeasurableSet S := fun _ ↦ trivial
  have hmeas_st : ∀ S : Set (RumbaState n), MeasurableSet S := fun _ ↦ trivial
  have hmeas_samp : ∀ S : Set (SampleState n k), MeasurableSet S := fun _ ↦ trivial
  let st₀ := rumbaInitSampleState α₀Plus α₀Minus β₀Plus β₀Minus x_t F
  have hst₀_disc : st₀.discovered = F := by
    dsimp only [st₀, rumbaInitSampleState]
    convert Finset.insert_eq_of_mem hx_t
  have hst₀_sub : ∀ x ∈ st₀.discovered, x ∈ fiber A u := by
    rw [hst₀_disc]
    exact hF_sub
  have hst₀_ne : (st₀.discovered : Set (n → ℤ)) ≠ fiber A u := by
    rw [hst₀_disc]
    exact hF_ne
  let μ_upd := updateChainLaw x_t B J st₀
  have hmeas_evalI : Measurable fun w : ℕ → SampleState n k ↦ (w I).discovered :=
    Measurable.of_discrete.comp (measurable_pi_apply I)
  have hstep_eq :
      rumbaStepKernel B I J α₀Plus α₀Minus β₀Plus β₀Minus (x_t, F)
          {s' : RumbaState n | s'.2 = F} =
        μ_upd {w : ℕ → SampleState n k | (w I).discovered = F} := by
    dsimp only [rumbaStepKernel, Kernel.coe_mk]
    rw [Measure.map_apply Measurable.of_discrete (hmeas_st _)]
    have hpre :
        (Prod.swap ⁻¹' {s' : RumbaState n | s'.2 = F} :
          Set (Finset (n → ℤ) × (n → ℤ))) = {F} ×ˢ Set.univ := by
      ext ⟨F', x'⟩
      simp
    rw [hpre, Measure.compProd_apply_prod (hmeas_fin _) (hmeas_vec _)]
    have hconst :
        ∀ F' ∈ ({F} : Set (Finset (n → ℤ))),
          rumbaSelectKernel F F' Set.univ = 1 := fun F' _ ↦ measure_univ
    rw [setLIntegral_congr_fun (hmeas_fin _) hconst, setLIntegral_const, one_mul,
      Measure.map_apply hmeas_evalI (hmeas_fin _)]
    rfl
  rw [hstep_eq]
  have hsub_ae :
      ∀ᵐ w ∂μ_upd, (w I).discovered = F → w 1 = st₀ := by
    filter_upwards [updateChainLaw_ae_discovered_mono hB (hF_sub x_t hx_t) J st₀
      hst₀_sub hαP₀ hαM₀ hβP₀ hβM₀] with w ⟨hw0, hmono⟩ hI_eq
    have hsub1 : st₀.discovered ⊆ (w 1).discovered := by
      rw [← hw0]
      exact (hmono 0).2.1
    have hsubI : (w 1).discovered ⊆ (w I).discovered :=
      monotone_nat_of_le_succ (fun r ↦ (hmono r).2.1) hI
    have h1_eq : (w 1).discovered = (w 0).discovered := by
      rw [hw0]
      refine Finset.Subset.antisymm ?_ hsub1
      rw [hst₀_disc, ← hI_eq]
      exact hsubI
    exact ((hmono 0).2.2 h1_eq).trans hw0
  have hle_step1 :
      μ_upd {w : ℕ → SampleState n k | (w I).discovered = F} ≤
        μ_upd {w : ℕ → SampleState n k | w 1 = st₀} := by
    refine measure_mono_ae ?_
    filter_upwards [hsub_ae] with w hw hI_eq
    exact hw hI_eq
  have hstep1_eq :
      μ_upd {w : ℕ → SampleState n k | w 1 = st₀} =
        updateStepKernel x_t B J st₀ {st₀} := by
    have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
      (Measure.dirac st₀) (updateStepKernel x_t B J) 0
    have hmeas_pair : Measurable fun w : ℕ → SampleState n k ↦ (w 0, w 1) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hset :
        {w : ℕ → SampleState n k | w 1 = st₀} =
          (fun w : ℕ → SampleState n k ↦ (w 0, w 1)) ⁻¹' (Set.univ ×ˢ {st₀}) := by
      ext w
      simp
    dsimp only [μ_upd]
    rw [updateChainLaw_def, hset, ← Measure.map_apply hmeas_pair
        (MeasurableSet.prod (hmeas_samp _) (hmeas_samp _)),
      hpair, Measure.compProd_apply_prod (hmeas_samp _) (hmeas_samp _)]
    have hzero_ae :
        ∀ᵐ a ∂(Measure.map (fun w : ℕ → SampleState n k ↦ w 0)
            (TauCeti.Probability.markovChainLaw (Measure.dirac st₀) (updateStepKernel x_t B J))),
          a = st₀ := by
      rw [ae_iff, Measure.map_apply (measurable_pi_apply 0) (hmeas_samp _)]
      exact ae_iff.mp
        (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (updateStepKernel x_t B J) st₀)
    have hcongr :
        (fun a : SampleState n k ↦ updateStepKernel x_t B J a {st₀}) =ᵐ[
          Measure.map (fun w : ℕ → SampleState n k ↦ w 0)
            (TauCeti.Probability.markovChainLaw (Measure.dirac st₀) (updateStepKernel x_t B J))]
        fun _ ↦ updateStepKernel x_t B J st₀ {st₀} := by
      filter_upwards [hzero_ae] with a ha
      rw [ha]
    rw [setLIntegral_univ, lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  refine lt_of_le_of_lt (hle_step1.trans_eq hstep1_eq) ?_
  exact updateStepKernel_stay_lt_one hB (hF_sub x_t hx_t) hJ st₀ hst₀_sub hst₀_ne
    hαP₀ hαM₀ hβP₀ hβM₀

private lemma rumbaChainLaw_ae_invariants {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x₀ : n → ℤ}
    (hB : IsLatticeBasis A B) (hx₀ : x₀ ∈ fiber A u) (I J : ℕ)
    (α₀Plus α₀Minus β₀Plus β₀Minus : k → ℝ)
    (hαP₀ : ∀ r, 0 < α₀Plus r) (hαM₀ : ∀ r, 0 < α₀Minus r)
    (hβP₀ : ∀ r, 0 < β₀Plus r) (hβM₀ : ∀ r, 0 < β₀Minus r) :
    ∀ᵐ w ∂(rumbaChainLaw B I J α₀Plus α₀Minus β₀Plus β₀Minus x₀),
      ∀ t : ℕ,
        (w t).1 ∈ (w t).2 ∧
          (∀ x ∈ (w t).2, x ∈ fiber A u) ∧
          (w t).2 ⊆ (w (t + 1)).2 := by
  have hmeas_st : ∀ S : Set (RumbaState n), MeasurableSet S := fun _ ↦ trivial
  have hmeas_fin : ∀ S : Set (Finset (n → ℤ)), MeasurableSet S := fun _ ↦ trivial
  have hmeas_evalI : Measurable fun w : ℕ → SampleState n k ↦ (w I).discovered :=
    Measurable.of_discrete.comp (measurable_pi_apply I)
  let κ := rumbaStepKernel B I J α₀Plus α₀Minus β₀Plus β₀Minus
  let μ := rumbaChainLaw B I J α₀Plus α₀Minus β₀Plus β₀Minus x₀
  have hzero : ∀ᵐ w ∂μ, w 0 = (x₀, {x₀}) :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ (x₀, {x₀})
  have hstep :
      ∀ t : ℕ,
        ∀ᵐ w ∂μ,
          ((w t).1 ∈ (w t).2 ∧ ∀ x ∈ (w t).2, x ∈ fiber A u) →
            (w t).2 ⊆ (w (t + 1)).2 ∧
              (w (t + 1)).1 ∈ (w (t + 1)).2 ∧
              (∀ x ∈ (w (t + 1)).2, x ∈ fiber A u) := by
    intro t
    have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
      (Measure.dirac (x₀, {x₀})) κ t
    let BadPair : Set (RumbaState n × RumbaState n) :=
      {p | ((p.1.1 ∈ p.1.2 ∧ ∀ x ∈ p.1.2, x ∈ fiber A u) ∧
        ¬ (p.1.2 ⊆ p.2.2 ∧ p.2.1 ∈ p.2.2 ∧ ∀ x ∈ p.2.2, x ∈ fiber A u))}
    have hBadPair_meas : MeasurableSet BadPair := by
      have hsub :
          BadPair =
            ⋃ s ∈ {s : RumbaState n | s.1 ∈ s.2 ∧ ∀ x ∈ s.2, x ∈ fiber A u},
              ({s} ×ˢ {s' : RumbaState n |
                ¬ (s.2 ⊆ s'.2 ∧ s'.1 ∈ s'.2 ∧ ∀ x ∈ s'.2, x ∈ fiber A u)}) := by
        ext ⟨s, s'⟩
        simp [BadPair]
      rw [hsub]
      refine MeasurableSet.biUnion Subtype.countable.to_set fun s _ ↦ ?_
      exact MeasurableSet.prod (hmeas_st _) (hmeas_st _)
    have hcompProd :
        ((μ.map fun w ↦ w t) ⊗ₘ κ) BadPair = 0 := by
      rw [Measure.compProd_apply hBadPair_meas,
        lintegral_eq_zero_iff measurable_from_top]
      refine ae_of_all _ fun s ↦ ?_
      dsimp only [Pi.zero_apply]
      by_cases hs : s.1 ∈ s.2 ∧ ∀ x ∈ s.2, x ∈ fiber A u
      · have hsec :
            Prod.mk s ⁻¹' BadPair =
              {s' : RumbaState n |
                ¬ (s.2 ⊆ s'.2 ∧ s'.1 ∈ s'.2 ∧ ∀ x ∈ s'.2, x ∈ fiber A u)} := by
          ext s'
          simp only [BadPair, Set.mem_preimage, Set.mem_ofPred_eq]
          tauto
        rw [hsec]
        dsimp only [κ, rumbaStepKernel, Kernel.coe_mk]
        rw [Measure.map_apply Measurable.of_discrete (hmeas_st _)]
        let st₀ := rumbaInitSampleState α₀Plus α₀Minus β₀Plus β₀Minus s.1 s.2
        have hst₀_disc : st₀.discovered = s.2 := by
          dsimp only [st₀, rumbaInitSampleState]
          convert Finset.insert_eq_of_mem hs.1
        have hst₀_sub : ∀ x ∈ st₀.discovered, x ∈ fiber A u := by
          rw [hst₀_disc]
          exact hs.2
        let GoodF : Set (Finset (n → ℤ)) :=
          {F' | s.2 ⊆ F' ∧ ∀ x ∈ F', x ∈ fiber A u}
        have hupd_good :
            ((updateChainLaw s.1 B J st₀).map fun u_ch ↦ (u_ch I).discovered) GoodFᶜ = 0 := by
          rw [Measure.map_apply hmeas_evalI (hmeas_fin _)]
          change updateChainLaw s.1 B J st₀ {u_ch | ¬ (u_ch I).discovered ∈ GoodF} = 0
          rw [← ae_iff]
          filter_upwards [updateChainLaw_ae_discovered_mono hB (hs.2 s.1 hs.1) J st₀
            hst₀_sub hαP₀ hαM₀ hβP₀ hβM₀] with u_ch ⟨hu0, hmono⟩
          refine ⟨?_, (hmono I).1⟩
          rw [← hst₀_disc, ← hu0]
          exact monotone_nat_of_le_succ (fun r ↦ (hmono r).2.1) (Nat.zero_le I)
        let BadSwap : Set (Finset (n → ℤ) × (n → ℤ)) :=
          Prod.swap ⁻¹' {s' : RumbaState n |
            ¬ (s.2 ⊆ s'.2 ∧ s'.1 ∈ s'.2 ∧ ∀ x ∈ s'.2, x ∈ fiber A u)}
        have hBadSwap_meas : MeasurableSet BadSwap :=
          Measurable.of_discrete (hmeas_st _)
        rw [Measure.compProd_apply hBadSwap_meas,
          lintegral_eq_zero_iff measurable_from_top]
        change ∀ᵐ F' ∂_, rumbaSelectKernel s.2 F' (Prod.mk F' ⁻¹' BadSwap) = 0
        rw [ae_iff]
        have hnull :
            {F' : Finset (n → ℤ) |
                ¬ (rumbaSelectKernel s.2 F' (Prod.mk F' ⁻¹' BadSwap) = 0)} ⊆ GoodFᶜ := by
          intro F' hF' hGoodF
          apply hF'
          have hsec2 : Prod.mk F' ⁻¹' BadSwap = {x' : n → ℤ | x' ∉ F'} := by
            ext x'
            simp only [BadSwap, Set.mem_preimage, Prod.swap_prod_mk, Set.mem_ofPred_eq, not_and]
            exact ⟨fun h hxF' ↦ h hGoodF.1 hxF' hGoodF.2, fun h _ hxF' _ ↦ h hxF'⟩
          rw [hsec2, ← ae_iff]
          have hF'_ne : F'.Nonempty := ⟨s.1, hGoodF.1 hs.1⟩
          exact rumbaSelectMeasure_mem_ae hF'_ne
        exact measure_mono_null hnull hupd_good
      · have hsec_emp : Prod.mk s ⁻¹' BadPair = ∅ := by
          ext s'
          simp only [BadPair, Set.mem_preimage, Set.mem_ofPred_eq, hs, false_and,
            Set.mem_empty_iff_false]
        rw [hsec_emp, measure_empty]
    have hpre :
        {w : ℕ → RumbaState n |
            ¬ (((w t).1 ∈ (w t).2 ∧ ∀ x ∈ (w t).2, x ∈ fiber A u) →
              (w t).2 ⊆ (w (t + 1)).2 ∧
                (w (t + 1)).1 ∈ (w (t + 1)).2 ∧
                (∀ x ∈ (w (t + 1)).2, x ∈ fiber A u))} =
          (fun w : ℕ → RumbaState n ↦ (w t, w (t + 1))) ⁻¹' BadPair := by
      ext w
      simp only [BadPair, Set.mem_ofPred_eq, Set.mem_preimage]
      tauto
    have hmeas_pair : Measurable fun w : ℕ → RumbaState n ↦ (w t, w (t + 1)) :=
      (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    rw [ae_iff, hpre, ← Measure.map_apply hmeas_pair hBadPair_meas]
    exact hpair ▸ hcompProd
  filter_upwards [hzero, ae_all_iff.mpr hstep] with w hw0 hwstep t
  have hinv : ∀ r : ℕ, (w r).1 ∈ (w r).2 ∧ ∀ x ∈ (w r).2, x ∈ fiber A u := by
    intro r
    induction r with
    | zero =>
      rw [hw0]
      refine ⟨Finset.mem_singleton_self x₀, fun x hx ↦ ?_⟩
      rw [Finset.mem_singleton.mp hx]
      exact hx₀
    | succ r ihr =>
      exact (hwstep r ihr).2
  exact ⟨(hinv t).1, (hinv t).2, (hwstep t (hinv t)).1⟩

private lemma rumbaChainLaw_tail_discovered_eq_zero {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x₀ : n → ℤ}
    (hB : IsLatticeBasis A B) (hx₀ : x₀ ∈ fiber A u) {I J : ℕ} (hI : 0 < I) (hJ : 0 < J)
    (α₀Plus α₀Minus β₀Plus β₀Minus : k → ℝ)
    (hαP₀ : ∀ r, 0 < α₀Plus r) (hαM₀ : ∀ r, 0 < α₀Minus r)
    (hβP₀ : ∀ r, 0 < β₀Plus r) (hβM₀ : ∀ r, 0 < β₀Minus r)
    (r : ℕ) (F : Finset (n → ℤ))
    (hF_sub : ∀ x ∈ F, x ∈ fiber A u) (hF_ne : (F : Set (n → ℤ)) ≠ fiber A u) :
    rumbaChainLaw B I J α₀Plus α₀Minus β₀Plus β₀Minus x₀
      {w : ℕ → RumbaState n | (w r).2 = F ∧ ∀ i ≥ r, (w i).2 = F} = 0 := by
  let κ := rumbaStepKernel B I J α₀Plus α₀Minus β₀Plus β₀Minus
  let μ := rumbaChainLaw B I J α₀Plus α₀Minus β₀Plus β₀Minus x₀
  let q : ℝ≥0∞ := F.sup fun x ↦ κ (x, F) {s' : RumbaState n | s'.2 = F}
  have hq : q < 1 := by
    rw [Finset.sup_lt_iff zero_lt_one]
    intro x hx
    exact rumbaStepKernel_discovered_stay_lt_one hB hI hJ
      α₀Plus α₀Minus β₀Plus β₀Minus hαP₀ hαM₀ hβP₀ hβM₀ hx hF_sub hF_ne
  let E : ℕ → Set (ℕ → RumbaState n) :=
    fun d ↦ {w | (w r).1 ∈ F ∧ (w r).2 = F ∧ ∀ j ≤ d, (w (r + j)).1 ∈ F ∧ (w (r + j)).2 = F}
  let GoodPairSet : Set (RumbaState n) := {s | s.1 ∈ F ∧ s.2 = F}
  have hGood_meas : MeasurableSet GoodPairSet := trivial
  have hmeas_E : ∀ d : ℕ, MeasurableSet (E d) := by
    intro d
    have heq :
        E d =
          (fun w : ℕ → RumbaState n ↦ w r) ⁻¹' GoodPairSet ∩
            ⋂ j ∈ Finset.range (d + 1),
              (fun w : ℕ → RumbaState n ↦ w (r + j)) ⁻¹' GoodPairSet := by
      ext w
      simp only [E, GoodPairSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
      tauto
    rw [heq]
    exact ((measurable_pi_apply r) hGood_meas).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ (measurable_pi_apply (r + j)) hGood_meas)
  have hbound : ∀ d : ℕ, μ (E d) ≤ μ {w | (w r).1 ∈ F ∧ (w r).2 = F} * q ^ d := by
    intro d
    induction d with
    | zero =>
      have hE0 : E 0 = {w : ℕ → RumbaState n | (w r).1 ∈ F ∧ (w r).2 = F} := by
        ext w
        simp only [E, Set.mem_ofPred_eq, nonpos_iff_eq_zero, forall_eq, add_zero]
        tauto
      rw [hE0, pow_zero, mul_one]
    | succ d ih =>
      let PrefSet : Set (Fin (r + d + 1) → RumbaState n) :=
        {u | u ⟨r, Nat.lt_succ_of_le (Nat.le_add_right r d)⟩ ∈ GoodPairSet ∧
          ∀ j (hj : j ≤ d),
            u ⟨r + j, Nat.lt_succ_of_le (Nat.add_le_add_left hj r)⟩ ∈ GoodPairSet}
      have hPref_meas : MeasurableSet PrefSet := by
        have heq :
            PrefSet =
              (fun u : Fin (r + d + 1) → RumbaState n ↦
                u ⟨r, Nat.lt_succ_of_le (Nat.le_add_right r d)⟩) ⁻¹' GoodPairSet ∩
                ⋂ j : Fin (d + 1),
                  (fun u : Fin (r + d + 1) → RumbaState n ↦
                    u ⟨r + j.1,
                      Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.lt_succ_iff.mp j.2) r)⟩) ⁻¹'
                    GoodPairSet := by
          ext u
          simp only [PrefSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_iInter]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j.1 (Nat.lt_succ_iff.mp j.2)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, Nat.lt_succ_of_le hj⟩⟩⟩
        rw [heq]
        let idx₀ : Fin (r + d + 1) :=
          ⟨r, Nat.lt_succ_of_le (Nat.le_add_right r d)⟩
        refine ((measurable_pi_apply idx₀) hGood_meas).inter ?_
        refine MeasurableSet.iInter fun j : Fin (d + 1) ↦ ?_
        let idx : Fin (r + d + 1) :=
          ⟨r + j.1, Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.lt_succ_iff.mp j.2) r)⟩
        exact (measurable_pi_apply idx) hGood_meas
      have hEd1 :
          E (d + 1) =
            (fun w : ℕ → RumbaState n ↦
              ((fun i : Fin (r + d + 1) ↦ w i.1), w (r + d + 1))) ⁻¹'
              (PrefSet ×ˢ GoodPairSet) := by
        ext w
        simp only [E, PrefSet, GoodPairSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod]
        constructor
        · rintro ⟨hr1, hr2, hall⟩
          exact ⟨⟨⟨hr1, hr2⟩, fun j hj ↦ hall j (Nat.le_succ_of_le hj)⟩,
            by simpa [add_assoc] using hall (d + 1) le_rfl⟩
        · rintro ⟨⟨⟨hr1, hr2⟩, hall⟩, hlast⟩
          refine ⟨hr1, hr2, fun j hj ↦ ?_⟩
          rcases Nat.of_le_succ hj with hj' | rfl
          · exact hall j hj'
          · simpa [add_assoc] using hlast
      have hEd :
          E d =
            (fun w : ℕ → RumbaState n ↦ fun i : Fin (r + d + 1) ↦ w i.1) ⁻¹' PrefSet := by
        ext w
        simp only [E, PrefSet, GoodPairSet, Set.mem_ofPred_eq, Set.mem_preimage]
        tauto
      have hmeas_pref :
          Measurable fun w : ℕ → RumbaState n ↦ fun i : Fin (r + d + 1) ↦ w i.1 :=
        Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      have hmeas_pair :
          Measurable fun w : ℕ → RumbaState n ↦
            ((fun i : Fin (r + d + 1) ↦ w i.1), w (r + d + 1)) :=
        hmeas_pref.prodMk (measurable_pi_apply (r + d + 1))
      rw [hEd1, ← Measure.map_apply hmeas_pair (hPref_meas.prod hGood_meas)]
      dsimp only [μ, rumbaChainLaw]
      rw [TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd
          (Measure.dirac (x₀, {x₀})) κ (r + d),
        Measure.compProd_apply_prod hPref_meas hGood_meas]
      have hlast_le :
          ∀ u ∈ PrefSet,
            κ.comap
                (fun w : Fin (r + d + 1) → RumbaState n ↦ w (Fin.last (r + d)))
                (measurable_pi_apply (Fin.last (r + d))) u GoodPairSet ≤ q := by
        intro u hu
        rw [Kernel.comap_apply]
        have hu_last : u (Fin.last (r + d)) ∈ GoodPairSet := hu.2 d le_rfl
        have heq_pair : u (Fin.last (r + d)) = ((u (Fin.last (r + d))).1, F) :=
          Prod.ext rfl hu_last.2
        rw [heq_pair]
        refine le_trans
          (measure_mono fun (s' : RumbaState n) (hs' : s' ∈ GoodPairSet) ↦
            show s' ∈ {s' : RumbaState n | s'.2 = F} from hs'.2) ?_
        exact Finset.le_sup (f := fun x ↦ κ (x, F) {s' : RumbaState n | s'.2 = F}) hu_last.1
      calc
        ∫⁻ u in PrefSet,
            κ.comap (fun w : Fin (r + d + 1) → RumbaState n ↦ w (Fin.last (r + d)))
              (measurable_pi_apply (Fin.last (r + d))) u GoodPairSet
            ∂(Measure.map (fun w : ℕ → RumbaState n ↦ fun i : Fin (r + d + 1) ↦ w i.1) μ)
          ≤ ∫⁻ _ in PrefSet, q
              ∂(Measure.map (fun w : ℕ → RumbaState n ↦ fun i : Fin (r + d + 1) ↦ w i.1) μ) :=
            setLIntegral_mono' hPref_meas hlast_le
        _ = q * μ (E d) := by
            rw [setLIntegral_const, Measure.map_apply hmeas_pref hPref_meas, ← hEd]
        _ ≤ q * (μ {w | (w r).1 ∈ F ∧ (w r).2 = F} * q ^ d) :=
            mul_le_mul_right ih q
        _ = μ {w | (w r).1 ∈ F ∧ (w r).2 = F} * q ^ (d + 1) := by
            rw [pow_succ, ← mul_assoc, mul_comm q, mul_assoc, mul_comm q (q ^ d)]
  have hinter :
      {w : ℕ → RumbaState n |
        (w r).1 ∈ F ∧ (w r).2 = F ∧ ∀ i ≥ r, (w i).1 ∈ F ∧ (w i).2 = F} =
        ⋂ d : ℕ, E d := by
    ext w
    simp only [E, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨hr1, hr2, hall⟩ d
      exact ⟨hr1, hr2, fun j _ ↦ hall (r + j) (Nat.le_add_right r j)⟩
    · intro h
      refine ⟨(h 0).1, (h 0).2.1, fun i hi ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      exact (h j).2.2 j le_rfl
  have hanti : Antitone E := by
    intro d₁ d₂ hd w hw
    exact ⟨hw.1, hw.2.1, fun j hj ↦ hw.2.2 j (le_trans hj hd)⟩
  have hlim :
      Tendsto (fun d : ℕ ↦ μ (E d)) atTop (nhds (μ (⋂ d : ℕ, E d))) :=
    tendsto_measure_iInter_atTop (fun d ↦ (hmeas_E d).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
  have hlim0 :
      Tendsto (fun d : ℕ ↦ μ {w | (w r).1 ∈ F ∧ (w r).2 = F} * q ^ d) atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
      (Or.inr (measure_ne_top _ _))
  have hinter_zero : μ (⋂ d : ℕ, E d) = 0 :=
    le_antisymm
      (le_of_tendsto_of_tendsto' hlim hlim0 hbound)
      bot_le
  have hae_inv := rumbaChainLaw_ae_invariants hB hx₀ I J
    α₀Plus α₀Minus β₀Plus β₀Minus hαP₀ hαM₀ hβP₀ hβM₀
  refine measure_mono_null_ae ?_ hinter_zero
  filter_upwards [hae_inv] with w hinv ⟨hrF, hallF⟩
  rw [← hinter]
  refine ⟨hrF ▸ (hinv r).1, hrF, fun i hi ↦ ⟨?_, hallF i hi⟩⟩
  rw [← hallF i hi]
  exact (hinv i).1

/-- For a finite fiber `fiber A u`, lattice basis `B`, initial point `x₀ ∈ fiber A u`, positive
parameters `I > 0` and `J > 0`, and strictly positive initial hyperparameters
`(α₀Plus, α₀Minus, β₀Plus, β₀Minus)`, the discovered subset `(w T).2` produced by the outer
\textsc{RUMBA} chain with adaptive mixture selection
`π = 1` on nonempty `𝓕_t \ 𝓕_{t-1}` (and `0` otherwise) converges in probability to `fiber A u`
as `T → ∞`. -/
theorem tendsto_rumbaChain_discovered_eq_fiber {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x₀ : n → ℤ}
    (hfin : (fiber A u).Finite) (hB : IsLatticeBasis A B) (hx₀ : x₀ ∈ fiber A u)
    {I J : ℕ} (hI : 0 < I) (hJ : 0 < J)
    (α₀Plus α₀Minus β₀Plus β₀Minus : k → ℝ)
    (hαP₀ : ∀ r, 0 < α₀Plus r) (hαM₀ : ∀ r, 0 < α₀Minus r)
    (hβP₀ : ∀ r, 0 < β₀Plus r) (hβM₀ : ∀ r, 0 < β₀Minus r) :
    Tendsto
      (fun T : ℕ ↦
        rumbaChainLaw B I J α₀Plus α₀Minus β₀Plus β₀Minus x₀
          {w : ℕ → RumbaState n | ((w T).2 : Set (n → ℤ)) = fiber A u})
      atTop (nhds 1) := by
  have hmeas_st : ∀ S : Set (RumbaState n), MeasurableSet S := fun _ ↦ trivial
  let μ := rumbaChainLaw B I J α₀Plus α₀Minus β₀Plus β₀Minus x₀
  let FiberSubsets : Finset (Finset (n → ℤ)) := hfin.toFinset.powerset
  let Bad : Set (ℕ → RumbaState n) :=
    ⋃ (r : ℕ) (F ∈ FiberSubsets.filter fun F : Finset (n → ℤ) ↦ (F : Set (n → ℤ)) ≠ fiber A u),
      {w : ℕ → RumbaState n | (w r).2 = F ∧ ∀ i ≥ r, (w i).2 = F}
  have hBad_zero : μ Bad = 0 := by
    refine measure_iUnion_null fun r ↦ ?_
    rw [← Finset.set_biUnion_coe,
      measure_biUnion_null_iff
        (Finset.countable_toSet
          (FiberSubsets.filter fun F : Finset (n → ℤ) ↦ (F : Set (n → ℤ)) ≠ fiber A u))]
    intro F hF
    simp only [Finset.mem_coe, Finset.mem_filter, FiberSubsets, Finset.mem_powerset] at hF
    have hF_sub : ∀ x ∈ F, x ∈ fiber A u := fun x hx ↦
      hfin.mem_toFinset.mp (hF.1 hx)
    exact rumbaChainLaw_tail_discovered_eq_zero hB hx₀ hI hJ
      α₀Plus α₀Minus β₀Plus β₀Minus hαP₀ hαM₀ hβP₀ hβM₀ r F hF_sub hF.2
  have hnotBad_ae : ∀ᵐ w ∂μ, w ∉ Bad := by
    rw [ae_iff]
    simpa using hBad_zero
  have hae_inv := rumbaChainLaw_ae_invariants hB hx₀ I J
    α₀Plus α₀Minus β₀Plus β₀Minus hαP₀ hαM₀ hβP₀ hβM₀
  have hae_ev : ∀ᵐ w ∂μ, ∃ T : ℕ, ((w T).2 : Set (n → ℤ)) = fiber A u := by
    filter_upwards [hae_inv, hnotBad_ae] with w hinv hnotBad
    have hstab : ∃ r : ℕ, ∀ i ≥ r, (w i).2 = (w r).2 := by
      let C : Set ℕ := Set.range fun i : ℕ ↦ (w i).2.card
      have hC_ne : C.Nonempty := ⟨(w 0).2.card, 0, rfl⟩
      have hC_bdd : BddAbove C := by
        refine ⟨hfin.toFinset.card, ?_⟩
        rintro _ ⟨i, rfl⟩
        refine Finset.card_le_card fun x hx ↦ ?_
        rw [hfin.mem_toFinset]
        exact (hinv i).2.1 x hx
      obtain ⟨r, hr⟩ := Nat.sSup_mem hC_ne hC_bdd
      dsimp only at hr
      refine ⟨r, fun i hi ↦ ?_⟩
      have hsub : (w r).2 ⊆ (w i).2 :=
        monotone_nat_of_le_succ (fun t ↦ (hinv t).2.2) hi
      have hle_card : (w i).2.card ≤ (w r).2.card := by
        rw [hr]
        exact le_csSup hC_bdd ⟨i, rfl⟩
      exact (Finset.eq_of_subset_of_card_le hsub hle_card).symm
    obtain ⟨r, hr⟩ := hstab
    refine ⟨r, ?_⟩
    by_contra hne
    apply hnotBad
    simp only [Bad, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, exists_prop]
    refine ⟨r, (w r).2, ⟨Finset.mem_powerset.mpr fun x hx ↦ ?_, hne⟩, rfl, hr⟩
    exact hfin.mem_toFinset.mpr ((hinv r).2.1 x hx)
  have hunion :
      μ (⋃ T : ℕ, {w : ℕ → RumbaState n | ((w T).2 : Set (n → ℤ)) = fiber A u}) = 1 := by
    have hcompl :
        μ ((⋃ T : ℕ, {w : ℕ → RumbaState n | ((w T).2 : Set (n → ℤ)) = fiber A u})ᶜ) = 0 := by
      have hae_mem : ∀ᵐ w ∂μ,
          w ∈ ⋃ T : ℕ, {w : ℕ → RumbaState n | ((w T).2 : Set (n → ℤ)) = fiber A u} := by
        filter_upwards [hae_ev] with w ⟨T, hT⟩
        exact Set.mem_iUnion.mpr ⟨T, hT⟩
      exact ae_iff.mp hae_mem
    have hmeas_u :
        MeasurableSet
          (⋃ T : ℕ, {w : ℕ → RumbaState n | ((w T).2 : Set (n → ℤ)) = fiber A u}) := by
      change MeasurableSet
        (⋃ T : ℕ, (fun w : ℕ → RumbaState n ↦ w T) ⁻¹'
          {s : RumbaState n | (s.2 : Set (n → ℤ)) = fiber A u})
      exact MeasurableSet.iUnion fun T ↦
        (measurable_pi_apply T)
          (hmeas_st {s : RumbaState n | (s.2 : Set (n → ℤ)) = fiber A u})
    exact (prob_compl_eq_zero_iff hmeas_u).mp hcompl
  let Inv : Set (ℕ → RumbaState n) :=
    {w | ∀ t : ℕ,
      (w t).1 ∈ (w t).2 ∧ (∀ x ∈ (w t).2, x ∈ fiber A u) ∧ (w t).2 ⊆ (w (t + 1)).2}
  have hInv_meas : MeasurableSet Inv := by
    have heq :
        Inv =
          ⋂ t : ℕ,
            ((fun w : ℕ → RumbaState n ↦ w t) ⁻¹'
                {s : RumbaState n | s.1 ∈ s.2 ∧ ∀ x ∈ s.2, x ∈ fiber A u}) ∩
              (⋃ F ∈ FiberSubsets,
                ((fun w : ℕ → RumbaState n ↦ w t) ⁻¹' {s : RumbaState n | s.2 = F}) ∩
                  ((fun w : ℕ → RumbaState n ↦ w (t + 1)) ⁻¹'
                    {s' : RumbaState n | F ⊆ s'.2})) := by
      ext w
      simp only [Inv, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iUnion, FiberSubsets, Finset.mem_powerset, exists_prop]
      refine ⟨fun h t ↦ ⟨⟨(h t).1, (h t).2.1⟩, (w t).2,
        fun x hx ↦ hfin.mem_toFinset.mpr ((h t).2.1 x hx), rfl, (h t).2.2⟩, fun h t ↦ ?_⟩
      obtain ⟨⟨h1, h2⟩, F, _, rfl, hsub⟩ := h t
      exact ⟨h1, h2, hsub⟩
    rw [heq]
    refine MeasurableSet.iInter fun t ↦ ((measurable_pi_apply t) (hmeas_st _)).inter ?_
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun F _ ↦
      ((measurable_pi_apply t) (hmeas_st _)).inter ((measurable_pi_apply (t + 1)) (hmeas_st _))
  have hInv_null : μ Invᶜ = 0 :=
    ae_iff.mp hae_inv
  let E : ℕ → Set (ℕ → RumbaState n) :=
    fun T ↦ {w | ((w T).2 : Set (n → ℤ)) = fiber A u} ∩ Inv
  have hE_meas : ∀ T : ℕ,
      μ {w : ℕ → RumbaState n | ((w T).2 : Set (n → ℤ)) = fiber A u} = μ (E T) := by
    intro T
    let S : Set (ℕ → RumbaState n) := {w | ((w T).2 : Set (n → ℤ)) = fiber A u}
    have hdiff : μ (S \ Inv) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hInv_null
    have hsum := measure_inter_add_sdiff (μ := μ) S hInv_meas
    rw [hdiff, add_zero] at hsum
    exact hsum.symm
  have hE_union : μ (⋃ T : ℕ, E T) = 1 := by
    have heq :
        (⋃ T : ℕ, E T) =
          (⋃ T : ℕ, {w : ℕ → RumbaState n | ((w T).2 : Set (n → ℤ)) = fiber A u}) ∩ Inv := by
      ext w
      simp [E, exists_and_right]
    let Uall := ⋃ T : ℕ, {w : ℕ → RumbaState n | ((w T).2 : Set (n → ℤ)) = fiber A u}
    have hdiff : μ (Uall \ Inv) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hInv_null
    have hsum := measure_inter_add_sdiff (μ := μ) Uall hInv_meas
    rw [hdiff, add_zero] at hsum
    rw [heq, hsum, hunion]
  have hE_mono : Monotone E := by
    refine monotone_nat_of_le_succ fun T w ⟨hT, hwInv⟩ ↦ ⟨?_, hwInv⟩
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      exact (hwInv (T + 1)).2.1 x (Finset.mem_coe.mp hx)
    · rw [← hT]
      intro x hx
      exact Finset.mem_coe.mpr ((hwInv T).2.2 (Finset.mem_coe.mp hx))
  have h_eq_fn :
      (fun T : ℕ ↦ μ {w : ℕ → RumbaState n | ((w T).2 : Set (n → ℤ)) = fiber A u}) =
        fun T : ℕ ↦ μ (E T) :=
    funext hE_meas
  rw [h_eq_fn, ← hE_union]
  exact tendsto_measure_iUnion_atTop hE_mono

end RumbaChain

section DefaultHyperparameters

/-- Default initial shape hyperparameter $\alpha^{\pm}_{0,k} = 1/K$, giving sparse initial
Poisson rates $\lambda^{\pm}_{0,k} = 1/K$. -/
noncomputable def defaultAlpha (k : Type*) [Fintype k] : k → ℝ :=
  fun _ ↦ (1 : ℝ) / (Fintype.card k : ℝ)

/-- Default initial rate hyperparameter $\beta^{\pm}_{0,k} = 1$, reflecting the initial
single-element sample $\{x_t\}$. -/
def defaultBeta (k : Type*) : k → ℝ :=
  fun _ ↦ 1

/-- Strict positivity of `defaultAlpha k` when `k` is nonempty. -/
lemma defaultAlpha_pos {k : Type*} [Fintype k] [Nonempty k] (r : k) :
    0 < defaultAlpha k r :=
  div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)

/-- Strict positivity of `defaultBeta k`. -/
lemma defaultBeta_pos {k : Type*} (r : k) :
    0 < defaultBeta k r :=
  zero_lt_one

/-- Initial expected Poisson move rate $\lambda^{\pm}_{0,k} = \alpha^{\pm}_{0,k} / \beta^{\pm}_{0,k}
= 1/K$ under `defaultAlpha` and `defaultBeta`. -/
lemma defaultInitialRate {k : Type*} [Fintype k] (r : k) :
    defaultAlpha k r / defaultBeta k r = 1 / (Fintype.card k : ℝ) := by
  simp [defaultAlpha, defaultBeta]

/-- Convergence in probability of \textsc{RUMBA} to `fiber A u` under the default initial
hyperparameters $\alpha^{\pm}_{0,k} = 1/K$ and $\beta^{\pm}_{0,k} = 1$. -/
theorem tendsto_rumbaChain_defaultParams {m n k : Type*} [Fintype n] [Fintype k] [Nonempty k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x₀ : n → ℤ}
    (hfin : (fiber A u).Finite) (hB : IsLatticeBasis A B) (hx₀ : x₀ ∈ fiber A u)
    {I J : ℕ} (hI : 0 < I) (hJ : 0 < J) :
    Tendsto
      (fun T : ℕ ↦
        rumbaChainLaw B I J (defaultAlpha k) (defaultAlpha k) (defaultBeta k) (defaultBeta k) x₀
          {w : ℕ → RumbaState n | ((w T).2 : Set (n → ℤ)) = fiber A u})
      atTop (nhds 1) :=
  tendsto_rumbaChain_discovered_eq_fiber hfin hB hx₀ hI hJ
    (defaultAlpha k) (defaultAlpha k) (defaultBeta k) (defaultBeta k)
    defaultAlpha_pos defaultAlpha_pos defaultBeta_pos defaultBeta_pos

end DefaultHyperparameters

end Papers.arxiv_2307_02428
