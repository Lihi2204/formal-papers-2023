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

public import Papers.arxiv_2307_02428.BayesianUpdate
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the SAMPLE and UPDATE Algorithms

Under standard Lean axioms, this module formalizes the batch proposal law, single-point hit
probability, and asymptotic fiber-discovery theorems for the inner sampling loop (\textsc{Sample},
Algorithm 2.1 `\label{alg:bfs}`) and the parameter update loop (\textsc{Update}, Algorithm 2.2
`\label{alg:ibfs}`) of `arXiv:2307.02428v1` (*Sampling lattice points in a polytope: a Bayesian
biased algorithm with random updates*, by Miles Bakenhus and Sonja Petrović):

- **Batch proposal measure and single-sample hit probability**: `samplePairMeasure` and
  `sampleBatchMeasure` for `J` independent pairs of coordinatewise Poisson move counts, their
  Skellam pushforward (`map_sub_samplePairMeasure`, `map_sub_sampleBatchMeasure`), the single-draw
  fiber-point hit probability `singleHitProb`, and its strict positivity (`singleHitProb_pos`)
  whenever `B` is a lattice basis for `A` and all proposal rates are strictly positive.
- **Exact miss probability and `J → ∞` convergence of \textsc{Sample}**:
  `sampleLoop_not_mem_prob` showing that for any undiscovered fiber point $x \in \mathcal{F}_A(u)$,
  the probability that $x$ remains undiscovered after `J` independent draws equals
  $(1 - p_x)^J$, and `tendsto_sampleLoop_discovered_eq_fiber` proving that
  $\mathrm{P}(\mathcal{F}_{t,i} = \mathcal{F}_A(u)) \to 1$ as $J \to \infty$.
- **Markov chain model and `I → ∞` convergence of \textsc{Update}**:
  `updateStepKernel` and `updateChainLaw` realizing \textsc{Update} as a time-homogeneous Markov
  chain on `SampleState n k`, almost-sure monotonicity and parameter-positivity invariants,
  stabilization on finite fibers, and `tendsto_updateChain_discovered_eq_fiber` proving that
  $\mathrm{P}(\mathcal{F}_{t,I} = \mathcal{F}_A(u)) \to 1$ as $I \to \infty$ for every fixed
  batch size $J \ge 1$.

## Main declarations

- `samplePairMeasure`, `sampleBatchMeasure`, `map_sub_samplePairMeasure`,
  `map_sub_sampleBatchMeasure`, `singleHitProb`, `singleHitProb_pos`, `singleHitProb_le_one`
- `sampleLoop_not_mem_prob`, `tendsto_sampleLoop_discovered_eq_fiber`
- `updateStepKernel`, `updateChainLaw`, `tendsto_updateChain_discovered_eq_fiber`

## Source correspondence

Formalizes Theorem 2.1 and Corollary 2.2 from Section 2,
Subsection 2.1 (Convergence to the fiber) of `arXiv:2307.02428v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_02428

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal NNReal Topology

/-! ### Batch proposal measure and single-sample hit probability -/

/-- Single-candidate joint proposal measure for a pair `(yPlus, yMinus)` of coordinatewise
independent Poisson count vectors with rates `rPlus` and `rMinus`. -/
noncomputable def samplePairMeasure {k : Type*} [Fintype k]
    (rPlus rMinus : k → ℝ≥0) : Measure ((k → ℕ) × (k → ℕ)) :=
  Measure.prod
    (Measure.pi fun r : k ↦ ProbabilityTheory.poissonMeasure (rPlus r))
    (Measure.pi fun r : k ↦ ProbabilityTheory.poissonMeasure (rMinus r))

/-- Joint proposal measure for `J` independent pairs `(yPlus j, yMinus j)` of coordinatewise
Poisson count vectors with rates `rPlus` and `rMinus`. -/
noncomputable def sampleBatchMeasure {k : Type*} [Fintype k] (J : ℕ)
    (rPlus rMinus : k → ℝ≥0) : Measure ((Fin J → k → ℕ) × (Fin J → k → ℕ)) :=
  Measure.prod
    (Measure.pi fun _ : Fin J ↦
      Measure.pi fun r : k ↦ ProbabilityTheory.poissonMeasure (rPlus r))
    (Measure.pi fun _ : Fin J ↦
      Measure.pi fun r : k ↦ ProbabilityTheory.poissonMeasure (rMinus r))

/-- `samplePairMeasure rPlus rMinus` is a probability measure. -/
noncomputable instance {k : Type*} [Fintype k] (rPlus rMinus : k → ℝ≥0) :
    IsProbabilityMeasure (samplePairMeasure rPlus rMinus) := by
  dsimp only [samplePairMeasure]
  infer_instance

/-- `sampleBatchMeasure J rPlus rMinus` is a probability measure. -/
noncomputable instance {k : Type*} [Fintype k] (J : ℕ) (rPlus rMinus : k → ℝ≥0) :
    IsProbabilityMeasure (sampleBatchMeasure J rPlus rMinus) := by
  dsimp only [sampleBatchMeasure]
  infer_instance

/-- Pushing `samplePairMeasure rPlus rMinus` forward along coordinatewise subtraction
`(yPlus, yMinus) ↦ yPlus - yMinus` yields `skellamVecMeasure rPlus rMinus`. -/
theorem map_sub_samplePairMeasure {k : Type*} [Fintype k] (rPlus rMinus : k → ℝ≥0) :
    (samplePairMeasure rPlus rMinus).map
        (fun p : (k → ℕ) × (k → ℕ) ↦ fun r : k ↦ (p.1 r : ℤ) - (p.2 r : ℤ)) =
      skellamVecMeasure rPlus rMinus := by
  let zip : (k → ℕ) × (k → ℕ) → (k → ℕ × ℕ) := fun p r ↦ (p.1 r, p.2 r)
  let diffCoord : ℕ × ℕ → ℤ := fun z ↦ (z.1 : ℤ) - (z.2 : ℤ)
  have hzip :
      (samplePairMeasure rPlus rMinus).map zip =
        Measure.pi fun r : k ↦
          (ProbabilityTheory.poissonMeasure (rPlus r)).prod
            (ProbabilityTheory.poissonMeasure (rMinus r)) := by
    refine Measure.ext_of_singleton fun q ↦ ?_
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton q)]
    have hpre : zip ⁻¹' {q} = {((fun r ↦ (q r).1), (fun r ↦ (q r).2))} := by
      ext ⟨y₁, y₂⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff, zip]
      constructor
      · intro h
        exact ⟨fun r ↦ (Prod.mk.inj (h r)).1, fun r ↦ (Prod.mk.inj (h r)).2⟩
      · rintro ⟨h1, h2⟩ r
        exact Prod.ext (h1 r) (h2 r)
    rw [hpre, samplePairMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have hcomp :
      (fun p : (k → ℕ) × (k → ℕ) ↦ fun r : k ↦ (p.1 r : ℤ) - (p.2 r : ℤ)) =
        (fun (q : k → ℕ × ℕ) (r : k) ↦ diffCoord (q r)) ∘ zip :=
    rfl
  have hprob : ∀ r : k,
      IsProbabilityMeasure
        (((ProbabilityTheory.poissonMeasure (rPlus r)).prod
          (ProbabilityTheory.poissonMeasure (rMinus r))).map diffCoord) := fun _ ↦
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hzip,
    Measure.pi_map_pi fun _ ↦ Measurable.of_discrete.aemeasurable, skellamVecMeasure_def]
  simp_rw [TauCeti.Probability.skellamMeasure_def, diffCoord]

/-- Pushing `sampleBatchMeasure J rPlus rMinus` forward along batch coordinatewise subtraction
yields the `J`-fold product of `skellamVecMeasure rPlus rMinus`. -/
theorem map_sub_sampleBatchMeasure {k : Type*} [Fintype k] (J : ℕ)
    (rPlus rMinus : k → ℝ≥0) :
    (sampleBatchMeasure J rPlus rMinus).map
        (fun p : (Fin J → k → ℕ) × (Fin J → k → ℕ) ↦
          fun (j : Fin J) (r : k) ↦ (p.1 j r : ℤ) - (p.2 j r : ℤ)) =
      Measure.pi fun _ : Fin J ↦ skellamVecMeasure rPlus rMinus := by
  let zip : (Fin J → k → ℕ) × (Fin J → k → ℕ) → (Fin J → (k → ℕ) × (k → ℕ)) :=
    fun p j ↦ (p.1 j, p.2 j)
  let diffVec : (k → ℕ) × (k → ℕ) → (k → ℤ) :=
    fun p r ↦ (p.1 r : ℤ) - (p.2 r : ℤ)
  have hzip :
      (sampleBatchMeasure J rPlus rMinus).map zip =
        Measure.pi fun _ : Fin J ↦ samplePairMeasure rPlus rMinus := by
    refine Measure.ext_of_singleton fun q ↦ ?_
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton q)]
    have hpre : zip ⁻¹' {q} = {((fun j ↦ (q j).1), (fun j ↦ (q j).2))} := by
      ext ⟨y₁, y₂⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff, zip]
      constructor
      · intro h
        exact ⟨fun j r ↦ congr_fun (Prod.mk.inj (h j)).1 r,
          fun j r ↦ congr_fun (Prod.mk.inj (h j)).2 r⟩
      · rintro ⟨h1, h2⟩ j
        exact Prod.ext (funext fun r ↦ h1 j r) (funext fun r ↦ h2 j r)
    rw [hpre, sampleBatchMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [samplePairMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod]
  have hcomp :
      (fun p : (Fin J → k → ℕ) × (Fin J → k → ℕ) ↦
          fun (j : Fin J) (r : k) ↦ (p.1 j r : ℤ) - (p.2 j r : ℤ)) =
        (fun (q : Fin J → (k → ℕ) × (k → ℕ)) (j : Fin J) ↦ diffVec (q j)) ∘ zip :=
    rfl
  have hprob : ∀ _ : Fin J,
      IsProbabilityMeasure ((samplePairMeasure rPlus rMinus).map diffVec) := fun _ ↦
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
  rw [hcomp, ← Measure.map_map Measurable.of_discrete (by fun_prop), hzip,
    Measure.pi_map_pi fun _ ↦ Measurable.of_discrete.aemeasurable]
  simp_rw [diffVec, map_sub_samplePairMeasure]

/-- Probability under `skellamVecMeasure rPlus rMinus` that a single proposal `x_t + B *ᵥ y` hits
the target vector `x`. -/
noncomputable def singleHitProb {n k : Type*} [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (rPlus rMinus : k → ℝ≥0) (x : n → ℤ) : ℝ≥0∞ :=
  skellamVecMeasure rPlus rMinus {y : k → ℤ | x = x_t + B *ᵥ y}

/-- `singleHitProb` is bounded above by `1`. -/
theorem singleHitProb_le_one {n k : Type*} [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (rPlus rMinus : k → ℝ≥0) (x : n → ℤ) :
    singleHitProb x_t B rPlus rMinus x ≤ 1 :=
  prob_le_one

/-- When `B` is a lattice basis for `A`, `x_t, x ∈ fiber A u`, and all coordinate rates are
strictly positive, `singleHitProb x_t B rPlus rMinus x` is strictly positive. -/
theorem singleHitProb_pos {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x_t x : n → ℤ}
    (hB : IsLatticeBasis A B) (hx_t : x_t ∈ fiber A u) (hx : x ∈ fiber A u)
    {rPlus rMinus : k → ℝ≥0} (hrPlus : ∀ r, 0 < rPlus r) (hrMinus : ∀ r, 0 < rMinus r) :
    0 < singleHitProb x_t B rPlus rMinus x := by
  obtain ⟨y₀, hy₀⟩ := exists_repr_of_mem_fiber hB hx_t hx
  have hsub : ({y₀} : Set (k → ℤ)) ⊆ {y : k → ℤ | x = x_t + B *ᵥ y} := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hy₀
  exact lt_of_lt_of_le (skellamVecMeasure_singleton_pos hrPlus hrMinus y₀) (measure_mono hsub)

/-! ### Exact miss probability and `J → ∞` convergence of \textsc{Sample} -/

/-- Exact miss probability for an undiscovered fiber point `x ∈ fiber A u`
(`x ∉ st.discovered`) after `J` independent proposal draws in `sampleLoop`:
`P(x ∉ (sampleLoop x_t B J st yPlus yMinus).discovered) =
  (1 - singleHitProb x_t B rPlus rMinus x)^J`. -/
theorem sampleLoop_not_mem_prob {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x_t x : n → ℤ}
    (hx : x ∈ fiber A u) (st : SampleState n k) (hx_not : x ∉ st.discovered)
    (J : ℕ) (rPlus rMinus : k → ℝ≥0) :
    sampleBatchMeasure J rPlus rMinus
        {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
          x ∉ (sampleLoop x_t B J st p.1 p.2).discovered} =
      (1 - singleHitProb x_t B rPlus rMinus x) ^ J := by
  let diffBatch : (Fin J → k → ℕ) × (Fin J → k → ℕ) → (Fin J → k → ℤ) :=
    fun p j r ↦ (p.1 j r : ℤ) - (p.2 j r : ℤ)
  let missSet : Set (Fin J → k → ℤ) :=
    Set.univ.pi fun _ : Fin J ↦ {y : k → ℤ | x ≠ x_t + B *ᵥ y}
  have hpre :
      {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
          x ∉ (sampleLoop x_t B J st p.1 p.2).discovered} =
        diffBatch ⁻¹' missSet := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_discovered_sampleLoop_iff, hx_not, false_or, not_exists,
      not_and, Set.mem_preimage, Set.mem_univ_pi, diffBatch, missSet]
    refine ⟨fun h j heq ↦ h j heq hx.2, fun h j heq _ ↦ h j heq⟩
  have hmeas_miss : MeasurableSet missSet :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  have hmap := Measure.map_apply (μ := sampleBatchMeasure J rPlus rMinus)
    (f := diffBatch) Measurable.of_discrete hmeas_miss
  rw [hpre, ← hmap, map_sub_sampleBatchMeasure, Measure.pi_pi]
  have hcomp :
      skellamVecMeasure rPlus rMinus {y : k → ℤ | x ≠ x_t + B *ᵥ y} =
        1 - singleHitProb x_t B rPlus rMinus x := by
    have hcompl :
        {y : k → ℤ | x ≠ x_t + B *ᵥ y} = {y : k → ℤ | x = x_t + B *ᵥ y}ᶜ := by
      ext y
      simp
    rw [hcompl, prob_compl_eq_one_sub MeasurableSet.of_discrete]
    rfl
  simp [hcomp]

/-- For a finite fiber `fiber A u`, lattice basis `B`, base point `x_t ∈ fiber A u`, initial
state `st` with `st.discovered ⊆ fiber A u`, and strictly positive rates `rPlus`, `rMinus`, the
probability that `sampleLoop` discovers the entire fiber converges to `1` as `J → ∞`. -/
theorem tendsto_sampleLoop_discovered_eq_fiber {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x_t : n → ℤ}
    (hfin : (fiber A u).Finite) (hB : IsLatticeBasis A B) (hx_t : x_t ∈ fiber A u)
    (st : SampleState n k) (hdisc : ∀ x ∈ st.discovered, x ∈ fiber A u)
    {rPlus rMinus : k → ℝ≥0} (hrPlus : ∀ r, 0 < rPlus r) (hrMinus : ∀ r, 0 < rMinus r) :
    Tendsto
      (fun J : ℕ ↦
        sampleBatchMeasure J rPlus rMinus
          {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
            ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ)) = fiber A u})
      atTop (nhds 1) := by
  classical
  let F : Finset (n → ℤ) := hfin.toFinset
  have hF_coe : (F : Set (n → ℤ)) = fiber A u := hfin.coe_toFinset
  let U : Finset (n → ℤ) := F \ st.discovered
  have h_miss_bound : ∀ J : ℕ,
      sampleBatchMeasure J rPlus rMinus
          {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
            ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ)) ≠ fiber A u} ≤
        ∑ x ∈ U, (1 - singleHitProb x_t B rPlus rMinus x) ^ J := by
    intro J
    have hsub :
        {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
            ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ)) ≠ fiber A u} ⊆
          ⋃ x ∈ U,
            {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
              x ∉ (sampleLoop x_t B J st p.1 p.2).discovered} := by
      intro p hp
      simp only [Set.mem_ofPred_eq, ne_eq] at hp
      have hsub_fib :
          ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ)) ⊆ fiber A u := by
        intro x hx
        exact discovered_sampleLoop_subset_fiber hx_t J st hdisc hB p.1 p.2 x
          (Finset.mem_coe.mp hx)
      have hnot_sub :
          ¬ (fiber A u ⊆ ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ))) :=
        fun h ↦ hp (Set.Subset.antisymm hsub_fib h)
      obtain ⟨x, hxF, hx_not⟩ := Set.not_subset.mp hnot_sub
      simp only [Finset.mem_coe] at hx_not
      have hxU : x ∈ U := by
        rw [Finset.mem_sdiff, ← Finset.mem_coe, hF_coe]
        exact ⟨hxF, fun hx_old ↦ hx_not (subset_discovered_sampleLoop x_t B J st p.1 p.2 hx_old)⟩
      exact Set.mem_biUnion hxU hx_not
    refine le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le U _) ?_)
    refine Finset.sum_le_sum fun x hxU ↦ ?_
    rw [Finset.mem_sdiff, ← Finset.mem_coe, hF_coe] at hxU
    exact le_of_eq (sampleLoop_not_mem_prob hxU.1 st hxU.2 J rPlus rMinus)
  have h_sum_sub : ∀ S : Finset (n → ℤ), S ⊆ U →
      Tendsto (fun J : ℕ ↦ ∑ x ∈ S, (1 - singleHitProb x_t B rPlus rMinus x) ^ J)
        atTop (nhds 0) := by
    intro S hSU
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [← zero_add (0 : ℝ≥0∞)]
      have haU : a ∈ U := hSU (Finset.mem_insert_self a S')
      rw [Finset.mem_sdiff, ← Finset.mem_coe, hF_coe] at haU
      have hpos : 0 < singleHitProb x_t B rPlus rMinus a :=
        singleHitProb_pos hB hx_t haU.1 hrPlus hrMinus
      have hlt : 1 - singleHitProb x_t B rPlus rMinus a < 1 :=
        ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
      exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt).add
        (ih (Finset.Subset.trans (Finset.subset_insert a S') hSU))
  have h_sum_zero :
      Tendsto (fun J : ℕ ↦ ∑ x ∈ U, (1 - singleHitProb x_t B rPlus rMinus x) ^ J)
        atTop (nhds 0) :=
    h_sum_sub U (Finset.Subset.rfl)
  have h_miss_zero :
      Tendsto
        (fun J : ℕ ↦
          sampleBatchMeasure J rPlus rMinus
            {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
              ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ)) ≠ fiber A u})
        atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum_zero
      (fun _ ↦ bot_le) h_miss_bound
  have h_eq :
      (fun J : ℕ ↦
          sampleBatchMeasure J rPlus rMinus
            {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
              ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ)) = fiber A u}) =
        fun J : ℕ ↦
          1 - sampleBatchMeasure J rPlus rMinus
            {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
              ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ)) ≠ fiber A u} := by
    ext J
    have hcompl :
        {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
            ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ)) = fiber A u} =
          {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
            ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ)) ≠ fiber A u}ᶜ := by
      ext p
      simp
    rw [hcompl, prob_compl_eq_one_sub MeasurableSet.of_discrete]
  rw [h_eq]
  have hsub1 :
      Tendsto
        (fun J : ℕ ↦
          1 - sampleBatchMeasure J rPlus rMinus
            {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
              ((sampleLoop x_t B J st p.1 p.2).discovered : Set (n → ℤ)) ≠ fiber A u})
        atTop (nhds (1 - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds h_miss_zero (Or.inl ENNReal.one_ne_top)
  simpa using hsub1

/-! ### Markov chain model and `I → ∞` convergence of \textsc{Update} -/

section UpdateChain

/-- Discrete measurable space on `SampleState n k`. -/
scoped instance instMeasurableSpaceSampleState {n k : Type*} :
    MeasurableSpace (SampleState n k) := ⊤

/-- Singleton measurability on `SampleState n k`. -/
scoped instance instMeasurableSingletonClassSampleState {n k : Type*} :
    MeasurableSingletonClass (SampleState n k) :=
  ⟨fun _ ↦ trivial⟩

/-- One-iteration Markov transition kernel on `SampleState n k` for \textsc{Update},
drawing `J` independent Poisson count pairs from the current posterior mean rates
`(st.ratesPlus r).toNNReal`, `(st.ratesMinus r).toNNReal` and applying `sampleLoop`. -/
noncomputable def updateStepKernel {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) :
    Kernel (SampleState n k) (SampleState n k) where
  toFun st :=
    (sampleBatchMeasure J
        (fun r ↦ (st.ratesPlus r).toNNReal)
        (fun r ↦ (st.ratesMinus r).toNNReal)).map
      (fun p ↦ sampleLoop x_t B J st p.1 p.2)
  measurable' := measurable_from_top

/-- `updateStepKernel x_t B J` is a Markov kernel. -/
noncomputable instance {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) :
    IsMarkovKernel (updateStepKernel x_t B J) :=
  ⟨fun st ↦ ⟨by
    change ((sampleBatchMeasure J
        (fun r ↦ (st.ratesPlus r).toNNReal)
        (fun r ↦ (st.ratesMinus r).toNNReal)).map
      (fun p ↦ sampleLoop x_t B J st p.1 p.2)) Set.univ = 1
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]
    simp⟩⟩

/-- Path law on `ℕ → SampleState n k` of the \textsc{Update} Markov chain initialized at `st₀`. -/
noncomputable def updateChainLaw {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st₀ : SampleState n k) :
    Measure (ℕ → SampleState n k) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac st₀) (updateStepKernel x_t B J)

/-- Definitional unfolding lemma for `updateChainLaw`. -/
lemma updateChainLaw_def {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st₀ : SampleState n k) :
    updateChainLaw x_t B J st₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac st₀) (updateStepKernel x_t B J) :=
  rfl

/-- `updateChainLaw x_t B J st₀` is a probability measure. -/
noncomputable instance {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st₀ : SampleState n k) :
    IsProbabilityMeasure (updateChainLaw x_t B J st₀) := by
  dsimp only [updateChainLaw]
  infer_instance

/-- Whenever `st.discovered` is a proper subset of `fiber A u` and `J > 0`, one step of
\textsc{Update} stays at `st` with probability strictly less than `1`. -/
lemma updateStepKernel_stay_lt_one {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x_t : n → ℤ}
    (hB : IsLatticeBasis A B) (hx_t : x_t ∈ fiber A u)
    {J : ℕ} (hJ : 0 < J) (st : SampleState n k)
    (hdisc : ∀ x ∈ st.discovered, x ∈ fiber A u)
    (hne : (st.discovered : Set (n → ℤ)) ≠ fiber A u)
    (hαP : ∀ r, 0 < st.alphaPlus r) (hαM : ∀ r, 0 < st.alphaMinus r)
    (hβP : ∀ r, 0 < st.betaPlus r) (hβM : ∀ r, 0 < st.betaMinus r) :
    updateStepKernel x_t B J st {st} < 1 := by
  have hsub_fib : (st.discovered : Set (n → ℤ)) ⊆ fiber A u := fun x hx ↦
    hdisc x (Finset.mem_coe.mp hx)
  obtain ⟨x, hxF, hx_not⟩ := Set.not_subset.mp fun h ↦ hne (Set.Subset.antisymm hsub_fib h)
  simp only [Finset.mem_coe] at hx_not
  let rPlus : k → ℝ≥0 := fun r ↦ (st.ratesPlus r).toNNReal
  let rMinus : k → ℝ≥0 := fun r ↦ (st.ratesMinus r).toNNReal
  have hrPlus : ∀ r, 0 < rPlus r := fun r ↦
    Real.toNNReal_pos.mpr (div_pos (hαP r) (hβP r))
  have hrMinus : ∀ r, 0 < rMinus r := fun r ↦
    Real.toNNReal_pos.mpr (div_pos (hαM r) (hβM r))
  have hpre :
      (fun p : (Fin J → k → ℕ) × (Fin J → k → ℕ) ↦ sampleLoop x_t B J st p.1 p.2) ⁻¹' {st} ⊆
        {p : (Fin J → k → ℕ) × (Fin J → k → ℕ) |
          x ∉ (sampleLoop x_t B J st p.1 p.2).discovered} := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
    simp only [Set.mem_ofPred_eq, hp]
    exact hx_not
  change ((sampleBatchMeasure J
      (fun r ↦ (st.ratesPlus r).toNNReal)
      (fun r ↦ (st.ratesMinus r).toNNReal)).map
    (fun p ↦ sampleLoop x_t B J st p.1 p.2)) {st} < 1
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton st)]
  refine lt_of_le_of_lt (measure_mono hpre) ?_
  rw [sampleLoop_not_mem_prob hxF st hx_not J rPlus rMinus]
  have hpos : 0 < singleHitProb x_t B rPlus rMinus x :=
    singleHitProb_pos hB hx_t hxF hrPlus hrMinus
  have hlt1 : 1 - singleHitProb x_t B rPlus rMinus x < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  exact pow_lt_one₀ bot_le hlt1 hJ.ne'

private def updateReachable {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st₀ : SampleState n k) :
    ℕ → Set (SampleState n k)
  | 0 => {st₀}
  | r + 1 =>
      ⋃ st ∈ updateReachable x_t B J st₀ r,
        Set.range fun p : (Fin J → k → ℕ) × (Fin J → k → ℕ) ↦ sampleLoop x_t B J st p.1 p.2

private lemma countable_updateReachable {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st₀ : SampleState n k) (r : ℕ) :
    (updateReachable x_t B J st₀ r).Countable := by
  induction r with
  | zero => exact Set.countable_singleton st₀
  | succ r ih =>
    exact ih.biUnion fun _ _ ↦ Set.countable_range _

private lemma updateReachable_invariants {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x_t : n → ℤ}
    (hB : IsLatticeBasis A B) (hx_t : x_t ∈ fiber A u)
    (J : ℕ) (st₀ : SampleState n k) (hdisc₀ : ∀ x ∈ st₀.discovered, x ∈ fiber A u)
    (hαP₀ : ∀ r, 0 < st₀.alphaPlus r) (hαM₀ : ∀ r, 0 < st₀.alphaMinus r)
    (hβP₀ : ∀ r, 0 < st₀.betaPlus r) (hβM₀ : ∀ r, 0 < st₀.betaMinus r) :
    ∀ (r : ℕ) {st : SampleState n k}, st ∈ updateReachable x_t B J st₀ r →
      (∀ x ∈ st.discovered, x ∈ fiber A u) ∧
        (∀ i, 0 < st.alphaPlus i) ∧ (∀ i, 0 < st.alphaMinus i) ∧
        (∀ i, 0 < st.betaPlus i) ∧ (∀ i, 0 < st.betaMinus i) := by
  intro r
  induction r with
  | zero =>
    intro st hst
    rw [updateReachable, Set.mem_singleton_iff] at hst
    subst hst
    exact ⟨hdisc₀, hαP₀, hαM₀, hβP₀, hβM₀⟩
  | succ r ih =>
    intro st hst
    simp only [updateReachable, Set.mem_iUnion, Set.mem_range, exists_prop] at hst
    obtain ⟨st₁, hst₁, p, rfl⟩ := hst
    obtain ⟨hd, haP, haM, hbP, hbM⟩ := ih hst₁
    exact ⟨discovered_sampleLoop_subset_fiber hx_t J st₁ hd hB p.1 p.2,
      pos_of_sampleLoop x_t B J st₁ p.1 p.2 haP haM hbP hbM⟩

private lemma updateChainLaw_ae_invariants {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st₀ : SampleState n k) :
    ∀ᵐ w ∂(updateChainLaw x_t B J st₀),
      ∀ r : ℕ,
        w r ∈ updateReachable x_t B J st₀ r ∧
          (w r).discovered ⊆ (w (r + 1)).discovered ∧
          ((w (r + 1)).discovered = (w r).discovered → w (r + 1) = w r) := by
  have hmeas_ss : ∀ s : Set (SampleState n k), MeasurableSet s := fun _ ↦ trivial
  have hzero : ∀ᵐ w ∂(updateChainLaw x_t B J st₀), w 0 = st₀ :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (updateStepKernel x_t B J) st₀
  have hstep_st : ∀ (r : ℕ) (st : SampleState n k),
      ∀ᵐ w ∂(updateChainLaw x_t B J st₀),
        w r = st →
          ∃ p : (Fin J → k → ℕ) × (Fin J → k → ℕ), sampleLoop x_t B J st p.1 p.2 = w (r + 1) := by
    intro r st
    have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
      (Measure.dirac st₀) (updateStepKernel x_t B J) r
    let BadPair : Set (SampleState n k × SampleState n k) :=
      {st} ×ˢ {y | ¬ ∃ p : (Fin J → k → ℕ) × (Fin J → k → ℕ), sampleLoop x_t B J st p.1 p.2 = y}
    have hBadPair_meas : MeasurableSet BadPair :=
      MeasurableSet.prod (hmeas_ss _) (hmeas_ss _)
    have hcompProd :
        (((updateChainLaw x_t B J st₀).map fun w ↦ w r) ⊗ₘ updateStepKernel x_t B J) BadPair =
          0 := by
      rw [Measure.compProd_apply_prod (hmeas_ss _) (hmeas_ss _)]
      refine setLIntegral_eq_zero (hmeas_ss _) fun a ha ↦ ?_
      change ((sampleBatchMeasure J
          (fun r ↦ (a.ratesPlus r).toNNReal)
          (fun r ↦ (a.ratesMinus r).toNNReal)).map
        (fun p ↦ sampleLoop x_t B J a p.1 p.2))
        {y | ¬ ∃ p : (Fin J → k → ℕ) × (Fin J → k → ℕ),
          sampleLoop x_t B J st p.1 p.2 = y} = 0
      by_cases has : a = st
      · subst has
        rw [Measure.map_apply Measurable.of_discrete (hmeas_ss _)]
        have hemp :
            (fun p : (Fin J → k → ℕ) × (Fin J → k → ℕ) ↦ sampleLoop x_t B J a p.1 p.2) ⁻¹'
              {y | ¬ ∃ p : (Fin J → k → ℕ) × (Fin J → k → ℕ),
                sampleLoop x_t B J a p.1 p.2 = y} = ∅ := by
          ext p
          simp
        rw [hemp, measure_empty]
      · exact absurd ha has
    rw [ae_iff]
    have hpre :
        {w : ℕ → SampleState n k |
            ¬ (w r = st →
              ∃ p : (Fin J → k → ℕ) × (Fin J → k → ℕ), sampleLoop x_t B J st p.1 p.2 = w (r + 1))} =
          (fun w : ℕ → SampleState n k ↦ (w r, w (r + 1))) ⁻¹' BadPair := by
      ext w
      simp [BadPair]
    have hmeas_pair : Measurable fun w : ℕ → SampleState n k ↦ (w r, w (r + 1)) :=
      (measurable_pi_apply r).prodMk (measurable_pi_apply (r + 1))
    rw [hpre, ← Measure.map_apply hmeas_pair hBadPair_meas]
    exact hpair ▸ hcompProd
  have hreach_all :
      ∀ r : ℕ,
        ∀ᵐ w ∂(updateChainLaw x_t B J st₀),
          ∀ m ≤ r + 1,
            w m ∈ updateReachable x_t B J st₀ m ∧
              (m ≤ r →
                ∃ p : (Fin J → k → ℕ) × (Fin J → k → ℕ),
                  sampleLoop x_t B J (w m) p.1 p.2 = w (m + 1)) := by
    intro r
    induction r with
    | zero =>
      filter_upwards [hzero, hstep_st 0 st₀] with w hw0 hwstep0 m hm1
      rcases Nat.of_le_succ hm1 with hm0 | rfl
      · obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm0
        exact ⟨by rw [hw0, updateReachable]; exact Set.mem_singleton st₀,
          fun _ ↦ by rw [hw0]; exact hwstep0 hw0⟩
      · obtain ⟨p, hp⟩ := hwstep0 hw0
        refine ⟨?_, fun h1 ↦ absurd h1 (Nat.not_succ_le_zero 0)⟩
        rw [← hp]
        simp only [updateReachable, Set.mem_iUnion, Set.mem_range, exists_prop]
        exact ⟨st₀, Set.mem_singleton st₀, p, rfl⟩
    | succ r ihr =>
      have h_all_st :
          ∀ᵐ w ∂(updateChainLaw x_t B J st₀),
            ∀ st ∈ updateReachable x_t B J st₀ (r + 1),
              w (r + 1) = st →
                ∃ p : (Fin J → k → ℕ) × (Fin J → k → ℕ),
                  sampleLoop x_t B J st p.1 p.2 = w (r + 2) :=
        (ae_ball_iff (countable_updateReachable x_t B J st₀ (r + 1))).mpr fun st _ ↦
          hstep_st (r + 1) st
      filter_upwards [ihr, h_all_st] with w hw_ih hw_st m hm2
      rcases Nat.of_le_succ hm2 with hm1 | rfl
      · refine ⟨(hw_ih m hm1).1, fun hmr1 ↦ ?_⟩
        rcases Nat.of_le_succ hmr1 with hmr | rfl
        · exact (hw_ih m hm1).2 hmr
        · exact hw_st (w (r + 1)) (hw_ih (r + 1) le_rfl).1 rfl
      · obtain ⟨p, hp⟩ := hw_st (w (r + 1)) (hw_ih (r + 1) le_rfl).1 rfl
        refine ⟨?_, fun h2 ↦ absurd h2 (Nat.not_succ_le_self (r + 1))⟩
        rw [← hp, updateReachable]
        simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
        exact ⟨w (r + 1), (hw_ih (r + 1) le_rfl).1, p, rfl⟩
  have hstep : ∀ r : ℕ, ∀ᵐ w ∂(updateChainLaw x_t B J st₀),
      ∃ p : (Fin J → k → ℕ) × (Fin J → k → ℕ), sampleLoop x_t B J (w r) p.1 p.2 = w (r + 1) := by
    intro r
    filter_upwards [hreach_all r] with w hw
    exact (hw r (Nat.le_succ r)).2 le_rfl
  filter_upwards [hzero, ae_all_iff.mpr hstep] with w hw0 hwstep r
  have hreach : ∀ m : ℕ, w m ∈ updateReachable x_t B J st₀ m := by
    intro m
    induction m with
    | zero =>
      rw [hw0, updateReachable]
      exact Set.mem_singleton st₀
    | succ m ihm =>
      obtain ⟨p, hp⟩ := hwstep m
      rw [updateReachable]
      simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
      exact ⟨w m, ihm, p, hp⟩
  obtain ⟨p, hp⟩ := hwstep r
  refine ⟨hreach r, ?_, ?_⟩
  · rw [← hp]
    exact subset_discovered_sampleLoop x_t B J (w r) p.1 p.2
  · intro heq
    rw [← hp] at heq ⊢
    exact sampleLoop_eq_of_discovered_eq x_t B J (w r) p.1 p.2 heq

/-- Along almost every trajectory of `updateChainLaw x_t B J st₀`, the chain starts at `st₀`,
remains inside `fiber A u`, grows its discovered set monotonically, and stays frozen whenever
the discovered set does not grow. -/
lemma updateChainLaw_ae_discovered_mono {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x_t : n → ℤ}
    (hB : IsLatticeBasis A B) (hx_t : x_t ∈ fiber A u) (J : ℕ) (st₀ : SampleState n k)
    (hdisc₀ : ∀ x ∈ st₀.discovered, x ∈ fiber A u)
    (hαP₀ : ∀ r, 0 < st₀.alphaPlus r) (hαM₀ : ∀ r, 0 < st₀.alphaMinus r)
    (hβP₀ : ∀ r, 0 < st₀.betaPlus r) (hβM₀ : ∀ r, 0 < st₀.betaMinus r) :
    ∀ᵐ w ∂(updateChainLaw x_t B J st₀),
      w 0 = st₀ ∧
        ∀ r : ℕ,
          (∀ x ∈ (w r).discovered, x ∈ fiber A u) ∧
            (w r).discovered ⊆ (w (r + 1)).discovered ∧
            ((w (r + 1)).discovered = (w r).discovered → w (r + 1) = w r) := by
  have hzero : ∀ᵐ w ∂(updateChainLaw x_t B J st₀), w 0 = st₀ :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (updateStepKernel x_t B J) st₀
  filter_upwards [hzero, updateChainLaw_ae_invariants x_t B J st₀] with w hw0 hinv
  refine ⟨hw0, fun r ↦ ?_⟩
  refine ⟨(updateReachable_invariants hB hx_t J st₀ hdisc₀ hαP₀ hαM₀ hβP₀ hβM₀ r (hinv r).1).1,
    (hinv r).2⟩

private lemma updateChainLaw_tail_stay_eq_zero {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st₀ : SampleState n k)
    (r : ℕ) (s : SampleState n k) (hq : updateStepKernel x_t B J s {s} < 1) :
    updateChainLaw x_t B J st₀ {w : ℕ → SampleState n k | w r = s ∧ ∀ i ≥ r, w i = s} = 0 := by
  let E : ℕ → Set (ℕ → SampleState n k) :=
    fun m ↦ {w | w r = s ∧ ∀ d ≤ m, w (r + d) = s}
  have hmeas_E : ∀ m : ℕ, MeasurableSet (E m) := by
    intro m
    have heq :
        E m =
          (fun w : ℕ → SampleState n k ↦ w r) ⁻¹' {s} ∩
            ⋂ d ∈ Finset.range (m + 1), (fun w : ℕ → SampleState n k ↦ w (r + d)) ⁻¹' {s} := by
      ext w
      simp [E]
    rw [heq]
    exact ((measurable_pi_apply r) (measurableSet_singleton s)).inter
      (Finset.measurableSet_biInter _ fun d _ ↦
        (measurable_pi_apply (r + d)) (measurableSet_singleton s))
  have hmeas : ∀ m : ℕ,
      updateChainLaw x_t B J st₀ (E m) =
        updateChainLaw x_t B J st₀ {w | w r = s} * (updateStepKernel x_t B J s {s}) ^ m := by
    intro m
    induction m with
    | zero =>
      have hE0 : E 0 = {w : ℕ → SampleState n k | w r = s} := by
        ext w
        simp [E]
      rw [hE0, pow_zero, mul_one]
    | succ m ih =>
      let PrefSet : Set (Fin (r + m + 1) → SampleState n k) :=
        {u | u ⟨r, Nat.lt_succ_of_le (Nat.le_add_right r m)⟩ = s ∧
          ∀ d (hd : d ≤ m), u ⟨r + d, Nat.lt_succ_of_le (Nat.add_le_add_left hd r)⟩ = s}
      have hPref_meas : MeasurableSet PrefSet := by
        have heq :
            PrefSet =
              (fun u : Fin (r + m + 1) → SampleState n k ↦
                u ⟨r, Nat.lt_succ_of_le (Nat.le_add_right r m)⟩) ⁻¹' {s} ∩
                ⋂ d : Fin (m + 1),
                  (fun u : Fin (r + m + 1) → SampleState n k ↦
                    u ⟨r + d.1,
                      Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.lt_succ_iff.mp d.2) r)⟩) ⁻¹'
                    {s} := by
          ext u
          simp only [PrefSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff, Set.mem_iInter]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun d ↦ h2 d.1 (Nat.lt_succ_iff.mp d.2)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun d hd ↦ h2 ⟨d, Nat.lt_succ_of_le hd⟩⟩⟩
        rw [heq]
        let idx₀ : Fin (r + m + 1) :=
          ⟨r, Nat.lt_succ_of_le (Nat.le_add_right r m)⟩
        refine ((measurable_pi_apply idx₀) (measurableSet_singleton s)).inter ?_
        refine MeasurableSet.iInter fun d : Fin (m + 1) ↦ ?_
        let idx : Fin (r + m + 1) :=
          ⟨r + d.1, Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.lt_succ_iff.mp d.2) r)⟩
        exact (measurable_pi_apply idx) (measurableSet_singleton s)
      have hEm1 :
          E (m + 1) =
            (fun w : ℕ → SampleState n k ↦
              ((fun i : Fin (r + m + 1) ↦ w i.1), w (r + m + 1))) ⁻¹'
              (PrefSet ×ˢ {s}) := by
        ext w
        simp only [E, PrefSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨hr, hall⟩
          exact ⟨⟨hr, fun d hd ↦ hall d (Nat.le_succ_of_le hd)⟩,
            by simpa [add_assoc] using hall (m + 1) le_rfl⟩
        · rintro ⟨⟨hr, hall⟩, hlast⟩
          refine ⟨hr, fun d hd ↦ ?_⟩
          rcases Nat.of_le_succ hd with hd' | rfl
          · exact hall d hd'
          · simpa [add_assoc] using hlast
      have hEm :
          E m =
            (fun w : ℕ → SampleState n k ↦ fun i : Fin (r + m + 1) ↦ w i.1) ⁻¹' PrefSet := by
        ext w
        simp [E, PrefSet]
      have hmeas_pref :
          Measurable fun w : ℕ → SampleState n k ↦ fun i : Fin (r + m + 1) ↦ w i.1 :=
        Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      have hmeas_pair :
          Measurable fun w : ℕ → SampleState n k ↦
            ((fun i : Fin (r + m + 1) ↦ w i.1), w (r + m + 1)) :=
        hmeas_pref.prodMk (measurable_pi_apply (r + m + 1))
      rw [hEm1, ← Measure.map_apply hmeas_pair (hPref_meas.prod (measurableSet_singleton s))]
      dsimp only [updateChainLaw]
      rw [TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd
          (Measure.dirac st₀) (updateStepKernel x_t B J) (r + m),
        Measure.compProd_apply_prod hPref_meas (measurableSet_singleton s)]
      have hlast_eq :
          ∀ u ∈ PrefSet,
            (updateStepKernel x_t B J).comap
                (fun w : Fin (r + m + 1) → SampleState n k ↦ w (Fin.last (r + m)))
                (measurable_pi_apply (Fin.last (r + m))) u {s} =
              updateStepKernel x_t B J s {s} := by
        intro u hu
        rw [Kernel.comap_apply]
        have hu_last : u (Fin.last (r + m)) = s := hu.2 m le_rfl
        rw [hu_last]
      rw [setLIntegral_congr_fun hPref_meas hlast_eq,
        setLIntegral_const, Measure.map_apply hmeas_pref hPref_meas,
        ← hEm, mul_comm (updateStepKernel x_t B J s {s})]
      change updateChainLaw x_t B J st₀ (E m) * updateStepKernel x_t B J s {s} =
        updateChainLaw x_t B J st₀ {w | w r = s} * updateStepKernel x_t B J s {s} ^ (m + 1)
      rw [ih, pow_succ, mul_assoc]
  have hinter :
      {w : ℕ → SampleState n k | w r = s ∧ ∀ i ≥ r, w i = s} = ⋂ m : ℕ, E m := by
    ext w
    simp only [E, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨hr, hall⟩ m
      exact ⟨hr, fun d _ ↦ hall (r + d) (Nat.le_add_right r d)⟩
    · intro h
      refine ⟨(h 0).1, fun i hi ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      exact (h d).2 d le_rfl
  have hanti : Antitone E := by
    intro m₁ m₂ hm w hw
    exact ⟨hw.1, fun d hd ↦ hw.2 d (le_trans hd hm)⟩
  have hlim :
      Tendsto (fun m : ℕ ↦ updateChainLaw x_t B J st₀ (E m)) atTop
        (nhds (updateChainLaw x_t B J st₀ (⋂ m : ℕ, E m))) :=
    tendsto_measure_iInter_atTop (fun m ↦ (hmeas_E m).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
  have hlim0 :
      Tendsto
        (fun m : ℕ ↦
          updateChainLaw x_t B J st₀ {w | w r = s} * (updateStepKernel x_t B J s {s}) ^ m)
        atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
      (Or.inr (measure_ne_top _ _))
  rw [hinter]
  exact tendsto_nhds_unique hlim (by simpa [hmeas] using hlim0)

/-- For a finite fiber `fiber A u`, lattice basis `B`, base point `x_t ∈ fiber A u`, positive
batch size `J > 0`, and initial state `st₀` with `st₀.discovered ⊆ fiber A u` and strictly
positive parameters, the discovered set `(w I).discovered` along the \textsc{Update} Markov chain
converges in probability to `fiber A u` as `I → ∞`. -/
theorem tendsto_updateChain_discovered_eq_fiber {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x_t : n → ℤ}
    (hfin : (fiber A u).Finite) (hB : IsLatticeBasis A B) (hx_t : x_t ∈ fiber A u)
    {J : ℕ} (hJ : 0 < J) (st₀ : SampleState n k)
    (hdisc₀ : ∀ x ∈ st₀.discovered, x ∈ fiber A u)
    (hαP₀ : ∀ r, 0 < st₀.alphaPlus r) (hαM₀ : ∀ r, 0 < st₀.alphaMinus r)
    (hβP₀ : ∀ r, 0 < st₀.betaPlus r) (hβM₀ : ∀ r, 0 < st₀.betaMinus r) :
    Tendsto
      (fun I : ℕ ↦
        updateChainLaw x_t B J st₀
          {w : ℕ → SampleState n k | ((w I).discovered : Set (n → ℤ)) = fiber A u})
      atTop (nhds 1) := by
  have hmeas_ss : ∀ s : Set (SampleState n k), MeasurableSet s := fun _ ↦ trivial
  let μ := updateChainLaw x_t B J st₀
  let Bad : Set (ℕ → SampleState n k) :=
    ⋃ (r : ℕ) (s ∈ {s ∈ updateReachable x_t B J st₀ r |
        (s.discovered : Set (n → ℤ)) ≠ fiber A u}),
      {w : ℕ → SampleState n k | w r = s ∧ ∀ i ≥ r, w i = s}
  have hBad_zero : μ Bad = 0 := by
    refine measure_iUnion_null fun r ↦ ?_
    rw [measure_biUnion_null_iff
      ((countable_updateReachable x_t B J st₀ r).mono
        fun s (hs : s ∈ {s ∈ updateReachable x_t B J st₀ r |
          (s.discovered : Set (n → ℤ)) ≠ fiber A u}) ↦ hs.1)]
    intro s hs
    obtain ⟨hd, haP, haM, hbP, hbM⟩ :=
      updateReachable_invariants hB hx_t J st₀ hdisc₀ hαP₀ hαM₀ hβP₀ hβM₀ r hs.1
    exact updateChainLaw_tail_stay_eq_zero x_t B J st₀ r s
      (updateStepKernel_stay_lt_one hB hx_t hJ s hd hs.2 haP haM hbP hbM)
  have hnotBad_ae : ∀ᵐ w ∂μ, w ∉ Bad := by
    rw [ae_iff]
    simpa using hBad_zero
  have hae_ev : ∀ᵐ w ∂μ, ∃ I : ℕ, ((w I).discovered : Set (n → ℤ)) = fiber A u := by
    filter_upwards [updateChainLaw_ae_invariants x_t B J st₀, hnotBad_ae] with w hinv hnotBad
    have hstab : ∃ r : ℕ, ∀ i ≥ r, (w i).discovered = (w r).discovered := by
      let C : Set ℕ := Set.range fun i : ℕ ↦ (w i).discovered.card
      have hC_ne : C.Nonempty := ⟨(w 0).discovered.card, 0, rfl⟩
      have hC_bdd : BddAbove C := by
        refine ⟨hfin.toFinset.card, ?_⟩
        rintro _ ⟨i, rfl⟩
        refine Finset.card_le_card fun x hx ↦ ?_
        rw [hfin.mem_toFinset]
        exact (updateReachable_invariants hB hx_t J st₀ hdisc₀ hαP₀ hαM₀ hβP₀ hβM₀ i
          (hinv i).1).1 x hx
      obtain ⟨r, hr⟩ := Nat.sSup_mem hC_ne hC_bdd
      dsimp only at hr
      refine ⟨r, fun i hi ↦ ?_⟩
      have hsub : (w r).discovered ⊆ (w i).discovered :=
        monotone_nat_of_le_succ (fun n ↦ (hinv n).2.1) hi
      have hle_card : (w i).discovered.card ≤ (w r).discovered.card := by
        rw [hr]
        exact le_csSup hC_bdd ⟨i, rfl⟩
      exact (Finset.eq_of_subset_of_card_le hsub hle_card).symm
    obtain ⟨r, hr⟩ := hstab
    have hconst_add : ∀ d : ℕ, w (r + d) = w r := by
      intro d
      induction d with
      | zero => rfl
      | succ d ihd =>
        have hstep_eq : w (r + d + 1) = w (r + d) :=
          (hinv (r + d)).2.2
            ((hr (r + d + 1) (Nat.le_add_right r (d + 1))).trans
              (hr (r + d) (Nat.le_add_right r d)).symm)
        simpa [add_assoc] using hstep_eq.trans ihd
    have hconst : ∀ i ≥ r, w i = w r := by
      intro i hi
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      exact hconst_add d
    refine ⟨r, ?_⟩
    by_contra hne
    apply hnotBad
    simp only [Bad, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨r, w r, ⟨(hinv r).1, hne⟩, rfl, hconst⟩
  have hunion :
      μ (⋃ I : ℕ, {w : ℕ → SampleState n k | ((w I).discovered : Set (n → ℤ)) = fiber A u}) =
        1 := by
    have hcompl :
        μ ((⋃ I : ℕ, {w : ℕ → SampleState n k | ((w I).discovered : Set (n → ℤ)) = fiber A u})ᶜ) =
          0 := by
      have hae_mem : ∀ᵐ w ∂μ,
          w ∈ ⋃ I : ℕ,
            {w : ℕ → SampleState n k | ((w I).discovered : Set (n → ℤ)) = fiber A u} := by
        filter_upwards [hae_ev] with w ⟨I, hI⟩
        exact Set.mem_iUnion.mpr ⟨I, hI⟩
      exact ae_iff.mp hae_mem
    have hmeas_u :
        MeasurableSet
          (⋃ I : ℕ,
            {w : ℕ → SampleState n k | ((w I).discovered : Set (n → ℤ)) = fiber A u}) := by
      change MeasurableSet
        (⋃ I : ℕ, (fun w : ℕ → SampleState n k ↦ w I) ⁻¹'
          {st : SampleState n k | (st.discovered : Set (n → ℤ)) = fiber A u})
      exact MeasurableSet.iUnion fun I ↦
        (measurable_pi_apply I)
          (hmeas_ss {st : SampleState n k | (st.discovered : Set (n → ℤ)) = fiber A u})
    exact (prob_compl_eq_zero_iff hmeas_u).mp hcompl
  let Inv : Set (ℕ → SampleState n k) :=
    {w | ∀ r : ℕ,
      w r ∈ updateReachable x_t B J st₀ r ∧
        (w r).discovered ⊆ (w (r + 1)).discovered ∧
        ((w (r + 1)).discovered = (w r).discovered → w (r + 1) = w r)}
  have hInv_meas : MeasurableSet Inv := by
    have heq :
        Inv =
          ⋂ r : ℕ,
            ((fun w : ℕ → SampleState n k ↦ w r) ⁻¹' updateReachable x_t B J st₀ r) ∩
              (⋃ s ∈ updateReachable x_t B J st₀ r,
                ((fun w : ℕ → SampleState n k ↦ w r) ⁻¹' {s}) ∩
                  ((fun w : ℕ → SampleState n k ↦ w (r + 1)) ⁻¹'
                    {s' : SampleState n k |
                      s.discovered ⊆ s'.discovered ∧
                        (s'.discovered = s.discovered → s' = s)})) := by
      ext w
      simp only [Inv, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      refine ⟨fun h r ↦ ⟨(h r).1, w r, (h r).1, rfl, (h r).2⟩, fun h r ↦ ?_⟩
      obtain ⟨h1, s, _, rfl, h2⟩ := h r
      exact ⟨h1, h2⟩
    rw [heq]
    refine MeasurableSet.iInter fun r ↦ ((measurable_pi_apply r) (hmeas_ss _)).inter ?_
    exact MeasurableSet.biUnion (countable_updateReachable x_t B J st₀ r) fun s _ ↦
      ((measurable_pi_apply r) (hmeas_ss _)).inter ((measurable_pi_apply (r + 1)) (hmeas_ss _))
  have hInv_null : μ Invᶜ = 0 :=
    ae_iff.mp (updateChainLaw_ae_invariants x_t B J st₀)
  let E : ℕ → Set (ℕ → SampleState n k) :=
    fun I ↦ {w | ((w I).discovered : Set (n → ℤ)) = fiber A u} ∩ Inv
  have hE_meas : ∀ I : ℕ,
      μ {w : ℕ → SampleState n k | ((w I).discovered : Set (n → ℤ)) = fiber A u} = μ (E I) := by
    intro I
    let S : Set (ℕ → SampleState n k) := {w | ((w I).discovered : Set (n → ℤ)) = fiber A u}
    have hdiff : μ (S \ Inv) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hInv_null
    have hsum := measure_inter_add_sdiff (μ := μ) S hInv_meas
    rw [hdiff, add_zero] at hsum
    exact hsum.symm
  have hE_union : μ (⋃ I : ℕ, E I) = 1 := by
    have heq :
        (⋃ I : ℕ, E I) =
          (⋃ I : ℕ, {w : ℕ → SampleState n k | ((w I).discovered : Set (n → ℤ)) = fiber A u}) ∩
            Inv := by
      ext w
      simp [E, exists_and_right]
    let Uall := ⋃ I : ℕ, {w : ℕ → SampleState n k | ((w I).discovered : Set (n → ℤ)) = fiber A u}
    have hdiff : μ (Uall \ Inv) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hInv_null
    have hsum := measure_inter_add_sdiff (μ := μ) Uall hInv_meas
    rw [hdiff, add_zero] at hsum
    rw [heq, hsum, hunion]
  have hE_mono : Monotone E := by
    refine monotone_nat_of_le_succ fun I w ⟨hI, hwInv⟩ ↦ ⟨?_, hwInv⟩
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      exact (updateReachable_invariants hB hx_t J st₀ hdisc₀ hαP₀ hαM₀ hβP₀ hβM₀ (I + 1)
        (hwInv (I + 1)).1).1 x (Finset.mem_coe.mp hx)
    · rw [← hI]
      intro x hx
      exact Finset.mem_coe.mpr ((hwInv I).2.1 (Finset.mem_coe.mp hx))
  have h_eq_fn :
      (fun I : ℕ ↦
          μ {w : ℕ → SampleState n k | ((w I).discovered : Set (n → ℤ)) = fiber A u}) =
        fun I : ℕ ↦ μ (E I) :=
    funext hE_meas
  rw [h_eq_fn, ← hE_union]
  exact tendsto_measure_iUnion_atTop hE_mono

end UpdateChain

end Papers.arxiv_2307_02428
