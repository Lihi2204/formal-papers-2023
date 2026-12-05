module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Goswami, Amanda Merkley, Pulkit
   Grover, "Computing Unique Information for Poisson and Multinomial Systems", arXiv:2305.07013
   (v1), https://arxiv.org/abs/2305.07013v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07013.PoissonPosterior
public import TauCeti.Probability.Distributions.Multinomial.Basic

import TauCeti.Geometry.Convex.ConvexSpace.NNReal
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Multinomial Thinning of Independent and Blockwise Poisson Channels (Lemmas 5 & 3)

This module formalizes multinomial thinning for mutually conditionally independent degree-$n$
Poisson channels (`\label{lemma:indep_poisson:2}`, Appendix A-C) and multi-degree blockwise
product-of-multinomials thinning (`\label{lemma:poisson_gen_indep}`, Section III-B and Appendix A-C)
from Chaitanya Goswami, Amanda Merkley, and Pulkit Grover, *Computing Unique Information for Poisson
and Multinomial Systems* (`arXiv:2305.07013v1`), building on
`Papers.arxiv_2305_07013.PoissonPosterior`.

## Main declarations

* `Papers.arxiv_2305_07013.poissonThinSimplex`,
  `Papers.arxiv_2305_07013.indepPoissonThinKernel`,
  `Papers.arxiv_2305_07013.indepPoissonThinKernel_real_singleton`,
  `Papers.arxiv_2305_07013.bind_pi_poissonMeasure_indepPoissonThinKernel`,
  `Papers.arxiv_2305_07013.indepPoissonDegreeKernel`,
  `Papers.arxiv_2305_07013.indepPoissonThin_mem_deltaP`:
  multinomial thinning of independent degree-$n$ Poisson vectors into $\Delta_P$.
* `Papers.arxiv_2305_07013.blockPoissonKernel`,
  `Papers.arxiv_2305_07013.blockPoissonThinKernel`,
  `Papers.arxiv_2305_07013.blockPoissonThinKernel_comp_blockPoissonKernel`,
  `Papers.arxiv_2305_07013.blockPoissonThin_mem_deltaP`,
  `Papers.arxiv_2305_07013.finBlockPoissonThin_mem_deltaP`:
  product-of-multinomials thinning across multi-degree independent Poisson blocks into $\Delta_P$.

## Source correspondence

* Appendix A-C (`\label{lemma:indep_poisson:2}`, lines 1034–1177): `poissonThinSimplex`,
  `indepPoissonThinKernel`, `indepPoissonThinKernel_real_singleton`,
  `bind_pi_poissonMeasure_indepPoissonThinKernel`, `indepPoissonDegreeKernel`,
  `indepPoissonThinKernel_comp_indepPoissonDegreeKernel`, `indepPoissonThin_mem_deltaP`,
  `indepPoissonThin_mem_deltaP_of_pos_support`.
* Section III-B and Appendix A-C (`\label{lemma:poisson_gen_indep}`, lines 514–535;
  `\label{appx:proof of lemma 3}`, `\label{eq:lemma:poisson_gen_indep:2}`–
  `\label{eq:lemma:poisson_gen_indep:8}`, lines 984–1033): `blockPoissonKernel`,
  `blockPoissonThinKernel`, `bind_pi_block_castLE`,
  `blockPoissonThinKernel_comp_blockPoissonKernel`, `blockPoissonThin_mem_deltaP`,
  `finBlockPoissonThin_mem_deltaP`.

## Formalization Notes

None.
-/

public section

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2305_07013

/-! ### 1. Multinomial thinning of independent degree-$n$ Poisson channels -/

private noncomputable def poissonThinWeightFun {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) : Option ι₂ → ℝ≥0
  | some i => if ∑ j : ι₁, γY j = 0 then 0 else γZ i / ∑ j : ι₁, γY j
  | none => if ∑ j : ι₁, γY j = 0 then 1 else 1 - (∑ i : ι₂, γZ i) / ∑ j : ι₁, γY j

/-- The $(|\iota_2| + 1)$-category thinning probability vector $\mathbf{p} \in
\Delta(\mathrm{Option}\ \iota_2)$ from `\label{eq:poisson:lemma2:qz|y_defn}`: when
$\sum_j \gamma_j^{\mathbf{Y}} > 0$, category `some i` receives weight
$\gamma_i^{\mathbf{Z}} / \sum_j \gamma_j^{\mathbf{Y}}$ and the residual category `none` receives
$1 - \sum_i \gamma_i^{\mathbf{Z}} / \sum_j \gamma_j^{\mathbf{Y}}$ (placing full weight $1$ on
`none` when $\sum_j \gamma_j^{\mathbf{Y}} = 0$). -/
noncomputable def poissonThinSimplex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j) :
    StdSimplex ℝ≥0 (Option ι₂) where
  weights := Finsupp.equivFunOnFinite.symm (poissonThinWeightFun γY γZ)
  nonneg _ := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_option]
    change poissonThinWeightFun γY γZ none + ∑ i : ι₂, poissonThinWeightFun γY γZ (some i) = 1
    dsimp only [poissonThinWeightFun]
    split_ifs with h0
    · simp
    · rw [← Finset.sum_div]
      have hle : (∑ i : ι₂, γZ i) / (∑ j : ι₁, γY j) ≤ 1 := by
        rw [div_le_iff₀ (pos_iff_ne_zero.mpr h0), one_mul]
        exact hγ
      exact tsub_add_cancel_of_le hle

@[simp]
theorem poissonThinSimplex_weights_some {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j) (i : ι₂) :
    (poissonThinSimplex γY γZ hγ).weights (some i) =
      if ∑ j : ι₁, γY j = 0 then 0 else γZ i / ∑ j : ι₁, γY j := by
  rfl

@[simp]
theorem poissonThinSimplex_weights_none {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j) :
    (poissonThinSimplex γY γZ hγ).weights none =
      if ∑ j : ι₁, γY j = 0 then 1 else 1 - (∑ i : ι₂, γZ i) / ∑ j : ι₁, γY j := by
  rfl

/-- Unconditional rate-recovery identity $(\sum_j \gamma_j^{\mathbf{Y}}) p_{\mathrm{some}\, i} =
\gamma_i^{\mathbf{Z}}$, valid even when $\sum_j \gamma_j^{\mathbf{Y}} = 0$. -/
theorem sum_mul_poissonThinSimplex_some {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j) (i : ι₂) :
    (∑ j : ι₁, γY j) * (poissonThinSimplex γY γZ hγ).weights (some i) = γZ i := by
  rw [poissonThinSimplex_weights_some]
  split_ifs with h0
  · rw [mul_zero]
    symm
    rw [← nonpos_iff_eq_zero]
    exact (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans
      (hγ.trans (le_of_eq h0))
  · exact mul_div_cancel₀ (γZ i) h0

/-- The multinomial Poisson-thinning Markov kernel $\tilde{Q}(\mathbf{Z} \mid \mathbf{Y})$ from
`\label{eq:poisson:lemma2:qz|y_defn}`, drawing $(z_i, N - \sum_i z_i) \sim \mathrm{Multinomial}(N,
\mathbf{p})$ with $N = \sum_j y_j$ and projecting onto the $\iota_2$ coordinates. -/
noncomputable def indepPoissonThinKernel {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j) :
    Kernel (ι₁ → ℕ) (ι₂ → ℕ) where
  toFun y :=
    (TauCeti.Probability.multinomialMeasure (∑ j : ι₁, y j)
      (poissonThinSimplex γY γZ hγ)).map (fun k : Option ι₂ → ℕ ↦ fun i : ι₂ ↦ k (some i))
  measurable' := Measurable.of_discrete

/-- Definitional evaluation of `indepPoissonThinKernel`. -/
theorem indepPoissonThinKernel_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j) (y : ι₁ → ℕ) :
    indepPoissonThinKernel γY γZ hγ y =
      (TauCeti.Probability.multinomialMeasure (∑ j : ι₁, y j)
        (poissonThinSimplex γY γZ hγ)).map (fun k : Option ι₂ → ℕ ↦ fun i : ι₂ ↦ k (some i)) := by
  rfl

/-- `indepPoissonThinKernel γY γZ hγ` is a Markov kernel. -/
instance instIsMarkovKernelIndepPoissonThinKernel {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j) :
    IsMarkovKernel (indepPoissonThinKernel γY γZ hγ) :=
  ⟨fun y ↦ by
    rw [indepPoissonThinKernel_apply]
    have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure (∑ j : ι₁, y j)
      (poissonThinSimplex γY γZ hγ)
    exact ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩

/-- Closed-form conditional PMF of `indepPoissonThinKernel`: $\tilde{Q}(\mathbf{Z} = \mathbf{z}
\mid \mathbf{Y} =
\mathbf{y})$ vanishes when $\sum_j y_j < \sum_i z_i$ and equals the $(|\iota_2| + 1)$-class
multinomial formula at $\mathbf{k} = (\mathbf{z}, \sum_j y_j - \sum_i z_i)$ when
$\sum_i z_i \le \sum_j y_j$. -/
theorem indepPoissonThinKernel_real_singleton {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j)
    (y : ι₁ → ℕ) (z : ι₂ → ℕ) :
    (indepPoissonThinKernel γY γZ hγ y).real {z} =
      if ∑ i : ι₂, z i ≤ ∑ j : ι₁, y j then
        ((∑ j : ι₁, y j).factorial : ℝ) /
          (((∑ j : ι₁, y j - ∑ i : ι₂, z i).factorial : ℝ) *
            ∏ i : ι₂, ((z i).factorial : ℝ)) *
          ((poissonThinSimplex γY γZ hγ).weights none : ℝ) ^
            (∑ j : ι₁, y j - ∑ i : ι₂, z i) *
          (∏ i : ι₂, ((poissonThinSimplex γY γZ hγ).weights (some i) : ℝ) ^ z i)
      else 0 := by
  let N := ∑ j : ι₁, y j
  let p := poissonThinSimplex γY γZ hγ
  let μ := TauCeti.Probability.multinomialMeasure N p
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure N p
  let proj : (Option ι₂ → ℕ) → (ι₂ → ℕ) := fun k i ↦ k (some i)
  rw [indepPoissonThinKernel_apply,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  by_cases hle : ∑ i : ι₂, z i ≤ ∑ j : ι₁, y j
  · simp only [hle, ↓reduceIte]
    let kz : Option ι₂ → ℕ
      | some i => z i
      | none => N - ∑ i : ι₂, z i
    have hkz_sum : ∑ o : Option ι₂, kz o = N := by
      rw [Fintype.sum_option]
      exact Nat.sub_add_cancel hle
    have hdiff : μ ((proj ⁻¹' {z}) \ {kz}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      have hsupp : ∀ᵐ k ∂μ, ∑ o : Option ι₂, k o = N := by
        rw [ae_iff]
        have h1 : μ {k : Option ι₂ → ℕ | ∑ o, k o = N} = 1 :=
          TauCeti.Probability.multinomialMeasure_sum_eq N p
        have hcompl : {k : Option ι₂ → ℕ | ¬ ∑ o, k o = N} =
            {k : Option ι₂ → ℕ | ∑ o, k o = N}ᶜ := rfl
        rw [hcompl, measure_compl MeasurableSet.of_discrete (measure_ne_top μ _), measure_univ, h1,
          tsub_self]
      filter_upwards [hsupp] with k hk hmem
      rcases hmem with ⟨hproj, hne⟩
      apply hne
      ext o
      cases o with
      | some i => exact congrFun hproj i
      | none =>
        rw [Fintype.sum_option] at hk
        have hsum_some : ∑ i : ι₂, k (some i) = ∑ i : ι₂, z i :=
          Finset.sum_congr rfl fun i _ ↦ congrFun hproj i
        rw [hsum_some] at hk
        dsimp [kz]
        omega
    have hsub : ({kz} : Set (Option ι₂ → ℕ)) ⊆ proj ⁻¹' {z} := by
      intro k hk
      rw [mem_singleton_iff.mp hk]
      rfl
    have hmeas_eq : μ (proj ⁻¹' {z}) = μ {kz} := by
      have hunion : proj ⁻¹' {z} = {kz} ∪ ((proj ⁻¹' {z}) \ {kz}) :=
        (Set.union_sdiff_cancel hsub).symm
      rw [hunion, measure_union disjoint_sdiff_right MeasurableSet.of_discrete, hdiff, add_zero]
    change (μ (proj ⁻¹' {z})).toReal = _
    rw [hmeas_eq, ← measureReal_def, TauCeti.Probability.multinomialMeasure_real_singleton]
    simp only [hkz_sum, ↓reduceIte]
    rw [Fintype.prod_option, Fintype.prod_option]
    dsimp [kz, N]
    ring
  · simp only [hle, ↓reduceIte]
    rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    have hsupp : ∀ᵐ k ∂μ, ∑ o : Option ι₂, k o = N := by
      rw [ae_iff]
      have h1 : μ {k : Option ι₂ → ℕ | ∑ o, k o = N} = 1 :=
        TauCeti.Probability.multinomialMeasure_sum_eq N p
      have hcompl : {k : Option ι₂ → ℕ | ¬ ∑ o, k o = N} =
          {k : Option ι₂ → ℕ | ∑ o, k o = N}ᶜ := rfl
      rw [hcompl, measure_compl MeasurableSet.of_discrete (measure_ne_top μ _), measure_univ, h1,
        tsub_self]
    filter_upwards [hsupp] with k hk hproj
    rw [Fintype.sum_option] at hk
    have hsum_some : ∑ i : ι₂, k (some i) = ∑ i : ι₂, z i :=
      Finset.sum_congr rfl fun i _ ↦ congrFun hproj i
    rw [hsum_some] at hk
    omega

private lemma map_restrictSome_pi {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (ν : Option ι → Measure α) [∀ o, IsProbabilityMeasure (ν o)] :
    (Measure.pi ν).map (fun k : Option ι → α ↦ fun i : ι ↦ k (some i)) =
      Measure.pi (fun i : ι ↦ ν (some i)) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply (some i))
    (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun k : Option ι → α ↦ fun i : ι ↦ k (some i)) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun o : Option ι ↦ Option.casesOn o Set.univ s) := by
    ext k
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h o ↦ by cases o <;> simp [h], fun h i ↦ h (some i)⟩
  rw [hpre, Measure.pi_pi, Fintype.prod_option, measure_univ, one_mul]

/-- **Core Poisson–multinomial thinning identity**: for any
scalar factor $c \in \mathbb{R}_{\ge 0}$ and SNR vectors satisfying
$\sum_i \gamma_i^{\mathbf{Z}} \le \sum_j \gamma_j^{\mathbf{Y}}$, pushing the independent Poisson
product $\bigotimes_j \mathrm{Poisson}(\gamma_j^{\mathbf{Y}} c)$ through `indepPoissonThinKernel`
yields $\bigotimes_i \mathrm{Poisson}(\gamma_i^{\mathbf{Z}} c)$. -/
theorem bind_pi_poissonMeasure_indepPoissonThinKernel {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j) (c : ℝ≥0) :
    (Measure.pi fun j : ι₁ ↦ poissonMeasure (γY j * c)).bind
        (indepPoissonThinKernel γY γZ hγ) =
      Measure.pi fun i : ι₂ ↦ poissonMeasure (γZ i * c) := by
  let p := poissonThinSimplex γY γZ hγ
  let proj : (Option ι₂ → ℕ) → (ι₂ → ℕ) := fun k i ↦ k (some i)
  have hstep1 :
      (Measure.pi fun j : ι₁ ↦ poissonMeasure (γY j * c)).bind
          (indepPoissonThinKernel γY γZ hγ) =
        (((Measure.pi fun j : ι₁ ↦ poissonMeasure (γY j * c)).map
          (fun y : ι₁ → ℕ ↦ ∑ j : ι₁, y j)).bind
            (fun N ↦ TauCeti.Probability.multinomialMeasure N p)).map proj := by
    rw [Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    rfl
  rw [hstep1, TauCeti.Probability.map_sum_pi_poissonMeasure, ← Finset.sum_mul,
    TauCeti.Probability.bind_poissonMeasure_multinomialMeasure, map_restrictSome_pi]
  congr 1
  ext i : 1
  congr 1
  rw [mul_right_comm, sum_mul_poissonThinSimplex_some]

/-- The Markov channel kernel $m \mapsto \bigotimes_{i \in \iota} \mathrm{Poisson}(\gamma_i m^n)$
of mutually conditionally independent degree-$n$ Poisson random variables. -/
noncomputable def indepPoissonDegreeKernel {ι : Type*} [Fintype ι] (γ : ι → ℝ≥0) (n : ℕ) :
    Kernel ℝ (ι → ℕ) where
  toFun m := Measure.pi (fun i : ι ↦ poissonMeasure (γ i * Real.toNNReal (m ^ n)))
  measurable' :=
    (TauCeti.Probability.measurable_pi_poissonMeasure_mul_toNNReal γ).comp
      (continuous_pow n).measurable

/-- Definitional evaluation of `indepPoissonDegreeKernel`. -/
@[simp, grind =]
theorem indepPoissonDegreeKernel_apply {ι : Type*} [Fintype ι] (γ : ι → ℝ≥0) (n : ℕ) (m : ℝ) :
    indepPoissonDegreeKernel γ n m =
      Measure.pi (fun i : ι ↦ poissonMeasure (γ i * Real.toNNReal (m ^ n))) := by
  rfl

/-- `indepPoissonDegreeKernel γ n` is a Markov kernel. -/
instance instIsMarkovKernelIndepPoissonDegreeKernel {ι : Type*} [Fintype ι] (γ : ι → ℝ≥0)
    (n : ℕ) :
    IsMarkovKernel (indepPoissonDegreeKernel γ n) :=
  ⟨fun m ↦ by rw [indepPoissonDegreeKernel_apply]; infer_instance⟩

/-- Exact kernel composition identity for degree-$n$ independent Poisson channels:
`indepPoissonThinKernel` degrades `indepPoissonDegreeKernel γY n` into
`indepPoissonDegreeKernel γZ n`. -/
theorem indepPoissonThinKernel_comp_indepPoissonDegreeKernel {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0)
    (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j) (n : ℕ) :
    indepPoissonThinKernel γY γZ hγ ∘ₖ indepPoissonDegreeKernel γY n =
      indepPoissonDegreeKernel γZ n := by
  ext m : 1
  rw [Kernel.comp_apply, indepPoissonDegreeKernel_apply, indepPoissonDegreeKernel_apply]
  exact bind_pi_poissonMeasure_indepPoissonThinKernel γY γZ hγ (Real.toNNReal (m ^ n))

/-- **Multinomial thinning coupling for degree-$n$ independent Poisson channels**: when $\sum_i
\gamma_i^{\mathbf{Z}} \le \sum_j
\gamma_j^{\mathbf{Y}}$, the 3-stage Markov chain coupling built from `indepPoissonThinKernel` lies
in $\Delta_P$ and forms a Markov chain $M \to \mathbf{Y} \to \mathbf{Z}$. -/
theorem indepPoissonThin_mem_deltaP {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P : Measure (ℝ × (ι₁ → ℕ) × (ι₂ → ℕ))} [IsProbabilityMeasure P]
    {μM : Measure ℝ} [SFinite μM] (γY : ι₁ → ℝ≥0) (γZ : ι₂ → ℝ≥0) (n : ℕ)
    (hMY : marginalMY P = μM.compProd (indepPoissonDegreeKernel γY n))
    (hMZ : marginalMZ P = μM.compProd (indepPoissonDegreeKernel γZ n))
    (hγ : ∑ i : ι₂, γZ i ≤ ∑ j : ι₁, γY j) :
    markovChainCoupling (marginalMY P) (indepPoissonThinKernel γY γZ hγ) ∈ deltaP P ∧
      IsMarkovChainMYZ (markovChainCoupling (marginalMY P) (indepPoissonThinKernel γY γZ hγ)) :=
  ⟨markovChainCoupling_mem_deltaP_of_comp_eq hMY hMZ
      (indepPoissonThinKernel_comp_indepPoissonDegreeKernel γY γZ hγ n),
    isMarkovChainMYZ_markovChainCoupling (marginalMY P) (indepPoissonThinKernel γY γZ hγ)⟩

/-- Totalization-free positive-support formulation of `\label{lemma:indep_poisson:2}` matching the
literal hypotheses $P(M \le 0) = 0$ and $\kappa(m) = \bigotimes_i \mathrm{Poisson}(\gamma_i m^n)$
for $m > 0$ without `Real.toNNReal` clamping. -/
theorem indepPoissonThin_mem_deltaP_of_pos_support {d₁ d₂ : ℕ}
    {P : Measure (ℝ × (Fin d₁ → ℕ) × (Fin d₂ → ℕ))} [IsProbabilityMeasure P]
    {μM : Measure ℝ} [IsProbabilityMeasure μM] (hM : μM {m : ℝ | m ≤ 0} = 0)
    {κY : Kernel ℝ (Fin d₁ → ℕ)} {κZ : Kernel ℝ (Fin d₂ → ℕ)}
    [IsSFiniteKernel κY] [IsSFiniteKernel κZ]
    (γY : Fin d₁ → ℝ≥0) (γZ : Fin d₂ → ℝ≥0) (n : ℕ)
    (hκY : ∀ {m : ℝ} (hm : 0 < m),
      κY m = Measure.pi fun i ↦ poissonMeasure (γY i * ⟨m ^ n, pow_nonneg hm.le n⟩))
    (hκZ : ∀ {m : ℝ} (hm : 0 < m),
      κZ m = Measure.pi fun i ↦ poissonMeasure (γZ i * ⟨m ^ n, pow_nonneg hm.le n⟩))
    (hMY : marginalMY P = μM.compProd κY) (hMZ : marginalMZ P = μM.compProd κZ)
    (hγ : ∑ i : Fin d₂, γZ i ≤ ∑ j : Fin d₁, γY j) :
    markovChainCoupling (marginalMY P) (indepPoissonThinKernel γY γZ hγ) ∈ deltaP P ∧
      IsMarkovChainMYZ (markovChainCoupling (marginalMY P) (indepPoissonThinKernel γY γZ hγ)) := by
  refine ⟨markovChainCoupling_mem_deltaP hMY hMZ ?_,
    isMarkovChainMYZ_markovChainCoupling (marginalMY P) (indepPoissonThinKernel γY γZ hγ)⟩
  have hae : ∀ᵐ m ∂μM, 0 < m := by
    rw [ae_iff]
    simpa [not_lt] using hM
  filter_upwards [hae] with m hm
  rw [Kernel.comp_apply, hκY hm, hκZ hm]
  exact bind_pi_poissonMeasure_indepPoissonThinKernel γY γZ hγ ⟨m ^ n, pow_nonneg hm.le n⟩

/-! ### 2. Block-structured multi-degree Poisson thinning -/

/-- The multi-block independent Poisson channel kernel assigning block `i : Fin d` (corresponding to
1-based block index $i + 1 \in [d]$) independent Poisson components with rate $\gamma_{i,k}
m^{i+1}$. -/
noncomputable def blockPoissonKernel {d : ℕ} {I : Fin d → Type*} [∀ i, Fintype (I i)]
    (γ : (i : Fin d) → I i → ℝ≥0) :
    Kernel ℝ ((i : Fin d) → I i → ℕ) where
  toFun m := Measure.pi (fun i : Fin d ↦ indepPoissonDegreeKernel (γ i) (i.1 + 1) m)
  measurable' := by
    let ν (i : Fin d) (m : ℝ) : ProbabilityMeasure (I i → ℕ) :=
      ⟨indepPoissonDegreeKernel (γ i) (i.1 + 1) m, inferInstance⟩
    have hν (i : Fin d) : Measurable (ν i) :=
      (Kernel.measurable (indepPoissonDegreeKernel (γ i) (i.1 + 1))).subtype_mk
    exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν hν

/-- Definitional evaluation of `blockPoissonKernel`. -/
@[simp, grind =]
theorem blockPoissonKernel_apply {d : ℕ} {I : Fin d → Type*} [∀ i, Fintype (I i)]
    (γ : (i : Fin d) → I i → ℝ≥0) (m : ℝ) :
    blockPoissonKernel γ m =
      Measure.pi (fun i : Fin d ↦ indepPoissonDegreeKernel (γ i) (i.1 + 1) m) := by
  rfl

/-- `blockPoissonKernel γ` is a Markov kernel. -/
instance instIsMarkovKernelBlockPoissonKernel {d : ℕ} {I : Fin d → Type*} [∀ i, Fintype (I i)]
    (γ : (i : Fin d) → I i → ℝ≥0) :
    IsMarkovKernel (blockPoissonKernel γ) :=
  ⟨fun m ↦ by rw [blockPoissonKernel_apply]; infer_instance⟩

/-- The product-of-multinomials transition kernel
$\tilde{Q}(\mathbf{Z} \mid \mathbf{Y}) = \prod_{j=1}^{d_2} \tilde{Q}(\mathbf{Z}_j \mid
\mathbf{Y}_j)$ from `\label{appx:proof of lemma 3}`, applying `indepPoissonThinKernel`
independently on each of the first $d_2$ blocks and discarding blocks $i > d_2$. -/
noncomputable def blockPoissonThinKernel {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    {I₁ : Fin d₁ → Type*} {I₂ : Fin d₂ → Type*} [∀ i, Fintype (I₁ i)] [∀ j, Fintype (I₂ j)]
    (γY : (i : Fin d₁) → I₁ i → ℝ≥0) (γZ : (j : Fin d₂) → I₂ j → ℝ≥0)
    (hγ : ∀ j : Fin d₂, ∑ k : I₂ j, γZ j k ≤ ∑ k : I₁ (Fin.castLE hd j), γY (Fin.castLE hd j) k) :
    Kernel ((i : Fin d₁) → I₁ i → ℕ) ((j : Fin d₂) → I₂ j → ℕ) where
  toFun y :=
    Measure.pi (fun j : Fin d₂ ↦
      indepPoissonThinKernel (γY (Fin.castLE hd j)) (γZ j) (hγ j) (y (Fin.castLE hd j)))
  measurable' := Measurable.of_discrete

/-- Definitional evaluation of `blockPoissonThinKernel`. -/
theorem blockPoissonThinKernel_apply {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    {I₁ : Fin d₁ → Type*} {I₂ : Fin d₂ → Type*} [∀ i, Fintype (I₁ i)] [∀ j, Fintype (I₂ j)]
    (γY : (i : Fin d₁) → I₁ i → ℝ≥0) (γZ : (j : Fin d₂) → I₂ j → ℝ≥0)
    (hγ : ∀ j : Fin d₂, ∑ k : I₂ j, γZ j k ≤ ∑ k : I₁ (Fin.castLE hd j), γY (Fin.castLE hd j) k)
    (y : (i : Fin d₁) → I₁ i → ℕ) :
    blockPoissonThinKernel hd γY γZ hγ y =
      Measure.pi (fun j : Fin d₂ ↦
        indepPoissonThinKernel (γY (Fin.castLE hd j)) (γZ j) (hγ j) (y (Fin.castLE hd j))) := by
  rfl

/-- `blockPoissonThinKernel` is a Markov kernel. -/
instance instIsMarkovKernelBlockPoissonThinKernel {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    {I₁ : Fin d₁ → Type*} {I₂ : Fin d₂ → Type*} [∀ i, Fintype (I₁ i)] [∀ j, Fintype (I₂ j)]
    (γY : (i : Fin d₁) → I₁ i → ℝ≥0) (γZ : (j : Fin d₂) → I₂ j → ℝ≥0)
    (hγ : ∀ j : Fin d₂, ∑ k : I₂ j, γZ j k ≤ ∑ k : I₁ (Fin.castLE hd j), γY (Fin.castLE hd j) k) :
    IsMarkovKernel (blockPoissonThinKernel hd γY γZ hγ) :=
  ⟨fun y ↦ by rw [blockPoissonThinKernel_apply]; infer_instance⟩

/-- Product-bind factorization across $d_1 \ge d_2$ independent blocks
(`\label{eq:lemma:poisson_gen_indep:2}`–`\label{eq:lemma:poisson_gen_indep:7}`): binding a product
of probability measures $\bigotimes_{i=1}^{d_1} \mu_i$ against a product of blockwise kernels on the
first $d_2$ blocks marginalizes out blocks $i > d_2$ (each integrating to $1$) and yields
$\bigotimes_{j=1}^{d_2} (\mu_j \gg\!\!= \kappa_j)$. -/
theorem bind_pi_block_castLE {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    {α : Fin d₁ → Type*} {β : Fin d₂ → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ j, MeasurableSpace (β j)]
    (μ : ∀ i : Fin d₁, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (κ : ∀ j : Fin d₂, Kernel (α (Fin.castLE hd j)) (β j)) [∀ j, IsMarkovKernel (κ j)]
    (hmeas : Measurable (fun y : (i : Fin d₁) → α i ↦
      Measure.pi (fun j : Fin d₂ ↦ κ j (y (Fin.castLE hd j))))) :
    (Measure.pi μ).bind (fun y ↦ Measure.pi (fun j : Fin d₂ ↦ κ j (y (Fin.castLE hd j)))) =
      Measure.pi (fun j : Fin d₂ ↦ (μ (Fin.castLE hd j)).bind (κ j)) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) hmeas.aemeasurable]
  simp_rw [Measure.pi_pi]
  let g : (i : Fin d₁) → α i → ℝ≥0∞ := fun i x ↦
    if hi : i.1 < d₂ then
      κ ⟨i.1, hi⟩ (by simpa [Fin.castLE] using x) (s ⟨i.1, hi⟩)
    else 1
  have hg_meas : ∀ i : Fin d₁, Measurable (g i) := by
    intro i
    dsimp [g]
    split_ifs with hi
    · exact Kernel.measurable_coe (κ ⟨i.1, hi⟩) (hs ⟨i.1, hi⟩)
    · exact measurable_const
  have hsplit : (Finset.univ : Finset (Fin d₁)) =
      (Finset.univ.image (Fin.castLE hd)) ∪
        (Finset.univ.filter fun i : Fin d₁ ↦ ¬ i.1 < d₂) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      true_and, true_iff]
    by_cases hi : i.1 < d₂
    · exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
    · exact Or.inr hi
  have hdisj : Disjoint (Finset.univ.image (Fin.castLE hd))
      (Finset.univ.filter fun i : Fin d₁ ↦ ¬ i.1 < d₂) := by
    rw [Finset.disjoint_left]
    rintro i hi hnot
    rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    exact (Finset.mem_filter.mp hnot).2 j.2
  have hprod_eq : ∀ y : (i : Fin d₁) → α i,
      ∏ j : Fin d₂, κ j (y (Fin.castLE hd j)) (s j) = ∏ i : Fin d₁, g i (y i) := by
    intro y
    symm
    rw [hsplit, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hd h)]
    have hrest : ∏ i ∈ Finset.univ.filter (fun i : Fin d₁ ↦ ¬ i.1 < d₂), g i (y i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hni := (Finset.mem_filter.mp hi).2
      simp [g, hni]
    rw [hrest, mul_one]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [g, j.2]
  simp_rw [hprod_eq]
  rw [TauCeti.lintegral_fintype_prod_eq_prod μ hg_meas, hsplit, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hd h)]
  have hrest :
      ∏ i ∈ Finset.univ.filter (fun i : Fin d₁ ↦ ¬ i.1 < d₂), (∫⁻ x, g i x ∂μ i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hni := (Finset.mem_filter.mp hi).2
    simp [g, hni]
  rw [hrest, mul_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Measure.bind_apply (hs j) (Kernel.aemeasurable (κ j))]
  refine lintegral_congr fun x ↦ ?_
  simp [g, j.2]

/-- Exact kernel composition identity for multi-degree block Poisson channels:
`blockPoissonThinKernel` composes with
`blockPoissonKernel γY` to give `blockPoissonKernel γZ`. -/
theorem blockPoissonThinKernel_comp_blockPoissonKernel {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    {I₁ : Fin d₁ → Type*} {I₂ : Fin d₂ → Type*} [∀ i, Fintype (I₁ i)] [∀ j, Fintype (I₂ j)]
    (γY : (i : Fin d₁) → I₁ i → ℝ≥0) (γZ : (j : Fin d₂) → I₂ j → ℝ≥0)
    (hγ : ∀ j : Fin d₂, ∑ k : I₂ j, γZ j k ≤ ∑ k : I₁ (Fin.castLE hd j), γY (Fin.castLE hd j) k) :
    blockPoissonThinKernel hd γY γZ hγ ∘ₖ blockPoissonKernel γY = blockPoissonKernel γZ := by
  ext m : 1
  rw [Kernel.comp_apply, blockPoissonKernel_apply, blockPoissonKernel_apply]
  have hbind := bind_pi_block_castLE hd
    (fun i : Fin d₁ ↦ indepPoissonDegreeKernel (γY i) (i.1 + 1) m)
    (fun j : Fin d₂ ↦ indepPoissonThinKernel (γY (Fin.castLE hd j)) (γZ j) (hγ j))
    Measurable.of_discrete
  refine hbind.trans ?_
  congr 1
  ext j : 1
  have hdeg := congrArg (fun κ ↦ κ m)
    (indepPoissonThinKernel_comp_indepPoissonDegreeKernel
      (γY (Fin.castLE hd j)) (γZ j) (hγ j) (j.1 + 1))
  simpa [Kernel.comp_apply, Fin.val_castLE] using hdeg

/-- **Block-structured independent Poisson coupling in $\Delta_P$**
(`\label{lemma:poisson_gen_indep}`, general finite index families): when $d_2 \le d_1$ and each
block $j \in [d_2]$ satisfies $\sum_k \gamma_{j,k}^{\mathbf{Z}} \le \sum_k
\gamma_{j,k}^{\mathbf{Y}}$, the product-of-multinomials Markov chain coupling belongs to $\Delta_P$
and satisfies `IsMarkovChainMYZ`. -/
theorem blockPoissonThin_mem_deltaP {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    {I₁ : Fin d₁ → Type*} {I₂ : Fin d₂ → Type*} [∀ i, Fintype (I₁ i)] [∀ j, Fintype (I₂ j)]
    {P : Measure (ℝ × ((i : Fin d₁) → I₁ i → ℕ) × ((j : Fin d₂) → I₂ j → ℕ))}
    [IsProbabilityMeasure P] {μM : Measure ℝ} [SFinite μM]
    (γY : (i : Fin d₁) → I₁ i → ℝ≥0) (γZ : (j : Fin d₂) → I₂ j → ℝ≥0)
    (hMY : marginalMY P = μM.compProd (blockPoissonKernel γY))
    (hMZ : marginalMZ P = μM.compProd (blockPoissonKernel γZ))
    (hγ : ∀ j : Fin d₂, ∑ k : I₂ j, γZ j k ≤ ∑ k : I₁ (Fin.castLE hd j), γY (Fin.castLE hd j) k) :
    markovChainCoupling (marginalMY P) (blockPoissonThinKernel hd γY γZ hγ) ∈ deltaP P ∧
      IsMarkovChainMYZ
        (markovChainCoupling (marginalMY P) (blockPoissonThinKernel hd γY γZ hγ)) :=
  ⟨markovChainCoupling_mem_deltaP_of_comp_eq hMY hMZ
      (blockPoissonThinKernel_comp_blockPoissonKernel hd γY γZ hγ),
    isMarkovChainMYZ_markovChainCoupling (marginalMY P) (blockPoissonThinKernel hd γY γZ hγ)⟩

/-- Explicit `Fin (n i)` / `Fin (m j)` block-size specialization of
`\label{lemma:poisson_gen_indep}` matching the integer block dimensions $n_i, m_j \in \mathbb{N}$
and non-negative input hypothesis $\mu_M((-\infty, 0)) = 0$ on totalization-free block Poisson
channels. -/
theorem finBlockPoissonThin_mem_deltaP {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    (n : Fin d₁ → ℕ) (mDim : Fin d₂ → ℕ)
    {P : Measure (ℝ × ((i : Fin d₁) → Fin (n i) → ℕ) × ((j : Fin d₂) → Fin (mDim j) → ℕ))}
    [IsProbabilityMeasure P] {μM : Measure ℝ} [IsProbabilityMeasure μM]
    (hM : μM {m : ℝ | m < 0} = 0)
    {κY : Kernel ℝ ((i : Fin d₁) → Fin (n i) → ℕ)}
    {κZ : Kernel ℝ ((j : Fin d₂) → Fin (mDim j) → ℕ)}
    [IsSFiniteKernel κY] [IsSFiniteKernel κZ]
    (γY : (i : Fin d₁) → Fin (n i) → ℝ≥0) (γZ : (j : Fin d₂) → Fin (mDim j) → ℝ≥0)
    (hκY : ∀ {x : ℝ} (hx : 0 ≤ x),
      κY x = Measure.pi fun i ↦ Measure.pi fun k ↦
        poissonMeasure (γY i k * ⟨x ^ (i.1 + 1), pow_nonneg hx (i.1 + 1)⟩))
    (hκZ : ∀ {x : ℝ} (hx : 0 ≤ x),
      κZ x = Measure.pi fun j ↦ Measure.pi fun k ↦
        poissonMeasure (γZ j k * ⟨x ^ (j.1 + 1), pow_nonneg hx (j.1 + 1)⟩))
    (hMY : marginalMY P = μM.compProd κY) (hMZ : marginalMZ P = μM.compProd κZ)
    (hγ : ∀ j : Fin d₂,
      ∑ k : Fin (mDim j), γZ j k ≤ ∑ k : Fin (n (Fin.castLE hd j)), γY (Fin.castLE hd j) k) :
    markovChainCoupling (marginalMY P) (blockPoissonThinKernel hd γY γZ hγ) ∈ deltaP P ∧
      IsMarkovChainMYZ
        (markovChainCoupling (marginalMY P) (blockPoissonThinKernel hd γY γZ hγ)) := by
  refine ⟨markovChainCoupling_mem_deltaP hMY hMZ ?_,
    isMarkovChainMYZ_markovChainCoupling (marginalMY P) (blockPoissonThinKernel hd γY γZ hγ)⟩
  have hae : ∀ᵐ x ∂μM, 0 ≤ x := by
    rw [ae_iff]
    simpa [not_le] using hM
  filter_upwards [hae] with x hx
  have hY : κY x = blockPoissonKernel γY x := by
    rw [hκY hx, blockPoissonKernel_apply]
    congr 1
    ext i : 1
    rw [indepPoissonDegreeKernel_apply]
    congr 1
    ext k : 1
    congr 2
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (pow_nonneg hx _)).symm
  have hZ : κZ x = blockPoissonKernel γZ x := by
    rw [hκZ hx, blockPoissonKernel_apply]
    congr 1
    ext j : 1
    rw [indepPoissonDegreeKernel_apply]
    congr 1
    ext k : 1
    congr 2
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (pow_nonneg hx _)).symm
  rw [Kernel.comp_apply, hY, hZ]
  have hcomp := congrArg (fun κ ↦ κ x)
    (blockPoissonThinKernel_comp_blockPoissonKernel hd γY γZ hγ)
  simpa [Kernel.comp_apply] using hcomp

end Papers.arxiv_2305_07013
