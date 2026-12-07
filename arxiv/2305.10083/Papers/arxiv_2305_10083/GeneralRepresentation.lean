module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10083.Balance
public import Papers.arxiv_2305_10083.StickBreakingLimit

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2305_10083.KDS
import TauCeti.Probability.DeFinetti

/-!
# General Regular Conditional Distribution Representation and Limit Theorems for Exchangeable MVPSs

This module formalizes the general necessity, characterization, predictive total-variation
convergence, and directing-measure stick-breaking representation theorems of Section 3.1 of Sariev
and Savov (`arXiv:2305.10083v4`) on standard Borel spaces:

1. **Countably generated sub-$\sigma$-algebras under $\nu$ and properness**: we define
   `IsCountablyGeneratedUnder 𝒢 ν` (existence of $C \in \mathcal{G}$ with $\nu(C^{\mathrm{c}}) = 0$
   such that the trace $\mathcal{G}|_C$ is countably generated), prove the Berti–Rigo /
   Blackwell–Dubins equivalence with properness on a $\mathcal{G}$-measurable $\nu$-conull set
   (`isCountablyGeneratedUnder_iff_exists_proper_mem`), and give a standard-Borel counterexample
   showing that Borel measurability $F \in \mathcal{X}$ alone does not imply countable generation
   under $\nu$ (`exists_proper_measurable_not_isCountablyGeneratedUnder`).
2. **Main regular conditional distribution representation**: for any exchangeable
   $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space, there exists a sub-$\sigma$-algebra
   $\mathcal{G} \le \mathcal{X}$ countably generated under $\nu$ and an almost-everywhere proper
   regular conditional distribution $\kappa$ of $\mathrm{id}$ given $\mathcal{G}$ under $\nu$ such
   that `normalizeKernel R x = κ x` (`IsMVPS.exists_isRegularCondDist_of_exchangeable`,
   `IsMVPS.exists_isRegularCondDist_and_isCountablyGeneratedUnder_of_exchangeable`), yielding full
   two-way characterizations of exchangeability (`IsMVPS.exchangeable_iff_exists_isRegularCondDist`,
   `IsBalancedMVPS.exchangeable_iff_exists_isRegularCondDist`) and the countably-generated
   reduction of Remark 3.8
   (`IsMVPS.exists_isCountablyGeneratedUnder_and_ae_eq_of_isRegularCondDist`).
3. **Universal predictive convergence and normalized stick-breaking directing law**: for every
   exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ (without assuming balance), the predictive kernels
   converge almost surely in `tvSupDist` to any directing random probability measure $\tilde{P}$
   (`IsMVPS.ae_tendsto_tvSupDist_mvpsPredictiveKernel_of_exchangeable`); when $R_x(\mathbb{X}) = m$
   $\nu$-almost everywhere ($m > 0$), $\tilde{P}$ has the law of the stick-breaking superposition of
   `normalizeKernel R` (equivalently $m^{-1} R_{Z_j}$) driven by
   `sethuramanSampleLaw ((θ / m) • ν)`
   (`IsMVPS.hasLaw_directing_normalizeKernel_stickBreaking_of_exchangeable`,
   `IsMVPS.hasLaw_directing_smul_stickBreaking_of_exchangeable`, specialized to $m = 1$ in
   `IsMVPS.hasLaw_directing_stickBreaking_of_exchangeable_of_unit_mass`), accompanied by an
   explicit $m = 2$ counterexample confirming necessity of the $R_{Z_j}(\mathbb{X})$ normalization
   when $m \ne 1$ (`exists_exchangeable_mvps_directing_law_ne_unnormalized_stickBreaking`).

## Main declarations

- `Papers.arxiv_2305_10083.IsCountablyGeneratedUnder`,
  `Papers.arxiv_2305_10083.IsCountablyGeneratedUnder.of_countablyGenerated`,
  `Papers.arxiv_2305_10083.isCountablyGeneratedUnder_iff_exists_proper_mem`,
  `Papers.arxiv_2305_10083.exists_proper_measurable_not_isCountablyGeneratedUnder`:
  countable generation under $\nu$, properness equivalence, and sharpness of $F \in \mathcal{G}$.
- `IsMVPS.exists_isRegularCondDist_and_isCountablyGeneratedUnder_of_exchangeable`,
  `Papers.arxiv_2305_10083.IsMVPS.exists_isRegularCondDist_of_exchangeable`,
  `Papers.arxiv_2305_10083.IsMVPS.exchangeable_iff_exists_isRegularCondDist`,
  `Papers.arxiv_2305_10083.IsBalancedMVPS.exchangeable_iff_exists_isRegularCondDist`,
  `IsMVPS.exists_isCountablyGeneratedUnder_and_ae_eq_of_isRegularCondDist`,
  `IsMVPS.exists_isCountablyGeneratedUnder_and_ae_eq_of_eq_isRegularCondDist`:
  RCD representation, exchangeability characterizations, and Remark 3.8.
- `Papers.arxiv_2305_10083.IsMVPS.ae_tendsto_tvSupDist_mvpsPredictiveKernel_of_exchangeable`,
  `Papers.arxiv_2305_10083.IsMVPS.hasLaw_directing_normalizeKernel_stickBreaking_of_exchangeable`,
  `IsMVPS.identDistrib_directing_normalizeKernel_stickBreaking_of_exchangeable`,
  `Papers.arxiv_2305_10083.IsMVPS.hasLaw_directing_smul_stickBreaking_of_exchangeable`,
  `Papers.arxiv_2305_10083.IsMVPS.hasLaw_directing_stickBreaking_of_exchangeable_of_unit_mass`,
  `Papers.arxiv_2305_10083.exists_exchangeable_mvps_directing_law_ne_unnormalized_stickBreaking`:
  almost-sure total-variation predictive convergence, normalized stick-breaking directing laws, and
  unnormalized $m = 2$ non-normalization witness.

## Source correspondence

- Section 3.1 lines 232–233 in `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `IsCountablyGeneratedUnder`, `isCountablyGeneratedUnder_iff_exists_proper_mem`,
  `exists_proper_measurable_not_isCountablyGeneratedUnder`.
- Theorem 3.7 (lines 235–241, Equation (3.2)) and
  Remark 3.8 (lines 243–245) in `manuscript_submit_arxiv.tex`:
  `IsMVPS.exists_isRegularCondDist_and_isCountablyGeneratedUnder_of_exchangeable`,
  `IsMVPS.exists_isRegularCondDist_of_exchangeable`,
  `IsMVPS.exchangeable_iff_exists_isRegularCondDist`,
  `IsBalancedMVPS.exchangeable_iff_exists_isRegularCondDist`,
  `IsMVPS.exists_isCountablyGeneratedUnder_and_ae_eq_of_isRegularCondDist`,
  `IsMVPS.exists_isCountablyGeneratedUnder_and_ae_eq_of_eq_isRegularCondDist`.
- Theorem 3.9 (lines 249–255) in `manuscript_submit_arxiv.tex`:
  `IsMVPS.ae_tendsto_tvSupDist_mvpsPredictiveKernel_of_exchangeable`,
  `IsMVPS.hasLaw_directing_normalizeKernel_stickBreaking_of_exchangeable`,
  `IsMVPS.identDistrib_directing_normalizeKernel_stickBreaking_of_exchangeable`,
  `IsMVPS.hasLaw_directing_smul_stickBreaking_of_exchangeable`,
  `IsMVPS.hasLaw_directing_stickBreaking_of_exchangeable_of_unit_mass`,
  `exists_exchangeable_mvps_directing_law_ne_unnormalized_stickBreaking`.

## Formalization Notes

1. **Section 3.1, lines 232–233 (`arXiv:2305.10083v4`)**: Following Berti and Rigo (2007, p. 650)
   and Blackwell and Dubins (1975), the equivalence between countable generation under $\nu$ and
   properness holds for $F \in \mathcal{G}$ (`isCountablyGeneratedUnder_iff_exists_proper_mem`).
   As a supplementary sharpness witness, `exists_proper_measurable_not_isCountablyGeneratedUnder`
   exhibits a standard-Borel example on $\mathbb{R} \times \mathrm{Bool}$ where properness holds on
   a Borel $\nu$-conull set $F \in \mathcal{X} \setminus \mathcal{G}$ while $\mathcal{G}$ is not
   countably generated under $\nu$.
2. **Theorem 3.9, lines 249–255 (`arXiv:2305.10083v4`)**: The stick-breaking representation
   expresses $\tilde{P}(\cdot) \stackrel{w}{=} \sum_{j=1}^\infty V_j R_{Z_j}(\cdot) /
   R_{Z_j}(\mathbb{X})$ with Sethuraman weights $(V_j)$ of parameter $(\theta / m, \nu)$ where
   $R_x(\mathbb{X}) = m > 0$ for $\nu$-a.e. $x$. For $m \ne 1$, the unnormalized sum
   $\sum_{j=1}^\infty V_j R_{Z_j}(\cdot)$ has total mass $m$ almost surely rather than $1$, as
   certified for $m = 2$ by `exists_exchangeable_mvps_directing_law_ne_unnormalized_stickBreaking`.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_10083

/-! ### 1. Countable Generation Under `ν` and Properness Equivalence -/

section CountablyGeneratedUnder

/-- A sub-$\sigma$-algebra $\mathcal{G}$ on $\mathbb{X}$ is **countably generated under $\nu$** if
there exists a $\mathcal{G}$-measurable set $C \subseteq \mathbb{X}$ with $\nu(C^{\mathrm{c}}) = 0$
such that the trace $\sigma$-algebra $\mathcal{G}|_C$ on $C$ is countably generated. -/
def IsCountablyGeneratedUnder {𝕏 : Type*} {m𝕏 : MeasurableSpace 𝕏} (𝒢 : MeasurableSpace 𝕏)
    (ν : @Measure 𝕏 m𝕏) : Prop :=
  ∃ C : Set 𝕏, MeasurableSet[𝒢] C ∧ ν Cᶜ = 0 ∧
    @MeasurableSpace.CountablyGenerated C (@Subtype.instMeasurableSpace 𝕏 (· ∈ C) 𝒢)

/-- Unfolding formula for `IsCountablyGeneratedUnder`. -/
lemma isCountablyGeneratedUnder_def {𝕏 : Type*} {m𝕏 : MeasurableSpace 𝕏} (𝒢 : MeasurableSpace 𝕏)
    (ν : @Measure 𝕏 m𝕏) :
    IsCountablyGeneratedUnder 𝒢 ν =
      ∃ C : Set 𝕏, MeasurableSet[𝒢] C ∧ ν Cᶜ = 0 ∧
        @MeasurableSpace.CountablyGenerated C (@Subtype.instMeasurableSpace 𝕏 (· ∈ C) 𝒢) := by
  rfl

/-- Characterization of `IsCountablyGeneratedUnder`. -/
@[grind =]
lemma isCountablyGeneratedUnder_iff {𝕏 : Type*} {m𝕏 : MeasurableSpace 𝕏} {𝒢 : MeasurableSpace 𝕏}
    {ν : @Measure 𝕏 m𝕏} :
    IsCountablyGeneratedUnder 𝒢 ν ↔
      ∃ C : Set 𝕏, MeasurableSet[𝒢] C ∧ ν Cᶜ = 0 ∧
        @MeasurableSpace.CountablyGenerated C (@Subtype.instMeasurableSpace 𝕏 (· ∈ C) 𝒢) := by
  rfl

/-- Any countably generated $\sigma$-algebra $\mathcal{G}$ on $\mathbb{X}$ is countably generated
under every measure $\nu$ on $\mathbb{X}$, witnessed by $C = \mathbb{X}$. -/
theorem IsCountablyGeneratedUnder.of_countablyGenerated {𝕏 : Type*} {m𝕏 : MeasurableSpace 𝕏}
    (𝒢 : MeasurableSpace 𝕏) (ν : @Measure 𝕏 m𝕏)
    (hcg : @MeasurableSpace.CountablyGenerated 𝕏 𝒢) :
    IsCountablyGeneratedUnder 𝒢 ν :=
  ⟨Set.univ, @MeasurableSet.univ 𝕏 𝒢, by simp,
    @MeasurableSpace.CountablyGenerated.comap _ 𝕏 𝒢 hcg Subtype.val⟩

/-- Auxiliary countably generated $\sigma$-algebra generated by the rational sublevel sets
$\{x \mid (K(x))_{\mathbb{R}}(B) < q\}$ as $B$ ranges over the countable algebra generated by
`insert Set.univ (countableGeneratingSet 𝕏)` and $q \in \mathbb{Q}$. -/
@[instance_reducible]
private def kernelGenSigma {𝕏 : Type*} [m𝕏 : MeasurableSpace 𝕏] [CountablyGenerated 𝕏]
    (K : 𝕏 → Measure 𝕏) : MeasurableSpace 𝕏 :=
  MeasurableSpace.generateFrom
    (Set.range fun p : generateSetAlgebra (insert Set.univ (countableGeneratingSet 𝕏)) × ℚ ↦
      {x : 𝕏 | (K x).real p.1.1 < (p.2 : ℝ)})

private lemma measurableSet_genAlg {𝕏 : Type*} [m𝕏 : MeasurableSpace 𝕏] [CountablyGenerated 𝕏]
    (B : generateSetAlgebra (insert Set.univ (countableGeneratingSet 𝕏))) :
    MeasurableSet B.1 := by
  have hle : MeasurableSpace.generateFrom
      (generateSetAlgebra (insert Set.univ (countableGeneratingSet 𝕏))) ≤ m𝕏 := by
    rw [generateFrom_generateSetAlgebra_eq]
    refine MeasurableSpace.generateFrom_le ?_
    rintro A (rfl | hA)
    · exact MeasurableSet.univ
    · exact measurableSet_countableGeneratingSet hA
  exact hle B.1 (MeasurableSpace.measurableSet_generateFrom B.2)

private lemma countablyGenerated_kernelGenSigma {𝕏 : Type*} [MeasurableSpace 𝕏]
    [CountablyGenerated 𝕏] (K : 𝕏 → Measure 𝕏) :
    @MeasurableSpace.CountablyGenerated 𝕏 (kernelGenSigma K) := by
  have : Countable (generateSetAlgebra (insert Set.univ (countableGeneratingSet 𝕏))) :=
    (countable_generateSetAlgebra (countable_countableGeneratingSet.insert Set.univ)).to_subtype
  exact @MeasurableSpace.CountablyGenerated.mk 𝕏 (kernelGenSigma K)
    ⟨_, Set.countable_range _, rfl⟩

private lemma kernelGenSigma_le {𝕏 : Type*} {𝒢 : MeasurableSpace 𝕏} [m𝕏 : MeasurableSpace 𝕏]
    [CountablyGenerated 𝕏] {K : 𝕏 → Measure 𝕏}
    (hK : ∀ B : Set 𝕏, MeasurableSet B → Measurable[𝒢] (fun x ↦ K x B)) :
    kernelGenSigma K ≤ 𝒢 := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨⟨B, q⟩, rfl⟩
  exact (ENNReal.measurable_toReal.comp (hK B.1 (measurableSet_genAlg B))) measurableSet_Iio

private lemma measurable_tsum_ennreal_aux {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : Measurable fun x ↦ ∑' i, f i x :=
  Measurable.tsum hf

private lemma measurable_kernelGenSigma_real_coe {𝕏 : Type*} [m𝕏 : MeasurableSpace 𝕏]
    [CountablyGenerated 𝕏] {K : 𝕏 → Measure 𝕏} (hprob : ∀ x, IsProbabilityMeasure (K x))
    {D : Set 𝕏} (hD : MeasurableSet D) :
    Measurable[kernelGenSigma K] (fun x ↦ (K x).real D) := by
  let C₁ : Set (Set 𝕏) := insert Set.univ (countableGeneratingSet 𝕏)
  let 𝒜 : Set (Set 𝕏) := generateSetAlgebra C₁
  have hC₁_gen : MeasurableSpace.generateFrom C₁ = m𝕏 := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
    · rintro A (rfl | hA)
      · exact MeasurableSet.univ
      · exact measurableSet_countableGeneratingSet hA
    · calc m𝕏 = MeasurableSpace.generateFrom (countableGeneratingSet 𝕏) :=
          (generateFrom_countableGeneratingSet (α := 𝕏)).symm
        _ ≤ MeasurableSpace.generateFrom C₁ :=
          MeasurableSpace.generateFrom_mono (Set.subset_insert Set.univ _)
  have hgen : m𝕏 = MeasurableSpace.generateFrom 𝒜 := by
    rw [← hC₁_gen, generateFrom_generateSetAlgebra_eq]
  have hpi : IsPiSystem 𝒜 := fun _ h1 _ h2 _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem h1 h2
  refine @MeasurableSpace.induction_on_inter 𝕏 m𝕏
    (fun E _ ↦ Measurable[kernelGenSigma K] (fun x ↦ (K x).real E)) 𝒜 hgen hpi ?_ ?_ ?_ ?_ D hD
  · simp
  · intro B hB
    rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := ℝ),
      Real.borel_eq_generateFrom_Iio_rat, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨S, hS, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hS
    rcases hS with ⟨q, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨(⟨B, hB⟩, q), rfl⟩
  · intro E hEm ih
    have hcompl : (fun x ↦ (K x).real Eᶜ) = fun x ↦ 1 - (K x).real E := by
      ext x
      have := hprob x
      have hsum : (K x).real E + (K x).real Eᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hEm.compl, Set.union_compl_self, probReal_univ]
      linarith
    rw [hcompl]
    exact (@measurable_const ℝ 𝕏 _ (kernelGenSigma K) 1).sub ih
  · intro f hdisj hfm ih
    have hi_coe (i : ℕ) : Measurable[kernelGenSigma K] (fun x ↦ K x (f i)) := by
      have heq : (fun x ↦ K x (f i)) = fun x ↦ ENNReal.ofReal ((K x).real (f i)) := by
        ext x
        have := hprob x
        exact (ENNReal.ofReal_toReal (measure_ne_top (K x) (f i))).symm
      rw [heq]
      exact ENNReal.measurable_ofReal.comp (ih i)
    have hunion : (fun x ↦ K x (⋃ i, f i)) = fun x ↦ ∑' i, K x (f i) :=
      funext fun x ↦ measure_iUnion hdisj hfm
    have hm_union : Measurable[kernelGenSigma K] (fun x ↦ K x (⋃ i, f i)) := by
      rw [hunion]
      exact @measurable_tsum_ennreal_aux 𝕏 (kernelGenSigma K) _ hi_coe
    exact ENNReal.measurable_toReal.comp hm_union

private lemma measurable_kernelGenSigma_coe {𝕏 : Type*} [m𝕏 : MeasurableSpace 𝕏]
    [CountablyGenerated 𝕏] {K : 𝕏 → Measure 𝕏} (hprob : ∀ x, IsProbabilityMeasure (K x))
    {D : Set 𝕏} (hD : MeasurableSet D) :
    Measurable[kernelGenSigma K] (fun x ↦ K x D) := by
  have heq : (fun x ↦ K x D) = fun x ↦ ENNReal.ofReal ((K x).real D) := by
    ext x
    have := hprob x
    exact (ENNReal.ofReal_toReal (measure_ne_top (K x) D)).symm
  rw [heq]
  exact ENNReal.measurable_ofReal.comp (measurable_kernelGenSigma_real_coe hprob hD)

private lemma ae_kernel_eq_dirac_of_isRegularCondDist {𝕏 : Type*} {𝒢 : MeasurableSpace 𝕏}
    [m𝕏 : MeasurableSpace 𝕏] {ν : Measure 𝕏} [IsProbabilityMeasure ν] (h𝒢 : 𝒢 ≤ m𝕏)
    {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏} (hκ : ProbabilityTheory.IsRegularCondDist 𝒢 id κ ν)
    {E : Set 𝕏} (hE : MeasurableSet[𝒢] E) :
    MeasurableSet[𝒢] {x : 𝕏 | κ x E = Measure.dirac x E} ∧
      ∀ᵐ x ∂ν, κ x E = Measure.dirac x E := by
  have hEm : MeasurableSet E := h𝒢 E hE
  have hκ_prob : ∀ x, IsProbabilityMeasure (κ x) :=
    fun x ↦ @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ hκ.1 x
  have hdir_eq : ∀ x : 𝕏, Measure.dirac x E = E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
    fun x ↦ Measure.dirac_apply' x hEm
  have hm_set : MeasurableSet[𝒢] {x : 𝕏 | κ x E = Measure.dirac x E} := by
    simp_rw [hdir_eq]
    have hm_ind : Measurable[𝒢] (E.indicator fun _ : 𝕏 ↦ (1 : ℝ≥0∞)) :=
      (measurable_const : Measurable[𝒢] fun _ : 𝕏 ↦ (1 : ℝ≥0∞)).indicator hE
    exact @measurableSet_eq_fun 𝕏 ℝ≥0∞ 𝒢 _ _ _ _
      (@Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ E hEm) hm_ind
  refine ⟨hm_set, ?_⟩
  have hsm_1 : StronglyMeasurable[𝒢] (fun _ : 𝕏 ↦ (1 : ℝ)) := stronglyMeasurable_const
  have hce : ν[E.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] = E.indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable h𝒢 (hsm_1.indicator hE)
      ((integrable_const (1 : ℝ)).indicator hEm)
  filter_upwards [hκ.2 E hEm] with x hx
  change (κ x).real E = (ν[E.indicator (fun _ ↦ (1 : ℝ)) | 𝒢]) x at hx
  rw [hce] at hx
  have hdir_real : (Measure.dirac x).real E = E.indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [measureReal_def, Measure.dirac_apply' x hEm]
    by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, Pi.one_apply, ENNReal.toReal_one]
    · rw [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hxE, ENNReal.toReal_zero]
  have := hκ_prob x
  rwa [← hdir_real, measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top (κ x) E) (measure_ne_top _ E)] at hx

/-- **Berti–Rigo / Blackwell–Dubins properness characterization**: on a standard Borel space
$(\mathbb{X}, \mathcal{X})$ with a probability measure $\nu$, a sub-$\sigma$-algebra
$\mathcal{G} \le \mathcal{X}$, and a regular conditional distribution $\kappa$ of $\mathrm{id}$
given $\mathcal{G}$ under $\nu$, $\mathcal{G}$ is countably generated under $\nu$ if and only if
there exists a $\mathcal{G}$-measurable $\nu$-conull set $F \subseteq \mathbb{X}$ on which $\kappa$
is proper: $\kappa(x)(A) = \delta_x(A)$ for all $x \in F$ and all $A \in \mathcal{G}$. -/
theorem isCountablyGeneratedUnder_iff_exists_proper_mem {𝕏 : Type*} {𝒢 : MeasurableSpace 𝕏}
    [m𝕏 : MeasurableSpace 𝕏] [StandardBorelSpace 𝕏] {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : ProbabilityTheory.IsRegularCondDist 𝒢 id κ ν) :
    IsCountablyGeneratedUnder 𝒢 ν ↔
      ∃ F : Set 𝕏, MeasurableSet[𝒢] F ∧ ν Fᶜ = 0 ∧
        ∀ x ∈ F, ∀ A : Set 𝕏, MeasurableSet[𝒢] A → κ x A = Measure.dirac x A := by
  have hκ_prob : ∀ x, IsProbabilityMeasure (κ x) :=
    fun x ↦ @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ hκ.1 x
  constructor
  · rintro ⟨C, hC_𝒢, hνC, hcg_C⟩
    let mC : MeasurableSpace C := @Subtype.instMeasurableSpace 𝕏 (· ∈ C) 𝒢
    let b₀ : Set (Set C) := @MeasurableSpace.countableGeneratingSet C mC hcg_C
    let 𝒜C : Set (Set C) := generateSetAlgebra b₀
    have : Countable 𝒜C :=
      (countable_generateSetAlgebra (@countable_countableGeneratingSet C mC hcg_C)).to_subtype
    have hgenC : mC = MeasurableSpace.generateFrom 𝒜C := by
      rw [generateFrom_generateSetAlgebra_eq, @generateFrom_countableGeneratingSet C mC hcg_C]
    have hpiC : IsPiSystem 𝒜C := fun _ h1 _ h2 _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem h1 h2
    have himg_𝒢 : ∀ S : Set C, MeasurableSet[mC] S → MeasurableSet[𝒢] (Subtype.val '' S) := by
      intro S hS
      obtain ⟨E, hE, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
      have heq : (Subtype.val : C → 𝕏) '' (Subtype.val ⁻¹' E) = E ∩ C := by
        ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
        exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨hyz ▸ hy, hyz ▸ y.2⟩, fun ⟨hzE, hzC⟩ ↦ ⟨⟨z, hzC⟩, hzE, rfl⟩⟩
      rw [heq]
      exact @MeasurableSet.inter 𝕏 𝒢 E C hE hC_𝒢
    have hS_meas : ∀ S : 𝒜C, MeasurableSet[mC] S.1 := fun S ↦ by
      rw [hgenC]; exact MeasurableSpace.measurableSet_generateFrom S.2
    have hC_ae := ae_kernel_eq_dirac_of_isRegularCondDist h𝒢 hκ hC_𝒢
    have hS_ae : ∀ S : 𝒜C,
        MeasurableSet[𝒢] {x : 𝕏 | κ x (Subtype.val '' S.1) = Measure.dirac x (Subtype.val '' S.1)} ∧
          ∀ᵐ x ∂ν, κ x (Subtype.val '' S.1) = Measure.dirac x (Subtype.val '' S.1) :=
      fun S ↦ ae_kernel_eq_dirac_of_isRegularCondDist h𝒢 hκ (himg_𝒢 S.1 (hS_meas S))
    let F : Set 𝕏 := C ∩ {x : 𝕏 | κ x C = Measure.dirac x C} ∩
      ⋂ S : 𝒜C, {x : 𝕏 | κ x (Subtype.val '' S.1) = Measure.dirac x (Subtype.val '' S.1)}
    have hF_𝒢 : MeasurableSet[𝒢] F :=
      @MeasurableSet.inter 𝕏 𝒢 _ _ (@MeasurableSet.inter 𝕏 𝒢 _ _ hC_𝒢 hC_ae.1)
        (@MeasurableSet.iInter 𝕏 𝒜C 𝒢 _ _ fun S ↦ (hS_ae S).1)
    have hνF : ν Fᶜ = 0 := by
      have hae_F : ∀ᵐ x ∂ν, x ∈ F := by
        filter_upwards [mem_ae_iff.mpr hνC, hC_ae.2, ae_all_iff.mpr fun S ↦ (hS_ae S).2]
          with x hxC hxC_eq hxS
        exact ⟨⟨hxC, hxC_eq⟩, Set.mem_iInter.mpr hxS⟩
      exact ae_iff.mp hae_F
    refine ⟨F, hF_𝒢, hνF, fun x hxF A hA ↦ ?_⟩
    have hxC : x ∈ C := hxF.1.1
    have hxC_eq : κ x C = Measure.dirac x C := hxF.1.2
    have hxS_eq : ∀ S : 𝒜C,
        κ x (Subtype.val '' S.1) = Measure.dirac x (Subtype.val '' S.1) :=
      Set.mem_iInter.mp hxF.2
    have := hκ_prob x
    have hCm : MeasurableSet C := h𝒢 C hC_𝒢
    have hκ_Cc : κ x Cᶜ = 0 :=
      (prob_compl_eq_zero_iff hCm).mpr (hxC_eq.trans (Measure.dirac_apply_of_mem hxC))
    have hdir_Cc : Measure.dirac x Cᶜ = 0 := by
      rw [Measure.dirac_apply' x hCm.compl]; simp [hxC]
    have htrace : ∀ S : Set C, MeasurableSet[mC] S →
        κ x (Subtype.val '' S) = Measure.dirac x (Subtype.val '' S) := by
      refine @MeasurableSpace.induction_on_inter C mC
        (fun S _ ↦ κ x (Subtype.val '' S) = Measure.dirac x (Subtype.val '' S))
        𝒜C hgenC hpiC ?_ ?_ ?_ ?_
      · simp
      · intro S hS
        exact hxS_eq ⟨S, hS⟩
      · intro S hSm ih
        have himg_c : (Subtype.val : C → 𝕏) '' Sᶜ = C \ (Subtype.val '' S) := by
          ext z; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff]
          exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨hyz ▸ y.2, fun ⟨y', hy', hy'z⟩ ↦
            hy (Subtype.ext (hy'z.trans hyz.symm) ▸ hy')⟩,
            fun ⟨hzC, hnot⟩ ↦ ⟨⟨z, hzC⟩, fun hzS ↦ hnot ⟨⟨z, hzC⟩, hzS, rfl⟩, rfl⟩⟩
        have hsub : Subtype.val '' S ⊆ C := Set.image_subset_iff.mpr fun y _ ↦ y.2
        have hSm_m𝕏 : MeasurableSet (Subtype.val '' S) := h𝒢 _ (himg_𝒢 S hSm)
        rw [himg_c, measure_sdiff hsub hSm_m𝕏.nullMeasurableSet (measure_ne_top _ _),
          measure_sdiff hsub hSm_m𝕏.nullMeasurableSet (measure_ne_top _ _), hxC_eq, ih]
      · intro f hdisj hfm ih
        have hdisj_img : Pairwise (Disjoint on fun i ↦ (Subtype.val : C → 𝕏) '' f i) :=
          fun i j hij ↦ Set.disjoint_left.mpr fun z ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
            Set.disjoint_left.mp (hdisj hij) hy₁ (Subtype.val_injective (h₂.trans h₁.symm) ▸ hy₂)
        have hfm_m𝕏 : ∀ i, MeasurableSet (Subtype.val '' f i) :=
          fun i ↦ h𝒢 _ (himg_𝒢 (f i) (hfm i))
        rw [Set.image_iUnion, measure_iUnion hdisj_img hfm_m𝕏,
          measure_iUnion hdisj_img hfm_m𝕏]
        exact tsum_congr ih
    have hAC_eq : κ x (A ∩ C) = Measure.dirac x (A ∩ C) := by
      have himg_pre : (Subtype.val : C → 𝕏) '' (Subtype.val ⁻¹' A) = A ∩ C := by
        ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
        exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨hyz ▸ hy, hyz ▸ y.2⟩, fun ⟨hzA, hzC⟩ ↦ ⟨⟨z, hzC⟩, hzA, rfl⟩⟩
      rw [← himg_pre]
      exact htrace (Subtype.val ⁻¹' A) (MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, rfl⟩)
    have hAm : MeasurableSet A := h𝒢 A hA
    have hsplit : A = (A ∩ C) ∪ (A ∩ Cᶜ) := (Set.inter_union_compl A C).symm
    have hdisj_AC : Disjoint (A ∩ C) (A ∩ Cᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [hsplit, measure_union hdisj_AC (hAm.inter hCm.compl),
      measure_union hdisj_AC (hAm.inter hCm.compl),
      measure_mono_null Set.inter_subset_right hκ_Cc,
      measure_mono_null Set.inter_subset_right hdir_Cc, add_zero, add_zero, hAC_eq]
  · rintro ⟨F, hF_𝒢, hνF, hprop⟩
    have h𝒢₀_le : kernelGenSigma (fun x ↦ κ x) ≤ 𝒢 :=
      kernelGenSigma_le fun B hB ↦ @Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ B hB
    have hcg₀ : @MeasurableSpace.CountablyGenerated 𝕏 (kernelGenSigma (fun x ↦ κ x)) :=
      countablyGenerated_kernelGenSigma (fun x ↦ κ x)
    refine ⟨F, hF_𝒢, hνF, ?_⟩
    have htrace_eq : @Subtype.instMeasurableSpace 𝕏 (· ∈ F) 𝒢 =
        @Subtype.instMeasurableSpace 𝕏 (· ∈ F) (kernelGenSigma (fun x ↦ κ x)) := by
      refine le_antisymm ?_ (MeasurableSpace.comap_mono h𝒢₀_le)
      intro S hS
      obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
      have hAm : MeasurableSet A := h𝒢 A hA
      let A₀ : Set 𝕏 := {x : 𝕏 | κ x A = 1}
      have hA₀_𝒢₀ : MeasurableSet[kernelGenSigma (fun x ↦ κ x)] A₀ :=
        (measurable_kernelGenSigma_coe hκ_prob hAm) (measurableSet_singleton 1)
      refine MeasurableSpace.measurableSet_comap.mpr ⟨A₀, hA₀_𝒢₀, ?_⟩
      ext y
      simp only [Set.mem_preimage, A₀, Set.mem_ofPred_eq]
      rw [hprop y.1 y.2 A hA, Measure.dirac_apply' y.1 hAm]
      by_cases hy : y.1 ∈ A <;> simp [hy]
    rw [htrace_eq]
    exact @MeasurableSpace.CountablyGenerated.comap F 𝕏 (kernelGenSigma (fun x ↦ κ x))
      hcg₀ Subtype.val

private lemma isRegularCondDist_of_ae_indicator_eq {𝕏 : Type*} {𝒢 : MeasurableSpace 𝕏}
    [m𝕏 : MeasurableSpace 𝕏] {ν : Measure 𝕏} [IsProbabilityMeasure ν] (h𝒢 : 𝒢 ≤ m𝕏)
    {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏} (hκ_mk : @IsMarkovKernel 𝕏 𝕏 𝒢 m𝕏 κ)
    (h : ∀ B : Set 𝕏, MeasurableSet B → ∃ E : Set 𝕏, MeasurableSet[𝒢] E ∧
      (∀ x, (κ x).real B = E.indicator (fun _ ↦ (1 : ℝ)) x) ∧
      E.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[ν] B.indicator (fun _ ↦ (1 : ℝ))) :
    ProbabilityTheory.IsRegularCondDist 𝒢 id κ ν := by
  refine ⟨hκ_mk, fun B hB ↦ ?_⟩
  obtain ⟨E, hE_𝒢, hκ_eq, hE_ae⟩ := h B hB
  have hEm : MeasurableSet E := h𝒢 E hE_𝒢
  have hsm_1 : StronglyMeasurable[𝒢] (fun _ : 𝕏 ↦ (1 : ℝ)) := stronglyMeasurable_const
  have hce_E : ν[E.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] = E.indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable h𝒢 (hsm_1.indicator hE_𝒢)
      ((integrable_const (1 : ℝ)).indicator hEm)
  have hce_congr : ν[E.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[ν]
      ν[B.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] :=
    condExp_congr_ae hE_ae
  filter_upwards [hce_congr] with x hx
  change (κ x).real B = (ν[B.indicator (fun _ ↦ (1 : ℝ)) | 𝒢]) x
  rw [← hx, hce_E, hκ_eq x]

@[instance_reducible]
private def countableSymmDiffSigma : MeasurableSpace (ℝ × Bool) where
  MeasurableSet' S := MeasurableSet[Prod.instMeasurableSpace] S ∧
    (symmDiff {t : ℝ | (t, false) ∈ S} {t : ℝ | (t, true) ∈ S}).Countable
  measurableSet_empty := ⟨MeasurableSet.empty, by simp⟩
  measurableSet_compl S hS := ⟨hS.1.compl, by
    have hsd : symmDiff {t : ℝ | (t, false) ∈ Sᶜ} {t : ℝ | (t, true) ∈ Sᶜ} =
        symmDiff {t : ℝ | (t, false) ∈ S} {t : ℝ | (t, true) ∈ S} := by
      ext t; simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff,
        Set.mem_ofPred_eq, Set.mem_compl_iff]; tauto
    rw [hsd]; exact hS.2⟩
  measurableSet_iUnion f hf :=
    ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, by
      refine (Set.countable_iUnion fun n ↦ (hf n).2).mono fun t ht ↦ ?_
      simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_iUnion] at ht ⊢
      rcases ht with ⟨⟨n, hn⟩, hnot⟩ | ⟨⟨n, hn⟩, hnot⟩
      · exact ⟨n, Or.inl ⟨hn, fun ht' ↦ hnot ⟨n, ht'⟩⟩⟩
      · exact ⟨n, Or.inr ⟨hn, fun ht' ↦ hnot ⟨n, ht'⟩⟩⟩⟩

/-- Sharpness of $\mathcal{G}$-measurability in `isCountablyGeneratedUnder_iff_exists_proper_mem`:
on the standard Borel space $\mathbb{X} = \mathbb{R} \times \mathrm{Bool}$, there exist a
probability measure $\nu$, a sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{X}$, a regular
conditional distribution $\kappa$ of $\mathrm{id}$ given $\mathcal{G}$ under $\nu$, and a Borel
set $F \in \mathcal{X}$ with $\nu(F^{\mathrm{c}}) = 0$ on which $\kappa$ is proper
($\kappa(z)(A) = \delta_z(A)$ for all $z \in F$ and $A \in \mathcal{G}$), yet $\mathcal{G}$ is not
countably generated under $\nu$. -/
theorem exists_proper_measurable_not_isCountablyGeneratedUnder :
    ∃ (ν : Measure (ℝ × Bool)) (𝒢 : MeasurableSpace (ℝ × Bool))
      (_ : 𝒢 ≤ Prod.instMeasurableSpace)
      (κ : Kernel[𝒢, Prod.instMeasurableSpace] (ℝ × Bool) (ℝ × Bool))
      (F : Set (ℝ × Bool)),
      IsProbabilityMeasure ν ∧
      ProbabilityTheory.IsRegularCondDist (mΩ := Prod.instMeasurableSpace)
        (mS := Prod.instMeasurableSpace) 𝒢 id κ ν ∧
      MeasurableSet[Prod.instMeasurableSpace] F ∧
      ν Fᶜ = 0 ∧
      (∀ z ∈ F, ∀ A : Set (ℝ × Bool), MeasurableSet[𝒢] A →
        κ z A = @Measure.dirac (ℝ × Bool) Prod.instMeasurableSpace z A) ∧
      ¬ IsCountablyGeneratedUnder 𝒢 ν := by
  let μ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have : NullSingletonClass μ₀ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  let ν : Measure (ℝ × Bool) := μ₀.prod (Measure.dirac false)
  let F : Set (ℝ × Bool) := Set.univ ×ˢ ({false} : Set Bool)
  have hFm : MeasurableSet[Prod.instMeasurableSpace] F :=
    MeasurableSet.univ.prod (measurableSet_singleton false)
  have hFc_eq : Fᶜ = Set.univ ×ˢ ({true} : Set Bool) := by
    ext ⟨t, b⟩
    cases b <;> simp [F]
  have hνFc : ν Fᶜ = 0 := by
    rw [hFc_eq, Measure.prod_prod]
    simp
  let slice (b : Bool) (S : Set (ℝ × Bool)) : Set ℝ := {t : ℝ | (t, b) ∈ S}
  let 𝒢 : MeasurableSpace (ℝ × Bool) := countableSymmDiffSigma
  have h𝒢 : 𝒢 ≤ Prod.instMeasurableSpace := fun _ hS ↦ hS.1
  have hproj_mRB : Measurable[Prod.instMeasurableSpace, Prod.instMeasurableSpace]
      (fun p : ℝ × Bool ↦ (p.1, false)) :=
    (@measurable_fst ℝ Bool _ _).prodMk (@measurable_const Bool (ℝ × Bool) _
      Prod.instMeasurableSpace false)
  have hproj_meas : Measurable[𝒢, Prod.instMeasurableSpace] (fun p : ℝ × Bool ↦ (p.1, false)) := by
    intro B hB
    refine ⟨hproj_mRB hB, ?_⟩
    change (symmDiff {t : ℝ | (t, false) ∈ B} {t : ℝ | (t, false) ∈ B}).Countable
    rw [symmDiff_self]
    exact Set.countable_empty
  let κ : Kernel[𝒢, Prod.instMeasurableSpace] (ℝ × Bool) (ℝ × Bool) :=
    @Kernel.deterministic (ℝ × Bool) (ℝ × Bool) 𝒢 Prod.instMeasurableSpace
      (fun p ↦ (p.1, false)) hproj_meas
  have hκ_mk : @IsMarkovKernel (ℝ × Bool) (ℝ × Bool) 𝒢 Prod.instMeasurableSpace κ :=
    @Kernel.isMarkovKernel_deterministic (ℝ × Bool) (ℝ × Bool) 𝒢 Prod.instMeasurableSpace _
      hproj_meas
  have hrcd : ProbabilityTheory.IsRegularCondDist (mΩ := Prod.instMeasurableSpace)
      (mS := Prod.instMeasurableSpace) 𝒢 id κ ν := by
    refine @isRegularCondDist_of_ae_indicator_eq (ℝ × Bool) 𝒢 Prod.instMeasurableSpace ν
      inferInstance h𝒢 κ hκ_mk fun B hB ↦ ?_
    let EB : Set (ℝ × Bool) := (fun p : ℝ × Bool ↦ (p.1, false)) ⁻¹' B
    refine ⟨EB, hproj_meas hB, fun p ↦ ?_, ?_⟩
    · change (@Measure.dirac (ℝ × Bool) Prod.instMeasurableSpace (p.1, false)).real B =
        EB.indicator (fun _ ↦ (1 : ℝ)) p
      rw [measureReal_def,
        @Measure.dirac_apply' (ℝ × Bool) Prod.instMeasurableSpace B (p.1, false) hB]
      by_cases hpB : (p.1, false) ∈ B
      · have hpEB : p ∈ EB := hpB
        rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hpEB, Pi.one_apply, ENNReal.toReal_one]
      · have hpEB : p ∉ EB := hpB
        rw [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hpEB, ENNReal.toReal_zero]
    · filter_upwards [mem_ae_iff.mpr hνFc] with p hp
      rcases p with ⟨t, b⟩
      have hb : b = false := by simpa [F] using hp
      subst hb
      by_cases htB : (t, false) ∈ B
      · have htEB : (t, false) ∈ EB := htB
        rw [Set.indicator_of_mem htEB, Set.indicator_of_mem htB]
      · have htEB : (t, false) ∉ EB := htB
        rw [Set.indicator_of_notMem htEB, Set.indicator_of_notMem htB]
  have hprop : ∀ z ∈ F, ∀ A : Set (ℝ × Bool), MeasurableSet[𝒢] A →
      κ z A = @Measure.dirac (ℝ × Bool) Prod.instMeasurableSpace z A := by
    rintro ⟨t, b⟩ hz A _
    have hb : b = false := by simpa [F] using hz
    subst hb
    rfl
  refine ⟨ν, 𝒢, h𝒢, κ, F, inferInstance, hrcd, hFm, hνFc, hprop, ?_⟩
  rintro ⟨C, hC_𝒢, hνC, hcg_C⟩
  let mC : MeasurableSpace C := @Subtype.instMeasurableSpace (ℝ × Bool) (· ∈ C) 𝒢
  let gn : ℕ → Set C := @MeasurableSpace.natGeneratingSequence C mC hcg_C
  have hgn_meas : ∀ n, ∃ G : Set (ℝ × Bool), MeasurableSet[𝒢] G ∧ Subtype.val ⁻¹' G = gn n :=
    fun n ↦ MeasurableSpace.measurableSet_comap.mp
      (@measurableSet_natGeneratingSequence C mC hcg_C n)
  choose Gn hGn_𝒢 hGn_pre using hgn_meas
  let N₁ : Set ℝ := (slice false C)ᶜ
  let N₂ : Set ℝ := symmDiff (slice false C) (slice true C)
  let N₃ : Set ℝ := ⋃ n : ℕ, symmDiff (slice false (Gn n)) (slice true (Gn n))
  have hN₁_null : μ₀ N₁ = 0 := by
    have hsub : N₁ ×ˢ ({false} : Set Bool) ⊆ Cᶜ := by
      rintro ⟨t, b⟩ ⟨ht, hb⟩
      rw [Set.mem_singleton_iff] at hb; subst hb
      exact ht
    have hprod0 : ν (N₁ ×ˢ ({false} : Set Bool)) = 0 := measure_mono_null hsub hνC
    simpa [ν, Measure.prod_prod] using hprod0
  have hN₂_null : μ₀ N₂ = 0 := hC_𝒢.2.measure_zero μ₀
  have hN₃_null : μ₀ N₃ = 0 :=
    (Set.countable_iUnion fun n ↦ (hGn_𝒢 n).2).measure_zero μ₀
  have hN_null : μ₀ (N₁ ∪ N₂ ∪ N₃) = 0 :=
    measure_union_null (measure_union_null hN₁_null hN₂_null) hN₃_null
  have hne_compl : (N₁ ∪ N₂ ∪ N₃)ᶜ.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have huniv : N₁ ∪ N₂ ∪ N₃ = Set.univ := compl_empty_iff.mp hemp
    have h1 : μ₀ Set.univ = 0 := huniv ▸ hN_null
    simp at h1
  obtain ⟨t₀, ht₀⟩ := hne_compl
  have ht₀_not : t₀ ∉ N₁ ∧ t₀ ∉ N₂ ∧ t₀ ∉ N₃ := by
    rw [Set.mem_compl_iff, Set.mem_union, Set.mem_union] at ht₀
    tauto
  rcases ht₀_not with ⟨ht₀_N₁, ht₀_N₂, ht₀_N₃⟩
  have ht₀_false : (t₀, false) ∈ C := by
    simpa [N₁, slice] using ht₀_N₁
  have ht₀_true : (t₀, true) ∈ C := by
    by_contra hnot
    exact ht₀_N₂ (Or.inl ⟨ht₀_false, hnot⟩)
  let u₀ : C := ⟨(t₀, false), ht₀_false⟩
  let v₀ : C := ⟨(t₀, true), ht₀_true⟩
  let mEq : MeasurableSpace C :=
    { MeasurableSet' S := u₀ ∈ S ↔ v₀ ∈ S
      measurableSet_empty := Iff.rfl
      measurableSet_compl S hS := not_congr hS
      measurableSet_iUnion f hf := by
        simp only [Set.mem_iUnion]
        exact exists_congr hf }
  have hmC_le : mC ≤ mEq := by
    rw [← @generateFrom_natGeneratingSequence C mC hcg_C]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, rfl⟩
    change u₀ ∈ gn n ↔ v₀ ∈ gn n
    rw [← hGn_pre n]
    simp only [Set.mem_preimage, u₀, v₀]
    have hnot_sd : t₀ ∉ symmDiff (slice false (Gn n)) (slice true (Gn n)) :=
      fun hm ↦ ht₀_N₃ (Set.mem_iUnion.mpr ⟨n, hm⟩)
    simp only [symmDiff_def, slice, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq,
      not_or, not_and, not_not] at hnot_sd
    exact ⟨hnot_sd.1, hnot_sd.2⟩
  let A₀ : Set (ℝ × Bool) := {(t₀, true)}
  have hA₀_𝒢 : MeasurableSet[𝒢] A₀ := by
    refine ⟨@measurableSet_singleton (ℝ × Bool) Prod.instMeasurableSpace _ _, ?_⟩
    have hsd : symmDiff (slice false A₀) (slice true A₀) = {t₀} := by
      ext t
      simp [slice, A₀, symmDiff_def]
    rw [hsd]
    exact Set.countable_singleton t₀
  have hsep : u₀ ∈ (Subtype.val ⁻¹' A₀ : Set C) ↔ v₀ ∈ (Subtype.val ⁻¹' A₀ : Set C) :=
    hmC_le (Subtype.val ⁻¹' A₀) (MeasurableSpace.measurableSet_comap.mpr ⟨A₀, hA₀_𝒢, rfl⟩)
  simp [A₀, u₀, v₀] at hsep

end CountablyGeneratedUnder

/-! ### 2. Regular Conditional Distribution Necessity & Exchangeability Characterization -/

section MainRepresentation

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

@[instance_reducible]
private def eqDiracMeasurableSpace (μ : Measure 𝕏) [IsProbabilityMeasure μ] (x : 𝕏) :
    MeasurableSpace 𝕏 where
  MeasurableSet' A := MeasurableSet A ∧ μ A = Measure.dirac x A
  measurableSet_empty := ⟨.empty, by simp⟩
  measurableSet_compl A hA := ⟨hA.1.compl, by
    rw [prob_compl_eq_one_sub hA.1, prob_compl_eq_one_sub hA.1, hA.2]⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, by
    by_cases hx : ∃ n, x ∈ f n
    · obtain ⟨n₀, hn₀⟩ := hx
      have hdir : Measure.dirac x (⋃ n, f n) = 1 :=
        Measure.dirac_apply_of_mem (Set.mem_iUnion.mpr ⟨n₀, hn₀⟩)
      have h1 : μ (f n₀) = 1 := (hf n₀).2.trans (Measure.dirac_apply_of_mem hn₀)
      rw [hdir]
      exact le_antisymm prob_le_one (h1 ▸ measure_mono (Set.subset_iUnion f n₀))
    · push Not at hx
      have hdir : Measure.dirac x (⋃ n, f n) = 0 := by
        rw [Measure.dirac_apply' x (MeasurableSet.iUnion fun n ↦ (hf n).1)]
        simp [Set.mem_iUnion, hx]
      rw [hdir, measure_iUnion_null_iff]
      intro n
      rw [(hf n).2, Measure.dirac_apply' x (hf n).1]
      simp [hx n]⟩

@[instance_reducible]
private def zeroOneMeasurableSpace (ν : Measure 𝕏) [IsProbabilityMeasure ν] :
    MeasurableSpace 𝕏 where
  MeasurableSet' A := MeasurableSet A ∧ (ν A = 0 ∨ ν A = 1)
  measurableSet_empty := ⟨.empty, Or.inl (by simp)⟩
  measurableSet_compl A hA := ⟨hA.1.compl, by
    rcases hA.2 with h0 | h1
    · exact Or.inr (by rw [prob_compl_eq_one_sub hA.1, h0, tsub_zero])
    · exact Or.inl ((prob_compl_eq_zero_iff hA.1).mpr h1)⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, by
    by_cases h1 : ∃ n, ν (f n) = 1
    · obtain ⟨n₀, hn₀⟩ := h1
      exact Or.inr (le_antisymm prob_le_one (hn₀ ▸ measure_mono (Set.subset_iUnion f n₀)))
    · push Not at h1
      exact Or.inl (measure_iUnion_null_iff.mpr fun n ↦
        (hf n).2.resolve_right (h1 n))⟩

private def mkKernelOfMeasurableCoe {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] (K : α → Measure β)
    (hK : ∀ B : Set β, MeasurableSet B → Measurable (fun x ↦ K x B)) : Kernel α β where
  toFun := K
  measurable' := Measure.measurable_of_measurable_coe K hK

private lemma iid_case_proper_and_isRegularCondDist [CountablyGenerated 𝕏]
    {ν : Measure 𝕏} [IsProbabilityMeasure ν] {K : Kernel 𝕏 𝕏}
    (hKν : ∀ᵐ x ∂ν, K x = ν) (h𝒢₀ : kernelGenSigma (fun x ↦ K x) ≤ m𝕏)
    (hcg₀ : @MeasurableSpace.CountablyGenerated 𝕏 (kernelGenSigma (fun x ↦ K x)))
    {κ : Kernel[kernelGenSigma (fun x ↦ K x), m𝕏] 𝕏 𝕏}
    (hκ_mk : @IsMarkovKernel 𝕏 𝕏 (kernelGenSigma (fun x ↦ K x)) m𝕏 κ)
    (hκ_eq : ∀ x : 𝕏, K x = κ x) :
    ProbabilityTheory.IsRegularCondDist (kernelGenSigma (fun x ↦ K x)) id κ ν ∧
      (∀ᵐ x ∂ν, ∀ A : Set 𝕏,
        MeasurableSet[kernelGenSigma (fun x ↦ K x)] A → κ x A = Measure.dirac x A) := by
  have h𝒢₀_01 : kernelGenSigma (fun x ↦ K x) ≤ zeroOneMeasurableSpace ν := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨B, q⟩, rfl⟩
    let E : Set 𝕏 := {x : 𝕏 | (K x).real B.1 < (q : ℝ)}
    have hEm : MeasurableSet E :=
      (K.measurable_coe (measurableSet_genAlg B)).ennreal_toReal measurableSet_Iio
    refine ⟨hEm, ?_⟩
    by_cases hlt : ν.real B.1 < (q : ℝ)
    · have hae_E : ∀ᵐ x ∂ν, x ∈ E :=
        hKν.mono fun x hx ↦ by dsimp only [E, Set.mem_ofPred_eq]; rwa [hx]
      exact Or.inr ((prob_compl_eq_zero_iff hEm).mp (ae_iff.mp hae_E))
    · have hae_nE : ∀ᵐ x ∂ν, x ∈ Eᶜ :=
        hKν.mono fun x hx ↦ by
          change ¬ (K x).real B.1 < (q : ℝ)
          rwa [hx]
      exact Or.inl (measure_mono_null (fun _ hx ↦ not_not.mpr hx) (ae_iff.mp hae_nE))
  let gn : ℕ → Set 𝕏 := @MeasurableSpace.natGeneratingSequence 𝕏
    (kernelGenSigma (fun x ↦ K x)) hcg₀
  have hgn_ae : ∀ n : ℕ, ∀ᵐ x ∂ν, ν (gn n) = Measure.dirac x (gn n) := fun n ↦ by
    have hgn₀ : MeasurableSet[kernelGenSigma (fun x ↦ K x)] (gn n) :=
      @measurableSet_natGeneratingSequence 𝕏 (kernelGenSigma (fun x ↦ K x)) hcg₀ n
    have hgn_m : MeasurableSet (gn n) := h𝒢₀ _ hgn₀
    rcases (h𝒢₀_01 (gn n) hgn₀).2 with h0 | h1
    · filter_upwards [ae_iff.mpr (show ν {x | ¬ x ∉ gn n} = 0 by simpa using h0)] with x hx
      rw [h0, Measure.dirac_apply' x hgn_m]
      simp [hx]
    · have hc0 : ν (gn n)ᶜ = 0 := (prob_compl_eq_zero_iff hgn_m).mpr h1
      filter_upwards [mem_ae_iff.mpr hc0] with x hx
      rw [h1, Measure.dirac_apply_of_mem hx]
  have hprop : ∀ᵐ x ∂ν, ∀ A : Set 𝕏,
      MeasurableSet[kernelGenSigma (fun x ↦ K x)] A → κ x A = Measure.dirac x A := by
    filter_upwards [hKν, ae_all_iff.mpr hgn_ae] with x hxν hxgn A hA₀
    have hle : kernelGenSigma (fun x ↦ K x) ≤ eqDiracMeasurableSpace ν x := by
      rw [← @generateFrom_natGeneratingSequence 𝕏 (kernelGenSigma (fun x ↦ K x)) hcg₀]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨h𝒢₀ _ (@measurableSet_natGeneratingSequence 𝕏
        (kernelGenSigma (fun x ↦ K x)) hcg₀ n), hxgn n⟩
    rw [← hκ_eq x, hxν]
    exact (hle A hA₀).2
  refine ⟨⟨hκ_mk, fun B hB ↦ ?_⟩, hprop⟩
  have hκB_sm : StronglyMeasurable[kernelGenSigma (fun x ↦ K x)] (fun x ↦ (κ x).real B) :=
    ((@Kernel.measurable_coe 𝕏 𝕏 (kernelGenSigma (fun x ↦ K x)) m𝕏 κ B hB).ennreal_toReal
      ).stronglyMeasurable
  have hκB_int : Integrable (fun x ↦ (κ x).real B) ν :=
    Integrable.of_mem_Icc 0 1 (hκB_sm.mono h𝒢₀).aemeasurable
      (Eventually.of_forall fun x ↦ by
        have := @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏
          (kernelGenSigma (fun x ↦ K x)) m𝕏 κ hκ_mk x
        exact ⟨measureReal_nonneg, measureReal_le_one⟩)
  refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢₀
    ((integrable_const (1 : ℝ)).indicator hB)
    (fun _ _ _ ↦ hκB_int.integrableOn) (fun A hA₀ _ ↦ ?_) hκB_sm.aestronglyMeasurable
  have hA : MeasurableSet A := h𝒢₀ A hA₀
  have hlhs : ∫ x in A, (κ x).real B ∂ν = ν.real A * ν.real B := by
    have hae_const : (fun x : 𝕏 ↦ (κ x).real B) =ᵐ[ν.restrict A] fun _ ↦ ν.real B :=
      ae_restrict_of_ae (hKν.mono fun x hx ↦ by dsimp only; rw [← hκ_eq x, hx])
    rw [integral_congr_ae hae_const, setIntegral_const, smul_eq_mul]
  have hrhs : ∫ x in A, (id ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real (A ∩ B) := by
    rw [Set.preimage_id, ← integral_indicator hA, Set.indicator_indicator,
      integral_indicator (hA.inter hB), setIntegral_const, smul_eq_mul, mul_one]
  rw [hlhs, hrhs]
  rcases (h𝒢₀_01 A hA₀).2 with h0 | h1
  · have hAB0 : ν (A ∩ B) = 0 := measure_mono_null Set.inter_subset_left h0
    simp [measureReal_def, h0, hAB0]
  · have hAc0 : ν Aᶜ = 0 := (prob_compl_eq_zero_iff hA).mpr h1
    have hdisj_AB : Disjoint (A ∩ B) (B ∩ Aᶜ) :=
      Set.disjoint_left.mpr fun _ h1' h2' ↦ h2'.2 h1'.1
    have hB_eq : ν B = ν (A ∩ B) := by
      conv_lhs => rw [show B = (A ∩ B) ∪ (B ∩ Aᶜ) by
        ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto]
      rw [measure_union hdisj_AB (hB.inter hA.compl),
        measure_mono_null Set.inter_subset_right hAc0, add_zero]
    simp [measureReal_def, h1, ← hB_eq]

/-- **Regular conditional distribution necessity and countable generation under $\nu$** (sharpened
form with everywhere kernel agreement and almost-everywhere properness): for any exchangeable
$\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$, there exist a
sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{X}$ countably generated under $\nu$ and a
$(\mathcal{G}, \mathcal{X})$-measurable kernel $\kappa$ with `normalizeKernel R x = κ x` for every
$x \in \mathbb{X}$ such that $\kappa$ is an almost-everywhere proper regular conditional
distribution of $\mathrm{id}$ given $\mathcal{G}$ under $\nu$. -/
theorem IsMVPS.exists_isRegularCondDist_and_isCountablyGeneratedUnder_of_exchangeable
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∃ (𝒢 : MeasurableSpace 𝕏) (_ : 𝒢 ≤ m𝕏) (κ : Kernel[𝒢, m𝕏] 𝕏 𝕏),
      ProbabilityTheory.IsRegularCondDist (mΩ := m𝕏) (mS := m𝕏) 𝒢 id κ ν ∧
      IsCountablyGeneratedUnder 𝒢 ν ∧
      (∀ᵐ x ∂ν, ∀ A : Set 𝕏, MeasurableSet[𝒢] A → κ x A = @Measure.dirac 𝕏 m𝕏 x A) ∧
      (∀ x : 𝕏, @normalizeKernel 𝕏 m𝕏 R x = κ x) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hR : IsReplacementKernel R := h.isReplacementKernel
  have : IsMarkovKernel (normalizeKernel R) := hR.isMarkovKernel_normalizeKernel
  have h𝒢₀ : kernelGenSigma (fun x ↦ normalizeKernel R x) ≤ m𝕏 :=
    kernelGenSigma_le fun B hB ↦ (normalizeKernel R).measurable_coe hB
  have hcg₀ : @MeasurableSpace.CountablyGenerated 𝕏
      (kernelGenSigma (fun x ↦ normalizeKernel R x)) :=
    countablyGenerated_kernelGenSigma (fun x ↦ normalizeKernel R x)
  have hcg_ν : IsCountablyGeneratedUnder (kernelGenSigma (fun x ↦ normalizeKernel R x)) ν :=
    IsCountablyGeneratedUnder.of_countablyGenerated _ ν hcg₀
  let κ : Kernel[kernelGenSigma (fun x ↦ normalizeKernel R x), m𝕏] 𝕏 𝕏 :=
    @mkKernelOfMeasurableCoe 𝕏 𝕏 (kernelGenSigma (fun x ↦ normalizeKernel R x)) m𝕏
      (fun x ↦ normalizeKernel R x) fun B hB ↦
      measurable_kernelGenSigma_coe (fun x ↦ IsMarkovKernel.isProbabilityMeasure x) hB
  have hκ_eq : ∀ x : 𝕏, normalizeKernel R x = κ x := fun _ ↦ rfl
  have hκ_mk : @IsMarkovKernel 𝕏 𝕏 (kernelGenSigma (fun x ↦ normalizeKernel R x)) m𝕏 κ :=
    ⟨fun x ↦ by rw [← hκ_eq x]; infer_instance⟩
  rcases h.isBalancedKernel_or_iIndepFun_of_exchangeable hexch with hbal | hiid
  · rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm_ae⟩
    have h' : IsMVPS P X (θ / m) ν (normalizeKernel R) :=
      h.normalize_of_exchangeable_of_ae_measureReal_univ_eq hexch hm_pos hm_ae
    have hsymm := h'.compProd_symm_of_exchangeable hexch
    obtain ⟨C, _, hνC, hC_fib⟩ := h'.exists_ae_univ_kernel_eq_on_fiber_of_exchangeable hexch
    have hprop_C : ∀ x ∈ C, ∀ A : Set 𝕏,
        MeasurableSet[kernelGenSigma (fun x ↦ normalizeKernel R x)] A →
        κ x A = Measure.dirac x A := by
      intro x hxC
      have hle : kernelGenSigma (fun x ↦ normalizeKernel R x) ≤
          eqDiracMeasurableSpace (normalizeKernel R x) x := by
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨⟨B, q⟩, rfl⟩
        let E : Set 𝕏 := {y : 𝕏 | (normalizeKernel R y).real B.1 < (q : ℝ)}
        have hEm : MeasurableSet E :=
          ((normalizeKernel R).measurable_coe (measurableSet_genAlg B)).ennreal_toReal
            measurableSet_Iio
        refine ⟨hEm, ?_⟩
        by_cases hxE : x ∈ E
        · have hae_mem : ∀ᵐ y ∂(normalizeKernel R x), y ∈ E :=
            (hC_fib x hxC).2.mono fun y hy ↦ by
              dsimp only [E, Set.mem_ofPred_eq] at hxE ⊢
              rwa [hy]
          rw [Measure.dirac_apply_of_mem hxE]
          exact (prob_compl_eq_zero_iff hEm).mp (ae_iff.mp hae_mem)
        · have hae_nmem : ∀ᵐ y ∂(normalizeKernel R x), y ∉ E :=
            (hC_fib x hxC).2.mono fun y hy ↦ by
              dsimp only [E, Set.mem_ofPred_eq] at hxE ⊢
              rwa [hy]
          have h0 : normalizeKernel R x E = 0 := by
            simpa [compl_compl] using ae_iff.mp hae_nmem
          rw [h0, Measure.dirac_apply' x hEm]
          simp [hxE]
      intro A hA
      exact (hle A hA).2
    have hprop : ∀ᵐ x ∂ν, ∀ A : Set 𝕏,
        MeasurableSet[kernelGenSigma (fun x ↦ normalizeKernel R x)] A →
        κ x A = Measure.dirac x A :=
      Filter.Eventually.mono (mem_ae_iff.mpr hνC) hprop_C
    have hrcd : ProbabilityTheory.IsRegularCondDist
        (kernelGenSigma (fun x ↦ normalizeKernel R x)) id κ ν := by
      refine ⟨hκ_mk, fun B hB ↦ ?_⟩
      have hκB_sm : StronglyMeasurable[kernelGenSigma (fun x ↦ normalizeKernel R x)]
          (fun x ↦ (κ x).real B) :=
        ((@Kernel.measurable_coe 𝕏 𝕏 (kernelGenSigma (fun x ↦ normalizeKernel R x))
          m𝕏 κ B hB).ennreal_toReal).stronglyMeasurable
      have hκB_int : Integrable (fun x ↦ (κ x).real B) ν :=
        Integrable.of_mem_Icc 0 1 (hκB_sm.mono h𝒢₀).aemeasurable
          (Eventually.of_forall fun x ↦ by
            have := @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏
              (kernelGenSigma (fun x ↦ normalizeKernel R x)) m𝕏 κ hκ_mk x
            exact ⟨measureReal_nonneg, measureReal_le_one⟩)
      refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢₀
        ((integrable_const (1 : ℝ)).indicator hB)
        (fun _ _ _ ↦ hκB_int.integrableOn) (fun A hA₀ _ ↦ ?_) hκB_sm.aestronglyMeasurable
      have hA : MeasurableSet A := h𝒢₀ A hA₀
      have hswap_prod : (ν ⊗ₘ normalizeKernel R) (A ×ˢ B) =
          (ν ⊗ₘ normalizeKernel R) (B ×ˢ A) := by
        conv_lhs => rw [hsymm]
        rw [Measure.map_apply measurable_swap (hA.prod hB),
          show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A by ext ⟨u, v⟩; simp]
      rw [Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hB hA] at hswap_prod
      have hrhs_lint : ∫⁻ y in B, normalizeKernel R y A ∂ν = ν (A ∩ B) := by
        have hae_ind : (fun y : 𝕏 ↦ normalizeKernel R y A) =ᵐ[ν.restrict B]
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) :=
          ae_restrict_of_ae (hprop.mono fun y hy ↦ (hy A hA₀).trans (Measure.dirac_apply' y hA))
        rw [lintegral_congr_ae hae_ind, lintegral_indicator hA,
          Measure.restrict_restrict hA, setLIntegral_one]
      have hlhs_real : ∫ x in A, (κ x).real B ∂ν =
          (∫⁻ x in A, normalizeKernel R x B ∂ν).toReal := by
        rw [← integral_toReal ((normalizeKernel R).measurable_coe hB).aemeasurable.restrict
          (Eventually.of_forall fun x ↦ measure_lt_top _ _)]
        rfl
      have hrhs_real : ∫ x in A, (id ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real (A ∩ B) := by
        rw [Set.preimage_id, ← integral_indicator hA, Set.indicator_indicator,
          integral_indicator (hA.inter hB), setIntegral_const, smul_eq_mul, mul_one]
      rw [hlhs_real, hswap_prod, hrhs_lint, hrhs_real, measureReal_def]
    exact ⟨_, h𝒢₀, κ, hrcd, hcg_ν, hprop, hκ_eq⟩
  · obtain ⟨hrcd, hprop⟩ := iid_case_proper_and_isRegularCondDist
      (h.iIndepFun_and_identDistrib_iff.mp hiid) h𝒢₀ hcg₀ hκ_mk hκ_eq
    exact ⟨_, h𝒢₀, κ, hrcd, hcg_ν, hprop, hκ_eq⟩

/-- **Regular conditional distribution representation of exchangeable MVPSs**: for any exchangeable
$\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$, there exist a
sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{X}$ countably generated under $\nu$ and a regular
conditional distribution $\kappa$ of $\mathrm{id}$ given $\mathcal{G}$ under $\nu$ such that
`normalizeKernel R x = κ x` for $\nu$-almost every $x \in \mathbb{X}$. -/
theorem IsMVPS.exists_isRegularCondDist_of_exchangeable [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∃ (𝒢 : MeasurableSpace 𝕏) (_ : 𝒢 ≤ m𝕏) (κ : Kernel[𝒢, m𝕏] 𝕏 𝕏),
      ProbabilityTheory.IsRegularCondDist (mΩ := m𝕏) (mS := m𝕏) 𝒢 id κ ν ∧
      IsCountablyGeneratedUnder 𝒢 ν ∧
      ∀ᵐ x ∂ν, @normalizeKernel 𝕏 m𝕏 R x = κ x := by
  obtain ⟨𝒢, h𝒢, κ, hκ, hcg, _, hRκ⟩ :=
    h.exists_isRegularCondDist_and_isCountablyGeneratedUnder_of_exchangeable hexch
  exact ⟨𝒢, h𝒢, κ, hκ, hcg, Eventually.of_forall hRκ⟩

/-- **Two-way characterization of exchangeability for general MVPSs**: an
$\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ is exchangeable if and only
if either $R$ is balanced with respect to $\nu$ and `normalizeKernel R` agrees $\nu$-almost
everywhere with a regular conditional distribution of $\mathrm{id}$ given a sub-$\sigma$-algebra
$\mathcal{G} \le \mathcal{X}$ countably generated under $\nu$, or `normalizeKernel R x = ν` for
$\nu$-almost every $x \in \mathbb{X}$ (the i.i.d. regime). -/
theorem IsMVPS.exchangeable_iff_exists_isRegularCondDist [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) :
    TauCeti.Probability.Exchangeable P X ↔
      (IsBalancedKernel ν R ∧
        ∃ (𝒢 : MeasurableSpace 𝕏) (_ : 𝒢 ≤ m𝕏) (κ : Kernel[𝒢, m𝕏] 𝕏 𝕏),
          ProbabilityTheory.IsRegularCondDist (mΩ := m𝕏) (mS := m𝕏) 𝒢 id κ ν ∧
          IsCountablyGeneratedUnder 𝒢 ν ∧
          ∀ᵐ x ∂ν, @normalizeKernel 𝕏 m𝕏 R x = κ x) ∨
      (∀ᵐ x ∂ν, normalizeKernel R x = ν) := by
  constructor
  · intro hexch
    rcases h.isBalancedKernel_or_iIndepFun_of_exchangeable hexch with hbal | hiid
    · exact Or.inl ⟨hbal, h.exists_isRegularCondDist_of_exchangeable hexch⟩
    · exact Or.inr (h.iIndepFun_and_identDistrib_iff.mp hiid)
  · rintro (⟨hbal, 𝒢, h𝒢, κ, hκ, _, hRκ⟩ | hRν)
    · exact h.exchangeable_of_isBalanced_of_isRegularCondDist (m𝕏 := m𝕏) hbal h𝒢 hκ hRκ
    · have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
      have hiid := h.iIndepFun_and_identDistrib_iff.mpr hRν
      exact (TauCeti.Probability.ConditionallyIID.of_iIndepFun_identDistrib
        hiid.1 fun i ↦ hiid.2 i 0).exchangeable

/-- **Two-way characterization of exchangeability for balanced MVPSs**: a balanced
$\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ is exchangeable if and only
if `normalizeKernel R` agrees $\nu$-almost everywhere with a regular conditional distribution of
$\mathrm{id}$ given a sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{X}$ countably generated under
$\nu$. -/
theorem IsBalancedMVPS.exchangeable_iff_exists_isRegularCondDist [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsBalancedMVPS P X θ ν R) :
    TauCeti.Probability.Exchangeable P X ↔
      ∃ (𝒢 : MeasurableSpace 𝕏) (_ : 𝒢 ≤ m𝕏) (κ : Kernel[𝒢, m𝕏] 𝕏 𝕏),
        ProbabilityTheory.IsRegularCondDist (mΩ := m𝕏) (mS := m𝕏) 𝒢 id κ ν ∧
        IsCountablyGeneratedUnder 𝒢 ν ∧
        ∀ᵐ x ∂ν, @normalizeKernel 𝕏 m𝕏 R x = κ x :=
  ⟨(isBalancedMVPS_iff.mp h).1.exists_isRegularCondDist_of_exchangeable,
    fun ⟨_, h𝒢, _, hκ, _, hRκ⟩ ↦ h.exchangeable_of_isRegularCondDist (m𝕏 := m𝕏) h𝒢 hκ hRκ⟩

end MainRepresentation

section Remark38

variable {Ω 𝕏 : Type*} {𝒢 : MeasurableSpace 𝕏} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

/-- **Countably generated reduction for regular conditional distribution kernels (Remark 3.8)**:
if a balanced $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ has
normalized replacement kernel agreeing $\nu$-almost everywhere with a regular conditional
distribution $\kappa$ of $\mathrm{id}$ given a sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{X}$,
then $(X_n)$ is exchangeable and there exist a sub-$\sigma$-algebra $\mathcal{G}' \le \mathcal{X}$
countably generated under $\nu$ and a regular conditional distribution $\kappa'$ of $\mathrm{id}$
given $\mathcal{G}'$ under $\nu$ such that $\kappa_x = \kappa'_x$ for $\nu$-almost every
$x \in \mathbb{X}$. -/
theorem IsMVPS.exists_isCountablyGeneratedUnder_and_ae_eq_of_isRegularCondDist
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hbal : IsBalancedKernel ν R)
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : ProbabilityTheory.IsRegularCondDist (mΩ := m𝕏) (mS := m𝕏) 𝒢 id κ ν)
    (hRκ : ∀ᵐ x ∂ν, @normalizeKernel 𝕏 m𝕏 R x = κ x) :
    TauCeti.Probability.Exchangeable P X ∧
      ∃ (𝒢' : MeasurableSpace 𝕏) (_ : 𝒢' ≤ m𝕏) (κ' : Kernel[𝒢', m𝕏] 𝕏 𝕏),
        ProbabilityTheory.IsRegularCondDist (mΩ := m𝕏) (mS := m𝕏) 𝒢' id κ' ν ∧
        IsCountablyGeneratedUnder 𝒢' ν ∧
        ∀ᵐ x ∂ν, κ x = κ' x := by
  have hexch := h.exchangeable_of_isBalanced_of_isRegularCondDist (m𝕏 := m𝕏) hbal h𝒢 hκ hRκ
  obtain ⟨𝒢', h𝒢', κ', hκ', hcg', hRκ'⟩ := h.exists_isRegularCondDist_of_exchangeable hexch
  refine ⟨hexch, 𝒢', h𝒢', κ', hκ', hcg', ?_⟩
  filter_upwards [hRκ, hRκ'] with x hx1 hx2
  exact hx1.symm.trans hx2

/-- **Direct (unnormalized) version of Remark 3.8**: if $R_x = \kappa_x$ for $\nu$-almost every
$x \in \mathbb{X}$ where $\kappa$ is a regular conditional distribution of $\nu$ given
$\mathcal{G} \le \mathcal{X}$, then $R$ is automatically balanced with mass $1$, $(X_n)$ is
exchangeable, and there exist $\mathcal{G}' \le \mathcal{X}$ countably generated under $\nu$ and
a regular conditional distribution $\kappa'$ of $\nu$ given $\mathcal{G}'$ with
$\kappa_x = \kappa'_x$ for $\nu$-almost every $x$. -/
theorem IsMVPS.exists_isCountablyGeneratedUnder_and_ae_eq_of_eq_isRegularCondDist
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : ProbabilityTheory.IsRegularCondDist (mΩ := m𝕏) (mS := m𝕏) 𝒢 id κ ν)
    (hRκ : ∀ᵐ x ∂ν, R x = κ x) :
    TauCeti.Probability.Exchangeable P X ∧
      ∃ (𝒢' : MeasurableSpace 𝕏) (_ : 𝒢' ≤ m𝕏) (κ' : Kernel[𝒢', m𝕏] 𝕏 𝕏),
        ProbabilityTheory.IsRegularCondDist (mΩ := m𝕏) (mS := m𝕏) 𝒢' id κ' ν ∧
        IsCountablyGeneratedUnder 𝒢' ν ∧
        ∀ᵐ x ∂ν, κ x = κ' x := by
  have : IsMarkovKernel κ := hκ.1
  have hbal : IsBalancedKernel ν R := isBalancedKernel_iff.mpr ⟨1, one_pos, by
    filter_upwards [hRκ] with x hx
    rw [hx, measureReal_def, measure_univ, ENNReal.toReal_one]⟩
  have hnorm : ∀ᵐ x ∂ν, @normalizeKernel 𝕏 m𝕏 R x = κ x := by
    filter_upwards [hRκ] with x hx
    refine Measure.ext fun s _ ↦ ?_
    rw [normalizeKernel_apply', hx, measure_univ, inv_one, one_mul]
  exact h.exists_isCountablyGeneratedUnder_and_ae_eq_of_isRegularCondDist hbal h𝒢 hκ hnorm

end Remark38

/-! ### 3. Predictive Total-Variation Convergence, Stick-Breaking Prior Laws & Counterexample -/

section LimitAndStickBreaking

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

/-- **Universal almost-sure total-variation predictive convergence for exchangeable MVPSs**:
for every exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$
(without assuming balance) and every directing random probability measure $\tilde{P}$
(`ConditionallyIIDWith P X P_tilde`), the predictive transition distributions converge almost surely
in total variation (`tvSupDist`) to $\tilde{P}$. -/
theorem IsMVPS.ae_tendsto_tvSupDist_mvpsPredictiveKernel_of_exchangeable [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ tvSupDist (mvpsPredictiveKernel θ ν R n (prefixTuple X n ω))
      (P_tilde ω : Measure 𝕏)) atTop (nhds 0) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  rcases h.isBalancedKernel_or_iIndepFun_of_exchangeable hexch with hbal | hiid
  · obtain ⟨𝒢, h𝒢, κ, hκ, _, hprop, hRκ⟩ :=
      h.exists_isRegularCondDist_and_isCountablyGeneratedUnder_of_exchangeable hexch
    exact h.ae_tendsto_tvSupDist_mvpsPredictiveKernel (m𝕏 := m𝕏) hbal h𝒢 hκ hprop
      (Eventually.of_forall hRκ) hdir
  · have hRν : ∀ᵐ x ∂ν, normalizeKernel R x = ν := h.iIndepFun_and_identDistrib_iff.mp hiid
    have hmarg : ∀ i : ℕ, P.map (X i) = ν := h.map_coord_eq_of_exchangeable hexch
    have hae_coord : ∀ᵐ ω ∂P, ∀ i : ℕ, normalizeKernel R (X i ω) = ν :=
      ae_all_iff.mpr fun i ↦ ae_of_ae_map (h.measurable_coord i).aemeasurable (by rwa [hmarg i])
    let ν_prob : ProbabilityMeasure 𝕏 := ⟨ν, inferInstance⟩
    have hdir_const : TauCeti.Probability.ConditionallyIIDWith P X (fun _ ↦ ν_prob) :=
      TauCeti.Probability.conditionallyIIDWith_const_iff_iIndepFun_and_map_eq.mpr
        ⟨fun i ↦ (h.measurable_coord i).aemeasurable, hiid.1, hmarg⟩
    have hae_dir : P_tilde =ᵐ[P] fun _ ↦ ν_prob :=
      TauCeti.Probability.conditionallyIID_ae_unique hdir hdir_const
    filter_upwards [hae_coord, hae_dir] with ω hω_norm hω_dir
    have hpred_eq : ∀ n : ℕ, mvpsPredictiveKernel θ ν R n (prefixTuple X n ω) = ν := fun n ↦ by
      ext B _
      have hsum : (∑ i : Fin n, R (X i.1 ω) B) =
          (∑ i : Fin n, R (X i.1 ω) Set.univ) * ν B := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := congrArg (fun μ : Measure 𝕏 ↦ μ B)
          (h.isReplacementKernel.smul_normalizeKernel (X i.1 ω))
        simpa [hω_norm i.1] using hi.symm
      have hne0 : ENNReal.ofReal θ + ∑ i : Fin n, R (X i.1 ω) Set.univ ≠ 0 := by
        simpa [mvpsUrnMeasure_apply, measure_univ, prefixTuple_apply] using
          mvpsUrnMeasure_univ_ne_zero h.theta_pos ν R (prefixTuple X n ω)
      have hne_top : ENNReal.ofReal θ + ∑ i : Fin n, R (X i.1 ω) Set.univ ≠ ∞ := by
        simpa [mvpsUrnMeasure_apply, measure_univ, prefixTuple_apply] using
          mvpsUrnMeasure_univ_ne_top θ ν h.isReplacementKernel.isFiniteMeasure (prefixTuple X n ω)
      simp only [mvpsPredictiveKernel_apply, prefixTuple_apply, measure_univ, mul_one, hsum]
      rw [← add_mul, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hne_top, one_mul]
    have hP_eq : (P_tilde ω : Measure 𝕏) = ν := congrArg Subtype.val hω_dir
    simp_rw [hpred_eq, hP_eq, tvSupDist_self]
    exact tendsto_const_nhds

/-- **Universal almost-sure `MeasureTheory.tvDist` predictive convergence for exchangeable MVPSs**:
for every exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ and
every directing random probability measure $\tilde{P}$, `MeasureTheory.tvDist` between the
predictive transition distributions and $\tilde{P}$ converges almost surely to $0$. -/
theorem IsMVPS.ae_tendsto_tvDist_mvpsPredictiveKernel_of_exchangeable [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ MeasureTheory.tvDist (mvpsPredictiveKernel θ ν R n (prefixTuple X n ω))
        (P_tilde ω : Measure 𝕏)) atTop (nhds 0) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : ∀ n, IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
    h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν
  filter_upwards [h.ae_tendsto_tvSupDist_mvpsPredictiveKernel_of_exchangeable hexch hdir] with ω hω
  have heq : (fun n ↦ MeasureTheory.tvDist (mvpsPredictiveKernel θ ν R n (prefixTuple X n ω))
      (P_tilde ω : Measure 𝕏)) =
      fun n ↦ 2 * tvSupDist (mvpsPredictiveKernel θ ν R n (prefixTuple X n ω))
        (P_tilde ω : Measure 𝕏) := by
    ext n
    rw [tvSupDist_eq_half_tvDist_of_isProbabilityMeasure]
    ring
  rw [heq]
  simpa using hω.const_mul 2

/-- **Normalized stick-breaking law for the directing random measure of a balanced exchangeable
MVPS**: for any exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$
with $\nu$-almost-everywhere total replacement mass $m > 0$ and any directing random probability
measure $\tilde{P}$, $\tilde{P}$ has the law of `kernelStickBreakingMeasure (normalizeKernel R)`
driven by `sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)`. -/
theorem IsMVPS.hasLaw_directing_normalizeKernel_stickBreaking_of_exchangeable
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)).map
        (fun p ↦ kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2)) P := by
  obtain ⟨𝒢, h𝒢, κ, hκ, _, hprop, hRκ⟩ :=
    h.exists_isRegularCondDist_and_isCountablyGeneratedUnder_of_exchangeable hexch
  exact h.hasLaw_directing_kernelStickBreakingMeasure (m𝕏 := m𝕏) hm_pos hm h𝒢 hκ hprop
    (Eventually.of_forall hRκ) hdir

/-- `IdentDistrib` companion to
`IsMVPS.hasLaw_directing_normalizeKernel_stickBreaking_of_exchangeable`. -/
theorem IsMVPS.identDistrib_directing_normalizeKernel_stickBreaking_of_exchangeable
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    IdentDistrib (fun ω ↦ (P_tilde ω : Measure 𝕏))
      (fun p ↦ kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2) P
      (ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)) :=
  ⟨(measurable_subtype_coe.comp hdir.measurable_directing).aemeasurable,
    (measurable_kernelStickBreakingMeasure (normalizeKernel R)).aemeasurable,
    (h.hasLaw_directing_normalizeKernel_stickBreaking_of_exchangeable hexch hm_pos hm hdir).map_eq⟩

/-- **Scalar-rescaled stick-breaking law for the directing random measure of a balanced
exchangeable MVPS**: for any exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space
$\mathbb{X}$ with $\nu$-almost-everywhere total replacement mass $m > 0$, any directing random
probability measure $\tilde{P}$ has the law of
$\sum_{j=0}^\infty w_j(v)\, (\mathrm{ofReal}(m^{-1}) \cdot R_{z_j})$ under
`sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)`. -/
theorem IsMVPS.hasLaw_directing_smul_stickBreaking_of_exchangeable [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)).map
        (fun p ↦ Measure.sum fun j ↦
          ENNReal.ofReal (ProbabilityTheory.sethuramanWeight p.1 j) •
            (ENNReal.ofReal m⁻¹ • R (p.2 j)))) P := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hlaw := h.hasLaw_directing_normalizeKernel_stickBreaking_of_exchangeable hexch hm_pos hm hdir
  let α : ℝ := θ / m
  have hα : 0 < α := div_pos h.theta_pos hm_pos
  let α_meas : Measure 𝕏 := ENNReal.ofReal α • ν
  let π₀ := ProbabilityTheory.sethuramanSampleLaw α_meas
  have _ : IsProbabilityMeasure (betaMeasure 1 α) := isProbabilityMeasureBeta one_pos hα
  have hπ_eq : π₀ = (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 α).prod
      (Measure.infinitePi fun _ : ℕ ↦ ν) := by
    dsimp only [π₀]
    rw [ProbabilityTheory.sethuramanSampleLaw_def,
      show α_meas.real Set.univ = α by
        simp [α_meas, measureReal_def, ENNReal.toReal_ofReal hα.le],
      show (α_meas Set.univ)⁻¹ • α_meas = ν by
        ext; simp [α_meas, smul_apply, smul_eq_mul,
          ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top]]
  have hsnd : MeasurePreserving Prod.snd π₀ (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    ⟨measurable_snd, by rw [hπ_eq, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hae_m : ∀ᵐ p ∂π₀, ∀ j : ℕ, (R (p.2 j)).real Set.univ = m := by
    refine ae_all_iff.mpr fun j ↦ ?_
    have hZl : HasLaw (fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦ p.2 j) ν π₀ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) j).comp_hasLaw hsnd.hasLaw
    exact ae_of_ae_map hZl.aemeasurable (by rwa [hZl.map_eq])
  have hae_fun : (fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦
      kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2) =ᵐ[π₀]
      fun p ↦ Measure.sum fun j ↦
        ENNReal.ofReal (ProbabilityTheory.sethuramanWeight p.1 j) •
          (ENNReal.ofReal m⁻¹ • R (p.2 j)) := by
    filter_upwards [hae_m] with p hp
    rw [kernelStickBreakingMeasure_def]
    congr 1; ext j : 1; congr 1
    have huniv : R (p.2 j) Set.univ = ENNReal.ofReal m := by
      rw [← ENNReal.ofReal_toReal (h.isReplacementKernel.measure_univ_ne_top (p.2 j)),
        ← measureReal_def, hp j]
    rw [normalizeKernel_apply, huniv, ENNReal.ofReal_inv_of_pos hm_pos]
  exact ⟨hlaw.aemeasurable, hlaw.map_eq.trans (Measure.map_congr hae_fun)⟩

/-- **Unit-mass stick-breaking law for the directing random measure**: when an exchangeable
$\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ has $\nu$-almost-everywhere
unit replacement mass $(R_x(\mathbb{X}))_{\mathbb{R}} = 1$, any directing random probability measure
$\tilde{P}$ has the law of `kernelStickBreakingMeasure R` under
`sethuramanSampleLaw (ENNReal.ofReal θ • ν)`. -/
theorem IsMVPS.hasLaw_directing_stickBreaking_of_exchangeable_of_unit_mass [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = 1)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal θ • ν)).map
        (fun p ↦ kernelStickBreakingMeasure R p.1 p.2)) P := by
  have hlaw := h.hasLaw_directing_smul_stickBreaking_of_exchangeable hexch one_pos hm hdir
  simpa only [div_one, inv_one, ENNReal.ofReal_one, one_smul, ← kernelStickBreakingMeasure_def]
    using hlaw

/-- **Counterexample to the unnormalized stick-breaking formula when $m \ne 1$**: on
$\mathbb{X} = \mathbb{R}$ with base measure $\nu = \mathcal{N}(0, 1)$, initial weight $\theta = 2$,
and replacement kernel $R = 2 \cdot \mathrm{Kernel.id}$ ($m = 2$), the canonical trajectory process
is an exchangeable $\mathrm{MVPS}(2, \nu, R)$ admitting a directing random probability measure
$\tilde{P}$, yet for every directing random probability measure $\tilde{P}$, the Giry law of
$\tilde{P}$ differs from the unnormalized stick-breaking law of $\sum_{j=0}^\infty w_j(v)\, R_{z_j}$
under `sethuramanSampleLaw (ENNReal.ofReal (2 / 2) • ν)`. -/
theorem exists_exchangeable_mvps_directing_law_ne_unnormalized_stickBreaking :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ) (θ m : ℝ) (ν : Measure ℝ) (R : Kernel ℝ ℝ),
      0 < m ∧
      IsMVPS P X θ ν R ∧
      TauCeti.Probability.Exchangeable P X ∧
      (∀ x : ℝ, (R x).real Set.univ = m) ∧
      (∃ P_tilde : (ℕ → ℝ) → ProbabilityMeasure ℝ,
        TauCeti.Probability.ConditionallyIIDWith P X P_tilde) ∧
      (∀ P_tilde : (ℕ → ℝ) → ProbabilityMeasure ℝ,
        TauCeti.Probability.ConditionallyIIDWith P X P_tilde →
          P.map (fun ω ↦ (P_tilde ω : Measure ℝ)) ≠
            (ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)).map
              (fun p ↦ kernelStickBreakingMeasure R p.1 p.2)) := by
  let ν : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let R : Kernel ℝ ℝ := (2 : ℕ) • (Kernel.id : Kernel ℝ ℝ)
  let P : Measure (ℕ → ℝ) := mvpsTrajLaw 2 ν R
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hR_univ : ∀ x : ℝ, R x Set.univ = 2 := fun x ↦ by
    simp [R, smul_apply, Kernel.id_apply]
  have hm_real : ∀ x : ℝ, (R x).real Set.univ = 2 := fun x ↦ by
    rw [measureReal_def, hR_univ x]
    norm_num
  have hR : IsReplacementKernel R := by
    rw [isReplacementKernel_iff]
    refine ⟨fun x ↦ ⟨by rw [hR_univ x]; exact ENNReal.ofNat_lt_top⟩, fun x ↦ ⟨fun h0 ↦ ?_⟩⟩
    have h2 := hR_univ x
    rw [h0] at h2
    simp at h2
  have hMVPS : IsMVPS P X 2 ν R :=
    isMVPS_mvpsTrajLaw (by norm_num : (0 : ℝ) < 2) ν hR
  have : IsProbabilityMeasure P := hMVPS.isProbabilityMeasure_P
  have hnorm_id : normalizeKernel R = Kernel.id := by
    ext x B _
    rw [normalizeKernel_apply', hR_univ x]
    change (2 : ℝ≥0∞)⁻¹ * ((2 : ℕ) • (Kernel.id x B)) = Kernel.id x B
    rw [nsmul_eq_mul, Nat.cast_ofNat,
      ENNReal.inv_mul_cancel_left (by norm_num) ENNReal.ofNat_ne_top]
  have hMVPS_polya : IsMVPS P X 1 ν Kernel.id := by
    have h1 := hMVPS.of_forall_measureReal_univ_eq (by norm_num : (0 : ℝ) < 2) hm_real
    rw [show (2 : ℝ) / 2 = 1 by norm_num, hnorm_id] at h1
    exact h1
  have hexch : TauCeti.Probability.Exchangeable P X := hMVPS_polya.exchangeable_polya
  have hex_dir : ∃ P_tilde : (ℕ → ℝ) → ProbabilityMeasure ℝ,
      TauCeti.Probability.ConditionallyIIDWith P X P_tilde :=
    (TauCeti.Probability.deFinetti
      (fun n ↦ (hMVPS.measurable_coord n).aemeasurable) hexch).exists_directing
  refine ⟨P, X, 2, 2, ν, R, by norm_num, hMVPS, hexch, hm_real, hex_dir, fun P_tilde hdir heq ↦ ?_⟩
  let S₁ : Set (Measure ℝ) := {μ : Measure ℝ | μ Set.univ = 1}
  have hS₁_meas : MeasurableSet S₁ :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
  have hm_dir : Measurable (fun ω ↦ (P_tilde ω : Measure ℝ)) :=
    measurable_subtype_coe.comp hdir.measurable_directing
  have hlhs : (P.map (fun ω ↦ (P_tilde ω : Measure ℝ))) S₁ = 1 := by
    rw [Measure.map_apply hm_dir hS₁_meas]
    have hpre : (fun ω ↦ (P_tilde ω : Measure ℝ)) ⁻¹' S₁ = Set.univ := by
      ext ω
      simp [S₁, measure_univ]
    rw [hpre, measure_univ]
  let α_meas : Measure ℝ := ENNReal.ofReal (2 / 2 : ℝ) • ν
  have hα0 : α_meas Set.univ ≠ 0 := by
    simp [α_meas]
  have hαfin : α_meas Set.univ < ∞ := by
    simp [α_meas]
  have hDP := ProbabilityTheory.isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin
  have hrhs : ((ProbabilityTheory.sethuramanSampleLaw α_meas).map
      (fun p ↦ kernelStickBreakingMeasure R p.1 p.2)) S₁ = 0 := by
    rw [Measure.map_apply (measurable_kernelStickBreakingMeasure R) hS₁_meas]
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hDP.ae_isProbabilityMeasure)
    intro hprob
    have hsum1 : ProbabilityTheory.sethuramanMeasure p.1 p.2 Set.univ = 1 :=
      @measure_univ ℝ _ _ hprob
    rw [ProbabilityTheory.sethuramanMeasure_apply _ _ MeasurableSet.univ] at hsum1
    simp only [Set.indicator_univ, Pi.one_apply, mul_one] at hsum1
    have hksb : kernelStickBreakingMeasure R p.1 p.2 Set.univ = 2 := by
      rw [kernelStickBreakingMeasure_apply R p.1 p.2 MeasurableSet.univ]
      simp_rw [hR_univ]
      rw [ENNReal.tsum_mul_right, hsum1, one_mul]
    have hp1 : kernelStickBreakingMeasure R p.1 p.2 Set.univ = 1 := hp
    rw [hksb] at hp1
    norm_num at hp1
  have h10 : (1 : ℝ≥0∞) = 0 := hlhs.symm.trans ((congrArg (· S₁) heq).trans hrhs)
  exact one_ne_zero h10

end LimitAndStickBreaking

end Papers.arxiv_2305_10083
