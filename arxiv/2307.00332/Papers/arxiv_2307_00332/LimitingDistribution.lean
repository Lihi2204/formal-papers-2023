module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Liu, "Homomorphism of independent
   random variable convolution and matrix multiplication", arXiv:2307.00332,
   https://arxiv.org/abs/2307.00332. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Papers.arxiv_2307_00332.ConvolutionMatrix
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Perron's Theorem and Uniform Limiting Distribution of Finite-Group Random Walks

Formalizes the Perron theorem cited in `arXiv:2307.00332` (`\label{thm-Perron}`), the limiting
distribution theorem for i.i.d. full-support multiplicative random walks on finite groups
(`\label{thm-limiting}`), convolution invariance of the limiting uniform distribution, and
explicit examples on the non-abelian group $S_3$ and the cyclic group $\mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2307_00332.perronTheorem`: the Perron theorem for nonnegative irreducible
  matrices of order `n ≥ 2` (`spectralRadius` positivity, algebraic simplicity as a root of
  `charpoly`, unique positive normalized right eigenvector, and unique positive biorthogonal left
  eigenvector).
- `Papers.arxiv_2307_00332.tendsto_distConvMatrix_iff` and
  `Papers.arxiv_2307_00332.exists_tendsto_distConvMatrix_iff`: equivalence between convergence of
  convolution matrices and convergence of the underlying probability distributions.
- `Papers.arxiv_2307_00332.distConvMatrix_tendsto_completeConsensus`: exponential convergence of
  `convMatrix P (ξ 1) ^ m` to `Matrix.completeConsensus G` when
  `∀ g : G, 0 < P.real {ω | ξ 1 ω = g}`.
- `Papers.arxiv_2307_00332.uniformGroupLaw`: the uniform probability law on `G`.
- `Papers.arxiv_2307_00332.eq_uniformGroupLaw_of_mconv_eq` and
  `Papers.arxiv_2307_00332.eq_uniformGroupLaw_of_mconv_fullSupport`: uniqueness of
  convolution-invariant probability distributions on `G`.
- `Papers.arxiv_2307_00332.limiting_distribution_uniform`: main theorem (`\label{thm-limiting}`)
  showing both pointwise probability convergence, convergence in `ProbabilityMeasure G`, and
  convolution invariance `uniformGroupLaw G ∗ₘ μ = uniformGroupLaw G` and
  `μ ∗ₘ uniformGroupLaw G = uniformGroupLaw G`.
- `Papers.arxiv_2307_00332.witness_symmetric3_iid_walk` and
  `Papers.arxiv_2307_00332.witness_zmod2_alternating_nonconv`: explicit examples on $S_3$ and
  $\mathbb{Z}/2\mathbb{Z}$ illustrating convergence and the necessity of full support.

## Source correspondence

- `convolution.tex`, Section "The Result":
  - `\label{thm-Perron}`: `perronTheorem`.
  - `\label{thm-limiting}`: `tendsto_distConvMatrix_iff`, `exists_tendsto_distConvMatrix_iff`,
    `distConvMatrix_tendsto_completeConsensus`, `limiting_distribution_uniform`,
    `uniformGroupLaw_mconv_eq`, `mconv_uniformGroupLaw_eq`, `eq_uniformGroupLaw_of_mconv_eq`,
    `eq_uniformGroupLaw_of_mconv_fullSupport`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2307_00332

section PerronTheorem

/-- **Perron Theorem**:
Let `A : Matrix ι ι ℝ` be irreducible (in particular entrywise nonnegative) with
`2 ≤ Fintype.card ι`. Then:
1. the Perron spectral radius `r = A.perronRoot` is strictly positive (`0 < r` and
   `spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r`),
2. `r` is an algebraically simple root of `A.charpoly` (`A.charpoly.rootMultiplicity r = 1`
   and `(A.map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = 1`),
3. there exists a unique `x : ι → ℝ` such that `A *ᵥ x = r • x` and `∑ i, x i = 1`, and `x` is
   entrywise strictly positive,
4. there exists a unique `y : ι → ℝ` such that `y ᵥ* A = r • y` and `x ⬝ᵥ y = 1`, and `y` is
   entrywise strictly positive. -/
theorem perronTheorem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    let r : ℝ := A.perronRoot
    0 < r ∧
    spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r ∧
    A.charpoly.rootMultiplicity r = 1 ∧
    (A.map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = 1 ∧
    (∃! x : ι → ℝ, A *ᵥ x = r • x ∧ ∑ i, x i = 1) ∧
    (∀ x : ι → ℝ, A *ᵥ x = r • x ∧ ∑ i, x i = 1 → ∀ i, 0 < x i) ∧
    (∃ x : ι → ℝ, A *ᵥ x = r • x ∧ ∑ i, x i = 1 ∧
      (∃! y : ι → ℝ, y ᵥ* A = r • y ∧ x ⬝ᵥ y = 1) ∧
      (∀ y : ι → ℝ, y ᵥ* A = r • y ∧ x ⬝ᵥ y = 1 → ∀ i, 0 < y i)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  intro r
  obtain ⟨r₀, v₀, w₀, hr₀_pos, hv₀_pos, hw₀_pos, hAv₀, hw₀A, hw₀v₀⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hA
  have hr_eq : r₀ = r :=
    (Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr₀_pos.le hv₀_pos hAv₀).symm
  subst hr_eq
  have hr_pos : 0 < r := hr₀_pos
  have hsrad : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r :=
    Matrix.spectralRadius_eq_of_mulVec_eq_smul hA.nonneg hv₀_pos hAv₀
  have hmultR : A.charpoly.rootMultiplicity r = 1 :=
    hA.rootMultiplicity_charpoly_eq_one hv₀_pos hAv₀
  have hmultC : (A.map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = 1 := by
    change (A.map Complex.ofRealHom).charpoly.rootMultiplicity (Complex.ofRealHom r) = 1
    rw [Matrix.charpoly_map, ← Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective]
    exact hmultR
  let sv : ℝ := ∑ i, v₀ i
  have hsv_pos : 0 < sv := Finset.sum_pos (fun i _ ↦ hv₀_pos i) Finset.univ_nonempty
  let x : ι → ℝ := sv⁻¹ • v₀
  have hx_pos : ∀ i, 0 < x i := fun i ↦ mul_pos (inv_pos.mpr hsv_pos) (hv₀_pos i)
  have hx_eig : A *ᵥ x = r • x := by
    rw [Matrix.mulVec_smul, hAv₀, smul_comm]
  have hx_sum : ∑ i, x i = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsv_pos.ne'
  have hx_uniq : ∀ x' : ι → ℝ, A *ᵥ x' = r • x' ∧ ∑ i, x' i = 1 → x' = x := by
    intro x' ⟨hx'eig, hx'sum⟩
    obtain ⟨c, hc⟩ := hA.exists_eq_smul_of_mulVec_eq_smul hx_pos hx_eig hx'eig
    have hc_eq : c = 1 := by
      have hsum : ∑ i, x' i = c * ∑ i, x i := by
        simp only [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hx'sum, hx_sum, mul_one] at hsum
      exact hsum.symm
    rw [hc, hc_eq, one_smul]
  let y : ι → ℝ := sv • w₀
  have hy_pos : ∀ i, 0 < y i := fun i ↦ mul_pos hsv_pos (hw₀_pos i)
  have hy_eig : y ᵥ* A = r • y := by
    rw [Matrix.smul_vecMul, hw₀A, smul_comm]
  have hxy_dot : x ⬝ᵥ y = 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm, hw₀v₀, mul_one,
      mul_inv_cancel₀ hsv_pos.ne']
  have hy_uniq : ∀ y' : ι → ℝ, y' ᵥ* A = r • y' ∧ x ⬝ᵥ y' = 1 → y' = y := by
    intro y' ⟨hy'eig, hxy'⟩
    have hy_T : Aᵀ *ᵥ y = r • y := by rwa [Matrix.mulVec_transpose]
    have hy'_T : Aᵀ *ᵥ y' = r • y' := by rwa [Matrix.mulVec_transpose]
    obtain ⟨c, hc⟩ := hA.transpose.exists_eq_smul_of_mulVec_eq_smul hy_pos hy_T hy'_T
    have hc_eq : c = 1 := by
      have hdot := hxy'
      rw [hc, dotProduct_smul, smul_eq_mul, hxy_dot, mul_one] at hdot
      exact hdot
    rw [hc, hc_eq, one_smul]
  refine ⟨hr_pos, hsrad, hmultR, hmultC, ⟨x, ⟨hx_eig, hx_sum⟩, hx_uniq⟩, ?_,
    ⟨x, hx_eig, hx_sum, ⟨y, ⟨hy_eig, hxy_dot⟩, hy_uniq⟩, ?_⟩⟩
  · intro x' hx' i
    rw [hx_uniq x' hx']
    exact hx_pos i
  · intro y' hy' i
    rw [hy_uniq y' hy']
    exact hy_pos i

end PerronTheorem

section LimitingDistribution

/-- The uniform probability measure on a nonempty finite group $G$. -/
noncomputable def uniformGroupLaw (G : Type*) [Fintype G] [Nonempty G] [MeasurableSpace G] :
    Measure G :=
  (TauCeti.isProbDist_uniformProb (G := G)).toPMF.toMeasure

theorem uniformGroupLaw_def (G : Type*) [Fintype G] [Nonempty G] [MeasurableSpace G] :
    uniformGroupLaw G = (TauCeti.isProbDist_uniformProb (G := G)).toPMF.toMeasure := rfl

/-- The uniform law `uniformGroupLaw G` is a probability measure on `G`. -/
instance instIsProbabilityMeasureUniformGroupLaw (G : Type*) [Fintype G] [Nonempty G]
    [MeasurableSpace G] :
    IsProbabilityMeasure (uniformGroupLaw G) := by
  rw [uniformGroupLaw_def]
  infer_instance

@[simp, grind =]
theorem uniformGroupLaw_apply_singleton (G : Type*) [Fintype G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (g : G) :
    uniformGroupLaw G {g} = ENNReal.ofReal ((Fintype.card G : ℝ)⁻¹) := by
  rw [uniformGroupLaw_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton g),
    (TauCeti.isProbDist_uniformProb (G := G)).toPMF_apply g, TauCeti.uniformProb_apply]

@[simp, grind =]
theorem uniformGroupLaw_real_singleton (G : Type*) [Fintype G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (g : G) :
    (uniformGroupLaw G).real {g} = (Fintype.card G : ℝ)⁻¹ := by
  rw [Measure.real_def, uniformGroupLaw_apply_singleton,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]

private lemma discrete_measurableMul₂_lim (G : Type*) [Group G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] : MeasurableMul₂ G := by
  have : DiscreteMeasurableSpace G := MeasurableSingletonClass.toDiscreteMeasurableSpace
  exact ⟨Measurable.of_discrete⟩

private lemma measure_univ_eq_sum_singleton {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (μ : Measure G) [IsProbabilityMeasure μ] :
    (∑ g : G, μ {g}) = 1 := by
  have hdisj : (↑(Finset.univ : Finset G) : Set G).PairwiseDisjoint (fun g ↦ ({g} : Set G)) :=
    fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
  rw [← measure_biUnion_finset hdisj (fun g _ ↦ measurableSet_singleton g)]
  have huniv : (⋃ g ∈ (Finset.univ : Finset G), ({g} : Set G)) = Set.univ := by
    ext x; simp
  rw [huniv, measure_univ]

private lemma mconv_singleton_eq {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (ν μ : Measure G) (g : G) :
    (ν ∗ₘ μ) {g} = ∑ y : G, ν {y} * μ {y⁻¹ * g} := by
  have : MeasurableMul₂ G := discrete_measurableMul₂_lim G
  rw [Measure.mconv, Measure.map_apply measurable_mul (measurableSet_singleton g)]
  have hset : (fun p : G × G ↦ p.1 * p.2) ⁻¹' {g} =
      ⋃ y : G, ({y} ×ˢ ({y⁻¹ * g} : Set G)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod]
    exact ⟨fun hab ↦ ⟨a, rfl, by rw [← hab, inv_mul_cancel_left]⟩,
      fun ⟨y, ha, hb⟩ ↦ by rw [ha, hb, mul_inv_cancel_left]⟩
  rw [hset, measure_iUnion]
  · rw [tsum_fintype]
    simp only [Measure.prod_prod]
  · intro y₁ y₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha1, _⟩ ⟨ha2, _⟩
    exact hne ((Set.mem_singleton_iff.mp ha1).symm.trans (Set.mem_singleton_iff.mp ha2))
  · intro y
    exact (measurableSet_singleton y).prod (measurableSet_singleton _)

/-- Convolution invariance of the uniform distribution on the right: `U ∗ₘ μ = U`. -/
theorem uniformGroupLaw_mconv_eq {G : Type*} [Group G] [Fintype G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (μ : Measure G) [IsProbabilityMeasure μ] :
    uniformGroupLaw G ∗ₘ μ = uniformGroupLaw G := by
  have : MeasurableMul₂ G := discrete_measurableMul₂_lim G
  refine Measure.ext_iff_singleton.mpr fun g ↦ ?_
  rw [Measure.mconv, Measure.map_apply measurable_mul (measurableSet_singleton g)]
  have hset : (fun p : G × G ↦ p.1 * p.2) ⁻¹' {g} =
      ⋃ y : G, ({g * y⁻¹} ×ˢ ({y} : Set G)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod]
    exact ⟨fun hab ↦ ⟨b, by rw [← hab, mul_inv_cancel_right], rfl⟩,
      fun ⟨y, ha, hb⟩ ↦ by rw [ha, hb, inv_mul_cancel_right]⟩
  rw [hset, measure_iUnion]
  · simp only [Measure.prod_prod, uniformGroupLaw_apply_singleton]
    rw [tsum_fintype, ← Finset.mul_sum, measure_univ_eq_sum_singleton μ, mul_one]
  · intro y₁ y₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨_, hb1⟩ ⟨_, hb2⟩
    exact hne ((Set.mem_singleton_iff.mp hb1).symm.trans (Set.mem_singleton_iff.mp hb2))
  · intro y
    exact (measurableSet_singleton _).prod (measurableSet_singleton y)

/-- Convolution invariance of the uniform distribution on the left: `μ ∗ₘ U = U`. -/
theorem mconv_uniformGroupLaw_eq {G : Type*} [Group G] [Fintype G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (μ : Measure G) [IsProbabilityMeasure μ] :
    μ ∗ₘ uniformGroupLaw G = uniformGroupLaw G := by
  refine Measure.ext_iff_singleton.mpr fun g ↦ ?_
  rw [mconv_singleton_eq μ (uniformGroupLaw G) g]
  simp only [uniformGroupLaw_apply_singleton, ← Finset.sum_mul, measure_univ_eq_sum_singleton μ,
    one_mul]

/-- A probability measure on a finite group `G` that is invariant under convolution with every
probability measure equals `uniformGroupLaw G`. -/
theorem eq_uniformGroupLaw_of_mconv_eq {G : Type*} [Group G] [Fintype G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {ν : Measure G} [IsProbabilityMeasure ν]
    (hinv : ∀ μ : Measure G, IsProbabilityMeasure μ → ν ∗ₘ μ = ν) :
    ν = uniformGroupLaw G := by
  have h := hinv (uniformGroupLaw G) inferInstance
  rw [mconv_uniformGroupLaw_eq ν] at h
  exact h.symm

/-- Linear-independence bridge for convolution-matrix convergence: convergence of the convolution
matrices `distConvMatrix (μ m)` to `distConvMatrix ν` is equivalent to entrywise convergence of
the distributions `μ m`. -/
theorem tendsto_distConvMatrix_iff {G : Type*} [Group G] [Fintype G]
    (μ : ℕ+ → G → ℝ) (ν : G → ℝ) :
    Tendsto (fun m : ℕ+ ↦ distConvMatrix (μ m)) atTop (𝓝 (distConvMatrix ν)) ↔
      ∀ g : G, Tendsto (fun m : ℕ+ ↦ μ m g) atTop (𝓝 (ν g)) := by
  constructor
  · intro hlim g
    have happly : Tendsto (fun m : ℕ+ ↦ distConvMatrix (μ m) g 1) atTop
        (𝓝 (distConvMatrix ν g 1)) :=
      (continuous_id.matrix_elem g 1).tendsto (distConvMatrix ν) |>.comp hlim
    simpa [distConvMatrix_apply] using happly
  · intro hpt
    have ht : Tendsto (fun (m : ℕ+) (i j : G) ↦ distConvMatrix (μ m) i j) atTop
        (𝓝 (fun i j : G ↦ distConvMatrix ν i j)) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      simpa [distConvMatrix_apply] using hpt (i * j⁻¹)
    exact ((continuous_id.matrixOf : Continuous (Matrix.of : (G → G → ℝ) → Matrix G G ℝ)).tendsto
      _).comp ht

/-- Existence of a limiting matrix for `distConvMatrix (μ m)` is equivalent to existence of a
limiting function `ν : G → ℝ`, uniquely determined as `ν g = L g 1`. -/
theorem exists_tendsto_distConvMatrix_iff {G : Type*} [Group G] [Fintype G]
    (μ : ℕ+ → G → ℝ) :
    (∃ L : Matrix G G ℝ, Tendsto (fun m : ℕ+ ↦ distConvMatrix (μ m)) atTop (𝓝 L)) ↔
      ∃ ν : G → ℝ, ∀ g : G, Tendsto (fun m : ℕ+ ↦ μ m g) atTop (𝓝 (ν g)) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨fun g ↦ L g 1, fun g ↦ ?_⟩
    have happly : Tendsto (fun m : ℕ+ ↦ distConvMatrix (μ m) g 1) atTop (𝓝 (L g 1)) :=
      (continuous_id.matrix_elem g 1).tendsto L |>.comp hL
    simpa [distConvMatrix_apply] using happly
  · rintro ⟨ν, hν⟩
    exact ⟨distConvMatrix ν, (tendsto_distConvMatrix_iff μ ν).mpr hν⟩

/-- If `μ : G → ℝ` is a probability distribution with full support `∀ g, 0 < μ g`, then
`distConvMatrix μ` is an entrywise strictly positive primitive doubly stochastic matrix with
Perron root `1`, whose matrix powers converge to `Matrix.completeConsensus G`. -/
theorem distConvMatrix_tendsto_completeConsensus {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (hsupp : ∀ g : G, 0 < μ g) :
    let A : Matrix G G ℝ := distConvMatrix μ
    A ∈ doublyStochastic ℝ G ∧
    (∀ i j : G, 0 < A i j) ∧
    A.IsPrimitive ∧
    A.perronRoot = 1 ∧
    Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 (Matrix.completeConsensus G)) := by
  have : Nonempty G := hμ.nonempty
  intro A
  have hds : A ∈ doublyStochastic ℝ G := distConvMatrix_mem_doublyStochastic hμ
  have hpos : ∀ i j : G, 0 < A i j := distConvMatrix_pos_iff.mpr hsupp
  have hprim : A.IsPrimitive := ⟨fun i j ↦ (hpos i j).le, 1, Nat.one_pos, by simpa using hpos⟩
  have hr : A.perronRoot = 1 :=
    Matrix.perronRoot_eq_one_of_mem_rowStochastic
      (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hds).1
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv_pos : ∀ _ : G, (0 : ℝ) < (Fintype.card G : ℝ)⁻¹ := fun _ ↦
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hAv : A *ᵥ (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) =
      (1 : ℝ) • (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul,
      ← Finset.sum_mul]
    rw [sum_row_of_mem_doublyStochastic hds i, one_mul]
  have hAw : Aᵀ *ᵥ (fun _ : G ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : G ↦ (1 : ℝ)) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.smul_apply,
      smul_eq_mul]
    exact sum_col_of_mem_doublyStochastic hds j
  have hdot : (fun _ : G ↦ (1 : ℝ)) ⬝ᵥ (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) = 1 := by
    simp [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ne]
  have hvecMulVec : Matrix.vecMulVec (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) (fun _ : G ↦ (1 : ℝ)) =
      Matrix.completeConsensus G := by
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.completeConsensus_apply]
  have hlim : Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 (Matrix.completeConsensus G)) := by
    have h := hprim.tendsto_pow_smul_vecMulVec one_pos hv_pos hAv hAw hdot
    simpa only [inv_one, one_smul, hvecMulVec] using h
  exact ⟨hds, hpos, hprim, hr, hlim⟩

/-- Uniqueness of a stationary distribution under convolution by a single full-support probability
measure `μ` on `G`: if `ν ∗ₘ μ = ν`, then `ν = uniformGroupLaw G`. -/
theorem eq_uniformGroupLaw_of_mconv_fullSupport {G : Type*} [Group G] [Fintype G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {ν μ : Measure G}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hsupp : ∀ g : G, 0 < μ.real {g}) (hstat : ν ∗ₘ μ = ν) :
    ν = uniformGroupLaw G := by
  classical
  let pν : G → ℝ := fun g ↦ ν.real {g}
  let pμ : G → ℝ := fun g ↦ μ.real {g}
  have hpν_prob : IsProbDist pν := by
    refine ⟨fun g ↦ measureReal_nonneg, ?_⟩
    simp_rw [pν, Measure.real_def]
    rw [← ENNReal.toReal_sum (fun g _ ↦ measure_ne_top ν {g}),
      measure_univ_eq_sum_singleton ν, ENNReal.toReal_one]
  have hpμ_prob : IsProbDist pμ := by
    refine ⟨fun g ↦ measureReal_nonneg, ?_⟩
    simp_rw [pμ, Measure.real_def]
    rw [← ENNReal.toReal_sum (fun g _ ↦ measure_ne_top μ {g}),
      measure_univ_eq_sum_singleton μ, ENNReal.toReal_one]
  have hm_eq : distConvMatrix pν * distConvMatrix pμ = distConvMatrix pν := by
    rw [← distConvMatrix_groupConv]
    congr 1
    ext g
    have hreal := congrArg (fun m : Measure G ↦ m.real {g}) hstat
    rw [Measure.real_def, mconv_singleton_eq ν μ g, ENNReal.toReal_sum (fun y _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at hreal
    dsimp only [pν, pμ]
    rw [TauCeti.groupConv_apply, ← hreal]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Measure.real_def, ENNReal.toReal_mul]
  have hm_pow : ∀ m : ℕ, distConvMatrix pν * (distConvMatrix pμ) ^ m = distConvMatrix pν := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mul_assoc, ih, hm_eq]
  have hlim_lhs : Tendsto (fun m : ℕ ↦ distConvMatrix pν * (distConvMatrix pμ) ^ m) atTop
      (𝓝 (distConvMatrix pν * Matrix.completeConsensus G)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto _).comp
      (distConvMatrix_tendsto_completeConsensus hpμ_prob hsupp).2.2.2.2
  have hlim_rhs : Tendsto (fun m : ℕ ↦ distConvMatrix pν * (distConvMatrix pμ) ^ m) atTop
      (𝓝 (distConvMatrix pν)) := by
    simp_rw [hm_pow]
    exact tendsto_const_nhds
  have hfix : distConvMatrix pν * Matrix.completeConsensus G = distConvMatrix pν :=
    tendsto_nhds_unique hlim_lhs hlim_rhs
  have hcons : distConvMatrix pν * Matrix.completeConsensus G = Matrix.completeConsensus G := by
    have hds : distConvMatrix pν ∈ doublyStochastic ℝ G :=
      distConvMatrix_mem_doublyStochastic hpν_prob
    ext i j
    rw [Matrix.mul_apply, Matrix.completeConsensus_apply]
    simp_rw [Matrix.completeConsensus_apply, ← Finset.sum_mul]
    rw [sum_row_of_mem_doublyStochastic hds i, one_mul]
  have hdist : pν = TauCeti.uniformProb G := by
    apply distConvMatrix_injective
    rw [distConvMatrix_uniformProb, ← hcons, hfix]
  refine Measure.ext_iff_singleton.mpr fun g ↦ ?_
  have hg : ν.real {g} = (Fintype.card G : ℝ)⁻¹ := by
    simpa [pν, TauCeti.uniformProb_apply] using congrFun hdist g
  rw [uniformGroupLaw_apply_singleton, ← hg, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top ν {g})]

/-- **Limiting Distribution Theorem**:
Let $G$ be a finite group and $(X_m)_{m \ge 1}$ a $G$-valued stochastic process with $X_1 = \xi_1$
and $X_{m+1} = X_m \xi_{m+1}$, where $(\xi_m)_{m \ge 1}$ are i.i.d. $G$-valued random variables
whose support is all of $G$ (`∀ g : G, 0 < P.real {ω | ξ m ω = g}`). Then for the uniform
probability measure `L = uniformGroupLaw G`:
1. the convolution matrices `convMatrix P (X m)` converge to `Matrix.completeConsensus G`,
2. the distribution laws `P.map (X m)` converge pointwise on every element and every subset
   (`P.real {ω | X m ω = g} → |G|⁻¹` and `P.map (X m) S → L S`),
3. `L` is convolution-invariant on both sides (`L ∗ₘ μ = L` and `μ ∗ₘ L = L` for every
   probability measure `μ` on `G`). -/
theorem limiting_distribution_uniform {Ω G : Type*} [MeasurableSpace Ω]
    [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ X : ℕ+ → Ω → G}
    (hξ_meas : ∀ m : ℕ+, AEMeasurable (ξ m) P)
    (hξ_indep : iIndepFun ξ P)
    (hξ_ident : ∀ m : ℕ+, IdentDistrib (ξ m) (ξ 1) P P)
    (hξ_supp : ∀ m : ℕ+, ∀ g : G, 0 < P.real {ω | ξ m ω = g})
    (hX_one : X 1 = ξ 1)
    (hX_succ : ∀ m : ℕ+, X (m + 1) = X m * ξ (m + 1)) :
    let L : Measure G := @uniformGroupLaw G _ ⟨1⟩ _
    IsProbabilityMeasure L ∧
    Tendsto (fun m : ℕ+ ↦ convMatrix P (X m)) atTop (𝓝 (Matrix.completeConsensus G)) ∧
    (∀ g : G, Tendsto (fun m : ℕ+ ↦ P.real {ω | X m ω = g}) atTop
      (𝓝 ((Fintype.card G : ℝ)⁻¹))) ∧
    (∀ S : Set G, Tendsto (fun m : ℕ+ ↦ (P.map (X m)) S) atTop (𝓝 (L S))) ∧
    (∀ μ : Measure G, IsProbabilityMeasure μ → L ∗ₘ μ = L ∧ μ ∗ₘ L = L) := by
  classical
  have : Nonempty G := ⟨1⟩
  have hprob1 : IsProbDist (fun g ↦ P.real {ω | ξ 1 ω = g}) :=
    isProbDist_law_real P (hξ_meas 1)
  intro L
  have hprobL : IsProbabilityMeasure L := inferInstance
  have hconv_lim :
      Tendsto (fun m : ℕ ↦ (convMatrix P (ξ 1)) ^ m) atTop (𝓝 (Matrix.completeConsensus G)) :=
    (distConvMatrix_tendsto_completeConsensus hprob1 (hξ_supp 1)).2.2.2.2
  have hmat_lim :
      Tendsto (fun m : ℕ+ ↦ convMatrix P (X m)) atTop (𝓝 (Matrix.completeConsensus G)) := by
    have hfun : (fun m : ℕ+ ↦ convMatrix P (X m)) =
        fun m : ℕ+ ↦ (convMatrix P (ξ 1)) ^ (m : ℕ) := by
      funext m
      exact (convMatrix_process_pow P hξ_meas hξ_indep hξ_ident hX_one hX_succ m).2.2
    rw [hfun]
    have hnat : Tendsto (fun m : ℕ+ ↦ (m : ℕ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦
        ⟨⟨max N 1, Nat.pos_of_ne_zero (by omega)⟩, fun m hm ↦ le_trans (le_max_left N 1) hm⟩
    exact hconv_lim.comp hnat
  have hpt_real : ∀ g : G, Tendsto (fun m : ℕ+ ↦ P.real {ω | X m ω = g}) atTop
      (𝓝 ((Fintype.card G : ℝ)⁻¹)) := fun g ↦ by
    have happly : Tendsto (fun m : ℕ+ ↦ convMatrix P (X m) g 1) atTop
        (𝓝 (Matrix.completeConsensus G g 1)) :=
      (continuous_id.matrix_elem g 1).tendsto (Matrix.completeConsensus G) |>.comp hmat_lim
    simpa [convMatrix_apply, Matrix.completeConsensus_apply] using happly
  have hpt_set : ∀ S : Set G, Tendsto (fun m : ℕ+ ↦ (P.map (X m)) S) atTop (𝓝 (L S)) := by
    intro S
    let s : Finset G := Finset.univ.filter (· ∈ S)
    have hS_eq : S = ⋃ g ∈ s, ({g} : Set G) := by
      ext x
      simp [s]
    have hdisj : (s : Set G).PairwiseDisjoint (fun g ↦ ({g} : Set G)) :=
      fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
    have hmeas_sum : ∀ (ν : Measure G),
        ν S = ∑ g ∈ s, ν {g} := fun ν ↦ by
      rw [hS_eq, measure_biUnion_finset hdisj (fun g _ ↦ measurableSet_singleton g)]
    have hL_sum : L S = ∑ g ∈ s, ENNReal.ofReal ((Fintype.card G : ℝ)⁻¹) := by
      rw [hmeas_sum L]
      refine Finset.sum_congr rfl fun g _ ↦ uniformGroupLaw_apply_singleton G g
    have hmap_sum : ∀ m : ℕ+, (P.map (X m)) S =
        ∑ g ∈ s, ENNReal.ofReal (P.real {ω | X m ω = g}) := fun m ↦ by
      rw [hmeas_sum (P.map (X m))]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hXm := aemeasurable_process P hξ_meas hX_one hX_succ m
      rw [real_eq_map_real_singleton P hXm g, Measure.real_def, ENNReal.ofReal_toReal]
      exact measure_ne_top _ _
    simp_rw [hmap_sum, hL_sum]
    refine tendsto_finsetSum s fun g _ ↦ ?_
    exact (ENNReal.continuous_ofReal.tendsto ((Fintype.card G : ℝ)⁻¹)).comp (hpt_real g)
  have hinv : ∀ μ : Measure G, IsProbabilityMeasure μ → L ∗ₘ μ = L ∧ μ ∗ₘ L = L := by
    intro μ _
    exact ⟨uniformGroupLaw_mconv_eq μ, mconv_uniformGroupLaw_eq μ⟩
  exact ⟨hprobL, hmat_lim, hpt_real, hpt_set, hinv⟩

/-- Convergence in `ProbabilityMeasure G` (weak convergence of laws) for an i.i.d. full-support
multiplicative random walk on a discrete finite group $G$. -/
theorem limiting_distribution_probabilityMeasure {Ω G : Type*} [MeasurableSpace Ω]
    [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ X : ℕ+ → Ω → G}
    (hξ_meas : ∀ m : ℕ+, AEMeasurable (ξ m) P)
    (hξ_indep : iIndepFun ξ P)
    (hξ_ident : ∀ m : ℕ+, IdentDistrib (ξ m) (ξ 1) P P)
    (hξ_supp : ∀ m : ℕ+, ∀ g : G, 0 < P.real {ω | ξ m ω = g})
    (hX_one : X 1 = ξ 1)
    (hX_succ : ∀ m : ℕ+, X (m + 1) = X m * ξ (m + 1)) :
    let _ : Nonempty G := ⟨1⟩
    Tendsto (fun m : ℕ+ ↦ (P.map (X m)).toProbabilityMeasure) atTop
      (𝓝 (uniformGroupLaw G).toProbabilityMeasure) := by
  classical
  let _ : Nonempty G := ⟨1⟩
  have hlim := limiting_distribution_uniform P hξ_meas hξ_indep hξ_ident hξ_supp hX_one hX_succ
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint_eq : ∀ (ν : Measure G) [IsProbabilityMeasure ν],
      ∫ x, f x ∂ν = ∑ g : G, ν.real {g} * f g := fun ν _ ↦ by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun g _ ↦ by rw [smul_eq_mul]
  have hL_int : ∫ x, f x ∂uniformGroupLaw G = ∑ g : G, (Fintype.card G : ℝ)⁻¹ * f g := by
    rw [hint_eq (uniformGroupLaw G)]
    simp_rw [uniformGroupLaw_real_singleton]
  have hm_int : ∀ m : ℕ+,
      ∫ x, f x ∂(P.map (X m)) = ∑ g : G, P.real {ω | X m ω = g} * f g := fun m ↦ by
    have hXm := aemeasurable_process P hξ_meas hX_one hX_succ m
    rw [hint_eq (P.map (X m))]
    refine Finset.sum_congr rfl fun g _ ↦ by rw [real_eq_map_real_singleton P hXm g]
  change Tendsto (fun m : ℕ+ ↦ ∫ x, f x ∂(P.map (X m))) atTop (𝓝 (∫ x, f x ∂uniformGroupLaw G))
  simp_rw [hm_int, hL_int]
  refine tendsto_finsetSum Finset.univ fun g _ ↦ ?_
  exact (hlim.2.2.1 g).mul_const (f g)

end LimitingDistribution

section Witnesses

private noncomputable def s3BiasDist : Equiv.Perm (Fin 3) → ℝ :=
  fun g ↦ if g = 1 then (1 / 4 : ℝ) else (3 / 20 : ℝ)

private lemma s3BiasDist_isProbDist : IsProbDist s3BiasDist := by
  refine ⟨fun g ↦ by dsimp [s3BiasDist]; split_ifs <;> norm_num, ?_⟩
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hsum : ∑ g : Equiv.Perm (Fin 3), s3BiasDist g =
      (1 / 4 : ℝ) + (6 - 1) * (3 / 20 : ℝ) := by
    have hsplit : ∀ g : Equiv.Perm (Fin 3), s3BiasDist g =
        (3 / 20 : ℝ) + (if g = 1 then (1 / 4 - 3 / 20 : ℝ) else 0) := fun g ↦ by
      dsimp [s3BiasDist]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    norm_num
  rw [hsum]; norm_num

private lemma s3BiasDist_pos (g : Equiv.Perm (Fin 3)) : 0 < s3BiasDist g := by
  dsimp [s3BiasDist]; split_ifs <;> norm_num

private def s3Walk (ξ : ℕ+ → (ℕ+ → Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3)) :
    ℕ → (ℕ+ → Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3)
  | 0, _ => 1
  | n + 1, ω => s3Walk ξ n ω * ξ ⟨n + 1, Nat.succ_pos n⟩ ω

/-- **Explicit example on the non-abelian group $S_3$**: constructs a probability space, a sequence
of i.i.d. full-support $S_3$-valued random variables $\xi_m$, and the partial-product process
$X_1 = \xi_1$, $X_{m+1} = X_m \xi_{m+1}$, verifying all hypotheses of `perronTheorem`,
`convMatrix_mul_of_indepFun`, and `limiting_distribution_uniform` simultaneously. -/
theorem witness_symmetric3_iid_walk :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ X : ℕ+ → Ω → Equiv.Perm (Fin 3)),
      2 ≤ Fintype.card (Equiv.Perm (Fin 3)) ∧
      (convMatrix P (ξ 1)).IsIrreducible ∧
      (∀ m : ℕ+, AEMeasurable (ξ m) P) ∧
      iIndepFun ξ P ∧
      (∀ m : ℕ+, IdentDistrib (ξ m) (ξ 1) P P) ∧
      (∀ m : ℕ+, ∀ g : Equiv.Perm (Fin 3), 0 < P.real {ω | ξ m ω = g}) ∧
      X 1 = ξ 1 ∧
      (∀ m : ℕ+, X (m + 1) = X m * ξ (m + 1)) ∧
      IndepFun (X 1) (ξ 2) P ∧
      convMatrix P (X 1 * ξ 2) = convMatrix P (X 1) * convMatrix P (ξ 2) ∧
      Tendsto (fun m : ℕ+ ↦ convMatrix P (X m)) atTop
        (𝓝 (Matrix.completeConsensus (Equiv.Perm (Fin 3)))) ∧
      (∀ g : Equiv.Perm (Fin 3),
        Tendsto (fun m : ℕ+ ↦ P.real {ω | X m ω = g}) atTop (𝓝 ((6 : ℝ)⁻¹))) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let μ0 : Measure (Equiv.Perm (Fin 3)) := s3BiasDist_isProbDist.toPMF.toMeasure
  have : IsProbabilityMeasure μ0 := by dsimp [μ0]; infer_instance
  let P : Measure (ℕ+ → Equiv.Perm (Fin 3)) := Measure.infinitePi (fun _ : ℕ+ ↦ μ0)
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let ξ : ℕ+ → (ℕ+ → Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3) := fun m ω ↦ ω m
  let X : ℕ+ → (ℕ+ → Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3) := fun m ω ↦ s3Walk ξ m.1 ω
  have hξ_meas : ∀ m : ℕ+, Measurable (ξ m) := fun m ↦ measurable_pi_apply m
  have hξ_aemeas : ∀ m : ℕ+, AEMeasurable (ξ m) P := fun m ↦ (hξ_meas m).aemeasurable
  have hξ_indep : iIndepFun ξ P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ+) (g : Equiv.Perm (Fin 3)) ↦ g) (fun _ ↦ measurable_id)
  have hξ_law : ∀ m : ℕ+, HasLaw (ξ m) μ0 P := fun m ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ+ ↦ μ0) m).hasLaw
  have hξ_ident : ∀ m : ℕ+, IdentDistrib (ξ m) (ξ 1) P P := fun m ↦
    ⟨hξ_aemeas m, hξ_aemeas 1, by rw [(hξ_law m).map_eq, (hξ_law 1).map_eq]⟩
  have hξ_supp : ∀ m : ℕ+, ∀ g : Equiv.Perm (Fin 3), 0 < P.real {ω | ξ m ω = g} := fun m g ↦ by
    rw [real_eq_map_real_singleton P (hξ_aemeas m) g, (hξ_law m).map_eq, Measure.real_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton g),
      s3BiasDist_isProbDist.toPMF_apply g, ENNReal.toReal_ofReal (s3BiasDist_pos g).le]
    exact s3BiasDist_pos g
  have hX_one : X 1 = ξ 1 := by
    funext ω
    change 1 * ξ 1 ω = ξ 1 ω
    rw [one_mul]
  have hX_succ : ∀ m : ℕ+, X (m + 1) = X m * ξ (m + 1) := by
    intro m
    funext ω
    rfl
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hprob1 : IsProbDist (fun g ↦ P.real {ω | ξ 1 ω = g}) :=
    isProbDist_law_real P (hξ_aemeas 1)
  have hirr : (convMatrix P (ξ 1)).IsIrreducible :=
    (distConvMatrix_tendsto_completeConsensus hprob1 (hξ_supp 1)).2.2.1.isIrreducible
  have hind12 : IndepFun (X 1) (ξ 2) P :=
    indepFun_process_succ P hξ_aemeas hξ_indep hX_one hX_succ 1
  have hmul12 : convMatrix P (X 1 * ξ 2) = convMatrix P (X 1) * convMatrix P (ξ 2) :=
    convMatrix_mul_of_indepFun P (aemeasurable_process P hξ_aemeas hX_one hX_succ 1)
      (hξ_aemeas 2) hind12
  have hlim := limiting_distribution_uniform P hξ_aemeas hξ_indep hξ_ident hξ_supp hX_one hX_succ
  refine ⟨ℕ+ → Equiv.Perm (Fin 3), inferInstance, P, inferInstance, ξ, X,
    by omega, hirr, hξ_aemeas, hξ_indep, hξ_ident, hξ_supp, hX_one, hX_succ,
    hind12, hmul12, hlim.2.1, ?_⟩
  simpa [hcard] using hlim.2.2.1

/-- **Counterexample without full support on $\mathbb{Z}/2\mathbb{Z}$**: dropping the full-support
hypothesis `∀ g, 0 < P.real {ω | ξ m ω = g}` causes convergence to the uniform distribution (or any
limiting law) to fail. Specifically, if each i.i.d. $\xi_m$ is deterministically the non-identity
element `Multiplicative.ofAdd (1 : ZMod 2)`, then $X_m$ alternates deterministically between `1` and
`Multiplicative.ofAdd 1`, so `P.real {ω | X m ω = 1}` oscillates between `0` and `1` and does
not converge to any real limit. -/
theorem witness_zmod2_alternating_nonconv :
    let _ : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ X : ℕ+ → Ω → Multiplicative (ZMod 2)),
      (∀ m : ℕ+, AEMeasurable (ξ m) P) ∧
      iIndepFun ξ P ∧
      (∀ m : ℕ+, IdentDistrib (ξ m) (ξ 1) P P) ∧
      X 1 = ξ 1 ∧
      (∀ m : ℕ+, X (m + 1) = X m * ξ (m + 1)) ∧
      ∀ L : ℝ, ¬ Tendsto (fun m : ℕ+ ↦ P.real {ω | X m ω = (1 : Multiplicative (ZMod 2))})
        atTop (𝓝 L) := by
  let _ : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤
  let g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let P : Measure Unit := Measure.dirac ()
  have : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  let ξ : ℕ+ → Unit → Multiplicative (ZMod 2) := fun _ _ ↦ g1
  let X : ℕ+ → Unit → Multiplicative (ZMod 2) := fun m _ ↦ g1 ^ (m : ℕ)
  have hξ_meas : ∀ m : ℕ+, Measurable (ξ m) := fun _ ↦ measurable_const
  have hξ_aemeas : ∀ m : ℕ+, AEMeasurable (ξ m) P := fun m ↦ (hξ_meas m).aemeasurable
  have hξ_indep : iIndepFun ξ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s S _
    by_cases hmem : ∀ i ∈ s, g1 ∈ S i
    · have hpre : (⋂ i ∈ s, ξ i ⁻¹' S i) = Set.univ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true, ξ]
        exact hmem
      have hprod : ∏ i ∈ s, P (ξ i ⁻¹' S i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hi_pre : ξ i ⁻¹' S i = Set.univ := by ext _; simp [ξ, hmem i hi]
          rw [hi_pre, measure_univ]
      rw [hpre, measure_univ, hprod]
    · push Not at hmem
      obtain ⟨i₀, hi₀, hi₀_not⟩ := hmem
      have hpre : (⋂ i ∈ s, ξ i ⁻¹' S i) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall]
        exact ⟨i₀, hi₀, hi₀_not⟩
      have hzero : P (ξ i₀ ⁻¹' S i₀) = 0 := by
        have hi₀_pre : ξ i₀ ⁻¹' S i₀ = ∅ := by ext _; simp [ξ, hi₀_not]
        rw [hi₀_pre, measure_empty]
      rw [hpre, measure_empty, (Finset.prod_eq_zero (f := fun i ↦ P (ξ i ⁻¹' S i)) hi₀ hzero).symm]
  have hξ_ident : ∀ m : ℕ+, IdentDistrib (ξ m) (ξ 1) P P := fun m ↦
    ⟨hξ_aemeas m, hξ_aemeas 1, rfl⟩
  have hX_one : X 1 = ξ 1 := by funext _; simp [X, ξ]
  have hX_succ : ∀ m : ℕ+, X (m + 1) = X m * ξ (m + 1) := fun m ↦ by
    funext _
    change g1 ^ ((m : ℕ) + 1) = g1 ^ (m : ℕ) * g1
    rw [pow_succ]
  have hg1_sq : g1 ^ 2 = 1 := by decide
  have hg1_ne : g1 ≠ 1 := by decide
  have hnot : ∀ L : ℝ,
      ¬ Tendsto (fun m : ℕ+ ↦ P.real {ω | X m ω = (1 : Multiplicative (ZMod 2))})
        atTop (𝓝 L) := by
    intro L hlim
    have heven : Tendsto
        (fun k : ℕ ↦ P.real {ω | X ⟨2 * k + 2, Nat.succ_pos _⟩ ω = 1}) atTop (𝓝 L) := by
      have hsub : Tendsto (fun k : ℕ ↦ (⟨2 * k + 2, Nat.succ_pos _⟩ : ℕ+)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N.1, fun k hk ↦ by change N.1 ≤ 2 * k + 2; omega⟩
      exact hlim.comp hsub
    have heven_const :
        (fun k : ℕ ↦ P.real {ω | X ⟨2 * k + 2, Nat.succ_pos _⟩ ω = 1}) = fun _ ↦ (1 : ℝ) := by
      ext k
      have hpow : g1 ^ (2 * k + 2) = 1 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, hg1_sq, one_pow]
      have hset : {ω : Unit | X ⟨2 * k + 2, Nat.succ_pos _⟩ ω = 1} = Set.univ := by
        ext ω; simp [X, hpow]
      rw [hset, probReal_univ]
    have hodd : Tendsto
        (fun k : ℕ ↦ P.real {ω | X ⟨2 * k + 1, Nat.succ_pos _⟩ ω = 1}) atTop (𝓝 L) := by
      have hsub : Tendsto (fun k : ℕ ↦ (⟨2 * k + 1, Nat.succ_pos _⟩ : ℕ+)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N.1, fun k hk ↦ by change N.1 ≤ 2 * k + 1; omega⟩
      exact hlim.comp hsub
    have hodd_const :
        (fun k : ℕ ↦ P.real {ω | X ⟨2 * k + 1, Nat.succ_pos _⟩ ω = 1}) = fun _ ↦ (0 : ℝ) := by
      ext k
      have hpow : g1 ^ (2 * k + 1) = g1 := by
        rw [pow_succ, pow_mul, hg1_sq, one_pow, one_mul]
      have hset : {ω : Unit | X ⟨2 * k + 1, Nat.succ_pos _⟩ ω = 1} = ∅ := by
        ext ω; simp [X, hpow, hg1_ne]
      rw [hset, measureReal_empty]
    rw [heven_const] at heven
    rw [hodd_const] at hodd
    have hL1 : (1 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds heven
    have hL0 : (0 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hodd
    linarith
  exact ⟨Unit, inferInstance, P, inferInstance, ξ, X,
    hξ_aemeas, hξ_indep, hξ_ident, hX_one, hX_succ, hnot⟩

end Witnesses

end Papers.arxiv_2307_00332
