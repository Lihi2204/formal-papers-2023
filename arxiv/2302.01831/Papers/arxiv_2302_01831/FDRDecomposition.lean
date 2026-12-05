module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Marie-Laure Martin,
   "Trade-off between predictive performance and FDR control for high-dimensional Gaussian model
   selection", arXiv:2302.01831, https://arxiv.org/abs/2302.01831. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01831.Model

import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Non-Asymptotic FDR Factorization and Predictive Risk Decomposition

This module formalizes under standard Lean axioms the residual norm-squared difference
identities, almost-sure injectivity of the penalized least-squares criterion under isotropic
Gaussian noise, selector invariance of false discovery rate and predictive error, the exact
non-asymptotic factorization of the false discovery rate into data-free and data-dependent Gaussian
probabilities, positivity and large-penalty asymptotics of the over-selection factor, and the
predictive risk difference decomposition from Perrine Lacroix and Marie-Laure Martin, *Trade-off
between predictive performance and FDR control for high-dimensional Gaussian model selection*
(`arXiv:2302.01831`, `Revision_ArXiv.tex`).

## Main declarations

- `norm_sub_olsEstimator_sq_sub_of_le`, `norm_sub_olsEstimator_sq_sub_of_ge`: exact Parseval
  expressions for differences of squared least-squares residuals across nested models.
- `crit_nestedModel_lt_iff_of_lt`, `crit_nestedModel_lt_iff_of_gt`: characterizations of strict
  criterion comparisons between `nestedModel X r` and `nestedModel X l` in an adapted orthonormal
  basis.
- `ae_injOn_crit`, `ae_eq_selectedModel_of_isMin`, `fdr_eq_fdr_selectedModel_of_isMin`,
  `expectedPredError_eq_expectedPredError_selectedModel_of_isMin`: almost-sure injectivity of
  `crit` on `modelCollection X` under Gaussian noise and almost-sure uniqueness of empirical
  criterion minimizers.
- `fdr_selectedModel_eq_sum_prob_crit_of_ae_injOn`, `fdr_selectedModel_eq_sum_prob_crit`:
  decomposition of the false discovery rate of `selectedModel` over strict criterion-minimality
  events.
- `termP_eq_prob_iid`, `fdr_selectedModel_eq_sum_termP_mul_termQ`,
  `fdr_selectedModel_eq_sum_termP_mul_termQ_of_isOrderedSupport`: independent standard Gaussian
  representation of `termP` and non-asymptotic factorization of the false discovery rate into
  `termP` and `termQ`.
- `termP_pos`, `tendsto_termP_atTop`: strict positivity of `termP q r K` for `K > 0` and
  convergence to `1` as `K → +∞`.
- `memLp_response_two`, `memLp_designVec_olsEstimator_selectedModel_two`,
  `expectedPredError_selectedModel_sub_eq`: square-integrability of the Gaussian response and
  penalized least-squares fits, and the exact predictive risk difference identity with reference
  constant `2`.

## Source correspondence

-  (Eq. (3.1)) and Subsection 6.1:
  `fdr_selectedModel_eq_sum_prob_crit_of_ae_injOn`, `fdr_selectedModel_eq_sum_prob_crit`,
  `ae_injOn_crit`, `ae_eq_selectedModel_of_isMin`.
- ,  (Eq. (3.2)), and  (Eq. (3.3)):
  `termP_eq_prob_iid`, `fdr_selectedModel_eq_sum_termP_mul_termQ`,
  `fdr_selectedModel_eq_sum_termP_mul_termQ_of_isOrderedSupport`, `termP_pos`,
  `tendsto_termP_atTop`.
-  (Eq. (4.1)): `expectedPredError_selectedModel_sub_eq`.
-  (Lemma 6.1) and  (Lemma 6.2):
  `norm_sub_olsEstimator_sq_sub_of_le`, `norm_sub_olsEstimator_sq_sub_of_ge`,
  `crit_nestedModel_lt_iff_of_lt`, `crit_nestedModel_lt_iff_of_gt`.
-/

public section

open Filter MeasureTheory Matrix WithLp Module Submodule ProbabilityTheory
open scoped RealInnerProductSpace Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2302_01831

section FDRDecomposition

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Matrix (Fin n) (Fin p) ℝ} {βStar : Fin p → ℝ}

/-! ### Part 1: Residual Norm-Squared Differences and Criterion Comparisons -/

/-- For `l ≤ r ≤ min n p` and an adapted orthonormal basis `u`, the difference of squared
least-squares residuals between `nestedModel X r` and `nestedModel X l` equals minus the sum of
squared basis projections `⟪y, u k⟫²` over `l ≤ k < r`. -/
theorem norm_sub_olsEstimator_sq_sub_of_le (hX : LinearIndependent ℝ (firstCol X))
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u) {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ min n p)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖y - designVec X (olsEstimator X y (nestedModel X r))‖ ^ 2 -
        ‖y - designVec X (olsEstimator X y (nestedModel X l))‖ ^ 2 =
      - ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < r), ⟪y, u k⟫ ^ 2 := by
  have hl : l ≤ min n p := hlr.trans hr
  rw [designVec_olsEstimator hX (nestedModel_mem_modelCollection X hr) y,
    designVec_olsEstimator hX (nestedModel_mem_modelCollection X hl) y,
    norm_sub_starProjection_nestedModel_sq hu hr y,
    norm_sub_starProjection_nestedModel_sq hu hl y]
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < r)
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ))
  have hunion : Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ)) = S₁ ∪ S₂ := by
    ext k; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]; intro k _ h₁ h₂; omega
  rw [hunion, Finset.sum_union hdisj]
  ring

/-- For `r ≤ l ≤ min n p` and an adapted orthonormal basis `u`, the difference of squared
least-squares residuals between `nestedModel X r` and `nestedModel X l` equals the sum of squared
basis projections `⟪y, u k⟫²` over `r ≤ k < l`. -/
theorem norm_sub_olsEstimator_sq_sub_of_ge (hX : LinearIndependent ℝ (firstCol X))
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u) {r l : ℕ} (hrl : r ≤ l) (hl : l ≤ min n p)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖y - designVec X (olsEstimator X y (nestedModel X r))‖ ^ 2 -
        ‖y - designVec X (olsEstimator X y (nestedModel X l))‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < l), ⟪y, u k⟫ ^ 2 := by
  have h := norm_sub_olsEstimator_sq_sub_of_le hX hu hrl hl y
  linarith

/-- For `l < r ≤ min n p` and an adapted orthonormal basis `u`, `nestedModel X r` has strictly
smaller penalized criterion than `nestedModel X l` if and only if the sum of squared projections
`⟪y, u k⟫²` over `l ≤ k < r` exceeds `K σ² (r - l)`. -/
theorem crit_nestedModel_lt_iff_of_lt (hX : LinearIndependent ℝ (firstCol X))
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u) {σ K : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {l r : ℕ} (hlr : l < r) (hr : r ≤ min n p) :
    crit X σ K y (nestedModel X r) < crit X σ K y (nestedModel X l) ↔
      K * σ ^ 2 * ((r : ℝ) - (l : ℝ)) <
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < r), ⟪y, u k⟫ ^ 2 := by
  have hl : l ≤ min n p := hlr.le.trans hr
  have hdiff := norm_sub_olsEstimator_sq_sub_of_le hX hu hlr.le hr y
  rw [crit_def, crit_def, penalty_def, penalty_def,
    modelDim_nestedModel hX hr, modelDim_nestedModel hX hl]
  constructor <;> intro h <;> linarith

/-- For `r < l ≤ min n p` and an adapted orthonormal basis `u`, `nestedModel X r` has strictly
smaller penalized criterion than `nestedModel X l` if and only if the sum of squared projections
`⟪y, u k⟫²` over `r ≤ k < l` is strictly less than `K σ² (l - r)`. -/
theorem crit_nestedModel_lt_iff_of_gt (hX : LinearIndependent ℝ (firstCol X))
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u) {σ K : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {r l : ℕ} (hrl : r < l) (hl : l ≤ min n p) :
    crit X σ K y (nestedModel X r) < crit X σ K y (nestedModel X l) ↔
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < l), ⟪y, u k⟫ ^ 2) <
        K * σ ^ 2 * ((l : ℝ) - (r : ℝ)) := by
  have hr : r ≤ min n p := hrl.le.trans hl
  have hdiff := norm_sub_olsEstimator_sq_sub_of_ge hX hu hrl.le hl y
  rw [crit_def, crit_def, penalty_def, penalty_def,
    modelDim_nestedModel hX hr, modelDim_nestedModel hX hl]
  constructor <;> intro h <;> linarith

/-! ### Part 2: Almost-Sure Criterion Injectivity and Selector Invariance -/

private theorem gaussianReal_sq_eq_null {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    gaussianReal μ v {t : ℝ | t ^ 2 = c} = 0 := by
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  have hsub : {t : ℝ | t ^ 2 = c} ⊆ {Real.sqrt c} ∪ {-Real.sqrt c} := fun t ht ↦ by
    change t ^ 2 = c at ht
    have hc : 0 ≤ c := ht ▸ sq_nonneg t
    have hsq : t ^ 2 = Real.sqrt c ^ 2 := by rw [ht, Real.sq_sqrt hc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact Or.inl (Set.mem_singleton_iff.2 h)
    · exact Or.inr (Set.mem_singleton_iff.2 h)
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨measure_singleton _, measure_singleton _⟩

private theorem prob_crit_eq_zero_of_lt (hX : LinearIndependent ℝ (firstCol X))
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (K : ℝ)
    {l r : ℕ} (hlr : l < r) (hr : r ≤ min n p) :
    P {ω | crit X σ K (Y ω) (nestedModel X r) = crit X σ K (Y ω) (nestedModel X l)} = 0 := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hl : l ≤ min n p := hlr.le.trans hr
  have hl_n : l < n := lt_of_lt_of_le hlr (hr.trans (Nat.min_le_left n p))
  let k₀ : Fin n := ⟨l, hl_n⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < r)
  have hk₀_mem : k₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ k₀, le_rfl, hlr⟩
  let U : Ω → ℝ := fun ω ↦ ⟪Y ω, u k₀⟫
  let V : Ω → ℝ := fun ω ↦
    K * σ ^ 2 * ((r : ℝ) - (l : ℝ)) - ∑ k ∈ S.erase k₀, ⟪Y ω, u k⟫ ^ 2
  have hset_eq : {ω | crit X σ K (Y ω) (nestedModel X r) = crit X σ K (Y ω) (nestedModel X l)} =
      {ω | (U ω) ^ 2 = V ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, U, V]
    have hdiff := norm_sub_olsEstimator_sq_sub_of_le hX hu hlr.le hr (Y ω)
    have hsplit := Finset.add_sum_erase S (fun k ↦ ⟪Y ω, u k⟫ ^ 2) hk₀_mem
    rw [crit_def, crit_def, penalty_def, penalty_def,
      modelDim_nestedModel hX hr, modelDim_nestedModel hX hl]
    constructor <;> intro h <;> linarith
  let T : Finset (Fin n) := S.erase k₀
  have hdisj : Disjoint ({k₀} : Finset (Fin n)) T :=
    Finset.disjoint_singleton_left.2 (Finset.notMem_erase k₀ S)
  have hind_tuple := (iIndepFun_inner_response hε u hY).indepFun_finset₀ {k₀} T hdisj
    (fun k ↦ (hasLaw_inner_response hε u hY k).aemeasurable)
  let g₁ : (({k₀} : Finset (Fin n)) → ℝ) → ℝ :=
    fun z ↦ z ⟨k₀, Finset.mem_singleton_self k₀⟩
  let g₂ : (T → ℝ) → ℝ :=
    fun z ↦ K * σ ^ 2 * ((r : ℝ) - (l : ℝ)) - ∑ i : T, (z i) ^ 2
  have hg₁ : Measurable g₁ := measurable_pi_apply _
  have hg₂ : Measurable g₂ :=
    measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2)
  have hUV_indep : IndepFun U V P := by
    have hcomp := hind_tuple.comp hg₁ hg₂
    have h1 : g₁ ∘ (fun ω (i : ({k₀} : Finset (Fin n))) ↦ ⟪Y ω, u i⟫) = U := rfl
    have h2 : g₂ ∘ (fun ω (i : T) ↦ ⟪Y ω, u i⟫) = V := by
      ext ω; simp only [Function.comp_apply, g₂, V, T]
      rw [Finset.sum_coe_sort (S.erase k₀) (fun k ↦ ⟪Y ω, u k⟫ ^ 2)]
    rwa [h1, h2] at hcomp
  have hU_law := hasLaw_inner_response hε u hY k₀
  have hV_aemeas : AEMeasurable V P :=
    aemeasurable_const.sub (Finset.aemeasurable_fun_sum T fun k _ ↦
      (hasLaw_inner_response hε u hY k).aemeasurable.pow_const 2)
  have hV_law : HasLaw V (P.map V) P := hasLaw_map hV_aemeas
  have : IsProbabilityMeasure (P.map V) := hV_law.isProbabilityMeasure_iff.1 inferInstance
  have hprod_law := hUV_indep.hasLaw_prod hU_law hV_law
  have hE_meas : MeasurableSet {x : ℝ × ℝ | x.1 ^ 2 = x.2} :=
    (isClosed_eq (continuous_fst.pow 2) continuous_snd).measurableSet
  have hv_ne : Real.toNNReal (σ ^ 2) ≠ 0 := by
    intro h0
    have hle : σ ^ 2 ≤ 0 := Real.toNNReal_eq_zero.1 h0
    linarith [sq_pos_of_pos hσ]
  rw [hset_eq]
  change P {ω | (fun x : ℝ × ℝ ↦ x.1 ^ 2 = x.2) (U ω, V ω)} = 0
  rw [hprod_law.measure_eq hE_meas, Measure.prod_apply_symm hE_meas]
  convert lintegral_zero with c
  exact gaussianReal_sq_eq_null hv_ne c

/-- Under isotropic Gaussian noise with `σ > 0` and full-rank leading columns `firstCol X`, the
penalized least-squares criterion `crit X σ K (Y ω)` is almost surely injective on
`modelCollection X` for every constant `K : ℝ`. -/
theorem ae_injOn_crit (hX : LinearIndependent ℝ (firstCol X))
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (K : ℝ) :
    ∀ᵐ ω ∂P, Set.InjOn (crit X σ K (Y ω)) (modelCollection X) := by
  obtain ⟨u, hu⟩ := exists_isAdaptedOrthonormalBasis hX
  have hall : ∀ᵐ ω ∂P, ∀ l ∈ Finset.Iic (min n p), ∀ r ∈ Finset.Iic (min n p),
      l < r → crit X σ K (Y ω) (nestedModel X r) ≠ crit X σ K (Y ω) (nestedModel X l) := by
    rw [eventually_all_finset]
    intro l _
    rw [eventually_all_finset]
    intro r hr_mem
    by_cases hlr : l < r
    · rw [ae_iff]
      simpa [hlr] using
        prob_crit_eq_zero_of_lt hX hu hσ hε hY K hlr (Finset.mem_Iic.1 hr_mem)
    · exact Eventually.of_forall fun _ h ↦ absurd h hlr
  filter_upwards [hall] with ω hω m₁ hm₁ m₂ hm₂ hEq
  rcases mem_modelCollection_iff.1 hm₁ with ⟨r₁, hr₁, rfl⟩
  rcases mem_modelCollection_iff.1 hm₂ with ⟨r₂, hr₂, rfl⟩
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd hEq.symm (hω r₁ (Finset.mem_Iic.2 hr₁) r₂ (Finset.mem_Iic.2 hr₂) hlt)
  · rfl
  · exact absurd hEq (hω r₂ (Finset.mem_Iic.2 hr₂) r₁ (Finset.mem_Iic.2 hr₁) hgt)

/-- When `crit X σ K y` is injective on `modelCollection X`, any model `m ∈ modelCollection X`
minimizing `crit X σ K y` over `modelCollection X` coincides with `selectedModel X σ K y`. -/
theorem eq_selectedModel_of_injOn_of_isMin {σ K : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {m : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hinj : Set.InjOn (crit X σ K y) (modelCollection X))
    (hm : m ∈ modelCollection X)
    (hmin : ∀ m' ∈ modelCollection X, crit X σ K y m ≤ crit X σ K y m') :
    m = selectedModel X σ K y :=
  hinj hm (selectedModel_mem X σ K y) <|
    le_antisymm (hmin _ (selectedModel_mem X σ K y)) (crit_selectedModel_le X σ K y hm)

/-- Under almost-sure injectivity of `crit X σ K (Y ω)` on `modelCollection X`, any random model
selector `mHat` that almost surely takes values in `modelCollection X` and minimizes `crit`
coincides almost surely with `selectedModel X σ K (Y ·)`. -/
theorem ae_eq_selectedModel_of_isMin {Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ}
    (hinj : ∀ᵐ ω ∂P, Set.InjOn (crit X σ K (Y ω)) (modelCollection X))
    {mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hmHat : ∀ᵐ ω ∂P, mHat ω ∈ modelCollection X ∧
      ∀ m ∈ modelCollection X, crit X σ K (Y ω) (mHat ω) ≤ crit X σ K (Y ω) m) :
    mHat =ᵐ[P] fun ω ↦ selectedModel X σ K (Y ω) := by
  filter_upwards [hinj, hmHat] with ω hω_inj ⟨hω_mem, hω_min⟩
  exact eq_selectedModel_of_injOn_of_isMin hω_inj hω_mem hω_min

/-- Under almost-sure injectivity of `crit X σ K (Y ω)` on `modelCollection X`, any almost-sure
criterion minimizer `mHat` in `modelCollection X` has the same false discovery rate as
`selectedModel X σ K (Y ·)`. -/
theorem fdr_eq_fdr_selectedModel_of_isMin {Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ}
    (hinj : ∀ᵐ ω ∂P, Set.InjOn (crit X σ K (Y ω)) (modelCollection X))
    {mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hmHat : ∀ᵐ ω ∂P, mHat ω ∈ modelCollection X ∧
      ∀ m ∈ modelCollection X, crit X σ K (Y ω) (mHat ω) ≤ crit X σ K (Y ω) m) :
    fdr P X βStar mHat = fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) := by
  rw [fdr_def, fdr_def]
  exact integral_congr_ae <|
    (ae_eq_selectedModel_of_isMin hinj hmHat).mono fun ω hω ↦ by dsimp only; rw [hω]

/-- Under almost-sure injectivity of `crit X σ K (Y ω)` on `modelCollection X`, any almost-sure
criterion minimizer `mHat` in `modelCollection X` has the same expected squared prediction error as
`selectedModel X σ K (Y ·)`. -/
theorem expectedPredError_eq_expectedPredError_selectedModel_of_isMin
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ}
    (hinj : ∀ᵐ ω ∂P, Set.InjOn (crit X σ K (Y ω)) (modelCollection X))
    {mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hmHat : ∀ᵐ ω ∂P, mHat ω ∈ modelCollection X ∧
      ∀ m ∈ modelCollection X, crit X σ K (Y ω) (mHat ω) ≤ crit X σ K (Y ω) m) :
    expectedPredError P X Y mHat =
      expectedPredError P X Y (fun ω ↦ selectedModel X σ K (Y ω)) := by
  rw [expectedPredError_def, expectedPredError_def]
  exact integral_congr_ae <|
    (ae_eq_selectedModel_of_isMin hinj hmHat).mono fun ω hω ↦ by dsimp only; rw [hω]

/-! ### Part 3: FDR Criterion-Event Expression and Non-Asymptotic Factorization -/

private theorem measurableSet_strictMinCrit (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ) (r : ℕ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin n) | ∀ l ≤ min n p, l ≠ r →
      crit X σ K y (nestedModel X r) < crit X σ K y (nestedModel X l)} := by
  have hEq : {y : EuclideanSpace ℝ (Fin n) | ∀ l ≤ min n p, l ≠ r →
      crit X σ K y (nestedModel X r) < crit X σ K y (nestedModel X l)} =
        ⋂ l ∈ (Finset.Iic (min n p)).erase r,
          {y | crit X σ K y (nestedModel X r) < crit X σ K y (nestedModel X l)} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase, Finset.mem_Iic]
    exact ⟨fun h l ⟨hne, hl⟩ ↦ h l hl hne, fun h l hl hne ↦ h l ⟨hne, hl⟩⟩
  rw [hEq]
  exact Finset.measurableSet_biInter _ fun l _ ↦
    measurableSet_lt (measurable_crit X σ K _) (measurable_crit X σ K _)

/-- Under almost-sure injectivity of `crit` on `modelCollection X` and `trueModel X βStar ∈ ℳ`,
the false discovery rate of `selectedModel X σ K (Y ·)` decomposes over `r ∈ [D_{m*} + 1, min n p]`
as the weighted sum of strict criterion-minimality probabilities. -/
theorem fdr_selectedModel_eq_sum_prob_crit_of_ae_injOn [IsProbabilityMeasure P]
    (hX : LinearIndependent ℝ (firstCol X)) (hmStar : trueModel X βStar ∈ modelCollection X)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY_meas : AEMeasurable Y P) {σ K : ℝ}
    (hinj : ∀ᵐ ω ∂P, Set.InjOn (crit X σ K (Y ω)) (modelCollection X)) :
    fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) =
      ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
          P.real {ω | ∀ l ≤ min n p, l ≠ r →
            crit X σ K (Y ω) (nestedModel X r) < crit X σ K (Y ω) (nestedModel X l)} := by
  let d := modelDim (trueModel X βStar)
  let A : ℕ → Set Ω := fun r ↦ {ω | ∀ l ≤ min n p, l ≠ r →
    crit X σ K (Y ω) (nestedModel X r) < crit X σ K (Y ω) (nestedModel X l)}
  have hA_null : ∀ r : ℕ, NullMeasurableSet (A r) P := fun r ↦
    hY_meas.nullMeasurableSet_preimage (measurableSet_strictMinCrit X σ K r)
  have hae : (fun ω ↦ fdp X βStar (selectedModel X σ K (Y ω))) =ᵐ[P] fun ω ↦
      ∑ r ∈ Finset.Icc (d + 1) (min n p),
        (A r).indicator (fun _ : Ω ↦ ((r : ℝ) - (d : ℝ)) / (r : ℝ)) ω := by
    filter_upwards [hinj] with ω hω_inj
    let r₀ := selectedIndex X σ K (Y ω)
    have hr₀ : r₀ ≤ min n p := selectedIndex_le_min X σ K (Y ω)
    have hmem_iff : ∀ {r : ℕ}, r ≤ min n p → (ω ∈ A r ↔ r₀ = r) := fun {r} hr ↦ by
      change (∀ l ≤ min n p, l ≠ r →
        crit X σ K (Y ω) (nestedModel X r) < crit X σ K (Y ω) (nestedModel X l)) ↔ r₀ = r
      rw [← selectedModel_eq_iff_of_injOn hX σ K hω_inj hr, selectedModel_def,
        nestedModel_eq_iff hX hr₀ hr]
    by_cases hdr₀ : r₀ ≤ d
    · rw [selectedModel_def, fdp_nestedModel_of_le hX hmStar hdr₀]; symm
      refine Finset.sum_eq_zero fun r hr_mem ↦ ?_
      have hr_bounds := Finset.mem_Icc.1 hr_mem
      have hnot : ω ∉ A r := by rw [hmem_iff hr_bounds.2]; omega
      exact Set.indicator_of_notMem hnot (fun _ : Ω ↦ ((r : ℝ) - (d : ℝ)) / (r : ℝ))
    · push Not at hdr₀
      have hr₀_mem : r₀ ∈ Finset.Icc (d + 1) (min n p) := Finset.mem_Icc.2 ⟨hdr₀, hr₀⟩
      rw [selectedModel_def, fdp_nestedModel_of_gt hX hmStar hdr₀ hr₀,
        Finset.sum_eq_single r₀]
      · exact (Set.indicator_of_mem ((hmem_iff hr₀).2 rfl)
          (fun _ : Ω ↦ ((r₀ : ℝ) - (d : ℝ)) / (r₀ : ℝ))).symm
      · intro r hr_mem hne
        have hnot : ω ∉ A r := (hmem_iff (Finset.mem_Icc.1 hr_mem).2).not.2 hne.symm
        exact Set.indicator_of_notMem hnot (fun _ : Ω ↦ ((r : ℝ) - (d : ℝ)) / (r : ℝ))
      · intro hnot; exact absurd hr₀_mem hnot
  rw [fdr_def, integral_congr_ae hae, integral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_indicator₀ (hA_null r), setIntegral_const, smul_eq_mul, mul_comm]
  · intro r _
    exact (integrable_const _).integrableOn.integrable_indicator₀ (hA_null r)

/-- Under isotropic Gaussian noise with `σ > 0`, full-rank leading columns `firstCol X`, and
`trueModel X βStar ∈ modelCollection X`, the false discovery rate of `selectedModel X σ K (Y ·)`
equals the weighted sum of strict criterion-minimality probabilities for every `K : ℝ`. -/
theorem fdr_selectedModel_eq_sum_prob_crit (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (K : ℝ) :
    fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) =
      ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
          P.real {ω | ∀ l ≤ min n p, l ≠ r →
            crit X σ K (Y ω) (nestedModel X r) < crit X σ K (Y ω) (nestedModel X l)} := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hY_meas : AEMeasurable Y P :=
    (aemeasurable_const.add hε.aemeasurable).congr (Eventually.of_forall fun ω ↦ (hY ω).symm)
  exact fdr_selectedModel_eq_sum_prob_crit_of_ae_injOn hX hmStar hY_meas
    (ae_injOn_crit hX hσ hε hY K)

/-- For `r ≤ q` and any mutually independent family `Z : Fin (q - r) → Ω' → ℝ` of standard Gaussian
random variables `𝒩(0, 1)`, the probability that `∑_{i < l - r} Z_i² < K (l - r)` for all
`l ∈ [r + 1, q]` equals `termP q r K`. -/
theorem termP_eq_prob_iid {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {q r : ℕ} (hrq : r ≤ q) (K : ℝ)
    {Z : Fin (q - r) → Ω' → ℝ} (hZ_indep : iIndepFun Z P')
    (hZ_law : ∀ i : Fin (q - r), HasLaw (Z i) (gaussianReal 0 1) P') :
    P'.real {ω' | ∀ l ∈ Finset.Icc (r + 1) q,
      (∑ i ∈ Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < l - r), (Z i ω') ^ 2) <
        K * ((l : ℝ) - (r : ℝ))} = termP q r K := by
  have hpi : HasLaw (fun ω' i ↦ Z i ω')
      (Measure.pi fun _ : Fin (q - r) ↦ gaussianReal 0 1) P' := hZ_indep.hasLaw_pi hZ_law
  let E : Set (Fin (q - r) → ℝ) := {z | ∀ l ∈ Finset.Icc (r + 1) q,
    (∑ i ∈ Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < l - r), (z i) ^ 2) <
      K * ((l : ℝ) - (r : ℝ))}
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋂ l ∈ Finset.Icc (r + 1) q, {z : Fin (q - r) → ℝ |
        (∑ i ∈ Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < l - r), (z i) ^ 2) <
          K * ((l : ℝ) - (r : ℝ))} := by
      ext z; simp [E]
    rw [hEq]
    exact Finset.measurableSet_biInter _ fun l _ ↦ measurableSet_lt
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2) measurable_const
  exact (hpi.measureReal_eq (p := fun z ↦ z ∈ E) hE_meas).trans (termP_eq_Icc hrq K).symm

private theorem sum_filter_sq_div_eq {q r l : ℕ} (hrq : r ≤ q) (hl : l ≤ q)
    (y : EuclideanSpace ℝ (Fin n))
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (hqn : q ≤ n) (σ : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < l - r),
        (⟪y, u ⟨r + i.1, by omega⟩⟫ / σ) ^ 2) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < l),
        ⟪y, u k⟫ ^ 2) / σ ^ 2 := by
  rw [Finset.sum_div]
  let f : Fin (q - r) → Fin n := fun i ↦ ⟨r + i.1, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    Fin.ext (by have := Fin.mk.inj h; omega)
  let emb : Fin (q - r) ↪ Fin n := ⟨f, hf_inj⟩
  have hmap : (Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < l - r)).map emb =
      Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < l) := by
    ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb, f]
    constructor
    · rintro ⟨i, hi, rfl⟩; change r ≤ r + i.1 ∧ r + i.1 < l; omega
    · rintro ⟨hrk, hkl⟩
      exact ⟨⟨k.1 - r, by omega⟩, show k.1 - r < l - r by omega,
        Fin.ext (show r + (k.1 - r) = k.1 by omega)⟩
  rw [← hmap, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ div_pow _ _ 2

private theorem prob_strictMinCrit_eq_termP_mul_termQ
    (hX : LinearIndependent ℝ (firstCol X)) (hmStar : trueModel X βStar ∈ modelCollection X)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (K : ℝ)
    {r : ℕ} (hdr : modelDim (trueModel X βStar) < r) (hr : r ≤ min n p) :
    P.real {ω | ∀ l ≤ min n p, l ≠ r →
      crit X σ K (Y ω) (nestedModel X r) < crit X σ K (Y ω) (nestedModel X l)} =
        termP (min n p) r K * termQ P Y u σ K r := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let q := min n p
  let SQ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < r)
  let SP : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < q)
  have hdisj : Disjoint SQ SP := by rw [Finset.disjoint_filter]; intro k _ h₁ h₂; omega
  have hind := (iIndepFun_inner_response hε u hY).indepFun_finset₀ SQ SP hdisj
    (fun k ↦ (hasLaw_inner_response hε u hY k).aemeasurable)
  let TQ : Ω → (SQ → ℝ) := fun ω i ↦ ⟪Y ω, u i⟫
  let TP : Ω → (SP → ℝ) := fun ω i ↦ ⟪Y ω, u i⟫
  let MQ : Set (SQ → ℝ) := {z | ∀ l < r, K * σ ^ 2 * ((r : ℝ) - (l : ℝ)) <
    ∑ i ∈ Finset.univ.filter (fun i : SQ ↦ l ≤ (i.1 : ℕ)), (z i) ^ 2}
  let MP : Set (SP → ℝ) := {z | ∀ l ∈ Finset.Icc (r + 1) q,
    (∑ i ∈ Finset.univ.filter (fun i : SP ↦ (i.1 : ℕ) < l), (z i) ^ 2) <
      K * σ ^ 2 * ((l : ℝ) - (r : ℝ))}
  have hMQ_meas : MeasurableSet MQ := by
    have hEq : MQ = ⋂ l ∈ Finset.Iio r, {z : SQ → ℝ | K * σ ^ 2 * ((r : ℝ) - (l : ℝ)) <
        ∑ i ∈ Finset.univ.filter (fun i : SQ ↦ l ≤ (i.1 : ℕ)), (z i) ^ 2} := by
      ext z; simp [MQ]
    rw [hEq]
    exact Finset.measurableSet_biInter _ fun l _ ↦ measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2)
  have hMP_meas : MeasurableSet MP := by
    have hEq : MP = ⋂ l ∈ Finset.Icc (r + 1) q, {z : SP → ℝ |
        (∑ i ∈ Finset.univ.filter (fun i : SP ↦ (i.1 : ℕ) < l), (z i) ^ 2) <
          K * σ ^ 2 * ((l : ℝ) - (r : ℝ))} := by
      ext z; simp [MP]
    rw [hEq]
    exact Finset.measurableSet_biInter _ fun l _ ↦ measurableSet_lt
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2) measurable_const
  have hsumQ : ∀ (ω : Ω) (l : ℕ),
      (∑ i ∈ Finset.univ.filter (fun i : SQ ↦ l ≤ (i.1 : ℕ)), (TQ ω i) ^ 2) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < r), ⟪Y ω, u k⟫ ^ 2 := by
    intro ω l
    let embQ : SQ ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : (Finset.univ.filter (fun i : SQ ↦ l ≤ (i.1 : ℕ))).map embQ =
        Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < r) := by
      ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embQ, SQ]
      exact ⟨fun ⟨i, hi, hk⟩ ↦ ⟨hk ▸ hi, hk ▸ (Finset.mem_filter.1 i.2).2⟩,
        fun ⟨hlk, hkr⟩ ↦ ⟨⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hkr⟩⟩, hlk, rfl⟩⟩
    rw [← hmap, Finset.sum_map]; rfl
  have hsumP : ∀ (ω : Ω) {l : ℕ}, l ≤ q →
      (∑ i ∈ Finset.univ.filter (fun i : SP ↦ (i.1 : ℕ) < l), (TP ω i) ^ 2) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < l), ⟪Y ω, u k⟫ ^ 2 := by
    intro ω l hlq
    let embP : SP ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : (Finset.univ.filter (fun i : SP ↦ (i.1 : ℕ) < l)).map embP =
        Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < l) := by
      ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embP, SP]
      exact ⟨fun ⟨i, hi, hk⟩ ↦ ⟨hk ▸ (Finset.mem_filter.1 i.2).2.1, hk ▸ hi⟩,
        fun ⟨hrk, hkl⟩ ↦ ⟨⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hrk, hkl.trans_le hlq⟩⟩,
          hkl, rfl⟩⟩
    rw [← hmap, Finset.sum_map]; rfl
  have hpreQ : TQ ⁻¹' MQ = {ω | ∀ l < r, K * σ ^ 2 * ((r : ℝ) - (l : ℝ)) <
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < r), ⟪Y ω, u k⟫ ^ 2} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, MQ, hsumQ ω]
  have hpreP : TP ⁻¹' MP = {ω | ∀ l ∈ Finset.Icc (r + 1) q,
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < l), ⟪Y ω, u k⟫ ^ 2) <
        K * σ ^ 2 * ((l : ℝ) - (r : ℝ))} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_Icc, MP]
    exact ⟨fun h l hl ↦ hsumP ω hl.2 ▸ h l hl, fun h l hl ↦ (hsumP ω hl.2).symm ▸ h l hl⟩
  have hevent : {ω | ∀ l ≤ q, l ≠ r →
      crit X σ K (Y ω) (nestedModel X r) < crit X σ K (Y ω) (nestedModel X l)} =
        TQ ⁻¹' MQ ∩ TP ⁻¹' MP := by
    rw [hpreQ, hpreP]; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_Icc]
    constructor
    · intro h
      refine ⟨fun l hlr ↦ (crit_nestedModel_lt_iff_of_lt hX hu hlr hr).1
          (h l (hlr.le.trans hr) hlr.ne),
        fun l ⟨hrl, hlq⟩ ↦ (crit_nestedModel_lt_iff_of_gt hX hu hrl hlq).1 (h l hlq (by omega))⟩
    · rintro ⟨hQ, hP⟩ l hlq hne
      rcases lt_or_gt_of_ne hne with hlr | hrl
      · exact (crit_nestedModel_lt_iff_of_lt hX hu hlr hr).2 (hQ l hlr)
      · exact (crit_nestedModel_lt_iff_of_gt hX hu hrl hlq).2 (hP l ⟨hrl, hlq⟩)
  have hmul : P.real (TQ ⁻¹' MQ ∩ TP ⁻¹' MP) = P.real (TQ ⁻¹' MQ) * P.real (TP ⁻¹' MP) := by
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul MQ MP hMQ_meas hMP_meas,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change P.real {ω | ∀ l ≤ q, l ≠ r →
    crit X σ K (Y ω) (nestedModel X r) < crit X σ K (Y ω) (nestedModel X l)} = _
  rw [hevent, hmul, mul_comm]
  congr 1
  · rw [hpreP]
    have hqn : q ≤ n := Nat.min_le_left n p
    let embZ : Fin (q - r) → Fin n := fun i ↦ ⟨r + i.1, by omega⟩
    have hembZ_inj : Function.Injective embZ := fun a b h ↦
      Fin.ext (by have := Fin.mk.inj h; omega)
    let Z : Fin (q - r) → Ω → ℝ := fun i ω ↦ ⟪Y ω, u (embZ i)⟫ / σ
    have hZ_indep : iIndepFun Z P :=
      (iIndepFun_inner_response_div hε u hY).precomp hembZ_inj
    have hZ_law : ∀ i : Fin (q - r), HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦
      hasLaw_inner_response_div_of_modelDim_le hX hσ hε hu hmStar hY
        (show modelDim (trueModel X βStar) ≤ r + i.1 by omega)
    rw [← termP_eq_prob_iid hr K hZ_indep hZ_law]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Z, embZ]
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    refine forall_congr' fun l ↦ imp_congr_right fun hl ↦ ?_
    rw [sum_filter_sq_div_eq hr hl.2 (Y ω) u hqn σ, div_lt_iff₀ hσ2]
    constructor <;> intro h <;> linarith
  · rw [hpreQ, termQ_def]

/-- Exact non-asymptotic factorization of the false discovery rate of `selectedModel X σ K (Y ·)`
under isotropic Gaussian noise (`σ > 0`), full-rank leading columns `firstCol X`,
`trueModel X βStar ∈ modelCollection X`, and an adapted orthonormal basis `u` into the product of
the data-free Gaussian factor `termP` and data-dependent factor `termQ`. -/
theorem fdr_selectedModel_eq_sum_termP_mul_termQ (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (K : ℝ) :
    fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) =
      ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
          termP (min n p) r K * termQ P Y u σ K r := by
  rw [fdr_selectedModel_eq_sum_prob_crit hX hmStar hσ hε hY K]
  refine Finset.sum_congr rfl fun r hr_mem ↦ ?_
  rcases Finset.mem_Icc.1 hr_mem with ⟨hdr, hr⟩
  rw [prob_strictMinCrit_eq_termP_mul_termQ hX hmStar hu hσ hε hY K hdr hr, mul_assoc]

/-- Specialization of `fdr_selectedModel_eq_sum_termP_mul_termQ` directly under the ordered
variable support assumption `IsOrderedSupport βStar`. -/
theorem fdr_selectedModel_eq_sum_termP_mul_termQ_of_isOrderedSupport
    (hX : LinearIndependent ℝ (firstCol X)) (hord : IsOrderedSupport βStar)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (K : ℝ) :
    fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) =
      ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
          termP (min n p) r K * termQ P Y u σ K r :=
  fdr_selectedModel_eq_sum_termP_mul_termQ hX
    (trueModel_mem_modelCollection_of_isOrderedSupport hX hord) hu hσ hε hY K

/-- Non-asymptotic false discovery rate factorization for any random model selector `mHat` that
almost surely belongs to `modelCollection X` and minimizes `crit X σ K (Y ω)`. -/
theorem fdr_eq_sum_termP_mul_termQ_of_isMin (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) {K : ℝ}
    {mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hmHat : ∀ᵐ ω ∂P, mHat ω ∈ modelCollection X ∧
      ∀ m ∈ modelCollection X, crit X σ K (Y ω) (mHat ω) ≤ crit X σ K (Y ω) m) :
    fdr P X βStar mHat =
      ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
          termP (min n p) r K * termQ P Y u σ K r := by
  rw [fdr_eq_fdr_selectedModel_of_isMin (ae_injOn_crit hX hσ hε hY K) hmHat,
    fdr_selectedModel_eq_sum_termP_mul_termQ hX hmStar hu hσ hε hY K]

/-! ### Part 4: Positivity and Large-Penalty Limit of `termP` -/

private theorem card_filter_lt_le (d m : ℕ) :
    (Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m)).card ≤ m := by
  have hsub : (Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m)).image Fin.val ⊆
      Finset.range m := by
    intro a ha
    rcases Finset.mem_image.1 ha with ⟨i, hi, rfl⟩
    exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
  calc (Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m)).card
      = ((Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m)).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

private theorem pow_gaussianReal_Ioo_le_termP {q r : ℕ} {K : ℝ} (hK : 0 < K) :
    ((gaussianReal 0 1).real (Set.Ioo (-Real.sqrt K) (Real.sqrt K))) ^ (q - r) ≤
      termP q r K := by
  let I : Set ℝ := Set.Ioo (-Real.sqrt K) (Real.sqrt K)
  let B : Set (Fin (q - r) → ℝ) := Set.univ.pi fun _ ↦ I
  have hsub : B ⊆ {z : Fin (q - r) → ℝ | ∀ m : ℕ, 1 ≤ m → m ≤ q - r →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < m), (z i) ^ 2) <
        K * (m : ℝ)} := by
    intro z hz m hm1 hm2
    let F : Finset (Fin (q - r)) := Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < m)
    have hF_ne : F.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm1⟩⟩
    have hsq_lt : ∀ i ∈ F, (z i) ^ 2 < K := fun i _ ↦ by
      rcases hz i (Set.mem_univ i) with ⟨hlo, hhi⟩
      have habs : |z i| < Real.sqrt K := abs_lt.2 ⟨hlo, hhi⟩
      calc (z i) ^ 2 = |z i| ^ 2 := (sq_abs _).symm
        _ < (Real.sqrt K) ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
        _ = K := Real.sq_sqrt hK.le
    have hcard : (F.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (card_filter_lt_le (q - r) m)
    calc ∑ i ∈ F, (z i) ^ 2 < ∑ _ ∈ F, K := Finset.sum_lt_sum_of_nonempty hF_ne hsq_lt
      _ = (F.card : ℝ) * K := by simp
      _ ≤ K * (m : ℝ) := by nlinarith
  have hB_eq : (Measure.pi fun _ : Fin (q - r) ↦ gaussianReal 0 1).real B =
      ((gaussianReal 0 1).real I) ^ (q - r) := by
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def]
  rw [termP_def, ← hB_eq]
  exact measureReal_mono hsub

/-- For every `q, r : ℕ` and `K > 0`, the over-selection factor `termP q r K` is strictly
positive. -/
theorem termP_pos {q r : ℕ} {K : ℝ} (hK : 0 < K) : 0 < termP q r K := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hvol : volume (Set.Ioo (-Real.sqrt K) (Real.sqrt K)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hmeas_ne : gaussianReal 0 1 (Set.Ioo (-Real.sqrt K) (Real.sqrt K)) ≠ 0 :=
    fun h0 ↦ hvol (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
  have hreal_pos : 0 < (gaussianReal 0 1).real (Set.Ioo (-Real.sqrt K) (Real.sqrt K)) :=
    ENNReal.toReal_pos hmeas_ne (measure_ne_top _ _)
  exact (pow_pos hreal_pos (q - r)).trans_le (pow_gaussianReal_Ioo_le_termP hK)

private theorem cdf_sub_cdf_le_measureReal_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x : ℝ} (hx : 0 < x) :
    cdf μ (x / 2) - cdf μ (-x) ≤ μ.real (Set.Ioo (-x) x) := by
  have hle : -x ≤ x / 2 := by linarith
  have hunion : Set.Iic (x / 2) = Set.Iic (-x) ∪ Set.Ioc (-x) (x / 2) :=
    (Set.Iic_union_Ioc_eq_Iic hle).symm
  have hdisj : Disjoint (Set.Iic (-x)) (Set.Ioc (-x) (x / 2)) :=
    Set.disjoint_left.2 fun a ha₁ ha₂ ↦ not_lt_of_ge ha₁ ha₂.1
  have hadd : cdf μ (x / 2) = cdf μ (-x) + μ.real (Set.Ioc (-x) (x / 2)) := by
    rw [cdf_eq_real, cdf_eq_real, hunion, measureReal_union hdisj measurableSet_Ioc]
  have hsub : Set.Ioc (-x) (x / 2) ⊆ Set.Ioo (-x) x :=
    fun a ⟨h₁, h₂⟩ ↦ ⟨h₁, by linarith⟩
  have hle_meas : μ.real (Set.Ioc (-x) (x / 2)) ≤ μ.real (Set.Ioo (-x) x) :=
    measureReal_mono hsub
  linarith

/-- For every `q, r : ℕ`, `termP q r K → 1` as `K → +∞`. -/
theorem tendsto_termP_atTop (q r : ℕ) : Tendsto (termP q r) atTop (nhds 1) := by
  let μ : Measure ℝ := gaussianReal 0 1
  let lb : ℝ → ℝ := fun K ↦ (cdf μ (Real.sqrt K / 2) - cdf μ (-Real.sqrt K)) ^ (q - r)
  have hsqrt_half : Tendsto (fun K : ℝ ↦ Real.sqrt K / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos Real.tendsto_sqrt_atTop
  have hsqrt_neg : Tendsto (fun K : ℝ ↦ -Real.sqrt K) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp Real.tendsto_sqrt_atTop
  have hlb_lim : Tendsto lb atTop (nhds 1) := by
    have hdiff : Tendsto (fun K : ℝ ↦ cdf μ (Real.sqrt K / 2) - cdf μ (-Real.sqrt K))
        atTop (nhds (1 - 0)) :=
      (tendsto_cdf_atTop μ |>.comp hsqrt_half).sub (tendsto_cdf_atBot μ |>.comp hsqrt_neg)
    rw [sub_zero] at hdiff
    simpa [lb, one_pow] using hdiff.pow (q - r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
    have hmono : cdf μ (-Real.sqrt K) ≤ cdf μ (Real.sqrt K / 2) :=
      monotone_cdf μ (by linarith)
    have hbase_le : cdf μ (Real.sqrt K / 2) - cdf μ (-Real.sqrt K) ≤
        μ.real (Set.Ioo (-Real.sqrt K) (Real.sqrt K)) :=
      cdf_sub_cdf_le_measureReal_Ioo hs
    exact (pow_le_pow_left₀ (sub_nonneg.2 hmono) hbase_le (q - r)).trans
      (pow_gaussianReal_Ioo_le_termP hK)
  · exact Eventually.of_forall fun K ↦ termP_le_one q r K

/-! ### Part 5: Square-Integrability and Predictive Risk Difference Decomposition -/

private theorem continuous_designVec (X : Matrix (Fin n) (Fin p) ℝ) : Continuous (designVec X) := by
  let L : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := designVec X
      map_add' := designVec_add X
      map_smul' := designVec_smul X }
  exact L.continuous_of_finiteDimensional

private theorem norm_starProjection_le (m : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ‖m.starProjection y‖ ≤ ‖y‖ := by
  have hsplit : y = (y - m.starProjection y) + m.starProjection y := by abel
  have hortho : ⟪y - m.starProjection y, m.starProjection y⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero y _ (Submodule.starProjection_apply_mem m y)
  have hsq : ‖m.starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have hEq : ‖y‖ ^ 2 = ‖y - m.starProjection y‖ ^ 2 + ‖m.starProjection y‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, hortho]; ring
    linarith [sq_nonneg ‖y - m.starProjection y‖]
  nlinarith [norm_nonneg (m.starProjection y), norm_nonneg y]

/-- Under isotropic Gaussian noise `ε ∼ gaussianNoiseLaw n σ`, the response vector
`Y = X β* + ε` belongs to `L²(P)`. -/
theorem memLp_response_two {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) : MemLp Y 2 P := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hε_lp : MemLp ε 2 P := hε.memLp IsGaussian.memLp_two_id
  have hc_lp : MemLp (fun _ : Ω ↦ designVec X βStar) 2 P := memLp_const (designVec X βStar)
  exact (hc_lp.add hε_lp).ae_eq (Eventually.of_forall fun ω ↦ (hY ω).symm)

/-- Under full-rank leading columns `firstCol X` and Gaussian noise, the selected least-squares
fit `ω ↦ designVec X (olsEstimator X (Y ω) (selectedModel X σ c (Y ω)))` belongs to `L²(P)` for
every penalty constant `c : ℝ`. -/
theorem memLp_designVec_olsEstimator_selectedModel_two (hX : LinearIndependent ℝ (firstCol X))
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (c : ℝ) :
    MemLp (fun ω ↦ designVec X (olsEstimator X (Y ω) (selectedModel X σ c (Y ω)))) 2 P := by
  have hY_lp : MemLp Y 2 P := memLp_response_two hε hY
  have hmeas_map : Measurable (fun y ↦ designVec X (olsEstimator X y (selectedModel X σ c y))) :=
    (continuous_designVec X).measurable.comp (measurable_olsEstimator_selectedModel X σ c)
  have haesm : AEStronglyMeasurable
      (fun ω ↦ designVec X (olsEstimator X (Y ω) (selectedModel X σ c (Y ω)))) P :=
    (hmeas_map.comp_aemeasurable hY_lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine hY_lp.mono haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [designVec_olsEstimator hX (selectedModel_mem X σ c (Y ω)) (Y ω)]
  exact norm_starProjection_le _ _

private theorem norm_sub_sq_sub_norm_sub_sq_eq (y a u v : EuclideanSpace ℝ (Fin n)) :
    ‖y - u‖ ^ 2 - ‖y - v‖ ^ 2 = ‖a - u‖ ^ 2 - ‖a - v‖ ^ 2 - 2 * ⟪a - y, v - u⟫ := by
  have hu_split : y - u = (y - a) + (a - u) := by abel
  have hv_split : y - v = (y - a) + (a - v) := by abel
  have hinner : ⟪y - a, a - u⟫ - ⟪y - a, a - v⟫ = -⟪a - y, v - u⟫ := by
    rw [← inner_sub_right]
    have h1 : (a - u) - (a - v) = v - u := by abel
    have h2 : y - a = -(a - y) := by abel
    rw [h1, h2, inner_neg_left]
  rw [hu_split, hv_split, norm_add_sq_real, norm_add_sq_real]
  linarith

private theorem integrable_norm_pow_two_of_memLp {f : Ω → EuclideanSpace ℝ (Fin n)}
    (hf : MemLp f 2 P) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  have hf' : MemLp f ((2 : ℕ) : ℝ≥0∞) P := hf
  exact hf'.integrable_norm_pow two_ne_zero

private theorem integrable_inner_of_memLp_two {u v : Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) : Integrable (fun ω ↦ ⟪u ω, v ω⟫) P := by
  have hEq : (fun ω ↦ ⟪u ω, v ω⟫) =
      fun ω ↦ (1 / 2 : ℝ) * (‖(u + v) ω‖ ^ 2 - ‖u ω‖ ^ 2 - ‖v ω‖ ^ 2) := by
    ext ω; dsimp only [Pi.add_apply]; rw [norm_add_sq_real]; ring
  rw [hEq]
  have h1 := integrable_norm_pow_two_of_memLp (hu.add hv)
  have h2 := integrable_norm_pow_two_of_memLp hu
  have h3 := integrable_norm_pow_two_of_memLp hv
  exact ((h1.sub h2).sub h3).const_mul (1 / 2 : ℝ)

/-- Exact predictive risk difference decomposition for penalized least-squares model selection with
reference constant `2`: for any `K, K' : ℝ`, the difference in expected squared prediction error
between `selectedModel X σ K (Y ·)` and `selectedModel X σ K' (Y ·)` decomposes into the difference
of expected squared distances from the `K = 2` fit minus twice the cross-inner-product expectation.
-/
theorem expectedPredError_selectedModel_sub_eq (hX : LinearIndependent ℝ (firstCol X))
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (K K' : ℝ) :
    expectedPredError P X Y (fun ω ↦ selectedModel X σ K (Y ω)) -
        expectedPredError P X Y (fun ω ↦ selectedModel X σ K' (Y ω)) =
      (∫ ω, ‖designVec X (olsEstimator X (Y ω) (selectedModel X σ 2 (Y ω))) -
          designVec X (olsEstimator X (Y ω) (selectedModel X σ K (Y ω)))‖ ^ 2 ∂P) -
      (∫ ω, ‖designVec X (olsEstimator X (Y ω) (selectedModel X σ 2 (Y ω))) -
          designVec X (olsEstimator X (Y ω) (selectedModel X σ K' (Y ω)))‖ ^ 2 ∂P) -
      2 * ∫ ω, ⟪designVec X (olsEstimator X (Y ω) (selectedModel X σ 2 (Y ω))) - Y ω,
          designVec X (olsEstimator X (Y ω) (selectedModel X σ K' (Y ω))) -
            designVec X (olsEstimator X (Y ω) (selectedModel X σ K (Y ω)))⟫ ∂P := by
  let fit : ℝ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun c ω ↦ designVec X (olsEstimator X (Y ω) (selectedModel X σ c (Y ω)))
  have hY_lp : MemLp Y 2 P := memLp_response_two hε hY
  have hK_lp : MemLp (fit K) 2 P := memLp_designVec_olsEstimator_selectedModel_two hX hε hY K
  have hK'_lp : MemLp (fit K') 2 P := memLp_designVec_olsEstimator_selectedModel_two hX hε hY K'
  have h2_lp : MemLp (fit 2) 2 P := memLp_designVec_olsEstimator_selectedModel_two hX hε hY 2
  have hint_YK : Integrable (fun ω ↦ ‖Y ω - fit K ω‖ ^ 2) P :=
    integrable_norm_pow_two_of_memLp (hY_lp.sub hK_lp)
  have hint_YK' : Integrable (fun ω ↦ ‖Y ω - fit K' ω‖ ^ 2) P :=
    integrable_norm_pow_two_of_memLp (hY_lp.sub hK'_lp)
  have hint_2K : Integrable (fun ω ↦ ‖fit 2 ω - fit K ω‖ ^ 2) P :=
    integrable_norm_pow_two_of_memLp (h2_lp.sub hK_lp)
  have hint_2K' : Integrable (fun ω ↦ ‖fit 2 ω - fit K' ω‖ ^ 2) P :=
    integrable_norm_pow_two_of_memLp (h2_lp.sub hK'_lp)
  have hint_inner : Integrable (fun ω ↦ ⟪fit 2 ω - Y ω, fit K' ω - fit K ω⟫) P :=
    integrable_inner_of_memLp_two (h2_lp.sub hY_lp) (hK'_lp.sub hK_lp)
  rw [expectedPredError_def, expectedPredError_def]
  change (∫ ω, ‖Y ω - fit K ω‖ ^ 2 ∂P) - (∫ ω, ‖Y ω - fit K' ω‖ ^ 2 ∂P) =
    (∫ ω, ‖fit 2 ω - fit K ω‖ ^ 2 ∂P) - (∫ ω, ‖fit 2 ω - fit K' ω‖ ^ 2 ∂P) -
      2 * ∫ ω, ⟪fit 2 ω - Y ω, fit K' ω - fit K ω⟫ ∂P
  rw [← integral_sub hint_YK hint_YK']
  have hpt : (fun ω ↦ ‖Y ω - fit K ω‖ ^ 2 - ‖Y ω - fit K' ω‖ ^ 2) = fun ω ↦
      (‖fit 2 ω - fit K ω‖ ^ 2 - ‖fit 2 ω - fit K' ω‖ ^ 2) -
        2 * ⟪fit 2 ω - Y ω, fit K' ω - fit K ω⟫ := by
    ext ω; exact norm_sub_sq_sub_norm_sub_sq_eq (Y ω) (fit 2 ω) (fit K ω) (fit K' ω)
  have hsub1 := integral_sub (hint_2K.sub hint_2K') (hint_inner.const_mul 2)
  dsimp only [Pi.sub_apply] at hsub1
  have hsub2 := integral_sub hint_2K hint_2K'
  rw [hpt]
  exact hsub1.trans (by rw [hsub2, integral_const_mul])

/-- Under full-rank leading columns `firstCol X` and Gaussian noise, the observable estimated
difference in predictions `ω ↦ estimatedDiffPR X σ K (Y ω)` is integrable for every `K : ℝ`. -/
theorem integrable_estimatedDiffPR (hX : LinearIndependent ℝ (firstCol X))
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (K : ℝ) :
    Integrable (fun ω ↦ estimatedDiffPR X σ K (Y ω)) P := by
  have h2_lp := memLp_designVec_olsEstimator_selectedModel_two hX hε hY 2
  have hK_lp := memLp_designVec_olsEstimator_selectedModel_two hX hε hY K
  have hint := integrable_norm_pow_two_of_memLp (h2_lp.sub hK_lp)
  simp_rw [estimatedDiffPR_eq_norm_sq]
  exact hint.const_mul (1 / (n : ℝ))

end FDRDecomposition

end Papers.arxiv_2302_01831
