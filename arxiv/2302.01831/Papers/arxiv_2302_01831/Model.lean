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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Gaussian Linear Regression Model, Nested Model Selection, and FDR Foundations

This module formalizes under standard Lean axioms the Gaussian linear regression model, nested
linear model collection, constrained least-squares minimization and canonical estimator, penalized
selection criterion, predictive risk, false discovery proportion and false discovery rate, adapted
orthonormal bases, non-asymptotic factorization probabilities, data-driven hyperparameter
calibration, and isotropic Gaussian basis-projection laws from Perrine Lacroix and Marie-Laure
Martin, *Trade-off between predictive performance and FDR control for high-dimensional Gaussian
model selection* (`arXiv:2302.01831`, `Revision_ArXiv.tex`).

## Main declarations

- `designCol`, `firstCol`, `designVec`: design columns and linear predictor `X β` in `ℝⁿ`.
- `nestedModel`, `modelCollection`, `modelDim`, `trueModel`, `IsOrderedSupport`: nested models
  `m_r`, collection `ℳ = {m_0, …, m_q}` (`q = min(n, p)`), dimension `D_m`, true model `m*`, and
  ordered variable support.
- `IsAdaptedOrthonormalBasis`, `exists_isAdaptedOrthonormalBasis`,
  `exists_isAdaptedOrthonormalBasis_of_orthonormal`: orthonormal bases adapted to `m_1 ⊆ ⋯ ⊆ m_q`.
- `olsMinimizers`, `olsEstimator`: constrained OLS minimizers onto `m` and support-restricted
  estimator achieving `X β̂_m = Π_m Y`, with uniqueness for `p ≤ n` and non-uniqueness for `n < p`.
- `penalty`, `crit`, `selectedIndex`, `selectedModel`: penalty `K σ² D_m`, criterion `crit_K(m)`,
  and measurable selected model `m̂(K)`.
- `predictiveRisk`, `expectedPredError`, `varsInModel`, `falsePositives`, `fdp`, `fdr`: predictive
  risk, false positives, false discovery proportion, and false discovery rate.
- `termP`, `termQ`, `estimatedDiffPR`, `calibratedSetI1`, `calibratedSetI2`, `calibrateKGrid`:
  factorization probabilities `P_r(K)`, `Q_r(K, β*, σ²)` and observable `K`-calibration quantities.
- `gaussianNoiseLaw`, `hasLaw_inner_basis_pi`, `iIndepFun_inner_response`, `hasLaw_inner_response`:
  isotropic Gaussian noise law `𝒩(0, σ² I_n)` and independent basis-projection laws.

## Source correspondence

-  (Eq. (1.1)): `gaussianNoiseLaw`, `iIndepFun_inner_response`,
  `hasLaw_inner_response`.
-  (Eq. (1.4)): `penalty`.
-  (Eq. (2.1)): `nestedModel`, `modelCollection`, `modelDim`,
  `trueModel`, `IsOrderedSupport`.
- Section 2 OLS display (lines 237–240): `olsMinimizers`, `olsEstimator`.
-  (Eq. (2.2)): `crit`, `selectedIndex`, `selectedModel`.
-  (Eq. (2.3)) and FDP/FDR: `predictiveRisk`, `expectedPredError`,
  `varsInModel`, `falsePositives`, `fdp`, `fdr`.
-  and  (Eq. (3.3)): `IsAdaptedOrthonormalBasis`,
  `termP`, `termQ`.
-  (Eq. (4.2)) and  (Algorithm 1): `estimatedDiffPR`,
  `calibratedSetI1`, `calibratedSetI2`, `calibrateKGrid`.

## Formalization Notes

- In `arXiv:2302.01831` (`Revision_ArXiv.tex`, Section 2, lines 237–240), `\hat{\beta}_m` is
  written over unconstrained `\{\beta \in \mathbb{R}^p : X\beta \in m\}` and stated to be unique
  for each `m \in \mathcal{M}`. Uniqueness in `\mathbb{R}^p` holds when `p \le n`
  (`olsMinimizers_eq_singleton_of_le`), whereas for `n < p` `\ker(X) \ne \{0\}` yields infinitely
  many minimizers (`exists_ne_mem_olsMinimizers_of_lt`,
  `olsMinimizers_nonunique_fin2_fin3_witness`). The fitted projection `X\hat{\beta}_m = \Pi_m Y` is
  always unique (`designVec_eq_starProjection_of_mem_olsMinimizers`), and `olsEstimator` gives the
  unique minimizer supported on the first `q` coordinates
  (`eq_olsEstimator_of_mem_olsMinimizers_of_support`).
-/

public section

open MeasureTheory Matrix WithLp Module Submodule ProbabilityTheory
open scoped RealInnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2302_01831

section ModelFoundations

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Matrix (Fin n) (Fin p) ℝ} {βStar : Fin p → ℝ}
variable {y : EuclideanSpace ℝ (Fin n)} {m : Submodule ℝ (EuclideanSpace ℝ (Fin n))}

/-! ### Part 1: Design Vectors, Nested Model Collection, True Model, and Adapted Basis -/

/-- The `j`-th column of the `n × p` design matrix `X` in `EuclideanSpace ℝ (Fin n)`. -/
def designCol (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ X i j)
theorem designCol_def (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    designCol X j = WithLp.toLp 2 (fun i ↦ X i j) := by rfl
@[simp, grind =] theorem designCol_apply (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (i : Fin n) :
    designCol X j i = X i j := by rfl

/-- The `j`-th column among the first `min n p` columns of `X` in `EuclideanSpace ℝ (Fin n)`. -/
def firstCol (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin (min n p)) : EuclideanSpace ℝ (Fin n) :=
  designCol X ⟨j.1, j.2.trans_le (Nat.min_le_right n p)⟩
theorem firstCol_def (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin (min n p)) :
    firstCol X j = designCol X ⟨j.1, j.2.trans_le (Nat.min_le_right n p)⟩ := by rfl
@[simp, grind =] theorem firstCol_apply (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin (min n p))
    (i : Fin n) : firstCol X j i = X i ⟨j.1, j.2.trans_le (Nat.min_le_right n p)⟩ := by rfl

/-- The linear predictor `X β` viewed as a vector in `EuclideanSpace ℝ (Fin n)`. -/
def designVec (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (X *ᵥ β)
theorem designVec_def (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) :
    designVec X β = WithLp.toLp 2 (X *ᵥ β) := by rfl
@[simp, grind =] theorem designVec_apply (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (i : Fin n) : designVec X β i = (X *ᵥ β) i := by rfl
@[simp] theorem designVec_zero (X : Matrix (Fin n) (Fin p) ℝ) : designVec X 0 = 0 := by
  ext i; simp [designVec]
@[simp] theorem designVec_add (X : Matrix (Fin n) (Fin p) ℝ) (β₁ β₂ : Fin p → ℝ) :
    designVec X (β₁ + β₂) = designVec X β₁ + designVec X β₂ := by
  ext i; simp [designVec, mulVec_add]
@[simp] theorem designVec_smul (X : Matrix (Fin n) (Fin p) ℝ) (c : ℝ) (β : Fin p → ℝ) :
    designVec X (c • β) = c • designVec X β := by ext i; simp [designVec, mulVec_smul]
@[simp] theorem designVec_neg (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) :
    designVec X (-β) = -designVec X β := by ext i; simp [designVec, mulVec_neg]
@[simp] theorem designVec_sub (X : Matrix (Fin n) (Fin p) ℝ) (β₁ β₂ : Fin p → ℝ) :
    designVec X (β₁ - β₂) = designVec X β₁ - designVec X β₂ := by
  ext i; simp [designVec, mulVec_sub]

/-- Linear map `β ↦ designVec X β` from `Fin p → ℝ` to `EuclideanSpace ℝ (Fin n)`. -/
private def designVecLinearMap (X : Matrix (Fin n) (Fin p) ℝ) :
    (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := designVec X
  map_add' := designVec_add X
  map_smul' := designVec_smul X

theorem designVec_eq_sum_smul (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) :
    designVec X β = ∑ j : Fin p, β j • designCol X j := by
  ext i; simp [designVec, mulVec, dotProduct, mul_comm]

theorem norm_sub_designVec_sq (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : Fin p → ℝ) : ‖y - designVec X β‖ ^ 2 = ∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

theorem designVec_eq_sum_firstCol (X : Matrix (Fin n) (Fin p) ℝ) {β : Fin p → ℝ}
    (hβ : ∀ k : Fin p, min n p ≤ (k : ℕ) → β k = 0) :
    designVec X β =
      ∑ j : Fin (min n p), β ⟨j.1, j.2.trans_le (Nat.min_le_right n p)⟩ • firstCol X j := by
  rw [designVec_eq_sum_smul]
  let emb : Fin (min n p) ↪ Fin p :=
    ⟨fun j ↦ ⟨j.1, j.2.trans_le (Nat.min_le_right n p)⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hmap : ∑ j : Fin (min n p), β ⟨j.1, j.2.trans_le (Nat.min_le_right n p)⟩ • firstCol X j =
      ∑ k ∈ Finset.univ.map emb, β k • designCol X k := by
    rw [Finset.sum_map]; rfl
  rw [hmap]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  have hge : min n p ≤ (k : ℕ) := by
    by_contra hlt; push Not at hlt
    exact hk (Finset.mem_map.2 ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)
  simp [hβ k hge]

/-- The `r`-th nested linear subspace `m_r = Span(X_1, …, X_r)` of `EuclideanSpace ℝ (Fin n)`. -/
def nestedModel (X : Matrix (Fin n) (Fin p) ℝ) (r : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {designCol X j | (j : Fin p) (_ : (j : ℕ) < r)}
theorem nestedModel_def (X : Matrix (Fin n) (Fin p) ℝ) (r : ℕ) :
    nestedModel X r = Submodule.span ℝ {designCol X j | (j : Fin p) (_ : (j : ℕ) < r)} := by rfl

/-- The deterministic nested collection `ℳ = {m_0, m_1, …, m_{min n p}}`. -/
noncomputable def modelCollection (X : Matrix (Fin n) (Fin p) ℝ) :
    Finset (Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
  @Finset.image _ _ (Classical.decEq _) (nestedModel X) (Finset.Iic (min n p))
theorem modelCollection_def (X : Matrix (Fin n) (Fin p) ℝ) : modelCollection X =
    @Finset.image _ _ (Classical.decEq _) (nestedModel X) (Finset.Iic (min n p)) := by rfl

/-- The dimension `D_m = dim(m)` of a linear model `m ⊆ ℝⁿ`. -/
noncomputable def modelDim (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℕ := Module.finrank ℝ m
theorem modelDim_def (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    modelDim m = Module.finrank ℝ m := by rfl

/-- The true linear model `m* = Span{X_j : β*_j ≠ 0}` generated by the active columns. -/
def trueModel (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {designCol X j | (j : Fin p) (_ : βStar j ≠ 0)}
theorem trueModel_def (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) :
    trueModel X βStar = Submodule.span ℝ {designCol X j | (j : Fin p) (_ : βStar j ≠ 0)} := by rfl

/-- Ordered-variable support condition: active indices precede inactive indices. -/
def IsOrderedSupport (βStar : Fin p → ℝ) : Prop :=
  ∀ i j : Fin p, i ≤ j → βStar j ≠ 0 → βStar i ≠ 0
theorem isOrderedSupport_def (βStar : Fin p → ℝ) :
    IsOrderedSupport βStar = (∀ i j : Fin p, i ≤ j → βStar j ≠ 0 → βStar i ≠ 0) := by rfl
@[simp, grind =] theorem isOrderedSupport_iff :
    IsOrderedSupport βStar ↔ ∀ i j : Fin p, i ≤ j → βStar j ≠ 0 → βStar i ≠ 0 := by rfl

@[simp] theorem nestedModel_zero (X : Matrix (Fin n) (Fin p) ℝ) : nestedModel X 0 = ⊥ := by
  simp [nestedModel]

theorem nestedModel_mono (X : Matrix (Fin n) (Fin p) ℝ) {r l : ℕ} (hrl : r ≤ l) :
    nestedModel X r ≤ nestedModel X l := by
  exact Submodule.span_mono fun _ ⟨j, hj, hEq⟩ ↦ ⟨j, hj.trans_le hrl, hEq⟩

theorem nestedModel_eq_span_firstCol (X : Matrix (Fin n) (Fin p) ℝ) {r : ℕ} (hr : r ≤ min n p) :
    nestedModel X r =
      Submodule.span ℝ {firstCol X j | (j : Fin (min n p)) (_ : (j : ℕ) < r)} := by
  rw [nestedModel_def]; congr 1; ext v
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j.1, hj.trans_le hr⟩, hj, h⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨⟨j.1, j.2.trans_le (Nat.min_le_right n p)⟩, hj, h⟩⟩

theorem nestedModel_mem_modelCollection (X : Matrix (Fin n) (Fin p) ℝ) {r : ℕ}
    (hr : r ≤ min n p) : nestedModel X r ∈ modelCollection X := by
  classical
  change nestedModel X r ∈ (Finset.Iic (min n p)).image (nestedModel X)
  exact Finset.mem_image.2 ⟨r, Finset.mem_Iic.2 hr, rfl⟩

theorem modelCollection_nonempty (X : Matrix (Fin n) (Fin p) ℝ) : (modelCollection X).Nonempty :=
  ⟨nestedModel X 0, nestedModel_mem_modelCollection X (Nat.zero_le _)⟩

@[simp, grind =] theorem mem_modelCollection_iff :
    m ∈ modelCollection X ↔ ∃ r ≤ min n p, m = nestedModel X r := by
  classical
  change m ∈ (Finset.Iic (min n p)).image (nestedModel X) ↔ _
  simp only [Finset.mem_image, Finset.mem_Iic]
  exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, h.symm⟩, fun ⟨r, hr, h⟩ ↦ ⟨r, hr, h.symm⟩⟩

theorem modelDim_le (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : modelDim m ≤ n := by
  rw [modelDim_def]; exact (Submodule.finrank_le m).trans (by simp)
@[simp] theorem modelDim_bot : modelDim (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = 0 := by
  simp [modelDim]

private theorem nestedModel_eq_span_range_fin (X : Matrix (Fin n) (Fin p) ℝ) {r : ℕ}
    (hr : r ≤ min n p) : nestedModel X r =
      Submodule.span ℝ (Set.range fun k : Fin r ↦ firstCol X ⟨k.1, k.2.trans_le hr⟩) := by
  rw [nestedModel_eq_span_firstCol X hr]; congr 1; ext v
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j.1, hj⟩, h⟩, fun ⟨k, h⟩ ↦ ⟨⟨k.1, k.2.trans_le hr⟩, k.2, h⟩⟩

theorem modelDim_nestedModel_le (X : Matrix (Fin n) (Fin p) ℝ) {r : ℕ} (hr : r ≤ min n p) :
    modelDim (nestedModel X r) ≤ r := by
  rw [modelDim_def, nestedModel_eq_span_range_fin X hr]
  exact (finrank_range_le_card (R := ℝ) _).trans (by simp)

theorem modelDim_le_min_of_mem (hm : m ∈ modelCollection X) : modelDim m ≤ min n p := by
  rcases mem_modelCollection_iff.1 hm with ⟨r, hr, rfl⟩
  exact (modelDim_nestedModel_le X hr).trans hr

theorem modelDim_nestedModel (hX : LinearIndependent ℝ (firstCol X)) {r : ℕ} (hr : r ≤ min n p) :
    modelDim (nestedModel X r) = r := by
  rw [modelDim_def, nestedModel_eq_span_range_fin X hr]
  let emb : Fin r → Fin (min n p) := fun k ↦ ⟨k.1, k.2.trans_le hr⟩
  have hli := hX.comp emb fun a b h ↦ Fin.ext (Fin.mk.inj h)
  simpa [Function.comp_def, emb] using finrank_span_eq_card hli

theorem nestedModel_injOn (hX : LinearIndependent ℝ (firstCol X)) :
    Set.InjOn (nestedModel X) (Set.Iic (min n p)) := fun r hr l hl hEq ↦ by
  have hdim := congrArg modelDim hEq
  rwa [modelDim_nestedModel hX hr, modelDim_nestedModel hX hl] at hdim

theorem nestedModel_eq_iff (hX : LinearIndependent ℝ (firstCol X)) {r l : ℕ}
    (hr : r ≤ min n p) (hl : l ≤ min n p) : nestedModel X r = nestedModel X l ↔ r = l :=
  ⟨fun h ↦ nestedModel_injOn hX hr hl h, fun h ↦ h ▸ rfl⟩

theorem eq_nestedModel_modelDim_of_mem (hX : LinearIndependent ℝ (firstCol X))
    (hm : m ∈ modelCollection X) : m = nestedModel X (modelDim m) := by
  rcases mem_modelCollection_iff.1 hm with ⟨r, hr, rfl⟩; rw [modelDim_nestedModel hX hr]

theorem trueModel_eq_nestedModel_of_mem (hX : LinearIndependent ℝ (firstCol X))
    (hm : trueModel X βStar ∈ modelCollection X) :
    trueModel X βStar = nestedModel X (modelDim (trueModel X βStar)) :=
  eq_nestedModel_modelDim_of_mem hX hm

theorem designVec_mem_trueModel (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) :
    designVec X βStar ∈ trueModel X βStar := by
  rw [designVec_eq_sum_smul]; refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hj : βStar j = 0
  · simp [hj]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

theorem trueModel_eq_nestedModel_card (X : Matrix (Fin n) (Fin p) ℝ)
    (hord : IsOrderedSupport βStar) :
    ∃ s ≤ p, trueModel X βStar = nestedModel X s ∧ ∀ j : Fin p, βStar j ≠ 0 ↔ (j : ℕ) < s := by
  classical
  let S : Finset (Fin p) := Finset.univ.filter fun j ↦ βStar j ≠ 0
  by_cases hS : S.Nonempty
  · let m₀ : Fin p := S.max' hS
    have hmS : βStar m₀ ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem S hS)).2
    have hiff : ∀ j : Fin p, βStar j ≠ 0 ↔ (j : ℕ) < m₀.1 + 1 := fun j ↦
      ⟨fun hj ↦ Nat.lt_succ_of_le
          (Finset.le_max' S j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)),
       fun hj ↦ hord j m₀ (Nat.le_of_lt_succ hj) hmS⟩
    refine ⟨m₀.1 + 1, Nat.succ_le_of_lt m₀.2, ?_, hiff⟩
    rw [trueModel_def, nestedModel_def]; congr 1; ext v; simp [hiff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero : ∀ j : Fin p, ¬ βStar j ≠ 0 := fun j hj ↦ by
      have : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩; simp [hS] at this
    exact ⟨0, Nat.zero_le p, by simp [trueModel_def, hzero], fun j ↦ by simp [hzero j]⟩

theorem trueModel_mem_modelCollection_of_support (X : Matrix (Fin n) (Fin p) ℝ)
    (hord : IsOrderedSupport βStar) (hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0) :
    trueModel X βStar ∈ modelCollection X := by
  rcases trueModel_eq_nestedModel_card X hord with ⟨s, hsp, hEq, hiff⟩
  rw [hEq]; refine nestedModel_mem_modelCollection X ?_
  by_cases hs : s = 0
  · simp [hs]
  · let idx : Fin p := ⟨s - 1, by omega⟩
    have hidx_ne : βStar idx ≠ 0 := (hiff idx).2 (show s - 1 < s by omega)
    have hlt : (idx : ℕ) < min n p := by
      by_contra hge; push Not at hge; exact hidx_ne (hsupp idx hge)
    change s - 1 < min n p at hlt; omega

theorem nestedModel_eq_top_of_le (hnp : n ≤ p) (hX : LinearIndependent ℝ (firstCol X)) :
    nestedModel X n = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← modelDim_def, modelDim_nestedModel hX (le_min le_rfl hnp)]; simp

theorem trueModel_mem_modelCollection_of_isOrderedSupport
    (hX : LinearIndependent ℝ (firstCol X)) (hord : IsOrderedSupport βStar) :
    trueModel X βStar ∈ modelCollection X := by
  by_cases hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0
  · exact trueModel_mem_modelCollection_of_support X hord hsupp
  · push Not at hsupp; rcases hsupp with ⟨k, hk_ge, hk_ne⟩
    have hnp : n ≤ p := by
      by_contra hlt; push Not at hlt; have := Nat.min_eq_right hlt.le; omega
    have hle : nestedModel X n ≤ trueModel X βStar :=
      Submodule.span_mono fun _ ⟨j, hj, h⟩ ↦ ⟨j, hord j k (show (j : ℕ) ≤ k by omega) hk_ne, h⟩
    rw [nestedModel_eq_top_of_le hnp hX, top_le_iff] at hle
    rw [hle, ← nestedModel_eq_top_of_le hnp hX]
    exact nestedModel_mem_modelCollection X (le_min le_rfl hnp)

theorem βStar_eq_zero_of_min_le (hX : LinearIndependent ℝ (firstCol X))
    (hord : IsOrderedSupport βStar) (hdim : modelDim (trueModel X βStar) < min n p)
    (k : Fin p) (hk : min n p ≤ (k : ℕ)) : βStar k = 0 := by
  by_contra hk_ne
  have hle : nestedModel X (min n p) ≤ trueModel X βStar :=
    Submodule.span_mono fun _ ⟨j, hj, h⟩ ↦ ⟨j, hord j k (show (j : ℕ) ≤ k by omega) hk_ne, h⟩
  have hfin : modelDim (nestedModel X (min n p)) ≤ modelDim (trueModel X βStar) :=
    Submodule.finrank_mono hle
  rw [modelDim_nestedModel hX le_rfl] at hfin; omega

/-- An orthonormal basis `u` of `EuclideanSpace ℝ (Fin n)` is adapted to `X` if its first `j`
vectors span `nestedModel X j` for every `j ≤ min n p`. -/
def IsAdaptedOrthonormalBasis (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ j ≤ min n p, nestedModel X j = Submodule.span ℝ {u k | (k : Fin n) (_ : (k : ℕ) < j)}
theorem isAdaptedOrthonormalBasis_def (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : IsAdaptedOrthonormalBasis X u =
      (∀ j ≤ min n p, nestedModel X j = Submodule.span ℝ {u k | (k : Fin n) (_ : (k : ℕ) < j)}) :=
  by rfl
@[simp, grind =] theorem isAdaptedOrthonormalBasis_iff
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} : IsAdaptedOrthonormalBasis X u ↔
      ∀ j ≤ min n p, nestedModel X j = Submodule.span ℝ {u k | (k : Fin n) (_ : (k : ℕ) < j)} :=
  by rfl

theorem isAdaptedOrthonormalBasis_iff_one_le
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} :
    IsAdaptedOrthonormalBasis X u ↔ ∀ j, 1 ≤ j → j ≤ min n p →
      nestedModel X j = Submodule.span ℝ {u k | (k : Fin n) (_ : (k : ℕ) < j)} := by
  refine ⟨fun hu j _ hj ↦ hu j hj, fun hu j hj ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp
  · exact hu j hj_pos hj

private theorem exists_orthonormalBasis_extending_prefix
    {g : Fin (min n p) → EuclideanSpace ℝ (Fin n)} (hg : Orthonormal ℝ g) :
    ∃ u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ j : Fin (min n p), u ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ = g j := by
  let s : Set (Fin n) := {i : Fin n | (i : ℕ) < min n p}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if hi : (i : ℕ) < min n p then g ⟨i.1, hi⟩ else 0
  let emb : s → Fin (min n p) := fun i ↦ ⟨i.1.1, i.2⟩
  have hdom : s.domRestrict v = g ∘ emb := by
    ext i : 1; change (if hi : (i.1 : ℕ) < min n p then g ⟨i.1.1, hi⟩ else 0) = g ⟨i.1.1, i.2⟩
    exact dite_eq_left i.2
  have hortho : Orthonormal ℝ (s.domRestrict v) := by
    rw [hdom]; exact hg.comp emb fun a b h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))
  obtain ⟨u, hu⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨u, fun j ↦ ?_⟩
  have hj := hu ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ j.2
  exact hj.trans (dite_eq_left j.2)

theorem exists_isAdaptedOrthonormalBasis_of_orthonormal (hX : Orthonormal ℝ (firstCol X)) :
    ∃ u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      IsAdaptedOrthonormalBasis X u ∧
        ∀ j : Fin (min n p), u ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ = firstCol X j := by
  obtain ⟨u, hu⟩ := exists_orthonormalBasis_extending_prefix hX
  refine ⟨u, fun j hj ↦ ?_, hu⟩
  rw [nestedModel_eq_span_firstCol X hj]; congr 1; ext w
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k.1, k.2.trans_le (Nat.min_le_left n p)⟩, hk, (hu k).trans h⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨⟨k.1, hk.trans_le hj⟩, hk, (hu ⟨k.1, hk.trans_le hj⟩).symm.trans h⟩⟩

theorem exists_isAdaptedOrthonormalBasis (hX : LinearIndependent ℝ (firstCol X)) :
    ∃ u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), IsAdaptedOrthonormalBasis X u := by
  let g := InnerProductSpace.gramSchmidtNormed ℝ (firstCol X)
  obtain ⟨u, hu⟩ :=
    exists_orthonormalBasis_extending_prefix (InnerProductSpace.gramSchmidtNormed_orthonormal hX)
  refine ⟨u, isAdaptedOrthonormalBasis_iff_one_le.2 fun j hj1 hj ↦ ?_⟩
  rw [nestedModel_eq_span_firstCol X hj]
  let c : Fin (min n p) := ⟨j - 1, by omega⟩
  have hset1 :
      {firstCol X k | (k : Fin (min n p)) (_ : (k : ℕ) < j)} = firstCol X '' Set.Iic c := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iic]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, show (k : ℕ) ≤ j - 1 by omega, h⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨k, by change (k : ℕ) ≤ j - 1 at hk; omega, h⟩⟩
  have hset2 : {u k | (k : Fin n) (_ : (k : ℕ) < j)} = g '' Set.Iic c := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iic]
    refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k.1, hk.trans_le hj⟩, show (k : ℕ) ≤ j - 1 by omega,
        (hu ⟨k.1, hk.trans_le hj⟩).symm.trans h⟩, ?_⟩
    rintro ⟨k', hk', h⟩
    have hk'_lt : (k' : ℕ) < j := by change (k' : ℕ) ≤ j - 1 at hk'; omega
    exact ⟨⟨k'.1, k'.2.trans_le (Nat.min_le_left n p)⟩, hk'_lt, (hu k').trans h⟩
  rw [hset1, hset2, ← InnerProductSpace.span_gramSchmidt_Iic ℝ (firstCol X) c,
    ← InnerProductSpace.span_gramSchmidtNormed (firstCol X) (Set.Iic c)]

private theorem inner_sum_lt_orthonormal
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (r : ℕ) (j : Fin n) :
    ⟪∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < r), ⟪y, u k⟫ • u k, u j⟫ =
      if (j : ℕ) < r then ⟪y, u j⟫ else 0 := by
  rw [sum_inner]; split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, u.orthonormal.1 j, one_pow, mul_one]
    · intro k _ hkj; rw [real_inner_smul_left, u.orthonormal.2 hkj, mul_zero]
    · intro hnot; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hnot
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := fun hEq ↦ hj (hEq ▸ (Finset.mem_filter.1 hk).2)
    rw [real_inner_smul_left, u.orthonormal.2 hkj, mul_zero]

theorem starProjection_nestedModel_eq_sum
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u) {r : ℕ} (hr : r ≤ min n p)
    (y : EuclideanSpace ℝ (Fin n)) : (nestedModel X r).starProjection y =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < r), ⟪y, u k⟫ • u k := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hu r hr]
    exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, (Finset.mem_filter.1 hk).2, rfl⟩)
  · intro w hw; rw [hu r hr] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
    rintro _ ⟨j, hj, rfl⟩
    rw [inner_sub_left, inner_sum_lt_orthonormal, ite_eq_left hj, sub_self]

theorem norm_sub_starProjection_nestedModel_sq
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u) {r : ℕ} (hr : r ≤ min n p)
    (y : EuclideanSpace ℝ (Fin n)) : ‖y - (nestedModel X r).starProjection y‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), ⟪y, u k⟫ ^ 2 := by
  rw [← u.sum_sq_inner_right (y - (nestedModel X r).starProjection y),
    starProjection_nestedModel_eq_sum hu hr y,
    Finset.sum_filter (p := fun k : Fin n ↦ r ≤ (k : ℕ))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, inner_sub_left, inner_sum_lt_orthonormal]
  by_cases hj : (j : ℕ) < r
  · have hge : ¬ r ≤ (j : ℕ) := by omega
    rw [ite_eq_left hj, ite_eq_right hge, sub_self, zero_pow two_ne_zero]
  · have hge : r ≤ (j : ℕ) := by omega
    rw [ite_eq_right hj, ite_eq_left hge, sub_zero]

theorem inner_designVec_eq_zero_of_modelDim_le (hX : LinearIndependent ℝ (firstCol X))
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u) (hmStar : trueModel X βStar ∈ modelCollection X)
    {k : Fin n} (hk : modelDim (trueModel X βStar) ≤ (k : ℕ)) :
    ⟪designVec X βStar, u k⟫ = 0 := by
  have hmem : designVec X βStar ∈
      Submodule.span ℝ {u i | (i : Fin n) (_ : (i : ℕ) < modelDim (trueModel X βStar))} := by
    rw [← hu _ (modelDim_le_min_of_mem hmStar), ← trueModel_eq_nestedModel_of_mem hX hmStar]
    exact designVec_mem_trueModel X βStar
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hmem
  rintro _ ⟨i, hi, rfl⟩
  exact u.orthonormal.2 fun hEq ↦ by have := congrArg Fin.val hEq; omega

/-! ### Part 2: Least-Squares Estimator onto `m`, Uniqueness Analysis & Counterexample -/

/-- Set of parameter vectors `β ∈ ℝᵖ` minimizing `‖y - X β‖²` subject to `X β ∈ m`. -/
def olsMinimizers (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set (Fin p → ℝ) :=
  {β : Fin p → ℝ | designVec X β ∈ m ∧
    ∀ β' : Fin p → ℝ, designVec X β' ∈ m → ‖y - designVec X β‖ ^ 2 ≤ ‖y - designVec X β'‖ ^ 2}
theorem olsMinimizers_def (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : olsMinimizers X y m =
      {β : Fin p → ℝ | designVec X β ∈ m ∧ ∀ β' : Fin p → ℝ, designVec X β' ∈ m →
        ‖y - designVec X β‖ ^ 2 ≤ ‖y - designVec X β'‖ ^ 2} := by rfl
@[simp, grind =] theorem mem_olsMinimizers_iff {β : Fin p → ℝ} :
    β ∈ olsMinimizers X y m ↔ designVec X β ∈ m ∧
      ∀ β' : Fin p → ℝ, designVec X β' ∈ m →
        ‖y - designVec X β‖ ^ 2 ≤ ‖y - designVec X β'‖ ^ 2 := by rfl

private noncomputable def olsCoordLinearMap (X : Matrix (Fin n) (Fin p) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin p → ℝ) :=
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range (firstCol X))
  @dite _ (LinearIndependent ℝ (firstCol X)) (Classical.propDecidable _)
    (fun hX ↦
      let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin (min n p) →₀ ℝ) :=
        hX.repr.comp S.orthogonalProjectionOnto.toLinearMap
      { toFun := fun v j ↦ if hj : (j : ℕ) < min n p then L v ⟨j.1, hj⟩ else 0
        map_add' := fun u v ↦ by
          ext j; dsimp only [Pi.add_apply]; split_ifs with hj
          · simp [map_add]
          · simp
        map_smul' := fun c v ↦ by
          ext j; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs with hj
          · simp [map_smul, smul_eq_mul]
          · simp })
    (fun _ ↦ 0)

/-- Canonical least-squares parameter estimator onto `m`, supported on indices `< min n p`. -/
noncomputable def olsEstimator (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Fin p → ℝ :=
  olsCoordLinearMap X (m.starProjection y)

theorem olsEstimator_eq_zero_of_min_le (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (m : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (j : Fin p) (hj : min n p ≤ (j : ℕ)) : olsEstimator X y m j = 0 := by
  have hnot : ¬ ((j : ℕ) < min n p) := by omega
  unfold olsEstimator olsCoordLinearMap
  by_cases hX : LinearIndependent ℝ (firstCol X)
  · rw [dite_eq_left hX]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [dite_eq_right hnot]
  · rw [dite_eq_right hX]; rfl

@[fun_prop] theorem continuous_olsEstimator (X : Matrix (Fin n) (Fin p) ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Continuous (fun y ↦ olsEstimator X y m) :=
  (olsCoordLinearMap X).continuous_of_finiteDimensional.comp m.starProjection.continuous

@[fun_prop] theorem measurable_olsEstimator (X : Matrix (Fin n) (Fin p) ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Measurable (fun y ↦ olsEstimator X y m) :=
  (continuous_olsEstimator X m).measurable

private theorem starProjection_mem_span_firstCol (hm : m ∈ modelCollection X)
    (y : EuclideanSpace ℝ (Fin n)) :
    m.starProjection y ∈ Submodule.span ℝ (Set.range (firstCol X)) := by
  rcases mem_modelCollection_iff.1 hm with ⟨r, hr, rfl⟩
  have hle : nestedModel X r ≤ Submodule.span ℝ (Set.range (firstCol X)) := by
    rw [nestedModel_eq_span_firstCol X hr]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
  exact hle (Submodule.starProjection_apply_mem (nestedModel X r) y)

private theorem olsEstimator_first_eq_repr (hX : LinearIndependent ℝ (firstCol X))
    (hm : m ∈ modelCollection X) (y : EuclideanSpace ℝ (Fin n)) (j : Fin (min n p)) :
    olsEstimator X y m ⟨j.1, j.2.trans_le (Nat.min_le_right n p)⟩ =
      (hX.repr ⟨m.starProjection y, starProjection_mem_span_firstCol hm y⟩) j := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range (firstCol X))
  have hvS : m.starProjection y ∈ S := starProjection_mem_span_firstCol hm y
  have hproj : S.orthogonalProjectionOnto (m.starProjection y) = ⟨m.starProjection y, hvS⟩ :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.2 hvS)
  unfold olsEstimator olsCoordLinearMap
  rw [dite_eq_left hX]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  rw [dite_eq_left j.2, hproj]

theorem designVec_olsEstimator (hX : LinearIndependent ℝ (firstCol X))
    (hm : m ∈ modelCollection X) (y : EuclideanSpace ℝ (Fin n)) :
    designVec X (olsEstimator X y m) = m.starProjection y := by
  rw [designVec_eq_sum_firstCol X (olsEstimator_eq_zero_of_min_le X y m)]
  simp_rw [olsEstimator_first_eq_repr hX hm y]
  let f := hX.repr ⟨m.starProjection y, starProjection_mem_span_firstCol hm y⟩
  have htot : Finsupp.linearCombination ℝ (firstCol X) f = m.starProjection y :=
    hX.linearCombination_repr ⟨m.starProjection y, starProjection_mem_span_firstCol hm y⟩
  rw [Finsupp.linearCombination_apply] at htot
  have hsum : (f.sum fun i a ↦ a • firstCol X i) = ∑ i, f i • firstCol X i :=
    Finsupp.sum_fintype f (fun i a ↦ a • firstCol X i) (fun i ↦ zero_smul ℝ (firstCol X i))
  exact hsum.symm.trans htot

private theorem exists_designVec_eq_of_mem_modelCollection (hm : m ∈ modelCollection X)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ m) : ∃ β : Fin p → ℝ, designVec X β = v := by
  have hsub : m ≤ LinearMap.range (designVecLinearMap X) := by
    rcases mem_modelCollection_iff.1 hm with ⟨r, _, rfl⟩
    rw [nestedModel_def, Submodule.span_le]; rintro _ ⟨j, _, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    change designVec X (Pi.single j 1) = designCol X j
    rw [designVec_eq_sum_smul, Fintype.sum_eq_single j]
    · simp
    · intro k hkj; simp [Pi.single_eq_of_ne hkj]
  exact hsub hv

private theorem norm_sub_sq_eq_starProjection_add_sq
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (y w : EuclideanSpace ℝ (Fin n)) (hw : w ∈ m) :
    ‖y - w‖ ^ 2 = ‖y - m.starProjection y‖ ^ 2 + ‖m.starProjection y - w‖ ^ 2 := by
  have hsplit : y - w = (y - m.starProjection y) + (m.starProjection y - w) := by abel
  have hortho : ⟪y - m.starProjection y, m.starProjection y - w⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero y _
      (m.sub_mem (Submodule.starProjection_apply_mem m y) hw)
  rw [hsplit, norm_add_sq_real, hortho]; ring

theorem mem_olsMinimizers_iff_designVec_eq_starProjection (hm : m ∈ modelCollection X)
    {β : Fin p → ℝ} : β ∈ olsMinimizers X y m ↔ designVec X β = m.starProjection y := by
  constructor
  · rintro ⟨hβm, hmin⟩
    obtain ⟨β₀, hβ₀⟩ :=
      exists_designVec_eq_of_mem_modelCollection hm (Submodule.starProjection_apply_mem m y)
    have hle := hmin β₀ (hβ₀.symm ▸ Submodule.starProjection_apply_mem m y)
    rw [hβ₀, norm_sub_sq_eq_starProjection_add_sq m y (designVec X β) hβm] at hle
    have h0 : ‖m.starProjection y - designVec X β‖ = 0 :=
      sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
  · intro hEq
    refine ⟨hEq.symm ▸ Submodule.starProjection_apply_mem m y, fun β' hβ' ↦ ?_⟩
    rw [hEq, norm_sub_sq_eq_starProjection_add_sq m y (designVec X β') hβ']
    linarith [sq_nonneg ‖m.starProjection y - designVec X β'‖]

theorem designVec_eq_starProjection_of_mem_olsMinimizers (hm : m ∈ modelCollection X)
    {β : Fin p → ℝ} (hβ : β ∈ olsMinimizers X y m) : designVec X β = m.starProjection y :=
  (mem_olsMinimizers_iff_designVec_eq_starProjection hm).1 hβ

theorem olsEstimator_mem_olsMinimizers (hX : LinearIndependent ℝ (firstCol X))
    (hm : m ∈ modelCollection X) (y : EuclideanSpace ℝ (Fin n)) :
    olsEstimator X y m ∈ olsMinimizers X y m :=
  (mem_olsMinimizers_iff_designVec_eq_starProjection hm).2 (designVec_olsEstimator hX hm y)

theorem eq_olsEstimator_of_mem_olsMinimizers_of_support (hX : LinearIndependent ℝ (firstCol X))
    (hm : m ∈ modelCollection X) {β : Fin p → ℝ} (hβ : β ∈ olsMinimizers X y m)
    (hsupp : ∀ j : Fin p, min n p ≤ (j : ℕ) → β j = 0) : β = olsEstimator X y m := by
  have hfit : designVec X (β - olsEstimator X y m) = 0 := by
    rw [designVec_sub, designVec_eq_starProjection_of_mem_olsMinimizers hm hβ,
      designVec_olsEstimator hX hm y, sub_self]
  have hdiff : ∀ j : Fin p, min n p ≤ (j : ℕ) → (β - olsEstimator X y m) j = 0 := fun j hj ↦ by
    simp [hsupp j hj, olsEstimator_eq_zero_of_min_le X y m j hj]
  rw [designVec_eq_sum_firstCol X hdiff] at hfit
  have hzero := Fintype.linearIndependent_iff.1 hX _ hfit
  ext j; by_cases hj : (j : ℕ) < min n p
  · simpa [Pi.sub_apply, sub_eq_zero] using hzero ⟨j.1, hj⟩
  · push Not at hj; rw [hsupp j hj, olsEstimator_eq_zero_of_min_le X y m j hj]

theorem olsEstimator_eq_zero_of_modelDim_le (hX : LinearIndependent ℝ (firstCol X))
    (hm : m ∈ modelCollection X) (y : EuclideanSpace ℝ (Fin n))
    (j : Fin p) (hj : modelDim m ≤ (j : ℕ)) : olsEstimator X y m j = 0 := by
  have hd : modelDim m ≤ min n p := modelDim_le_min_of_mem hm
  have hmem : m.starProjection y ∈
      Submodule.span ℝ (Set.range fun k : Fin (modelDim m) ↦
        firstCol X ⟨k.1, k.2.trans_le hd⟩) := by
    rw [← nestedModel_eq_span_range_fin X hd, ← eq_nestedModel_modelDim_of_mem hX hm]
    exact Submodule.starProjection_apply_mem m y
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  let β₀ : Fin p → ℝ := fun i ↦ if hi : (i : ℕ) < modelDim m then c ⟨i.1, hi⟩ else 0
  have hfit : designVec X β₀ = m.starProjection y := by
    rw [designVec_eq_sum_smul, ← hc]
    let emb : Fin (modelDim m) ↪ Fin p :=
      ⟨fun k ↦ ⟨k.1, k.2.trans_le (hd.trans (Nat.min_le_right n p))⟩,
       fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hmap : (∑ k : Fin (modelDim m), c k • firstCol X ⟨k.1, k.2.trans_le hd⟩) =
        ∑ i ∈ Finset.univ.map emb, β₀ i • designCol X i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hβk : β₀ (emb k) = c k := dite_eq_left k.2
      rw [hβk]; rfl
    rw [hmap]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hge : ¬ (i : ℕ) < modelDim m := fun hlt ↦
      hi (Finset.mem_map.2 ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [β₀, hge]
  have hEq := eq_olsEstimator_of_mem_olsMinimizers_of_support hX hm
    ((mem_olsMinimizers_iff_designVec_eq_starProjection hm).2 hfit)
    (fun i hi ↦ by dsimp only [β₀]; exact dite_eq_right (by omega))
  rw [← hEq]; dsimp only [β₀]; exact dite_eq_right (by omega)

theorem olsMinimizers_eq_singleton_of_le (hpn : p ≤ n) (hX : LinearIndependent ℝ (firstCol X))
    (hm : m ∈ modelCollection X) (y : EuclideanSpace ℝ (Fin n)) :
    olsMinimizers X y m = {olsEstimator X y m} := by
  ext β; simp only [Set.mem_singleton_iff]
  refine ⟨fun hβ ↦ eq_olsEstimator_of_mem_olsMinimizers_of_support hX hm hβ fun j hj ↦ ?_,
    fun h ↦ h ▸ olsEstimator_mem_olsMinimizers hX hm y⟩
  have := Nat.min_eq_right hpn; omega

theorem exists_ne_mem_olsMinimizers_of_lt (hnp : n < p) (hX : LinearIndependent ℝ (firstCol X))
    (hm : m ∈ modelCollection X) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ β₁ ∈ olsMinimizers X y m, ∃ β₂ ∈ olsMinimizers X y m, β₁ ≠ β₂ := by
  obtain ⟨δ, hδ, hδ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := designVecLinearMap X) (by simpa using hnp))
  refine ⟨olsEstimator X y m, olsEstimator_mem_olsMinimizers hX hm y,
    olsEstimator X y m + δ, ?_, fun hEq ↦ hδ_ne (by simpa using hEq.symm)⟩
  rw [mem_olsMinimizers_iff_designVec_eq_starProjection hm, designVec_add,
    designVec_olsEstimator hX hm y, show designVec X δ = 0 from hδ, add_zero]

theorem olsMinimizers_nonunique_fin2_fin3_witness :
    let X₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 0]]
    let β₀ : Fin 3 → ℝ := ![2, 0, 0]
    LinearIndependent ℝ (firstCol X₀) ∧ IsOrderedSupport β₀ ∧
      trueModel X₀ β₀ ∈ modelCollection X₀ ∧ modelDim (trueModel X₀ β₀) = 1 ∧
      modelDim (trueModel X₀ β₀) < min 2 3 ∧
      (![0, 0, 0] : Fin 3 → ℝ) ∈ olsMinimizers X₀ 0 (nestedModel X₀ 1) ∧
      (![1, 0, -1] : Fin 3 → ℝ) ∈ olsMinimizers X₀ 0 (nestedModel X₀ 1) ∧
      (![0, 0, 0] : Fin 3 → ℝ) ≠ ![1, 0, -1] := by
  dsimp only
  let X₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 0]]
  let β₀ : Fin 3 → ℝ := ![2, 0, 0]
  have hX : LinearIndependent ℝ (firstCol X₀) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 : ∑ c : Fin 2, g c • firstCol X₀ c = 0 := hg
    have hc0 : g ⟨0, by decide⟩ = 0 := by
      simpa [Fin.sum_univ_two, firstCol, designCol, X₀] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have hc1 : g ⟨1, by decide⟩ = 0 := by
      simpa [Fin.sum_univ_two, firstCol, designCol, X₀] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    rcases i with ⟨val, hlt⟩
    have hlt2 : val < 2 := hlt
    interval_cases val
    · exact hc0
    · exact hc1
  have hord : IsOrderedSupport β₀ := fun i j hij hj ↦ by
    fin_cases j
    · have hi0 : i = 0 := le_antisymm hij (Fin.zero_le i); subst hi0; norm_num [β₀]
    · simp [β₀] at hj
    · simp [β₀] at hj
  have htrue_eq : trueModel X₀ β₀ = nestedModel X₀ 1 := by
    rw [trueModel_def, nestedModel_def]; congr 1; ext v; constructor
    · rintro ⟨j, hj, rfl⟩; fin_cases j
      · exact ⟨0, by decide, rfl⟩
      · simp [β₀] at hj
      · simp [β₀] at hj
    · rintro ⟨j, hj, rfl⟩; fin_cases j
      · exact ⟨0, by norm_num [β₀], rfl⟩
      · simp at hj
      · simp at hj
  have hm1 : nestedModel X₀ 1 ∈ modelCollection X₀ := nestedModel_mem_modelCollection X₀ (by decide)
  have hdim : modelDim (trueModel X₀ β₀) = 1 := htrue_eq ▸ modelDim_nestedModel hX (by decide)
  have hmin0 : (![0, 0, 0] : Fin 3 → ℝ) ∈ olsMinimizers X₀ 0 (nestedModel X₀ 1) := by
    rw [mem_olsMinimizers_iff_designVec_eq_starProjection hm1]; ext i; simp [designVec, X₀]
  have hmin1 : (![1, 0, -1] : Fin 3 → ℝ) ∈ olsMinimizers X₀ 0 (nestedModel X₀ 1) := by
    rw [mem_olsMinimizers_iff_designVec_eq_starProjection hm1]
    ext i; fin_cases i <;> simp [designVec, X₀]
  have hne : (![0, 0, 0] : Fin 3 → ℝ) ≠ ![1, 0, -1] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  exact ⟨hX, hord, htrue_eq ▸ hm1, hdim, by rw [hdim]; decide, hmin0, hmin1, hne⟩

/-! ### Part 3: Penalty, Criterion, Model Selection, PR, FDP, FDR, `termP`, `termQ`, Calibration -/

/-- Linear dimension penalty `pen(d) = K σ² d`. -/
def penalty (K σ : ℝ) (d : ℕ) : ℝ := K * σ ^ 2 * (d : ℝ)
theorem penalty_def (K σ : ℝ) (d : ℕ) : penalty K σ d = K * σ ^ 2 * (d : ℝ) := by rfl
@[simp] theorem penalty_zero_right (K σ : ℝ) : penalty K σ 0 = 0 := by simp [penalty]

/-- Penalized least-squares criterion `crit_K(m) = ‖y - X β̂_m‖² + K σ² D_m`. -/
noncomputable def crit (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ‖y - designVec X (olsEstimator X y m)‖ ^ 2 + penalty K σ (modelDim m)
theorem crit_def (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    crit X σ K y m = ‖y - designVec X (olsEstimator X y m)‖ ^ 2 + penalty K σ (modelDim m) := by rfl

theorem crit_eq_starProjection (hX : LinearIndependent ℝ (firstCol X))
    (hm : m ∈ modelCollection X) (σ K : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    crit X σ K y m = ‖y - m.starProjection y‖ ^ 2 + K * σ ^ 2 * (modelDim m : ℝ) := by
  rw [crit_def, designVec_olsEstimator hX hm y, penalty_def]

@[fun_prop] theorem continuous_crit (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Continuous (fun y ↦ crit X σ K y m) := by
  have hlin : Continuous (designVec X) := (designVecLinearMap X).continuous_of_finiteDimensional
  exact ((continuous_id.sub (hlin.comp (continuous_olsEstimator X m))).norm.pow 2).add
    continuous_const

@[fun_prop] theorem measurable_crit (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Measurable (fun y ↦ crit X σ K y m) :=
  (continuous_crit X σ K m).measurable

private noncomputable def critMinIndexFinset (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Finset ℕ :=
  @Finset.filter ℕ
    (fun r ↦ ∀ l ≤ min n p, crit X σ K y (nestedModel X r) ≤ crit X σ K y (nestedModel X l))
    (Classical.decPred _) (Finset.Iic (min n p))

private theorem critMinIndexFinset_nonempty (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : (critMinIndexFinset X σ K y).Nonempty := by
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    Finset.exists_min_image (Finset.Iic (min n p))
      (fun r ↦ crit X σ K y (nestedModel X r)) ⟨0, Finset.mem_Iic.2 (Nat.zero_le _)⟩
  exact ⟨r₀, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2
    ⟨hr₀_mem, fun l hl ↦ hr₀_min l (Finset.mem_Iic.2 hl)⟩⟩

/-- Smallest model index `r ∈ {0, …, min n p}` minimizing `crit X σ K y (nestedModel X r)`. -/
noncomputable def selectedIndex (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (critMinIndexFinset X σ K y).min' (critMinIndexFinset_nonempty X σ K y)

theorem selectedIndex_le_min (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : selectedIndex X σ K y ≤ min n p := by
  exact Finset.mem_Iic.1 ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).1
    (Finset.min'_mem _ (critMinIndexFinset_nonempty X σ K y))).1

theorem crit_selectedIndex_le (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {l : ℕ} (hl : l ≤ min n p) :
    crit X σ K y (nestedModel X (selectedIndex X σ K y)) ≤ crit X σ K y (nestedModel X l) := by
  exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).1
    (Finset.min'_mem _ (critMinIndexFinset_nonempty X σ K y))).2 l hl

theorem selectedIndex_eq_iff (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {r : ℕ} :
    selectedIndex X σ K y = r ↔ r ≤ min n p ∧
      (∀ l ≤ min n p, crit X σ K y (nestedModel X r) ≤ crit X σ K y (nestedModel X l)) ∧
      ∀ r' < r, ∃ l ≤ min n p,
        crit X σ K y (nestedModel X l) < crit X σ K y (nestedModel X r') := by
  constructor
  · rintro rfl
    refine ⟨selectedIndex_le_min X σ K y, fun l hl ↦ crit_selectedIndex_le X σ K y hl, ?_⟩
    intro r' hr'; by_contra hnot; push Not at hnot
    have hr'_le : r' ≤ min n p := hr'.le.trans (selectedIndex_le_min X σ K y)
    have hle : selectedIndex X σ K y ≤ r' := Finset.min'_le (critMinIndexFinset X σ K y) r'
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨Finset.mem_Iic.2 hr'_le, hnot⟩)
    omega
  · rintro ⟨hr, hopt, hmin⟩
    refine le_antisymm (Finset.min'_le _ r
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨Finset.mem_Iic.2 hr, hopt⟩)) ?_
    by_contra hlt; push Not at hlt
    rcases hmin (selectedIndex X σ K y) hlt with ⟨l, hl, hstrict⟩
    linarith [crit_selectedIndex_le X σ K y hl]

@[fun_prop] theorem measurable_selectedIndex (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ) :
    Measurable (selectedIndex X σ K) := by
  apply measurable_to_countable'; intro r
  have hset : selectedIndex X σ K ⁻¹' {r} = {y | r ≤ min n p} ∩
      (⋂ l ∈ Finset.Iic (min n p),
        {y | crit X σ K y (nestedModel X r) ≤ crit X σ K y (nestedModel X l)}) ∩
      (⋂ r' ∈ Finset.Iio r, ⋃ l ∈ Finset.Iic (min n p),
        {y | crit X σ K y (nestedModel X l) < crit X σ K y (nestedModel X r')}) := by
    ext y; simp [selectedIndex_eq_iff, and_assoc]
  rw [hset]; refine ((MeasurableSet.const _).inter ?_).inter ?_
  · exact Finset.measurableSet_biInter _ fun l _ ↦
      measurableSet_le (measurable_crit X σ K _) (measurable_crit X σ K _)
  · exact Finset.measurableSet_biInter _ fun r' _ ↦ Finset.measurableSet_biUnion _ fun l _ ↦
      measurableSet_lt (measurable_crit X σ K _) (measurable_crit X σ K _)

/-- Selected model `m̂(K) = argmin_{m ∈ ℳ} crit_K(m)`, choosing the smallest index on ties. -/
noncomputable def selectedModel (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  nestedModel X (selectedIndex X σ K y)
theorem selectedModel_def (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    selectedModel X σ K y = nestedModel X (selectedIndex X σ K y) := by rfl

theorem selectedModel_mem (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : selectedModel X σ K y ∈ modelCollection X :=
  nestedModel_mem_modelCollection X (selectedIndex_le_min X σ K y)

theorem crit_selectedModel_le (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (hm : m ∈ modelCollection X) :
    crit X σ K y (selectedModel X σ K y) ≤ crit X σ K y m := by
  rcases mem_modelCollection_iff.1 hm with ⟨l, hl, rfl⟩
  exact crit_selectedIndex_le X σ K y hl

theorem modelDim_selectedModel (hX : LinearIndependent ℝ (firstCol X)) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : modelDim (selectedModel X σ K y) = selectedIndex X σ K y :=
  modelDim_nestedModel hX (selectedIndex_le_min X σ K y)

theorem selectedModel_eq_iff_of_injOn (hX : LinearIndependent ℝ (firstCol X)) (σ K : ℝ)
    (hinj : Set.InjOn (crit X σ K y) (modelCollection X)) {r : ℕ} (hr : r ≤ min n p) :
    selectedModel X σ K y = nestedModel X r ↔
      ∀ l ≤ min n p, l ≠ r → crit X σ K y (nestedModel X r) < crit X σ K y (nestedModel X l) := by
  constructor
  · intro hEq l hl hne
    have hle : crit X σ K y (nestedModel X r) ≤ crit X σ K y (nestedModel X l) :=
      hEq ▸ crit_selectedModel_le X σ K y (nestedModel_mem_modelCollection X hl)
    refine lt_of_le_of_ne hle fun hcrit_eq ↦ hne ?_
    exact ((nestedModel_eq_iff hX hr hl).1
      (hinj (nestedModel_mem_modelCollection X hr)
        (nestedModel_mem_modelCollection X hl) hcrit_eq)).symm
  · intro hstrict
    rw [selectedModel_def, nestedModel_eq_iff hX (selectedIndex_le_min X σ K y) hr]
    by_contra hne
    linarith [hstrict (selectedIndex X σ K y) (selectedIndex_le_min X σ K y) hne,
      crit_selectedIndex_le X σ K y hr]

@[fun_prop] theorem measurable_olsEstimator_selectedModel (X : Matrix (Fin n) (Fin p) ℝ)
    (σ K : ℝ) : Measurable (fun y ↦ olsEstimator X y (selectedModel X σ K y)) := by
  have hEq : (fun y ↦ olsEstimator X y (selectedModel X σ K y)) = fun y ↦
      ∑ r ∈ Finset.Iic (min n p),
        (selectedIndex X σ K ⁻¹' {r}).indicator (fun y ↦ olsEstimator X y (nestedModel X r)) y := by
    ext y j; rw [Finset.sum_apply, Finset.sum_eq_single (selectedIndex X σ K y)]
    · simp [selectedModel_def]
    · intro r _ hr
      have : y ∉ selectedIndex X σ K ⁻¹' {r} := fun h ↦ hr h.symm
      simp [Set.indicator_of_notMem this]
    · intro hnot; exact absurd (Finset.mem_Iic.2 (selectedIndex_le_min X σ K y)) hnot
  rw [hEq]
  exact Finset.measurable_sum _ fun r _ ↦ (measurable_olsEstimator X (nestedModel X r)).indicator
    ((measurable_selectedIndex X σ K) (measurableSet_singleton r))

/-- Predictive risk `PR(m) = E[‖Y - X β̂_m(Y)‖²]` associated with a fixed model `m`. -/
noncomputable def predictiveRisk (P : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ ω, ‖Y ω - designVec X (olsEstimator X (Y ω) m)‖ ^ 2 ∂P
theorem predictiveRisk_def (P : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    predictiveRisk P X Y m = ∫ ω, ‖Y ω - designVec X (olsEstimator X (Y ω) m)‖ ^ 2 ∂P := by rfl

/-- Expected squared prediction error `E[‖Y - X β̂_{m̂}(Y)‖²]` of a random model `mHat`. -/
noncomputable def expectedPredError (P : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ ω, ‖Y ω - designVec X (olsEstimator X (Y ω) (mHat ω))‖ ^ 2 ∂P
theorem expectedPredError_def (P : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    expectedPredError P X Y mHat =
      ∫ ω, ‖Y ω - designVec X (olsEstimator X (Y ω) (mHat ω))‖ ^ 2 ∂P := by rfl
@[simp] theorem expectedPredError_const (P : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    expectedPredError P X Y (fun _ ↦ m) = predictiveRisk P X Y m := by rfl

/-- Set of variable indices `j ∈ Fin (min n p)` whose column `firstCol X j` lies in `m`. -/
noncomputable def varsInModel (X : Matrix (Fin n) (Fin p) ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Finset (Fin (min n p)) :=
  @Finset.filter (Fin (min n p)) (fun j ↦ firstCol X j ∈ m) (Classical.decPred _) Finset.univ
theorem varsInModel_def (X : Matrix (Fin n) (Fin p) ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : varsInModel X m =
      @Finset.filter (Fin (min n p)) (fun j ↦ firstCol X j ∈ m) (Classical.decPred _) Finset.univ :=
  by rfl
@[simp, grind =] theorem mem_varsInModel_iff {j : Fin (min n p)} :
    j ∈ varsInModel X m ↔ firstCol X j ∈ m := by
  rw [varsInModel_def]
  exact ⟨fun h ↦ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 h).2,
    fun h ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨Finset.mem_univ j, h⟩⟩

/-- Number of false positives `FP(m)`: variables in `m` not belonging to `trueModel X βStar`. -/
noncomputable def falsePositives (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℕ :=
  (varsInModel X m \ varsInModel X (trueModel X βStar)).card
theorem falsePositives_def (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    falsePositives X βStar m = (varsInModel X m \ varsInModel X (trueModel X βStar)).card := by rfl

/-- False discovery proportion `FDP(m) = FP(m) / max(D_m, 1)`. -/
noncomputable def fdp (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (falsePositives X βStar m : ℝ) / ((max (modelDim m) 1 : ℕ) : ℝ)
theorem fdp_def (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    fdp X βStar m = (falsePositives X βStar m : ℝ) / ((max (modelDim m) 1 : ℕ) : ℝ) := by rfl

/-- False discovery rate `FDR(m̂) = E[FDP(m̂)]`. -/
noncomputable def fdr (P : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ ω, fdp X βStar (mHat ω) ∂P
theorem fdr_def (P : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    fdr P X βStar mHat = ∫ ω, fdp X βStar (mHat ω) ∂P := by rfl

@[fun_prop] theorem measurable_fdp_selectedModel (X : Matrix (Fin n) (Fin p) ℝ)
    (βStar : Fin p → ℝ) (σ K : ℝ) :
    Measurable (fun y ↦ fdp X βStar (selectedModel X σ K y)) := by
  have hg : Measurable (fun r : ℕ ↦ fdp X βStar (nestedModel X r)) := .of_discrete
  exact hg.comp (measurable_selectedIndex X σ K)

theorem varsInModel_nestedModel (hX : LinearIndependent ℝ (firstCol X)) {r : ℕ}
    (hr : r ≤ min n p) : varsInModel X (nestedModel X r) =
      Finset.univ.filter (fun j : Fin (min n p) ↦ (j : ℕ) < r) := by
  ext j; simp only [mem_varsInModel_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [nestedModel_eq_span_firstCol X hr] at hj; by_contra hnot
    have himg : {firstCol X k | (k : Fin (min n p)) (_ : (k : ℕ) < r)} =
        firstCol X '' {k : Fin (min n p) | (k : ℕ) < r} := by ext; simp
    exact hX.notMem_span_image hnot (himg ▸ hj)
  · rw [nestedModel_eq_span_firstCol X hr]; exact Submodule.subset_span ⟨j, hj, rfl⟩

private theorem card_filter_lt_fin {q r : ℕ} (hr : r ≤ q) :
    (Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < r)).card = r := by
  let emb : Fin r ↪ Fin q := ⟨fun k ↦ ⟨k.1, k.2.trans_le hr⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hEq : Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < r) = Finset.univ.map emb := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
  rw [hEq, Finset.card_map, Finset.card_fin]

theorem falsePositives_nestedModel (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X) {r : ℕ} (hr : r ≤ min n p) :
    falsePositives X βStar (nestedModel X r) = r - modelDim (trueModel X βStar) := by
  have hd : modelDim (trueModel X βStar) ≤ min n p := modelDim_le_min_of_mem hmStar
  have hvars : varsInModel X (trueModel X βStar) =
      Finset.univ.filter (fun j : Fin (min n p) ↦ (j : ℕ) < modelDim (trueModel X βStar)) :=
    (congrArg (varsInModel X) (trueModel_eq_nestedModel_of_mem hX hmStar)).trans
      (varsInModel_nestedModel hX hd)
  rw [falsePositives_def, varsInModel_nestedModel hX hr, hvars]
  by_cases hdr : modelDim (trueModel X βStar) ≤ r
  · have hsub :
        Finset.univ.filter (fun j : Fin (min n p) ↦ (j : ℕ) < modelDim (trueModel X βStar)) ⊆
          Finset.univ.filter (fun j : Fin (min n p) ↦ (j : ℕ) < r) :=
      fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ j, (Finset.mem_filter.1 hj).2.trans_le hdr⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_filter_lt_fin hr,
      card_filter_lt_fin hd]
  · have hsub :
        Finset.univ.filter (fun j : Fin (min n p) ↦ (j : ℕ) < r) ⊆
          Finset.univ.filter (fun j : Fin (min n p) ↦ (j : ℕ) < modelDim (trueModel X βStar)) :=
      fun j hj ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ j, (Finset.mem_filter.1 hj).2.trans (lt_of_not_ge hdr)⟩
    rw [Finset.sdiff_eq_empty_iff_subset.2 hsub, Finset.card_empty]
    exact (Nat.sub_eq_zero_of_le (le_of_not_ge hdr)).symm

theorem fdp_nestedModel_of_le (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X) {r : ℕ}
    (hr_le : r ≤ modelDim (trueModel X βStar)) : fdp X βStar (nestedModel X r) = 0 := by
  have hr : r ≤ min n p := hr_le.trans (modelDim_le_min_of_mem hmStar)
  rw [fdp_def, falsePositives_nestedModel hX hmStar hr, Nat.sub_eq_zero_of_le hr_le]; simp

theorem fdp_nestedModel_of_gt (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X) {r : ℕ}
    (hdr : modelDim (trueModel X βStar) < r) (hr : r ≤ min n p) :
    fdp X βStar (nestedModel X r) = ((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ) := by
  rw [fdp_def, falsePositives_nestedModel hX hmStar hr, modelDim_nestedModel hX hr,
    max_eq_left (show 1 ≤ r by omega), Nat.cast_sub hdr.le]

theorem fdp_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (m : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : 0 ≤ fdp X βStar m := by rw [fdp_def]; positivity

theorem fdp_le_one (hX : LinearIndependent ℝ (firstCol X)) (hm : m ∈ modelCollection X) :
    fdp X βStar m ≤ 1 := by
  rcases mem_modelCollection_iff.1 hm with ⟨r, hr, rfl⟩
  rw [fdp_def, falsePositives_def, varsInModel_nestedModel hX hr, modelDim_nestedModel hX hr]
  have hle_nat :
      (Finset.univ.filter (fun j : Fin (min n p) ↦ (j : ℕ) < r) \
          varsInModel X (trueModel X βStar)).card ≤ max r 1 := by
    rw [Finset.card_sdiff]
    exact (Nat.sub_le _ _).trans ((card_filter_lt_fin hr).le.trans (le_max_left r 1))
  exact (div_le_one (by positivity)).2 (Nat.cast_le.2 hle_nat)

theorem fdr_eq_zero_of_modelDim_eq_min (P : Measure Ω) (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hd : modelDim (trueModel X βStar) = min n p)
    {mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hmHat : ∀ ω, mHat ω ∈ modelCollection X) : fdr P X βStar mHat = 0 := by
  rw [fdr_def]; refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  rcases mem_modelCollection_iff.1 (hmHat ω) with ⟨r, hr, hEq⟩
  dsimp only; rw [hEq]; exact fdp_nestedModel_of_le hX hmStar (hd ▸ hr)

/-- Over-selection Gaussian factor `P_r(K) = P(∀ 1 ≤ m ≤ q - r, ∑_{i < m} Z_i² < K m)`. -/
noncomputable def termP (q r : ℕ) (K : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin (q - r) ↦ gaussianReal 0 1).real {z : Fin (q - r) → ℝ |
    ∀ m : ℕ, 1 ≤ m → m ≤ q - r →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < m), (z i) ^ 2) < K * (m : ℝ)}

theorem termP_def (q r : ℕ) (K : ℝ) :
    termP q r K = (Measure.pi fun _ : Fin (q - r) ↦ gaussianReal 0 1).real
      {z : Fin (q - r) → ℝ | ∀ m : ℕ, 1 ≤ m → m ≤ q - r →
        (∑ i ∈ Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < m),
          (z i) ^ 2) < K * (m : ℝ)} := by rfl

theorem termP_of_le {q r : ℕ} (hqr : q ≤ r) (K : ℝ) : termP q r K = 1 := by
  rw [termP_def]
  have hsub : q - r = 0 := Nat.sub_eq_zero_of_le hqr
  have hset : {z : Fin (q - r) → ℝ | ∀ m : ℕ, 1 ≤ m → m ≤ q - r →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < m),
        (z i) ^ 2) < K * (m : ℝ)} = Set.univ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro m hm1 hm2; omega
  rw [hset, probReal_univ]

@[simp] theorem termP_self (q : ℕ) (K : ℝ) : termP q q K = 1 := termP_of_le le_rfl K
theorem termP_nonneg (q r : ℕ) (K : ℝ) : 0 ≤ termP q r K := by
  rw [termP_def]; exact measureReal_nonneg
theorem termP_le_one (q r : ℕ) (K : ℝ) : termP q r K ≤ 1 := by
  rw [termP_def]; exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

theorem termP_eq_Icc {q r : ℕ} (hrq : r ≤ q) (K : ℝ) :
    termP q r K = (Measure.pi fun _ : Fin (q - r) ↦ gaussianReal 0 1).real
      {z : Fin (q - r) → ℝ | ∀ l ∈ Finset.Icc (r + 1) q,
        (∑ i ∈ Finset.univ.filter (fun i : Fin (q - r) ↦ (i : ℕ) < l - r),
          (z i) ^ 2) < K * ((l : ℝ) - (r : ℝ))} := by
  rw [termP_def]; congr 1; ext z; simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
  constructor
  · intro h l ⟨hl1, hl2⟩
    have hcast : ((l - r : ℕ) : ℝ) = (l : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
    simpa [hcast] using h (l - r) (by omega) (by omega)
  · intro h m hm1 hm2
    have hcast : ((r + m : ℕ) : ℝ) - (r : ℝ) = (m : ℝ) := by push_cast; ring
    simpa [Nat.add_sub_cancel_left, hcast] using h (r + m) ⟨by omega, by omega⟩

/-- Data-dependent under-selection factor
`Q_r(K, β*, σ²) = P(∀ l < r, K σ² (r - l) < ∑_{l ≤ k < r} ⟪Y, u_k⟫²)`. -/
noncomputable def termQ (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σ K : ℝ) (r : ℕ) : ℝ :=
  P.real {ω | ∀ l < r, K * σ ^ 2 * ((r : ℝ) - (l : ℝ)) <
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < r), ⟪Y ω, u k⟫ ^ 2}

theorem termQ_def (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σ K : ℝ) (r : ℕ) :
    termQ P Y u σ K r = P.real {ω | ∀ l < r, K * σ ^ 2 * ((r : ℝ) - (l : ℝ)) <
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < r),
        ⟪Y ω, u k⟫ ^ 2} := by rfl
@[simp] theorem termQ_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σ K : ℝ) :
    termQ P Y u σ K 0 = 1 := by simp [termQ]
theorem termQ_nonneg (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σ K : ℝ) (r : ℕ) :
    0 ≤ termQ P Y u σ K r := by rw [termQ_def]; exact measureReal_nonneg
theorem termQ_le_one (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → EuclideanSpace ℝ (Fin n))
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σ K : ℝ) (r : ℕ) :
    termQ P Y u σ K r ≤ 1 := by
  rw [termQ_def]; exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

/-- Observable estimated difference in predictions between `m̂(2)` and `m̂(K)`. -/
noncomputable def estimatedDiffPR (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    ((X *ᵥ olsEstimator X y (selectedModel X σ 2 y)) i -
      (X *ᵥ olsEstimator X y (selectedModel X σ K y)) i) ^ 2
theorem estimatedDiffPR_def (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : estimatedDiffPR X σ K y = (1 / (n : ℝ)) * ∑ i : Fin n,
      ((X *ᵥ olsEstimator X y (selectedModel X σ 2 y)) i -
        (X *ᵥ olsEstimator X y (selectedModel X σ K y)) i) ^ 2 := by rfl

theorem estimatedDiffPR_eq_norm_sq (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : estimatedDiffPR X σ K y = (1 / (n : ℝ)) *
      ‖designVec X (olsEstimator X y (selectedModel X σ 2 y)) -
        designVec X (olsEstimator X y (selectedModel X σ K y))‖ ^ 2 := by
  rw [estimatedDiffPR_def, EuclideanSpace.norm_sq_eq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

@[simp] theorem estimatedDiffPR_two (X : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : estimatedDiffPR X σ 2 y = 0 := by simp [estimatedDiffPR]
theorem estimatedDiffPR_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (σ K : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ estimatedDiffPR X σ K y := by
  rw [estimatedDiffPR_eq_norm_sq]; positivity

/-- First calibration candidate set `I₁ = {K ≥ 2 : B̂(K) ∈ (0, α)}`. -/
def calibratedSetI1 (bHat : ℝ → ℝ) (α : ℝ) : Set ℝ := {K : ℝ | 2 ≤ K ∧ bHat K ∈ Set.Ioo 0 α}
theorem calibratedSetI1_def (bHat : ℝ → ℝ) (α : ℝ) :
    calibratedSetI1 bHat α = {K : ℝ | 2 ≤ K ∧ bHat K ∈ Set.Ioo 0 α} := by rfl
@[simp, grind =] theorem mem_calibratedSetI1_iff {bHat : ℝ → ℝ} {α K : ℝ} :
    K ∈ calibratedSetI1 bHat α ↔ 2 ≤ K ∧ 0 < bHat K ∧ bHat K < α := by rfl

/-- Second calibration candidate set `I₂ = {K ≥ 2 : estimatedDiffPR(K) < γ σ̂²}`. -/
def calibratedSetI2 (X : Matrix (Fin n) (Fin p) ℝ) (σHat γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {K : ℝ | 2 ≤ K ∧ estimatedDiffPR X σHat K y < γ * σHat ^ 2}
theorem calibratedSetI2_def (X : Matrix (Fin n) (Fin p) ℝ) (σHat γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : calibratedSetI2 X σHat γ y =
      {K : ℝ | 2 ≤ K ∧ estimatedDiffPR X σHat K y < γ * σHat ^ 2} := by rfl
@[simp, grind =] theorem mem_calibratedSetI2_iff {σHat γ K : ℝ} :
    K ∈ calibratedSetI2 X σHat γ y ↔ 2 ≤ K ∧ estimatedDiffPR X σHat K y < γ * σHat ^ 2 := by rfl

private noncomputable def calibGrid12 (grid : Finset ℝ) (bHat : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (σHat α γ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Finset ℝ :=
  @Finset.filter ℝ (fun K ↦ K ∈ calibratedSetI1 bHat α ∩ calibratedSetI2 X σHat γ y)
    (Classical.decPred _) grid

private noncomputable def calibGrid1 (grid : Finset ℝ) (bHat : ℝ → ℝ) (α : ℝ) : Finset ℝ :=
  @Finset.filter ℝ (fun K ↦ K ∈ calibratedSetI1 bHat α) (Classical.decPred _) grid

/-- Data-driven calibration of `K` on a finite grid. -/
noncomputable def calibrateKGrid (grid : Finset ℝ) (bHat : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (σHat α γ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Option ℝ :=
  if h12 : (calibGrid12 grid bHat X σHat α γ y).Nonempty then
    some ((calibGrid12 grid bHat X σHat α γ y).min' h12)
  else if h1 : (calibGrid1 grid bHat α).Nonempty then
    some ((calibGrid1 grid bHat α).min' h1)
  else none

theorem calibrateKGrid_of_inter_nonempty {grid : Finset ℝ} {bHat : ℝ → ℝ} {σHat α γ : ℝ}
    (h : ∃ K ∈ grid, K ∈ calibratedSetI1 bHat α ∩ calibratedSetI2 X σHat γ y) :
    ∃ K₀, calibrateKGrid grid bHat X σHat α γ y = some K₀ ∧
      K₀ ∈ grid ∧ K₀ ∈ calibratedSetI1 bHat α ∩ calibratedSetI2 X σHat γ y ∧
      ∀ K ∈ grid, K ∈ calibratedSetI1 bHat α ∩ calibratedSetI2 X σHat γ y → K₀ ≤ K := by
  rcases h with ⟨K, hKg, hKI⟩
  have h12 : (calibGrid12 grid bHat X σHat α γ y).Nonempty :=
    ⟨K, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hKg, hKI⟩⟩
  have hm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 (Finset.min'_mem _ h12)
  refine ⟨(calibGrid12 grid bHat X σHat α γ y).min' h12, ?_, hm.1, hm.2, fun K' hK'g hK'I ↦
    Finset.min'_le _ K' ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hK'g, hK'I⟩)⟩
  unfold calibrateKGrid; rw [dite_eq_left h12]

theorem calibrateKGrid_of_inter_empty {grid : Finset ℝ} {bHat : ℝ → ℝ} {σHat α γ : ℝ}
    (hempty : ∀ K ∈ grid, K ∉ calibratedSetI1 bHat α ∩ calibratedSetI2 X σHat γ y)
    (h1_ex : ∃ K ∈ grid, K ∈ calibratedSetI1 bHat α) :
    ∃ K₀, calibrateKGrid grid bHat X σHat α γ y = some K₀ ∧
      K₀ ∈ grid ∧ K₀ ∈ calibratedSetI1 bHat α ∧
      ∀ K ∈ grid, K ∈ calibratedSetI1 bHat α → K₀ ≤ K := by
  have hnot12 : ¬ (calibGrid12 grid bHat X σHat α γ y).Nonempty := fun ⟨K, hK⟩ ↦
    let hm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hK; hempty K hm.1 hm.2
  rcases h1_ex with ⟨K, hKg, hKI⟩
  have h1 : (calibGrid1 grid bHat α).Nonempty :=
    ⟨K, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hKg, hKI⟩⟩
  have hm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 (Finset.min'_mem _ h1)
  refine ⟨(calibGrid1 grid bHat α).min' h1, ?_, hm.1, hm.2, fun K' hK'g hK'I ↦
    Finset.min'_le _ K' ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hK'g, hK'I⟩)⟩
  unfold calibrateKGrid; rw [dite_eq_right hnot12, dite_eq_left h1]

@[simp] theorem calibrateKGrid_eq_none_iff {grid : Finset ℝ} {bHat : ℝ → ℝ} {σHat α γ : ℝ} :
    calibrateKGrid grid bHat X σHat α γ y = none ↔ ∀ K ∈ grid, K ∉ calibratedSetI1 bHat α := by
  unfold calibrateKGrid
  by_cases h12 : (calibGrid12 grid bHat X σHat α γ y).Nonempty
  · rw [dite_eq_left h12]
    rcases h12 with ⟨K, hK⟩
    have hm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hK
    constructor
    · intro h; cases h
    · intro hall; exact absurd hm.2.1 (hall K hm.1)
  · rw [dite_eq_right h12]
    by_cases h1 : (calibGrid1 grid bHat α).Nonempty
    · rw [dite_eq_left h1]
      rcases h1 with ⟨K, hK⟩
      have hm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hK
      constructor
      · intro h; cases h
      · intro hall; exact absurd hm.2 (hall K hm.1)
    · rw [dite_eq_right h1]
      exact ⟨fun _ K hKg hKI ↦
        h1 ⟨K, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hKg, hKI⟩⟩, fun _ ↦ rfl⟩

theorem mem_calibratedSetI1_of_calibrateKGrid_eq_some {grid : Finset ℝ} {bHat : ℝ → ℝ}
    {σHat α γ K₀ : ℝ} (h : calibrateKGrid grid bHat X σHat α γ y = some K₀) :
    K₀ ∈ grid ∧ K₀ ∈ calibratedSetI1 bHat α := by
  unfold calibrateKGrid at h
  by_cases h12 : (calibGrid12 grid bHat X σHat α γ y).Nonempty
  · rw [dite_eq_left h12, Option.some.injEq] at h; subst h
    have hm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 (Finset.min'_mem _ h12)
    exact ⟨hm.1, hm.2.1⟩
  · rw [dite_eq_right h12] at h
    by_cases h1 : (calibGrid1 grid bHat α).Nonempty
    · rw [dite_eq_left h1, Option.some.injEq] at h; subst h
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 (Finset.min'_mem _ h1)
    · rw [dite_eq_right h1] at h; cases h

/-! ### Part 4: Gaussian Linear Regression Model & Basis Projection Laws -/

/-- Canonical isotropic multivariate Gaussian noise distribution `𝒩(0, σ² I_n)` on `ℝⁿ`. -/
noncomputable def gaussianNoiseLaw (n : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
theorem gaussianNoiseLaw_def (n : ℕ) (σ : ℝ) : gaussianNoiseLaw n σ =
    multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl
instance isGaussian_gaussianNoiseLaw (n : ℕ) (σ : ℝ) : IsGaussian (gaussianNoiseLaw n σ) := by
  rw [gaussianNoiseLaw_def]; infer_instance
instance isProbabilityMeasure_gaussianNoiseLaw (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianNoiseLaw n σ) := inferInstance
@[simp] theorem gaussianNoiseLaw_neg (n : ℕ) (σ : ℝ) :
    gaussianNoiseLaw n (-σ) = gaussianNoiseLaw n σ := by simp [gaussianNoiseLaw]

theorem gaussianNoiseLaw_eq_map_stdGaussian (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    gaussianNoiseLaw n σ = (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ σ • z) := by
  apply Measure.ext_of_charFun; ext t
  have hpos : ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  rw [gaussianNoiseLaw_def, charFun_multivariateGaussian hpos t,
    charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hinner : ∀ z : EuclideanSpace ℝ (Fin n), ⟪z, σ • t⟫ = ⟪σ • z, t⟫ := fun z ↦ by
    rw [real_inner_smul_right, real_inner_smul_left]
  simp_rw [← hinner, ← charFun_apply, charFun_stdGaussian]; congr 1
  have hnorm : t.ofLp ⬝ᵥ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ t.ofLp = ‖σ • t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      norm_smul_of_nonneg hσ, mul_pow, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hnorm, Complex.ofReal_pow, neg_div]

theorem hasLaw_inner_basis_pi {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    HasLaw (fun ω (k : Fin n) ↦ ⟪ε ω, u k⟫)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))) P := by
  let π₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let L : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun v k ↦ ⟪v, u k⟫
  have hL_meas : Measurable L :=
    measurable_pi_iff.2 fun k ↦ (continuous_id.inner continuous_const).measurable
  have hscale_indep : iIndepFun (fun (k : Fin n) (x : Fin n → ℝ) ↦ |σ| * x k) π₀ :=
    iIndepFun_pi (X := fun _ t ↦ |σ| * t) (fun _ ↦ by fun_prop)
  have hscale_coord : ∀ k : Fin n,
      HasLaw (fun x : Fin n → ℝ ↦ |σ| * x k)
        (gaussianReal 0 (Real.toNNReal (σ ^ 2))) π₀ := fun k ↦ by
    have heval : HasLaw (fun x : Fin n → ℝ ↦ x k) (gaussianReal 0 1) π₀ :=
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) k).hasLaw
    have hmul := gaussianReal_const_mul heval |σ|
    have hmu : |σ| * 0 = 0 := mul_zero _
    have hvar : NNReal.mk (|σ| ^ 2) (sq_nonneg |σ|) * 1 = Real.toNNReal (σ ^ 2) := by
      ext; simp [sq_abs, sq_nonneg σ]
    rwa [hmu, hvar] at hmul
  have hscale_pi := hscale_indep.hasLaw_pi hscale_coord
  have hmap_L : (gaussianNoiseLaw n σ).map L =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
    let S : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun x ↦ ∑ i : Fin n, x i • u i
    have hS_meas : Measurable S := Finset.measurable_sum _ fun _ _ ↦ by fun_prop
    have hsmul_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ |σ| • z) := by fun_prop
    have hnoise_abs : gaussianNoiseLaw n σ = gaussianNoiseLaw n |σ| := by
      simp [gaussianNoiseLaw, sq_abs]
    rw [hnoise_abs, gaussianNoiseLaw_eq_map_stdGaussian n (abs_nonneg σ),
      stdGaussian_eq_map_pi_orthonormalBasis u,
      Measure.map_map hsmul_meas hS_meas, Measure.map_map hL_meas (hsmul_meas.comp hS_meas)]
    have hcomp : L ∘ ((fun z : EuclideanSpace ℝ (Fin n) ↦ |σ| • z) ∘ S) =
        fun (x : Fin n → ℝ) (k : Fin n) ↦ |σ| * x k := by
      ext x k; simp only [Function.comp_apply, L, S, real_inner_smul_left, sum_inner]; congr 1
      rw [Finset.sum_eq_single k]
      · simp [u.orthonormal.1 k]
      · intro i _ hik; simp [u.orthonormal.2 hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hcomp]; exact hscale_pi.map_eq
  exact (⟨hL_meas.aemeasurable, hmap_L⟩ : HasLaw L _ _).comp hε

theorem hasLaw_inner_noise {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (k : Fin n) :
    HasLaw (fun ω ↦ ⟪ε ω, u k⟫) (gaussianReal 0 (Real.toNNReal (σ ^ 2))) P := by
  exact (measurePreserving_eval
    (fun _ : Fin n ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))) k).hasLaw.comp
      (hasLaw_inner_basis_pi hε u)

theorem iIndepFun_inner_noise {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    iIndepFun (fun (k : Fin n) ω ↦ ⟪ε ω, u k⟫) P := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_pi_pi (fun k ↦ hasLaw_inner_noise hε u k)).2
    (hasLaw_inner_basis_pi hε u)

theorem hasLaw_inner_response {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (k : Fin n) :
    HasLaw (fun ω ↦ ⟪Y ω, u k⟫)
      (gaussianReal ⟪designVec X βStar, u k⟫ (Real.toNNReal (σ ^ 2))) P := by
  have hshift := gaussianReal_const_add (hasLaw_inner_noise hε u k) ⟪designVec X βStar, u k⟫
  rw [zero_add] at hshift
  refine hshift.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [hY ω, inner_add_left]

theorem iIndepFun_inner_response {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) :
    iIndepFun (fun (k : Fin n) ω ↦ ⟪Y ω, u k⟫) P := by
  have hind := (iIndepFun_inner_noise hε u).comp
    (fun k t ↦ ⟪designVec X βStar, u k⟫ + t) (fun _ ↦ by fun_prop)
  have hfun : (fun (k : Fin n) ω ↦ ⟪Y ω, u k⟫) =
      fun k ↦ (fun t ↦ ⟪designVec X βStar, u k⟫ + t) ∘ fun ω ↦ ⟪ε ω, u k⟫ := by
    ext k ω; simp [hY ω, inner_add_left]
  rwa [hfun]

theorem hasLaw_inner_response_pi {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) :
    HasLaw (fun ω (k : Fin n) ↦ ⟪Y ω, u k⟫)
      (Measure.pi fun k : Fin n ↦
        gaussianReal ⟪designVec X βStar, u k⟫ (Real.toNNReal (σ ^ 2))) P := by
  exact (iIndepFun_inner_response hε u hY).hasLaw_pi (fun k ↦ hasLaw_inner_response hε u hY k)

/-- For `σ > 0`, the standardized basis projections `(⟪Y, u_k⟫ / σ)_{k : Fin n}` are mutually
independent with marginal laws `𝒩(⟪X β*, u_k⟫ / σ, 1)`. -/
theorem hasLaw_inner_response_div {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (k : Fin n) :
    HasLaw (fun ω ↦ ⟪Y ω, u k⟫ / σ) (gaussianReal (⟪designVec X βStar, u k⟫ / σ) 1) P := by
  have hmul := gaussianReal_const_mul (hasLaw_inner_response hε u hY k) σ⁻¹
  have hmean : σ⁻¹ * ⟪designVec X βStar, u k⟫ = ⟪designVec X βStar, u k⟫ / σ := by
    rw [div_eq_inv_mul]
  have hvar : NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg _) * Real.toNNReal (σ ^ 2) = 1 := by
    ext; simp [sq_nonneg σ, hσ.ne']
  rw [hmean, hvar] at hmul
  exact hmul.congr (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [div_eq_inv_mul])

/-- Mutual independence of the standardized response projections `(⟪Y, u_k⟫ / σ)_{k : Fin n}`. -/
theorem iIndepFun_inner_response_div {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) :
    iIndepFun (fun (k : Fin n) ω ↦ ⟪Y ω, u k⟫ / σ) P := by
  have hind := (iIndepFun_inner_response hε u hY).comp (fun _ t ↦ t / σ) (fun _ ↦ by fun_prop)
  exact hind

/-- For `σ > 0`, `m* ∈ ℳ`, and any adapted basis vector `u_k` with `D_{m*} ≤ k`,
`⟪Y, u_k⟫ / σ ∼ 𝒩(0, 1)`. -/
theorem hasLaw_inner_response_div_of_modelDim_le (hX : LinearIndependent ℝ (firstCol X))
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u) (hmStar : trueModel X βStar ∈ modelCollection X)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) {k : Fin n}
    (hk : modelDim (trueModel X βStar) ≤ (k : ℕ)) :
    HasLaw (fun ω ↦ ⟪Y ω, u k⟫ / σ) (gaussianReal 0 1) P := by
  have hlaw := hasLaw_inner_response_div hσ hε u hY k
  rwa [inner_designVec_eq_zero_of_modelDim_le hX hu hmStar hk, zero_div] at hlaw

end ModelFoundations

end Papers.arxiv_2302_01831
