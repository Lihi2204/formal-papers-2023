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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2302_01831.FDRDecomposition
public import Papers.arxiv_2302_01831.GaussianBounds

import Mathlib.Topology.Order.LiminfLimsup

/-!
# Main Non-Asymptotic FDR Bounds, Large-Penalty Asymptotics, and Orthonormal Designs

This module formalizes under standard Lean axioms the main non-asymptotic lower and upper bounds
on the false discovery rate of penalized least-squares nested model selection, the degenerate
full-dimension vanishing regime, the strictly positive noise-independent Kschischang lower bound,
the large-penalty exponential convergence rates and log-FDR large-deviation bounds, the null-signal
log-FDR asymptotic equivalence, the joint large-penalty and small-noise asymptotic upper bound, the
simplified basis-free formulas for orthonormal leading design columns, and an explicit
high-dimensional (`n = 4 < 6 = p`) verification witness from Perrine Lacroix and Marie-Laure Martin,
*Trade-off between predictive performance and FDR control for high-dimensional Gaussian model
selection* (`arXiv:2302.01831`, `Revision_ArXiv.tex`).

## Main declarations

- `fdrLowerBound_eq_zero_of_min_le`, `fdrUpperBound_eq_zero_of_min_le`, `fdrLowerBound_pos`,
  `fdrLowerBound_le_fdr_selectedModel`, `fdr_selectedModel_le_fdrUpperBound`,
  `fdr_selectedModel_mem_Icc_bounds`, `fdr_selectedModel_mem_Icc_bounds_of_isOrderedSupport`,
  `fdr_mem_Icc_bounds_of_isMin`: degenerate `D_{m*} = q` vanishing and two-sided non-asymptotic
  bounds `b(K, β*, σ²) ≤ FDR(m̂(K)) ≤ B(K, β*, σ²)`.
- `kschischangFDRLowerBound`, `kschischangFDRLowerBound_pos`,
  `kschischangFDRLowerBound_le_fdrLowerBound`, `kschischangFDRLowerBound_le_fdr_selectedModel`,
  `fdr_selectedModel_pos`, `fdr_pos_of_isMin`: noise-independent positive lower bound and strict
  positivity `FDR(m̂(K)) > 0` for all `K > 0` and `σ > 0` whenever `D_{m*} < min(n, p)`.
- `tendsto_fdrLowerBound_atTop`, `tendsto_fdrUpperBound_atTop`, `tendsto_fdr_selectedModel_atTop`,
  `fdr_selectedModel_isLittleO_exp`, `exists_exp_le_fdr_selectedModel_atTop`,
  `isBoundedUnder_ge_div_mul_log_fdr`, `isCoboundedUnder_ge_div_mul_log_fdr`,
  `isBoundedUnder_le_div_mul_log_fdr`, `isCoboundedUnder_le_div_mul_log_fdr`,
  `liminf_div_mul_log_fdr_ge`, `limsup_div_mul_log_fdr_le`,
  `large_deviation_log_fdr_selectedModel`: `K → +∞` convergence to `0`, exponential upper and lower
  rates, boundedness guards on `(1 / K) log FDR(m̂(K))`, and large-deviation bounds.
- `trueModel_zero`, `modelDim_trueModel_zero`, `tendsto_div_mul_log_fdr_zero_signal`,
  `log_fdr_selectedModel_isEquivalent_neg_half_mul`: exact `log FDR(m̂(K)) ~ -(1 / 2) K` asymptotic
  equivalence in the null-signal regime `β* = 0`.
- `fdr_selectedModel_isLittleO_exp_joint`: joint large-`K` and small-noise asymptotic upper bound
  under `1 / σ = o(√K)`.
- `modelDim_trueModel_le_min`, `lowerGOrth`, `lowerHOrth`, `lowerFOrth`, `upperFSignalMaxOrth`,
  `upperFOrth`, `fdrLowerBoundOrth`, `fdrUpperBoundOrth`,
  `inner_designVec_eq_coeff_of_orthonormal`, `fdrLowerBoundOrth_eq_fdrLowerBound`,
  `fdrUpperBoundOrth_eq_fdrUpperBound`, `fdr_selectedModel_mem_Icc_bounds_orth`,
  `fdr_selectedModel_mem_Icc_bounds_orth_of_isOrderedSupport`,
  `fdr_selectedModel_mem_Icc_bounds_orth_of_le`: simplified basis-free FDR bounds when the first
  `min(n, p)` columns of `X` are orthonormal.
- `highDimExampleX`, `highDimExampleBeta`, `highDimExampleResponse`,
  `orthonormal_firstCol_highDimExampleX`, `linearIndependent_firstCol_highDimExampleX`,
  `isOrderedSupport_highDimExampleBeta`, `trueModel_highDimExample`,
  `modelDim_trueModel_highDimExample`, `highDimExample_joint_verification`: concrete
  high-dimensional (`n = 4, p = 6, D_{m*} = 2`) verification of the main results.

## Source correspondence

- ,  (Eq. (3.4)), and Section 5 (`D_{m*} = q` vanishing):
  `fdrLowerBound_eq_zero_of_min_le`, `fdrUpperBound_eq_zero_of_min_le`, `fdrLowerBound_pos`,
  `fdrLowerBound_le_fdr_selectedModel`, `fdr_selectedModel_le_fdrUpperBound`,
  `fdr_selectedModel_mem_Icc_bounds`, `fdr_selectedModel_mem_Icc_bounds_of_isOrderedSupport`,
  `fdr_mem_Icc_bounds_of_isMin`.
-  and : `kschischangFDRLowerBound`,
  `kschischangFDRLowerBound_pos`, `kschischangFDRLowerBound_le_fdrLowerBound`,
  `kschischangFDRLowerBound_le_fdr_selectedModel`, `fdr_selectedModel_pos`, `fdr_pos_of_isMin`.
- ,  (Eq. (3.5)),
  (Eq. (3.6)),  (Eq. (3.7)), and :
  `tendsto_fdrLowerBound_atTop`, `tendsto_fdrUpperBound_atTop`, `tendsto_fdr_selectedModel_atTop`,
  `fdr_selectedModel_isLittleO_exp`, `exists_exp_le_fdr_selectedModel_atTop`,
  `isBoundedUnder_ge_div_mul_log_fdr`, `isCoboundedUnder_ge_div_mul_log_fdr`,
  `isBoundedUnder_le_div_mul_log_fdr`, `isCoboundedUnder_le_div_mul_log_fdr`,
  `liminf_div_mul_log_fdr_ge`, `limsup_div_mul_log_fdr_le`,
  `large_deviation_log_fdr_selectedModel`.
- Subsection 3.2 null-signal remark (`β* = 0`): `tendsto_div_mul_log_fdr_zero_signal`,
  `log_fdr_selectedModel_isEquivalent_neg_half_mul`.
-  and  (Eq. (3.8)):
  `fdr_selectedModel_isLittleO_exp_joint`.
-  and : `modelDim_trueModel_le_min`, `lowerGOrth`,
  `lowerHOrth`, `lowerFOrth`, `upperFSignalMaxOrth`, `upperFOrth`, `fdrLowerBoundOrth`,
  `fdrUpperBoundOrth`, `inner_designVec_eq_coeff_of_orthonormal`,
  `fdrLowerBoundOrth_eq_fdrLowerBound`, `fdrUpperBoundOrth_eq_fdrUpperBound`,
  `fdr_selectedModel_mem_Icc_bounds_orth`,
  `fdr_selectedModel_mem_Icc_bounds_orth_of_isOrderedSupport`,
  `fdr_selectedModel_mem_Icc_bounds_orth_of_le`.

## Formalization Notes

- None in the scope of this module. In the high-dimensional orthonormal case `n < p`, the paper's
  ordered-variable and `D_{m*} < q` assumptions imply `β*_k = 0` for all `k ≥ q`
  (`βStar_eq_zero_of_min_le`); `fdr_selectedModel_mem_Icc_bounds_orth` makes this inactive-tail
  support condition explicit, and `fdr_selectedModel_mem_Icc_bounds_orth_of_isOrderedSupport`
  discharges it automatically from `IsOrderedSupport βStar` and
  `modelDim (trueModel X βStar) < min n p`.
-/

public section

open Filter MeasureTheory Matrix WithLp Module Submodule ProbabilityTheory Asymptotics
open scoped RealInnerProductSpace Matrix NNReal ENNReal Topology Asymptotics

namespace Papers.arxiv_2302_01831

section GeneralFDRBounds

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Matrix (Fin n) (Fin p) ℝ} {βStar : Fin p → ℝ}

/-! ### Part 1: Degenerate `D_{m*} = q` Vanishing and General Non-Asymptotic FDR Bounds -/

/-- When `min n p ≤ modelDim (trueModel X βStar)`, the index range `[D_{m*} + 1, min n p]` is empty
and the lower bound `fdrLowerBound X u βStar σ K` vanishes identically. -/
theorem fdrLowerBound_eq_zero_of_min_le
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σ K : ℝ)
    (h : min n p ≤ modelDim (trueModel X βStar)) :
    fdrLowerBound X u βStar σ K = 0 := by
  rw [fdrLowerBound_def, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]

/-- When `min n p ≤ modelDim (trueModel X βStar)`, the index range `[D_{m*} + 1, min n p]` is empty
and the upper bound `fdrUpperBound X u βStar σ K` vanishes identically. -/
theorem fdrUpperBound_eq_zero_of_min_le
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σ K : ℝ)
    (h : min n p ≤ modelDim (trueModel X βStar)) :
    fdrUpperBound X u βStar σ K = 0 := by
  rw [fdrUpperBound_def, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]

/-- When `modelDim (trueModel X βStar) < min n p` and `K > 0`, `fdrLowerBound X u βStar σ K` is
strictly positive. -/
theorem fdrLowerBound_pos
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σ : ℝ) {K : ℝ}
    (hDim : modelDim (trueModel X βStar) < min n p) (hK : 0 < K) :
    0 < fdrLowerBound X u βStar σ K := by
  rw [fdrLowerBound_def]
  refine Finset.sum_pos (fun r hr ↦ ?_) ⟨min n p, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  rcases Finset.mem_Icc.mp hr with ⟨hr1, _⟩
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr (Nat.cast_lt.mpr (by omega)))
    (Nat.cast_pos.mpr (by omega))) (termP_pos hK)) (lowerF_pos X u βStar σ hK.le (by omega))

/-- Non-asymptotic lower bound `fdrLowerBound X u βStar σ K ≤ FDR(m̂(K))` for `K > 0` under
isotropic Gaussian noise (`σ > 0`), full-rank leading columns `firstCol X`, `m* ∈ ℳ`, and an
adapted orthonormal basis `u`. -/
theorem fdrLowerBound_le_fdr_selectedModel (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K) :
    fdrLowerBound X u βStar σ K ≤
      fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) := by
  rw [fdrLowerBound_def, fdr_selectedModel_eq_sum_termP_mul_termQ hX hmStar hu hσ hε hY K]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
  have hw_nn : 0 ≤ (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
      termP (min n p) r K :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (Nat.cast_nonneg r))
      (termP_nonneg (min n p) r K)
  exact mul_le_mul_of_nonneg_left (lowerF_le_termQ hX hu hmStar hσ hε hY hK hr1 hr2) hw_nn

/-- Non-asymptotic upper bound `FDR(m̂(K)) ≤ fdrUpperBound X u βStar σ K` for every `K : ℝ` under
isotropic Gaussian noise (`σ > 0`), full-rank leading columns `firstCol X`, `m* ∈ ℳ`, and an
adapted orthonormal basis `u`. -/
theorem fdr_selectedModel_le_fdrUpperBound (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (K : ℝ) :
    fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ≤
      fdrUpperBound X u βStar σ K := by
  rw [fdr_selectedModel_eq_sum_termP_mul_termQ hX hmStar hu hσ hε hY K, fdrUpperBound_def]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
  have hw_nn : 0 ≤ (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
      termP (min n p) r K :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (Nat.cast_nonneg r))
      (termP_nonneg (min n p) r K)
  exact mul_le_mul_of_nonneg_left (termQ_le_upperF hX hu hmStar hσ hε hY hr1 hr2) hw_nn

/-- Two-sided non-asymptotic bounds `fdrLowerBound ≤ FDR(m̂(K)) ≤ fdrUpperBound` for `K > 0` under
isotropic Gaussian noise (`σ > 0`), full-rank leading columns `firstCol X`, `m* ∈ ℳ`, and an
adapted orthonormal basis `u`. -/
theorem fdr_selectedModel_mem_Icc_bounds (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K) :
    fdrLowerBound X u βStar σ K ≤ fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ∧
      fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ≤ fdrUpperBound X u βStar σ K :=
  ⟨fdrLowerBound_le_fdr_selectedModel hX hmStar hu hσ hε hY hK,
    fdr_selectedModel_le_fdrUpperBound hX hmStar hu hσ hε hY K⟩

/-- Two-sided non-asymptotic FDR bounds directly under the ordered support assumption
`IsOrderedSupport βStar`. -/
theorem fdr_selectedModel_mem_Icc_bounds_of_isOrderedSupport
    (hX : LinearIndependent ℝ (firstCol X)) (hord : IsOrderedSupport βStar)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K) :
    fdrLowerBound X u βStar σ K ≤ fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ∧
      fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ≤ fdrUpperBound X u βStar σ K :=
  fdr_selectedModel_mem_Icc_bounds hX
    (trueModel_mem_modelCollection_of_isOrderedSupport hX hord) hu hσ hε hY hK

/-- Two-sided non-asymptotic FDR bounds for any random model selector `mHat` that almost surely
takes values in `modelCollection X` and minimizes `crit X σ K (Y ω)`. -/
theorem fdr_mem_Icc_bounds_of_isMin (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : IsAdaptedOrthonormalBasis X u)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K)
    {mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hmHat : ∀ᵐ ω ∂P, mHat ω ∈ modelCollection X ∧
      ∀ m ∈ modelCollection X, crit X σ K (Y ω) (mHat ω) ≤ crit X σ K (Y ω) m) :
    fdrLowerBound X u βStar σ K ≤ fdr P X βStar mHat ∧
      fdr P X βStar mHat ≤ fdrUpperBound X u βStar σ K := by
  rw [fdr_eq_fdr_selectedModel_of_isMin (ae_injOn_crit hX hσ hε hY K) hmHat]
  exact fdr_selectedModel_mem_Icc_bounds hX hmStar hu hσ hε hY hK

end GeneralFDRBounds

section PositiveFDR

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Matrix (Fin n) (Fin p) ℝ} {βStar : Fin p → ℝ}

/-! ### Part 2: Strictly Positive Noise-Independent Lower Bound -/

/-- Explicit noise-independent lower bound on the false discovery rate derived from Kschischang's
complementary error function inequality. -/
noncomputable def kschischangFDRLowerBound (X : Matrix (Fin n) (Fin p) ℝ)
    (βStar : Fin p → ℝ) (K : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
    (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) * termP (min n p) r K *
      (2 * Real.sqrt 2 /
        (Real.sqrt Real.pi * (Real.sqrt ((r : ℝ) * K) + Real.sqrt ((r : ℝ) * K + 4))) *
        Real.exp (-((r : ℝ) * K) / 2))
theorem kschischangFDRLowerBound_def (X : Matrix (Fin n) (Fin p) ℝ)
    (βStar : Fin p → ℝ) (K : ℝ) :
    kschischangFDRLowerBound X βStar K =
      ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) * termP (min n p) r K *
          (2 * Real.sqrt 2 /
            (Real.sqrt Real.pi * (Real.sqrt ((r : ℝ) * K) + Real.sqrt ((r : ℝ) * K + 4))) *
            Real.exp (-((r : ℝ) * K) / 2)) := by rfl

/-- When `modelDim (trueModel X βStar) < min n p` and `K > 0`, the noise-independent lower bound
`kschischangFDRLowerBound X βStar K` is strictly positive. -/
theorem kschischangFDRLowerBound_pos {K : ℝ}
    (hDim : modelDim (trueModel X βStar) < min n p) (hK : 0 < K) :
    0 < kschischangFDRLowerBound X βStar K := by
  rw [kschischangFDRLowerBound_def]
  refine Finset.sum_pos (fun r hr ↦ ?_) ⟨min n p, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  rcases Finset.mem_Icc.mp hr with ⟨hr1, _⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_pos : 0 < (r : ℝ) - (modelDim (trueModel X βStar) : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hrad_pos : 0 < Real.sqrt ((r : ℝ) * K) + Real.sqrt ((r : ℝ) * K + 4) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by positivity))
  have hspi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs2_pos : 0 < 2 * Real.sqrt 2 := mul_pos two_pos (Real.sqrt_pos.mpr two_pos)
  exact mul_pos (mul_pos (div_pos hnum_pos hr_pos) (termP_pos hK))
    (mul_pos (div_pos hs2_pos (mul_pos hspi_pos hrad_pos)) (Real.exp_pos _))

/-- Pointwise domination `kschischangFDRLowerBound X βStar K ≤ fdrLowerBound X u βStar σ K` for all
`K > 0` and every `σ : ℝ`. -/
theorem kschischangFDRLowerBound_le_fdrLowerBound (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 0 < K) :
    kschischangFDRLowerBound X βStar K ≤ fdrLowerBound X u βStar σ K := by
  rw [kschischangFDRLowerBound_def, fdrLowerBound_def]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  rcases Finset.mem_Icc.mp hr with ⟨hr1, _⟩
  have hw_nn : 0 ≤ (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
      termP (min n p) r K :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (Nat.cast_nonneg r))
      (termP_nonneg (min n p) r K)
  exact mul_le_mul_of_nonneg_left (kschischang_le_lowerF X u βStar σ hK hr1) hw_nn

/-- Basis-free and noise-independent lower bound
`kschischangFDRLowerBound X βStar K ≤ FDR(m̂(K))` for every `K > 0` and `σ > 0`. -/
theorem kschischangFDRLowerBound_le_fdr_selectedModel (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K) :
    kschischangFDRLowerBound X βStar K ≤
      fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) := by
  obtain ⟨u, hu⟩ := exists_isAdaptedOrthonormalBasis hX
  exact (kschischangFDRLowerBound_le_fdrLowerBound X u βStar σ hK).trans
    (fdrLowerBound_le_fdr_selectedModel hX hmStar hu hσ hε hY hK)

/-- Strict positivity `0 < FDR(m̂(K))` for every `K > 0` and every noise level `σ > 0` whenever
`modelDim (trueModel X βStar) < min n p`. -/
theorem fdr_selectedModel_pos (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K) :
    0 < fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) :=
  (kschischangFDRLowerBound_pos hDim hK).trans_le
    (kschischangFDRLowerBound_le_fdr_selectedModel hX hmStar hσ hε hY hK)

/-- Strict positivity `0 < FDR(mHat)` for any almost-sure criterion minimizer `mHat` in
`modelCollection X` whenever `modelDim (trueModel X βStar) < min n p`, `σ > 0`, and `K > 0`. -/
theorem fdr_pos_of_isMin (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K)
    {mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hmHat : ∀ᵐ ω ∂P, mHat ω ∈ modelCollection X ∧
      ∀ m ∈ modelCollection X, crit X σ K (Y ω) (mHat ω) ≤ crit X σ K (Y ω) m) :
    0 < fdr P X βStar mHat := by
  rw [fdr_eq_fdr_selectedModel_of_isMin (ae_injOn_crit hX hσ hε hY K) hmHat]
  exact fdr_selectedModel_pos hX hmStar hDim hσ hε hY hK

end PositiveFDR

section LargePenaltyAsymptotics

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Matrix (Fin n) (Fin p) ℝ} {βStar : Fin p → ℝ}

/-! ### Part 3: Large-Penalty Asymptotics (`K → +∞`) and Log-FDR Large-Deviation Rates -/

private theorem fdr_nonneg_any (P : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ)
    (βStar : Fin p → ℝ) (mHat : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ fdr P X βStar mHat := by
  rw [fdr_def]; exact integral_nonneg fun ω ↦ fdp_nonneg X βStar (mHat ω)

private theorem tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun K ↦ ∑ a ∈ s, f a K) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem isLittleO_of_eventually_nonneg_le {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (C : ℝ) (h : ι → ℝ) (hC : 0 ≤ C) (hle : ∀ᶠ i in l, 0 ≤ f i ∧ f i ≤ C * h i)
    (ho : h =o[l] g) : f =o[l] g := by
  rw [Asymptotics.isLittleO_iff] at ho ⊢
  intro c hc
  filter_upwards [hle, ho (div_pos hc (by linarith : 0 < C + 1))] with i ⟨h0, hfi⟩ hhi
  have hmul : (C + 1) * (c / (C + 1) * ‖g i‖) = c * ‖g i‖ := by
    field_simp [show C + 1 ≠ 0 by linarith]
  rw [Real.norm_of_nonneg h0]
  calc f i ≤ C * h i := hfi
    _ ≤ C * ‖h i‖ := mul_le_mul_of_nonneg_left (le_abs_self (h i)) hC
    _ ≤ (C + 1) * ‖h i‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ (C + 1) * (c / (C + 1) * ‖g i‖) := mul_le_mul_of_nonneg_left hhi (by linarith)
    _ = c * ‖g i‖ := hmul

private theorem mul_sqrt_le_linear {c δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) :
    c * Real.sqrt K ≤ δ * K + c ^ 2 / (4 * δ) := by
  have hsq : 0 ≤ δ * (Real.sqrt K - c / (2 * δ)) ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
  have h1 : δ * (Real.sqrt K - c / (2 * δ)) ^ 2 =
      δ * (Real.sqrt K) ^ 2 + c ^ 2 / (4 * δ) - c * Real.sqrt K := by
    field_simp [hδ.ne']; ring
  rw [Real.sq_sqrt hK] at h1
  linarith

private theorem sqrt_two_mul_sub_one_div_two_le {δ K : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) :
    Real.sqrt (2 * K - 1) / 2 ≤ δ * K + 1 / (8 * δ) := by
  have h1 := mul_sqrt_le_linear (c := 1 / 2) (δ := δ / 2) (K := 2 * K - 1) (half_pos hδ)
    (by linarith)
  have hsimp : δ / 2 * (2 * K - 1) + (1 / 2) ^ 2 / (4 * (δ / 2)) =
      δ * K - δ / 2 + 1 / (8 * δ) := by field_simp [hδ.ne']; ring
  linarith

private theorem tendsto_linear_sub_sqrt_two_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun K : ℝ ↦ α * K - Real.sqrt (2 * K - 1) / 2) atTop atTop := by
  have hbase : Tendsto (fun K : ℝ ↦ (α / 2) * K + -(1 / (4 * α))) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-(1 / (4 * α)))
      (Tendsto.const_mul_atTop (half_pos hα) tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with K hK
  have hle := sqrt_two_mul_sub_one_div_two_le (half_pos hα) hK
  have hconst : 1 / (8 * (α / 2)) = 1 / (4 * α) := by ring
  rw [hconst] at hle
  linarith

private theorem fdrUpperBound_le_card_mul_exp_noise
    (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 1 < K) :
    fdrUpperBound X u βStar σ K ≤
      ((Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p)).card : ℝ) *
        Real.exp (Real.sqrt (2 * K - 1) / 2 - K / 2) := by
  rw [fdrUpperBound_def]
  have hterm : ∀ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
      (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) * termP (min n p) r K *
          upperF X u βStar σ K r ≤
        Real.exp (Real.sqrt (2 * K - 1) / 2 - K / 2) := fun r hr ↦ by
    rcases Finset.mem_Icc.mp hr with ⟨hr1, _⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfrac_le : ((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ) ≤ 1 :=
      (div_le_one hr_pos).mpr (sub_le_self _ (Nat.cast_nonneg _))
    have hw_le : (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
        termP (min n p) r K ≤ 1 := by
      nlinarith [termP_nonneg (min n p) r K, termP_le_one (min n p) r K]
    have hup := upperF_le_exp_noise X u βStar σ hK hr1
    have harg : Real.sqrt (2 * K - 1) / 2 + -K / 2 = Real.sqrt (2 * K - 1) / 2 - K / 2 := by ring
    rw [← Real.exp_add, harg] at hup
    calc (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) * termP (min n p) r K *
          upperF X u βStar σ K r
        ≤ 1 * upperF X u βStar σ K r :=
          mul_le_mul_of_nonneg_right hw_le (upperF_nonneg X u βStar σ K r)
      _ = upperF X u βStar σ K r := one_mul _
      _ ≤ Real.exp (Real.sqrt (2 * K - 1) / 2 - K / 2) := hup
  calc ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) * termP (min n p) r K *
          upperF X u βStar σ K r
      ≤ ∑ _ ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
          Real.exp (Real.sqrt (2 * K - 1) / 2 - K / 2) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p)).card : ℝ) *
          Real.exp (Real.sqrt (2 * K - 1) / 2 - K / 2) := by simp

/-- As `K → +∞`, the explicit lower bound `fdrLowerBound X u βStar σ K` converges to `0`. -/
theorem tendsto_fdrLowerBound_atTop (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ) :
    Tendsto (fun K ↦ fdrLowerBound X u βStar σ K) atTop (𝓝 0) := by
  simp_rw [fdrLowerBound_def]
  exact tendsto_finset_sum_zero _ fun r _ ↦ by
    simpa using ((tendsto_const_nhds.mul (tendsto_termP_atTop (min n p) r)).mul
      (tendsto_lowerF_atTop X u βStar σ r))

/-- As `K → +∞`, the explicit upper bound `fdrUpperBound X u βStar σ K` converges to `0`. -/
theorem tendsto_fdrUpperBound_atTop (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ) :
    Tendsto (fun K ↦ fdrUpperBound X u βStar σ K) atTop (𝓝 0) := by
  simp_rw [fdrUpperBound_def]
  exact tendsto_finset_sum_zero _ fun r hr ↦ by
    simpa using ((tendsto_const_nhds.mul (tendsto_termP_atTop (min n p) r)).mul
      (tendsto_upperF_atTop X u βStar σ (Finset.mem_Icc.mp hr).1))

/-- As `K → +∞`, the false discovery rate `FDR(m̂(K))` of `selectedModel X σ K (Y ·)` converges to
`0`. -/
theorem tendsto_fdr_selectedModel_atTop (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) :
    Tendsto (fun K ↦ fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω))) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := exists_isAdaptedOrthonormalBasis hX
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_fdrUpperBound_atTop X u βStar σ)
    (fun K ↦ fdr_nonneg_any P X βStar _)
    (fun K ↦ fdr_selectedModel_le_fdrUpperBound hX hmStar hu hσ hε hY K)

/-- Exponential large-`K` decay of the false discovery rate: for every `η > 0`,
`FDR(m̂(K)) = o(exp(-K (1 / 2 - η)))` as `K → +∞`. -/
theorem fdr_selectedModel_isLittleO_exp (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ η : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hη : 0 < η) :
    (fun K ↦ fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω))) =o[atTop]
      (fun K ↦ Real.exp (-K * (1 / 2 - η))) := by
  obtain ⟨u, hu⟩ := exists_isAdaptedOrthonormalBasis hX
  let N : ℝ := ((Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p)).card : ℝ)
  refine isLittleO_of_eventually_nonneg_le N
    (fun K ↦ Real.exp (Real.sqrt (2 * K - 1) / 2 - K / 2)) (Nat.cast_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with K hK
    exact ⟨fdr_nonneg_any P X βStar _,
      (fdr_selectedModel_le_fdrUpperBound hX hmStar hu hσ hε hY K).trans
        (fdrUpperBound_le_card_mul_exp_noise X u βStar σ hK)⟩
  · rw [Real.isLittleO_exp_comp_exp_comp]
    have hEq : (fun K : ℝ ↦ -K * (1 / 2 - η) - (Real.sqrt (2 * K - 1) / 2 - K / 2)) =
        fun K : ℝ ↦ η * K - Real.sqrt (2 * K - 1) / 2 := by
      ext K; ring
    rw [hEq]
    exact tendsto_linear_sub_sqrt_two_mul_atTop hη

/-- Exponential large-`K` lower bound on the false discovery rate: when
`modelDim (trueModel X βStar) < min n p` and `η > 0`, there exist `C > 0` and `L > 0` such that
`C exp(-K (D_{m*} + 1 + 2 η) / 2) ≤ FDR(m̂(K))` for all `K > L`. -/
theorem exists_exp_le_fdr_selectedModel_atTop (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ η : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hη : 0 < η) :
    ∃ C > 0, ∃ L > 0, ∀ K > L,
      C * Real.exp (-K * (((modelDim (trueModel X βStar) : ℝ) + 1 + 2 * η) / 2)) ≤
        fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) := by
  let d := modelDim (trueModel X βStar)
  let r₀ := d + 1
  have hr₀_mem : r₀ ∈ Finset.Icc (d + 1) (min n p) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_ev : ∀ᶠ K in atTop, (1 / 2 : ℝ) ≤ termP (min n p) r₀ K :=
    ((tendsto_order.mp (tendsto_termP_atTop (min n p) r₀)).1 (1 / 2) (by norm_num)).mono
      fun _ h ↦ h.le
  rw [eventually_atTop] at hP_ev
  rcases hP_ev with ⟨L₀, hL₀⟩
  let L : ℝ := max 1 L₀
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left 1 L₀)
  let C : ℝ := (1 / (r₀ : ℝ)) * (1 / 2) *
    (2 * Real.sqrt 2 / Real.sqrt Real.pi) * (η / (2 * (r₀ : ℝ) + 4))
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    positivity
  refine ⟨C, hC_pos, L, hL_pos, fun K hKL ↦ ?_⟩
  have hK1 : 1 ≤ K := (le_max_left 1 L₀).trans hKL.le
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hKP : (1 / 2 : ℝ) ≤ termP (min n p) r₀ K := hL₀ K ((le_max_right 1 L₀).trans hKL.le)
  have hsingle : (((r₀ : ℝ) - (d : ℝ)) / (r₀ : ℝ)) * termP (min n p) r₀ K *
      (2 * Real.sqrt 2 /
        (Real.sqrt Real.pi * (Real.sqrt ((r₀ : ℝ) * K) + Real.sqrt ((r₀ : ℝ) * K + 4))) *
        Real.exp (-((r₀ : ℝ) * K) / 2)) ≤ kschischangFDRLowerBound X βStar K := by
    rw [kschischangFDRLowerBound_def]
    refine Finset.single_le_sum (f := fun (r : ℕ) ↦
      (((r : ℝ) - (d : ℝ)) / (r : ℝ)) * termP (min n p) r K *
        (2 * Real.sqrt 2 /
          (Real.sqrt Real.pi * (Real.sqrt ((r : ℝ) * K) + Real.sqrt ((r : ℝ) * K + 4))) *
          Real.exp (-((r : ℝ) * K) / 2))) (fun r hr ↦ ?_) hr₀_mem
    rcases Finset.mem_Icc.mp hr with ⟨hr1, _⟩
    have h1 : 0 ≤ ((r : ℝ) - (d : ℝ)) / (r : ℝ) :=
      div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (Nat.cast_nonneg r)
    have h2 : 0 ≤ termP (min n p) r K := termP_nonneg (min n p) r K
    positivity
  have hsub1 : (r₀ : ℝ) - (d : ℝ) = 1 := by dsimp only [r₀]; push_cast; ring
  have hr₀_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) := Nat.one_le_cast.mpr (by omega)
  have ht1 : 1 ≤ (r₀ : ℝ) * K := by nlinarith
  have hsqrt1 : Real.sqrt ((r₀ : ℝ) * K) ≤ (r₀ : ℝ) * K :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hsqrt2 : Real.sqrt ((r₀ : ℝ) * K + 4) ≤ ((r₀ : ℝ) + 4) * K := by
    have : 1 ≤ ((r₀ : ℝ) + 4) * K := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hK_exp : K ≤ (1 / η) * Real.exp (η * K) := by
    have hexp := Real.add_one_le_exp (η * K)
    calc K = (1 / η) * (η * K) := by field_simp [hη.ne']
      _ ≤ (1 / η) * Real.exp (η * K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hrad_pos : 0 < Real.sqrt ((r₀ : ℝ) * K) + Real.sqrt ((r₀ : ℝ) * K + 4) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by positivity))
  have hrad_le : Real.sqrt ((r₀ : ℝ) * K) + Real.sqrt ((r₀ : ℝ) * K + 4) ≤
      ((2 * (r₀ : ℝ) + 4) / η) * Real.exp (η * K) :=
    (by linarith : Real.sqrt ((r₀ : ℝ) * K) + Real.sqrt ((r₀ : ℝ) * K + 4) ≤
      (2 * (r₀ : ℝ) + 4) * K).trans
      ((mul_le_mul_of_nonneg_left hK_exp (by positivity)).trans_eq (by ring))
  have hinv_le : (η / (2 * (r₀ : ℝ) + 4)) * Real.exp (-(η * K)) ≤
      1 / (Real.sqrt ((r₀ : ℝ) * K) + Real.sqrt ((r₀ : ℝ) * K + 4)) := by
    rw [Real.exp_neg]
    have hdiv := one_div_le_one_div_of_le hrad_pos hrad_le
    have hlhs : 1 / (((2 * (r₀ : ℝ) + 4) / η) * Real.exp (η * K)) =
        (η / (2 * (r₀ : ℝ) + 4)) * (Real.exp (η * K))⁻¹ := by
      field_simp [hη.ne', (Real.exp_pos (η * K)).ne', show (2 * (r₀ : ℝ) + 4) ≠ 0 by positivity]
    rwa [← hlhs]
  have hexp_eq : Real.exp (-(η * K)) * Real.exp (-((r₀ : ℝ) * K) / 2) =
      Real.exp (-K * (((d : ℝ) + 1 + 2 * η) / 2)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [r₀]; push_cast; ring
  have hterm_ge : C * Real.exp (-K * (((d : ℝ) + 1 + 2 * η) / 2)) ≤
      (((r₀ : ℝ) - (d : ℝ)) / (r₀ : ℝ)) * termP (min n p) r₀ K *
        (2 * Real.sqrt 2 /
          (Real.sqrt Real.pi * (Real.sqrt ((r₀ : ℝ) * K) + Real.sqrt ((r₀ : ℝ) * K + 4))) *
          Real.exp (-((r₀ : ℝ) * K) / 2)) := by
    rw [hsub1, ← hexp_eq]
    have hrew1 : C * (Real.exp (-(η * K)) * Real.exp (-((r₀ : ℝ) * K) / 2)) =
        (1 / (r₀ : ℝ)) * (1 / 2) * (2 * Real.sqrt 2 / Real.sqrt Real.pi) *
          ((η / (2 * (r₀ : ℝ) + 4)) * Real.exp (-(η * K))) *
          Real.exp (-((r₀ : ℝ) * K) / 2) := by dsimp only [C]; ring
    have hrew2 : (1 / (r₀ : ℝ)) * termP (min n p) r₀ K *
        (2 * Real.sqrt 2 /
          (Real.sqrt Real.pi * (Real.sqrt ((r₀ : ℝ) * K) + Real.sqrt ((r₀ : ℝ) * K + 4))) *
          Real.exp (-((r₀ : ℝ) * K) / 2)) =
        (1 / (r₀ : ℝ)) * termP (min n p) r₀ K * (2 * Real.sqrt 2 / Real.sqrt Real.pi) *
          (1 / (Real.sqrt ((r₀ : ℝ) * K) + Real.sqrt ((r₀ : ℝ) * K + 4))) *
          Real.exp (-((r₀ : ℝ) * K) / 2) := by
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hrad_pos.ne']
    rw [hrew1, hrew2]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul ?_ hinv_le (by positivity) (by positivity)) (Real.exp_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKP (by positivity)) (by positivity)
  exact hterm_ge.trans (hsingle.trans
    (kschischangFDRLowerBound_le_fdr_selectedModel hX hmStar hσ hε hY hK_pos))

private theorem eventually_ge_div_mul_log_fdr (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ δ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hδ : 0 < δ) :
    ∀ᶠ K in atTop,
      -(modelDim (trueModel X βStar) : ℝ) / 2 - 1 / 2 - δ ≤
        (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω))) := by
  set d := modelDim (trueModel X βStar)
  obtain ⟨C, hC, L, hL, hbound⟩ :=
    exists_exp_le_fdr_selectedModel_atTop hX hmStar hDim hσ hε hY (half_pos hδ)
  have hlogC : Tendsto (fun K : ℝ ↦ Real.log C / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop L,
    (tendsto_order.mp hlogC).1 (-(δ / 2)) (by linarith)] with K hKL hKC
  have hK_pos : 0 < K := hL.trans hKL
  have hlog_le := Real.log_le_log (mul_pos hC (Real.exp_pos _)) (hbound K hKL)
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  have hdiv_le := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 1 / K)
  have hlhs_simp : (1 / K) * (Real.log C + -K * (((d : ℝ) + 1 + 2 * (δ / 2)) / 2)) =
      Real.log C / K - (d : ℝ) / 2 - 1 / 2 - δ / 2 := by field_simp [hK_pos.ne']; ring
  linarith

private theorem eventually_le_div_mul_log_fdr (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ δ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hδ : 0 < δ) :
    ∀ᶠ K in atTop,
      (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω))) ≤ -1 / 2 + δ := by
  have hev := (Asymptotics.isLittleO_iff.mp
    (fdr_selectedModel_isLittleO_exp hX hmStar hσ hε hY hδ)) zero_lt_one
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with K hK hnorm
  have hfdr_pos := fdr_selectedModel_pos hX hmStar hDim hσ hε hY hK
  rw [Real.norm_of_nonneg hfdr_pos.le, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul] at hnorm
  have hlog_le := Real.log_le_log hfdr_pos hnorm
  rw [Real.log_exp] at hlog_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 1 / K)
  have hrhs : (1 / K) * (-K * (1 / 2 - δ)) = -1 / 2 + δ := by field_simp [hK.ne']; ring
  linarith

/-- Eventual lower boundedness of `K ↦ (1 / K) log FDR(m̂(K))` along `atTop`. -/
theorem isBoundedUnder_ge_div_mul_log_fdr (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P) (hY : ∀ ω, Y ω = designVec X βStar + ε ω) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun K ↦ (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)))) :=
  isBoundedUnder_of_eventually_ge
    (eventually_ge_div_mul_log_fdr hX hmStar hDim hσ hε hY zero_lt_one)

/-- Eventual upper boundedness of `K ↦ (1 / K) log FDR(m̂(K))` along `atTop`. -/
theorem isBoundedUnder_le_div_mul_log_fdr (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P) (hY : ∀ ω, Y ω = designVec X βStar + ε ω) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun K ↦ (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)))) :=
  isBoundedUnder_of_eventually_le
    (eventually_le_div_mul_log_fdr hX hmStar hDim hσ hε hY zero_lt_one)

/-- Coboundedness `(· ≥ ·)` of `K ↦ (1 / K) log FDR(m̂(K))` along `atTop`, guarding `Filter.liminf`.
-/
theorem isCoboundedUnder_ge_div_mul_log_fdr (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P) (hY : ∀ ω, Y ω = designVec X βStar + ε ω) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun K ↦ (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)))) :=
  (isBoundedUnder_le_div_mul_log_fdr hX hmStar hDim hσ hε hY).isCoboundedUnder_ge

/-- Coboundedness `(· ≤ ·)` of `K ↦ (1 / K) log FDR(m̂(K))` along `atTop`, guarding `Filter.limsup`.
-/
theorem isCoboundedUnder_le_div_mul_log_fdr (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P) (hY : ∀ ω, Y ω = designVec X βStar + ε ω) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun K ↦ (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)))) :=
  (isBoundedUnder_ge_div_mul_log_fdr hX hmStar hDim hσ hε hY).isCoboundedUnder_le

/-- Two-sided large-deviation inequalities for `K ↦ (1 / K) log FDR(m̂(K))`: for every `δ > 0`,
`-D_{m*} / 2 - 1 / 2 - δ ≤ liminf_{K → +∞} (1 / K) log FDR(m̂(K))` and
`limsup_{K → +∞} (1 / K) log FDR(m̂(K)) ≤ -1 / 2 + δ`. -/
theorem large_deviation_log_fdr_selectedModel (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ δ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hδ : 0 < δ) :
    -(modelDim (trueModel X βStar) : ℝ) / 2 - 1 / 2 - δ ≤
        Filter.liminf
          (fun K ↦ (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)))) atTop ∧
      Filter.limsup
          (fun K ↦ (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)))) atTop ≤
        -1 / 2 + δ :=
  ⟨le_liminf_of_le (isCoboundedUnder_ge_div_mul_log_fdr hX hmStar hDim hσ hε hY)
      (eventually_ge_div_mul_log_fdr hX hmStar hDim hσ hε hY hδ),
    limsup_le_of_le (isCoboundedUnder_le_div_mul_log_fdr hX hmStar hDim hσ hε hY)
      (eventually_le_div_mul_log_fdr hX hmStar hDim hσ hε hY hδ)⟩

/-- Sharp `δ = 0` lower bound `-D_{m*} / 2 - 1 / 2 ≤ liminf_{K → +∞} (1 / K) log FDR(m̂(K))` when
`modelDim (trueModel X βStar) < min n p`. -/
theorem liminf_div_mul_log_fdr_ge (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P) (hY : ∀ ω, Y ω = designVec X βStar + ε ω) :
    -(modelDim (trueModel X βStar) : ℝ) / 2 - 1 / 2 ≤ Filter.liminf
      (fun K ↦ (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)))) atTop := by
  by_contra hlt; push Not at hlt
  set L := Filter.liminf
    (fun K ↦ (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)))) atTop
  set δ : ℝ := (-(modelDim (trueModel X βStar) : ℝ) / 2 - 1 / 2 - L) / 2
  have hge := (large_deviation_log_fdr_selectedModel hX hmStar hDim hσ hε hY
    (by dsimp only [δ]; linarith : 0 < δ)).1
  change -(modelDim (trueModel X βStar) : ℝ) / 2 - 1 / 2 - δ ≤ L at hge
  dsimp only [δ] at hge; linarith

/-- Sharp `δ = 0` upper bound `limsup_{K → +∞} (1 / K) log FDR(m̂(K)) ≤ -1 / 2` when
`modelDim (trueModel X βStar) < min n p`. -/
theorem limsup_div_mul_log_fdr_le (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P) (hY : ∀ ω, Y ω = designVec X βStar + ε ω) :
    Filter.limsup
      (fun K ↦ (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)))) atTop ≤
      -1 / 2 := by
  by_contra hgt; push Not at hgt
  set U := Filter.limsup
    (fun K ↦ (1 / K) * Real.log (fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)))) atTop
  set δ : ℝ := (U - (-1 / 2)) / 2
  have hle := (large_deviation_log_fdr_selectedModel hX hmStar hDim hσ hε hY
    (by dsimp only [δ]; linarith : 0 < δ)).2
  change U ≤ -1 / 2 + δ at hle
  dsimp only [δ] at hle; linarith

end LargePenaltyAsymptotics

section NullSignalAsymptotics

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Matrix (Fin n) (Fin p) ℝ}

/-! ### Part 4: Null-Signal Log-FDR Asymptotic Equivalence (`β* = 0`) -/

/-- In the null-signal model `β* = 0`, the true model `trueModel X 0` is the zero subspace `⊥`. -/
@[simp] theorem trueModel_zero (X : Matrix (Fin n) (Fin p) ℝ) :
    trueModel X (0 : Fin p → ℝ) = ⊥ := by rw [trueModel_def]; simp

/-- In the null-signal model `β* = 0`, the true model dimension `modelDim (trueModel X 0)` is `0`.
-/
theorem modelDim_trueModel_zero (X : Matrix (Fin n) (Fin p) ℝ) :
    modelDim (trueModel X (0 : Fin p → ℝ)) = 0 := by simp

/-- In the null-signal model `β* = 0` with `0 < min n p`, `(1 / K) log FDR(m̂(K)) → -1 / 2` as
`K → +∞`. -/
theorem tendsto_div_mul_log_fdr_zero_signal (hX : LinearIndependent ℝ (firstCol X))
    (hq : 0 < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X 0 + ε ω) :
    Tendsto
      (fun K ↦ (1 / K) * Real.log (fdr P X 0 (fun ω ↦ selectedModel X σ K (Y ω))))
      atTop (𝓝 (-1 / 2)) := by
  have hmStar : trueModel X (0 : Fin p → ℝ) ∈ modelCollection X := by
    rw [trueModel_zero, ← nestedModel_zero X]
    exact nestedModel_mem_modelCollection X (Nat.zero_le (min n p))
  have hDim : modelDim (trueModel X (0 : Fin p → ℝ)) < min n p := by rwa [modelDim_trueModel_zero]
  have hinf := liminf_div_mul_log_fdr_ge hX hmStar hDim hσ hε hY
  have hc : -(0 : ℝ) / 2 - 1 / 2 = -1 / 2 := by ring
  rw [modelDim_trueModel_zero, Nat.cast_zero, hc] at hinf
  exact tendsto_of_le_liminf_of_limsup_le hinf (limsup_div_mul_log_fdr_le hX hmStar hDim hσ hε hY)
    (isBoundedUnder_le_div_mul_log_fdr hX hmStar hDim hσ hε hY)
    (isBoundedUnder_ge_div_mul_log_fdr hX hmStar hDim hσ hε hY)

/-- In the null-signal model `β* = 0` with `0 < min n p`, `log FDR(m̂(K)) ~ -(1 / 2) K` as
`K → +∞`. -/
theorem log_fdr_selectedModel_isEquivalent_neg_half_mul (hX : LinearIndependent ℝ (firstCol X))
    (hq : 0 < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X 0 + ε ω) :
    (fun K ↦ Real.log (fdr P X 0 (fun ω ↦ selectedModel X σ K (Y ω)))) ~[atTop]
      (fun K ↦ -(1 / 2 : ℝ) * K) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hlim :=
    (tendsto_const_nhds (x := (-2 : ℝ))).mul
      (tendsto_div_mul_log_fdr_zero_signal hX hq hσ hε hY)
  rw [show (-2 : ℝ) * (-1 / 2) = (1 : ℝ) by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  dsimp only [Pi.div_apply]
  field_simp [hK.ne']

end NullSignalAsymptotics

section JointSmallNoiseAsymptotics

variable {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {βStar : Fin p → ℝ}

/-! ### Part 5: Joint Large-`K` and Small-Noise Asymptotic Upper Bound -/

/-- Joint large-`K` and small-noise asymptotic upper bound on `FDR(m̂(K))` along any filter `l`
satisfying `K → +∞` and `1 / σ = o(√K)`: for every `ηTilde > 0`,
`FDR(m̂(K)) = o(exp(-(K (D_{m*} + 1 - ηTilde) / 4 - (1 / (2 σ²)) ∑_{k < D_{m*}} ⟪X β*, u_k⟫²)))`. -/
theorem fdr_selectedModel_isLittleO_exp_joint {ι : Type*} {l : Filter ι}
    {K σ : ι → ℝ} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {ε Y : ∀ i, Ω i → EuclideanSpace ℝ (Fin n)}
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {ηTilde : ℝ}
    (hX : LinearIndependent ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hu : IsAdaptedOrthonormalBasis X u)
    (hK : Tendsto K l atTop)
    (hσ : ∀ i, 0 < σ i)
    (ho : (fun i ↦ 1 / σ i) =o[l] (fun i ↦ Real.sqrt (K i)))
    (hε : ∀ i, HasLaw (ε i) (gaussianNoiseLaw n (σ i)) (P i))
    (hY : ∀ i ω, Y i ω = designVec X βStar + ε i ω)
    (hη : 0 < ηTilde) :
    (fun i ↦ fdr (P i) X βStar (fun ω ↦ selectedModel X (σ i) (K i) (Y i ω))) =o[l]
      (fun i ↦ Real.exp (-(K i * (((modelDim (trueModel X βStar) : ℝ) + 1 - ηTilde) / 4) -
        (1 / (2 * (σ i) ^ 2)) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)),
            ⟪designVec X βStar, u k⟫ ^ 2))) := by
  set D := modelDim (trueModel X βStar)
  set S₀ : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < D),
    ⟪designVec X βStar, u k⟫ ^ 2
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  set c : ℝ := 1 / Real.sqrt (2 * (S₀ + 1))
  have hc_pos : 0 < c := div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  have ho_c : ∀ᶠ i in l, ‖1 / σ i‖ ≤ c * ‖Real.sqrt (K i)‖ :=
    (Asymptotics.isLittleO_iff.mp ho) hc_pos
  by_cases hqD : min n p ≤ D
  · have hzero : ∀ i, fdr (P i) X βStar (fun ω ↦ selectedModel X (σ i) (K i) (Y i ω)) = 0 :=
      fun i ↦ le_antisymm
        ((fdr_selectedModel_le_fdrUpperBound hX hmStar hu (hσ i) (hε i) (hY i) (K i)).trans
          (fdrUpperBound_eq_zero_of_min_le u (σ i) (K i) hqD).le)
        (fdr_nonneg_any (P i) X βStar _)
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [ho_c] with i _ using (hzero i).symm
  · push Not at hqD
    let N : ℝ := ((Finset.Icc (D + 1) (min n p)).card : ℝ)
    rcases Nat.eq_zero_or_pos D with hD0 | hD_pos
    · have hS₀_zero : S₀ = 0 := by
        have hempty : Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < D) = ∅ := by ext k; simp [hD0]
        dsimp only [S₀]; rw [hempty, Finset.sum_empty]
      refine isLittleO_of_eventually_nonneg_le N
        (fun i ↦ Real.exp (Real.sqrt (2 * K i - 1) / 2 - K i / 2)) (Nat.cast_nonneg _) ?_ ?_
      · filter_upwards [hK.eventually (eventually_gt_atTop (1 : ℝ)), ho_c] with i hKi _
        exact ⟨fdr_nonneg_any (P i) X βStar _,
          (fdr_selectedModel_le_fdrUpperBound hX hmStar hu (hσ i) (hε i) (hY i) (K i)).trans
            (fdrUpperBound_le_card_mul_exp_noise X u βStar (σ i) hKi)⟩
      · rw [Real.isLittleO_exp_comp_exp_comp]
        have hEq : (fun i : ι ↦
            -(K i * (((D : ℝ) + 1 - ηTilde) / 4) - (1 / (2 * (σ i) ^ 2)) * S₀) -
              (Real.sqrt (2 * K i - 1) / 2 - K i / 2)) =
            (fun t : ℝ ↦ ((1 + ηTilde) / 4) * t - Real.sqrt (2 * t - 1) / 2) ∘ K := by
          ext i; dsimp only [Function.comp_apply]; rw [hD0, hS₀_zero, Nat.cast_zero]; ring
        rw [hEq]
        exact (tendsto_linear_sub_sqrt_two_mul_atTop (by positivity)).comp hK
    · set q := min n p
      let boundExp : ι → ℝ := fun i ↦
        Real.exp ((1 / (2 * (σ i) ^ 2)) * S₀ +
          ((q : ℝ) / 2) * Real.sqrt (K i) - (((D : ℝ) + 1) * K i) / 4)
      refine isLittleO_of_eventually_nonneg_le N boundExp (Nat.cast_nonneg _) ?_ ?_
      · filter_upwards [hK.eventually (eventually_gt_atTop (6 : ℝ)), ho_c] with i hKi hci
        refine ⟨fdr_nonneg_any (P i) X βStar _,
          (fdr_selectedModel_le_fdrUpperBound hX hmStar hu (hσ i) (hε i) (hY i) (K i)).trans ?_⟩
        rw [fdrUpperBound_def]
        have hKi_pos : 0 < K i := by linarith
        have hσi_pos : 0 < σ i := hσ i
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hci
        have hsq_ci : (1 / σ i) ^ 2 ≤ K i / (2 * (S₀ + 1)) := by
          have h1 : (1 / σ i) ^ 2 ≤ (c * Real.sqrt (K i)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hci 2
          have h2 : (c * Real.sqrt (K i)) ^ 2 = K i / (2 * (S₀ + 1)) := by
            dsimp only [c]
            rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hKi_pos.le]
            ring
          linarith
        have hS_div_le : S₀ / (σ i) ^ 2 ≤ K i / 2 := by
          have hrew : S₀ / (σ i) ^ 2 = S₀ * (1 / σ i) ^ 2 := by ring
          have hmul1 := mul_le_mul_of_nonneg_left hsq_ci hS₀_nn
          have hmul2 : S₀ * (K i / (2 * (S₀ + 1))) ≤ (S₀ + 1) * (K i / (2 * (S₀ + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hsimp : (S₀ + 1) * (K i / (2 * (S₀ + 1))) = K i / 2 := by
            field_simp [show S₀ + 1 ≠ 0 by linarith]
          linarith
        have hterm : ∀ r ∈ Finset.Icc (D + 1) q,
            (((r : ℝ) - (D : ℝ)) / (r : ℝ)) * termP q r (K i) *
              upperF X u βStar (σ i) (K i) r ≤ boundExp i := fun r hr ↦ by
          rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2div_le : 2 / (r : ℝ) ≤ 1 :=
            (div_le_one hr_pos).mpr (by exact_mod_cast (show 2 ≤ r by omega))
          have hsum_div : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < D),
              ⟪designVec X βStar, u k⟫ ^ 2 / (σ i) ^ 2) = S₀ / (σ i) ^ 2 :=
            (Finset.sum_div _ _ _).symm
          have hprod_le : 2 / (r : ℝ) * (S₀ / (σ i) ^ 2) ≤ K i / 2 :=
            (mul_le_mul_of_nonneg_right h2div_le (div_nonneg hS₀_nn (sq_nonneg _))).trans
              (by linarith)
          have hcond : 2 < K i - 2 / (r : ℝ) *
              ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < D),
                ⟪designVec X βStar, u k⟫ ^ 2 / (σ i) ^ 2 := by rw [hsum_div]; linarith
          have hsig := upperF_le_exp_signal X u βStar hσi_pos hD_pos hr1 hcond
          have hexp_mono : Real.exp ((1 / (2 * (σ i) ^ 2)) * S₀) *
              Real.exp (((r : ℝ) / 2) * Real.sqrt (K i)) *
              Real.exp (-((r : ℝ) * K i) / 4) ≤ boundExp i := by
            rw [← Real.exp_add, ← Real.exp_add]; dsimp only [boundExp]; apply Real.exp_le_exp.mpr
            have hr_le_q : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hr2
            have hD1_le_r : (D : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr1
            have h1 : ((r : ℝ) / 2) * Real.sqrt (K i) ≤ ((q : ℝ) / 2) * Real.sqrt (K i) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
            nlinarith
          have hfrac_le : ((r : ℝ) - (D : ℝ)) / (r : ℝ) ≤ 1 :=
            (div_le_one hr_pos).mpr (sub_le_self _ (Nat.cast_nonneg _))
          have hw_le : (((r : ℝ) - (D : ℝ)) / (r : ℝ)) * termP q r (K i) ≤ 1 := by
            nlinarith [termP_nonneg q r (K i), termP_le_one q r (K i)]
          exact (mul_le_mul_of_nonneg_right hw_le
            (upperF_nonneg X u βStar (σ i) (K i) r)).trans
            ((one_mul _).le.trans (hsig.trans hexp_mono))
        exact (Finset.sum_le_sum hterm).trans_eq (by simp [N, q])
      · dsimp only [boundExp]; rw [Real.isLittleO_exp_comp_exp_comp]
        have hEq : (fun i : ι ↦
            -(K i * (((D : ℝ) + 1 - ηTilde) / 4) - (1 / (2 * (σ i) ^ 2)) * S₀) -
              ((1 / (2 * (σ i) ^ 2)) * S₀ +
                ((q : ℝ) / 2) * Real.sqrt (K i) - (((D : ℝ) + 1) * K i) / 4)) =
            (fun t : ℝ ↦ (ηTilde / 4) * t - ((q : ℝ) / 2) * Real.sqrt t) ∘ K := by
          ext i; dsimp only [Function.comp_apply]; ring
        rw [hEq]
        have hlin : Tendsto
            (fun t : ℝ ↦ (ηTilde / 8) * t +
              (-(((q : ℝ) / 2) ^ 2 / (4 * (ηTilde / 8))))) atTop atTop :=
          tendsto_atTop_add_const_right atTop _
            (Tendsto.const_mul_atTop (by positivity) tendsto_id)
        refine (tendsto_atTop_mono' atTop ?_ hlin).comp hK
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hle := mul_sqrt_le_linear (c := (q : ℝ) / 2) (δ := ηTilde / 8) (by positivity) ht
        linarith

end JointSmallNoiseAsymptotics

section OrthonormalDesign

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Matrix (Fin n) (Fin p) ℝ} {βStar : Fin p → ℝ}

/-! ### Part 6: Orthonormal Design Case and Basis-Free Bound Functions -/

/-- For every `n × p` design matrix `X` and coefficient vector `βStar : Fin p → ℝ`, the dimension
`modelDim (trueModel X βStar)` is at most `min n p`. -/
theorem modelDim_trueModel_le_min (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) :
    modelDim (trueModel X βStar) ≤ min n p := by
  refine le_min (modelDim_le (trueModel X βStar)) ?_
  rw [modelDim_def, trueModel_def]
  have hsub : {designCol X j | (j : Fin p) (_ : βStar j ≠ 0)} ⊆ Set.range (designCol X) := by
    rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
  exact (Submodule.finrank_mono (Submodule.span_mono hsub)).trans
    ((finrank_range_le_card (R := ℝ) (designCol X)).trans (by simp))

/-- Basis-free single-coordinate Gaussian tail term `G_l` for an orthonormal leading design. -/
noncomputable def lowerGOrth (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) : ℝ :=
  if hl : 1 ≤ l ∧ l ≤ modelDim (trueModel X βStar) then
    let idx : Fin p := ⟨l - 1, by
      have := (modelDim_trueModel_le_min X βStar).trans (Nat.min_le_right n p); omega⟩
    2 - (stdNormalCDF (Real.sqrt ((l : ℝ) * K) - βStar idx / σ) +
      stdNormalCDF (Real.sqrt ((l : ℝ) * K) + βStar idx / σ))
  else
    2 * (1 - stdNormalCDF (Real.sqrt ((l : ℝ) * K)))
theorem lowerGOrth_def (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) :
    lowerGOrth X βStar σ K l =
      if hl : 1 ≤ l ∧ l ≤ modelDim (trueModel X βStar) then
        let idx : Fin p := ⟨l - 1, by
          have := (modelDim_trueModel_le_min X βStar).trans (Nat.min_le_right n p); omega⟩
        2 - (stdNormalCDF (Real.sqrt ((l : ℝ) * K) - βStar idx / σ) +
          stdNormalCDF (Real.sqrt ((l : ℝ) * K) + βStar idx / σ))
      else 2 * (1 - stdNormalCDF (Real.sqrt ((l : ℝ) * K))) := by rfl

theorem lowerGOrth_of_le_modelDim (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ modelDim (trueModel X βStar)) :
    let idx : Fin p := ⟨l - 1, by
      have := (modelDim_trueModel_le_min X βStar).trans (Nat.min_le_right n p); omega⟩
    lowerGOrth X βStar σ K l =
      2 - (stdNormalCDF (Real.sqrt ((l : ℝ) * K) - βStar idx / σ) +
        stdNormalCDF (Real.sqrt ((l : ℝ) * K) + βStar idx / σ)) := by
  dsimp only; rw [lowerGOrth_def, dite_eq_left ⟨hl1, hl2⟩]

theorem lowerGOrth_of_modelDim_lt (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl : modelDim (trueModel X βStar) < l) :
    lowerGOrth X βStar σ K l = 2 * (1 - stdNormalCDF (Real.sqrt ((l : ℝ) * K))) := by
  rw [lowerGOrth_def, dite_eq_right (fun h : 1 ≤ l ∧ l ≤ modelDim (trueModel X βStar) ↦ by omega)]

theorem lowerGOrth_pos (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ) (l : ℕ) :
    0 < lowerGOrth X βStar σ K l := by
  rw [lowerGOrth_def]; split_ifs with hl
  · dsimp only
    set idx : Fin p := ⟨l - 1, by
      have := (modelDim_trueModel_le_min X βStar).trans (Nat.min_le_right n p); omega⟩
    linarith [stdNormalCDF_lt_one (Real.sqrt ((l : ℝ) * K) - βStar idx / σ),
      stdNormalCDF_lt_one (Real.sqrt ((l : ℝ) * K) + βStar idx / σ)]
  · linarith [stdNormalCDF_lt_one (Real.sqrt ((l : ℝ) * K))]

theorem lowerGOrth_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ) (l : ℕ) :
    0 ≤ lowerGOrth X βStar σ K l := (lowerGOrth_pos X βStar σ K l).le

/-- Basis-free single-coordinate Gaussian shell term `H_l` for an orthonormal leading design. -/
noncomputable def lowerHOrth (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) : ℝ :=
  if hl : 2 ≤ l ∧ l ≤ modelDim (trueModel X βStar) then
    let idx : Fin p := ⟨l - 1, by
      have := (modelDim_trueModel_le_min X βStar).trans (Nat.min_le_right n p); omega⟩
    stdNormalCDF (Real.sqrt ((l : ℝ) * K) - βStar idx / σ) +
      stdNormalCDF (Real.sqrt ((l : ℝ) * K) + βStar idx / σ) -
      (stdNormalCDF (Real.sqrt K - βStar idx / σ) +
        stdNormalCDF (Real.sqrt K + βStar idx / σ))
  else
    2 * (stdNormalCDF (Real.sqrt ((l : ℝ) * K)) - stdNormalCDF (Real.sqrt K))
theorem lowerHOrth_def (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) :
    lowerHOrth X βStar σ K l =
      if hl : 2 ≤ l ∧ l ≤ modelDim (trueModel X βStar) then
        let idx : Fin p := ⟨l - 1, by
          have := (modelDim_trueModel_le_min X βStar).trans (Nat.min_le_right n p); omega⟩
        stdNormalCDF (Real.sqrt ((l : ℝ) * K) - βStar idx / σ) +
          stdNormalCDF (Real.sqrt ((l : ℝ) * K) + βStar idx / σ) -
          (stdNormalCDF (Real.sqrt K - βStar idx / σ) +
            stdNormalCDF (Real.sqrt K + βStar idx / σ))
      else 2 * (stdNormalCDF (Real.sqrt ((l : ℝ) * K)) - stdNormalCDF (Real.sqrt K)) := by rfl

theorem lowerHOrth_of_le_modelDim (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl1 : 2 ≤ l) (hl2 : l ≤ modelDim (trueModel X βStar)) :
    let idx : Fin p := ⟨l - 1, by
      have := (modelDim_trueModel_le_min X βStar).trans (Nat.min_le_right n p); omega⟩
    lowerHOrth X βStar σ K l =
      stdNormalCDF (Real.sqrt ((l : ℝ) * K) - βStar idx / σ) +
        stdNormalCDF (Real.sqrt ((l : ℝ) * K) + βStar idx / σ) -
        (stdNormalCDF (Real.sqrt K - βStar idx / σ) +
          stdNormalCDF (Real.sqrt K + βStar idx / σ)) := by
  dsimp only; rw [lowerHOrth_def, dite_eq_left ⟨hl1, hl2⟩]

theorem lowerHOrth_of_modelDim_lt (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl : modelDim (trueModel X βStar) < l) :
    lowerHOrth X βStar σ K l =
      2 * (stdNormalCDF (Real.sqrt ((l : ℝ) * K)) - stdNormalCDF (Real.sqrt K)) := by
  rw [lowerHOrth_def, dite_eq_right (fun h : 2 ≤ l ∧ l ≤ modelDim (trueModel X βStar) ↦ by omega)]

theorem lowerHOrth_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 0 ≤ K) {l : ℕ} (hl : 1 ≤ l) :
    0 ≤ lowerHOrth X βStar σ K l := by
  have hle : Real.sqrt K ≤ Real.sqrt ((l : ℝ) * K) := by
    have hl_cast : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [lowerHOrth_def]; split_ifs with hcond
  · dsimp only
    set c := βStar ⟨l - 1, by
      have := (modelDim_trueModel_le_min X βStar).trans (Nat.min_le_right n p); omega⟩ / σ
    linarith [monotone_stdNormalCDF (by linarith : Real.sqrt K - c ≤ Real.sqrt ((l : ℝ) * K) - c),
      monotone_stdNormalCDF (by linarith : Real.sqrt K + c ≤ Real.sqrt ((l : ℝ) * K) + c)]
  · linarith [monotone_stdNormalCDF hle]

/-- Basis-free recursive lower-bound factor `f̲_l` for an orthonormal leading design. -/
noncomputable def lowerFOrth (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => lowerGOrth X βStar σ K 1
  | l + 2 => lowerGOrth X βStar σ K (l + 2) +
      lowerHOrth X βStar σ K (l + 2) * lowerFOrth X βStar σ K (l + 1)
@[simp] theorem lowerFOrth_zero (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ) :
    lowerFOrth X βStar σ K 0 = 0 := by rfl
@[simp] theorem lowerFOrth_one (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ) :
    lowerFOrth X βStar σ K 1 = lowerGOrth X βStar σ K 1 := by rfl
theorem lowerFOrth_add_two (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) :
    lowerFOrth X βStar σ K (l + 2) =
      lowerGOrth X βStar σ K (l + 2) +
        lowerHOrth X βStar σ K (l + 2) * lowerFOrth X βStar σ K (l + 1) := by rfl

theorem lowerFOrth_succ (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl : 1 ≤ l) :
    lowerFOrth X βStar σ K (l + 1) =
      lowerGOrth X βStar σ K (l + 1) +
        lowerHOrth X βStar σ K (l + 1) * lowerFOrth X βStar σ K l := by
  cases l with | zero => omega | succ _ => rfl

theorem lowerFOrth_of_two_le (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl : 2 ≤ l) :
    lowerFOrth X βStar σ K l =
      lowerGOrth X βStar σ K l + lowerHOrth X βStar σ K l * lowerFOrth X βStar σ K (l - 1) := by
  rcases l with _ | _ | m <;> first | omega | rfl

theorem lowerFOrth_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 0 ≤ K) (l : ℕ) : 0 ≤ lowerFOrth X βStar σ K l := by
  induction l with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => exact lowerGOrth_nonneg X βStar σ K 1
    | succ k =>
      rw [lowerFOrth_add_two]
      exact add_nonneg (lowerGOrth_nonneg X βStar σ K (k + 2))
        (mul_nonneg (lowerHOrth_nonneg X βStar σ hK (by omega)) ih)

theorem lowerFOrth_pos (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 0 ≤ K) {l : ℕ} (hl : 1 ≤ l) : 0 < lowerFOrth X βStar σ K l := by
  rcases l with _ | _ | m
  · omega
  · exact lowerGOrth_pos X βStar σ K 1
  · rw [lowerFOrth_add_two]
    exact add_pos_of_pos_of_nonneg (lowerGOrth_pos X βStar σ K (m + 2))
      (mul_nonneg (lowerHOrth_nonneg X βStar σ hK (by omega))
        (lowerFOrth_nonneg X βStar σ hK (m + 1)))

/-- Basis-free signal-regime chi-squared CDF maximum for an orthonormal leading design. -/
noncomputable def upperFSignalMaxOrth (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) (r : ℕ) : ℝ :=
  (Finset.Icc (r - modelDim (trueModel X βStar) + 1) r).fold max 0 (fun l ↦
    chiSqCDF l ((l : ℝ) * K / 2 -
      ∑ k ∈ Finset.univ.filter
          (fun k : Fin p ↦ r ≤ (k : ℕ) + l ∧ (k : ℕ) < modelDim (trueModel X βStar)),
        (βStar k) ^ 2 / σ ^ 2))
theorem upperFSignalMaxOrth_def (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) (r : ℕ) :
    upperFSignalMaxOrth X βStar σ K r =
      (Finset.Icc (r - modelDim (trueModel X βStar) + 1) r).fold max 0 (fun l ↦
        chiSqCDF l ((l : ℝ) * K / 2 -
          ∑ k ∈ Finset.univ.filter
              (fun k : Fin p ↦ r ≤ (k : ℕ) + l ∧ (k : ℕ) < modelDim (trueModel X βStar)),
            (βStar k) ^ 2 / σ ^ 2)) := by rfl

/-- Basis-free upper-bound factor `f̅_r` for an orthonormal leading design. -/
noncomputable def upperFOrth (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) (r : ℕ) : ℝ :=
  1 - max (upperFNoiseMax (modelDim (trueModel X βStar)) r K) (upperFSignalMaxOrth X βStar σ K r)
theorem upperFOrth_def (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) (r : ℕ) :
    upperFOrth X βStar σ K r =
      1 - max (upperFNoiseMax (modelDim (trueModel X βStar)) r K)
        (upperFSignalMaxOrth X βStar σ K r) := by rfl

/-- Basis-free explicit FDR lower bound `b(K, β*, σ²)` for an orthonormal leading design. -/
noncomputable def fdrLowerBoundOrth (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
    (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
      termP (min n p) r K * lowerFOrth X βStar σ K r
theorem fdrLowerBoundOrth_def (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ) :
    fdrLowerBoundOrth X βStar σ K =
      ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
          termP (min n p) r K * lowerFOrth X βStar σ K r := by rfl

/-- When `modelDim (trueModel X βStar) < min n p` and `K > 0`, `fdrLowerBoundOrth X βStar σ K` is
strictly positive. -/
theorem fdrLowerBoundOrth_pos (σ : ℝ) {K : ℝ}
    (hDim : modelDim (trueModel X βStar) < min n p) (hK : 0 < K) :
    0 < fdrLowerBoundOrth X βStar σ K := by
  rw [fdrLowerBoundOrth_def]
  refine Finset.sum_pos (fun r hr ↦ ?_) ⟨min n p, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  rcases Finset.mem_Icc.mp hr with ⟨hr1, _⟩
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr (Nat.cast_lt.mpr (by omega)))
    (Nat.cast_pos.mpr (by omega))) (termP_pos hK)) (lowerFOrth_pos X βStar σ hK.le (by omega))

/-- Basis-free explicit FDR upper bound `B(K, β*, σ²)` for an orthonormal leading design. -/
noncomputable def fdrUpperBoundOrth (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ)
    (σ K : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
    (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
      termP (min n p) r K * upperFOrth X βStar σ K r
theorem fdrUpperBoundOrth_def (X : Matrix (Fin n) (Fin p) ℝ) (βStar : Fin p → ℝ) (σ K : ℝ) :
    fdrUpperBoundOrth X βStar σ K =
      ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
          termP (min n p) r K * upperFOrth X βStar σ K r := by rfl

/-- When the leading columns `firstCol X` are orthonormal, `βStar` vanishes on indices `≥ min n p`,
and `u` extends `firstCol X`, the inner product `⟪designVec X βStar, u_m⟫` equals `βStar_m` for
every `m < min n p`. -/
theorem inner_designVec_eq_coeff_of_orthonormal (hX : Orthonormal ℝ (firstCol X))
    (hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu_ext : ∀ j : Fin (min n p), u ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ = firstCol X j)
    {m : ℕ} (hm : m < min n p) :
    ⟪designVec X βStar, u ⟨m, hm.trans_le (Nat.min_le_left n p)⟩⟫ =
      βStar ⟨m, hm.trans_le (Nat.min_le_right n p)⟩ := by
  let jm : Fin (min n p) := ⟨m, hm⟩
  rw [hu_ext jm, designVec_eq_sum_firstCol X hsupp, sum_inner, Finset.sum_eq_single jm]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hX.1 jm, one_pow, mul_one]
  · intro j _ hne; rw [real_inner_smul_left, hX.2 hne, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ jm) hnot

/-- Agreement `lowerGOrth = lowerG` when `u` extends the orthonormal prefix `firstCol X` and
`βStar` vanishes on indices `≥ min n p`. -/
theorem lowerGOrth_eq_lowerG (hX : Orthonormal ℝ (firstCol X))
    (hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu_ext : ∀ j : Fin (min n p), u ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ = firstCol X j)
    (σ K : ℝ) (l : ℕ) : lowerGOrth X βStar σ K l = lowerG X u βStar σ K l := by
  rw [lowerGOrth_def, lowerG_def]; split_ifs with hl
  · dsimp only
    have hm : l - 1 < min n p := by have := modelDim_trueModel_le_min X βStar; omega
    rw [inner_designVec_eq_coeff_of_orthonormal hX hsupp hu_ext hm]
  · rfl

/-- Agreement `lowerHOrth = lowerH` when `u` extends the orthonormal prefix `firstCol X` and
`βStar` vanishes on indices `≥ min n p`. -/
theorem lowerHOrth_eq_lowerH (hX : Orthonormal ℝ (firstCol X))
    (hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu_ext : ∀ j : Fin (min n p), u ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ = firstCol X j)
    (σ K : ℝ) (l : ℕ) : lowerHOrth X βStar σ K l = lowerH X u βStar σ K l := by
  rw [lowerHOrth_def, lowerH_def]; split_ifs with hl
  · dsimp only
    have hm : l - 1 < min n p := by have := modelDim_trueModel_le_min X βStar; omega
    rw [inner_designVec_eq_coeff_of_orthonormal hX hsupp hu_ext hm]
  · rfl

/-- Agreement `lowerFOrth = lowerF` when `u` extends the orthonormal prefix `firstCol X` and
`βStar` vanishes on indices `≥ min n p`. -/
theorem lowerFOrth_eq_lowerF (hX : Orthonormal ℝ (firstCol X))
    (hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu_ext : ∀ j : Fin (min n p), u ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ = firstCol X j)
    (σ K : ℝ) (l : ℕ) : lowerFOrth X βStar σ K l = lowerF X u βStar σ K l := by
  induction l with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      rw [Nat.zero_add, lowerFOrth_one, lowerF_one]
      exact lowerGOrth_eq_lowerG hX hsupp hu_ext σ K 1
    | succ k =>
      rw [lowerFOrth_add_two, lowerF_add_two, lowerGOrth_eq_lowerG hX hsupp hu_ext σ K (k + 2),
        lowerHOrth_eq_lowerH hX hsupp hu_ext σ K (k + 2), ih]

/-- Agreement `upperFSignalMaxOrth = upperFSignalMax` when `u` extends the orthonormal prefix
`firstCol X` and `βStar` vanishes on indices `≥ min n p`. -/
theorem upperFSignalMaxOrth_eq_upperFSignalMax (hX : Orthonormal ℝ (firstCol X))
    (hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu_ext : ∀ j : Fin (min n p), u ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ = firstCol X j)
    (σ K : ℝ) (r : ℕ) : upperFSignalMaxOrth X βStar σ K r = upperFSignalMax X u βStar σ K r := by
  rw [upperFSignalMaxOrth_def, upperFSignalMax_def]; congr 1; ext l; congr 1; congr 1
  have hd_min : modelDim (trueModel X βStar) ≤ min n p := modelDim_trueModel_le_min X βStar
  refine Finset.sum_bij
    (fun k hk ↦ (⟨k.1, ((Finset.mem_filter.mp hk).2.2.trans_le hd_min).trans_le
      (Nat.min_le_left n p)⟩ : Fin n))
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq)) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
    exact ⟨⟨j.1, (h2.trans_le hd_min).trans_le (Nat.min_le_right n p)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1, h2⟩⟩, by ext; rfl⟩
  · have hm : (k : ℕ) < min n p := (Finset.mem_filter.mp hk).2.2.trans_le hd_min
    have hcoeff := inner_designVec_eq_coeff_of_orthonormal hX hsupp hu_ext hm
    have hk_eq : (⟨(k : ℕ), hm.trans_le (Nat.min_le_right n p)⟩ : Fin p) = k := by ext; rfl
    rw [hk_eq] at hcoeff; rw [hcoeff]

/-- Agreement `upperFOrth = upperF` when `u` extends the orthonormal prefix `firstCol X` and
`βStar` vanishes on indices `≥ min n p`. -/
theorem upperFOrth_eq_upperF (hX : Orthonormal ℝ (firstCol X))
    (hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu_ext : ∀ j : Fin (min n p), u ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ = firstCol X j)
    (σ K : ℝ) (r : ℕ) : upperFOrth X βStar σ K r = upperF X u βStar σ K r := by
  rw [upperFOrth_def, upperF_def, upperFSignalMaxOrth_eq_upperFSignalMax hX hsupp hu_ext σ K r]

/-- Agreement `fdrLowerBoundOrth = fdrLowerBound` when `u` extends the orthonormal prefix
`firstCol X` and `βStar` vanishes on indices `≥ min n p`. -/
theorem fdrLowerBoundOrth_eq_fdrLowerBound (hX : Orthonormal ℝ (firstCol X))
    (hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu_ext : ∀ j : Fin (min n p), u ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ = firstCol X j)
    (σ K : ℝ) : fdrLowerBoundOrth X βStar σ K = fdrLowerBound X u βStar σ K := by
  rw [fdrLowerBoundOrth_def, fdrLowerBound_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [lowerFOrth_eq_lowerF hX hsupp hu_ext σ K r]

/-- Agreement `fdrUpperBoundOrth = fdrUpperBound` when `u` extends the orthonormal prefix
`firstCol X` and `βStar` vanishes on indices `≥ min n p`. -/
theorem fdrUpperBoundOrth_eq_fdrUpperBound (hX : Orthonormal ℝ (firstCol X))
    (hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0)
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu_ext : ∀ j : Fin (min n p), u ⟨j.1, j.2.trans_le (Nat.min_le_left n p)⟩ = firstCol X j)
    (σ K : ℝ) : fdrUpperBoundOrth X βStar σ K = fdrUpperBound X u βStar σ K := by
  rw [fdrUpperBoundOrth_def, fdrUpperBound_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [upperFOrth_eq_upperF hX hsupp hu_ext σ K r]

/-- Basis-free two-sided FDR bounds `fdrLowerBoundOrth ≤ FDR(m̂(K)) ≤ fdrUpperBoundOrth` when the
leading columns `firstCol X` are orthonormal, `m* ∈ ℳ`, and `βStar` vanishes on indices
`≥ min n p`. -/
theorem fdr_selectedModel_mem_Icc_bounds_orth (hX : Orthonormal ℝ (firstCol X))
    (hmStar : trueModel X βStar ∈ modelCollection X)
    (hsupp : ∀ k : Fin p, min n p ≤ (k : ℕ) → βStar k = 0)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K) :
    fdrLowerBoundOrth X βStar σ K ≤ fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ∧
      fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ≤ fdrUpperBoundOrth X βStar σ K := by
  obtain ⟨u, hu, hu_ext⟩ := exists_isAdaptedOrthonormalBasis_of_orthonormal hX
  rw [fdrLowerBoundOrth_eq_fdrLowerBound hX hsupp hu_ext σ K,
    fdrUpperBoundOrth_eq_fdrUpperBound hX hsupp hu_ext σ K]
  exact fdr_selectedModel_mem_Icc_bounds hX.linearIndependent hmStar hu hσ hε hY hK

/-- Basis-free two-sided FDR bounds when `firstCol X` is orthonormal, `βStar` has ordered support,
and `modelDim (trueModel X βStar) < min n p`. -/
theorem fdr_selectedModel_mem_Icc_bounds_orth_of_isOrderedSupport
    (hX : Orthonormal ℝ (firstCol X)) (hord : IsOrderedSupport βStar)
    (hDim : modelDim (trueModel X βStar) < min n p)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K) :
    fdrLowerBoundOrth X βStar σ K ≤ fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ∧
      fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ≤ fdrUpperBoundOrth X βStar σ K :=
  fdr_selectedModel_mem_Icc_bounds_orth hX
    (trueModel_mem_modelCollection_of_isOrderedSupport hX.linearIndependent hord)
    (βStar_eq_zero_of_min_le hX.linearIndependent hord hDim) hσ hε hY hK

/-- Basis-free two-sided FDR bounds in the low-dimensional orthonormal setting `p ≤ n` with
`m* ∈ ℳ`. -/
theorem fdr_selectedModel_mem_Icc_bounds_orth_of_le
    (hX : Orthonormal ℝ (firstCol X)) (hp : p ≤ n)
    (hmStar : trueModel X βStar ∈ modelCollection X)
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K) :
    fdrLowerBoundOrth X βStar σ K ≤ fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ∧
      fdr P X βStar (fun ω ↦ selectedModel X σ K (Y ω)) ≤ fdrUpperBoundOrth X βStar σ K :=
  fdr_selectedModel_mem_Icc_bounds_orth hX hmStar
    (fun k hk ↦ by have := k.2; have := Nat.min_eq_right hp; omega) hσ hε hY hK

end OrthonormalDesign

section HighDimWitness

/-! ### Part 7: Concrete High-Dimensional (`n = 4, p = 6`) Non-Vacuity Witness -/

/-- Explicit `4 × 6` high-dimensional design matrix `[I_4 | 0]` whose first `min 4 6 = 4` columns
form the standard orthonormal basis of `ℝ⁴`. -/
def highDimExampleX : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
theorem highDimExampleX_def :
    highDimExampleX = Matrix.of fun (i : Fin 4) (j : Fin 6) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 :=
  by rfl
@[simp, grind =] theorem highDimExampleX_apply (i : Fin 4) (j : Fin 6) :
    highDimExampleX i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

/-- Ordered sparse signal vector `β* = (3, 2, 0, 0, 0, 0) ∈ ℝ⁶` of active dimension `2 < 4`. -/
def highDimExampleBeta : Fin 6 → ℝ := ![3, 2, 0, 0, 0, 0]
theorem highDimExampleBeta_def : highDimExampleBeta = ![3, 2, 0, 0, 0, 0] := by rfl

/-- Canonical Gaussian response map `ω ↦ X β* + ω` on `(ℝ⁴, gaussianNoiseLaw 4 1)`. -/
def highDimExampleResponse (ω : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  designVec highDimExampleX highDimExampleBeta + ω
theorem highDimExampleResponse_def (ω : EuclideanSpace ℝ (Fin 4)) :
    highDimExampleResponse ω = designVec highDimExampleX highDimExampleBeta + ω := by rfl

/-- The first `min 4 6 = 4` columns of `highDimExampleX` are orthonormal in `ℝ⁴`. -/
theorem orthonormal_firstCol_highDimExampleX : Orthonormal ℝ (firstCol highDimExampleX) := by
  have hEq : firstCol highDimExampleX =
      (fun i : Fin 4 ↦ EuclideanSpace.single i (1 : ℝ)) ∘
        (fun j : Fin (min 4 6) ↦ (⟨j.1, j.2⟩ : Fin 4)) := by
    ext j i
    let j₄ : Fin 4 := ⟨j.1, j.2⟩
    change firstCol highDimExampleX j i = EuclideanSpace.single j₄ (1 : ℝ) i
    rw [firstCol_apply, highDimExampleX_apply, PiLp.single_apply]
    by_cases hij : i = j₄
    · subst hij; simp [j₄]
    · have hval : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hij (Fin.ext hv)
      simp [hij, hval]
  rw [hEq]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).comp _
    fun a b h ↦ Fin.ext (Fin.mk.inj h)

/-- The first `min 4 6 = 4` columns of `highDimExampleX` are linearly independent over `ℝ`. -/
theorem linearIndependent_firstCol_highDimExampleX :
    LinearIndependent ℝ (firstCol highDimExampleX) :=
  orthonormal_firstCol_highDimExampleX.linearIndependent

/-- The sparse signal `highDimExampleBeta = ![3, 2, 0, 0, 0, 0]` satisfies `IsOrderedSupport`. -/
theorem isOrderedSupport_highDimExampleBeta : IsOrderedSupport highDimExampleBeta := by
  rw [isOrderedSupport_iff]; intro i j hij hj
  fin_cases j <;> fin_cases i <;> simp [highDimExampleBeta] at hij hj ⊢

/-- The true model generated by `highDimExampleX` and `highDimExampleBeta` equals
`nestedModel highDimExampleX 2`. -/
theorem trueModel_highDimExample :
    trueModel highDimExampleX highDimExampleBeta = nestedModel highDimExampleX 2 := by
  rw [trueModel_def, nestedModel_def]; congr 1; ext v; constructor
  · rintro ⟨j, hj, rfl⟩; fin_cases j
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    all_goals simp [highDimExampleBeta] at hj
  · rintro ⟨j, hj, rfl⟩; fin_cases j
    · exact ⟨0, by norm_num [highDimExampleBeta], rfl⟩
    · exact ⟨1, by norm_num [highDimExampleBeta], rfl⟩
    all_goals simp at hj

/-- The true model dimension for `(highDimExampleX, highDimExampleBeta)` equals `2`. -/
theorem modelDim_trueModel_highDimExample :
    modelDim (trueModel highDimExampleX highDimExampleBeta) = 2 := by
  rw [trueModel_highDimExample]
  exact modelDim_nestedModel linearIndependent_firstCol_highDimExampleX (by decide)

/-- Bundled high-dimensional (`n = 4 < 6 = p`, `q = 4`, `D_{m*} = 2`, `σ = 1`) joint verification
of the non-asymptotic FDR factorization, explicit orthonormal lower and upper bounds, strict FDR
positivity, large-`K` convergence and log-FDR large-deviation bounds, and predictive risk
difference decomposition. -/
theorem highDimExample_joint_verification :
    let P₀ : Measure (EuclideanSpace ℝ (Fin 4)) := gaussianNoiseLaw 4 1
    let X₀ := highDimExampleX
    let β₀ := highDimExampleBeta
    let Y₀ := highDimExampleResponse
    (∃ u : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)),
      IsAdaptedOrthonormalBasis X₀ u ∧
        ∀ K : ℝ, fdr P₀ X₀ β₀ (fun ω ↦ selectedModel X₀ 1 K (Y₀ ω)) =
          ∑ r ∈ Finset.Icc (3 : ℕ) 4,
            (((r : ℝ) - 2) / (r : ℝ)) * termP 4 r K * termQ P₀ Y₀ u 1 K r) ∧
    (∀ K > 0, 0 < fdrLowerBoundOrth X₀ β₀ 1 K ∧
      fdrLowerBoundOrth X₀ β₀ 1 K ≤ fdr P₀ X₀ β₀ (fun ω ↦ selectedModel X₀ 1 K (Y₀ ω)) ∧
      fdr P₀ X₀ β₀ (fun ω ↦ selectedModel X₀ 1 K (Y₀ ω)) ≤ fdrUpperBoundOrth X₀ β₀ 1 K) ∧
    (∀ K > 0,
      kschischangFDRLowerBound X₀ β₀ K ≤ fdr P₀ X₀ β₀ (fun ω ↦ selectedModel X₀ 1 K (Y₀ ω)) ∧
      0 < fdr P₀ X₀ β₀ (fun ω ↦ selectedModel X₀ 1 K (Y₀ ω))) ∧
    (Tendsto (fun K ↦ fdr P₀ X₀ β₀ (fun ω ↦ selectedModel X₀ 1 K (Y₀ ω))) atTop (𝓝 0) ∧
      (∀ η > 0, (fun K ↦ fdr P₀ X₀ β₀ (fun ω ↦ selectedModel X₀ 1 K (Y₀ ω))) =o[atTop]
        (fun K ↦ Real.exp (-K * (1 / 2 - η)))) ∧
      -3 / 2 ≤ Filter.liminf
        (fun K ↦ (1 / K) * Real.log (fdr P₀ X₀ β₀ (fun ω ↦ selectedModel X₀ 1 K (Y₀ ω)))) atTop ∧
      Filter.limsup
        (fun K ↦ (1 / K) * Real.log (fdr P₀ X₀ β₀ (fun ω ↦ selectedModel X₀ 1 K (Y₀ ω))))
        atTop ≤ -1 / 2) ∧
    (∀ K K' : ℝ,
      expectedPredError P₀ X₀ Y₀ (fun ω ↦ selectedModel X₀ 1 K (Y₀ ω)) -
          expectedPredError P₀ X₀ Y₀ (fun ω ↦ selectedModel X₀ 1 K' (Y₀ ω)) =
        (∫ ω, ‖designVec X₀ (olsEstimator X₀ (Y₀ ω) (selectedModel X₀ 1 2 (Y₀ ω))) -
            designVec X₀ (olsEstimator X₀ (Y₀ ω) (selectedModel X₀ 1 K (Y₀ ω)))‖ ^ 2 ∂P₀) -
        (∫ ω, ‖designVec X₀ (olsEstimator X₀ (Y₀ ω) (selectedModel X₀ 1 2 (Y₀ ω))) -
            designVec X₀ (olsEstimator X₀ (Y₀ ω) (selectedModel X₀ 1 K' (Y₀ ω)))‖ ^ 2 ∂P₀) -
        2 * ∫ ω, ⟪designVec X₀ (olsEstimator X₀ (Y₀ ω) (selectedModel X₀ 1 2 (Y₀ ω))) - Y₀ ω,
            designVec X₀ (olsEstimator X₀ (Y₀ ω) (selectedModel X₀ 1 K' (Y₀ ω))) -
              designVec X₀ (olsEstimator X₀ (Y₀ ω) (selectedModel X₀ 1 K (Y₀ ω)))⟫ ∂P₀) := by
  dsimp only
  let P₀ : Measure (EuclideanSpace ℝ (Fin 4)) := gaussianNoiseLaw 4 1
  have hε : HasLaw (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (gaussianNoiseLaw 4 1) P₀ := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hY : ∀ ω, highDimExampleResponse ω =
      designVec highDimExampleX highDimExampleBeta + id ω := highDimExampleResponse_def
  have hX_orth := orthonormal_firstCol_highDimExampleX
  have hX_li := linearIndependent_firstCol_highDimExampleX
  have hord := isOrderedSupport_highDimExampleBeta
  have hmStar := trueModel_mem_modelCollection_of_isOrderedSupport hX_li hord
  have hdim_eq := modelDim_trueModel_highDimExample
  have hDim : modelDim (trueModel highDimExampleX highDimExampleBeta) < min 4 6 := by
    rw [hdim_eq]; decide
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨?_, ?_, ?_, ?_, fun K K' ↦ expectedPredError_selectedModel_sub_eq hX_li hε hY K K'⟩
  · obtain ⟨u, hu, _⟩ := exists_isAdaptedOrthonormalBasis_of_orthonormal hX_orth
    refine ⟨u, hu, fun K ↦ ?_⟩
    have hfac := fdr_selectedModel_eq_sum_termP_mul_termQ hX_li hmStar hu hσ hε hY K
    have hmin : min 4 6 = 4 := by decide
    rw [hdim_eq, hmin] at hfac; simpa using hfac
  · intro K hK
    have hb := fdr_selectedModel_mem_Icc_bounds_orth_of_isOrderedSupport
      hX_orth hord hDim hσ hε hY hK
    exact ⟨fdrLowerBoundOrth_pos 1 hDim hK, hb.1, hb.2⟩
  · exact fun K hK ↦ ⟨kschischangFDRLowerBound_le_fdr_selectedModel hX_li hmStar hσ hε hY hK,
      fdr_selectedModel_pos hX_li hmStar hDim hσ hε hY hK⟩
  · refine ⟨tendsto_fdr_selectedModel_atTop hX_li hmStar hσ hε hY,
      fun η hη ↦ fdr_selectedModel_isLittleO_exp hX_li hmStar hσ hε hY hη, ?_,
      limsup_div_mul_log_fdr_le hX_li hmStar hDim hσ hε hY⟩
    have hinf := liminf_div_mul_log_fdr_ge hX_li hmStar hDim hσ hε hY
    have hc : -((2 : ℕ) : ℝ) / 2 - 1 / 2 = -3 / 2 := by norm_num
    rwa [hdim_eq, hc] at hinf

end HighDimWitness

end Papers.arxiv_2302_01831
