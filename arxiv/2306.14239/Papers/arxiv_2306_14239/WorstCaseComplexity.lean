module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, I. A. Limar, "Asymptotic
   analysis in multivariate worst case approximation with Gaussian kernels", arXiv:2306.14239
   (v1), https://arxiv.org/abs/2306.14239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14239.GaussianRKHS
public import Papers.arxiv_2306_14239.MGFCalculus

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Worst-Case Information Complexity, Optimal Rank-`n` Algorithms, and Tilted Integral Identities

This module formalizes the worst-case information-based complexity framework of Khartov and Limar
for multivariate approximation `APP_d : GaussRKHS d γ →L[ℝ] GaussianL2 d`: the class
`IsNRankAlgorithm` (`\mathcal{A}_{d, n}`) of `n`-rank continuous linear algorithms, worst-case
error `worstCaseError`, minimal worst-case error `minimalWorstCaseError`, the spectral ranking
`sortedEigenval` / `sortedEigenIdx` / `sortedEigenfun`, optimality of the truncated spectral
projection `optimalAlgorithm`, information complexity `infoComplexity`, the stars-and-bars
combinatorial formula via `maxCutoff`, and the exponentially tilted probabilistic representations
used for fixed-error and non-fixed-error asymptotics.

## Main declarations

- `Papers.«arxiv-2306.14239».IsNRankAlgorithm`,
  `Papers.«arxiv-2306.14239».isNRankAlgorithm_iff_rank_le`,
  `Papers.«arxiv-2306.14239».isNRankAlgorithm_zero_iff`,
  `Papers.«arxiv-2306.14239».isNRankAlgorithm_mono`: the class `\mathcal{A}_{d, n}` of `n`-rank
  continuous linear algorithms and its rank characterization.
- `Papers.«arxiv-2306.14239».worstCaseError`,
  `Papers.«arxiv-2306.14239».worstCaseError_eq_norm`,
  `Papers.«arxiv-2306.14239».minimalWorstCaseError`,
  `Papers.«arxiv-2306.14239».minimalWorstCaseError_zero`,
  `Papers.«arxiv-2306.14239».minimalWorstCaseError_eq_singularValue`: worst-case error `e(A)` and
  minimal worst-case error `e(d, n) = a_n(APP_d)`.
- `Papers.«arxiv-2306.14239».sortedEigenval`,
  `Papers.«arxiv-2306.14239».sortedEigenval_lt_one`,
  `Papers.«arxiv-2306.14239».sortedEigenval_mem_Ioo`,
  `Papers.«arxiv-2306.14239».hasSum_sortedEigenval`,
  `Papers.«arxiv-2306.14239».sortedEigenIdx`, `Papers.«arxiv-2306.14239».sortedEigenfun`,
  `Papers.«arxiv-2306.14239».optimalAlgorithm`,
  `Papers.«arxiv-2306.14239».minimalWorstCaseError_eq_sqrt_sortedEigenval`,
  `Papers.«arxiv-2306.14239».worstCaseError_optimalAlgorithm`: non-increasing spectral enumeration
  of the eigenvalues and eigenfunctions of `I_d`, and optimality of the `n`-term truncated
  spectral algorithm `S_{d, n}`.
- `Papers.«arxiv-2306.14239».infoComplexity`,
  `Papers.«arxiv-2306.14239».one_le_infoComplexity`,
  `Papers.«arxiv-2306.14239».infoComplexity_eq_sInf_eigenval`,
  `Papers.«arxiv-2306.14239».infoComplexity_eq_ncard`,
  `Papers.«arxiv-2306.14239».ncard_sum_eq_choose`,
  `Papers.«arxiv-2306.14239».infoComplexity_eq_sum_choose`,
  `Papers.«arxiv-2306.14239».maxCutoff`, `Papers.«arxiv-2306.14239».maxCutoff_eq_ceil_sub_one`,
  `Papers.«arxiv-2306.14239».infoComplexity_eq_sum_Iic_maxCutoff`: worst-case information
  complexity `n(d, ε)` and its exact combinatorial representation.
- `Papers.«arxiv-2306.14239».infoComplexity_eq_integral_geom`,
  `Papers.«arxiv-2306.14239».lemma_first_step`,
  `Papers.«arxiv-2306.14239».lemma_first_step_canonical`: geometric probabilistic integral formula
  for `n(d, ε)`.
- `Papers.«arxiv-2306.14239».infoComplexity_eq_integral_tilted`,
  `Papers.«arxiv-2306.14239».lemma_third_step`,
  `Papers.«arxiv-2306.14239».lemma_third_step_canonical`: exponentially tilted probabilistic
  integral formula for `n(d, ε)`.
- `Papers.«arxiv-2306.14239».infoComplexity_eq_integral_nuOpt`,
  `Papers.«arxiv-2306.14239».equation_fourth_step`,
  `Papers.«arxiv-2306.14239».equation_fourth_step_canonical`,
  `Papers.«arxiv-2306.14239».infoComplexity_eq_sum_prob_tilted_nuOpt`: optimal-tilting
  representations at `ν = nuOpt d γ ε`.

## Source correspondence

- `main.tex` (`arXiv:2306.14239v1`):
  - Section 1 (lines 121–138): `IsNRankAlgorithm`, `worstCaseError`, `minimalWorstCaseError`,
    `minimalWorstCaseError_zero`, `infoComplexity`.
  - Section 1 (lines 151–160, 182–183, `\label{approx-compl-repr1-eqnarray}`): `sortedEigenval`,
    `sortedEigenval_lt_one`, `sortedEigenval_mem_Ioo`, `hasSum_sortedEigenval`, `sortedEigenIdx`,
    `sortedEigenfun`, `optimalAlgorithm`, `worstCaseError_optimalAlgorithm`,
    `minimalWorstCaseError_eq_sqrt_sortedEigenval`, `infoComplexity_eq_sInf_eigenval`.
  - Section 2 (line 239) and Section 4 (lines 657–658): `maxCutoff`,
    `maxCutoff_eq_ceil_sub_one`, `infoComplexity_eq_sum_Iic_maxCutoff`,
    `infoComplexity_eq_sum_prob_tilted_nuOpt`.
  - Section 3 (`\label{lem_first_step}`, lines 278–312): `infoComplexity_eq_ncard`,
    `infoComplexity_eq_integral_geom`, `lemma_first_step`, `lemma_first_step_canonical`.
  - Section 3 (`\label{lem_third_step}`, lines 385–419): `infoComplexity_eq_integral_tilted`,
    `lemma_third_step`, `lemma_third_step_canonical`.
  - Section 3 (`\label{eq_fourth_step}`, lines 439–447): `infoComplexity_eq_integral_nuOpt`,
    `equation_fourth_step`, `equation_fourth_step_canonical`.
-/

public section

namespace Papers.arxiv_2306_14239

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ## `n`-rank algorithms, worst-case error, and minimal worst-case error -/

/-- The class `\mathcal{A}_{d, n}` of `n`-rank continuous linear algorithms
`f ↦ ∑ k : Fin n, ℓ k f • a k` from `GaussRKHS d γ` to `GaussianL2 d`. -/
def IsNRankAlgorithm (d : ℕ) (γ : ℝ) (n : ℕ) (A : GaussRKHS d γ →L[ℝ] GaussianL2 d) : Prop :=
  ∃ (a : Fin n → GaussianL2 d) (ℓ : Fin n → StrongDual ℝ (GaussRKHS d γ)),
    ∀ f : GaussRKHS d γ, A f = ∑ k : Fin n, ℓ k f • a k

/-- Defining equivalence for `IsNRankAlgorithm`. -/
lemma isNRankAlgorithm_def (d : ℕ) (γ : ℝ) (n : ℕ) (A : GaussRKHS d γ →L[ℝ] GaussianL2 d) :
    IsNRankAlgorithm d γ n A ↔
      ∃ (a : Fin n → GaussianL2 d) (ℓ : Fin n → StrongDual ℝ (GaussRKHS d γ)),
        ∀ f : GaussRKHS d γ, A f = ∑ k : Fin n, ℓ k f • a k :=
  Iff.rfl

/-- A continuous linear map `A : GaussRKHS d γ →L[ℝ] GaussianL2 d` belongs to
`\mathcal{A}_{d, n}` if and only if its linear-map rank is at most `n`. -/
theorem isNRankAlgorithm_iff_rank_le {d : ℕ} {γ : ℝ} {n : ℕ}
    {A : GaussRKHS d γ →L[ℝ] GaussianL2 d} :
    IsNRankAlgorithm d γ n A ↔ (A : GaussRKHS d γ →ₗ[ℝ] GaussianL2 d).rank ≤ n := by
  classical
  constructor
  · rintro ⟨a, ℓ, hA⟩
    have hrange : LinearMap.range (A : GaussRKHS d γ →ₗ[ℝ] GaussianL2 d) ≤
        Submodule.span ℝ (Set.range a) := by
      rintro _ ⟨f, rfl⟩
      change A f ∈ Submodule.span ℝ (Set.range a)
      rw [hA f]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ (ℓ k f) (Submodule.subset_span ⟨k, rfl⟩)
    calc
      (A : GaussRKHS d γ →ₗ[ℝ] GaussianL2 d).rank
          ≤ Module.rank ℝ (Submodule.span ℝ (Set.range a)) := Submodule.rank_mono hrange
      _ ≤ Cardinal.mk (Set.range a) := rank_span_le _
      _ ≤ Cardinal.mk (Fin n) := Cardinal.mk_range_le
      _ = n := by rw [Cardinal.mk_fintype, Fintype.card_fin]
  · intro hrank
    let R : Submodule ℝ (GaussianL2 d) :=
      LinearMap.range (A : GaussRKHS d γ →ₗ[ℝ] GaussianL2 d)
    have hlt : Module.rank ℝ R < Cardinal.aleph0 :=
      lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0)
    have hfinR : FiniteDimensional ℝ R := Module.rank_lt_aleph0_iff.mp hlt
    let m : ℕ := Module.finrank ℝ R
    have hm_le : m ≤ n := by
      have hcast : (m : Cardinal) ≤ n := by
        dsimp only [m]
        rw [Module.finrank_eq_rank]
        exact hrank
      exact Nat.cast_le.mp hcast
    let b : OrthonormalBasis (Fin m) ℝ R := stdOrthonormalBasis ℝ R
    let a : Fin n → GaussianL2 d := fun k ↦
      if hk : k.val < m then (b ⟨k.val, hk⟩ : GaussianL2 d) else 0
    let ℓ : Fin n → StrongDual ℝ (GaussRKHS d γ) := fun k ↦
      if hk : k.val < m then (innerSL ℝ (b ⟨k.val, hk⟩ : GaussianL2 d)).comp A else 0
    refine ⟨a, ℓ, fun f ↦ ?_⟩
    have hfR : (⟨A f, ⟨f, rfl⟩⟩ : R) =
        ∑ i : Fin m, ⟪b i, (⟨A f, ⟨f, rfl⟩⟩ : R)⟫_ℝ • b i :=
      (b.sum_repr' ⟨A f, ⟨f, rfl⟩⟩).symm
    have hAf_sum : A f =
        ∑ i : Fin m, ⟪(b i : GaussianL2 d), A f⟫_ℝ • (b i : GaussianL2 d) := by
      have hsub := congrArg (R.subtype : R → GaussianL2 d) hfR
      simpa only [Submodule.subtype_apply, map_sum, map_smul, Submodule.coe_inner] using hsub
    have hsplit : (∑ k : Fin n, ℓ k f • a k) =
        ∑ i : Fin m, ⟪(b i : GaussianL2 d), A f⟫_ℝ • (b i : GaussianL2 d) := by
      let emb : Fin m ↪ Fin n := ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩
      have hzero : ∀ k : Fin n, k ∉ (Finset.univ : Finset (Fin m)).map emb → ℓ k f • a k = 0 := by
        intro k hk
        have hnot : ¬ k.val < m := by
          intro hlt_k
          exact hk (Finset.mem_map.mpr ⟨⟨k.val, hlt_k⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [ℓ, a, dite_eq_right hnot, zero_apply, zero_smul]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun k _ hk ↦ hzero k hk), Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (emb i).val < m := i.isLt
      have heq : (⟨(emb i).val, hi⟩ : Fin m) = i := Fin.ext rfl
      simp only [ℓ, a, dite_eq_left hi, heq, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact hAf_sum.trans hsplit.symm

/-- A `0`-rank algorithm is necessarily the zero operator. -/
@[simp]
theorem isNRankAlgorithm_zero_iff {d : ℕ} {γ : ℝ} {A : GaussRKHS d γ →L[ℝ] GaussianL2 d} :
    IsNRankAlgorithm d γ 0 A ↔ A = 0 := by
  constructor
  · rintro ⟨a, ℓ, hA⟩
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [hA f, Finset.univ_eq_empty, Finset.sum_empty, zero_apply]
  · rintro rfl
    exact ⟨Fin.elim0, Fin.elim0, fun f ↦ by simp⟩

/-- The zero operator is an `n`-rank algorithm for every `n : ℕ`. -/
@[simp]
theorem isNRankAlgorithm_zero (d : ℕ) (γ : ℝ) (n : ℕ) :
    IsNRankAlgorithm d γ n (0 : GaussRKHS d γ →L[ℝ] GaussianL2 d) :=
  isNRankAlgorithm_iff_rank_le.mpr (by simp)

/-- Monotonicity of `\mathcal{A}_{d, n}` in the rank bound `n`. -/
theorem isNRankAlgorithm_mono {d : ℕ} {γ : ℝ} {m n : ℕ} (hmn : m ≤ n)
    {A : GaussRKHS d γ →L[ℝ] GaussianL2 d} (hA : IsNRankAlgorithm d γ m A) :
    IsNRankAlgorithm d γ n A :=
  isNRankAlgorithm_iff_rank_le.mpr
    ((isNRankAlgorithm_iff_rank_le.mp hA).trans (by exact_mod_cast hmn))

/-- Worst-case error `e(A)` of a continuous linear algorithm `A` approximating `APP_d`. -/
noncomputable def worstCaseError (d : ℕ) (γ : ℝ)
    (A : GaussRKHS d γ →L[ℝ] GaussianL2 d) : ℝ :=
  sSup {‖gaussAppCLM d γ f - A f‖ | (f : GaussRKHS d γ) (_ : ‖f‖ ≤ 1)}

/-- Defining equation for `worstCaseError`. -/
lemma worstCaseError_def (d : ℕ) (γ : ℝ) (A : GaussRKHS d γ →L[ℝ] GaussianL2 d) :
    worstCaseError d γ A =
      sSup {‖gaussAppCLM d γ f - A f‖ | (f : GaussRKHS d γ) (_ : ‖f‖ ≤ 1)} :=
  worstCaseError.eq_1 d γ A

/-- The worst-case error `worstCaseError d γ A` equals the operator norm `‖gaussAppCLM d γ - A‖`. -/
theorem worstCaseError_eq_norm (d : ℕ) (γ : ℝ) (A : GaussRKHS d γ →L[ℝ] GaussianL2 d) :
    worstCaseError d γ A = ‖gaussAppCLM d γ - A‖ := by
  have hset :
      {‖gaussAppCLM d γ f - A f‖ | (f : GaussRKHS d γ) (_ : ‖f‖ ≤ 1)} =
        (fun f ↦ ‖(gaussAppCLM d γ - A) f‖) '' Metric.closedBall 0 1 := by
    ext y
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [worstCaseError_def, hset, (gaussAppCLM d γ - A).sSup_unitClosedBall_eq_norm]

/-- Every worst-case error is nonnegative. -/
theorem worstCaseError_nonneg (d : ℕ) (γ : ℝ) (A : GaussRKHS d γ →L[ℝ] GaussianL2 d) :
    0 ≤ worstCaseError d γ A := by
  rw [worstCaseError_eq_norm]
  exact norm_nonneg _

/-- The `n`-th minimal worst-case error `e(d, n) = inf_{A ∈ \mathcal{A}_{d, n}} e(A)`. -/
noncomputable def minimalWorstCaseError (d : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  sInf {worstCaseError d γ A |
    (A : GaussRKHS d γ →L[ℝ] GaussianL2 d) (_ : IsNRankAlgorithm d γ n A)}

/-- Defining equation for `minimalWorstCaseError`. -/
lemma minimalWorstCaseError_def (d : ℕ) (γ : ℝ) (n : ℕ) :
    minimalWorstCaseError d γ n =
      sInf {worstCaseError d γ A |
        (A : GaussRKHS d γ →L[ℝ] GaussianL2 d) (_ : IsNRankAlgorithm d γ n A)} :=
  minimalWorstCaseError.eq_1 d γ n

/-- Every `n`-rank algorithm has worst-case error at least `minimalWorstCaseError d γ n`. -/
theorem minimalWorstCaseError_le_worstCaseError {d : ℕ} {γ : ℝ} {n : ℕ}
    {A : GaussRKHS d γ →L[ℝ] GaussianL2 d} (hA : IsNRankAlgorithm d γ n A) :
    minimalWorstCaseError d γ n ≤ worstCaseError d γ A := by
  rw [minimalWorstCaseError_def]
  refine csInf_le ⟨0, ?_⟩ ⟨A, hA, rfl⟩
  rintro _ ⟨B, _, rfl⟩
  exact worstCaseError_nonneg d γ B

/-- Exact identification of the `n`-th minimal worst-case error with the `n`-th approximation
number (singular value) `(gaussAppCLM d γ).singularValue n`. -/
theorem minimalWorstCaseError_eq_singularValue (d : ℕ) (γ : ℝ) (n : ℕ) :
    minimalWorstCaseError d γ n = ((gaussAppCLM d γ).singularValue n : ℝ) := by
  let S : Set ℝ := {worstCaseError d γ A |
    (A : GaussRKHS d γ →L[ℝ] GaussianL2 d) (_ : IsNRankAlgorithm d γ n A)}
  have hne : S.Nonempty := ⟨worstCaseError d γ 0, 0, isNRankAlgorithm_zero d γ n, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [minimalWorstCaseError_def]
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hb_pos : 0 < b := lt_of_le_of_lt (NNReal.coe_nonneg _) hb
    let b' : ℝ≥0 := ⟨b, hb_pos.le⟩
    have hb'_lt : (gaussAppCLM d γ).singularValue n < b' := by
      exact_mod_cast hb
    obtain ⟨R, hR, hRT⟩ := ContinuousLinearMap.exists_rank_le_nnnorm_sub_lt hb'_lt
    have hRalg : IsNRankAlgorithm d γ n R := isNRankAlgorithm_iff_rank_le.mpr hR
    have hRb : worstCaseError d γ R < b := by
      rw [worstCaseError_eq_norm]
      exact_mod_cast hRT
    have hle : sInf S ≤ worstCaseError d γ R :=
      csInf_le ⟨0, by rintro _ ⟨B, _, rfl⟩; exact worstCaseError_nonneg d γ B⟩ ⟨R, hRalg, rfl⟩
    exact hle.trans hRb.le
  · rw [minimalWorstCaseError_def]
    refine le_csInf hne ?_
    rintro _ ⟨A, hA, rfl⟩
    rw [worstCaseError_eq_norm]
    exact_mod_cast (gaussAppCLM d γ).singularValue_le_nnnorm_sub
      (isNRankAlgorithm_iff_rank_le.mp hA)

/-- The initial error `e(d, 0)` equals `‖gaussAppCLM d γ‖`. -/
theorem minimalWorstCaseError_zero (d : ℕ) (γ : ℝ) :
    minimalWorstCaseError d γ 0 = ‖gaussAppCLM d γ‖ := by
  rw [minimalWorstCaseError_eq_singularValue, (gaussAppCLM d γ).singularValue_zero, coe_nnNorm]

/-- Every minimal worst-case error is nonnegative. -/
theorem minimalWorstCaseError_nonneg (d : ℕ) (γ : ℝ) (n : ℕ) :
    0 ≤ minimalWorstCaseError d γ n := by
  rw [minimalWorstCaseError_eq_singularValue]
  exact NNReal.coe_nonneg _

/-- Minimal worst-case errors are non-increasing in `n`. -/
theorem minimalWorstCaseError_antitone (d : ℕ) (γ : ℝ) :
    Antitone (minimalWorstCaseError d γ) := by
  intro m n hmn
  simp only [minimalWorstCaseError_eq_singularValue]
  exact NNReal.coe_le_coe.mpr ((gaussAppCLM d γ).antitone_singularValue hmn)

/-! ## Sorted eigenvalues, sorted eigenfunctions, and optimal `n`-rank algorithm -/

/-- The `m`-th (0-based) eigenvalue of `gaussIntegralOp d γ` in non-increasing order. -/
noncomputable def sortedEigenval (d : ℕ) (γ : ℝ) (m : ℕ) : ℝ :=
  TauCeti.decreasingRearrangement (gaussEigenval d γ) m

/-- Defining equation for `sortedEigenval`. -/
lemma sortedEigenval_def (d : ℕ) (γ : ℝ) (m : ℕ) :
    sortedEigenval d γ m = TauCeti.decreasingRearrangement (gaussEigenval d γ) m :=
  sortedEigenval.eq_1 d γ m

private lemma bddAbove_range_gaussEigenval (d : ℕ) (γ : ℝ) :
    BddAbove (Set.range (gaussEigenval d γ)) :=
  ⟨gaussEigenval d γ 0, Set.forall_mem_range.2 (gaussEigenval_le_zero γ)⟩

/-- `sortedEigenval d γ` is non-increasing in `m`. -/
theorem sortedEigenval_antitone (d : ℕ) (γ : ℝ) : Antitone (sortedEigenval d γ) := by
  rw [show sortedEigenval d γ = TauCeti.decreasingRearrangement (gaussEigenval d γ) from
    funext (sortedEigenval_def d γ)]
  exact TauCeti.antitone_decreasingRearrangement

/-- Every sorted eigenvalue `sortedEigenval d γ m` is nonnegative. -/
theorem sortedEigenval_nonneg (d : ℕ) (γ : ℝ) (m : ℕ) : 0 ≤ sortedEigenval d γ m := by
  rw [sortedEigenval_def]
  exact TauCeti.decreasingRearrangement_nonneg m

/-- For `d > 0` and `γ > 0`, every sorted eigenvalue `sortedEigenval d γ m` is strictly
positive. -/
theorem sortedEigenval_pos {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    0 < sortedEigenval d γ m := by
  classical
  let injConst : ℕ → (Fin d → ℕ) := fun t _ ↦ t
  have hinj : Function.Injective injConst := fun t₁ t₂ h ↦ congrFun h ⟨0, hd⟩
  let s : Finset (Fin d → ℕ) := (Finset.range (m + 1)).image injConst
  have hs_card : s.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  let a : ℝ := s.inf' hs_ne (gaussEigenval d γ)
  have ha_pos : 0 < a := (Finset.lt_inf'_iff hs_ne).mpr fun k _ ↦ gaussEigenval_pos hγ k
  have ha_le : a ≤ sortedEigenval d γ m := by
    rw [sortedEigenval_def]
    exact TauCeti.le_decreasingRearrangement (bddAbove_range_gaussEigenval d γ) hs_card
      fun k hk ↦ Finset.inf'_le _ hk
  exact ha_pos.trans_le ha_le

/-- The leading sorted eigenvalue `sortedEigenval d γ 0` equals `(1 - omega γ) ^ d`. -/
theorem sortedEigenval_zero (d : ℕ) (γ : ℝ) :
    sortedEigenval d γ 0 = (1 - omega γ) ^ d := by
  rw [sortedEigenval_def]
  have hle : TauCeti.decreasingRearrangement (gaussEigenval d γ) 0 ≤ gaussEigenval d γ 0 :=
    TauCeti.decreasingRearrangement_le_of_card_le (gaussEigenval_nonneg γ 0) (s := ∅)
      (by simp) (fun k _ ↦ gaussEigenval_le_zero γ k)
  have hge : gaussEigenval d γ 0 ≤ TauCeti.decreasingRearrangement (gaussEigenval d γ) 0 :=
    TauCeti.le_decreasingRearrangement (bddAbove_range_gaussEigenval d γ) (s := {0})
      (by simp) fun k hk ↦ by rw [Finset.mem_singleton] at hk; rw [hk]
  rw [le_antisymm hle hge, gaussEigenval_zero_eq]

private lemma decreasingRearrangement_sqrt_eq {ι : Type*} {r : ι → ℝ}
    (hr : BddAbove (Set.range r)) (n : ℕ) :
    TauCeti.decreasingRearrangement (fun i ↦ Real.sqrt (r i)) n =
      Real.sqrt (TauCeti.decreasingRearrangement r n) := by
  have hr_sqrt_bdd : BddAbove (Set.range fun i ↦ Real.sqrt (r i)) := by
    obtain ⟨M, hM⟩ := hr
    refine ⟨Real.sqrt M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact Real.sqrt_le_sqrt (hM ⟨i, rfl⟩)
  have hL0 : 0 ≤ TauCeti.decreasingRearrangement (fun i ↦ Real.sqrt (r i)) n :=
    TauCeti.decreasingRearrangement_nonneg n
  have hR0 : 0 ≤ Real.sqrt (TauCeti.decreasingRearrangement r n) := Real.sqrt_nonneg _
  have hlt_iff (a : ℝ) (ha : 0 ≤ a) :
      a < TauCeti.decreasingRearrangement (fun i ↦ Real.sqrt (r i)) n ↔
        a < Real.sqrt (TauCeti.decreasingRearrangement r n) := by
    rw [TauCeti.lt_decreasingRearrangement_iff hr_sqrt_bdd ha n,
      Real.lt_sqrt ha, TauCeti.lt_decreasingRearrangement_iff hr (sq_nonneg a) n]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
    exact Real.lt_sqrt ha
  rcases lt_trichotomy (TauCeti.decreasingRearrangement (fun i ↦ Real.sqrt (r i)) n)
      (Real.sqrt (TauCeti.decreasingRearrangement r n)) with hlt | heq | hgt
  · exact absurd ((hlt_iff _ hL0).mpr hlt) (lt_irrefl _)
  · exact heq
  · exact absurd ((hlt_iff _ hR0).mp hgt) (lt_irrefl _)

/-- For `γ > 0`, the `n`-th minimal worst-case error equals `√(sortedEigenval d γ n)`. -/
theorem minimalWorstCaseError_eq_sqrt_sortedEigenval {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    minimalWorstCaseError d γ n = Real.sqrt (sortedEigenval d γ n) := by
  rw [minimalWorstCaseError_eq_singularValue, singularValue_gaussAppCLM hγ n, sortedEigenval_def]
  exact decreasingRearrangement_sqrt_eq (bddAbove_range_gaussEigenval d γ) n

/-- Number of multi-indices `j : Fin d → ℕ` strictly preceding `k` in descending
`gaussEigenval d γ` order (tie-broken by `Encodable.encode`). -/
noncomputable def sortedEigenRank (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) : ℕ :=
  Set.ncard {j : Fin d → ℕ |
    gaussEigenval d γ k < gaussEigenval d γ j ∨
      (gaussEigenval d γ j = gaussEigenval d γ k ∧
        Encodable.encode j < Encodable.encode k)}

/-- Defining equation for `sortedEigenRank`. -/
lemma sortedEigenRank_def (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) :
    sortedEigenRank d γ k =
      Set.ncard {j : Fin d → ℕ |
        gaussEigenval d γ k < gaussEigenval d γ j ∨
          (gaussEigenval d γ j = gaussEigenval d γ k ∧
            Encodable.encode j < Encodable.encode k)} :=
  sortedEigenRank.eq_1 d γ k

private noncomputable def eigenKey (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) : ℝᵒᵈ ×ₗ ℕ :=
  toLex (OrderDual.toDual (gaussEigenval d γ k), Encodable.encode k)

private lemma eigenKey_injective (d : ℕ) (γ : ℝ) : Function.Injective (eigenKey d γ) := by
  intro j k h
  have hpair := toLex.injective h
  exact Encodable.encode_injective (Prod.ext_iff.mp hpair).2

private lemma eigenKey_lt_iff (d : ℕ) (γ : ℝ) (j k : Fin d → ℕ) :
    eigenKey d γ j < eigenKey d γ k ↔
      gaussEigenval d γ k < gaussEigenval d γ j ∨
        (gaussEigenval d γ j = gaussEigenval d γ k ∧
          Encodable.encode j < Encodable.encode k) := by
  simp only [eigenKey, Prod.Lex.lt_iff, ofLex_toLex, OrderDual.toDual_lt_toDual,
    Equiv.apply_eq_iff_eq]

private lemma finite_eigenKey_lt {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ) :
    {j : Fin d → ℕ | eigenKey d γ j < eigenKey d γ k}.Finite := by
  have hev : ∀ᶠ j in Filter.cofinite, gaussEigenval d γ j < gaussEigenval d γ k :=
    (hasSum_gaussEigenval d hγ).summable.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (gaussEigenval_pos hγ k))
  have hfin : {j : Fin d → ℕ | gaussEigenval d γ k ≤ gaussEigenval d γ j}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hev
  refine hfin.subset fun j hj ↦ ?_
  rcases (eigenKey_lt_iff d γ j k).mp hj with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

/-- For `d > 0` and `γ > 0`, `sortedEigenRank d γ` is a bijection `(Fin d → ℕ) ≃ ℕ`. -/
theorem bijective_sortedEigenRank {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) :
    Function.Bijective (sortedEigenRank d γ) := by
  classical
  have hrank_eq (k : Fin d → ℕ) :
      sortedEigenRank d γ k = Set.ncard {j : Fin d → ℕ | eigenKey d γ j < eigenKey d γ k} := by
    rw [sortedEigenRank_def]
    congr 1
    ext j
    exact (eigenKey_lt_iff d γ j k).symm
  have hstrict : ∀ j k, eigenKey d γ j < eigenKey d γ k →
      sortedEigenRank d γ j < sortedEigenRank d γ k := by
    intro j k hjk
    rw [hrank_eq j, hrank_eq k]
    refine Set.ncard_lt_ncard ⟨fun i hi ↦ ?_, fun hnot ↦ ?_⟩ (finite_eigenKey_lt hγ k)
    · exact hi.trans hjk
    · exact lt_irrefl _ (Set.mem_ofPred_eq.mp (hnot hjk))
  have hinj : Function.Injective (sortedEigenRank d γ) := by
    intro j k hjk
    by_contra hne
    rcases lt_trichotomy (eigenKey d γ j) (eigenKey d γ k) with hlt | heq | hgt
    · exact (hstrict j k hlt).ne hjk
    · exact hne (eigenKey_injective d γ heq)
    · exact (hstrict k j hgt).ne hjk.symm
  refine ⟨hinj, fun m ↦ ?_⟩
  have hinf : Infinite (Fin d → ℕ) :=
    Infinite.of_injective (fun t (_ : Fin d) ↦ t) fun t₁ t₂ h ↦ congrFun h ⟨0, hd⟩
  obtain ⟨s, -, hs_card⟩ :=
    (Set.infinite_univ : (Set.univ : Set (Fin d → ℕ)).Infinite).exists_subset_card_eq (m + 1)
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k, hks, hk_max⟩ := Finset.exists_max_image s (eigenKey d γ) hs_ne
  let L : Finset (Fin d → ℕ) := (finite_eigenKey_lt hγ k).toFinset
  have hL_card : L.card = sortedEigenRank d γ k := by
    rw [hrank_eq k, ← Set.ncard_coe_finset L]
    simp [L]
  have hsub : s.erase k ⊆ L := by
    intro j hj
    rw [Finset.mem_erase] at hj
    refine (finite_eigenKey_lt hγ k).mem_toFinset.mpr ?_
    exact lt_of_le_of_ne (hk_max j hj.2) fun h ↦ hj.1 (eigenKey_injective d γ h)
  have hm_le : m ≤ sortedEigenRank d γ k := by
    have h1 : (s.erase k).card = m := by rw [Finset.card_erase_of_mem hks, hs_card]; omega
    calc
      m = (s.erase k).card := h1.symm
      _ ≤ L.card := Finset.card_le_card hsub
      _ = sortedEigenRank d γ k := hL_card
  rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
  · exact ⟨k, hm_eq.symm⟩
  · have himage_sub : L.image (sortedEigenRank d γ) ⊆ Finset.range (sortedEigenRank d γ k) := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (hstrict j k ((finite_eigenKey_lt hγ k).mem_toFinset.mp hj))
    have himage_eq : L.image (sortedEigenRank d γ) = Finset.range (sortedEigenRank d γ k) :=
      Finset.eq_of_subset_of_card_le himage_sub <| by
        rw [Finset.card_image_of_injective L hinj, hL_card, Finset.card_range]
    have hm_mem : m ∈ L.image (sortedEigenRank d γ) := by
      rw [himage_eq]
      exact Finset.mem_range.mpr hm_lt
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm_mem
    exact ⟨j, hj⟩

/-- For `d > 0` and `γ > 0`, the bijection `ℕ ≃ (Fin d → ℕ)` enumerating multi-indices in
non-increasing `gaussEigenval d γ` order. -/
noncomputable def sortedEigenIdx {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) : ℕ ≃ (Fin d → ℕ) :=
  (Equiv.ofBijective (sortedEigenRank d γ) (bijective_sortedEigenRank hd hγ)).symm

/-- Defining equation for `sortedEigenIdx`. -/
lemma sortedEigenIdx_def {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) :
    sortedEigenIdx hd hγ =
      (Equiv.ofBijective (sortedEigenRank d γ) (bijective_sortedEigenRank hd hγ)).symm :=
  sortedEigenIdx.eq_1 hd hγ

/-- Evaluating the inverse of `sortedEigenIdx hd hγ` gives `sortedEigenRank d γ`. -/
lemma sortedEigenIdx_symm_apply {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ) :
    (sortedEigenIdx hd hγ).symm k = sortedEigenRank d γ k := by
  rw [sortedEigenIdx_def]
  rfl

/-- `gaussEigenval d γ` composed with `sortedEigenIdx hd hγ` is non-increasing. -/
theorem antitone_gaussEigenval_sortedEigenIdx {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) :
    Antitone (fun m ↦ gaussEigenval d γ (sortedEigenIdx hd hγ m)) := by
  intro m n hmn
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · by_contra! hgt
    have hprec : sortedEigenRank d γ (sortedEigenIdx hd hγ n) <
        sortedEigenRank d γ (sortedEigenIdx hd hγ m) := by
      classical
      have hsub :
          {j : Fin d → ℕ | eigenKey d γ j < eigenKey d γ (sortedEigenIdx hd hγ n)} ⊂
            {j : Fin d → ℕ | eigenKey d γ j < eigenKey d γ (sortedEigenIdx hd hγ m)} := by
        have hnm_key : eigenKey d γ (sortedEigenIdx hd hγ n) <
            eigenKey d γ (sortedEigenIdx hd hγ m) :=
          (eigenKey_lt_iff d γ _ _).mpr (Or.inl hgt)
        exact ⟨fun i hi ↦ hi.trans hnm_key,
          fun hnot ↦ lt_irrefl _ (Set.mem_ofPred_eq.mp (hnot hnm_key))⟩
      have heq_rank (k : Fin d → ℕ) :
          sortedEigenRank d γ k = Set.ncard {j : Fin d → ℕ | eigenKey d γ j < eigenKey d γ k} := by
        rw [sortedEigenRank_def]
        congr 1
        ext j
        exact (eigenKey_lt_iff d γ j k).symm
      rw [heq_rank, heq_rank]
      exact Set.ncard_lt_ncard hsub (finite_eigenKey_lt hγ _)
    rw [← sortedEigenIdx_symm_apply hd hγ, ← sortedEigenIdx_symm_apply hd hγ,
      (sortedEigenIdx hd hγ).symm_apply_apply, (sortedEigenIdx hd hγ).symm_apply_apply] at hprec
    omega

/-- The `m`-th eigenvalue along `sortedEigenIdx hd hγ` equals `sortedEigenval d γ m`. -/
theorem gaussEigenval_sortedEigenIdx_eq {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    gaussEigenval d γ (sortedEigenIdx hd hγ m) = sortedEigenval d γ m := by
  have hanti := antitone_gaussEigenval_sortedEigenIdx hd hγ
  have hle : sortedEigenval d γ m ≤ gaussEigenval d γ (sortedEigenIdx hd hγ m) := by
    rw [sortedEigenval_def]
    refine TauCeti.decreasingRearrangement_le_of_card_le
      (gaussEigenval_nonneg γ (sortedEigenIdx hd hγ m))
      (s := (Finset.range m).map (sortedEigenIdx hd hγ).toEmbedding) (by simp) fun k hk ↦ ?_
    obtain ⟨t, rfl⟩ := (sortedEigenIdx hd hγ).surjective k
    have hmt : m ≤ t := by
      by_contra hlt
      exact hk (Finset.mem_map.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_of_not_le hlt), rfl⟩)
    exact hanti hmt
  have hge : gaussEigenval d γ (sortedEigenIdx hd hγ m) ≤ sortedEigenval d γ m := by
    rw [sortedEigenval_def]
    refine TauCeti.le_decreasingRearrangement (bddAbove_range_gaussEigenval d γ)
      (s := (Finset.range (m + 1)).map (sortedEigenIdx hd hγ).toEmbedding) (by simp) fun k hk ↦ ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hk
    exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
  exact le_antisymm hge hle

/-- For `d > 0` and `γ > 0`, every sorted eigenvalue `sortedEigenval d γ m` is strictly less
than `1`. -/
theorem sortedEigenval_lt_one {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    sortedEigenval d γ m < 1 := by
  rw [← gaussEigenval_sortedEigenIdx_eq hd hγ m]
  exact gaussEigenval_lt_one hd hγ _

/-- For `d > 0` and `γ > 0`, `sortedEigenval d γ m ∈ Set.Ioo 0 1`. -/
theorem sortedEigenval_mem_Ioo {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    sortedEigenval d γ m ∈ Set.Ioo 0 1 :=
  ⟨sortedEigenval_pos hd hγ m, sortedEigenval_lt_one hd hγ m⟩

/-- For `d > 0` and `γ > 0`, the sorted eigenvalues `sortedEigenval d γ` sum to `1`. -/
theorem hasSum_sortedEigenval {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) :
    HasSum (sortedEigenval d γ) 1 := by
  have h := ((sortedEigenIdx hd hγ).hasSum_iff).mpr (hasSum_gaussEigenval d hγ)
  exact h.congr_fun fun m ↦ (gaussEigenval_sortedEigenIdx_eq hd hγ m).symm

/-- The `m`-th (0-based) orthonormal RKHS eigenfunction `ψ_{d, m + 1}` of `gaussIntegralOp d γ`. -/
noncomputable def sortedEigenfun {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    GaussRKHS d γ :=
  gaussRKHSBasis hγ (sortedEigenIdx hd hγ m)

/-- Defining equation for `sortedEigenfun`. -/
lemma sortedEigenfun_def {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    sortedEigenfun hd hγ m = gaussRKHSBasis hγ (sortedEigenIdx hd hγ m) :=
  sortedEigenfun.eq_1 hd hγ m

/-- `sortedEigenfun hd hγ m` is an eigenfunction of `gaussIntegralOp d γ` with eigenvalue
`sortedEigenval d γ m`. -/
theorem gaussIntegralOp_sortedEigenfun {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    gaussIntegralOp d γ (sortedEigenfun hd hγ m) =
      sortedEigenval d γ m • sortedEigenfun hd hγ m := by
  rw [sortedEigenfun_def, gaussIntegralOp_gaussRKHSBasis hγ,
    gaussEigenval_sortedEigenIdx_eq hd hγ m]

/-- The sorted eigenfunctions `sortedEigenfun hd hγ` form an orthonormal family in
`GaussRKHS d γ`. -/
theorem orthonormal_sortedEigenfun {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) :
    Orthonormal ℝ (sortedEigenfun hd hγ) := by
  rw [show sortedEigenfun hd hγ = fun m ↦ gaussRKHSBasis hγ (sortedEigenIdx hd hγ m) from
    funext (sortedEigenfun_def hd hγ)]
  exact (gaussRKHSBasis hγ).orthonormal.comp _ (sortedEigenIdx hd hγ).injective

/-- The optimal `n`-rank truncated spectral algorithm
`S_{d, n} f = ∑_{m < n} ⟪ψ_{d, m + 1}, f⟫_{H_{d, γ}} APP_d ψ_{d, m + 1}`. -/
noncomputable def optimalAlgorithm {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    GaussRKHS d γ →L[ℝ] GaussianL2 d :=
  ∑ m : Fin n,
    InnerProductSpace.rankOne ℝ
      (gaussAppCLM d γ (sortedEigenfun hd hγ m.val)) (sortedEigenfun hd hγ m.val)

/-- Defining equation for `optimalAlgorithm`. -/
lemma optimalAlgorithm_def {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    optimalAlgorithm hd hγ n =
      ∑ m : Fin n,
        InnerProductSpace.rankOne ℝ
          (gaussAppCLM d γ (sortedEigenfun hd hγ m.val)) (sortedEigenfun hd hγ m.val) :=
  optimalAlgorithm.eq_1 hd hγ n

/-- `optimalAlgorithm hd hγ n` is an `n`-rank continuous linear algorithm. -/
theorem isNRankAlgorithm_optimalAlgorithm {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    IsNRankAlgorithm d γ n (optimalAlgorithm hd hγ n) := by
  rw [isNRankAlgorithm_def]
  refine ⟨fun m ↦ gaussAppCLM d γ (sortedEigenfun hd hγ m.val),
    fun m ↦ innerSL ℝ (sortedEigenfun hd hγ m.val), fun f ↦ ?_⟩
  simp only [optimalAlgorithm_def, sum_apply, InnerProductSpace.rankOne_apply, innerSL_apply_apply]

/-- Optimality of `optimalAlgorithm hd hγ n`: its worst-case error equals
`√(sortedEigenval d γ n)`, attaining `minimalWorstCaseError d γ n`. -/
theorem worstCaseError_optimalAlgorithm {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    worstCaseError d γ (optimalAlgorithm hd hγ n) = Real.sqrt (sortedEigenval d γ n) := by
  refine le_antisymm ?_ ?_
  · rw [worstCaseError_eq_norm]
    let s : Finset (Fin d → ℕ) := (Finset.range n).map (sortedEigenIdx hd hγ).toEmbedding
    have hsum_eq : optimalAlgorithm hd hγ n =
        ∑ k ∈ s, InnerProductSpace.rankOne ℝ
          (gaussAppCLM d γ (gaussRKHSBasis hγ k)) (gaussRKHSBasis hγ k) := by
      rw [optimalAlgorithm_def, Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [sortedEigenfun_def, Equiv.coe_toEmbedding]
    rw [hsum_eq]
    refine (gaussRKHSBasis hγ).norm_sub_sum_rankOne_le
      (pairwise_inner_gaussAppCLM_gaussRKHSBasis hγ) (Real.sqrt_nonneg _) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := (sortedEigenIdx hd hγ).surjective k
    have hnm : n ≤ m := by
      by_contra hlt
      exact hk (Finset.mem_map.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_of_not_le hlt), rfl⟩)
    rw [gaussAppCLM_gaussRKHSBasis hγ, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      (gaussL2Basis d γ).orthonormal.1, mul_one, gaussEigenval_sortedEigenIdx_eq hd hγ m]
    exact Real.sqrt_le_sqrt (sortedEigenval_antitone d γ hnm)
  · rw [← minimalWorstCaseError_eq_sqrt_sortedEigenval hγ n]
    exact minimalWorstCaseError_le_worstCaseError (isNRankAlgorithm_optimalAlgorithm hd hγ n)

/-! ## Information complexity, cutoff `N_ω(ε)`, and stars-and-bars formula -/

/-- Worst-case information complexity `n(d, ε) = min {n ∈ ℕ : 0 < n ∧ e(d, n) ≤ ε e(d, 0)}`
for the normalized error criterion. -/
noncomputable def infoComplexity (d : ℕ) (γ ε : ℝ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ minimalWorstCaseError d γ n ≤ ε * minimalWorstCaseError d γ 0}

/-- Defining equation for `infoComplexity`. -/
lemma infoComplexity_def (d : ℕ) (γ ε : ℝ) :
    infoComplexity d γ ε =
      sInf {n : ℕ | 0 < n ∧ minimalWorstCaseError d γ n ≤ ε * minimalWorstCaseError d γ 0} :=
  infoComplexity.eq_1 d γ ε

private lemma nonempty_infoComplexity_set {d : ℕ} {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    {n : ℕ | 0 < n ∧ minimalWorstCaseError d γ n ≤ ε * minimalWorstCaseError d γ 0}.Nonempty := by
  have h0_pos : 0 < minimalWorstCaseError d γ 0 := by
    rw [minimalWorstCaseError_eq_sqrt_sortedEigenval hγ 0, sortedEigenval_zero]
    exact Real.sqrt_pos.mpr (pow_pos (one_sub_omega_pos γ) d)
  have htend : Tendsto (minimalWorstCaseError d γ) atTop (𝓝 0) := by
    have hfun : minimalWorstCaseError d γ = fun n ↦
        TauCeti.decreasingRearrangement (fun k ↦ Real.sqrt (gaussEigenval d γ k)) n := by
      funext n
      rw [minimalWorstCaseError_eq_singularValue, singularValue_gaussAppCLM hγ n]
    rw [hfun]
    exact TauCeti.tendsto_decreasingRearrangement (tendsto_sqrt_gaussEigenval_cofinite d hγ)
  obtain ⟨N, hN⟩ := (htend.eventually_le_const (mul_pos hε h0_pos)).exists_forall_of_atTop
  exact ⟨max N 1, by omega, hN (max N 1) (le_max_left N 1)⟩

/-- For `γ > 0` and `ε ∈ (0, 1)`, `1 ≤ infoComplexity d γ ε`. -/
theorem one_le_infoComplexity {d : ℕ} {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) :
    1 ≤ infoComplexity d γ ε := by
  rw [infoComplexity_def]
  exact (Nat.sInf_mem (nonempty_infoComplexity_set hγ hε.1)).1

/-- Eigenvalue characterization of information complexity:
`n(d, ε) = min {n > 0 : sortedEigenval d γ n ≤ ε² * sortedEigenval d γ 0}`. -/
theorem infoComplexity_eq_sInf_eigenval {d : ℕ} {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Set.Ioo 0 1) :
    infoComplexity d γ ε =
      sInf {n : ℕ | 0 < n ∧ sortedEigenval d γ n ≤ ε ^ 2 * sortedEigenval d γ 0} := by
  rw [infoComplexity_def]
  congr 1
  ext n
  refine and_congr_right fun _ ↦ ?_
  rw [minimalWorstCaseError_eq_sqrt_sortedEigenval hγ n,
    minimalWorstCaseError_eq_sqrt_sortedEigenval hγ 0]
  have hsq : ε * Real.sqrt (sortedEigenval d γ 0) =
      Real.sqrt (ε ^ 2 * sortedEigenval d γ 0) := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.1.le]
  rw [hsq, Real.sqrt_le_sqrt_iff (mul_nonneg (sq_nonneg ε) (sortedEigenval_nonneg d γ 0))]

private lemma abs_log_sq_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    0 < |Real.log (ε ^ 2)| := by
  have hsq : ε ^ 2 ∈ Set.Ioo 0 1 :=
    ⟨sq_pos_of_pos hε.1, pow_lt_one₀ hε.1.le hε.2 (by norm_num)⟩
  exact abs_pos.mpr (Real.log_neg hsq.1 hsq.2).ne

/-- Finiteness of the sublevel set `{k : Fin d → ℕ | ∑ j, k_j |ln ω| < |ln ε²|}`. -/
theorem finite_setOf_sum_mul_abs_log_lt (d : ℕ) {γ : ℝ} (hγ : 0 < γ) (ε : ℝ) :
    {k : Fin d → ℕ |
      ∑ j : Fin d, (k j : ℝ) * |Real.log (omega γ)| < |Real.log (ε ^ 2)|}.Finite := by
  let N : ℕ := Nat.ceil (cOmega γ * |Real.log (ε ^ 2)|)
  have hsub :
      {k : Fin d → ℕ | ∑ j : Fin d, (k j : ℝ) * |Real.log (omega γ)| < |Real.log (ε ^ 2)|} ⊆
        Set.pi Set.univ fun _ : Fin d ↦ Set.Iio N := by
    intro k hk j _
    rw [Set.mem_Iio, Nat.lt_ceil]
    have hlog := abs_log_omega_pos hγ
    have hle : (k j : ℝ) * |Real.log (omega γ)| ≤
        ∑ i : Fin d, (k i : ℝ) * |Real.log (omega γ)| :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) hlog.le) (Finset.mem_univ j)
    have hlt : (k j : ℝ) * |Real.log (omega γ)| < |Real.log (ε ^ 2)| := hle.trans_lt hk
    calc
      (k j : ℝ) = ((k j : ℝ) * |Real.log (omega γ)|) * |Real.log (omega γ)|⁻¹ := by
          field_simp [hlog.ne']
      _ < |Real.log (ε ^ 2)| * |Real.log (omega γ)|⁻¹ :=
          mul_lt_mul_of_pos_right hlt (inv_pos.mpr hlog)
      _ = cOmega γ * |Real.log (ε ^ 2)| := by rw [cOmega_def, mul_comm]
  exact (Set.Finite.pi fun _ ↦ Set.finite_Iio N).subset hsub

private lemma lt_mul_sortedEigenval_zero_iff {d : ℕ} {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Set.Ioo 0 1) (k : Fin d → ℕ) :
    ε ^ 2 * sortedEigenval d γ 0 < gaussEigenval d γ k ↔
      ∑ j : Fin d, (k j : ℝ) * |Real.log (omega γ)| < |Real.log (ε ^ 2)| := by
  have h1ω : 0 < (1 - omega γ) ^ d := pow_pos (one_sub_omega_pos γ) d
  have hω_pos : 0 < omega γ := omega_pos hγ
  have hω_lt : omega γ < 1 := omega_lt_one γ
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hε2_lt : ε ^ 2 < 1 := by nlinarith [hε.1, hε.2]
  have hprod : gaussEigenval d γ k = (1 - omega γ) ^ d * omega γ ^ (∑ j : Fin d, k j) := by
    simp only [gaussEigenval_def, gaussEigenval1D_def, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  rw [sortedEigenval_zero, hprod, mul_comm (ε ^ 2), mul_lt_mul_iff_right₀ h1ω,
    ← Real.log_lt_log_iff hε2_pos (pow_pos hω_pos _), Real.log_pow (omega γ), Nat.cast_sum]
  rw [abs_of_neg (Real.log_neg hε2_pos hε2_lt), abs_log_omega hγ, Finset.sum_mul]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_lt_neg_iff]

/-- Exact cardinality formula for `infoComplexity d γ ε`:
`n(d, ε) = #{k : Fin d → ℕ | ∑ j, k_j |ln ω| < |ln ε²|}`. -/
theorem infoComplexity_eq_ncard {d : ℕ} {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) :
    infoComplexity d γ ε =
      Set.ncard {k : Fin d → ℕ |
        ∑ j : Fin d, (k j : ℝ) * |Real.log (omega γ)| < |Real.log (ε ^ 2)|} := by
  let a : ℝ := ε ^ 2 * sortedEigenval d γ 0
  have ha_nonneg : 0 ≤ a := mul_nonneg (sq_nonneg ε) (sortedEigenval_nonneg d γ 0)
  have hfin_k : {k : Fin d → ℕ | a < gaussEigenval d γ k}.Finite := by
    have hsub : {k : Fin d → ℕ | a < gaussEigenval d γ k} =
        {k : Fin d → ℕ | ∑ j : Fin d, (k j : ℝ) * |Real.log (omega γ)| < |Real.log (ε ^ 2)|} := by
      ext k
      exact lt_mul_sortedEigenval_zero_iff hγ hε k
    rw [hsub]
    exact finite_setOf_sum_mul_abs_log_lt d hγ ε
  have hIio : {n : ℕ | a < sortedEigenval d γ n} = Set.Iio hfin_k.toFinset.card := by
    simp only [sortedEigenval_def]
    exact TauCeti.setOf_lt_decreasingRearrangement ha_nonneg hfin_k
  have h0_mem : 0 ∈ {n : ℕ | a < sortedEigenval d γ n} := by
    have hε2_lt : ε ^ 2 < 1 := by nlinarith [hε.1, hε.2]
    have h0_pos : 0 < sortedEigenval d γ 0 := by
      rw [sortedEigenval_zero]
      exact pow_pos (one_sub_omega_pos γ) d
    change ε ^ 2 * sortedEigenval d γ 0 < sortedEigenval d γ 0
    nlinarith
  have hcard_pos : 0 < hfin_k.toFinset.card := by
    have h0_iio : 0 ∈ Set.Iio hfin_k.toFinset.card := hIio ▸ h0_mem
    exact h0_iio
  have hset_eq :
      {n : ℕ | 0 < n ∧ sortedEigenval d γ n ≤ a} = {n : ℕ | hfin_k.toFinset.card ≤ n} := by
    ext n
    have hn_iff : sortedEigenval d γ n ≤ a ↔ hfin_k.toFinset.card ≤ n := by
      rw [← not_lt]
      have hmem : n ∈ {m : ℕ | a < sortedEigenval d γ m} ↔ n ∈ Set.Iio hfin_k.toFinset.card := by
        rw [hIio]
      simpa only [Set.mem_ofPred_eq, Set.mem_Iio, not_lt] using not_congr hmem
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hn_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le hcard_pos h, h⟩⟩
  rw [infoComplexity_eq_sInf_eigenval hγ hε, hset_eq]
  have hsInf : sInf {n : ℕ | hfin_k.toFinset.card ≤ n} = hfin_k.toFinset.card :=
    le_antisymm (Nat.sInf_le (Set.mem_ofPred_eq.mpr le_rfl))
      (le_csInf ⟨hfin_k.toFinset.card, Set.mem_ofPred_eq.mpr le_rfl⟩ fun _ hn ↦ hn)
  rw [hsInf, ← Set.ncard_coe_finset hfin_k.toFinset]
  congr 1
  ext k
  rw [Finset.mem_coe, hfin_k.mem_toFinset, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact lt_mul_sortedEigenval_zero_iff hγ hε k

/-- Stars-and-bars count: `#{k : Fin d → ℕ | ∑ j, k j = m} = Nat.choose (m + d - 1) m`. -/
theorem ncard_sum_eq_choose (d m : ℕ) :
    Set.ncard {k : Fin d → ℕ | ∑ j : Fin d, k j = m} = Nat.choose (m + d - 1) m := by
  classical
  let s : Finset (Fin d →₀ ℕ) := (Finset.univ : Finset (Fin d)).finsuppAntidiag m
  have hcongr :
      Set.ncard {k : Fin d → ℕ | ∑ j : Fin d, k j = m} = Set.ncard (s : Set (Fin d →₀ ℕ)) := by
    refine Set.ncard_congr (fun k _ ↦ Finsupp.equivFunOnFinite.symm k)
      (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.symm.injective h)
      (fun f hf ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_finsuppAntidiag]
      exact ⟨hk, Finset.subset_univ _⟩
    · refine ⟨Finsupp.equivFunOnFinite f, ?_, by simp⟩
      rw [Finset.mem_coe, Finset.mem_finsuppAntidiag] at hf
      exact hf.1
  rw [hcongr, Set.ncard_coe_finset s, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin, add_comm d m]

/-- Combinatorial formula for `infoComplexity d γ ε`:
`n(d, ε) = ∑ m < Nat.ceil (cOmega γ * |ln ε²|), Nat.choose (m + d - 1) m`. -/
theorem infoComplexity_eq_sum_choose {d : ℕ} {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) :
    infoComplexity d γ ε =
      ∑ m ∈ Finset.range (Nat.ceil (cOmega γ * |Real.log (ε ^ 2)|)), Nat.choose (m + d - 1) m := by
  classical
  let N : ℕ := Nat.ceil (cOmega γ * |Real.log (ε ^ 2)|)
  let S : ℕ → Set (Fin d → ℕ) := fun m ↦ {k : Fin d → ℕ | ∑ j : Fin d, k j = m}
  have hS_fin (m : ℕ) : (S m).Finite := by
    refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Iic m).subset fun k hk j _ ↦ ?_
    rw [Set.mem_Iic, ← hk]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hfin_all := finite_setOf_sum_mul_abs_log_lt d hγ ε
  have hlog := abs_log_omega_pos hγ
  have hfin_eq :
      hfin_all.toFinset = (Finset.range N).biUnion fun m ↦ (hS_fin m).toFinset := by
    ext k
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_range, S]
    constructor
    · intro hk
      refine ⟨∑ j : Fin d, k j, Nat.lt_ceil.mpr ?_, rfl⟩
      rw [← Finset.sum_mul, ← Nat.cast_sum] at hk
      calc
        ((∑ j : Fin d, k j : ℕ) : ℝ)
            = (((∑ j : Fin d, k j : ℕ) : ℝ) * |Real.log (omega γ)|) *
                |Real.log (omega γ)|⁻¹ := by field_simp [hlog.ne']
        _ < |Real.log (ε ^ 2)| * |Real.log (omega γ)|⁻¹ :=
            mul_lt_mul_of_pos_right hk (inv_pos.mpr hlog)
        _ = cOmega γ * |Real.log (ε ^ 2)| := by rw [cOmega_def, mul_comm]
    · rintro ⟨m, hm, rfl⟩
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      have hm_lt : ((∑ j : Fin d, k j : ℕ) : ℝ) < cOmega γ * |Real.log (ε ^ 2)| :=
        Nat.lt_ceil.mp hm
      calc
        ((∑ j : Fin d, k j : ℕ) : ℝ) * |Real.log (omega γ)|
            < (cOmega γ * |Real.log (ε ^ 2)|) * |Real.log (omega γ)| :=
            mul_lt_mul_of_pos_right hm_lt hlog
        _ = |Real.log (ε ^ 2)| := by
            rw [mul_right_comm, cOmega_mul_abs_log_omega hγ, one_mul]
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) fun m ↦ (hS_fin m).toFinset := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [(hS_fin m₁).mem_toFinset] at hk₁
    rw [(hS_fin m₂).mem_toFinset] at hk₂
    exact hne (hk₁.symm.trans hk₂)
  have hset_coe :
      (hfin_all.toFinset : Set (Fin d → ℕ)) =
        {k : Fin d → ℕ | ∑ j : Fin d, (k j : ℝ) * |Real.log (omega γ)| < |Real.log (ε ^ 2)|} := by
    ext k
    exact hfin_all.mem_toFinset
  rw [infoComplexity_eq_ncard hγ hε, ← hset_coe, Set.ncard_coe_finset, hfin_eq,
    Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Set.ncard_coe_finset (hS_fin m).toFinset]
  have hS_coe : ((hS_fin m).toFinset : Set (Fin d → ℕ)) = S m := by
    ext k
    exact (hS_fin m).mem_toFinset
  rw [hS_coe]
  exact ncard_sum_eq_choose d m

/-- The maximum integer cutoff `N_ω(ε) = max {m ∈ ℕ₀ : m < c_ω |ln ε²|}`. -/
noncomputable def maxCutoff (γ ε : ℝ) : ℕ :=
  sSup {m : ℕ | (m : ℝ) < cOmega γ * |Real.log (ε ^ 2)|}

/-- Defining equation for `maxCutoff`. -/
lemma maxCutoff_def (γ ε : ℝ) :
    maxCutoff γ ε = sSup {m : ℕ | (m : ℝ) < cOmega γ * |Real.log (ε ^ 2)|} :=
  maxCutoff.eq_1 γ ε

/-- For `γ > 0` and `ε ∈ (0, 1)`, `maxCutoff γ ε = Nat.ceil (cOmega γ * |Real.log (ε ^ 2)|) - 1`. -/
theorem maxCutoff_eq_ceil_sub_one {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) :
    maxCutoff γ ε = Nat.ceil (cOmega γ * |Real.log (ε ^ 2)|) - 1 := by
  let x : ℝ := cOmega γ * |Real.log (ε ^ 2)|
  have hx : 0 < x := mul_pos (cOmega_pos hγ) (abs_log_sq_pos hε)
  have hceil : 1 ≤ Nat.ceil x := Nat.one_le_ceil_iff.mpr hx
  have hset : {m : ℕ | (m : ℝ) < x} = Set.Iic (Nat.ceil x - 1) := by
    ext m
    rw [Set.mem_ofPred_eq, Set.mem_Iic, ← Nat.lt_ceil]
    omega
  rw [maxCutoff_def, hset]
  exact le_antisymm (csSup_le ⟨0, Nat.zero_le _⟩ fun _ hm ↦ hm)
    (le_csSup bddAbove_Iic (Set.mem_Iic.mpr le_rfl))

/-- Membership in `Finset.Iic (maxCutoff γ ε)` is equivalent to `(m : ℝ) < cOmega γ * |ln ε²|`. -/
theorem mem_Iic_maxCutoff_iff {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) (m : ℕ) :
    m ∈ Finset.Iic (maxCutoff γ ε) ↔ (m : ℝ) < cOmega γ * |Real.log (ε ^ 2)| := by
  have hx : 0 < cOmega γ * |Real.log (ε ^ 2)| := mul_pos (cOmega_pos hγ) (abs_log_sq_pos hε)
  have hceil : 1 ≤ Nat.ceil (cOmega γ * |Real.log (ε ^ 2)|) := Nat.one_le_ceil_iff.mpr hx
  rw [Finset.mem_Iic, maxCutoff_eq_ceil_sub_one hγ hε, ← Nat.lt_ceil]
  omega

/-- For `γ > 0` and `ε ∈ (0, 1)`, `(maxCutoff γ ε : ℝ) < cOmega γ * |Real.log (ε ^ 2)|`. -/
theorem maxCutoff_lt {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) :
    (maxCutoff γ ε : ℝ) < cOmega γ * |Real.log (ε ^ 2)| :=
  (mem_Iic_maxCutoff_iff hγ hε (maxCutoff γ ε)).mp (Finset.mem_Iic.mpr le_rfl)

/-- For `γ > 0` and `ε ∈ (0, 1)`, `cOmega γ * |Real.log (ε ^ 2)| ≤ (maxCutoff γ ε : ℝ) + 1`. -/
theorem le_maxCutoff_add_one {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) :
    cOmega γ * |Real.log (ε ^ 2)| ≤ (maxCutoff γ ε : ℝ) + 1 := by
  have hx : 0 < cOmega γ * |Real.log (ε ^ 2)| := mul_pos (cOmega_pos hγ) (abs_log_sq_pos hε)
  have hceil : 1 ≤ Nat.ceil (cOmega γ * |Real.log (ε ^ 2)|) := Nat.one_le_ceil_iff.mpr hx
  rw [maxCutoff_eq_ceil_sub_one hγ hε, Nat.cast_sub hceil, Nat.cast_one, sub_add_cancel]
  exact Nat.le_ceil _

private lemma Iic_maxCutoff_eq_range {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) :
    Finset.Iic (maxCutoff γ ε) = Finset.range (Nat.ceil (cOmega γ * |Real.log (ε ^ 2)|)) := by
  ext m
  rw [mem_Iic_maxCutoff_iff hγ hε m, Finset.mem_range, Nat.lt_ceil]

/-- Summation over `Finset.Iic (maxCutoff γ ε)` for `infoComplexity d γ ε`. -/
theorem infoComplexity_eq_sum_Iic_maxCutoff {d : ℕ} {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Set.Ioo 0 1) :
    infoComplexity d γ ε =
      ∑ m ∈ Finset.Iic (maxCutoff γ ε), Nat.choose (m + d - 1) m := by
  rw [infoComplexity_eq_sum_choose hγ hε, Iic_maxCutoff_eq_range hγ hε]

/-! ## Probabilistic tilting representations -/

private lemma integral_indicator_exp_tiltedSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k)
    (ε : ℝ) (c : ℝ) :
    (∫ x, {x | ∑ j : Fin d, U j x < |Real.log (ε ^ 2)|}.indicator
        (fun x ↦ Real.exp (c * ∑ j : Fin d, U j x)) x ∂P) =
      ∑ m ∈ Finset.range (Nat.ceil (cOmega γ * |Real.log (ε ^ 2)|)),
        Real.exp (c * ((m : ℝ) * |Real.log (omega γ)|)) *
          P.real {x | ∑ j : Fin d, U j x = (m : ℝ) * |Real.log (omega γ)|} := by
  let hP : IsProbabilityMeasure P := hU_indep.isProbabilityMeasure
  let S : Ω → ℝ := fun x ↦ ∑ j : Fin d, U j x
  let N : ℕ := Nat.ceil (cOmega γ * |Real.log (ε ^ 2)|)
  have hS_meas : Measurable S := Finset.measurable_sum _ fun j _ ↦ hU_meas j
  have hlog := abs_log_omega_pos hγ
  have hae_nat : ∀ᵐ x ∂P, ∃ m : ℕ, S x = (m : ℝ) * |Real.log (omega γ)| :=
    tiltedSum_eq_a_e_natMul hU_indep hU_meas hγ hν hU_pmf
  have hae_ind :
      {x | S x < |Real.log (ε ^ 2)|}.indicator (fun x ↦ Real.exp (c * S x)) =ᵐ[P]
        (fun x ↦ ∑ m ∈ Finset.range N,
          {x | S x = (m : ℝ) * |Real.log (omega γ)|}.indicator
            (fun _ ↦ Real.exp (c * ((m : ℝ) * |Real.log (omega γ)|))) x) := by
    filter_upwards [hae_nat] with x ⟨m₀, hm₀⟩
    have hm₀_lt : (m₀ : ℝ) * |Real.log (omega γ)| < |Real.log (ε ^ 2)| ↔ m₀ ∈ Finset.range N := by
      rw [Finset.mem_range, Nat.lt_ceil]
      constructor
      · intro h
        calc
          (m₀ : ℝ) = ((m₀ : ℝ) * |Real.log (omega γ)|) * |Real.log (omega γ)|⁻¹ := by
              field_simp [hlog.ne']
          _ < |Real.log (ε ^ 2)| * |Real.log (omega γ)|⁻¹ :=
              mul_lt_mul_of_pos_right h (inv_pos.mpr hlog)
          _ = cOmega γ * |Real.log (ε ^ 2)| := by rw [cOmega_def, mul_comm]
      · intro h
        calc
          (m₀ : ℝ) * |Real.log (omega γ)|
              < (cOmega γ * |Real.log (ε ^ 2)|) * |Real.log (omega γ)| :=
              mul_lt_mul_of_pos_right h hlog
          _ = |Real.log (ε ^ 2)| := by rw [mul_right_comm, cOmega_mul_abs_log_omega hγ, one_mul]
    by_cases hx : S x < |Real.log (ε ^ 2)|
    · rw [Set.indicator_of_mem hx]
      have hm₀_mem : m₀ ∈ Finset.range N := hm₀_lt.mp (hm₀ ▸ hx)
      rw [Finset.sum_eq_single m₀]
      · rw [Set.indicator_of_mem hm₀, hm₀]
      · intro m _ hmne
        refine Set.indicator_of_notMem (fun hm ↦ hmne ?_) _
        have hcast : (m : ℝ) * |Real.log (omega γ)| = (m₀ : ℝ) * |Real.log (omega γ)| :=
          hm.symm.trans hm₀
        exact Nat.cast_injective ((mul_left_injective₀ hlog.ne') hcast)
      · intro hnot
        exact absurd hm₀_mem hnot
    · rw [Set.indicator_of_notMem hx]
      symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      refine Set.indicator_of_notMem (fun hm_eq ↦ hx ?_) _
      rw [hm_eq]
      have hm_lt : (m : ℝ) < cOmega γ * |Real.log (ε ^ 2)| :=
        Nat.lt_ceil.mp (Finset.mem_range.mp hm)
      calc
        (m : ℝ) * |Real.log (omega γ)|
            < (cOmega γ * |Real.log (ε ^ 2)|) * |Real.log (omega γ)| :=
            mul_lt_mul_of_pos_right hm_lt hlog
        _ = |Real.log (ε ^ 2)| := by rw [mul_right_comm, cOmega_mul_abs_log_omega hγ, one_mul]
  have hint_term : ∀ m : ℕ,
      Integrable ({x | S x = (m : ℝ) * |Real.log (omega γ)|}.indicator
        (fun _ ↦ Real.exp (c * ((m : ℝ) * |Real.log (omega γ)|)))) P := fun m ↦
    (integrable_const _).indicator (hS_meas (measurableSet_singleton _))
  rw [integral_congr_ae hae_ind, MeasureTheory.integral_finsetSum _ fun m _ ↦ hint_term m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hA_meas : MeasurableSet {x | S x = (m : ℝ) * |Real.log (omega γ)|} :=
    hS_meas (measurableSet_singleton _)
  rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_comm]

/-- Finite-family tilted expectation representation for `infoComplexity d γ ε` (`ν < 1`). -/
theorem infoComplexity_eq_integral_tilted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ε ν : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1)
    (hν : ν < 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k) :
    (infoComplexity d γ ε : ℝ) =
      Real.exp ((d : ℝ) * |Real.log (1 - omega γ)|) * (expTiltMgf γ ν) ^ d *
        ∫ x, {x | ∑ j : Fin d, U j x < |Real.log (ε ^ 2)|}.indicator
          (fun x ↦ Real.exp ((1 - ν) * ∑ j : Fin d, U j x)) x ∂P := by
  rw [integral_indicator_exp_tiltedSum hU_indep hU_meas hγ hν hU_pmf ε (1 - ν),
    infoComplexity_eq_sum_choose hγ hε, Nat.cast_sum, Finset.mul_sum]
  have h1ω_pos : 0 < 1 - omega γ := one_sub_omega_pos γ
  have h1ω_lt : 1 - omega γ < 1 := sub_lt_self 1 (omega_pos hγ)
  have hexp_1ω : Real.exp ((d : ℝ) * |Real.log (1 - omega γ)|) = ((1 - omega γ) ^ d)⁻¹ := by
    rw [abs_of_neg (Real.log_neg h1ω_pos h1ω_lt), mul_neg, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log h1ω_pos]
  have hM_pos : 0 < expTiltMgf γ ν := expTiltMgf_pos hγ hν
  have hM_pow_ne : (expTiltMgf γ ν) ^ d ≠ 0 := (pow_pos hM_pos d).ne'
  have h1ω_pow_ne : (1 - omega γ) ^ d ≠ 0 := (pow_pos h1ω_pos d).ne'
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [prob_tiltedSum_eq hd hU_indep hU_meas hγ hν hU_pmf m]
  have hexp_ω : Real.exp ((1 - ν) * ((m : ℝ) * |Real.log (omega γ)|)) =
      (omega γ) ^ (-((m : ℝ) * (1 - ν))) := by
    rw [abs_log_omega hγ, Real.rpow_def_of_pos (omega_pos hγ)]
    congr 1
    ring
  have hrpow_cancel : (omega γ) ^ (-((m : ℝ) * (1 - ν))) * (omega γ) ^ ((m : ℝ) * (1 - ν)) = 1 := by
    rw [← Real.rpow_add (omega_pos hγ), neg_add_cancel, Real.rpow_zero]
  rw [hexp_1ω, hexp_ω]
  calc
    (Nat.choose (m + d - 1) m : ℝ)
        = (Nat.choose (m + d - 1) m : ℝ) *
            (((1 - omega γ) ^ d)⁻¹ * (1 - omega γ) ^ d) *
            ((expTiltMgf γ ν) ^ d * ((expTiltMgf γ ν) ^ d)⁻¹) *
            ((omega γ) ^ (-((m : ℝ) * (1 - ν))) * (omega γ) ^ ((m : ℝ) * (1 - ν))) := by
          rw [inv_mul_cancel₀ h1ω_pow_ne, mul_inv_cancel₀ hM_pow_ne, hrpow_cancel,
            mul_one, mul_one, mul_one]
    _ = ((1 - omega γ) ^ d)⁻¹ * (expTiltMgf γ ν) ^ d *
          ((omega γ) ^ (-((m : ℝ) * (1 - ν))) *
            ((Nat.choose (m + d - 1) m : ℝ) *
              ((1 - omega γ) ^ d * (omega γ) ^ ((m : ℝ) * (1 - ν)) /
                (expTiltMgf γ ν) ^ d))) := by
          ring

/-- Sequence-indexed tilted expectation representation for `infoComplexity d γ ε` (`ν < 1`). -/
theorem lemma_third_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU_indep : iIndepFun U P) (hU_meas : ∀ j, Measurable (U j))
    {d : ℕ} (hd : 0 < d) {γ ε ν : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) (hν : ν < 1)
    (hU_pmf : ∀ (j k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k) :
    (infoComplexity d γ ε : ℝ) =
      Real.exp ((d : ℝ) * |Real.log (1 - omega γ)|) * (expTiltMgf γ ν) ^ d *
        ∫ x, {x | ∑ j ∈ Finset.range d, U j x < |Real.log (ε ^ 2)|}.indicator
          (fun x ↦ Real.exp ((1 - ν) * ∑ j ∈ Finset.range d, U j x)) x ∂P := by
  have hfin := infoComplexity_eq_integral_tilted hd (U := fun j : Fin d ↦ U j.val)
    (hU_indep.precomp Fin.val_injective) (fun j ↦ hU_meas j.val) hγ hε hν
    (fun j k ↦ hU_pmf j.val k)
  have hsum (x : Ω) : (∑ j : Fin d, U j.val x) = ∑ j ∈ Finset.range d, U j x :=
    Fin.sum_univ_eq_sum_range (fun j ↦ U j x) d
  simp_rw [hsum] at hfin
  exact hfin

/-- Canonical infinite product space specialization of `lemma_third_step`. -/
theorem lemma_third_step_canonical {d : ℕ} (hd : 0 < d) {γ ε ν : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Set.Ioo 0 1) (hν : ν < 1) :
    (infoComplexity d γ ε : ℝ) =
      Real.exp ((d : ℝ) * |Real.log (1 - omega γ)|) * (expTiltMgf γ ν) ^ d *
        ∫ x, {x | ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ ν) γ j x <
              |Real.log (ε ^ 2)|}.indicator
            (fun x ↦ Real.exp ((1 - ν) *
              ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ ν) γ j x)) x
          ∂geomInfSpace (tiltedSuccessProb γ ν) :=
  lemma_third_step (iIndepFun_canonicalGeomRV _ _) (measurable_canonicalGeomRV _ _) hd hγ hε hν
    (geomInfSpace_real_canonicalGeomRV_tiltedPMF hγ hν)

/-- Finite-family geometric expectation representation for `infoComplexity d γ ε`. -/
theorem infoComplexity_eq_integral_geom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = (1 - omega γ) * omega γ ^ k) :
    (infoComplexity d γ ε : ℝ) =
      Real.exp ((d : ℝ) * |Real.log (1 - omega γ)|) *
        ∫ x, {x | ∑ j : Fin d, U j x < |Real.log (ε ^ 2)|}.indicator
          (fun x ↦ Real.exp (∑ j : Fin d, U j x)) x ∂P := by
  have htilt := infoComplexity_eq_integral_tilted hd hU_indep hU_meas hγ hε (zero_lt_one)
    (fun j k ↦ by rw [tiltedAtomPMF_zero hγ k]; exact hU_pmf j k)
  simpa only [expTiltMgf_zero hγ, one_pow, mul_one, sub_zero, one_mul] using htilt

/-- Sequence-indexed geometric expectation representation for `infoComplexity d γ ε`. -/
theorem lemma_first_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU_indep : iIndepFun U P) (hU_meas : ∀ j, Measurable (U j))
    {d : ℕ} (hd : 0 < d) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1)
    (hU_pmf : ∀ (j k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = (1 - omega γ) * omega γ ^ k) :
    (infoComplexity d γ ε : ℝ) =
      Real.exp ((d : ℝ) * |Real.log (1 - omega γ)|) *
        ∫ x, {x | ∑ j ∈ Finset.range d, U j x < |Real.log (ε ^ 2)|}.indicator
          (fun x ↦ Real.exp (∑ j ∈ Finset.range d, U j x)) x ∂P := by
  have hfin := infoComplexity_eq_integral_geom hd (U := fun j : Fin d ↦ U j.val)
    (hU_indep.precomp Fin.val_injective) (fun j ↦ hU_meas j.val) hγ hε
    (fun j k ↦ hU_pmf j.val k)
  have hsum (x : Ω) : (∑ j : Fin d, U j.val x) = ∑ j ∈ Finset.range d, U j x :=
    Fin.sum_univ_eq_sum_range (fun j ↦ U j x) d
  simp_rw [hsum] at hfin
  exact hfin

/-- Canonical infinite product space specialization of `lemma_first_step`. -/
theorem lemma_first_step_canonical {d : ℕ} (hd : 0 < d) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Set.Ioo 0 1) :
    (infoComplexity d γ ε : ℝ) =
      Real.exp ((d : ℝ) * |Real.log (1 - omega γ)|) *
        ∫ x, {x | ∑ j ∈ Finset.range d, canonicalGeomRV (geomSuccessProb γ) γ j x <
              |Real.log (ε ^ 2)|}.indicator
            (fun x ↦ Real.exp
              (∑ j ∈ Finset.range d, canonicalGeomRV (geomSuccessProb γ) γ j x)) x
          ∂geomInfSpace (geomSuccessProb γ) :=
  lemma_first_step (iIndepFun_canonicalGeomRV _ _) (measurable_canonicalGeomRV _ _) hd hγ hε
    (geomInfSpace_real_canonicalGeomRV_geomPMF hγ)

/-- Finite-family optimal-tilting expectation representation for `infoComplexity d γ ε` at
`ν = nuOpt d γ ε`. -/
theorem infoComplexity_eq_integral_nuOpt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} =
        tiltedAtomPMF γ (nuOpt d γ ε) k) :
    (infoComplexity d γ ε : ℝ) =
      (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ d *
        ∫ x, {x | ∑ j : Fin d, U j x < |Real.log (ε ^ 2)|}.indicator
          (fun x ↦ Real.exp
            (cOmega γ * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) *
              ∑ j : Fin d, U j x)) x ∂P := by
  have htilt := infoComplexity_eq_integral_tilted hd hU_indep hU_meas hγ hε
    (nuOpt_lt_one hd hγ hε) hU_pmf
  have hnu : 1 - nuOpt d γ ε =
      cOmega γ * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) := by
    rw [nuOpt_def]
    ring
  rw [htilt, exp_mul_abs_log_one_sub_omega_mul_expTiltMgf_nuOpt_pow hd hγ hε, hnu]

/-- Sequence-indexed optimal-tilting expectation representation for `infoComplexity d γ ε`. -/
theorem equation_fourth_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU_indep : iIndepFun U P) (hU_meas : ∀ j, Measurable (U j))
    {d : ℕ} (hd : 0 < d) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1)
    (hU_pmf : ∀ (j k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} =
        tiltedAtomPMF γ (nuOpt d γ ε) k) :
    (infoComplexity d γ ε : ℝ) =
      (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ d *
        ∫ x, {x | ∑ j ∈ Finset.range d, U j x < |Real.log (ε ^ 2)|}.indicator
          (fun x ↦ Real.exp
            (cOmega γ * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) *
              ∑ j ∈ Finset.range d, U j x)) x ∂P := by
  have hfin := infoComplexity_eq_integral_nuOpt hd (U := fun j : Fin d ↦ U j.val)
    (hU_indep.precomp Fin.val_injective) (fun j ↦ hU_meas j.val) hγ hε
    (fun j k ↦ hU_pmf j.val k)
  have hsum (x : Ω) : (∑ j : Fin d, U j.val x) = ∑ j ∈ Finset.range d, U j x :=
    Fin.sum_univ_eq_sum_range (fun j ↦ U j x) d
  simp_rw [hsum] at hfin
  exact hfin

/-- Canonical infinite product space specialization of `equation_fourth_step`. -/
theorem equation_fourth_step_canonical {d : ℕ} (hd : 0 < d) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Set.Ioo 0 1) :
    (infoComplexity d γ ε : ℝ) =
      (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ d *
        ∫ x, {x | ∑ j ∈ Finset.range d,
              canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j x <
                |Real.log (ε ^ 2)|}.indicator
            (fun x ↦ Real.exp
              (cOmega γ * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) *
                ∑ j ∈ Finset.range d,
                  canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j x)) x
          ∂geomInfSpace (tiltedSuccessProb γ (nuOpt d γ ε)) :=
  equation_fourth_step (iIndepFun_canonicalGeomRV _ _) (measurable_canonicalGeomRV _ _) hd hγ hε
    (geomInfSpace_real_canonicalGeomRV_tiltedPMF hγ (nuOpt_lt_one hd hγ hε))

/-- Finite sum representation of `infoComplexity d γ ε` via point probabilities of the
optimally tilted sum. -/
theorem infoComplexity_eq_sum_prob_tilted_nuOpt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} =
        tiltedAtomPMF γ (nuOpt d γ ε) k) :
    (infoComplexity d γ ε : ℝ) =
      (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ d *
        ∑ m ∈ Finset.Iic (maxCutoff γ ε),
          (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) ^ m *
            P.real {x | ∑ j : Fin d, U j x = (m : ℝ) * |Real.log (omega γ)|} := by
  rw [infoComplexity_eq_integral_nuOpt hd hU_indep hU_meas hγ hε hU_pmf,
    integral_indicator_exp_tiltedSum hU_indep hU_meas hγ (nuOpt_lt_one hd hγ hε) hU_pmf ε
      (cOmega γ * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|))),
    ← Iic_maxCutoff_eq_range hγ hε]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  have hbase_pos : 0 < 1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|) := by
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hc : 0 < cOmega γ := cOmega_pos hγ
    have hl : 0 < |Real.log (ε ^ 2)| := abs_log_sq_pos hε
    positivity
  have hexp :
      cOmega γ * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) *
          ((m : ℝ) * |Real.log (omega γ)|) =
        (m : ℝ) * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) := by
    calc
      cOmega γ * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) *
          ((m : ℝ) * |Real.log (omega γ)|)
          = (cOmega γ * |Real.log (omega γ)|) *
              ((m : ℝ) * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|))) := by ring
      _ = (m : ℝ) * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) := by
          rw [cOmega_mul_abs_log_omega hγ, one_mul]
  rw [hexp, Real.exp_nat_mul, Real.exp_log hbase_pos]

/-- Canonical infinite product space specialization of `infoComplexity_eq_sum_prob_tilted_nuOpt`. -/
theorem infoComplexity_eq_sum_prob_tilted_nuOpt_canonical {d : ℕ} (hd : 0 < d) {γ ε : ℝ}
    (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) :
    (infoComplexity d γ ε : ℝ) =
      (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ d *
        ∑ m ∈ Finset.Iic (maxCutoff γ ε),
          (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) ^ m *
            (geomInfSpace (tiltedSuccessProb γ (nuOpt d γ ε))).real
              {x | ∑ j : Fin d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j x =
                (m : ℝ) * |Real.log (omega γ)|} :=
  infoComplexity_eq_sum_prob_tilted_nuOpt hd
    (iIndepFun_canonicalGeomRV_fin _ _ d)
    (fun j ↦ measurable_canonicalGeomRV _ _ j.val) hγ hε
    (fun j k ↦ geomInfSpace_real_canonicalGeomRV_tiltedPMF hγ (nuOpt_lt_one hd hγ hε) j.val k)

end Papers.arxiv_2306_14239
