module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Junhyung Lyle Kim, Cruz
   Barnum, Anastasios Kyrillidis, "On the Error-Propagation of Inexact Hotelling's Deflation for
   Principal Component Analysis", arXiv:2310.04283 (v1), https://arxiv.org/abs/2310.04283.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2310_04283.Setup

/-!
# Directional Deflation Residue, Neumann Subspace Approximation, and Top-Component Bounds

This module formalizes the directional deflation-residue bounds, eigenvector-perturbation inner
product identities, the Neumann-series eigenvector expansion, the Neumann subspace approximation
bound, and the resulting top-component alignment lower bounds and squared-distance upper bounds for
inexact Hotelling's deflation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_04283.toEuclideanLin_idealDeflation_sub_empiricalDeflation_uStar`,
  `Papers.arxiv_2310_04283.norm_idealDeflation_sub_empiricalDeflation_uStar_le_spectralNorm`,
  `Papers.arxiv_2310_04283.spectralNorm_empiricalDeflation_eq_sortedEigenvalue_zero`,
  `Papers.arxiv_2310_04283.norm_idealDeflation_sub_empiricalDeflation_uStar_le`, and
  `Papers.arxiv_2310_04283.norm_empiricalDeflation_sub_idealDeflation_uStar_le`: exact action and
  directional Euclidean norm bounds on `(Σ_k* - Σ_k) u_j*` for `j ≥ k`, both unconditionally in
  terms of `spectralNorm` and in terms of the leading sorted eigenvalue `λ₁(Σ_{k'})` under the
  positive-dominance condition `spectralNorm (Σ_{k'} - Σ_{k'}*) ≤ (1/2) λ_{k'}*`.
* `Papers.arxiv_2310_04283.counterexample_matrix_diff_align_indefinite`: explicit 4-dimensional
  rational instance where unit power-iteration vectors make `Σ₂` indefinite with
  `|v₂ᵀ Σ₂ v₂| > λ₁(Σ₂)`, refuting the unguarded leading-eigenvalue bound.
* `Papers.arxiv_2310_04283.abs_inner_eigenvector_le_div_of_ne`,
  `Papers.arxiv_2310_04283.inner_eigenvector_uStar_eq_div`, and
  `Papers.arxiv_2310_04283.abs_inner_eigenvector_uStar_le_div`: eigenvector-perturbation inner
  product identities and directional Cauchy-Schwarz bounds.
* `Papers.arxiv_2310_04283.neumann_partial_sum_eq`,
  `Papers.arxiv_2310_04283.neumann_expansion_eigenvector`, and
  `Papers.arxiv_2310_04283.counterexample_neumann_expansion_at_boundary`: finite telescoping
  Neumann identity, convergent Neumann-series eigenvector expansion under `spectralNorm H < |σ|`,
  and an explicit `2 × 2` symmetric rank-one counterexample at the boundary `spectralNorm H = |σ|`.
* `Papers.arxiv_2310_04283.neumann_subspace_approx_le`: Neumann subspace approximation bounds
  with constants `4 / 3` and `32 / 21` under `spectralNorm H ≤ (1/8) σ₁*`.
* `Papers.arxiv_2310_04283.inner_sq_uStar_ge_sharp_of_spectralNorm_le`,
  `Papers.arxiv_2310_04283.inner_sq_uStar_ge_of_spectralNorm_le`,
  `Papers.arxiv_2310_04283.inner_sq_uStar_ge_of_frobNorm_le`,
  `Papers.arxiv_2310_04283.norm_sub_uStar_sq_le_of_spectralNorm_le`, and
  `Papers.arxiv_2310_04283.norm_sub_uStar_sq_le_of_spectralNorm_le_eigengap`: lower bounds on
  `⟪a₁, u_k*⟫²` and upper bounds on `‖a₁ - u_k*‖²` via orthogonal projection and Davis-Kahan
  refinement.

## Source correspondence

* Directional deflation-residue bound (`\label{lem:matrix_diff_align}`, `arXiv:2310.04283v1`):
  `toEuclideanLin_idealDeflation_sub_empiricalDeflation_uStar`,
  `norm_idealDeflation_sub_empiricalDeflation_uStar_le_spectralNorm`,
  `norm_empiricalDeflation_sub_idealDeflation_uStar_le_spectralNorm`,
  `spectralNorm_empiricalDeflation_eq_sortedEigenvalue_zero`,
  `norm_idealDeflation_sub_empiricalDeflation_uStar_le`,
  `norm_empiricalDeflation_sub_idealDeflation_uStar_le`,
  `norm_empiricalDeflation_sub_idealDeflation_uStar_le_of_frobNorm_le`,
  `counterexample_matrix_diff_align_indefinite`.
* Eigenvector-perturbation inner-product identity and directional bound
  (`\label{lem:eigen_inner_equal}`, `arXiv:2310.04283v1`):
  `abs_inner_eigenvector_le_div_of_ne`, `inner_eigenvector_uStar_eq_div`,
  `abs_inner_eigenvector_uStar_le_div`.
* Neumann eigenvector expansion and subspace approximation (`\label{lem:neumann_expansion}`,
  `arXiv:2310.04283v1`): `neumann_partial_sum_eq`,
  `neumann_expansion_eigenvector`, `counterexample_neumann_expansion_at_boundary`,
  `neumann_subspace_approx_le`.
* Top-eigenvector inner-product lower bound from subspace approximation
  (`\label{lem:inner_ub_to_inner_lb}`, `arXiv:2310.04283v1`):
  `inner_sq_uStar_ge_sharp_of_spectralNorm_le`, `inner_sq_uStar_ge_of_spectralNorm_le`,
  `inner_sq_uStar_ge_of_frobNorm_le`, `norm_sub_uStar_sq_le_of_spectralNorm_le`,
  `norm_sub_uStar_sq_le_of_spectralNorm_le_eigengap`.

## Formalization Notes

* In `arXiv:2310.04283v1`, `\label{lem:matrix_diff_align}` bounds `‖(Σ_k* - Σ_k) u_j*‖₂` by
  `∑_{k' < k} λ_{k'} |v_{k'}ᵀ u_j*|` without a perturbation hypothesis keeping `Σ_{k'}` positive
  dominant; because `|v_{k'}ᵀ Σ_{k'} v_{k'}|` enters the triangle inequality and Hotelling
  deflation along inexact unit power iterates can introduce negative eigenvalues of magnitude
  exceeding `λ₁(Σ_{k'})`, the unguarded inequality fails on a 4-dimensional rational instance
  (`counterexample_matrix_diff_align_indefinite`), and holds whenever
  `spectralNorm (Σ_{k'} - Σ_{k'}*) ≤ (1/2) λ_{k'}*`
  (`norm_idealDeflation_sub_empiricalDeflation_uStar_le`).
* In `arXiv:2310.04283v1`, `\label{lem:neumann_expansion}` states the non-strict hypothesis
  `‖H‖₂ ≤ |σ_i|` rather than `‖H‖₂ < |σ_i|`; at the boundary `‖H‖₂ = |σ_i|`, `I - σ_i⁻¹ H` can
  have a nontrivial kernel orthogonal to the column space of `M*` even when every series term
  converges (`counterexample_neumann_expansion_at_boundary`), and the expansion holds under strict
  inequality `spectralNorm H < |σ|` (`neumann_expansion_eigenvector`).
-/

public section

namespace Papers.arxiv_2310_04283

open Filter Matrix Topology
open scoped RealInnerProductSpace BigOperators

/-! ### Section 1: Directional Deflation-Residue Decomposition and Sharp Bounds -/

/-- Exact action of the deflation residue `idealDeflation S k - empiricalDeflation S.sigma v k` on
any ground-truth eigenvector `S.uStar j`: the leading term vanishes when `k ≤ j.1` and equals
`-S.lamStar j • S.uStar j` when `j.1 < k`, plus the sum of rank-one Hotelling deflation updates. -/
theorem toEuclideanLin_idealDeflation_sub_empiricalDeflation_uStar {d : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (j : Fin d) :
    (idealDeflation S k - empiricalDeflation S.sigma v k).toEuclideanLin (S.uStar j) =
      (if k ≤ j.1 then 0 else -S.lamStar j • S.uStar j) +
        ∑ k' ∈ Finset.range k,
          (rayleighQuotient (empiricalDeflation S.sigma v k') (v k') * ⟪v k', S.uStar j⟫) •
            v k' := by
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_idealDeflation_uStar,
    toEuclideanLin_empiricalDeflation, S.toEuclideanLin_sigma_uStar]
  split_ifs
  · abel
  · rw [neg_smul]; abel

/-- Unconditional directional norm bound on `(Σ_k* - Σ_k) u_j*` for `k ≤ j.1` when every deflation
vector satisfies `‖v k'‖ ≤ 1`: each term is controlled by `spectralNorm (Σ_{k'})`. -/
theorem norm_idealDeflation_sub_empiricalDeflation_uStar_le_spectralNorm {d : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} {j : Fin d}
    (hkj : k ≤ j.1) (hv : ∀ k' < k, ‖v k'‖ ≤ 1) :
    ‖(idealDeflation S k - empiricalDeflation S.sigma v k).toEuclideanLin (S.uStar j)‖ ≤
      ∑ k' ∈ Finset.range k,
        spectralNorm (empiricalDeflation S.sigma v k') * |⟪v k', S.uStar j⟫| := by
  simp only [toEuclideanLin_idealDeflation_sub_empiricalDeflation_uStar, hkj, ↓reduceIte, zero_add]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' hk' ↦ ?_)
  have hvk' : ‖v k'‖ ≤ 1 := hv k' (Finset.mem_range.mp hk')
  let M' := empiricalDeflation S.sigma v k'
  have hray : |rayleighQuotient M' (v k')| ≤ spectralNorm M' := by
    rw [rayleighQuotient_def]
    have h1 := abs_inner_toEuclideanLin_le_spectralNorm M' (v k') (v k')
    have h2 : ‖v k'‖ * ‖v k'‖ ≤ 1 := by nlinarith [norm_nonneg (v k')]
    have h3 := mul_le_mul_of_nonneg_left h2 (spectralNorm_nonneg M')
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  calc |rayleighQuotient M' (v k')| * |⟪v k', S.uStar j⟫| * ‖v k'‖
      ≤ |rayleighQuotient M' (v k')| * |⟪v k', S.uStar j⟫| * 1 :=
        mul_le_mul_of_nonneg_left hvk' (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = |rayleighQuotient M' (v k')| * |⟪v k', S.uStar j⟫| := mul_one _
    _ ≤ spectralNorm M' * |⟪v k', S.uStar j⟫| :=
        mul_le_mul_of_nonneg_right hray (abs_nonneg _)

/-- Commuted-difference form of `norm_idealDeflation_sub_empiricalDeflation_uStar_le_spectralNorm`
bounding `‖(Σ_k - Σ_k*) u_j*‖`. -/
theorem norm_empiricalDeflation_sub_idealDeflation_uStar_le_spectralNorm {d : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} {j : Fin d}
    (hkj : k ≤ j.1) (hv : ∀ k' < k, ‖v k'‖ ≤ 1) :
    ‖(empiricalDeflation S.sigma v k - idealDeflation S k).toEuclideanLin (S.uStar j)‖ ≤
      ∑ k' ∈ Finset.range k,
        spectralNorm (empiricalDeflation S.sigma v k') * |⟪v k', S.uStar j⟫| := by
  have hneg : (empiricalDeflation S.sigma v k - idealDeflation S k).toEuclideanLin (S.uStar j) =
      -(idealDeflation S k - empiricalDeflation S.sigma v k).toEuclideanLin (S.uStar j) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, neg_sub]
  rw [hneg, norm_neg]
  exact norm_idealDeflation_sub_empiricalDeflation_uStar_le_spectralNorm S v hkj hv

/-- Helper: under `spectralNorm (Σ_{k'} - Σ_{k'}*) ≤ (1/2) λ_{k'}*`, every sorted eigenvalue of
`Σ_{k'}` is bounded in absolute value by `λ₁(Σ_{k'}) ≥ (1/2) λ_{k'}* ≥ 0`. -/
private theorem abs_sortedEigenvalue_empiricalDeflation_le_zero {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k' : ℕ} (hk' : k' < d)
    (hspec : spectralNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
      (1 / 2 : ℝ) * S.lamStar ⟨k', hk'⟩) :
    0 ≤ sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k')
        ⟨0, Nat.zero_lt_of_lt hk'⟩ ∧
      ∀ i : Fin d,
        |sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k') i| ≤
          sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k')
            ⟨0, Nat.zero_lt_of_lt hk'⟩ := by
  have hd : 0 < d := Nat.zero_lt_of_lt hk'
  let hHerm := isHermitian_empiricalDeflation S.isHermitian_sigma v k'
  let hId := isHermitian_idealDeflation S k'
  have hcomm : spectralNorm (idealDeflation S k' - empiricalDeflation S.sigma v k') =
      spectralNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') :=
    spectralNorm_sub_comm _ _
  have hweyl0 := abs_sortedEigenvalue_sub_le_spectralNorm hHerm hId ⟨0, hd⟩
  rw [sortedEigenvalue_idealDeflation_zero S hk', hcomm] at hweyl0
  have htop_lb : (1 / 2 : ℝ) * S.lamStar ⟨k', hk'⟩ ≤ sortedEigenvalue hHerm ⟨0, hd⟩ := by
    linarith [(abs_le.mp hweyl0).2]
  refine ⟨le_trans (mul_nonneg (by norm_num) (S.lamStar_nonneg ⟨k', hk'⟩)) htop_lb,
    fun i ↦ abs_le.mpr ⟨?_, sortedEigenvalue_antitone hHerm (Fin.mk_le_mk.mpr (Nat.zero_le i.1))⟩⟩
  have hweyli := abs_sortedEigenvalue_sub_le_spectralNorm hHerm hId i
  rw [sortedEigenvalue_idealDeflation, hcomm] at hweyli
  linarith [(abs_le.mp hweyli).2, S.lamStarExt_nonneg (k' + i.1)]

/-- If `k' < d` and `spectralNorm (Σ_{k'} - Σ_{k'}*) ≤ (1/2) λ_{k'}*`, then the spectral norm of
`Σ_{k'}` equals its top sorted eigenvalue `λ₁(Σ_{k'})`, every eigenvalue `μ` of `Σ_{k'}` lies in
`[-λ₁(Σ_{k'}), λ₁(Σ_{k'})]`, and `|wᵀ Σ_{k'} w| ≤ λ₁(Σ_{k'}) ‖w‖²` for every vector `w`. -/
theorem spectralNorm_empiricalDeflation_eq_sortedEigenvalue_zero {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k' : ℕ} (hk' : k' < d)
    (hspec : spectralNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
      (1 / 2 : ℝ) * S.lamStar ⟨k', hk'⟩) :
    (∀ (u : EuclideanSpace ℝ (Fin d)) (μ : ℝ),
        u ≠ 0 → (empiricalDeflation S.sigma v k').toEuclideanLin u = μ • u →
          -sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k')
              ⟨0, Nat.zero_lt_of_lt hk'⟩ ≤ μ ∧
            μ ≤ sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k')
              ⟨0, Nat.zero_lt_of_lt hk'⟩) ∧
      spectralNorm (empiricalDeflation S.sigma v k') =
        sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k')
          ⟨0, Nat.zero_lt_of_lt hk'⟩ ∧
      ∀ w : EuclideanSpace ℝ (Fin d),
        |rayleighQuotient (empiricalDeflation S.sigma v k') w| ≤
          sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k')
            ⟨0, Nat.zero_lt_of_lt hk'⟩ * ‖w‖ ^ 2 := by
  have hd : 0 < d := Nat.zero_lt_of_lt hk'
  let M' := empiricalDeflation S.sigma v k'
  let hHerm := isHermitian_empiricalDeflation S.isHermitian_sigma v k'
  let lam0 := sortedEigenvalue hHerm ⟨0, hd⟩
  obtain ⟨hlam0_nonneg, habs_le⟩ :=
    abs_sortedEigenvalue_empiricalDeflation_le_zero S v hk' hspec
  have hnorm_eq : spectralNorm M' = lam0 := by
    refine le_antisymm ?_ ?_
    · refine spectralNorm_le_of_forall_norm_toEuclideanLin_le hlam0_nonneg fun w ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam0_nonneg (norm_nonneg w))).mp ?_
      let b := sortedEigenvectorBasis hHerm
      rw [LinearMap.sq_norm_apply_eq_sum_of_eigenbasis M'.toEuclideanLin b
        (toEuclideanLin_sortedEigenvectorBasis hHerm) w]
      have hparseval : ‖w‖ ^ 2 = ∑ i : Fin d, ‖b.repr w i‖ ^ 2 := by
        simp_rw [b.repr_apply_apply]; exact (b.sum_sq_norm_inner_right w).symm
      rw [mul_pow, hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (habs_le i) 2
    · let u0 := sortedEigenvectorBasis hHerm ⟨0, hd⟩
      have hu0 : ‖u0‖ = 1 := (sortedEigenvectorBasis hHerm).orthonormal.1 ⟨0, hd⟩
      have hle := norm_toEuclideanLin_le_spectralNorm M' u0
      rw [toEuclideanLin_sortedEigenvectorBasis hHerm ⟨0, hd⟩, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hlam0_nonneg, hu0, mul_one, mul_one] at hle
      exact hle
  refine ⟨fun u μ hu heig ↦ ?_, hnorm_eq, fun w ↦ ?_⟩
  · have hle := norm_toEuclideanLin_le_spectralNorm M' u
    rw [heig, norm_smul, Real.norm_eq_abs, hnorm_eq] at hle
    exact abs_le.mp (le_of_mul_le_mul_right hle (norm_pos_iff.mpr hu))
  · rw [rayleighQuotient_def]
    calc |⟪w, M'.toEuclideanLin w⟫|
        ≤ spectralNorm M' * ‖w‖ * ‖w‖ := abs_inner_toEuclideanLin_le_spectralNorm M' w w
      _ = lam0 * ‖w‖ ^ 2 := by rw [hnorm_eq]; ring

/-- Sufficient Frobenius-norm condition for positive dominance of `Σ_{k'}`: if `k' < k`, `k' < d`,
and `frobNorm (Σ_{k'} - Σ_{k'}*) ≤ (1/8) * S.minEigengap k`, then
`spectralNorm (Σ_{k'} - Σ_{k'}*) ≤ (1/2) * S.lamStar ⟨k', hk'⟩`. -/
theorem spectralNorm_empiricalDeflation_sub_le_half_lamStar_of_frobNorm_le {d : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) {k k' : ℕ}
    (hk'k : k' < k) (hk' : k' < d)
    (hfrob : frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
      (1 / 8 : ℝ) * S.minEigengap k) :
    spectralNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
      (1 / 2 : ℝ) * S.lamStar ⟨k', hk'⟩ := by
  have hmin : S.minEigengap k ≤ S.lamStar ⟨k', hk'⟩ := S.minEigengap_le_lamStar hk'k
  have hpos : 0 ≤ S.lamStar ⟨k', hk'⟩ := S.lamStar_nonneg ⟨k', hk'⟩
  have hspec := spectralNorm_le_frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k')
  linarith

/-- Sharp directional deflation-residue bound for `Σ_k* - Σ_k` along `S.uStar j` (`k ≤ j.1`) when
`‖v k'‖ ≤ 1` and `spectralNorm (Σ_{k'} - Σ_{k'}*) ≤ (1/2) * λ_{k'}*` for all `k' < k`. -/
theorem norm_idealDeflation_sub_empiricalDeflation_uStar_le {d : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} {j : Fin d}
    (hkj : k ≤ j.1) (hv : ∀ k' < k, ‖v k'‖ ≤ 1)
    (hspec : ∀ k' (hk' : k' < k),
      spectralNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 2 : ℝ) * S.lamStar ⟨k', lt_of_lt_of_le hk' (hkj.trans j.2.le)⟩) :
    ‖(idealDeflation S k - empiricalDeflation S.sigma v k).toEuclideanLin (S.uStar j)‖ ≤
      ∑ k' ∈ Finset.range k,
        sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k')
            ⟨0, Nat.zero_lt_of_lt j.2⟩ *
          |⟪v k', S.uStar j⟫| := by
  refine (norm_idealDeflation_sub_empiricalDeflation_uStar_le_spectralNorm S v hkj hv).trans_eq ?_
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  have hk'lt : k' < k := Finset.mem_range.mp hk'
  have hk'd : k' < d := lt_of_lt_of_le hk'lt (hkj.trans j.2.le)
  rw [(spectralNorm_empiricalDeflation_eq_sortedEigenvalue_zero S v hk'd (hspec k' hk'lt)).2.1]

/-- Commuted-difference directional deflation-residue bound for `Σ_k - Σ_k*` along `S.uStar j`
(`k ≤ j.1`) when `‖v k'‖ ≤ 1` and `spectralNorm (Σ_{k'} - Σ_{k'}*) ≤ (1/2) * λ_{k'}*` for all
`k' < k`. -/
theorem norm_empiricalDeflation_sub_idealDeflation_uStar_le {d : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} {j : Fin d}
    (hkj : k ≤ j.1) (hv : ∀ k' < k, ‖v k'‖ ≤ 1)
    (hspec : ∀ k' (hk' : k' < k),
      spectralNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 2 : ℝ) * S.lamStar ⟨k', lt_of_lt_of_le hk' (hkj.trans j.2.le)⟩) :
    ‖(empiricalDeflation S.sigma v k - idealDeflation S k).toEuclideanLin (S.uStar j)‖ ≤
      ∑ k' ∈ Finset.range k,
        sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k')
            ⟨0, Nat.zero_lt_of_lt j.2⟩ *
          |⟪v k', S.uStar j⟫| := by
  have hneg : (empiricalDeflation S.sigma v k - idealDeflation S k).toEuclideanLin (S.uStar j) =
      -(idealDeflation S k - empiricalDeflation S.sigma v k).toEuclideanLin (S.uStar j) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, neg_sub]
  rw [hneg, norm_neg]
  exact norm_idealDeflation_sub_empiricalDeflation_uStar_le S v hkj hv hspec

/-- Directional deflation-residue bound along `S.uStar j` (`k ≤ j.1`) under the Frobenius-norm
eigengap condition `frobNorm (Σ_{k'} - Σ_{k'}*) ≤ (1/8) * S.minEigengap k` for all `k' < k`. -/
theorem norm_empiricalDeflation_sub_idealDeflation_uStar_le_of_frobNorm_le {d : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} {j : Fin d}
    (hkj : k ≤ j.1) (hv : ∀ k' < k, ‖v k'‖ ≤ 1)
    (hfrob : ∀ k' < k,
      frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 8 : ℝ) * S.minEigengap k) :
    ‖(empiricalDeflation S.sigma v k - idealDeflation S k).toEuclideanLin (S.uStar j)‖ ≤
      ∑ k' ∈ Finset.range k,
        sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k')
            ⟨0, Nat.zero_lt_of_lt j.2⟩ *
          |⟪v k', S.uStar j⟫| :=
  norm_empiricalDeflation_sub_idealDeflation_uStar_le S v hkj hv fun k' hk' ↦
    spectralNorm_empiricalDeflation_sub_le_half_lamStar_of_frobNorm_le S v hk'
      (lt_of_lt_of_le hk' (hkj.trans j.2.le)) (hfrob k' hk')

/-! #### Explicit 4-Dimensional Rational Counterexample to the Unguarded Residue Bound -/

private noncomputable def ceLamStar : Fin 4 → ℝ :=
  ![1, (10 / 179 : ℝ), (2 / 179 : ℝ), (1 / 179 : ℝ)]

private noncomputable def ceSetup : SpectrumSetup 4 where
  sigma := ∑ j : Fin 4, ceLamStar j •
    rankOne (EuclideanSpace.basisFun (Fin 4) ℝ j) (EuclideanSpace.basisFun (Fin 4) ℝ j)
  isHermitian_sigma := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_smul, transpose_rankOne]
  lamStar := ceLamStar
  uStar := EuclideanSpace.basisFun (Fin 4) ℝ
  sigma_eq_sum := by rfl
  lamStar_zero := fun _ ↦ by rfl
  strictAnti_lamStar := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [ceLamStar]
  lamStar_pos := by intro j; fin_cases j <;> norm_num [ceLamStar]

private theorem ceSetup_toEuclideanLin_sigma (j : Fin 4) :
    ceSetup.sigma.toEuclideanLin (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      ceLamStar j • EuclideanSpace.basisFun (Fin 4) ℝ j :=
  ceSetup.toEuclideanLin_sigma_uStar j

private noncomputable def ceB1 : EuclideanSpace ℝ (Fin 4) :=
  (12 / 13 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
    (5 / 13 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ 1

private noncomputable def ceB2 : EuclideanSpace ℝ (Fin 4) :=
  (-5 / 13 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
    (12 / 13 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ 1

private noncomputable def ceUPlus : EuclideanSpace ℝ (Fin 4) :=
  (3 / 5 : ℝ) • ceB1 - (4 / 5 : ℝ) • ceB2

private noncomputable def ceUMinus : EuclideanSpace ℝ (Fin 4) :=
  (4 / 5 : ℝ) • ceB1 + (3 / 5 : ℝ) • ceB2

private noncomputable def ceVecSeq : ℕ → EuclideanSpace ℝ (Fin 4)
  | 0 => ceB1
  | 1 => ceUPlus
  | 2 => (3 / 5 : ℝ) • ceUMinus + (4 / 5 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ 3
  | _ + 3 => EuclideanSpace.basisFun (Fin 4) ℝ 0

private noncomputable def ceRawInit0 : EuclideanSpace ℝ (Fin 4) :=
  (12 / 13 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
    (179 / 26 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ 1

private noncomputable def ceRawInit2 : EuclideanSpace ℝ (Fin 4) :=
  (-179 / 75 : ℝ) • ceUMinus + (716 / 5 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ 3

private noncomputable def ceInitSeq : ℕ → EuclideanSpace ℝ (Fin 4)
  | 0 => ‖ceRawInit0‖⁻¹ • ceRawInit0
  | 1 => ceUPlus
  | 2 => ‖ceRawInit2‖⁻¹ • ceRawInit2
  | _ + 3 => EuclideanSpace.basisFun (Fin 4) ℝ 0

private theorem normalized_power_step_of_image {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {w v : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) (hv : ‖v‖ = 1)
    (hMw : M.toEuclideanLin w = v) :
    ‖‖w‖⁻¹ • w‖ = 1 ∧ ‖v‖ = 1 ∧ M.toEuclideanLin (‖w‖⁻¹ • w) ≠ 0 ∧
      v = ‖M.toEuclideanLin (‖w‖⁻¹ • w)‖⁻¹ • M.toEuclideanLin (‖w‖⁻¹ • w) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hx0_norm : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
  have hMx0 : M.toEuclideanLin (‖w‖⁻¹ • w) = ‖w‖⁻¹ • v := by rw [map_smul, hMw]
  have hMx0_norm : ‖M.toEuclideanLin (‖w‖⁻¹ • w)‖ = ‖w‖⁻¹ := by
    rw [hMx0, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, hv, mul_one]
  refine ⟨hx0_norm, hv, ?_, ?_⟩
  · rw [← norm_pos_iff, hMx0_norm]; exact inv_pos.mpr hw_pos
  · rw [hMx0_norm, hMx0, smul_smul, inv_inv, mul_inv_cancel₀ hw_pos.ne', one_smul]

private theorem basisFun4_ofLp (j i : Fin 4) :
    (EuclideanSpace.basisFun (Fin 4) ℝ j).ofLp i = if i = j then 1 else 0 := by
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

private theorem inner4_eq (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 +
      u.ofLp 2 * v.ofLp 2 + u.ofLp 3 * v.ofLp 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, mul_comm]

private theorem norm4_eq_one {u : EuclideanSpace ℝ (Fin 4)}
    (h : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 + u.ofLp 3 ^ 2 = 1) : ‖u‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h

private theorem ceM1_M2_props :
    (empiricalDeflation ceSetup.sigma ceVecSeq 1).toEuclideanLin ceUPlus =
        (80 / 179 : ℝ) • ceUPlus ∧
      sortedEigenvalue (isHermitian_empiricalDeflation ceSetup.isHermitian_sigma ceVecSeq 2) 0 =
        2 / 179 ∧
      (empiricalDeflation ceSetup.sigma ceVecSeq 2).toEuclideanLin ceRawInit2 = ceVecSeq 2 ∧
      rayleighQuotient (empiricalDeflation ceSetup.sigma ceVecSeq 2) (ceVecSeq 2) =
        -389 / 4475 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hS_act := ceSetup_toEuclideanLin_sigma
  have hb1_norm : ‖ceB1‖ = 1 := norm4_eq_one <| by
    simp only [ceB1, PiLp.add_apply, PiLp.smul_apply, basisFun4_ofLp, smul_eq_mul]; norm_num
  have huPlus_norm : ‖ceUPlus‖ = 1 := norm4_eq_one <| by
    simp only [ceUPlus, ceB1, ceB2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      basisFun4_ofLp, smul_eq_mul]
    norm_num
  have huMinus_norm : ‖ceUMinus‖ = 1 := norm4_eq_one <| by
    simp only [ceUMinus, ceB1, ceB2, PiLp.add_apply, PiLp.smul_apply, basisFun4_ofLp, smul_eq_mul]
    norm_num
  have hSigma0_b1 : ceSetup.sigma.toEuclideanLin ceB1 =
      (154 / 179 : ℝ) • ceB1 - (60 / 179 : ℝ) • ceB2 := by
    dsimp only [ceB1]; rw [map_add, map_smul, map_smul, hS_act 0, hS_act 1, smul_smul, smul_smul]
    apply PiLp.ext fun i ↦ by fin_cases i <;> simp [ceLamStar, ceB2] <;> norm_num
  have hSigma0_b2 : ceSetup.sigma.toEuclideanLin ceB2 =
      -(60 / 179 : ℝ) • ceB1 + (35 / 179 : ℝ) • ceB2 := by
    dsimp only [ceB2]; rw [map_add, map_smul, map_smul, hS_act 0, hS_act 1, smul_smul, smul_smul]
    apply PiLp.ext fun i ↦ by fin_cases i <;> simp [ceLamStar, ceB1] <;> norm_num
  have hb1_b2 : ⟪ceB1, ceB2⟫ = 0 := by
    rw [inner4_eq]; simp only [ceB1, ceB2, PiLp.add_apply, PiLp.smul_apply, basisFun4_ofLp,
      smul_eq_mul]; norm_num
  have hray0 : rayleighQuotient ceSetup.sigma ceB1 = 154 / 179 := by
    rw [rayleighQuotient_def, hSigma0_b1, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_mul_norm, hb1_norm, hb1_b2]; norm_num
  let M1 := empiricalDeflation ceSetup.sigma ceVecSeq 1
  have hM1_b1 : M1.toEuclideanLin ceB1 = -(60 / 179 : ℝ) • ceB2 := by
    change (deflateStep ceSetup.sigma ceB1).toEuclideanLin ceB1 = _
    rw [toEuclideanLin_deflateStep, hSigma0_b1, hray0, real_inner_self_eq_norm_mul_norm, hb1_norm]
    apply PiLp.ext fun i ↦ by fin_cases i <;> simp [ceB1, ceB2]
  have hM1_b2 : M1.toEuclideanLin ceB2 = -(60 / 179 : ℝ) • ceB1 + (35 / 179 : ℝ) • ceB2 := by
    change (deflateStep ceSetup.sigma ceB1).toEuclideanLin ceB2 = _
    rw [toEuclideanLin_deflateStep, hSigma0_b2, hb1_b2, mul_zero, zero_smul, sub_zero]
  have hM1_uPlus : M1.toEuclideanLin ceUPlus = (80 / 179 : ℝ) • ceUPlus := by
    dsimp only [ceUPlus]; rw [map_sub, map_smul, map_smul, hM1_b1, hM1_b2]
    apply PiLp.ext fun i ↦ by fin_cases i <;> simp [ceB1, ceB2] <;> norm_num
  have hM1_uMinus : M1.toEuclideanLin ceUMinus = (-45 / 179 : ℝ) • ceUMinus := by
    dsimp only [ceUMinus]; rw [map_add, map_smul, map_smul, hM1_b1, hM1_b2]
    apply PiLp.ext fun i ↦ by fin_cases i <;> simp [ceB1, ceB2] <;> norm_num
  have hb1_e2 : ⟪ceB1, e 2⟫ = 0 := by
    rw [inner4_eq]; simp only [ceB1, PiLp.add_apply, PiLp.smul_apply, basisFun4_ofLp, smul_eq_mul,
      e]; norm_num
  have hb1_e3 : ⟪ceB1, e 3⟫ = 0 := by
    rw [inner4_eq]; simp only [ceB1, PiLp.add_apply, PiLp.smul_apply, basisFun4_ofLp, smul_eq_mul,
      e]; norm_num
  have hM1_e2 : M1.toEuclideanLin (e 2) = (2 / 179 : ℝ) • e 2 := by
    change (deflateStep ceSetup.sigma ceB1).toEuclideanLin (e 2) = _
    rw [toEuclideanLin_deflateStep, hS_act 2, hb1_e2, mul_zero, zero_smul, sub_zero]; rfl
  have hM1_e3 : M1.toEuclideanLin (e 3) = (1 / 179 : ℝ) • e 3 := by
    change (deflateStep ceSetup.sigma ceB1).toEuclideanLin (e 3) = _
    rw [toEuclideanLin_deflateStep, hS_act 3, hb1_e3, mul_zero, zero_smul, sub_zero]; rfl
  let M2 := empiricalDeflation ceSetup.sigma ceVecSeq 2
  have hray1 : rayleighQuotient M1 ceUPlus = 80 / 179 := by
    rw [rayleighQuotient_def, hM1_uPlus, inner_smul_right, real_inner_self_eq_norm_mul_norm,
      huPlus_norm]; norm_num
  have huPlus_uMinus : ⟪ceUPlus, ceUMinus⟫ = 0 := by
    rw [inner4_eq]; simp only [ceUPlus, ceUMinus, ceB1, ceB2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, basisFun4_ofLp, smul_eq_mul]; norm_num
  have huPlus_e2 : ⟪ceUPlus, e 2⟫ = 0 := by
    rw [inner4_eq]; simp only [ceUPlus, ceB1, ceB2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      basisFun4_ofLp, smul_eq_mul, e]; norm_num
  have huPlus_e3 : ⟪ceUPlus, e 3⟫ = 0 := by
    rw [inner4_eq]; simp only [ceUPlus, ceB1, ceB2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      basisFun4_ofLp, smul_eq_mul, e]; norm_num
  have huMinus_e2 : ⟪ceUMinus, e 2⟫ = 0 := by
    rw [inner4_eq]; simp only [ceUMinus, ceB1, ceB2, PiLp.add_apply, PiLp.smul_apply,
      basisFun4_ofLp, smul_eq_mul, e]; norm_num
  have huMinus_e3 : ⟪ceUMinus, e 3⟫ = 0 := by
    rw [inner4_eq]; simp only [ceUMinus, ceB1, ceB2, PiLp.add_apply, PiLp.smul_apply,
      basisFun4_ofLp, smul_eq_mul, e]; norm_num
  have hM2_e2 : M2.toEuclideanLin (e 2) = (2 / 179 : ℝ) • e 2 := by
    change (deflateStep M1 ceUPlus).toEuclideanLin (e 2) = _
    rw [toEuclideanLin_deflateStep, hM1_e2, huPlus_e2, mul_zero, zero_smul, sub_zero]
  have hM2_e3 : M2.toEuclideanLin (e 3) = (1 / 179 : ℝ) • e 3 := by
    change (deflateStep M1 ceUPlus).toEuclideanLin (e 3) = _
    rw [toEuclideanLin_deflateStep, hM1_e3, huPlus_e3, mul_zero, zero_smul, sub_zero]
  have hM2_uPlus : M2.toEuclideanLin ceUPlus = (0 : ℝ) • ceUPlus := by
    change (deflateStep M1 ceUPlus).toEuclideanLin ceUPlus = _
    rw [toEuclideanLin_deflateStep, hM1_uPlus, hray1, real_inner_self_eq_norm_mul_norm,
      huPlus_norm, mul_one, mul_one, sub_self, zero_smul]
  have hM2_uMinus : M2.toEuclideanLin ceUMinus = (-45 / 179 : ℝ) • ceUMinus := by
    change (deflateStep M1 ceUPlus).toEuclideanLin ceUMinus = _
    rw [toEuclideanLin_deflateStep, hM1_uMinus, huPlus_uMinus, mul_zero, zero_smul, sub_zero]
  let wVec : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![e 2, e 3, ceUPlus, ceUMinus]
  let μ2 : Fin 4 → ℝ := ![(2 / 179 : ℝ), (1 / 179 : ℝ), 0, (-45 / 179 : ℝ)]
  have hw_orth : Orthonormal ℝ wVec := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> dsimp [wVec]
    · simp [e.orthonormal.1 2]
    · simp [e.orthonormal.2 (by decide : (2 : Fin 4) ≠ 3)]
    · rw [real_inner_comm, huPlus_e2]
    · rw [real_inner_comm, huMinus_e2]
    · simp [e.orthonormal.2 (by decide : (3 : Fin 4) ≠ 2)]
    · simp [e.orthonormal.1 3]
    · rw [real_inner_comm, huPlus_e3]
    · rw [real_inner_comm, huMinus_e3]
    · simp [huPlus_e2]
    · simp [huPlus_e3]
    · simp [huPlus_norm]
    · simp [huPlus_uMinus]
    · simp [huMinus_e2]
    · simp [huMinus_e3]
    · rw [real_inner_comm, huPlus_uMinus]
    · simp [huMinus_norm]
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [finrank_euclideanSpace]
  have hw_orth' : Orthonormal ℝ ⇑(basisOfOrthonormalOfCardEqFinrank hw_orth hcard) := by
    rwa [coe_basisOfOrthonormalOfCardEqFinrank]
  let wBasis : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (basisOfOrthonormalOfCardEqFinrank hw_orth hcard).toOrthonormalBasis hw_orth'
  have hμ2_anti : Antitone μ2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [μ2]
  have hw_eig : ∀ i : Fin 4, M2.toEuclideanLin (wBasis i) = μ2 i • wBasis i := fun i ↦ by
    dsimp only [wBasis]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    fin_cases i
    · exact hM2_e2
    · exact hM2_e3
    · exact hM2_uPlus
    · exact hM2_uMinus
  have hlam2 :
      sortedEigenvalue (isHermitian_empiricalDeflation ceSetup.isHermitian_sigma ceVecSeq 2) 0 =
        2 / 179 := by
    rw [congrFun (sortedEigenvalue_eq_of_eigenbasis
      (isHermitian_empiricalDeflation ceSetup.isHermitian_sigma ceVecSeq 2) wBasis hμ2_anti
      hw_eig) 0]; rfl
  have hM2_w2 : M2.toEuclideanLin ceRawInit2 = ceVecSeq 2 := by
    dsimp only [ceRawInit2, ceVecSeq]
    rw [map_add, map_smul, map_smul, hM2_uMinus, hM2_e3, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> norm_num
  have hM2_v2 : M2.toEuclideanLin (ceVecSeq 2) =
      (-27 / 179 : ℝ) • ceUMinus + (4 / 895 : ℝ) • e 3 := by
    dsimp only [ceVecSeq]
    rw [map_add, map_smul, map_smul, hM2_uMinus, hM2_e3, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> norm_num
  refine ⟨hM1_uPlus, hlam2, hM2_w2, ?_⟩
  rw [rayleighQuotient_def, hM2_v2, inner4_eq]
  simp only [ceVecSeq, ceUMinus, ceB1, ceB2, PiLp.add_apply, PiLp.smul_apply, basisFun4_ofLp,
    smul_eq_mul, e]; norm_num

/-- Explicit 4-dimensional rational counterexample showing that without a perturbation bound keeping
the deflated matrices positive-dominant, unit power-iteration outputs `v 0, v 1, v 2` can make the
second deflated matrix `Σ₂` indefinite with `|v₂ᵀ Σ₂ v₂| > λ₁(Σ₂)`, so at `k = 3, j = 3`
`∑_{k' < 3} λ₁(Σ_{k'}) |⟪v_{k'}, u₃*⟫| < ‖(Σ₃* - Σ₃) u₃*‖`. -/
theorem counterexample_matrix_diff_align_indefinite :
    ∃ (S : SpectrumSetup 4) (v x₀ : ℕ → EuclideanSpace ℝ (Fin 4)),
      (∀ k' < 3, ‖x₀ k'‖ = 1 ∧ ‖v k'‖ = 1 ∧
        (empiricalDeflation S.sigma v k').toEuclideanLin (x₀ k') ≠ 0 ∧
        v k' = ‖(empiricalDeflation S.sigma v k').toEuclideanLin (x₀ k')‖⁻¹ •
          (empiricalDeflation S.sigma v k').toEuclideanLin (x₀ k')) ∧
      ∑ k' ∈ Finset.range 3,
          sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k') 0 *
            |⟪v k', S.uStar 3⟫| <
        ‖(idealDeflation S 3 - empiricalDeflation S.sigma v 3).toEuclideanLin (S.uStar 3)‖ := by
  obtain ⟨hM1_uPlus, hlam2, hM2_w2, hray2⟩ := ceM1_M2_props
  have hb1_norm : ‖ceB1‖ = 1 := norm4_eq_one <| by
    simp only [ceB1, PiLp.add_apply, PiLp.smul_apply, basisFun4_ofLp, smul_eq_mul]; norm_num
  have huPlus_norm : ‖ceUPlus‖ = 1 := norm4_eq_one <| by
    simp only [ceUPlus, ceB1, ceB2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      basisFun4_ofLp, smul_eq_mul]
    norm_num
  have hv2_norm : ‖ceVecSeq 2‖ = 1 := norm4_eq_one <| by
    simp only [ceVecSeq, ceUMinus, ceB1, ceB2, PiLp.add_apply, PiLp.smul_apply, basisFun4_ofLp,
      smul_eq_mul]
    norm_num
  have hSigma0_w0 : ceSetup.sigma.toEuclideanLin ceRawInit0 = ceB1 := by
    dsimp only [ceRawInit0, ceB1]
    rw [map_add, map_smul, map_smul, ceSetup_toEuclideanLin_sigma 0,
      ceSetup_toEuclideanLin_sigma 1, smul_smul, smul_smul]
    apply PiLp.ext fun i ↦ by fin_cases i <;> simp [ceLamStar]; norm_num
  have hw0_ne : ceRawInit0 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp 0) h0; simp [ceRawInit0] at this
  have hw2_ne : ceRawInit2 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp 3) h0
    simp [ceRawInit2, ceUMinus, ceB1, ceB2] at this
  refine ⟨ceSetup, ceVecSeq, ceInitSeq, ?_, ?_⟩
  · intro k' hk'; interval_cases k'
    · exact normalized_power_step_of_image ceSetup.sigma hw0_ne hb1_norm hSigma0_w0
    · refine ⟨huPlus_norm, huPlus_norm, ?_, ?_⟩
      · change (empiricalDeflation ceSetup.sigma ceVecSeq 1).toEuclideanLin ceUPlus ≠ 0
        rw [hM1_uPlus, ← norm_pos_iff, norm_smul, Real.norm_eq_abs, huPlus_norm]; norm_num
      · change ceUPlus = ‖(empiricalDeflation ceSetup.sigma ceVecSeq 1).toEuclideanLin ceUPlus‖⁻¹ •
          (empiricalDeflation ceSetup.sigma ceVecSeq 1).toEuclideanLin ceUPlus
        rw [hM1_uPlus, norm_smul, Real.norm_eq_abs, huPlus_norm, mul_one, smul_smul]; norm_num
    · exact normalized_power_step_of_image (empiricalDeflation ceSetup.sigma ceVecSeq 2)
        hw2_ne hv2_norm hM2_w2
  · have h0_e3 : ⟪ceVecSeq 0, ceSetup.uStar 3⟫ = 0 := by
      rw [inner4_eq]; simp only [ceVecSeq, ceB1, ceSetup, PiLp.add_apply, PiLp.smul_apply,
        basisFun4_ofLp, smul_eq_mul]; norm_num
    have h1_e3 : ⟪ceVecSeq 1, ceSetup.uStar 3⟫ = 0 := by
      rw [inner4_eq]; simp only [ceVecSeq, ceUPlus, ceB1, ceB2, ceSetup, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, basisFun4_ofLp, smul_eq_mul]; norm_num
    have h2_e3 : ⟪ceVecSeq 2, ceSetup.uStar 3⟫ = 4 / 5 := by
      rw [inner4_eq]; simp only [ceVecSeq, ceUMinus, ceB1, ceB2, ceSetup, PiLp.add_apply,
        PiLp.smul_apply, basisFun4_ofLp, smul_eq_mul]; norm_num
    have hrhs : ∑ k' ∈ Finset.range 3,
        sortedEigenvalue (isHermitian_empiricalDeflation ceSetup.isHermitian_sigma ceVecSeq k') 0 *
          |⟪ceVecSeq k', ceSetup.uStar 3⟫| = 8 / 895 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        h0_e3, h1_e3, h2_e3, hlam2]; norm_num
    have hlhs :
        ‖(idealDeflation ceSetup 3 - empiricalDeflation ceSetup.sigma ceVecSeq 3).toEuclideanLin
            (ceSetup.uStar 3)‖ = 1556 / 22375 := by
      have h3 : 3 ≤ (ceSetup.uStar 3 |> fun _ ↦ (3 : Fin 4).1) := le_rfl
      rw [toEuclideanLin_idealDeflation_sub_empiricalDeflation_uStar,
        ite_eq_left_iff.mpr fun hnot ↦ absurd h3 hnot, zero_add,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        h0_e3, h1_e3, h2_e3, mul_zero, zero_smul, mul_zero, zero_smul, add_zero, zero_add]
      change ‖(rayleighQuotient (empiricalDeflation ceSetup.sigma ceVecSeq 2) (ceVecSeq 2) *
        (4 / 5 : ℝ)) • ceVecSeq 2‖ = _
      rw [hray2, norm_smul, Real.norm_eq_abs, hv2_norm]; norm_num
    rw [hrhs, hlhs]; norm_num

/-! ### Section 2: Eigenvector-Perturbation Inner-Product Identities and Bounds -/

/-- Absolute-value identity and Cauchy-Schwarz upper bound for the inner product `⟪a, aStar⟫`
between a unit eigenvector `a` of a symmetric matrix `M = MStar + H` with eigenvalue `σ` and an
eigenvector `aStar` of `MStar` with eigenvalue `σStar ≠ σ`. -/
theorem abs_inner_eigenvector_le_div_of_ne {d : ℕ}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (hdecomp : M = MStar + H)
    {a aStar : EuclideanSpace ℝ (Fin d)} {σ σStar : ℝ}
    (ha : M.toEuclideanLin a = σ • a) (haStar : MStar.toEuclideanLin aStar = σStar • aStar)
    (ha_norm : ‖a‖ = 1) (hne : σ ≠ σStar) :
    |⟪a, aStar⟫| = |⟪a, H.toEuclideanLin aStar⟫| / |σ - σStar| ∧
      |⟪a, aStar⟫| ≤ ‖H.toEuclideanLin aStar‖ / |σ - σStar| := by
  have heq : |⟪a, aStar⟫| = |⟪a, H.toEuclideanLin aStar⟫| / |σ - σStar| := by
    rw [inner_eigenvector_eq_div_of_ne hM hdecomp ha haStar hne, abs_div]
  refine ⟨heq, heq.trans_le (div_le_div_of_nonneg_right ?_ (abs_nonneg _))⟩
  simpa [ha_norm] using abs_real_inner_le_norm a (H.toEuclideanLin aStar)

/-- Exact inner-product formula between an eigenvector `a` of a symmetric matrix `M` (`M a = σ a`)
and a ground-truth eigenvector `S.uStar j` (`k ≤ j.1`) when `σ ≠ S.lamStar j`. -/
theorem inner_eigenvector_uStar_eq_div {d : ℕ} (S : SpectrumSetup d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) {k : ℕ} {j : Fin d} (hkj : k ≤ j.1)
    {a : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (ha : M.toEuclideanLin a = σ • a)
    (hne : σ ≠ S.lamStar j) :
    ⟪a, S.uStar j⟫ =
      ⟪a, (M - idealDeflation S k).toEuclideanLin (S.uStar j)⟫ / (σ - S.lamStar j) := by
  have haStar : (idealDeflation S k).toEuclideanLin (S.uStar j) = S.lamStar j • S.uStar j := by
    simp only [toEuclideanLin_idealDeflation_uStar, hkj, ↓reduceIte]
  exact inner_eigenvector_eq_div_of_ne hM (add_sub_cancel (idealDeflation S k) M).symm ha haStar
    hne

/-- Directional upper bound on `|⟪a, S.uStar j⟫|` for a unit eigenvector `a` of a symmetric matrix
`M` (`M a = σ a`) and `S.uStar j` (`k ≤ j.1`) when `S.lamStar j < σ`. -/
theorem abs_inner_eigenvector_uStar_le_div {d : ℕ} (S : SpectrumSetup d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) {k : ℕ} {j : Fin d} (hkj : k ≤ j.1)
    {a : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (ha : M.toEuclideanLin a = σ • a)
    (ha_norm : ‖a‖ = 1) (hgt : S.lamStar j < σ) :
    |⟪a, S.uStar j⟫| ≤
      ‖(M - idealDeflation S k).toEuclideanLin (S.uStar j)‖ / (σ - S.lamStar j) := by
  have haStar : (idealDeflation S k).toEuclideanLin (S.uStar j) = S.lamStar j • S.uStar j := by
    simp only [toEuclideanLin_idealDeflation_uStar, hkj, ↓reduceIte]
  have hle := (abs_inner_eigenvector_le_div_of_ne hM
    (add_sub_cancel (idealDeflation S k) M).symm ha haStar ha_norm hgt.ne').2
  rwa [abs_of_pos (sub_pos.mpr hgt)] at hle

/-! ### Section 3: Neumann Expansion, Boundary Counterexample, and Subspace Approximation -/

private theorem toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  change Matrix.toLpLin 2 2 (A * B) v = _
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private theorem norm_pow_toEuclideanLin_le {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖(H ^ s).toEuclideanLin v‖ ≤ spectralNorm H ^ s * ‖v‖ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', toEuclideanLin_mul_apply, pow_succ', mul_assoc]
    exact (norm_toEuclideanLin_le_spectralNorm H _).trans
      (mul_le_mul_of_nonneg_left ih (spectralNorm_nonneg H))

private theorem tendsto_sum_finset {ι α E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (R : Finset ι) {f : ι → α → E} {g : ι → E} {l : Filter α}
    (hf : ∀ j ∈ R, Tendsto (f j) l (nhds (g j))) :
    Tendsto (fun n ↦ ∑ j ∈ R, f j n) l (nhds (∑ j ∈ R, g j)) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite telescoping Neumann identity for any eigenvector `a` of `M = MStar + H` with nonzero
eigenvalue `σ`, where `MStar = ∑ j ∈ R, σStar j • rankOne (aStar j) (aStar j)`. -/
theorem neumann_partial_sum_eq {d : ℕ} {ι : Type*}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ} (hdecomp : M = MStar + H)
    (R : Finset ι) (σStar : ι → ℝ) (aStar : ι → EuclideanSpace ℝ (Fin d))
    (hMStar : MStar = ∑ j ∈ R, σStar j • rankOne (aStar j) (aStar j))
    {a : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (ha : M.toEuclideanLin a = σ • a) (hσ : σ ≠ 0)
    (N : ℕ) :
    a - (σ⁻¹ ^ N) • (H ^ N).toEuclideanLin a =
      ∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) •
        ∑ s ∈ Finset.range N, (σ⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j) := by
  have hstep : a - σ⁻¹ • H.toEuclideanLin a =
      ∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) • aStar j := by
    have hMa : MStar.toEuclideanLin a + H.toEuclideanLin a = σ • a := by
      rw [← LinearMap.add_apply, ← map_add, ← hdecomp, ha]
    have hexpand : σ⁻¹ • MStar.toEuclideanLin a =
        ∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) • aStar j := by
      rw [hMStar, map_sum, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_rankOne, real_inner_comm (aStar j) a,
        smul_smul, smul_smul]
      congr 1; field_simp [hσ]
    rw [← hexpand, eq_sub_of_add_eq hMa, smul_sub, inv_smul_smul₀ hσ]
  induction N with
  | zero => simp
  | succ N ih =>
    have hdiff : (σ⁻¹ ^ N) • (H ^ N).toEuclideanLin a -
        (σ⁻¹ ^ (N + 1)) • (H ^ (N + 1)).toEuclideanLin a =
        ∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) •
          ((σ⁻¹ ^ N) • (H ^ N).toEuclideanLin (aStar j)) := by
      calc (σ⁻¹ ^ N) • (H ^ N).toEuclideanLin a -
            (σ⁻¹ ^ (N + 1)) • (H ^ (N + 1)).toEuclideanLin a
          = (σ⁻¹ ^ N) • (H ^ N).toEuclideanLin (a - σ⁻¹ • H.toEuclideanLin a) := by
              rw [pow_succ, pow_succ, toEuclideanLin_mul_apply, map_sub, map_smul, smul_sub,
                smul_smul]
        _ = (σ⁻¹ ^ N) • (H ^ N).toEuclideanLin
              (∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) • aStar j) := by rw [hstep]
        _ = ∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) •
              ((σ⁻¹ ^ N) • (H ^ N).toEuclideanLin (aStar j)) := by
              rw [map_sum, Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_comm]
    calc a - (σ⁻¹ ^ (N + 1)) • (H ^ (N + 1)).toEuclideanLin a
        = (a - (σ⁻¹ ^ N) • (H ^ N).toEuclideanLin a) +
            ((σ⁻¹ ^ N) • (H ^ N).toEuclideanLin a -
              (σ⁻¹ ^ (N + 1)) • (H ^ (N + 1)).toEuclideanLin a) := by abel
      _ = ∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) •
            ∑ s ∈ Finset.range (N + 1), (σ⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j) := by
          rw [ih, hdiff, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_range_succ, smul_add]

/-- **Neumann Eigenvector Expansion**: if `M = MStar + H` with
`MStar = ∑ j ∈ R, σStar j • rankOne (aStar j) (aStar j)`, `M a = σ a`, and `spectralNorm H < |σ|`,
then every Neumann series `∑' s, (σ⁻¹ ^ s) • H^s (aStar j)` is summable and
`a = ∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) • ∑' s, (σ⁻¹ ^ s) • H^s (aStar j)`. -/
theorem neumann_expansion_eigenvector {d : ℕ} {ι : Type*}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ} (hdecomp : M = MStar + H)
    (R : Finset ι) (σStar : ι → ℝ) (aStar : ι → EuclideanSpace ℝ (Fin d))
    (hMStar : MStar = ∑ j ∈ R, σStar j • rankOne (aStar j) (aStar j))
    {a : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (ha : M.toEuclideanLin a = σ • a)
    (hH : spectralNorm H < |σ|) :
    (∀ j : ι, Summable (fun s : ℕ ↦ (σ⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j))) ∧
      a = ∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) •
        ∑' s : ℕ, (σ⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j) := by
  have hσ_abs_pos : 0 < |σ| := lt_of_le_of_lt (spectralNorm_nonneg H) hH
  have hσ : σ ≠ 0 := abs_pos.mp hσ_abs_pos
  let r : ℝ := spectralNorm H / |σ|
  have hr0 : 0 ≤ r := div_nonneg (spectralNorm_nonneg H) hσ_abs_pos.le
  have hr1 : r < 1 := (div_lt_one hσ_abs_pos).mpr hH
  have hterm_le : ∀ (v : EuclideanSpace ℝ (Fin d)) (s : ℕ),
      ‖(σ⁻¹ ^ s) • (H ^ s).toEuclideanLin v‖ ≤ r ^ s * ‖v‖ := by
    intro v s
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_inv]
    calc (|σ|⁻¹ ^ s) * ‖(H ^ s).toEuclideanLin v‖
        ≤ (|σ|⁻¹ ^ s) * (spectralNorm H ^ s * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_pow_toEuclideanLin_le H s v) (by positivity)
      _ = r ^ s * ‖v‖ := by dsimp only [r]; rw [div_eq_mul_inv, mul_pow]; ring
  have hsum : ∀ j : ι, Summable (fun s : ℕ ↦ (σ⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j)) :=
    fun j ↦ Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_right ‖aStar j‖)
      (hterm_le (aStar j))
  refine ⟨hsum, ?_⟩
  have hrem_zero : Tendsto (fun N : ℕ ↦ (σ⁻¹ ^ N) • (H ^ N).toEuclideanLin a) atTop (nhds 0) :=
    squeeze_zero_norm (hterm_le a)
      (by simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖a‖)
  have hlhs : Tendsto (fun N : ℕ ↦ a - (σ⁻¹ ^ N) • (H ^ N).toEuclideanLin a) atTop (nhds a) := by
    simpa using tendsto_const_nhds.sub hrem_zero
  have hrhs : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) •
        ∑ s ∈ Finset.range N, (σ⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j))
      atTop
      (nhds (∑ j ∈ R, (σStar j / σ * ⟪a, aStar j⟫) •
        ∑' s : ℕ, (σ⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j))) :=
    tendsto_sum_finset R fun j _ ↦ ((hsum j).hasSum.tendsto_sum_nat).const_smul _
  rw [funext (neumann_partial_sum_eq hdecomp R σStar aStar hMStar ha hσ)] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Explicit `2 × 2` symmetric rank-one counterexample at the boundary `spectralNorm H = |σ|`:
`MStar = e₀ e₀ᵀ`, `H = e₁ e₁ᵀ`, `M = MStar + H = 1`, `a = e₁`, and `σ = 1` satisfy all hypotheses
of the non-strict condition `spectralNorm H ≤ |σ|` (and every Neumann series converges), yet
`a = e₁ ≠ 0` while the Neumann expansion sum vanishes identically. -/
theorem counterexample_neumann_expansion_at_boundary :
    ∃ (M MStar H : Matrix (Fin 2) (Fin 2) ℝ)
      (aStar : Fin 1 → EuclideanSpace ℝ (Fin 2)) (σStar : Fin 1 → ℝ)
      (a : EuclideanSpace ℝ (Fin 2)) (σ : ℝ),
      M.IsHermitian ∧ MStar.IsHermitian ∧ H.IsHermitian ∧
      M = MStar + H ∧
      Orthonormal ℝ aStar ∧ 0 < σStar 0 ∧
      MStar = ∑ j : Fin 1, σStar j • rankOne (aStar j) (aStar j) ∧
      ‖a‖ = 1 ∧ M.toEuclideanLin a = σ • a ∧
      spectralNorm H = |σ| ∧
      (∀ j : Fin 1, Summable (fun s : ℕ ↦ (σ⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j))) ∧
      a ≠ ∑ j : Fin 1, (σStar j / σ * ⟪a, aStar j⟫) •
        ∑' s : ℕ, (σ⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let MStar : Matrix (Fin 2) (Fin 2) ℝ := rankOne (e 0) (e 0)
  let H : Matrix (Fin 2) (Fin 2) ℝ := rankOne (e 1) (e 1)
  let M : Matrix (Fin 2) (Fin 2) ℝ := MStar + H
  let aStar : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0
  let σStar : Fin 1 → ℝ := fun _ ↦ 1
  have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have he1 : ‖e 1‖ = 1 := e.orthonormal.1 1
  have he01 : ⟪e 0, e 1⟫ = 0 := e.orthonormal.2 (by decide)
  have he10 : ⟪e 1, e 0⟫ = 0 := e.orthonormal.2 (by decide)
  have hH_norm : spectralNorm H = 1 := by
    refine le_antisymm (by simpa [H, he1] using spectralNorm_rankOne_le (e 1) (e 1)) ?_
    have hact : H.toEuclideanLin (e 1) = e 1 := by simp [H, he1]
    simpa [hact, he1] using norm_toEuclideanLin_le_spectralNorm H (e 1)
  have haStar_orth : Orthonormal ℝ aStar := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j; simp [aStar, he0]
  have hMa : M.toEuclideanLin (e 1) = (1 : ℝ) • e 1 := by
    dsimp only [M, MStar, H]
    rw [map_add, LinearMap.add_apply, toEuclideanLin_rankOne, toEuclideanLin_rankOne, he01,
      zero_smul, zero_add, real_inner_self_eq_norm_mul_norm, he1, mul_one]
  have hHs_e0 : ∀ s : ℕ, (H ^ s).toEuclideanLin (e 0) = if s = 0 then e 0 else 0 := by
    intro s; cases s with
    | zero => simp
    | succ s =>
      rw [pow_succ, toEuclideanLin_mul_apply]
      have hHe0 : H.toEuclideanLin (e 0) = 0 := by simp [H, he10]
      simp [hHe0]
  refine ⟨M, MStar, H, aStar, σStar, e 1, 1,
    (isHermitian_rankOne_self (e 0)).add (isHermitian_rankOne_self (e 1)),
    isHermitian_rankOne_self (e 0), isHermitian_rankOne_self (e 1), rfl,
    haStar_orth, zero_lt_one, by simp [MStar, aStar, σStar], he1, hMa, by simp [hH_norm], ?_, ?_⟩
  · intro j; fin_cases j
    refine summable_of_ne_finset_zero (s := {0}) fun s hs ↦ ?_
    have hs0 : s ≠ 0 := by simpa using hs
    change ((1 : ℝ)⁻¹ ^ s) • (H ^ s).toEuclideanLin (e 0) = 0
    rw [hHs_e0 s]; simp [hs0]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, aStar, σStar, he10,
      mul_zero, zero_smul]
    intro h0; have := congrArg norm h0; simp [he1] at this

/-! #### Orthogonal Projection Helpers on Finite Orthonormal Subfamilies -/

private theorem inner_orthProj_sub_eq_zero {d : ℕ} {ι : Type*} (R : Finset ι)
    {aStar : ι → EuclideanSpace ℝ (Fin d)} (haStar : Orthonormal ℝ aStar)
    (x : EuclideanSpace ℝ (Fin d)) {k : ι} (hk : k ∈ R) :
    ⟪x - ∑ j ∈ R, ⟪x, aStar j⟫ • aStar j, aStar k⟫ = 0 := by
  rw [inner_sub_left, sum_inner, Finset.sum_eq_single k]
  · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_mul_norm, haStar.1 k,
      mul_one, mul_one, sub_self]
  · intro j _ hjk; rw [inner_smul_left, RCLike.conj_to_real, haStar.2 hjk, mul_zero]
  · intro hmem; exact absurd hk hmem

private theorem norm_sum_smul_orthonormal_sq {d : ℕ} {ι : Type*} (R : Finset ι)
    {aStar : ι → EuclideanSpace ℝ (Fin d)} (haStar : Orthonormal ℝ aStar) (c : ι → ℝ) :
    ‖∑ j ∈ R, c j • aStar j‖ ^ 2 = ∑ j ∈ R, c j ^ 2 := by
  rw [sq, ← real_inner_self_eq_norm_mul_norm, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_mul_norm, haStar.1 i, mul_one, mul_one, sq]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, haStar.2 hji.symm,
      mul_zero, mul_zero]
  · intro hmem; exact absurd hi hmem

private theorem norm_sub_orthProj_sq_add {d : ℕ} {ι : Type*} (R : Finset ι)
    {aStar : ι → EuclideanSpace ℝ (Fin d)} (haStar : Orthonormal ℝ aStar)
    (x : EuclideanSpace ℝ (Fin d)) (c : ι → ℝ) :
    ‖x - ∑ j ∈ R, c j • aStar j‖ ^ 2 =
      ‖x - ∑ j ∈ R, ⟪x, aStar j⟫ • aStar j‖ ^ 2 + ∑ j ∈ R, (⟪x, aStar j⟫ - c j) ^ 2 := by
  let p := ∑ j ∈ R, ⟪x, aStar j⟫ • aStar j
  let q := ∑ j ∈ R, (⟪x, aStar j⟫ - c j) • aStar j
  have hsplit : x - ∑ j ∈ R, c j • aStar j = (x - p) + q := by
    have hpq : p - q = ∑ j ∈ R, c j • aStar j := by
      dsimp only [p, q]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, sub_sub_cancel]
    rw [← hpq]; abel
  have horth : ⟪x - p, q⟫ = 0 := by
    dsimp only [q]; rw [inner_sum]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_right, inner_orthProj_sub_eq_zero R haStar x hj, mul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero,
    norm_sum_smul_orthonormal_sq R haStar]

private theorem norm_sub_orthProj_sq {d : ℕ} {ι : Type*} (R : Finset ι)
    {aStar : ι → EuclideanSpace ℝ (Fin d)} (haStar : Orthonormal ℝ aStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - ∑ j ∈ R, ⟪x, aStar j⟫ • aStar j‖ ^ 2 = ‖x‖ ^ 2 - ∑ j ∈ R, ⟪x, aStar j⟫ ^ 2 := by
  have h := norm_sub_orthProj_sq_add R haStar x (fun _ ↦ 0)
  simp only [zero_smul, Finset.sum_const_zero, sub_zero] at h; linarith

/-- **Neumann Subspace Approximation**: for symmetric `M = MStar + H` where
`MStar = ∑ j ∈ R, σStar j • rankOne (aStar j) (aStar j)` has orthonormal eigenvectors `aStar`,
nonnegative eigenvalues `0 ≤ σStar j ≤ σStar i₁` (`i₁ ∈ R`, `0 < σStar i₁`), `a₁` is a unit top
eigenvector of `M` (`σ₁ = sortedEigenvalue hM ⟨0, hd⟩`), and `spectralNorm H ≤ (1/8) * σStar i₁`,
the first-order Neumann subspace approximant satisfies both the `(4/3) * (spectralNorm H / σ₁)`
and `(32/21) * (spectralNorm H / σStar i₁)` Euclidean norm bounds. -/
theorem neumann_subspace_approx_le {d : ℕ} {ι : Type*}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (hdecomp : M = MStar + H)
    (R : Finset ι) (σStar : ι → ℝ) (aStar : ι → EuclideanSpace ℝ (Fin d))
    (haStar : Orthonormal ℝ aStar)
    (hMStar : MStar = ∑ j ∈ R, σStar j • rankOne (aStar j) (aStar j))
    (hσStar_nonneg : ∀ j ∈ R, 0 ≤ σStar j)
    {i₁ : ι} (hi₁ : i₁ ∈ R) (hσStar_pos : 0 < σStar i₁)
    (hσStar_top : ∀ j ∈ R, σStar j ≤ σStar i₁)
    (hd : 0 < d) {a₁ : EuclideanSpace ℝ (Fin d)}
    (ha₁ : M.toEuclideanLin a₁ = sortedEigenvalue hM ⟨0, hd⟩ • a₁) (ha₁_norm : ‖a₁‖ = 1)
    (hH : spectralNorm H ≤ (1 / 8 : ℝ) * σStar i₁) :
    ‖a₁ - ∑ j ∈ R, (σStar j / sortedEigenvalue hM ⟨0, hd⟩ * ⟪a₁, aStar j⟫) • aStar j‖ ≤
        (4 / 3 : ℝ) * (spectralNorm H / sortedEigenvalue hM ⟨0, hd⟩) ∧
      ‖a₁ - ∑ j ∈ R, (σStar j / sortedEigenvalue hM ⟨0, hd⟩ * ⟪a₁, aStar j⟫) • aStar j‖ ≤
        (32 / 21 : ℝ) * (spectralNorm H / σStar i₁) := by
  let σ₁ := sortedEigenvalue hM ⟨0, hd⟩
  have hσ₁_lb : σStar i₁ - spectralNorm H ≤ σ₁ := by
    have hu1 : ‖aStar i₁‖ = 1 := haStar.1 i₁
    have htop := rayleighQuotient_le_sortedEigenvalue_zero hM hd (aStar i₁)
    rw [hu1, one_pow, mul_one] at htop
    have hMStar_i1 : MStar.toEuclideanLin (aStar i₁) = σStar i₁ • aStar i₁ := by
      rw [hMStar, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i₁]
      · rw [map_smul, LinearMap.smul_apply, toEuclideanLin_rankOne,
          real_inner_self_eq_norm_mul_norm, hu1, mul_one, one_smul]
      · intro j _ hji; simp [haStar.2 hji]
      · intro hmem; exact absurd hi₁ hmem
    have hray : rayleighQuotient M (aStar i₁) =
        σStar i₁ + ⟪aStar i₁, H.toEuclideanLin (aStar i₁)⟫ := by
      rw [rayleighQuotient_def, hdecomp, map_add, LinearMap.add_apply, inner_add_right,
        hMStar_i1, inner_smul_right, real_inner_self_eq_norm_mul_norm, hu1, mul_one, mul_one]
    have hH_inner := abs_inner_toEuclideanLin_le_spectralNorm H (aStar i₁) (aStar i₁)
    rw [hu1, mul_one, mul_one] at hH_inner
    linarith [(abs_le.mp hH_inner).1]
  have hσ₁_ge : (7 / 8 : ℝ) * σStar i₁ ≤ σ₁ := by linarith
  have hσ₁_pos : 0 < σ₁ := by linarith
  have hgap_ge : (3 / 4 : ℝ) * σStar i₁ ≤ σ₁ - spectralNorm H := by linarith
  have hH_lt : spectralNorm H < |σ₁| := by rw [abs_of_pos hσ₁_pos]; linarith
  obtain ⟨hsum_j, ha₁_eq⟩ :=
    neumann_expansion_eigenvector hdecomp R σStar aStar hMStar ha₁ hH_lt
  let p := ∑ j ∈ R, (σStar j / σ₁ * ⟪a₁, aStar j⟫) • aStar j
  let w := ∑ j ∈ R, (σStar j * ⟪a₁, aStar j⟫) • aStar j
  let u : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ (σ₁⁻¹ ^ (s + 2)) • (H ^ (s + 1)).toEuclideanLin w
  have hw_le : ‖w‖ ≤ σStar i₁ := by
    refine (sq_le_sq₀ (norm_nonneg w) hσStar_pos.le).mp ?_
    rw [norm_sum_smul_orthonormal_sq R haStar]
    have hbessel : ∑ j ∈ R, ⟪a₁, aStar j⟫ ^ 2 ≤ 1 := by
      have horth := norm_sub_orthProj_sq R haStar a₁
      rw [ha₁_norm, one_pow] at horth
      linarith [sq_nonneg ‖a₁ - ∑ j ∈ R, ⟪a₁, aStar j⟫ • aStar j‖]
    calc ∑ j ∈ R, (σStar j * ⟪a₁, aStar j⟫) ^ 2
        ≤ ∑ j ∈ R, (σStar i₁) ^ 2 * ⟪a₁, aStar j⟫ ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hσStar_nonneg j hj) (hσStar_top j hj) 2) (sq_nonneg _)
      _ = (σStar i₁) ^ 2 * ∑ j ∈ R, ⟪a₁, aStar j⟫ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (σStar i₁) ^ 2 * 1 := mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
      _ = σStar i₁ ^ 2 := mul_one _
  let r : ℝ := spectralNorm H / σ₁
  have hr0 : 0 ≤ r := div_nonneg (spectralNorm_nonneg H) hσ₁_pos.le
  have hr1 : r < 1 := (div_lt_one hσ₁_pos).mpr (by linarith)
  have hu_norm : ∀ s : ℕ, ‖u s‖ ≤ (spectralNorm H / σ₁ ^ 2 * ‖w‖) * r ^ s := by
    intro s; dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr hσ₁_pos) _)]
    calc (σ₁⁻¹ ^ (s + 2)) * ‖(H ^ (s + 1)).toEuclideanLin w‖
        ≤ (σ₁⁻¹ ^ (s + 2)) * (spectralNorm H ^ (s + 1) * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_pow_toEuclideanLin_le H (s + 1) w) (by positivity)
      _ = (spectralNorm H / σ₁ ^ 2 * ‖w‖) * r ^ s := by
          dsimp only [r]
          rw [pow_add σ₁⁻¹ s 2, pow_succ (spectralNorm H) s, div_eq_mul_inv, div_eq_mul_inv,
            inv_pow, mul_pow]
          ring
  have hhasSum_g : HasSum (fun s : ℕ ↦ (spectralNorm H / σ₁ ^ 2 * ‖w‖) * r ^ s)
      ((spectralNorm H / σ₁ ^ 2 * ‖w‖) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hu_sum : Summable u := Summable.of_norm_bounded hhasSum_g.summable hu_norm
  have hpartial : ∀ N : ℕ,
      ∑ j ∈ R, (σStar j / σ₁ * ⟪a₁, aStar j⟫) •
          ∑ s ∈ Finset.range (N + 1), (σ₁⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j) =
        p + ∑ s ∈ Finset.range N, u s := by
    intro N
    have h1 : ∀ j ∈ R,
        (σStar j / σ₁ * ⟪a₁, aStar j⟫) •
            ∑ s ∈ Finset.range (N + 1), (σ₁⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j) =
          (σStar j / σ₁ * ⟪a₁, aStar j⟫) • aStar j +
            ∑ s ∈ Finset.range N, (σStar j / σ₁ * ⟪a₁, aStar j⟫) •
              ((σ₁⁻¹ ^ (s + 1)) • (H ^ (s + 1)).toEuclideanLin (aStar j)) := by
      intro j _
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_smul, Matrix.toLpLin_one, LinearMap.id_apply]
      rw [add_comm, smul_add, Finset.smul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [u, w]; rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_smul, smul_smul]; congr 1
    rw [div_eq_mul_inv, pow_succ σ₁⁻¹ (s + 1)]; ring
  have htendsto_lhs : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ R, (σStar j / σ₁ * ⟪a₁, aStar j⟫) •
        ∑ s ∈ Finset.range (N + 1), (σ₁⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j))
      atTop (nhds a₁) := by
    have ht : Tendsto
        (fun N : ℕ ↦ ∑ j ∈ R, (σStar j / σ₁ * ⟪a₁, aStar j⟫) •
          ∑ s ∈ Finset.range (N + 1), (σ₁⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j))
        atTop (nhds (∑ j ∈ R, (σStar j / σ₁ * ⟪a₁, aStar j⟫) •
          ∑' s : ℕ, (σ₁⁻¹ ^ s) • (H ^ s).toEuclideanLin (aStar j))) :=
      tendsto_sum_finset R fun j _ ↦
        (((hsum_j j).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_smul _)
    rwa [← ha₁_eq] at ht
  have htendsto_rhs : Tendsto (fun N : ℕ ↦ p + ∑ s ∈ Finset.range N, u s)
      atTop (nhds (p + ∑' s : ℕ, u s)) :=
    tendsto_const_nhds.add hu_sum.hasSum.tendsto_sum_nat
  rw [funext hpartial] at htendsto_lhs
  have ha₁_sub : a₁ - p = ∑' s : ℕ, u s :=
    sub_eq_of_eq_add' (tendsto_nhds_unique htendsto_lhs htendsto_rhs)
  have hnorm_tail : ‖a₁ - p‖ ≤ spectralNorm H * ‖w‖ / (σ₁ * (σ₁ - spectralNorm H)) := by
    rw [ha₁_sub]
    refine (tsum_of_norm_bounded hhasSum_g hu_norm).trans_eq ?_
    have hgap_ne : σ₁ - spectralNorm H ≠ 0 := by linarith
    dsimp only [r]; field_simp [hσ₁_pos.ne', hgap_ne]
  have hbound1 : ‖a₁ - p‖ ≤ (4 / 3 : ℝ) * (spectralNorm H / σ₁) := by
    calc ‖a₁ - p‖
        ≤ spectralNorm H * ‖w‖ / (σ₁ * (σ₁ - spectralNorm H)) := hnorm_tail
      _ ≤ spectralNorm H * σStar i₁ / (σ₁ * ((3 / 4 : ℝ) * σStar i₁)) :=
          div_le_div₀ (mul_nonneg (spectralNorm_nonneg H) hσStar_pos.le)
            (mul_le_mul_of_nonneg_left hw_le (spectralNorm_nonneg H))
            (by positivity) (mul_le_mul_of_nonneg_left hgap_ge hσ₁_pos.le)
      _ = (4 / 3 : ℝ) * (spectralNorm H / σ₁) := by field_simp [hσ₁_pos.ne', hσStar_pos.ne']
  refine ⟨hbound1, hbound1.trans ?_⟩
  calc (4 / 3 : ℝ) * (spectralNorm H / σ₁)
      ≤ (4 / 3 : ℝ) * (spectralNorm H / ((7 / 8 : ℝ) * σStar i₁)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (spectralNorm_nonneg H) (by positivity) hσ₁_ge) (by norm_num)
    _ = (32 / 21 : ℝ) * (spectralNorm H / σStar i₁) := by field_simp [hσStar_pos.ne']; ring

/-! ### Section 4: Top-Component Alignment Lower Bounds and Squared-Distance Upper Bounds -/

/-- Sharp `(1024 / 441)` lower bound on `⟪a₁, S.uStar ⟨k, hk⟩⟫²` for any unit top eigenvector `a₁`
of a symmetric matrix `M` satisfying `spectralNorm (M - idealDeflation S k) ≤ (1/8) * λ_k*`. -/
theorem inner_sq_uStar_ge_sharp_of_spectralNorm_le {d : ℕ} (S : SpectrumSetup d) {k : ℕ}
    (hk : k < d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {a₁ : EuclideanSpace ℝ (Fin d)}
    (ha₁ : M.toEuclideanLin a₁ = sortedEigenvalue hM ⟨0, Nat.zero_lt_of_lt hk⟩ • a₁)
    (ha₁_norm : ‖a₁‖ = 1)
    (hH : spectralNorm (M - idealDeflation S k) ≤ (1 / 8 : ℝ) * S.lamStar ⟨k, hk⟩) :
    1 - (1024 / 441 : ℝ) *
          (spectralNorm (M - idealDeflation S k) ^ 2 / S.lamStar ⟨k, hk⟩ ^ 2) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), ⟪a₁, S.uStar j⟫ ^ 2 ≤
      ⟪a₁, S.uStar ⟨k, hk⟩⟫ ^ 2 := by
  let R := Finset.univ.filter (fun j : Fin d ↦ k ≤ j.1)
  let H := M - idealDeflation S k
  have hk_mem : (⟨k, hk⟩ : Fin d) ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have htop : ∀ j ∈ R, S.lamStar j ≤ S.lamStar ⟨k, hk⟩ := fun j hj ↦
    S.antitone_lamStar (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2)
  have happrox := (neumann_subspace_approx_le hM (add_sub_cancel (idealDeflation S k) M).symm
    R S.lamStar S.uStar S.uStar.orthonormal (idealDeflation_eq_sum S k)
    (fun j _ ↦ S.lamStar_nonneg j) hk_mem (S.lamStar_pos ⟨k, hk⟩) htop
    (Nat.zero_lt_of_lt hk) ha₁ ha₁_norm hH).2
  let c : Fin d → ℝ :=
    fun j ↦ S.lamStar j / sortedEigenvalue hM ⟨0, Nat.zero_lt_of_lt hk⟩ * ⟪a₁, S.uStar j⟫
  have hproj_le : ‖a₁ - ∑ j ∈ R, ⟪a₁, S.uStar j⟫ • S.uStar j‖ ^ 2 ≤
      ‖a₁ - ∑ j ∈ R, c j • S.uStar j‖ ^ 2 := by
    rw [norm_sub_orthProj_sq_add R S.uStar.orthonormal a₁ c]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ R) ↦ sq_nonneg (⟪a₁, S.uStar j⟫ - c j)]
  have hsq_approx : ‖a₁ - ∑ j ∈ R, c j • S.uStar j‖ ^ 2 ≤
      (1024 / 441 : ℝ) * (spectralNorm H ^ 2 / S.lamStar ⟨k, hk⟩ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) happrox 2).trans_eq (by ring)
  have hpyth := norm_sub_orthProj_sq R S.uStar.orthonormal a₁
  rw [ha₁_norm, one_pow] at hpyth
  have hsplit : R = insert (⟨k, hk⟩ : Fin d)
      (Finset.univ.filter (fun j : Fin d ↦ k < j.1)) := by
    ext j
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d ↦ k < j.1) := by simp
  have hsum_R : ∑ j ∈ R, ⟪a₁, S.uStar j⟫ ^ 2 =
      ⟪a₁, S.uStar ⟨k, hk⟩⟫ ^ 2 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), ⟪a₁, S.uStar j⟫ ^ 2 := by
    rw [hsplit, Finset.sum_insert hnotmem]
  linarith

/-- Lower bound on `⟪a₁, S.uStar ⟨k, hk⟩⟫²` with constant `12 / 5 = 2.4` under the spectral-norm
condition `spectralNorm (M - idealDeflation S k) ≤ (1/8) * λ_k*`. -/
theorem inner_sq_uStar_ge_of_spectralNorm_le {d : ℕ} (S : SpectrumSetup d) {k : ℕ}
    (hk : k < d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {a₁ : EuclideanSpace ℝ (Fin d)}
    (ha₁ : M.toEuclideanLin a₁ = sortedEigenvalue hM ⟨0, Nat.zero_lt_of_lt hk⟩ • a₁)
    (ha₁_norm : ‖a₁‖ = 1)
    (hH : spectralNorm (M - idealDeflation S k) ≤ (1 / 8 : ℝ) * S.lamStar ⟨k, hk⟩) :
    1 - (12 / 5 : ℝ) *
          (spectralNorm (M - idealDeflation S k) ^ 2 / S.lamStar ⟨k, hk⟩ ^ 2) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), ⟪a₁, S.uStar j⟫ ^ 2 ≤
      ⟪a₁, S.uStar ⟨k, hk⟩⟫ ^ 2 := by
  have hsharp := inner_sq_uStar_ge_sharp_of_spectralNorm_le S hk hM ha₁ ha₁_norm hH
  have hquot_nonneg :
      0 ≤ spectralNorm (M - idealDeflation S k) ^ 2 / S.lamStar ⟨k, hk⟩ ^ 2 := by positivity
  linarith

/-- Lower bound on `⟪a₁, S.uStar ⟨k, hk⟩⟫²` with constant `12 / 5 = 2.4` under the Frobenius-norm
condition `frobNorm (M - idealDeflation S k) ≤ (1/8) * λ_k*`. -/
theorem inner_sq_uStar_ge_of_frobNorm_le {d : ℕ} (S : SpectrumSetup d) {k : ℕ}
    (hk : k < d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {a₁ : EuclideanSpace ℝ (Fin d)}
    (ha₁ : M.toEuclideanLin a₁ = sortedEigenvalue hM ⟨0, Nat.zero_lt_of_lt hk⟩ • a₁)
    (ha₁_norm : ‖a₁‖ = 1)
    (hfrob : frobNorm (M - idealDeflation S k) ≤ (1 / 8 : ℝ) * S.lamStar ⟨k, hk⟩) :
    1 - (12 / 5 : ℝ) *
          (frobNorm (M - idealDeflation S k) ^ 2 / S.lamStar ⟨k, hk⟩ ^ 2) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), ⟪a₁, S.uStar j⟫ ^ 2 ≤
      ⟪a₁, S.uStar ⟨k, hk⟩⟫ ^ 2 := by
  let H := M - idealDeflation S k
  have h1 := inner_sq_uStar_ge_of_spectralNorm_le S hk hM ha₁ ha₁_norm
    ((spectralNorm_le_frobNorm H).trans hfrob)
  have hdiv : spectralNorm H ^ 2 / S.lamStar ⟨k, hk⟩ ^ 2 ≤
      frobNorm H ^ 2 / S.lamStar ⟨k, hk⟩ ^ 2 :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (spectralNorm_nonneg H) (spectralNorm_le_frobNorm H) 2) (sq_nonneg _)
  linarith

/-- Squared-distance upper bound `‖a₁ - u_k*‖² ≤ (24/5) (‖H‖₂² / λ_k*²) + 2 ∑_{j > k} ⟪a₁, u_j*⟫²`
for any sign-aligned (`0 ≤ ⟪a₁, u_k*⟫`) unit top eigenvector `a₁` of `M` when
`spectralNorm (M - idealDeflation S k) ≤ (1/8) * λ_k*`. -/
theorem norm_sub_uStar_sq_le_of_spectralNorm_le {d : ℕ} (S : SpectrumSetup d) {k : ℕ}
    (hk : k < d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {a₁ : EuclideanSpace ℝ (Fin d)}
    (ha₁ : M.toEuclideanLin a₁ = sortedEigenvalue hM ⟨0, Nat.zero_lt_of_lt hk⟩ • a₁)
    (ha₁_norm : ‖a₁‖ = 1) (halign : 0 ≤ ⟪a₁, S.uStar ⟨k, hk⟩⟫)
    (hH : spectralNorm (M - idealDeflation S k) ≤ (1 / 8 : ℝ) * S.lamStar ⟨k, hk⟩) :
    ‖a₁ - S.uStar ⟨k, hk⟩‖ ^ 2 ≤
      (24 / 5 : ℝ) * (spectralNorm (M - idealDeflation S k) ^ 2 / S.lamStar ⟨k, hk⟩ ^ 2) +
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), ⟪a₁, S.uStar j⟫ ^ 2 := by
  have hdist := (norm_sub_sq_le_two_mul_one_sub_inner_sq ha₁_norm
    (S.uStar.orthonormal.1 ⟨k, hk⟩) halign).2
  have hlb := inner_sq_uStar_ge_of_spectralNorm_le S hk hM ha₁ ha₁_norm hH
  linarith

/-- Refined squared-distance upper bound with tail factor `98 / 97` for any sign-aligned
(`0 ≤ ⟪a₁, u_k*⟫`) unit top eigenvector `a₁` of `M` when
`spectralNorm (M - idealDeflation S k) ≤ (1/8) * S.eigengap ⟨k, hk⟩`. -/
theorem norm_sub_uStar_sq_le_of_spectralNorm_le_eigengap {d : ℕ} (S : SpectrumSetup d) {k : ℕ}
    (hk : k < d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {a₁ : EuclideanSpace ℝ (Fin d)}
    (ha₁ : M.toEuclideanLin a₁ = sortedEigenvalue hM ⟨0, Nat.zero_lt_of_lt hk⟩ • a₁)
    (ha₁_norm : ‖a₁‖ = 1) (halign : 0 ≤ ⟪a₁, S.uStar ⟨k, hk⟩⟫)
    (hH : spectralNorm (M - idealDeflation S k) ≤ (1 / 8 : ℝ) * S.eigengap ⟨k, hk⟩) :
    ‖a₁ - S.uStar ⟨k, hk⟩‖ ^ 2 ≤
      (24 / 5 : ℝ) * (spectralNorm (M - idealDeflation S k) ^ 2 / S.lamStar ⟨k, hk⟩ ^ 2) +
        (98 / 97 : ℝ) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), ⟪a₁, S.uStar j⟫ ^ 2 := by
  have hd : 0 < d := Nat.zero_lt_of_lt hk
  let i₀ : Fin d := ⟨0, hd⟩
  let u_k := S.uStar ⟨k, hk⟩
  let lam_k := S.lamStar ⟨k, hk⟩
  let gap_k := S.eigengap ⟨k, hk⟩
  let H := M - idealDeflation S k
  let b := sortedEigenvectorBasis hM
  let σ := sortedEigenvalue hM
  have huStar_norm : ‖u_k‖ = 1 := S.uStar.orthonormal.1 ⟨k, hk⟩
  have hgap_pos : 0 < gap_k := S.eigengap_pos ⟨k, hk⟩
  have hH_comm : spectralNorm (idealDeflation S k - M) = spectralNorm H :=
    spectralNorm_sub_comm _ _
  have hsep : ∀ j : Fin d, j ≠ i₀ →
      σ j ≤ lam_k - (7 / 8 : ℝ) * gap_k ∧ (7 / 8 : ℝ) * gap_k ≤ |lam_k - σ j| := by
    intro j hj
    have h1 := eigengap_le_lamStar_sub_sortedEigenvalue_idealDeflation S hk hj
    have h2 := abs_sortedEigenvalue_sub_le_spectralNorm hM (isHermitian_idealDeflation S k) j
    rw [hH_comm] at h2
    have hle : σ j ≤ lam_k - (7 / 8 : ℝ) * gap_k := by linarith [(abs_le.mp h2).1]
    exact ⟨hle, by rw [abs_of_nonneg (by linarith)]; linarith⟩
  have hσ0_lb : lam_k - (1 / 8 : ℝ) * gap_k ≤ σ i₀ := by
    have h0 := abs_sortedEigenvalue_sub_le_spectralNorm hM (isHermitian_idealDeflation S k) i₀
    rw [sortedEigenvalue_idealDeflation_zero S hk, hH_comm] at h0
    linarith [(abs_le.mp h0).2]
  have ha₁_collinear : ⟪a₁, u_k⟫ ^ 2 = ⟪u_k, b i₀⟫ ^ 2 := by
    have horth : ∀ j : Fin d, j ≠ i₀ → ⟪b j, a₁⟫ = 0 := fun j hj ↦ by
      have hrel := mul_inner_eigenvector_eq_inner_perturbation hM (add_zero M).symm
        ha₁ (toEuclideanLin_sortedEigenvectorBasis hM j)
      simp only [map_zero, LinearMap.zero_apply, inner_zero_right] at hrel
      rw [real_inner_comm]
      exact (mul_eq_zero.mp hrel).resolve_left (by linarith [(hsep j hj).1])
    have hrepr := b.sum_repr a₁
    simp_rw [b.repr_apply_apply] at hrepr
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [horth j hj, zero_smul])
      (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)] at hrepr
    have hc_norm : |⟪b i₀, a₁⟫| = 1 := by
      have hn := congrArg norm hrepr
      rwa [ha₁_norm, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i₀, mul_one] at hn
    calc ⟪a₁, u_k⟫ ^ 2
        = ⟪⟪b i₀, a₁⟫ • b i₀, u_k⟫ ^ 2 := by rw [hrepr]
      _ = ⟪b i₀, a₁⟫ ^ 2 * ⟪u_k, b i₀⟫ ^ 2 := by
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (b i₀) u_k, mul_pow]
      _ = ⟪u_k, b i₀⟫ ^ 2 := by rw [← sq_abs ⟪b i₀, a₁⟫, hc_norm, one_pow, one_mul]
  have ha1Star : (idealDeflation S k).toEuclideanLin u_k = lam_k • u_k := by
    simp only [u_k, lam_k, toEuclideanLin_idealDeflation_uStar, le_rfl, ↓reduceIte]
  have hdk_le : Real.sqrt (1 - ⟪u_k, b i₀⟫ ^ 2) ≤ 1 / 7 := by
    refine (davis_kahan_sinTheta_top hM (add_sub_cancel (idealDeflation S k) M).symm
      ha1Star huStar_norm b σ (toEuclideanLin_sortedEigenvectorBasis hM) i₀
      (by positivity : 0 < (7 / 8 : ℝ) * gap_k) (fun j hj ↦ (hsep j hj).2)).trans ?_
    calc spectralNorm H / ((7 / 8 : ℝ) * gap_k)
        ≤ ((1 / 8 : ℝ) * gap_k) / ((7 / 8 : ℝ) * gap_k) :=
          div_le_div_of_nonneg_right hH (by positivity)
      _ = 1 / 7 := by field_simp [hgap_pos.ne']
  have hcs : |⟪a₁, u_k⟫| ≤ 1 := by
    simpa [ha₁_norm, huStar_norm] using abs_real_inner_le_norm a₁ u_k
  have h1_sub_nonneg : 0 ≤ 1 - ⟪u_k, b i₀⟫ ^ 2 := by
    rw [← ha₁_collinear, ← sq_abs]; nlinarith [abs_nonneg ⟪a₁, u_k⟫]
  have hsin_sq : 1 - ⟪a₁, u_k⟫ ^ 2 ≤ 1 / 49 := by
    rw [ha₁_collinear, ← Real.sq_sqrt h1_sub_nonneg]
    linarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) hdk_le 2,
      show (1 / 7 : ℝ) ^ 2 = 1 / 49 by norm_num]
  have hinner_ge : (48 / 49 : ℝ) ≤ ⟪a₁, u_k⟫ := by
    have : ⟪a₁, u_k⟫ ≤ 1 := (le_abs_self _).trans hcs
    nlinarith
  have hfactor : 2 / (1 + ⟪a₁, u_k⟫) ≤ 98 / 97 := by
    calc 2 / (1 + ⟪a₁, u_k⟫)
        ≤ 2 / (1 + (48 / 49 : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 98 / 97 := by norm_num
  have hH_lam : spectralNorm H ≤ (1 / 8 : ℝ) * lam_k :=
    hH.trans (mul_le_mul_of_nonneg_left (S.eigengap_le_lamStar ⟨k, hk⟩) (by norm_num))
  have hlb := inner_sq_uStar_ge_of_spectralNorm_le S hk hM ha₁ ha₁_norm hH_lam
  have hdist := (norm_sub_sq_le_two_mul_one_sub_inner_sq ha₁_norm huStar_norm halign).1
  have h1_sub_a1 : 0 ≤ 1 - ⟪a₁, u_k⟫ ^ 2 := by rw [ha₁_collinear]; exact h1_sub_nonneg
  have hquot_nonneg : 0 ≤ spectralNorm H ^ 2 / lam_k ^ 2 := by positivity
  rw [hdist]
  calc (2 / (1 + ⟪a₁, u_k⟫)) * (1 - ⟪a₁, u_k⟫ ^ 2)
      ≤ (98 / 97 : ℝ) * (1 - ⟪a₁, u_k⟫ ^ 2) :=
        mul_le_mul_of_nonneg_right hfactor h1_sub_a1
    _ ≤ (98 / 97 : ℝ) * ((12 / 5 : ℝ) * (spectralNorm H ^ 2 / lam_k ^ 2) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), ⟪a₁, S.uStar j⟫ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    _ ≤ (24 / 5 : ℝ) * (spectralNorm H ^ 2 / lam_k ^ 2) +
          (98 / 97 : ℝ) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), ⟪a₁, S.uStar j⟫ ^ 2 := by
        linarith

end Papers.arxiv_2310_04283
