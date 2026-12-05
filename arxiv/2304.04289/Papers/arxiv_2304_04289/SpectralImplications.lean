module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Ottolini, Stefan Steinerberger,
   "Concentration of hitting times in Erdős‐Rényi graphs", arXiv:2304.04289 (v2),
   https://arxiv.org/abs/2304.04289v2, DOI: https://doi.org/10.1002/jgt.23119. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Papers.arxiv_2304_04289.MainTheorem

import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Spectral Identities, Commute-Time Bounds, and Quasi-Stationary Eigenvalues

This module formalizes all deterministic spectral identities, classical spectral hitting-time and
commute-time inequalities, and quasi-stationary Perron–Frobenius eigenvalue bounds from Section 1.3
of Ottolini and Steinerberger (`arXiv:2304.04289v2`) under standard Lean axioms:

1. **Normalized-Laplacian spectral identities and classical bounds**:
   - Exact spectral expansion of the stationary-averaged hitting time `H_{π v}` in terms of the
     nonzero eigenvalues and orthonormal eigenvectors of `G.normLapMatrix`
     (`measureHittingTime_srwStationaryDist_eq_sum_eigenvalues`).
   - Deterministic Löwe–Torres lower bound `2 |E| / deg(v) - 2 ≤ H_{π v}`
     (`two_mul_edges_div_degree_sub_two_le_stationaryHittingTime`).
   - Exact spectral commute-time expansion (`graphCommuteTime_eq_sum_eigenvalues`), normalized
     Laplacian spectral gap (`normLapSpectralGap`), and Lovász's two-sided commute-time bounds
     (`lovasz_commuteTime_lower_bound`, `lovasz_commuteTime_upper_bound_of_le_eigenvalues`,
     `lovasz_commuteTime_upper_bound`).
2. **Quasi-stationary distributions and uniform `G(Fin n, p)` eigenvalue bounds**:
   - Principal sub-stochastic transition matrix `deletedTransitionMatrix G v` and the
     quasi-stationary distribution predicate `IsQuasiStationaryAt G v π_tilde lam`.
   - Exact identity `H_{π_tilde, v} = 1 / (1 - lam)` and `lam = 1 - H_{π_tilde, v}⁻¹` with
     `0 ≤ lam < 1` and `1 ≤ H_{π_tilde, v}`
     (`measureHittingTime_eq_one_div_of_isQuasiStationaryAt`),
     Perron–Frobenius existence (`exists_isQuasiStationaryAt_of_isIrreducible`), and a concrete
     `K₃` benchmark (`isQuasiStationaryAt_top_fin_three_benchmark`).
   - Irreducibility of `deletedTransitionMatrix G v` on well-concentrated graphs
     (`IsWellConcentratedAt.isIrreducible_deletedTransitionMatrix`) and high-probability uniform
     two-sided bounds on the quasi-stationary eigenvalue `λ_v` in `G(Fin n, p)`
     (`tendsto_binomialRandom_quasiStationary_eigenvalue_bounds`).

## Main declarations

* `measureHittingTime_srwStationaryDist_eq_sum_eigenvalues`: spectral formula for `H_{π v}`.
* `two_mul_edges_div_degree_sub_two_le_stationaryHittingTime`: Löwe–Torres deterministic bound.
* `graphCommuteTime_eq_sum_eigenvalues`: spectral formula for `graphCommuteTime G w v`.
* `normLapSpectralGap`, `normLapSpectralGap_def`, `normLapSpectralGap_pos`,
  `normLapSpectralGap_le_eigenvalues`: normalized Laplacian spectral gap `1 - λ₂`.
* `lovasz_commuteTime_lower_bound`, `lovasz_commuteTime_upper_bound_of_le_eigenvalues`,
  `lovasz_commuteTime_upper_bound`: Lovász's two-sided commute-time inequalities.
* `deletedTransitionMatrix`, `deletedTransitionMatrix_def`, `deletedTransitionMatrix_apply`,
  `IsQuasiStationaryAt`, `isQuasiStationaryAt_iff`.
* `measureHittingTime_eq_one_div_of_isQuasiStationaryAt`,
  `exists_isQuasiStationaryAt_of_isIrreducible`,
  `isQuasiStationaryAt_top_fin_three_benchmark`.
* `IsWellConcentratedAt.isIrreducible_deletedTransitionMatrix`,
  `tendsto_binomialRandom_quasiStationary_eigenvalue_bounds`.

## Source correspondence

`main.tex` (`arXiv:2304.04289v2`), Section 1.3:
* Line 115 (Löwe–Torres lower bound): `two_mul_edges_div_degree_sub_two_le_stationaryHittingTime`.
* Lines 131–132 (Lovász two-sided commute-time inequality): `graphCommuteTime_eq_sum_eigenvalues`,
  `normLapSpectralGap`, `lovasz_commuteTime_lower_bound`, `lovasz_commuteTime_upper_bound`.
* Line 133 (spectral formula for `H_{π v}`):
  `measureHittingTime_srwStationaryDist_eq_sum_eigenvalues`.
* Lines 135–140 (quasi-stationary distribution, `H_{π̃_v, v} = 1 / (1 - λ_v)`, and uniform w.h.p.
  bounds on `λ_v`): `deletedTransitionMatrix`, `IsQuasiStationaryAt`,
  `measureHittingTime_eq_one_div_of_isQuasiStationaryAt`,
  `exists_isQuasiStationaryAt_of_isIrreducible`,
  `tendsto_binomialRandom_quasiStationary_eigenvalue_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04289

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal Matrix ProbabilityTheory

/-! ### 1. Normalized-Laplacian Spectral Identities, Löwe–Torres, and Lovász Bounds -/

section SpectralIdentities

private lemma normLapMatrix_eigenvalues_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : V) :
    0 ≤ G.isHermitian_normLapMatrix.eigenvalues k := by
  have heq := G.isHermitian_normLapMatrix.eigenvalues_eq k
  simp only [RCLike.re_to_real, star_trivial] at heq
  rw [heq, G.dotProduct_normLapMatrix_mulVec_eq_half_sum]
  positivity

private lemma dotProduct_eigenvectorBasis_self {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) :
    dotProduct ⇑(hA.eigenvectorBasis k) ⇑(hA.eigenvectorBasis k) = 1 := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU : star U * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)
  have hkk := congrArg (fun M : Matrix V V ℝ ↦ M k k) hU
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq] at hkk
  simpa [dotProduct, U, Matrix.IsHermitian.eigenvectorUnitary_apply] using hkk

private lemma sum_eigenvectorBasis_mul_eigenvectorBasis {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (k j : V) :
    ∑ u : V, (hA.eigenvectorBasis k).ofLp u * (hA.eigenvectorBasis j).ofLp u =
      if k = j then 1 else 0 := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hkj := congrArg (fun M : Matrix V V ℝ ↦ M k j) hU
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at hkj
  simpa [U, Matrix.IsHermitian.eigenvectorUnitary_apply] using hkj

private lemma sum_eigenvectorBasis_apply_mul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (w v : V) :
    ∑ k : V, (hA.eigenvectorBasis k).ofLp w * (hA.eigenvectorBasis k).ofLp v =
      if w = v then 1 else 0 := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hwv := congrArg (fun M : Matrix V V ℝ ↦ M w v) hU
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at hwv
  simpa [U, Matrix.IsHermitian.eigenvectorUnitary_apply] using hwv

private lemma expand_in_eigenvectorBasis {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) (w : V) :
    x w = ∑ k : V, (hA.eigenvectorBasis k).ofLp w *
      ∑ u : V, (hA.eigenvectorBasis k).ofLp u * x u := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hx : ((U * star U) *ᵥ x) w = x w := by rw [hU, Matrix.one_mulVec]
  rw [← hx, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.star_apply, star_trivial, U,
    Matrix.IsHermitian.eigenvectorUnitary_apply]

private lemma normLapMatrix_eigenvalues_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : V) :
    G.isHermitian_normLapMatrix.eigenvalues k ≤ 2 := by
  have heq := G.isHermitian_normLapMatrix.eigenvalues_eq k
  simp only [RCLike.re_to_real, star_trivial] at heq
  rw [heq]
  exact (G.dotProduct_normLapMatrix_mulVec_le_two_mul _).trans_eq
    (by rw [dotProduct_eigenvectorBasis_self, mul_one])

private lemma sum_eigenvalues_mul_sq_eigenvectorBasis {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    ∑ k : V, G.isHermitian_normLapMatrix.eigenvalues k *
        ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp v) ^ 2 = 1 := by
  have hdeg : 0 < G.degree v := hG.preconnected.degree_pos_of_nontrivial v
  have hdiag := G.isHermitian_normLapMatrix.apply_eq_sum_eigenvalues v v
  rw [G.normLapMatrix_apply_self_of_degree_pos hdeg] at hdiag
  rw [hdiag]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply]
  ring

private lemma two_mul_edgeSet_ncard_pos_of_connected {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (0 : ℝ) < 2 * (G.edgeSet.ncard : ℝ) := by
  have h1 : (1 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast one_le_ncard_edgeSet_of_connected hG
  linarith

private lemma zero_eigenvector_normLapMatrix_formula {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k₀ : V}
    (hk₀ : G.isHermitian_normLapMatrix.eigenvalues k₀ = 0) :
    ∃ c₀ : ℝ, c₀ ^ 2 = 1 ∧ ∀ u : V,
      (G.isHermitian_normLapMatrix.eigenvectorBasis k₀).ofLp u =
        c₀ * (Real.sqrt (G.degree u : ℝ) / Real.sqrt (2 * (G.edgeSet.ncard : ℝ))) := by
  let hH := G.isHermitian_normLapMatrix
  have h2E_pos : (0 : ℝ) < 2 * (G.edgeSet.ncard : ℝ) := two_mul_edgeSet_ncard_pos_of_connected hG
  have hmul0 : G.normLapMatrix *ᵥ ⇑(hH.eigenvectorBasis k₀) = 0 := by
    rw [hH.mulVec_eigenvectorBasis k₀, hk₀, zero_smul]
  have hedge_const := (G.normLapMatrix_mulVec_eq_zero_iff _).mp hmul0
  have hwalk : ∀ {a b : V} (p : G.Walk a b),
      (hH.eigenvectorBasis k₀).ofLp a / Real.sqrt (G.degree a : ℝ) =
        (hH.eigenvectorBasis k₀).ofLp b / Real.sqrt (G.degree b : ℝ) := by
    intro a b p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hedge_const _ _ hadj).trans ih
  obtain ⟨u₀⟩ : Nonempty V := inferInstance
  let c₀ : ℝ := ((hH.eigenvectorBasis k₀).ofLp u₀ / Real.sqrt (G.degree u₀ : ℝ)) *
    Real.sqrt (2 * (G.edgeSet.ncard : ℝ))
  have hform : ∀ u : V, (hH.eigenvectorBasis k₀).ofLp u =
      c₀ * (Real.sqrt (G.degree u : ℝ) / Real.sqrt (2 * (G.edgeSet.ncard : ℝ))) := fun u ↦ by
    have hdu : Real.sqrt (G.degree u : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.preconnected.degree_pos_of_nontrivial u))).ne'
    have h2E_rt : Real.sqrt (2 * (G.edgeSet.ncard : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2E_pos).ne'
    obtain ⟨p⟩ := hG u u₀
    have hdiv := (div_eq_iff hdu).mp (hwalk p)
    dsimp only [c₀]
    rw [hdiv]; field_simp [h2E_rt]
  have hφ₀_norm : ∑ u : V,
      (Real.sqrt (G.degree u : ℝ) / Real.sqrt (2 * (G.edgeSet.ncard : ℝ))) ^ 2 = 1 := by
    have hsq : ∀ u : V,
        (Real.sqrt (G.degree u : ℝ) / Real.sqrt (2 * (G.edgeSet.ncard : ℝ))) ^ 2 =
          srwStationaryDist G u := fun u ↦ by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt h2E_pos.le,
        srwStationaryDist_def, G.ncard_neighborSet u]
    simp_rw [hsq]; exact sum_srwStationaryDist (one_le_ncard_edgeSet_of_connected hG)
  have hunit : ∑ u : V, ((hH.eigenvectorBasis k₀).ofLp u) ^ 2 = 1 := by
    simpa [sq] using sum_eigenvectorBasis_mul_eigenvectorBasis hH k₀ k₀
  refine ⟨c₀, ?_, hform⟩
  have hcalc : ∑ u : V, ((hH.eigenvectorBasis k₀).ofLp u) ^ 2 = c₀ ^ 2 := by
    simp_rw [hform, mul_pow, ← Finset.mul_sum, hφ₀_norm, mul_one]
  linarith

private lemma exists_unique_zero_eigenvalue_normLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃! k₀ : V, G.isHermitian_normLapMatrix.eigenvalues k₀ = 0 := by
  let hH := G.isHermitian_normLapMatrix
  have h2E_pos : (0 : ℝ) < 2 * (G.edgeSet.ncard : ℝ) := two_mul_edgeSet_ncard_pos_of_connected hG
  let φ₀ : V → ℝ := fun u ↦
    Real.sqrt (G.degree u : ℝ) / Real.sqrt (2 * (G.edgeSet.ncard : ℝ))
  have hφ₀_sq : ∀ u : V, (φ₀ u) ^ 2 = srwStationaryDist G u := fun u ↦ by
    dsimp only [φ₀]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt h2E_pos.le,
      srwStationaryDist_def, G.ncard_neighborSet u]
  have hφ₀_norm : ∑ u : V, (φ₀ u) ^ 2 = 1 := by
    simp_rw [hφ₀_sq]; exact sum_srwStationaryDist (one_le_ncard_edgeSet_of_connected hG)
  have hker_φ₀ : G.normLapMatrix *ᵥ φ₀ = 0 := by
    have hsmul : φ₀ = (Real.sqrt (2 * (G.edgeSet.ncard : ℝ)))⁻¹ •
        fun u : V ↦ Real.sqrt (G.degree u : ℝ) := by
      ext u; simp [φ₀, div_eq_mul_inv, mul_comm]
    rw [hsmul, Matrix.mulVec_smul, G.normLapMatrix_mulVec_sqrtDeg_eq_zero, smul_zero]
  have horth : ∀ k : V, hH.eigenvalues k ≠ 0 →
      ∑ u : V, (hH.eigenvectorBasis k).ofLp u * φ₀ u = 0 := fun k hk ↦ by
    have h1 : dotProduct (G.normLapMatrix *ᵥ ⇑(hH.eigenvectorBasis k)) φ₀ =
        dotProduct ⇑(hH.eigenvectorBasis k) (G.normLapMatrix *ᵥ φ₀) := by
      rw [dotProduct_comm, G.isSymm_normLapMatrix.dotProduct_mulVec_comm]
    rw [hH.mulVec_eigenvectorBasis k, hker_φ₀, dotProduct_zero, smul_dotProduct,
      smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hk
  have hexists : ∃ k₀ : V, hH.eigenvalues k₀ = 0 := by
    by_contra! hne
    obtain ⟨u₀⟩ : Nonempty V := inferInstance
    have hexp := expand_in_eigenvectorBasis hH φ₀ u₀
    have hzero_rhs : (∑ k : V, (hH.eigenvectorBasis k).ofLp u₀ *
        ∑ u : V, (hH.eigenvectorBasis k).ofLp u * φ₀ u) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [horth k (hne k), mul_zero]
    rw [hzero_rhs] at hexp
    have hpos_φ₀ : 0 < φ₀ u₀ :=
      div_pos
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.preconnected.degree_pos_of_nontrivial u₀)))
        (Real.sqrt_pos.mpr h2E_pos)
    linarith
  obtain ⟨k₀, hk₀⟩ := hexists
  refine ⟨k₀, hk₀, fun k₁ hk₁ ↦ ?_⟩
  by_contra hk_ne
  obtain ⟨c₀, hc₀, hf₀⟩ := zero_eigenvector_normLapMatrix_formula hG hk₀
  obtain ⟨c₁, hc₁, hf₁⟩ := zero_eigenvector_normLapMatrix_formula hG hk₁
  have h0 := sum_eigenvectorBasis_mul_eigenvectorBasis hH k₁ k₀
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne)] at h0
  have hprod : ∑ u : V, (hH.eigenvectorBasis k₁).ofLp u * (hH.eigenvectorBasis k₀).ofLp u =
      c₁ * c₀ := by
    calc ∑ u : V, (hH.eigenvectorBasis k₁).ofLp u * (hH.eigenvectorBasis k₀).ofLp u
        = ∑ u : V, (c₁ * c₀) * (φ₀ u) ^ 2 :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hf₁ u, hf₀ u]; dsimp only [φ₀]; ring
      _ = c₁ * c₀ := by rw [← Finset.mul_sum, hφ₀_norm, mul_one]
  rw [hprod] at h0
  nlinarith [mul_pow c₁ c₀ 2]

private lemma normLapMatrix_mulVec_sqrtDeg_mul_hittingTime {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    G.normLapMatrix *ᵥ (fun u : V ↦ Real.sqrt (G.degree u : ℝ) * srwHittingTime G u v) =
      fun u : V ↦ Real.sqrt (G.degree u : ℝ) -
        if u = v then 2 * (G.edgeSet.ncard : ℝ) / Real.sqrt (G.degree v : ℝ) else 0 := by
  have hdeg : ∀ u : V, 0 < G.degree u := fun u ↦ hG.preconnected.degree_pos_of_nontrivial u
  let ψ : V → ℝ := fun u ↦ Real.sqrt (G.degree u : ℝ) * srwHittingTime G u v
  ext u
  have hrow : (G.normLapMatrix *ᵥ ψ) u =
      Real.sqrt (G.degree u : ℝ) *
        (srwHittingTime G u v - ∑ x : V, srwTransitionMatrix G u x * srwHittingTime G x v) := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      G.normLapMatrix_apply_self_of_degree_pos (hdeg u), one_mul]
    have hsum_er : ∑ x ∈ Finset.univ.erase u, G.normLapMatrix u x * ψ x =
        ∑ x ∈ Finset.univ.erase u,
          (-Real.sqrt (G.degree u : ℝ) * (srwTransitionMatrix G u x * srwHittingTime G x v)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hux : u ≠ x := (Finset.ne_of_mem_erase hx).symm
      by_cases hadj : G.Adj u x
      · have hdu_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
        have hdx_pos : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr (hdeg x)
        have hdu_rt : Real.sqrt (G.degree u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdu_pos).ne'
        have hdx_rt : Real.sqrt (G.degree x : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdx_pos).ne'
        rw [G.normLapMatrix_apply_of_adj_eq_inv_mul hadj, srwTransitionMatrix_of_adj hadj,
          G.ncard_neighborSet u]
        dsimp only [ψ]
        field_simp [hdu_pos.ne', hdu_rt, hdx_rt]
        rw [Real.sq_sqrt hdu_pos.le]; ring
      · rw [G.normLapMatrix_apply_of_ne_not_adj hux hadj, srwTransitionMatrix_of_not_adj hadj]
        ring
    have hsum_full : ∑ x : V, srwTransitionMatrix G u x * srwHittingTime G x v =
        ∑ x ∈ Finset.univ.erase u, srwTransitionMatrix G u x * srwHittingTime G x v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), srwTransitionMatrix_self,
        zero_mul, zero_add]
    rw [hsum_er, hsum_full, mul_sub, Finset.mul_sum]
    dsimp only [ψ]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hrow]
  by_cases huv : u = v
  · subst huv
    have hdv_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
    have hdv_rt : Real.sqrt (G.degree u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv_pos).ne'
    have havg : ∑ x : V, srwTransitionMatrix G u x * srwHittingTime G x u =
        2 * (G.edgeSet.ncard : ℝ) / (G.degree u : ℝ) - 1 := by
      rw [← G.ncard_neighborSet u, ← measureHittingTime_neighborUniformDist hG u,
        measureHittingTime_def]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [neighborUniformDist_eq_srwTransitionMatrix]
    rw [srwHittingTime_self, havg, ite_eq_left rfl]
    field_simp [hdv_pos.ne', hdv_rt]
    rw [Real.sq_sqrt hdv_pos.le]; ring
  · rw [srwHittingTime_eq_one_add_sum_mul hG huv, ite_eq_right huv]
    ring

private lemma srwHittingTime_eq_stationary_sub_sum_eigenvalues {V : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (w v : V) :
    srwHittingTime G w v =
      measureHittingTime G (srwStationaryDist G) v -
        2 * (G.edgeSet.ncard : ℝ) *
          ∑ k ∈ Finset.univ.filter (fun k : V ↦ G.isHermitian_normLapMatrix.eigenvalues k ≠ 0),
            ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp w /
                Real.sqrt ((G.neighborSet w).ncard : ℝ)) *
              ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp v /
                Real.sqrt ((G.neighborSet v).ncard : ℝ)) /
              G.isHermitian_normLapMatrix.eigenvalues k := by
  let hH := G.isHermitian_normLapMatrix
  have hdeg : ∀ u : V, 0 < G.degree u := fun u ↦ hG.preconnected.degree_pos_of_nontrivial u
  have h2E_pos : (0 : ℝ) < 2 * (G.edgeSet.ncard : ℝ) := two_mul_edgeSet_ncard_pos_of_connected hG
  obtain ⟨k₀, hk₀, hk₀_uniq⟩ := exists_unique_zero_eigenvalue_normLapMatrix hG
  obtain ⟨c₀, hc₀_sq, hc₀_form⟩ := zero_eigenvector_normLapMatrix_formula hG hk₀
  have hfilter_eq : Finset.univ.filter (fun k : V ↦ hH.eigenvalues k ≠ 0) =
      Finset.univ.erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    exact ⟨fun hk hkk₀ ↦ by subst hkk₀; exact hk hk₀, fun hk h0 ↦ hk (hk₀_uniq k h0)⟩
  let ψ : V → ℝ := fun u ↦ Real.sqrt (G.degree u : ℝ) * srwHittingTime G u v
  have hψ_lap := normLapMatrix_mulVec_sqrtDeg_mul_hittingTime hG v
  have hinner_nonzero : ∀ k : V, hH.eigenvalues k ≠ 0 →
      ∑ u : V, (hH.eigenvectorBasis k).ofLp u * ψ u =
        -(2 * (G.edgeSet.ncard : ℝ) / Real.sqrt (G.degree v : ℝ)) *
          ((hH.eigenvectorBasis k).ofLp v / hH.eigenvalues k) := fun k hk ↦ by
    have hsymm : dotProduct (G.normLapMatrix *ᵥ ⇑(hH.eigenvectorBasis k)) ψ =
        dotProduct ⇑(hH.eigenvectorBasis k) (G.normLapMatrix *ᵥ ψ) := by
      rw [dotProduct_comm, G.isSymm_normLapMatrix.dotProduct_mulVec_comm]
    rw [hH.mulVec_eigenvectorBasis k, smul_dotProduct, smul_eq_mul, hψ_lap] at hsymm
    have horth_deg : ∑ u : V, (hH.eigenvectorBasis k).ofLp u * Real.sqrt (G.degree u : ℝ) = 0 := by
      have h1 : dotProduct (G.normLapMatrix *ᵥ ⇑(hH.eigenvectorBasis k))
          (fun u : V ↦ Real.sqrt (G.degree u : ℝ)) =
          dotProduct ⇑(hH.eigenvectorBasis k)
            (G.normLapMatrix *ᵥ fun u : V ↦ Real.sqrt (G.degree u : ℝ)) := by
        rw [dotProduct_comm, G.isSymm_normLapMatrix.dotProduct_mulVec_comm]
      rw [hH.mulVec_eigenvectorBasis k, G.normLapMatrix_mulVec_sqrtDeg_eq_zero, dotProduct_zero,
        smul_dotProduct, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hk
    have hrhs : dotProduct ⇑(hH.eigenvectorBasis k)
        (fun u : V ↦ Real.sqrt (G.degree u : ℝ) -
          if u = v then 2 * (G.edgeSet.ncard : ℝ) / Real.sqrt (G.degree v : ℝ) else 0) =
        -(2 * (G.edgeSet.ncard : ℝ) / Real.sqrt (G.degree v : ℝ)) *
          (hH.eigenvectorBasis k).ofLp v := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, horth_deg, zero_sub]
      rw [Finset.sum_eq_single v]
      · simp [mul_comm]
      · intro u _ huv; simp [huv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    rw [hrhs] at hsymm
    change hH.eigenvalues k * ∑ u : V, (hH.eigenvectorBasis k).ofLp u * ψ u = _ at hsymm
    have hmul_eq : (∑ u : V, (hH.eigenvectorBasis k).ofLp u * ψ u) * hH.eigenvalues k =
        -(2 * (G.edgeSet.ncard : ℝ) / Real.sqrt (G.degree v : ℝ)) *
          (hH.eigenvectorBasis k).ofLp v := by
      rw [mul_comm]; exact hsymm
    rw [eq_div_of_mul_eq hk hmul_eq]; ring
  have hzero_term : (hH.eigenvectorBasis k₀).ofLp w *
        (∑ u : V, (hH.eigenvectorBasis k₀).ofLp u * ψ u) =
      Real.sqrt (G.degree w : ℝ) * measureHittingTime G (srwStationaryDist G) v := by
    have hE_ne : (G.edgeSet.ncard : ℝ) ≠ 0 := by linarith
    have h2E_rt : Real.sqrt (2 * (G.edgeSet.ncard : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2E_pos).ne'
    have hsum_u : ∑ u : V, (hH.eigenvectorBasis k₀).ofLp u * ψ u =
        c₀ * Real.sqrt (2 * (G.edgeSet.ncard : ℝ)) *
          measureHittingTime G (srwStationaryDist G) v := by
      rw [measureHittingTime_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hc₀_form u, srwStationaryDist_def, G.ncard_neighborSet u]
      dsimp only [ψ]
      have hdu_nn : (0 : ℝ) ≤ G.degree u := Nat.cast_nonneg _
      field_simp [hE_ne, h2E_rt]
      rw [Real.sq_sqrt hdu_nn, Real.sq_sqrt h2E_pos.le]; ring
    rw [hsum_u, hc₀_form w]
    field_simp [h2E_rt]
    linear_combination (Real.sqrt (G.degree w : ℝ) *
      measureHittingTime G (srwStationaryDist G) v) * hc₀_sq
  have hexp := expand_in_eigenvectorBasis hH ψ w
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hzero_term, ← hfilter_eq] at hexp
  have hdw_pos : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr (hdeg w)
  have hdv_pos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (hdeg v)
  have hdw_rt : Real.sqrt (G.degree w : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdw_pos).ne'
  have hdv_rt : Real.sqrt (G.degree v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv_pos).ne'
  have hsum_rw : ∑ x ∈ Finset.univ.filter (fun k : V ↦ hH.eigenvalues k ≠ 0),
        (hH.eigenvectorBasis x).ofLp w * ∑ u : V, (hH.eigenvectorBasis x).ofLp u * ψ u =
      -Real.sqrt (G.degree w : ℝ) * (2 * (G.edgeSet.ncard : ℝ) *
        ∑ k ∈ Finset.univ.filter (fun k : V ↦ hH.eigenvalues k ≠ 0),
          ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ)) *
            ((hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) /
            hH.eigenvalues k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : hH.eigenvalues k ≠ 0 := (Finset.mem_filter.mp hk).2
    rw [hinner_nonzero k hk_ne, G.ncard_neighborSet w, G.ncard_neighborSet v]
    field_simp [hdw_rt, hdv_rt, hk_ne]
  rw [hsum_rw] at hexp
  dsimp only [ψ] at hexp
  exact mul_left_cancel₀ hdw_rt (by linarith)

/-- Exact spectral identity for the stationary-averaged hitting time `H_{π v}` on a connected
finite simple graph in terms of the nonzero eigenvalues and orthonormal eigenvectors of
`G.normLapMatrix`. -/
theorem measureHittingTime_srwStationaryDist_eq_sum_eigenvalues
    {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    measureHittingTime G (srwStationaryDist G) v =
      (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)) *
        ∑ k ∈ Finset.univ.filter (fun k : V ↦ G.isHermitian_normLapMatrix.eigenvalues k ≠ 0),
          ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp v) ^ 2 /
            G.isHermitian_normLapMatrix.eigenvalues k := by
  have hdv_pos : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) :=
    Nat.cast_pos.mpr (ncard_neighborSet_pos_of_connected hG v)
  have hdv_rt : Real.sqrt ((G.neighborSet v).ncard : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv_pos).ne'
  have hvv := srwHittingTime_eq_stationary_sub_sum_eigenvalues hG v v
  rw [srwHittingTime_self] at hvv
  have hsum_eq :
      2 * (G.edgeSet.ncard : ℝ) *
        ∑ k ∈ Finset.univ.filter (fun k : V ↦ G.isHermitian_normLapMatrix.eigenvalues k ≠ 0),
          ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp v /
              Real.sqrt ((G.neighborSet v).ncard : ℝ)) *
            ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp v /
              Real.sqrt ((G.neighborSet v).ncard : ℝ)) /
            G.isHermitian_normLapMatrix.eigenvalues k =
      (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)) *
        ∑ k ∈ Finset.univ.filter (fun k : V ↦ G.isHermitian_normLapMatrix.eigenvalues k ≠ 0),
          ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp v) ^ 2 /
            G.isHermitian_normLapMatrix.eigenvalues k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : G.isHermitian_normLapMatrix.eigenvalues k ≠ 0 := (Finset.mem_filter.mp hk).2
    field_simp [hdv_pos.ne', hdv_rt, hk_ne]
    rw [Real.sq_sqrt hdv_pos.le]
  linarith

/-- Deterministic Löwe–Torres spectral lower bound `2 |E| / deg(v) - 2 ≤ H_{π v}` on any connected
finite simple graph on a nontrivial vertex type. -/
theorem two_mul_edges_div_degree_sub_two_le_stationaryHittingTime
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 2 ≤
      measureHittingTime G (srwStationaryDist G) v := by
  classical
  let hH := G.isHermitian_normLapMatrix
  let S := Finset.univ.filter (fun k : V ↦ hH.eigenvalues k ≠ 0)
  obtain ⟨k₀, hk₀, hk₀_uniq⟩ := exists_unique_zero_eigenvalue_normLapMatrix hG
  obtain ⟨c₀, hc₀_sq, hc₀_form⟩ := zero_eigenvector_normLapMatrix_formula hG hk₀
  have hedge : 1 ≤ G.edgeSet.ncard := one_le_ncard_edgeSet_of_connected hG
  have h2E_pos : (0 : ℝ) < 2 * (G.edgeSet.ncard : ℝ) := by
    have h1 : (1 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast hedge
    linarith
  have hdv_pos : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) :=
    Nat.cast_pos.mpr (ncard_neighborSet_pos_of_connected hG v)
  have hS_eq : S = Finset.univ.erase k₀ := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    exact ⟨fun hk hkk₀ ↦ by subst hkk₀; exact hk hk₀, fun hk h0 ↦ hk (hk₀_uniq k h0)⟩
  have hk₀_sq : ((hH.eigenvectorBasis k₀).ofLp v) ^ 2 = srwStationaryDist G v := by
    rw [hc₀_form v, mul_pow, hc₀_sq, one_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt h2E_pos.le, srwStationaryDist_def, G.ncard_neighborSet v]
  have hsum_sq : ∑ k ∈ S, ((hH.eigenvectorBasis k).ofLp v) ^ 2 =
      1 - srwStationaryDist G v := by
    have htot : ∑ k : V, ((hH.eigenvectorBasis k).ofLp v) ^ 2 = 1 := by
      simpa [sq] using sum_eigenvectorBasis_apply_mul hH v v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀_sq, ← hS_eq] at htot
    linarith
  have hsum_mul : ∑ k ∈ S, hH.eigenvalues k * ((hH.eigenvectorBasis k).ofLp v) ^ 2 = 1 := by
    have htot := sum_eigenvalues_mul_sq_eigenvectorBasis hG v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀, zero_mul, zero_add, ← hS_eq] at htot
    exact htot
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun k ↦ |(hH.eigenvectorBasis k).ofLp v| / Real.sqrt (hH.eigenvalues k))
    (fun k ↦ Real.sqrt (hH.eigenvalues k) * |(hH.eigenvectorBasis k).ofLp v|)
  have hcs_lhs : (∑ k ∈ S,
        (|(hH.eigenvectorBasis k).ofLp v| / Real.sqrt (hH.eigenvalues k)) *
          (Real.sqrt (hH.eigenvalues k) * |(hH.eigenvectorBasis k).ofLp v|)) =
      1 - srwStationaryDist G v := by
    rw [← hsum_sq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < hH.eigenvalues k := lt_of_le_of_ne
      (normLapMatrix_eigenvalues_nonneg G k) ((Finset.mem_filter.mp hk).2).symm
    have hrt : Real.sqrt (hH.eigenvalues k) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    field_simp [hrt]; rw [sq_abs]
  have hcs_r1 : ∑ k ∈ S,
        (|(hH.eigenvectorBasis k).ofLp v| / Real.sqrt (hH.eigenvalues k)) ^ 2 =
      ∑ k ∈ S, ((hH.eigenvectorBasis k).ofLp v) ^ 2 / hH.eigenvalues k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [div_pow, sq_abs, Real.sq_sqrt (normLapMatrix_eigenvalues_nonneg G k)]
  have hcs_r2 : ∑ k ∈ S,
        (Real.sqrt (hH.eigenvalues k) * |(hH.eigenvectorBasis k).ofLp v|) ^ 2 = 1 := by
    rw [← hsum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (normLapMatrix_eigenvalues_nonneg G k), sq_abs]
  rw [hcs_lhs, hcs_r1, hcs_r2, mul_one] at hcs
  have hlower_sum : 1 - 2 * srwStationaryDist G v ≤
      ∑ k ∈ S, ((hH.eigenvectorBasis k).ofLp v) ^ 2 / hH.eigenvalues k := by
    nlinarith [sq_nonneg (srwStationaryDist G v)]
  rw [measureHittingTime_srwStationaryDist_eq_sum_eigenvalues hG v]
  have hmul := mul_le_mul_of_nonneg_left hlower_sum
    (show 0 ≤ 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) by positivity)
  have hcancel : (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)) *
      (1 - 2 * srwStationaryDist G v) =
      2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 2 := by
    rw [srwStationaryDist_def]
    field_simp [hdv_pos.ne', h2E_pos.ne']
  linarith

/-- Exact spectral commute-time expansion on a connected finite simple graph in terms of the
nonzero eigenvalues and orthonormal eigenvectors of `G.normLapMatrix`. -/
theorem graphCommuteTime_eq_sum_eigenvalues
    {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (w v : V) :
    graphCommuteTime G w v =
      2 * (G.edgeSet.ncard : ℝ) *
        ∑ k ∈ Finset.univ.filter (fun k : V ↦ G.isHermitian_normLapMatrix.eigenvalues k ≠ 0),
          ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp w /
              Real.sqrt ((G.neighborSet w).ncard : ℝ) -
            (G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp v /
              Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 /
            G.isHermitian_normLapMatrix.eigenvalues k := by
  have hdw_pos : (0 : ℝ) < ((G.neighborSet w).ncard : ℝ) :=
    Nat.cast_pos.mpr (ncard_neighborSet_pos_of_connected hG w)
  have hdv_pos : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) :=
    Nat.cast_pos.mpr (ncard_neighborSet_pos_of_connected hG v)
  rw [graphCommuteTime_def,
    srwHittingTime_eq_stationary_sub_sum_eigenvalues hG w v,
    srwHittingTime_eq_stationary_sub_sum_eigenvalues hG v w,
    measureHittingTime_srwStationaryDist_eq_sum_eigenvalues hG v,
    measureHittingTime_srwStationaryDist_eq_sum_eigenvalues hG w]
  let S := Finset.univ.filter (fun k : V ↦ G.isHermitian_normLapMatrix.eigenvalues k ≠ 0)
  have hsq_u : ∀ u : V, (0 : ℝ) < ((G.neighborSet u).ncard : ℝ) →
      (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet u).ncard : ℝ)) *
        ∑ k ∈ S, ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp u) ^ 2 /
          G.isHermitian_normLapMatrix.eigenvalues k =
      2 * (G.edgeSet.ncard : ℝ) *
        ∑ k ∈ S, ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp u /
            Real.sqrt ((G.neighborSet u).ncard : ℝ)) ^ 2 /
          G.isHermitian_normLapMatrix.eigenvalues k := fun u hu ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, Real.sq_sqrt hu.le]
    ring
  change (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)) * ∑ k ∈ S, _ -
      2 * (G.edgeSet.ncard : ℝ) * ∑ k ∈ S, _ +
      ((2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet w).ncard : ℝ)) * ∑ k ∈ S, _ -
        2 * (G.edgeSet.ncard : ℝ) * ∑ k ∈ S, _) =
    2 * (G.edgeSet.ncard : ℝ) * ∑ k ∈ S, _
  rw [hsq_u v hdv_pos, hsq_u w hdw_pos]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_nonzero_eigenvector_diff_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {w v : V} (hwv : w ≠ v) :
    ∑ k ∈ Finset.univ.filter (fun k : V ↦ G.isHermitian_normLapMatrix.eigenvalues k ≠ 0),
        ((G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp w /
            Real.sqrt ((G.neighborSet w).ncard : ℝ) -
          (G.isHermitian_normLapMatrix.eigenvectorBasis k).ofLp v /
            Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 =
      ((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹ := by
  let _ : Nontrivial V := ⟨⟨w, v, hwv⟩⟩
  let hH := G.isHermitian_normLapMatrix
  have hdw_pos : (0 : ℝ) < ((G.neighborSet w).ncard : ℝ) :=
    Nat.cast_pos.mpr (ncard_neighborSet_pos_of_connected hG w)
  have hdv_pos : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) :=
    Nat.cast_pos.mpr (ncard_neighborSet_pos_of_connected hG v)
  obtain ⟨k₀, hk₀, hk₀_uniq⟩ := exists_unique_zero_eigenvalue_normLapMatrix hG
  obtain ⟨c₀, _, hc₀_form⟩ := zero_eigenvector_normLapMatrix_formula hG hk₀
  have hfilter_eq : Finset.univ.filter (fun k : V ↦ hH.eigenvalues k ≠ 0) =
      Finset.univ.erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    exact ⟨fun hk hkk₀ ↦ by subst hkk₀; exact hk hk₀, fun hk h0 ↦ hk (hk₀_uniq k h0)⟩
  have hk₀_term : ((hH.eigenvectorBasis k₀).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
      (hH.eigenvectorBasis k₀).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 = 0 := by
    have hdw_rt : Real.sqrt ((G.neighborSet w).ncard : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdw_pos).ne'
    have hdv_rt : Real.sqrt ((G.neighborSet v).ncard : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv_pos).ne'
    rw [hc₀_form w, hc₀_form v, ← G.ncard_neighborSet w, ← G.ncard_neighborSet v]
    field_simp [hdw_rt, hdv_rt]; ring
  have hfull : ∑ k : V,
        ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
          (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 =
      ((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹ := by
    have hww : ∑ k : V, ((hH.eigenvectorBasis k).ofLp w) ^ 2 = 1 := by
      simpa [sq] using sum_eigenvectorBasis_apply_mul hH w w
    have hvv : ∑ k : V, ((hH.eigenvectorBasis k).ofLp v) ^ 2 = 1 := by
      simpa [sq] using sum_eigenvectorBasis_apply_mul hH v v
    have hwv0 : ∑ k : V,
        (hH.eigenvectorBasis k).ofLp w * (hH.eigenvectorBasis k).ofLp v = 0 := by
      have h := sum_eigenvectorBasis_apply_mul hH w v
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hwv)] at h
      exact h
    have hexp_sq : ∀ k : V,
        ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
          (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 =
        ((G.neighborSet w).ncard : ℝ)⁻¹ * ((hH.eigenvectorBasis k).ofLp w) ^ 2 +
          ((G.neighborSet v).ncard : ℝ)⁻¹ * ((hH.eigenvectorBasis k).ofLp v) ^ 2 -
          2 * (Real.sqrt ((G.neighborSet w).ncard : ℝ) *
            Real.sqrt ((G.neighborSet v).ncard : ℝ))⁻¹ *
            ((hH.eigenvectorBasis k).ofLp w * (hH.eigenvectorBasis k).ofLp v) := fun k ↦ by
      have hdw_rt : Real.sqrt ((G.neighborSet w).ncard : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdw_pos).ne'
      have hdv_rt : Real.sqrt ((G.neighborSet v).ncard : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv_pos).ne'
      field_simp [hdw_pos.ne', hdv_pos.ne', hdw_rt, hdv_rt]
      ring_nf; rw [Real.sq_sqrt hdw_pos.le, Real.sq_sqrt hdv_pos.le]; ring
    simp_rw [hexp_sq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hww, hvv, hwv0]
    ring
  rw [hfilter_eq]
  have herase := Finset.add_sum_erase Finset.univ
    (fun k : V ↦ ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
      (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2)
    (Finset.mem_univ k₀)
  rw [hk₀_term, zero_add, hfull] at herase
  exact herase

/-- Normalized Laplacian spectral gap `1 - λ₂` of a finite simple graph `G`, defined as the
infimum of the nonzero eigenvalues of `G.normLapMatrix`. -/
noncomputable def normLapSpectralGap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf (Set.range G.isHermitian_normLapMatrix.eigenvalues \ {0})

/-- Definitional expansion of `normLapSpectralGap`. -/
theorem normLapSpectralGap_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    normLapSpectralGap G = sInf (Set.range G.isHermitian_normLapMatrix.eigenvalues \ {0}) := by
  rfl

/-- Every nonzero eigenvalue of `G.normLapMatrix` is bounded below by `normLapSpectralGap G`. -/
theorem normLapSpectralGap_le_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : V}
    (hk : G.isHermitian_normLapMatrix.eigenvalues k ≠ 0) :
    normLapSpectralGap G ≤ G.isHermitian_normLapMatrix.eigenvalues k := by
  rw [normLapSpectralGap_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨k, rfl⟩, hk⟩
  rintro _ ⟨⟨j, rfl⟩, _⟩
  exact normLapMatrix_eigenvalues_nonneg G j

/-- On any connected finite simple graph on a nontrivial vertex type, the normalized Laplacian
spectral gap `normLapSpectralGap G` is strictly positive. -/
theorem normLapSpectralGap_pos {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    0 < normLapSpectralGap G := by
  let T : Set ℝ := Set.range G.isHermitian_normLapMatrix.eigenvalues \ {0}
  have hfin : T.Finite := (Set.finite_range _).sdiff
  have hne : T.Nonempty := by
    obtain ⟨v⟩ : Nonempty V := inferInstance
    have hsum := sum_eigenvalues_mul_sq_eigenvectorBasis hG v
    by_contra! hemp
    have hall0 : ∀ k : V, G.isHermitian_normLapMatrix.eigenvalues k = 0 := fun k ↦ by
      by_contra hk
      exact Set.notMem_empty (G.isHermitian_normLapMatrix.eigenvalues k)
        (hemp ▸ ⟨⟨k, rfl⟩, hk⟩)
    simp [hall0] at hsum
  have hbdd : BddBelow T :=
    ⟨0, by rintro _ ⟨⟨j, rfl⟩, _⟩; exact normLapMatrix_eigenvalues_nonneg G j⟩
  obtain ⟨⟨k, hk_eq⟩, hk_ne⟩ := hfin.isClosed.csInf_mem hne hbdd
  rw [normLapSpectralGap_def, ← hk_eq]
  exact lt_of_le_of_ne (normLapMatrix_eigenvalues_nonneg G k)
    (fun h ↦ hk_ne (hk_eq.symm.trans h.symm))

/-- Lovász's deterministic lower bound on commute time: for distinct vertices `w ≠ v` in a
connected finite simple graph `G`, `|E| * (deg(v)⁻¹ + deg(w)⁻¹) ≤ graphCommuteTime G w v`. -/
theorem lovasz_commuteTime_lower_bound
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} (hG : G.Connected) {w v : V} (hwv : w ≠ v) :
    (G.edgeSet.ncard : ℝ) *
        (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹) ≤
      graphCommuteTime G w v := by
  classical
  let _ : Nontrivial V := ⟨⟨w, v, hwv⟩⟩
  let hH := G.isHermitian_normLapMatrix
  let S := Finset.univ.filter (fun k : V ↦ hH.eigenvalues k ≠ 0)
  rw [graphCommuteTime_eq_sum_eigenvalues hG w v,
    ← sum_nonzero_eigenvector_diff_sq_eq hG hwv]
  have hterm : ∑ k ∈ S,
        ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
          (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 / 2 ≤
      ∑ k ∈ S,
        ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
          (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 /
          hH.eigenvalues k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : 0 < hH.eigenvalues k := lt_of_le_of_ne
      (normLapMatrix_eigenvalues_nonneg G k) ((Finset.mem_filter.mp hk).2).symm
    exact div_le_div_of_nonneg_left (sq_nonneg _) hk_pos (normLapMatrix_eigenvalues_le_two G k)
  have hmul := mul_le_mul_of_nonneg_left hterm
    (show (0 : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) by positivity)
  have hlhs : 2 * (G.edgeSet.ncard : ℝ) * ∑ k ∈ S,
        ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
          (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 / 2 =
      (G.edgeSet.ncard : ℝ) * ∑ k ∈ S,
        ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
          (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 := by
    rw [← Finset.sum_div]; ring
  linarith

/-- Parametric Lovász upper bound on commute time given any positive lower bound `gap > 0` on the
nonzero eigenvalues of `G.normLapMatrix`. -/
theorem lovasz_commuteTime_upper_bound_of_le_eigenvalues
    {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {gap : ℝ} (hgap_pos : 0 < gap)
    (hgap_le : ∀ k : V, G.isHermitian_normLapMatrix.eigenvalues k ≠ 0 →
      gap ≤ G.isHermitian_normLapMatrix.eigenvalues k)
    (w v : V) :
    graphCommuteTime G w v ≤
      (2 * (G.edgeSet.ncard : ℝ) / gap) *
        (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹) := by
  by_cases hwv : w = v
  · subst hwv
    rw [graphCommuteTime_self]
    positivity
  · let hH := G.isHermitian_normLapMatrix
    let S := Finset.univ.filter (fun k : V ↦ hH.eigenvalues k ≠ 0)
    rw [graphCommuteTime_eq_sum_eigenvalues hG w v,
      ← sum_nonzero_eigenvector_diff_sq_eq hG hwv]
    have hterm : ∑ k ∈ S,
          ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
            (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 /
            hH.eigenvalues k ≤
        ∑ k ∈ S,
          ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
            (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 / gap :=
      Finset.sum_le_sum fun k hk ↦
        div_le_div_of_nonneg_left (sq_nonneg _) hgap_pos (hgap_le k (Finset.mem_filter.mp hk).2)
    have hmul := mul_le_mul_of_nonneg_left hterm
      (show (0 : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) by positivity)
    have hrhs : 2 * (G.edgeSet.ncard : ℝ) * ∑ k ∈ S,
          ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
            (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 / gap =
        (2 * (G.edgeSet.ncard : ℝ) / gap) * ∑ k ∈ S,
          ((hH.eigenvectorBasis k).ofLp w / Real.sqrt ((G.neighborSet w).ncard : ℝ) -
            (hH.eigenvectorBasis k).ofLp v / Real.sqrt ((G.neighborSet v).ncard : ℝ)) ^ 2 := by
      rw [← Finset.sum_div]; ring
    linarith

/-- Lovász's deterministic upper bound on commute time in terms of `normLapSpectralGap G`:
`graphCommuteTime G w v ≤ (2 |E| / normLapSpectralGap G) * (deg(v)⁻¹ + deg(w)⁻¹)`. -/
theorem lovasz_commuteTime_upper_bound
    {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (w v : V) :
    graphCommuteTime G w v ≤
      (2 * (G.edgeSet.ncard : ℝ) / normLapSpectralGap G) *
        (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹) :=
  lovasz_commuteTime_upper_bound_of_le_eigenvalues hG (normLapSpectralGap_pos hG)
    (fun _ hk ↦ normLapSpectralGap_le_eigenvalues G hk) w v

end SpectralIdentities

/-! ### 2. Quasi-Stationary Distributions and Uniform `G(Fin n, p)` Eigenvalue Bounds -/

section QuasiStationary

/-- Principal submatrix of `srwTransitionMatrix G` obtained by deleting the row and column of a
target vertex `v`. -/
noncomputable def deletedTransitionMatrix {V : Type*} (G : SimpleGraph V) (v : V) :
    Matrix {u : V // u ≠ v} {u : V // u ≠ v} ℝ :=
  (srwTransitionMatrix G).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `deletedTransitionMatrix`. -/
theorem deletedTransitionMatrix_def {V : Type*} (G : SimpleGraph V) (v : V) :
    deletedTransitionMatrix G v = (srwTransitionMatrix G).submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `deletedTransitionMatrix`. -/
@[simp, grind =]
theorem deletedTransitionMatrix_apply {V : Type*} (G : SimpleGraph V) (v : V)
    (x y : {u : V // u ≠ v}) :
    deletedTransitionMatrix G v x y = srwTransitionMatrix G x.1 y.1 := by
  rfl

/-- Predicate stating that `π_tilde : V → ℝ` is a quasi-stationary probability distribution on
`V \ {v}` for the simple random walk on `G` with eigenvalue `lam`. -/
structure IsQuasiStationaryAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (π_tilde : V → ℝ) (lam : ℝ) : Prop where
  /-- Pointwise nonnegativity of `π_tilde`. -/
  nonneg : ∀ u : V, 0 ≤ π_tilde u
  /-- Unit total mass `∑ u, π_tilde u = 1`. -/
  sum_eq_one : ∑ u : V, π_tilde u = 1
  /-- Vanishing mass at the absorbing target vertex `v`. -/
  apply_target : π_tilde v = 0
  /-- Left-eigenvector invariance on `V \ {v}` with eigenvalue `lam`. -/
  vecMul_deleted : ∀ u : V, u ≠ v →
    ∑ w ∈ Finset.univ.erase v, π_tilde w * srwTransitionMatrix G w u = lam * π_tilde u

/-- Explicit conjunction characterization of `IsQuasiStationaryAt`. -/
theorem isQuasiStationaryAt_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (π_tilde : V → ℝ) (lam : ℝ) :
    IsQuasiStationaryAt G v π_tilde lam ↔
      (∀ u : V, 0 ≤ π_tilde u) ∧
      ∑ u : V, π_tilde u = 1 ∧
      π_tilde v = 0 ∧
      (∀ u : V, u ≠ v →
        ∑ w ∈ Finset.univ.erase v, π_tilde w * srwTransitionMatrix G w u = lam * π_tilde u) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Classical hitting-time identity for a quasi-stationary distribution on a connected finite
simple graph: if `IsQuasiStationaryAt G v π_tilde lam`, then `0 ≤ lam < 1`,
`1 ≤ measureHittingTime G π_tilde v`, `measureHittingTime G π_tilde v = 1 / (1 - lam)`, and
`lam = 1 - (measureHittingTime G π_tilde v)⁻¹`. -/
theorem measureHittingTime_eq_one_div_of_isQuasiStationaryAt
    {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} (hG : G.Connected) {v : V} {π_tilde : V → ℝ} {lam : ℝ}
    (hqs : IsQuasiStationaryAt G v π_tilde lam) :
    0 ≤ lam ∧ lam < 1 ∧ 1 ≤ measureHittingTime G π_tilde v ∧
      measureHittingTime G π_tilde v = 1 / (1 - lam) ∧
      lam = 1 - (measureHittingTime G π_tilde v)⁻¹ := by
  have hsum_er : ∑ w ∈ Finset.univ.erase v, π_tilde w = 1 := by
    have h := Finset.add_sum_erase Finset.univ π_tilde (Finset.mem_univ v)
    rw [hqs.apply_target, zero_add, hqs.sum_eq_one] at h
    exact h
  have hlam_nn : 0 ≤ lam := by
    have hlam_eq : lam = ∑ u ∈ Finset.univ.erase v,
        ∑ w ∈ Finset.univ.erase v, π_tilde w * srwTransitionMatrix G w u := by
      calc lam = lam * ∑ u ∈ Finset.univ.erase v, π_tilde u := by rw [hsum_er, mul_one]
        _ = ∑ u ∈ Finset.univ.erase v, lam * π_tilde u := Finset.mul_sum _ _ _
        _ = ∑ u ∈ Finset.univ.erase v,
              ∑ w ∈ Finset.univ.erase v, π_tilde w * srwTransitionMatrix G w u :=
            Finset.sum_congr rfl fun u hu ↦ (hqs.vecMul_deleted u (Finset.ne_of_mem_erase hu)).symm
    rw [hlam_eq]
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦
      mul_nonneg (hqs.nonneg w) (srwTransitionMatrix_nonneg G w u)
  have hH_er : measureHittingTime G π_tilde v =
      ∑ w ∈ Finset.univ.erase v, π_tilde w * srwHittingTime G w v := by
    rw [measureHittingTime_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      srwHittingTime_self, mul_zero, zero_add]
  have h1_le_H : 1 ≤ measureHittingTime G π_tilde v := by
    rw [hH_er, ← hsum_er]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have h1_le_w : 1 ≤ srwHittingTime G w v := by
      rw [srwHittingTime_eq_one_add_sum_mul hG (Finset.ne_of_mem_erase hw)]
      have hnn : 0 ≤ ∑ u : V, srwTransitionMatrix G w u * srwHittingTime G u v :=
        Finset.sum_nonneg fun u _ ↦
          mul_nonneg (srwTransitionMatrix_nonneg G w u) (srwHittingTime_nonneg G u v)
      linarith
    exact le_mul_of_one_le_right (hqs.nonneg w) h1_le_w
  have hH_rec : measureHittingTime G π_tilde v =
      1 + lam * measureHittingTime G π_tilde v := by
    calc measureHittingTime G π_tilde v
        = ∑ w ∈ Finset.univ.erase v,
            (π_tilde w + ∑ u ∈ Finset.univ.erase v,
              π_tilde w * srwTransitionMatrix G w u * srwHittingTime G u v) := by
          rw [hH_er]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [srwHittingTime_eq_one_add_sum_mul hG (Finset.ne_of_mem_erase hw),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ v), srwHittingTime_self, mul_zero,
            zero_add, mul_add, mul_one, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun u _ ↦ (mul_assoc _ _ _).symm
      _ = (∑ w ∈ Finset.univ.erase v, π_tilde w) +
            ∑ u ∈ Finset.univ.erase v,
              (∑ w ∈ Finset.univ.erase v, π_tilde w * srwTransitionMatrix G w u) *
                srwHittingTime G u v := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 1 + ∑ u ∈ Finset.univ.erase v, (lam * π_tilde u) * srwHittingTime G u v := by
          rw [hsum_er]
          congr 1
          exact Finset.sum_congr rfl fun u hu ↦ by
            rw [hqs.vecMul_deleted u (Finset.ne_of_mem_erase hu)]
      _ = 1 + lam * measureHittingTime G π_tilde v := by
          rw [hH_er, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hprod : (1 - lam) * measureHittingTime G π_tilde v = 1 := by linarith
  have hsub_pos : 0 < 1 - lam := by nlinarith
  have hH_pos : 0 < measureHittingTime G π_tilde v := by linarith
  refine ⟨hlam_nn, by linarith, h1_le_H, ?_, ?_⟩
  · exact eq_div_of_mul_eq hsub_pos.ne' (by linarith)
  · have hinv : 1 - lam = (measureHittingTime G π_tilde v)⁻¹ := by
      rw [inv_eq_one_div]; exact eq_div_of_mul_eq hH_pos.ne' hprod
    linarith

/-- Perron–Frobenius existence of a strictly positive quasi-stationary distribution on `V \ {v}`
with eigenvalue `(deletedTransitionMatrix G v).perronRoot` whenever `deletedTransitionMatrix G v`
is irreducible on a nonempty deleted vertex set. -/
theorem exists_isQuasiStationaryAt_of_isIrreducible
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V}
    [Nonempty {u : V // u ≠ v}] (hirr : (deletedTransitionMatrix G v).IsIrreducible) :
    ∃ π_tilde : V → ℝ, (∀ u : V, u ≠ v → 0 < π_tilde u) ∧
      IsQuasiStationaryAt G v π_tilde (deletedTransitionMatrix G v).perronRoot := by
  obtain ⟨r, rightVec, leftVec, hr_pos, hright_pos, hleft_pos, hAr, hAl, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hirr
  have hroot : (deletedTransitionMatrix G v).perronRoot = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr_pos.le hright_pos hAr
  let S : ℝ := ∑ x : {u : V // u ≠ v}, leftVec x
  have hS_pos : 0 < S := Finset.sum_pos (fun x _ ↦ hleft_pos x) Finset.univ_nonempty
  let π_tilde : V → ℝ := fun u ↦ if hu : u ≠ v then leftVec ⟨u, hu⟩ / S else 0
  have hpos : ∀ u : V, u ≠ v → 0 < π_tilde u := fun u hu ↦ by
    dsimp only [π_tilde]; rw [dite_eq_left hu]; exact div_pos (hleft_pos ⟨u, hu⟩) hS_pos
  refine ⟨π_tilde, hpos, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases hu : u = v
    · subst hu; simp [π_tilde]
    · exact (hpos u hu).le
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hv0 : π_tilde v = 0 := by simp [π_tilde]
    rw [hv0, zero_add]
    have hsub : ∑ u ∈ Finset.univ.erase v, π_tilde u =
        ∑ x : {u : V // u ≠ v}, leftVec x / S := by
      refine (Finset.sum_subtype (F := Subtype.fintype _) (Finset.univ.erase v)
        (fun u ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ u))) π_tilde).trans ?_
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp only [π_tilde]; rw [dite_eq_left x.2]
    rw [hsub, ← Finset.sum_div, div_self hS_pos.ne']
  · simp [π_tilde]
  · intro u hu
    have hsub : ∑ w ∈ Finset.univ.erase v, π_tilde w * srwTransitionMatrix G w u =
        S⁻¹ * (leftVec ᵥ* deletedTransitionMatrix G v) ⟨u, hu⟩ := by
      rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
      refine (Finset.sum_subtype (F := Subtype.fintype _) (Finset.univ.erase v)
        (fun w ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ w)))
        (fun w ↦ π_tilde w * srwTransitionMatrix G w u)).trans ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [π_tilde]; rw [dite_eq_left x.2, deletedTransitionMatrix_apply]; ring
    rw [hsub, hAl, Pi.smul_apply, smul_eq_mul, hroot]
    dsimp only [π_tilde]; rw [dite_eq_left hu]; ring

/-- Concrete non-vacuity benchmark on `K₃ = ⊤ : SimpleGraph (Fin 3)`: the uniform distribution
`![1 / 2, 1 / 2, 0]` on `{0, 1}` is quasi-stationary at target vertex `2` with eigenvalue `1 / 2`
and expected hitting time `2`. -/
theorem isQuasiStationaryAt_top_fin_three_benchmark :
    IsQuasiStationaryAt (⊤ : SimpleGraph (Fin 3)) 2 ![(1 / 2 : ℝ), 1 / 2, 0] (1 / 2) ∧
      measureHittingTime (⊤ : SimpleGraph (Fin 3)) ![(1 / 2 : ℝ), 1 / 2, 0] 2 = 2 := by
  have hdeg : ∀ u : Fin 3, ((⊤ : SimpleGraph (Fin 3)).neighborSet u).ncard = 2 := fun u ↦ by
    rw [(⊤ : SimpleGraph (Fin 3)).ncard_neighborSet u]; fin_cases u <;> decide
  have hqs : IsQuasiStationaryAt (⊤ : SimpleGraph (Fin 3)) 2 ![(1 / 2 : ℝ), 1 / 2, 0] (1 / 2) := by
    refine ⟨fun u ↦ by fin_cases u <;> norm_num,
      by rw [Fin.sum_univ_three]; norm_num, by norm_num, fun u hu ↦ ?_⟩
    have her : ∑ w ∈ Finset.univ.erase (2 : Fin 3),
        ![(1 / 2 : ℝ), 1 / 2, 0] w * srwTransitionMatrix (⊤ : SimpleGraph (Fin 3)) w u =
      ∑ w : Fin 3,
        ![(1 / 2 : ℝ), 1 / 2, 0] w * srwTransitionMatrix (⊤ : SimpleGraph (Fin 3)) w u := by
      have h := Finset.add_sum_erase Finset.univ
        (fun w : Fin 3 ↦
          ![(1 / 2 : ℝ), 1 / 2, 0] w * srwTransitionMatrix (⊤ : SimpleGraph (Fin 3)) w u)
        (Finset.mem_univ (2 : Fin 3))
      have hv : ![(1 / 2 : ℝ), 1 / 2, 0] (2 : Fin 3) = 0 := by simp
      rw [hv, zero_mul, zero_add] at h
      exact h
    rw [her, Fin.sum_univ_three]
    have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    have h10 : (⊤ : SimpleGraph (Fin 3)).Adj 1 0 := by decide
    fin_cases u
    · change ![(1 / 2 : ℝ), 1 / 2, 0] 0 * srwTransitionMatrix (⊤ : SimpleGraph (Fin 3)) 0 0 +
          ![(1 / 2 : ℝ), 1 / 2, 0] 1 * srwTransitionMatrix (⊤ : SimpleGraph (Fin 3)) 1 0 +
          ![(1 / 2 : ℝ), 1 / 2, 0] 2 * srwTransitionMatrix (⊤ : SimpleGraph (Fin 3)) 2 0 =
        (1 / 2 : ℝ) * ![(1 / 2 : ℝ), 1 / 2, 0] 0
      rw [srwTransitionMatrix_self, srwTransitionMatrix_of_adj h10, hdeg 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    · change ![(1 / 2 : ℝ), 1 / 2, 0] 0 * srwTransitionMatrix (⊤ : SimpleGraph (Fin 3)) 0 1 +
          ![(1 / 2 : ℝ), 1 / 2, 0] 1 * srwTransitionMatrix (⊤ : SimpleGraph (Fin 3)) 1 1 +
          ![(1 / 2 : ℝ), 1 / 2, 0] 2 * srwTransitionMatrix (⊤ : SimpleGraph (Fin 3)) 2 1 =
        (1 / 2 : ℝ) * ![(1 / 2 : ℝ), 1 / 2, 0] 1
      rw [srwTransitionMatrix_of_adj h01, srwTransitionMatrix_self, hdeg 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    · exact absurd rfl hu
  refine ⟨hqs, ?_⟩
  have hhit := (measureHittingTime_eq_one_div_of_isQuasiStationaryAt connected_top hqs).2.2.2.1
  norm_num at hhit
  exact hhit

/-- On any well-concentrated graph on `Fin n` with `4 ≤ n` and
`3 * √(n * log n) + 1 ≤ n * p ^ 2 / 2`, the deleted transition matrix `deletedTransitionMatrix G v`
is irreducible for every vertex `v`. -/
theorem IsWellConcentratedAt.isIrreducible_deletedTransitionMatrix {n : ℕ}
    {G : SimpleGraph (Fin n)} {p c_mix : ℝ} (hG : IsWellConcentratedAt G p c_mix)
    (hn : 4 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad1 : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 1 ≤ (n : ℝ) * p ^ 2 / 2)
    (v : Fin n) :
    (deletedTransitionMatrix G v).IsIrreducible := by
  have hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2 := by linarith
  have hdeg_pos : ∀ u : Fin n, 0 < ((G.neighborSet u).ncard : ℝ) := fun u ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2)
      (hG.ncard_neighborSet_ge hp0 hp1 hrad u)
  have hcn_not_v : ∀ a b : Fin n, a ≠ b → ∃ z : Fin n, z ≠ v ∧ G.Adj a z ∧ G.Adj z b := by
    intro a b hab
    have hdev := (abs_le.mp (hG.abs_ncard_commonNeighbors_sub_le a b hab)).1
    have hrt_nn : 0 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_nonneg _
    have hge2_real : (2 : ℝ) ≤ ((G.commonNeighbors a b).ncard : ℝ) := by linarith
    have hge2 : 2 ≤ (G.commonNeighbors a b).ncard := by exact_mod_cast hge2_real
    have hnot_sub : ¬ G.commonNeighbors a b ⊆ ({v} : Set (Fin n)) := fun hsub ↦ by
      have hle1 : (G.commonNeighbors a b).ncard ≤ ({v} : Set (Fin n)).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton v)
      rw [Set.ncard_singleton] at hle1; omega
    obtain ⟨z, hz_mem, hzv⟩ := Set.not_subset.mp hnot_sub
    rw [mem_commonNeighbors] at hz_mem
    exact ⟨z, Set.mem_singleton_iff.not.mp hzv, hz_mem.1, hz_mem.2.symm⟩
  let A := deletedTransitionMatrix G v
  have hA_nn : ∀ i j : {u : Fin n // u ≠ v}, 0 ≤ A i j := fun i j ↦
    srwTransitionMatrix_nonneg G i.1 j.1
  have hstep : ∀ i j : {u : Fin n // u ≠ v}, G.Adj i.1 j.1 → Matrix.HasAccess A i j := by
    intro i j hadj
    refine Matrix.hasAccess_of_pos ?_
    change 0 < srwTransitionMatrix G i.1 j.1
    rw [srwTransitionMatrix_of_adj hadj]
    exact inv_pos.mpr (hdeg_pos i.1)
  rw [Matrix.isIrreducible_iff_forall_hasAccess hA_nn]
  intro x y
  by_cases hxy : x = y
  · subst hxy
    let T : Finset (Fin n) := insert v {x.1}
    have hT_lt : T.card < (Finset.univ : Finset (Fin n)).card := by
      have hle : T.card ≤ ({x.1} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at *
      omega
    obtain ⟨w₀, _, hwT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT_lt
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hwT
    obtain ⟨z₀, hz₀_ne, hadj1, _⟩ := hcn_not_v x.1 w₀ (Ne.symm hwT.2)
    exact (hstep x ⟨z₀, hz₀_ne⟩ hadj1).trans hA_nn (hstep ⟨z₀, hz₀_ne⟩ x hadj1.symm)
  · have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    obtain ⟨z₀, hz₀_ne, hadj1, hadj2⟩ := hcn_not_v x.1 y.1 hxy_val
    exact (hstep x ⟨z₀, hz₀_ne⟩ hadj1).trans hA_nn (hstep ⟨z₀, hz₀_ne⟩ y hadj2)

/-- High-probability irreducibility, Perron–Frobenius quasi-stationary existence, and uniform
two-sided eigenvalue bounds for the quasi-stationary eigenvalue `λ_v` across all vertices
`v : Fin n` in `G(Fin n, p)` (`0 < p < 1`). -/
theorem tendsto_binomialRandom_quasiStationary_eigenvalue_bounds {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
        (G.Connected ∧ ∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧
        (∀ v : Fin n, (deletedTransitionMatrix G v).IsIrreducible ∧
          ∃ π_tilde : Fin n → ℝ, (∀ u : Fin n, u ≠ v → 0 < π_tilde u) ∧
            IsQuasiStationaryAt G v π_tilde (deletedTransitionMatrix G v).perronRoot) ∧
        (∀ (v : Fin n) (π_tilde : Fin n → ℝ) (lam : ℝ),
          IsQuasiStationaryAt G v π_tilde lam →
            0 < 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 -
              C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) ∧
            measureHittingTime G π_tilde v = 1 / (1 - lam) ∧
            (1 - (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 -
                C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)))⁻¹ ≤ lam ∧
              lam ≤ 1 - (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 +
                1 / (p : ℝ) +
                C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)))⁻¹))})
      atTop (nhds 1) := by
  obtain ⟨c_mix, hcmix_pos, hconc⟩ :=
    exists_const_tendsto_binomialRandom_isWellConcentratedAt hp0 hp1
  let C : ℝ := 1004 / (p : ℝ) ^ 3 + 1184 / (p : ℝ) ^ 2 + 180 / (p : ℝ) +
    (8 / (p : ℝ) + 2) * c_mix * (154 / (p : ℝ) + 32 * c_mix + 1)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hlog1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp
  have hlog3 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) atTop (nhds 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp
  have hev_rad1 : ∀ᶠ n : ℕ in atTop,
      3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 1 ≤ (n : ℝ) * (p : ℝ) ^ 2 / 2 := by
    filter_upwards [eventually_ge_atTop (max 4 ⌈4 / (p : ℝ) ^ 2⌉₊),
      (tendsto_order.mp hlog1).2 ((p : ℝ) ^ 4 / 144) (by positivity)] with n hn hln
    have hn4 : 4 ≤ n := le_of_max_le_left hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ceil : 4 / (p : ℝ) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
    have h1_le : 1 ≤ (n : ℝ) * (p : ℝ) ^ 2 / 4 := by
      have h4 : 4 ≤ (n : ℝ) * (p : ℝ) ^ 2 := (div_le_iff₀ (by positivity)).mp hn_ceil
      linarith
    have hlt : Real.log (n : ℝ) < (n : ℝ) * ((p : ℝ) ^ 4 / 144) :=
      (div_lt_iff₀ hn_pos).mp hln |>.trans_eq (mul_comm _ _)
    have hsq : (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 ≤
        ((n : ℝ) * (p : ℝ) ^ 2 / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))]
      have hmul := mul_le_mul_of_nonneg_left hlt.le hn_pos.le
      nlinarith
    have h3le : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * (p : ℝ) ^ 2 / 4 := by
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ)),
        show (0 : ℝ) ≤ (n : ℝ) * (p : ℝ) ^ 2 / 4 by positivity]
    linarith
  have hev_err : ∀ᶠ n : ℕ in atTop,
      C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 4,
      (tendsto_order.mp hlog3).2 ((1 / C) ^ 2) (by positivity)] with n hn hln3
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hrpow_sq : ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 = (Real.log (n : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_nn]; norm_num
    have hsq : (C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ))) ^ 2 ≤ 1 := by
      rw [mul_pow, div_pow, hrpow_sq, Real.sq_sqrt hn_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hln3.le (sq_nonneg C)
      have hc1 : C ^ 2 * (1 / C) ^ 2 = 1 := by field_simp [hC_pos.ne']
      linarith
    have hnn : 0 ≤ C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by positivity
    nlinarith
  refine ⟨C, hC_pos,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)⟩
  filter_upwards [eventually_ge_atTop 16, hev_rad1, hev_err] with n hn16 hrad1 herr
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  have hn3 : 3 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * (p : ℝ) ^ 2 / 2 := by
    linarith
  have hdeg1 : ∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard := fun u ↦ by
    exact_mod_cast (show 0 < (G.neighborSet u).ncard by
      exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2)
        (hG.ncard_neighborSet_ge hp0 p.2.2 hrad u))
  refine ⟨⟨hG.connected, hdeg1⟩, fun v ↦ ?_, fun v π_tilde lam hqs ↦ ?_⟩
  · have hirr := hG.isIrreducible_deletedTransitionMatrix hn4 hp0 p.2.2 hrad1 v
    let u₀ : Fin n := if v = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hu₀ : u₀ ≠ v := by
      dsimp only [u₀]
      split_ifs with hv
      · subst hv; simp [Fin.ext_iff]
      · exact Ne.symm hv
    let _ : Nonempty {u : Fin n // u ≠ v} := ⟨⟨u₀, hu₀⟩⟩
    exact ⟨hirr, exists_isQuasiStationaryAt_of_isIrreducible hirr⟩
  · let E_n := (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)
    let R_v := 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)
    let L := R_v - 1 - C * E_n
    let U := R_v - 1 + 1 / (p : ℝ) + C * E_n
    have hRv_ge : (n : ℝ) / 4 ≤ R_v := by
      have h2E := hG.two_mul_ncard_edgeSet_ge hn3 hp0 p.2.2 hrad
      have hdv_hi := hG.ncard_neighborSet_le hp0 p.2.2 hrad v
      have hdv_pos : 0 < ((G.neighborSet v).ncard : ℝ) :=
        lt_of_lt_of_le (by positivity) (hG.ncard_neighborSet_ge hp0 p.2.2 hrad v)
      calc (n : ℝ) / 4
          = ((n : ℝ) ^ 2 * (p : ℝ) / 2) / (2 * (n : ℝ) * (p : ℝ)) := by
            field_simp [hn_pos.ne', hp0.ne']; ring
        _ ≤ R_v := div_le_div₀ (by positivity) h2E hdv_pos hdv_hi
    have hn16_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hL_pos : 0 < L := by dsimp only [L]; linarith
    have hsum_er : ∑ w ∈ Finset.univ.erase v, π_tilde w = 1 := by
      have h := Finset.add_sum_erase Finset.univ π_tilde (Finset.mem_univ v)
      rw [hqs.apply_target, zero_add, hqs.sum_eq_one] at h; exact h
    have hH_er : measureHittingTime G π_tilde v =
        ∑ w ∈ Finset.univ.erase v, π_tilde w * srwHittingTime G w v := by
      rw [measureHittingTime_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        srwHittingTime_self, mul_zero, zero_add]
    have hpt : ∀ w ∈ Finset.univ.erase v, L ≤ srwHittingTime G w v ∧ srwHittingTime G w v ≤ U := by
      intro w hw
      have hwv : w ≠ v := Finset.ne_of_mem_erase hw
      have hdev := abs_le.mp
        (hG.abs_srwHittingTime_sub_srwHittingTimeFormula_le hn3 hp0 p.2.2 hcmix_pos.le hrad hwv)
      by_cases hadj : G.Adj w v
      · rw [srwHittingTimeFormula_of_adj hadj] at hdev
        have h1p : 0 < 1 / (p : ℝ) := by positivity
        exact ⟨by dsimp only [L, R_v, C, E_n]; linarith,
          by dsimp only [U, R_v, C, E_n]; linarith⟩
      · rw [srwHittingTimeFormula_of_not_adj hadj] at hdev
        have h1p : 0 < 1 / (p : ℝ) := by positivity
        exact ⟨by dsimp only [L, R_v, C, E_n]; linarith,
          by dsimp only [U, R_v, C, E_n]; linarith⟩
    have hH_lo : L ≤ measureHittingTime G π_tilde v := by
      rw [hH_er]
      calc L = (∑ w ∈ Finset.univ.erase v, π_tilde w) * L := by rw [hsum_er, one_mul]
        _ = ∑ w ∈ Finset.univ.erase v, π_tilde w * L := Finset.sum_mul _ _ _
        _ ≤ ∑ w ∈ Finset.univ.erase v, π_tilde w * srwHittingTime G w v :=
            Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (hpt w hw).1 (hqs.nonneg w)
    have hH_hi : measureHittingTime G π_tilde v ≤ U := by
      rw [hH_er]
      calc ∑ w ∈ Finset.univ.erase v, π_tilde w * srwHittingTime G w v
          ≤ ∑ w ∈ Finset.univ.erase v, π_tilde w * U :=
            Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (hpt w hw).2 (hqs.nonneg w)
        _ = (∑ w ∈ Finset.univ.erase v, π_tilde w) * U := (Finset.sum_mul _ _ _).symm
        _ = U := by rw [hsum_er, one_mul]
    have hqs_eq := measureHittingTime_eq_one_div_of_isQuasiStationaryAt hG.connected hqs
    have hH_pos : 0 < measureHittingTime G π_tilde v := lt_of_lt_of_le hL_pos hH_lo
    have hlo_lam : 1 - L⁻¹ ≤ lam := by
      rw [hqs_eq.2.2.2.2]
      linarith [inv_anti₀ hL_pos hH_lo]
    have hhi_lam : lam ≤ 1 - U⁻¹ := by
      rw [hqs_eq.2.2.2.2]
      linarith [inv_anti₀ hH_pos hH_hi]
    exact ⟨hL_pos, hqs_eq.2.2.2.1, hlo_lam, hhi_lam⟩

end QuasiStationary

end Papers.arxiv_2304_04289

end
