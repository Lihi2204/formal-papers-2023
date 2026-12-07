module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Rastogi, "Extremal Growth of Multiple
   Toeplitz Operators and Applications to Numerical Stability of Approximation Schemes",
   arXiv:2309.01759, https://arxiv.org/abs/2309.01759v3. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01759.KreissRansford

/-!
# Spectrum and Resolvent Bounds for the Conjugated Real-Part Toeplitz Family

This module establishes the self-adjointness and spectrum `[-1, 1]` of the Toeplitz operator
`T_{(z+\bar{z})/2}`, the resolvent norm identity `‖(z I - T)⁻¹‖ = dist(z, σ(T))⁻¹` for
self-adjoint Hilbert-space operators, and the resolvent estimates of Section 6.2 (Propositions 6.5,
6.6, and 6.7) of Yash Rastogi, *Extremal Growth of Multiple Toeplitz Operators and Applications to
Numerical Stability of Approximation Schemes* (`arXiv:2309.01759v3`). All results are proved under
standard Lean axioms.

## Main declarations

* `isSelfAdjoint_toeplitz_realPartCoordSymbol`, `norm_toeplitz_realPartCoordSymbol`:
  self-adjointness and unit operator norm of `T_{(z+\bar{z})/2}`.
* `spectrum_toeplitz_realPartCoordSymbol`, `spectrum_conjCosineOp`: identification
  `σ(T_{(z+\bar{z})/2}) = σ(conjCosineOp β) = [-1, 1]` for `‖β‖ < 1`.
* `norm_resolvent_eq_inv_infDist_of_isSelfAdjoint`,
  `norm_resolvent_toeplitz_realPartCoordSymbol`: resolvent norm formula
  `‖(z I - T)⁻¹‖ = dist(z, σ(T))⁻¹` for self-adjoint operators on a complex Hilbert space.
* `one_le_kreissResolventBound_conjCosineOp`: lower bound `1 ≤ P(conjCosineOp β)`.
* `powerBound_le_two_mul_exp_mul_kreissResolventBound_conjCosineOp_sq`,
  `sqrt_toReal_powerBound_div_le_toReal_kreissResolventBound_conjCosineOp`: segment-spectrum
  resolvent lower bound `√(M(conjCosineOp β) / (2e)) ≤ P(conjCosineOp β)`.
* `kreissResolventBound_conjCosineOp_le`, `kreissResolventBound_conjCosineOp_lt_top`: upper bound
  `P(conjCosineOp β) ≤ (1 + ‖β‖) / (1 - ‖β‖)`.

## Source correspondence

* Section 6.2, Proposition 6.5: `one_le_kreissResolventBound_conjCosineOp`.
* Section 6.2, Proposition 6.6: `isSelfAdjoint_toeplitz_realPartCoordSymbol`,
  `spectrum_toeplitz_realPartCoordSymbol`, `spectrum_conjCosineOp`,
  `powerBound_le_two_mul_exp_mul_kreissResolventBound_conjCosineOp_sq`,
  `sqrt_toReal_powerBound_div_le_toReal_kreissResolventBound_conjCosineOp`.
* Section 6.2, Proposition 6.7: `norm_resolvent_eq_inv_infDist_of_isSelfAdjoint`,
  `norm_resolvent_toeplitz_realPartCoordSymbol`, `kreissResolventBound_conjCosineOp_le`.

## Formalization Notes

No source discrepancies arise in Section 6.2.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped ENNReal Real InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2309_01759

attribute [local instance] nontrivial_hardySpace

/-! ### Self-adjointness and spectrum of `T_{(z+\bar{z})/2}` -/

section RealPartSpectrum

/-- The Toeplitz operator with symbol `(z + z̄) / 2` is self-adjoint on `HardySpace`. -/
theorem isSelfAdjoint_toeplitz_realPartCoordSymbol :
    IsSelfAdjoint (TauCeti.toeplitz realPartCoordSymbol) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, TauCeti.adjoint_toeplitz]
  congr 1
  rw [realPartCoordSymbol_def, star_smul, star_add, star_coordSymbol, star_conjCoordSymbol,
    add_comm]
  congr 1
  norm_num

/-- The Toeplitz operator with symbol `(z + z̄) / 2` has operator norm `1`. -/
theorem norm_toeplitz_realPartCoordSymbol :
    ‖TauCeti.toeplitz realPartCoordSymbol‖ = 1 := by
  rw [TauCeti.norm_toeplitz, norm_realPartCoordSymbol]

private theorem toeplitz_conjCoordSymbol_hardyBasis_zero :
    TauCeti.toeplitz conjCoordSymbol (TauCeti.hardyBasis 0) = 0 := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, conjCoordSymbol_def, TauCeti.toeplitz_fourierLp_neg 1,
    ContinuousLinearMap.adjoint_inner_right, TauCeti.toeplitz_fourierLp_one_hardyBasis,
    TauCeti.hardyBasis.orthonormal.inner_eq_zero (Nat.add_one_ne_zero i)]
  simp

private theorem toeplitz_conjCoordSymbol_hardyBasis_succ (j : ℕ) :
    TauCeti.toeplitz conjCoordSymbol (TauCeti.hardyBasis (j + 1)) = TauCeti.hardyBasis j := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, conjCoordSymbol_def, TauCeti.toeplitz_fourierLp_neg 1,
    ContinuousLinearMap.adjoint_inner_right, TauCeti.toeplitz_fourierLp_one_hardyBasis,
    HilbertBasis.repr_apply_apply]
  simp_rw [orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal]
  simp

private theorem sum_fourier_smul_hardyBasis_norm_sq (ζ : ℂ) (hζ : ‖ζ‖ = 1) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, ζ ^ k • TauCeti.hardyBasis k‖ ^ 2 = (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have horth :
        ⟪∑ k ∈ Finset.range N, ζ ^ k • TauCeti.hardyBasis k,
          ζ ^ N • TauCeti.hardyBasis N⟫_ℂ = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [inner_smul_left, inner_smul_right,
        TauCeti.hardyBasis.orthonormal.inner_eq_zero (Finset.mem_range.mp hk).ne,
        mul_zero, mul_zero]
    have hterm_norm : ‖ζ ^ N • TauCeti.hardyBasis N‖ = 1 := by
      rw [norm_smul, norm_pow, hζ, one_pow, one_mul,
        TauCeti.hardyBasis.orthonormal.norm_eq_one]
    rw [Finset.sum_range_succ, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    simp only [← sq]
    rw [ih, hterm_norm, one_pow, Nat.cast_succ]

private def unitCirclePointOfIcc (t : ℝ) : ℂ :=
  (t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I

private theorem norm_unitCirclePointOfIcc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖unitCirclePointOfIcc t‖ = 1 := by
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsq : ‖unitCirclePointOfIcc t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [unitCirclePointOfIcc, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.sq_sqrt h1t]
  nlinarith [norm_nonneg (unitCirclePointOfIcc t)]

private theorem inv_unitCirclePointOfIcc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (unitCirclePointOfIcc t)⁻¹ = (t : ℂ) - (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I := by
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hprod :
      unitCirclePointOfIcc t * ((t : ℂ) - (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I) = 1 := by
    dsimp [unitCirclePointOfIcc]
    have hsq : ((Real.sqrt (1 - t ^ 2) : ℂ)) ^ 2 = (1 - (t : ℂ) ^ 2) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h1t]
      push_cast
      ring
    calc ((t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I) *
            ((t : ℂ) - (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I)
        = (t : ℂ) ^ 2 - ((Real.sqrt (1 - t ^ 2) : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
      _ = (t : ℂ) ^ 2 - (1 - (t : ℂ) ^ 2) * (-1) := by rw [hsq, Complex.I_sq]
      _ = 1 := by ring
  exact inv_eq_of_mul_eq_one_right hprod

private theorem approxEigenvec_residual_norm_le {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (t : ℂ) -
        TauCeti.toeplitz realPartCoordSymbol)
      (∑ k ∈ Finset.range N, (unitCirclePointOfIcc t) ^ k • TauCeti.hardyBasis k)‖ ≤ 2 := by
  let ζ : ℂ := unitCirclePointOfIcc t
  let u : TauCeti.HardySpace := ∑ k ∈ Finset.range N, ζ ^ k • TauCeti.hardyBasis k
  have hζ_norm : ‖ζ‖ = 1 := norm_unitCirclePointOfIcc ht
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
  have hζ_inv : ζ⁻¹ = (t : ℂ) - (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I :=
    inv_unitCirclePointOfIcc ht
  have ht_cos : (t : ℂ) = (2 : ℂ)⁻¹ * (ζ⁻¹ + ζ) := by
    calc (t : ℂ) = (2 : ℂ)⁻¹ * (((t : ℂ) - (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I) +
          ((t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I)) := by ring
      _ = (2 : ℂ)⁻¹ * (ζ⁻¹ + ζ) := by rw [← hζ_inv]; rfl
  have hS1 :
      ∑ k ∈ Finset.range N, ζ ^ k • TauCeti.hardyBasis (k + 1) =
        ζ⁻¹ • (u - TauCeti.hardyBasis 0 + ζ ^ N • TauCeti.hardyBasis N) := by
    have hmul :
        ζ • (∑ k ∈ Finset.range N, ζ ^ k • TauCeti.hardyBasis (k + 1)) =
          u - TauCeti.hardyBasis 0 + ζ ^ N • TauCeti.hardyBasis N := by
      rw [Finset.smul_sum]
      have hshift :
          ∑ k ∈ Finset.range N, ζ • (ζ ^ k • TauCeti.hardyBasis (k + 1)) =
            ∑ k ∈ Finset.range N, ζ ^ (k + 1) • TauCeti.hardyBasis (k + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, pow_succ']
      rw [hshift]
      have hrange :
          ∑ m ∈ Finset.range (N + 1), ζ ^ m • TauCeti.hardyBasis m =
            TauCeti.hardyBasis 0 +
              ∑ k ∈ Finset.range N, ζ ^ (k + 1) • TauCeti.hardyBasis (k + 1) := by
        rw [Finset.sum_range_succ', pow_zero, one_smul, add_comm]
      calc ∑ k ∈ Finset.range N, ζ ^ (k + 1) • TauCeti.hardyBasis (k + 1)
          = (TauCeti.hardyBasis 0 +
              ∑ k ∈ Finset.range N, ζ ^ (k + 1) • TauCeti.hardyBasis (k + 1)) -
              TauCeti.hardyBasis 0 := (add_sub_cancel_left _ _).symm
        _ = (∑ m ∈ Finset.range (N + 1), ζ ^ m • TauCeti.hardyBasis m) -
              TauCeti.hardyBasis 0 := by rw [← hrange]
        _ = u + ζ ^ N • TauCeti.hardyBasis N - TauCeti.hardyBasis 0 := by
              dsimp [u]
              rw [Finset.sum_range_succ]
        _ = u - TauCeti.hardyBasis 0 + ζ ^ N • TauCeti.hardyBasis N := by abel
    rw [← hmul, smul_smul, inv_mul_cancel₀ hζ_ne, one_smul]
  have hS2 :
      ∑ k ∈ Finset.range N,
        ζ ^ k • TauCeti.toeplitz conjCoordSymbol (TauCeti.hardyBasis k) =
        ζ • (u - ζ ^ (N - 1) • TauCeti.hardyBasis (N - 1)) := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
    rw [Finset.sum_range_succ', pow_zero, one_smul, toeplitz_conjCoordSymbol_hardyBasis_zero,
      add_zero]
    have hterms :
        ∑ k ∈ Finset.range M,
          ζ ^ (k + 1) • TauCeti.toeplitz conjCoordSymbol (TauCeti.hardyBasis (k + 1)) =
          ζ • ∑ k ∈ Finset.range M, ζ ^ k • TauCeti.hardyBasis k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [toeplitz_conjCoordSymbol_hardyBasis_succ, smul_smul, pow_succ']
    have hu_succ :
        u = (∑ k ∈ Finset.range M, ζ ^ k • TauCeti.hardyBasis k) +
          ζ ^ M • TauCeti.hardyBasis M :=
      Finset.sum_range_succ _ M
    rw [hterms, hu_succ, Nat.succ_sub_one, add_sub_cancel_right]
  have hTu_eq :
      TauCeti.toeplitz realPartCoordSymbol u =
        (2 : ℂ)⁻¹ •
          ((∑ k ∈ Finset.range N, ζ ^ k • TauCeti.hardyBasis (k + 1)) +
            ∑ k ∈ Finset.range N,
              ζ ^ k • TauCeti.toeplitz conjCoordSymbol (TauCeti.hardyBasis k)) := by
    rw [realPartCoordSymbol_def, map_smul, map_add, smul_apply, add_apply, map_sum, map_sum]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, coordSymbol_def, TauCeti.toeplitz_fourierLp_one_hardyBasis]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
  have hdiff :
      (algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (t : ℂ) -
          TauCeti.toeplitz realPartCoordSymbol) u =
        (2 : ℂ)⁻¹ •
          (ζ⁻¹ • TauCeti.hardyBasis 0 - ζ⁻¹ • (ζ ^ N • TauCeti.hardyBasis N) +
            ζ • (ζ ^ (N - 1) • TauCeti.hardyBasis (N - 1))) := by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hTu_eq,
      hS1, hS2, ht_cos]
    module
  change ‖(algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (t : ℂ) -
    TauCeti.toeplitz realPartCoordSymbol) u‖ ≤ 2
  rw [hdiff, norm_smul]
  have hhalf : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  have h1 : ‖ζ⁻¹ • TauCeti.hardyBasis 0‖ = 1 := by
    rw [norm_smul, norm_inv, hζ_norm, inv_one, one_mul,
      TauCeti.hardyBasis.orthonormal.norm_eq_one]
  have h2 : ‖ζ⁻¹ • (ζ ^ N • TauCeti.hardyBasis N)‖ = 1 := by
    rw [norm_smul, norm_smul, norm_inv, norm_pow, hζ_norm, inv_one, one_pow,
      TauCeti.hardyBasis.orthonormal.norm_eq_one, mul_one, mul_one]
  have h3 : ‖ζ • (ζ ^ (N - 1) • TauCeti.hardyBasis (N - 1))‖ = 1 := by
    rw [norm_smul, norm_smul, norm_pow, hζ_norm, one_pow,
      TauCeti.hardyBasis.orthonormal.norm_eq_one, mul_one, mul_one]
  have htri :
      ‖ζ⁻¹ • TauCeti.hardyBasis 0 - ζ⁻¹ • (ζ ^ N • TauCeti.hardyBasis N) +
          ζ • (ζ ^ (N - 1) • TauCeti.hardyBasis (N - 1))‖ ≤ 3 := by
    calc ‖ζ⁻¹ • TauCeti.hardyBasis 0 - ζ⁻¹ • (ζ ^ N • TauCeti.hardyBasis N) +
            ζ • (ζ ^ (N - 1) • TauCeti.hardyBasis (N - 1))‖
        ≤ ‖ζ⁻¹ • TauCeti.hardyBasis 0 - ζ⁻¹ • (ζ ^ N • TauCeti.hardyBasis N)‖ +
            ‖ζ • (ζ ^ (N - 1) • TauCeti.hardyBasis (N - 1))‖ := norm_add_le _ _
      _ ≤ (‖ζ⁻¹ • TauCeti.hardyBasis 0‖ + ‖ζ⁻¹ • (ζ ^ N • TauCeti.hardyBasis N)‖) +
            ‖ζ • (ζ ^ (N - 1) • TauCeti.hardyBasis (N - 1))‖ := by
          gcongr
          exact norm_sub_le _ _
      _ = 3 := by rw [h1, h2, h3]; norm_num
  rw [hhalf]
  linarith

/-- The spectrum of `T_{(z+\bar{z})/2}` on `HardySpace` equals `[-1, 1]`. -/
theorem spectrum_toeplitz_realPartCoordSymbol :
    spectrum ℂ (TauCeti.toeplitz realPartCoordSymbol) = unitIntervalComplex := by
  refine subset_antisymm ?_ ?_
  · intro z hz
    have hre : z = (z.re : ℂ) := isSelfAdjoint_toeplitz_realPartCoordSymbol.mem_spectrum_eq_re hz
    have hnorm : ‖z‖ ≤ 1 := by
      calc ‖z‖ ≤ ‖TauCeti.toeplitz realPartCoordSymbol‖ := spectrum.norm_le_norm_of_mem hz
        _ = 1 := norm_toeplitz_realPartCoordSymbol
    have habs : |z.re| ≤ 1 := by
      rw [hre, Complex.norm_real, Real.norm_eq_abs] at hnorm
      exact hnorm
    exact ⟨z.re, abs_le.mp habs, hre.symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    by_contra hnot
    have hres : (t : ℂ) ∈ resolventSet ℂ (TauCeti.toeplitz realPartCoordSymbol) :=
      spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp hnot)
    let invOp : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := ↑hres.unit⁻¹
    let ζ : ℂ := unitCirclePointOfIcc t
    have hζ_norm : ‖ζ‖ = 1 := norm_unitCirclePointOfIcc ht
    have hbound : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (‖invOp‖ * 2) ^ 2 := by
      intro N hN
      let u : TauCeti.HardySpace := ∑ k ∈ Finset.range N, ζ ^ k • TauCeti.hardyBasis k
      have hu_eq :
          u = invOp ((algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (t : ℂ) -
            TauCeti.toeplitz realPartCoordSymbol) u) := by
        calc u = (invOp * ↑hres.unit) u := by simp [invOp]
          _ = invOp ((algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (t : ℂ) -
                TauCeti.toeplitz realPartCoordSymbol) u) := by
              rw [hres.unit_spec, mul_apply_eq_comp]
      have hu_norm_le : ‖u‖ ≤ ‖invOp‖ * 2 := by
        calc ‖u‖ = ‖invOp ((algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (t : ℂ) -
                TauCeti.toeplitz realPartCoordSymbol) u)‖ := by rw [← hu_eq]
          _ ≤ ‖invOp‖ *
                ‖(algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (t : ℂ) -
                  TauCeti.toeplitz realPartCoordSymbol) u‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖invOp‖ * 2 :=
              mul_le_mul_of_nonneg_left (approxEigenvec_residual_norm_le ht hN) (norm_nonneg _)
      have hsq : ‖u‖ ^ 2 ≤ (‖invOp‖ * 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu_norm_le 2
      have hnsq : ‖u‖ ^ 2 = (N : ℝ) := sum_fourier_smul_hardyBasis_norm_sq ζ hζ_norm N
      linarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((‖invOp‖ * 2) ^ 2)
    have hle := hbound (N₀ + 1) (by omega)
    have hlt : (‖invOp‖ * 2) ^ 2 < ((N₀ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    linarith

private def linearSymbolUnitLocal {β : ℂ} (hβ : ‖β‖ < 1) :
    (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)ˣ where
  val := TauCeti.toeplitz (linearSymbol β)
  inv := TauCeti.toeplitz (invLinearSymbol β)
  val_inv := toeplitz_linearSymbol_comp_invLinearSymbol hβ
  inv_val := toeplitz_invLinearSymbol_comp_linearSymbol hβ

private theorem spectrum_conj_local {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (u : Rˣ) (B : R) :
    spectrum ℂ (↑u⁻¹ * B * ↑u) = spectrum ℂ B := by
  ext z
  simp only [spectrum.mem_iff, not_iff_not]
  have hconj : algebraMap ℂ R z - ↑u⁻¹ * B * ↑u = ↑u⁻¹ * (algebraMap ℂ R z - B) * ↑u := by
    calc algebraMap ℂ R z - ↑u⁻¹ * B * ↑u
        = (↑u⁻¹ * ↑u) * algebraMap ℂ R z - ↑u⁻¹ * B * ↑u := by simp
      _ = ↑u⁻¹ * (algebraMap ℂ R z * ↑u) - ↑u⁻¹ * B * ↑u := by
          rw [mul_assoc, Algebra.commutes z (u : R)]
      _ = ↑u⁻¹ * (algebraMap ℂ R z - B) * ↑u := by rw [← mul_assoc, ← sub_mul, ← mul_sub]
  rw [hconj]
  constructor
  · intro hu
    let v := hu.unit
    refine ⟨⟨(↑u : R) * (↑v : R) * (↑u⁻¹ : R), (↑u : R) * (↑v⁻¹ : R) * (↑u⁻¹ : R), ?_, ?_⟩, ?_⟩
    · calc (↑u : R) * ↑v * ↑u⁻¹ * ((↑u : R) * ↑v⁻¹ * ↑u⁻¹)
          = (↑u : R) * ↑v * ((↑u⁻¹ : R) * ↑u) * ↑v⁻¹ * ↑u⁻¹ := by simp only [mul_assoc]
        _ = (↑u : R) * ((↑v : R) * ↑v⁻¹) * ↑u⁻¹ := by simp [mul_assoc]
        _ = 1 := by simp
    · calc (↑u : R) * ↑v⁻¹ * ↑u⁻¹ * ((↑u : R) * ↑v * ↑u⁻¹)
          = (↑u : R) * ↑v⁻¹ * ((↑u⁻¹ : R) * ↑u) * ↑v * ↑u⁻¹ := by simp only [mul_assoc]
        _ = (↑u : R) * ((↑v⁻¹ : R) * ↑v) * ↑u⁻¹ := by simp [mul_assoc]
        _ = 1 := by simp
    · calc (↑u : R) * ↑v * ↑u⁻¹
          = (↑u : R) * ((↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u) * ↑u⁻¹ := by rw [hu.unit_spec]
        _ = ((↑u : R) * ↑u⁻¹) * (algebraMap ℂ R z - B) * ((↑u : R) * ↑u⁻¹) := by
            simp only [mul_assoc]
        _ = algebraMap ℂ R z - B := by simp
  · intro hB
    let v := hB.unit
    refine ⟨⟨(↑u⁻¹ : R) * ↑v * ↑u, (↑u⁻¹ : R) * ↑v⁻¹ * ↑u, ?_, ?_⟩, ?_⟩
    · calc (↑u⁻¹ : R) * ↑v * ↑u * ((↑u⁻¹ : R) * ↑v⁻¹ * ↑u)
          = (↑u⁻¹ : R) * ↑v * ((↑u : R) * ↑u⁻¹) * ↑v⁻¹ * ↑u := by simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * ((↑v : R) * ↑v⁻¹) * ↑u := by simp [mul_assoc]
        _ = 1 := by simp
    · calc (↑u⁻¹ : R) * ↑v⁻¹ * ↑u * ((↑u⁻¹ : R) * ↑v * ↑u)
          = (↑u⁻¹ : R) * ↑v⁻¹ * ((↑u : R) * ↑u⁻¹) * ↑v * ↑u := by simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * ((↑v⁻¹ : R) * ↑v) * ↑u := by simp [mul_assoc]
        _ = 1 := by simp
    · calc (↑u⁻¹ : R) * ↑v * ↑u = (↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u := by rw [hB.unit_spec]

/-- For `‖β‖ < 1`, the spectrum of `conjCosineOp β` equals `[-1, 1]`. -/
theorem spectrum_conjCosineOp {β : ℂ} (hβ : ‖β‖ < 1) :
    spectrum ℂ (conjCosineOp β) = unitIntervalComplex := by
  rw [conjCosineOp_eq_of_norm_lt_one hβ]
  change spectrum ℂ
    (↑(linearSymbolUnitLocal hβ)⁻¹ * TauCeti.toeplitz realPartCoordSymbol *
      ↑(linearSymbolUnitLocal hβ)) = _
  rw [spectrum_conj_local, spectrum_toeplitz_realPartCoordSymbol]

end RealPartSpectrum

/-! ### Self-adjoint resolvent norm identity -/

section SelfAdjointResolvent

/-- For a self-adjoint operator `T` on a complex Hilbert space and `z ∉ σ(T)`, the resolvent norm
equals the reciprocal distance `dist(z, σ(T))⁻¹`. -/
theorem norm_resolvent_eq_inv_infDist_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : z ∉ spectrum ℂ T) :
    ‖resolvent T z‖ = (Metric.infDist z (spectrum ℂ T))⁻¹ := by
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have hres0 : resolvent T z = 0 := Subsingleton.elim _ _
    have hemp : spectrum ℂ T = ∅ := by
      ext w
      simp only [spectrum.mem_iff, mem_empty_iff_false, iff_false, not_not]
      have h1 : algebraMap ℂ (H →L[ℂ] H) w - T = 1 := Subsingleton.elim _ _
      rw [h1]
      exact isUnit_one
    rw [hres0, norm_zero, hemp, Metric.infDist_empty, inv_zero]
  · have hz_res : z ∈ resolventSet ℂ T :=
      spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp hz)
    let u : (H →L[ℂ] H)ˣ := hz_res.unit
    have hR_eq : resolvent T z = (↑u⁻¹ : H →L[ℂ] H) := spectrum.resolvent_eq hz_res
    have hcomm_u : Commute ((star u : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) (u : H →L[ℂ] H) := by
      have hstar_u : ((star u : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) =
          algebraMap ℂ (H →L[ℂ] H) (star z) - T := by
        change star (u : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) (star z) - T
        rw [hz_res.unit_spec, star_sub, hT.star_eq, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, star_smul, star_one]
      rw [hstar_u, hz_res.unit_spec]
      have hc1 : Commute (algebraMap ℂ (H →L[ℂ] H) (star z)) (algebraMap ℂ (H →L[ℂ] H) z) :=
        Algebra.commutes (star z) (algebraMap ℂ (H →L[ℂ] H) z)
      have hc2 : Commute (algebraMap ℂ (H →L[ℂ] H) (star z)) T := Algebra.commutes (star z) T
      have hc3 : Commute T (algebraMap ℂ (H →L[ℂ] H) z) := (Algebra.commutes z T).symm
      exact (hc1.sub_right hc2).sub_left (hc3.sub_right (Commute.refl T))
    have hstar_unit : (↑(star u)⁻¹ : H →L[ℂ] H) = star (↑u⁻¹ : H →L[ℂ] H) := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      change star (u : H →L[ℂ] H) * star (↑u⁻¹ : H →L[ℂ] H) = 1
      rw [← star_mul, Units.inv_mul, star_one]
    have hR_norm : IsStarNormal (resolvent T z) := by
      refine ⟨?_⟩
      rw [hR_eq, ← hstar_unit]
      exact hcomm_u.units_inv_left.units_inv_right
    have hspec_mem : ∀ μ ∈ spectrum ℂ T, (z - μ)⁻¹ ∈ spectrum ℂ (resolvent T z) := by
      intro μ hμ
      have hsub_mem : z - μ ∈ spectrum ℂ (u : H →L[ℂ] H) := by
        rw [spectrum.mem_iff]
        have heq : algebraMap ℂ (H →L[ℂ] H) (z - μ) - (u : H →L[ℂ] H) =
            -(algebraMap ℂ (H →L[ℂ] H) μ - T) := by
          rw [map_sub, hz_res.unit_spec]
          abel
        rw [heq, IsUnit.neg_iff]
        exact spectrum.mem_iff.mp hμ
      rw [hR_eq]
      exact spectrum.inv₀_mem_inv_iff.mpr hsub_mem
    have hspec_inv : ∀ w ∈ spectrum ℂ (resolvent T z), w ≠ 0 ∧ z - w⁻¹ ∈ spectrum ℂ T := by
      intro w hw
      have hw_ne : w ≠ 0 := by
        rintro rfl
        rw [hR_eq, spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hw
        exact hw (Units.isUnit u⁻¹)
      refine ⟨hw_ne, ?_⟩
      rw [hR_eq, ← inv_inv w] at hw
      have hwinv : w⁻¹ ∈ spectrum ℂ (u : H →L[ℂ] H) := spectrum.inv₀_mem_inv_iff.mp hw
      rw [spectrum.mem_iff] at hwinv ⊢
      have heq : algebraMap ℂ (H →L[ℂ] H) (z - w⁻¹) - T =
          -(algebraMap ℂ (H →L[ℂ] H) w⁻¹ - (u : H →L[ℂ] H)) := by
        rw [map_sub, hz_res.unit_spec]
        abel
      rwa [heq, IsUnit.neg_iff]
    obtain ⟨μ₀, hμ₀_mem, hμ₀_dist⟩ :=
      (spectrum.isCompact T).exists_infDist_eq_dist (spectrum.nonempty T) z
    have hdist_pos : 0 < Metric.infDist z (spectrum ℂ T) := by
      rw [hμ₀_dist, dist_pos]
      rintro rfl
      exact hz hμ₀_mem
    refine le_antisymm ?_ ?_
    · have hsr_le : spectralRadius ℂ (resolvent T z) ≤
          ENNReal.ofReal ((Metric.infDist z (spectrum ℂ T))⁻¹) := by
        rw [spectralRadius]
        refine iSup₂_le fun w hw ↦ ?_
        rw [quasispectrum_eq_spectrum_union_zero] at hw
        rcases hw with hw | rfl
        · obtain ⟨hw_ne, hsub_spec⟩ := hspec_inv w hw
          have hd_le : Metric.infDist z (spectrum ℂ T) ≤ ‖w⁻¹‖ := by
            calc Metric.infDist z (spectrum ℂ T) ≤ dist z (z - w⁻¹) :=
                  Metric.infDist_le_dist_of_mem hsub_spec
              _ = ‖w⁻¹‖ := by rw [dist_eq_norm, sub_sub_cancel]
          have hw_le : ‖w‖ ≤ (Metric.infDist z (spectrum ℂ T))⁻¹ := by
            rw [norm_inv] at hd_le
            exact (le_inv_comm₀ hdist_pos (norm_pos_iff.mpr hw_ne)).mp hd_le
          rw [← eNorm_eq_nnNorm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hw_le
        · simp
      have hnn := hR_norm.spectralRadius_eq_nnNorm
      rw [hnn, ← eNorm_eq_nnNorm, ← ofReal_norm] at hsr_le
      exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hdist_pos.le)).mp hsr_le
    · have hle := spectrum.norm_le_norm_of_mem (hspec_mem μ₀ hμ₀_mem)
      rwa [norm_inv, ← dist_eq_norm, ← hμ₀_dist] at hle

/-- For `z ∉ [-1, 1]`, the resolvent norm of `T_{(z+\bar{z})/2}` equals `dist(z, [-1, 1])⁻¹`. -/
theorem norm_resolvent_toeplitz_realPartCoordSymbol {z : ℂ} (hz : z ∉ unitIntervalComplex) :
    ‖resolvent (TauCeti.toeplitz realPartCoordSymbol) z‖ =
      (Metric.infDist z unitIntervalComplex)⁻¹ := by
  have hz' : z ∉ spectrum ℂ (TauCeti.toeplitz realPartCoordSymbol) := by
    rwa [spectrum_toeplitz_realPartCoordSymbol]
  rw [norm_resolvent_eq_inv_infDist_of_isSelfAdjoint isSelfAdjoint_toeplitz_realPartCoordSymbol hz',
    spectrum_toeplitz_realPartCoordSymbol]

end SelfAdjointResolvent

/-! ### Section 6.2: Resolvent bounds for `conjCosineOp β` -/

section CosineResolventBounds

/-- **Proposition 6.5.** For `‖β‖ < 1`, the Kreiss-Ritt resolvent constant of `conjCosineOp β`
satisfies `1 ≤ P(conjCosineOp β)`. -/
theorem one_le_kreissResolventBound_conjCosineOp {β : ℂ} (hβ : ‖β‖ < 1) :
    1 ≤ kreissResolventBound (conjCosineOp β) := by
  refine one_le_kreissResolventBound (conjCosineOp β) ?_
  rw [spectrum_conjCosineOp hβ]
  rintro _ ⟨t, ht, rfl⟩
  simp [Metric.mem_closedBall, dist_zero_right, abs_le.mpr ht]

/-- **Proposition 6.6 (ENNReal form).** For `‖β‖ < 1`,
`M(conjCosineOp β) ≤ 2e P(conjCosineOp β)^2`. -/
theorem powerBound_le_two_mul_exp_mul_kreissResolventBound_conjCosineOp_sq {β : ℂ}
    (hβ : ‖β‖ < 1) :
    powerBound (conjCosineOp β) ≤
      ENNReal.ofReal (2 * Real.exp 1) * kreissResolventBound (conjCosineOp β) ^ 2 :=
  powerBound_le_two_mul_exp_mul_kreissResolventBound_sq (spectrum_conjCosineOp hβ)

/-- **Proposition 6.6 (real form).** For `‖β‖ < 1` and `P(conjCosineOp β) < ∞`,
`√(M(conjCosineOp β) / (2e)) ≤ P(conjCosineOp β)`. -/
theorem sqrt_toReal_powerBound_div_le_toReal_kreissResolventBound_conjCosineOp {β : ℂ}
    (hβ : ‖β‖ < 1) (hP : kreissResolventBound (conjCosineOp β) < ⊤) :
    Real.sqrt ((powerBound (conjCosineOp β)).toReal / (2 * Real.exp 1)) ≤
      (kreissResolventBound (conjCosineOp β)).toReal :=
  sqrt_toReal_powerBound_div_le_toReal_kreissResolventBound (spectrum_conjCosineOp hβ) hP

private theorem resolvent_conj_local {R : Type*} [Ring R] [Algebra ℂ R]
    (u : Rˣ) (B : R) (z : ℂ) :
    resolvent (↑u⁻¹ * B * ↑u) z = ↑u⁻¹ * resolvent B z * ↑u := by
  have hconj :
      algebraMap ℂ R z - ↑u⁻¹ * B * ↑u =
        ↑u⁻¹ * (algebraMap ℂ R z - B) * ↑u := by
    calc algebraMap ℂ R z - ↑u⁻¹ * B * ↑u
        = (↑u⁻¹ * ↑u) * algebraMap ℂ R z - ↑u⁻¹ * B * ↑u := by simp
      _ = ↑u⁻¹ * (algebraMap ℂ R z * ↑u) - ↑u⁻¹ * B * ↑u := by
          rw [mul_assoc, Algebra.commutes z (u : R)]
      _ = ↑u⁻¹ * (algebraMap ℂ R z - B) * ↑u := by rw [← mul_assoc, ← sub_mul, ← mul_sub]
  change Ring.inverse (algebraMap ℂ R z - ↑u⁻¹ * B * ↑u) =
    ↑u⁻¹ * Ring.inverse (algebraMap ℂ R z - B) * ↑u
  rw [hconj]
  by_cases hx : IsUnit (algebraMap ℂ R z - B)
  · let v := hx.unit
    have h1 :
        (↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u * ((↑u⁻¹ : R) * ↑v⁻¹ * ↑u) = 1 := by
      calc (↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u * ((↑u⁻¹ : R) * ↑v⁻¹ * ↑u)
          = (↑u⁻¹ : R) * ↑v * ((↑u : R) * ↑u⁻¹) * ↑v⁻¹ * ↑u := by
              rw [hx.unit_spec]; simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * ((↑v : R) * ↑v⁻¹) * ↑u := by simp [mul_assoc]
        _ = 1 := by simp
    have h2 :
        (↑u⁻¹ : R) * ↑v⁻¹ * ↑u * ((↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u) = 1 := by
      calc (↑u⁻¹ : R) * ↑v⁻¹ * ↑u * ((↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u)
          = (↑u⁻¹ : R) * ↑v⁻¹ * ((↑u : R) * ↑u⁻¹) * ↑v * ↑u := by
              rw [hx.unit_spec]; simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * ((↑v⁻¹ : R) * ↑v) * ↑u := by simp [mul_assoc]
        _ = 1 := by simp
    let w : Rˣ :=
      ⟨(↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u, (↑u⁻¹ : R) * ↑v⁻¹ * ↑u, h1, h2⟩
    have hw :
        Ring.inverse ((↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u) = (↑w⁻¹ : R) :=
      Ring.inverse_unit w
    have hv :
        Ring.inverse (algebraMap ℂ R z - B) = (↑v⁻¹ : R) := by
      rw [← hx.unit_spec, Ring.inverse_unit]
    rw [hw, hv]
    rfl
  · have hnx : ¬ IsUnit ((↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u) := by
      intro hux
      apply hx
      let w := hux.unit
      have h1 : (↑u : R) * ↑w * ↑u⁻¹ * ((↑u : R) * ↑w⁻¹ * ↑u⁻¹) = 1 := by
        calc (↑u : R) * ↑w * ↑u⁻¹ * ((↑u : R) * ↑w⁻¹ * ↑u⁻¹)
            = (↑u : R) * ↑w * ((↑u⁻¹ : R) * ↑u) * ↑w⁻¹ * ↑u⁻¹ := by simp only [mul_assoc]
          _ = (↑u : R) * ((↑w : R) * ↑w⁻¹) * ↑u⁻¹ := by simp [mul_assoc]
          _ = 1 := by simp
      have h2 : (↑u : R) * ↑w⁻¹ * ↑u⁻¹ * ((↑u : R) * ↑w * ↑u⁻¹) = 1 := by
        calc (↑u : R) * ↑w⁻¹ * ↑u⁻¹ * ((↑u : R) * ↑w * ↑u⁻¹)
            = (↑u : R) * ↑w⁻¹ * ((↑u⁻¹ : R) * ↑u) * ↑w * ↑u⁻¹ := by simp only [mul_assoc]
          _ = (↑u : R) * ((↑w⁻¹ : R) * ↑w) * ↑u⁻¹ := by simp [mul_assoc]
          _ = 1 := by simp
      refine ⟨⟨(↑u : R) * ↑w * ↑u⁻¹, (↑u : R) * ↑w⁻¹ * ↑u⁻¹, h1, h2⟩, ?_⟩
      calc (↑u : R) * ↑w * ↑u⁻¹
          = (↑u : R) * ((↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u) * ↑u⁻¹ := by
              rw [hux.unit_spec]
        _ = ((↑u : R) * ↑u⁻¹) * (algebraMap ℂ R z - B) * ((↑u : R) * ↑u⁻¹) := by
              simp only [mul_assoc]
        _ = algebraMap ℂ R z - B := by simp
    rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hnx, mul_zero, zero_mul]

/-- **Proposition 6.7.** For `‖β‖ < 1`, the Kreiss-Ritt resolvent constant of `conjCosineOp β`
satisfies `P(conjCosineOp β) ≤ (1 + ‖β‖) / (1 - ‖β‖)`. -/
theorem kreissResolventBound_conjCosineOp_le {β : ℂ} (hβ : ‖β‖ < 1) :
    kreissResolventBound (conjCosineOp β) ≤ ENNReal.ofReal ((1 + ‖β‖) / (1 - ‖β‖)) := by
  refine kreissResolventBound_le_iff.mpr fun z hz ↦ ?_
  have hz_not : z ∉ unitIntervalComplex := by
    rintro ⟨t, ht, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [abs_le.mpr ht]
  have h0_mem : (0 : ℂ) ∈ unitIntervalComplex := ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
  have hd_pos : 0 < Metric.infDist z unitIntervalComplex := by
    refine (sub_pos.mpr hz).trans_le ?_
    refine sub_one_le_infDist_of_subset_closedBall ⟨(0 : ℂ), h0_mem⟩ ?_ z
    rintro _ ⟨t, ht, rfl⟩
    simp [Metric.mem_closedBall, dist_zero_right, abs_le.mpr ht]
  have hres_eq :
      resolvent (conjCosineOp β) z =
        TauCeti.toeplitz (invLinearSymbol β) *
          resolvent (TauCeti.toeplitz realPartCoordSymbol) z *
          TauCeti.toeplitz (linearSymbol β) := by
    rw [conjCosineOp_eq_of_norm_lt_one hβ]
    exact resolvent_conj_local (linearSymbolUnitLocal hβ)
      (TauCeti.toeplitz realPartCoordSymbol) z
  have hres_norm :
      ‖resolvent (conjCosineOp β) z‖ ≤
        ((1 + ‖β‖) / (1 - ‖β‖)) * (Metric.infDist z unitIntervalComplex)⁻¹ := by
    rw [hres_eq]
    calc ‖TauCeti.toeplitz (invLinearSymbol β) *
            resolvent (TauCeti.toeplitz realPartCoordSymbol) z *
            TauCeti.toeplitz (linearSymbol β)‖
        ≤ ‖TauCeti.toeplitz (invLinearSymbol β)‖ *
            ‖resolvent (TauCeti.toeplitz realPartCoordSymbol) z‖ *
            ‖TauCeti.toeplitz (linearSymbol β)‖ := by grw [norm_mul_le, norm_mul_le]
      _ = (1 - ‖β‖)⁻¹ * (Metric.infDist z unitIntervalComplex)⁻¹ * (1 + ‖β‖) := by
          rw [norm_toeplitz_invLinearSymbol hβ, norm_toeplitz_linearSymbol β,
            norm_resolvent_toeplitz_realPartCoordSymbol hz_not]
      _ = ((1 + ‖β‖) / (1 - ‖β‖)) * (Metric.infDist z unitIntervalComplex)⁻¹ := by
          rw [div_eq_mul_inv]
          ring
  have hmul :
      Metric.infDist z (spectrum ℂ (conjCosineOp β)) * ‖resolvent (conjCosineOp β) z‖ ≤
        (1 + ‖β‖) / (1 - ‖β‖) := by
    rw [spectrum_conjCosineOp hβ]
    calc Metric.infDist z unitIntervalComplex * ‖resolvent (conjCosineOp β) z‖
        ≤ Metric.infDist z unitIntervalComplex *
            (((1 + ‖β‖) / (1 - ‖β‖)) * (Metric.infDist z unitIntervalComplex)⁻¹) :=
          mul_le_mul_of_nonneg_left hres_norm hd_pos.le
      _ = ((1 + ‖β‖) / (1 - ‖β‖)) *
            (Metric.infDist z unitIntervalComplex * (Metric.infDist z unitIntervalComplex)⁻¹) := by
          ring
      _ = (1 + ‖β‖) / (1 - ‖β‖) := by rw [mul_inv_cancel₀ hd_pos.ne', mul_one]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul Metric.infDist_nonneg]
  exact ENNReal.ofReal_le_ofReal hmul

/-- For `‖β‖ < 1`, the Kreiss-Ritt resolvent constant `P(conjCosineOp β)` is finite. -/
theorem kreissResolventBound_conjCosineOp_lt_top {β : ℂ} (hβ : ‖β‖ < 1) :
    kreissResolventBound (conjCosineOp β) < ⊤ :=
  (kreissResolventBound_conjCosineOp_le hβ).trans_lt ENNReal.ofReal_lt_top

end CosineResolventBounds

end Papers.arxiv_2309_01759
