module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Gabriel Farcas, Rayomand P. Gundevia,
   Ramakanth Munipalli, Karen E. Willcox, "Domain decomposition for data-driven reduced modeling
   of large-scale systems", arXiv:2311.00883 (v2), https://arxiv.org/abs/2311.00883v2, DOI:
   https://doi.org/10.2514/1.J063715. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Papers.arxiv_2311_00883.DomainDecomp
public import Papers.arxiv_2311_00883.Reconstruction
public import Papers.arxiv_2311_00883.SingleDomain

/-!
# Variable Scaling, Annular Sector Geometry, Dimension Bounds, and Error Metrics

This module formalizes the variable-wise snapshot preprocessing, annular overlapping sector
geometry, operator-dimension admissibility bounds, POD retained energy ratio bridge, and
spatio-temporal error metrics for the three-dimensional rotating detonation rocket engine (RDRE)
demonstration of `arXiv:2311.00883v2` under standard Lean axioms:

1. **RDRE dimensions and variable-wise centering & scaling**: the `n_s = 18`, `n_x = 4,204,200`,
   `n = 75,675,600` degree-of-freedom factorization and `375 + 126 = 501` training/prediction
   snapshot split; training-horizon temporal mean field `temporalMeanField`, centered snapshots
   `centerSnapshots` (zero temporal sum and shift invariance), variable-wise maximum absolute
   centered amplitude `varMaxAbs`, `[-1, 1]`-bounded scaling `scaleByMaxAbs` (attaining `1` on
   temporally varying fields), standard-deviation scaling `varStdDev` / `scaleByStdDev` (unit
   empirical mean-square), and unconditional affine recovery via `unscaleSnapshots`.
2. **Annular sector decomposition and injector-pair angular coverage**: dyadic wave-aligned sector
   counts `annularSectorCount η N = 2^η * N`, uniform `M`-injector-pair angular spacing
   `injectorAngularPitch M = 2π / M`, minimum overlap extent `minOverlapAngle M = 4π / M`, the
   sharp angular lattice coverage theorem proving that every overlap interval `[θ₀, θ₀ + δ]` of
   width `δ ≥ 4π / M` contains injector-pair angles in both adjacent sector halves (hence at least
   two distinct injector pairs `m₁ < m₂`), sharpness for `δ < 4π / M`, and total overlapping
   angular measure `2π + k δ > 2π` (`22π / 9` for `k = 4, δ = π / 9`).
3. **DD-`k` per-row coefficient counts and sharp maximum reduced dimensions**: general subdomain
   row parameter count `ddSubdomainRowCoeffCount`, uniform `d`-neighbor count
   `ddUniformRowCoeffCount`, 2-neighbor periodic-ring count `ddRingRowCoeffCount`, exact algebraic
   characterizations `ddRingRowCoeffCount r ≤ 374 ↔ r ≤ 24` and `≤ 375 ↔ r ≤ 24` (`IsGreatest`),
   unrestricted SD OpInf maximum `r = 25` vs. even and joint SD/DD-`4` `r = 24` maxima, and
   Remark 5 doubled DD-`4` (`2 * ddRingRowCoeffCount r ≤ 374 ↔ r ≤ 16`) and full 2-neighbor
   symmetric quadratic-coupling (`ddSubdomainQuadCplRowCoeffCount` -> `3 * sdRowCoeffCount r ≤`
   `374 ↔ r ≤ 14`) bounds.
4. **POD retained energy bridge and relative error conservation**: exact identification of thin-SVD
   Frobenius captured, residual, total, and relative retained energy with `ReducedOrder` energy
   functionals; squared relative `L₂` error `sqRelL2Error`; pointwise relative error
   `pointwiseRelError` and its 4-bin spatio-temporal partition (`errBinLe5`, `errBin5To10`,
   `errBin10To20`, `errBinGt20`) with exact cardinality conservation and large-to-small error
   transfer; and a multi-scale (`n_s = 2, n_x = 3, n_t = 3`) benchmark.

## Main declarations

- `Papers.arxiv_2311_00883.rdreStateVars`, `Papers.arxiv_2311_00883.rdreSpatialDofs`,
  `Papers.arxiv_2311_00883.rdreTotalDofs`, `Papers.arxiv_2311_00883.rdreTrainSnapshots`,
  `Papers.arxiv_2311_00883.rdrePredSnapshots`, `Papers.arxiv_2311_00883.rdreTotalSnapshots`.
- `Papers.arxiv_2311_00883.temporalMeanField`, `Papers.arxiv_2311_00883.centerSnapshots`,
  `Papers.arxiv_2311_00883.varMaxAbs`, `Papers.arxiv_2311_00883.scaleByMaxAbs`,
  `Papers.arxiv_2311_00883.unscaleSnapshots`, `Papers.arxiv_2311_00883.varStdDev`,
  `Papers.arxiv_2311_00883.scaleByStdDev`, `Papers.arxiv_2311_00883.scaleByMaxAbs_mem_Icc`,
  `Papers.arxiv_2311_00883.unscaleSnapshots_scaleByMaxAbs`,
  `Papers.arxiv_2311_00883.unscaleSnapshots_scaleByStdDev`.
- `Papers.arxiv_2311_00883.annularSectorCount`, `Papers.arxiv_2311_00883.injectorAngularPitch`,
  `Papers.arxiv_2311_00883.minOverlapAngle`,
  `Papers.arxiv_2311_00883.exists_two_injectorPairAngles_mem_overlap`,
  `Papers.arxiv_2311_00883.overlappingSectorTotalAngle`.
- `Papers.arxiv_2311_00883.ddSubdomainRowCoeffCount`,
  `Papers.arxiv_2311_00883.ddUniformRowCoeffCount`,
  `Papers.arxiv_2311_00883.ddRingRowCoeffCount`,
  `Papers.arxiv_2311_00883.ddSubdomainRowCoeffCount_periodicRingAdj_four`,
  `Papers.arxiv_2311_00883.isGreatest_ddRingRowCoeffCount_374`,
  `Papers.arxiv_2311_00883.isGreatest_sdRowCoeffCount_374`,
  `Papers.arxiv_2311_00883.not_isGreatest_sdRowCoeffCount_374_24`,
  `Papers.arxiv_2311_00883.exists_injective_sdSymDesignMatrix_r25_374`,
  `Papers.arxiv_2311_00883.exists_injective_sdSymDesignMatrix_shiftLeft_r25_375`,
  `Papers.arxiv_2311_00883.exists_fom_injective_sdSymDesignMatrix_r25_375`,
  `Papers.arxiv_2311_00883.isGreatest_even_sdRowCoeffCount_374`,
  `Papers.arxiv_2311_00883.isGreatest_joint_sd_dd4_rowCoeffCount_374`,
  `Papers.arxiv_2311_00883.ddSubdomainQuadCplRowCoeffCount_periodicRingAdj_four`,
  `Papers.arxiv_2311_00883.two_mul_ddRingRowCoeffCount_le_three_mul_sdRowCoeffCount`,
  `Papers.arxiv_2311_00883.isGreatest_two_mul_ddRingRowCoeffCount_374`,
  `Papers.arxiv_2311_00883.isGreatest_three_mul_sdRowCoeffCount_374`.
- `Papers.arxiv_2311_00883.IsThinSVD.frobenius_podEnergyRatio_eq`,
  `Papers.arxiv_2311_00883.sqRelL2Error`, `Papers.arxiv_2311_00883.pointwiseRelError`,
  `Papers.arxiv_2311_00883.errBinLe5`, `Papers.arxiv_2311_00883.errBin5To10`,
  `Papers.arxiv_2311_00883.errBin10To20`, `Papers.arxiv_2311_00883.errBinGt20`,
  `Papers.arxiv_2311_00883.sum_card_errBins`,
  `Papers.arxiv_2311_00883.errBins_small_gain_eq_large_drop`.

## Source correspondence

- `\label{sec:results}`, `\label{eq:RDE_state_vars}` (`DD_OpInf_final.tex`, lines 339–403):
  `rdreStateVars`, `rdreSpatialDofs`, `rdreTotalDofs`, `rdreTrainSnapshots`, `rdrePredSnapshots`,
  `rdreTotalSnapshots`, `temporalMeanField`, `centerSnapshots`, `varMaxAbs`, `scaleByMaxAbs`,
  `unscaleSnapshots`, `varStdDev`, `scaleByStdDev`. Note that Eq. (11) (`\label{eq:RDE_state_vars}`,
  line 375) prints $w_{\mathrm{CH_4}}$ twice among the 12 species mass-fraction symbols in the
  $n_s = 18$ state-variable list.
- `\label{subsec:RDE_results}`, `\label{fig:RDE_DD_split}` (`DD_OpInf_final.tex`, lines 418–439):
  `annularSectorCount`, `injectorAngularPitch`, `minOverlapAngle`,
  `exists_injectorPairAngle_mem_left_pitch`, `exists_injectorPairAngle_mem_right_pitch`,
  `exists_two_injectorPairAngles_mem_overlap`,
  `exists_theta_not_two_injectorPairAngles_of_lt_minOverlapAngle`, `overlappingSectorTotalAngle`.
- `\label{subsec:RDE_results}` (`DD_OpInf_final.tex`, lines 450–459): `ddSubdomainRowCoeffCount`,
  `ddUniformRowCoeffCount`, `ddRingRowCoeffCount`,
  `ddSubdomainRowCoeffCount_periodicRingAdj_four`, `ddRingRowCoeffCount_le_374_iff`,
  `ddRingRowCoeffCount_le_375_iff`, `isGreatest_ddRingRowCoeffCount_374`,
  `isGreatest_ddRingRowCoeffCount_375`, `strictMono_sdRowCoeffCount`, `sdRowCoeffCount_le_374_iff`,
  `sdRowCoeffCount_le_375_iff`, `isGreatest_sdRowCoeffCount_374`, `isGreatest_sdRowCoeffCount_375`,
  `not_isGreatest_sdRowCoeffCount_374_24`, `not_isGreatest_sdRowCoeffCount_375_24`,
  `exists_injective_sdSymDesignMatrix_r25_374`,
  `exists_injective_sdSymDesignMatrix_shiftLeft_r25_375`,
  `exists_fom_injective_sdSymDesignMatrix_r25_375`, `isGreatest_even_sdRowCoeffCount_374`,
  `isGreatest_even_sdRowCoeffCount_375`, `isGreatest_joint_sd_dd4_rowCoeffCount_374`,
  `isGreatest_joint_sd_dd4_rowCoeffCount_375`,
  `ddSubdomainQuadCplRowCoeffCount_periodicRingAdj_four`,
  `two_mul_ddRingRowCoeffCount_le_three_mul_sdRowCoeffCount`,
  `two_mul_ddRingRowCoeffCount_le_374_iff`, `two_mul_ddRingRowCoeffCount_le_375_iff`,
  `isGreatest_two_mul_ddRingRowCoeffCount_374`, `isGreatest_two_mul_ddRingRowCoeffCount_375`,
  `three_mul_sdRowCoeffCount_le_374_iff`, `three_mul_sdRowCoeffCount_le_375_iff`,
  `isGreatest_three_mul_sdRowCoeffCount_374`, `isGreatest_three_mul_sdRowCoeffCount_375`.
- `\label{fig:RDE_SD_svals_and_ret_energy}`,
  `\label{fig:RDE_DD4_pressure_pointwise_rel_err}` (`DD_OpInf_final.tex`, lines 461–473, 525–549):
  `IsThinSVD.frobenius_norm_projectSnapshots_sq_eq_podCapturedEnergy`,
  `IsThinSVD.frobenius_podEnergyRatio_eq`, `sqRelL2Error`, `pointwiseRelError`, `errBinLe5`,
  `errBin5To10`, `errBin10To20`, `errBinGt20`, `sum_card_errBins`,
  `errBins_small_gain_eq_large_drop`, `rdreBenchSnapshots_summary`.

## Formalization Notes

In `DD_OpInf_final.tex` (Section 4.3, lines 450–453 of `arXiv:2311.00883v2`), `r = 24` is stated as
the maximum non-underdetermined reduced dimension for both quadratic SD OpInf and linear-coupling
DD-$4$ OpInf on $n_t = 375$ snapshots (`374` transitions). While `ddRingRowCoeffCount 24 = 372 ≤`
`374 < 400 = ddRingRowCoeffCount 25` gives exact maximum `r = 24` for DD-$4$ OpInf, unrestricted
quadratic SD OpInf has `sdRowCoeffCount 25 = 350 ≤ 374 < 377 = sdRowCoeffCount 26`, giving
unrestricted maximum `r = 25` (`isGreatest_sdRowCoeffCount_374`,
`not_isGreatest_sdRowCoeffCount_374_24`, `exists_injective_sdSymDesignMatrix_r25_374`,
`exists_injective_sdSymDesignMatrix_shiftLeft_r25_375`), whereas `r = 24` is the exact maximum over
even reduced dimensions (`isGreatest_even_sdRowCoeffCount_374`) or as a common reduced dimension for
both SD and DD-$4$ OpInf (`isGreatest_joint_sd_dd4_rowCoeffCount_374`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2311_00883

/-! ### Part 1: RDRE Dimensions and Variable-by-Variable Centering & Scaling -/

/-- Number of transformed physical state variables (`n_s = 18`) in the RDRE combustion chamber
formulation: specific volume, pressure, three velocity components, twelve chemical species mass
fractions, and temperature. -/
def rdreStateVars : ℕ := 18

/-- Definitional value of `rdreStateVars`. -/
theorem rdreStateVars_def : rdreStateVars = 18 := rfl

/-- Number of interpolated spatial grid degrees of freedom (`n_x = 4,204,200`) in the RDRE
combustion chamber domain. -/
def rdreSpatialDofs : ℕ := 4204200

/-- Definitional value of `rdreSpatialDofs`. -/
theorem rdreSpatialDofs_def : rdreSpatialDofs = 4204200 := rfl

/-- Total full-order state dimension (`n = 75,675,600`) across all transformed state variables and
spatial grid points in the RDRE combustion chamber. -/
def rdreTotalDofs : ℕ := 75675600

/-- Definitional value of `rdreTotalDofs`. -/
theorem rdreTotalDofs_def : rdreTotalDofs = 75675600 := rfl

/-- Number of training-horizon snapshots (`n_t = 375`) covering roughly the first three full-cycle
periods of the two-wave RDRE regime. -/
def rdreTrainSnapshots : ℕ := 375

/-- Definitional value of `rdreTrainSnapshots`. -/
theorem rdreTrainSnapshots_def : rdreTrainSnapshots = 375 := rfl

/-- Number of out-of-sample prediction-horizon snapshots (`126`) covering the fourth full cycle. -/
def rdrePredSnapshots : ℕ := 126

/-- Definitional value of `rdrePredSnapshots`. -/
theorem rdrePredSnapshots_def : rdrePredSnapshots = 126 := rfl

/-- Total number of down-sampled high-fidelity LES snapshots (`501`). -/
def rdreTotalSnapshots : ℕ := 501

/-- Definitional value of `rdreTotalSnapshots`. -/
theorem rdreTotalSnapshots_def : rdreTotalSnapshots = 501 := rfl

/-- Exact degree-of-freedom factorization `18 * 4,204,200 = 75,675,600`. -/
theorem rdreStateVars_mul_rdreSpatialDofs : rdreStateVars * rdreSpatialDofs = rdreTotalDofs := by
  norm_num [rdreStateVars, rdreSpatialDofs, rdreTotalDofs]

/-- Canonical bijection indexing `Fin rdreStateVars × Fin rdreSpatialDofs` by
`Fin rdreTotalDofs` via `stateIndexEquiv`. -/
def rdreStateIndexEquiv : Fin rdreStateVars × Fin rdreSpatialDofs ≃ Fin rdreTotalDofs :=
  (stateIndexEquiv rdreStateVars rdreSpatialDofs).trans (finCongr rdreStateVars_mul_rdreSpatialDofs)

/-- Cardinality bridge equating `Fintype.card (Fin rdreStateVars × Fin rdreSpatialDofs)` to
`rdreTotalDofs` via `stateIndexEquiv`. -/
theorem card_rdreStateSpace :
    Fintype.card (Fin rdreStateVars × Fin rdreSpatialDofs) = rdreTotalDofs := by
  rw [Fintype.card_congr (stateIndexEquiv rdreStateVars rdreSpatialDofs), Fintype.card_fin,
    rdreStateVars_mul_rdreSpatialDofs]

/-- Exact snapshot horizon partition `375 + 126 = 501`. -/
theorem rdreTrainSnapshots_add_rdrePredSnapshots :
    rdreTrainSnapshots + rdrePredSnapshots = rdreTotalSnapshots := by
  norm_num [rdreTrainSnapshots, rdrePredSnapshots, rdreTotalSnapshots]

/-- Flattens a three-index multi-variable snapshot tensor `Fin n_s → Fin n_x → Fin n_t → ℝ` into a
snapshot matrix `Matrix (Fin (n_s * n_x)) (Fin n_t) ℝ` using `stateIndexEquiv`. -/
def flattenVarSnapshots {n_s n_x n_t : ℕ} (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) :
    Matrix (Fin (n_s * n_x)) (Fin n_t) ℝ :=
  fun a m ↦ Q ((stateIndexEquiv n_s n_x).symm a).1 ((stateIndexEquiv n_s n_x).symm a).2 m

/-- Definitional formula for `flattenVarSnapshots`. -/
theorem flattenVarSnapshots_def {n_s n_x n_t : ℕ} (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) :
    flattenVarSnapshots Q =
      fun a m ↦ Q ((stateIndexEquiv n_s n_x).symm a).1 ((stateIndexEquiv n_s n_x).symm a).2 m := rfl

/-- Evaluating `flattenVarSnapshots Q` at `stateIndexEquiv n_s n_x (s, x)` recovers `Q s x m`. -/
@[simp, grind =] theorem flattenVarSnapshots_stateIndexEquiv {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) :
    flattenVarSnapshots Q (stateIndexEquiv n_s n_x (s, x)) m = Q s x m := by
  simp [flattenVarSnapshots_def]

/-- Unflattens a snapshot matrix `Matrix (Fin (n_s * n_x)) (Fin n_t) ℝ` back to a multi-variable
snapshot tensor `Fin n_s → Fin n_x → Fin n_t → ℝ` via `stateIndexEquiv`. -/
def unflattenVarSnapshots {n_s n_x n_t : ℕ} (M : Matrix (Fin (n_s * n_x)) (Fin n_t) ℝ) :
    Fin n_s → Fin n_x → Fin n_t → ℝ :=
  fun s x m ↦ M (stateIndexEquiv n_s n_x (s, x)) m

/-- Definitional formula for `unflattenVarSnapshots`. -/
theorem unflattenVarSnapshots_def {n_s n_x n_t : ℕ} (M : Matrix (Fin (n_s * n_x)) (Fin n_t) ℝ) :
    unflattenVarSnapshots M = fun s x m ↦ M (stateIndexEquiv n_s n_x (s, x)) m := rfl

/-- `unflattenVarSnapshots` is a left inverse to `flattenVarSnapshots`. -/
@[simp, grind =] theorem unflattenVarSnapshots_flattenVarSnapshots {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) :
    unflattenVarSnapshots (flattenVarSnapshots Q) = Q := by
  ext s x m; simp [unflattenVarSnapshots_def]

/-- `flattenVarSnapshots` is a right inverse to `unflattenVarSnapshots`. -/
@[simp, grind =] theorem flattenVarSnapshots_unflattenVarSnapshots {n_s n_x n_t : ℕ}
    (M : Matrix (Fin (n_s * n_x)) (Fin n_t) ℝ) :
    flattenVarSnapshots (unflattenVarSnapshots M) = M := by
  ext a m; simp [flattenVarSnapshots_def, unflattenVarSnapshots_def]

/-- Training-horizon temporal mean field `(1 / n_t) ∑_{m=0}^{n_t - 1} Q(s, x, m)` for state
variable `s` at spatial degree of freedom `x`. -/
noncomputable def temporalMeanField {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) : ℝ :=
  (∑ m : Fin n_t, Q s x m) / (n_t : ℝ)

/-- Definitional formula for `temporalMeanField`. -/
theorem temporalMeanField_def {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) :
    temporalMeanField Q s x = (∑ m : Fin n_t, Q s x m) / (n_t : ℝ) := rfl

/-- Temporal mean of a time-independent field `c s x` equals `c s x` when `[NeZero n_t]`. -/
@[simp] theorem temporalMeanField_const {n_s n_x n_t : ℕ} [NeZero n_t]
    (c : Fin n_s → Fin n_x → ℝ) (s : Fin n_s) (x : Fin n_x) :
    temporalMeanField (fun s' x' (_ : Fin n_t) ↦ c s' x') s x = c s x := by
  rw [temporalMeanField_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n_t))]

/-- Adding a time-independent offset `c s x` shifts `temporalMeanField` by `c s x`. -/
theorem temporalMeanField_add_const {n_s n_x n_t : ℕ} [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (c : Fin n_s → Fin n_x → ℝ)
    (s : Fin n_s) (x : Fin n_x) :
    temporalMeanField (fun s' x' m ↦ Q s' x' m + c s' x') s x =
      temporalMeanField Q s x + c s x := by
  rw [temporalMeanField_def, temporalMeanField_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n_t))]

/-- Centered snapshot tensor subtracting the training-horizon temporal mean field variable-by-
variable at each spatial grid point. -/
noncomputable def centerSnapshots {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) : ℝ :=
  Q s x m - temporalMeanField Q s x

/-- Definitional formula for `centerSnapshots`. -/
theorem centerSnapshots_def {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) :
    centerSnapshots Q s x m = Q s x m - temporalMeanField Q s x := rfl

/-- For `[NeZero n_t]`, centered snapshots have zero temporal sum at every `(s, x)`. -/
@[simp, grind =] theorem sum_centerSnapshots_eq_zero {n_s n_x n_t : ℕ} [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) :
    ∑ m : Fin n_t, centerSnapshots Q s x m = 0 := by
  simp only [centerSnapshots_def, temporalMeanField_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n_t)), sub_self]

/-- For `[NeZero n_t]`, the temporal mean field of `centerSnapshots Q` vanishes identically. -/
@[simp, grind =] theorem temporalMeanField_centerSnapshots {n_s n_x n_t : ℕ} [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) :
    temporalMeanField (centerSnapshots Q) s x = 0 := by
  rw [temporalMeanField_def, sum_centerSnapshots_eq_zero, zero_div]

/-- Shift invariance of `centerSnapshots`: adding any time-independent spatial field `c s x` leaves
`centerSnapshots` unchanged. -/
theorem centerSnapshots_add_const {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (c : Fin n_s → Fin n_x → ℝ) :
    centerSnapshots (fun s x m ↦ Q s x m + c s x) = centerSnapshots Q := by
  rcases Nat.eq_zero_or_pos n_t with rfl | hnt
  · ext s x m; exact Fin.elim0 m
  · ext s x m; have : NeZero n_t := ⟨hnt.ne'⟩
    rw [centerSnapshots_def, temporalMeanField_add_const, centerSnapshots_def]; ring

/-- Centering is idempotent: `centerSnapshots (centerSnapshots Q) = centerSnapshots Q`. -/
@[simp, grind =] theorem centerSnapshots_idem {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) :
    centerSnapshots (centerSnapshots Q) = centerSnapshots Q := by
  have heq : centerSnapshots Q = fun s x m ↦ Q s x m + (-temporalMeanField Q s x) := by
    ext s x m; rw [centerSnapshots_def, sub_eq_add_neg]
  conv_lhs => rw [heq]
  exact centerSnapshots_add_const Q (fun s x ↦ -temporalMeanField Q s x)

/-- Variable-wise scalar multiplication commutes with `centerSnapshots`. -/
theorem centerSnapshots_smul {n_s n_x n_t : ℕ} (a : Fin n_s → ℝ)
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) :
    centerSnapshots (fun s' x' m' ↦ a s' * Q s' x' m') s x m = a s * centerSnapshots Q s x m := by
  simp only [centerSnapshots_def, temporalMeanField_def, ← Finset.mul_sum]; ring

/-- For `[NeZero n_t]`, all centered snapshots of variable `s` vanish iff `Q s x` is temporally
constant at every spatial grid point `x`. -/
theorem forall_centerSnapshots_eq_zero_iff_const {n_s n_x n_t : ℕ} [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) :
    (∀ (x : Fin n_x) (m : Fin n_t), centerSnapshots Q s x m = 0) ↔
      ∀ (x : Fin n_x) (m₁ m₂ : Fin n_t), Q s x m₁ = Q s x m₂ := by
  refine ⟨fun h x m₁ m₂ ↦ (sub_eq_zero.mp (h x m₁)).trans (sub_eq_zero.mp (h x m₂)).symm,
    fun h x m ↦ ?_⟩
  have hsum : ∑ k : Fin n_t, Q s x k = (n_t : ℝ) * Q s x m := by
    rw [Finset.sum_congr rfl fun k _ ↦ h x k m, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [centerSnapshots_def, temporalMeanField_def, hsum,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n_t)), sub_self]

/-- Variable-wise maximum absolute centered amplitude
`max_{(x, m)} |Q(s, x, m) - temporalMeanField Q s x|` over the spatial grid and training horizon. -/
noncomputable def varMaxAbs {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n_x × Fin n_t ↦ |centerSnapshots Q s p.1 p.2|)

/-- Definitional formula for `varMaxAbs`. -/
theorem varMaxAbs_def {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) :
    varMaxAbs Q s = Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin n_x × Fin n_t ↦ |centerSnapshots Q s p.1 p.2|) := rfl

/-- Pointwise upper bound `|centerSnapshots Q s x m| ≤ varMaxAbs Q s`. -/
theorem abs_centerSnapshots_le_varMaxAbs {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) :
    |centerSnapshots Q s x m| ≤ varMaxAbs Q s :=
  Finset.le_sup' (fun p : Fin n_x × Fin n_t ↦ |centerSnapshots Q s p.1 p.2|)
    (Finset.mem_univ (x, m))

/-- `varMaxAbs Q s` is always nonnegative. -/
theorem varMaxAbs_nonneg {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) : 0 ≤ varMaxAbs Q s :=
  (abs_nonneg (centerSnapshots Q s 0 0)).trans (abs_centerSnapshots_le_varMaxAbs Q s 0 0)

/-- Attainment of `varMaxAbs`: there exist `(x, m)` at which `|centerSnapshots Q s x m|` equals
`varMaxAbs Q s`. -/
theorem exists_abs_centerSnapshots_eq_varMaxAbs {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) :
    ∃ (x : Fin n_x) (m : Fin n_t), |centerSnapshots Q s x m| = varMaxAbs Q s := by
  obtain ⟨⟨x, m⟩, _, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Fin n_x × Fin n_t ↦ |centerSnapshots Q s p.1 p.2|)
  exact ⟨x, m, heq.symm⟩

/-- `varMaxAbs Q s = 0` iff every centered entry of state variable `s` vanishes. -/
theorem varMaxAbs_eq_zero_iff {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) :
    varMaxAbs Q s = 0 ↔ ∀ (x : Fin n_x) (m : Fin n_t), centerSnapshots Q s x m = 0 :=
  ⟨fun h x m ↦ abs_eq_zero.mp (le_antisymm ((abs_centerSnapshots_le_varMaxAbs Q s x m).trans_eq h)
    (abs_nonneg _)), fun h ↦ le_antisymm (Finset.sup'_le _ _ fun p _ ↦ by simp [h p.1 p.2])
    (varMaxAbs_nonneg Q s)⟩

/-- `varMaxAbs Q s = 0` iff `Q s x` is temporally constant across all training snapshots at every
spatial grid point `x`. -/
theorem varMaxAbs_eq_zero_iff_const {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) :
    varMaxAbs Q s = 0 ↔ ∀ (x : Fin n_x) (m₁ m₂ : Fin n_t), Q s x m₁ = Q s x m₂ :=
  (varMaxAbs_eq_zero_iff Q s).trans (forall_centerSnapshots_eq_zero_iff_const Q s)

/-- Shift invariance of `varMaxAbs` under time-independent spatial offsets. -/
theorem varMaxAbs_add_const {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (c : Fin n_s → Fin n_x → ℝ) (s : Fin n_s) :
    varMaxAbs (fun s' x m ↦ Q s' x m + c s' x) s = varMaxAbs Q s := by
  simp only [varMaxAbs_def, centerSnapshots_add_const]

/-- Variable-wise centered-and-scaled snapshot tensor normalized by `varMaxAbs Q s` (mapping
temporally constant variables cleanly to `0`). -/
noncomputable def scaleByMaxAbs {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) : ℝ :=
  if varMaxAbs Q s = 0 then 0 else centerSnapshots Q s x m / varMaxAbs Q s

/-- Definitional formula for `scaleByMaxAbs`. -/
theorem scaleByMaxAbs_def {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) :
    scaleByMaxAbs Q s x m =
      if varMaxAbs Q s = 0 then 0 else centerSnapshots Q s x m / varMaxAbs Q s := rfl

/-- Affine unscaling operator `mean(s, x) + scale(s) * Q_scaled(s, x, m)` mapping scaled variables
back to original physical coordinates. -/
def unscaleSnapshots {n_s n_x n_t : ℕ} (mean : Fin n_s → Fin n_x → ℝ) (scale : Fin n_s → ℝ)
    (Q_scaled : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) : ℝ :=
  mean s x + scale s * Q_scaled s x m

/-- Definitional formula for `unscaleSnapshots`. -/
theorem unscaleSnapshots_def {n_s n_x n_t : ℕ} (mean : Fin n_s → Fin n_x → ℝ)
    (scale : Fin n_s → ℝ) (Q_scaled : Fin n_s → Fin n_x → Fin n_t → ℝ)
    (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) :
    unscaleSnapshots mean scale Q_scaled s x m = mean s x + scale s * Q_scaled s x m := rfl

/-- Unconditional unit-magnitude bound `|scaleByMaxAbs Q s x m| ≤ 1`. -/
theorem abs_scaleByMaxAbs_le_one {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) :
    |scaleByMaxAbs Q s x m| ≤ 1 := by
  rw [scaleByMaxAbs_def]; split_ifs with h0
  · norm_num
  · have hpos : 0 < varMaxAbs Q s := lt_of_le_of_ne (varMaxAbs_nonneg Q s) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_one hpos).mpr (abs_centerSnapshots_le_varMaxAbs Q s x m)

/-- **Unconditional `[-1, 1]` range bound for max-abs scaled snapshots:** every entry of
`scaleByMaxAbs Q` lies in `[-1, 1]`. -/
theorem scaleByMaxAbs_mem_Icc {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) :
    -1 ≤ scaleByMaxAbs Q s x m ∧ scaleByMaxAbs Q s x m ≤ 1 :=
  abs_le.mp (abs_scaleByMaxAbs_le_one Q s x m)

/-- Every entry of the flattened scaled snapshot matrix `flattenVarSnapshots (scaleByMaxAbs Q)`
lies in `[-1, 1]`. -/
theorem flattenVarSnapshots_scaleByMaxAbs_mem_Icc {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (a : Fin (n_s * n_x)) (m : Fin n_t) :
    flattenVarSnapshots (scaleByMaxAbs Q) a m ∈ Set.Icc (-1 : ℝ) 1 :=
  scaleByMaxAbs_mem_Icc Q _ _ m

/-- **Unconditional zero temporal sum of max-abs scaled snapshots.** -/
@[simp, grind =] theorem sum_scaleByMaxAbs_eq_zero {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) :
    ∑ m : Fin n_t, scaleByMaxAbs Q s x m = 0 := by
  by_cases h0 : varMaxAbs Q s = 0
  · simp [scaleByMaxAbs_def, h0]
  · simp only [scaleByMaxAbs_def, h0, ↓reduceIte, ← Finset.sum_div, sum_centerSnapshots_eq_zero,
      zero_div]

/-- **Sharpness of the `[-1, 1]` bound:** if state variable `s` varies in time at some spatial grid
point (`∃ x m₁ m₂, Q s x m₁ ≠ Q s x m₂`), then `|scaleByMaxAbs Q s x m| = 1` is attained at some
`(x, m)`. -/
theorem exists_abs_scaleByMaxAbs_eq_one {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    {Q : Fin n_s → Fin n_x → Fin n_t → ℝ} {s : Fin n_s}
    (hvar : ∃ (x : Fin n_x) (m₁ m₂ : Fin n_t), Q s x m₁ ≠ Q s x m₂) :
    ∃ (x : Fin n_x) (m : Fin n_t), |scaleByMaxAbs Q s x m| = 1 := by
  have hne : varMaxAbs Q s ≠ 0 := fun h0 ↦ by
    rcases hvar with ⟨x, m₁, m₂, hqm⟩; exact hqm ((varMaxAbs_eq_zero_iff_const Q s).mp h0 x m₁ m₂)
  have hpos : 0 < varMaxAbs Q s := lt_of_le_of_ne (varMaxAbs_nonneg Q s) (Ne.symm hne)
  obtain ⟨x, m, heq⟩ := exists_abs_centerSnapshots_eq_varMaxAbs Q s
  exact ⟨x, m, by simp [scaleByMaxAbs_def, hne, abs_div, heq, abs_of_pos hpos]⟩

private lemma unscaleSnapshots_scale_aux {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (sc : Fin n_s → ℝ)
    (hz : ∀ s, sc s = 0 → ∀ x m, centerSnapshots Q s x m = 0) :
    unscaleSnapshots (temporalMeanField Q) sc
      (fun s x m ↦ if sc s = 0 then 0 else centerSnapshots Q s x m / sc s) = Q := by
  ext s x m; rw [unscaleSnapshots_def]; split_ifs with h0
  · rw [h0, zero_mul, add_zero, ← sub_eq_zero.mp (hz s h0 x m)]
  · rw [mul_div_cancel₀ _ h0, centerSnapshots_def, add_sub_cancel]

/-- **Unconditional exact affine recovery from max-abs centering and scaling:**
`unscaleSnapshots (temporalMeanField Q) (varMaxAbs Q) (scaleByMaxAbs Q) = Q` for every `Q`. -/
@[simp, grind =] theorem unscaleSnapshots_scaleByMaxAbs {n_s n_x n_t : ℕ}
    [NeZero n_x] [NeZero n_t] (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) :
    unscaleSnapshots (temporalMeanField Q) (varMaxAbs Q) (scaleByMaxAbs Q) = Q :=
  unscaleSnapshots_scale_aux Q (varMaxAbs Q) fun s h0 ↦ (varMaxAbs_eq_zero_iff Q s).mp h0

/-- Shift invariance of `scaleByMaxAbs` under time-independent spatial offsets. -/
theorem scaleByMaxAbs_add_const {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (c : Fin n_s → Fin n_x → ℝ) :
    scaleByMaxAbs (fun s x m ↦ Q s x m + c s x) = scaleByMaxAbs Q := by
  ext s x m; simp only [scaleByMaxAbs_def, varMaxAbs_add_const, centerSnapshots_add_const]

/-- Variable-wise empirical standard deviation
`√((1 / (n_x * n_t)) ∑_{x, m} (centerSnapshots Q s x m)²)` of the centered snapshot field. -/
noncomputable def varStdDev {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) : ℝ :=
  Real.sqrt ((∑ x : Fin n_x, ∑ m : Fin n_t, (centerSnapshots Q s x m) ^ 2) / (n_x * n_t : ℝ))

/-- Definitional formula for `varStdDev`. -/
theorem varStdDev_def {n_s n_x n_t : ℕ} (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) :
    varStdDev Q s = Real.sqrt
      ((∑ x : Fin n_x, ∑ m : Fin n_t, (centerSnapshots Q s x m) ^ 2) / (n_x * n_t : ℝ)) := rfl

/-- `varStdDev Q s` is always nonnegative. -/
theorem varStdDev_nonneg {n_s n_x n_t : ℕ} (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) :
    0 ≤ varStdDev Q s := Real.sqrt_nonneg _

/-- Squared empirical standard deviation equals the empirical mean square of `centerSnapshots`. -/
theorem varStdDev_sq {n_s n_x n_t : ℕ} (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) :
    (varStdDev Q s) ^ 2 =
      (∑ x : Fin n_x, ∑ m : Fin n_t, (centerSnapshots Q s x m) ^ 2) / (n_x * n_t : ℝ) :=
  Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg n_x) (Nat.cast_nonneg n_t)))

/-- `varStdDev Q s` never exceeds `varMaxAbs Q s`. -/
theorem varStdDev_le_varMaxAbs {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) : varStdDev Q s ≤ varMaxAbs Q s := by
  have hprod : (0 : ℝ) < n_x * n_t := mul_pos (Nat.cast_pos.mpr (NeZero.pos n_x))
    (Nat.cast_pos.mpr (NeZero.pos n_t))
  have hbound : ∑ x : Fin n_x, ∑ m : Fin n_t, (centerSnapshots Q s x m) ^ 2 ≤
      (n_x * n_t : ℝ) * (varMaxAbs Q s) ^ 2 := by
    calc ∑ x : Fin n_x, ∑ m : Fin n_t, (centerSnapshots Q s x m) ^ 2
        ≤ ∑ _ : Fin n_x, ∑ _ : Fin n_t, (varMaxAbs Q s) ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun m _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_centerSnapshots_le_varMaxAbs Q s x m) 2
      _ = (n_x * n_t : ℝ) * (varMaxAbs Q s) ^ 2 := by simp [mul_assoc]
  rw [varStdDev_def, ← Real.sqrt_sq (varMaxAbs_nonneg Q s)]
  exact Real.sqrt_le_sqrt ((div_le_iff₀ hprod).mpr (by linarith))

/-- For `[NeZero n_x] [NeZero n_t]`, `varStdDev Q s = 0` iff every centered entry of state variable
`s` vanishes. -/
theorem varStdDev_eq_zero_iff {n_s n_x n_t : ℕ} [NeZero n_x] [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) :
    varStdDev Q s = 0 ↔ ∀ (x : Fin n_x) (m : Fin n_t), centerSnapshots Q s x m = 0 := by
  refine ⟨fun h x m ↦ ?_, fun h ↦ by simp [varStdDev_def, h]⟩
  have hsq : (varStdDev Q s) ^ 2 = 0 := by rw [h, sq, zero_mul]
  rw [varStdDev_sq, div_eq_zero_iff] at hsq
  rcases hsq with hsum0 | hden0
  · have hx0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x' _ ↦ Finset.sum_nonneg fun m' _ ↦ sq_nonneg (centerSnapshots Q s x' m'))).mp
        hsum0 x (Finset.mem_univ x)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun m' _ ↦ sq_nonneg (centerSnapshots Q s x m'))).mp hx0 m (Finset.mem_univ m))
  · exact absurd hden0 (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n_x))
      (Nat.cast_ne_zero.mpr (NeZero.ne n_t)))

/-- Shift invariance of `varStdDev` under time-independent spatial offsets. -/
theorem varStdDev_add_const {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (c : Fin n_s → Fin n_x → ℝ) (s : Fin n_s) :
    varStdDev (fun s' x m ↦ Q s' x m + c s' x) s = varStdDev Q s := by
  rw [varStdDev_def, varStdDev_def, centerSnapshots_add_const]

/-- Variable-wise centered-and-scaled snapshot tensor normalized by `varStdDev Q s` (mapping
temporally constant variables cleanly to `0`). -/
noncomputable def scaleByStdDev {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) : ℝ :=
  if varStdDev Q s = 0 then 0 else centerSnapshots Q s x m / varStdDev Q s

/-- Definitional formula for `scaleByStdDev`. -/
theorem scaleByStdDev_def {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) (m : Fin n_t) :
    scaleByStdDev Q s x m =
      if varStdDev Q s = 0 then 0 else centerSnapshots Q s x m / varStdDev Q s := rfl

/-- Zero temporal sum of standard-deviation scaled snapshots for `[NeZero n_t]`. -/
@[simp, grind =] theorem sum_scaleByStdDev_eq_zero {n_s n_x n_t : ℕ} [NeZero n_t]
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (s : Fin n_s) (x : Fin n_x) :
    ∑ m : Fin n_t, scaleByStdDev Q s x m = 0 := by
  by_cases h0 : varStdDev Q s = 0
  · simp [scaleByStdDev_def, h0]
  · simp only [scaleByStdDev_def, h0, ↓reduceIte, ← Finset.sum_div, sum_centerSnapshots_eq_zero,
      zero_div]

/-- **Exact unit empirical mean-square of standard-deviation scaled snapshots** whenever
`varStdDev Q s ≠ 0`. -/
theorem mean_sq_scaleByStdDev_eq_one {n_s n_x n_t : ℕ}
    {Q : Fin n_s → Fin n_x → Fin n_t → ℝ} {s : Fin n_s} (hstd : varStdDev Q s ≠ 0) :
    (∑ x : Fin n_x, ∑ m : Fin n_t, (scaleByStdDev Q s x m) ^ 2) / (n_x * n_t : ℝ) = 1 := by
  have hterm : ∑ x : Fin n_x, ∑ m : Fin n_t, (scaleByStdDev Q s x m) ^ 2 =
      (∑ x : Fin n_x, ∑ m : Fin n_t, (centerSnapshots Q s x m) ^ 2) / (varStdDev Q s) ^ 2 := by
    simp only [scaleByStdDev_def, hstd, ↓reduceIte, div_pow, ← Finset.sum_div]
  rw [hterm, div_right_comm, ← varStdDev_sq Q s, div_self (pow_ne_zero 2 hstd)]

/-- **Unconditional exact affine recovery from standard-deviation centering and scaling:**
`unscaleSnapshots (temporalMeanField Q) (varStdDev Q) (scaleByStdDev Q) = Q` for every `Q`. -/
@[simp, grind =] theorem unscaleSnapshots_scaleByStdDev {n_s n_x n_t : ℕ}
    [NeZero n_x] [NeZero n_t] (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) :
    unscaleSnapshots (temporalMeanField Q) (varStdDev Q) (scaleByStdDev Q) = Q :=
  unscaleSnapshots_scale_aux Q (varStdDev Q) fun s h0 ↦ (varStdDev_eq_zero_iff Q s).mp h0

/-- Shift invariance of `scaleByStdDev` under time-independent spatial offsets. -/
theorem scaleByStdDev_add_const {n_s n_x n_t : ℕ}
    (Q : Fin n_s → Fin n_x → Fin n_t → ℝ) (c : Fin n_s → Fin n_x → ℝ) :
    scaleByStdDev (fun s x m ↦ Q s x m + c s x) = scaleByStdDev Q := by
  ext s x m
  rw [scaleByStdDev_def, scaleByStdDev_def, varStdDev_add_const, centerSnapshots_add_const]

/-! ### Part 2: Annular Sector Geometry `k = 2^η N` and `4π / M` Injector-Pair Coverage -/

/-- Dyadic wave-aligned sector count `k = 2^η * N` for decomposing an annular combustion chamber
with `N` dominant detonation waves at refinement level `η ∈ ℕ`. -/
def annularSectorCount (η N : ℕ) : ℕ := 2 ^ η * N

/-- Definitional formula for `annularSectorCount`. -/
theorem annularSectorCount_def (η N : ℕ) : annularSectorCount η N = 2 ^ η * N := rfl

/-- At base refinement `η = 0`, `annularSectorCount 0 N = N`. -/
@[simp, grind =] theorem annularSectorCount_zero (N : ℕ) : annularSectorCount 0 N = N := by
  simp [annularSectorCount_def]

/-- Incrementing `η` doubles the number of annular sectors:
`annularSectorCount (η + 1) N = 2 * annularSectorCount η N`. -/
theorem annularSectorCount_succ (η N : ℕ) :
    annularSectorCount (η + 1) N = 2 * annularSectorCount η N := by
  rw [annularSectorCount_def, annularSectorCount_def, pow_succ']
  ring

/-- The sector count `annularSectorCount η N` is always at least `N`. -/
theorem le_annularSectorCount (η N : ℕ) : N ≤ annularSectorCount η N := by
  rw [annularSectorCount_def]
  exact Nat.le_mul_of_pos_left N (Nat.two_pow_pos η)

/-- RDRE two-wave (`N = 2`) decomposition at `η = 1` gives `k = 4` overlapping sectors. -/
theorem annularSectorCount_one_two : annularSectorCount 1 2 = 4 := rfl

/-- RDRE two-wave (`N = 2`) decomposition at `η = 2` gives `k = 8` overlapping sectors. -/
theorem annularSectorCount_two_two : annularSectorCount 2 2 = 8 := rfl

/-- RDRE two-wave (`N = 2`) decomposition at `η = 3` gives `k = 16` overlapping sectors. -/
theorem annularSectorCount_three_two : annularSectorCount 3 2 = 16 := rfl

/-- Angular spacing `2π / M` between adjacent injector pairs in a uniform `M`-injector-pair
annular ring. -/
noncomputable def injectorAngularPitch (M : ℕ) : ℝ := 2 * Real.pi / (M : ℝ)

/-- Definitional formula for `injectorAngularPitch`. -/
theorem injectorAngularPitch_def (M : ℕ) : injectorAngularPitch M = 2 * Real.pi / (M : ℝ) := rfl

/-- Minimum overlap angular extent `4π / M` ensuring that every overlap covers at least one
injector pair in each of the two overlapping sector halves. -/
noncomputable def minOverlapAngle (M : ℕ) : ℝ := 4 * Real.pi / (M : ℝ)

/-- Definitional formula for `minOverlapAngle`. -/
theorem minOverlapAngle_def (M : ℕ) : minOverlapAngle M = 4 * Real.pi / (M : ℝ) := rfl

/-- `minOverlapAngle M` equals twice `injectorAngularPitch M`. -/
theorem minOverlapAngle_eq_two_mul_injectorAngularPitch (M : ℕ) :
    minOverlapAngle M = 2 * injectorAngularPitch M := by
  rw [minOverlapAngle_def, injectorAngularPitch_def]; ring

/-- Positivity of `injectorAngularPitch M` for `0 < M`. -/
theorem injectorAngularPitch_pos {M : ℕ} (hM : 0 < M) : 0 < injectorAngularPitch M := by
  rw [injectorAngularPitch_def]
  exact div_pos Real.two_pi_pos (Nat.cast_pos.mpr hM)

/-- Positivity of `minOverlapAngle M` for `0 < M`. -/
theorem minOverlapAngle_pos {M : ℕ} (hM : 0 < M) : 0 < minOverlapAngle M := by
  rw [minOverlapAngle_eq_two_mul_injectorAngularPitch]
  linarith [injectorAngularPitch_pos hM]

/-- For the 72-injector-pair RDRE chamber (`M = 72`), the single-injector angular pitch is
`π / 36` radians (`5°`). -/
theorem injectorAngularPitch_72 : injectorAngularPitch 72 = Real.pi / 36 := by
  rw [injectorAngularPitch_def]; ring

/-- For `M = 72` injector pairs, the minimum two-injector overlap extent is `π / 18` radians
(`2π / 36 = 10°`). -/
theorem minOverlapAngle_72 : minOverlapAngle 72 = Real.pi / 18 := by
  rw [minOverlapAngle_def]; ring

/-- For `M = 72` injector pairs, the four-injector overlap extent `2 * minOverlapAngle 72` equals
`π / 9` radians (`2π / 18 = 20°`). -/
theorem two_mul_minOverlapAngle_72 : 2 * minOverlapAngle 72 = Real.pi / 9 := by
  rw [minOverlapAngle_72]; ring

/-- **Left-half injector-pair coverage:** for any `0 < M` and starting angle `θ₀ : ℝ`, the closed
interval `[θ₀, θ₀ + injectorAngularPitch M]` contains an injector-pair lattice angle
`2 * Real.pi * m / M` (`m = ⌈θ₀ / injectorAngularPitch M⌉`). -/
theorem exists_injectorPairAngle_mem_left_pitch {M : ℕ} (hM : 0 < M) (θ₀ : ℝ) :
    ∃ m : ℤ, 2 * Real.pi * (m : ℝ) / (M : ℝ) ∈ Set.Icc θ₀ (θ₀ + injectorAngularPitch M) := by
  set p := injectorAngularPitch M
  have hp : 0 < p := injectorAngularPitch_pos hM
  let m : ℤ := ⌈θ₀ / p⌉
  have hmul : 2 * Real.pi * (m : ℝ) / (M : ℝ) = (m : ℝ) * p := by
    simp [p, injectorAngularPitch]; ring
  refine ⟨m, ?_, ?_⟩
  · rw [hmul]; exact (div_le_iff₀ hp).mp (Int.le_ceil (θ₀ / p))
  · rw [hmul]
    calc (m : ℝ) * p ≤ (θ₀ / p + 1) * p :=
          mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one (θ₀ / p)).le hp.le
      _ = θ₀ + p := by rw [add_mul, div_mul_cancel₀ θ₀ hp.ne', one_mul]

/-- **Right-half injector-pair coverage:** for any `0 < M`, starting angle `θ₀ : ℝ`, and width
`δ : ℝ`, the closed interval `[θ₀ + δ - injectorAngularPitch M, θ₀ + δ]` contains an injector-pair
lattice angle `2 * Real.pi * m / M` (`m = ⌊(θ₀ + δ) / injectorAngularPitch M⌋`). -/
theorem exists_injectorPairAngle_mem_right_pitch {M : ℕ} (hM : 0 < M) (θ₀ δ : ℝ) :
    ∃ m : ℤ,
      2 * Real.pi * (m : ℝ) / (M : ℝ) ∈ Set.Icc (θ₀ + δ - injectorAngularPitch M) (θ₀ + δ) := by
  set p := injectorAngularPitch M
  have hp : 0 < p := injectorAngularPitch_pos hM
  let m : ℤ := ⌊(θ₀ + δ) / p⌋
  have hmul : 2 * Real.pi * (m : ℝ) / (M : ℝ) = (m : ℝ) * p := by
    simp [p, injectorAngularPitch]; ring
  refine ⟨m, ?_, ?_⟩
  · rw [hmul]
    calc θ₀ + δ - p = ((θ₀ + δ) / p - 1) * p := by
          rw [sub_mul, div_mul_cancel₀ (θ₀ + δ) hp.ne', one_mul]
      _ ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor ((θ₀ + δ) / p)).le hp.le
  · rw [hmul]; exact (le_div_iff₀ hp).mp (Int.floor_le ((θ₀ + δ) / p))

/-- **Angular Lattice Coverage Theorem:** for any `0 < M`, any starting angle `θ₀ : ℝ`, and any
overlap extent `δ ≥ minOverlapAngle M = 4π / M`, the overlap interval `[θ₀, θ₀ + δ]` contains at
least two distinct injector-pair angles `2π m₁ / M` and `2π m₂ / M` (`m₁ < m₂`), lying respectively
in `[θ₀, θ₀ + 2π / M]` and `[θ₀ + δ - 2π / M, θ₀ + δ]`. -/
theorem exists_two_injectorPairAngles_mem_overlap {M : ℕ} (hM : 0 < M) {θ₀ δ : ℝ}
    (hδ : minOverlapAngle M ≤ δ) :
    ∃ m₁ m₂ : ℤ, m₁ < m₂ ∧
      2 * Real.pi * (m₁ : ℝ) / (M : ℝ) ∈ Set.Icc θ₀ (θ₀ + δ) ∧
      2 * Real.pi * (m₂ : ℝ) / (M : ℝ) ∈ Set.Icc θ₀ (θ₀ + δ) := by
  set p := injectorAngularPitch M
  have hp : 0 < p := injectorAngularPitch_pos hM
  have h2p : 2 * p ≤ δ := by rwa [← minOverlapAngle_eq_two_mul_injectorAngularPitch]
  let m₁ : ℤ := ⌈θ₀ / p⌉; let m₂ : ℤ := ⌊(θ₀ + δ) / p⌋
  have hlt1 : (m₁ : ℝ) < θ₀ / p + 1 := Int.ceil_lt_add_one (θ₀ / p)
  have hgt2 : (θ₀ + δ) / p - 1 < (m₂ : ℝ) := Int.sub_one_lt_floor ((θ₀ + δ) / p)
  have hgap : θ₀ / p + 1 ≤ (θ₀ + δ) / p - 1 := by
    rw [add_div]; linarith [(le_div_iff₀ hp).mpr h2p]
  have hm₁_lo : θ₀ ≤ (m₁ : ℝ) * p := (div_le_iff₀ hp).mp (Int.le_ceil (θ₀ / p))
  have hm₁_hi : (m₁ : ℝ) * p ≤ θ₀ + δ := by
    have : (m₁ : ℝ) * p ≤ (θ₀ / p + 1) * p := mul_le_mul_of_nonneg_right hlt1.le hp.le
    rw [add_mul, div_mul_cancel₀ θ₀ hp.ne', one_mul] at this; linarith
  have hm₂_lo : θ₀ ≤ (m₂ : ℝ) * p := by
    have : ((θ₀ + δ) / p - 1) * p ≤ (m₂ : ℝ) * p := mul_le_mul_of_nonneg_right hgt2.le hp.le
    rw [sub_mul, div_mul_cancel₀ (θ₀ + δ) hp.ne', one_mul] at this; linarith
  have hm₂_hi : (m₂ : ℝ) * p ≤ θ₀ + δ := (le_div_iff₀ hp).mp (Int.floor_le ((θ₀ + δ) / p))
  have hmul : ∀ m : ℤ, 2 * Real.pi * (m : ℝ) / (M : ℝ) = (m : ℝ) * p := fun m ↦ by
    dsimp [p, injectorAngularPitch]; ring
  exact ⟨m₁, m₂, Int.cast_lt.mp (lt_of_lt_of_le hlt1 (hgap.trans hgt2.le)),
    by rw [hmul]; exact ⟨hm₁_lo, hm₁_hi⟩, by rw [hmul]; exact ⟨hm₂_lo, hm₂_hi⟩⟩

/-- **Sharpness of the `4π / M` overlap threshold:** whenever `δ < minOverlapAngle M = 4π / M`
(`0 < M`), there exists a starting angle `θ₀ : ℝ` for which `[θ₀, θ₀ + δ]` fails to contain two
distinct injector-pair lattice angles. -/
theorem exists_theta_not_two_injectorPairAngles_of_lt_minOverlapAngle {M : ℕ} (hM : 0 < M)
    {δ : ℝ} (hδ : δ < minOverlapAngle M) :
    ∃ θ₀ : ℝ, ¬ ∃ m₁ m₂ : ℤ, m₁ < m₂ ∧
      2 * Real.pi * (m₁ : ℝ) / (M : ℝ) ∈ Set.Icc θ₀ (θ₀ + δ) ∧
      2 * Real.pi * (m₂ : ℝ) / (M : ℝ) ∈ Set.Icc θ₀ (θ₀ + δ) := by
  let θ₀ : ℝ := (minOverlapAngle M - δ) / 2
  refine ⟨θ₀, fun ⟨m₁, m₂, hlt, hm₁, hm₂⟩ ↦ ?_⟩
  have hp : 0 < injectorAngularPitch M := injectorAngularPitch_pos hM
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; linarith
  have hθ₀_hi : θ₀ + δ < 2 * injectorAngularPitch M := by
    rw [← minOverlapAngle_eq_two_mul_injectorAngularPitch]; dsimp [θ₀]; linarith
  have h_only_one : ∀ m : ℤ,
      2 * Real.pi * (m : ℝ) / (M : ℝ) ∈ Set.Icc θ₀ (θ₀ + δ) → m = 1 := fun m hm ↦ by
    have hmul : 2 * Real.pi * (m : ℝ) / (M : ℝ) = (m : ℝ) * injectorAngularPitch M := by
      rw [injectorAngularPitch_def]; ring
    rw [hmul] at hm
    have hz0 : (0 : ℤ) < m := by
      exact_mod_cast pos_of_mul_pos_left (lt_of_lt_of_le hθ₀_pos hm.1) hp.le
    have hz2 : m < (2 : ℤ) := by
      exact_mod_cast lt_of_mul_lt_mul_right (lt_of_le_of_lt hm.2 hθ₀_hi) hp.le
    omega
  have := h_only_one m₁ hm₁; have := h_only_one m₂ hm₂; omega

/-- Cumulative angular measure `k * (2π / k + δ)` of `k` sectors each spanning base pitch `2π / k`
plus overlap angle `δ`. -/
noncomputable def overlappingSectorTotalAngle (k : ℕ) (δ : ℝ) : ℝ :=
  (k : ℝ) * (2 * Real.pi / (k : ℝ) + δ)

/-- Definitional formula for `overlappingSectorTotalAngle`. -/
theorem overlappingSectorTotalAngle_def (k : ℕ) (δ : ℝ) :
    overlappingSectorTotalAngle k δ = (k : ℝ) * (2 * Real.pi / (k : ℝ) + δ) := rfl

/-- For `k ≠ 0`, `overlappingSectorTotalAngle k δ = 2π + k * δ`. -/
theorem overlappingSectorTotalAngle_eq {k : ℕ} (hk : k ≠ 0) (δ : ℝ) :
    overlappingSectorTotalAngle k δ = 2 * Real.pi + (k : ℝ) * δ := by
  rw [overlappingSectorTotalAngle_def, mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]

/-- For `2 ≤ k` overlapping sectors with `0 < δ`, the cumulative angular measure strictly exceeds
`2π`. -/
theorem two_pi_lt_overlappingSectorTotalAngle {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    2 * Real.pi < overlappingSectorTotalAngle k δ := by
  rw [overlappingSectorTotalAngle_eq (by omega)]
  linarith [mul_pos (Nat.cast_pos.mpr (by omega : 0 < k)) hδ]

/-- For the RDRE four-sector decomposition (`k = 4`) with four-injector overlap `δ = π / 9`, the
cumulative sector angle equals `22π / 9`. -/
theorem overlappingSectorTotalAngle_rdre :
    overlappingSectorTotalAngle 4 (Real.pi / 9) = 22 * Real.pi / 9 := by
  rw [overlappingSectorTotalAngle_eq (by decide)]; push_cast; ring

/-- Both candidate RDRE overlap extents `minOverlapAngle 72` (`π / 18`) and
`2 * minOverlapAngle 72` (`π / 9`) lie strictly inside `(0, sectorPitch 2)` and induce exact
four-sector periodic partitions of unity via `ddPeriodicWeight`. -/
theorem ddPeriodicWeight_sum_minOverlapAngle_72 (θ : ℝ) :
    (∑ i : Fin 4, ddPeriodicWeight 2 (minOverlapAngle 72) i θ = 1) ∧
      (∑ i : Fin 4, ddPeriodicWeight 2 (2 * minOverlapAngle 72) i θ = 1) := by
  refine ⟨ddPeriodicWeight_sum_eq_one 2 (minOverlapAngle_pos (by decide)) ?_ θ,
    ddPeriodicWeight_sum_eq_one 2 (by linarith [minOverlapAngle_pos (M := 72) (by decide)]) ?_ θ⟩
  · rw [minOverlapAngle_72, sectorPitch_def]; linarith [Real.pi_pos]
  · rw [two_mul_minOverlapAngle_72, sectorPitch_def]; linarith [Real.pi_pos]

/-! ### Part 3: DD-`k` Per-Row Coefficient Counts & Sharp Maximum Reduced Dimensions -/

/-- Number of unknown operator entries learned per decoupled row in subdomain `i` of a DD-`k`
quadratic OpInf ROM with linear neighbor coupling: `r_i + r_i(r_i + 1) / 2 + ∑_{j ∈ adj i} r_j`. -/
def ddSubdomainRowCoeffCount {k : ℕ} (adj : Fin k → Finset (Fin k)) (r : Fin k → ℕ)
    (i : Fin k) : ℕ :=
  sdRowCoeffCount (r i) + ∑ j ∈ adj i, r j

/-- Definitional formula for `ddSubdomainRowCoeffCount`. -/
theorem ddSubdomainRowCoeffCount_def {k : ℕ} (adj : Fin k → Finset (Fin k)) (r : Fin k → ℕ)
    (i : Fin k) :
    ddSubdomainRowCoeffCount adj r i = sdRowCoeffCount (r i) + ∑ j ∈ adj i, r j := rfl

/-- Cardinality of `DdSymParamIdx r adj i` equals `ddSubdomainRowCoeffCount adj r i`. -/
theorem card_ddSymParamIdx_eq_ddSubdomainRowCoeffCount {k : ℕ} (r : Fin k → ℕ)
    (adj : Fin k → Finset (Fin k)) (i : Fin k) :
    Fintype.card (DdSymParamIdx r adj i) = ddSubdomainRowCoeffCount adj r i := by
  rw [card_ddSymParamIdx, ddSubdomainRowCoeffCount_def, sdRowCoeffCount_def]

/-- Full column rank of a DD-`k` subdomain design matrix
`D : Matrix (Fin n_samples) (DdSymParamIdx r adj i) ℝ` over `n_samples` training data points
implies `ddSubdomainRowCoeffCount adj r i ≤ n_samples`. -/
theorem ddSubdomainRowCoeffCount_le_of_injective {k n_samples : ℕ}
    {adj : Fin k → Finset (Fin k)} {r : Fin k → ℕ} {i : Fin k}
    {D : Matrix (Fin n_samples) (DdSymParamIdx r adj i) ℝ}
    (hinj : Function.Injective D.mulVecLin) :
    ddSubdomainRowCoeffCount adj r i ≤ n_samples := by
  have hcard : Fintype.card (DdSymParamIdx r adj i) ≤ Fintype.card (Fin n_samples) := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  rwa [card_ddSymParamIdx_eq_ddSubdomainRowCoeffCount, Fintype.card_fin] at hcard

/-- Per-row operator coefficient count `(d + 1) * r + r * (r + 1) / 2` for a subdomain of uniform
reduced dimension `r` coupled linearly to `d` adjacent subdomains of dimension `r`. -/
def ddUniformRowCoeffCount (d r : ℕ) : ℕ := (d + 1) * r + r * (r + 1) / 2

/-- Definitional formula for `ddUniformRowCoeffCount`. -/
theorem ddUniformRowCoeffCount_def (d r : ℕ) :
    ddUniformRowCoeffCount d r = (d + 1) * r + r * (r + 1) / 2 := rfl

/-- At `d = 0` neighbors, `ddUniformRowCoeffCount 0 r` reduces to `sdRowCoeffCount r`. -/
@[simp, grind =] theorem ddUniformRowCoeffCount_zero (r : ℕ) :
    ddUniformRowCoeffCount 0 r = sdRowCoeffCount r := by
  simp [ddUniformRowCoeffCount_def, sdRowCoeffCount_def]

/-- When subdomain `i` has `d` neighbors and uniform reduced dimension `r₀` on `{i} ∪ adj i`,
`ddSubdomainRowCoeffCount adj r i = ddUniformRowCoeffCount d r₀`. -/
theorem ddSubdomainRowCoeffCount_eq_uniform {k d r₀ : ℕ}
    {adj : Fin k → Finset (Fin k)} {r : Fin k → ℕ} {i : Fin k}
    (hcard : (adj i).card = d) (hri : r i = r₀) (hrj : ∀ j ∈ adj i, r j = r₀) :
    ddSubdomainRowCoeffCount adj r i = ddUniformRowCoeffCount d r₀ := by
  have hsum : ∑ j ∈ adj i, r j = d * r₀ := by
    rw [Finset.sum_congr rfl fun j hj ↦ hrj j hj, Finset.sum_const, smul_eq_mul, hcard]
  rw [ddSubdomainRowCoeffCount_def, hri, hsum, sdRowCoeffCount_def, ddUniformRowCoeffCount_def]
  ring

/-- Twice `ddUniformRowCoeffCount d r` equals `r * (r + 2 * d + 3)`. -/
theorem two_mul_ddUniformRowCoeffCount (d r : ℕ) :
    2 * ddUniformRowCoeffCount d r = r * (r + 2 * d + 3) := by
  have := two_mul_card_symPair r; rw [ddUniformRowCoeffCount_def, ← card_symPair]; linarith

/-- Strict monotonicity of `ddUniformRowCoeffCount d` in the reduced dimension `r`. -/
theorem strictMono_ddUniformRowCoeffCount (d : ℕ) : StrictMono (ddUniformRowCoeffCount d) := by
  intro r₁ r₂ hlt
  have h2 : 2 * ddUniformRowCoeffCount d r₁ < 2 * ddUniformRowCoeffCount d r₂ := by
    rw [two_mul_ddUniformRowCoeffCount, two_mul_ddUniformRowCoeffCount]; nlinarith
  omega

/-- Per-row operator coefficient count `3 * r + r * (r + 1) / 2` for each sector of a periodic
annular ring (such as DD-`4`) where every sector overlaps its `2` immediate neighbors. -/
def ddRingRowCoeffCount (r : ℕ) : ℕ := 3 * r + r * (r + 1) / 2

/-- Definitional formula for `ddRingRowCoeffCount`. -/
theorem ddRingRowCoeffCount_def (r : ℕ) :
    ddRingRowCoeffCount r = 3 * r + r * (r + 1) / 2 := rfl

/-- `ddRingRowCoeffCount r` coincides with the `d = 2` instance of `ddUniformRowCoeffCount`. -/
theorem ddRingRowCoeffCount_eq_uniform (r : ℕ) :
    ddRingRowCoeffCount r = ddUniformRowCoeffCount 2 r := rfl

/-- On the four-sector periodic ring `periodicRingAdj 4` with uniform reduced dimension `r`,
`ddSubdomainRowCoeffCount` equals `ddRingRowCoeffCount r` at every sector `i : Fin 4`. -/
@[simp] theorem ddSubdomainRowCoeffCount_periodicRingAdj_four (r : ℕ) (i : Fin 4) :
    ddSubdomainRowCoeffCount (periodicRingAdj 4) (fun _ ↦ r) i = ddRingRowCoeffCount r :=
  ddSubdomainRowCoeffCount_eq_uniform (card_periodicRingAdj_four i) rfl (fun _ _ ↦ rfl)

/-- `sdRowCoeffCount r` is bounded above by `ddRingRowCoeffCount r` for every `r : ℕ`. -/
theorem sdRowCoeffCount_le_ddRingRowCoeffCount (r : ℕ) :
    sdRowCoeffCount r ≤ ddRingRowCoeffCount r := by
  rw [sdRowCoeffCount_def, ddRingRowCoeffCount_def]; omega

/-- Twice `ddRingRowCoeffCount r` equals `r * (r + 7)`. -/
theorem two_mul_ddRingRowCoeffCount (r : ℕ) : 2 * ddRingRowCoeffCount r = r * (r + 7) := by
  rw [ddRingRowCoeffCount_eq_uniform, two_mul_ddUniformRowCoeffCount]

/-- `ddRingRowCoeffCount` is strictly increasing in `r`. -/
theorem strictMono_ddRingRowCoeffCount : StrictMono ddRingRowCoeffCount :=
  strictMono_ddUniformRowCoeffCount 2

/-- `sdRowCoeffCount` is strictly increasing in `r`. -/
theorem strictMono_sdRowCoeffCount : StrictMono sdRowCoeffCount := fun r₁ r₂ hlt ↦ by
  simpa using strictMono_ddUniformRowCoeffCount 0 hlt

/-- At `r = 24`, single-domain OpInf learns `324` coefficients per row (`24 + 300 = 324`). -/
theorem sdRowCoeffCount_24 : sdRowCoeffCount 24 = 324 := by
  have := two_mul_sdRowCoeffCount 24; omega

/-- At `r = 25`, single-domain OpInf learns `350` coefficients per row (`25 + 325 = 350`). -/
theorem sdRowCoeffCount_25 : sdRowCoeffCount 25 = 350 := by
  have := two_mul_sdRowCoeffCount 25; omega

/-- At `r = 26`, single-domain OpInf requires `377` coefficients per row (`26 + 351 = 377`). -/
theorem sdRowCoeffCount_26 : sdRowCoeffCount 26 = 377 := by
  have := two_mul_sdRowCoeffCount 26; omega

/-- At `r = 24`, 2-neighbor periodic-ring DD OpInf learns `372` coefficients per row. -/
theorem ddRingRowCoeffCount_24 : ddRingRowCoeffCount 24 = 372 := by
  have := two_mul_ddRingRowCoeffCount 24; omega

/-- At `r = 25`, 2-neighbor periodic-ring DD OpInf requires `400` coefficients per row. -/
theorem ddRingRowCoeffCount_25 : ddRingRowCoeffCount 25 = 400 := by
  have := two_mul_ddRingRowCoeffCount 25; omega

private lemma le_cutoff_iff {f : ℕ → ℕ} (hf : StrictMono f) {k m : ℕ}
    (hlo : f k ≤ m) (hhi : m < f (k + 1)) (r : ℕ) : f r ≤ m ↔ r ≤ k :=
  ⟨fun hr ↦ by by_contra hgt; have := (hf.monotone (by omega : k + 1 ≤ r)).trans hr; omega,
   fun hr ↦ (hf.monotone hr).trans hlo⟩

private lemma isGreatest_cutoff {f : ℕ → ℕ} {k m : ℕ} (hiff : ∀ r, f r ≤ m ↔ r ≤ k) :
    IsGreatest {r : ℕ | f r ≤ m} k :=
  ⟨(hiff k).mpr le_rfl, fun r hr ↦ (hiff r).mp hr⟩

private lemma strictMono_mul_nat {c : ℕ} (hc : 0 < c) {f : ℕ → ℕ} (hf : StrictMono f) :
    StrictMono (fun r ↦ c * f r) := fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (hf h) hc

/-- **Sharp DD-`4` Maximum Reduced Dimension (`n_t - 1 = 374` transitions):**
`ddRingRowCoeffCount r ≤ 374 ↔ r ≤ 24`. -/
theorem ddRingRowCoeffCount_le_374_iff (r : ℕ) : ddRingRowCoeffCount r ≤ 374 ↔ r ≤ 24 :=
  le_cutoff_iff strictMono_ddRingRowCoeffCount
    (by rw [ddRingRowCoeffCount_24]; omega) (by rw [ddRingRowCoeffCount_25]; omega) r

/-- **Sharp DD-`4` Maximum Reduced Dimension (`n_t = 375` snapshots):**
`ddRingRowCoeffCount r ≤ 375 ↔ r ≤ 24`. -/
theorem ddRingRowCoeffCount_le_375_iff (r : ℕ) : ddRingRowCoeffCount r ≤ 375 ↔ r ≤ 24 :=
  le_cutoff_iff strictMono_ddRingRowCoeffCount
    (by rw [ddRingRowCoeffCount_24]; omega) (by rw [ddRingRowCoeffCount_25]; omega) r

/-- `r = 24` is the greatest reduced dimension satisfying `ddRingRowCoeffCount r ≤ 374`. -/
theorem isGreatest_ddRingRowCoeffCount_374 : IsGreatest {r : ℕ | ddRingRowCoeffCount r ≤ 374} 24 :=
  isGreatest_cutoff ddRingRowCoeffCount_le_374_iff

/-- `r = 24` is the greatest reduced dimension satisfying `ddRingRowCoeffCount r ≤ 375`. -/
theorem isGreatest_ddRingRowCoeffCount_375 : IsGreatest {r : ℕ | ddRingRowCoeffCount r ≤ 375} 24 :=
  isGreatest_cutoff ddRingRowCoeffCount_le_375_iff

/-- Every reduced dimension `r ≤ 24` admissible for DD-`4` OpInf satisfies
`sdRowCoeffCount r ≤ 374`. -/
theorem sdRowCoeffCount_le_374_of_le_24 {r : ℕ} (hr : r ≤ 24) : sdRowCoeffCount r ≤ 374 :=
  (sdRowCoeffCount_le_ddRingRowCoeffCount r).trans ((ddRingRowCoeffCount_le_374_iff r).mpr hr)

/-- **Sharp SD OpInf Maximum Reduced Dimension (`374` transitions):**
`sdRowCoeffCount r ≤ 374 ↔ r ≤ 25`. -/
theorem sdRowCoeffCount_le_374_iff (r : ℕ) : sdRowCoeffCount r ≤ 374 ↔ r ≤ 25 :=
  le_cutoff_iff strictMono_sdRowCoeffCount
    (by rw [sdRowCoeffCount_25]; omega) (by rw [sdRowCoeffCount_26]; omega) r

/-- **Sharp SD OpInf Maximum Reduced Dimension (`375` snapshots):**
`sdRowCoeffCount r ≤ 375 ↔ r ≤ 25`. -/
theorem sdRowCoeffCount_le_375_iff (r : ℕ) : sdRowCoeffCount r ≤ 375 ↔ r ≤ 25 :=
  le_cutoff_iff strictMono_sdRowCoeffCount
    (by rw [sdRowCoeffCount_25]; omega) (by rw [sdRowCoeffCount_26]; omega) r

/-- `r = 25` is the unrestricted greatest non-underdetermined SD OpInf dimension for `374`. -/
theorem isGreatest_sdRowCoeffCount_374 : IsGreatest {r : ℕ | sdRowCoeffCount r ≤ 374} 25 :=
  isGreatest_cutoff sdRowCoeffCount_le_374_iff

/-- `r = 25` is the unrestricted greatest non-underdetermined SD OpInf dimension for `375`. -/
theorem isGreatest_sdRowCoeffCount_375 : IsGreatest {r : ℕ | sdRowCoeffCount r ≤ 375} 25 :=
  isGreatest_cutoff sdRowCoeffCount_le_375_iff

/-- Counterexample showing `r = 24` is not the unrestricted SD OpInf maximum for `374`. -/
theorem not_isGreatest_sdRowCoeffCount_374_24 : ¬ IsGreatest {r : ℕ | sdRowCoeffCount r ≤ 374} 24 :=
  fun h ↦ by have := h.2 ((sdRowCoeffCount_le_374_iff 25).mpr le_rfl); omega

/-- Counterexample showing `r = 24` is not the unrestricted SD OpInf maximum for `375`. -/
theorem not_isGreatest_sdRowCoeffCount_375_24 : ¬ IsGreatest {r : ℕ | sdRowCoeffCount r ≤ 375} 24 :=
  fun h ↦ by have := h.2 ((sdRowCoeffCount_le_375_iff 25).mpr le_rfl); omega

/-- Full-column-rank `374 × 350` symmetric SD OpInf design matrix `sdSymDesignMatrix Q_hat` on a
genuine reduced snapshot matrix `Q_hat : Matrix (Fin 25) (Fin 374) ℝ` at `r = 25`. -/
theorem exists_injective_sdSymDesignMatrix_r25_374 :
    ∃ Q_hat : Matrix (Fin 25) (Fin 374) ℝ,
      Function.Injective (sdSymDesignMatrix Q_hat).mulVecLin :=
  (exists_injective_sdSymDesignMatrix_iff 25 374).mpr ((sdRowCoeffCount_le_374_iff 25).mpr le_rfl)

/-- Full-column-rank `374 × 350` symmetric SD OpInf design matrix on time-shifted `n_t = 375`
reduced training snapshots `Q_train : Matrix (Fin 25) (Fin 375) ℝ` at `r = 25`. -/
theorem exists_injective_sdSymDesignMatrix_shiftLeft_r25_375 :
    ∃ Q_train : Matrix (Fin 25) (Fin 375) ℝ,
      Function.Injective (sdSymDesignMatrix (shiftLeftSnapshots Q_train)).mulVecLin := by
  obtain ⟨Q_hat, hinj⟩ := exists_injective_sdSymDesignMatrix_r25_374
  let Q_train : Matrix (Fin 25) (Fin 375) ℝ :=
    Matrix.of fun j m ↦ if h : m.1 < 374 then Q_hat j ⟨m.1, h⟩ else 0
  refine ⟨Q_train, ?_⟩
  rwa [show shiftLeftSnapshots Q_train = Q_hat by ext j m; simp [Q_train]]

/-- For any full-order state dimension `25 ≤ n` (including `rdreTotalDofs = 75,675,600`), there
exist full-order snapshots `Q ∈ ℝ^{n × 375}` and a column-orthonormal basis `V_r ∈ ℝ^{n × 25}`
whose time-shifted projected SD OpInf design matrix has full column rank at `r = 25`. -/
theorem exists_fom_injective_sdSymDesignMatrix_r25_375 {n : ℕ} (hn : 25 ≤ n) :
    ∃ (Q : Matrix (Fin n) (Fin 375) ℝ) (V_r : Matrix (Fin n) (Fin 25) ℝ),
      V_rᵀ * V_r = 1 ∧ Function.Injective
        (sdSymDesignMatrix (shiftLeftSnapshots (projectSnapshots V_r Q))).mulVecLin := by
  obtain ⟨Q_train, hinj⟩ := exists_injective_sdSymDesignMatrix_shiftLeft_r25_375
  let V_r : Matrix (Fin n) (Fin 25) ℝ := podBasis (1 : Matrix (Fin n) (Fin n) ℝ) hn
  have hV : V_rᵀ * V_r = 1 := transpose_podBasis_mul_self (by simp) hn
  refine ⟨V_r * Q_train, V_r, hV, ?_⟩
  rwa [projectSnapshots_def, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- Repaired SD OpInf maximum over even reduced dimensions (`374` transitions): `r = 24`. -/
theorem isGreatest_even_sdRowCoeffCount_374 :
    IsGreatest {r : ℕ | Even r ∧ sdRowCoeffCount r ≤ 374} 24 :=
  ⟨⟨⟨12, rfl⟩, (sdRowCoeffCount_le_374_iff 24).mpr (by decide)⟩, fun r ⟨⟨k, hk⟩, hr⟩ ↦ by
    have := (sdRowCoeffCount_le_374_iff r).mp hr; omega⟩

/-- Repaired SD OpInf maximum over even reduced dimensions (`375` snapshots): `r = 24`. -/
theorem isGreatest_even_sdRowCoeffCount_375 :
    IsGreatest {r : ℕ | Even r ∧ sdRowCoeffCount r ≤ 375} 24 :=
  ⟨⟨⟨12, rfl⟩, (sdRowCoeffCount_le_375_iff 24).mpr (by decide)⟩, fun r ⟨⟨k, hk⟩, hr⟩ ↦ by
    have := (sdRowCoeffCount_le_375_iff r).mp hr; omega⟩

/-- Repaired joint SD and DD-`4` maximum reduced dimension (`374` transitions): `r = 24`. -/
theorem isGreatest_joint_sd_dd4_rowCoeffCount_374 :
    IsGreatest {r : ℕ | sdRowCoeffCount r ≤ 374 ∧ ddRingRowCoeffCount r ≤ 374} 24 :=
  ⟨⟨(sdRowCoeffCount_le_374_iff 24).mpr (by decide),
      (ddRingRowCoeffCount_le_374_iff 24).mpr le_rfl⟩,
    fun r ⟨_, hdd⟩ ↦ (ddRingRowCoeffCount_le_374_iff r).mp hdd⟩

/-- Repaired joint SD and DD-`4` maximum reduced dimension (`375` snapshots): `r = 24`. -/
theorem isGreatest_joint_sd_dd4_rowCoeffCount_375 :
    IsGreatest {r : ℕ | sdRowCoeffCount r ≤ 375 ∧ ddRingRowCoeffCount r ≤ 375} 24 :=
  ⟨⟨(sdRowCoeffCount_le_375_iff 24).mpr (by decide),
      (ddRingRowCoeffCount_le_375_iff 24).mpr le_rfl⟩,
    fun r ⟨_, hdd⟩ ↦ (ddRingRowCoeffCount_le_375_iff r).mp hdd⟩

/-- On the four-sector periodic ring `periodicRingAdj 4`, quadratic-coupled DD-`4` per-row
parameter count equals `3 * sdRowCoeffCount r`. -/
theorem ddSubdomainQuadCplRowCoeffCount_periodicRingAdj_four (r : ℕ) (i : Fin 4) :
    ddSubdomainQuadCplRowCoeffCount (periodicRingAdj 4) (fun _ ↦ r) i = 3 * sdRowCoeffCount r := by
  rw [ddSubdomainQuadCplRowCoeffCount_def, Finset.sum_const, card_periodicRingAdj_four, smul_eq_mul]
  ring

/-- For `6 ≤ r`, `3 * sdRowCoeffCount r` strictly exceeds `2 * ddRingRowCoeffCount r`. -/
theorem two_mul_ddRingRowCoeffCount_lt_three_mul_sdRowCoeffCount {r : ℕ} (hr : 6 ≤ r) :
    2 * ddRingRowCoeffCount r < 3 * sdRowCoeffCount r := by
  have := two_mul_ddRingRowCoeffCount r; have := two_mul_sdRowCoeffCount r; nlinarith

/-- For `5 ≤ r`, full 2-neighbor symmetric quadratic coupling `3 * sdRowCoeffCount r` at least
doubles the linear-coupling DD-`4` per-row operator count (`2 * ddRingRowCoeffCount r`). -/
theorem two_mul_ddRingRowCoeffCount_le_three_mul_sdRowCoeffCount {r : ℕ} (hr : 5 ≤ r) :
    2 * ddRingRowCoeffCount r ≤ 3 * sdRowCoeffCount r := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · rw [ddRingRowCoeffCount_def, sdRowCoeffCount_def]
  · exact (two_mul_ddRingRowCoeffCount_lt_three_mul_sdRowCoeffCount hgt).le

/-- Doubled DD-`4` per-row count at `r = 16` equals `368 ≤ 374`. -/
theorem two_mul_ddRingRowCoeffCount_16 : 2 * ddRingRowCoeffCount 16 = 368 := by
  rw [two_mul_ddRingRowCoeffCount]

/-- Doubled DD-`4` per-row count at `r = 17` equals `408 > 375`. -/
theorem two_mul_ddRingRowCoeffCount_17 : 2 * ddRingRowCoeffCount 17 = 408 := by
  rw [two_mul_ddRingRowCoeffCount]

/-- Doubled DD-`4` per-row count at `r = 24` equals `744 > 375`. -/
theorem two_mul_ddRingRowCoeffCount_24 : 2 * ddRingRowCoeffCount 24 = 744 := by
  rw [two_mul_ddRingRowCoeffCount]

/-- **Sharp Doubled DD-`4` Dimension (`374` transitions):**
`2 * ddRingRowCoeffCount r ≤ 374 ↔ r ≤ 16`. -/
theorem two_mul_ddRingRowCoeffCount_le_374_iff (r : ℕ) :
    2 * ddRingRowCoeffCount r ≤ 374 ↔ r ≤ 16 :=
  le_cutoff_iff (strictMono_mul_nat (by decide) strictMono_ddRingRowCoeffCount)
    (by rw [two_mul_ddRingRowCoeffCount_16]; omega)
    (by rw [two_mul_ddRingRowCoeffCount_17]; omega) r

/-- **Sharp Doubled DD-`4` Dimension (`375` snapshots):**
`2 * ddRingRowCoeffCount r ≤ 375 ↔ r ≤ 16`. -/
theorem two_mul_ddRingRowCoeffCount_le_375_iff (r : ℕ) :
    2 * ddRingRowCoeffCount r ≤ 375 ↔ r ≤ 16 :=
  le_cutoff_iff (strictMono_mul_nat (by decide) strictMono_ddRingRowCoeffCount)
    (by rw [two_mul_ddRingRowCoeffCount_16]; omega)
    (by rw [two_mul_ddRingRowCoeffCount_17]; omega) r

/-- `r = 16` is the greatest reduced dimension with `2 * ddRingRowCoeffCount r ≤ 374`. -/
theorem isGreatest_two_mul_ddRingRowCoeffCount_374 :
    IsGreatest {r : ℕ | 2 * ddRingRowCoeffCount r ≤ 374} 16 :=
  isGreatest_cutoff two_mul_ddRingRowCoeffCount_le_374_iff

/-- `r = 16` is the greatest reduced dimension with `2 * ddRingRowCoeffCount r ≤ 375`. -/
theorem isGreatest_two_mul_ddRingRowCoeffCount_375 :
    IsGreatest {r : ℕ | 2 * ddRingRowCoeffCount r ≤ 375} 16 :=
  isGreatest_cutoff two_mul_ddRingRowCoeffCount_le_375_iff

/-- **Sharp Full Quadratic-Coupling DD-`4` Dimension (`374` transitions):**
`3 * sdRowCoeffCount r ≤ 374 ↔ r ≤ 14`. -/
theorem three_mul_sdRowCoeffCount_le_374_iff (r : ℕ) : 3 * sdRowCoeffCount r ≤ 374 ↔ r ≤ 14 :=
  le_cutoff_iff (strictMono_mul_nat (by decide) strictMono_sdRowCoeffCount)
    (by have := two_mul_sdRowCoeffCount 14; omega)
    (by have := two_mul_sdRowCoeffCount (14 + 1); omega) r

/-- **Sharp Full Quadratic-Coupling DD-`4` Dimension (`375` snapshots):**
`3 * sdRowCoeffCount r ≤ 375 ↔ r ≤ 14`. -/
theorem three_mul_sdRowCoeffCount_le_375_iff (r : ℕ) : 3 * sdRowCoeffCount r ≤ 375 ↔ r ≤ 14 :=
  le_cutoff_iff (strictMono_mul_nat (by decide) strictMono_sdRowCoeffCount)
    (by have := two_mul_sdRowCoeffCount 14; omega)
    (by have := two_mul_sdRowCoeffCount (14 + 1); omega) r

/-- `r = 14` is the greatest reduced dimension with `3 * sdRowCoeffCount r ≤ 374`. -/
theorem isGreatest_three_mul_sdRowCoeffCount_374 :
    IsGreatest {r : ℕ | 3 * sdRowCoeffCount r ≤ 374} 14 :=
  isGreatest_cutoff three_mul_sdRowCoeffCount_le_374_iff

/-- `r = 14` is the greatest reduced dimension with `3 * sdRowCoeffCount r ≤ 375`. -/
theorem isGreatest_three_mul_sdRowCoeffCount_375 :
    IsGreatest {r : ℕ | 3 * sdRowCoeffCount r ≤ 375} 14 :=
  isGreatest_cutoff three_mul_sdRowCoeffCount_le_375_iff

/-! ### Part 4: POD Retained Energy Bridge & Spatio-Temporal Relative Error Metrics -/

section
open PaperLib

open scoped Matrix.Norms.Frobenius in
/-- **POD Captured Energy Bridge:** under `IsThinSVD Q V σ W` and `hr : r ≤ n_t`, the squared
Frobenius norm of `projectSnapshots (podBasis V hr) Q` equals
`ReducedOrder.podCapturedEnergy (fun j ↦ (σ j) ^ 2) r`. -/
theorem IsThinSVD.frobenius_norm_projectSnapshots_sq_eq_podCapturedEnergy {n n_t r : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (hr : r ≤ n_t) :
    ‖projectSnapshots (podBasis V hr) Q‖ ^ 2 =
      ReducedOrder.podCapturedEnergy (fun j ↦ (σ j) ^ 2) r := by
  rw [h.frobenius_norm_projectSnapshots_sq hr, ReducedOrder.podCapturedEnergy_def]
  exact Finset.sum_nbij (Fin.castLE hr)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ heq ↦ Fin.castLE_injective hr heq)
    (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

open scoped Matrix.Norms.Frobenius in
/-- **POD Residual Energy Bridge:** under `IsThinSVD Q V σ W` and `hr : r ≤ n_t`, the squared
Frobenius reconstruction residual equals `ReducedOrder.podResidualEnergy (fun j ↦ (σ j) ^ 2) r`. -/
theorem IsThinSVD.frobenius_norm_sub_podBasis_sq_eq_podResidualEnergy {n n_t r : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (hr : r ≤ n_t) :
    ‖Q - podBasis V hr * projectSnapshots (podBasis V hr) Q‖ ^ 2 =
      ReducedOrder.podResidualEnergy (fun j ↦ (σ j) ^ 2) r := by
  rw [h.frobenius_norm_sub_podBasis_projectSnapshots_sq hr, ReducedOrder.podResidualEnergy_def]

open scoped Matrix.Norms.Frobenius in
/-- **POD Total Energy Bridge:** under `IsThinSVD Q V σ W`, `‖Q‖_F^2` equals
`ReducedOrder.podTotalEnergy (fun j ↦ (σ j) ^ 2)`. -/
theorem IsThinSVD.frobenius_norm_sq_eq_podTotalEnergy {n n_t : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ} (h : IsThinSVD Q V σ W) :
    ‖Q‖ ^ 2 = ReducedOrder.podTotalEnergy (fun j ↦ (σ j) ^ 2) := by
  rw [h.frobenius_norm_sq_eq, ReducedOrder.podTotalEnergy_def]

open scoped Matrix.Norms.Frobenius in
/-- **POD Retained Energy Ratio Bridge:** under `IsThinSVD Q V σ W` and `hr : r ≤ n_t`, the
Frobenius retained energy fraction `‖projectSnapshots (podBasis V hr) Q‖_F^2 / ‖Q‖_F^2` coincides
with `ReducedOrder.podEnergyRatio (fun j ↦ (σ j) ^ 2) r`. -/
theorem IsThinSVD.frobenius_podEnergyRatio_eq {n n_t r : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (hr : r ≤ n_t) :
    ‖projectSnapshots (podBasis V hr) Q‖ ^ 2 / ‖Q‖ ^ 2 =
      ReducedOrder.podEnergyRatio (fun j ↦ (σ j) ^ 2) r := by
  rw [h.frobenius_norm_projectSnapshots_sq_eq_podCapturedEnergy hr,
    h.frobenius_norm_sq_eq_podTotalEnergy, ReducedOrder.podEnergyRatio_def]

open scoped Matrix.Norms.Frobenius in
/-- Unit-interval `[0, 1]` bounds on the POD retained Frobenius energy ratio via `ReducedOrder`. -/
theorem IsThinSVD.frobenius_podEnergyRatio_mem_Icc {n n_t r : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (hr : r ≤ n_t) :
    0 ≤ ‖projectSnapshots (podBasis V hr) Q‖ ^ 2 / ‖Q‖ ^ 2 ∧
      ‖projectSnapshots (podBasis V hr) Q‖ ^ 2 / ‖Q‖ ^ 2 ≤ 1 := by
  rw [h.frobenius_podEnergyRatio_eq hr]
  exact ⟨ReducedOrder.podEnergyRatio_nonneg (fun j ↦ sq_nonneg (σ j)) r,
    ReducedOrder.podEnergyRatio_le_one (fun j ↦ sq_nonneg (σ j)) r⟩

open scoped Matrix.Norms.Frobenius in
/-- Monotonicity of the POD retained Frobenius energy ratio in the retained dimension `r`. -/
theorem IsThinSVD.frobenius_podEnergyRatio_mono {n n_t r₁ r₂ : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (hr₁ : r₁ ≤ n_t) (hr₂ : r₂ ≤ n_t) (hle : r₁ ≤ r₂) :
    ‖projectSnapshots (podBasis V hr₁) Q‖ ^ 2 / ‖Q‖ ^ 2 ≤
      ‖projectSnapshots (podBasis V hr₂) Q‖ ^ 2 / ‖Q‖ ^ 2 := by
  rw [h.frobenius_podEnergyRatio_eq hr₁, h.frobenius_podEnergyRatio_eq hr₂]
  exact ReducedOrder.podEnergyRatio_mono (fun j ↦ sq_nonneg (σ j)) hle

open scoped Matrix.Norms.Frobenius in
/-- **Complementary POD Tail Error Ratio:** when `‖Q‖ ≠ 0`, the retained energy ratio equals
`1 - ‖Q - podBasis V hr * projectSnapshots (podBasis V hr) Q‖_F^2 / ‖Q‖_F^2`. -/
theorem IsThinSVD.frobenius_podEnergyRatio_eq_one_sub_tail {n n_t r : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (hr : r ≤ n_t) (hQ : ‖Q‖ ≠ 0) :
    ‖projectSnapshots (podBasis V hr) Q‖ ^ 2 / ‖Q‖ ^ 2 =
      1 - ‖Q - podBasis V hr * projectSnapshots (podBasis V hr) Q‖ ^ 2 / ‖Q‖ ^ 2 := by
  have htot_pos : 0 < ReducedOrder.podTotalEnergy (fun j ↦ (σ j) ^ 2) := by
    rw [← h.frobenius_norm_sq_eq_podTotalEnergy]
    exact pow_pos (lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hQ)) 2
  rw [h.frobenius_podEnergyRatio_eq hr, ReducedOrder.podEnergyRatio_eq_one_sub htot_pos r,
    h.frobenius_norm_sub_podBasis_sq_eq_podResidualEnergy hr,
    h.frobenius_norm_sq_eq_podTotalEnergy]

end

/-- Squared relative `L₂` error `(∑_x (q_approx x - q_ref x)²) / (∑_x (q_ref x)²)` over a finite
spatial or spatio-temporal index domain `α`. -/
noncomputable def sqRelL2Error {α : Type*} [Fintype α] (q_approx q_ref : α → ℝ) : ℝ :=
  (∑ x : α, (q_approx x - q_ref x) ^ 2) / (∑ x : α, (q_ref x) ^ 2)

/-- Definitional formula for `sqRelL2Error`. -/
theorem sqRelL2Error_def {α : Type*} [Fintype α] (q_approx q_ref : α → ℝ) :
    sqRelL2Error q_approx q_ref =
      (∑ x : α, (q_approx x - q_ref x) ^ 2) / (∑ x : α, (q_ref x) ^ 2) := rfl

/-- `sqRelL2Error q_approx q_ref` is always nonnegative. -/
theorem sqRelL2Error_nonneg {α : Type*} [Fintype α] (q_approx q_ref : α → ℝ) :
    0 ≤ sqRelL2Error q_approx q_ref :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero error at `q_approx = q_ref`. -/
@[simp, grind =] theorem sqRelL2Error_self {α : Type*} [Fintype α] (q_ref : α → ℝ) :
    sqRelL2Error q_ref q_ref = 0 := by
  simp [sqRelL2Error_def]

/-- For a non-identically-zero reference field (`∃ x, q_ref x ≠ 0`),
`sqRelL2Error q_approx q_ref = 0 ↔ q_approx = q_ref`. -/
theorem sqRelL2Error_eq_zero_iff {α : Type*} [Fintype α] {q_approx q_ref : α → ℝ}
    (href : ∃ x : α, q_ref x ≠ 0) :
    sqRelL2Error q_approx q_ref = 0 ↔ q_approx = q_ref := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ sqRelL2Error_self q_ref⟩
  rcases href with ⟨x₀, hx₀⟩
  have hden_pos : 0 < ∑ x : α, (q_ref x) ^ 2 := by
    have hle : (q_ref x₀) ^ 2 ≤ ∑ x : α, (q_ref x) ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg (q_ref x)) (Finset.mem_univ x₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hx₀) hle
  rw [sqRelL2Error_def, div_eq_zero_iff] at h0
  rcases h0 with hnum0 | hden0
  · ext x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg (q_approx y - q_ref y)).mp
      hnum0 x (Finset.mem_univ x)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · exact absurd hden0 hden_pos.ne'

/-- Scale invariance of `sqRelL2Error` under nonzero scalar rescaling `c ≠ 0`. -/
theorem sqRelL2Error_smul {α : Type*} [Fintype α] {c : ℝ} (hc : c ≠ 0)
    (q_approx q_ref : α → ℝ) :
    sqRelL2Error (fun x ↦ c * q_approx x) (fun x ↦ c * q_ref x) = sqRelL2Error q_approx q_ref := by
  have hnum : ∑ x : α, (c * q_approx x - c * q_ref x) ^ 2 =
      c ^ 2 * ∑ x : α, (q_approx x - q_ref x) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hden : ∑ x : α, (c * q_ref x) ^ 2 = c ^ 2 * ∑ x : α, (q_ref x) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [sqRelL2Error_def, sqRelL2Error_def, hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Pointwise relative error `re(p)(x) = |p_approx(x) - p_ref(x)| / |p_ref(x)|` in original
coordinates. -/
noncomputable def pointwiseRelError {α : Type*} (p_approx p_ref : α → ℝ) (x : α) : ℝ :=
  |p_approx x - p_ref x| / |p_ref x|

/-- Definitional formula for `pointwiseRelError`. -/
theorem pointwiseRelError_def {α : Type*} (p_approx p_ref : α → ℝ) (x : α) :
    pointwiseRelError p_approx p_ref x = |p_approx x - p_ref x| / |p_ref x| := rfl

/-- `pointwiseRelError` is nonnegative everywhere. -/
theorem pointwiseRelError_nonneg {α : Type*} (p_approx p_ref : α → ℝ) (x : α) :
    0 ≤ pointwiseRelError p_approx p_ref x := div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Zero pointwise relative error when `p_approx = p_ref`. -/
@[simp, grind =] theorem pointwiseRelError_self {α : Type*} (p_ref : α → ℝ) (x : α) :
    pointwiseRelError p_ref p_ref x = 0 := by simp [pointwiseRelError_def]

/-- When `p_ref x ≠ 0`, `pointwiseRelError p_approx p_ref x = 0 ↔ p_approx x = p_ref x`. -/
theorem pointwiseRelError_eq_zero_iff {α : Type*} {p_approx p_ref : α → ℝ} {x : α}
    (href : p_ref x ≠ 0) :
    pointwiseRelError p_approx p_ref x = 0 ↔ p_approx x = p_ref x := by
  rw [pointwiseRelError_def, div_eq_zero_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right href, fun h ↦ Or.inl h⟩

/-- Subset of degrees of freedom with pointwise relative error at most `5%` (`re(p) ≤ 1 / 20`). -/
noncomputable def errBinLe5 {α : Type*} [Fintype α] (p_approx p_ref : α → ℝ) : Finset α := by
  classical
  exact Finset.univ.filter (fun x ↦ pointwiseRelError p_approx p_ref x ≤ 1 / 20)

/-- Subset of degrees of freedom with pointwise relative error in `(5%, 10%]`. -/
noncomputable def errBin5To10 {α : Type*} [Fintype α] (p_approx p_ref : α → ℝ) : Finset α := by
  classical
  exact Finset.univ.filter fun x ↦
    1 / 20 < pointwiseRelError p_approx p_ref x ∧ pointwiseRelError p_approx p_ref x ≤ 1 / 10

/-- Subset of degrees of freedom with pointwise relative error in `(10%, 20%]`. -/
noncomputable def errBin10To20 {α : Type*} [Fintype α] (p_approx p_ref : α → ℝ) : Finset α := by
  classical
  exact Finset.univ.filter fun x ↦
    1 / 10 < pointwiseRelError p_approx p_ref x ∧ pointwiseRelError p_approx p_ref x ≤ 1 / 5

/-- Subset of degrees of freedom with pointwise relative error exceeding `20%` (`1 / 5 < re(p)`). -/
noncomputable def errBinGt20 {α : Type*} [Fintype α] (p_approx p_ref : α → ℝ) : Finset α := by
  classical
  exact Finset.univ.filter (fun x ↦ 1 / 5 < pointwiseRelError p_approx p_ref x)

/-- Membership characterization for `errBinLe5`. -/
@[simp, grind =] theorem mem_errBinLe5 {α : Type*} [Fintype α] (p_approx p_ref : α → ℝ) (x : α) :
    x ∈ errBinLe5 p_approx p_ref ↔ pointwiseRelError p_approx p_ref x ≤ 1 / 20 := by
  dsimp only [errBinLe5]; simp

/-- Membership characterization for `errBin5To10`. -/
@[simp, grind =] theorem mem_errBin5To10 {α : Type*} [Fintype α] (p_approx p_ref : α → ℝ)
    (x : α) :
    x ∈ errBin5To10 p_approx p_ref ↔
      1 / 20 < pointwiseRelError p_approx p_ref x ∧
        pointwiseRelError p_approx p_ref x ≤ 1 / 10 := by
  dsimp only [errBin5To10]; simp

/-- Membership characterization for `errBin10To20`. -/
@[simp, grind =] theorem mem_errBin10To20 {α : Type*} [Fintype α] (p_approx p_ref : α → ℝ)
    (x : α) :
    x ∈ errBin10To20 p_approx p_ref ↔
      1 / 10 < pointwiseRelError p_approx p_ref x ∧
        pointwiseRelError p_approx p_ref x ≤ 1 / 5 := by
  dsimp only [errBin10To20]; simp

/-- Membership characterization for `errBinGt20`. -/
@[simp, grind =] theorem mem_errBinGt20 {α : Type*} [Fintype α] (p_approx p_ref : α → ℝ) (x : α) :
    x ∈ errBinGt20 p_approx p_ref ↔ 1 / 5 < pointwiseRelError p_approx p_ref x := by
  dsimp only [errBinGt20]; simp

/-- **Exact 4-Bin Pointwise Relative Error Conservation:** the four threshold bins
(`re ≤ 5%`, `5% < re ≤ 10%`, `10% < re ≤ 20%`, `re > 20%`) partition `α`, so their cardinalities
sum identically to `Fintype.card α`. -/
theorem sum_card_errBins {α : Type*} [Fintype α] (p_approx p_ref : α → ℝ) :
    (errBinLe5 p_approx p_ref).card + (errBin5To10 p_approx p_ref).card +
      (errBin10To20 p_approx p_ref).card + (errBinGt20 p_approx p_ref).card =
      Fintype.card α := by
  classical
  simp only [errBinLe5, errBin5To10, errBin10To20, errBinGt20, Finset.card_filter,
    ← Finset.sum_add_distrib]
  rw [← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set r := pointwiseRelError p_approx p_ref x
  by_cases h5 : r ≤ 20⁻¹
  · simp [h5, show ¬ (20⁻¹ < r ∧ r ≤ 10⁻¹) from fun _ ↦ by linarith,
      show ¬ (10⁻¹ < r ∧ r ≤ 5⁻¹) from fun _ ↦ by linarith, not_lt.mpr (show r ≤ 5⁻¹ by linarith)]
  · by_cases h10 : r ≤ 10⁻¹
    · simp [h5, h10, show 20⁻¹ < r by linarith,
        show ¬ (10⁻¹ < r ∧ r ≤ 5⁻¹) from fun _ ↦ by linarith, not_lt.mpr (show r ≤ 5⁻¹ by linarith)]
    · by_cases h20 : r ≤ 5⁻¹
      · simp [h5, h10, h20, show 10⁻¹ < r by linarith, not_lt.mpr h20]
      · simp [h5, h10, h20, show 5⁻¹ < r by linarith]

/-- On any nonempty finite index domain `α`, the relative proportions of degrees of freedom in the
four pointwise relative error bins sum identically to `1`. -/
theorem sum_errBin_fractions_eq_one {α : Type*} [Fintype α] [Nonempty α]
    (p_approx p_ref : α → ℝ) :
    ((errBinLe5 p_approx p_ref).card : ℝ) / (Fintype.card α : ℝ) +
      ((errBin5To10 p_approx p_ref).card : ℝ) / (Fintype.card α : ℝ) +
      ((errBin10To20 p_approx p_ref).card : ℝ) / (Fintype.card α : ℝ) +
      ((errBinGt20 p_approx p_ref).card : ℝ) / (Fintype.card α : ℝ) = 1 := by
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ((errBinLe5 p_approx p_ref).card : ℝ) + ((errBin5To10 p_approx p_ref).card : ℝ) +
      ((errBin10To20 p_approx p_ref).card : ℝ) + ((errBinGt20 p_approx p_ref).card : ℝ) =
      (Fintype.card α : ℝ) := by exact_mod_cast sum_card_errBins p_approx p_ref
  rw [← add_div, ← add_div, ← add_div, hsum, div_self hcard_ne]

/-- **Accuracy-Transfer Conservation Identity:** between any two approximations `p₁` and `p₂` of a
reference field `p_ref`, the net gain in small-error cells (`re ≤ 10%`) equals the net reduction in
large-error cells (`re > 10%`). -/
theorem errBins_small_gain_eq_large_drop {α : Type*} [Fintype α] (p₁ p₂ p_ref : α → ℝ) :
    (((errBinLe5 p₂ p_ref).card + (errBin5To10 p₂ p_ref).card : ℤ) -
      ((errBinLe5 p₁ p_ref).card + (errBin5To10 p₁ p_ref).card : ℤ)) =
    (((errBin10To20 p₁ p_ref).card + (errBinGt20 p₁ p_ref).card : ℤ) -
      ((errBin10To20 p₂ p_ref).card + (errBinGt20 p₂ p_ref).card : ℤ)) := by
  have := sum_card_errBins p₁ p_ref; have := sum_card_errBins p₂ p_ref; omega

/-- Decreasing the number of `> 20%` error cells without increasing `(10%, 20%]` error cells
strictly increases the number of small-error (`≤ 10%`) cells. -/
theorem lt_errBins_small_of_lt_errBinGt20 {α : Type*} [Fintype α] {p₁ p₂ p_ref : α → ℝ}
    (hgt20 : (errBinGt20 p₂ p_ref).card < (errBinGt20 p₁ p_ref).card)
    (h10_20 : (errBin10To20 p₂ p_ref).card ≤ (errBin10To20 p₁ p_ref).card) :
    (errBinLe5 p₁ p_ref).card + (errBin5To10 p₁ p_ref).card <
      (errBinLe5 p₂ p_ref).card + (errBin5To10 p₂ p_ref).card := by
  have := errBins_small_gain_eq_large_drop p₁ p₂ p_ref; omega

/-! ### Part 5: Multi-Variable (`n_s = 2, n_x = 3, n_t = 3`) Scaling & Error Benchmark -/

/-- Concrete two-variable (`n_s = 2`), three-grid-point (`n_x = 3`), three-snapshot (`n_t = 3`)
benchmark tensor combining a high-magnitude pressure-scale variable (`s = 0`, order `10^5` Pa) and
a `[0, 1]` species mass-fraction variable (`s = 1`). -/
noncomputable def rdreBenchSnapshots : Fin 2 → Fin 3 → Fin 3 → ℝ :=
  ![![![97000, 100000, 103000], ![105000, 111000, 99000], ![99500, 96500, 98000]],
    ![![1 / 5, 2 / 5, 3 / 5], ![1 / 2, 1 / 10, 9 / 10], ![3 / 10, 3 / 10, 3 / 10]]]

/-- Reference pressure field on `Fin 3` (`![100, 100, 100]`) for benchmarking the 4-bin pointwise
relative error partition and DD accuracy transfer. -/
def rdreBenchPressureRef : Fin 3 → ℝ := ![100, 100, 100]

/-- Baseline single-domain approximate pressure field `![104, 115, 130]` exhibiting `4%`, `15%`,
and `30%` pointwise relative errors across the three spatial cells. -/
def rdreBenchPressureSD : Fin 3 → ℝ := ![104, 115, 130]

/-- Improved domain-decomposed approximate pressure field `![103, 108, 115]` shifting the `30%`
cell into `(10%, 20%]` and the `15%` cell into `(5%, 10%]`. -/
def rdreBenchPressureDD : Fin 3 → ℝ := ![103, 108, 115]

/-- Variable `0` of `rdreBenchSnapshots` has exact maximum centered amplitude `6000`, while
variable `1` has exact maximum centered amplitude `2 / 5`. -/
theorem varMaxAbs_rdreBenchSnapshots :
    varMaxAbs rdreBenchSnapshots 0 = 6000 ∧ varMaxAbs rdreBenchSnapshots 1 = 2 / 5 := by
  have hc0 : ∀ x m, centerSnapshots rdreBenchSnapshots 0 x m =
      ![![(-3000 : ℝ), 0, 3000], ![0, 6000, -6000], ![1500, -1500, 0]] x m := fun x m ↦ by
    fin_cases x <;> fin_cases m <;>
      norm_num [centerSnapshots_def, temporalMeanField_def, Fin.sum_univ_three, rdreBenchSnapshots]
  have hc1 : ∀ x m, centerSnapshots rdreBenchSnapshots 1 x m =
      ![![(-1 / 5 : ℝ), 0, 1 / 5], ![0, -2 / 5, 2 / 5], ![0, 0, 0]] x m := fun x m ↦ by
    fin_cases x <;> fin_cases m <;>
      norm_num [centerSnapshots_def, temporalMeanField_def, Fin.sum_univ_three, rdreBenchSnapshots]
  refine ⟨le_antisymm (Finset.sup'_le _ _ fun ⟨x, m⟩ _ ↦ by
      rw [hc0 x m]; fin_cases x <;> fin_cases m <;> norm_num) ?_,
    le_antisymm (Finset.sup'_le _ _ fun ⟨x, m⟩ _ ↦ by
      rw [hc1 x m]; fin_cases x <;> fin_cases m <;> norm_num) ?_⟩
  · have hle := abs_centerSnapshots_le_varMaxAbs rdreBenchSnapshots 0 1 1
    rw [hc0 1 1] at hle; norm_num at hle; exact hle
  · have hle := abs_centerSnapshots_le_varMaxAbs rdreBenchSnapshots 1 1 2
    rw [hc1 1 2] at hle; norm_num at hle; exact hle

/-- Comprehensive verification on `rdreBenchSnapshots` and `rdreBenchPressureRef`:
1. Both physical variables (spanning `10^5` and `[0, 1]` scales) have zero centered temporal sums,
   map into `[-1, 1]` with zero scaled temporal sums, attain unit magnitude `1`, and unscale back
   to `rdreBenchSnapshots` identically;
2. `rdreBenchPressureDD` strictly lowers `sqRelL2Error` relative to `rdreBenchPressureSD`;
3. The 4-bin pointwise relative error counts sum to `3`, and reducing `> 20%` cells strictly
   increases `≤ 10%` cells (`1 < 2`). -/
theorem rdreBenchSnapshots_summary :
    (∀ s x, ∑ m : Fin 3, centerSnapshots rdreBenchSnapshots s x m = 0) ∧
    (∀ s x m, scaleByMaxAbs rdreBenchSnapshots s x m ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ s x, ∑ m : Fin 3, scaleByMaxAbs rdreBenchSnapshots s x m = 0) ∧
    (∀ s : Fin 2, ∃ x m, |scaleByMaxAbs rdreBenchSnapshots s x m| = 1) ∧
    unscaleSnapshots (temporalMeanField rdreBenchSnapshots) (varMaxAbs rdreBenchSnapshots)
      (scaleByMaxAbs rdreBenchSnapshots) = rdreBenchSnapshots ∧
    sqRelL2Error rdreBenchPressureDD rdreBenchPressureRef <
      sqRelL2Error rdreBenchPressureSD rdreBenchPressureRef ∧
    (errBinLe5 rdreBenchPressureDD rdreBenchPressureRef).card +
      (errBin5To10 rdreBenchPressureDD rdreBenchPressureRef).card +
      (errBin10To20 rdreBenchPressureDD rdreBenchPressureRef).card +
      (errBinGt20 rdreBenchPressureDD rdreBenchPressureRef).card = 3 ∧
    (errBinLe5 rdreBenchPressureSD rdreBenchPressureRef).card +
      (errBin5To10 rdreBenchPressureSD rdreBenchPressureRef).card <
      (errBinLe5 rdreBenchPressureDD rdreBenchPressureRef).card +
        (errBin5To10 rdreBenchPressureDD rdreBenchPressureRef).card := by
  refine ⟨fun s x ↦ sum_centerSnapshots_eq_zero rdreBenchSnapshots s x,
    fun s x m ↦ scaleByMaxAbs_mem_Icc rdreBenchSnapshots s x m,
    fun s x ↦ sum_scaleByMaxAbs_eq_zero rdreBenchSnapshots s x,
    fun s ↦ by fin_cases s <;>
      exact exists_abs_scaleByMaxAbs_eq_one ⟨0, 0, 1, by norm_num [rdreBenchSnapshots]⟩,
    unscaleSnapshots_scaleByMaxAbs rdreBenchSnapshots, ?_,
    by simpa using sum_card_errBins rdreBenchPressureDD rdreBenchPressureRef, ?_⟩
  · simp only [sqRelL2Error_def, Fin.sum_univ_three, rdreBenchPressureDD, rdreBenchPressureSD,
      rdreBenchPressureRef]; norm_num
  · have hsd1 : errBinLe5 rdreBenchPressureSD rdreBenchPressureRef = {0} := by
      ext x; fin_cases x <;>
        norm_num [mem_errBinLe5, pointwiseRelError_def, rdreBenchPressureSD, rdreBenchPressureRef]
    have hsd2 : errBin5To10 rdreBenchPressureSD rdreBenchPressureRef = ∅ := by
      ext x; fin_cases x <;>
        norm_num [mem_errBin5To10, pointwiseRelError_def, rdreBenchPressureSD, rdreBenchPressureRef]
    have hdd1 : errBinLe5 rdreBenchPressureDD rdreBenchPressureRef = {0} := by
      ext x; fin_cases x <;>
        norm_num [mem_errBinLe5, pointwiseRelError_def, rdreBenchPressureDD, rdreBenchPressureRef]
    have hdd2 : errBin5To10 rdreBenchPressureDD rdreBenchPressureRef = {1} := by
      ext x; fin_cases x <;>
        norm_num [mem_errBin5To10, pointwiseRelError_def, rdreBenchPressureDD, rdreBenchPressureRef]
    rw [hsd1, hsd2, hdd1, hdd2]; simp

end Papers.arxiv_2311_00883
