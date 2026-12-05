module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Wen Chen, Qingqing Wu,
   Zhendong Li, Xusheng Zhu, Jinhong Yuan, "Intelligent Omni Surfaces assisted Integrated Multi
   Target Sensing and Multi User MIMO Communications", arXiv:2307.06605 (v1),
   https://arxiv.org/abs/2307.06605v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_06605/README.md.
-/

public import Papers.arxiv_2307_06605.SystemModel
public import PaperLib.Analysis.Matrix.HermitianInverse
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Sub-Problem 1: Radar Receive Beamforming Design via Whitening and Rayleigh Quotients

Formalization of Section III-A ("Sub-Problem 1: Radar Receive Vectors Design",
`bare_jrnl.tex:649-682`) and Appendix A Step (3) (`bare_jrnl.tex:1038-1048`) of Zhang et al.,
*Intelligent Omni Surfaces assisted Integrated Multi Target Sensing and Multi User MIMO
Communications* (`arXiv:2307.06605v1`), under standard Lean axioms.

## Main declarations

* **Sensing covariances**: `radarSignalCov`, `radarInterfNoiseCov`,
  `radarSignalCov_posSemidef`, `radarSignalCov_isHermitian`, `radarInterfNoiseCov_posDef`,
  `radarInterfNoiseCov_isHermitian`.
* **Rayleigh quotients and normalization**: `complexRayleigh`, `generalizedRayleigh`,
  `generalizedRayleigh_one`, `generalizedRayleigh_smul`, `targetSINRSdr_eq_generalizedRayleigh`,
  `exists_unitNorm_minTargetSINR_eq`.
* **Whitening transformation**: `whiteningMat`, `whiteningMat_isHermitian`,
  `whiteningMat_posDef`, `whiteningMat_mul_self`, `whiteningMat_inv_isHermitian`,
  `isHermitian_whitenedCov`, `posSemidef_whitenedCov`,
  `generalizedRayleigh_eq_complexRayleigh_whitened`.
* **Top-eigenvector optimality, Problem (P1.1), and Step (3) monotonicity**:
  `complexRayleigh_le_maxEigenvalue`, `exists_topEigenvector`, `p11_fixed_norm_le`,
  `p11_fixed_norm_attained`, `optimalRadarRxVector`, `optimalRadarRxVector_norm_sq`,
  `optimalRadarRxVector_ne_zero`, `optimalRadarRxVector_isMax`, `targetSINRSdr_le_optimal`,
  `subproblem1_minSINR_mono`.

## Source correspondence

Corresponds to `bare_jrnl.tex:649-682` and `1038-1048`:
* Line 650 (receive-beam energy normalization): `exists_unitNorm_minTargetSINR_eq`.
* Eqs. (657)–(658): `radarSignalCov`, `radarInterfNoiseCov`.
* Eqs. (660)–(662): `complexRayleigh`, `generalizedRayleigh`,
  `targetSINRSdr_eq_generalizedRayleigh`.
* Eqs. (663)–(675) and Problem (P1.1): `whiteningMat`, `whiteningMat_posDef`,
  `whiteningMat_mul_self`, `generalizedRayleigh_eq_complexRayleigh_whitened`,
  `p11_fixed_norm_le`, `p11_fixed_norm_attained`.
* Eqs. (676)–(681): `complexRayleigh_le_maxEigenvalue`, `exists_topEigenvector`,
  `optimalRadarRxVector`, `optimalRadarRxVector_norm_sq`, `optimalRadarRxVector_isMax`.
* Appendix A Step (3) (`bare_jrnl.tex:1038-1048`): `subproblem1_minSINR_mono`.

## Source discrepancies

* `bare_jrnl.tex:654` writes `g_i g_i^H = 1` (impossible when `N_r ≥ 2`); matching prose line
  650 ("received beam energy is normalized"), unit-norm normalization `g_i^H g_i = 1` is proved
  in `exists_unitNorm_minTargetSINR_eq` and `optimalRadarRxVector_norm_sq`.
* `bare_jrnl.tex:657` omits `α_i^2` in defining `Q_i`; `radarSignalCov` restores `α_i^2` so
  Eqs. (653), (661), and (680) match `targetSINRSdr`.
-/

public section

namespace Matrix

/-- Generalized Rayleigh quotient `Re(gᴴ Q g) / Re(gᴴ T g)` for complex matrices `Q, T`. -/
@[expose] noncomputable def genRayleigh {n : ℕ} (Q T : Matrix (Fin n) (Fin n) ℂ)
    (g : Fin n → ℂ) : ℝ :=
  Complex.re (star g ⬝ᵥ (Q *ᵥ g)) / Complex.re (star g ⬝ᵥ (T *ᵥ g))

theorem genRayleigh_def {n : ℕ} (Q T : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℂ) :
    genRayleigh Q T g =
      Complex.re (star g ⬝ᵥ (Q *ᵥ g)) / Complex.re (star g ⬝ᵥ (T *ᵥ g)) :=
  rfl

theorem genRayleigh_smul {n : ℕ} (Q T : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℂ)
    {c : ℂ} (hc : c ≠ 0) :
    genRayleigh Q T (c • g) = genRayleigh Q T g := by
  have hquad : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      Complex.re (star (c • g) ⬝ᵥ (M *ᵥ (c • g))) =
        ‖c‖ ^ 2 * Complex.re (star g ⬝ᵥ (M *ᵥ g)) := fun M ↦ by
    have hstar : star (c • g) = star c • star g := by ext r; simp
    rw [hstar, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.re_ofReal_mul]
  rw [genRayleigh_def, genRayleigh_def, hquad Q, hquad T]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))

end Matrix

namespace Papers.arxiv_2307_06605

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

private theorem posSemidef_sum_finset {ι : Type*} {n : ℕ}
    (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Signal and Interference-Plus-Noise Covariances (Eqs. 657–658) -/

/-- Desired radar echo covariance matrix `Q_i = α_i^2 S_i W_tot S_iᴴ` for target `i`
(Eqs. 653, 657). -/
def radarSignalCov (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    Matrix (Fin net.numRx) (Fin net.numRx) ℂ :=
  (net.rcsCoeff i ^ 2 : ℝ) •
    (sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ)

theorem radarSignalCov_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    radarSignalCov net ios W i =
      (net.rcsCoeff i ^ 2 : ℝ) •
        (sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ) := by rfl

/-- Radar interference-plus-noise covariance matrix `T_i` for target `i` (Eq. 658). -/
def radarInterfNoiseCov (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    Matrix (Fin net.numRx) (Fin net.numRx) ℂ :=
  (∑ o ∈ net.sameSectorTargets i,
    (net.rcsCoeff o ^ 2 : ℝ) •
      (sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ)) +
    (net.targetNoiseVar i : ℝ) • (1 : Matrix (Fin net.numRx) (Fin net.numRx) ℂ)

theorem radarInterfNoiseCov_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    radarInterfNoiseCov net ios W i =
      (∑ o ∈ net.sameSectorTargets i,
        (net.rcsCoeff o ^ 2 : ℝ) •
          (sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ)) +
        (net.targetNoiseVar i : ℝ) • (1 : Matrix (Fin net.numRx) (Fin net.numRx) ℂ) := by rfl

/-- The target echo signal covariance matrix `Q_i` is positive semidefinite. -/
theorem radarSignalCov_posSemidef (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    (radarSignalCov net ios W i).PosSemidef := by
  rw [radarSignalCov_def]
  exact (W.totalCov_posSemidef.mul_mul_conjTranspose_same (sensingChannel net ios i)).smul
    (sq_nonneg _)

/-- The target echo signal covariance matrix `Q_i` is Hermitian. -/
theorem radarSignalCov_isHermitian (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    (radarSignalCov net ios W i).IsHermitian :=
  (radarSignalCov_posSemidef net ios W i).isHermitian

/-- The radar interference-plus-noise covariance matrix `T_i` is positive definite. -/
theorem radarInterfNoiseCov_posDef (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    (radarInterfNoiseCov net ios W i).PosDef := by
  rw [radarInterfNoiseCov_def, add_comm]
  have hNoise : ((net.targetNoiseVar i : ℝ) •
      (1 : Matrix (Fin net.numRx) (Fin net.numRx) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (net.targetNoiseVar_pos i)
  have hClutter := posSemidef_sum_finset (net.sameSectorTargets i)
    (fun o ↦ (net.rcsCoeff o ^ 2 : ℝ) •
      (sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ))
    fun o _ ↦ (W.totalCov_posSemidef.mul_mul_conjTranspose_same (sensingChannel net ios o)).smul
      (sq_nonneg _)
  exact hNoise.add_posSemidef hClutter

/-- The radar interference-plus-noise covariance matrix `T_i` is Hermitian. -/
theorem radarInterfNoiseCov_isHermitian (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    (radarInterfNoiseCov net ios W i).IsHermitian :=
  (radarInterfNoiseCov_posDef net ios W i).isHermitian

/-! ### 2. Complex and Generalized Rayleigh Quotients (Eqs. 660–662) -/

/-- Standard Rayleigh quotient `Re(xᴴ A x) / Re(xᴴ x)` for a complex matrix `A`,
specialized from `Matrix.genRayleigh`. -/
abbrev complexRayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ :=
  Matrix.genRayleigh A 1 x

theorem complexRayleigh_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    complexRayleigh A x = Complex.re (star x ⬝ᵥ (A *ᵥ x)) / Complex.re (star x ⬝ᵥ x) := by
  rw [complexRayleigh, Matrix.genRayleigh_def, Matrix.one_mulVec]

/-- Generalized Rayleigh quotient `Re(gᴴ Q g) / Re(gᴴ T g)` for complex matrices `Q, T`,
specialized from `Matrix.genRayleigh`. -/
abbrev generalizedRayleigh {n : ℕ} (Q T : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℂ) : ℝ :=
  Matrix.genRayleigh Q T g

theorem generalizedRayleigh_def {n : ℕ} (Q T : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℂ) :
    generalizedRayleigh Q T g =
      Complex.re (star g ⬝ᵥ (Q *ᵥ g)) / Complex.re (star g ⬝ᵥ (T *ᵥ g)) := rfl

@[simp, grind =]
theorem generalizedRayleigh_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℂ) :
    generalizedRayleigh Q 1 g = complexRayleigh Q g := by
  rw [generalizedRayleigh_def, complexRayleigh_def, Matrix.one_mulVec]

private lemma re_dotProduct_smul_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (g : Fin n → ℂ) :
    Complex.re (star (c • g) ⬝ᵥ (M *ᵥ (c • g))) =
      ‖c‖ ^ 2 * Complex.re (star g ⬝ᵥ (M *ᵥ g)) := by
  have hstar : star (c • g) = star c • star g := by ext r; simp
  rw [hstar, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul]

/-- Scale invariance of the generalized Rayleigh quotient under nonzero rescaling `c • g`. -/
theorem generalizedRayleigh_smul {n : ℕ} (Q T : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℂ)
    {c : ℂ} (hc : c ≠ 0) :
    generalizedRayleigh Q T (c • g) = generalizedRayleigh Q T g :=
  Matrix.genRayleigh_smul Q T g hc

/-- Scale invariance of the complex Rayleigh quotient under nonzero rescaling `c • x`. -/
theorem complexRayleigh_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ)
    {c : ℂ} (hc : c ≠ 0) :
    complexRayleigh A (c • x) = complexRayleigh A x := by
  simpa only [generalizedRayleigh_one] using generalizedRayleigh_smul A 1 x hc

/-- Target `i`'s SDR sensing SINR equals the generalized Rayleigh quotient `(Q_i, T_i)` at
`g i` (Eqs. 625, 653, 661). -/
theorem targetSINRSdr_eq_generalizedRayleigh (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    targetSINRSdr net ios W g i =
      generalizedRayleigh (radarSignalCov net ios W i) (radarInterfNoiseCov net ios W i) (g i) := by
  rw [targetSINRSdr_def, generalizedRayleigh_def, radarSignalCov_def, radarInterfNoiseCov_def]
  congr 1
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

/-- Active-beamformer sensing SINR equals the generalized Rayleigh quotient under `W.toSdr`. -/
theorem targetSINR_eq_generalizedRayleigh (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    targetSINR net ios W g i =
      generalizedRayleigh (radarSignalCov net ios W.toSdr i)
        (radarInterfNoiseCov net ios W.toSdr i) (g i) := by
  rw [targetSINR_def, targetSINRSdr_eq_generalizedRayleigh]

/-! ### 3. Whitening Transformation via Matrix Square Root (Eqs. 663–674) -/

/-- Hermitian square-root whitening matrix `B = CFC.sqrt T` (Eq. 668). -/
def whiteningMat {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  CFC.sqrt T

theorem whiteningMat_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    whiteningMat T = CFC.sqrt T := by rfl

@[simp, grind =]
theorem whiteningMat_one {n : ℕ} : whiteningMat (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [whiteningMat_def, CFC.sqrt_one]

/-- The whitening matrix `CFC.sqrt T` is always positive semidefinite. -/
theorem whiteningMat_posSemidef {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    (whiteningMat T).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg T)

/-- The whitening matrix `B = CFC.sqrt T` is Hermitian (Eq. 668). -/
theorem whiteningMat_isHermitian {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    (whiteningMat T).IsHermitian :=
  (whiteningMat_posSemidef T).isHermitian

/-- For positive-definite `T`, the whitening matrix `B = CFC.sqrt T` is positive definite
(Eq. 668). -/
theorem whiteningMat_posDef {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosDef) :
    (whiteningMat T).PosDef := by
  have hB_psd := whiteningMat_posSemidef T
  have hB_unit : IsUnit (whiteningMat T) := by
    rw [whiteningMat_def]
    exact hT.isStrictlyPositive.isUnit_cfcSqrt T
  have hdet : IsUnit (whiteningMat T).det := (Matrix.isUnit_iff_isUnit_det _).mp hB_unit
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hB_psd.isHermitian fun x hx ↦ ?_
  refine lt_of_le_of_ne (hB_psd.dotProduct_mulVec_nonneg x) fun h0 ↦ hx ?_
  have hmul : whiteningMat T *ᵥ x = 0 := hB_psd.dotProduct_mulVec_zero_iff.mp h0.symm
  have hinv := congrArg ((whiteningMat T)⁻¹ *ᵥ ·) hmul
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using hinv

/-- Squaring the whitening matrix recovers `T`: `B * B = T` when `T.PosDef` (Eq. 665). -/
theorem whiteningMat_mul_self {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosDef) :
    whiteningMat T * whiteningMat T = T := by
  rw [whiteningMat_def]
  exact CFC.sqrt_mul_sqrt_self T hT.posSemidef.nonneg

/-- The inverse whitening matrix `B⁻¹` is Hermitian (Eq. 668). -/
theorem whiteningMat_inv_isHermitian {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    (whiteningMat T)⁻¹.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, (whiteningMat_isHermitian T).eq]

/-- For positive-definite `T`, `B⁻¹` is positive definite. -/
theorem whiteningMat_inv_posDef {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosDef) :
    (whiteningMat T)⁻¹.PosDef :=
  (whiteningMat_posDef hT).inv

/-- The whitened covariance matrix `B⁻¹ * Q * B⁻¹` is positive semidefinite when `Q` is PSD. -/
theorem posSemidef_whitenedCov {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    (T : Matrix (Fin n) (Fin n) ℂ) :
    ((whiteningMat T)⁻¹ * Q * (whiteningMat T)⁻¹).PosSemidef := by
  have hBinv : ((whiteningMat T)⁻¹)ᴴ = (whiteningMat T)⁻¹ :=
    (whiteningMat_inv_isHermitian T).eq
  simpa only [hBinv] using hQ.mul_mul_conjTranspose_same (whiteningMat T)⁻¹

/-- The whitened covariance matrix `B⁻¹ * Q * B⁻¹` is Hermitian when `Q` is PSD. -/
theorem isHermitian_whitenedCov {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    (T : Matrix (Fin n) (Fin n) ℂ) :
    ((whiteningMat T)⁻¹ * Q * (whiteningMat T)⁻¹).IsHermitian :=
  (posSemidef_whitenedCov hQ T).isHermitian

/-- Nonzero vectors remain nonzero under multiplication by the whitening matrix `B`. -/
theorem whiteningMat_mulVec_ne_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosDef)
    {g : Fin n → ℂ} (hg : g ≠ 0) :
    whiteningMat T *ᵥ g ≠ 0 := by
  intro h0
  have hdet : IsUnit (whiteningMat T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (whiteningMat_posDef hT).isUnit
  have hinv := congrArg ((whiteningMat T)⁻¹ *ᵥ ·) h0
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  exact hg hinv

private lemma whitened_quad_identities {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosDef) (g : Fin n → ℂ) :
    star (whiteningMat T *ᵥ g) ⬝ᵥ
        (((whiteningMat T)⁻¹ * Q * (whiteningMat T)⁻¹) *ᵥ (whiteningMat T *ᵥ g)) =
      star g ⬝ᵥ (Q *ᵥ g) ∧
      star (whiteningMat T *ᵥ g) ⬝ᵥ (whiteningMat T *ᵥ g) = star g ⬝ᵥ (T *ᵥ g) := by
  set B := whiteningMat T
  have hB_herm : Bᴴ = B := (whiteningMat_isHermitian T).eq
  have hB_sq : B * B = T := whiteningMat_mul_self hT
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp (whiteningMat_posDef hT).isUnit
  have hBinv_B : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  constructor
  · rw [Matrix.star_mulVec, hB_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    have hmat : B * (B⁻¹ * Q * B⁻¹) * B = Q := by
      simp only [Matrix.mul_assoc, hBinv_B, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hdet, Matrix.one_mul]
    rw [hmat]
  · rw [Matrix.star_mulVec, hB_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hB_sq]

/-- Whitening equivalence (Eq. 671): for `g ≠ 0` and `T ≻ 0`, `f = B *ᵥ g ≠ 0` and
`generalizedRayleigh Q T g = complexRayleigh (B⁻¹ * Q * B⁻¹) f`. -/
theorem generalizedRayleigh_eq_complexRayleigh_whitened {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosDef)
    {g : Fin n → ℂ} (hg : g ≠ 0) :
    whiteningMat T *ᵥ g ≠ 0 ∧
      generalizedRayleigh Q T g =
        complexRayleigh ((whiteningMat T)⁻¹ * Q * (whiteningMat T)⁻¹) (whiteningMat T *ᵥ g) := by
  refine ⟨whiteningMat_mulVec_ne_zero hT hg, ?_⟩
  obtain ⟨hnum, hden⟩ := whitened_quad_identities Q hT g
  rw [generalizedRayleigh_def, complexRayleigh_def, hnum, hden]

/-- Inverse whitening identity: for `T ≻ 0` and any `f`,
`generalizedRayleigh Q T (B⁻¹ *ᵥ f) = complexRayleigh (B⁻¹ * Q * B⁻¹) f`. -/
theorem generalizedRayleigh_whiteningMat_inv_mulVec {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosDef)
    (f : Fin n → ℂ) :
    generalizedRayleigh Q T ((whiteningMat T)⁻¹ *ᵥ f) =
      complexRayleigh ((whiteningMat T)⁻¹ * Q * (whiteningMat T)⁻¹) f := by
  have hdet : IsUnit (whiteningMat T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (whiteningMat_posDef hT).isUnit
  have hBBinv : whiteningMat T *ᵥ ((whiteningMat T)⁻¹ *ᵥ f) = f := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  obtain ⟨hnum, hden⟩ := whitened_quad_identities Q hT ((whiteningMat T)⁻¹ *ᵥ f)
  rw [hBBinv] at hnum hden
  rw [generalizedRayleigh_def, complexRayleigh_def, hnum, hden]

/-! ### 4. Top-Eigenvector Optimality and Sub-Problem 1 Solution (Eqs. 676–681) -/

private lemma re_inner_toLp_eq_re_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    RCLike.re ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 x)⟫_ℂ =
      Complex.re (star x ⬝ᵥ (A *ᵥ x)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, RCLike.re_eq_complex_re, dotProduct_comm]
  rfl

private lemma norm_sq_toLp_eq_re_dotProduct {n : ℕ} (x : Fin n → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ ^ 2 = Complex.re (star x ⬝ᵥ x) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma re_dotProduct_self_eq_sum_norm_sq {n : ℕ} (x : Fin n → ℂ) :
    Complex.re (star x ⬝ᵥ x) = ∑ r : Fin n, ‖x r‖ ^ 2 := by
  rw [← norm_sq_toLp_eq_re_dotProduct, EuclideanSpace.norm_sq_eq]

private lemma re_dotProduct_self_pos {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) :
    0 < Complex.re (star x ⬝ᵥ x) := by
  rw [re_dotProduct_self_eq_sum_norm_sq]
  obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun r _ ↦ sq_nonneg _)
    ⟨r0, Finset.mem_univ r0, sq_pos_of_pos (norm_pos_iff.mpr hr0)⟩

/-- Upper bound on the complex Rayleigh quotient by the largest eigenvalue of a Hermitian
matrix. -/
theorem complexRayleigh_le_maxEigenvalue {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {x : Fin n → ℂ} (hx : x ≠ 0) :
    complexRayleigh A x ≤ hA.maxEigenvalue := by
  rw [complexRayleigh_def, div_le_iff₀ (re_dotProduct_self_pos hx),
    ← re_inner_toLp_eq_re_dotProduct, ← norm_sq_toLp_eq_re_dotProduct]
  exact hA.re_inner_le_maxEigenvalue_mul_norm_sq (WithLp.toLp 2 x)

/-- Existence of a unit-norm top eigenvector achieving `complexRayleigh A f = hA.maxEigenvalue`
(Eqs. 676–678). -/
theorem exists_topEigenvector {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    let : NeZero n := ⟨hn.ne'⟩
    ∃ f : Fin n → ℂ,
      f ≠ 0 ∧
      (∑ r : Fin n, ‖f r‖ ^ 2 = 1) ∧
      A *ᵥ f = (hA.maxEigenvalue : ℂ) • f ∧
      complexRayleigh A f = hA.maxEigenvalue := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, hi⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
  let f : Fin n → ℂ := ⇑(hA.eigenvectorBasis i)
  have hnorm_sq : ∑ r : Fin n, ‖f r‖ ^ 2 = 1 := by
    have hb := hA.eigenvectorBasis.norm_eq_one i
    rw [← EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis i)]
    simp [hb]
  have hf_ne : f ≠ 0 := by
    intro h0
    simp [h0] at hnorm_sq
  have heig : A *ᵥ f = (hA.maxEigenvalue : ℂ) • f := by
    have hmul := hA.mulVec_eigenvectorBasis i
    rw [hi] at hmul
    ext r
    simpa [f, Complex.real_smul] using congrFun hmul r
  have hray : complexRayleigh A f = hA.maxEigenvalue := by
    have hreal : star f ⬝ᵥ f = (1 : ℂ) := by
      have hsum : star f ⬝ᵥ f = ∑ r : Fin n, ((‖f r‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum, ← Complex.ofReal_sum, hnorm_sq, Complex.ofReal_one]
    rw [complexRayleigh_def, heig, dotProduct_smul, smul_eq_mul, hreal, mul_one,
      Complex.ofReal_re, Complex.one_re, div_one]
  exact ⟨f, hf_ne, hnorm_sq, heig, hray⟩

/-- Unit-normalized optimal radar receive beamforming vector `g_i^*` for target `i` solving
Sub-Problem 1 (Eq. 678). -/
noncomputable def optimalRadarRxVector (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) : Fin net.numRx → ℂ :=
  let T := radarInterfNoiseCov net ios W i
  let B := whiteningMat T
  let hM := isHermitian_whitenedCov (radarSignalCov_posSemidef net ios W i) T
  let fStar := Classical.choose (exists_topEigenvector net.numRx_pos hM)
  let gRaw := B⁻¹ *ᵥ fStar
  let nrm := Real.sqrt (∑ r : Fin net.numRx, ‖gRaw r‖ ^ 2)
  ((nrm⁻¹ : ℝ) : ℂ) • gRaw

theorem optimalRadarRxVector_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    optimalRadarRxVector net ios W i =
      let T := radarInterfNoiseCov net ios W i
      let B := whiteningMat T
      let hM := isHermitian_whitenedCov (radarSignalCov_posSemidef net ios W i) T
      let fStar := Classical.choose (exists_topEigenvector net.numRx_pos hM)
      let gRaw := B⁻¹ *ᵥ fStar
      let nrm := Real.sqrt (∑ r : Fin net.numRx, ‖gRaw r‖ ^ 2)
      ((nrm⁻¹ : ℝ) : ℂ) • gRaw := by rfl

private lemma whiteningMat_inv_mulVec_ne_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.PosDef) {f : Fin n → ℂ} (hf : f ≠ 0) :
    (whiteningMat T)⁻¹ *ᵥ f ≠ 0 := by
  intro h0
  have hdet : IsUnit (whiteningMat T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (whiteningMat_posDef hT).isUnit
  have hmul := congrArg (whiteningMat T *ᵥ ·) h0
  simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul
  exact hf hmul

/-- The optimal radar receive vector `g_i^*` has unit Euclidean norm (`(g_i^*)ᴴ g_i^* = 1`). -/
theorem optimalRadarRxVector_norm_sq (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    ∑ r : Fin net.numRx, ‖optimalRadarRxVector net ios W i r‖ ^ 2 = 1 := by
  let T := radarInterfNoiseCov net ios W i
  let B := whiteningMat T
  let hM := isHermitian_whitenedCov (radarSignalCov_posSemidef net ios W i) T
  let fStar := Classical.choose (exists_topEigenvector net.numRx_pos hM)
  have hfStar_ne : fStar ≠ 0 := (Classical.choose_spec (exists_topEigenvector net.numRx_pos hM)).1
  have hT : T.PosDef := radarInterfNoiseCov_posDef net ios W i
  let gRaw := B⁻¹ *ᵥ fStar
  have hgRaw_ne : gRaw ≠ 0 := whiteningMat_inv_mulVec_ne_zero hT hfStar_ne
  have hsum_pos : 0 < ∑ r : Fin net.numRx, ‖gRaw r‖ ^ 2 := by
    rw [← re_dotProduct_self_eq_sum_norm_sq]
    exact re_dotProduct_self_pos hgRaw_ne
  change ∑ r : Fin net.numRx,
    ‖(((Real.sqrt (∑ r : Fin net.numRx, ‖gRaw r‖ ^ 2))⁻¹ : ℝ) : ℂ) • gRaw r‖ ^ 2 = 1
  simp only [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum,
    inv_pow, Real.sq_sqrt hsum_pos.le]
  exact inv_mul_cancel₀ hsum_pos.ne'

/-- The optimal radar receive vector `g_i^*` is nonzero. -/
theorem optimalRadarRxVector_ne_zero (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    optimalRadarRxVector net ios W i ≠ 0 := by
  intro h0
  have h1 := optimalRadarRxVector_norm_sq net ios W i
  simp [h0] at h1

/-- The optimal radar receive vector achieves the maximum eigenvalue of `B_i⁻¹ Q_i B_i⁻¹`. -/
theorem optimalRadarRxVector_rayleigh_eq_maxEigenvalue (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    let : NeZero net.numRx := ⟨net.numRx_pos.ne'⟩
    let Q := radarSignalCov net ios W i
    let T := radarInterfNoiseCov net ios W i
    let hM := isHermitian_whitenedCov (radarSignalCov_posSemidef net ios W i) T
    generalizedRayleigh Q T (optimalRadarRxVector net ios W i) = hM.maxEigenvalue := by
  let : NeZero net.numRx := ⟨net.numRx_pos.ne'⟩
  let Q := radarSignalCov net ios W i
  let T := radarInterfNoiseCov net ios W i
  let B := whiteningMat T
  let hM := isHermitian_whitenedCov (radarSignalCov_posSemidef net ios W i) T
  have hspec := Classical.choose_spec (exists_topEigenvector net.numRx_pos hM)
  let fStar := Classical.choose (exists_topEigenvector net.numRx_pos hM)
  have hfStar_ray : complexRayleigh (B⁻¹ * Q * B⁻¹) fStar = hM.maxEigenvalue := hspec.2.2.2
  have hT : T.PosDef := radarInterfNoiseCov_posDef net ios W i
  let gRaw := B⁻¹ *ᵥ fStar
  have hgRaw_ne : gRaw ≠ 0 := whiteningMat_inv_mulVec_ne_zero hT hspec.1
  have hsum_pos : 0 < ∑ r : Fin net.numRx, ‖gRaw r‖ ^ 2 := by
    rw [← re_dotProduct_self_eq_sum_norm_sq]
    exact re_dotProduct_self_pos hgRaw_ne
  have hnrm_ne : (((Real.sqrt (∑ r : Fin net.numRx, ‖gRaw r‖ ^ 2))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr hsum_pos)
  change generalizedRayleigh Q T
    ((((Real.sqrt (∑ r : Fin net.numRx, ‖gRaw r‖ ^ 2))⁻¹ : ℝ) : ℂ) • gRaw) = hM.maxEigenvalue
  rw [generalizedRayleigh_smul Q T gRaw hnrm_ne,
    generalizedRayleigh_whiteningMat_inv_mulVec Q hT fStar, hfStar_ray]

/-- Global optimality of `optimalRadarRxVector` for the generalized Rayleigh quotient (Eq. 661):
for any nonzero `g`, `generalizedRayleigh Q_i T_i g ≤ generalizedRayleigh Q_i T_i g_i^*`. -/
theorem optimalRadarRxVector_isMax (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) {g : Fin net.numRx → ℂ} (hg : g ≠ 0) :
    generalizedRayleigh (radarSignalCov net ios W i) (radarInterfNoiseCov net ios W i) g ≤
      generalizedRayleigh (radarSignalCov net ios W i) (radarInterfNoiseCov net ios W i)
        (optimalRadarRxVector net ios W i) := by
  let : NeZero net.numRx := ⟨net.numRx_pos.ne'⟩
  let Q := radarSignalCov net ios W i
  let T := radarInterfNoiseCov net ios W i
  have hT : T.PosDef := radarInterfNoiseCov_posDef net ios W i
  have hM := isHermitian_whitenedCov (radarSignalCov_posSemidef net ios W i) T
  obtain ⟨hf_ne, heq⟩ := generalizedRayleigh_eq_complexRayleigh_whitened Q hT hg
  rw [heq, optimalRadarRxVector_rayleigh_eq_maxEigenvalue]
  exact complexRayleigh_le_maxEigenvalue hM hf_ne

/-- Global optimality of `optimalRadarRxVector` for each target's SDR sensing SINR (Eq. 653). -/
theorem targetSINRSdr_le_optimal (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) (hg : g i ≠ 0) :
    targetSINRSdr net ios W g i ≤
      targetSINRSdr net ios W (optimalRadarRxVector net ios W) i := by
  rw [targetSINRSdr_eq_generalizedRayleigh, targetSINRSdr_eq_generalizedRayleigh]
  exact optimalRadarRxVector_isMax net ios W i hg

/-- Single-target SINR optimality phrased with a constant receive filter `fun _ ↦ g_i^*`. -/
theorem targetSINRSdr_le_optimal_const (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) (hg : g i ≠ 0) :
    targetSINRSdr net ios W g i ≤
      targetSINRSdr net ios W (fun _ ↦ optimalRadarRxVector net ios W i) i := by
  rw [targetSINRSdr_eq_generalizedRayleigh, targetSINRSdr_eq_generalizedRayleigh]
  exact optimalRadarRxVector_isMax net ios W i hg

/-- Monotonicity of Sub-Problem 1 in the BCD algorithm (Appendix A Step 3,
`bare_jrnl.tex:1038-1048`): updating all receive filters to `optimalRadarRxVector` non-strictly
increases the worst-case target SINR. -/
theorem subproblem1_minSINR_mono (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (gPrev : Fin net.numTargets → (Fin net.numRx → ℂ))
    (hg : ∀ i : Fin net.numTargets, gPrev i ≠ 0) :
    minTargetSINRSdr net ios W gPrev ≤
      minTargetSINRSdr net ios W (optimalRadarRxVector net ios W) := by
  rw [le_minTargetSINRSdr_iff]
  intro i
  exact (minTargetSINRSdr_le net ios W gPrev i).trans
    (targetSINRSdr_le_optimal net ios W gPrev i (hg i))

/-- Active-beamformer monotonicity of Sub-Problem 1 (`minTargetSINR`). -/
theorem subproblem1_minSINR_active_mono (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (gPrev : Fin net.numTargets → (Fin net.numRx → ℂ))
    (hg : ∀ i : Fin net.numTargets, gPrev i ≠ 0) :
    minTargetSINR net ios W gPrev ≤
      minTargetSINR net ios W (optimalRadarRxVector net ios W.toSdr) := by
  rw [minTargetSINR_eq_sdr, minTargetSINR_eq_sdr]
  exact subproblem1_minSINR_mono net ios W.toSdr gPrev hg

/-! ### 5. Receive-Beam Energy Normalization and Problem (P1.1) Arbitrary Fixed Norm -/

/-- Receive-beam energy normalization without loss of generality (Section II / III-A,
`bare_jrnl.tex:650`): any nonzero receive filter family `g` can be rescaled target-wise to
unit Euclidean norm while preserving the minimum target SINR. -/
theorem exists_unitNorm_minTargetSINR_eq (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (hg : ∀ i : Fin net.numTargets, g i ≠ 0) :
    ∃ g' : Fin net.numTargets → (Fin net.numRx → ℂ),
      (∀ i : Fin net.numTargets, ∑ r : Fin net.numRx, ‖g' i r‖ ^ 2 = 1) ∧
      minTargetSINRSdr net ios W g' = minTargetSINRSdr net ios W g := by
  let c : Fin net.numTargets → ℂ :=
    fun i ↦ ((Real.sqrt (∑ r : Fin net.numRx, ‖g i r‖ ^ 2))⁻¹ : ℝ)
  let g' : Fin net.numTargets → (Fin net.numRx → ℂ) := fun i ↦ c i • g i
  have hsum_pos (i : Fin net.numTargets) : 0 < ∑ r : Fin net.numRx, ‖g i r‖ ^ 2 := by
    rw [← re_dotProduct_self_eq_sum_norm_sq]
    exact re_dotProduct_self_pos (hg i)
  have hc_ne (i : Fin net.numTargets) : c i ≠ 0 := by
    dsimp [c]
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (hsum_pos i))
  have hnorm (i : Fin net.numTargets) : ∑ r : Fin net.numRx, ‖g' i r‖ ^ 2 = 1 := by
    dsimp [g', c]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt (hsum_pos i).le]
    exact inv_mul_cancel₀ (hsum_pos i).ne'
  have hsinr (i : Fin net.numTargets) :
      targetSINRSdr net ios W g' i = targetSINRSdr net ios W g i := by
    rw [targetSINRSdr_eq_generalizedRayleigh, targetSINRSdr_eq_generalizedRayleigh]
    exact generalizedRayleigh_smul _ _ (g i) (hc_ne i)
  refine ⟨g', hnorm, le_antisymm ?_ ?_⟩
  · rw [le_minTargetSINRSdr_iff]
    intro i
    rw [← hsinr i]
    exact minTargetSINRSdr_le net ios W g' i
  · rw [le_minTargetSINRSdr_iff]
    intro i
    rw [hsinr i]
    exact minTargetSINRSdr_le net ios W g i

/-- Upper bound for Problem (P1.1) with arbitrary fixed norm `fᴴ f = r > 0`
(`bare_jrnl.tex:670-675`): `Re(fᴴ A f) ≤ r * λ_max(A)`. -/
theorem p11_fixed_norm_le {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {r : ℝ} (hr : 0 < r) {f : Fin n → ℂ}
    (hf : ∑ a : Fin n, ‖f a‖ ^ 2 = r) :
    let : NeZero n := ⟨hn.ne'⟩
    Complex.re (star f ⬝ᵥ (A *ᵥ f)) ≤ r * hA.maxEigenvalue := by
  let : NeZero n := ⟨hn.ne'⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    simp [h0] at hf
    linarith
  have hden : Complex.re (star f ⬝ᵥ f) = r := by
    rw [re_dotProduct_self_eq_sum_norm_sq, hf]
  have hray := complexRayleigh_le_maxEigenvalue hA hf_ne
  rw [complexRayleigh_def, hden, div_le_iff₀ hr] at hray
  linarith

/-- Attainment of the optimal value `r * λ_max(A)` for Problem (P1.1) with arbitrary fixed norm
`fᴴ f = r > 0` (`bare_jrnl.tex:670-675`). -/
theorem p11_fixed_norm_attained {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {r : ℝ} (hr : 0 < r) :
    let : NeZero n := ⟨hn.ne'⟩
    ∃ fStar : Fin n → ℂ,
      (∑ a : Fin n, ‖fStar a‖ ^ 2 = r) ∧
      Complex.re (star fStar ⬝ᵥ (A *ᵥ fStar)) = r * hA.maxEigenvalue := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨f, _, hnorm, _, hray⟩ := exists_topEigenvector hn hA
  let c : ℂ := ((Real.sqrt r : ℝ) : ℂ)
  let fStar : Fin n → ℂ := c • f
  refine ⟨fStar, ?_, ?_⟩
  · dsimp [fStar, c]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum, hnorm, mul_one,
      Real.sq_sqrt hr.le]
  · have hquad : Complex.re (star fStar ⬝ᵥ (A *ᵥ fStar)) =
        r * Complex.re (star f ⬝ᵥ (A *ᵥ f)) := by
      dsimp [fStar]
      rw [re_dotProduct_smul_quad]
      congr 1
      simp [c, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt hr.le]
    have hf_val : Complex.re (star f ⬝ᵥ (A *ᵥ f)) = hA.maxEigenvalue := by
      have hden : Complex.re (star f ⬝ᵥ f) = 1 := by
        rw [re_dotProduct_self_eq_sum_norm_sq, hnorm]
      rw [complexRayleigh_def, hden, div_one] at hray
      exact hray
    rw [hquad, hf_val]

end

end Papers.arxiv_2307_06605
