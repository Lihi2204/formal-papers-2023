module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingyang Chen, Yuncong Li, Miaowen Wen,
   Duoying Zhang, Bingli Jiao, Zhiguo Ding, Theodoros A. Tsiftsis, H. Vincent Poor,
   "Next-Generation Full Duplex Networking System Empowered by Reconfigurable Intelligent
   Surfaces", arXiv:2305.01341 (v1), https://arxiv.org/abs/2305.01341v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Multi-Cell Full-Duplex RIS-Empowered MIMO Network Model and Sum-Rate Problem

System model, transmitted and received baseband signals, interference-plus-noise covariance
matrices, achievable uplink/downlink rates, and the sum-rate maximization problem for a multi-cell
full-duplex (FD) wireless network assisted by a reconfigurable intelligent surface (RIS).

## Main declarations

* `Papers.arxiv_2305_01341.NetworkDimensions`: cell count, uplink/downlink user counts, base
  station and user transmit/receive antenna counts, data stream counts, and RIS elements.
* `Papers.arxiv_2305_01341.NetworkChannels`: direct and RIS-reflected complex channel matrices
  across all cells and users.
* `Papers.arxiv_2305_01341.NetworkNoiseAndSic`: self-interference cancellation (SIC)
  coefficients, AWGN noise variances, and base station / user transmit power budgets.
* `Papers.arxiv_2305_01341.PrecoderMatrices`: active transmit precoding (TPC) matrices.
* `Papers.arxiv_2305_01341.IsPhysicalNoiseAndSic`,
  `Papers.arxiv_2305_01341.IsUnitModulusPhase`, `Papers.arxiv_2305_01341.IsFeasiblePrecoder`:
  physical admissibility and power/unit-modulus constraint predicates.
* `Papers.arxiv_2305_01341.phaseVecOfAngles`, `Papers.arxiv_2305_01341.risPhaseMatrix`,
  `Papers.arxiv_2305_01341.isUnitModulusPhase_iff_exists_angles`: angle parameterization
  $\varphi_m = e^{j \theta_m}$ on $[0, 2\pi)$ and diagonal RIS phase-shift matrix $\mathbf{\Phi}$.
* `Papers.arxiv_2305_01341.effChanDlBs`, `Papers.arxiv_2305_01341.effChanBsBs`,
  `Papers.arxiv_2305_01341.effChanBsUl`, `Papers.arxiv_2305_01341.effChanDlUl`:
  superposed direct and RIS-reflected effective channel matrices.
* `Papers.arxiv_2305_01341.bsReceivedSignal`, `Papers.arxiv_2305_01341.dlReceivedSignal`,
  `Papers.arxiv_2305_01341.bsReceivedSignal_eq_decomp`,
  `Papers.arxiv_2305_01341.dlReceivedSignal_eq_decomp`: compact received signal models and
  exact five-term desired/intra-cell/inter-cell/self-interference decompositions.
* `Papers.arxiv_2305_01341.ulInterferenceCov`, `Papers.arxiv_2305_01341.dlInterferenceCov`,
  `Papers.arxiv_2305_01341.ulInterferenceCov_posDef`,
  `Papers.arxiv_2305_01341.dlInterferenceCov_posDef`: interference-plus-noise covariance
  matrices and their strict positive-definiteness.
* `Papers.arxiv_2305_01341.ulRate`, `Papers.arxiv_2305_01341.dlRate`,
  `Papers.arxiv_2305_01341.sumRate`, `Papers.arxiv_2305_01341.IsOptimalSumRate`,
  `Papers.arxiv_2305_01341.exists_isOptimalSumRate`: achievable rates, non-negativity, the
  joint sum-rate maximization problem, and global attainment over the compact feasible set.

## Source correspondence

Formalized from `arXiv:2305.01341v1` (`TWC.tex`):

* Section II-A (`TWC.tex`, lines 238–341, equations (1)–(12)): `NetworkDimensions`,
  `NetworkChannels`,
  `NetworkNoiseAndSic`, `PrecoderMatrices`, `phaseVecOfAngles`, `risPhaseMatrix`, `effChanDlBs`,
  `effChanBsBs`, `effChanBsUl`, `effChanDlUl`, `sicAttenuation`, `dlTransmitSignal`,
  `ulTransmitSignal`, `bsReceivedSignal`, `dlReceivedSignal`, `bsReceivedSignal_eq_decomp`,
  `dlReceivedSignal_eq_decomp`, `ulInterferenceCov`, `dlInterferenceCov`, `ulRate`, `dlRate`.
* Section II-B, Problem (13) (`\label{OF:original}`, `TWC.tex`, lines 344–354): `sumRate`,
  `IsFeasiblePrecoder`, `IsUnitModulusPhase`, `IsOptimalSumRate`, `exists_isOptimalSumRate`.
-/

public section

open scoped Matrix ComplexOrder BigOperators

namespace Papers.arxiv_2305_01341

/-! ### 1. Matrix Positivity and Determinant Preliminaries -/

section MatrixPrelims

private lemma re_dotProduct_mulVec_posSemidef {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (x : n → ℂ) :
    0 ≤ Complex.re (star x ⬝ᵥ A *ᵥ x) :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1

private lemma re_dotProduct_mulVec_posDef {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {x : n → ℂ} (hx : x ≠ 0) :
    0 < Complex.re (star x ⬝ᵥ A *ᵥ x) :=
  (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos hx)).1

private lemma posSemidef_add_posDef {n : Type*}
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  rw [add_comm]
  exact hB.add_posSemidef hA

private lemma posSemidef_smul_of_nonneg {n : Type*}
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef :=
  hA.smul (Complex.zero_le_real.mpr hc)

private lemma posSemidef_sum_univ {α m : Type*} [Fintype α]
    (f : α → Matrix m m ℂ) (hf : ∀ a, (f a).PosSemidef) :
    (∑ a : α, f a).PosSemidef :=
  Finset.sum_induction f (fun M ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun a _ ↦ hf a

/-- For a positive-definite matrix `V` and any `X : Matrix m b ℂ`, the matrix
`1 + X * Xᴴ * V⁻¹` has real determinant at least `1`. -/
theorem one_le_re_det_one_add_mul_conjTranspose_mul_inv
    {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b]
    (X : Matrix m b ℂ) {V : Matrix m m ℂ} (hV : V.PosDef) :
    1 ≤ Complex.re (1 + X * Xᴴ * V⁻¹).det := by
  classical
  have hsylv : (1 + X * Xᴴ * V⁻¹).det = (1 + Xᴴ * V⁻¹ * X).det := by
    rw [Matrix.mul_assoc X Xᴴ V⁻¹, Matrix.det_one_add_mul_comm]
  have hN : (1 + Xᴴ * V⁻¹ * X).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hV.inv.posSemidef.conjTranspose_mul_mul_same X)
  have heig : ∀ i, 1 ≤ hN.1.eigenvalues i := by
    intro i
    have hnorm : (star (hN.1.eigenvectorBasis i : b → ℂ)) ⬝ᵥ
        (hN.1.eigenvectorBasis i : b → ℂ) = 1 := by
      have hn : inner ℂ (hN.1.eigenvectorBasis i) (hN.1.eigenvectorBasis i) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hN.1.eigenvectorBasis.orthonormal.1 i]
        norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hn
      exact hn
    have hmul : (1 + Xᴴ * V⁻¹ * X) *ᵥ (hN.1.eigenvectorBasis i : b → ℂ) =
        ((hN.1.eigenvalues i : ℝ) : ℂ) • (hN.1.eigenvectorBasis i : b → ℂ) := by
      simpa [RCLike.real_smul_eq_coe_smul] using hN.1.mulVec_eigenvectorBasis i
    have hquad : ((hN.1.eigenvalues i : ℝ) : ℂ) =
        1 + (star (hN.1.eigenvectorBasis i : b → ℂ)) ⬝ᵥ
          ((Xᴴ * V⁻¹ * X) *ᵥ (hN.1.eigenvectorBasis i : b → ℂ)) := by
      have h1 : (star (hN.1.eigenvectorBasis i : b → ℂ)) ⬝ᵥ
          ((1 + Xᴴ * V⁻¹ * X) *ᵥ (hN.1.eigenvectorBasis i : b → ℂ)) =
          ((hN.1.eigenvalues i : ℝ) : ℂ) := by
        rw [hmul, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
      rw [← h1, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hnorm]
    have hpsd : (Xᴴ * V⁻¹ * X).PosSemidef := hV.inv.posSemidef.conjTranspose_mul_mul_same X
    have hre := congrArg Complex.re hquad
    simp only [Complex.ofReal_re, Complex.add_re, Complex.one_re] at hre
    linarith [re_dotProduct_mulVec_posSemidef hpsd (hN.1.eigenvectorBasis i : b → ℂ)]
  have hdet : (1 + Xᴴ * V⁻¹ * X).det = ∏ i : b, ((hN.1.eigenvalues i : ℝ) : ℂ) :=
    hN.1.det_eq_prod_eigenvalues
  rw [hsylv, hdet, ← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.one_le_prod₀ fun i _ ↦ heig i

/-- For a positive-definite matrix `V` and any `X : Matrix m b ℂ`, the determinant
`det (1 + X * Xᴴ * V⁻¹)` has zero imaginary part. -/
theorem im_det_one_add_mul_conjTranspose_mul_inv_eq_zero
    {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b]
    (X : Matrix m b ℂ) {V : Matrix m m ℂ} (hV : V.PosDef) :
    Complex.im (1 + X * Xᴴ * V⁻¹).det = 0 := by
  classical
  have hsylv : (1 + X * Xᴴ * V⁻¹).det = (1 + Xᴴ * V⁻¹ * X).det := by
    rw [Matrix.mul_assoc X Xᴴ V⁻¹, Matrix.det_one_add_mul_comm]
  have hN : (1 + Xᴴ * V⁻¹ * X).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hV.inv.posSemidef.conjTranspose_mul_mul_same X)
  have hdet : (1 + Xᴴ * V⁻¹ * X).det = ∏ i : b, ((hN.1.eigenvalues i : ℝ) : ℂ) :=
    hN.1.det_eq_prod_eigenvalues
  rw [hsylv, hdet, ← Complex.ofReal_prod, Complex.ofReal_im]

/-- For a positive-definite matrix `V` and any `U : Matrix b m ℂ`, `B : Matrix m b ℂ`, the MSE
covariance matrix `(U * B - 1) * (U * B - 1)ᴴ + U * V * Uᴴ` is strictly positive definite. -/
theorem posDef_mse_matrix
    {m b : Type*} [Fintype m] [Fintype b] [DecidableEq b]
    (U : Matrix b m ℂ) (B : Matrix m b ℂ) {V : Matrix m m ℂ} (hV : V.PosDef) :
    ((U * B - 1) * (U * B - 1)ᴴ + U * V * Uᴴ).PosDef := by
  classical
  have hterm1 : ((U * B - 1) * (U * B - 1)ᴴ).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose (U * B - 1)
  have hterm2 : (U * V * Uᴴ).PosSemidef := hV.posSemidef.mul_mul_conjTranspose_same U
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hterm1.isHermitian.add hterm2.isHermitian)
    fun x hx ↦ ?_
  have him : Complex.im (star x ⬝ᵥ ((U * B - 1) * (U * B - 1)ᴴ + U * V * Uᴴ) *ᵥ x) = 0 := by
    simpa [RCLike.star_def] using
      (hterm1.isHermitian.add hterm2.isHermitian).im_star_dotProduct_mulVec_self x
  have h1 : 0 ≤ Complex.re (star x ⬝ᵥ ((U * B - 1) * (U * B - 1)ᴴ) *ᵥ x) :=
    re_dotProduct_mulVec_posSemidef hterm1 x
  have h2 : 0 ≤ Complex.re (star x ⬝ᵥ (U * V * Uᴴ) *ᵥ x) :=
    re_dotProduct_mulVec_posSemidef hterm2 x
  have hadd : Complex.re (star x ⬝ᵥ ((U * B - 1) * (U * B - 1)ᴴ + U * V * Uᴴ) *ᵥ x) =
      Complex.re (star x ⬝ᵥ ((U * B - 1) * (U * B - 1)ᴴ) *ᵥ x) +
        Complex.re (star x ⬝ᵥ (U * V * Uᴴ) *ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  refine Complex.pos_iff.mpr ⟨?_, him.symm⟩
  rw [hadd]
  by_cases hUx : Uᴴ *ᵥ x = 0
  · have hBx : (U * B - 1)ᴴ *ᵥ x = -x := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hUx, Matrix.mulVec_zero,
        zero_sub]
    have hst : star x ᵥ* (U * B - 1) = star ((U * B - 1)ᴴ *ᵥ x) := by
      have h := (Matrix.star_mulVec (U * B - 1)ᴴ x).symm
      rwa [Matrix.conjTranspose_conjTranspose] at h
    have hpos1 : 0 < Complex.re (star x ⬝ᵥ ((U * B - 1) * (U * B - 1)ᴴ) *ᵥ x) := by
      have heq : star x ⬝ᵥ ((U * B - 1) * (U * B - 1)ᴴ) *ᵥ x = star (-x) ⬝ᵥ (-x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hst, hBx, star_neg]
      rw [heq, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      simpa using re_dotProduct_mulVec_posDef Matrix.PosDef.one hx
    linarith
  · have hst : star x ᵥ* U = star (Uᴴ *ᵥ x) := by
      simpa using (Matrix.star_mulVec Uᴴ x).symm
    have hpos2 : 0 < Complex.re (star x ⬝ᵥ (U * V * Uᴴ) *ᵥ x) := by
      have heq : star x ⬝ᵥ (U * V * Uᴴ) *ᵥ x = star (Uᴴ *ᵥ x) ⬝ᵥ V *ᵥ (Uᴴ *ᵥ x) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hst,
          ← Matrix.mulVec_mulVec]
      rw [heq]
      exact re_dotProduct_mulVec_posDef hV hUx
    linarith

/-- The squared Frobenius trace $\mathrm{Re}\,\mathrm{Tr}(A A^H)$ equals the sum of
squared entry norms $\sum_{i, j} \|A_{i, j}\|^2$. -/
theorem re_trace_mul_conjTranspose_eq_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    Complex.re (A * Aᴴ).trace = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h : A i j * star (A i j) = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

/-- Non-negativity of $\mathrm{Re}\,\mathrm{Tr}(A A^H)$. -/
theorem re_trace_mul_conjTranspose_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : 0 ≤ Complex.re (A * Aᴴ).trace := by
  rw [re_trace_mul_conjTranspose_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

end MatrixPrelims

/-! ### 2. Network Dimensions, Channels, Noise/SIC, and Precoders -/

/-- Dimensions of the multi-cell full-duplex RIS-empowered MIMO network. -/
@[ext]
structure NetworkDimensions where
  /-- Number of cells $L$. -/
  numCells : ℕ
  /-- Number of downlink users $K_l^d$ in cell $l$. -/
  dlUsers : Fin numCells → ℕ
  /-- Number of uplink users $K_l^u$ in cell $l$. -/
  ulUsers : Fin numCells → ℕ
  /-- Number of transmit antennas $M_B^t$ at each base station. -/
  bsTxAntennas : ℕ
  /-- Number of receive antennas $M_B^r$ at each base station. -/
  bsRxAntennas : ℕ
  /-- Number of transmit antennas $M_U^t$ at each user terminal. -/
  userTxAntennas : ℕ
  /-- Number of receive antennas $M_U^r$ at each user terminal. -/
  userRxAntennas : ℕ
  /-- Number of data streams $b_d$ per downlink user. -/
  dlStreams : ℕ
  /-- Number of data streams $b_u$ per uplink user. -/
  ulStreams : ℕ
  /-- Number of passive reflecting elements $M$ on the RIS. -/
  risElements : ℕ

/-- Uniform-user-count constructor where every cell serves `kd` downlink and `ku` uplink users. -/
@[expose] def NetworkDimensions.uniform (numCells kd ku bsTx bsRx userTx userRx dlStreams ulStreams
    risElements : ℕ) : NetworkDimensions where
  numCells := numCells
  dlUsers := fun _ ↦ kd
  ulUsers := fun _ ↦ ku
  bsTxAntennas := bsTx
  bsRxAntennas := bsRx
  userTxAntennas := userTx
  userRxAntennas := userRx
  dlStreams := dlStreams
  ulStreams := ulStreams
  risElements := risElements

@[simp]
theorem NetworkDimensions.uniform_numCells (L kd ku mBt mBr mUt mUr bd bu M : ℕ) :
    (NetworkDimensions.uniform L kd ku mBt mBr mUt mUr bd bu M).numCells = L := by rfl

@[simp]
theorem NetworkDimensions.uniform_dlUsers (L kd ku mBt mBr mUt mUr bd bu M : ℕ) (l : Fin L) :
    (NetworkDimensions.uniform L kd ku mBt mBr mUt mUr bd bu M).dlUsers l = kd := by rfl

@[simp]
theorem NetworkDimensions.uniform_ulUsers (L kd ku mBt mBr mUt mUr bd bu M : ℕ) (l : Fin L) :
    (NetworkDimensions.uniform L kd ku mBt mBr mUt mUr bd bu M).ulUsers l = ku := by rfl

@[simp]
theorem NetworkDimensions.uniform_bsTxAntennas (L kd ku mBt mBr mUt mUr bd bu M : ℕ) :
    (NetworkDimensions.uniform L kd ku mBt mBr mUt mUr bd bu M).bsTxAntennas = mBt := by rfl

@[simp]
theorem NetworkDimensions.uniform_bsRxAntennas (L kd ku mBt mBr mUt mUr bd bu M : ℕ) :
    (NetworkDimensions.uniform L kd ku mBt mBr mUt mUr bd bu M).bsRxAntennas = mBr := by rfl

@[simp]
theorem NetworkDimensions.uniform_userTxAntennas (L kd ku mBt mBr mUt mUr bd bu M : ℕ) :
    (NetworkDimensions.uniform L kd ku mBt mBr mUt mUr bd bu M).userTxAntennas = mUt := by rfl

@[simp]
theorem NetworkDimensions.uniform_userRxAntennas (L kd ku mBt mBr mUt mUr bd bu M : ℕ) :
    (NetworkDimensions.uniform L kd ku mBt mBr mUt mUr bd bu M).userRxAntennas = mUr := by rfl

@[simp]
theorem NetworkDimensions.uniform_dlStreams (L kd ku mBt mBr mUt mUr bd bu M : ℕ) :
    (NetworkDimensions.uniform L kd ku mBt mBr mUt mUr bd bu M).dlStreams = bd := by rfl

@[simp]
theorem NetworkDimensions.uniform_ulStreams (L kd ku mBt mBr mUt mUr bd bu M : ℕ) :
    (NetworkDimensions.uniform L kd ku mBt mBr mUt mUr bd bu M).ulStreams = bu := by rfl

@[simp]
theorem NetworkDimensions.uniform_risElements (L kd ku mBt mBr mUt mUr bd bu M : ℕ) :
    (NetworkDimensions.uniform L kd ku mBt mBr mUt mUr bd bu M).risElements = M := by rfl

/-- Complex baseband channel matrices for all direct and RIS-reflected links. -/
@[ext]
structure NetworkChannels (d : NetworkDimensions) where
  /-- Direct channel $\mathbf{H}_{k_l^d, j}$ from BS $j$ to DL user $k$ in cell $l$. -/
  hDlBs : ∀ l, Fin (d.dlUsers l) → Fin d.numCells →
    Matrix (Fin d.userRxAntennas) (Fin d.bsTxAntennas) ℂ
  /-- Direct channel $\mathbf{H}_{l, j}$ from BS $j$ to BS $l$ (self-interference when $j = l$). -/
  hBsBs : Fin d.numCells → Fin d.numCells →
    Matrix (Fin d.bsRxAntennas) (Fin d.bsTxAntennas) ℂ
  /-- Direct channel $\mathbf{H}_{l, i_j^u}$ from UL user $i$ in cell $j$ to BS $l$. -/
  hBsUl : Fin d.numCells → ∀ j, Fin (d.ulUsers j) →
    Matrix (Fin d.bsRxAntennas) (Fin d.userTxAntennas) ℂ
  /-- Direct channel $\mathbf{H}_{k_l^d, i_j^u}$ from UL user $i$ in cell $j$ to DL user $k$ in
  cell $l$. -/
  hDlUl : ∀ l, Fin (d.dlUsers l) → ∀ j, Fin (d.ulUsers j) →
    Matrix (Fin d.userRxAntennas) (Fin d.userTxAntennas) ℂ
  /-- Channel $\mathbf{G}_{l, R}$ from the RIS to BS $l$. -/
  gBsRis : Fin d.numCells → Matrix (Fin d.bsRxAntennas) (Fin d.risElements) ℂ
  /-- Channel $\mathbf{G}_{k_l^d, R}$ from the RIS to DL user $k$ in cell $l$. -/
  gDlRis : ∀ l, Fin (d.dlUsers l) → Matrix (Fin d.userRxAntennas) (Fin d.risElements) ℂ
  /-- Channel $\mathbf{G}_{R, l}$ from BS $l$ to the RIS. -/
  gRisBs : Fin d.numCells → Matrix (Fin d.risElements) (Fin d.bsTxAntennas) ℂ
  /-- Channel $\mathbf{G}_{R, k_l^u}$ from UL user $k$ in cell $l$ to the RIS. -/
  gRisUl : ∀ l, Fin (d.ulUsers l) → Matrix (Fin d.risElements) (Fin d.userTxAntennas) ℂ

/-- Self-interference cancellation (SIC) coefficients, AWGN noise variances, and power budgets. -/
@[ext]
structure NetworkNoiseAndSic (d : NetworkDimensions) where
  /-- Residual self-interference cancellation factor $\rho_{l, l} > 1$ at BS $l$. -/
  sicCoeff : Fin d.numCells → ℝ
  /-- AWGN variance $\sigma_B^2 > 0$ at each base station receiver. -/
  bsNoiseVar : ℝ
  /-- AWGN variance $\sigma_U^2 > 0$ at each downlink user receiver. -/
  userNoiseVar : ℝ
  /-- Maximum transmit power budget $P_B > 0$ at each base station. -/
  bsPowerBudget : ℝ
  /-- Maximum transmit power budget $P_U > 0$ at each uplink user. -/
  userPowerBudget : ℝ

/-- Transmit precoding (TPC) matrices $\mathbf{F} = \{\mathbf{F}_{k_l^d}, \mathbf{F}_{k_l^u}\}$. -/
@[ext]
structure PrecoderMatrices (d : NetworkDimensions) where
  /-- Downlink TPC matrix $\mathbf{F}_{k_l^d} \in \mathbb{C}^{M_B^t \times b_d}$. -/
  dlTpc : ∀ l, Fin (d.dlUsers l) → Matrix (Fin d.bsTxAntennas) (Fin d.dlStreams) ℂ
  /-- Uplink TPC matrix $\mathbf{F}_{k_l^u} \in \mathbb{C}^{M_U^t \times b_u}$. -/
  ulTpc : ∀ l, Fin (d.ulUsers l) → Matrix (Fin d.userTxAntennas) (Fin d.ulStreams) ℂ

/-- Zero transmit precoder assignment (all UL and DL TPC matrices equal to `0`). -/
def PrecoderMatrices.zero (d : NetworkDimensions) : PrecoderMatrices d where
  dlTpc := fun _ _ ↦ 0
  ulTpc := fun _ _ ↦ 0

@[simp]
theorem PrecoderMatrices.zero_dlTpc (d : NetworkDimensions) (l : Fin d.numCells)
    (k : Fin (d.dlUsers l)) : (PrecoderMatrices.zero d).dlTpc l k = 0 := by rfl

@[simp]
theorem PrecoderMatrices.zero_ulTpc (d : NetworkDimensions) (l : Fin d.numCells)
    (k : Fin (d.ulUsers l)) : (PrecoderMatrices.zero d).ulTpc l k = 0 := by rfl

/-! ### 3. Physical Admissibility, Phase Parameterization, and Feasibility Predicates -/

section Predicates

variable {d : NetworkDimensions}

/-- Physical positivity and SIC condition: $\rho_{l, l} > 1$ and $\sigma_B^2, \sigma_U^2, P_B,
P_U > 0$. -/
def IsPhysicalNoiseAndSic (p : NetworkNoiseAndSic d) : Prop :=
  (∀ l, 1 < p.sicCoeff l) ∧ 0 < p.bsNoiseVar ∧ 0 < p.userNoiseVar ∧
    0 < p.bsPowerBudget ∧ 0 < p.userPowerBudget

theorem isPhysicalNoiseAndSic_def (p : NetworkNoiseAndSic d) :
    IsPhysicalNoiseAndSic p = ((∀ l, 1 < p.sicCoeff l) ∧ 0 < p.bsNoiseVar ∧
      0 < p.userNoiseVar ∧ 0 < p.bsPowerBudget ∧ 0 < p.userPowerBudget) := by rfl

@[simp, grind =]
theorem isPhysicalNoiseAndSic_iff (p : NetworkNoiseAndSic d) :
    IsPhysicalNoiseAndSic p ↔ (∀ l, 1 < p.sicCoeff l) ∧ 0 < p.bsNoiseVar ∧
      0 < p.userNoiseVar ∧ 0 < p.bsPowerBudget ∧ 0 < p.userPowerBudget := by rfl

theorem IsPhysicalNoiseAndSic.sicCoeff_gt_one {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (l : Fin d.numCells) : 1 < p.sicCoeff l := hp.1 l

theorem IsPhysicalNoiseAndSic.bsNoiseVar_pos {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) : 0 < p.bsNoiseVar := hp.2.1

theorem IsPhysicalNoiseAndSic.userNoiseVar_pos {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) : 0 < p.userNoiseVar := hp.2.2.1

theorem IsPhysicalNoiseAndSic.bsPowerBudget_pos {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) : 0 < p.bsPowerBudget := hp.2.2.2.1

theorem IsPhysicalNoiseAndSic.userPowerBudget_pos {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) : 0 < p.userPowerBudget := hp.2.2.2.2

/-- Unit-modulus constraint $|\varphi_m| = 1$ for every RIS reflecting element $m$. -/
def IsUnitModulusPhase {M : ℕ} (φ : Fin M → ℂ) : Prop :=
  ∀ m : Fin M, ‖φ m‖ = 1

theorem isUnitModulusPhase_def {M : ℕ} (φ : Fin M → ℂ) :
    IsUnitModulusPhase φ = ∀ m : Fin M, ‖φ m‖ = 1 := by rfl

@[simp, grind =]
theorem isUnitModulusPhase_iff {M : ℕ} (φ : Fin M → ℂ) :
    IsUnitModulusPhase φ ↔ ∀ m : Fin M, ‖φ m‖ = 1 := by rfl

/-- Phase-shift vector $\bm{\phi}(\bm{\theta}) = (e^{j \theta_1}, \dots, e^{j \theta_M})^T$
associated with real phase angles $\bm{\theta} \in \mathbb{R}^M$. -/
noncomputable def phaseVecOfAngles {M : ℕ} (θ : Fin M → ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp ((θ m : ℂ) * Complex.I)

theorem phaseVecOfAngles_def {M : ℕ} (θ : Fin M → ℝ) :
    phaseVecOfAngles θ = fun m ↦ Complex.exp ((θ m : ℂ) * Complex.I) := by rfl

@[simp, grind =]
theorem phaseVecOfAngles_apply {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    phaseVecOfAngles θ m = Complex.exp ((θ m : ℂ) * Complex.I) := by rfl

/-- Every angle-parameterized RIS vector `phaseVecOfAngles θ` satisfies the unit-modulus
constraint. -/
theorem isUnitModulusPhase_phaseVecOfAngles {M : ℕ} (θ : Fin M → ℝ) :
    IsUnitModulusPhase (phaseVecOfAngles θ) := by
  intro m
  rw [phaseVecOfAngles_apply]
  exact Complex.norm_exp_ofReal_mul_I (θ m)

/-- Equivalence between unit-modulus vectors $\bm{\phi} \in \mathcal{S}^M$ and phase-angle
parameterizations $\varphi_m = e^{j \theta_m}$ with $\theta_m \in [0, 2\pi)$. -/
theorem isUnitModulusPhase_iff_exists_angles {M : ℕ} (φ : Fin M → ℂ) :
    IsUnitModulusPhase φ ↔
      ∃ θ : Fin M → ℝ, (∀ m, 0 ≤ θ m ∧ θ m < 2 * Real.pi) ∧ φ = phaseVecOfAngles θ := by
  constructor
  · intro hφ
    have hpt : ∀ m : Fin M, ∃ t : ℝ, (0 ≤ t ∧ t < 2 * Real.pi) ∧
        Complex.exp ((t : ℂ) * Complex.I) = φ m := by
      intro m
      obtain ⟨s, hs⟩ := Complex.norm_eq_one_iff (φ m) |>.mp (hφ m)
      have h2pi : 0 < 2 * Real.pi := by positivity
      let n : ℤ := ⌊s / (2 * Real.pi)⌋
      refine ⟨s - (n : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
      · have hle : (n : ℝ) ≤ s / (2 * Real.pi) := Int.floor_le (s / (2 * Real.pi))
        have hmul := mul_le_mul_of_nonneg_right hle h2pi.le
        rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
        linarith
      · have hlt : s / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one (s / (2 * Real.pi))
        have hmul := mul_lt_mul_of_pos_right hlt h2pi
        rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
        linarith
      · have hexp : ((s - (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
            (s : ℂ) * Complex.I + ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hs]
    choose θ hθ_range hθ_eq using hpt
    refine ⟨θ, hθ_range, funext fun m ↦ (hθ_eq m).symm⟩
  · rintro ⟨θ, _, rfl⟩
    exact isUnitModulusPhase_phaseVecOfAngles θ

/-- Transmit power constraints: per-UL-user trace bound $\mathrm{Tr}(\mathbf{F}_{k_l^u}
\mathbf{F}_{k_l^u}^H) \le P_U$ and per-BS sum-trace bound $\sum_{k=1}^{K_l^d}
\mathrm{Tr}(\mathbf{F}_{k_l^d} \mathbf{F}_{k_l^d}^H) \le P_B$. -/
def IsFeasiblePrecoder (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) : Prop :=
  (∀ l k, Complex.re (F.ulTpc l k * (F.ulTpc l k)ᴴ).trace ≤ p.userPowerBudget) ∧
    (∀ l, ∑ k, Complex.re (F.dlTpc l k * (F.dlTpc l k)ᴴ).trace ≤ p.bsPowerBudget)

theorem isFeasiblePrecoder_def (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) :
    IsFeasiblePrecoder p F =
      ((∀ l k, Complex.re (F.ulTpc l k * (F.ulTpc l k)ᴴ).trace ≤ p.userPowerBudget) ∧
        (∀ l, ∑ k, Complex.re (F.dlTpc l k * (F.dlTpc l k)ᴴ).trace ≤ p.bsPowerBudget)) := by rfl

@[simp, grind =]
theorem isFeasiblePrecoder_iff (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) :
    IsFeasiblePrecoder p F ↔
      (∀ l k, Complex.re (F.ulTpc l k * (F.ulTpc l k)ᴴ).trace ≤ p.userPowerBudget) ∧
        (∀ l, ∑ k, Complex.re (F.dlTpc l k * (F.dlTpc l k)ᴴ).trace ≤ p.bsPowerBudget) := by rfl

/-- The zero precoder is feasible under any physical power budgets. -/
theorem isFeasiblePrecoder_zero {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) :
    IsFeasiblePrecoder p (PrecoderMatrices.zero d) := by
  refine ⟨fun l k ↦ ?_, fun l ↦ ?_⟩
  · simp [hp.userPowerBudget_pos.le]
  · simp [hp.bsPowerBudget_pos.le]

end Predicates

/-! ### 4. Effective Channels, Transmitted/Received Signals, and Interference Covariances -/

section SystemEquations

variable {d : NetworkDimensions}

/-- Diagonal RIS phase-shift matrix $\mathbf{\Phi} = \mathrm{diag}(\bm{\phi})$. -/
def risPhaseMatrix {M : ℕ} (φ : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal φ

theorem risPhaseMatrix_def {M : ℕ} (φ : Fin M → ℂ) :
    risPhaseMatrix φ = Matrix.diagonal φ := by rfl

@[simp, grind =]
theorem risPhaseMatrix_apply {M : ℕ} (φ : Fin M → ℂ) (i j : Fin M) :
    risPhaseMatrix φ i j = if i = j then φ i else 0 :=
  Matrix.diagonal_apply φ i j

@[simp]
theorem conjTranspose_risPhaseMatrix {M : ℕ} (φ : Fin M → ℂ) :
    (risPhaseMatrix φ)ᴴ = risPhaseMatrix (star φ) :=
  Matrix.diagonal_conjTranspose φ

/-- Effective BS-to-DL-user channel $\overline{\mathbf{H}}_{k_l^d, j} = \mathbf{H}_{k_l^d, j} +
\mathbf{G}_{k_l^d, R} \mathbf{\Phi} \mathbf{G}_{R, j}$. -/
def effChanDlBs (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) (j : Fin d.numCells) :
    Matrix (Fin d.userRxAntennas) (Fin d.bsTxAntennas) ℂ :=
  ch.hDlBs l k j + ch.gDlRis l k * risPhaseMatrix φ * ch.gRisBs j

theorem effChanDlBs_def (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) (j : Fin d.numCells) :
    effChanDlBs ch φ l k j = ch.hDlBs l k j + ch.gDlRis l k * risPhaseMatrix φ * ch.gRisBs j := by
  rfl

/-- Effective BS-to-BS channel $\overline{\mathbf{H}}_{l, j} = \mathbf{H}_{l, j} +
\mathbf{G}_{l, R} \mathbf{\Phi} \mathbf{G}_{R, j}$. -/
def effChanBsBs (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (l j : Fin d.numCells) : Matrix (Fin d.bsRxAntennas) (Fin d.bsTxAntennas) ℂ :=
  ch.hBsBs l j + ch.gBsRis l * risPhaseMatrix φ * ch.gRisBs j

theorem effChanBsBs_def (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (l j : Fin d.numCells) :
    effChanBsBs ch φ l j = ch.hBsBs l j + ch.gBsRis l * risPhaseMatrix φ * ch.gRisBs j := by rfl

/-- Effective UL-user-to-BS channel $\overline{\mathbf{H}}_{l, i_j^u} = \mathbf{H}_{l, i_j^u} +
\mathbf{G}_{l, R} \mathbf{\Phi} \mathbf{G}_{R, i_j^u}$. -/
def effChanBsUl (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (l j : Fin d.numCells) (i : Fin (d.ulUsers j)) :
    Matrix (Fin d.bsRxAntennas) (Fin d.userTxAntennas) ℂ :=
  ch.hBsUl l j i + ch.gBsRis l * risPhaseMatrix φ * ch.gRisUl j i

theorem effChanBsUl_def (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (l j : Fin d.numCells) (i : Fin (d.ulUsers j)) :
    effChanBsUl ch φ l j i = ch.hBsUl l j i + ch.gBsRis l * risPhaseMatrix φ * ch.gRisUl j i := by
  rfl

/-- Effective UL-user-to-DL-user channel $\overline{\mathbf{H}}_{k_l^d, i_j^u} =
\mathbf{H}_{k_l^d, i_j^u} + \mathbf{G}_{k_l^d, R} \mathbf{\Phi} \mathbf{G}_{R, i_j^u}$. -/
def effChanDlUl (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) (j : Fin d.numCells) (i : Fin (d.ulUsers j)) :
    Matrix (Fin d.userRxAntennas) (Fin d.userTxAntennas) ℂ :=
  ch.hDlUl l k j i + ch.gDlRis l k * risPhaseMatrix φ * ch.gRisUl j i

theorem effChanDlUl_def (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) (j : Fin d.numCells) (i : Fin (d.ulUsers j)) :
    effChanDlUl ch φ l k j i =
      ch.hDlUl l k j i + ch.gDlRis l k * risPhaseMatrix φ * ch.gRisUl j i := by rfl

/-- Self-interference attenuation factor $\rho_{l, j}^{-1}$ equal to $\rho_{l, l}^{-1}$ for
$j = l$ and $1$ for $j \ne l$. -/
noncomputable def sicAttenuation (p : NetworkNoiseAndSic d) (l j : Fin d.numCells) : ℝ :=
  if j = l then (p.sicCoeff l)⁻¹ else 1

theorem sicAttenuation_def (p : NetworkNoiseAndSic d) (l j : Fin d.numCells) :
    sicAttenuation p l j = if j = l then (p.sicCoeff l)⁻¹ else 1 := by rfl

@[simp]
theorem sicAttenuation_self (p : NetworkNoiseAndSic d) (l : Fin d.numCells) :
    sicAttenuation p l l = (p.sicCoeff l)⁻¹ := by simp [sicAttenuation_def]

@[simp]
theorem sicAttenuation_of_ne (p : NetworkNoiseAndSic d) {l j : Fin d.numCells} (hne : j ≠ l) :
    sicAttenuation p l j = 1 := by simp [sicAttenuation_def, hne]

theorem sicAttenuation_symm (p : NetworkNoiseAndSic d) (l j : Fin d.numCells) :
    sicAttenuation p l j = sicAttenuation p j l := by
  rcases eq_or_ne j l with rfl | hne
  · rfl
  · simp [sicAttenuation_of_ne p hne, sicAttenuation_of_ne p hne.symm]

theorem sicAttenuation_pos {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (l j : Fin d.numCells) : 0 < sicAttenuation p l j := by
  rcases eq_or_ne j l with rfl | hne
  · simp [inv_pos.mpr (zero_lt_one.trans (hp.sicCoeff_gt_one j))]
  · simp [sicAttenuation_of_ne p hne]

theorem sicAttenuation_le_one {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (l j : Fin d.numCells) : sicAttenuation p l j ≤ 1 := by
  rcases eq_or_ne j l with rfl | hne
  · simp [(inv_le_one₀ (zero_lt_one.trans (hp.sicCoeff_gt_one j))).mpr
      (hp.sicCoeff_gt_one j).le]
  · simp [sicAttenuation_of_ne p hne]

/-- Downlink transmitted signal vector $\mathbf{x}_{k_l^d} = \mathbf{F}_{k_l^d}
\mathbf{s}_{k_l^d}$. -/
def dlTransmitSignal (F : PrecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.dlUsers l))
    (s : Fin d.dlStreams → ℂ) : Fin d.bsTxAntennas → ℂ :=
  (F.dlTpc l k) *ᵥ s

theorem dlTransmitSignal_def (F : PrecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.dlUsers l))
    (s : Fin d.dlStreams → ℂ) : dlTransmitSignal F l k s = (F.dlTpc l k) *ᵥ s := by rfl

/-- Uplink transmitted signal vector $\mathbf{x}_{k_l^u} = \mathbf{F}_{k_l^u}
\mathbf{s}_{k_l^u}$. -/
def ulTransmitSignal (F : PrecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (s : Fin d.ulStreams → ℂ) : Fin d.userTxAntennas → ℂ :=
  (F.ulTpc l k) *ᵥ s

theorem ulTransmitSignal_def (F : PrecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (s : Fin d.ulStreams → ℂ) : ulTransmitSignal F l k s = (F.ulTpc l k) *ᵥ s := by rfl

/-- Compact received baseband signal $\mathbf{y}_l$ at base station $l$. -/
noncomputable def bsReceivedSignal (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (sDl : ∀ j, Fin (d.dlUsers j) → Fin d.dlStreams → ℂ)
    (sUl : ∀ j, Fin (d.ulUsers j) → Fin d.ulStreams → ℂ)
    (nBs : Fin d.bsRxAntennas → ℂ) (l : Fin d.numCells) : Fin d.bsRxAntennas → ℂ :=
  (∑ j : Fin d.numCells, ((Real.sqrt (sicAttenuation p l j) : ℝ) : ℂ) •
      (effChanBsBs ch φ l j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i))) +
    (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
      effChanBsUl ch φ l j i *ᵥ ulTransmitSignal F j i (sUl j i)) + nBs

theorem bsReceivedSignal_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (sDl : ∀ j, Fin (d.dlUsers j) → Fin d.dlStreams → ℂ)
    (sUl : ∀ j, Fin (d.ulUsers j) → Fin d.ulStreams → ℂ)
    (nBs : Fin d.bsRxAntennas → ℂ) (l : Fin d.numCells) :
    bsReceivedSignal ch p F φ sDl sUl nBs l =
      (∑ j : Fin d.numCells, ((Real.sqrt (sicAttenuation p l j) : ℝ) : ℂ) •
          (effChanBsBs ch φ l j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i))) +
        (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
          effChanBsUl ch φ l j i *ᵥ ulTransmitSignal F j i (sUl j i)) + nBs := by rfl

/-- Exact equivalence between the compact BS received signal and its five-term desired, intra-cell
UL, inter-cell UL, residual self-interference, and inter-cell BS interference decomposition. -/
theorem bsReceivedSignal_eq_decomp (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (sDl : ∀ j, Fin (d.dlUsers j) → Fin d.dlStreams → ℂ)
    (sUl : ∀ j, Fin (d.ulUsers j) → Fin d.ulStreams → ℂ)
    (nBs : Fin d.bsRxAntennas → ℂ) (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    bsReceivedSignal ch p F φ sDl sUl nBs l =
      effChanBsUl ch φ l l k *ᵥ ulTransmitSignal F l k (sUl l k) +
      (∑ i ∈ Finset.univ.erase k, effChanBsUl ch φ l l i *ᵥ ulTransmitSignal F l i (sUl l i)) +
      (∑ j ∈ Finset.univ.erase l, ∑ i : Fin (d.ulUsers j),
        effChanBsUl ch φ l j i *ᵥ ulTransmitSignal F j i (sUl j i)) +
      ((Real.sqrt (p.sicCoeff l)⁻¹ : ℝ) : ℂ) •
        (effChanBsBs ch φ l l *ᵥ ∑ i : Fin (d.dlUsers l), dlTransmitSignal F l i (sDl l i)) +
      (∑ j ∈ Finset.univ.erase l,
        effChanBsBs ch φ l j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i)) +
      nBs := by
  rw [bsReceivedSignal_def]
  have hDlSplit :
      (∑ j : Fin d.numCells, ((Real.sqrt (sicAttenuation p l j) : ℝ) : ℂ) •
        (effChanBsBs ch φ l j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i))) =
      ((Real.sqrt (p.sicCoeff l)⁻¹ : ℝ) : ℂ) •
        (effChanBsBs ch φ l l *ᵥ ∑ i : Fin (d.dlUsers l), dlTransmitSignal F l i (sDl l i)) +
      ∑ j ∈ Finset.univ.erase l,
        effChanBsBs ch φ l j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), sicAttenuation_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sicAttenuation_of_ne p (Finset.ne_of_mem_erase hj), Real.sqrt_one, Complex.ofReal_one,
      one_smul]
  have hUlSplit :
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        effChanBsUl ch φ l j i *ᵥ ulTransmitSignal F j i (sUl j i)) =
      effChanBsUl ch φ l l k *ᵥ ulTransmitSignal F l k (sUl l k) +
      (∑ i ∈ Finset.univ.erase k, effChanBsUl ch φ l l i *ᵥ ulTransmitSignal F l i (sUl l i)) +
      ∑ j ∈ Finset.univ.erase l, ∑ i : Fin (d.ulUsers j),
        effChanBsUl ch φ l j i *ᵥ ulTransmitSignal F j i (sUl j i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [hDlSplit, hUlSplit]
  abel

/-- Compact received baseband signal $\mathbf{y}_{k_l^d}$ at downlink user $k$ in cell $l$. -/
def dlReceivedSignal (ch : NetworkChannels d) (F : PrecoderMatrices d)
    (φ : Fin d.risElements → ℂ)
    (sDl : ∀ j, Fin (d.dlUsers j) → Fin d.dlStreams → ℂ)
    (sUl : ∀ j, Fin (d.ulUsers j) → Fin d.ulStreams → ℂ)
    (nDl : Fin d.userRxAntennas → ℂ) (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    Fin d.userRxAntennas → ℂ :=
  (∑ j : Fin d.numCells,
      effChanDlBs ch φ l k j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i)) +
    (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
      effChanDlUl ch φ l k j i *ᵥ ulTransmitSignal F j i (sUl j i)) + nDl

theorem dlReceivedSignal_def (ch : NetworkChannels d) (F : PrecoderMatrices d)
    (φ : Fin d.risElements → ℂ)
    (sDl : ∀ j, Fin (d.dlUsers j) → Fin d.dlStreams → ℂ)
    (sUl : ∀ j, Fin (d.ulUsers j) → Fin d.ulStreams → ℂ)
    (nDl : Fin d.userRxAntennas → ℂ) (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlReceivedSignal ch F φ sDl sUl nDl l k =
      (∑ j : Fin d.numCells,
          effChanDlBs ch φ l k j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i)) +
        (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
          effChanDlUl ch φ l k j i *ᵥ ulTransmitSignal F j i (sUl j i)) + nDl := by rfl

/-- Exact equivalence between the compact DL received signal and its five-term desired, intra-cell
DL, inter-cell BS, intra-cell UL, and inter-cell UL interference decomposition. -/
theorem dlReceivedSignal_eq_decomp (ch : NetworkChannels d) (F : PrecoderMatrices d)
    (φ : Fin d.risElements → ℂ)
    (sDl : ∀ j, Fin (d.dlUsers j) → Fin d.dlStreams → ℂ)
    (sUl : ∀ j, Fin (d.ulUsers j) → Fin d.ulStreams → ℂ)
    (nDl : Fin d.userRxAntennas → ℂ) (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlReceivedSignal ch F φ sDl sUl nDl l k =
      effChanDlBs ch φ l k l *ᵥ dlTransmitSignal F l k (sDl l k) +
      effChanDlBs ch φ l k l *ᵥ
        (∑ i ∈ Finset.univ.erase k, dlTransmitSignal F l i (sDl l i)) +
      (∑ j ∈ Finset.univ.erase l,
        effChanDlBs ch φ l k j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i)) +
      (∑ i : Fin (d.ulUsers l), effChanDlUl ch φ l k l i *ᵥ ulTransmitSignal F l i (sUl l i)) +
      (∑ j ∈ Finset.univ.erase l, ∑ i : Fin (d.ulUsers j),
        effChanDlUl ch φ l k j i *ᵥ ulTransmitSignal F j i (sUl j i)) +
      nDl := by
  rw [dlReceivedSignal_def]
  have hDlSplit :
      (∑ j : Fin d.numCells,
        effChanDlBs ch φ l k j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i)) =
      effChanDlBs ch φ l k l *ᵥ dlTransmitSignal F l k (sDl l k) +
      effChanDlBs ch φ l k l *ᵥ
        (∑ i ∈ Finset.univ.erase k, dlTransmitSignal F l i (sDl l i)) +
      ∑ j ∈ Finset.univ.erase l,
        effChanDlBs ch φ l k j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Matrix.mulVec_add]
  have hUlSplit :
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        effChanDlUl ch φ l k j i *ᵥ ulTransmitSignal F j i (sUl j i)) =
      (∑ i : Fin (d.ulUsers l), effChanDlUl ch φ l k l i *ᵥ ulTransmitSignal F l i (sUl l i)) +
      ∑ j ∈ Finset.univ.erase l, ∑ i : Fin (d.ulUsers j),
        effChanDlUl ch φ l k j i *ᵥ ulTransmitSignal F j i (sUl j i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  rw [hDlSplit, hUlSplit]
  abel

/-- Interference-plus-noise covariance matrix $\mathbf{V}_{k_l^u}$ at BS $l$ for UL user $k$. -/
noncomputable def ulInterferenceCov (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    Matrix (Fin d.bsRxAntennas) (Fin d.bsRxAntennas) ℂ :=
  (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
    if (⟨j, i⟩ : Σ c : Fin d.numCells, Fin (d.ulUsers c)) = ⟨l, k⟩ then 0 else
      (effChanBsUl ch φ l j i * F.ulTpc j i) * (effChanBsUl ch φ l j i * F.ulTpc j i)ᴴ) +
  (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
    (sicAttenuation p l j : ℂ) •
      ((effChanBsBs ch φ l j * F.dlTpc j i) * (effChanBsBs ch φ l j * F.dlTpc j i)ᴴ)) +
  (p.bsNoiseVar : ℂ) • (1 : Matrix (Fin d.bsRxAntennas) (Fin d.bsRxAntennas) ℂ)

theorem ulInterferenceCov_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulInterferenceCov ch p F φ l k =
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        if (⟨j, i⟩ : Σ c : Fin d.numCells, Fin (d.ulUsers c)) = ⟨l, k⟩ then 0 else
          (effChanBsUl ch φ l j i * F.ulTpc j i) * (effChanBsUl ch φ l j i * F.ulTpc j i)ᴴ) +
      (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        (sicAttenuation p l j : ℂ) •
          ((effChanBsBs ch φ l j * F.dlTpc j i) * (effChanBsBs ch φ l j * F.dlTpc j i)ᴴ)) +
      (p.bsNoiseVar : ℂ) • (1 : Matrix (Fin d.bsRxAntennas) (Fin d.bsRxAntennas) ℂ) := by rfl

/-- Interference-plus-noise covariance matrix $\mathbf{V}_{k_l^d}$ at DL user $k$ in cell $l$. -/
noncomputable def dlInterferenceCov (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    Matrix (Fin d.userRxAntennas) (Fin d.userRxAntennas) ℂ :=
  (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
    if (⟨j, i⟩ : Σ c : Fin d.numCells, Fin (d.dlUsers c)) = ⟨l, k⟩ then 0 else
      (effChanDlBs ch φ l k j * F.dlTpc j i) * (effChanDlBs ch φ l k j * F.dlTpc j i)ᴴ) +
  (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
    (effChanDlUl ch φ l k j i * F.ulTpc j i) * (effChanDlUl ch φ l k j i * F.ulTpc j i)ᴴ) +
  (p.userNoiseVar : ℂ) • (1 : Matrix (Fin d.userRxAntennas) (Fin d.userRxAntennas) ℂ)

theorem dlInterferenceCov_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlInterferenceCov ch p F φ l k =
      (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        if (⟨j, i⟩ : Σ c : Fin d.numCells, Fin (d.dlUsers c)) = ⟨l, k⟩ then 0 else
          (effChanDlBs ch φ l k j * F.dlTpc j i) * (effChanDlBs ch φ l k j * F.dlTpc j i)ᴴ) +
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        (effChanDlUl ch φ l k j i * F.ulTpc j i) * (effChanDlUl ch φ l k j i * F.ulTpc j i)ᴴ) +
      (p.userNoiseVar : ℂ) • (1 : Matrix (Fin d.userRxAntennas) (Fin d.userRxAntennas) ℂ) := by rfl

/-- Strict positive-definiteness of the UL interference-plus-noise covariance matrix
$\mathbf{V}_{k_l^u}$. -/
theorem ulInterferenceCov_posDef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    (ulInterferenceCov ch p F φ l k).PosDef := by
  rw [ulInterferenceCov_def]
  have h1 : (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
      if (⟨j, i⟩ : Σ c : Fin d.numCells, Fin (d.ulUsers c)) = ⟨l, k⟩ then 0 else
        (effChanBsUl ch φ l j i * F.ulTpc j i) *
          (effChanBsUl ch φ l j i * F.ulTpc j i)ᴴ).PosSemidef := by
    refine posSemidef_sum_univ _ fun j ↦ posSemidef_sum_univ _ fun i ↦ ?_
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact Matrix.posSemidef_self_mul_conjTranspose _
  have h2 : (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
      (sicAttenuation p l j : ℂ) •
        ((effChanBsBs ch φ l j * F.dlTpc j i) *
          (effChanBsBs ch φ l j * F.dlTpc j i)ᴴ)).PosSemidef := by
    refine posSemidef_sum_univ _ fun j ↦ posSemidef_sum_univ _ fun i ↦ ?_
    exact posSemidef_smul_of_nonneg (Matrix.posSemidef_self_mul_conjTranspose _)
      (sicAttenuation_pos hp l j).le
  have h3 : ((p.bsNoiseVar : ℂ) •
      (1 : Matrix (Fin d.bsRxAntennas) (Fin d.bsRxAntennas) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨hp.bsNoiseVar_pos, rfl⟩)
  exact posSemidef_add_posDef (h1.add h2) h3

/-- Strict positive-definiteness of the DL interference-plus-noise covariance matrix
$\mathbf{V}_{k_l^d}$. -/
theorem dlInterferenceCov_posDef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    (dlInterferenceCov ch p F φ l k).PosDef := by
  rw [dlInterferenceCov_def]
  have h1 : (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
      if (⟨j, i⟩ : Σ c : Fin d.numCells, Fin (d.dlUsers c)) = ⟨l, k⟩ then 0 else
        (effChanDlBs ch φ l k j * F.dlTpc j i) *
          (effChanDlBs ch φ l k j * F.dlTpc j i)ᴴ).PosSemidef := by
    refine posSemidef_sum_univ _ fun j ↦ posSemidef_sum_univ _ fun i ↦ ?_
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact Matrix.posSemidef_self_mul_conjTranspose _
  have h2 : (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
      (effChanDlUl ch φ l k j i * F.ulTpc j i) *
        (effChanDlUl ch φ l k j i * F.ulTpc j i)ᴴ).PosSemidef :=
    posSemidef_sum_univ _ fun j ↦ posSemidef_sum_univ _ fun i ↦
      Matrix.posSemidef_self_mul_conjTranspose _
  have h3 : ((p.userNoiseVar : ℂ) •
      (1 : Matrix (Fin d.userRxAntennas) (Fin d.userRxAntennas) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨hp.userNoiseVar_pos, rfl⟩)
  exact posSemidef_add_posDef (h1.add h2) h3

/-! ### 5. Achievable Data Rates and Global Sum-Rate Maximization Problem -/

/-- Achievable data rate $R_{k_l^u}(\mathbf{F}, \mathbf{\Phi})$ of UL user $k$ in cell $l$. -/
noncomputable def ulRate (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) : ℝ :=
  Real.log (Complex.re (1 + (effChanBsUl ch φ l l k * F.ulTpc l k) *
    (effChanBsUl ch φ l l k * F.ulTpc l k)ᴴ * (ulInterferenceCov ch p F φ l k)⁻¹).det)

theorem ulRate_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulRate ch p F φ l k = Real.log (Complex.re (1 + (effChanBsUl ch φ l l k * F.ulTpc l k) *
      (effChanBsUl ch φ l l k * F.ulTpc l k)ᴴ * (ulInterferenceCov ch p F φ l k)⁻¹).det) := by rfl

/-- Achievable data rate $R_{k_l^d}(\mathbf{F}, \mathbf{\Phi})$ of DL user $k$ in cell $l$. -/
noncomputable def dlRate (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) : ℝ :=
  Real.log (Complex.re (1 + (effChanDlBs ch φ l k l * F.dlTpc l k) *
    (effChanDlBs ch φ l k l * F.dlTpc l k)ᴴ * (dlInterferenceCov ch p F φ l k)⁻¹).det)

theorem dlRate_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlRate ch p F φ l k = Real.log (Complex.re (1 + (effChanDlBs ch φ l k l * F.dlTpc l k) *
      (effChanDlBs ch φ l k l * F.dlTpc l k)ᴴ * (dlInterferenceCov ch p F φ l k)⁻¹).det) := by rfl

theorem ulRate_nonneg (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) : 0 ≤ ulRate ch p F φ l k :=
  Real.log_nonneg (one_le_re_det_one_add_mul_conjTranspose_mul_inv _
    (ulInterferenceCov_posDef ch hp F φ l k))

theorem dlRate_nonneg (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) : 0 ≤ dlRate ch p F φ l k :=
  Real.log_nonneg (one_le_re_det_one_add_mul_conjTranspose_mul_inv _
    (dlInterferenceCov_posDef ch hp F φ l k))

/-- Relationship between the natural-log UL rate `ulRate` (in nats/s/Hz) and the base-2
logarithm rate (in bit/s/Hz). -/
theorem ulRate_div_log_two (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulRate ch p F φ l k / Real.log 2 =
      Real.logb 2 (Complex.re (1 + (effChanBsUl ch φ l l k * F.ulTpc l k) *
        (effChanBsUl ch φ l l k * F.ulTpc l k)ᴴ * (ulInterferenceCov ch p F φ l k)⁻¹).det) := by
  rw [ulRate_def, Real.log_div_log]

/-- Relationship between the natural-log DL rate `dlRate` (in nats/s/Hz) and the base-2
logarithm rate (in bit/s/Hz). -/
theorem dlRate_div_log_two (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlRate ch p F φ l k / Real.log 2 =
      Real.logb 2 (Complex.re (1 + (effChanDlBs ch φ l k l * F.dlTpc l k) *
        (effChanDlBs ch φ l k l * F.dlTpc l k)ᴴ * (dlInterferenceCov ch p F φ l k)⁻¹).det) := by
  rw [dlRate_def, Real.log_div_log]

/-- Total system sum rate $\sum_{l=1}^L \sum_{k=1}^{K_l^d} R_{k_l^d}(\mathbf{F}, \mathbf{\Phi})
+ \sum_{l=1}^L \sum_{k=1}^{K_l^u} R_{k_l^u}(\mathbf{F}, \mathbf{\Phi})$. -/
noncomputable def sumRate (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) : ℝ :=
  (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l), dlRate ch p F φ l k) +
    (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l), ulRate ch p F φ l k)

theorem sumRate_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) :
    sumRate ch p F φ =
      (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l), dlRate ch p F φ l k) +
        (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l), ulRate ch p F φ l k) := by rfl

theorem sumRate_nonneg (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) :
    0 ≤ sumRate ch p F φ := by
  rw [sumRate_def]
  exact add_nonneg
    (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ dlRate_nonneg ch hp F φ l k)
    (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ ulRate_nonneg ch hp F φ l k)

/-- Global optimality predicate for the joint sum-rate maximization problem. -/
def IsOptimalSumRate (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) : Prop :=
  IsFeasiblePrecoder p F ∧ IsUnitModulusPhase φ ∧
    ∀ F' φ', IsFeasiblePrecoder p F' → IsUnitModulusPhase φ' →
      sumRate ch p F' φ' ≤ sumRate ch p F φ

theorem isOptimalSumRate_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) :
    IsOptimalSumRate ch p F φ = (IsFeasiblePrecoder p F ∧ IsUnitModulusPhase φ ∧
      ∀ F' φ', IsFeasiblePrecoder p F' → IsUnitModulusPhase φ' →
        sumRate ch p F' φ' ≤ sumRate ch p F φ) := by rfl

@[simp, grind =]
theorem isOptimalSumRate_iff (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) :
    IsOptimalSumRate ch p F φ ↔ IsFeasiblePrecoder p F ∧ IsUnitModulusPhase φ ∧
      ∀ F' φ', IsFeasiblePrecoder p F' → IsUnitModulusPhase φ' →
        sumRate ch p F' φ' ≤ sumRate ch p F φ := by rfl

end SystemEquations

/-! ### 6. Compactness and Attainment of the Sum-Rate Maximization Problem -/

section SumRateAttainment

variable {d : NetworkDimensions}

private abbrev PrecoderTuple (d : NetworkDimensions) : Type :=
  (∀ l, Fin (d.dlUsers l) → Matrix (Fin d.bsTxAntennas) (Fin d.dlStreams) ℂ) ×
    (∀ l, Fin (d.ulUsers l) → Matrix (Fin d.userTxAntennas) (Fin d.ulStreams) ℂ)

private def precoderOfTuple (x : PrecoderTuple d) : PrecoderMatrices d :=
  ⟨x.1, x.2⟩

private lemma continuous_sum {α X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset α) {f : α → X → M}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      funext x
      exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_risPhaseMatrix {M : ℕ} :
    Continuous (fun φ : Fin M → ℂ ↦ risPhaseMatrix φ) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases h : i = j
  · simpa [risPhaseMatrix_apply, h] using (continuous_apply (A := fun _ : Fin M ↦ ℂ) i)
  · simpa [risPhaseMatrix_apply, h] using continuous_const

private lemma continuous_effChanDlBs (ch : NetworkChannels d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) (j : Fin d.numCells) :
    Continuous (fun φ : Fin d.risElements → ℂ ↦ effChanDlBs ch φ l k j) := by
  have h1 : Continuous (fun φ : Fin d.risElements → ℂ ↦
      ch.hDlBs l k j + ch.gDlRis l k * risPhaseMatrix φ * ch.gRisBs j) :=
    continuous_const.add ((continuous_const.matrix_mul continuous_risPhaseMatrix).matrix_mul
      continuous_const)
  simpa only [effChanDlBs_def] using h1

private lemma continuous_effChanBsBs (ch : NetworkChannels d) (l j : Fin d.numCells) :
    Continuous (fun φ : Fin d.risElements → ℂ ↦ effChanBsBs ch φ l j) := by
  have h1 : Continuous (fun φ : Fin d.risElements → ℂ ↦
      ch.hBsBs l j + ch.gBsRis l * risPhaseMatrix φ * ch.gRisBs j) :=
    continuous_const.add ((continuous_const.matrix_mul continuous_risPhaseMatrix).matrix_mul
      continuous_const)
  simpa only [effChanBsBs_def] using h1

private lemma continuous_effChanBsUl (ch : NetworkChannels d)
    (l j : Fin d.numCells) (i : Fin (d.ulUsers j)) :
    Continuous (fun φ : Fin d.risElements → ℂ ↦ effChanBsUl ch φ l j i) := by
  have h1 : Continuous (fun φ : Fin d.risElements → ℂ ↦
      ch.hBsUl l j i + ch.gBsRis l * risPhaseMatrix φ * ch.gRisUl j i) :=
    continuous_const.add ((continuous_const.matrix_mul continuous_risPhaseMatrix).matrix_mul
      continuous_const)
  simpa only [effChanBsUl_def] using h1

private lemma continuous_effChanDlUl (ch : NetworkChannels d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) (j : Fin d.numCells) (i : Fin (d.ulUsers j)) :
    Continuous (fun φ : Fin d.risElements → ℂ ↦ effChanDlUl ch φ l k j i) := by
  have h1 : Continuous (fun φ : Fin d.risElements → ℂ ↦
      ch.hDlUl l k j i + ch.gDlRis l k * risPhaseMatrix φ * ch.gRisUl j i) :=
    continuous_const.add ((continuous_const.matrix_mul continuous_risPhaseMatrix).matrix_mul
      continuous_const)
  simpa only [effChanDlUl_def] using h1

private lemma continuous_matrix_inv_of_det_ne_zero {X n : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] {A : X → Matrix n n ℂ} (hA : Continuous A)
    (hdet : ∀ x, (A x).det ≠ 0) : Continuous (fun x ↦ (A x)⁻¹) := by
  have heq : (fun x ↦ (A x)⁻¹) = fun x ↦ ((A x).det)⁻¹ • (A x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hinv : Continuous (fun x ↦ ((A x).det)⁻¹) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hA.matrix_det.continuousAt).inv₀ (hdet x)
  exact hinv.smul hA.matrix_adjugate

private lemma continuous_ulInterferenceCov_tuple (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      ulInterferenceCov ch p (precoderOfTuple z.1) z.2 l k) := by
  have h1 : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      ∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        if (⟨j, i⟩ : Σ c : Fin d.numCells, Fin (d.ulUsers c)) = ⟨l, k⟩ then 0 else
          (effChanBsUl ch z.2 l j i * z.1.2 j i) *
            (effChanBsUl ch z.2 l j i * z.1.2 j i)ᴴ) := by
    refine continuous_sum _ fun j _ ↦ continuous_sum _ fun i _ ↦ ?_
    split_ifs
    · exact continuous_const
    · have hX : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
          effChanBsUl ch z.2 l j i * z.1.2 j i) :=
        ((continuous_effChanBsUl ch l j i).comp continuous_snd).matrix_mul
          ((continuous_apply i).comp ((continuous_apply j).comp
            (continuous_snd.comp continuous_fst)))
      exact hX.matrix_mul hX.matrix_conjTranspose
  have h2 : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      ∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        (sicAttenuation p l j : ℂ) •
          ((effChanBsBs ch z.2 l j * z.1.1 j i) *
            (effChanBsBs ch z.2 l j * z.1.1 j i)ᴴ)) := by
    refine continuous_sum _ fun j _ ↦ continuous_sum _ fun i _ ↦ ?_
    have hX : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
        effChanBsBs ch z.2 l j * z.1.1 j i) :=
      ((continuous_effChanBsBs ch l j).comp continuous_snd).matrix_mul
        ((continuous_apply i).comp ((continuous_apply j).comp
          (continuous_fst.comp continuous_fst)))
    exact (hX.matrix_mul hX.matrix_conjTranspose).const_smul (sicAttenuation p l j : ℂ)
  have heq : (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      ulInterferenceCov ch p (precoderOfTuple z.1) z.2 l k) =
      fun z ↦ (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        if (⟨j, i⟩ : Σ c : Fin d.numCells, Fin (d.ulUsers c)) = ⟨l, k⟩ then 0 else
          (effChanBsUl ch z.2 l j i * z.1.2 j i) *
            (effChanBsUl ch z.2 l j i * z.1.2 j i)ᴴ) +
        (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
          (sicAttenuation p l j : ℂ) •
            ((effChanBsBs ch z.2 l j * z.1.1 j i) *
              (effChanBsBs ch z.2 l j * z.1.1 j i)ᴴ)) +
        (p.bsNoiseVar : ℂ) • (1 : Matrix (Fin d.bsRxAntennas) (Fin d.bsRxAntennas) ℂ) := by
    funext z
    rw [ulInterferenceCov_def]
    rfl
  rw [heq]
  exact (h1.add h2).add continuous_const

private lemma continuous_dlInterferenceCov_tuple (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      dlInterferenceCov ch p (precoderOfTuple z.1) z.2 l k) := by
  have h1 : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      ∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        if (⟨j, i⟩ : Σ c : Fin d.numCells, Fin (d.dlUsers c)) = ⟨l, k⟩ then 0 else
          (effChanDlBs ch z.2 l k j * z.1.1 j i) *
            (effChanDlBs ch z.2 l k j * z.1.1 j i)ᴴ) := by
    refine continuous_sum _ fun j _ ↦ continuous_sum _ fun i _ ↦ ?_
    split_ifs
    · exact continuous_const
    · have hX : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
          effChanDlBs ch z.2 l k j * z.1.1 j i) :=
        ((continuous_effChanDlBs ch l k j).comp continuous_snd).matrix_mul
          ((continuous_apply i).comp ((continuous_apply j).comp
            (continuous_fst.comp continuous_fst)))
      exact hX.matrix_mul hX.matrix_conjTranspose
  have h2 : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      ∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        (effChanDlUl ch z.2 l k j i * z.1.2 j i) *
          (effChanDlUl ch z.2 l k j i * z.1.2 j i)ᴴ) := by
    refine continuous_sum _ fun j _ ↦ continuous_sum _ fun i _ ↦ ?_
    have hX : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
        effChanDlUl ch z.2 l k j i * z.1.2 j i) :=
      ((continuous_effChanDlUl ch l k j i).comp continuous_snd).matrix_mul
        ((continuous_apply i).comp ((continuous_apply j).comp
          (continuous_snd.comp continuous_fst)))
    exact hX.matrix_mul hX.matrix_conjTranspose
  have heq : (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      dlInterferenceCov ch p (precoderOfTuple z.1) z.2 l k) =
      fun z ↦ (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        if (⟨j, i⟩ : Σ c : Fin d.numCells, Fin (d.dlUsers c)) = ⟨l, k⟩ then 0 else
          (effChanDlBs ch z.2 l k j * z.1.1 j i) *
            (effChanDlBs ch z.2 l k j * z.1.1 j i)ᴴ) +
        (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
          (effChanDlUl ch z.2 l k j i * z.1.2 j i) *
            (effChanDlUl ch z.2 l k j i * z.1.2 j i)ᴴ) +
        (p.userNoiseVar : ℂ) • (1 : Matrix (Fin d.userRxAntennas) (Fin d.userRxAntennas) ℂ) := by
    funext z
    rw [dlInterferenceCov_def]
    rfl
  rw [heq]
  exact (h1.add h2).add continuous_const

private lemma continuous_ulRate_tuple (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      ulRate ch p (precoderOfTuple z.1) z.2 l k) := by
  have hV := continuous_ulInterferenceCov_tuple ch p l k
  have hVinv : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      (ulInterferenceCov ch p (precoderOfTuple z.1) z.2 l k)⁻¹) :=
    continuous_matrix_inv_of_det_ne_zero hV fun z ↦
      (ulInterferenceCov_posDef ch hp (precoderOfTuple z.1) z.2 l k).det_pos.ne'
  have hX : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      effChanBsUl ch z.2 l l k * z.1.2 l k) :=
    ((continuous_effChanBsUl ch l l k).comp continuous_snd).matrix_mul
      ((continuous_apply k).comp ((continuous_apply l).comp
        (continuous_snd.comp continuous_fst)))
  let g : PrecoderTuple d × (Fin d.risElements → ℂ) → ℝ := fun z ↦
    Complex.re (1 + (effChanBsUl ch z.2 l l k * z.1.2 l k) *
      (effChanBsUl ch z.2 l l k * z.1.2 l k)ᴴ *
      (ulInterferenceCov ch p (precoderOfTuple z.1) z.2 l k)⁻¹).det
  have harg : Continuous g :=
    Complex.continuous_re.comp
      ((continuous_const.add ((hX.matrix_mul hX.matrix_conjTranspose).matrix_mul hVinv)).matrix_det)
  have hne : ∀ z, g z ≠ 0 := by
    intro z
    have hge := one_le_re_det_one_add_mul_conjTranspose_mul_inv
      (effChanBsUl ch z.2 l l k * z.1.2 l k)
      (ulInterferenceCov_posDef ch hp (precoderOfTuple z.1) z.2 l k)
    linarith
  have heq : (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      ulRate ch p (precoderOfTuple z.1) z.2 l k) = fun z ↦ Real.log (g z) := by
    funext z
    rw [ulRate_def]
    rfl
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun z ↦
    ContinuousAt.comp (Real.continuousAt_log (hne z)) harg.continuousAt

private lemma continuous_dlRate_tuple (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      dlRate ch p (precoderOfTuple z.1) z.2 l k) := by
  have hV := continuous_dlInterferenceCov_tuple ch p l k
  have hVinv : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      (dlInterferenceCov ch p (precoderOfTuple z.1) z.2 l k)⁻¹) :=
    continuous_matrix_inv_of_det_ne_zero hV fun z ↦
      (dlInterferenceCov_posDef ch hp (precoderOfTuple z.1) z.2 l k).det_pos.ne'
  have hX : Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      effChanDlBs ch z.2 l k l * z.1.1 l k) :=
    ((continuous_effChanDlBs ch l k l).comp continuous_snd).matrix_mul
      ((continuous_apply k).comp ((continuous_apply l).comp
        (continuous_fst.comp continuous_fst)))
  let g : PrecoderTuple d × (Fin d.risElements → ℂ) → ℝ := fun z ↦
    Complex.re (1 + (effChanDlBs ch z.2 l k l * z.1.1 l k) *
      (effChanDlBs ch z.2 l k l * z.1.1 l k)ᴴ *
      (dlInterferenceCov ch p (precoderOfTuple z.1) z.2 l k)⁻¹).det
  have harg : Continuous g :=
    Complex.continuous_re.comp
      ((continuous_const.add ((hX.matrix_mul hX.matrix_conjTranspose).matrix_mul hVinv)).matrix_det)
  have hne : ∀ z, g z ≠ 0 := by
    intro z
    have hge := one_le_re_det_one_add_mul_conjTranspose_mul_inv
      (effChanDlBs ch z.2 l k l * z.1.1 l k)
      (dlInterferenceCov_posDef ch hp (precoderOfTuple z.1) z.2 l k)
    linarith
  have heq : (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      dlRate ch p (precoderOfTuple z.1) z.2 l k) = fun z ↦ Real.log (g z) := by
    funext z
    rw [dlRate_def]
    rfl
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun z ↦
    ContinuousAt.comp (Real.continuousAt_log (hne z)) harg.continuousAt

private lemma isCompact_unitModulusPhase (M : ℕ) :
    IsCompact {φ : Fin M → ℂ | IsUnitModulusPhase φ} := by
  have hset : {φ : Fin M → ℂ | IsUnitModulusPhase φ} =
      Set.univ.pi fun _ : Fin M ↦ Metric.sphere (0 : ℂ) 1 := by
    ext φ
    simp [IsUnitModulusPhase]
  rw [hset]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1

private lemma norm_entry_sq_le_re_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (r : m) (c : n) :
    ‖A r c‖ ^ 2 ≤ Complex.re (A * Aᴴ).trace := by
  rw [re_trace_mul_conjTranspose_eq_sum_norm_sq]
  have hrow : ‖A r c‖ ^ 2 ≤ ∑ j : n, ‖A r j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : n ↦ ‖A r j‖ ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ c)
  have htot : (∑ j : n, ‖A r j‖ ^ 2) ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
    Finset.single_le_sum (f := fun i : m ↦ ∑ j : n, ‖A i j‖ ^ 2)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ r)
  exact hrow.trans htot

private lemma isCompact_feasiblePrecoder_tuple (p : NetworkNoiseAndSic d) :
    IsCompact {x : PrecoderTuple d | IsFeasiblePrecoder p (precoderOfTuple x)} := by
  let R : ℝ := max (Real.sqrt p.bsPowerBudget) (Real.sqrt p.userPowerBudget)
  let boxDl : Set (∀ l, Fin (d.dlUsers l) → Matrix (Fin d.bsTxAntennas) (Fin d.dlStreams) ℂ) :=
    Set.univ.pi fun l ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      Metric.closedBall (0 : ℂ) R
  let boxUl : Set (∀ l, Fin (d.ulUsers l) → Matrix (Fin d.userTxAntennas) (Fin d.ulStreams) ℂ) :=
    Set.univ.pi fun l ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      Metric.closedBall (0 : ℂ) R
  have hbox : IsCompact (boxDl ×ˢ boxUl) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R)
  have hsub : {x : PrecoderTuple d | IsFeasiblePrecoder p (precoderOfTuple x)} ⊆
      boxDl ×ˢ boxUl := by
    rintro ⟨fd, fu⟩ ⟨hfu, hfd⟩
    refine ⟨?_, ?_⟩
    · intro l _ k _ r _ c _
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖fd l k r c‖ ^ 2 ≤ Complex.re (fd l k * (fd l k)ᴴ).trace :=
        norm_entry_sq_le_re_trace (fd l k) r c
      have h2 : Complex.re (fd l k * (fd l k)ᴴ).trace ≤ p.bsPowerBudget :=
        le_trans (Finset.single_le_sum
          (fun j _ ↦ re_trace_mul_conjTranspose_nonneg (fd l j)) (Finset.mem_univ k)) (hfd l)
      exact le_trans (Real.le_sqrt_of_sq_le (h1.trans h2)) (le_max_left _ _)
    · intro l _ k _ r _ c _
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖fu l k r c‖ ^ 2 ≤ Complex.re (fu l k * (fu l k)ᴴ).trace :=
        norm_entry_sq_le_re_trace (fu l k) r c
      exact le_trans (Real.le_sqrt_of_sq_le (h1.trans (hfu l k))) (le_max_right _ _)
  have hclosed : IsClosed {x : PrecoderTuple d |
      IsFeasiblePrecoder p (precoderOfTuple x)} := by
    have hset : {x : PrecoderTuple d | IsFeasiblePrecoder p (precoderOfTuple x)} =
        (⋂ l, ⋂ k, {x : PrecoderTuple d |
          Complex.re (x.2 l k * (x.2 l k)ᴴ).trace ≤ p.userPowerBudget}) ∩
        (⋂ l, {x : PrecoderTuple d |
          ∑ k, Complex.re (x.1 l k * (x.1 l k)ᴴ).trace ≤ p.bsPowerBudget}) := by
      ext x
      simp [IsFeasiblePrecoder, precoderOfTuple]
    rw [hset]
    refine (isClosed_iInter fun l ↦ isClosed_iInter fun k ↦ ?_).inter
      (isClosed_iInter fun l ↦ ?_)
    · have hc : Continuous (fun x : PrecoderTuple d ↦
          Complex.re (x.2 l k * (x.2 l k)ᴴ).trace) := by
        have hF : Continuous (fun x : PrecoderTuple d ↦ x.2 l k) :=
          (continuous_apply k).comp ((continuous_apply l).comp continuous_snd)
        exact Complex.continuous_re.comp (hF.matrix_mul hF.matrix_conjTranspose).matrix_trace
      exact isClosed_le hc continuous_const
    · have hc : Continuous (fun x : PrecoderTuple d ↦
          ∑ k, Complex.re (x.1 l k * (x.1 l k)ᴴ).trace) := by
        refine continuous_sum _ fun k _ ↦ ?_
        have hF : Continuous (fun x : PrecoderTuple d ↦ x.1 l k) :=
          (continuous_apply k).comp ((continuous_apply l).comp continuous_fst)
        exact Complex.continuous_re.comp (hF.matrix_mul hF.matrix_conjTranspose).matrix_trace
      exact isClosed_le hc continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

private lemma precoderOfTuple_eta (F : PrecoderMatrices d) :
    precoderOfTuple (F.dlTpc, F.ulTpc) = F := by
  cases F
  rfl

private lemma continuous_sumRate_tuple (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) :
    Continuous (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      sumRate ch p (precoderOfTuple z.1) z.2) := by
  have heq : (fun z : PrecoderTuple d × (Fin d.risElements → ℂ) ↦
      sumRate ch p (precoderOfTuple z.1) z.2) =
      fun z ↦ (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
        dlRate ch p (precoderOfTuple z.1) z.2 l k) +
      (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
        ulRate ch p (precoderOfTuple z.1) z.2 l k) := by
    funext z
    exact sumRate_def ch p (precoderOfTuple z.1) z.2
  rw [heq]
  exact (continuous_sum _ fun l _ ↦ continuous_sum _ fun k _ ↦
      continuous_dlRate_tuple ch hp l k).add
    (continuous_sum _ fun l _ ↦ continuous_sum _ fun k _ ↦
      continuous_ulRate_tuple ch hp l k)

private lemma exists_max_on_compact_prod {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A : Set α} {B : Set β} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) {f : α × β → ℝ} (hf : Continuous f) :
    ∃ a ∈ A, ∃ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, f (a', b') ≤ f (a, b) := by
  obtain ⟨⟨a, b⟩, hmem, hmax⟩ := (hA.prod hB).exists_isMaxOn (hAne.prod hBne) hf.continuousOn
  obtain ⟨ha, hb⟩ := Set.mem_prod.mp hmem
  exact ⟨a, ha, b, hb, fun a' ha' b' hb' ↦ hmax (Set.mem_prod.mpr ⟨ha', hb'⟩)⟩

/-- Existence of a globally optimal precoder and RIS phase-shift configuration maximizing the
total system sum rate under the power and unit-modulus constraints. -/
theorem exists_isOptimalSumRate (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) :
    ∃ F φ, IsOptimalSumRate ch p F φ := by
  have hAne : ({x : PrecoderTuple d | IsFeasiblePrecoder p (precoderOfTuple x)}).Nonempty := by
    refine ⟨((PrecoderMatrices.zero d).dlTpc, (PrecoderMatrices.zero d).ulTpc), ?_⟩
    change IsFeasiblePrecoder p (precoderOfTuple
      ((PrecoderMatrices.zero d).dlTpc, (PrecoderMatrices.zero d).ulTpc))
    rw [precoderOfTuple_eta]
    exact isFeasiblePrecoder_zero (d := d) (p := p) hp
  have hBne : ({φ : Fin d.risElements → ℂ | IsUnitModulusPhase φ}).Nonempty :=
    ⟨fun _ ↦ 1, fun _ ↦ by simp⟩
  obtain ⟨x, hx, φ, hφ, hmax⟩ := exists_max_on_compact_prod
    (isCompact_feasiblePrecoder_tuple p) (isCompact_unitModulusPhase d.risElements)
    hAne hBne (continuous_sumRate_tuple ch hp)
  refine ⟨precoderOfTuple x, φ, (isOptimalSumRate_iff _ _ _ _).mpr ⟨hx, hφ, fun F' φ' hF' hφ' ↦ ?_⟩⟩
  have hx' : (F'.dlTpc, F'.ulTpc) ∈
      {x : PrecoderTuple d | IsFeasiblePrecoder p (precoderOfTuple x)} := by
    change IsFeasiblePrecoder p (precoderOfTuple (F'.dlTpc, F'.ulTpc))
    rw [precoderOfTuple_eta]
    exact hF'
  have hle := hmax (F'.dlTpc, F'.ulTpc) hx' φ' hφ'
  rwa [precoderOfTuple_eta] at hle

end SumRateAttainment

end Papers.arxiv_2305_01341
