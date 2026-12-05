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

public import Papers.arxiv_2307_06605.WmmseRate
public import Papers.arxiv_2307_06605.SdrBeamforming

/-!
# Quadratic Exchange and Homogenized SDR Lifting for Sub-Problem 3

Formalization of Section III.C.3 ("Quadratic Exchange and Homogenized SDR Lifting for (P3) ->
(P3.1)", `bare_jrnl.tex:791-835`) of Zhang et al., *Intelligent Omni Surfaces assisted Integrated
Multi Target Sensing and Multi User MIMO Communications* (`arXiv:2307.06605v1`), under standard
Lean axioms.

## Main declarations

* **Diagonal quadratic exchange identities**: `diagonal_mulVec_comm`, `mulVec_diagonal_mulVec`,
  `star_mulVec_diagonal_dotProduct`, `quad_mulVec_diagonal`, `quad_conjTranspose_diagonal`.
* **Homogenized vector & rank-1 SDR lift**: `homogVec`, `homogLift`, `homogLift_posSemidef`,
  `homogLift_rank_le_one`, `homogLift_last_last`, `homogLift_smul_unit`,
  `homogLift_eq_phaseShifted_one`, `homogLift_diag_castSucc`.
* **IOS sector vectors & block lifting**: `iosTheta`, `iosMatrix_eq_diagonal_iosTheta`,
  `iosThetaForUser`, `iosThetaForTarget`, `liftBlockMat`.
* **Communication WMMSE SDR lifting**: `wmmseQuadMatrix`, `wmmseRateObj_eq_trace_homogLift_one`,
  `wmmseRateObj_eq_trace_homogLift`.
* **Radar sensing SINR SDR lifting**: `sensingLiftSig`, `sensingLiftInterf`, `sensingNoiseCoeff`,
  `sensingNoiseCoeff_pos`, `sensingLiftSig_posSemidef`, `sensingLiftInterf_posSemidef`,
  `re_trace_sensingLiftSig_mul_homogLift`, `re_trace_sensingLiftInterf_mul_homogLift`,
  `targetSINRSdr_eq_trace_homogLift`.

## Source correspondence

Corresponds to `bare_jrnl.tex:791-835`:
* Eqs. (794)-(812): `diagonal_mulVec_comm`, `quad_mulVec_diagonal`, `homogVec`, `homogLift`,
  `homogLift_smul_unit`, `homogLift_eq_phaseShifted_one`, `wmmseQuadMatrix`,
  `wmmseRateObj_eq_trace_homogLift_one`, `wmmseRateObj_eq_trace_homogLift`.
* Eqs. (815)-(834): `quad_conjTranspose_diagonal`, `sensingLiftSig`, `sensingLiftInterf`,
  `sensingNoiseCoeff`, `targetSINRSdr_eq_trace_homogLift`.
-/

public section

namespace Papers.arxiv_2307_06605

noncomputable section

open scoped ComplexOrder Matrix

/-- Vector-diagonal commutation `diag(θ) v = diag(v) θ` (Eq. 798 & Eq. 819). -/
theorem diagonal_mulVec_comm {N : ℕ} (θ v : Fin N → ℂ) :
    Matrix.diagonal θ *ᵥ v = Matrix.diagonal v *ᵥ θ := by
  ext n; simp [Matrix.mulVec_diagonal, mul_comm]

/-- Left-matrix vector-diagonal commutation `A (diag(θ) v) = (A diag(v)) θ`. -/
theorem mulVec_diagonal_mulVec {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (θ v : Fin N → ℂ) :
    A *ᵥ (Matrix.diagonal θ *ᵥ v) = (A * Matrix.diagonal v) *ᵥ θ := by
  rw [diagonal_mulVec_comm, Matrix.mulVec_mulVec]

/-- Conjugate-transpose vector-diagonal identity (Eq. 798 / Eq. 819):
`star (A (diag(θ) v)) ⬝ᵥ w = star θ ⬝ᵥ ((diag(star v) * A^H) *ᵥ w)`. -/
theorem star_mulVec_diagonal_dotProduct {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (v θ : Fin N → ℂ) (w : Fin M → ℂ) :
    star (A *ᵥ (Matrix.diagonal θ *ᵥ v)) ⬝ᵥ w =
      star θ ⬝ᵥ ((Matrix.diagonal (star v) * Aᴴ) *ᵥ w) := by
  rw [mulVec_diagonal_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]

/-- Quadratic-form diagonal lifting identity (Eq. 798 & Eq. 801):
`star (A (diag(θ) v)) ⬝ᵥ (C *ᵥ (A (diag(θ) v))) =`
`star θ ⬝ᵥ ((diag(star v) * A^H * C * A * diag(v)) *ᵥ θ)`. -/
theorem quad_mulVec_diagonal {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (C : Matrix (Fin M) (Fin M) ℂ) (v θ : Fin N → ℂ) :
    star (A *ᵥ (Matrix.diagonal θ *ᵥ v)) ⬝ᵥ (C *ᵥ (A *ᵥ (Matrix.diagonal θ *ᵥ v))) =
      star θ ⬝ᵥ ((Matrix.diagonal (star v) * Aᴴ * C * A * Matrix.diagonal v) *ᵥ θ) := by
  rw [star_mulVec_diagonal_dotProduct, mulVec_diagonal_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

/-- Dual sensing quadratic-form diagonal lifting identity with `diag(θ)` inside `A diag(θ) B`:
`star g ⬝ᵥ ((A diag(θ) B C (A diag(θ) B)^H) *ᵥ g) =`
`star θ ⬝ᵥ ((diag(A^H g) * (B C B^H)^T * diag(star (A^H g))) *ᵥ θ)`. -/
theorem quad_conjTranspose_diagonal {R M N : ℕ} (A : Matrix (Fin R) (Fin N) ℂ)
    (B : Matrix (Fin N) (Fin M) ℂ) (C : Matrix (Fin M) (Fin M) ℂ)
    (θ : Fin N → ℂ) (g : Fin R → ℂ) :
    star g ⬝ᵥ ((A * Matrix.diagonal θ * B * C * (A * Matrix.diagonal θ * B)ᴴ) *ᵥ g) =
      star θ ⬝ᵥ ((Matrix.diagonal (Aᴴ *ᵥ g) * (B * C * Bᴴ)ᵀ *
        Matrix.diagonal (star (Aᴴ *ᵥ g))) *ᵥ θ) := by
  let v := Aᴴ *ᵥ g
  let P := B * C * Bᴴ
  have hlhs :
      star g ⬝ᵥ ((A * Matrix.diagonal θ * B * C * (A * Matrix.diagonal θ * B)ᴴ) *ᵥ g) =
        ∑ m : Fin N, ∑ n : Fin N, star (v m) * θ m * P m n * star (θ n) * v n := by
    have hprod : A * Matrix.diagonal θ * B * C * (A * Matrix.diagonal θ * B)ᴴ =
        A * (Matrix.diagonal θ * P * Matrix.diagonal (star θ)) * Aᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
      simp only [P, Matrix.mul_assoc]
    have hvec : star g ᵥ* A = star v := by
      ext m
      simp [v, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hprod, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    change star v ⬝ᵥ ((Matrix.diagonal θ * P * Matrix.diagonal (star θ)) *ᵥ v) = _
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Pi.star_apply]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hrhs :
      star θ ⬝ᵥ ((Matrix.diagonal v * Pᵀ * Matrix.diagonal (star v)) *ᵥ θ) =
        ∑ m : Fin N, ∑ n : Fin N, star (v m) * θ m * P m n * star (θ n) * v n := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Pi.star_apply]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  exact hlhs.trans hrhs.symm

/-- Homogenized IOS vector `θ̃ = [θ, t]` in `Fin (N + 1) → ℂ` (Eq. 807 & Eq. 825). -/
def homogVec {N : ℕ} (θ : Fin N → ℂ) (t : ℂ) : Fin (N + 1) → ℂ :=
  Fin.snoc θ t

theorem homogVec_def {N : ℕ} (θ : Fin N → ℂ) (t : ℂ) :
    homogVec θ t = Fin.snoc θ t := by rfl

@[simp, grind =]
theorem homogVec_castSucc {N : ℕ} (θ : Fin N → ℂ) (t : ℂ) (i : Fin N) :
    homogVec θ t i.castSucc = θ i := by simp [homogVec]

@[simp, grind =]
theorem homogVec_last {N : ℕ} (θ : Fin N → ℂ) (t : ℂ) :
    homogVec θ t (Fin.last N) = t := by simp [homogVec]

/-- Homogenized rank-1 outer product `Θ̃ = θ̃ θ̃^H` (Eq. 807 & Eq. 825). -/
def homogLift {N : ℕ} (θ : Fin N → ℂ) (t : ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.vecMulVec (homogVec θ t) (star (homogVec θ t))

theorem homogLift_def {N : ℕ} (θ : Fin N → ℂ) (t : ℂ) :
    homogLift θ t = Matrix.vecMulVec (homogVec θ t) (star (homogVec θ t)) := by rfl

@[simp, grind =]
theorem homogLift_apply {N : ℕ} (θ : Fin N → ℂ) (t : ℂ) (i j : Fin (N + 1)) :
    homogLift θ t i j = homogVec θ t i * star (homogVec θ t j) := by rfl

/-- The homogenized lift `homogLift θ t` is Hermitian positive semidefinite. -/
theorem homogLift_posSemidef {N : ℕ} (θ : Fin N → ℂ) (t : ℂ) :
    (homogLift θ t).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (homogVec θ t)

/-- The homogenized lift `homogLift θ t` has matrix rank at most `1`. -/
theorem homogLift_rank_le_one {N : ℕ} (θ : Fin N → ℂ) (t : ℂ) :
    (homogLift θ t).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le (homogVec θ t) (star (homogVec θ t))

/-- Bottom-right corner constraint `(homogLift θ t)[N, N] = 1` when `‖t‖ = 1` (Eq. 840). -/
theorem homogLift_last_last {N : ℕ} (θ : Fin N → ℂ) {t : ℂ} (ht : ‖t‖ = 1) :
    homogLift θ t ⟨N, Nat.lt_succ_self N⟩ ⟨N, Nat.lt_succ_self N⟩ = 1 := by
  change homogVec θ t (Fin.last N) * star (homogVec θ t (Fin.last N)) = 1
  rw [homogVec_last, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
  norm_num

/-- Phase-alignment invariance of `homogLift`: for `‖t‖ = 1`,
`homogLift (t • θ) t = homogLift θ 1`. -/
theorem homogLift_smul_unit {N : ℕ} (θ : Fin N → ℂ) {t : ℂ} (ht : ‖t‖ = 1) :
    homogLift (t • θ) t = homogLift θ 1 := by
  have ht2 : t * starRingEnd ℂ t = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]; norm_num
  ext i j
  rw [homogLift_apply, homogLift_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [ht2]
  · simp only [homogVec_last, homogVec_castSucc, Pi.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, one_mul]
    rw [← mul_assoc, ht2, one_mul]
  · simp only [homogVec_castSucc, homogVec_last, Pi.smul_apply, smul_eq_mul, Complex.star_def,
      map_one, mul_one]
    rw [mul_right_comm, ht2, one_mul]
  · simp only [homogVec_castSucc, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def]
    rw [mul_mul_mul_comm, ht2, one_mul]

/-- Phase-shifted `t = 1` representation of `homogLift θ t` for general `‖t‖ = 1` (Eq. 807). -/
theorem homogLift_eq_phaseShifted_one {N : ℕ} (θ : Fin N → ℂ) {t : ℂ} (ht : ‖t‖ = 1) :
    homogLift θ t = homogLift (star t • θ) 1 := by
  have ht2 : t * star t = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]; norm_num
  have hsmul : t • (star t • θ) = θ := by
    ext n
    change t * (star t * θ n) = θ n
    rw [← mul_assoc, ht2, one_mul]
  conv_lhs => rw [← hsmul]
  exact homogLift_smul_unit (star t • θ) ht

/-- Diagonal entries of `homogLift θ t` on the `Fin N` block equal `‖θ n‖^2`. -/
theorem homogLift_diag_castSucc {N : ℕ} (θ : Fin N → ℂ) (t : ℂ) (n : Fin N) :
    homogLift θ t n.castSucc n.castSucc = ((‖θ n‖ ^ 2 : ℝ) : ℂ) := by
  rw [homogLift_apply, homogVec_castSucc, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- IOS complex coefficient vector `θ_s` indexed by sector `s : AreaSide`. -/
def iosTheta {N : ℕ} (ios : IosAllocation N) : AreaSide → Fin N → ℂ
  | .reflective => thetaR ios
  | .transmissive => thetaT ios

theorem iosTheta_def {N : ℕ} (ios : IosAllocation N) (s : AreaSide) :
    iosTheta ios s =
      match s with | .reflective => thetaR ios | .transmissive => thetaT ios := by rfl

@[simp, grind =]
theorem iosTheta_reflective {N : ℕ} (ios : IosAllocation N) :
    iosTheta ios .reflective = thetaR ios := by rfl

@[simp, grind =]
theorem iosTheta_transmissive {N : ℕ} (ios : IosAllocation N) :
    iosTheta ios .transmissive = thetaT ios := by rfl

/-- Diagonal matrix equivalence `iosMatrix ios s = diag(iosTheta ios s)`. -/
theorem iosMatrix_eq_diagonal_iosTheta {N : ℕ} (ios : IosAllocation N) (s : AreaSide) :
    iosMatrix ios s = Matrix.diagonal (iosTheta ios s) := by
  cases s
  · rw [iosMatrix_reflective, iosTheta_reflective, ThetaR_def]
  · rw [iosMatrix_transmissive, iosTheta_transmissive, ThetaT_def]

/-- IOS coefficient vector active for communication user `k` (`θ_{S_K(k)}`). -/
def iosThetaForUser (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (k : Fin net.numUsers) : Fin net.numIos → ℂ :=
  iosTheta ios (net.userSide k)

theorem iosThetaForUser_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (k : Fin net.numUsers) :
    iosThetaForUser net ios k = iosTheta ios (net.userSide k) := by rfl

/-- IOS coefficient vector active for radar target `i` (`θ_{S_O(i)}`). -/
def iosThetaForTarget (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (i : Fin net.numTargets) : Fin net.numIos → ℂ :=
  iosTheta ios (net.targetSide i)

theorem iosThetaForTarget_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (i : Fin net.numTargets) :
    iosThetaForTarget net ios i = iosTheta ios (net.targetSide i) := by rfl

/-- Block `(N + 1) × (N + 1)` matrix assembling top-left `Q`, right border `b`, bottom border
`c`, and bottom-right scalar `d` (Eq. 808 & Eqs. 826-832). -/
def liftBlockMat {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (b c : Fin N → ℂ) (d : ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases d c j) (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ Q i' j') j) i

theorem liftBlockMat_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (b c : Fin N → ℂ) (d : ℂ) :
    liftBlockMat Q b c d =
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases d c j)
          (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ Q i' j') j) i := by rfl

private lemma liftBlockMat_posSemidef_zero {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) : (liftBlockMat Q 0 0 0).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [liftBlockMat_def]
    · simp [liftBlockMat_def]
    · simp [liftBlockMat_def]
    · simp only [liftBlockMat_def, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fin.lastCases_castSucc]
      exact congrFun (congrFun hQ.isHermitian.eq i') j'
  · have hquad : star x ⬝ᵥ (liftBlockMat Q 0 0 0 *ᵥ x) =
        star (fun i' : Fin N ↦ x i'.castSucc) ⬝ᵥ (Q *ᵥ (fun i' : Fin N ↦ x i'.castSucc)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, liftBlockMat_def,
        Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, Pi.zero_apply, zero_mul,
        mul_zero, add_zero, Finset.mul_sum, Pi.star_apply]
      simp
    rw [hquad]
    exact hQ.dotProduct_mulVec_nonneg _

private lemma trace_liftBlockMat_mul_homogLift {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (b c : Fin N → ℂ) (d : ℂ) (θ : Fin N → ℂ) (t : ℂ) :
    (liftBlockMat Q b c d * homogLift θ t).trace =
      star θ ⬝ᵥ (Q *ᵥ θ) + (star θ ⬝ᵥ b) * t + star t * (c ⬝ᵥ θ) + star t * d * t := by
  rw [homogLift_def, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, homogVec_castSucc, homogVec_last,
    liftBlockMat_def, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, Pi.star_apply]
  have hs1 : (∑ i : Fin N, star (θ i) * ((∑ j : Fin N, Q i j * θ j) + b i * t)) =
      (∑ i : Fin N, star (θ i) * ∑ j : Fin N, Q i j * θ j) +
        (∑ i : Fin N, star (θ i) * b i) * t := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [hs1]; ring

/-- Deterministic lifted WMMSE matrix `E[A_{1,k}]` (Eqs. 798-810), summing quadratic diagonal
blocks over columns of each user beamformer `W_i` and sensing vector `m_t`. -/
def wmmseQuadMatrix (net : IsacNetwork) (W : TxBeamformer net) (k : Fin net.numUsers)
    (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    Matrix (Fin (net.numIos + 1)) (Fin (net.numIos + 1)) ℂ :=
  let M : Matrix (Fin net.numIos) (Fin net.numIos) ℂ :=
    (G * net.hUR k)ᴴ * V * (G * net.hUR k)
  let B := net.hRB
  let quadComm : Matrix (Fin net.numIos) (Fin net.numIos) ℂ :=
    ∑ i : Fin net.numUsers, ∑ d : Fin (net.streams i),
      let v := B *ᵥ fun a ↦ W.comm i a d
      Matrix.diagonal (star v) * M * Matrix.diagonal v
  let quadSens : Matrix (Fin net.numIos) (Fin net.numIos) ℂ :=
    ∑ t : Fin net.numTx,
      let v := B *ᵥ W.sensing t
      Matrix.diagonal (star v) * M * Matrix.diagonal v
  liftBlockMat (quadComm + quadSens)
    (fun n ↦ -((G * net.hUR k)ᴴ * V * (B * W.comm k)ᴴ) n n)
    (fun n ↦ -(B * W.comm k * V * G * net.hUR k) n n) 0

theorem wmmseQuadMatrix_def (net : IsacNetwork) (W : TxBeamformer net) (k : Fin net.numUsers)
    (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    wmmseQuadMatrix net W k V G =
      let M : Matrix (Fin net.numIos) (Fin net.numIos) ℂ :=
        (G * net.hUR k)ᴴ * V * (G * net.hUR k)
      let B := net.hRB
      liftBlockMat
        ((∑ i : Fin net.numUsers, ∑ d : Fin (net.streams i),
            Matrix.diagonal (star (B *ᵥ fun a ↦ W.comm i a d)) * M *
              Matrix.diagonal (B *ᵥ fun a ↦ W.comm i a d)) +
          ∑ t : Fin net.numTx,
            Matrix.diagonal (star (B *ᵥ W.sensing t)) * M *
              Matrix.diagonal (B *ᵥ W.sensing t))
        (fun n ↦ -((G * net.hUR k)ᴴ * V * (B * W.comm k)ᴴ) n n)
        (fun n ↦ -(B * W.comm k * V * G * net.hUR k) n n) 0 := by rfl

private lemma trace_mul_vecMulVec_dot {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ) :
    (M * Matrix.vecMulVec u (star u)).trace = star u ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private lemma comm_mul_conjTranspose_eq_sum_cols {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ) :
    A * Aᴴ = ∑ j : Fin d, Matrix.vecMulVec (fun a ↦ A a j) (star fun a ↦ A a j) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]

private lemma dotProduct_mulVec_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) :
    star θ ⬝ᵥ ((∑ i ∈ s, f i) *ᵥ θ) = ∑ i ∈ s, star θ ⬝ᵥ (f i *ᵥ θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih]

private lemma trace_wmmse_quad_vec {D M N T : ℕ} (V : Matrix (Fin D) (Fin D) ℂ)
    (G : Matrix (Fin D) (Fin M) ℂ) (Uk : Matrix (Fin M) (Fin N) ℂ)
    (B : Matrix (Fin N) (Fin T) ℂ) (θ : Fin N → ℂ) (u : Fin T → ℂ) :
    (V * (G * (Uk * Matrix.diagonal θ * B) * Matrix.vecMulVec u (star u) *
        (Uk * Matrix.diagonal θ * B)ᴴ * Gᴴ)).trace =
      star θ ⬝ᵥ ((Matrix.diagonal (star (B *ᵥ u)) * ((G * Uk)ᴴ * V * (G * Uk)) *
        Matrix.diagonal (B *ᵥ u)) *ᵥ θ) := by
  let w := (G * Uk) *ᵥ (Matrix.diagonal θ *ᵥ (B *ᵥ u))
  have h1 : G * (Uk * Matrix.diagonal θ * B) * Matrix.vecMulVec u (star u) =
      Matrix.vecMulVec w (star u) := by
    have hA : G * (Uk * Matrix.diagonal θ * B) = (G * Uk) * Matrix.diagonal θ * B := by
      simp only [Matrix.mul_assoc]
    rw [hA, Matrix.mul_vecMulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h2 : Matrix.vecMulVec w (star u) * (Uk * Matrix.diagonal θ * B)ᴴ * Gᴴ =
      Matrix.vecMulVec w (star w) := by
    have hB : (Uk * Matrix.diagonal θ * B)ᴴ * Gᴴ = ((G * Uk) * Matrix.diagonal θ * B)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.mul_assoc (Matrix.vecMulVec w (star u)), hB, Matrix.vecMulVec_mul,
      ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, h2, trace_mul_vecMulVec_dot, quad_mulVec_diagonal]
  simp only [Matrix.mul_assoc]

private lemma trace_wmmse_lin_left {D M N T : ℕ} (V : Matrix (Fin D) (Fin D) ℂ)
    (G : Matrix (Fin D) (Fin M) ℂ) (Uk : Matrix (Fin M) (Fin N) ℂ)
    (B : Matrix (Fin N) (Fin T) ℂ) (Wk : Matrix (Fin T) (Fin D) ℂ) (θ : Fin N → ℂ) :
    (V * (G * (Uk * Matrix.diagonal θ * B) * Wk)).trace =
      ∑ n : Fin N, (B * Wk * V * G * Uk) n n * θ n := by
  have h1 : V * (G * (Uk * Matrix.diagonal θ * B) * Wk) =
      (V * (G * Uk)) * Matrix.diagonal θ * (B * Wk) := by simp only [Matrix.mul_assoc]
  have h2 : (B * Wk) * (V * (G * Uk)) = B * Wk * V * G * Uk := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, h2, Matrix.trace_mul_comm, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

private lemma trace_wmmse_lin_right {D M N T : ℕ} (V : Matrix (Fin D) (Fin D) ℂ)
    (G : Matrix (Fin D) (Fin M) ℂ) (Uk : Matrix (Fin M) (Fin N) ℂ)
    (B : Matrix (Fin N) (Fin T) ℂ) (Wk : Matrix (Fin T) (Fin D) ℂ) (θ : Fin N → ℂ) :
    (V * (Wkᴴ * (Uk * Matrix.diagonal θ * B)ᴴ * Gᴴ)).trace =
      ∑ n : Fin N, star (θ n) * ((G * Uk)ᴴ * V * (B * Wk)ᴴ) n n := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_assoc]
  have h1 : V * (Wkᴴ * (Bᴴ * (Matrix.diagonal (star θ) * (Ukᴴ * Gᴴ)))) =
      (V * (B * Wk)ᴴ) * Matrix.diagonal (star θ) * (G * Uk)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h2 : (G * Uk)ᴴ * (V * (B * Wk)ᴴ) = (G * Uk)ᴴ * V * (B * Wk)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, h2, Matrix.trace_mul_comm, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, Pi.star_apply]

private lemma mseMatrix_expand_totalCov (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    mseMatrix net ios W k G =
      1 - G * commChannel net ios k * W.comm k -
        (W.comm k)ᴴ * (commChannel net ios k)ᴴ * Gᴴ +
        G * commChannel net ios k * W.toSdr.totalCov * (commChannel net ios k)ᴴ * Gᴴ +
        (net.userNoiseVar k : ℝ) • (G * Gᴴ) := by
  have hJ : interferenceNoiseCov net ios W.toSdr k =
      ((net.userNoiseVar k : ℝ) •
        (1 : Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ)) +
        commChannel net ios k * W.toSdr.totalCov * (commChannel net ios k)ᴴ -
        commChannel net ios k * (W.comm k * (W.comm k)ᴴ) * (commChannel net ios k)ᴴ := by
    have htot := (totalRxCov_eq_add_totalCov net ios W.toSdr k).symm.trans
      (totalRxCov_def net ios W.toSdr k)
    rw [TxBeamformer.toSdr_commCov] at htot
    exact eq_sub_of_add_eq htot.symm
  rw [mseMatrix_def, hJ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  abel

/-- Exact WMMSE trace lifting identity at `t = 1` (Eqs. 805 & 838):
`wmmseRateObj V (mseMatrix net ios W k G) =`
`Re tr(V + σ_k^2 V G G^H) + Re tr(E[A_{1,k}] [θ; 1][θ; 1]^H) - log Re det(V)`. -/
theorem wmmseRateObj_eq_trace_homogLift_one (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers)
    (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    wmmseRateObj V (mseMatrix net ios W k G) =
      Complex.re (V + (net.userNoiseVar k : ℝ) • (V * G * Gᴴ)).trace +
        Complex.re (wmmseQuadMatrix net W k V G *
          homogLift (iosThetaForUser net ios k) 1).trace -
        Real.log (Complex.re V.det) := by
  have hH : commChannel net ios k =
      net.hUR k * Matrix.diagonal (iosThetaForUser net ios k) * net.hRB := by
    rw [commChannel_def, iosMatrix_eq_diagonal_iosTheta, iosThetaForUser_def]
  have htot_tr :
      (V * (G * commChannel net ios k * W.toSdr.totalCov *
          (commChannel net ios k)ᴴ * Gᴴ)).trace =
        star (iosThetaForUser net ios k) ⬝ᵥ
          (((∑ i : Fin net.numUsers, ∑ d : Fin (net.streams i),
              Matrix.diagonal (star (net.hRB *ᵥ fun a ↦ W.comm i a d)) *
                ((G * net.hUR k)ᴴ * V * (G * net.hUR k)) *
                Matrix.diagonal (net.hRB *ᵥ fun a ↦ W.comm i a d)) +
            ∑ t : Fin net.numTx,
              Matrix.diagonal (star (net.hRB *ᵥ W.sensing t)) *
                ((G * net.hUR k)ᴴ * V * (G * net.hUR k)) *
                Matrix.diagonal (net.hRB *ᵥ W.sensing t)) *ᵥ iosThetaForUser net ios k) := by
    have htot : W.toSdr.totalCov =
        (∑ i : Fin net.numUsers, ∑ d : Fin (net.streams i),
            Matrix.vecMulVec (fun a ↦ W.comm i a d) (star fun a ↦ W.comm i a d)) +
          ∑ t : Fin net.numTx, Matrix.vecMulVec (W.sensing t) (star (W.sensing t)) := by
      rw [SdrTxBeamformer.totalCov_def]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TxBeamformer.toSdr_commCov]
        exact comm_mul_conjTranspose_eq_sum_cols (W.comm i)
      · exact Finset.sum_congr rfl fun t _ ↦ W.toSdr_sensingCov t
    rw [htot, hH, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add, Matrix.add_mulVec, dotProduct_add]
    congr 1
    · simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, dotProduct_mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      simpa only [Matrix.mul_assoc] using
        trace_wmmse_quad_vec V G (net.hUR k) net.hRB (iosThetaForUser net ios k)
          (fun a ↦ W.comm i a d)
    · simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, dotProduct_mulVec_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simpa only [Matrix.mul_assoc] using
        trace_wmmse_quad_vec V G (net.hUR k) net.hRB (iosThetaForUser net ios k) (W.sensing t)
  have htr_VE : (V * mseMatrix net ios W k G).trace =
      (V + (net.userNoiseVar k : ℝ) • (V * G * Gᴴ)).trace +
        (wmmseQuadMatrix net W k V G * homogLift (iosThetaForUser net ios k) 1).trace := by
    rw [mseMatrix_expand_totalCov net ios W k G]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_sub]
    have hlinL : (V * (G * commChannel net ios k * W.comm k)).trace =
        ∑ n : Fin net.numIos,
          (net.hRB * W.comm k * V * G * net.hUR k) n n * iosThetaForUser net ios k n := by
      rw [hH]; exact trace_wmmse_lin_left V G (net.hUR k) net.hRB (W.comm k) _
    have hlinR : (V * ((W.comm k)ᴴ * (commChannel net ios k)ᴴ * Gᴴ)).trace =
        ∑ n : Fin net.numIos,
          star (iosThetaForUser net ios k n) *
            ((G * net.hUR k)ᴴ * V * (net.hRB * W.comm k)ᴴ) n n := by
      rw [hH]; exact trace_wmmse_lin_right V G (net.hUR k) net.hRB (W.comm k) _
    have hlift : (wmmseQuadMatrix net W k V G * homogLift (iosThetaForUser net ios k) 1).trace =
        (V * (G * commChannel net ios k * W.toSdr.totalCov *
            (commChannel net ios k)ᴴ * Gᴴ)).trace -
          (V * (G * commChannel net ios k * W.comm k)).trace -
          (V * ((W.comm k)ᴴ * (commChannel net ios k)ᴴ * Gᴴ)).trace := by
      rw [wmmseQuadMatrix_def, trace_liftBlockMat_mul_homogLift, htot_tr, hlinL, hlinR]
      simp only [star_one, mul_one, one_mul, mul_zero, add_zero, dotProduct, Pi.star_apply,
        neg_mul, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hlift]; simp only [Matrix.mul_assoc]; ring
  rw [wmmseRateObj_def, htr_VE, Complex.add_re]

/-- Exact WMMSE trace lifting identity for arbitrary `‖t‖ = 1` under the phase-aligned lift
`[t • θ, t]` (Eqs. 805 & 838). -/
theorem wmmseRateObj_eq_trace_homogLift (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers)
    (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    {t : ℂ} (ht : ‖t‖ = 1) :
    wmmseRateObj V (mseMatrix net ios W k G) =
      Complex.re (V + (net.userNoiseVar k : ℝ) • (V * G * Gᴴ)).trace +
        Complex.re (wmmseQuadMatrix net W k V G *
          homogLift (t • iosThetaForUser net ios k) t).trace -
        Real.log (Complex.re V.det) := by
  rw [homogLift_smul_unit _ ht]
  exact wmmseRateObj_eq_trace_homogLift_one net ios W k V G

/-- Lifted radar signal matrix `A_{2,i}` for target `i` (Eq. 816 & Eq. 826). -/
def sensingLiftSig (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    Matrix (Fin (net.numIos + 1)) (Fin (net.numIos + 1)) ℂ :=
  let v := (net.targetResp i)ᴴ *ᵥ g i
  let P := (net.hRB * W.totalCov * net.hRBᴴ)ᵀ
  let Y := (net.rcsCoeff i ^ 2 : ℂ) • (Matrix.diagonal v * P * Matrix.diagonal (star v))
  liftBlockMat Y 0 0 0

theorem sensingLiftSig_def (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    sensingLiftSig net W g i =
      liftBlockMat
        ((net.rcsCoeff i ^ 2 : ℂ) •
          (Matrix.diagonal ((net.targetResp i)ᴴ *ᵥ g i) *
            (net.hRB * W.totalCov * net.hRBᴴ)ᵀ *
            Matrix.diagonal (star ((net.targetResp i)ᴴ *ᵥ g i))))
        0 0 0 := by rfl

/-- Lifted same-sector radar interference matrix `A_{3,i}` for target `i` (Eq. 817 & Eq. 829). -/
def sensingLiftInterf (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    Matrix (Fin (net.numIos + 1)) (Fin (net.numIos + 1)) ℂ :=
  let P := (net.hRB * W.totalCov * net.hRBᴴ)ᵀ
  let Y := ∑ o ∈ net.sameSectorTargets i,
    let v := (net.targetResp o)ᴴ *ᵥ g i
    (net.rcsCoeff o ^ 2 : ℂ) • (Matrix.diagonal v * P * Matrix.diagonal (star v))
  liftBlockMat Y 0 0 0

theorem sensingLiftInterf_def (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    sensingLiftInterf net W g i =
      liftBlockMat
        (∑ o ∈ net.sameSectorTargets i,
          (net.rcsCoeff o ^ 2 : ℂ) •
            (Matrix.diagonal ((net.targetResp o)ᴴ *ᵥ g i) *
              (net.hRB * W.totalCov * net.hRBᴴ)ᵀ *
              Matrix.diagonal (star ((net.targetResp o)ᴴ *ᵥ g i))))
        0 0 0 := by rfl

/-- Radar receiver noise constant `c_i = σ_i^2 ‖g_i‖_2^2` (Eq. 707 & Eq. 839). -/
def sensingNoiseCoeff (net : IsacNetwork) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : ℝ :=
  net.targetNoiseVar i * ∑ r : Fin net.numRx, ‖g i r‖ ^ 2

theorem sensingNoiseCoeff_def (net : IsacNetwork)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    sensingNoiseCoeff net g i = net.targetNoiseVar i * ∑ r : Fin net.numRx, ‖g i r‖ ^ 2 := by rfl

theorem sensingNoiseCoeff_pos (net : IsacNetwork)
    {g : Fin net.numTargets → (Fin net.numRx → ℂ)} {i : Fin net.numTargets} (hg : g i ≠ 0) :
    0 < sensingNoiseCoeff net g i := by
  obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hg
  have hnorm : 0 < ∑ r : Fin net.numRx, ‖g i r‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨r0, Finset.mem_univ r0, sq_pos_of_pos (norm_pos_iff.mpr hr0)⟩
  exact mul_pos (net.targetNoiseVar_pos i) hnorm

private lemma posSemidef_diagonal_conj_mul {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.PosSemidef) (v : Fin N → ℂ) :
    (Matrix.diagonal v * P * Matrix.diagonal (star v)).PosSemidef := by
  rw [show Matrix.diagonal (star v) = (Matrix.diagonal v)ᴴ from
    (Matrix.diagonal_conjTranspose v).symm]
  exact hP.mul_mul_conjTranspose_same (Matrix.diagonal v)

private lemma posSemidef_smul_real_sq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (r : ℝ) (hM : M.PosSemidef) : (((r ^ 2 : ℝ) : ℂ) • M).PosSemidef :=
  hM.smul (by exact_mod_cast sq_nonneg r)

private lemma posSemidef_sum_finset {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `sensingLiftSig` is Hermitian positive semidefinite. -/
theorem sensingLiftSig_posSemidef (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    (sensingLiftSig net W g i).PosSemidef := by
  rw [sensingLiftSig_def]
  have hP : (net.hRB * W.totalCov * net.hRBᴴ)ᵀ.PosSemidef :=
    (W.totalCov_posSemidef.mul_mul_conjTranspose_same net.hRB).transpose
  refine liftBlockMat_posSemidef_zero ?_
  simpa using posSemidef_smul_real_sq (net.rcsCoeff i) (posSemidef_diagonal_conj_mul hP _)

/-- `sensingLiftInterf` is Hermitian positive semidefinite. -/
theorem sensingLiftInterf_posSemidef (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    (sensingLiftInterf net W g i).PosSemidef := by
  rw [sensingLiftInterf_def]
  have hP : (net.hRB * W.totalCov * net.hRBᴴ)ᵀ.PosSemidef :=
    (W.totalCov_posSemidef.mul_mul_conjTranspose_same net.hRB).transpose
  refine liftBlockMat_posSemidef_zero (posSemidef_sum_finset _ _ fun o _ ↦ ?_)
  simpa using posSemidef_smul_real_sq (net.rcsCoeff o) (posSemidef_diagonal_conj_mul hP _)

/-- Exact trace evaluation of `sensingLiftSig` against `homogLift (iosThetaForTarget net ios i) t`
for any `t : ℂ`. -/
theorem re_trace_sensingLiftSig_mul_homogLift (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) (t : ℂ) :
    Complex.re (sensingLiftSig net W g i * homogLift (iosThetaForTarget net ios i) t).trace =
      net.rcsCoeff i ^ 2 *
        Complex.re (star (g i) ⬝ᵥ
          ((sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ) *ᵥ g i)) := by
  rw [sensingLiftSig_def, trace_liftBlockMat_mul_homogLift]
  simp only [dotProduct_zero, zero_dotProduct, mul_zero, zero_mul, add_zero]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← quad_conjTranspose_diagonal (net.targetResp i) net.hRB W.totalCov
      (iosThetaForTarget net ios i) (g i)]
  have hS : net.targetResp i * Matrix.diagonal (iosThetaForTarget net ios i) * net.hRB =
      sensingChannel net ios i := by
    rw [sensingChannel_def, iosMatrix_eq_diagonal_iosTheta, iosThetaForTarget_def]
  rw [hS, show ((net.rcsCoeff i ^ 2 : ℂ) * _) = ((net.rcsCoeff i ^ 2 : ℝ) : ℂ) * _ by
    push_cast; rfl, Complex.re_ofReal_mul]

/-- Exact trace evaluation of `sensingLiftInterf` against
`homogLift (iosThetaForTarget net ios i) t` for any `t : ℂ`. -/
theorem re_trace_sensingLiftInterf_mul_homogLift (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) (t : ℂ) :
    Complex.re (sensingLiftInterf net W g i * homogLift (iosThetaForTarget net ios i) t).trace =
      ∑ o ∈ net.sameSectorTargets i,
        net.rcsCoeff o ^ 2 *
          Complex.re (star (g i) ⬝ᵥ
            ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ g i)) := by
  rw [sensingLiftInterf_def, trace_liftBlockMat_mul_homogLift]
  simp only [dotProduct_zero, zero_dotProduct, mul_zero, zero_mul, add_zero]
  rw [dotProduct_mulVec_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  have hside : net.targetSide o = net.targetSide i :=
    (IsacNetwork.mem_sameSectorTargets net i o).mp ho |>.2
  have hS : net.targetResp o * Matrix.diagonal (iosThetaForTarget net ios i) * net.hRB =
      sensingChannel net ios o := by
    rw [sensingChannel_def, iosMatrix_eq_diagonal_iosTheta, iosThetaForTarget_def, hside]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← quad_conjTranspose_diagonal (net.targetResp o) net.hRB W.totalCov
      (iosThetaForTarget net ios i) (g i), hS,
    show ((net.rcsCoeff o ^ 2 : ℂ) * _) = ((net.rcsCoeff o ^ 2 : ℝ) : ℂ) * _ by
      push_cast; rfl, Complex.re_ofReal_mul]

/-- Exact sensing SINR lifting identity (Eqs. 821 & 834 with repaired `+ c_i` denominator and
same-sector interference): `SINR_i = Re tr(A_{2,i} Θ̃_i) / (Re tr(A_{3,i} Θ̃_i) + c_i)`. -/
theorem targetSINRSdr_eq_trace_homogLift (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) (t : ℂ) :
    targetSINRSdr net ios W g i =
      Complex.re (sensingLiftSig net W g i * homogLift (iosThetaForTarget net ios i) t).trace /
        (Complex.re (sensingLiftInterf net W g i *
          homogLift (iosThetaForTarget net ios i) t).trace + sensingNoiseCoeff net g i) := by
  rw [re_trace_sensingLiftSig_mul_homogLift, re_trace_sensingLiftInterf_mul_homogLift,
    sensingNoiseCoeff_def, targetSINRSdr_eq_sum]

end

end Papers.arxiv_2307_06605
