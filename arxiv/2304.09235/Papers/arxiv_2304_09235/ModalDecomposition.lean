module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Giovanni Samaey, Karl
   Meerbergen, "Diagonalization-Based Preconditioners and Generalized Convergence Bounds for
   ParaOpt", arXiv:2304.09235, https://arxiv.org/abs/2304.09235, DOI:
   https://doi.org/10.1137/23m1571423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.AlphaCirculant
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2304_09235.AffineSetting

/-!
# Modal Decomposition and Spectral Radius Reduction (`arXiv:2304.09235`)

Formalizes Assumptions 3.2 and 3.3, their modal-similarity implications, unconditional modal and
global invertibility of `A` and `Ã`, and the complex spectral-radius decomposition
`ρ(S) = max_m ρ(S_{σ_m})` from Section 3.1 of Bouillon, Samaey, and Meerbergen,
*Diagonalization-Based Preconditioners and Generalized Convergence Bounds for ParaOpt*
(`arXiv:2304.09235`), under standard Lean axioms.

## Main declarations

- `bidiagSub`: unit lower-bidiagonal matrix `I + z B` (`det = 1`, `IsUnit`).
- `modalSystemMatrix`, `trackingModalMatrix`, `terminalModalMatrix`, `trackingModalIterMatrix`,
  `terminalModalIterMatrix`: `2 L̂ × 2 L̂` modal system and iteration matrices `S_σ`
  (Equations (3.6a)–(3.6b)).
- `isUnit_trackingModalMatrix`, `isUnit_terminalModalMatrix`: unconditional nonsingularity of
  tracking modal matrices (`∀ φ ψ : ℝ`) and terminal-cost modal matrices (`∀ φ : ℝ, 0 ≤ ψ`).
- `IsSimultaneousEigenbasis`, `IsTrackingPropagatorSymmetry`, `IsTerminalPropagatorSymmetry`,
  `IsAdmissibleModalPropagator`, `IsAdmissibleModalPair`: Assumptions 3.2 and 3.3.
- `realSpectralRadius` and lossless `spectralRadius ℂ (S.map Complex.ofReal)` bridges.
- `spectrum_trackingIterMatrix_eq_iUnion`, `spectralRadius_trackingIterMatrix_eq_iSup`,
  `realSpectralRadius_trackingIterMatrix_eq_sup'`, and terminal-cost counterparts: Equation (3.6)
  (`ρ = max_{σ ∈ eig(K)} max |eig(S_σ)|`).

## Source correspondence

- `src/conv/setting.tex`.
-/

public section

namespace Papers.arxiv_2304_09235

open scoped Matrix Kronecker ENNReal

/-! ### Unit lower-bidiagonal shift pencil `I + z B` and modal `2 L̂ × 2 L̂` blocks -/

/-- Unit lower-bidiagonal matrix `I + z B` (`1` on the diagonal and `-z` on the first
subdiagonal, denoted `B̃` in Sections 5 and 6). -/
def bidiagSub (Lhat : ℕ) {R : Type*} [Ring R] (z : R) : Matrix (Fin Lhat) (Fin Lhat) R :=
  1 + z • subdiagNeg Lhat

theorem bidiagSub_def (Lhat : ℕ) {R : Type*} [Ring R] (z : R) :
    bidiagSub Lhat z = 1 + z • subdiagNeg Lhat := by rfl

@[simp] theorem bidiagSub_apply (Lhat : ℕ) {R : Type*} [Ring R] (z : R) (i j : Fin Lhat) :
    bidiagSub Lhat z i j =
      (if i = j then 1 else 0) + if (i : ℕ) = (j : ℕ) + 1 then -z else 0 := by
  rw [bidiagSub_def, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, subdiagNeg_apply,
    smul_eq_mul]
  split_ifs <;> simp

theorem isLowerTriangular_bidiagSub (Lhat : ℕ) {R : Type*} [Ring R] (z : R) :
    (bidiagSub Lhat z).IsLowerTriangular := by
  intro i j hij
  have hne : i ≠ j := hij.ne'
  have hsub : (i : ℕ) ≠ (j : ℕ) + 1 := by
    have hlt : (i : ℕ) < (j : ℕ) := hij
    omega
  simp [bidiagSub_apply, hne, hsub]

@[simp] theorem det_bidiagSub (Lhat : ℕ) {R : Type*} [CommRing R] (z : R) :
    (bidiagSub Lhat z).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_bidiagSub Lhat z)]
  exact Finset.prod_eq_one fun i _ ↦ by simp [bidiagSub_apply]

theorem isUnit_bidiagSub (Lhat : ℕ) {R : Type*} [CommRing R] (z : R) :
    IsUnit (bidiagSub Lhat z) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_bidiagSub]
  exact isUnit_one

theorem isUnit_transpose_bidiagSub (Lhat : ℕ) {R : Type*} [CommRing R] (z : R) :
    IsUnit (bidiagSub Lhat z)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, det_bidiagSub]
  exact isUnit_one

/-- General `2 L̂ × 2 L̂` modal block matrix matching `affineSystemMatrix` on a single spatial
eigenmode. -/
def modalSystemMatrix (Lhat : ℕ) [NeZero Lhat] {R : Type*} [Ring R]
    (φP φQ ψP ψQ dqhat : R) : Matrix (Fin Lhat ⊕ Fin Lhat) (Fin Lhat ⊕ Fin Lhat) R :=
  Matrix.fromBlocks
    (bidiagSub Lhat φP)
    (ψP • (1 : Matrix (Fin Lhat) (Fin Lhat) R))
    (-ψQ • (1 : Matrix (Fin Lhat) (Fin Lhat) R) + (ψQ - dqhat) • lastDiagUnit Lhat)
    (bidiagSub Lhat φQ)ᵀ

theorem modalSystemMatrix_def (Lhat : ℕ) [NeZero Lhat] {R : Type*} [Ring R]
    (φP φQ ψP ψQ dqhat : R) :
    modalSystemMatrix Lhat φP φQ ψP ψQ dqhat =
      Matrix.fromBlocks
        (bidiagSub Lhat φP)
        (ψP • (1 : Matrix (Fin Lhat) (Fin Lhat) R))
        (-ψQ • (1 : Matrix (Fin Lhat) (Fin Lhat) R) + (ψQ - dqhat) • lastDiagUnit Lhat)
        (bidiagSub Lhat φQ)ᵀ := by rfl

/-- Tracking `2 L̂ × 2 L̂` modal system matrix `[[I + φ B, ψ I], [-ψ I, I + φ Bᵀ]]` (Eq. (3.6a)). -/
def trackingModalMatrix (Lhat : ℕ) {R : Type*} [Ring R]
    (φ ψ : R) : Matrix (Fin Lhat ⊕ Fin Lhat) (Fin Lhat ⊕ Fin Lhat) R :=
  Matrix.fromBlocks
    (bidiagSub Lhat φ)
    (ψ • (1 : Matrix (Fin Lhat) (Fin Lhat) R))
    (-ψ • (1 : Matrix (Fin Lhat) (Fin Lhat) R))
    (bidiagSub Lhat φ)ᵀ

theorem trackingModalMatrix_def (Lhat : ℕ) {R : Type*} [Ring R] (φ ψ : R) :
    trackingModalMatrix Lhat φ ψ =
      Matrix.fromBlocks
        (bidiagSub Lhat φ)
        (ψ • (1 : Matrix (Fin Lhat) (Fin Lhat) R))
        (-ψ • (1 : Matrix (Fin Lhat) (Fin Lhat) R))
        (bidiagSub Lhat φ)ᵀ := by rfl

theorem trackingModalMatrix_eq_modalSystemMatrix (Lhat : ℕ) [NeZero Lhat] {R : Type*} [Ring R]
    (φ ψ : R) :
    trackingModalMatrix Lhat φ ψ = modalSystemMatrix Lhat φ φ ψ ψ ψ := by
  rw [trackingModalMatrix_def, modalSystemMatrix_def, sub_self, zero_smul, add_zero]

/-- Terminal-cost `2 L̂ × 2 L̂` modal system matrix `[[I + φ B, ψ I], [-E, I + φ Bᵀ]]`
(Eq. (3.6b) and Eq. (6.1)). -/
def terminalModalMatrix (Lhat : ℕ) [NeZero Lhat] {R : Type*} [Ring R]
    (φ ψ : R) : Matrix (Fin Lhat ⊕ Fin Lhat) (Fin Lhat ⊕ Fin Lhat) R :=
  Matrix.fromBlocks
    (bidiagSub Lhat φ)
    (ψ • (1 : Matrix (Fin Lhat) (Fin Lhat) R))
    (-lastDiagUnit Lhat)
    (bidiagSub Lhat φ)ᵀ

theorem terminalModalMatrix_def (Lhat : ℕ) [NeZero Lhat] {R : Type*} [Ring R] (φ ψ : R) :
    terminalModalMatrix Lhat φ ψ =
      Matrix.fromBlocks
        (bidiagSub Lhat φ)
        (ψ • (1 : Matrix (Fin Lhat) (Fin Lhat) R))
        (-lastDiagUnit Lhat)
        (bidiagSub Lhat φ)ᵀ := by rfl

theorem terminalModalMatrix_eq_modalSystemMatrix (Lhat : ℕ) [NeZero Lhat] {R : Type*} [Ring R]
    (φ ψ : R) :
    terminalModalMatrix Lhat φ ψ = modalSystemMatrix Lhat φ φ ψ 0 1 := by
  rw [terminalModalMatrix_def, modalSystemMatrix_def]
  simp

/-- Tracking modal iteration matrix `S_σ = I - A_tr(φ̃, ψ̃)⁻¹ A_tr(φ, ψ)` (Equation (3.6a)). -/
noncomputable def trackingModalIterMatrix (Lhat : ℕ) (φtilde ψtilde φ ψ : ℝ) :
    Matrix (Fin Lhat ⊕ Fin Lhat) (Fin Lhat ⊕ Fin Lhat) ℝ :=
  paraOptIterMatrix (trackingModalMatrix Lhat φtilde ψtilde) (trackingModalMatrix Lhat φ ψ)

theorem trackingModalIterMatrix_eq_paraOptIterMatrix (Lhat : ℕ)
    (φtilde ψtilde φ ψ : ℝ) :
    trackingModalIterMatrix Lhat φtilde ψtilde φ ψ =
      paraOptIterMatrix (trackingModalMatrix Lhat φtilde ψtilde)
        (trackingModalMatrix Lhat φ ψ) := by rfl

theorem trackingModalIterMatrix_def (Lhat : ℕ) (φtilde ψtilde φ ψ : ℝ) :
    trackingModalIterMatrix Lhat φtilde ψtilde φ ψ =
      1 - (trackingModalMatrix Lhat φtilde ψtilde)⁻¹ * trackingModalMatrix Lhat φ ψ := by
  rw [trackingModalIterMatrix_eq_paraOptIterMatrix, paraOptIterMatrix_def]

/-- Terminal-cost modal iteration matrix `S_σ = I - A_tc(φ̃, ψ̃)⁻¹ A_tc(φ, ψ)` (Equation (3.6b)). -/
noncomputable def terminalModalIterMatrix (Lhat : ℕ) [NeZero Lhat] (φtilde ψtilde φ ψ : ℝ) :
    Matrix (Fin Lhat ⊕ Fin Lhat) (Fin Lhat ⊕ Fin Lhat) ℝ :=
  paraOptIterMatrix (terminalModalMatrix Lhat φtilde ψtilde) (terminalModalMatrix Lhat φ ψ)

theorem terminalModalIterMatrix_eq_paraOptIterMatrix (Lhat : ℕ) [NeZero Lhat]
    (φtilde ψtilde φ ψ : ℝ) :
    terminalModalIterMatrix Lhat φtilde ψtilde φ ψ =
      paraOptIterMatrix (terminalModalMatrix Lhat φtilde ψtilde)
        (terminalModalMatrix Lhat φ ψ) := by rfl

theorem terminalModalIterMatrix_def (Lhat : ℕ) [NeZero Lhat] (φtilde ψtilde φ ψ : ℝ) :
    terminalModalIterMatrix Lhat φtilde ψtilde φ ψ =
      1 - (terminalModalMatrix Lhat φtilde ψtilde)⁻¹ * terminalModalMatrix Lhat φ ψ := by
  rw [terminalModalIterMatrix_eq_paraOptIterMatrix, paraOptIterMatrix_def]

/-! ### Unconditional nonsingularity of tracking and terminal-cost modal matrices -/

private lemma isUnit_of_mulVec_eq_zero_imp {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (h : ∀ v : n → ℝ, M *ᵥ v = 0 → v = 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv, hMv⟩
  exact hv (h v hMv)

private lemma eq_zero_of_isUnit_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) {v : n → ℝ} (hv : M *ᵥ v = 0) : v = 0 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have h1 := congrArg (M⁻¹ *ᵥ ·) hv
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using h1

private lemma dotProduct_self_nonneg_real {n : Type*} [Fintype n] (v : n → ℝ) :
    0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- Every tracking modal matrix `[[I + φ B, ψ I], [-ψ I, I + φ Bᵀ]]` is nonsingular for all
`φ, ψ ∈ ℝ`. -/
theorem isUnit_trackingModalMatrix (Lhat : ℕ) (φ ψ : ℝ) :
    IsUnit (trackingModalMatrix Lhat φ ψ) := by
  refine isUnit_of_mulVec_eq_zero_imp fun x hx ↦ ?_
  let u : Fin Lhat → ℝ := x ∘ Sum.inl
  let w : Fin Lhat → ℝ := x ∘ Sum.inr
  let Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ := bidiagSub Lhat φ
  have htop : Btilde *ᵥ u + ψ • w = 0 := by
    ext l
    simpa [u, w, Btilde, trackingModalMatrix_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.one_apply] using congrFun hx (Sum.inl l)
  have hbot : Btildeᵀ *ᵥ w = ψ • u := by
    ext l
    have hl := congrFun hx (Sum.inr l)
    have hl' : -ψ * u l + (Btildeᵀ *ᵥ w) l = 0 := by
      simpa [u, w, Btilde, trackingModalMatrix_def, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.one_apply, neg_mul, Finset.sum_neg_distrib] using hl
    rw [Pi.smul_apply, smul_eq_mul]
    linarith
  have hdot : (Btilde *ᵥ u) ⬝ᵥ (Btilde *ᵥ u) + ψ ^ 2 * (u ⬝ᵥ u) = 0 := by
    have h0 : (Btilde *ᵥ u) ⬝ᵥ (Btilde *ᵥ u + ψ • w) = 0 := by rw [htop, dotProduct_zero]
    have htr : (Btilde *ᵥ u) ⬝ᵥ w = (Btildeᵀ *ᵥ w) ⬝ᵥ u := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, htr, hbot, smul_dotProduct, smul_eq_mul] at h0
    linarith
  have hBu_nonneg : 0 ≤ (Btilde *ᵥ u) ⬝ᵥ (Btilde *ᵥ u) := dotProduct_self_nonneg_real _
  have hu_nonneg : 0 ≤ ψ ^ 2 * (u ⬝ᵥ u) :=
    mul_nonneg (sq_nonneg ψ) (dotProduct_self_nonneg_real _)
  have hBu0 : Btilde *ᵥ u = 0 := dotProduct_self_eq_zero.mp (by linarith)
  have hu0 : u = 0 := eq_zero_of_isUnit_mulVec (isUnit_bidiagSub Lhat φ) hBu0
  have hw0 : w = 0 := by
    rw [hu0, smul_zero] at hbot
    exact eq_zero_of_isUnit_mulVec (isUnit_transpose_bidiagSub Lhat φ) hbot
  ext (l | l)
  · exact congrFun hu0 l
  · exact congrFun hw0 l

private lemma dotProduct_lastDiagUnit_mulVec (Lhat : ℕ) [NeZero Lhat] (u : Fin Lhat → ℝ) :
    (lastDiagUnit Lhat *ᵥ u) ⬝ᵥ u = (u (lastTimeIdx Lhat)) ^ 2 := by
  rw [dotProduct, Finset.sum_eq_single (lastTimeIdx Lhat)]
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (lastTimeIdx Lhat)]
    · simp [sq]
    · intro j _ hj; simp [hj]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro i _ hi
    have h0 : (lastDiagUnit Lhat *ᵥ u) i = 0 := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    rw [h0, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Every terminal-cost modal matrix `[[I + φ B, ψ I], [-E, I + φ Bᵀ]]` is nonsingular for all
`φ ∈ ℝ` and `0 ≤ ψ`. -/
theorem isUnit_terminalModalMatrix (Lhat : ℕ) [NeZero Lhat] (φ : ℝ) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    IsUnit (terminalModalMatrix Lhat φ ψ) := by
  refine isUnit_of_mulVec_eq_zero_imp fun x hx ↦ ?_
  let u : Fin Lhat → ℝ := x ∘ Sum.inl
  let w : Fin Lhat → ℝ := x ∘ Sum.inr
  let Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ := bidiagSub Lhat φ
  have htop : Btilde *ᵥ u + ψ • w = 0 := by
    ext l
    simpa [u, w, Btilde, terminalModalMatrix_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.one_apply] using congrFun hx (Sum.inl l)
  have hbot : Btildeᵀ *ᵥ w = lastDiagUnit Lhat *ᵥ u := by
    ext l
    have hl := congrFun hx (Sum.inr l)
    have hl' : -(lastDiagUnit Lhat *ᵥ u) l + (Btildeᵀ *ᵥ w) l = 0 := by
      simpa [u, w, Btilde, terminalModalMatrix_def, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib] using hl
    linarith
  have hdot : (Btilde *ᵥ u) ⬝ᵥ (Btilde *ᵥ u) + ψ * (u (lastTimeIdx Lhat)) ^ 2 = 0 := by
    have h0 : (Btilde *ᵥ u) ⬝ᵥ (Btilde *ᵥ u + ψ • w) = 0 := by rw [htop, dotProduct_zero]
    have htr : (Btilde *ᵥ u) ⬝ᵥ w = (Btildeᵀ *ᵥ w) ⬝ᵥ u := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, htr, hbot,
      dotProduct_lastDiagUnit_mulVec] at h0
    exact h0
  have hBu_nonneg : 0 ≤ (Btilde *ᵥ u) ⬝ᵥ (Btilde *ᵥ u) := dotProduct_self_nonneg_real _
  have hlast_nonneg : 0 ≤ ψ * (u (lastTimeIdx Lhat)) ^ 2 := mul_nonneg hψ (sq_nonneg _)
  have hBu0 : Btilde *ᵥ u = 0 := dotProduct_self_eq_zero.mp (by linarith)
  have hu0 : u = 0 := eq_zero_of_isUnit_mulVec (isUnit_bidiagSub Lhat φ) hBu0
  have hw0 : w = 0 := by
    rw [hu0, Matrix.mulVec_zero] at hbot
    exact eq_zero_of_isUnit_mulVec (isUnit_transpose_bidiagSub Lhat φ) hbot
  ext (l | l)
  · exact congrFun hu0 l
  · exact congrFun hw0 l

/-! ### Assumptions 3.2 and 3.3 -/

/-- Simultaneous diagonalization of `(K, Φ, Ψ, Φ̃, Ψ̃)` in an invertible basis `V` with modal
eigenvalues `(σ, φ, ψ, φ̃, ψ̃)` (Assumption 3.2). -/
def IsSimultaneousEigenbasis {M : ℕ}
    (V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ)
    (σ φ ψ φtilde ψtilde : Fin M → ℝ) : Prop :=
  IsUnit V ∧
    V⁻¹ * K * V = Matrix.diagonal σ ∧
    V⁻¹ * Φ * V = Matrix.diagonal φ ∧
    V⁻¹ * Ψ * V = Matrix.diagonal ψ ∧
    V⁻¹ * Φtilde * V = Matrix.diagonal φtilde ∧
    V⁻¹ * Ψtilde * V = Matrix.diagonal ψtilde

@[simp] theorem isSimultaneousEigenbasis_iff {M : ℕ}
    (V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ)
    (σ φ ψ φtilde ψtilde : Fin M → ℝ) :
    IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde ↔
      IsUnit V ∧
        V⁻¹ * K * V = Matrix.diagonal σ ∧
        V⁻¹ * Φ * V = Matrix.diagonal φ ∧
        V⁻¹ * Ψ * V = Matrix.diagonal ψ ∧
        V⁻¹ * Φtilde * V = Matrix.diagonal φtilde ∧
        V⁻¹ * Ψtilde * V = Matrix.diagonal ψtilde := by rfl

/-- Tracking propagator symmetry `Φ_P = Φ_Q = Φ` and `Ψ_P = Ψ_Q = Ψ` (Assumption 3.2,
tracking branch). -/
def IsTrackingPropagatorSymmetry {M : ℕ}
    (ΦP ΦQ ΨP ΨQ Φ Ψ : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ΦP = Φ ∧ ΦQ = Φ ∧ ΨP = Ψ ∧ ΨQ = Ψ

@[simp] theorem isTrackingPropagatorSymmetry_iff {M : ℕ}
    (ΦP ΦQ ΨP ΨQ Φ Ψ : Matrix (Fin M) (Fin M) ℝ) :
    IsTrackingPropagatorSymmetry ΦP ΦQ ΨP ΨQ Φ Ψ ↔
      ΦP = Φ ∧ ΦQ = Φ ∧ ΨP = Ψ ∧ ΨQ = Ψ := by rfl

/-- Terminal-cost propagator symmetry `Φ_P = Φ_Q = Φ`, `Ψ_Q = 0`, and `Ψ_P = Ψ`
(Assumption 3.2, terminal-cost branch). -/
def IsTerminalPropagatorSymmetry {M : ℕ}
    (ΦP ΦQ ΨP ΨQ Φ Ψ : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ΦP = Φ ∧ ΦQ = Φ ∧ ΨP = Ψ ∧ ΨQ = 0

@[simp] theorem isTerminalPropagatorSymmetry_iff {M : ℕ}
    (ΦP ΦQ ΨP ΨQ Φ Ψ : Matrix (Fin M) (Fin M) ℝ) :
    IsTerminalPropagatorSymmetry ΦP ΦQ ΨP ΨQ Φ Ψ ↔
      ΦP = Φ ∧ ΦQ = Φ ∧ ΨP = Ψ ∧ ΨQ = 0 := by rfl

/-- Single-propagator modal admissibility `0 < φ < 1` and `0 < ψ` (Assumption 3.3). -/
def IsAdmissibleModalPropagator (φ ψ : ℝ) : Prop :=
  0 < φ ∧ φ < 1 ∧ 0 < ψ

@[simp] theorem isAdmissibleModalPropagator_iff (φ ψ : ℝ) :
    IsAdmissibleModalPropagator φ ψ ↔ 0 < φ ∧ φ < 1 ∧ 0 < ψ := by rfl

/-- Fine-and-coarse modal admissibility `0 < φ, φ̃ < 1` and `0 < ψ, ψ̃` (Assumption 3.3). -/
def IsAdmissibleModalPair (φ ψ φtilde ψtilde : ℝ) : Prop :=
  IsAdmissibleModalPropagator φ ψ ∧ IsAdmissibleModalPropagator φtilde ψtilde

@[simp] theorem isAdmissibleModalPair_iff (φ ψ φtilde ψtilde : ℝ) :
    IsAdmissibleModalPair φ ψ φtilde ψtilde ↔
      (0 < φ ∧ φ < 1 ∧ 0 < ψ) ∧ (0 < φtilde ∧ φtilde < 1 ∧ 0 < ψtilde) := by rfl

/-! ### Similarity + permutation algebra equivalence decoupling `M` spatial modes -/

/-- Index permutation `(Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) ≃ Fin M × (Fin Lhat ⊕ Fin Lhat)`
grouping forward and adjoint components by spatial mode `m : Fin M`. -/
def modalPermEquiv (Lhat M : ℕ) :
    (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) ≃ Fin M × (Fin Lhat ⊕ Fin Lhat) :=
  (Equiv.sumCongr (Equiv.prodComm (Fin Lhat) (Fin M))
    (Equiv.prodComm (Fin Lhat) (Fin M))).trans
    (Equiv.prodSumDistrib (Fin M) (Fin Lhat) (Fin Lhat)).symm

@[simp] theorem modalPermEquiv_inl (Lhat M : ℕ) (l : Fin Lhat) (m : Fin M) :
    modalPermEquiv Lhat M (Sum.inl (l, m)) = (m, Sum.inl l) := by rfl

@[simp] theorem modalPermEquiv_inr (Lhat M : ℕ) (l : Fin Lhat) (m : Fin M) :
    modalPermEquiv Lhat M (Sum.inr (l, m)) = (m, Sum.inr l) := by rfl

@[simp] theorem modalPermEquiv_symm_inl (Lhat M : ℕ) (m : Fin M) (l : Fin Lhat) :
    (modalPermEquiv Lhat M).symm (m, Sum.inl l) = Sum.inl (l, m) := by rfl

@[simp] theorem modalPermEquiv_symm_inr (Lhat M : ℕ) (m : Fin M) (l : Fin Lhat) :
    (modalPermEquiv Lhat M).symm (m, Sum.inr l) = Sum.inr (l, m) := by rfl

private def conjByUnitAlgEquiv {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : Aˣ) : A ≃ₐ[R] A where
  toFun x := ↑u⁻¹ * x * ↑u
  invFun y := ↑u * y * ↑u⁻¹
  left_inv x := by simp [mul_assoc]
  right_inv y := by simp [mul_assoc]
  map_mul' x y := by
    calc ↑u⁻¹ * (x * y) * ↑u = ↑u⁻¹ * x * (↑u * ↑u⁻¹) * y * ↑u := by simp [mul_assoc]
      _ = (↑u⁻¹ * x * ↑u) * (↑u⁻¹ * y * ↑u) := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

private lemma isUnit_algEquiv_iff {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (x : A) :
    IsUnit (e x) ↔ IsUnit x :=
  ⟨fun h ↦ by simpa using h.map e.symm.toMonoidHom, fun h ↦ h.map e.toMonoidHom⟩

private noncomputable def spatialBasisUnit (Lhat : ℕ) {M : ℕ}
    {V : Matrix (Fin M) (Fin M) ℝ} (hV : IsUnit V) :
    (Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℝ)ˣ where
  val := Matrix.fromBlocks
    ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ V) 0
    0 ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ V)
  inv := Matrix.fromBlocks
    ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ V⁻¹) 0
    0 ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ V⁻¹)
  val_inv := by
    have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    rw [Matrix.fromBlocks_multiply]
    simp [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.fromBlocks_one]
  inv_val := by
    have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    rw [Matrix.fromBlocks_multiply]
    simp [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.fromBlocks_one]

private noncomputable def modalRealAlgEquiv (Lhat : ℕ) {M : ℕ}
    {V : Matrix (Fin M) (Fin M) ℝ} (hV : IsUnit V) :
    Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℝ ≃ₐ[ℝ]
    Matrix (Fin M × (Fin Lhat ⊕ Fin Lhat)) (Fin M × (Fin Lhat ⊕ Fin Lhat)) ℝ :=
  (conjByUnitAlgEquiv (R := ℝ) (spatialBasisUnit Lhat hV)).trans
    (Matrix.reindexAlgEquiv ℝ ℝ (modalPermEquiv Lhat M))

private noncomputable def spatialBasisComplexUnit (Lhat : ℕ) {M : ℕ}
    {V : Matrix (Fin M) (Fin M) ℝ} (hV : IsUnit V) :
    (Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℂ)ˣ :=
  Units.map (RingHom.mapMatrix Complex.ofRealHom).toMonoidHom (spatialBasisUnit Lhat hV)

private noncomputable def modalComplexAlgEquiv (Lhat : ℕ) {M : ℕ}
    {V : Matrix (Fin M) (Fin M) ℝ} (hV : IsUnit V) :
    Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℂ ≃ₐ[ℂ]
    Matrix (Fin M × (Fin Lhat ⊕ Fin Lhat)) (Fin M × (Fin Lhat ⊕ Fin Lhat)) ℂ :=
  (conjByUnitAlgEquiv (R := ℂ) (spatialBasisComplexUnit Lhat hV)).trans
    (Matrix.reindexAlgEquiv ℂ ℂ (modalPermEquiv Lhat M))

private lemma map_ofReal_modalRealAlgEquiv (Lhat : ℕ) {M : ℕ}
    {V : Matrix (Fin M) (Fin M) ℝ} (hV : IsUnit V)
    (X : Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℝ) :
    (modalRealAlgEquiv Lhat hV X).map Complex.ofReal =
      modalComplexAlgEquiv Lhat hV (X.map Complex.ofReal) := by
  let uR := spatialBasisUnit Lhat hV
  let uC := spatialBasisComplexUnit Lhat hV
  have h1 : modalRealAlgEquiv Lhat hV X =
      Matrix.reindex (modalPermEquiv Lhat M) (modalPermEquiv Lhat M)
        ((↑uR⁻¹ : Matrix _ _ ℝ) * X * (↑uR : Matrix _ _ ℝ)) := rfl
  have h2 : modalComplexAlgEquiv Lhat hV (X.map Complex.ofReal) =
      Matrix.reindex (modalPermEquiv Lhat M) (modalPermEquiv Lhat M)
        ((↑uC⁻¹ : Matrix _ _ ℂ) * X.map Complex.ofReal * (↑uC : Matrix _ _ ℂ)) := rfl
  have hprod : ((↑uR⁻¹ : Matrix _ _ ℝ) * X * (↑uR : Matrix _ _ ℝ)).map Complex.ofReal =
      (↑uC⁻¹ : Matrix _ _ ℂ) * X.map Complex.ofReal * (↑uC : Matrix _ _ ℂ) := by
    change (RingHom.mapMatrix Complex.ofRealHom)
      ((↑uR⁻¹ : Matrix _ _ ℝ) * X * (↑uR : Matrix _ _ ℝ)) = _
    rw [map_mul, map_mul]
    rfl
  rw [h1, h2, ← hprod]
  ext p q
  rfl

private lemma kronecker_conj_one_inv (Lhat : ℕ) {M : ℕ} (V : Matrix (Fin M) (Fin M) ℝ)
    (T : Matrix (Fin Lhat) (Fin Lhat) ℝ) (B : Matrix (Fin M) (Fin M) ℝ) :
    ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ V⁻¹) * (T ⊗ₖ B) *
      ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ V) = T ⊗ₖ (V⁻¹ * B * V) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private lemma modalRealAlgEquiv_affineSystemMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {V ΦP ΦQ ΨP ΨQ dQhat : Matrix (Fin M) (Fin M) ℝ}
    {φP φQ ψP ψQ dqhat : Fin M → ℝ} (hV : IsUnit V)
    (hΦP : V⁻¹ * ΦP * V = Matrix.diagonal φP)
    (hΦQ : V⁻¹ * ΦQ * V = Matrix.diagonal φQ)
    (hΨP : V⁻¹ * ΨP * V = Matrix.diagonal ψP)
    (hΨQ : V⁻¹ * ΨQ * V = Matrix.diagonal ψQ)
    (hdQ : V⁻¹ * dQhat * V = Matrix.diagonal dqhat) :
    modalRealAlgEquiv Lhat hV (affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ dQhat) =
      Matrix.blockDiagLeft (fun m : Fin M ↦
        modalSystemMatrix Lhat (φP m) (φQ m) (ψP m) (ψQ m) (dqhat m)) := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have h1 : V⁻¹ * (1 : Matrix (Fin M) (Fin M) ℝ) * V = 1 := by
    rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet]
  have hsub : V⁻¹ * (ΨQ - dQhat) * V = Matrix.diagonal (fun m ↦ ψQ m - dqhat m) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hΨQ, hdQ, ← Matrix.diagonal_sub]
  let uR := spatialBasisUnit Lhat hV
  have hdef : modalRealAlgEquiv Lhat hV (affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ dQhat) =
      Matrix.reindex (modalPermEquiv Lhat M) (modalPermEquiv Lhat M)
        ((↑uR⁻¹ : Matrix _ _ ℝ) * affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ dQhat *
          (↑uR : Matrix _ _ ℝ)) := rfl
  have hconj : (↑uR⁻¹ : Matrix _ _ ℝ) * affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ dQhat *
      (↑uR : Matrix _ _ ℝ) =
      Matrix.fromBlocks
        ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) +
          subdiagNeg Lhat ⊗ₖ Matrix.diagonal φP)
        ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ Matrix.diagonal ψP)
        (-((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ Matrix.diagonal ψQ) +
          lastDiagUnit Lhat ⊗ₖ Matrix.diagonal (fun m ↦ ψQ m - dqhat m))
        ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) +
          (subdiagNeg Lhat)ᵀ ⊗ₖ Matrix.diagonal φQ) := by
    dsimp [uR, spatialBasisUnit]
    rw [affineSystemMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · rw [Matrix.mul_add, Matrix.add_mul, kronecker_conj_one_inv, kronecker_conj_one_inv, h1, hΦP]
    · rw [kronecker_conj_one_inv, hΨP]
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, kronecker_conj_one_inv,
        kronecker_conj_one_inv, hΨQ, hsub]
    · rw [Matrix.mul_add, Matrix.add_mul, kronecker_conj_one_inv, kronecker_conj_one_inv, h1, hΦQ]
  rw [hdef, hconj]
  ext ⟨m, s⟩ ⟨m', s'⟩
  rcases s with l | l <;> rcases s' with l' | l'
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, modalPermEquiv_symm_inl,
      Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.blockDiagLeft_apply, modalSystemMatrix_def, bidiagSub_def,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hm : m = m' <;> simp [hm, mul_comm]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, modalPermEquiv_symm_inl,
      modalPermEquiv_symm_inr, Matrix.fromBlocks_apply₁₂, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.blockDiagLeft_apply, modalSystemMatrix_def,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hm : m = m' <;> simp [hm, mul_comm]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, modalPermEquiv_symm_inr,
      modalPermEquiv_symm_inl, Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.blockDiagLeft_apply, modalSystemMatrix_def, Matrix.smul_apply, smul_eq_mul]
    by_cases hm : m = m' <;> by_cases hl : l = l' <;> simp [hm, hl, mul_comm]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, modalPermEquiv_symm_inr,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.blockDiagLeft_apply, modalSystemMatrix_def, bidiagSub_def,
      Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hm : m = m' <;> simp [hm, mul_comm]

private lemma modalRealAlgEquiv_trackingSystemMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {V Φ Ψ : Matrix (Fin M) (Fin M) ℝ} {φ ψ : Fin M → ℝ} (hV : IsUnit V)
    (hΦ : V⁻¹ * Φ * V = Matrix.diagonal φ) (hΨ : V⁻¹ * Ψ * V = Matrix.diagonal ψ) :
    modalRealAlgEquiv Lhat hV (trackingSystemMatrix Lhat Φ Φ Ψ Ψ) =
      Matrix.blockDiagLeft (fun m : Fin M ↦ trackingModalMatrix Lhat (φ m) (ψ m)) := by
  rw [trackingSystemMatrix_def, modalRealAlgEquiv_affineSystemMatrix Lhat hV hΦ hΦ hΨ hΨ hΨ]
  congr 1; ext m
  rw [trackingModalMatrix_eq_modalSystemMatrix]

private lemma modalRealAlgEquiv_terminalSystemMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {V Φ Ψ : Matrix (Fin M) (Fin M) ℝ} {φ ψ : Fin M → ℝ} (hV : IsUnit V)
    (hΦ : V⁻¹ * Φ * V = Matrix.diagonal φ) (hΨ : V⁻¹ * Ψ * V = Matrix.diagonal ψ) :
    modalRealAlgEquiv Lhat hV (terminalSystemMatrix Lhat Φ Φ Ψ 0) =
      Matrix.blockDiagLeft (fun m : Fin M ↦ terminalModalMatrix Lhat (φ m) (ψ m)) := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have h0 : V⁻¹ * (0 : Matrix (Fin M) (Fin M) ℝ) * V = Matrix.diagonal (fun _ ↦ 0) := by simp
  have h1 : V⁻¹ * (1 : Matrix (Fin M) (Fin M) ℝ) * V = Matrix.diagonal (fun _ ↦ 1) := by
    rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet, Matrix.diagonal_one]
  rw [terminalSystemMatrix_def, modalRealAlgEquiv_affineSystemMatrix Lhat hV hΦ hΦ hΨ h0 h1]
  congr 1; ext m
  rw [terminalModalMatrix_eq_modalSystemMatrix]

/-- Global nonsingularity of `trackingSystemMatrix` under simultaneous diagonalizability. -/
theorem isUnit_trackingSystemMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {V Φ Ψ : Matrix (Fin M) (Fin M) ℝ} {φ ψ : Fin M → ℝ} (hV : IsUnit V)
    (hΦ : V⁻¹ * Φ * V = Matrix.diagonal φ) (hΨ : V⁻¹ * Ψ * V = Matrix.diagonal ψ) :
    IsUnit (trackingSystemMatrix Lhat Φ Φ Ψ Ψ) := by
  rw [← isUnit_algEquiv_iff (modalRealAlgEquiv Lhat hV),
    modalRealAlgEquiv_trackingSystemMatrix Lhat hV hΦ hΨ, Matrix.isUnit_blockDiagLeft_iff]
  exact fun m ↦ isUnit_trackingModalMatrix Lhat (φ m) (ψ m)

/-- Global nonsingularity of `terminalSystemMatrix` under simultaneous diagonalizability and
`∀ m, 0 ≤ ψ m`. -/
theorem isUnit_terminalSystemMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {V Φ Ψ : Matrix (Fin M) (Fin M) ℝ} {φ ψ : Fin M → ℝ} (hV : IsUnit V)
    (hΦ : V⁻¹ * Φ * V = Matrix.diagonal φ) (hΨ : V⁻¹ * Ψ * V = Matrix.diagonal ψ)
    (hψ_nonneg : ∀ m : Fin M, 0 ≤ ψ m) :
    IsUnit (terminalSystemMatrix Lhat Φ Φ Ψ 0) := by
  rw [← isUnit_algEquiv_iff (modalRealAlgEquiv Lhat hV),
    modalRealAlgEquiv_terminalSystemMatrix Lhat hV hΦ hΨ, Matrix.isUnit_blockDiagLeft_iff]
  exact fun m ↦ isUnit_terminalModalMatrix Lhat (φ m) (hψ_nonneg m)

/-! ### Complex spectrum and spectral-radius decomposition (`ρ = max_m ρ(S_{σ_m})`) -/

/-- Real-valued complex spectral radius `ρ(S) := (spectralRadius ℂ (S.map Complex.ofReal)).toReal`
of a real square matrix `S`. -/
noncomputable def realSpectralRadius {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ (S.map Complex.ofReal)).toReal

theorem realSpectralRadius_def {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) :
    realSpectralRadius S = (spectralRadius ℂ (S.map Complex.ofReal)).toReal := by rfl

theorem spectralRadius_complex_matrix_ne_top {ι : Type*} [Fintype ι]
    (X : Matrix ι ι ℂ) : spectralRadius ℂ X ≠ ⊤ := by
  classical
  rw [spectralRadius_eq_of_unital]
  have hfin : (spectrum ℂ X).Finite := Matrix.finite_spectrum_matrix X
  let s : Finset ℂ := hfin.toFinset
  have hle : (⨆ k ∈ spectrum ℂ X, (‖k‖₊ : ℝ≥0∞)) ≤ s.sup (fun k ↦ (‖k‖₊ : ℝ≥0∞)) := by
    refine iSup₂_le fun k hk ↦ ?_
    exact Finset.le_sup (f := fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞)) (hfin.mem_toFinset.mpr hk)
  have hlt : s.sup (fun k ↦ (‖k‖₊ : ℝ≥0∞)) < ⊤ :=
    (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr fun k _ ↦ ENNReal.coe_lt_top
  exact (hle.trans_lt hlt).ne

@[simp] theorem ennreal_ofReal_realSpectralRadius {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) :
    ENNReal.ofReal (realSpectralRadius S) = spectralRadius ℂ (S.map Complex.ofReal) :=
  ENNReal.ofReal_toReal (spectralRadius_complex_matrix_ne_top _)

theorem realSpectralRadius_nonneg {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) : 0 ≤ realSpectralRadius S :=
  ENNReal.toReal_nonneg

private lemma ofReal_norm_eq_coe_nnnorm (μ : ℂ) : ENNReal.ofReal ‖μ‖ = (‖μ‖₊ : ℝ≥0∞) := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

theorem norm_le_realSpectralRadius_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ (S.map Complex.ofReal)) :
    ‖μ‖ ≤ realSpectralRadius S := by
  have hle : ENNReal.ofReal ‖μ‖ ≤ ENNReal.ofReal (realSpectralRadius S) := by
    rw [ofReal_norm_eq_coe_nnnorm, ennreal_ofReal_realSpectralRadius, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (S.map Complex.ofReal)) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
  exact (ENNReal.ofReal_le_ofReal_iff (realSpectralRadius_nonneg S)).mp hle

theorem exists_mem_spectrum_norm_eq_realSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (S : Matrix ι ι ℝ) :
    ∃ μ ∈ spectrum ℂ (S.map Complex.ofReal), ‖μ‖ = realSpectralRadius S := by
  classical
  let X := S.map Complex.ofReal
  have hfin : (spectrum ℂ X).Finite := Matrix.finite_spectrum_matrix X
  have hne : hfin.toFinset.Nonempty := by
    rcases spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ X with ⟨μ, hμ⟩
    exact ⟨μ, hfin.mem_toFinset.mpr hμ⟩
  rcases Finset.exists_mem_eq_sup' hne (fun k : ℂ ↦ ‖k‖) with ⟨μ, hμs, hsup⟩
  have hμ : μ ∈ spectrum ℂ X := hfin.mem_toFinset.mp hμs
  refine ⟨μ, hμ, le_antisymm (norm_le_realSpectralRadius_of_mem_spectrum hμ) ?_⟩
  have hle : ENNReal.ofReal (realSpectralRadius S) ≤ ENNReal.ofReal ‖μ‖ := by
    rw [ennreal_ofReal_realSpectralRadius, spectralRadius_eq_of_unital]
    refine iSup₂_le fun k hk ↦ ?_
    rw [← ofReal_norm_eq_coe_nnnorm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hsup]
    exact Finset.le_sup' (fun z : ℂ ↦ ‖z‖) (hfin.mem_toFinset.mpr hk)
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg μ)).mp hle

theorem realSpectralRadius_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {r : ℝ} (hr : 0 ≤ r) :
    realSpectralRadius S ≤ r ↔ ∀ μ ∈ spectrum ℂ (S.map Complex.ofReal), ‖μ‖ ≤ r := by
  refine ⟨fun h μ hμ ↦ (norm_le_realSpectralRadius_of_mem_spectrum hμ).trans h, fun h ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hr, ennreal_ofReal_realSpectralRadius,
    spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  rw [← ofReal_norm_eq_coe_nnnorm]
  exact ENNReal.ofReal_le_ofReal (h μ hμ)

theorem realSpectralRadius_lt_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} {r : ℝ} :
    realSpectralRadius S < r ↔ ∀ μ ∈ spectrum ℂ (S.map Complex.ofReal), ‖μ‖ < r := by
  refine ⟨fun h μ hμ ↦ (norm_le_realSpectralRadius_of_mem_spectrum hμ).trans_lt h, fun h ↦ ?_⟩
  rcases exists_mem_spectrum_norm_eq_realSpectralRadius S with ⟨μ, hμ, heq⟩
  rw [← heq]
  exact h μ hμ

private lemma spectrum_blockDiagLeft_eq_iUnion {ι J : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq J] [Fintype J] (B : ι → Matrix J J ℂ) :
    spectrum ℂ (Matrix.blockDiagLeft B) = ⋃ i : ι, spectrum ℂ (B i) := by
  ext μ
  simp only [spectrum.mem_iff, Set.mem_iUnion]
  have halg : algebraMap ℂ (Matrix (ι × J) (ι × J) ℂ) μ - Matrix.blockDiagLeft B =
      Matrix.blockDiagLeft (fun i ↦ algebraMap ℂ (Matrix J J ℂ) μ - B i) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, Prod.mk.injEq, Matrix.blockDiagLeft_apply]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  rw [halg, Matrix.isUnit_blockDiagLeft_iff, not_forall]

private lemma map_ofReal_blockDiagLeft {ι J : Type*} [DecidableEq ι]
    (B : ι → Matrix J J ℝ) :
    (Matrix.blockDiagLeft B).map Complex.ofReal =
      Matrix.blockDiagLeft (fun i ↦ (B i).map Complex.ofReal) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> simp [Matrix.blockDiagLeft_apply, hi]

private lemma modalRealAlgEquiv_paraOptIterMatrix (Lhat : ℕ) {M : ℕ}
    {V : Matrix (Fin M) (Fin M) ℝ} (hV : IsUnit V)
    {Atilde A : Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℝ}
    {AtildeModal AModal : Fin M → Matrix (Fin Lhat ⊕ Fin Lhat) (Fin Lhat ⊕ Fin Lhat) ℝ}
    (hAtilde : modalRealAlgEquiv Lhat hV Atilde = Matrix.blockDiagLeft AtildeModal)
    (hA : modalRealAlgEquiv Lhat hV A = Matrix.blockDiagLeft AModal)
    (hUnitModal : ∀ m : Fin M, IsUnit (AtildeModal m)) :
    modalRealAlgEquiv Lhat hV (paraOptIterMatrix Atilde A) =
      Matrix.blockDiagLeft (fun m ↦ paraOptIterMatrix (AtildeModal m) (AModal m)) := by
  have hUnitAtilde : IsUnit Atilde := by
    rw [← isUnit_algEquiv_iff (modalRealAlgEquiv Lhat hV), hAtilde,
      Matrix.isUnit_blockDiagLeft_iff]
    exact hUnitModal
  have hdet : IsUnit Atilde.det := (Matrix.isUnit_iff_isUnit_det Atilde).mp hUnitAtilde
  have hinv : modalRealAlgEquiv Lhat hV Atilde⁻¹ = (Matrix.blockDiagLeft AtildeModal)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← hAtilde, ← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
  rw [paraOptIterMatrix_def, map_sub, map_one, map_mul, hinv, hA,
    Matrix.inv_blockDiagLeft hUnitModal, Matrix.blockDiagLeft_mul]
  ext ⟨m, s⟩ ⟨m', s'⟩
  by_cases hm : m = m'
  · subst hm
    by_cases hs : s = s' <;> simp [Matrix.blockDiagLeft_apply, paraOptIterMatrix_def, hs]
  · simp [Matrix.blockDiagLeft_apply, hm]

/-- Exact complex spectrum decomposition of the tracking ParaOpt iteration matrix `S` into its
`M` modal iteration matrices `S_{σ_m}` under Assumptions 3.1 and 3.2. -/
theorem spectrum_trackingIterMatrix_eq_iUnion (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde) :
    let S := paraOptIterMatrix (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde)
      (trackingSystemMatrix Lhat Φ Φ Ψ Ψ)
    spectrum ℂ (S.map Complex.ofReal) =
      ⋃ m : Fin M, spectrum ℂ ((trackingModalIterMatrix Lhat (φtilde m) (ψtilde m)
        (φ m) (ψ m)).map Complex.ofReal) := by
  rcases hsim with ⟨hV, _, hΦ, hΨ, hΦtilde, hΨtilde⟩
  intro S
  have hmod : modalRealAlgEquiv Lhat hV S =
      Matrix.blockDiagLeft (fun m ↦ trackingModalIterMatrix Lhat (φtilde m) (ψtilde m)
        (φ m) (ψ m)) :=
    modalRealAlgEquiv_paraOptIterMatrix Lhat hV
      (modalRealAlgEquiv_trackingSystemMatrix Lhat hV hΦtilde hΨtilde)
      (modalRealAlgEquiv_trackingSystemMatrix Lhat hV hΦ hΨ)
      (fun m ↦ isUnit_trackingModalMatrix Lhat (φtilde m) (ψtilde m))
  rw [← AlgEquiv.spectrum_eq (modalComplexAlgEquiv Lhat hV) (S.map Complex.ofReal),
    ← map_ofReal_modalRealAlgEquiv Lhat hV S, hmod, map_ofReal_blockDiagLeft,
    spectrum_blockDiagLeft_eq_iUnion]

/-- Equation (3.6) (`\label{eq:conv:setting:rhobound}`, tracking): `spectralRadius ℂ` of `S`
is the supremum over `m : Fin M` of the modal spectral radii. -/
theorem spectralRadius_trackingIterMatrix_eq_iSup (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde) :
    spectralRadius ℂ ((paraOptIterMatrix (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde)
      (trackingSystemMatrix Lhat Φ Φ Ψ Ψ)).map Complex.ofReal) =
      ⨆ m : Fin M, spectralRadius ℂ ((trackingModalIterMatrix Lhat (φtilde m) (ψtilde m)
        (φ m) (ψ m)).map Complex.ofReal) := by
  simp only [spectralRadius_eq_of_unital, spectrum_trackingIterMatrix_eq_iUnion Lhat hsim,
    Set.mem_iUnion, iSup_exists]
  rw [iSup_comm]

/-- Equation (3.6) (`\label{eq:conv:setting:rhobound}`, tracking, real form): when `[NeZero M]`,
`realSpectralRadius S = max_{m : Fin M} realSpectralRadius S_{σ_m}`. -/
theorem realSpectralRadius_trackingIterMatrix_eq_sup' (Lhat : ℕ) [NeZero Lhat] {M : ℕ} [NeZero M]
    {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde) :
    realSpectralRadius (paraOptIterMatrix
      (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde)
      (trackingSystemMatrix Lhat Φ Φ Ψ Ψ)) =
      Finset.univ.sup' Finset.univ_nonempty (fun m : Fin M ↦
        realSpectralRadius (trackingModalIterMatrix Lhat (φtilde m) (ψtilde m) (φ m) (ψ m))) := by
  let f : Fin M → ℝ := fun m ↦
    realSpectralRadius (trackingModalIterMatrix Lhat (φtilde m) (ψtilde m) (φ m) (ψ m))
  change _ = Finset.univ.sup' Finset.univ_nonempty f
  apply le_antisymm
  · rw [realSpectralRadius_le_iff (le_trans (realSpectralRadius_nonneg _)
        (Finset.le_sup' f (Finset.mem_univ (0 : Fin M))))]
    intro μ hμ
    rw [spectrum_trackingIterMatrix_eq_iUnion Lhat hsim, Set.mem_iUnion] at hμ
    rcases hμ with ⟨m, hm⟩
    exact (norm_le_realSpectralRadius_of_mem_spectrum hm).trans
      (Finset.le_sup' f (Finset.mem_univ m))
  · refine Finset.sup'_le Finset.univ_nonempty f fun m _ ↦ ?_
    rw [realSpectralRadius_le_iff (realSpectralRadius_nonneg _)]
    intro μ hm
    apply norm_le_realSpectralRadius_of_mem_spectrum
    rw [spectrum_trackingIterMatrix_eq_iUnion Lhat hsim, Set.mem_iUnion]
    exact ⟨m, hm⟩

/-- Exact complex spectrum decomposition of the terminal-cost ParaOpt iteration matrix `S` into its
`M` modal iteration matrices `S_{σ_m}` under Assumptions 3.1 and 3.2 and `∀ m, 0 ≤ ψ̃ m`. -/
theorem spectrum_terminalIterMatrix_eq_iUnion (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hψtilde : ∀ m : Fin M, 0 ≤ ψtilde m) :
    let S := paraOptIterMatrix (terminalSystemMatrix Lhat Φtilde Φtilde Ψtilde 0)
      (terminalSystemMatrix Lhat Φ Φ Ψ 0)
    spectrum ℂ (S.map Complex.ofReal) =
      ⋃ m : Fin M, spectrum ℂ ((terminalModalIterMatrix Lhat (φtilde m) (ψtilde m)
        (φ m) (ψ m)).map Complex.ofReal) := by
  rcases hsim with ⟨hV, _, hΦ, hΨ, hΦtilde, hΨtilde⟩
  intro S
  have hmod : modalRealAlgEquiv Lhat hV S =
      Matrix.blockDiagLeft (fun m ↦ terminalModalIterMatrix Lhat (φtilde m) (ψtilde m)
        (φ m) (ψ m)) :=
    modalRealAlgEquiv_paraOptIterMatrix Lhat hV
      (modalRealAlgEquiv_terminalSystemMatrix Lhat hV hΦtilde hΨtilde)
      (modalRealAlgEquiv_terminalSystemMatrix Lhat hV hΦ hΨ)
      (fun m ↦ isUnit_terminalModalMatrix Lhat (φtilde m) (hψtilde m))
  rw [← AlgEquiv.spectrum_eq (modalComplexAlgEquiv Lhat hV) (S.map Complex.ofReal),
    ← map_ofReal_modalRealAlgEquiv Lhat hV S, hmod, map_ofReal_blockDiagLeft,
    spectrum_blockDiagLeft_eq_iUnion]

/-- Equation (3.6) (`\label{eq:conv:setting:rhobound}`, terminal cost): `spectralRadius ℂ` of `S`
is the supremum over `m : Fin M` of the modal spectral radii. -/
theorem spectralRadius_terminalIterMatrix_eq_iSup (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hψtilde : ∀ m : Fin M, 0 ≤ ψtilde m) :
    spectralRadius ℂ ((paraOptIterMatrix (terminalSystemMatrix Lhat Φtilde Φtilde Ψtilde 0)
      (terminalSystemMatrix Lhat Φ Φ Ψ 0)).map Complex.ofReal) =
      ⨆ m : Fin M, spectralRadius ℂ ((terminalModalIterMatrix Lhat (φtilde m) (ψtilde m)
        (φ m) (ψ m)).map Complex.ofReal) := by
  simp only [spectralRadius_eq_of_unital, spectrum_terminalIterMatrix_eq_iUnion Lhat hsim hψtilde,
    Set.mem_iUnion, iSup_exists]
  rw [iSup_comm]

/-- Equation (3.6) (`\label{eq:conv:setting:rhobound}`, terminal cost, real form): when
`[NeZero M]`, `realSpectralRadius S = max_{m : Fin M} realSpectralRadius S_{σ_m}`. -/
theorem realSpectralRadius_terminalIterMatrix_eq_sup' (Lhat : ℕ) [NeZero Lhat] {M : ℕ} [NeZero M]
    {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hψtilde : ∀ m : Fin M, 0 ≤ ψtilde m) :
    realSpectralRadius (paraOptIterMatrix
      (terminalSystemMatrix Lhat Φtilde Φtilde Ψtilde 0)
      (terminalSystemMatrix Lhat Φ Φ Ψ 0)) =
      Finset.univ.sup' Finset.univ_nonempty (fun m : Fin M ↦
        realSpectralRadius (terminalModalIterMatrix Lhat (φtilde m) (ψtilde m) (φ m) (ψ m))) := by
  let f : Fin M → ℝ := fun m ↦
    realSpectralRadius (terminalModalIterMatrix Lhat (φtilde m) (ψtilde m) (φ m) (ψ m))
  change _ = Finset.univ.sup' Finset.univ_nonempty f
  apply le_antisymm
  · rw [realSpectralRadius_le_iff (le_trans (realSpectralRadius_nonneg _)
        (Finset.le_sup' f (Finset.mem_univ (0 : Fin M))))]
    intro μ hμ
    rw [spectrum_terminalIterMatrix_eq_iUnion Lhat hsim hψtilde, Set.mem_iUnion] at hμ
    rcases hμ with ⟨m, hm⟩
    exact (norm_le_realSpectralRadius_of_mem_spectrum hm).trans
      (Finset.le_sup' f (Finset.mem_univ m))
  · refine Finset.sup'_le Finset.univ_nonempty f fun m _ ↦ ?_
    rw [realSpectralRadius_le_iff (realSpectralRadius_nonneg _)]
    intro μ hm
    apply norm_le_realSpectralRadius_of_mem_spectrum
    rw [spectrum_terminalIterMatrix_eq_iUnion Lhat hsim hψtilde, Set.mem_iUnion]
    exact ⟨m, hm⟩

end Papers.arxiv_2304_09235
