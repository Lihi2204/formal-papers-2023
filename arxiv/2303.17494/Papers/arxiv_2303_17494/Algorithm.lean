module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v2), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2303_17494.Defs
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Interval

/-!
# Truncated Wavelet Simulation Algorithm, Gauge Invariance, and Parity Analysis

Section 6.1 (`\label{algosec}`, L1162–1188) of Etienne Granet, *"Wavelet representation of hardcore
bosons"*, `arXiv:2303.17494v2`, under standard Lean axioms: truncated sets `K_⊗^{(P)}` and
`K^{(P)}` (`Eqs. 1168, 1172`), QR unitary `truncPhiQR`, step matrix `truncStepMatrix` (`Eq. 1180`),
iteration `truncPsiIter` (`Eq. 1176`), gauge invariance (`L1184` comment (i)), and parity covariance
without QR vs QR parity breaking (`L1184–1185` comment (ii)).

## Source correspondence

In `main.tex` (`arXiv:2303.17494v2`): `Eqs. 1168, 1172`
(`truncWaveletFinset`, `truncRingMomentumFinset`), `Eq. 1176` (`truncPsiIter`), `Eq. 1180`
(`truncStepMatrix`, `truncStepMatrix_mem_unitaryGroup`), L1182 (`truncPhiQR`), L1184 comment (i)
(`diagCumulObs_truncPsiIter_mul_diagonal`, `truncBoxObservable_truncPsiIter_mul_diagonal`), and
L1184–1185 comment (ii) (`truncPsiIter_overlap_parity`, `truncStepMatrix_qr_breaks_parity`). -/
public section
noncomputable section
open Complex Matrix
open scoped ComplexOrder Matrix Real

namespace Papers.arxiv_2303_17494

/-! ### 1. Truncated Wavelet and Ring Momentum Sets (§6.1, Eqs. 1168 & 1172) -/

/-- Truncated wavelet index set `K_⊗^{(P)}` (`Eq. 1168`) for `n` boxes and `P = 2 * pHalf + 1`. -/
def truncWaveletFinset (n pHalf : ℕ) : Finset (WaveletMode n) :=
  ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc (-(pHalf : ℤ)) (pHalf : ℤ)).map
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun p₁ p₂ h ↦ by cases p₁; cases p₂; cases h; rfl⟩
@[simp, grind =] theorem mem_truncWaveletFinset_iff {n pHalf : ℕ} {w : WaveletMode n} :
    w ∈ truncWaveletFinset n pHalf ↔ -(pHalf : ℤ) ≤ w.freq ∧ w.freq ≤ (pHalf : ℤ) := by
  refine ⟨fun hw ↦ ?_, fun hfreq ↦ Finset.mem_map.mpr ⟨(w.box, w.freq),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr hfreq⟩, by cases w; rfl⟩⟩
  rcases Finset.mem_map.mp hw with ⟨⟨_, _⟩, hbm, rfl⟩
  exact Finset.mem_Icc.mp (Finset.mem_product.mp hbm).2
@[simp, grind =] theorem card_truncWaveletFinset (n pHalf : ℕ) :
    (truncWaveletFinset n pHalf).card = n * (2 * pHalf + 1) := by
  rw [truncWaveletFinset, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]; congr 1; omega
/-- Truncated integer index set `{-nHalf * P, ..., nHalf * P - 1}` for `K^{(P)}` (`Eq. 1172`). -/
def truncRingFinset (nHalf pHalf : ℕ) : Finset ℤ :=
  Finset.Ico (-((nHalf : ℤ) * (2 * (pHalf : ℤ) + 1))) ((nHalf : ℤ) * (2 * (pHalf : ℤ) + 1))
@[simp, grind =] theorem mem_truncRingFinset_iff {nHalf pHalf : ℕ} {m : ℤ} :
    m ∈ truncRingFinset nHalf pHalf ↔
      -((nHalf : ℤ) * (2 * (pHalf : ℤ) + 1)) ≤ m ∧ m < (nHalf : ℤ) * (2 * (pHalf : ℤ) + 1) :=
  Finset.mem_Ico
@[simp, grind =] theorem card_truncRingFinset (nHalf pHalf : ℕ) :
    (truncRingFinset nHalf pHalf).card = 2 * nHalf * (2 * pHalf + 1) := by
  rw [truncRingFinset, Int.card_Ico,
    show (nHalf : ℤ) * (2 * (pHalf : ℤ) + 1) - -((nHalf : ℤ) * (2 * (pHalf : ℤ) + 1)) =
      ((2 * nHalf * (2 * pHalf + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
/-- Truncated physical ring momentum set `K^{(P)} = {2π (m + 1/2) / L}` (`Eq. 1172`). -/
def truncRingMomentumFinset (L : ℝ) (nHalf pHalf : ℕ) : Finset ℝ :=
  (truncRingFinset nHalf pHalf).image (ringMomentum L)
@[simp, grind =] theorem mem_truncRingMomentumFinset_iff {L : ℝ} {nHalf pHalf : ℕ} {lam : ℝ} :
    lam ∈ truncRingMomentumFinset L nHalf pHalf ↔
      ∃ m ∈ truncRingFinset nHalf pHalf, ringMomentum L m = lam := Finset.mem_image
theorem card_truncRingMomentumFinset {L : ℝ} (hL : L ≠ 0) (nHalf pHalf : ℕ) :
    (truncRingMomentumFinset L nHalf pHalf).card = 2 * nHalf * (2 * pHalf + 1) := by
  rw [truncRingMomentumFinset, Finset.card_image_of_injective _ (ringMomentum_injective hL),
    card_truncRingFinset]
/-- Finite subtype of truncated wavelet modes `ᾱ ∈ K_⊗^{(P)}`. -/
abbrev TruncWaveletIdx (n pHalf : ℕ) : Type := {w : WaveletMode n // w ∈ truncWaveletFinset n pHalf}
/-- Finite subtype of truncated ring momentum indices `m` for `λ_m ∈ K^{(P)}`. -/
abbrev TruncRingIdx (nHalf pHalf : ℕ) : Type := {m : ℤ // m ∈ truncRingFinset nHalf pHalf}
/-- `(n P) × (n P)` complex matrix indexed by `K^{(P)} × K_⊗^{(P)}`. -/
abbrev TruncOverlapMat (nHalf pHalf : ℕ) : Type :=
  Matrix (TruncRingIdx nHalf pHalf) (TruncWaveletIdx (2 * nHalf) pHalf) ℂ
/-- `(n P) × (n P)` complex operator matrix on `K_⊗^{(P)}`. -/
abbrev TruncWaveletMatrix (nHalf pHalf : ℕ) : Type :=
  Matrix (TruncWaveletIdx (2 * nHalf) pHalf) (TruncWaveletIdx (2 * nHalf) pHalf) ℂ
theorem card_truncWaveletIdx (n pHalf : ℕ) :
    Fintype.card (TruncWaveletIdx n pHalf) = n * (2 * pHalf + 1) :=
  (Fintype.card_coe _).trans (card_truncWaveletFinset n pHalf)
theorem card_truncRingIdx (nHalf pHalf : ℕ) :
    Fintype.card (TruncRingIdx nHalf pHalf) = 2 * nHalf * (2 * pHalf + 1) :=
  (Fintype.card_coe _).trans (card_truncRingFinset nHalf pHalf)
theorem card_truncRingIdx_eq_card_truncWaveletIdx (nHalf pHalf : ℕ) :
    Fintype.card (TruncRingIdx nHalf pHalf) = Fintype.card (TruncWaveletIdx (2 * nHalf) pHalf) := by
  rw [card_truncRingIdx, card_truncWaveletIdx]
/-- Truncated `(n P) × (n P)` overlap matrix `(φ(λ, ᾱ))` (`L1182`). -/
def truncOverlapMatrix (L : ℝ) (nHalf pHalf : ℕ) : TruncOverlapMat nHalf pHalf :=
  Matrix.of fun m w ↦ overlapKernel L (ringMomentum L m.1) w.1
@[simp, grind =] theorem truncOverlapMatrix_apply (L : ℝ) (nHalf pHalf : ℕ)
    (m : TruncRingIdx nHalf pHalf) (w : TruncWaveletIdx (2 * nHalf) pHalf) :
    truncOverlapMatrix L nHalf pHalf m w = overlapKernel L (ringMomentum L m.1) w.1 := by rfl

/-! ### 2. QR Unitary Orthogonalization and Iterative Time Evolution (§6.1, Eqs. 1176 & 1180) -/

@[instance_reducible]
private def fintypeLocallyFiniteOrderBot {ι : Type*} [Fintype ι] [LinearOrder ι] :
    LocallyFiniteOrderBot ι :=
  { finsetIio := fun a ↦ Finset.univ.filter (· < a), finset_mem_Iio := by simp
    finsetIic := fun a ↦ Finset.univ.filter (· ≤ a), finset_mem_Iic := by simp }
private def matrixColEuclid {R C : Type*} (A : Matrix R C ℂ) (j : C) : EuclideanSpace ℂ R :=
  WithLp.toLp 2 (fun i ↦ A i j)
private def qrOrthonormalBasis {R C : Type*} [Fintype R] [Fintype C] [LinearOrder C]
    (hcard : Fintype.card R = Fintype.card C) (A : Matrix R C ℂ) :
    OrthonormalBasis C ℂ (EuclideanSpace ℂ R) :=
  let _ : LocallyFiniteOrderBot C := fintypeLocallyFiniteOrderBot
  InnerProductSpace.gramSchmidtOrthonormalBasis (by rw [finrank_euclideanSpace, hcard])
    (matrixColEuclid A)
private def qrRectUnitary {R C : Type*} [Fintype R] [Fintype C] [LinearOrder C]
    (hcard : Fintype.card R = Fintype.card C) (A : Matrix R C ℂ) : Matrix R C ℂ :=
  Matrix.of fun i j ↦ (qrOrthonormalBasis hcard A j).ofLp i
private def qrRectUpper {R C : Type*} [Fintype R] [Fintype C] [LinearOrder C]
    (hcard : Fintype.card R = Fintype.card C) (A : Matrix R C ℂ) : Matrix C C ℂ :=
  (qrOrthonormalBasis hcard A).toBasis.toMatrix (matrixColEuclid A)
private theorem qrRectUpper_isUpperTriangular {R C : Type*} [Fintype R] [Fintype C] [LinearOrder C]
    (hcard : Fintype.card R = Fintype.card C) (A : Matrix R C ℂ) :
    (qrRectUpper hcard A).IsUpperTriangular :=
  let _ : LocallyFiniteOrderBot C := fintypeLocallyFiniteOrderBot
  InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular
    (by rw [finrank_euclideanSpace, hcard]) (matrixColEuclid A)
private theorem qrRectUnitary_mul_qrRectUpper {R C : Type*} [Fintype R] [Fintype C] [LinearOrder C]
    (hcard : Fintype.card R = Fintype.card C) (A : Matrix R C ℂ) :
    qrRectUnitary hcard A * qrRectUpper hcard A = A := by
  classical ext i j; simp only [Matrix.mul_apply, qrRectUnitary, qrRectUpper, Matrix.of_apply,
    Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  have hi := congrFun (congrArg WithLp.ofLp
    ((qrOrthonormalBasis hcard A).sum_repr (matrixColEuclid A j))) i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hi
  exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hi
private theorem qrRectUnitary_conjTranspose_mul_self {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq C] [LinearOrder C] (hcard : Fintype.card R = Fintype.card C) (A : Matrix R C ℂ) :
    (qrRectUnitary hcard A)ᴴ * qrRectUnitary hcard A = 1 := by
  ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qrRectUnitary,
    Matrix.of_apply, Matrix.one_apply]
  have horth := (orthonormal_iff_ite.mp (qrOrthonormalBasis hcard A).orthonormal) j₁ j₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth; simpa [mul_comm] using horth
private theorem qrRectUnitary_mul_conjTranspose_self {R C : Type*} [Fintype R] [DecidableEq R]
    [Fintype C] [LinearOrder C] (hcard : Fintype.card R = Fintype.card C) (A : Matrix R C ℂ) :
    qrRectUnitary hcard A * (qrRectUnitary hcard A)ᴴ = 1 := by
  classical let e : R ≃ C := Fintype.equivOfCardEq hcard
  let Qs : Matrix C C ℂ := (qrRectUnitary hcard A).submatrix e.symm id
  have hQs_left : Qsᴴ * Qs = 1 := by
    ext j₁ j₂; have hcol := congrFun (congrFun (qrRectUnitary_conjTranspose_mul_self hcard A) j₁) j₂
    simp only [Qs, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
      at hcol ⊢; rwa [← e.symm.sum_comp (fun i ↦ star (qrRectUnitary hcard A i j₁) *
        qrRectUnitary hcard A i j₂)] at hcol
  have hQs_right : Qs * Qsᴴ = 1 := mul_eq_one_comm.mp hQs_left
  ext i₁ i₂; simpa [Qs, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
    congrFun (congrFun hQs_right (e i₁)) (e i₂)
/-- Square Gram–Schmidt unitary factor `Q ∈ Matrix.unitaryGroup ι ℂ` of `A : Matrix ι ι ℂ`. -/
def qrUnitary {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  qrRectUnitary rfl A
/-- Square Gram–Schmidt upper-triangular factor `R` of `A : Matrix ι ι ℂ`. -/
def qrUpper {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  qrRectUpper rfl A
theorem qrUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℂ) :
    qrUnitary A ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact qrRectUnitary_mul_conjTranspose_self rfl A
theorem qrUpper_isUpperTriangular {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℂ) :
    (qrUpper A).IsUpperTriangular := qrRectUpper_isUpperTriangular rfl A
theorem qrUnitary_mul_qrUpper {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℂ) :
    qrUnitary A * qrUpper A = A := qrRectUnitary_mul_qrRectUpper rfl A
/-- Truncated QR unitary matrix `φ^{(P)}` of `truncOverlapMatrix L nHalf pHalf` (`L1182`). -/
def truncPhiQR (L : ℝ) (nHalf pHalf : ℕ) : TruncOverlapMat nHalf pHalf :=
  qrRectUnitary (card_truncRingIdx_eq_card_truncWaveletIdx nHalf pHalf)
    (truncOverlapMatrix L nHalf pHalf)
/-- Upper-triangular factor `R^{(P)}` in `truncOverlapMatrix = truncPhiQR * truncOverlapUpper`. -/
def truncOverlapUpper (L : ℝ) (nHalf pHalf : ℕ) : TruncWaveletMatrix nHalf pHalf :=
  qrRectUpper (card_truncRingIdx_eq_card_truncWaveletIdx nHalf pHalf)
    (truncOverlapMatrix L nHalf pHalf)
theorem truncPhiQR_mul_truncOverlapUpper (L : ℝ) (nHalf pHalf : ℕ) :
    truncPhiQR L nHalf pHalf * truncOverlapUpper L nHalf pHalf =
      truncOverlapMatrix L nHalf pHalf := qrRectUnitary_mul_qrRectUpper _ _
theorem truncOverlapUpper_isUpperTriangular (L : ℝ) (nHalf pHalf : ℕ) :
    (truncOverlapUpper L nHalf pHalf).IsUpperTriangular := qrRectUpper_isUpperTriangular _ _
@[simp] theorem truncPhiQR_conjTranspose_mul_self (L : ℝ) (nHalf pHalf : ℕ) :
    (truncPhiQR L nHalf pHalf)ᴴ * truncPhiQR L nHalf pHalf = 1 :=
  qrRectUnitary_conjTranspose_mul_self _ _
@[simp] theorem truncPhiQR_mul_conjTranspose_self (L : ℝ) (nHalf pHalf : ℕ) :
    truncPhiQR L nHalf pHalf * (truncPhiQR L nHalf pHalf)ᴴ = 1 :=
  qrRectUnitary_mul_conjTranspose_self _ _
/-- Truncated single-step evolution matrix `U(ᾱ, β̄)` (`Eq. 1180`). -/
def truncStepMatrix (L dt : ℝ) {nHalf pHalf : ℕ} (v : Fin (2 * nHalf) → ℝ)
    (Q : TruncOverlapMat nHalf pHalf) : TruncWaveletMatrix nHalf pHalf :=
  Matrix.of fun u w ↦ ∑ m : TruncRingIdx nHalf pHalf,
    star (Q m u) * Q m w * Complex.exp (-Complex.I * dt * (ringMomentum L m.1 : ℂ) ^ 2) *
      Complex.exp (-Complex.I * dt * (v w.1.box : ℂ))
@[simp, grind =] theorem truncStepMatrix_apply (L dt : ℝ) {nHalf pHalf : ℕ}
    (v : Fin (2 * nHalf) → ℝ) (Q : TruncOverlapMat nHalf pHalf)
    (u w : TruncWaveletIdx (2 * nHalf) pHalf) :
    truncStepMatrix L dt v Q u w = ∑ m : TruncRingIdx nHalf pHalf,
      star (Q m u) * Q m w * Complex.exp (-Complex.I * dt * (ringMomentum L m.1 : ℂ) ^ 2) *
        Complex.exp (-Complex.I * dt * (v w.1.box : ℂ)) := by rfl
theorem truncStepMatrix_eq_mul (L dt : ℝ) {nHalf pHalf : ℕ} (v : Fin (2 * nHalf) → ℝ)
    (Q : TruncOverlapMat nHalf pHalf) : truncStepMatrix L dt v Q =
      Qᴴ * Matrix.diagonal (fun m ↦ Complex.exp (-Complex.I * dt * (ringMomentum L m.1 : ℂ) ^ 2)) *
        Q * Matrix.diagonal (fun w ↦ Complex.exp (-Complex.I * dt * (v w.1.box : ℂ))) := by
  ext u w; simp only [truncStepMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma star_cexp_mul_cexp_eq_one {z w : ℂ} (hzw : star z + w = 0) :
    star (Complex.exp z) * Complex.exp w = 1 := by
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add,
    show (starRingEnd ℂ) z + w = 0 from hzw, Complex.exp_zero]
private lemma diagonal_conjTranspose_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℂ} (hd : ∀ i, star (d i) * d i = 1) :
    (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact hd i
/-- Unitarity of `truncStepMatrix L dt v Q` (`Eq. 1180`) whenever `Q` is two-sided unitary. -/
theorem truncStepMatrix_mem_unitaryGroup_of_unitary (L dt : ℝ) {nHalf pHalf : ℕ}
    (v : Fin (2 * nHalf) → ℝ) {Q : TruncOverlapMat nHalf pHalf}
    (hQ₁ : Qᴴ * Q = 1) (hQ₂ : Q * Qᴴ = 1) :
    truncStepMatrix L dt v Q ∈ Matrix.unitaryGroup (TruncWaveletIdx (2 * nHalf) pHalf) ℂ := by
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  set Dk := Matrix.diagonal fun m : TruncRingIdx nHalf pHalf ↦
    Complex.exp (-Complex.I * dt * (ringMomentum L m.1 : ℂ) ^ 2)
  set Dv : TruncWaveletMatrix nHalf pHalf :=
    Matrix.diagonal fun w ↦ Complex.exp (-Complex.I * dt * (v w.1.box : ℂ))
  have hDk : Dkᴴ * Dk = 1 := diagonal_conjTranspose_mul_eq_one fun _ ↦
    star_cexp_mul_cexp_eq_one (by simp)
  have hDv : Dvᴴ * Dv = 1 := diagonal_conjTranspose_mul_eq_one fun _ ↦
    star_cexp_mul_cexp_eq_one (by simp)
  have hleft : (truncStepMatrix L dt v Q)ᴴ * truncStepMatrix L dt v Q = 1 := by
    rw [truncStepMatrix_eq_mul]; change (Qᴴ * Dk * Q * Dv)ᴴ * (Qᴴ * Dk * Q * Dv) = 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᴴ, hQ₂, Matrix.one_mul, ← Matrix.mul_assoc Dkᴴ Dk, hDk,
      Matrix.one_mul, ← Matrix.mul_assoc Qᴴ Q, hQ₁, Matrix.one_mul, hDv]
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩
theorem truncStepMatrix_mem_unitaryGroup (L dt : ℝ) (nHalf pHalf : ℕ) (v : Fin (2 * nHalf) → ℝ) :
    truncStepMatrix L dt v (truncPhiQR L nHalf pHalf) ∈
      Matrix.unitaryGroup (TruncWaveletIdx (2 * nHalf) pHalf) ℂ :=
  truncStepMatrix_mem_unitaryGroup_of_unitary L dt v
    (truncPhiQR_conjTranspose_mul_self _ _ _) (truncPhiQR_mul_conjTranspose_self _ _ _)
/-- Iterative `k`-step truncated wavelet state matrix `ψ_{k δt}` (`Eq. 1176`). -/
def truncPsiIter (L dt : ℝ) {nHalf pHalf : ℕ} (v : ℕ → Fin (2 * nHalf) → ℝ)
    (Q : TruncOverlapMat nHalf pHalf) : ℕ → TruncWaveletMatrix nHalf pHalf
  | 0 => 1
  | k + 1 => truncStepMatrix L dt (v k) Q * truncPsiIter L dt v Q k
@[simp, grind =] theorem truncPsiIter_zero (L dt : ℝ) {nHalf pHalf : ℕ}
    (v : ℕ → Fin (2 * nHalf) → ℝ) (Q : TruncOverlapMat nHalf pHalf) :
    truncPsiIter L dt v Q 0 = 1 := by rfl
@[simp, grind =] theorem truncPsiIter_succ (L dt : ℝ) {nHalf pHalf : ℕ}
    (v : ℕ → Fin (2 * nHalf) → ℝ) (Q : TruncOverlapMat nHalf pHalf) (k : ℕ) :
    truncPsiIter L dt v Q (k + 1) = truncStepMatrix L dt (v k) Q * truncPsiIter L dt v Q k := by rfl
theorem truncPsiIter_succ_apply (L dt : ℝ) {nHalf pHalf : ℕ} (v : ℕ → Fin (2 * nHalf) → ℝ)
    (Q : TruncOverlapMat nHalf pHalf) (k : ℕ) (u w : TruncWaveletIdx (2 * nHalf) pHalf) :
    truncPsiIter L dt v Q (k + 1) u w = ∑ γ : TruncWaveletIdx (2 * nHalf) pHalf,
      truncStepMatrix L dt (v k) Q u γ * truncPsiIter L dt v Q k γ w := by
  rw [truncPsiIter_succ, Matrix.mul_apply]
theorem truncPsiIter_mem_unitaryGroup_of_unitary (L dt : ℝ) {nHalf pHalf : ℕ}
    (v : ℕ → Fin (2 * nHalf) → ℝ) {Q : TruncOverlapMat nHalf pHalf}
    (hQ₁ : Qᴴ * Q = 1) (hQ₂ : Q * Qᴴ = 1) (k : ℕ) :
    truncPsiIter L dt v Q k ∈ Matrix.unitaryGroup (TruncWaveletIdx (2 * nHalf) pHalf) ℂ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ _ ih =>
    exact Submonoid.mul_mem _ (truncStepMatrix_mem_unitaryGroup_of_unitary L dt _ hQ₁ hQ₂) ih
theorem truncPsiIter_mem_unitaryGroup (L dt : ℝ) (nHalf pHalf : ℕ)
    (v : ℕ → Fin (2 * nHalf) → ℝ) (k : ℕ) : truncPsiIter L dt v (truncPhiQR L nHalf pHalf) k ∈
      Matrix.unitaryGroup (TruncWaveletIdx (2 * nHalf) pHalf) ℂ :=
  truncPsiIter_mem_unitaryGroup_of_unitary L dt v
    (truncPhiQR_conjTranspose_mul_self _ _ _) (truncPhiQR_mul_conjTranspose_self _ _ _) k

/-! ### 3. QR Phase Ambiguity and Gauge Invariance of Observables (§6.1, L1184 Comment (i)) -/

private lemma unitary_isUpperTriangular_eq_diagonal {ι : Type*} [Fintype ι] [LinearOrder ι]
    {D : Matrix ι ι ℂ} (hU : D ∈ Matrix.unitaryGroup ι ℂ) (hT : D.IsUpperTriangular) :
    ∃ d : ι → ℂ, (∀ i, ‖d i‖ = 1) ∧ D = Matrix.diagonal d := by
  have hU' := Unitary.mem_iff.mp hU; rw [star_eq_conjTranspose] at hU'
  let _ : Invertible D := ⟨Dᴴ, hU'.1, hU'.2⟩; have hinv_upper : (Dᴴ).IsUpperTriangular :=
    inv_eq_left_inv hU'.1 ▸ Matrix.blockTriangular_inv_of_blockTriangular hT
  have hdiag : D = Matrix.diagonal (fun i ↦ D i i) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij]; rcases lt_or_gt_of_ne hij with hlt | hgt
      · simpa [Matrix.conjTranspose_apply] using congrArg star (hinv_upper hlt)
      · exact hT hgt
  refine ⟨fun i ↦ D i i, fun i ↦ ?_, hdiag⟩; have hd_mem : (fun i ↦ D i i) ∈ unitary (ι → ℂ) := by
    rw [← Matrix.diagonal_mem_unitary, ← hdiag]; exact hU
  have hi := congrArg norm (congrFun (Unitary.mem_iff.mp hd_mem).1 i)
  simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, norm_mul, norm_star, norm_one] at hi
  nlinarith [norm_nonneg (D i i)]
private theorem qrRect_unitary_unique_up_to_diagonal {R C : Type*} [Fintype R] [DecidableEq R]
    [Fintype C] [inst : DecidableEq C] [LinearOrder C]
    {A Q₁ Q₂ : Matrix R C ℂ} {R₁ R₂ : Matrix C C ℂ} (hli : LinearIndependent ℂ A.col)
    (hQ₁l : Q₁ᴴ * Q₁ = 1) (hQ₁r : Q₁ * Q₁ᴴ = 1) (hQ₂l : Q₂ᴴ * Q₂ = 1)
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hQR₁ : Q₁ * R₁ = A) (hQR₂ : Q₂ * R₂ = A) : ∃ d : C → ℂ, (∀ j, ‖d j‖ = 1) ∧
      Q₂ = Q₁ * Matrix.diagonal d ∧ R₂ = (Matrix.diagonal d)ᴴ * R₁ := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have hinj : Function.Injective R₂.mulVec := fun v₁ v₂ hv ↦ by
    have hAv : A.mulVec (v₁ - v₂) = 0 := by
      rw [← hQR₂, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hv, sub_self, Matrix.mulVec_zero]
    have hsum : ∑ j : C, (v₁ - v₂) j • A.col j = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using congrFun hAv i
    ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (v₁ - v₂) hsum j)
  rcases (Matrix.mulVec_injective_iff_isUnit.mp hinj).nonempty_invertible with ⟨_⟩
  set D : Matrix C C ℂ := Q₁ᴴ * Q₂; have hD_left : Dᴴ * D = 1 := by
    simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q₁ Q₁ᴴ, hQ₁r, Matrix.one_mul, hQ₂l]
  have hD_unit : D ∈ Matrix.unitaryGroup C ℂ := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]; exact ⟨hD_left, mul_eq_one_comm.mp hD_left⟩
  have hDR₂ : D * R₂ = R₁ := by
    rw [Matrix.mul_assoc, hQR₂, ← hQR₁, ← Matrix.mul_assoc, hQ₁l, Matrix.one_mul]
  have hD_upper : D.IsUpperTriangular :=
    (show D = R₁ * R₂⁻¹ by rw [← hDR₂, Matrix.mul_inv_cancel_right_of_invertible]) ▸
      hR₁.mul (Matrix.blockTriangular_inv_of_blockTriangular hR₂)
  rcases unitary_isUpperTriangular_eq_diagonal hD_unit hD_upper with ⟨d, hd, hDd⟩
  have hDU : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := hDd ▸ hD_left
  refine ⟨d, hd, by rw [← Matrix.one_mul Q₂, ← hQ₁r, Matrix.mul_assoc, ← hDd], ?_⟩
  rw [← Matrix.one_mul R₂, ← hDU, Matrix.mul_assoc, ← hDd, hDR₂]
/-- Comment (i) (`L1184`): nonsingular QR unitary factor is unique up to `Matrix.diagonal d`. -/
theorem qr_unitary_unique_up_to_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A Q₁ Q₂ R₁ R₂ : Matrix ι ι ℂ} (hA : IsUnit A.det)
    (hQ₁ : Q₁ ∈ Matrix.unitaryGroup ι ℂ) (hQ₂ : Q₂ ∈ Matrix.unitaryGroup ι ℂ)
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hQR₁ : Q₁ * R₁ = A) (hQR₂ : Q₂ * R₂ = A) : ∃ d : ι → ℂ, (∀ i, ‖d i‖ = 1) ∧
      Q₂ = Q₁ * Matrix.diagonal d ∧ R₂ = (Matrix.diagonal d)ᴴ * R₁ := by
  have hU₁ := Unitary.mem_iff.mp hQ₁; have hU₂ := Unitary.mem_iff.mp hQ₂
  rw [star_eq_conjTranspose] at hU₁ hU₂; exact qrRect_unitary_unique_up_to_diagonal
    (Matrix.linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hA))
    hU₁.1 hU₁.2 hU₂.1 hR₁ hR₂ hQR₁ hQR₂
/-- Specialization of QR uniqueness to `truncOverlapMatrix` and `truncPhiQR` (`L1184`). -/
theorem truncPhiQR_unique_up_to_diagonal (L : ℝ) {nHalf pHalf : ℕ}
    (hli : LinearIndependent ℂ (truncOverlapMatrix L nHalf pHalf).col)
    {Q : TruncOverlapMat nHalf pHalf} {R : TruncWaveletMatrix nHalf pHalf}
    (hQl : Qᴴ * Q = 1) (hR : R.IsUpperTriangular)
    (hQR : Q * R = truncOverlapMatrix L nHalf pHalf) :
    ∃ d : TruncWaveletIdx (2 * nHalf) pHalf → ℂ, (∀ u, ‖d u‖ = 1) ∧
      Q = truncPhiQR L nHalf pHalf * Matrix.diagonal d ∧
        R = (Matrix.diagonal d)ᴴ * truncOverlapUpper L nHalf pHalf :=
  qrRect_unitary_unique_up_to_diagonal hli (truncPhiQR_conjTranspose_mul_self _ _ _)
    (truncPhiQR_mul_conjTranspose_self _ _ _) hQl (truncOverlapUpper_isUpperTriangular _ _ _) hR
    (truncPhiQR_mul_truncOverlapUpper _ _ _) hQR
private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [RCLike.star_def, mul_comm, Complex.mul_conj', hz]; norm_num
/-- Right-multiplying `Q` by `Matrix.diagonal d` conjugates `truncStepMatrix` (`L1184`). -/
theorem truncStepMatrix_mul_diagonal (L dt : ℝ) {nHalf pHalf : ℕ} (v : Fin (2 * nHalf) → ℝ)
    (Q : TruncOverlapMat nHalf pHalf) (d : TruncWaveletIdx (2 * nHalf) pHalf → ℂ) :
    truncStepMatrix L dt v (Q * Matrix.diagonal d) =
      (Matrix.diagonal d)ᴴ * truncStepMatrix L dt v Q * Matrix.diagonal d := by
  ext u w; simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Pi.star_apply, truncStepMatrix_apply, Finset.mul_sum, Finset.sum_mul, star_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Right-multiplying `Q` by a unit-modulus diagonal matrix conjugates `truncPsiIter` (`L1184`). -/
theorem truncPsiIter_mul_diagonal (L dt : ℝ) {nHalf pHalf : ℕ} (v : ℕ → Fin (2 * nHalf) → ℝ)
    (Q : TruncOverlapMat nHalf pHalf) {d : TruncWaveletIdx (2 * nHalf) pHalf → ℂ}
    (hd : ∀ u, ‖d u‖ = 1) (k : ℕ) : truncPsiIter L dt v (Q * Matrix.diagonal d) k =
      (Matrix.diagonal d)ᴴ * truncPsiIter L dt v Q k * Matrix.diagonal d := by
  have hD_left : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 :=
    diagonal_conjTranspose_mul_eq_one fun u ↦ star_mul_self_of_norm_eq_one (hd u)
  have hD_right : Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1 := mul_eq_one_comm.mp hD_left
  induction k with
  | zero => simp only [truncPsiIter_zero, mul_one, hD_left]
  | succ k ih =>
    rw [truncPsiIter_succ, truncPsiIter_succ, truncStepMatrix_mul_diagonal, ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal d) (Matrix.diagonal d)ᴴ, hD_right, one_mul]
/-- Diagonal `M`-body cumulative correlation observable `⟨x̄| ρ_b^{cumul} |x̄⟩` (`Eq. 682`). -/
def diagCumulObs {idx : Type*} {N M : ℕ} (ψ : Matrix idx idx ℂ)
    (α : Fin N → idx) (x : Fin M → idx) : ℂ := ∑ q : Fin M → Fin N,
  (Matrix.of fun i j : Fin M ↦ ψ (x i) (α (q i)) * star (ψ (x i) (α (q j)))).det
/-- Conjugating `ψ` by a unit-modulus diagonal matrix leaves `diagCumulObs` invariant (`L1184`). -/
theorem diagCumulObs_conj_diagonal {idx : Type*} [Fintype idx] [DecidableEq idx] {N M : ℕ}
    (ψ : Matrix idx idx ℂ) (α : Fin N → idx) (x : Fin M → idx)
    {d : idx → ℂ} (hd : ∀ u, ‖d u‖ = 1) :
    diagCumulObs ((Matrix.diagonal d)ᴴ * ψ * Matrix.diagonal d) α x = diagCumulObs ψ α x := by
  unfold diagCumulObs; refine Finset.sum_congr rfl fun q _ ↦ ?_
  set B := Matrix.of fun i j : Fin M ↦ ψ (x i) (α (q i)) * star (ψ (x i) (α (q j)))
  set Δ : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal fun i ↦ d (α (q i))
  have hentry : (Matrix.of fun i j : Fin M ↦
      ((Matrix.diagonal d)ᴴ * ψ * Matrix.diagonal d) (x i) (α (q i)) *
        star (((Matrix.diagonal d)ᴴ * ψ * Matrix.diagonal d) (x i) (α (q j)))) = Δ * B * Δᴴ := by
    ext i j; simp only [Δ, B, Matrix.of_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, star_mul, star_star]
    linear_combination (d (α (q i)) * (ψ (x i) (α (q i)) * star (ψ (x i) (α (q j)))) *
      star (d (α (q j)))) * star_mul_self_of_norm_eq_one (hd (x i))
  have hΔ : Δ * Δᴴ = 1 := mul_eq_one_comm.mp
    (diagonal_conjTranspose_mul_eq_one fun i ↦ star_mul_self_of_norm_eq_one (hd (α (q i))))
  rw [hentry, det_mul, det_mul, mul_right_comm, ← det_mul, hΔ, det_one, one_mul]
theorem diagCumulObs_truncPsiIter_mul_diagonal (L dt : ℝ) {nHalf pHalf N M : ℕ}
    (v : ℕ → Fin (2 * nHalf) → ℝ) (Q : TruncOverlapMat nHalf pHalf)
    (α : Fin N → TruncWaveletIdx (2 * nHalf) pHalf) (x : Fin M → TruncWaveletIdx (2 * nHalf) pHalf)
    {d : TruncWaveletIdx (2 * nHalf) pHalf → ℂ} (hd : ∀ u, ‖d u‖ = 1) (k : ℕ) :
    diagCumulObs (truncPsiIter L dt v (Q * Matrix.diagonal d) k) α x =
      diagCumulObs (truncPsiIter L dt v Q k) α x := by
  rw [truncPsiIter_mul_diagonal L dt v Q hd k]; exact diagCumulObs_conj_diagonal _ α x hd
/-- Single-mode occupation expectation `∑_{r=1}^N ‖ψ(x, α_r)‖^2`. -/
def truncModeOccupation {idx : Type*} {N : ℕ} (ψ : Matrix idx idx ℂ) (α : Fin N → idx) (x : idx) :
    ℝ := ∑ r : Fin N, ‖ψ x (α r)‖ ^ 2
theorem diagCumulObs_fin_one {idx : Type*} {N : ℕ} (ψ : Matrix idx idx ℂ)
    (α : Fin N → idx) (x : idx) :
    diagCumulObs ψ α (fun _ : Fin 1 ↦ x) = (truncModeOccupation ψ α x : ℂ) := by
  unfold diagCumulObs truncModeOccupation
  rw [Complex.ofReal_sum, ← (Equiv.funUnique (Fin 1) (Fin N)).sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.star_def, Complex.mul_conj']
/-- Expectation value `⟨O_b(w)⟩` (`Eq. 622`) of a local box observable on `K_⊗^{(P)}`. -/
def truncBoxObservable {nHalf pHalf N : ℕ} (ψ : TruncWaveletMatrix nHalf pHalf)
    (α : Fin N → TruncWaveletIdx (2 * nHalf) pHalf) (b : Fin (2 * nHalf)) (w : ℤ → ℂ) : ℂ :=
  ∑ x : TruncWaveletIdx (2 * nHalf) pHalf,
    if x.1.box = b then w x.1.freq * (truncModeOccupation ψ α x : ℂ) else 0
theorem truncModeOccupation_truncPsiIter_mul_diagonal (L dt : ℝ) {nHalf pHalf N : ℕ}
    (v : ℕ → Fin (2 * nHalf) → ℝ) (Q : TruncOverlapMat nHalf pHalf)
    (α : Fin N → TruncWaveletIdx (2 * nHalf) pHalf) (x : TruncWaveletIdx (2 * nHalf) pHalf)
    {d : TruncWaveletIdx (2 * nHalf) pHalf → ℂ} (hd : ∀ u, ‖d u‖ = 1) (k : ℕ) :
    truncModeOccupation (truncPsiIter L dt v (Q * Matrix.diagonal d) k) α x =
      truncModeOccupation (truncPsiIter L dt v Q k) α x := by
  apply Complex.ofReal_injective; rw [← diagCumulObs_fin_one, ← diagCumulObs_fin_one]
  exact diagCumulObs_truncPsiIter_mul_diagonal L dt v Q α (fun _ ↦ x) hd k
theorem truncBoxObservable_truncPsiIter_mul_diagonal (L dt : ℝ) {nHalf pHalf N : ℕ}
    (v : ℕ → Fin (2 * nHalf) → ℝ) (Q : TruncOverlapMat nHalf pHalf)
    (α : Fin N → TruncWaveletIdx (2 * nHalf) pHalf) (b : Fin (2 * nHalf)) (w : ℤ → ℂ)
    {d : TruncWaveletIdx (2 * nHalf) pHalf → ℂ} (hd : ∀ u, ‖d u‖ = 1) (k : ℕ) :
    truncBoxObservable (truncPsiIter L dt v (Q * Matrix.diagonal d) k) α b w =
      truncBoxObservable (truncPsiIter L dt v Q k) α b w := Finset.sum_congr rfl fun x _ ↦ by
  rw [truncModeOccupation_truncPsiIter_mul_diagonal L dt v Q α x hd k]

/-! ### 4. Parity Symmetry Without QR vs Parity Breaking Under QR (§6.1, L1184–1185 Comment (ii)) -/

/-- Box-reversal (`Fin.rev`) and momentum-reversal (`-freq`) parity involution on `WaveletMode`. -/
def waveletParity {n : ℕ} (w : WaveletMode n) : WaveletMode n := ⟨Fin.rev w.box, -w.freq⟩
@[simp, grind =] theorem waveletParity_box {n : ℕ} (w : WaveletMode n) :
    (waveletParity w).box = Fin.rev w.box := by rfl
@[simp, grind =] theorem waveletParity_freq {n : ℕ} (w : WaveletMode n) :
    (waveletParity w).freq = -w.freq := by rfl
@[simp] theorem waveletParity_waveletParity {n : ℕ} (w : WaveletMode n) :
    waveletParity (waveletParity w) = w := by cases w; simp [waveletParity]
theorem boxIndex_waveletParity_add {n : ℕ} (w : WaveletMode n) :
    boxIndex (waveletParity w) + boxIndex w = n + 1 := by
  simp only [boxIndex_apply, waveletParity_box, Fin.val_rev]; have := w.box.isLt; omega
theorem modeMomentum_waveletParity (L : ℝ) {n : ℕ} (w : WaveletMode n) :
    modeMomentum L (waveletParity w) = -modeMomentum L w := by
  simp only [modeMomentum_apply, waveletParity_freq, boxMomentum_apply, Int.cast_neg]; ring
theorem waveletParity_mem_truncWaveletFinset {n pHalf : ℕ} {w : WaveletMode n}
    (hw : w ∈ truncWaveletFinset n pHalf) : waveletParity w ∈ truncWaveletFinset n pHalf := by
  rw [mem_truncWaveletFinset_iff] at hw ⊢; simp only [waveletParity_freq]; omega
/-- Restricted parity involution equivalence on `TruncWaveletIdx n pHalf` (`K_⊗^{(P)}`). -/
def truncWaveletParity {n pHalf : ℕ} : TruncWaveletIdx n pHalf ≃ TruncWaveletIdx n pHalf :=
  let f (u : TruncWaveletIdx n pHalf) : TruncWaveletIdx n pHalf :=
    ⟨waveletParity u.1, waveletParity_mem_truncWaveletFinset u.2⟩
  ⟨f, f, fun u ↦ Subtype.ext (waveletParity_waveletParity u.1),
    fun u ↦ Subtype.ext (waveletParity_waveletParity u.1)⟩
@[simp] theorem coe_truncWaveletParity {n pHalf : ℕ} (u : TruncWaveletIdx n pHalf) :
    (truncWaveletParity u).1 = waveletParity u.1 := by rfl
/-- Antiperiodic ring momentum parity involution `m ↦ -1 - m` (`m + 1/2 ↦ -(m + 1/2)`). -/
def ringParity (m : ℤ) : ℤ := -1 - m
@[simp] theorem ringParity_ringParity (m : ℤ) : ringParity (ringParity m) = m := by
  unfold ringParity; omega
theorem ringMomentum_ringParity (L : ℝ) (m : ℤ) :
    ringMomentum L (ringParity m) = -ringMomentum L m := by
  simp only [ringMomentum_apply, ringParity]; push_cast; ring
theorem ringParity_mem_truncRingFinset {nHalf pHalf : ℕ} {m : ℤ}
    (hm : m ∈ truncRingFinset nHalf pHalf) : ringParity m ∈ truncRingFinset nHalf pHalf := by
  rw [mem_truncRingFinset_iff] at hm ⊢; unfold ringParity; omega
/-- Restricted parity involution equivalence on `TruncRingIdx nHalf pHalf` (`K^{(P)}`). -/
def truncRingParity {nHalf pHalf : ℕ} : TruncRingIdx nHalf pHalf ≃ TruncRingIdx nHalf pHalf :=
  let f (m : TruncRingIdx nHalf pHalf) : TruncRingIdx nHalf pHalf :=
    ⟨ringParity m.1, ringParity_mem_truncRingFinset m.2⟩
  ⟨f, f, fun m ↦ Subtype.ext (ringParity_ringParity m.1),
    fun m ↦ Subtype.ext (ringParity_ringParity m.1)⟩
@[simp] theorem coe_truncRingParity {nHalf pHalf : ℕ} (m : TruncRingIdx nHalf pHalf) :
    (truncRingParity m).1 = ringParity m.1 := by rfl
/-- Exact parity covariance of `overlapKernel`: `φ(-λ, parity ᾱ) = e^{i L λ} φ(λ, ᾱ)`. -/
theorem overlapKernel_neg_waveletParity (L lam : ℝ) {n : ℕ} (w : WaveletMode n) :
    overlapKernel L (-lam) (waveletParity w) =
      Complex.exp (Complex.I * L * lam) * overlapKernel L lam w := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos w.box).ne'
  have hboxR : (boxIndex (waveletParity w) : ℝ) = (n : ℝ) + 1 - (boxIndex w : ℝ) := by
    linarith [show (boxIndex (waveletParity w) : ℝ) + (boxIndex w : ℝ) = (n : ℝ) + 1 from
      mod_cast boxIndex_waveletParity_add w]
  rw [overlapKernel_apply, overlapKernel_apply, modeMomentum_waveletParity, hboxR]
  set z : ℂ := Complex.I * L * lam / n
  have hnum : 1 - Complex.exp (Complex.I * ↑L * ↑(-lam) / ↑n) =
      -Complex.exp (-z) * (1 - Complex.exp z) := by
    rw [show Complex.I * (L : ℂ) * ((-lam : ℝ) : ℂ) / (n : ℂ) = -z by
      simp only [z, ofReal_neg]; ring,
      mul_sub, mul_one, neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]; ring
  have hdiv : (1 - Complex.exp (Complex.I * ↑L * ↑(-lam) / ↑n)) /
        (((-lam : ℝ) : ℂ) - (-modeMomentum L w : ℝ)) =
      Complex.exp (-z) * ((1 - Complex.exp z) / ((lam : ℂ) - modeMomentum L w)) := by
    rw [hnum, show ((-lam : ℝ) : ℂ) - (-modeMomentum L w : ℝ) = -((lam : ℂ) - modeMomentum L w) by
      push_cast; ring, neg_mul, neg_div_neg_eq, mul_div_assoc]
  have hexp : -z + (-Complex.I * ↑L * (↑((n : ℝ) + 1 - (boxIndex w : ℝ)) / ↑n) * ↑(-lam)) =
      Complex.I * L * lam + (-Complex.I * L * ((boxIndex w : ℝ) / n) * lam) := by
    simp only [z, ofReal_neg, ofReal_sub, ofReal_add, ofReal_natCast, ofReal_one]
    field_simp [hnC]; ring
  rw [hdiv]; trans (Complex.I * ↑(Real.sqrt ↑n) / ↑L) *
      ((1 - Complex.exp z) / (↑lam - ↑(modeMomentum L w))) * (Complex.exp (-z) *
        Complex.exp (-Complex.I * ↑L * (↑((n : ℝ) + 1 - ↑(boxIndex w)) / ↑n) * ↑(-lam)))
  · ring
  · rw [← Complex.exp_add, hexp, Complex.exp_add]; push_cast; ring
/-- Comment (ii), part 1 (`L1185`): without QR, `truncStepMatrix` is parity-invariant. -/
theorem truncStepMatrix_overlap_parity (L dt : ℝ) {nHalf pHalf : ℕ}
    {v : Fin (2 * nHalf) → ℝ} (hv : ∀ b, v (Fin.rev b) = v b)
    (u w : TruncWaveletIdx (2 * nHalf) pHalf) :
    truncStepMatrix L dt v (truncOverlapMatrix L nHalf pHalf)
        (truncWaveletParity u) (truncWaveletParity w) =
      truncStepMatrix L dt v (truncOverlapMatrix L nHalf pHalf) u w := by
  rw [truncStepMatrix_apply, truncStepMatrix_apply, ← truncRingParity.sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [truncOverlapMatrix_apply, coe_truncRingParity, coe_truncWaveletParity,
    ringMomentum_ringParity, overlapKernel_neg_waveletParity, waveletParity_box, hv,
    ofReal_neg, neg_sq, star_mul]
  have h1 : star (Complex.exp (Complex.I * (L : ℂ) * (ringMomentum L m.1 : ℂ))) *
      Complex.exp (Complex.I * (L : ℂ) * (ringMomentum L m.1 : ℂ)) = 1 :=
    star_cexp_mul_cexp_eq_one (by simp)
  linear_combination (star (overlapKernel L (ringMomentum L m.1) u.1) *
    overlapKernel L (ringMomentum L m.1) w.1 *
    Complex.exp (-Complex.I * ↑dt * (ringMomentum L m.1 : ℂ) ^ 2) *
    Complex.exp (-Complex.I * ↑dt * ↑(v w.1.box))) * h1
/-- Without QR replacement, `truncPsiIter` is parity-invariant at every step `k : ℕ`. -/
theorem truncPsiIter_overlap_parity (L dt : ℝ) {nHalf pHalf : ℕ}
    {v : ℕ → Fin (2 * nHalf) → ℝ} (hv : ∀ k b, v k (Fin.rev b) = v k b)
    (k : ℕ) (u w : TruncWaveletIdx (2 * nHalf) pHalf) :
    truncPsiIter L dt v (truncOverlapMatrix L nHalf pHalf) k
        (truncWaveletParity u) (truncWaveletParity w) =
      truncPsiIter L dt v (truncOverlapMatrix L nHalf pHalf) k u w := by
  induction k generalizing u w with
  | zero => simp [Matrix.one_apply, truncWaveletParity.injective.eq_iff]
  | succ k ih =>
    rw [truncPsiIter_succ_apply, truncPsiIter_succ_apply, ← truncWaveletParity.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [truncStepMatrix_overlap_parity L dt (hv k), ih]

/-! #### Explicit Nonsingular Parity-Breaking Witness (`n = 4, P = 1`, `L = π, dt = π / 8`) -/

private def witnessMode (b : Fin (2 * 2)) : TruncWaveletIdx (2 * 2) 0 := ⟨⟨b, 0⟩, by simp⟩
private def witnessRing (m : ℤ) (hm : -2 ≤ m ∧ m < 2) : TruncRingIdx 2 0 :=
  ⟨m, by simpa [truncRingFinset] using hm⟩
@[simp] private lemma witnessRing_coe (m : ℤ) (h : -2 ≤ m ∧ m < 2) : (witnessRing m h).1 = m := rfl
private lemma ringMomentum_pi (m : ℤ) : ringMomentum Real.pi m = 2 * (m : ℝ) + 1 := by
  rw [ringMomentum_apply]; field_simp [Real.pi_ne_zero]
private def witnessDiag (m : TruncRingIdx 2 0) : ℂ :=
  (2 * Complex.I / Real.pi) * ((1 - Complex.exp (Complex.I * Real.pi * ringMomentum Real.pi m.1 /
    4)) / (ringMomentum Real.pi m.1 : ℂ))
private def witnessNode (m : TruncRingIdx 2 0) : ℂ :=
  Complex.exp (-Complex.I * Real.pi * (ringMomentum Real.pi m.1) / 4)
private lemma truncOverlapMatrix_pi_two_zero_eq (m : TruncRingIdx 2 0)
    (w : TruncWaveletIdx (2 * 2) 0) :
    truncOverlapMatrix Real.pi 2 0 m w = witnessDiag m * witnessNode m ^ (w.1.box.val + 1) := by
  have hw0 : w.1.freq = 0 := by have := mem_truncWaveletFinset_iff.mp w.2; omega
  have hmom : modeMomentum Real.pi w.1 = 0 := by simp [modeMomentum_apply, boxMomentum_apply, hw0]
  have hsqrt4 : Real.sqrt (2 * 2 : ℕ) = 2 := by
    rw [show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [truncOverlapMatrix_apply, overlapKernel_apply, hmom, ofReal_zero, sub_zero, hsqrt4]
  simp only [witnessDiag, witnessNode, boxIndex_apply, ← Complex.exp_nat_mul]; push_cast
  rw [show -Complex.I * ↑Real.pi * (((w.1.box.val : ℂ) + 1) / 4) * ↑(ringMomentum Real.pi m.1) =
    ((w.1.box.val : ℂ) + 1) * (-Complex.I * ↑Real.pi * ↑(ringMomentum Real.pi m.1) / 4) by ring]
  ring
private lemma sum_truncRingIdx_two_zero {α : Type*} [AddCommMonoid α] (f : TruncRingIdx 2 0 → α) :
    ∑ m : TruncRingIdx 2 0, f m = f (witnessRing (-2) (by omega)) +
      f (witnessRing (-1) (by omega)) + f (witnessRing 0 (by omega)) +
        f (witnessRing 1 (by omega)) := by
  have huniv : (Finset.univ : Finset (TruncRingIdx 2 0)) = {witnessRing (-2) (by omega),
      witnessRing (-1) (by omega), witnessRing 0 (by omega), witnessRing 1 (by omega)} := by
    ext ⟨m, hm⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, witnessRing, true_iff]; have := mem_truncRingFinset_iff.mp hm; omega
  rw [huniv]; simp [Finset.sum_insert, witnessRing, add_assoc]
private lemma witnessNode_orthogonality (j k : Fin (2 * 2)) :
    ∑ m : TruncRingIdx 2 0, star (witnessNode m ^ (k.val + 1)) * witnessNode m ^ (j.val + 1) =
      if k = j then 4 else 0 := by
  rw [sum_truncRingIdx_two_zero]; set ζ : ℂ := Complex.exp (-Complex.I * Real.pi / 4)
  have hnormζ : star ζ * ζ = 1 := star_cexp_mul_cexp_eq_one (by simp; ring)
  have hnode : ∀ (m : ℤ) (hm : -2 ≤ m ∧ m < 2), witnessNode (witnessRing m hm) =
      Complex.exp (-Complex.I * Real.pi * m / 2) * ζ := fun m hm ↦ by
    simp only [witnessNode, witnessRing_coe, ringMomentum_pi, ζ, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hn0 : witnessNode (witnessRing (-2) (by omega)) = -1 * ζ := by
    rw [hnode, show -Complex.I * ↑Real.pi * ↑(-2 : ℤ) / 2 = ↑Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hn1 : witnessNode (witnessRing (-1) (by omega)) = Complex.I * ζ := by
    rw [hnode, show -Complex.I * ↑Real.pi * ↑(-1 : ℤ) / 2 = ↑Real.pi / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hn2 : witnessNode (witnessRing 0 (by omega)) = 1 * ζ := by rw [hnode]; simp
  have hn3 : witnessNode (witnessRing 1 (by omega)) = -Complex.I * ζ := by
    rw [hnode, show -Complex.I * ↑Real.pi * ↑(1 : ℤ) / 2 = -(↑Real.pi / 2 * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hterm : ∀ c : ℂ, star ((c * ζ) ^ (k.val + 1)) * (c * ζ) ^ (j.val + 1) =
      (star ζ ^ (k.val + 1) * ζ ^ (j.val + 1)) * (star c ^ (k.val + 1) * c ^ (j.val + 1)) :=
    fun c ↦ by rw [mul_pow, mul_pow, star_mul, star_pow, star_pow]; ring
  rw [hn0, hn1, hn2, hn3, hterm, hterm, hterm, hterm]; simp only [← mul_add]; by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte, ← mul_pow, hnormζ, one_pow, one_mul]
    fin_cases k
    all_goals simp [RCLike.star_def]
    all_goals ring_nf
  · simp only [hkj, ↓reduceIte]; refine mul_eq_zero_of_right _ ?_
    fin_cases k <;> fin_cases j
    all_goals simp_all [RCLike.star_def]
    all_goals ring_nf
    all_goals simp
private lemma norm_sq_one_sub_cexp (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ ^ 2 = 2 - 2 * Real.cos θ := by
  have h := Complex.sq_norm_sub_sq_re ((1 : ℂ) - Complex.exp (θ * Complex.I))
  rw [sub_re, one_re, Complex.exp_ofReal_mul_I_re, sub_im, one_im,
    Complex.exp_ofReal_mul_I_im] at h; rw [mul_comm]; nlinarith [h, Real.sin_sq_add_cos_sq θ]
private lemma norm_sq_witnessDiag_eq (m : TruncRingIdx 2 0) :
    ‖witnessDiag m‖ ^ 2 = (4 / Real.pi ^ 2) *
      ((2 - 2 * Real.cos (Real.pi * ringMomentum Real.pi m.1 / 4)) /
        ringMomentum Real.pi m.1 ^ 2) := by
  rw [witnessDiag, norm_mul, norm_div, norm_div, norm_mul, norm_ofNat, norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, div_pow, div_pow, sq_abs,
    show Complex.I * ↑Real.pi * ↑(ringMomentum Real.pi m.1) / 4 =
      Complex.I * ↑(Real.pi * ringMomentum Real.pi m.1 / 4) by push_cast; ring,
    norm_sq_one_sub_cexp]; ring
private lemma norm_sq_witnessDiag_ite (m : TruncRingIdx 2 0) :
    ‖witnessDiag m‖ ^ 2 = if m.1 = -1 ∨ m.1 = 0 then (4 / Real.pi ^ 2) * (2 - Real.sqrt 2)
      else (4 / Real.pi ^ 2) * ((2 + Real.sqrt 2) / 9) := by
  have hc3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  rw [norm_sq_witnessDiag_eq]; have hm := mem_truncRingFinset_iff.mp m.2
  rcases (by omega : m.1 = -2 ∨ m.1 = -1 ∨ m.1 = 0 ∨ m.1 = 1) with h | h | h | h <;>
    simp only [h, ringMomentum_pi]
  · simp only [show (-2 : ℤ) = -1 ∨ (-2 : ℤ) = 0 ↔ False by decide, ↓reduceIte]
    rw [show Real.pi * (2 * ((-2 : ℤ) : ℝ) + 1) / 4 = -(3 * Real.pi / 4) by push_cast; ring,
      Real.cos_neg, hc3]; push_cast; ring
  · simp only [true_or, ↓reduceIte]
    rw [show Real.pi * (2 * ((-1 : ℤ) : ℝ) + 1) / 4 = -(Real.pi / 4) by push_cast; ring,
      Real.cos_neg, Real.cos_pi_div_four]; push_cast; ring
  · simp only [or_true, ↓reduceIte]
    rw [show Real.pi * (2 * ((0 : ℤ) : ℝ) + 1) / 4 = Real.pi / 4 by push_cast; ring,
      Real.cos_pi_div_four]; push_cast; ring
  · simp only [show (1 : ℤ) = -1 ∨ (1 : ℤ) = 0 ↔ False by decide, ↓reduceIte]
    rw [show Real.pi * (2 * ((1 : ℤ) : ℝ) + 1) / 4 = 3 * Real.pi / 4 by push_cast; ring,
      hc3]; push_cast; ring
private lemma witness_shell_bounds : 0 < (4 / Real.pi ^ 2) * ((2 + Real.sqrt 2) / 9) ∧
    (4 / Real.pi ^ 2) * ((2 + Real.sqrt 2) / 9) < (4 / Real.pi ^ 2) * (2 - Real.sqrt 2) := by
  have hc : 0 < 4 / Real.pi ^ 2 := div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)
  have hlt : Real.sqrt 2 < 8 / 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_nonneg (Real.sqrt 2 - 7 / 5)]
  exact ⟨by nlinarith [Real.sqrt_nonneg 2], by nlinarith⟩
private lemma witnessDiag_ne_zero (m : TruncRingIdx 2 0) : witnessDiag m ≠ 0 := fun hz ↦ by
  have h := norm_sq_witnessDiag_ite m; rw [hz, norm_zero, zero_pow two_ne_zero] at h
  split_ifs at h <;> linarith [witness_shell_bounds.1, witness_shell_bounds.2]
private def witnessDualVec (k : Fin (2 * 2)) : EuclideanSpace ℂ (TruncRingIdx 2 0) :=
  WithLp.toLp 2 fun m ↦ witnessNode m ^ (k.val + 1) / star (witnessDiag m)
private lemma inner_witnessDualVec_col (k : Fin (2 * 2)) (w : TruncWaveletIdx (2 * 2) 0) :
    @inner ℂ _ _ (witnessDualVec k) (matrixColEuclid (truncOverlapMatrix Real.pi 2 0) w) =
      if k = w.1.box then 4 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← witnessNode_orthogonality w.1.box k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; change truncOverlapMatrix Real.pi 2 0 m w *
    star (witnessNode m ^ (k.val + 1) / star (witnessDiag m)) = _
  rw [truncOverlapMatrix_pi_two_zero_eq, star_div₀, star_star]; field_simp [witnessDiag_ne_zero m]
/-- Nonsingularity witness (`L = π, n = 4, P = 1`): columns of `truncOverlapMatrix` independent. -/
theorem linearIndependent_truncOverlapMatrix_pi_two_zero :
    LinearIndependent ℂ (truncOverlapMatrix Real.pi 2 0).col := by
  rw [Fintype.linearIndependent_iff]; intro c hc w; have h_euclid : ∑ u : TruncWaveletIdx (2 * 2) 0,
      c u • matrixColEuclid (truncOverlapMatrix Real.pi 2 0) u = 0 := by
    ext m; simpa [WithLp.ofLp_sum, matrixColEuclid, Matrix.col_apply] using congrFun hc m
  have hip := congrArg (@inner ℂ _ _ (witnessDualVec w.1.box)) h_euclid
  rw [inner_sum, inner_zero_right] at hip
  have hw_eq : ∀ u : TruncWaveletIdx (2 * 2) 0, u.1.box = w.1.box → u = w := fun u hub ↦
    Subtype.ext <| WaveletMode.ext hub (by
      have := mem_truncWaveletFinset_iff.mp u.2; have := mem_truncWaveletFinset_iff.mp w.2; omega)
  have hsingle : (∑ u : TruncWaveletIdx (2 * 2) 0, @inner ℂ _ _ (witnessDualVec w.1.box)
      (c u • matrixColEuclid (truncOverlapMatrix Real.pi 2 0) u)) = c w * 4 := by
    rw [Finset.sum_eq_single w]
    · rw [inner_smul_right, inner_witnessDualVec_col]; simp
    · intro u _ huw; have hne : w.1.box ≠ u.1.box := fun h ↦ huw (hw_eq u h.symm)
      rw [inner_smul_right, inner_witnessDualVec_col]; simp [hne]
    · simp
  rw [hsingle] at hip; exact (mul_eq_zero.mp hip).resolve_right (by norm_num)
/-- Comment (ii), part 2 (`L1185`): QR factor `truncPhiQR` breaks parity of `truncStepMatrix`. -/
theorem truncStepMatrix_qr_breaks_parity : let v : Fin (2 * 2) → ℝ := fun _ ↦ 0
    (∀ b : Fin (2 * 2), v (Fin.rev b) = v b) ∧ ∃ u : TruncWaveletIdx (2 * 2) 0,
      truncStepMatrix Real.pi (Real.pi / 8) v (truncPhiQR Real.pi 2 0)
          (truncWaveletParity u) (truncWaveletParity u) ≠
        truncStepMatrix Real.pi (Real.pi / 8) v (truncPhiQR Real.pi 2 0) u u := by
  refine ⟨fun _ ↦ rfl, witnessMode 0, ?_⟩
  let _ : LocallyFiniteOrderBot (TruncWaveletIdx (2 * 2) 0) := fintypeLocallyFiniteOrderBot
  set A := truncOverlapMatrix Real.pi 2 0; set f := matrixColEuclid A
  have hcard := card_truncRingIdx_eq_card_truncWaveletIdx 2 0
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (TruncRingIdx 2 0)) =
      Fintype.card (TruncWaveletIdx (2 * 2) 0) := by rw [finrank_euclideanSpace, hcard]
  set b := qrOrthonormalBasis hcard A; have hli_f : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc w
    refine Fintype.linearIndependent_iff.mp linearIndependent_truncOverlapMatrix_pi_two_zero c ?_ w
    ext m; simpa only [f, A, matrixColEuclid, Matrix.col_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_zero, Pi.zero_apply] using
        congrFun (congrArg WithLp.ofLp hc) m
  let u0 := witnessMode 0; let u3 := witnessMode 3; rw [show truncWaveletParity u0 = u3 by
    apply Subtype.ext; ext <;> simp [u0, u3, witnessMode, waveletParity]]
  let sSign : TruncRingIdx 2 0 → ℝ := fun m ↦ if m.1 = -1 ∨ m.1 = 0 then 1 else -1
  let phase0 : ℂ := Complex.exp (-Complex.I * Real.pi / 8)
  have hkin : ∀ m : TruncRingIdx 2 0,
      Complex.exp (-Complex.I * (Real.pi / 8 : ℝ) * (ringMomentum Real.pi m.1 : ℂ) ^ 2) =
        phase0 * (sSign m : ℂ) := fun m ↦ by
    have hm := mem_truncRingFinset_iff.mp m.2
    rcases (by omega : (m.1 = -1 ∨ m.1 = 0) ∨ (m.1 = -2 ∨ m.1 = 1)) with h1 | h9
    · have hsq : (ringMomentum Real.pi m.1 : ℂ) ^ 2 = 1 := by
        rcases h1 with h | h <;> rw [h, ringMomentum_pi] <;> push_cast <;> norm_num
      rw [hsq]; simp only [phase0, sSign, h1, ↓reduceIte, ofReal_one, mul_one]; congr 1
      push_cast; ring
    · have hsq : (ringMomentum Real.pi m.1 : ℂ) ^ 2 = 9 := by
        rcases h9 with h | h <;> rw [h, ringMomentum_pi] <;> push_cast <;> norm_num
      have hnot : ¬ (m.1 = -1 ∨ m.1 = 0) := by omega
      rw [hsq, show -Complex.I * ↑(Real.pi / 8) * 9 = -Complex.I * Real.pi / 8 +
        -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_add, Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg, inv_one]; simp [phase0, sSign, hnot]
  have hdiag_entry : ∀ u : TruncWaveletIdx (2 * 2) 0,
      truncStepMatrix Real.pi (Real.pi / 8) (fun _ ↦ 0) (truncPhiQR Real.pi 2 0) u u =
        phase0 * ((∑ m : TruncRingIdx 2 0, sSign m * ‖(b u).ofLp m‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
    rw [truncStepMatrix_apply]; simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hkin,
      Complex.ofReal_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hQ : truncPhiQR Real.pi 2 0 m u = (b u).ofLp m := rfl
    rw [hQ, mul_comm (star _), RCLike.star_def, Complex.mul_conj', ofReal_mul, ofReal_pow]; ring
  have hnorm_node : ∀ m : TruncRingIdx 2 0, ‖witnessNode m‖ = 1 := fun m ↦ by
    simp only [witnessNode]; rw [show -Complex.I * ↑Real.pi * ↑(ringMomentum Real.pi m.1) / 4 =
      ((-(Real.pi * ringMomentum Real.pi m.1 / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hu0_le : ∀ u : TruncWaveletIdx (2 * 2) 0, u0 ≤ u := fun u ↦ by
    rw [Subtype.mk_le_mk, WaveletMode.le_iff]
    have h0 : u.1.freq = 0 := by have := mem_truncWaveletFinset_iff.mp u.2; omega
    exact if hb : u.1.box.val = 0 then Or.inr ⟨Fin.ext hb.symm, by simp [witnessMode, h0]⟩
      else Or.inl (Nat.pos_of_ne_zero hb)
  have hQu0 : ∀ m : TruncRingIdx 2 0,
      ‖(b u0).ofLp m‖ ^ 2 * ‖truncOverlapUpper Real.pi 2 0 u0 u0‖ ^ 2 =
        ‖witnessDiag m‖ ^ 2 := fun m ↦ by
    have hmul := congrFun (congrFun (truncPhiQR_mul_truncOverlapUpper Real.pi 2 0) m) u0
    rw [Matrix.mul_apply, Finset.sum_eq_single u0 (fun u _ hu ↦ by
      have h0 : truncOverlapUpper Real.pi 2 0 u u0 = 0 :=
        truncOverlapUpper_isUpperTriangular Real.pi 2 0 (lt_of_le_of_ne (hu0_le u) hu.symm)
      rw [h0, mul_zero]) (by simp), truncOverlapMatrix_pi_two_zero_eq] at hmul
    have hn := congrArg (fun z ↦ ‖z‖ ^ 2) hmul
    have hQ : truncPhiQR Real.pi 2 0 m u0 = (b u0).ofLp m := rfl
    simpa only [hQ, norm_mul, norm_pow, hnorm_node, one_pow, mul_one, mul_pow] using hn
  have horth_dual : ∀ u : TruncWaveletIdx (2 * 2) 0, u ≠ u3 →
      @inner ℂ _ _ (b u) (witnessDualVec 3) = 0 := fun u hu3 ↦ by
    have hlt_u3 : u < u3 := lt_of_le_of_ne (by
      rw [Subtype.mk_le_mk, WaveletMode.le_iff]
      have h0 : u.1.freq = 0 := by have := mem_truncWaveletFinset_iff.mp u.2; omega
      have hbd := u.1.box.isLt; exact if h3 : u.1.box.val < 3 then Or.inl h3
        else Or.inr ⟨Fin.ext (by change u.1.box.val = 3; omega), by simp [witnessMode, h0]⟩) hu3
    have hnz : InnerProductSpace.gramSchmidtNormed ℂ f u ≠ 0 := fun hz ↦ by
      have h1 := InnerProductSpace.gramSchmidtNormed_unit_length u hli_f; simp [hz] at h1
    have hmem : b u ∈ Submodule.span ℂ (f '' Set.Iio u3) := by
      rw [show b u = InnerProductSpace.gramSchmidtNormed ℂ f u from
        InnerProductSpace.gramSchmidtOrthonormalBasis_apply hdim hnz,
        ← (InnerProductSpace.span_gramSchmidtNormed f _).trans
          (InnerProductSpace.span_gramSchmidt_Iio ℂ f _)]
      exact Submodule.subset_span ⟨u, hlt_u3, rfl⟩
    refine Submodule.span_induction (p := fun v _ ↦ @inner ℂ _ _ v (witnessDualVec 3) = 0)
      (fun v hv ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hmem
    rcases hv with ⟨w, hw, rfl⟩; have hwbox : (3 : Fin (2 * 2)) ≠ w.1.box := fun h3w ↦ hw.ne <|
      WaveletMode.ext (x := w.1) (y := u3.1) h3w.symm
        (by have := mem_truncWaveletFinset_iff.mp w.2; change w.1.freq = 0; omega)
    have hip := inner_witnessDualVec_col 3 w; simp only [hwbox, ↓reduceIte] at hip
    rw [← inner_conj_symm, hip, map_zero]
  have hw3_repr : witnessDualVec 3 = (@inner ℂ _ _ (b u3) (witnessDualVec 3)) • b u3 := by
    conv_lhs => rw [← b.sum_repr (witnessDualVec 3)]
    rw [Finset.sum_eq_single u3 (fun u _ hu3 ↦ by
      rw [OrthonormalBasis.repr_apply_apply, horth_dual u hu3, zero_smul])
      (fun h ↦ False.elim (h (Finset.mem_univ _))), OrthonormalBasis.repr_apply_apply]
  rcases witness_shell_bounds with ⟨hB_pos, hBA⟩
  have hsum_u0_pos : 0 < ∑ m : TruncRingIdx 2 0, sSign m * ‖(b u0).ofLp m‖ ^ 2 := by
    have hscaled : (∑ m : TruncRingIdx 2 0, sSign m * ‖(b u0).ofLp m‖ ^ 2) *
        ‖truncOverlapUpper Real.pi 2 0 u0 u0‖ ^ 2 =
        ∑ m : TruncRingIdx 2 0, sSign m * ‖witnessDiag m‖ ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_assoc, hQu0 m]
    have hRHS : ∑ m : TruncRingIdx 2 0, sSign m * ‖witnessDiag m‖ ^ 2 =
        2 * ((4 / Real.pi ^ 2) * (2 - Real.sqrt 2) -
          (4 / Real.pi ^ 2) * ((2 + Real.sqrt 2) / 9)) := by
      rw [sum_truncRingIdx_two_zero]; simp only [sSign, norm_sq_witnessDiag_ite, witnessRing_coe]
      norm_num; ring
    rw [hRHS] at hscaled; nlinarith [sq_nonneg ‖truncOverlapUpper Real.pi 2 0 u0 u0‖]
  set κ : ℂ := @inner ℂ _ _ (b u3) (witnessDualVec 3); have hQu3 : ∀ m : TruncRingIdx 2 0,
      ‖κ‖ ^ 2 * ‖(b u3).ofLp m‖ ^ 2 = (‖witnessDiag m‖ ^ 2)⁻¹ := fun m ↦ by
    have hm_eq := congrFun (congrArg WithLp.ofLp hw3_repr.symm) m
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hm_eq
    have hw3_m : ‖(witnessDualVec 3).ofLp m‖ ^ 2 = (‖witnessDiag m‖ ^ 2)⁻¹ := by
      change ‖witnessNode m ^ _ / star (witnessDiag m)‖ ^ 2 = _
      rw [norm_div, norm_pow, hnorm_node, one_pow, norm_star, one_div, inv_pow]
    have hn := congrArg (fun z ↦ ‖z‖ ^ 2) hm_eq; simpa only [norm_mul, mul_pow, hw3_m] using hn
  have hsum_u3_neg : ∑ m : TruncRingIdx 2 0, sSign m * ‖(b u3).ofLp m‖ ^ 2 < 0 := by
    have hscaled : ‖κ‖ ^ 2 * (∑ m : TruncRingIdx 2 0, sSign m * ‖(b u3).ofLp m‖ ^ 2) =
        ∑ m : TruncRingIdx 2 0, sSign m * (‖witnessDiag m‖ ^ 2)⁻¹ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_left_comm, hQu3 m]
    have hRHS : ∑ m : TruncRingIdx 2 0, sSign m * (‖witnessDiag m‖ ^ 2)⁻¹ =
        2 * (((4 / Real.pi ^ 2) * (2 - Real.sqrt 2))⁻¹ -
          ((4 / Real.pi ^ 2) * ((2 + Real.sqrt 2) / 9))⁻¹) := by
      rw [sum_truncRingIdx_two_zero]; simp only [sSign, norm_sq_witnessDiag_ite, witnessRing_coe]
      norm_num; ring
    have hinv_lt : ((4 / Real.pi ^ 2) * (2 - Real.sqrt 2))⁻¹ <
        ((4 / Real.pi ^ 2) * ((2 + Real.sqrt 2) / 9))⁻¹ :=
      (inv_lt_inv₀ (lt_trans hB_pos hBA) hB_pos).mpr hBA
    rw [hRHS] at hscaled; nlinarith [sq_nonneg ‖κ‖, hinv_lt]
  intro heq; rw [hdiag_entry u3, hdiag_entry u0] at heq
  linarith [Complex.ofReal_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)]

end Papers.arxiv_2303_17494
end
