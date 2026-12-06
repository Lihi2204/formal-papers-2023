module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Giovanni Samaey, Karl
   Meerbergen, "Diagonalization-Based Preconditioners and Generalized Convergence Bounds for
   ParaOpt", arXiv:2304.09235v2, https://arxiv.org/abs/2304.09235, DOI:
   https://doi.org/10.1137/23m1571423. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.AlphaCirculant
public import Papers.arxiv_2304_09235.Propagators
public import Papers.arxiv_2304_09235.TerminalConvergence
public import Papers.arxiv_2304_09235.TrackingConvergence

/-!
# Diagonalization-Based `α`-Circulant Preconditioners and Spectrum Clustering (`arXiv:2304.09235v2`)

Formalizes Section 4 (`src/diag/{scale,linear,prec,small,conv}.tex`): weak-scaling bounds/limits
(Sec 4.1), linear coarse-grid correction (Sec 4.2), `α`-circulant preconditioner `P(α)` and FFT
solvers (Sec 4.3), black-box/IE1 mode solves (Sec 4.4), and spectrum clustering (Sec 4.5).
-/

public section

namespace Papers.arxiv_2304_09235

open scoped Matrix Kronecker

/-! ### Section 4.1: Weak-scaling regimes -/
section WeakScaling
theorem hatSigma_mul_div {L : ℕ} (hL : L ≠ 0) (ΔT σ : ℝ) :
    hatSigma ((L : ℝ) * ΔT / (L : ℝ)) σ = hatSigma ΔT σ := by
  simp [hatSigma_apply, hL]
theorem trackingHatGamma_mul_div {L : ℕ} (hL : L ≠ 0) (ΔT γ : ℝ) :
    trackingHatGamma ((L : ℝ) * ΔT / (L : ℝ)) γ = trackingHatGamma ΔT γ := by
  simp [trackingHatGamma_apply, hL]
theorem terminalHatGamma_mul_div {L : ℕ} (hL : L ≠ 0) (ΔT γ : ℝ) :
    terminalHatGamma ((L : ℝ) * ΔT / (L : ℝ)) γ = terminalHatGamma ΔT γ := by
  simp [terminalHatGamma_apply, hL]
/-- Uniform `L̂`-independent weak-scaling convergence bound for tracking ParaOpt (`L̂ ≥ 1`). -/
theorem trackingRhoStar_uniform_bound {M : ℕ} [NeZero M]
    {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ} {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m)) :
    ∀ Lhat : ℕ, [NeZero Lhat] → realSpectralRadius (paraOptIterMatrix
      (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde)
      (trackingSystemMatrix Lhat Φ Φ Ψ Ψ)) ≤ trackingRhoStar φ ψ φtilde ψtilde :=
  fun Lhat _ ↦ realSpectralRadius_trackingIterMatrix_le_trackingRhoStar Lhat hsim hadm
/-- Uniform `L̂`-independent weak-scaling convergence bound for terminal-cost ParaOpt (`L̂ ≥ 1`). -/
theorem terminalRhoStar_uniform_bound {M : ℕ} [NeZero M]
    {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ} {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m)) :
    ∀ Lhat : ℕ, [NeZero Lhat] → realSpectralRadius (paraOptIterMatrix
      (terminalSystemMatrix Lhat Φtilde Φtilde Ψtilde 0)
      (terminalSystemMatrix Lhat Φ Φ Ψ 0)) ≤ terminalRhoStar φ ψ φtilde ψtilde :=
  fun Lhat _ ↦ realSpectralRadius_terminalIterMatrix_le_terminalRhoStar Lhat hsim hadm
/-- Fixed-`T` scaling limit: `σ̂(T / L, σ) → 0` as `L → ∞`. -/
theorem tendsto_hatSigma_div_atTop (T σ : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ hatSigma (T / (L : ℝ)) σ) Filter.atTop (nhds 0) := by
  simpa [hatSigma_apply] using
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const σ
/-- Fixed-`T` scaling limit: tracking `γ̂(T / L, γ) → 0` as `L → ∞`. -/
theorem tendsto_trackingHatGamma_div_atTop (T γ : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ trackingHatGamma (T / (L : ℝ)) γ) Filter.atTop (nhds 0) := by
  simpa [trackingHatGamma_apply] using
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_const (Real.sqrt γ)
/-- Fixed-`T` scaling limit: terminal-cost `γ̂(T / L, γ) → 0` as `L → ∞`. -/
theorem tendsto_terminalHatGamma_div_atTop (T γ : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ terminalHatGamma (T / (L : ℝ)) γ) Filter.atTop (nhds 0) := by
  simpa [terminalHatGamma_apply] using
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_const γ
end WeakScaling

/-! ### Section 4.2: Linear coarse-grid correction -/
section LinearCoarseGridCorrection
/-- Affine coarse-grid Newton step solves `affineSystemMatrix ... *ᵥ (xNext - xPrev) = -f`. -/
theorem inexactNewton_affine_coarse_eq (Lhat : ℕ) [NeZero Lhat] {M : ℕ} (yInit : Fin M → ℝ)
    (P Q : Fin Lhat → (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) (Qhat : (Fin M → ℝ) → (Fin M → ℝ))
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat : Matrix (Fin M) (Fin M) ℝ)
    (xPrev xNext : (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ) :
    IsParaOptInexactNewtonStep (fun _ ↦ ΦtildeP) (fun _ ↦ -ΨtildeP) (fun _ ↦ ΨtildeQ)
      (fun _ ↦ ΦtildeQ) dQhat (paraOptMatchingResidual yInit P Q Qhat) xPrev xNext ↔
      affineSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat *ᵥ (xNext - xPrev) =
        -paraOptMatchingResidual yInit P Q Qhat xPrev := by
  rw [isParaOptInexactNewtonStep_iff, affineSystemMatrix_eq_paraOptJacobianMatrix]
end LinearCoarseGridCorrection

/-! ### Section 4.3: `α`-circulant shift, preconditioner `P(α)`, and FFT algorithms -/
section AlphaCirculantPreconditioner
/-- Complex `α`-circulant shift matrix `C(α) := -S_{L̂, α}`. -/
def alphaShiftNeg (Lhat : ℕ) (α : ℂ) : Matrix (Fin Lhat) (Fin Lhat) ℂ := -Matrix.twistedShift Lhat α
theorem alphaShiftNeg_def (Lhat : ℕ) (α : ℂ) :
    alphaShiftNeg Lhat α = -Matrix.twistedShift Lhat α := by rfl
@[simp] theorem alphaShiftNeg_apply (Lhat : ℕ) (α : ℂ) (i j : Fin Lhat) :
    alphaShiftNeg Lhat α i j = if (i : ℕ) = (j : ℕ) + 1 then -1
      else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = Lhat then -α else 0 := by
  rw [alphaShiftNeg_def, Matrix.neg_apply, Matrix.twistedShift_apply]; split_ifs <;> simp
/-- First column `c₁(α)` of `C(α)`. -/
def alphaShiftFirstCol (Lhat : ℕ) [NeZero Lhat] (α : ℂ) : Fin Lhat → ℂ :=
  fun i ↦ alphaShiftNeg Lhat α i (firstTimeIdx Lhat)
theorem alphaShiftFirstCol_def (Lhat : ℕ) [NeZero Lhat] (α : ℂ) :
    alphaShiftFirstCol Lhat α = fun i ↦ alphaShiftNeg Lhat α i (firstTimeIdx Lhat) := by rfl
@[simp] theorem alphaShiftFirstCol_apply (Lhat : ℕ) [NeZero Lhat] (α : ℂ) (i : Fin Lhat) :
    alphaShiftFirstCol Lhat α i = alphaShiftNeg Lhat α i (firstTimeIdx Lhat) := by rfl
/-- Diagonal eigenvalues `d(α)` of `C(α)`. -/
noncomputable def alphaShiftEigenvalues (Lhat : ℕ) [NeZero Lhat] (α : ℂ) : Fin Lhat → ℂ :=
  Matrix.alphaEigenvalues Lhat (alphaShiftFirstCol Lhat α) α
theorem alphaShiftEigenvalues_def (Lhat : ℕ) [NeZero Lhat] (α : ℂ) :
    alphaShiftEigenvalues Lhat α =
      Matrix.alphaEigenvalues Lhat (alphaShiftFirstCol Lhat α) α := by rfl
/-- `C(α)` differs from `B = subdiagNeg Lhat` only by `-α` in the top-right corner `(0, L̂ - 1)`. -/
theorem alphaShiftNeg_eq_subdiagNeg_sub_corner (Lhat : ℕ) [NeZero Lhat] (α : ℂ) :
    alphaShiftNeg Lhat α = (subdiagNeg Lhat : Matrix (Fin Lhat) (Fin Lhat) ℂ) -
      α • Matrix.single (firstTimeIdx Lhat) (lastTimeIdx Lhat) 1 := by
  rw [alphaShiftNeg_def, subdiagNeg_def, show firstTimeIdx Lhat = ⟨0, NeZero.pos Lhat⟩ from
      Fin.ext (val_firstTimeIdx Lhat), show lastTimeIdx Lhat = ⟨Lhat - 1,
      Nat.sub_lt (NeZero.pos Lhat) zero_lt_one⟩ from Fin.ext (val_lastTimeIdx Lhat)]
  exact Matrix.neg_twistedShift_eq_neg_subdiagShift_sub_single Lhat α
/-- Unconditional `α`-circulant representation `C(α) = alphaCirculant L̂ c₁(α) α`. -/
theorem alphaShiftNeg_eq_alphaCirculant (Lhat : ℕ) [NeZero Lhat] (α : ℂ) :
    alphaShiftNeg Lhat α = Matrix.alphaCirculant Lhat (alphaShiftFirstCol Lhat α) α := by
  have h0 : firstTimeIdx Lhat = ⟨0, NeZero.pos Lhat⟩ := Fin.ext (val_firstTimeIdx Lhat)
  ext i j; rw [Matrix.alphaCirculant_apply, alphaShiftNeg_apply, alphaShiftFirstCol_apply, h0,
    alphaShiftNeg_apply]; have hi := i.isLt; have hj := j.isLt
  rcases eq_or_ne Lhat 1 with rfl | hLne
  · fin_cases i; fin_cases j; simp
  · by_cases hij : j ≤ i
    · rw [ite_eq_left hij, show ((i - j : Fin Lhat) : ℕ) = (i : ℕ) - (j : ℕ) from by
        rw [Fin.sub_def]; dsimp; rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
        · simp [hj0, Nat.mod_eq_of_lt hi]
        · rw [show Lhat - (j : ℕ) + (i : ℕ) = Lhat + ((i : ℕ) - (j : ℕ)) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
      dsimp; split_ifs <;> first | rfl | omega
    · have hlt : (i : ℕ) < (j : ℕ) := lt_of_not_ge hij
      rw [ite_eq_right hij, show ((i - j : Fin Lhat) : ℕ) = (i : ℕ) + Lhat - (j : ℕ) from by
        rw [Fin.sub_def]; dsimp; rw [show Lhat - (j : ℕ) + (i : ℕ) = (i : ℕ) + Lhat - (j : ℕ) by
          omega, Nat.mod_eq_of_lt (by omega)]]
      dsimp; split_ifs <;> first | (simp; done) | omega
/-- **FFT eigenvalue vector formula**: `d(α) = √L̂ • ((F_{L̂} Γ_α) *ᵥ c₁(α))`. -/
theorem alphaShiftEigenvalues_eq_sqrt_smul_mulVec (Lhat : ℕ) [NeZero Lhat] (α : ℂ) :
    alphaShiftEigenvalues Lhat α = (Real.sqrt Lhat : ℂ) •
      ((Matrix.posDFTMatrix Lhat * Matrix.alphaScaleDiag Lhat α) *ᵥ alphaShiftFirstCol Lhat α) :=
  Matrix.alphaEigenvalues_eq_sqrt_smul_mulVec (alphaShiftFirstCol Lhat α) α
/-- **`C(α)` diagonalization**: for `α ≠ 0` and `[NeZero Lhat]`, `C(α) = V D(α) V⁻¹`. -/
theorem alphaShiftNeg_diagonalization (Lhat : ℕ) [NeZero Lhat] {α : ℂ} (hα : α ≠ 0) :
    alphaShiftNeg Lhat α = ((Matrix.alphaScaleDiag Lhat α)⁻¹ * (Matrix.posDFTMatrix Lhat)ᴴ) *
      Matrix.diagonal (alphaShiftEigenvalues Lhat α) *
      (Matrix.posDFTMatrix Lhat * Matrix.alphaScaleDiag Lhat α) := by
  rw [alphaShiftNeg_eq_alphaCirculant, alphaShiftEigenvalues_def]
  simpa only [Matrix.mul_assoc] using Matrix.alphaCirculant_diagonalization _ hα
/-- **Simultaneous unitary diagonalization** of `C(α)` and `C(α)ᴴ` when `‖α‖ = 1`. -/
theorem alphaShiftNeg_unitary_diagonalization (Lhat : ℕ) [NeZero Lhat] {α : ℂ} (hα : ‖α‖ = 1) :
    let U := Matrix.posDFTMatrix Lhat * Matrix.alphaScaleDiag Lhat α
    alphaShiftNeg Lhat α = Uᴴ * Matrix.diagonal (alphaShiftEigenvalues Lhat α) * U ∧
      (alphaShiftNeg Lhat α)ᴴ =
        Uᴴ * Matrix.diagonal (star (alphaShiftEigenvalues Lhat α)) * U := by
  rw [alphaShiftNeg_eq_alphaCirculant, alphaShiftEigenvalues_def]
  exact ⟨Matrix.alphaCirculant_unitary_diagonalization _ hα,
    Matrix.conjTranspose_alphaCirculant_unitary_diagonalization _ hα⟩
/-- Closed-form eigenvalue formula `d_k(α) = -α ^ (1 / L̂) * exp(2 π i k / L̂)`. -/
theorem alphaShiftEigenvalues_apply (Lhat : ℕ) [NeZero Lhat] (α : ℂ) (k : Fin Lhat) :
    alphaShiftEigenvalues Lhat α k = -(α ^ (1 / (Lhat : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (Lhat : ℂ)) := by
  rw [alphaShiftEigenvalues_def, Matrix.alphaEigenvalues_def]
  have h0 : firstTimeIdx Lhat = ⟨0, NeZero.pos Lhat⟩ := Fin.ext (val_firstTimeIdx Lhat)
  rcases eq_or_ne Lhat 1 with rfl | hLne
  · fin_cases k; simp [alphaShiftFirstCol_apply, h0]
  · rw [Finset.sum_eq_single ⟨1, by have := NeZero.pos Lhat; omega⟩]
    · simp only [alphaShiftFirstCol_apply, alphaShiftNeg_apply, h0, Nat.zero_add, ↓reduceIte,
        pow_one, Nat.cast_one, mul_one, neg_mul]; ring
    · intro m _ hm; simp [alphaShiftFirstCol_apply, alphaShiftNeg_apply, h0,
        show (m : ℕ) ≠ 1 from fun h ↦ hm (Fin.ext h), hLne.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
private lemma norm_alphaShiftEigenvalues_eq (Lhat : ℕ) [NeZero Lhat] {α : ℂ} (hα0 : α ≠ 0)
    (l : Fin Lhat) : ‖alphaShiftEigenvalues Lhat α l‖ = Real.exp (Real.log ‖α‖ / Lhat) := by
  rw [alphaShiftEigenvalues_apply, norm_mul, norm_neg, show Complex.exp (2 * Real.pi * Complex.I *
      (l : ℂ) / (Lhat : ℂ)) = Complex.exp (((2 * Real.pi * (l : ℝ) / (Lhat : ℝ) : ℝ) : ℂ) *
      Complex.I) by congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.cpow_def_of_ne_zero hα0, Complex.norm_exp, one_div, show ((Lhat : ℂ)⁻¹) =
      (((Lhat : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, mul_comm, Complex.re_ofReal_mul,
    Complex.log_re, inv_mul_eq_div]
private lemma norm_alphaShiftEigenvalues_le_one (Lhat : ℕ) [NeZero Lhat] {α : ℂ}
    (hα0 : 0 < ‖α‖) (hα1 : ‖α‖ ≤ 1) (l : Fin Lhat) : ‖alphaShiftEigenvalues Lhat α l‖ ≤ 1 := by
  rw [norm_alphaShiftEigenvalues_eq Lhat (fun h ↦ by simp [h] at hα0) l, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hα0.le hα1)
    (Nat.cast_pos.mpr (NeZero.pos Lhat)).le
/-- When `‖α‖ = 1`, every eigenvalue `d_k(α)` of `C(α)` lies on the unit circle. -/
theorem alphaShiftEigenvalues_norm_eq_one (Lhat : ℕ) [NeZero Lhat] {α : ℂ} (hα : ‖α‖ = 1)
    (k : Fin Lhat) : ‖alphaShiftEigenvalues Lhat α k‖ = 1 := by
  rw [norm_alphaShiftEigenvalues_eq Lhat (fun h ↦ by simp [h] at hα) k, hα, Real.log_one,
    zero_div, Real.exp_zero]
/-- Block `α`-circulant preconditioner `P(α)` over `ℂ`. -/
def paraOptPreconditioner (Lhat : ℕ) {M : ℕ} (α : ℂ)
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ) :
    Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℂ :=
  Matrix.fromBlocks ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) +
      alphaShiftNeg Lhat α ⊗ₖ ΦtildeP.map Complex.ofReal)
    ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ ΨtildeP.map Complex.ofReal)
    (-((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ ΨtildeQ.map Complex.ofReal))
    ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) +
      (alphaShiftNeg Lhat α)ᴴ ⊗ₖ ΦtildeQ.map Complex.ofReal)
theorem paraOptPreconditioner_def (Lhat : ℕ) {M : ℕ} (α : ℂ)
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ) :
    paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ = Matrix.fromBlocks
      ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) +
        alphaShiftNeg Lhat α ⊗ₖ ΦtildeP.map Complex.ofReal)
      ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ ΨtildeP.map Complex.ofReal)
      (-((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ ΨtildeQ.map Complex.ofReal))
      ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) +
        (alphaShiftNeg Lhat α)ᴴ ⊗ₖ ΦtildeQ.map Complex.ofReal) := by rfl
private lemma map_ofReal_affineSystemMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat : Matrix (Fin M) (Fin M) ℝ) :
    (affineSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat).map Complex.ofReal =
      Matrix.fromBlocks ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) +
          (-(Matrix.subdiagShift Lhat : Matrix (Fin Lhat) (Fin Lhat) ℂ)) ⊗ₖ
            ΦtildeP.map Complex.ofReal) ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ
          ΨtildeP.map Complex.ofReal) (-((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ
          ΨtildeQ.map Complex.ofReal) + (lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ
          (ΨtildeQ - dQhat).map Complex.ofReal) ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ
          (1 : Matrix (Fin M) (Fin M) ℂ) +
          ((-Matrix.subdiagShift Lhat : Matrix (Fin Lhat) (Fin Lhat) ℂ)ᴴ) ⊗ₖ
            ΦtildeQ.map Complex.ofReal) := by
  ext (⟨l, m⟩ | ⟨l, m⟩) (⟨l', m'⟩ | ⟨l', m'⟩) <;> simp only [Matrix.map_apply,
    affineSystemMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply,
    Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, subdiagNeg_apply, Matrix.subdiagShift_apply, lastDiagUnit_apply,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul] <;>
    split_ifs <;> simp
/-- Omitted terminal boundary block `E ⊗ (Ψ̃_Q - ∂Q̂/∂y_{L̂})` has rank at most `M`. -/
theorem rank_terminalCornerBlock_le (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    (ΨtildeQ dQhat : Matrix (Fin M) (Fin M) ℝ) :
    ((lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ
      ((ΨtildeQ - dQhat).map Complex.ofReal)).rank ≤ M := by
  let L : Matrix (Fin Lhat × Fin M) (Fin M) ℂ :=
    Matrix.of fun p m' ↦ if lastTimeIdx Lhat = p.1 ∧ p.2 = m' then 1 else 0
  let R : Matrix (Fin M) (Fin Lhat × Fin M) ℂ := Matrix.of fun m' q ↦
    if lastTimeIdx Lhat = q.1 then ((ΨtildeQ - dQhat).map Complex.ofReal) m' q.2 else 0
  refine (show (lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ
      ((ΨtildeQ - dQhat).map Complex.ofReal) = L * R from by
    ext ⟨l, m⟩ ⟨l', m'⟩; rw [Matrix.mul_apply, Matrix.kroneckerMap_apply, lastDiagUnit_apply,
      Finset.sum_eq_single m]
    · by_cases hl : l = lastTimeIdx Lhat <;> by_cases hl' : l' = lastTimeIdx Lhat <;>
        simp [L, R, hl, hl', eq_comm]
    · exact fun k _ hk ↦ by simp [L, hk.symm]
    · exact fun h ↦ absurd (Finset.mem_univ m) h) ▸ (Matrix.rank_mul_le_left L R).trans
    ((Matrix.rank_le_card_width L).trans_eq (Fintype.card_fin M))
/-- Rank-`2M` difference bound `rank(Ã - P(α)) ≤ 2 M` for any terminal derivative `dQhat`. -/
theorem rank_affineSystemMatrix_sub_preconditioner_le (Lhat : ℕ) [NeZero Lhat] {M : ℕ} (α : ℂ)
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat : Matrix (Fin M) (Fin M) ℝ) :
    ((affineSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat).map Complex.ofReal -
      paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ).rank ≤ 2 * M := by
  rw [map_ofReal_affineSystemMatrix, paraOptPreconditioner_def, alphaShiftNeg_def,
    show (lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℂ) =
      Matrix.single ⟨Lhat - 1, Nat.sub_lt (NeZero.pos Lhat) zero_lt_one⟩
        ⟨Lhat - 1, Nat.sub_lt (NeZero.pos Lhat) zero_lt_one⟩ 1 from by
      rw [lastDiagUnit_def, show lastTimeIdx Lhat = ⟨Lhat - 1,
        Nat.sub_lt (NeZero.pos Lhat) zero_lt_one⟩ from Fin.ext (val_lastTimeIdx Lhat)]]
  simpa using Matrix.rank_twistedShift_coupled_kronecker_sub_le (N := Lhat) α
    (ΦtildeP.map Complex.ofReal) (ΦtildeQ.map Complex.ofReal) (ΨtildeP.map Complex.ofReal)
    (ΨtildeQ.map Complex.ofReal) ((ΨtildeQ - dQhat).map Complex.ofReal)
/-- Rank-`2M` difference bound `rank(Ã_tr - P(α)) ≤ 2 M` for tracking coarse systems. -/
theorem rank_trackingSystemMatrix_sub_preconditioner_le (Lhat : ℕ) [NeZero Lhat] {M : ℕ} (α : ℂ)
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ) :
    ((trackingSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ).map Complex.ofReal -
      paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ).rank ≤ 2 * M := by
  rw [trackingSystemMatrix_def]
  exact rank_affineSystemMatrix_sub_preconditioner_le Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ ΨtildeQ
/-- Modewise `2 M × 2 M` linear system block `H_l`. -/
noncomputable def paraOptModeMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ} (α : ℂ)
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ) (l : Fin Lhat) :
    Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ :=
  Matrix.fromBlocks (1 + alphaShiftEigenvalues Lhat α l • ΦtildeP.map Complex.ofReal)
    (ΨtildeP.map Complex.ofReal) (-(ΨtildeQ.map Complex.ofReal))
    (1 + star (alphaShiftEigenvalues Lhat α l) • ΦtildeQ.map Complex.ofReal)
theorem paraOptModeMatrix_def (Lhat : ℕ) [NeZero Lhat] {M : ℕ} (α : ℂ)
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ) (l : Fin Lhat) :
    paraOptModeMatrix Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ l = Matrix.fromBlocks
      (1 + alphaShiftEigenvalues Lhat α l • ΦtildeP.map Complex.ofReal) (ΨtildeP.map Complex.ofReal)
      (-(ΨtildeQ.map Complex.ofReal))
      (1 + star (alphaShiftEigenvalues Lhat α l) • ΦtildeQ.map Complex.ofReal) := by rfl
/-- General parallel FFT inversion routine for `P(α)⁻¹ [v; w]` when `‖α‖ = 1`. -/
noncomputable def paraOptPrecondSolveGeneral (Lhat : ℕ) [NeZero Lhat] {M : ℕ} (α : ℂ)
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ)
    (v w : Fin Lhat × Fin M → ℂ) : (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℂ :=
  let U := Matrix.posDFTMatrix Lhat * Matrix.alphaScaleDiag Lhat α
  let IM := (1 : Matrix (Fin M) (Fin M) ℂ); let r₁ := (U ⊗ₖ IM) *ᵥ v; let s₁ := (U ⊗ₖ IM) *ᵥ w
  let sol : Fin Lhat → Fin M ⊕ Fin M → ℂ := fun l ↦
    (paraOptModeMatrix Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ l)⁻¹ *ᵥ
      Sum.elim (fun m ↦ r₁ (l, m)) (fun m ↦ s₁ (l, m))
  Sum.elim ((Uᴴ ⊗ₖ IM) *ᵥ fun p ↦ sol p.1 (Sum.inl p.2))
    ((Uᴴ ⊗ₖ IM) *ᵥ fun p ↦ sol p.1 (Sum.inr p.2))
/-- Two-phase block-triangular parallel FFT solver for `P(α)⁻¹ [v; w]` (`Ψ̃_Q = 0`, `α ≠ 0`). -/
noncomputable def paraOptPrecondSolveTriangular (Lhat : ℕ) [NeZero Lhat] {M : ℕ} (α : ℂ)
    (ΦtildeP ΦtildeQ ΨtildeP : Matrix (Fin M) (Fin M) ℝ)
    (v w : Fin Lhat × Fin M → ℂ) : (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℂ :=
  let d := alphaShiftEigenvalues Lhat α; let F := Matrix.posDFTMatrix Lhat
  let G := Matrix.alphaScaleDiag Lhat α; let IM := (1 : Matrix (Fin M) (Fin M) ℂ)
  let s₁ := ((F * (Gᴴ)⁻¹) ⊗ₖ IM) *ᵥ w
  let s₂ : Fin Lhat × Fin M → ℂ := fun p ↦
    ((1 + star (d p.1) • ΦtildeQ.map Complex.ofReal)⁻¹ *ᵥ fun m ↦ s₁ (p.1, m)) p.2
  let z := ((Gᴴ * Fᴴ) ⊗ₖ IM) *ᵥ s₂
  let r₂ := ((F * G) ⊗ₖ IM) *ᵥ (v - ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ
    ΨtildeP.map Complex.ofReal) *ᵥ z)
  let r₃ : Fin Lhat × Fin M → ℂ := fun p ↦
    ((1 + d p.1 • ΦtildeP.map Complex.ofReal)⁻¹ *ᵥ fun m ↦ r₂ (p.1, m)) p.2
  Sum.elim (((G⁻¹ * Fᴴ) ⊗ₖ IM) *ᵥ r₃) z
private lemma matrix_inv_conj_eq_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L P R D : Matrix ι ι ℂ} (hRL : R * L = 1) (hconj : L * P * R = D) (hD : IsUnit D) :
    P⁻¹ = R * D⁻¹ * L :=
  Matrix.inv_eq_right_inv <| by
    calc P * (R * D⁻¹ * L) = (R * L) * P * (R * D⁻¹ * L) := by rw [hRL, Matrix.one_mul]
      _ = R * ((L * P * R) * D⁻¹) * L := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hconj, Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD),
          Matrix.mul_one, hRL]
private lemma matrix_inv_conj_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L P R D : Matrix ι ι ℂ} (hLR : L * R = 1) (hRL : R * L = 1) (hconj : L * P * R = D) :
    P⁻¹ = R * D⁻¹ * L := by
  by_cases hD : IsUnit D.det
  · exact matrix_inv_conj_eq_of_isUnit hRL hconj ((Matrix.isUnit_iff_isUnit_det D).mpr hD)
  · have hPnd : ¬ IsUnit P.det := fun hP ↦ hD <| by
      rw [← hconj, Matrix.det_mul, Matrix.det_mul]
      exact (((Matrix.isUnit_iff_isUnit_det L).mp ⟨⟨L, R, hLR, hRL⟩, rfl⟩).mul hP).mul
        ((Matrix.isUnit_iff_isUnit_det R).mp ⟨⟨R, L, hRL, hLR⟩, rfl⟩)
    rw [Matrix.inv_def, Ring.inverse_non_unit _ hPnd, zero_smul, Matrix.inv_def,
      Ring.inverse_non_unit _ hD, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
private lemma kron_one_conj_add {N M : ℕ} {A B C D : Matrix (Fin N) (Fin N) ℂ}
    (Φ : Matrix (Fin M) (Fin M) ℂ) (hAB : A * B = 1) (hADB : A * D * B = C) :
    (A ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ
        (1 : Matrix (Fin M) (Fin M) ℂ) + D ⊗ₖ Φ) * (B ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) =
      (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) + C ⊗ₖ Φ := by
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, hAB, hADB, Matrix.mul_one]
private lemma diag_block_kron_mul_one {N M : ℕ} {A B C D : Matrix (Fin N) (Fin N) ℂ}
    (hAC : A * C = 1) (hBD : B * D = 1) :
    Matrix.fromBlocks (A ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) 0 0 (B ⊗ₖ
        (1 : Matrix (Fin M) (Fin M) ℂ)) * Matrix.fromBlocks (C ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ))
        0 0 (D ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) = 1 := by
  rw [Matrix.fromBlocks_multiply]; simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hAC, hBD, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.fromBlocks_one]
/-- Preconditioner invertibility (`‖α‖ = 1`): `P(α)` is nonsingular iff every `H_l` is. -/
theorem isUnit_paraOptPreconditioner_iff_of_norm_eq_one (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {α : ℂ} (hα : ‖α‖ = 1) (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ) :
    IsUnit (paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ) ↔
      ∀ l : Fin Lhat, IsUnit (paraOptModeMatrix Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ l) := by
  rw [paraOptPreconditioner_def, alphaShiftNeg_eq_alphaCirculant]
  simpa only [paraOptModeMatrix_def, alphaShiftEigenvalues_def] using
    Matrix.isUnit_alphaCirculant_coupled_kronecker_iff (alphaShiftFirstCol Lhat α) hα
      (ΦtildeP.map Complex.ofReal) (ΦtildeQ.map Complex.ofReal)
      (ΨtildeP.map Complex.ofReal) (ΨtildeQ.map Complex.ofReal)
/-- General matrix inverse factorization when `‖α‖ = 1`: `P(α)⁻¹` factors via `Wᴴ Dblk⁻¹ W`. -/
theorem inv_paraOptPreconditioner_general_eq (Lhat : ℕ) [NeZero Lhat] {M : ℕ} {α : ℂ}
    (hα : ‖α‖ = 1) (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ) :
    let U := Matrix.posDFTMatrix Lhat * Matrix.alphaScaleDiag Lhat α
    let d := alphaShiftEigenvalues Lhat α
    let Dblk := Matrix.fromBlocks ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ
        (1 : Matrix (Fin M) (Fin M) ℂ) + Matrix.diagonal d ⊗ₖ ΦtildeP.map Complex.ofReal)
      ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ ΨtildeP.map Complex.ofReal)
      (-((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ ΨtildeQ.map Complex.ofReal))
      ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) +
        Matrix.diagonal (star d) ⊗ₖ ΦtildeQ.map Complex.ofReal)
    (paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ)⁻¹ =
      Matrix.fromBlocks (Uᴴ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) 0 0
          (Uᴴ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) * Dblk⁻¹ * Matrix.fromBlocks
          (U ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) 0 0 (U ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  intro U d Dblk
  have h1 := Matrix.posDFTMatrix_mul_alphaScaleDiag_mul_conjTranspose_self (N := Lhat) hα
  have h2 := Matrix.posDFTMatrix_mul_alphaScaleDiag_conjTranspose_mul_self (N := Lhat) hα
  refine matrix_inv_conj_eq (diag_block_kron_mul_one (M := M) h1 h1)
    (diag_block_kron_mul_one (M := M) h2 h2) ?_
  rw [paraOptPreconditioner_def, alphaShiftNeg_eq_alphaCirculant]
  exact Matrix.alphaCirculant_coupled_kronecker_conj (alphaShiftFirstCol Lhat α) hα
    (ΦtildeP.map Complex.ofReal) (ΦtildeQ.map Complex.ofReal)
    (ΨtildeP.map Complex.ofReal) (ΨtildeQ.map Complex.ofReal)
/-- Correctness of the general FFT solve: computes `P(α)⁻¹ *ᵥ Sum.elim v w`. -/
theorem paraOptPrecondSolveGeneral_eq_inv_mulVec (Lhat : ℕ) [NeZero Lhat] {M : ℕ} {α : ℂ}
    (hα : ‖α‖ = 1) (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ)
    (hH : ∀ l : Fin Lhat, IsUnit (paraOptModeMatrix Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ l))
    (v w : Fin Lhat × Fin M → ℂ) :
    paraOptPrecondSolveGeneral Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ v w =
      (paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ)⁻¹ *ᵥ Sum.elim v w := by
  rw [paraOptPrecondSolveGeneral, paraOptPreconditioner_def, alphaShiftNeg_eq_alphaCirculant]
  exact (Matrix.inv_alphaCirculant_coupled_kronecker_mulVec (alphaShiftFirstCol Lhat α) hα
    (ΦtildeP.map Complex.ofReal) (ΦtildeQ.map Complex.ofReal)
    (ΨtildeP.map Complex.ofReal) (ΨtildeQ.map Complex.ofReal) hH v w).symm
/-- Block-triangular invertibility (`Ψ̃_Q = 0`, `α ≠ 0`): `P(α)` is invertible iff all diagonal
mode blocks `I + d_l(α) Φ̃_P` and `I + d_l(α)* Φ̃_Q` are invertible. -/
theorem isUnit_paraOptPreconditioner_triangular_iff (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {α : ℂ} (hα : α ≠ 0) (ΦtildeP ΦtildeQ ΨtildeP : Matrix (Fin M) (Fin M) ℝ) :
    IsUnit (paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP 0) ↔
      (∀ l : Fin Lhat, IsUnit (1 + alphaShiftEigenvalues Lhat α l • ΦtildeP.map Complex.ofReal)) ∧
        (∀ l : Fin Lhat,
          IsUnit (1 + star (alphaShiftEigenvalues Lhat α l) • ΦtildeQ.map Complex.ofReal)) := by
  rw [paraOptPreconditioner_def,
    show ((0 : Matrix (Fin M) (Fin M) ℝ).map Complex.ofReal) = 0 by simp,
    Matrix.kronecker_zero, neg_zero, alphaShiftNeg_eq_alphaCirculant]
  simpa only [alphaShiftEigenvalues_def] using
    Matrix.isUnit_alphaCirculant_triangular_kronecker_iff (alphaShiftFirstCol Lhat α) hα
      (ΦtildeP.map Complex.ofReal) (ΦtildeQ.map Complex.ofReal) (ΨtildeP.map Complex.ofReal)
/-- Block-triangular inverse factorization when `Ψ̃_Q = 0` and `α ≠ 0`. -/
theorem inv_paraOptPreconditioner_triangular_eq (Lhat : ℕ) [NeZero Lhat] {M : ℕ} {α : ℂ}
    (hα : α ≠ 0) (ΦtildeP ΦtildeQ ΨtildeP : Matrix (Fin M) (Fin M) ℝ)
    (hP : ∀ l : Fin Lhat, IsUnit (1 + alphaShiftEigenvalues Lhat α l • ΦtildeP.map Complex.ofReal))
    (hQ : ∀ l : Fin Lhat,
      IsUnit (1 + star (alphaShiftEigenvalues Lhat α l) • ΦtildeQ.map Complex.ofReal)) :
    let d := alphaShiftEigenvalues Lhat α
    let F := Matrix.posDFTMatrix Lhat; let G := Matrix.alphaScaleDiag Lhat α
    let T := Matrix.fromBlocks ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ
        (1 : Matrix (Fin M) (Fin M) ℂ) + Matrix.diagonal d ⊗ₖ ΦtildeP.map Complex.ofReal)
      ((F * G * Gᴴ * Fᴴ) ⊗ₖ ΨtildeP.map Complex.ofReal) 0
      ((1 : Matrix (Fin Lhat) (Fin Lhat) ℂ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) +
        Matrix.diagonal (star d) ⊗ₖ ΦtildeQ.map Complex.ofReal)
    (paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP 0)⁻¹ =
      Matrix.fromBlocks ((G⁻¹ * Fᴴ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) 0 0
          ((Gᴴ * Fᴴ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) * T⁻¹ * Matrix.fromBlocks
          ((F * G) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) 0 0
          ((F * (Gᴴ)⁻¹) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  intro d F G T; have hG := Matrix.isUnit_alphaScaleDiag (N := Lhat) hα
  have hGd := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hGsd := (Matrix.isUnit_iff_isUnit_det Gᴴ).mp ((Matrix.isUnit_conjTranspose G).mpr hG)
  have hFF := Matrix.posDFTMatrix_mul_conjTranspose_self Lhat
  have hF_F := Matrix.posDFTMatrix_conjTranspose_mul_self Lhat
  have hR_FG : (F * G) * (G⁻¹ * Fᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, Matrix.mul_nonsing_inv _ hGd, Matrix.one_mul, hFF]
  have hR_FGs : (F * (Gᴴ)⁻¹) * (Gᴴ * Fᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Gᴴ)⁻¹, Matrix.nonsing_inv_mul _ hGsd,
      Matrix.one_mul, hFF]
  refine matrix_inv_conj_eq_of_isUnit (diag_block_kron_mul_one (M := M)
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF_F, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hGd])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF_F, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hGsd])) ?_ ?_
  · rw [paraOptPreconditioner_def, show ((0 : Matrix (Fin M) (Fin M) ℝ).map Complex.ofReal) = 0 by
      simp, Matrix.kronecker_zero, neg_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    have hadj := congrArg Matrix.conjTranspose (alphaShiftNeg_diagonalization Lhat hα)
    simp only [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv] at hadj
    rw [kron_one_conj_add _ hR_FG (by
        rw [alphaShiftNeg_diagonalization Lhat hα, show (F * G) * ((G⁻¹ * Fᴴ) * Matrix.diagonal d
          * (F * G)) * (G⁻¹ * Fᴴ) = ((F * G) * (G⁻¹ * Fᴴ)) * Matrix.diagonal d * ((F * G) *
          (G⁻¹ * Fᴴ)) by simp only [Matrix.mul_assoc], hR_FG, Matrix.one_mul, Matrix.mul_one]),
      kron_one_conj_add _ hR_FGs (by
        rw [hadj, show (F * (Gᴴ)⁻¹) * ((Gᴴ * Fᴴ) * (Matrix.diagonal (star d) * (F * (Gᴴ)⁻¹))) *
          (Gᴴ * Fᴴ) = ((F * (Gᴴ)⁻¹) * (Gᴴ * Fᴴ)) * Matrix.diagonal (star d) * ((F * (Gᴴ)⁻¹) *
          (Gᴴ * Fᴴ)) by simp only [Matrix.mul_assoc], hR_FGs, Matrix.one_mul, Matrix.mul_one]),
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, show F * G * (Gᴴ * Fᴴ) = F * G * Gᴴ * Fᴴ by simp only [Matrix.mul_assoc]]
  · rw [show T = _ from rfl, Matrix.isUnit_fromBlocks_zero₂₁]
    simp only [Matrix.one_kronecker_eq_blockDiagLeft, Matrix.diagonal_kronecker_eq_blockDiagLeft,
      ← Matrix.blockDiagLeft_add, Matrix.isUnit_blockDiagLeft_iff]; exact ⟨hP, hQ⟩
/-- Correctness of the block-triangular FFT solve (`Ψ̃_Q = 0`, `α ≠ 0`). -/
theorem paraOptPrecondSolveTriangular_eq_inv_mulVec (Lhat : ℕ) [NeZero Lhat] {M : ℕ} {α : ℂ}
    (hα : α ≠ 0) (ΦtildeP ΦtildeQ ΨtildeP : Matrix (Fin M) (Fin M) ℝ)
    (hP : ∀ l : Fin Lhat, IsUnit (1 + alphaShiftEigenvalues Lhat α l • ΦtildeP.map Complex.ofReal))
    (hQ : ∀ l : Fin Lhat,
      IsUnit (1 + star (alphaShiftEigenvalues Lhat α l) • ΦtildeQ.map Complex.ofReal))
    (v w : Fin Lhat × Fin M → ℂ) :
    paraOptPrecondSolveTriangular Lhat α ΦtildeP ΦtildeQ ΨtildeP v w =
      (paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP 0)⁻¹ *ᵥ Sum.elim v w := by
  rw [paraOptPrecondSolveTriangular, paraOptPreconditioner_def,
    show ((0 : Matrix (Fin M) (Fin M) ℝ).map Complex.ofReal) = 0 by simp,
    Matrix.kronecker_zero, neg_zero, alphaShiftNeg_eq_alphaCirculant]
  exact (Matrix.inv_alphaCirculant_triangular_kronecker_mulVec (alphaShiftFirstCol Lhat α) hα
    (ΦtildeP.map Complex.ofReal) (ΦtildeQ.map Complex.ofReal) (ΨtildeP.map Complex.ofReal)
    hP hQ v w).symm
end AlphaCirculantPreconditioner

/-! ### Section 4.4: Solving the smaller mode systems `H_l` -/
section SmallerModeSystems
private lemma mulVec_ofReal_complex_split {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → ℂ) :
    (A.map Complex.ofReal) *ᵥ v = (fun m ↦ Complex.ofReal ((A *ᵥ fun j ↦ (v j).re) m) +
        Complex.I * Complex.ofReal ((A *ᵥ fun j ↦ (v j).im) m)) := by
  ext m; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact Complex.ext (by simp [Complex.mul_re]) (by simp [Complex.mul_im])
/-- **Black-box mode evaluation** via complexified propagators `P̃_ℂ, Q̃_ℂ`. -/
theorem paraOptModeMatrix_mulVec_blackBox (Lhat : ℕ) [NeZero Lhat] {M : ℕ} (α : ℂ)
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ) (bP bQ : Fin M → ℂ)
    (PtildeC QtildeC : (Fin M → ℂ) → (Fin M → ℂ) → (Fin M → ℂ))
    (hP : ∀ y lam : Fin M → ℂ,
      PtildeC y lam = ΦtildeP.map Complex.ofReal *ᵥ y - ΨtildeP.map Complex.ofReal *ᵥ lam + bP)
    (hQ : ∀ y lam : Fin M → ℂ,
      QtildeC y lam = ΨtildeQ.map Complex.ofReal *ᵥ y + ΦtildeQ.map Complex.ofReal *ᵥ lam + bQ)
    (l : Fin Lhat) (x z : Fin M → ℂ) :
    paraOptModeMatrix Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ l *ᵥ Sum.elim x z =
      Sum.elim (x + PtildeC (alphaShiftEigenvalues Lhat α l • x) (-z) - PtildeC 0 0)
        (z + QtildeC (-x) (star (alphaShiftEigenvalues Lhat α l) • z) - QtildeC 0 0) := by
  rw [paraOptModeMatrix_def, Matrix.fromBlocks_mulVec, hP, hP, hQ, hQ]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.mulVec_zero, sub_zero, zero_add,
    Matrix.mulVec_smul, Matrix.mulVec_neg]
  congr 1 <;> abel
/-- **Real-and-imaginary black-box evaluation** via real affine propagators `P̃, Q̃`. -/
theorem paraOptModeMatrix_mulVec_blackBox_real_imag (Lhat : ℕ) [NeZero Lhat] {M : ℕ} (α : ℂ)
    (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ) (bP bQ : Fin M → ℝ)
    (Ptilde Qtilde : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (hP : IsAffineForwardPropagator ΦtildeP ΨtildeP bP Ptilde)
    (hQ : IsAffineAdjointPropagator ΦtildeQ ΨtildeQ bQ Qtilde) (l : Fin Lhat) (x z : Fin M → ℂ) :
    let d := alphaShiftEigenvalues Lhat α l; let u := d • x; let w := star d • z
    let pRe := Ptilde (fun m ↦ (u m).re) (fun m ↦ -(z m).re) - Ptilde 0 0
    let pIm := Ptilde (fun m ↦ (u m).im) (fun m ↦ -(z m).im) - Ptilde 0 0
    let qRe := Qtilde (fun m ↦ -(x m).re) (fun m ↦ (w m).re) - Qtilde 0 0
    let qIm := Qtilde (fun m ↦ -(x m).im) (fun m ↦ (w m).im) - Qtilde 0 0
    paraOptModeMatrix Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ l *ᵥ Sum.elim x z =
      Sum.elim (fun m ↦ x m + (pRe m : ℂ) + Complex.I * (pIm m : ℂ))
        (fun m ↦ z m + (qRe m : ℂ) + Complex.I * (qIm m : ℂ)) := by
  intro d u w pRe pIm qRe qIm
  have hP' := (isAffineForwardPropagator_iff _ _ _ _).mp hP
  have hQ' := (isAffineAdjointPropagator_iff _ _ _ _).mp hQ
  rw [paraOptModeMatrix_def, Matrix.fromBlocks_mulVec]; ext (m | m)
  · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, pRe, pIm, Pi.sub_apply, hP', Matrix.mulVec_zero,
      sub_zero, zero_add, show (fun j ↦ -(z j).re) = -(fun j ↦ (z j).re) from rfl,
      show (fun j ↦ -(z j).im) = -(fun j ↦ (z j).im) from rfl, Matrix.mulVec_neg, sub_neg_eq_add]
    rw [← Matrix.mulVec_smul (ΦtildeP.map Complex.ofReal) d x,
      mulVec_ofReal_complex_split ΦtildeP u, mulVec_ofReal_complex_split ΨtildeP z]; push_cast; ring
  · simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Pi.neg_apply, qRe, qIm,
      Pi.sub_apply, hQ', Matrix.mulVec_zero, zero_add, show (fun j ↦ -(x j).re) =
      -(fun j ↦ (x j).re) from rfl, show (fun j ↦ -(x j).im) = -(fun j ↦ (x j).im) from rfl,
      Matrix.mulVec_neg]
    rw [← Matrix.mulVec_smul (ΦtildeQ.map Complex.ofReal) (star d) z,
      mulVec_ofReal_complex_split ΨtildeQ x, mulVec_ofReal_complex_split ΦtildeQ w]; push_cast; ring
/-- Explicit one-step implicit Euler coarse blocks for tracking ParaOpt. -/
theorem trackingOneStepIE_coarse_blocks {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosDef)
    {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (γ : ℝ) :
    spectralMapMatrix hK (fun σ ↦ trackingIEPhi 1 ΔT σ γ) = (1 + ΔT • K)⁻¹ ∧
      spectralMapMatrix hK (fun σ ↦ trackingIEPsi 1 ΔT σ γ) =
        trackingHatGamma ΔT γ • (1 + ΔT • K)⁻¹ :=
  ⟨spectralMapMatrix_trackingIEPhi_one hK hΔT γ, spectralMapMatrix_trackingIEPsi_one hK hΔT γ⟩
private lemma map_ofReal_mul {M : ℕ} (X Y : Matrix (Fin M) (Fin M) ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]
private lemma complex_matrix_inv_map_ofReal {M : ℕ} {V : Matrix (Fin M) (Fin M) ℝ} (hV : IsUnit V) :
    (V⁻¹).map Complex.ofReal = (V.map Complex.ofReal)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  have hm := congrArg (Matrix.map · Complex.ofReal)
    (Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV))
  rw [map_ofReal_mul] at hm; rwa [show (1 : Matrix (Fin M) (Fin M) ℝ).map Complex.ofReal = 1
    from by ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]] at hm
/-- **Cleared one-step implicit Euler mode system** (`Φ̃ = Z0⁻¹`, `Ψ̃ = γ̂ Z0⁻¹`). -/
theorem paraOptModeMatrix_trackingIE1_mulVec_iff (Lhat : ℕ) [NeZero Lhat] {M : ℕ} (α : ℂ)
    (l : Fin Lhat) (Z0 : Matrix (Fin M) (Fin M) ℝ) (hZ0 : IsUnit Z0) (γhat : ℝ)
    (r₂ s₂ r₁ s₁ : Fin M → ℂ) :
    let Φtilde := Z0⁻¹; let Ψtilde := γhat • Z0⁻¹
    let Z := Z0.map Complex.ofReal; let d := alphaShiftEigenvalues Lhat α l
    paraOptModeMatrix Lhat α Φtilde Φtilde Ψtilde Ψtilde l *ᵥ Sum.elim r₂ s₂ = Sum.elim r₁ s₁ ↔
      Matrix.fromBlocks (Z + d • 1) ((γhat : ℂ) • 1) (-((γhat : ℂ) • 1)) (Z + star d • 1) *ᵥ
          Sum.elim r₂ s₂ = Sum.elim (Z *ᵥ r₁) (Z *ᵥ s₁) := by
  intro Φtilde Ψtilde Z d; have hZ : IsUnit Z := hZ0.map (RingHom.mapMatrix Complex.ofRealHom)
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hΦC : Φtilde.map Complex.ofReal = Z⁻¹ := complex_matrix_inv_map_ofReal hZ0
  let L := Matrix.fromBlocks Z 0 0 Z
  have hLdet : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det L).mp ((Matrix.isUnit_fromBlocks_zero₂₁).mpr ⟨hZ, hZ⟩)
  rw [← show L *ᵥ Sum.elim r₁ s₁ = Sum.elim (Z *ᵥ r₁) (Z *ᵥ s₁) by
      simp [L, Matrix.fromBlocks_mulVec],
    ← show L * paraOptModeMatrix Lhat α Φtilde Φtilde Ψtilde Ψtilde l =
      Matrix.fromBlocks (Z + d • 1) ((γhat : ℂ) • 1) (-((γhat : ℂ) • 1)) (Z + star d • 1) from by
      rw [paraOptModeMatrix_def, hΦC, show Ψtilde.map Complex.ofReal = (γhat : ℂ) • Z⁻¹ from by
          rw [← hΦC]; ext i j; simp [Ψtilde, Φtilde], Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_neg,
        smul_zero, neg_zero, add_zero, zero_add, Matrix.mul_nonsing_inv Z hZdet]; rfl,
    ← Matrix.mulVec_mulVec]
  refine ⟨fun h ↦ congrArg (L *ᵥ ·) h, fun h ↦ ?_⟩
  have hinv := congrArg (L⁻¹ *ᵥ ·) h
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hLdet, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hLdet, Matrix.one_mulVec] at hinv
end SmallerModeSystems

/-! ### Section 4.5: Preconditioned spectrum clustering and unconditional invertibility -/
section PreconditionedSpectrumClustering
/-- **Distinct preconditioned eigenvalue bound**: `P(α)⁻¹ Ã` has `≤ 2 M` eigenvalues `≠ 1`. -/
theorem ncard_spectrum_precond_affineSystem_diff_one_le (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {α : ℂ} (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat : Matrix (Fin M) (Fin M) ℝ)
    (hP : IsUnit (paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ)) :
    (spectrum ℂ ((paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ)⁻¹ *
      (affineSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat).map Complex.ofReal) \
      {1}).ncard ≤ 2 * M :=
  (Matrix.ncard_spectrum_inv_mul_diff_one_le hP).trans
    (rank_affineSystemMatrix_sub_preconditioner_le Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat)
/-- **Multiplicity-counted preconditioned eigenvalue bound**: `≤ 2 M` roots of `charpoly` `≠ 1`. -/
theorem card_filter_ne_one_roots_charpoly_precond_affineSystem_le (Lhat : ℕ) [NeZero Lhat]
    {M : ℕ} {α : ℂ} (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat : Matrix (Fin M) (Fin M) ℝ)
    (hP : IsUnit (paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ)) :
    ((((Matrix.charpoly ((paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ)⁻¹ *
      (affineSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat).map
        Complex.ofReal)).roots).filter (· ≠ 1))).card ≤ 2 * M :=
  (Matrix.card_filter_ne_one_roots_charpoly_inv_mul_le hP).trans
    (rank_affineSystemMatrix_sub_preconditioner_le Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat)
/-- Algebraic multiplicity lower bound at `1`: `2 L̂ M - 2 M ≤ rootMultiplicity 1`. -/
theorem sub_two_mul_le_rootMultiplicity_precond_affineSystem_one (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {α : ℂ} (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat : Matrix (Fin M) (Fin M) ℝ)
    (hP : IsUnit (paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ)) :
    2 * Lhat * M - 2 * M ≤ (Matrix.charpoly ((paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP
      ΨtildeQ)⁻¹ * (affineSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat).map
        Complex.ofReal)).rootMultiplicity 1 := by
  have h1 := Matrix.sub_rank_le_rootMultiplicity_charpoly_one
    (A := (affineSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat).map Complex.ofReal) hP
  have hrk := rank_affineSystemMatrix_sub_preconditioner_le Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ
    dQhat
  rw [show Fintype.card ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) = 2 * Lhat * M by
    simp [Fintype.card_sum]; ring] at h1; omega
/-- Geometric multiplicity lower bound at `1`: `2 L̂ M - 2 M ≤ finrank (eigenspace 1)`. -/
theorem two_mul_sub_le_finrank_eigenspace_precond_affineSystem_one (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {α : ℂ} (ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat : Matrix (Fin M) (Fin M) ℝ)
    (hP : IsUnit (paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ)) :
    2 * Lhat * M - 2 * M ≤ Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin'
      ((paraOptPreconditioner Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ)⁻¹ * (affineSystemMatrix Lhat
        ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat).map Complex.ofReal)) 1) := by
  have h1 := Matrix.finrank_eigenspace_inv_mul_one
    (A := (affineSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ dQhat).map Complex.ofReal) hP
  have hrk := rank_affineSystemMatrix_sub_preconditioner_le Lhat α ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ
    dQhat
  rw [h1, show Fintype.card ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) = 2 * Lhat * M by
    simp [Fintype.card_sum]; ring]; omega
private lemma complex_conj_diagonal_ofReal {M : ℕ} {V A : Matrix (Fin M) (Fin M) ℝ}
    (hV : IsUnit V) {a : Fin M → ℝ} (hA : V⁻¹ * A * V = Matrix.diagonal a) :
    (V.map Complex.ofReal)⁻¹ * A.map Complex.ofReal * V.map Complex.ofReal =
      Matrix.diagonal fun m ↦ (a m : ℂ) := by
  have hm := congrArg (Matrix.map · Complex.ofReal) hA
  rw [map_ofReal_mul, map_ofReal_mul, complex_matrix_inv_map_ofReal hV] at hm
  rw [hm]; ext i j; by_cases hij : i = j <;> simp [hij]
private lemma isUnit_of_mul_conj_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W Winv X Y : Matrix ι ι ℂ} (hWW : W * Winv = 1) (hWW' : Winv * W = 1)
    (hconj : Winv * X * W = Y) (hY : IsUnit Y) : IsUnit X := by
  rw [show X = W * Y * Winv from by
    rw [← hconj, show W * (Winv * X * W) * Winv = (W * Winv) * X * (W * Winv) by
      simp only [Matrix.mul_assoc], hWW, Matrix.one_mul, Matrix.mul_one]]
  exact IsUnit.mul (IsUnit.mul ⟨⟨W, Winv, hWW, hWW'⟩, rfl⟩ hY) ⟨⟨Winv, W, hWW', hWW⟩, rfl⟩
private lemma isUnit_tracking_scalar_mode_block {d : ℂ} (hd : ‖d‖ = 1) {φ ψ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    IsUnit (Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 ↦ 1 + d * (φ : ℂ))
      (Matrix.diagonal fun _ : Fin 1 ↦ (ψ : ℂ)) (-(Matrix.diagonal fun _ : Fin 1 ↦ (ψ : ℂ)))
      (Matrix.diagonal fun _ : Fin 1 ↦ 1 + star d * (φ : ℂ))) := by
  let a := 1 + d * (φ : ℂ); let b := (ψ : ℂ); let c := 1 + star d * (φ : ℂ)
  have hdd : d * star d = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd, one_pow,
      Complex.ofReal_one]
  have hdre : -1 ≤ d.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm d)).1]
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
    ⟨fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0, Sum.elim (fun _ ↦ 0) (fun _ ↦ 1),
      fun i ↦ by fin_cases i <;> rfl, fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl⟩
  rw [← Matrix.isUnit_submatrix_equiv e e, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two,
    isUnit_iff_ne_zero]
  simpa [e, a, b, c, sub_eq_add_neg, sq] using show a * c + b ^ 2 ≠ 0 from
    (show a * c + b ^ 2 = ((1 + 2 * d.re * φ + φ ^ 2 + ψ ^ 2 : ℝ) : ℂ) by
      rw [show a * c + b ^ 2 = 1 + (d + star d) * (φ : ℂ) + (d * star d) * (φ : ℂ) ^ 2 + b ^ 2
        from by simp only [a, b, c]; ring, hdd, show d + star d = ((2 * d.re : ℝ) : ℂ) from
        Complex.ext (by simp [RCLike.star_def, two_mul]) (by simp [RCLike.star_def])]
      push_cast; ring) ▸ Complex.ofReal_ne_zero.mpr
        (by nlinarith [sq_nonneg ψ, sq_pos_of_pos (show 0 < 1 - φ by linarith)])
private lemma isUnit_paraOptModeMatrix_of_diag {Lhat : ℕ} [NeZero Lhat] {M : ℕ} {α : ℂ}
    (hα : ‖α‖ = 1) {V Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ} (hV : IsUnit V)
    {φtilde ψtilde : Fin M → ℝ} (hΦ : V⁻¹ * Φtilde * V = Matrix.diagonal φtilde)
    (hΨ : V⁻¹ * Ψtilde * V = Matrix.diagonal ψtilde)
    (hφ0 : ∀ m : Fin M, 0 < φtilde m) (hφ1 : ∀ m : Fin M, φtilde m < 1) (l : Fin Lhat) :
    IsUnit (paraOptModeMatrix Lhat α Φtilde Φtilde Ψtilde Ψtilde l) := by
  let VC : Matrix (Fin M) (Fin M) ℂ := V.map Complex.ofReal
  have hVCdet : IsUnit VC.det :=
    (Matrix.isUnit_iff_isUnit_det VC).mp (hV.map (RingHom.mapMatrix Complex.ofRealHom))
  have hΦC := complex_conj_diagonal_ofReal hV hΦ; have hΨC := complex_conj_diagonal_ofReal hV hΨ
  let d := alphaShiftEigenvalues Lhat α l; let W := Matrix.fromBlocks VC 0 0 VC
  let Winv := Matrix.fromBlocks VC⁻¹ 0 0 VC⁻¹
  let Dmat := Matrix.fromBlocks (Matrix.diagonal fun m ↦ 1 + d * (φtilde m : ℂ))
    (Matrix.diagonal fun m ↦ (ψtilde m : ℂ)) (-(Matrix.diagonal fun m ↦ (ψtilde m : ℂ)))
    (Matrix.diagonal fun m ↦ 1 + star d * (φtilde m : ℂ))
  let e : Fin M ⊕ Fin M ≃ Fin M × (Fin 1 ⊕ Fin 1) :=
    (Equiv.sumCongr (Equiv.prodUnique (Fin M) (Fin 1)).symm
      (Equiv.prodUnique (Fin M) (Fin 1)).symm).trans
      (Equiv.prodSumDistrib (Fin M) (Fin 1) (Fin 1)).symm
  refine isUnit_of_mul_conj_isUnit (W := W) (Winv := Winv) (Y := Dmat)
    (by simp [W, Winv, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv VC hVCdet,
      Matrix.fromBlocks_one])
    (by simp [W, Winv, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul VC hVCdet,
      Matrix.fromBlocks_one]) ?_ ((Matrix.isUnit_submatrix_equiv e.symm e.symm).mp ?_)
  · rw [show W = _ from rfl, show Winv = _ from rfl, paraOptModeMatrix_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, hΨC, by rw [Matrix.mul_neg, Matrix.neg_mul, hΨC], ?_⟩ <;>
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.nonsing_inv_mul VC hVCdet,
        Matrix.mul_smul, Matrix.smul_mul, hΦC]
      ext i j; by_cases hij : i = j <;> simp [d, hij]
  · rw [← Matrix.reindex_apply, show Matrix.reindex e e Dmat = Matrix.blockDiagLeft (fun m ↦
      Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 ↦ 1 + d * (φtilde m : ℂ))
        (Matrix.diagonal fun _ : Fin 1 ↦ (ψtilde m : ℂ))
        (-(Matrix.diagonal fun _ : Fin 1 ↦ (ψtilde m : ℂ)))
        (Matrix.diagonal fun _ : Fin 1 ↦ 1 + star d * (φtilde m : ℂ))) from by
      ext ⟨m, s⟩ ⟨m', s'⟩; rcases s with j | j <;> rcases s' with j' | j' <;> fin_cases j <;>
        fin_cases j' <;> · simp only [Dmat, e, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.prodSumDistrib,
          Equiv.sumCongr_apply, Matrix.blockDiagLeft_apply]; by_cases hm : m = m' <;> simp [hm],
      Matrix.isUnit_blockDiagLeft_iff]
    exact fun m ↦ isUnit_tracking_scalar_mode_block (alphaShiftEigenvalues_norm_eq_one Lhat hα l)
      (hφ0 m) (hφ1 m)
/-- **Unconditional tracking preconditioner invertibility**: `P(α)` is nonsingular for
simultaneously diagonalizable tracking coarse propagators (`0 < φ̃_m < 1`, `‖α‖ = 1`). -/
theorem isUnit_paraOptPreconditioner_tracking_admissible (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {α : ℂ} (hα : ‖α‖ = 1) {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPropagator (φtilde m) (ψtilde m)) :
    IsUnit (paraOptPreconditioner Lhat α Φtilde Φtilde Ψtilde Ψtilde) := by
  rcases (isSimultaneousEigenbasis_iff ..).mp hsim with ⟨hV, _, _, _, hΦ, hΨ⟩
  rw [isUnit_paraOptPreconditioner_iff_of_norm_eq_one Lhat hα]
  exact fun l ↦ isUnit_paraOptModeMatrix_of_diag hα hV hΦ hΨ
    (fun m ↦ ((isAdmissibleModalPropagator_iff ..).mp (hadm m)).1)
    (fun m ↦ ((isAdmissibleModalPropagator_iff ..).mp (hadm m)).2.1) l
/-- **Unconditional tracking spectrum clustering (`‖α‖ = 1`)**: `P(α)⁻¹ Ã` has `≤ 2 M`
eigenvalues `≠ 1`. -/
theorem ncard_spectrum_precond_tracking_admissible_diff_one_le (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {α : ℂ} (hα : ‖α‖ = 1) {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPropagator (φtilde m) (ψtilde m)) :
    (spectrum ℂ ((paraOptPreconditioner Lhat α Φtilde Φtilde Ψtilde Ψtilde)⁻¹ *
      (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde).map Complex.ofReal) \
      {1}).ncard ≤ 2 * M := by
  rw [trackingSystemMatrix_def]
  exact ncard_spectrum_precond_affineSystem_diff_one_le Lhat Φtilde Φtilde Ψtilde Ψtilde Ψtilde
    (isUnit_paraOptPreconditioner_tracking_admissible Lhat hα hsim hadm)
/-- **Concrete one-step implicit-Euler tracking witness (`α = -1`)**. -/
theorem isUnit_paraOptPreconditioner_trackingIE1_neg_one (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosDef) {ΔT γ : ℝ} (hΔT : 0 < ΔT) (hγ : 0 < γ) :
    let Φtilde := (1 + ΔT • K)⁻¹; let Ψtilde := trackingHatGamma ΔT γ • (1 + ΔT • K)⁻¹
    IsUnit (paraOptPreconditioner Lhat (-1) Φtilde Φtilde Ψtilde Ψtilde) ∧
      (spectrum ℂ ((paraOptPreconditioner Lhat (-1) Φtilde Φtilde Ψtilde Ψtilde)⁻¹ *
        (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde).map Complex.ofReal) \
        {1}).ncard ≤ 2 * M := by
  intro Φtilde Ψtilde; have hsim := isSimultaneousEigenbasis_spectralMapMatrix hK
    (fun σ ↦ trackingIEPhi 1 ΔT σ γ) (fun σ ↦ trackingIEPsi 1 ΔT σ γ)
    (fun σ ↦ trackingIEPhi 1 ΔT σ γ) (fun σ ↦ trackingIEPsi 1 ΔT σ γ)
  rw [spectralMapMatrix_trackingIEPhi_one hK hΔT.le γ,
    spectralMapMatrix_trackingIEPsi_one hK hΔT.le γ] at hsim
  exact ⟨isUnit_paraOptPreconditioner_tracking_admissible Lhat (by simp) hsim fun m ↦
      isAdmissibleModalPropagator_trackingIE (le_refl 1) hΔT (hK.eigenvalues_pos m) hγ,
    ncard_spectrum_precond_tracking_admissible_diff_one_le Lhat (by simp) hsim fun m ↦
      isAdmissibleModalPropagator_trackingIE (le_refl 1) hΔT (hK.eigenvalues_pos m) hγ⟩
private lemma isUnit_one_add_smul_of_diag_eig_lt_one {M : ℕ} {d : ℂ} (hd : ‖d‖ ≤ 1)
    {V Φtilde : Matrix (Fin M) (Fin M) ℝ} (hV : IsUnit V) {φtilde : Fin M → ℝ}
    (hΦ : V⁻¹ * Φtilde * V = Matrix.diagonal φtilde)
    (hφ0 : ∀ m : Fin M, 0 < φtilde m) (hφ1 : ∀ m : Fin M, φtilde m < 1) :
    IsUnit (1 + d • Φtilde.map Complex.ofReal) := by
  let VC : Matrix (Fin M) (Fin M) ℂ := V.map Complex.ofReal
  have hVCdet : IsUnit VC.det :=
    (Matrix.isUnit_iff_isUnit_det VC).mp (hV.map (RingHom.mapMatrix Complex.ofRealHom))
  refine isUnit_of_mul_conj_isUnit (Matrix.mul_nonsing_inv VC hVCdet)
    (Matrix.nonsing_inv_mul VC hVCdet) (Y := Matrix.diagonal fun m ↦ 1 + d * (φtilde m : ℂ)) ?_ ?_
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.nonsing_inv_mul VC hVCdet,
      Matrix.mul_smul, Matrix.smul_mul, complex_conj_diagonal_ofReal hV hΦ]
    ext i j; by_cases hij : i = j <;> simp [hij]
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun m _ h0 ↦ ?_
    have h1 : ‖(1 : ℂ)‖ = ‖-(d * (φtilde m : ℂ))‖ := by rw [← eq_neg_of_add_eq_zero_left h0]
    rw [norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ0 m).le] at h1
    linarith [(mul_le_of_le_one_left (hφ0 m).le hd).trans_lt (hφ1 m)]
/-- **Unconditional terminal-cost preconditioner invertibility** (`Ψ̃_Q = 0`, `0 < φ̃_m < 1`,
`0 < ‖α‖ ≤ 1`). -/
theorem isUnit_paraOptPreconditioner_terminal_admissible (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {α : ℂ} (hα0 : 0 < ‖α‖) (hα1 : ‖α‖ ≤ 1)
    {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ} {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPropagator (φtilde m) (ψtilde m)) :
    IsUnit (paraOptPreconditioner Lhat α Φtilde Φtilde Ψtilde 0) := by
  rcases (isSimultaneousEigenbasis_iff ..).mp hsim with ⟨hV, _, _, _, hΦ, _⟩
  rw [isUnit_paraOptPreconditioner_triangular_iff Lhat (fun h ↦ by simp [h] at hα0)]
  exact ⟨fun l ↦ isUnit_one_add_smul_of_diag_eig_lt_one
      (norm_alphaShiftEigenvalues_le_one Lhat hα0 hα1 l) hV hΦ
      (fun m ↦ ((isAdmissibleModalPropagator_iff ..).mp (hadm m)).1)
      (fun m ↦ ((isAdmissibleModalPropagator_iff ..).mp (hadm m)).2.1),
    fun l ↦ isUnit_one_add_smul_of_diag_eig_lt_one
      (by rw [norm_star]; exact norm_alphaShiftEigenvalues_le_one Lhat hα0 hα1 l) hV hΦ
      (fun m ↦ ((isAdmissibleModalPropagator_iff ..).mp (hadm m)).1)
      (fun m ↦ ((isAdmissibleModalPropagator_iff ..).mp (hadm m)).2.1)⟩
/-- **Unconditional terminal-cost spectrum clustering (`0 < ‖α‖ ≤ 1`)**: `P(α)⁻¹ Ã_tc` has
`≤ 2 M` eigenvalues `≠ 1`. -/
theorem ncard_spectrum_precond_terminal_admissible_diff_one_le (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    {α : ℂ} (hα0 : 0 < ‖α‖) (hα1 : ‖α‖ ≤ 1)
    {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ} {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPropagator (φtilde m) (ψtilde m)) :
    (spectrum ℂ ((paraOptPreconditioner Lhat α Φtilde Φtilde Ψtilde 0)⁻¹ *
      (terminalSystemMatrix Lhat Φtilde Φtilde Ψtilde 0).map Complex.ofReal) \
      {1}).ncard ≤ 2 * M := by
  rw [terminalSystemMatrix_def]
  exact ncard_spectrum_precond_affineSystem_diff_one_le Lhat Φtilde Φtilde Ψtilde 0 1
    (isUnit_paraOptPreconditioner_terminal_admissible Lhat hα0 hα1 hsim hadm)
end PreconditionedSpectrumClustering
end Papers.arxiv_2304_09235
