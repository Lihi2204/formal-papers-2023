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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2304_09235.ModalDecomposition

/-!
# Linear Diffusive ParaOpt Propagators and Spectral Formulas (`arXiv:2304.09235v2`)

Formalizes the positive-definite operator functional calculus, Lemmas 3.1–3.5 from Section 3.1,
Appendices A.1–A.3, and the counterexample witnesses for Equation (2.2) and Lemma 3.4 of Bouillon,
Samaey, and Meerbergen, *Diagonalization-Based Preconditioners and Generalized Convergence Bounds
for ParaOpt* (`arXiv:2304.09235v2`), under standard Lean axioms.

## Main declarations

- `eigenbasisMatrix`, `spectralMapMatrix`, `isSimultaneousEigenbasis_spectralMapMatrix`,
  `spectralMapMatrix_resolvent`, `spectralMapMatrix_exp`, `isAffinePropagator_of_eigenmodes`:
  orthogonal diagonalization and spectral functional calculus on `hK : K.PosDef`.
- `trackingIEPhi`, `trackingIEPsi`, `trackingIE_subsystem_elimination`,
  `isAdmissibleModalPropagator_trackingIE`, `lemma3_1_tracking_ie_assumptions`: Lemma 3.1 and
  Appendix A.2 (`J`-step FOTD implicit Euler for tracking).
- `trackingExactC`, `trackingExactD`, `trackingExactPhi`, `trackingExactPsi`,
  `exp_trackingExactGenerator`, `trackingScalarODE_homogeneous_mexp`,
  `trackingExact_elimination_of_mexp`, `isAdmissibleModalPropagator_trackingExact`,
  `lemma3_2_tracking_exact_assumptions`: Lemma 3.2 and Appendices A.1, A.3.
- `terminalFDTOIEPhi`, `terminalFDTOIEPsi`, `terminalFOTDIEPhi`, `terminalFOTDIEPsi`,
  `printedTerminalFOTDIEPsi`, `terminalExactPhi`, `terminalExactPsi`, and Lemmas 3.3–3.5.
- `erratum1_eq2_2_swapped_QHat`, `erratum2_lemma3_4_counterexample`: Errata 1 and 2 witnesses.

## Source correspondence

- `src/conv/setting.tex`.
- `src/apdx-po-prop/phipsi.tex`, `prop-tr-ie.tex`, `prop-tr-ex.tex`.

## Formalization Notes

- Equation (2.2) (`src/paraopt/paraopt.tex:30-33`): swapped tracking/terminal branches
  (`erratum1_eq2_2_swapped_QHat`).
- Lemma 3.4, Equation (3.15) (`src/conv/setting.tex:185`): printed numerator uses single-step
  `1 - φ_τ²` in place of `J`-step `1 - φ²` (`erratum2_lemma3_4_counterexample`).
-/

public section

namespace Papers.arxiv_2304_09235

open scoped Matrix

variable {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}

/-! ### Positive-definite operator diagonalization and spectral functional calculus -/

section PosDefSpectral

/-- Orthogonal eigenvector matrix `V` of `hK : K.PosDef` (`V⁻¹ = Vᵀ`, `V⁻¹ K V = diag(σ)`). -/
noncomputable def eigenbasisMatrix (hK : K.PosDef) : Matrix (Fin M) (Fin M) ℝ :=
  (hK.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
theorem eigenbasisMatrix_def (hK : K.PosDef) :
    eigenbasisMatrix hK = (hK.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ) := by rfl
@[simp] theorem transpose_mul_eigenbasisMatrix (hK : K.PosDef) :
    (eigenbasisMatrix hK)ᵀ * eigenbasisMatrix hK = 1 := by
  rw [eigenbasisMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Unitary.coe_star_mul_self hK.isHermitian.eigenvectorUnitary
@[simp] theorem eigenbasisMatrix_mul_transpose (hK : K.PosDef) :
    eigenbasisMatrix hK * (eigenbasisMatrix hK)ᵀ = 1 := by
  rw [eigenbasisMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Unitary.coe_mul_star_self hK.isHermitian.eigenvectorUnitary
theorem isUnit_eigenbasisMatrix (hK : K.PosDef) : IsUnit (eigenbasisMatrix hK) := by
  exact ⟨⟨eigenbasisMatrix hK, (eigenbasisMatrix hK)ᵀ,
    eigenbasisMatrix_mul_transpose hK, transpose_mul_eigenbasisMatrix hK⟩, rfl⟩
@[simp] theorem inv_eigenbasisMatrix (hK : K.PosDef) :
    (eigenbasisMatrix hK)⁻¹ = (eigenbasisMatrix hK)ᵀ := by
  exact Matrix.inv_eq_left_inv (transpose_mul_eigenbasisMatrix hK)
theorem eigenbasisMatrix_conj_eq_diagonal (hK : K.PosDef) :
    (eigenbasisMatrix hK)⁻¹ * K * eigenbasisMatrix hK =
      Matrix.diagonal hK.isHermitian.eigenvalues := by
  have h := hK.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rwa [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← eigenbasisMatrix_def hK, ← inv_eigenbasisMatrix hK] at h

/-- Spectral functional calculus `f(K) := V diag(f ∘ σ) Vᵀ` on `hK : K.PosDef`. -/
noncomputable def spectralMapMatrix (hK : K.PosDef) (f : ℝ → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  eigenbasisMatrix hK * Matrix.diagonal (f ∘ hK.isHermitian.eigenvalues) * (eigenbasisMatrix hK)ᵀ
theorem spectralMapMatrix_def (hK : K.PosDef) (f : ℝ → ℝ) :
    spectralMapMatrix hK f = eigenbasisMatrix hK *
      Matrix.diagonal (f ∘ hK.isHermitian.eigenvalues) * (eigenbasisMatrix hK)ᵀ := by rfl
theorem eigenbasisMatrix_conj_spectralMapMatrix (hK : K.PosDef) (f : ℝ → ℝ) :
    (eigenbasisMatrix hK)⁻¹ * spectralMapMatrix hK f * eigenbasisMatrix hK =
      Matrix.diagonal (f ∘ hK.isHermitian.eigenvalues) := by
  simp only [spectralMapMatrix_def, inv_eigenbasisMatrix, Matrix.mul_assoc,
    transpose_mul_eigenbasisMatrix, Matrix.mul_one]
  rw [← Matrix.mul_assoc, transpose_mul_eigenbasisMatrix, Matrix.one_mul]
theorem isSimultaneousEigenbasis_spectralMapMatrix (hK : K.PosDef) (φf ψf φtf ψtf : ℝ → ℝ) :
    IsSimultaneousEigenbasis (eigenbasisMatrix hK) K (spectralMapMatrix hK φf)
      (spectralMapMatrix hK ψf) (spectralMapMatrix hK φtf) (spectralMapMatrix hK ψtf)
      hK.isHermitian.eigenvalues (φf ∘ hK.isHermitian.eigenvalues)
      (ψf ∘ hK.isHermitian.eigenvalues) (φtf ∘ hK.isHermitian.eigenvalues)
      (ψtf ∘ hK.isHermitian.eigenvalues) := by
  exact (isSimultaneousEigenbasis_iff ..).mpr ⟨isUnit_eigenbasisMatrix hK,
    eigenbasisMatrix_conj_eq_diagonal hK, eigenbasisMatrix_conj_spectralMapMatrix hK φf,
    eigenbasisMatrix_conj_spectralMapMatrix hK ψf, eigenbasisMatrix_conj_spectralMapMatrix hK φtf,
    eigenbasisMatrix_conj_spectralMapMatrix hK ψtf⟩
@[simp] theorem spectralMapMatrix_id (hK : K.PosDef) : spectralMapMatrix hK id = K := by
  have h := hK.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← eigenbasisMatrix_def hK] at h; simpa [spectralMapMatrix_def] using h.symm
theorem spectralMapMatrix_smul (hK : K.PosDef) (c : ℝ) (f : ℝ → ℝ) :
    spectralMapMatrix hK (fun σ ↦ c * f σ) = c • spectralMapMatrix hK f := by
  rw [spectralMapMatrix_def, spectralMapMatrix_def]
  change eigenbasisMatrix hK * Matrix.diagonal (c • (f ∘ hK.isHermitian.eigenvalues)) *
    (eigenbasisMatrix hK)ᵀ = _; rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
private lemma spectralMapMatrix_mul (hK : K.PosDef) (f g : ℝ → ℝ) :
    spectralMapMatrix hK (fun σ ↦ f σ * g σ) =
      spectralMapMatrix hK f * spectralMapMatrix hK g := by
  have hd : Matrix.diagonal ((fun σ ↦ f σ * g σ) ∘ hK.isHermitian.eigenvalues) =
      Matrix.diagonal (f ∘ hK.isHermitian.eigenvalues) *
        Matrix.diagonal (g ∘ hK.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]; rfl
  simp only [spectralMapMatrix_def, hd, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (eigenbasisMatrix hK)ᵀ (eigenbasisMatrix hK),
    transpose_mul_eigenbasisMatrix, Matrix.one_mul]
private lemma mul_resolvent_eq_one (hK : K.PosDef) {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 + τ • K) * spectralMapMatrix hK (fun σ ↦ (1 + τ * σ)⁻¹) = 1 := by
  have hd : Matrix.diagonal ((fun σ ↦ 1 + τ * σ) ∘ hK.isHermitian.eigenvalues) =
      1 + τ • Matrix.diagonal hK.isHermitian.eigenvalues := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hone : 1 + τ • K = spectralMapMatrix hK (fun σ ↦ 1 + τ * σ) := by
    rw [spectralMapMatrix_def, hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      eigenbasisMatrix_mul_transpose, Matrix.mul_smul, Matrix.smul_mul]
    congr 2; simpa [spectralMapMatrix_def] using (spectralMapMatrix_id hK).symm
  have h1 : (fun σ ↦ (1 + τ * σ) * (1 + τ * σ)⁻¹) ∘ hK.isHermitian.eigenvalues = fun _ ↦ 1 := by
    ext m; exact mul_inv_cancel₀ (by linarith [mul_nonneg hτ (hK.eigenvalues_pos m).le])
  rw [hone, ← spectralMapMatrix_mul, spectralMapMatrix_def, h1, Matrix.diagonal_one,
    Matrix.mul_one, eigenbasisMatrix_mul_transpose]
theorem isUnit_one_add_smul_of_posDef (hK : K.PosDef) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsUnit (1 + τ • K) := by
  have hdet := congrArg Matrix.det (mul_resolvent_eq_one hK hτ)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    ⟨⟨(1 + τ • K).det, _, hdet, (mul_comm (1 + τ • K).det _) ▸ hdet⟩, rfl⟩
theorem spectralMapMatrix_resolvent (hK : K.PosDef) {τ : ℝ} (hτ : 0 ≤ τ) :
    spectralMapMatrix hK (fun σ ↦ (1 + τ * σ)⁻¹) = (1 + τ • K)⁻¹ := by
  exact (Matrix.inv_eq_right_inv (mul_resolvent_eq_one hK hτ)).symm
theorem spectralMapMatrix_exp (hK : K.PosDef) (τ : ℝ) :
    spectralMapMatrix hK (fun σ ↦ Real.exp (-τ * σ)) = NormedSpace.exp ((-τ) • K) := by
  have hKeq : (-τ) • K = eigenbasisMatrix hK *
      Matrix.diagonal (fun m ↦ -τ * hK.isHermitian.eigenvalues m) * (eigenbasisMatrix hK)⁻¹ := by
    have hsmul := spectralMapMatrix_smul hK (-τ) id
    rw [spectralMapMatrix_id hK, spectralMapMatrix_def] at hsmul
    rw [← hsmul, inv_eigenbasisMatrix]; rfl
  rw [hKeq, Matrix.exp_conj _ _ (isUnit_eigenbasisMatrix hK), Matrix.exp_diagonal, Pi.exp_def,
    inv_eigenbasisMatrix, spectralMapMatrix_def]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ]

/-- Lifts eigenmode-wise scalar propagator relations in `eigenbasisMatrix hK` to matrix-level
affine forward and adjoint propagators. -/
theorem isAffinePropagator_of_eigenmodes (hK : K.PosDef) {φf ψP ψQ : ℝ → ℝ}
    {bPM bQM : Fin M → ℝ} {P Q : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)}
    (hP : ∀ y0 l1 m, ((eigenbasisMatrix hK)ᵀ *ᵥ P y0 l1) m =
      φf (hK.isHermitian.eigenvalues m) * ((eigenbasisMatrix hK)ᵀ *ᵥ y0) m -
        ψP (hK.isHermitian.eigenvalues m) * ((eigenbasisMatrix hK)ᵀ *ᵥ l1) m + bPM m)
    (hQ : ∀ y0 l1 m, ((eigenbasisMatrix hK)ᵀ *ᵥ Q y0 l1) m =
      ψQ (hK.isHermitian.eigenvalues m) * ((eigenbasisMatrix hK)ᵀ *ᵥ y0) m +
        φf (hK.isHermitian.eigenvalues m) * ((eigenbasisMatrix hK)ᵀ *ᵥ l1) m + bQM m) :
    IsAffineForwardPropagator (spectralMapMatrix hK φf) (spectralMapMatrix hK ψP)
      (eigenbasisMatrix hK *ᵥ bPM) P ∧
    IsAffineAdjointPropagator (spectralMapMatrix hK φf) (spectralMapMatrix hK ψQ)
      (eigenbasisMatrix hK *ᵥ bQM) Q := by
  refine ⟨(isAffineForwardPropagator_iff ..).mpr fun y0 l1 ↦ ?_,
    (isAffineAdjointPropagator_iff ..).mpr fun y0 l1 ↦ ?_⟩
  · have hm : (eigenbasisMatrix hK)ᵀ *ᵥ P y0 l1 =
        Matrix.diagonal (φf ∘ hK.isHermitian.eigenvalues) *ᵥ ((eigenbasisMatrix hK)ᵀ *ᵥ y0) -
          Matrix.diagonal (ψP ∘ hK.isHermitian.eigenvalues) *ᵥ ((eigenbasisMatrix hK)ᵀ *ᵥ l1) +
          bPM := by
      ext m; simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal, Function.comp_apply]
      exact hP y0 l1 m
    simpa only [spectralMapMatrix_def, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, eigenbasisMatrix_mul_transpose, Matrix.one_mulVec] using
      congrArg (eigenbasisMatrix hK *ᵥ ·) hm
  · have hm : (eigenbasisMatrix hK)ᵀ *ᵥ Q y0 l1 =
        Matrix.diagonal (ψQ ∘ hK.isHermitian.eigenvalues) *ᵥ ((eigenbasisMatrix hK)ᵀ *ᵥ y0) +
          Matrix.diagonal (φf ∘ hK.isHermitian.eigenvalues) *ᵥ ((eigenbasisMatrix hK)ᵀ *ᵥ l1) +
          bQM := by
      ext m; simp only [Pi.add_apply, Matrix.mulVec_diagonal, Function.comp_apply]
      exact hQ y0 l1 m
    simpa only [spectralMapMatrix_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      eigenbasisMatrix_mul_transpose, Matrix.one_mulVec] using
      congrArg (eigenbasisMatrix hK *ᵥ ·) hm

/-- Bundled affine, symmetric, simultaneously diagonalized, and admissible tracking propagators
on `hK : K.PosDef`. -/
def IsLinearDiffusiveTrackingPropagator (hK : K.PosDef) (φf ψf : ℝ → ℝ)
    (Φ Ψ : Matrix (Fin M) (Fin M) ℝ) (bP bQ : Fin M → ℝ)
    (P Q : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) : Prop :=
  IsAffineForwardPropagator Φ Ψ bP P ∧ IsAffineAdjointPropagator Φ Ψ bQ Q ∧
  IsTrackingPropagatorSymmetry Φ Φ Ψ Ψ Φ Ψ ∧
  IsSimultaneousEigenbasis (eigenbasisMatrix hK) K Φ Ψ Φ Ψ hK.isHermitian.eigenvalues
    (φf ∘ hK.isHermitian.eigenvalues) (ψf ∘ hK.isHermitian.eigenvalues)
    (φf ∘ hK.isHermitian.eigenvalues) (ψf ∘ hK.isHermitian.eigenvalues) ∧
  ∀ m, IsAdmissibleModalPropagator (φf (hK.isHermitian.eigenvalues m))
    (ψf (hK.isHermitian.eigenvalues m))
@[simp] theorem isLinearDiffusiveTrackingPropagator_iff (hK : K.PosDef) (φf ψf : ℝ → ℝ)
    (Φ Ψ : Matrix (Fin M) (Fin M) ℝ) (bP bQ : Fin M → ℝ)
    (P Q : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) :
    IsLinearDiffusiveTrackingPropagator hK φf ψf Φ Ψ bP bQ P Q ↔
      IsAffineForwardPropagator Φ Ψ bP P ∧ IsAffineAdjointPropagator Φ Ψ bQ Q ∧
      IsTrackingPropagatorSymmetry Φ Φ Ψ Ψ Φ Ψ ∧
      IsSimultaneousEigenbasis (eigenbasisMatrix hK) K Φ Ψ Φ Ψ hK.isHermitian.eigenvalues
        (φf ∘ hK.isHermitian.eigenvalues) (ψf ∘ hK.isHermitian.eigenvalues)
        (φf ∘ hK.isHermitian.eigenvalues) (ψf ∘ hK.isHermitian.eigenvalues) ∧
      ∀ m, IsAdmissibleModalPropagator (φf (hK.isHermitian.eigenvalues m))
        (ψf (hK.isHermitian.eigenvalues m)) := by rfl

/-- Bundled affine, symmetric, simultaneously diagonalized, and admissible terminal-cost
propagators on `hK : K.PosDef`. -/
def IsLinearDiffusiveTerminalPropagator (hK : K.PosDef) (φf ψf : ℝ → ℝ)
    (Φ Ψ : Matrix (Fin M) (Fin M) ℝ) (P Q : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) : Prop :=
  IsAffineForwardPropagator Φ Ψ 0 P ∧ IsAffineAdjointPropagator Φ 0 0 Q ∧
  IsTerminalPropagatorSymmetry Φ Φ Ψ 0 Φ Ψ ∧
  IsSimultaneousEigenbasis (eigenbasisMatrix hK) K Φ Ψ Φ Ψ hK.isHermitian.eigenvalues
    (φf ∘ hK.isHermitian.eigenvalues) (ψf ∘ hK.isHermitian.eigenvalues)
    (φf ∘ hK.isHermitian.eigenvalues) (ψf ∘ hK.isHermitian.eigenvalues) ∧
  ∀ m, IsAdmissibleModalPropagator (φf (hK.isHermitian.eigenvalues m))
    (ψf (hK.isHermitian.eigenvalues m))
@[simp] theorem isLinearDiffusiveTerminalPropagator_iff (hK : K.PosDef) (φf ψf : ℝ → ℝ)
    (Φ Ψ : Matrix (Fin M) (Fin M) ℝ) (P Q : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) :
    IsLinearDiffusiveTerminalPropagator hK φf ψf Φ Ψ P Q ↔
      IsAffineForwardPropagator Φ Ψ 0 P ∧ IsAffineAdjointPropagator Φ 0 0 Q ∧
      IsTerminalPropagatorSymmetry Φ Φ Ψ 0 Φ Ψ ∧
      IsSimultaneousEigenbasis (eigenbasisMatrix hK) K Φ Ψ Φ Ψ hK.isHermitian.eigenvalues
        (φf ∘ hK.isHermitian.eigenvalues) (ψf ∘ hK.isHermitian.eigenvalues)
        (φf ∘ hK.isHermitian.eigenvalues) (ψf ∘ hK.isHermitian.eigenvalues) ∧
      ∀ m, IsAdmissibleModalPropagator (φf (hK.isHermitian.eigenvalues m))
        (ψf (hK.isHermitian.eigenvalues m)) := by rfl
private lemma mk_linearDiffusiveTracking (hK : K.PosDef) {φf ψf : ℝ → ℝ} (bP bQ : Fin M → ℝ)
    (hadm : ∀ m, IsAdmissibleModalPropagator (φf (hK.isHermitian.eigenvalues m))
      (ψf (hK.isHermitian.eigenvalues m))) :
    IsLinearDiffusiveTrackingPropagator hK φf ψf (spectralMapMatrix hK φf)
      (spectralMapMatrix hK ψf) bP bQ
      (fun y0 l1 ↦ spectralMapMatrix hK φf *ᵥ y0 - spectralMapMatrix hK ψf *ᵥ l1 + bP)
      (fun y0 l1 ↦ spectralMapMatrix hK ψf *ᵥ y0 + spectralMapMatrix hK φf *ᵥ l1 + bQ) := by
  exact ⟨(isAffineForwardPropagator_iff ..).mpr fun _ _ ↦ rfl,
    (isAffineAdjointPropagator_iff ..).mpr fun _ _ ↦ rfl,
    (isTrackingPropagatorSymmetry_iff ..).mpr ⟨rfl, rfl, rfl, rfl⟩,
    isSimultaneousEigenbasis_spectralMapMatrix hK φf ψf φf ψf, hadm⟩
private lemma mk_linearDiffusiveTerminal (hK : K.PosDef) {φf ψf : ℝ → ℝ}
    (hadm : ∀ m, IsAdmissibleModalPropagator (φf (hK.isHermitian.eigenvalues m))
      (ψf (hK.isHermitian.eigenvalues m))) :
    IsLinearDiffusiveTerminalPropagator hK φf ψf (spectralMapMatrix hK φf)
      (spectralMapMatrix hK ψf)
      (fun y0 l1 ↦ spectralMapMatrix hK φf *ᵥ y0 - spectralMapMatrix hK ψf *ᵥ l1 + 0)
      (fun y0 l1 ↦ (0 : Matrix (Fin M) (Fin M) ℝ) *ᵥ y0 + spectralMapMatrix hK φf *ᵥ l1 + 0) := by
  exact ⟨(isAffineForwardPropagator_iff ..).mpr fun _ _ ↦ rfl,
    (isAffineAdjointPropagator_iff ..).mpr fun _ _ ↦ rfl,
    (isTerminalPropagatorSymmetry_iff ..).mpr ⟨rfl, rfl, rfl, rfl⟩,
    isSimultaneousEigenbasis_spectralMapMatrix hK φf ψf φf ψf, hadm⟩

end PosDefSpectral

/-! ### Lemma 3.1 and Appendix A.2: Tracking FOTD implicit-Euler propagators -/

section TrackingImplicitEuler

/-- Single-step recursion map for `ψ_τ^{(j+1)}` in tracking FOTD implicit Euler. -/
noncomputable def trackingIEStepPsi (τ σ γ ψPrev : ℝ) : ℝ :=
  (trackingHatGammaStep τ γ + (1 + hatSigmaStep τ σ)⁻¹ * (1 + trackingHatGammaStep τ γ ^ 2) *
    ψPrev) / ((1 + hatSigmaStep τ σ) + trackingHatGammaStep τ γ * ψPrev)
@[simp] theorem trackingIEStepPsi_apply (τ σ γ ψPrev : ℝ) :
    trackingIEStepPsi τ σ γ ψPrev = (trackingHatGammaStep τ γ + (1 + hatSigmaStep τ σ)⁻¹ *
      (1 + trackingHatGammaStep τ γ ^ 2) * ψPrev) /
      ((1 + hatSigmaStep τ σ) + trackingHatGammaStep τ γ * ψPrev) := by rfl

/-- Single-step recursion map for `φ_τ^{(j+1)}` in tracking FOTD implicit Euler. -/
noncomputable def trackingIEStepPhi (τ σ γ φPrev ψNext : ℝ) : ℝ :=
  φPrev * ((1 + hatSigmaStep τ σ)⁻¹ -
    trackingHatGammaStep τ γ * (ψNext - trackingHatGammaStep τ γ * (1 + hatSigmaStep τ σ)⁻¹))
@[simp] theorem trackingIEStepPhi_apply (τ σ γ φPrev ψNext : ℝ) :
    trackingIEStepPhi τ σ γ φPrev ψNext = φPrev * ((1 + hatSigmaStep τ σ)⁻¹ -
      trackingHatGammaStep τ γ *
        (ψNext - trackingHatGammaStep τ γ * (1 + hatSigmaStep τ σ)⁻¹)) := by rfl

/-- Recursive `J`-step modal coupling eigenvalue `ψ_τ^{(J)}` for tracking FOTD implicit Euler. -/
noncomputable def trackingIEPsi : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0 | j + 1, τ, σ, γ => trackingIEStepPsi τ σ γ (trackingIEPsi j τ σ γ)
@[simp] theorem trackingIEPsi_zero (τ σ γ : ℝ) : trackingIEPsi 0 τ σ γ = 0 := by rfl
@[simp] theorem trackingIEPsi_succ (j : ℕ) (τ σ γ : ℝ) :
    trackingIEPsi (j + 1) τ σ γ = trackingIEStepPsi τ σ γ (trackingIEPsi j τ σ γ) := by rfl

/-- Recursive `J`-step modal damping eigenvalue `φ_τ^{(J)}` for tracking FOTD implicit Euler. -/
noncomputable def trackingIEPhi : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | j + 1, τ, σ, γ =>
      trackingIEStepPhi τ σ γ (trackingIEPhi j τ σ γ) (trackingIEPsi (j + 1) τ σ γ)
@[simp] theorem trackingIEPhi_zero (τ σ γ : ℝ) : trackingIEPhi 0 τ σ γ = 1 := by rfl
@[simp] theorem trackingIEPhi_succ (j : ℕ) (τ σ γ : ℝ) :
    trackingIEPhi (j + 1) τ σ γ =
      trackingIEStepPhi τ σ γ (trackingIEPhi j τ σ γ) (trackingIEPsi (j + 1) τ σ γ) := by rfl
theorem trackingIEPsi_one (ΔT σ γ : ℝ) :
    trackingIEPsi 1 ΔT σ γ = trackingHatGamma ΔT γ * (1 + hatSigma ΔT σ)⁻¹ := by
  simp [hatSigma_apply, trackingHatGamma_apply, div_eq_mul_inv]
theorem trackingIEPhi_one (ΔT σ γ : ℝ) :
    trackingIEPhi 1 ΔT σ γ = (1 + hatSigma ΔT σ)⁻¹ := by simp [hatSigma_apply, div_eq_mul_inv]
private lemma one_lt_add_hatSigmaStep {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    1 < 1 + hatSigmaStep τ σ := by rw [hatSigmaStep_apply]; linarith [mul_pos hτ hσ]
private lemma trackingHatGammaStep_pos {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) :
    0 < trackingHatGammaStep τ γ := by
  rw [trackingHatGammaStep_apply]; exact div_pos hτ (Real.sqrt_pos.mpr hγ)
private lemma trackingIEStepPhi_eq_div {τ σ γ φPrev ψPrev : ℝ} (hζ : 1 + hatSigmaStep τ σ ≠ 0)
    (hD : (1 + hatSigmaStep τ σ) + trackingHatGammaStep τ γ * ψPrev ≠ 0) :
    trackingIEStepPhi τ σ γ φPrev (trackingIEStepPsi τ σ γ ψPrev) =
      φPrev / ((1 + hatSigmaStep τ σ) + trackingHatGammaStep τ γ * ψPrev) := by
  set D := (1 + hatSigmaStep τ σ) + trackingHatGammaStep τ γ * ψPrev
  rw [trackingIEStepPhi_apply, trackingIEStepPsi_apply]
  change φPrev * ((1 + hatSigmaStep τ σ)⁻¹ - trackingHatGammaStep τ γ *
    ((trackingHatGammaStep τ γ + (1 + hatSigmaStep τ σ)⁻¹ *
      (1 + trackingHatGammaStep τ γ ^ 2) * ψPrev) / D -
      trackingHatGammaStep τ γ * (1 + hatSigmaStep τ σ)⁻¹)) = φPrev / D
  field_simp [hζ, hD]; dsimp only [D]; ring
private lemma trackingIEPsi_nonneg {τ σ γ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hγ : 0 < γ) :
    ∀ j : ℕ, 0 ≤ trackingIEPsi j τ σ γ
  | 0 => le_rfl
  | j + 1 => by
      have ih := trackingIEPsi_nonneg hτ hσ hγ j
      have hζ := zero_lt_one.trans (one_lt_add_hatSigmaStep hτ hσ)
      have hγhat := trackingHatGammaStep_pos hτ hγ; rw [trackingIEPsi_succ, trackingIEStepPsi_apply]
      exact div_nonneg
        (add_nonneg hγhat.le (mul_nonneg (mul_nonneg (inv_nonneg.mpr hζ.le) (by positivity)) ih))
        (add_nonneg hζ.le (mul_nonneg hγhat.le ih))
private lemma trackingIEDenom_gt_one {τ σ γ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hγ : 0 < γ) (j : ℕ) :
    1 < (1 + hatSigmaStep τ σ) + trackingHatGammaStep τ γ * trackingIEPsi j τ σ γ := by
  linarith [one_lt_add_hatSigmaStep hτ hσ,
    mul_nonneg (trackingHatGammaStep_pos hτ hγ).le (trackingIEPsi_nonneg hτ hσ hγ j)]
private lemma trackingIE_quad_invariant {τ σ γ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hγ : 0 < γ) :
    ∀ j : ℕ, trackingHatGammaStep τ γ *
        (trackingIEPhi j τ σ γ ^ 2 + trackingIEPsi j τ σ γ ^ 2 - 1) =
      ((1 + trackingHatGammaStep τ γ ^ 2) / (1 + hatSigmaStep τ σ) -
        (1 + hatSigmaStep τ σ)) * trackingIEPsi j τ σ γ
  | 0 => by simp
  | j + 1 => by
      have ih := trackingIE_quad_invariant hτ hσ hγ j
      have hζ0 := (zero_lt_one.trans (one_lt_add_hatSigmaStep hτ hσ)).ne'
      have hD0 := (zero_lt_one.trans (trackingIEDenom_gt_one hτ hσ hγ j)).ne'
      rw [trackingIEPhi_succ, trackingIEPsi_succ, trackingIEStepPhi_eq_div hζ0 hD0,
        trackingIEStepPsi_apply, inv_mul_eq_div]
      set ζ := 1 + hatSigmaStep τ σ; set γhat := trackingHatGammaStep τ γ
      set φ := trackingIEPhi j τ σ γ; set ψ := trackingIEPsi j τ σ γ; set D := ζ + γhat * ψ
      have h1 : γhat * ζ * φ ^ 2 = γhat * ζ * (1 - ψ ^ 2) + (1 + γhat ^ 2 - ζ ^ 2) * ψ := by
        field_simp [hζ0] at ih; linarith
      field_simp [hζ0, hD0]; dsimp only [D]; linear_combination ζ * h1

/-- Scalar `J`-step FOTD implicit-Euler subinterval discretization for tracking optimal control. -/
def IsTrackingIESubsystem (J : ℕ) (τ σ γ : ℝ) (yd y lamHat : ℕ → ℝ) : Prop :=
  ∀ j < J,
    y (j + 1) - (1 + hatSigmaStep τ σ)⁻¹ * y j +
      (1 + hatSigmaStep τ σ)⁻¹ * trackingHatGammaStep τ γ * lamHat (j + 1) = 0 ∧
    lamHat j - (1 + hatSigmaStep τ σ)⁻¹ * lamHat (j + 1) -
      (1 + hatSigmaStep τ σ)⁻¹ * trackingHatGammaStep τ γ * y j =
      -(1 + hatSigmaStep τ σ)⁻¹ * trackingHatGammaStep τ γ * yd j
@[simp] theorem isTrackingIESubsystem_iff (J : ℕ) (τ σ γ : ℝ) (yd y lamHat : ℕ → ℝ) :
    IsTrackingIESubsystem J τ σ γ yd y lamHat ↔ ∀ j < J,
      y (j + 1) - (1 + hatSigmaStep τ σ)⁻¹ * y j +
        (1 + hatSigmaStep τ σ)⁻¹ * trackingHatGammaStep τ γ * lamHat (j + 1) = 0 ∧
      lamHat j - (1 + hatSigmaStep τ σ)⁻¹ * lamHat (j + 1) -
        (1 + hatSigmaStep τ σ)⁻¹ * trackingHatGammaStep τ γ * y j =
        -(1 + hatSigmaStep τ σ)⁻¹ * trackingHatGammaStep τ γ * yd j := by rfl

/-- Forward affine shift accumulated over `j` tracking FOTD implicit-Euler substeps. -/
noncomputable def trackingIEShiftP : ℕ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, _, _, _ => 0
  | j + 1, τ, σ, γ, yd =>
      let bPrev := trackingIEShiftP j τ σ γ yd; let ψPrev := trackingIEPsi j τ σ γ
      (bPrev - ψPrev * trackingHatGammaStep τ γ * (bPrev - yd j) /
        ((1 + hatSigmaStep τ σ) + trackingHatGammaStep τ γ * ψPrev)) / (1 + hatSigmaStep τ σ)

/-- Adjoint affine shift accumulated over `j` tracking FOTD implicit-Euler substeps. -/
noncomputable def trackingIEShiftQ : ℕ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, _, _, _ => 0
  | j + 1, τ, σ, γ, yd =>
      let bPrev := trackingIEShiftP j τ σ γ yd; let ψPrev := trackingIEPsi j τ σ γ
      trackingIEShiftQ j τ σ γ yd + trackingIEPhi j τ σ γ * trackingHatGammaStep τ γ *
        (bPrev - yd j) / ((1 + hatSigmaStep τ σ) + trackingHatGammaStep τ γ * ψPrev)
private lemma trackingIE_elim_step {ζ γhat φ ψ bP bQ yd y0 yj y1 lam0 lamj lam1 : ℝ}
    (hζ : ζ ≠ 0) (hD : ζ + γhat * ψ ≠ 0)
    (hinv : γhat * (φ ^ 2 + ψ ^ 2 - 1) = ((1 + γhat ^ 2) / ζ - ζ) * ψ)
    (hyj : yj = φ * y0 - ψ * lamj + bP) (hlam0 : lam0 = ψ * y0 + φ * lamj + bQ)
    (hs : y1 - ζ⁻¹ * yj + ζ⁻¹ * γhat * lam1 = 0)
    (ha : lamj - ζ⁻¹ * lam1 - ζ⁻¹ * γhat * yj = -ζ⁻¹ * γhat * yd) :
    y1 = φ / (ζ + γhat * ψ) * y0 - ((γhat + (1 + γhat ^ 2) / ζ * ψ) / (ζ + γhat * ψ)) * lam1 +
        (bP - ψ * γhat * (bP - yd) / (ζ + γhat * ψ)) / ζ ∧
      lam0 = ((γhat + (1 + γhat ^ 2) / ζ * ψ) / (ζ + γhat * ψ)) * y0 +
        φ / (ζ + γhat * ψ) * lam1 + (bQ + φ * γhat * (bP - yd) / (ζ + γhat * ψ)) := by
  set D := ζ + γhat * ψ
  have hadj : ζ * lamj = lam1 + γhat * (yj - yd) := by
    rw [inv_eq_one_div] at ha; field_simp [hζ] at ha; linarith
  have hlamj : lamj = (γhat * φ * y0 + lam1 + γhat * (bP - yd)) / D := by
    rw [eq_div_iff hD]; dsimp only [D]; rw [hyj] at hadj; linarith
  have h1 : γhat * ζ * φ ^ 2 = γhat * ζ * (1 - ψ ^ 2) + (1 + γhat ^ 2 - ζ ^ 2) * ψ := by
    field_simp [hζ] at hinv; linarith
  have hy1 : y1 = (yj - γhat * lam1) / ζ := by
    rw [inv_eq_one_div] at hs; field_simp [hζ] at hs ⊢; linarith
  exact ⟨by rw [hy1, hyj, hlamj]; field_simp [hζ, hD]; dsimp only [D]; ring,
    by rw [hlam0, hlamj]; field_simp [hζ, hD]; dsimp only [D]; linear_combination y0 * h1⟩

/-- Eliminating intermediate substeps of `IsTrackingIESubsystem` yields `trackingIEPhi` and
`trackingIEPsi` with shifts `trackingIEShiftP` and `trackingIEShiftQ`. -/
theorem trackingIE_subsystem_elimination (J : ℕ) {τ σ γ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hγ : 0 < γ) {yd y lamHat : ℕ → ℝ} (hsys : IsTrackingIESubsystem J τ σ γ yd y lamHat) :
    y J = trackingIEPhi J τ σ γ * y 0 - trackingIEPsi J τ σ γ * lamHat J +
        trackingIEShiftP J τ σ γ yd ∧
      lamHat 0 = trackingIEPsi J τ σ γ * y 0 + trackingIEPhi J τ σ γ * lamHat J +
        trackingIEShiftQ J τ σ γ yd := by
  induction J with
  | zero => simp [trackingIEShiftP, trackingIEShiftQ]
  | succ j ih =>
    rcases ih (fun i hi ↦ hsys i (Nat.lt_succ_of_lt hi)) with ⟨hyj, hlam0⟩
    rcases hsys j (Nat.lt_succ_self j) with ⟨hs, ha⟩
    have hζ := (zero_lt_one.trans (one_lt_add_hatSigmaStep hτ hσ)).ne'
    have hD := (zero_lt_one.trans (trackingIEDenom_gt_one hτ hσ hγ j)).ne'
    rw [trackingIEPhi_succ, trackingIEPsi_succ, trackingIEStepPhi_eq_div hζ hD,
      trackingIEStepPsi_apply, inv_mul_eq_div, trackingIEShiftP, trackingIEShiftQ]
    exact trackingIE_elim_step hζ hD (trackingIE_quad_invariant hτ hσ hγ j) hyj hlam0 hs ha

/-- Modal admissibility `0 < φ_τ^{(J)} < 1` and `0 < ψ_τ^{(J)}` for `J ≥ 1` and `τ, σ, γ > 0`. -/
theorem isAdmissibleModalPropagator_trackingIE {J : ℕ} (hJ : 1 ≤ J) {τ σ γ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hγ : 0 < γ) :
    IsAdmissibleModalPropagator (trackingIEPhi J τ σ γ) (trackingIEPsi J τ σ γ) := by
  have hζ := zero_lt_one.trans (one_lt_add_hatSigmaStep hτ hσ)
  have hφ : ∀ n : ℕ, 0 < trackingIEPhi n τ σ γ ∧ trackingIEPhi n τ σ γ ≤ 1 := fun n ↦ by
    induction n with
    | zero => exact ⟨zero_lt_one, le_rfl⟩
    | succ j ih =>
      have hD := trackingIEDenom_gt_one hτ hσ hγ j
      rw [trackingIEPhi_succ, trackingIEPsi_succ, trackingIEStepPhi_eq_div hζ.ne' (by linarith)]
      exact ⟨div_pos ih.1 (by linarith), (div_le_one (by linarith)).mpr (ih.2.trans hD.le)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  have hD := trackingIEDenom_gt_one hτ hσ hγ k; have hψ := trackingIEPsi_nonneg hτ hσ hγ k
  refine (isAdmissibleModalPropagator_iff ..).mpr ⟨(hφ (k + 1)).1, ?_, ?_⟩
  · rw [trackingIEPhi_succ, trackingIEPsi_succ, trackingIEStepPhi_eq_div hζ.ne' (by linarith)]
    exact (div_lt_one (by linarith)).mpr ((hφ k).2.trans_lt hD)
  · rw [trackingIEPsi_succ, trackingIEStepPsi_apply]
    exact div_pos (add_pos_of_pos_of_nonneg (trackingHatGammaStep_pos hτ hγ)
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr hζ.le) (by positivity)) hψ)) (by linarith)
theorem spectralMapMatrix_trackingIEPhi_one (hK : K.PosDef) {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (γ : ℝ) :
    spectralMapMatrix hK (fun σ ↦ trackingIEPhi 1 ΔT σ γ) = (1 + ΔT • K)⁻¹ := by
  rw [← spectralMapMatrix_resolvent hK hΔT]
  congr 1; ext σ; rw [trackingIEPhi_one, hatSigma_apply]
theorem spectralMapMatrix_trackingIEPsi_one (hK : K.PosDef) {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (γ : ℝ) :
    spectralMapMatrix hK (fun σ ↦ trackingIEPsi 1 ΔT σ γ) =
      trackingHatGamma ΔT γ • (1 + ΔT • K)⁻¹ := by
  rw [← spectralMapMatrix_resolvent hK hΔT, ← spectralMapMatrix_smul]
  congr 1; ext σ; rw [trackingIEPsi_one, hatSigma_apply]

/-- Matrix-level `J`-step FOTD implicit-Euler tracking propagators on `hK : K.PosDef`. -/
theorem lemma3_1_tracking_ie_assumptions (hK : K.PosDef) {J : ℕ} (hJ : 1 ≤ J) {τ γ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (bP bQ : Fin M → ℝ) :
    let Φ := spectralMapMatrix hK (fun σ ↦ trackingIEPhi J τ σ γ)
    let Ψ := spectralMapMatrix hK (fun σ ↦ trackingIEPsi J τ σ γ)
    IsLinearDiffusiveTrackingPropagator hK (fun σ ↦ trackingIEPhi J τ σ γ)
      (fun σ ↦ trackingIEPsi J τ σ γ) Φ Ψ bP bQ
      (fun y0 lamJ ↦ Φ *ᵥ y0 - Ψ *ᵥ lamJ + bP) (fun y0 lamJ ↦ Ψ *ᵥ y0 + Φ *ᵥ lamJ + bQ) := by
  exact mk_linearDiffusiveTracking hK bP bQ fun m ↦
    isAdmissibleModalPropagator_trackingIE hJ hτ (hK.eigenvalues_pos m) hγ

end TrackingImplicitEuler

/-! ### Lemma 3.2 and Appendices A.1, A.3: Tracking exact propagators and `2 × 2` exponential -/

section TrackingExact

/-- Off-diagonal entry `c` of the exact scalar tracking propagator exponential. -/
noncomputable def trackingExactC (ΔT σ γ : ℝ) : ℝ :=
  -trackingHatGamma ΔT γ *
    Real.sinh (Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)) /
    Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
@[simp] theorem trackingExactC_apply (ΔT σ γ : ℝ) :
    trackingExactC ΔT σ γ = -trackingHatGamma ΔT γ *
      Real.sinh (Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)) /
      Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2) := by rfl

/-- Bottom-right entry `d` of the exact scalar tracking propagator exponential. -/
noncomputable def trackingExactD (ΔT σ γ : ℝ) : ℝ :=
  Real.cosh (Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)) +
    hatSigma ΔT σ * Real.sinh (Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)) /
      Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
@[simp] theorem trackingExactD_apply (ΔT σ γ : ℝ) :
    trackingExactD ΔT σ γ =
      Real.cosh (Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)) +
        hatSigma ΔT σ * Real.sinh (Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)) /
          Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2) := by rfl

/-- Exact tracking modal damping eigenvalue `φ = d⁻¹`. -/
noncomputable def trackingExactPhi (ΔT σ γ : ℝ) : ℝ := (trackingExactD ΔT σ γ)⁻¹
@[simp] theorem trackingExactPhi_apply (ΔT σ γ : ℝ) :
    trackingExactPhi ΔT σ γ = (trackingExactD ΔT σ γ)⁻¹ := by rfl

/-- Exact tracking modal coupling eigenvalue `ψ = -d⁻¹ c`. -/
noncomputable def trackingExactPsi (ΔT σ γ : ℝ) : ℝ :=
  -(trackingExactD ΔT σ γ)⁻¹ * trackingExactC ΔT σ γ
@[simp] theorem trackingExactPsi_apply (ΔT σ γ : ℝ) :
    trackingExactPsi ΔT σ γ = -(trackingExactD ΔT σ γ)⁻¹ * trackingExactC ΔT σ γ := by rfl

/-- Dimensionless `2 × 2` scalar generator `M = [[-σ̂, -γ̂], [-γ̂, σ̂]]` for exact tracking. -/
noncomputable def trackingExactGenerator (ΔT σ γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-hatSigma ΔT σ, -trackingHatGamma ΔT γ; -trackingHatGamma ΔT γ, hatSigma ΔT σ]

/-- Eigenbasis matrix `V` diagonalizing `trackingExactGenerator` with eigenvalues `±s`. -/
noncomputable def trackingExactBasis (ΔT σ γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
  !![(hatSigma ΔT σ - s) / trackingHatGamma ΔT γ,
    (hatSigma ΔT σ + s) / trackingHatGamma ΔT γ; 1, 1]

/-- Explicit inverse matrix `V⁻¹` of `trackingExactBasis`. -/
noncomputable def trackingExactBasisInv (ΔT σ γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
  !![-trackingHatGamma ΔT γ / (2 * s), (hatSigma ΔT σ + s) / (2 * s);
    trackingHatGamma ΔT γ / (2 * s), (-hatSigma ΔT σ + s) / (2 * s)]
private lemma trackingExact_rad_props {ΔT σ γ : ℝ} (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    0 < hatSigma ΔT σ ∧ 0 < trackingHatGamma ΔT γ ∧
      0 < Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2) ∧
      Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2) ^ 2 =
        hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2 := by
  have hσhat : 0 < hatSigma ΔT σ := by rw [hatSigma_apply]; exact mul_pos hΔT hσ
  have hγhat : 0 < trackingHatGamma ΔT γ := by
    rw [trackingHatGamma_apply]; exact div_pos hΔT (Real.sqrt_pos.mpr hγ)
  have hsum : 0 < hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2 := by positivity
  exact ⟨hσhat, hγhat, Real.sqrt_pos.mpr hsum, Real.sq_sqrt hsum.le⟩
private lemma trackingExact_two_by_two_inv {a g s : ℝ} (hg : g ≠ 0) (hs : s ≠ 0) :
    (!![(a - s) / g, (a + s) / g; (1 : ℝ), 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![-g / (2 * s), (a + s) / (2 * s); g / (2 * s), (-a + s) / (2 * s)] = 1 ∧
      (!![-g / (2 * s), (a + s) / (2 * s); g / (2 * s), (-a + s) / (2 * s)] :
          Matrix (Fin 2) (Fin 2) ℝ) * !![(a - s) / g, (a + s) / g; 1, 1] = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one] <;>
    field_simp [hg, hs]; all_goals ring)
private lemma trackingExact_two_by_two_conj {a g s d0 d1 : ℝ} (hg : g ≠ 0) (hs : s ≠ 0) :
    (!![(a - s) / g, (a + s) / g; (1 : ℝ), 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.diagonal ![d0, d1] *
      !![-g / (2 * s), (a + s) / (2 * s); g / (2 * s), (-a + s) / (2 * s)] =
    !![(-(a - s) * d0 + (a + s) * d1) / (2 * s), ((a ^ 2 - s ^ 2) * (d0 - d1)) / (2 * s * g);
      g * (-d0 + d1) / (2 * s), ((a + s) * d0 + (-a + s) * d1) / (2 * s)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero,
      add_zero, zero_add] <;> field_simp [hg, hs]; ring

/-- Diagonalization `M = V diag(s, -s) V⁻¹` of `trackingExactGenerator`. -/
theorem trackingExactGenerator_diagonalization {ΔT σ γ : ℝ}
    (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    let s := Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
    let V := trackingExactBasis ΔT σ γ
    IsUnit V ∧ V⁻¹ = trackingExactBasisInv ΔT σ γ ∧
      trackingExactGenerator ΔT σ γ = V * Matrix.diagonal ![s, -s] * V⁻¹ := by
  intro s V; rcases trackingExact_rad_props hΔT hσ hγ with ⟨_, hγhat, hspos, hssq⟩
  rcases trackingExact_two_by_two_inv hγhat.ne' hspos.ne' (a := hatSigma ΔT σ) with ⟨hmul, hmul'⟩
  have hinv : V⁻¹ = trackingExactBasisInv ΔT σ γ := Matrix.inv_eq_right_inv hmul
  refine ⟨⟨⟨V, trackingExactBasisInv ΔT σ γ, hmul, hmul'⟩, rfl⟩, hinv, ?_⟩
  rw [hinv]; dsimp only [s, V, trackingExactBasis, trackingExactBasisInv, trackingExactGenerator]
  set r := Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
  have hsq : hatSigma ΔT σ ^ 2 - r ^ 2 = -(trackingHatGamma ΔT γ ^ 2) := by linarith
  rw [trackingExact_two_by_two_conj hγhat.ne' hspos.ne', hsq]
  ext i j; fin_cases i <;> fin_cases j <;>
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    field_simp [hγhat.ne', hspos.ne']; all_goals ring

/-- Closed-form matrix exponential `NormedSpace.exp (trackingExactGenerator ΔT σ γ)`. -/
theorem exp_trackingExactGenerator {ΔT σ γ : ℝ} (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    let s := Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
    NormedSpace.exp (trackingExactGenerator ΔT σ γ) =
      !![Real.cosh s - hatSigma ΔT σ * Real.sinh s / s, trackingExactC ΔT σ γ;
        trackingExactC ΔT σ γ, trackingExactD ΔT σ γ] := by
  intro s; rcases trackingExactGenerator_diagonalization hΔT hσ hγ with ⟨hunit, hinv, hdiag⟩
  rcases trackingExact_rad_props hΔT hσ hγ with ⟨_, hγhat, hspos, hssq⟩
  rw [hdiag, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, Pi.exp_def, hinv,
    trackingExactC_apply, trackingExactD_apply]; dsimp only [s, trackingExactBasis,
    trackingExactBasisInv]
  set r := Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
  have hsq : hatSigma ΔT σ ^ 2 - r ^ 2 = -(trackingHatGamma ΔT γ ^ 2) := by linarith
  have hexp : (fun i : Fin 2 ↦ NormedSpace.exp (![r, -r] i)) = ![Real.exp r, Real.exp (-r)] := by
    ext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  rw [hexp, trackingExact_two_by_two_conj hγhat.ne' hspos.ne', hsq, Real.cosh_eq, Real.sinh_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    field_simp [hγhat.ne', hspos.ne']; all_goals ring
theorem one_lt_trackingExactD {ΔT σ : ℝ} (hΔT : 0 < ΔT) (hσ : 0 < σ) (γ : ℝ) :
    1 < trackingExactD ΔT σ γ := by
  set s := Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
  have hσhat : 0 < hatSigma ΔT σ := by rw [hatSigma_apply]; exact mul_pos hΔT hσ
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity); rw [trackingExactD_apply]
  linarith [Real.one_le_cosh s, div_pos (mul_pos hσhat (Real.sinh_pos_iff.mpr hs)) hs]
private lemma linear_ode_exp_step {ΔT μ : ℝ} (hΔT : 0 ≤ ΔT) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) ΔT, HasDerivAt f (μ * f t) t) :
    f ΔT = Real.exp (μ * ΔT) * f 0 := by
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) ΔT, HasDerivAt (fun t ↦ Real.exp (-μ * t) * f t) 0 t := by
    rw [Set.uIcc_of_le hΔT]; intro t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ)).exp
    convert hexp.mul (hf t ht) using 1; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hu intervalIntegrable_const
  rw [intervalIntegral.integral_zero, mul_zero, Real.exp_zero, one_mul, eq_comm, sub_eq_zero]
    at hint
  calc f ΔT = Real.exp (μ * ΔT) * (Real.exp (-μ * ΔT) * f ΔT) := by
        rw [← mul_assoc, ← Real.exp_add, show μ * ΔT + -μ * ΔT = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (μ * ΔT) * f 0 := by rw [hint]

/-- Scalar continuous tracking optimality ODE system on `[0, ΔT]`. -/
def IsTrackingScalarODESubsystem (ΔT σ γ : ℝ) (yd y lamHat : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) ΔT, HasDerivAt y (-σ * y t - lamHat t / Real.sqrt γ) t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) ΔT, HasDerivAt lamHat ((yd t - y t) / Real.sqrt γ + σ * lamHat t) t)
@[simp] theorem isTrackingScalarODESubsystem_iff (ΔT σ γ : ℝ) (yd y lamHat : ℝ → ℝ) :
    IsTrackingScalarODESubsystem ΔT σ γ yd y lamHat ↔
      (∀ t ∈ Set.Icc (0 : ℝ) ΔT, HasDerivAt y (-σ * y t - lamHat t / Real.sqrt γ) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ΔT,
        HasDerivAt lamHat ((yd t - y t) / Real.sqrt γ + σ * lamHat t) t) := by rfl
private lemma trackingScalarODE_mode_step {ΔT σ γ r : ℝ} (hΔT : 0 < ΔT) (hγ : 0 < γ) (hr : r ≠ 0)
    (hrsq : r ^ 2 = hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2) {y lamHat : ℝ → ℝ}
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) ΔT, HasDerivAt y (-σ * y t - lamHat t / Real.sqrt γ) t)
    (hlam : ∀ t ∈ Set.Icc (0 : ℝ) ΔT, HasDerivAt lamHat (((0 : ℝ) - y t) / Real.sqrt γ +
      σ * lamHat t) t) :
    (-trackingHatGamma ΔT γ * y ΔT + (hatSigma ΔT σ + r) * lamHat ΔT) / (2 * r) =
      Real.exp r * ((-trackingHatGamma ΔT γ * y 0 + (hatSigma ΔT σ + r) * lamHat 0) / (2 * r)) := by
  have hsq : (Real.sqrt γ) ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hc := linear_ode_exp_step hΔT.le (μ := r / ΔT)
    (f := fun t ↦ (-trackingHatGamma ΔT γ * y t + (hatSigma ΔT σ + r) * lamHat t) / (2 * r))
    fun t ht ↦ by
      convert (((hy t ht).const_mul (-trackingHatGamma ΔT γ)).add
        ((hlam t ht).const_mul (hatSigma ΔT σ + r))).div_const (2 * r) using 1
      rw [hatSigma_apply, trackingHatGamma_apply] at hrsq ⊢
      field_simp [hr, hΔT.ne', hsq] at hrsq ⊢; linear_combination lamHat t * hrsq
  rwa [div_mul_cancel₀ _ hΔT.ne'] at hc

/-- Homogeneous scalar tracking ODE solutions evolve by
`NormedSpace.exp (trackingExactGenerator ΔT σ γ)`. -/
theorem trackingScalarODE_homogeneous_mexp {ΔT σ γ : ℝ} (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ)
    {y lamHat : ℝ → ℝ} (hsys : IsTrackingScalarODESubsystem ΔT σ γ 0 y lamHat) :
    ![y ΔT, lamHat ΔT] = NormedSpace.exp (trackingExactGenerator ΔT σ γ) *ᵥ ![y 0, lamHat 0] := by
  rcases hsys with ⟨hy, hlam⟩
  rcases trackingExactGenerator_diagonalization hΔT hσ hγ with ⟨hunit, hinv, hdiag⟩
  rcases trackingExact_rad_props hΔT hσ hγ with ⟨_, _, hspos, hssq⟩
  rw [hdiag, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, Pi.exp_def, hinv]
  set r := Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
  have hw0 := trackingScalarODE_mode_step hΔT hγ hspos.ne' hssq hy hlam
  have hw1 := trackingScalarODE_mode_step hΔT hγ (neg_ne_zero.mpr hspos.ne')
    (by linear_combination hssq) hy hlam
  have hrne : Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2) ≠ 0 := hspos.ne'
  have hvec : trackingExactBasisInv ΔT σ γ *ᵥ ![y ΔT, lamHat ΔT] =
      (Matrix.diagonal fun i : Fin 2 ↦ NormedSpace.exp (![r, -r] i)) *ᵥ
        (trackingExactBasisInv ΔT σ γ *ᵥ ![y 0, lamHat 0]) := by
    ext i; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, trackingExactBasisInv,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        one_ne_zero, zero_ne_one, ← Real.exp_eq_exp_ℝ]
    · dsimp only [r] at hw0 ⊢; field_simp [hrne] at hw0 ⊢; ring_nf at hw0 ⊢; linarith
    · dsimp only [r] at hw1 ⊢; field_simp [hrne] at hw1 ⊢; ring_nf at hw1 ⊢; linarith
  have hBinv : trackingExactBasis ΔT σ γ * trackingExactBasisInv ΔT σ γ = 1 := by
    rw [← hinv]; exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  simpa only [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec, Matrix.mul_assoc] using
    congrArg (trackingExactBasis ΔT σ γ *ᵥ ·) hvec

/-- Boundary-value elimination of `[y_l, λ̂_l] = exp(M) [y_{l-1}, λ̂_{l-1}] + [v, w]` yields
`φ = d⁻¹` and `ψ = -d⁻¹ c`. -/
theorem trackingExact_elimination_of_mexp {ΔT σ γ : ℝ} (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ)
    {yPrev yNext lamPrev lamNext v w : ℝ}
    (hmexp : ![yNext, lamNext] =
      NormedSpace.exp (trackingExactGenerator ΔT σ γ) *ᵥ ![yPrev, lamPrev] + ![v, w]) :
    yNext = trackingExactPhi ΔT σ γ * yPrev - trackingExactPsi ΔT σ γ * lamNext +
        (v - trackingExactC ΔT σ γ * (trackingExactD ΔT σ γ)⁻¹ * w) ∧
      lamPrev = trackingExactPsi ΔT σ γ * yPrev + trackingExactPhi ΔT σ γ * lamNext -
        (trackingExactD ΔT σ γ)⁻¹ * w := by
  rw [exp_trackingExactGenerator hΔT hσ hγ] at hmexp
  rcases trackingExact_rad_props hΔT hσ hγ with ⟨_, _, hspos, hssq⟩
  set r := Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
  set a := Real.cosh r - hatSigma ΔT σ * Real.sinh r / r
  set c := trackingExactC ΔT σ γ; set d := trackingExactD ΔT σ γ
  have hdet : a * d - c ^ 2 = 1 := by
    dsimp only [a, c, d]; rw [trackingExactD_apply, trackingExactC_apply]
    change (Real.cosh r - hatSigma ΔT σ * Real.sinh r / r) *
        (Real.cosh r + hatSigma ΔT σ * Real.sinh r / r) -
        (-trackingHatGamma ΔT γ * Real.sinh r / r) ^ 2 = 1
    field_simp [hspos.ne']; nlinarith [hssq, Real.cosh_sq_sub_sinh_sq r]
  have hdne : d ≠ 0 := by linarith [one_lt_trackingExactD hΔT hσ γ]
  have hrow0 := congrFun hmexp 0; have hrow1 := congrFun hmexp 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.add_apply] at hrow0 hrow1
  have hlam : lamPrev = (lamNext - c * yPrev - w) / d := by rw [eq_div_iff hdne]; linarith
  rw [trackingExactPhi_apply, trackingExactPsi_apply]
  change yNext = d⁻¹ * yPrev - (-d⁻¹ * c) * lamNext + (v - c * d⁻¹ * w) ∧
    lamPrev = (-d⁻¹ * c) * yPrev + d⁻¹ * lamNext - d⁻¹ * w; rw [inv_eq_one_div d]
  exact ⟨by rw [hrow0, hlam]; field_simp [hdne]; linear_combination yPrev * hdet,
    by rw [hlam]; field_simp [hdne]; ring⟩

/-- Modal admissibility `0 < φ < 1` and `0 < ψ` for exact tracking propagators (`ΔT, σ, γ > 0`). -/
theorem isAdmissibleModalPropagator_trackingExact {ΔT σ γ : ℝ}
    (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    IsAdmissibleModalPropagator (trackingExactPhi ΔT σ γ) (trackingExactPsi ΔT σ γ) := by
  have hd : 1 < trackingExactD ΔT σ γ := one_lt_trackingExactD hΔT hσ γ
  rcases trackingExact_rad_props hΔT hσ hγ with ⟨_, hγhat, hs, _⟩
  set s := Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2)
  have hc_neg : trackingExactC ΔT σ γ < 0 := by
    have hpos := div_pos (mul_pos hγhat (Real.sinh_pos_iff.mpr hs)) hs
    rw [trackingExactC_apply]; change -trackingHatGamma ΔT γ * Real.sinh s / s < 0
    rw [neg_mul, neg_div]; exact neg_lt_zero.mpr hpos
  refine (isAdmissibleModalPropagator_iff ..).mpr ⟨inv_pos.mpr (by linarith),
    inv_lt_one_of_one_lt₀ hd, ?_⟩
  rw [trackingExactPsi_apply]; nlinarith [inv_pos.mpr (by linarith : 0 < trackingExactD ΔT σ γ)]

/-- Matrix-level exact tracking propagators on `hK : K.PosDef`. -/
theorem lemma3_2_tracking_exact_assumptions (hK : K.PosDef) {ΔT γ : ℝ}
    (hΔT : 0 < ΔT) (hγ : 0 < γ) (bP bQ : Fin M → ℝ) :
    let Φ := spectralMapMatrix hK (fun σ ↦ trackingExactPhi ΔT σ γ)
    let Ψ := spectralMapMatrix hK (fun σ ↦ trackingExactPsi ΔT σ γ)
    IsLinearDiffusiveTrackingPropagator hK (fun σ ↦ trackingExactPhi ΔT σ γ)
      (fun σ ↦ trackingExactPsi ΔT σ γ) Φ Ψ bP bQ
      (fun y0 lam1 ↦ Φ *ᵥ y0 - Ψ *ᵥ lam1 + bP) (fun y0 lam1 ↦ Ψ *ᵥ y0 + Φ *ᵥ lam1 + bQ) := by
  exact mk_linearDiffusiveTracking hK bP bQ fun m ↦
    isAdmissibleModalPropagator_trackingExact hΔT (hK.eigenvalues_pos m) hγ

end TrackingExact

/-! ### Lemmas 3.3, 3.4, and 3.5: Terminal-cost propagators (FDTO IE, FOTD IE, and Exact) -/

section TerminalPropagators

/-- Modal damping eigenvalue `φ = (1 + σ τ)^{-J}` for `J`-step FDTO implicit-Euler terminal cost. -/
noncomputable def terminalFDTOIEPhi (J : ℕ) (τ σ : ℝ) : ℝ := ((1 + σ * τ) ^ J)⁻¹
@[simp] theorem terminalFDTOIEPhi_apply (J : ℕ) (τ σ : ℝ) :
    terminalFDTOIEPhi J τ σ = ((1 + σ * τ) ^ J)⁻¹ := by rfl
theorem terminalFDTOIEPhi_eq_zpow (J : ℕ) (τ σ : ℝ) :
    terminalFDTOIEPhi J τ σ = (1 + σ * τ) ^ (-(J : ℤ)) := by
  rw [zpow_neg, zpow_natCast, terminalFDTOIEPhi_apply]

/-- Modal coupling eigenvalue `ψ = (1 - φ²) / (γ σ (2 + σ τ))` for `J`-step FDTO implicit Euler. -/
noncomputable def terminalFDTOIEPsi (J : ℕ) (τ σ γ : ℝ) : ℝ :=
  (1 - terminalFDTOIEPhi J τ σ ^ 2) / (γ * σ * (2 + σ * τ))
@[simp] theorem terminalFDTOIEPsi_apply (J : ℕ) (τ σ γ : ℝ) :
    terminalFDTOIEPsi J τ σ γ =
      (1 - terminalFDTOIEPhi J τ σ ^ 2) / (γ * σ * (2 + σ * τ)) := by rfl

/-- Scalar `J`-step FDTO implicit-Euler terminal-cost subinterval system. -/
def IsTerminalFDTOIESubsystem (J : ℕ) (τ σ γ : ℝ) (y lam : ℕ → ℝ) : Prop :=
  ∀ j < J, y (j + 1) = (1 + σ * τ)⁻¹ * (y j - (τ / γ) * lam j) ∧
    lam j = (1 + σ * τ)⁻¹ * lam (j + 1)
@[simp] theorem isTerminalFDTOIESubsystem_iff (J : ℕ) (τ σ γ : ℝ) (y lam : ℕ → ℝ) :
    IsTerminalFDTOIESubsystem J τ σ γ y lam ↔
      ∀ j < J, y (j + 1) = (1 + σ * τ)⁻¹ * (y j - (τ / γ) * lam j) ∧
        lam j = (1 + σ * τ)⁻¹ * lam (j + 1) := by rfl

/-- Geometric sum identity `∑_{j=0}^{J-1} (1 + σ τ)^{-2(j+1)} = (1 - φ²) / (σ τ (2 + σ τ))`. -/
theorem terminalFDTOIE_geom_sum (J : ℕ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    (∑ j ∈ Finset.range J, ((1 + σ * τ)⁻¹) ^ (2 * (j + 1))) =
      (1 - terminalFDTOIEPhi J τ σ ^ 2) / (σ * τ * (2 + σ * τ)) := by
  have hζne : 1 + σ * τ ≠ 0 := by linarith [mul_pos hσ hτ]
  have hden : σ * τ * (2 + σ * τ) ≠ 0 := by have := mul_pos hσ hτ; positivity
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, terminalFDTOIEPhi_apply, terminalFDTOIEPhi_apply,
      inv_pow (1 + σ * τ)]
    have hpk : ((1 + σ * τ) ^ k) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero k hζne)
    have hpk1 : ((1 + σ * τ) ^ (k + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero (k + 1) hζne)
    rw [show (1 + σ * τ) ^ (2 * (k + 1)) = ((1 + σ * τ) ^ (k + 1)) ^ 2 by ring,
      inv_pow ((1 + σ * τ) ^ k), inv_pow ((1 + σ * τ) ^ (k + 1)),
      inv_eq_one_div (((1 + σ * τ) ^ k) ^ 2), inv_eq_one_div (((1 + σ * τ) ^ (k + 1)) ^ 2)]
    field_simp [hden, hpk, hpk1]; ring
private lemma terminalIE_elim_aux (J : ℕ) {τ σ α : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) {y lam : ℕ → ℝ}
    (hsys : ∀ j < J, y (j + 1) = (1 + σ * τ)⁻¹ * y j - α * lam (j + 1) ∧
      lam j = (1 + σ * τ)⁻¹ * lam (j + 1)) :
    y J = ((1 + σ * τ) ^ J)⁻¹ * y 0 -
        α * (1 + σ * τ) ^ 2 * (1 - (((1 + σ * τ) ^ J)⁻¹) ^ 2) / (σ * τ * (2 + σ * τ)) * lam J ∧
      lam 0 = ((1 + σ * τ) ^ J)⁻¹ * lam J := by
  suffices hsum : y J = ((1 + σ * τ) ^ J)⁻¹ * y 0 -
      α * (1 + σ * τ) ^ 2 * (∑ j ∈ Finset.range J, ((1 + σ * τ)⁻¹) ^ (2 * (j + 1))) * lam J ∧
      lam 0 = ((1 + σ * τ) ^ J)⁻¹ * lam J by
    rwa [terminalFDTOIE_geom_sum J hτ hσ, terminalFDTOIEPhi_apply, ← mul_div_assoc] at hsum
  have hq : (1 + σ * τ) * (1 + σ * τ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith [mul_pos hσ hτ])
  induction J with
  | zero => simp
  | succ k ih =>
    rcases ih (fun j hj ↦ hsys j (Nat.lt_succ_of_lt hj)) with ⟨hyk, hlam0⟩
    rcases hsys k (Nat.lt_succ_self k) with ⟨hy_step, hlam_step⟩
    refine ⟨?_, by rw [hlam0, hlam_step, pow_succ (1 + σ * τ) k, mul_inv]; ring⟩
    have hshift : (∑ j ∈ Finset.range (k + 1), ((1 + σ * τ)⁻¹) ^ (2 * (j + 1))) =
        ((1 + σ * τ)⁻¹) ^ 2 * (∑ j ∈ Finset.range k, ((1 + σ * τ)⁻¹) ^ (2 * (j + 1))) +
          ((1 + σ * τ)⁻¹) ^ 2 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hy_step, hyk, hlam_step, pow_succ (1 + σ * τ) k, mul_inv, hshift]
    linear_combination α * ((1 + σ * τ) * (1 + σ * τ)⁻¹ + 1) * lam (k + 1) * hq

/-- Eliminating intermediate substeps of `IsTerminalFDTOIESubsystem` yields `terminalFDTOIEPhi`
and `terminalFDTOIEPsi`. -/
theorem terminalFDTOIE_subsystem_elimination (J : ℕ) {τ σ γ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hγ : 0 < γ) {y lam : ℕ → ℝ}
    (hsys : IsTerminalFDTOIESubsystem J τ σ γ y lam) :
    y J = terminalFDTOIEPhi J τ σ * y 0 - terminalFDTOIEPsi J τ σ γ * lam J ∧
      lam 0 = terminalFDTOIEPhi J τ σ * lam J := by
  rcases terminalIE_elim_aux J hτ hσ (α := (τ / γ) * ((1 + σ * τ)⁻¹) ^ 2) (y := y) (lam := lam)
    (fun j hj ↦ ⟨by rw [(hsys j hj).1, (hsys j hj).2]; ring, (hsys j hj).2⟩) with ⟨hyJ, hlam0⟩
  refine ⟨hyJ.trans ?_, hlam0⟩; have hζne : 1 + σ * τ ≠ 0 := by linarith [mul_pos hσ hτ]
  rw [terminalFDTOIEPhi_apply, terminalFDTOIEPsi_apply, terminalFDTOIEPhi_apply,
    inv_eq_one_div (1 + σ * τ)]
  field_simp [hζne, hτ.ne', hσ.ne', hγ.ne', (by linarith [mul_pos hσ hτ] : 2 + σ * τ ≠ 0)]
theorem isAdmissibleModalPropagator_terminalFDTOIE {J : ℕ} (hJ : 1 ≤ J) {τ σ γ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hγ : 0 < γ) :
    IsAdmissibleModalPropagator (terminalFDTOIEPhi J τ σ) (terminalFDTOIEPsi J τ σ γ) := by
  have hpow : 1 < (1 + σ * τ) ^ J := one_lt_pow₀ (by linarith [mul_pos hσ hτ]) (by omega)
  have hφpos : 0 < terminalFDTOIEPhi J τ σ := inv_pos.mpr (by linarith)
  have hφlt : terminalFDTOIEPhi J τ σ < 1 := inv_lt_one_of_one_lt₀ hpow
  refine (isAdmissibleModalPropagator_iff ..).mpr ⟨hφpos, hφlt, ?_⟩
  rw [terminalFDTOIEPsi_apply]; have : 0 < 2 + σ * τ := by linarith [mul_pos hσ hτ]
  exact div_pos (by nlinarith) (by positivity)

/-- Matrix-level `J`-step FDTO implicit-Euler terminal-cost propagators on `hK : K.PosDef`. -/
theorem lemma3_3_terminal_fdto_ie_assumptions (hK : K.PosDef) {J : ℕ} (hJ : 1 ≤ J) {τ γ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) :
    let Φ := spectralMapMatrix hK (fun σ ↦ terminalFDTOIEPhi J τ σ)
    let Ψ := spectralMapMatrix hK (fun σ ↦ terminalFDTOIEPsi J τ σ γ)
    IsLinearDiffusiveTerminalPropagator hK (fun σ ↦ terminalFDTOIEPhi J τ σ)
      (fun σ ↦ terminalFDTOIEPsi J τ σ γ) Φ Ψ (fun y0 lamJ ↦ Φ *ᵥ y0 - Ψ *ᵥ lamJ + 0)
      (fun y0 lamJ ↦ (0 : Matrix (Fin M) (Fin M) ℝ) *ᵥ y0 + Φ *ᵥ lamJ + 0) := by
  exact mk_linearDiffusiveTerminal hK fun m ↦
    isAdmissibleModalPropagator_terminalFDTOIE hJ hτ (hK.eigenvalues_pos m) hγ

/-- Modal damping eigenvalue `φ = (1 + σ τ)^{-J}` for `J`-step FOTD implicit-Euler terminal cost. -/
noncomputable def terminalFOTDIEPhi (J : ℕ) (τ σ : ℝ) : ℝ := ((1 + σ * τ) ^ J)⁻¹
@[simp] theorem terminalFOTDIEPhi_apply (J : ℕ) (τ σ : ℝ) :
    terminalFOTDIEPhi J τ σ = ((1 + σ * τ) ^ J)⁻¹ := by rfl

/-- Repaired modal coupling eigenvalue `ψ = (1 - φ²)(1 + σ̂_τ) / (γ σ (2 + σ τ))` for `J`-step
FOTD implicit-Euler terminal cost. -/
noncomputable def terminalFOTDIEPsi (J : ℕ) (τ σ γ : ℝ) : ℝ :=
  (1 - terminalFOTDIEPhi J τ σ ^ 2) * (1 + hatSigmaStep τ σ) / (γ * σ * (2 + σ * τ))
@[simp] theorem terminalFOTDIEPsi_apply (J : ℕ) (τ σ γ : ℝ) :
    terminalFOTDIEPsi J τ σ γ =
      (1 - terminalFOTDIEPhi J τ σ ^ 2) * (1 + hatSigmaStep τ σ) / (γ * σ * (2 + σ * τ)) := by rfl

/-- Printed `J`-independent expression `(1 - φ_τ²)(1 + σ̂_τ) / (γ σ (2 + σ τ))` using single-step
`φ_τ = (1 + σ τ)⁻¹`. -/
noncomputable def printedTerminalFOTDIEPsi (τ σ γ : ℝ) : ℝ :=
  (1 - ((1 + σ * τ)⁻¹) ^ 2) * (1 + hatSigmaStep τ σ) / (γ * σ * (2 + σ * τ))
@[simp] theorem printedTerminalFOTDIEPsi_apply (τ σ γ : ℝ) :
    printedTerminalFOTDIEPsi τ σ γ =
      (1 - ((1 + σ * τ)⁻¹) ^ 2) * (1 + hatSigmaStep τ σ) / (γ * σ * (2 + σ * τ)) := by rfl

/-- Scalar `J`-step FOTD implicit-Euler terminal-cost subinterval system. -/
def IsTerminalFOTDIESubsystem (J : ℕ) (τ σ γ : ℝ) (y lam : ℕ → ℝ) : Prop :=
  ∀ j < J, y (j + 1) = (1 + σ * τ)⁻¹ * (y j - (τ / γ) * lam (j + 1)) ∧
    lam j = (1 + σ * τ)⁻¹ * lam (j + 1)
@[simp] theorem isTerminalFOTDIESubsystem_iff (J : ℕ) (τ σ γ : ℝ) (y lam : ℕ → ℝ) :
    IsTerminalFOTDIESubsystem J τ σ γ y lam ↔
      ∀ j < J, y (j + 1) = (1 + σ * τ)⁻¹ * (y j - (τ / γ) * lam (j + 1)) ∧
        lam j = (1 + σ * τ)⁻¹ * lam (j + 1) := by rfl

/-- Eliminating intermediate substeps of `IsTerminalFOTDIESubsystem` yields `terminalFOTDIEPhi`
and the repaired `terminalFOTDIEPsi`. -/
theorem terminalFOTDIE_subsystem_elimination (J : ℕ) {τ σ γ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hγ : 0 < γ) {y lam : ℕ → ℝ}
    (hsys : IsTerminalFOTDIESubsystem J τ σ γ y lam) :
    y J = terminalFOTDIEPhi J τ σ * y 0 - terminalFOTDIEPsi J τ σ γ * lam J ∧
      lam 0 = terminalFOTDIEPhi J τ σ * lam J := by
  rcases terminalIE_elim_aux J hτ hσ (α := (τ / γ) * (1 + σ * τ)⁻¹) (y := y) (lam := lam)
    (fun j hj ↦ ⟨by rw [(hsys j hj).1]; ring, (hsys j hj).2⟩) with ⟨hyJ, hlam0⟩
  refine ⟨hyJ.trans ?_, hlam0⟩; have hζne : 1 + σ * τ ≠ 0 := by linarith [mul_pos hσ hτ]
  rw [terminalFOTDIEPhi_apply, terminalFOTDIEPsi_apply, terminalFOTDIEPhi_apply,
    hatSigmaStep_apply, inv_eq_one_div (1 + σ * τ)]
  field_simp [hζne, hτ.ne', hσ.ne', hγ.ne', (by linarith [mul_pos hσ hτ] : 2 + σ * τ ≠ 0)]
theorem isAdmissibleModalPropagator_terminalFOTDIE {J : ℕ} (hJ : 1 ≤ J) {τ σ γ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hγ : 0 < γ) :
    IsAdmissibleModalPropagator (terminalFOTDIEPhi J τ σ) (terminalFOTDIEPsi J τ σ γ) := by
  rcases (isAdmissibleModalPropagator_iff _ _).mp
      (isAdmissibleModalPropagator_terminalFDTOIE hJ hτ hσ hγ) with ⟨hφpos, hφlt, hψfdto⟩
  refine (isAdmissibleModalPropagator_iff ..).mpr ⟨hφpos, hφlt, ?_⟩
  have hrel : terminalFOTDIEPsi J τ σ γ = terminalFDTOIEPsi J τ σ γ * (1 + hatSigmaStep τ σ) := by
    rw [terminalFOTDIEPsi_apply, terminalFDTOIEPsi_apply, terminalFOTDIEPhi_apply,
      terminalFDTOIEPhi_apply, mul_div_right_comm]
  rw [hrel]; exact mul_pos hψfdto (zero_lt_one.trans (one_lt_add_hatSigmaStep hτ hσ))

/-- Matrix-level `J`-step FOTD implicit-Euler terminal-cost propagators on `hK : K.PosDef`. -/
theorem lemma3_4_terminal_fotd_ie_assumptions (hK : K.PosDef) {J : ℕ} (hJ : 1 ≤ J) {τ γ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) :
    let Φ := spectralMapMatrix hK (fun σ ↦ terminalFOTDIEPhi J τ σ)
    let Ψ := spectralMapMatrix hK (fun σ ↦ terminalFOTDIEPsi J τ σ γ)
    IsLinearDiffusiveTerminalPropagator hK (fun σ ↦ terminalFOTDIEPhi J τ σ)
      (fun σ ↦ terminalFOTDIEPsi J τ σ γ) Φ Ψ (fun y0 lamJ ↦ Φ *ᵥ y0 - Ψ *ᵥ lamJ + 0)
      (fun y0 lamJ ↦ (0 : Matrix (Fin M) (Fin M) ℝ) *ᵥ y0 + Φ *ᵥ lamJ + 0) := by
  exact mk_linearDiffusiveTerminal hK fun m ↦
    isAdmissibleModalPropagator_terminalFOTDIE hJ hτ (hK.eigenvalues_pos m) hγ

/-- Off-diagonal entry `b = -γ̂ sinh(σ̂) / σ̂` for exact terminal-cost propagation. -/
noncomputable def terminalExactB (ΔT σ γ : ℝ) : ℝ :=
  -terminalHatGamma ΔT γ * (Real.sinh (hatSigma ΔT σ) / hatSigma ΔT σ)
@[simp] theorem terminalExactB_apply (ΔT σ γ : ℝ) :
    terminalExactB ΔT σ γ =
      -terminalHatGamma ΔT γ * (Real.sinh (hatSigma ΔT σ) / hatSigma ΔT σ) := by rfl

/-- Diagonal entry `d = exp(σ̂)` for exact terminal-cost propagation. -/
noncomputable def terminalExactD (ΔT σ : ℝ) : ℝ := Real.exp (hatSigma ΔT σ)
@[simp] theorem terminalExactD_apply (ΔT σ : ℝ) :
    terminalExactD ΔT σ = Real.exp (hatSigma ΔT σ) := by rfl

/-- Exact terminal-cost modal damping eigenvalue `φ = d⁻¹`. -/
noncomputable def terminalExactPhi (ΔT σ : ℝ) : ℝ := (terminalExactD ΔT σ)⁻¹
@[simp] theorem terminalExactPhi_apply (ΔT σ : ℝ) :
    terminalExactPhi ΔT σ = (terminalExactD ΔT σ)⁻¹ := by rfl
theorem terminalExactPhi_eq_exp_neg (ΔT σ : ℝ) :
    terminalExactPhi ΔT σ = Real.exp (-hatSigma ΔT σ) := by
  rw [terminalExactPhi_apply, terminalExactD_apply, Real.exp_neg]

/-- Exact terminal-cost modal coupling eigenvalue `ψ = -d⁻¹ b`. -/
noncomputable def terminalExactPsi (ΔT σ γ : ℝ) : ℝ :=
  -(terminalExactD ΔT σ)⁻¹ * terminalExactB ΔT σ γ
@[simp] theorem terminalExactPsi_apply (ΔT σ γ : ℝ) :
    terminalExactPsi ΔT σ γ = -(terminalExactD ΔT σ)⁻¹ * terminalExactB ΔT σ γ := by rfl

/-- Scalar continuous terminal-cost optimality ODE system on `[0, ΔT]`. -/
def IsTerminalExactSubsystem (ΔT σ γ : ℝ) (y lam : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) ΔT, HasDerivAt y (-σ * y t - (1 / γ) * lam t) t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) ΔT, HasDerivAt lam (σ * lam t) t)
@[simp] theorem isTerminalExactSubsystem_iff (ΔT σ γ : ℝ) (y lam : ℝ → ℝ) :
    IsTerminalExactSubsystem ΔT σ γ y lam ↔
      (∀ t ∈ Set.Icc (0 : ℝ) ΔT, HasDerivAt y (-σ * y t - (1 / γ) * lam t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ΔT, HasDerivAt lam (σ * lam t) t) := by rfl

/-- Integrating `IsTerminalExactSubsystem` over `[0, ΔT]` yields `terminalExactPhi` and
`terminalExactPsi`. -/
theorem terminalExact_subsystem_elimination {ΔT σ γ : ℝ}
    (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) {y lam : ℝ → ℝ}
    (hsys : IsTerminalExactSubsystem ΔT σ γ y lam) :
    y ΔT = terminalExactPhi ΔT σ * y 0 - terminalExactPsi ΔT σ γ * lam ΔT ∧
      lam 0 = terminalExactPhi ΔT σ * lam ΔT := by
  rcases hsys with ⟨hy, hlam⟩
  have hγne := hγ.ne'; have hσne := hσ.ne'; have hΔTne := hΔT.ne'
  have hc1 := linear_ode_exp_step hΔT.le hlam
  have hc2 := linear_ode_exp_step hΔT.le (μ := -σ)
    (f := fun t ↦ y t + (1 / (2 * γ * σ)) * lam t) fun t ht ↦ by
      convert (hy t ht).add ((hlam t ht).const_mul (1 / (2 * γ * σ))) using 1
      field_simp [hγne, hσne]; ring
  have hlam0 : lam 0 = Real.exp (-hatSigma ΔT σ) * lam ΔT := by
    calc lam 0 = Real.exp (-σ * ΔT) * (Real.exp (σ * ΔT) * lam 0) := by
          rw [← mul_assoc, ← Real.exp_add, show -σ * ΔT + σ * ΔT = 0 by ring, Real.exp_zero,
            one_mul]
      _ = Real.exp (-hatSigma ΔT σ) * lam ΔT := by
          rw [← hc1, hatSigma_apply, show -σ * ΔT = -(ΔT * σ) by ring]
  have hpsi : terminalExactPsi ΔT σ γ = (1 - Real.exp (-hatSigma ΔT σ) ^ 2) / (2 * γ * σ) := by
    have hexpne : Real.exp (hatSigma ΔT σ) ≠ 0 := (Real.exp_pos _).ne'
    rw [terminalExactPsi_apply, terminalExactD_apply, terminalExactB_apply, Real.sinh_eq,
      Real.exp_neg, hatSigma_apply, terminalHatGamma_apply, inv_eq_one_div]
    field_simp [hΔTne, hγne, hσne, hexpne]
  refine ⟨?_, by rwa [terminalExactPhi_eq_exp_neg]⟩
  rw [hlam0, show -σ * ΔT = -hatSigma ΔT σ by rw [hatSigma_apply]; ring] at hc2
  rw [terminalExactPhi_eq_exp_neg, hpsi]; field_simp [hγne, hσne] at hc2 ⊢; linarith
theorem isAdmissibleModalPropagator_terminalExact {ΔT σ γ : ℝ}
    (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    IsAdmissibleModalPropagator (terminalExactPhi ΔT σ) (terminalExactPsi ΔT σ γ) := by
  have hσhat : 0 < hatSigma ΔT σ := by rw [hatSigma_apply]; exact mul_pos hΔT hσ
  have hγhat : 0 < terminalHatGamma ΔT γ := by rw [terminalHatGamma_apply]; exact div_pos hΔT hγ
  have hd : 1 < terminalExactD ΔT σ := by
    rw [terminalExactD_apply]; exact Real.one_lt_exp_iff.mpr hσhat
  refine (isAdmissibleModalPropagator_iff ..).mpr ⟨inv_pos.mpr (by linarith),
    inv_lt_one_of_one_lt₀ hd, ?_⟩
  rw [terminalExactPsi_apply, terminalExactB_apply]
  have hpos := mul_pos hγhat (div_pos (Real.sinh_pos_iff.mpr hσhat) hσhat)
  nlinarith [inv_pos.mpr (by linarith : 0 < terminalExactD ΔT σ)]
theorem spectralMapMatrix_terminalExactPhi (hK : K.PosDef) (ΔT : ℝ) :
    spectralMapMatrix hK (fun σ ↦ terminalExactPhi ΔT σ) = NormedSpace.exp ((-ΔT) • K) := by
  rw [← spectralMapMatrix_exp hK ΔT]
  congr 1; ext σ; rw [terminalExactPhi_eq_exp_neg, hatSigma_apply, neg_mul]

/-- Matrix-level exact terminal-cost propagators on `hK : K.PosDef`. -/
theorem lemma3_5_terminal_exact_assumptions (hK : K.PosDef) {ΔT γ : ℝ}
    (hΔT : 0 < ΔT) (hγ : 0 < γ) :
    let Φ := spectralMapMatrix hK (fun σ ↦ terminalExactPhi ΔT σ)
    let Ψ := spectralMapMatrix hK (fun σ ↦ terminalExactPsi ΔT σ γ)
    IsLinearDiffusiveTerminalPropagator hK (fun σ ↦ terminalExactPhi ΔT σ)
      (fun σ ↦ terminalExactPsi ΔT σ γ) Φ Ψ (fun y0 lam1 ↦ Φ *ᵥ y0 - Ψ *ᵥ lam1 + 0)
      (fun y0 lam1 ↦ (0 : Matrix (Fin M) (Fin M) ℝ) *ᵥ y0 + Φ *ᵥ lam1 + 0) := by
  exact mk_linearDiffusiveTerminal hK fun m ↦
    isAdmissibleModalPropagator_terminalExact hΔT (hK.eigenvalues_pos m) hγ

end TerminalPropagators

/-! ### Source discrepancy witnesses (Erratum 1 and Erratum 2) -/

section PropagatorErrata

/-- Explicit positive-definite propagator and target witness showing that the printed tracking and
terminal-cost branches of `Q̂` disagree with `trackingQHat` and `terminalQHat`. -/
theorem erratum1_eq2_2_swapped_QHat :
    ∃ (K₀ : Matrix (Fin 1) (Fin 1) ℝ) (hK : K₀.PosDef)
      (QTr QTc : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)) (yTarget : Fin 1 → ℝ),
      IsAffineAdjointPropagator (spectralMapMatrix hK (fun σ ↦ trackingIEPhi 1 1 σ 1))
        (spectralMapMatrix hK (fun σ ↦ trackingIEPsi 1 1 σ 1)) 0 QTr ∧
      IsAffineAdjointPropagator (spectralMapMatrix hK (fun σ ↦ terminalFDTOIEPhi 1 1 σ)) 0 0 QTc ∧
      printedTrackingQHat yTarget ≠ trackingQHat QTr ∧
      printedTerminalQHat QTc ≠ terminalQHat yTarget := by
  let hK : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := open scoped ComplexOrder in Matrix.PosDef.one
  let Φtr := spectralMapMatrix hK (fun σ ↦ trackingIEPhi 1 1 σ 1)
  let Ψtr := spectralMapMatrix hK (fun σ ↦ trackingIEPsi 1 1 σ 1)
  let Φtc := spectralMapMatrix hK (fun σ ↦ terminalFDTOIEPhi 1 1 σ)
  let QTr : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y lam ↦ Ψtr *ᵥ y + Φtr *ᵥ lam + 0
  let QTc : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun y lam ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y + Φtc *ᵥ lam + 0
  let yTarget : Fin 1 → ℝ := ![1]
  refine ⟨1, hK, QTr, QTc, yTarget, (isAffineAdjointPropagator_iff ..).mpr fun _ _ ↦ rfl,
    (isAffineAdjointPropagator_iff ..).mpr fun _ _ ↦ rfl, ?_, ?_⟩
  · intro h; have h0 := congrFun (congrFun h 0) 0; simp [QTr, yTarget] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; simp [QTc, yTarget] at h0

/-- Counterexample for `J = 2`, `τ = σ = γ = 1` showing that the `2`-step FOTD implicit-Euler
terminal-cost system gives `ψ = 5 / 8`, whereas `printedTerminalFOTDIEPsi 1 1 1 = 1 / 2`. -/
theorem erratum2_lemma3_4_counterexample :
    (∀ y0 lam2 : ℝ, ∃ y lam : ℕ → ℝ,
      y 0 = y0 ∧ lam 2 = lam2 ∧ IsTerminalFOTDIESubsystem 2 1 1 1 y lam ∧
      y 2 = (1 / 4 : ℝ) * y0 - (5 / 8 : ℝ) * lam2) ∧
    terminalFOTDIEPhi 2 1 1 = 1 / 4 ∧ terminalFOTDIEPsi 2 1 1 1 = 5 / 8 ∧
    printedTerminalFOTDIEPsi 1 1 1 = 1 / 2 ∧
    printedTerminalFOTDIEPsi 1 1 1 ≠ terminalFOTDIEPsi 2 1 1 1 := by
  refine ⟨?_, by norm_num [terminalFOTDIEPhi_apply],
    by norm_num [terminalFOTDIEPsi_apply, terminalFOTDIEPhi_apply, hatSigmaStep_apply],
    by norm_num [printedTerminalFOTDIEPsi_apply, hatSigmaStep_apply],
    by norm_num [printedTerminalFOTDIEPsi_apply, terminalFOTDIEPsi_apply,
      terminalFOTDIEPhi_apply, hatSigmaStep_apply]⟩
  intro y0 lam2
  let lam : ℕ → ℝ := fun n ↦
    if n = 0 then (1 / 4 : ℝ) * lam2 else if n = 1 then (1 / 2 : ℝ) * lam2 else lam2
  let y : ℕ → ℝ := fun n ↦
    if n = 0 then y0 else if n = 1 then (1 / 2 : ℝ) * y0 - (1 / 4 : ℝ) * lam2
    else (1 / 4 : ℝ) * y0 - (5 / 8 : ℝ) * lam2
  refine ⟨y, lam, by simp [y], by simp [lam], fun j hj ↦ ?_, by simp [y]⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · dsimp only [y, lam]; norm_num only; simp only [↓reduceIte]; exact ⟨by ring, by ring⟩
  · dsimp only [y, lam]; norm_num only; simp only [↓reduceIte]; exact ⟨by ring, trivial⟩

end PropagatorErrata

end Papers.arxiv_2304_09235
