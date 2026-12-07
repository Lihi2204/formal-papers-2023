module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengjing Wang, Peipei Tang, Wenling He,
   Meixia Lin, "Learning the Hub Graphical Lasso Model with the Structured Sparsity via an
   Efficient Algorithm", arXiv:2308.08852, https://arxiv.org/abs/2308.08852, DOI:
   https://doi.org/10.1007/s10915-025-02922-0. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.Optimization.FirstOrder.SemismoothChainRule
public import Papers.arxiv_2308_08852.Duality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral Proximal Operators and Fréchet Calculus of Negative Log-Determinant

This module establishes the spectral operators `phiPlus` and `phiMinus`, their smoothness, Fréchet
derivative, strong semismoothness, the Proposition 1 eigenpair-formula counterexample, and the
proximal mapping and Moreau envelope calculus for the negative log-determinant barrier. All
declarations and proofs rely solely on standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_08852

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius NNReal Topology

section
variable {p : ℕ}

private lemma frobenius_norm_sq_real (A : Matrix (Fin p) (Fin p) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma abs_entry_le_norm (A : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    |A i j| ≤ ‖A‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, frobenius_norm_sq_real]
  exact (Finset.single_le_sum (f := fun b ↦ A i b ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans <| Finset.single_le_sum (f := fun a ↦ ∑ b, A a b ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-! ### Spectral Operators, Smoothness, Strong Semismoothness, and Proximal Log-Determinant -/

/-- Positive scalar spectral branch `(√(x² + 4γ) + x) / 2`. -/
def phiPlusScalar (γ x : ℝ) : ℝ := (Real.sqrt (x ^ 2 + 4 * γ) + x) / 2
/-- Negative scalar spectral branch `(√(x² + 4γ) - x) / 2`. -/
def phiMinusScalar (γ x : ℝ) : ℝ := (Real.sqrt (x ^ 2 + 4 * γ) - x) / 2
theorem phiPlusScalar_def (γ x : ℝ) :
    phiPlusScalar γ x = (Real.sqrt (x ^ 2 + 4 * γ) + x) / 2 := by rfl
theorem phiMinusScalar_def (γ x : ℝ) :
    phiMinusScalar γ x = (Real.sqrt (x ^ 2 + 4 * γ) - x) / 2 := by rfl

/-- Coordinatewise positive spectral branch on `Fin p → ℝ`. -/
def phiPlusVec (γ : ℝ) (d : Fin p → ℝ) : Fin p → ℝ := fun i ↦ phiPlusScalar γ (d i)
/-- Coordinatewise negative spectral branch on `Fin p → ℝ`. -/
def phiMinusVec (γ : ℝ) (d : Fin p → ℝ) : Fin p → ℝ := fun i ↦ phiMinusScalar γ (d i)
theorem phiPlusVec_def (γ : ℝ) (d : Fin p → ℝ) :
    phiPlusVec γ d = fun i ↦ phiPlusScalar γ (d i) := by rfl
theorem phiMinusVec_def (γ : ℝ) (d : Fin p → ℝ) :
    phiMinusVec γ d = fun i ↦ phiMinusScalar γ (d i) := by rfl
@[simp, grind =] theorem phiPlusVec_apply (γ : ℝ) (d : Fin p → ℝ) (i : Fin p) :
    phiPlusVec γ d i = phiPlusScalar γ (d i) := by rfl
@[simp, grind =] theorem phiMinusVec_apply (γ : ℝ) (d : Fin p → ℝ) (i : Fin p) :
    phiMinusVec γ d i = phiMinusScalar γ (d i) := by rfl

theorem phiPlusScalar_pos {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : 0 < phiPlusScalar γ x := by
  have hlt : |x| < Real.sqrt (x ^ 2 + 4 * γ) :=
    Real.sqrt_sq_eq_abs x ▸ Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  rw [phiPlusScalar_def]; linarith [neg_abs_le x]

theorem phiMinusScalar_pos {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : 0 < phiMinusScalar γ x := by
  have hlt : |x| < Real.sqrt (x ^ 2 + 4 * γ) :=
    Real.sqrt_sq_eq_abs x ▸ Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  rw [phiMinusScalar_def]; linarith [le_abs_self x]

private lemma phiPlusScalar_mul_phiMinusScalar {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) :
    phiPlusScalar γ x * phiMinusScalar γ x = γ := by
  rw [phiPlusScalar_def, phiMinusScalar_def]
  linarith [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + 4 * γ)]

/-- Positive matrix spectral operator on `SymMatrix p`. -/
def phiPlus (γ : ℝ) (X : SymMatrix p) : SymMatrix p :=
  symOfIsSymm (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.isHermitian_spectralFun (phiPlusScalar γ) ⟨(X : Matrix (Fin p) (Fin p) ℝ), X.2⟩))
/-- Negative matrix spectral operator on `SymMatrix p`. -/
def phiMinus (γ : ℝ) (X : SymMatrix p) : SymMatrix p :=
  symOfIsSymm (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.isHermitian_spectralFun (phiMinusScalar γ) ⟨(X : Matrix (Fin p) (Fin p) ℝ), X.2⟩))

theorem phiPlus_def (γ : ℝ) (X : SymMatrix p) : phiPlus γ X = symOfIsSymm
    (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_spectralFun (phiPlusScalar γ)
      ⟨(X : Matrix (Fin p) (Fin p) ℝ), X.2⟩)) := by rfl
theorem phiMinus_def (γ : ℝ) (X : SymMatrix p) : phiMinus γ X = symOfIsSymm
    (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_spectralFun (phiMinusScalar γ)
      ⟨(X : Matrix (Fin p) (Fin p) ℝ), X.2⟩)) := by rfl

@[simp, grind =] theorem coe_phiPlus (γ : ℝ) (X : SymMatrix p) :
    ((phiPlus γ X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.spectralFun (phiPlusScalar γ) ⟨(X : Matrix (Fin p) (Fin p) ℝ), X.2⟩ := by
  rw [phiPlus_def, coe_symOfIsSymm]

@[simp, grind =] theorem coe_phiMinus (γ : ℝ) (X : SymMatrix p) :
    ((phiMinus γ X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.spectralFun (phiMinusScalar γ) ⟨(X : Matrix (Fin p) (Fin p) ℝ), X.2⟩ := by
  rw [phiMinus_def, coe_symOfIsSymm]

theorem exists_orth_antitone_eigendecomp (X : SymMatrix p) :
    ∃ (P : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ), P * Pᵀ = 1 ∧ Pᵀ * P = 1 ∧ Antitone d ∧
      (X : Matrix (Fin p) (Fin p) ℝ) = P * Matrix.diagonal d * Pᵀ := by
  have hX : (X : Matrix (Fin p) (Fin p) ℝ).IsHermitian := selfAdjoint.isHermitian_coe X
  let ψ : Fin p ≃ Fin (Fintype.card (Fin p)) := finCongr (Fintype.card_fin p).symm
  let φ : Fin (Fintype.card (Fin p)) ≃ Fin p := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e : Equiv.Perm (Fin p) := ψ.trans φ
  let d : Fin p → ℝ := fun i ↦ hX.eigenvalues₀ (ψ i)
  let Q : Matrix (Fin p) (Fin p) ℝ := (hX.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  let S : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i k ↦ if e k = i then 1 else 0
  have hd : Antitone d := fun i j hij ↦ hX.eigenvalues₀_antitone (by simpa [ψ] using hij)
  have hde (i : Fin p) : d (e.symm i) = hX.eigenvalues i := by
    simp only [d, e, Equiv.symm_trans_apply, Equiv.apply_symm_apply, Matrix.IsHermitian.eigenvalues]
    rfl
  have hQ1 : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.2
  have hQ2 : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
  have hS1 : S * Sᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, S, Matrix.of_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (e.symm i) (fun k _ hk ↦ by
      simp [show e k ≠ i from fun h ↦ hk (e.eq_symm_apply.mpr h)]) (by simp)]
    simp
  have hS2 : Sᵀ * S = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, S, Matrix.of_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (e i) (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    simp [e.injective.eq_iff, eq_comm]
  have hSd : S * Matrix.diagonal d * Sᵀ = Matrix.diagonal hX.eigenvalues := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, S, Matrix.of_apply,
      mul_ite, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single (e.symm i) (fun k _ hk ↦ by
      simp [show e k ≠ i from fun h ↦ hk (e.eq_symm_apply.mpr h)]) (by simp)]
    by_cases hij : i = j <;> simp [hij, hde]
  refine ⟨Q * S, d, ?_, ?_, hd, ?_⟩
  · calc (Q * S) * (Q * S)ᵀ = Q * (S * Sᵀ) * Qᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hS1, Matrix.mul_one, hQ1]
  · calc (Q * S)ᵀ * (Q * S) = Sᵀ * (Qᵀ * Q) * S := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ2, Matrix.mul_one, hS2]
  · calc (X : Matrix (Fin p) (Fin p) ℝ)
        = Q * Matrix.diagonal hX.eigenvalues * Qᵀ := by
          simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
            hX.spectral_theorem
      _ = Q * (S * Matrix.diagonal d * Sᵀ) * Qᵀ := by rw [hSd]
      _ = (Q * S) * Matrix.diagonal d * (Q * S)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma orth_conj_mul {P : Matrix (Fin p) (Fin p) ℝ} (hP : P * Pᵀ = 1) (u v : Fin p → ℝ) :
    (P * Matrix.diagonal u * Pᵀ) * (P * Matrix.diagonal v * Pᵀ) =
      P * Matrix.diagonal (fun i ↦ u i * v i) * Pᵀ := by
  calc (P * Matrix.diagonal u * Pᵀ) * (P * Matrix.diagonal v * Pᵀ)
      = P * (Matrix.diagonal u * (Pᵀ * P) * Matrix.diagonal v) * Pᵀ := by simp [Matrix.mul_assoc]
    _ = P * Matrix.diagonal (fun i ↦ u i * v i) * Pᵀ := by
        rw [mul_eq_one_comm.mp hP, mul_one, Matrix.diagonal_mul_diagonal]

private lemma orth_conj_const {P : Matrix (Fin p) (Fin p) ℝ} (hP : P * Pᵀ = 1) (c : ℝ) :
    P * Matrix.diagonal (fun _ ↦ c) * Pᵀ = c • 1 := by
  rw [← Matrix.smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, hP]

private lemma orth_conj_linear {P : Matrix (Fin p) (Fin p) ℝ} (c₁ c₂ : ℝ) (u v : Fin p → ℝ) :
    c₁ • (P * Matrix.diagonal u * Pᵀ) + c₂ • (P * Matrix.diagonal v * Pᵀ) =
      P * Matrix.diagonal (fun k ↦ c₁ * u k + c₂ * v k) * Pᵀ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp),
    Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp),
    Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp)]
  simp only [↓reduceIte]; ring

private lemma cfc_conj_orth (f : ℝ → ℝ) {P : Matrix (Fin p) (Fin p) ℝ} (hP : P * Pᵀ = 1)
    (d : Fin p → ℝ) :
    cfc f (P * Matrix.diagonal d * Pᵀ) = P * Matrix.diagonal (fun i ↦ f (d i)) * Pᵀ := by
  have hD : (Matrix.diagonal d).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)
  have hcfcD : cfc f (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ f (d i)) := by
    ext i j
    have heig : Matrix.toEuclideanLin (Matrix.diagonal d) (WithLp.toLp 2 (Pi.single j 1)) =
        d j • WithLp.toLp 2 (Pi.single j 1) := by ext k; simp [Matrix.toLpLin_apply, eq_comm]
    have hact := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp i)
      (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig)
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.diagonal_apply, PiLp.smul_apply, smul_eq_mul, Pi.single_apply] at hact ⊢
    rcases eq_or_ne i j with rfl | hij <;> simp_all
  have hPtP : Pᵀ * P = 1 := mul_eq_one_comm.mp hP
  have hA : (P * Matrix.diagonal d * Pᵀ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    simp [Matrix.IsSymm, Matrix.mul_assoc, Matrix.diagonal_transpose]
  have hcomm : (P * Matrix.diagonal d * Pᵀ) * P = P * Matrix.diagonal d := by
    simp [Matrix.mul_assoc, hPtP]
  calc cfc f (P * Matrix.diagonal d * Pᵀ)
      = (cfc f (P * Matrix.diagonal d * Pᵀ) * P) * Pᵀ := by simp [Matrix.mul_assoc, hP]
    _ = P * Matrix.diagonal (fun i ↦ f (d i)) * Pᵀ := by
        rw [hA.cfc_mul_eq_mul_cfc hD hcomm f, hcfcD]

theorem coe_phiPlus_of_orth_eigendecomp {γ : ℝ} {X : SymMatrix p} {P : Matrix (Fin p) (Fin p) ℝ}
    {d : Fin p → ℝ} (hP : P * Pᵀ = 1)
    (hX : (X : Matrix (Fin p) (Fin p) ℝ) = P * Matrix.diagonal d * Pᵀ) :
    ((phiPlus γ X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      P * Matrix.diagonal (phiPlusVec γ d) * Pᵀ := by
  rw [coe_phiPlus, Matrix.spectralFun_def, hX, cfc_conj_orth _ hP, phiPlusVec_def]

theorem coe_phiMinus_of_orth_eigendecomp {γ : ℝ} {X : SymMatrix p} {P : Matrix (Fin p) (Fin p) ℝ}
    {d : Fin p → ℝ} (hP : P * Pᵀ = 1)
    (hX : (X : Matrix (Fin p) (Fin p) ℝ) = P * Matrix.diagonal d * Pᵀ) :
    ((phiMinus γ X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      P * Matrix.diagonal (phiMinusVec γ d) * Pᵀ := by
  rw [coe_phiMinus, Matrix.spectralFun_def, hX, cfc_conj_orth _ hP, phiMinusVec_def]

private lemma posDef_orth_conj_diagonal {P : Matrix (Fin p) (Fin p) ℝ} {v : Fin p → ℝ}
    (hP : P * Pᵀ = 1) (hv : ∀ i : Fin p, 0 < v i) : (P * Matrix.diagonal v * Pᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hv).mul_mul_conjTranspose_same fun x y hxy ↦ by
      simpa [Matrix.vecMul_vecMul, hP] using congrArg (fun z ↦ Matrix.vecMul z Pᵀ) hxy

private lemma eigenvalues_pos_of_posDef {P : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hP : P * Pᵀ = 1) (hpd : (P * Matrix.diagonal d * Pᵀ).PosDef) (i : Fin p) : 0 < d i := by
  have hPtP : Pᵀ * P = 1 := mul_eq_one_comm.mp hP
  have hdiag_pd : (Matrix.diagonal d).PosDef := by
    have hconj : Pᵀ * (P * Matrix.diagonal d * Pᵀ) * (Pᵀ).conjTranspose = Matrix.diagonal d := by
      calc Pᵀ * (P * Matrix.diagonal d * Pᵀ) * (Pᵀ).conjTranspose
          = (Pᵀ * P) * Matrix.diagonal d * (Pᵀ * P) := by
            simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
        _ = Matrix.diagonal d := by rw [hPtP, one_mul, mul_one]
    exact hconj ▸ hpd.mul_mul_conjTranspose_same fun x y hxy ↦ by
      simpa [Matrix.vecMul_vecMul, hPtP] using congrArg (fun z ↦ Matrix.vecMul z P) hxy
  simpa using hdiag_pd.diag_pos (i := i)

theorem posDef_phiPlus {γ : ℝ} (hγ : 0 < γ) (X : SymMatrix p) :
    ((phiPlus γ X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ).PosDef := by
  obtain ⟨P, d, hP, _, _, hX⟩ := exists_orth_antitone_eigendecomp X
  exact coe_phiPlus_of_orth_eigendecomp hP hX ▸
    posDef_orth_conj_diagonal hP fun i ↦ phiPlusScalar_pos hγ (d i)

theorem posDef_phiMinus {γ : ℝ} (hγ : 0 < γ) (X : SymMatrix p) :
    ((phiMinus γ X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ).PosDef := by
  obtain ⟨P, d, hP, _, _, hX⟩ := exists_orth_antitone_eigendecomp X
  exact coe_phiMinus_of_orth_eigendecomp hP hX ▸
    posDef_orth_conj_diagonal hP fun i ↦ phiMinusScalar_pos hγ (d i)

theorem eq_phiPlus_sub_phiMinus (γ : ℝ) (X : SymMatrix p) : X = phiPlus γ X - phiMinus γ X := by
  obtain ⟨P, d, hP, _, _, hX⟩ := exists_orth_antitone_eigendecomp X; apply Subtype.ext
  have hlin := orth_conj_linear (P := P) 1 (-1) (phiPlusVec γ d) (phiMinusVec γ d)
  rw [Submodule.coe_sub, coe_phiPlus_of_orth_eigendecomp hP hX,
    coe_phiMinus_of_orth_eigendecomp hP hX, hX, sub_eq_add_neg, ← neg_one_smul ℝ (P * _ * Pᵀ),
    ← one_smul ℝ (P * Matrix.diagonal (phiPlusVec γ d) * Pᵀ), hlin]
  congr 2; ext i
  simp only [phiPlusVec_apply, phiMinusVec_apply, phiPlusScalar_def, phiMinusScalar_def]
  ring

private lemma sub_phiPlus_eq_neg_phiMinus (γ : ℝ) (G : SymMatrix p) :
    G - phiPlus γ G = -phiMinus γ G := by
  calc G - phiPlus γ G = (phiPlus γ G - phiMinus γ G) - phiPlus γ G := by
        rw [← eq_phiPlus_sub_phiMinus γ G]
    _ = -phiMinus γ G := by abel

theorem coe_phiPlus_mul_coe_phiMinus {γ : ℝ} (hγ : 0 ≤ γ) (X : SymMatrix p) :
    ((phiPlus γ X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) *
      ((phiMinus γ X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = γ • 1 := by
  obtain ⟨P, d, hP, _, _, hX⟩ := exists_orth_antitone_eigendecomp X
  rw [coe_phiPlus_of_orth_eigendecomp hP hX, coe_phiMinus_of_orth_eigendecomp hP hX,
    orth_conj_mul hP, show (fun i ↦ phiPlusVec γ d i * phiMinusVec γ d i) = fun _ ↦ γ from
      funext fun i ↦ phiPlusScalar_mul_phiMinusScalar hγ (d i), orth_conj_const hP]

theorem inner_phiPlus_phiMinus {γ : ℝ} (hγ : 0 ≤ γ) (X : SymMatrix p) :
    ⟪phiPlus γ X, phiMinus γ X⟫_ℝ = (p : ℝ) * γ := by
  rw [selfAdjoint.inner_eq_trace_mul, Matrix.trace_mul_comm, coe_phiPlus_mul_coe_phiMinus hγ,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

theorem prop_phi1_inner_ne_gamma_witness :
    ⟪phiPlus 1 (0 : SymMatrix 2), phiMinus 1 (0 : SymMatrix 2)⟫_ℝ = 2 ∧ (1 : ℝ) ≠ 2 :=
  ⟨by simpa using inner_phiPlus_phiMinus (p := 2) (by norm_num : (0 : ℝ) ≤ 1) 0, by norm_num⟩

/-- Divided-difference matrix associated with `phiPlusScalar γ` at vector `d`. -/
def phiDivDiffMatrix (γ : ℝ) (d : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (phiPlusScalar γ (d i) + phiPlusScalar γ (d j)) /
    (Real.sqrt (d i ^ 2 + 4 * γ) + Real.sqrt (d j ^ 2 + 4 * γ))

theorem phiDivDiffMatrix_def (γ : ℝ) (d : Fin p → ℝ) : phiDivDiffMatrix γ d = Matrix.of fun i j ↦
    (phiPlusScalar γ (d i) + phiPlusScalar γ (d j)) /
      (Real.sqrt (d i ^ 2 + 4 * γ) + Real.sqrt (d j ^ 2 + 4 * γ)) := by rfl

@[simp, grind =] theorem phiDivDiffMatrix_apply (γ : ℝ) (d : Fin p → ℝ) (i j : Fin p) :
    phiDivDiffMatrix γ d i j = (phiPlusScalar γ (d i) + phiPlusScalar γ (d j)) /
      (Real.sqrt (d i ^ 2 + 4 * γ) + Real.sqrt (d j ^ 2 + 4 * γ)) := by rfl

theorem dslope_phiPlusScalar {γ : ℝ} (hγ : 0 < γ) (a b : ℝ) :
    dslope (phiPlusScalar γ) a b = (phiPlusScalar γ a + phiPlusScalar γ b) /
      (Real.sqrt (a ^ 2 + 4 * γ) + Real.sqrt (b ^ 2 + 4 * γ)) := by
  have hsb : 0 < Real.sqrt (b ^ 2 + 4 * γ) := Real.sqrt_pos.mpr (by positivity)
  rcases eq_or_ne b a with rfl | hne
  · have hder : HasDerivAt (phiPlusScalar γ)
        (((2 : ℝ) * b ^ (2 - 1) / (2 * Real.sqrt (b ^ 2 + 4 * γ)) + 1) / 2) b := by
      rw [funext (phiPlusScalar_def γ)]
      exact ((((hasDerivAt_pow 2 b).add_const (4 * γ)).sqrt (by positivity)).add
        (hasDerivAt_id' b)).div_const 2
    rw [dslope_same, hder.deriv, phiPlusScalar_def]; field_simp [hsb.ne']; ring
  · rw [dslope_of_ne _ hne, slope_def_field, div_eq_div_iff (sub_ne_zero.mpr hne)
      (add_pos (Real.sqrt_pos.mpr (by positivity)) hsb).ne', phiPlusScalar_def, phiPlusScalar_def]
    have hsqa := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + 4 * γ)
    have hsqb := Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + 4 * γ)
    linarith [show (Real.sqrt (b ^ 2 + 4 * γ) - Real.sqrt (a ^ 2 + 4 * γ)) *
      (Real.sqrt (a ^ 2 + 4 * γ) + Real.sqrt (b ^ 2 + 4 * γ)) = b ^ 2 - a ^ 2 by
        nlinarith [hsqa, hsqb]]

/-- Fréchet derivative of `phiPlus γ` at `X` on `SymMatrix p`. -/
def phiPlusDerivCLM (γ : ℝ) (X : SymMatrix p) : SymMatrix p →L[ℝ] SymMatrix p :=
  fderiv ℝ (phiPlus γ) X
theorem phiPlusDerivCLM_def (γ : ℝ) (X : SymMatrix p) :
    phiPlusDerivCLM γ X = fderiv ℝ (phiPlus γ) X := by rfl
@[simp] theorem fderiv_phiPlus (γ : ℝ) (X : SymMatrix p) :
    fderiv ℝ (phiPlus γ) X = phiPlusDerivCLM γ X := by rfl

private lemma inner_orth_conj (P A B : Matrix (Fin p) (Fin p) ℝ) :
    ⟪P * A * Pᵀ, B⟫_ℝ = ⟪A, Pᵀ * B * P⟫_ℝ := by
  have htr (X Y : Matrix (Fin p) (Fin p) ℝ) : ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
    rw [inner_matrix_apply, Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply]
  rw [htr, htr]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm P (Aᵀ * (Pᵀ * B))]; simp [Matrix.mul_assoc]

private lemma norm_orth_conj_sq {P A : Matrix (Fin p) (Fin p) ℝ} (hP : P * Pᵀ = 1) :
    ‖Pᵀ * A * P‖ ^ 2 = ‖A‖ ^ 2 := by
  have hA : A = P * (Pᵀ * A * P) * Pᵀ := by
    calc A = (P * Pᵀ) * A * (P * Pᵀ) := by simp [hP]
      _ = P * (Pᵀ * A * P) * Pᵀ := by simp [Matrix.mul_assoc]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq A]
  conv_rhs => rw [hA]
  rw [inner_orth_conj P (Pᵀ * A * P) _, ← hA]

private lemma norm_orth_conj_sq' {P A : Matrix (Fin p) (Fin p) ℝ} (hP : P * Pᵀ = 1) :
    ‖P * A * Pᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
  have hP' : Pᵀ * (Pᵀ)ᵀ = 1 := by simpa using mul_eq_one_comm.mp hP
  simpa using norm_orth_conj_sq (A := A) hP'

private lemma conj_sylvester {P : Matrix (Fin p) (Fin p) ℝ} (hPtP : Pᵀ * P = 1) (a : Fin p → ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) :
    Pᵀ * ((P * Matrix.diagonal a * Pᵀ) * B + B * (P * Matrix.diagonal a * Pᵀ)) * P =
      Matrix.diagonal a * (Pᵀ * B * P) + (Pᵀ * B * P) * Matrix.diagonal a := by
  calc Pᵀ * ((P * Matrix.diagonal a * Pᵀ) * B + B * (P * Matrix.diagonal a * Pᵀ)) * P
      = (Pᵀ * P) * Matrix.diagonal a * (Pᵀ * B * P) +
          (Pᵀ * B * P) * Matrix.diagonal a * (Pᵀ * P) := by
        simp only [mul_add, add_mul, Matrix.mul_assoc]
    _ = Matrix.diagonal a * (Pᵀ * B * P) + (Pᵀ * B * P) * Matrix.diagonal a := by
        rw [hPtP, one_mul, mul_one]

private def sqSym (S : SymMatrix p) : SymMatrix p :=
  (1 / 2 : ℝ) • symSumCLM p ((S : Matrix (Fin p) (Fin p) ℝ) * (S : Matrix (Fin p) (Fin p) ℝ))

private lemma coe_sqSym (S : SymMatrix p) :
    ((sqSym S : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      (S : Matrix (Fin p) (Fin p) ℝ) * (S : Matrix (Fin p) (Fin p) ℝ) := by
  have hsym : ((S : Matrix (Fin p) (Fin p) ℝ) * (S : Matrix (Fin p) (Fin p) ℝ))ᵀ =
      (S : Matrix (Fin p) (Fin p) ℝ) * (S : Matrix (Fin p) (Fin p) ℝ) := by
    rw [Matrix.transpose_mul, selfAdjoint.transpose_coe]
  ext i j; simp [sqSym, coe_symSumCLM_apply, hsym]; ring

private lemma contDiff_sqSym : ContDiff ℝ (⊤ : ℕ∞) (sqSym : SymMatrix p → SymMatrix p) :=
  let L := Submodule.subtypeL (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))
  ((1 / 2 : ℝ) • symSumCLM p).contDiff.comp (L.contDiff.mul L.contDiff)

private def sqSymDerivCLM (S : SymMatrix p) : SymMatrix p →L[ℝ] SymMatrix p :=
  let L := Submodule.subtypeL (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))
  ((1 / 2 : ℝ) • symSumCLM p).comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin p) (Fin p) ℝ)).comp L +
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin p) (Fin p) ℝ)).flip
        (S : Matrix (Fin p) (Fin p) ℝ)).comp L)

private lemma coe_sqSymDerivCLM (S H : SymMatrix p) :
    ((sqSymDerivCLM S H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      (S : Matrix (Fin p) (Fin p) ℝ) * (H : Matrix (Fin p) (Fin p) ℝ) +
        (H : Matrix (Fin p) (Fin p) ℝ) * (S : Matrix (Fin p) (Fin p) ℝ) := by
  have htr : ((S : Matrix (Fin p) (Fin p) ℝ) * (H : Matrix (Fin p) (Fin p) ℝ) +
      (H : Matrix (Fin p) (Fin p) ℝ) * (S : Matrix (Fin p) (Fin p) ℝ))ᵀ =
      (S : Matrix (Fin p) (Fin p) ℝ) * (H : Matrix (Fin p) (Fin p) ℝ) +
      (H : Matrix (Fin p) (Fin p) ℝ) * (S : Matrix (Fin p) (Fin p) ℝ) := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      selfAdjoint.transpose_coe, selfAdjoint.transpose_coe, add_comm]
  change ((1 / 2 : ℝ) • symSumCLM p ((S : Matrix (Fin p) (Fin p) ℝ) * H + H * S) :
    SymMatrix p).1 = _
  rw [Submodule.coe_smul_of_tower, coe_symSumCLM_apply, htr]; ext i j; simp; ring

private lemma hasFDerivAt_sqSym (S : SymMatrix p) : HasFDerivAt sqSym (sqSymDerivCLM S) S := by
  let L := Submodule.subtypeL (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))
  let Mclm := ContinuousLinearMap.mul ℝ (Matrix (Fin p) (Fin p) ℝ)
  have h1 : HasFDerivAt (fun X : SymMatrix p ↦ Mclm (L X)) (Mclm.comp L) S :=
    (Mclm.hasFDerivAt.comp S (L.hasFDerivAt (x := S)))
  have hmul : HasFDerivAt (fun X : SymMatrix p ↦ (L X) * (L X))
      (Mclm (L S) ∘SL L + (Mclm.comp L).flip (L S)) S :=
    h1.clm_apply (L.hasFDerivAt (x := S))
  refine (((1 / 2 : ℝ) • symSumCLM p).hasFDerivAt.comp S hmul).congr_fderiv ?_
  ext H i j; rfl

private def sqrtSym (A : SymMatrix p) : SymMatrix p :=
  symOfIsSymm (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.isHermitian_spectralFun Real.sqrt ⟨(A : Matrix (Fin p) (Fin p) ℝ), A.2⟩))

private lemma coe_two_phiPlus_sub {γ : ℝ} {Y : SymMatrix p} {P : Matrix (Fin p) (Fin p) ℝ}
    {d : Fin p → ℝ} (hP : P * Pᵀ = 1)
    (hY : (Y : Matrix (Fin p) (Fin p) ℝ) = P * Matrix.diagonal d * Pᵀ) :
    (((2 : ℝ) • phiPlus γ Y - Y : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      P * Matrix.diagonal (fun k ↦ Real.sqrt (d k ^ 2 + 4 * γ)) * Pᵀ := by
  rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, coe_phiPlus_of_orth_eigendecomp hP hY, hY,
    sub_eq_add_neg, ← neg_one_smul ℝ (P * Matrix.diagonal d * Pᵀ), orth_conj_linear]
  refine congrArg (fun D ↦ P * D * Pᵀ) (congrArg Matrix.diagonal (funext fun k ↦ ?_))
  simp only [phiPlusVec_apply, phiPlusScalar_def]; ring

private lemma sqSym_two_phiPlus_sub {γ : ℝ} (hγ : 0 < γ) (Y : SymMatrix p) :
    sqSym ((2 : ℝ) • phiPlus γ Y - Y) = sqSym Y + (4 * γ) • symOne p := by
  obtain ⟨P, d, hP, _, _, hY⟩ := exists_orth_antitone_eigendecomp Y; apply Subtype.ext
  rw [coe_sqSym, coe_two_phiPlus_sub hP hY, orth_conj_mul hP, Submodule.coe_add,
    Submodule.coe_smul_of_tower, coe_symOne, coe_sqSym, hY, orth_conj_mul hP,
    ← orth_conj_const hP (4 * γ), ← one_smul ℝ (P * Matrix.diagonal (fun i ↦ d i * d i) * Pᵀ),
    ← one_smul ℝ (P * Matrix.diagonal (fun _ ↦ 4 * γ) * Pᵀ), orth_conj_linear]
  refine congrArg (fun D ↦ P * D * Pᵀ) (congrArg Matrix.diagonal (funext fun k ↦ ?_))
  simpa [← sq] using Real.sq_sqrt (by positivity : 0 ≤ d k ^ 2 + 4 * γ)

theorem contDiff_phiPlus {γ : ℝ} (hγ : 0 < γ) :
    ContDiff ℝ (⊤ : ℕ∞) (phiPlus γ : SymMatrix p → SymMatrix p) := by
  have hsqrt_left {B : SymMatrix p} (hB : (B : Matrix (Fin p) (Fin p) ℝ).PosDef) :
      sqrtSym (sqSym B) = B := by
    obtain ⟨P, d, hP, _, _, hB_eq⟩ := exists_orth_antitone_eigendecomp B
    have hd_pos := eigenvalues_pos_of_posDef hP (hB_eq ▸ hB)
    apply Subtype.ext
    rw [sqrtSym, coe_symOfIsSymm, Matrix.spectralFun_def]
    change cfc Real.sqrt ((sqSym B : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = _
    rw [coe_sqSym, hB_eq, orth_conj_mul hP, cfc_conj_orth _ hP]
    refine congrArg (fun D ↦ P * D * Pᵀ) (congrArg Matrix.diagonal (funext fun i ↦ ?_))
    simpa [← sq] using Real.sqrt_sq (hd_pos i).le
  have hev_pd {S₀ : SymMatrix p} (hS₀ : (S₀ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
      ∀ᶠ B : SymMatrix p in 𝓝 S₀, (B : Matrix (Fin p) (Fin p) ℝ).PosDef := by
    obtain ⟨P, s, hP, _, _, hS₀_eq⟩ := exists_orth_antitone_eigendecomp S₀
    have hs_pos := eigenvalues_pos_of_posDef hP (hS₀_eq ▸ hS₀)
    have hden : 0 < 1 + ∑ k : Fin p, (s k)⁻¹ :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hs_pos k).le)
    let ε : ℝ := 1 / (1 + ∑ i : Fin p, (s i)⁻¹)
    have hε : 0 < ε := one_div_pos.mpr hden
    let ψ : ℝ → ℝ := fun t ↦ max 0 (ε - t)
    have hg_cont : Continuous (fun B : SymMatrix p ↦ ‖cfc ψ (B : Matrix (Fin p) (Fin p) ℝ)‖) :=
      ((TauCeti.continuousOn_matrix_cfc (f := ψ) (by fun_prop)).comp_continuous
        continuous_subtype_val fun B ↦ B.2).norm
    have hg0 : ‖cfc ψ (S₀ : Matrix (Fin p) (Fin p) ℝ)‖ = 0 := by
      have hψs (i : Fin p) : ψ (s i) = 0 := by
        have hle : (s i)⁻¹ ≤ ∑ k : Fin p, (s k)⁻¹ :=
          Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (hs_pos k).le) (Finset.mem_univ i)
        have hlt : ε < s i := (div_lt_iff₀ hden).mpr
          (by nlinarith [hs_pos i, mul_inv_cancel₀ (hs_pos i).ne', hle])
        exact max_eq_left (by linarith)
      rw [hS₀_eq, cfc_conj_orth ψ hP s, show (fun i ↦ ψ (s i)) = 0 from funext hψs]; simp
    refine (hg_cont.continuousAt.eventually (gt_mem_nhds (hg0.symm ▸ hε))).mono fun B hB ↦ ?_
    obtain ⟨Q, d, hQ, _, _, hB_eq⟩ := exists_orth_antitone_eigendecomp B
    rw [hB_eq]; refine posDef_orth_conj_diagonal hQ fun i ↦ ?_
    have hnorm_diag : ‖Matrix.diagonal (fun k ↦ ψ (d k))‖ =
        ‖cfc ψ (B : Matrix (Fin p) (Fin p) ℝ)‖ :=
      ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [← norm_orth_conj_sq' hQ, ← cfc_conj_orth ψ hQ d, ← hB_eq]))
    have hdi := (abs_entry_le_norm (Matrix.diagonal (fun k ↦ ψ (d k))) i i).trans_lt
      (hnorm_diag.trans_lt hB)
    rw [Matrix.diagonal_apply_eq, abs_of_nonneg (le_max_left _ _)] at hdi
    linarith [le_max_right 0 (ε - d i)]
  have hsqrt_smooth {S₀ : SymMatrix p} (hS₀ : (S₀ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
      ContDiffAt ℝ (⊤ : ℕ∞) sqrtSym (sqSym S₀) := by
    have hinj : Function.Injective (sqSymDerivCLM S₀) := fun H₁ H₂ h12 ↦ by
      rw [← sub_eq_zero] at h12 ⊢; rw [← map_sub] at h12; set H := H₁ - H₂
      obtain ⟨P, s, hP, hPtP, _, hS₀_eq⟩ := exists_orth_antitone_eigendecomp S₀
      have hs_pos := eigenvalues_pos_of_posDef hP (hS₀_eq ▸ hS₀)
      have h0 : ((sqSymDerivCLM S₀ H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = 0 := by
        rw [h12, ZeroMemClass.coe_zero]
      rw [coe_sqSymDerivCLM, hS₀_eq] at h0
      set M := Pᵀ * (H : Matrix (Fin p) (Fin p) ℝ) * P
      have hconj : Matrix.diagonal s * M + M * Matrix.diagonal s = 0 := by
        simpa [M, h0] using (conj_sylvester hPtP s (H : Matrix (Fin p) (Fin p) ℝ)).symm
      have hM0 : M = 0 := by
        ext i j; rw [Matrix.zero_apply]
        have hij : (Matrix.diagonal s * M + M * Matrix.diagonal s) i j = 0 := by
          rw [hconj, Matrix.zero_apply]
        simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
        nlinarith [hs_pos i, hs_pos j]
      apply Subtype.ext
      calc (H : Matrix (Fin p) (Fin p) ℝ) = (P * Pᵀ) * H * (P * Pᵀ) := by simp [hP]
        _ = P * M * Pᵀ := by simp [M, Matrix.mul_assoc]
        _ = 0 := by simp [hM0]
    let e : SymMatrix p ≃L[ℝ] SymMatrix p :=
      (LinearEquiv.ofInjectiveEndo (sqSymDerivCLM S₀).toLinearMap hinj).toContinuousLinearEquiv
    have hf' : HasFDerivAt sqSym (e : SymMatrix p →L[ℝ] SymMatrix p) S₀ := hasFDerivAt_sqSym S₀
    have hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) sqSym S₀ := contDiff_sqSym.contDiffAt
    exact (hf_cd.to_localInverse hf' (by decide)).congr_of_eventuallyEq
      ((hf_cd.hasStrictFDerivAt hf' (by decide)).localInverse_unique
        ((hev_pd hS₀).mono fun _ hB ↦ hsqrt_left hB))
  let A : SymMatrix p → SymMatrix p := fun Y ↦ sqSym Y + (4 * γ) • symOne p
  have hA_cd : ContDiff ℝ (⊤ : ℕ∞) A := contDiff_sqSym.add contDiff_const
  have hphi_eq : (phiPlus γ : SymMatrix p → SymMatrix p) =
      fun Y ↦ (1 / 2 : ℝ) • (sqrtSym (A Y) + Y) := by
    ext Y i j; obtain ⟨P, d, hP, _, _, hY_eq⟩ := exists_orth_antitone_eigendecomp Y
    let S_Y : SymMatrix p := (2 : ℝ) • phiPlus γ Y - Y
    have hSY_pd : (S_Y : Matrix (Fin p) (Fin p) ℝ).PosDef :=
      (coe_two_phiPlus_sub hP hY_eq) ▸ posDef_orth_conj_diagonal hP fun k ↦
        Real.sqrt_pos.mpr (by positivity)
    rw [show A Y = sqSym S_Y from (sqSym_two_phiPlus_sub hγ Y).symm, hsqrt_left hSY_pd]; simp [S_Y]
  rw [hphi_eq]; refine contDiff_iff_contDiffAt.mpr fun X ↦ ?_
  obtain ⟨P, d, hP, _, _, hX_eq⟩ := exists_orth_antitone_eigendecomp X
  let S₀ : SymMatrix p := (2 : ℝ) • phiPlus γ X - X
  have hS₀_pd : (S₀ : Matrix (Fin p) (Fin p) ℝ).PosDef :=
    (coe_two_phiPlus_sub hP hX_eq) ▸ posDef_orth_conj_diagonal hP fun k ↦
      Real.sqrt_pos.mpr (by positivity)
  exact (((sqSym_two_phiPlus_sub hγ X ▸ hsqrt_smooth hS₀_pd).comp X hA_cd.contDiffAt).add
    contDiffAt_id).const_smul _

theorem contDiff_two_phiPlus {γ : ℝ} (hγ : 0 < γ) :
    ContDiff ℝ 2 (phiPlus γ : SymMatrix p → SymMatrix p) := (contDiff_phiPlus hγ).of_le (by decide)

theorem hasFDerivAt_phiPlus {γ : ℝ} (hγ : 0 < γ) (X : SymMatrix p) :
    HasFDerivAt (phiPlus γ) (phiPlusDerivCLM γ X) X :=
  ((contDiff_phiPlus hγ).differentiable (by decide) X).hasFDerivAt

theorem isStronglySemismoothWrtAt_phiPlus {γ : ℝ} (hγ : 0 < γ) (X : SymMatrix p) :
    Optimization.IsStronglySemismoothWrtAt (phiPlus γ) (fun Y ↦ {phiPlusDerivCLM γ Y}) X :=
  Optimization.isStronglySemismoothWrtAt_of_contDiff (contDiff_two_phiPlus hγ) X

theorem coe_phiPlusDerivCLM_of_orth_eigendecomp {γ : ℝ} (hγ : 0 < γ) {X : SymMatrix p}
    {P : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ} (hP : P * Pᵀ = 1)
    (hX : (X : Matrix (Fin p) (Fin p) ℝ) = P * Matrix.diagonal d * Pᵀ) (H : SymMatrix p) :
    ((phiPlusDerivCLM γ X H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      P * (phiDivDiffMatrix γ d ⊙ (Pᵀ * (H : Matrix (Fin p) (Fin p) ℝ) * P)) * Pᵀ := by
  have hPtP : Pᵀ * P = 1 := mul_eq_one_comm.mp hP
  let S : SymMatrix p → SymMatrix p := fun Y ↦ (2 : ℝ) • phiPlus γ Y - Y
  have hS_der : HasFDerivAt S ((2 : ℝ) • phiPlusDerivCLM γ X - ContinuousLinearMap.id ℝ _) X :=
    ((hasFDerivAt_phiPlus hγ X).const_smul (2 : ℝ)).sub (hasFDerivAt_id X)
  have hlhs := ((hasFDerivAt_sqSym (S X)).comp X hS_der).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Y ↦ (sqSym_two_phiPlus_sub hγ Y).symm)
  have hrhs := (hasFDerivAt_sqSym X).add_const ((4 * γ) • symOne p)
  have hfeq := congrArg (fun L : SymMatrix p →L[ℝ] SymMatrix p ↦
    ((L H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ)) (hlhs.unique hrhs)
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, coe_sqSymDerivCLM, Submodule.coe_sub,
    Submodule.coe_smul_of_tower] at hfeq
  let r : Fin p → ℝ := fun k ↦ Real.sqrt (d k ^ 2 + 4 * γ)
  have hSX : ((S X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = P * Matrix.diagonal r * Pᵀ :=
    coe_two_phiPlus_sub hP hX
  set D := ((phiPlusDerivCLM γ X H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ)
  set M := Pᵀ * D * P; set H' := Pᵀ * (H : Matrix (Fin p) (Fin p) ℝ) * P
  have hconj := congrArg (fun A ↦ Pᵀ * A * P) hfeq; rw [hSX, hX] at hconj
  rw [conj_sylvester hPtP r ((2 : ℝ) • D - H), conj_sylvester hPtP d H] at hconj
  have hM_eq : M = phiDivDiffMatrix γ d ⊙ H' := by
    ext i j; have hij := congrFun (congrFun hconj i) j
    have hsub : (Pᵀ * ((2 : ℝ) • D - (H : Matrix (Fin p) (Fin p) ℝ)) * P) i j =
        2 * M i j - H' i j := by simp [M, H', mul_sub, sub_mul]
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hsub,
      Matrix.hadamard_apply, phiDivDiffMatrix_apply] at hij ⊢
    have hr_pos : 0 < r i + r j :=
      add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
    rw [div_mul_eq_mul_div, eq_div_iff hr_pos.ne']
    dsimp [r] at hij hr_pos; simp only [phiPlusScalar_def]; linarith
  calc D = (P * Pᵀ) * D * (P * Pᵀ) := by simp [hP]
    _ = P * M * Pᵀ := by simp [M, Matrix.mul_assoc]
    _ = P * (phiDivDiffMatrix γ d ⊙ H') * Pᵀ := by rw [hM_eq]

theorem inner_phiPlusDerivCLM_symm {γ : ℝ} (hγ : 0 < γ) (X H₁ H₂ : SymMatrix p) :
    ⟪phiPlusDerivCLM γ X H₁, H₂⟫_ℝ = ⟪H₁, phiPlusDerivCLM γ X H₂⟫_ℝ := by
  obtain ⟨P, d, hP, _, _, hX⟩ := exists_orth_antitone_eigendecomp X
  rw [← coe_inner_symMatrix, ← coe_inner_symMatrix,
    coe_phiPlusDerivCLM_of_orth_eigendecomp hγ hP hX H₁,
    coe_phiPlusDerivCLM_of_orth_eigendecomp hγ hP hX H₂, inner_orth_conj,
    real_inner_comm _ (H₁ : Matrix (Fin p) (Fin p) ℝ), inner_orth_conj,
    inner_matrix_apply, inner_matrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.hadamard_apply]; ring

private lemma phiDivDiffMatrix_bounds {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) (i j : Fin p) :
    0 < phiDivDiffMatrix γ d i j ∧ phiDivDiffMatrix γ d i j ≤ 1 := by
  rw [phiDivDiffMatrix_apply]
  have hden : 0 < Real.sqrt (d i ^ 2 + 4 * γ) + Real.sqrt (d j ^ 2 + 4 * γ) :=
    add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨div_pos (add_pos (phiPlusScalar_pos hγ _) (phiPlusScalar_pos hγ _)) hden,
    (div_le_one hden).mpr ?_⟩
  have hle (x : ℝ) : phiPlusScalar γ x ≤ Real.sqrt (x ^ 2 + 4 * γ) := by
    have hlt : x ≤ Real.sqrt (x ^ 2 + 4 * γ) := (le_abs_self x).trans
      (Real.sqrt_sq_eq_abs x ▸ Real.sqrt_le_sqrt (by linarith : x ^ 2 ≤ x ^ 2 + 4 * γ))
    rw [phiPlusScalar_def]; linarith
  linarith [hle (d i), hle (d j)]

theorem inner_phiPlusDerivCLM_nonneg {γ : ℝ} (hγ : 0 < γ) (X H : SymMatrix p) :
    0 ≤ ⟪phiPlusDerivCLM γ X H, H⟫_ℝ := by
  obtain ⟨P, d, hP, _, _, hX⟩ := exists_orth_antitone_eigendecomp X
  rw [← coe_inner_symMatrix, coe_phiPlusDerivCLM_of_orth_eigendecomp hγ hP hX H,
    inner_orth_conj, inner_matrix_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    rw [Matrix.hadamard_apply, mul_assoc, ← sq]
    exact mul_nonneg (phiDivDiffMatrix_bounds hγ d i j).1.le (sq_nonneg _)

theorem inner_phiPlusDerivCLM_le_norm_sq {γ : ℝ} (hγ : 0 < γ) (X H : SymMatrix p) :
    ⟪phiPlusDerivCLM γ X H, H⟫_ℝ ≤ ‖H‖ ^ 2 := by
  obtain ⟨P, d, hP, _, _, hX⟩ := exists_orth_antitone_eigendecomp X
  have hH : ‖H‖ ^ 2 = ‖Pᵀ * (H : Matrix (Fin p) (Fin p) ℝ) * P‖ ^ 2 :=
    (norm_orth_conj_sq hP).symm
  rw [← coe_inner_symMatrix, coe_phiPlusDerivCLM_of_orth_eigendecomp hγ hP hX H,
    inner_orth_conj, inner_matrix_apply, hH, frobenius_norm_sq_real]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    rw [Matrix.hadamard_apply, mul_assoc, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (phiDivDiffMatrix_bounds hγ d i j).2

theorem lipschitzWith_phiPlus {γ : ℝ} (hγ : 0 < γ) :
    LipschitzWith 1 (phiPlus γ : SymMatrix p → SymMatrix p) := by
  refine lipschitzWith_of_nnNorm_fderiv_le ((contDiff_phiPlus hγ).differentiable (by decide))
    fun X ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, fderiv_phiPlus]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  obtain ⟨P, d, hP, _, _, hX⟩ := exists_orth_antitone_eigendecomp X
  have hH : ‖H‖ ^ 2 = ‖Pᵀ * (H : Matrix (Fin p) (Fin p) ℝ) * P‖ ^ 2 :=
    (norm_orth_conj_sq hP).symm
  rw [← norm_coe_symMatrix, coe_phiPlusDerivCLM_of_orth_eigendecomp hγ hP hX H,
    norm_orth_conj_sq' hP, hH, frobenius_norm_sq_real, frobenius_norm_sq_real]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    rw [Matrix.hadamard_apply, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (phiDivDiffMatrix_bounds hγ d i j).1.le (phiDivDiffMatrix_bounds hγ d i j).2)

theorem inner_phiPlusDerivCLM_ge_of_norm_le {γ R : ℝ} (hγ : 0 < γ) (hR : 0 ≤ R)
    {X : SymMatrix p} (hX_le : ‖X‖ ≤ R) (H : SymMatrix p) :
    0 < phiPlusScalar γ (-R) / Real.sqrt (R ^ 2 + 4 * γ) ∧
      (phiPlusScalar γ (-R) / Real.sqrt (R ^ 2 + 4 * γ)) * ‖H‖ ^ 2 ≤
        ⟪phiPlusDerivCLM γ X H, H⟫_ℝ := by
  have hsR : 0 < Real.sqrt (R ^ 2 + 4 * γ) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨div_pos (phiPlusScalar_pos hγ (-R)) hsR, ?_⟩
  obtain ⟨P, d, hP, _, _, hX⟩ := exists_orth_antitone_eigendecomp X
  have hd_abs (i : Fin p) : |d i| ≤ R := by
    have hnorm_d : ‖Matrix.diagonal d‖ = ‖X‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [← norm_orth_conj_sq' hP, ← hX, norm_coe_symMatrix])
    simpa using (abs_entry_le_norm (Matrix.diagonal d) i i).trans (hnorm_d.trans_le hX_le)
  have hmono {a b : ℝ} (hab : a ≤ b) : phiPlusScalar γ a ≤ phiPlusScalar γ b := by
    rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
    have hds := dslope_phiPlusScalar hγ a b
    rw [dslope_of_ne _ hlt.ne', slope_def_field] at hds
    have hpos : 0 < (phiPlusScalar γ b - phiPlusScalar γ a) / (b - a) := hds ▸
      div_pos (add_pos (phiPlusScalar_pos hγ a) (phiPlusScalar_pos hγ b))
        (add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
    linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hpos]
  set H' : Matrix (Fin p) (Fin p) ℝ := Pᵀ * (H : Matrix (Fin p) (Fin p) ℝ) * P
  have hH : ‖H‖ ^ 2 = ‖H'‖ ^ 2 := (norm_orth_conj_sq hP).symm
  rw [← coe_inner_symMatrix, coe_phiPlusDerivCLM_of_orth_eigendecomp hγ hP hX H,
    inner_orth_conj, inner_matrix_apply, hH, frobenius_norm_sq_real, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change _ * H' i j ^ 2 ≤ (phiDivDiffMatrix γ d ⊙ H') i j * H' i j
  rw [Matrix.hadamard_apply, mul_assoc, ← sq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [phiDivDiffMatrix_apply]
  have hdi_sq : d i ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hR] using hd_abs i)
  have hdj_sq : d j ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hR] using hd_abs j)
  have hden_pos : 0 < Real.sqrt (d i ^ 2 + 4 * γ) + Real.sqrt (d j ^ 2 + 4 * γ) :=
    add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  have hden_le : Real.sqrt (d i ^ 2 + 4 * γ) + Real.sqrt (d j ^ 2 + 4 * γ) ≤
      2 * Real.sqrt (R ^ 2 + 4 * γ) := by
    linarith [Real.sqrt_le_sqrt (by linarith : d i ^ 2 + 4 * γ ≤ R ^ 2 + 4 * γ),
      Real.sqrt_le_sqrt (by linarith : d j ^ 2 + 4 * γ ≤ R ^ 2 + 4 * γ)]
  have hnum_ge : 2 * phiPlusScalar γ (-R) ≤ phiPlusScalar γ (d i) + phiPlusScalar γ (d j) := by
    linarith [hmono (neg_le_of_abs_le (hd_abs i)), hmono (neg_le_of_abs_le (hd_abs j))]
  rw [div_le_div_iff₀ hsR hden_pos]
  nlinarith [phiPlusScalar_pos hγ (-R)]

/-! ### Proximal Operator and Moreau Envelope of the Negative Log-Determinant Barrier -/

private lemma inv_smul_sub_phiPlus_mem_subdifferential {σ : ℝ} (hσ : 0 < σ) (G : SymMatrix p) :
    σ⁻¹ • (G - phiPlus σ G) ∈
      TauCeti.subdifferential (innerₗ (SymMatrix p)) symNegLogDet (phiPlus σ G) := by
  let P := phiPlus σ G; let M := phiMinus σ G
  have hP_pd := posDef_phiPlus hσ G
  have hP_top : symNegLogDet P ≠ ⊤ := by simp [P, symNegLogDet_of_posDef hP_pd]
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (SymMatrix p))
    symNegLogDet_ne_bot hP_top).mpr fun Ω hΩ_top ↦ ?_
  have hΩ_pd : (Ω : Matrix (Fin p) (Fin p) ℝ).PosDef :=
    (symNegLogDet_lt_top_iff Ω).mp (lt_top_iff_ne_top.mpr hΩ_top)
  have hP_inv : (P : Matrix (Fin p) (Fin p) ℝ)⁻¹ = σ⁻¹ • (M : Matrix (Fin p) (Fin p) ℝ) := by
    have hmul : (P : Matrix (Fin p) (Fin p) ℝ) * (σ⁻¹ • (M : Matrix (Fin p) (Fin p) ℝ)) = 1 := by
      rw [mul_smul_comm, coe_phiPlus_mul_coe_phiMinus hσ.le G, smul_smul, inv_mul_cancel₀ hσ.ne',
        one_smul]
    calc (P : Matrix (Fin p) (Fin p) ℝ)⁻¹
        = (P : Matrix (Fin p) (Fin p) ℝ)⁻¹ *
            ((P : Matrix (Fin p) (Fin p) ℝ) * (σ⁻¹ • (M : Matrix (Fin p) (Fin p) ℝ))) := by
          rw [hmul, mul_one]
      _ = σ⁻¹ • (M : Matrix (Fin p) (Fin p) ℝ) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
            (isUnit_iff_ne_zero.mpr hP_pd.det_pos.ne'), one_mul]
  have hinn : ⟪Ω - P, σ⁻¹ • (G - P)⟫_ℝ =
      -(((P : Matrix (Fin p) (Fin p) ℝ)⁻¹ *
          ((Ω : Matrix (Fin p) (Fin p) ℝ) - (P : Matrix (Fin p) (Fin p) ℝ))).trace) := by
    rw [sub_phiPlus_eq_neg_phiMinus σ G, smul_neg, inner_neg_right, selfAdjoint.inner_eq_trace_mul,
      Submodule.coe_smul_of_tower, Submodule.coe_sub, ← hP_inv, Matrix.trace_mul_comm]
  rw [symNegLogDet_of_posDef hP_pd, symNegLogDet_of_posDef hΩ_pd, EReal.toReal_coe,
    EReal.toReal_coe, innerₗ_apply_apply, hinn]
  linarith [Matrix.log_det_le_add_trace_mul_sub hP_pd hΩ_pd]

theorem proximalMap_symNegLogDet {σ : ℝ} (hσ : 0 < σ) (G : SymMatrix p) :
    TauCeti.proximalMap symNegLogDet (Real.toNNReal σ) G = phiPlus σ G := by
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent isProper_symNegLogDet
    convex_epigraph_symNegLogDet lowerSemicontinuous_symNegLogDet (Real.toNNReal_pos.mpr hσ),
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential isProper_symNegLogDet
      convex_epigraph_symNegLogDet (Real.toNNReal_pos.mpr hσ), Real.coe_toNNReal σ hσ.le]
  exact inv_smul_sub_phiPlus_mem_subdifferential hσ G

theorem isMinOn_prox_symNegLogDet {σ : ℝ} (hσ : 0 < σ) (G : SymMatrix p) :
    let obj : SymMatrix p → EReal := fun Ω ↦
      (((1 / (2 * σ)) * ‖G - Ω‖ ^ 2 : ℝ) : EReal) + symNegLogDet Ω
    IsMinOn obj {Ω : SymMatrix p | (Ω : Matrix (Fin p) (Fin p) ℝ).PosSemidef} (phiPlus σ G) ∧
      (∀ Ω : SymMatrix p, obj Ω ≤ obj (phiPlus σ G) → Ω = phiPlus σ G) ∧
      obj (phiPlus σ G) = (((1 / (2 * σ)) * ‖phiMinus σ G‖ ^ 2 -
        Real.log (phiPlus σ G : Matrix (Fin p) (Fin p) ℝ).det : ℝ) : EReal) := by
  intro obj
  have hval : obj (phiPlus σ G) = (((1 / (2 * σ)) * ‖phiMinus σ G‖ ^ 2 -
      Real.log (phiPlus σ G : Matrix (Fin p) (Fin p) ℝ).det : ℝ) : EReal) := by
    dsimp only [obj]
    rw [sub_phiPlus_eq_neg_phiMinus σ G, norm_neg, symNegLogDet_of_posDef (posDef_phiPlus hσ G),
      ← EReal.coe_add, sub_eq_add_neg]
  have hquad (Ω : SymMatrix p) :
      obj (phiPlus σ G) + ((‖Ω - phiPlus σ G‖ ^ 2 / (2 * σ) : ℝ) : EReal) ≤ obj Ω := by
    have h := TauCeti.apply_proximalMap_add_add_le_apply_add isProper_symNegLogDet
      convex_epigraph_symNegLogDet lowerSemicontinuous_symNegLogDet (Real.toNNReal_pos.mpr hσ) G Ω
    rw [proximalMap_symNegLogDet hσ G, Real.coe_toNNReal σ hσ.le] at h
    simpa only [obj, one_div, inv_mul_eq_div, add_comm (symNegLogDet _)] using h
  refine ⟨fun Ω _ ↦ (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity))).trans
    (hquad Ω), fun Ω hle ↦ ?_, hval⟩
  have h0 := (hquad Ω).trans hle
  rw [hval, ← EReal.coe_add, EReal.coe_le_coe_iff] at h0
  have hsq : ‖Ω - phiPlus σ G‖ ^ 2 ≤ 0 := by
    have : ‖Ω - phiPlus σ G‖ ^ 2 / (2 * σ) ≤ 0 := by linarith
    exact (div_nonpos_iff.mp this).resolve_left (fun h ↦ by linarith [h.2]) |>.1
  have hnorm0 : ‖Ω - phiPlus σ G‖ = 0 := by nlinarith [norm_nonneg (Ω - phiPlus σ G)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

theorem smul_phiMinus_inv {σ : ℝ} (hσ : 0 < σ) (G : SymMatrix p) :
    σ • phiMinus σ⁻¹ G = phiPlus σ (-(σ • G)) := by
  obtain ⟨P, d, hP, _, _, hG⟩ := exists_orth_antitone_eigendecomp G; apply Subtype.ext
  have hneg : ((-(σ • G) : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      P * Matrix.diagonal (fun i ↦ -σ * d i) * Pᵀ := by
    have hlin := orth_conj_linear (P := P) (-σ) 0 d 0
    simpa [hG, neg_smul] using hlin
  have hsmul := orth_conj_linear (P := P) σ 0 (phiMinusVec σ⁻¹ d) 0
  simp only [zero_smul, add_zero, zero_mul] at hsmul
  rw [Submodule.coe_smul_of_tower, coe_phiMinus_of_orth_eigendecomp hP hG, hsmul,
    coe_phiPlus_of_orth_eigendecomp hP hneg]
  refine congrArg (fun D ↦ P * D * Pᵀ) (congrArg Matrix.diagonal (funext fun i ↦ ?_))
  simp only [phiMinusVec_apply, phiPlusVec_apply, phiMinusScalar_def, phiPlusScalar_def]
  have hsq : σ * Real.sqrt (d i ^ 2 + 4 * σ⁻¹) = Real.sqrt ((-σ * d i) ^ 2 + 4 * σ) :=
    calc σ * Real.sqrt (d i ^ 2 + 4 * σ⁻¹)
        = Real.sqrt (σ ^ 2) * Real.sqrt (d i ^ 2 + 4 * σ⁻¹) := by rw [Real.sqrt_sq hσ.le]
      _ = Real.sqrt ((-σ * d i) ^ 2 + 4 * σ) := by
          rw [← Real.sqrt_mul (sq_nonneg σ)]; congr 1; field_simp [hσ.ne']
  linarith

theorem smul_sub_phiPlus_inv {σ : ℝ} (hσ : 0 < σ) (G : SymMatrix p) :
    σ • (G - phiPlus σ⁻¹ G) = -phiPlus σ (-(σ • G)) := by
  rw [sub_phiPlus_eq_neg_phiMinus σ⁻¹ G, smul_neg, smul_phiMinus_inv hσ]

private lemma scaled_symNegLogDet_props {c : ℝ} (hc : 0 < c) :
    TauCeti.IsProper (fun Ω : SymMatrix p ↦ (c : EReal) * symNegLogDet Ω) ∧
      Convex ℝ {q : SymMatrix p × ℝ | (c : EReal) * symNegLogDet q.1 ≤ q.2} ∧
      LowerSemicontinuous (fun Ω : SymMatrix p ↦ (c : EReal) * symNegLogDet Ω) := by
  have hne_bot (Ω : SymMatrix p) : (c : EReal) * symNegLogDet Ω ≠ ⊥ := by
    rcases eq_or_ne (symNegLogDet Ω) ⊤ with h | h
    · simp [h, EReal.coe_mul_top_of_pos hc]
    · rw [← EReal.coe_toReal h (symNegLogDet_ne_bot Ω), ← EReal.coe_mul]
      exact EReal.coe_ne_bot _
  have hle_iff (Ω : SymMatrix p) (r : ℝ) :
      (c : EReal) * symNegLogDet Ω ≤ (r : EReal) ↔ symNegLogDet Ω ≤ ((c⁻¹ * r : ℝ) : EReal) := by
    rcases eq_or_ne (symNegLogDet Ω) ⊤ with h | h
    · rw [h, EReal.coe_mul_top_of_pos hc]
      exact ⟨fun ht ↦ absurd ht (EReal.coe_lt_top _).not_ge,
        fun ht ↦ absurd ht (EReal.coe_lt_top _).not_ge⟩
    · rw [← EReal.coe_toReal h (symNegLogDet_ne_bot Ω), ← EReal.coe_mul,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun hr ↦ by simpa [inv_mul_cancel_left₀ hc.ne'] using
        mul_le_mul_of_nonneg_left hr (inv_pos.mpr hc).le,
        fun hr ↦ by simpa [mul_inv_cancel_left₀ hc.ne'] using
          mul_le_mul_of_nonneg_left hr hc.le⟩
  refine ⟨TauCeti.isProper_iff.mpr ⟨hne_bot, symOne p, by simp⟩, ?_, ?_⟩
  · rintro ⟨A, r₁⟩ hA ⟨B, r₂⟩ hB a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, hle_iff] at hA hB ⊢
    simpa [mul_add, mul_left_comm c⁻¹] using
      convex_epigraph_symNegLogDet (x := (A, c⁻¹ * r₁)) hA (y := (B, c⁻¹ * r₂)) hB ha hb hab
  · rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y; induction y using EReal.rec
    · convert isOpen_univ; ext Ω; exact iff_of_true (bot_lt_iff_ne_bot.mpr (hne_bot Ω)) trivial
    · rename_i r
      have heq : (fun Ω : SymMatrix p ↦ (c : EReal) * symNegLogDet Ω) ⁻¹' Set.Ioi (r : EReal) =
          symNegLogDet ⁻¹' Set.Ioi ((c⁻¹ * r : ℝ) : EReal) := by
        ext Ω; simp only [Set.mem_preimage, Set.mem_Ioi, ← not_le, hle_iff]
      rw [heq]
      exact lowerSemicontinuous_iff_isOpen_preimage.mp lowerSemicontinuous_symNegLogDet _
    · convert isOpen_empty; ext Ω; simp

theorem proximalMap_inv_smul_symNegLogDet {σ : ℝ} (hσ : 0 < σ) (G : SymMatrix p) :
    TauCeti.proximalMap (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1 G =
      phiPlus σ⁻¹ G := by
  obtain ⟨hprop, hconv, hlsc⟩ := scaled_symNegLogDet_props (p := p) (inv_pos.mpr hσ)
  symm; rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv zero_lt_one,
    NNReal.coe_one, inv_one, one_smul]
  have hP_pd := posDef_phiPlus (inv_pos.mpr hσ) G
  have hP_top : ((σ⁻¹ : ℝ) : EReal) * symNegLogDet (phiPlus σ⁻¹ G) ≠ ⊤ := by
    rw [symNegLogDet_of_posDef hP_pd, ← EReal.coe_mul]; exact EReal.coe_ne_top _
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (SymMatrix p))
    (TauCeti.isProper_iff.mp hprop).1 hP_top).mpr fun Ω hΩ_top ↦ ?_
  have hΩ_s_top : symNegLogDet Ω ≠ ⊤ := fun hh ↦ hΩ_top <| by
    rw [hh, EReal.coe_mul_top_of_pos (inv_pos.mpr hσ)]
  have hsub := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (SymMatrix p))
    symNegLogDet_ne_bot (by simp [symNegLogDet_of_posDef hP_pd])).mp
    (inv_smul_sub_phiPlus_mem_subdifferential (inv_pos.mpr hσ) G) Ω hΩ_s_top
  have hΩ_pd := (symNegLogDet_lt_top_iff Ω).mp (lt_top_iff_ne_top.mpr hΩ_s_top)
  simp only [symNegLogDet_of_posDef hP_pd, symNegLogDet_of_posDef hΩ_pd, ← EReal.coe_mul,
    EReal.toReal_coe, innerₗ_apply_apply, inv_inv, real_inner_smul_right] at hsub ⊢
  have hm := mul_le_mul_of_nonneg_left hsub (inv_pos.mpr hσ).le
  have hc : σ⁻¹ * (σ * ⟪Ω - phiPlus σ⁻¹ G, G - phiPlus σ⁻¹ G⟫_ℝ) =
      ⟪Ω - phiPlus σ⁻¹ G, G - phiPlus σ⁻¹ G⟫_ℝ := inv_mul_cancel_left₀ hσ.ne' _
  linarith

theorem moreauEnvelope_inv_smul_symNegLogDet {σ : ℝ} (hσ : 0 < σ) (G : SymMatrix p) :
    TauCeti.moreauEnvelope (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1 G =
      -σ⁻¹ * Real.log (phiPlus σ⁻¹ G : Matrix (Fin p) (Fin p) ℝ).det +
        ‖phiMinus σ⁻¹ G‖ ^ 2 / 2 := by
  obtain ⟨hprop, hconv, hlsc⟩ := scaled_symNegLogDet_props (p := p) (inv_pos.mpr hσ)
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hprop hconv hlsc zero_lt_one G,
    proximalMap_inv_smul_symNegLogDet hσ G, symNegLogDet_of_posDef
      (posDef_phiPlus (inv_pos.mpr hσ) G), ← EReal.coe_mul, EReal.toReal_coe,
    sub_phiPlus_eq_neg_phiMinus σ⁻¹ G, norm_neg, NNReal.coe_one, mul_one]
  ring

theorem hasGradientAt_smul_moreauEnvelope_symNegLogDet {σ : ℝ} (hσ : 0 < σ)
    (S ΘBar Y : SymMatrix p) :
    HasGradientAt (fun Y' : SymMatrix p ↦ σ * TauCeti.moreauEnvelope
      (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1 (S + Y' - σ⁻¹ • ΘBar))
      (-phiPlus σ (-(σ • (S + Y)) + ΘBar)) Y := by
  obtain ⟨hprop, hconv, hlsc⟩ := scaled_symNegLogDet_props (p := p) (inv_pos.mpr hσ)
  let X : SymMatrix p := S + Y - σ⁻¹ • ΘBar
  have hg := hasGradientAt_iff_hasFDerivAt.mp
    (TauCeti.hasGradientAt_moreauEnvelope hprop hconv hlsc zero_lt_one X)
  rw [NNReal.coe_one, inv_one, one_smul, proximalMap_inv_smul_symNegLogDet hσ X] at hg
  have htr : HasFDerivAt (fun Y' : SymMatrix p ↦ S + Y' - σ⁻¹ • ΘBar)
      (ContinuousLinearMap.id ℝ (SymMatrix p)) Y :=
    ((hasFDerivAt_id Y).const_add S).sub_const (σ⁻¹ • ΘBar)
  have hcomp := ((hg.comp Y htr).const_smul σ)
  rw [ContinuousLinearMap.comp_id, ← map_smul (InnerProductSpace.toDual ℝ (SymMatrix p)),
    smul_sub_phiPlus_inv hσ X, show -(σ • X) = -(σ • (S + Y)) + ΘBar by
      dsimp [X]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]; abel] at hcomp
  exact hasGradientAt_iff_hasFDerivAt.mpr hcomp

end
end Papers.arxiv_2308_08852
