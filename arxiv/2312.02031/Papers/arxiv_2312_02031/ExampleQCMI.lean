module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chengkai Zhu, Keming He,
   Mingrui Jing, Xin Wang, "Virtual Quantum Markov Chains", arXiv:2312.02031,
   https://arxiv.org/abs/2312.02031, DOI: https://doi.org/10.1109/tit.2025.3568128. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02031.Characterization
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Example 4: Virtual Quantum Markov Chains and Quantum Conditional Mutual Information

Formalization of Example 4 (`main.tex:482-514`) of *Virtual Quantum Markov Chains* under standard
Lean axioms:

1. **Quantum conditional mutual information (`quantumCMI`, `quantumCMIBits`)**: defined on
   `CStarMatrix (A × (B × C)) (A × (B × C)) ℂ` via `Matrix.vonNeumannEntropy` of the marginals
   `ρ_{AB}`, `ρ_{BC}`, `ρ_B`, and `ρ_{ABC}`.
2. **Separation between QCMI and VQMC (`psi1State`, `psi2State`)**: for the two pure three-qubit
   states `|ψ₁⟩ = (|010⟩ + |101⟩ + |110⟩) / √3` and `|ψ₂⟩ = (|010⟩ + |011⟩ + |100⟩) / √3`,
   - `not_isVQMC_psi1State`: `|ψ₁⟩⟨ψ₁|` is **not** a VQMC,
   - `isVQMC_psi2State`: `|ψ₂⟩⟨ψ₂|` **is** a VQMC,
   - `quantumCMI_psi1State_eq_psi2State`: `I(A : C | B)_{ψ₁} = I(A : C | B)_{ψ₂}`,
   - `quantumCMI_psi1State_eq` and `quantumCMIBits_psi1State_bounds`: exact entropy formula in terms
     of `(3 ± √5) / 6`, with `0.55 < I_bits(A : C | B)_{ψ₁} < 0.5501`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_02031

/-! ### 1. Quantum Conditional Mutual Information and Pure States `|ψ₁⟩`, `|ψ₂⟩` -/

section QuantumCMIDefs

/-- Quantum conditional mutual information `I(A : C | B)_ρ = S(ρ_{AB}) + S(ρ_{BC}) - S(ρ_B) -
S(ρ_{ABC})` in nats. -/
def quantumCMI {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  (CStarMatrix.ofMatrix.symm (partialTraceC A B C ρ)).vonNeumannEntropy +
  (CStarMatrix.ofMatrix.symm (partialTraceA A B C ρ)).vonNeumannEntropy -
  (CStarMatrix.ofMatrix.symm (partialTraceAOfAB A B (partialTraceC A B C ρ))).vonNeumannEntropy -
  (CStarMatrix.ofMatrix.symm ρ).vonNeumannEntropy

theorem quantumCMI_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    quantumCMI ρ =
      (CStarMatrix.ofMatrix.symm (partialTraceC A B C ρ)).vonNeumannEntropy +
      (CStarMatrix.ofMatrix.symm (partialTraceA A B C ρ)).vonNeumannEntropy -
      (CStarMatrix.ofMatrix.symm
        (partialTraceAOfAB A B (partialTraceC A B C ρ))).vonNeumannEntropy -
      (CStarMatrix.ofMatrix.symm ρ).vonNeumannEntropy := by rfl

/-- Quantum conditional mutual information `I(A : C | B)_ρ / log 2` in bits. -/
def quantumCMIBits {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  quantumCMI ρ / Real.log 2

theorem quantumCMIBits_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    quantumCMIBits ρ = quantumCMI ρ / Real.log 2 := by rfl

/-- First state vector `|ψ₁⟩ = (|010⟩ + |101⟩ + |110⟩) / √3` from Example 4. -/
def psi1Vec : Fin 2 × (Fin 2 × Fin 2) → ℂ
  | (0, (1, 0)) => (Real.sqrt 3 : ℂ)⁻¹
  | (1, (0, 1)) => (Real.sqrt 3 : ℂ)⁻¹
  | (1, (1, 0)) => (Real.sqrt 3 : ℂ)⁻¹
  | _ => 0

theorem psi1Vec_def : psi1Vec = fun x : Fin 2 × (Fin 2 × Fin 2) ↦
    match x with
    | (0, (1, 0)) => (Real.sqrt 3 : ℂ)⁻¹
    | (1, (0, 1)) => (Real.sqrt 3 : ℂ)⁻¹
    | (1, (1, 0)) => (Real.sqrt 3 : ℂ)⁻¹
    | _ => 0 := by rfl

@[simp] theorem psi1Vec_apply (a b c : Fin 2) :
    psi1Vec (a, (b, c)) =
      if (a, (b, c)) = (0, (1, 0)) ∨ (a, (b, c)) = (1, (0, 1)) ∨
         (a, (b, c)) = (1, (1, 0)) then (Real.sqrt 3 : ℂ)⁻¹ else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [psi1Vec]

/-- Pure three-qubit density matrix `|ψ₁⟩⟨ψ₁|`. -/
def psi1State : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  CStarMatrix.pureState psi1Vec

theorem psi1State_def : psi1State = CStarMatrix.pureState psi1Vec := by rfl

@[simp] theorem psi1State_apply (x y : Fin 2 × (Fin 2 × Fin 2)) :
    psi1State x y = psi1Vec x * star (psi1Vec y) := by rfl

private lemma inv_sqrt_three_mul_self :
    (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = (1 / 3 : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem psi1State_isDensityMatrix : CStarMatrix.IsDensityMatrix psi1State := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psi1Vec_apply]
  norm_num [inv_sqrt_three_mul_self]

/-- Second state vector `|ψ₂⟩ = (|010⟩ + |011⟩ + |100⟩) / √3` from Example 4. -/
def psi2Vec : Fin 2 × (Fin 2 × Fin 2) → ℂ
  | (0, (1, 0)) => (Real.sqrt 3 : ℂ)⁻¹
  | (0, (1, 1)) => (Real.sqrt 3 : ℂ)⁻¹
  | (1, (0, 0)) => (Real.sqrt 3 : ℂ)⁻¹
  | _ => 0

theorem psi2Vec_def : psi2Vec = fun x : Fin 2 × (Fin 2 × Fin 2) ↦
    match x with
    | (0, (1, 0)) => (Real.sqrt 3 : ℂ)⁻¹
    | (0, (1, 1)) => (Real.sqrt 3 : ℂ)⁻¹
    | (1, (0, 0)) => (Real.sqrt 3 : ℂ)⁻¹
    | _ => 0 := by rfl

@[simp] theorem psi2Vec_apply (a b c : Fin 2) :
    psi2Vec (a, (b, c)) =
      if (a, (b, c)) = (0, (1, 0)) ∨ (a, (b, c)) = (0, (1, 1)) ∨
         (a, (b, c)) = (1, (0, 0)) then (Real.sqrt 3 : ℂ)⁻¹ else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [psi2Vec]

/-- Pure three-qubit density matrix `|ψ₂⟩⟨ψ₂|`. -/
def psi2State : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  CStarMatrix.pureState psi2Vec

theorem psi2State_def : psi2State = CStarMatrix.pureState psi2Vec := by rfl

@[simp] theorem psi2State_apply (x y : Fin 2 × (Fin 2 × Fin 2)) :
    psi2State x y = psi2Vec x * star (psi2Vec y) := by rfl

theorem psi2State_isDensityMatrix : CStarMatrix.IsDensityMatrix psi2State := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psi2Vec_apply]
  norm_num [inv_sqrt_three_mul_self]

end QuantumCMIDefs

/-! ### 2. VQMC Separation Between `|ψ₁⟩⟨ψ₁|` and `|ψ₂⟩⟨ψ₂|` -/

section VQMCSeparation

/-- The state `|ψ₁⟩⟨ψ₁|` is not a VQMC. -/
theorem not_isVQMC_psi1State : ¬ IsVQMC psi1State := by
  rw [isVQMC_iff_ker_thetaB_le_ker_thetaBC psi1State_isDensityMatrix]
  intro hker
  let c : Fin 2 × Fin 2 → ℂ := fun ij ↦
    if ij = (0, 0) then 1 else if ij = (0, 1) then -1 else 0
  have hcB : thetaB psi1State c = 0 := by
    ext b b'
    simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      condBlockB_apply, psi1State_apply, Fintype.sum_prod_type, Fin.sum_univ_two, psi1Vec_apply,
      CStarMatrix.zero_apply, c]
    fin_cases b <;> fin_cases b' <;> simp
  have hcBC : thetaBC psi1State c = 0 := hker (LinearMap.mem_ker.mpr hcB)
  have hval := congrArg (fun M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
    M (1, 0) (0, 1)) hcBC
  simp only [thetaBC_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    condBlockBC_apply, psi1State_apply, Fintype.sum_prod_type, Fin.sum_univ_two, psi1Vec_apply,
    CStarMatrix.zero_apply, c] at hval
  norm_num [inv_sqrt_three_mul_self] at hval

/-- The state `|ψ₂⟩⟨ψ₂|` is a VQMC (`{Q_B^{(ij)}}` forms a basis of `M₂(ℂ)`). -/
theorem isVQMC_psi2State : IsVQMC psi2State := by
  refine isVQMC_of_ker_thetaB_eq_bot psi2State_isDensityMatrix ?_
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  have hent (b b' : Fin 2) : (thetaB psi2State c) b b' = 0 := by rw [hc]; rfl
  have h00 := hent 0 0
  have h01 := hent 0 1
  have h10 := hent 1 0
  have h11 := hent 1 1
  simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    condBlockB_apply, psi2State_apply, Fintype.sum_prod_type, Fin.sum_univ_two, psi2Vec_apply]
    at h00 h01 h10 h11
  norm_num [inv_sqrt_three_mul_self] at h00 h01 h10 h11
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

end VQMCSeparation

/-! ### 3. Exact Von Neumann Entropies and QCMI Equality -/

section EntropyComputation

private lemma vonNeumannEntropy_diagonal {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).vonNeumannEntropy = ∑ i, Real.negMulLog (d i) := by
  let D : Matrix m m ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  rw [Matrix.vonNeumannEntropy_def, Matrix.trace, RCLike.re_eq_complex_re,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : EuclideanSpace ℂ m := WithLp.toLp 2 (Pi.single i (1 : ℂ))
  have heig : Matrix.toEuclideanLin D e = (d i : ℂ) • e := by
    ext j
    simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, D, Matrix.mulVec_diagonal,
      e, Pi.single_apply]
    split_ifs with hji
    · subst hji; ring
    · simp
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog heig
  have hcoord := congrArg (fun v : EuclideanSpace ℂ m ↦ v.ofLp i) hcfc
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_single, PiLp.smul_apply, smul_eq_mul,
    e, Pi.single_eq_same, mul_one, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Matrix.col_apply] at hcoord
  simp only [Matrix.diag_apply]
  exact congrArg Complex.re hcoord

private lemma vonNeumannEntropy_diagonal_fin2 (a b : ℝ) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).vonNeumannEntropy =
      Real.negMulLog a + Real.negMulLog b := by
  have heq : (Matrix.diagonal ![(a : ℂ), (b : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun i ↦ ((![a, b] : Fin 2 → ℝ) i : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [heq, vonNeumannEntropy_diagonal, Fin.sum_univ_two]
  rfl

private lemma inv_sqrt_two_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private def goldenAlpha : ℝ := Real.sqrt ((5 - Real.sqrt 5) / 10)
private def goldenBeta : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 10)

private lemma sqrt_five_lt_five : Real.sqrt 5 < 5 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma goldenAlpha_sq : goldenAlpha ^ 2 = (5 - Real.sqrt 5) / 10 := by
  rw [goldenAlpha, Real.sq_sqrt]
  linarith [sqrt_five_lt_five]

private lemma goldenBeta_sq : goldenBeta ^ 2 = (5 + Real.sqrt 5) / 10 := by
  rw [goldenBeta, Real.sq_sqrt]
  linarith [Real.sqrt_nonneg 5]

private lemma goldenAlpha_mul_goldenBeta_mul_sqrt5 :
    goldenAlpha * goldenBeta * Real.sqrt 5 = 1 := by
  have ha : 0 ≤ (5 - Real.sqrt 5) / 10 := by linarith [sqrt_five_lt_five]
  have hb : 0 ≤ (5 + Real.sqrt 5) / 10 := by linarith [Real.sqrt_nonneg 5]
  rw [goldenAlpha, goldenBeta, ← Real.sqrt_mul ha, ← Real.sqrt_mul (mul_nonneg ha hb)]
  have h1 : (5 - Real.sqrt 5) / 10 * ((5 + Real.sqrt 5) / 10) * 5 = 1 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq]
  rw [h1, Real.sqrt_one]

private lemma golden_norm_sq : goldenAlpha * goldenAlpha + goldenBeta * goldenBeta = 1 := by
  rw [← sq, ← sq, goldenAlpha_sq, goldenBeta_sq]
  ring

private lemma golden_eigen_diag0 :
    goldenAlpha * ((3 + Real.sqrt 5) / 6) * goldenAlpha +
    goldenBeta * ((3 - Real.sqrt 5) / 6) * goldenBeta = 1 / 3 := by
  calc goldenAlpha * ((3 + Real.sqrt 5) / 6) * goldenAlpha +
        goldenBeta * ((3 - Real.sqrt 5) / 6) * goldenBeta
      = goldenAlpha ^ 2 * ((3 + Real.sqrt 5) / 6) +
        goldenBeta ^ 2 * ((3 - Real.sqrt 5) / 6) := by ring
    _ = ((5 - Real.sqrt 5) / 10) * ((3 + Real.sqrt 5) / 6) +
        ((5 + Real.sqrt 5) / 10) * ((3 - Real.sqrt 5) / 6) := by
        rw [goldenAlpha_sq, goldenBeta_sq]
    _ = 1 / 3 := by
        have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        nlinarith [hsq]

private lemma golden_eigen_diag1 :
    goldenBeta * ((3 + Real.sqrt 5) / 6) * goldenBeta +
    goldenAlpha * ((3 - Real.sqrt 5) / 6) * goldenAlpha = 2 / 3 := by
  calc goldenBeta * ((3 + Real.sqrt 5) / 6) * goldenBeta +
        goldenAlpha * ((3 - Real.sqrt 5) / 6) * goldenAlpha
      = goldenBeta ^ 2 * ((3 + Real.sqrt 5) / 6) +
        goldenAlpha ^ 2 * ((3 - Real.sqrt 5) / 6) := by ring
    _ = ((5 + Real.sqrt 5) / 10) * ((3 + Real.sqrt 5) / 6) +
        ((5 - Real.sqrt 5) / 10) * ((3 - Real.sqrt 5) / 6) := by
        rw [goldenAlpha_sq, goldenBeta_sq]
    _ = 2 / 3 := by
        have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        nlinarith [hsq]

private lemma golden_eigen_off :
    goldenAlpha * ((3 + Real.sqrt 5) / 6) * goldenBeta +
    -(goldenBeta * ((3 - Real.sqrt 5) / 6) * goldenAlpha) = 1 / 3 := by
  calc goldenAlpha * ((3 + Real.sqrt 5) / 6) * goldenBeta +
        -(goldenBeta * ((3 - Real.sqrt 5) / 6) * goldenAlpha)
      = (goldenAlpha * goldenBeta * Real.sqrt 5) / 3 := by ring
    _ = 1 / 3 := by rw [goldenAlpha_mul_goldenBeta_mul_sqrt5]

private lemma vonNeumannEntropy_pureState {n : Type*} [Fintype n] [DecidableEq n]
    {v : n → ℂ} (hv : ∑ x, star (v x) * v x = 1) :
    (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState v)).vonNeumannEntropy = 0 := by
  let W : Matrix n (Fin 1) ℂ := Matrix.of fun x _ ↦ v x
  have hW : Wᴴ * W = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simpa [W, Matrix.mul_apply] using hv
  have hconj : W * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Wᴴ =
      CStarMatrix.ofMatrix.symm (CStarMatrix.pureState v) := by
    ext x y
    simp [W, Matrix.mul_apply, CStarMatrix.pureState_apply]
  rw [← hconj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW,
    Matrix.vonNeumannEntropy_one]

private lemma vonNeumannEntropy_psi1State :
    (CStarMatrix.ofMatrix.symm psi1State).vonNeumannEntropy = 0 := by
  refine vonNeumannEntropy_pureState ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psi1Vec_apply]
  norm_num [inv_sqrt_three_mul_self]

private lemma vonNeumannEntropy_psi2State :
    (CStarMatrix.ofMatrix.symm psi2State).vonNeumannEntropy = 0 := by
  refine vonNeumannEntropy_pureState ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psi2Vec_apply]
  norm_num [inv_sqrt_three_mul_self]

private lemma vonNeumannEntropy_partialTraceC_psi1State :
    (CStarMatrix.ofMatrix.symm
      (partialTraceC (Fin 2) (Fin 2) (Fin 2) psi1State)).vonNeumannEntropy =
      Real.negMulLog (2 / 3) + Real.negMulLog (1 / 3) := by
  let W : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := Matrix.of fun ab j ↦
    match ab, j with
    | (0, 1), 0 => (Real.sqrt 2 : ℂ)⁻¹
    | (1, 1), 0 => (Real.sqrt 2 : ℂ)⁻¹
    | (1, 0), 1 => 1
    | _, _ => 0
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((2 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)]
  have hW : Wᴴ * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        inv_sqrt_two_mul_self]; norm_num
  have hconj : W * D * Wᴴ =
      CStarMatrix.ofMatrix.symm (partialTraceC (Fin 2) (Fin 2) (Fin 2) psi1State) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp only [W, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, CStarMatrix.ofMatrix_symm_apply,
        partialTraceC_apply, psi1State_apply, psi1Vec_apply, RCLike.star_def,
        Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_ofNat, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self,
        and_false, true_and, false_and, ↓reduceIte, or_self, or_true, true_or,
        map_zero, map_one, map_inv₀, mul_zero, zero_mul, add_zero, zero_add, mul_one,
        one_mul, Finset.sum_const_zero, star_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_sqrt_three_mul_self] <;>
      norm_num <;>
      (rw [mul_right_comm, inv_sqrt_two_mul_self]; norm_num)
  rw [← hconj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]
  exact vonNeumannEntropy_diagonal_fin2 (2 / 3) (1 / 3)

private lemma vonNeumannEntropy_partialTraceB_psi1State :
    (CStarMatrix.ofMatrix.symm
      (partialTraceAOfAB (Fin 2) (Fin 2)
        (partialTraceC (Fin 2) (Fin 2) (Fin 2) psi1State))).vonNeumannEntropy =
      Real.negMulLog (1 / 3) + Real.negMulLog (2 / 3) := by
  have heq :
      CStarMatrix.ofMatrix.symm
        (partialTraceAOfAB (Fin 2) (Fin 2)
          (partialTraceC (Fin 2) (Fin 2) (Fin 2) psi1State)) =
        Matrix.diagonal ![((1 / 3 : ℝ) : ℂ), ((2 / 3 : ℝ) : ℂ)] := by
    ext b b'
    fin_cases b <;> fin_cases b' <;>
      simp [partialTraceAOfAB_apply, partialTraceC_apply, psi1State_apply, psi1Vec_apply,
        Fin.sum_univ_two, inv_sqrt_three_mul_self]; norm_num
  rw [heq]
  exact vonNeumannEntropy_diagonal_fin2 (1 / 3) (2 / 3)

private lemma vonNeumannEntropy_partialTraceA_psi1State :
    (CStarMatrix.ofMatrix.symm
      (partialTraceA (Fin 2) (Fin 2) (Fin 2) psi1State)).vonNeumannEntropy =
      Real.negMulLog ((3 + Real.sqrt 5) / 6) + Real.negMulLog ((3 - Real.sqrt 5) / 6) := by
  let W : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := Matrix.of fun bc j ↦
    match bc, j with
    | (0, 1), 0 => (goldenAlpha : ℂ)
    | (1, 0), 0 => (goldenBeta : ℂ)
    | (0, 1), 1 => -(goldenBeta : ℂ)
    | (1, 0), 1 => (goldenAlpha : ℂ)
    | _, _ => 0
  let D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![(((3 + Real.sqrt 5) / 6 : ℝ) : ℂ), (((3 - Real.sqrt 5) / 6 : ℝ) : ℂ)]
  have hW : Wᴴ * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        RCLike.star_def, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.conj_ofReal,
        Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one,
        one_ne_zero, map_zero, map_neg, mul_zero, zero_add, add_zero, neg_mul, mul_neg,
        neg_neg]
    · exact_mod_cast golden_norm_sq
    · ring
    · ring
    · rw [add_comm]; exact_mod_cast golden_norm_sq
  have hconj : W * D * Wᴴ =
      CStarMatrix.ofMatrix.symm (partialTraceA (Fin 2) (Fin 2) (Fin 2) psi1State) := by
    ext ⟨b, c⟩ ⟨b', c'⟩
    fin_cases b <;> fin_cases c <;> fin_cases b' <;> fin_cases c' <;>
      simp only [W, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, CStarMatrix.ofMatrix_symm_apply,
        partialTraceA_apply, psi1State_apply, psi1Vec_apply, RCLike.star_def,
        Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_ofNat, Fin.isValue, Fin.zero_eta, Fin.mk_one, Prod.mk.injEq,
        zero_ne_one, one_ne_zero, and_self, and_true, and_false, ↓reduceIte, or_self,
        or_true, true_or, map_zero, map_neg, map_inv₀, mul_zero, zero_mul, add_zero,
        zero_add, Finset.sum_const_zero, star_zero, neg_mul, mul_neg, neg_neg, neg_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        inv_sqrt_three_mul_self]
    · rw [show (goldenAlpha : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) / 6) * (goldenAlpha : ℂ) +
          (goldenBeta : ℂ) * ((3 - (Real.sqrt 5 : ℂ)) / 6) * (goldenBeta : ℂ) =
          ((goldenAlpha * ((3 + Real.sqrt 5) / 6) * goldenAlpha +
            goldenBeta * ((3 - Real.sqrt 5) / 6) * goldenBeta : ℝ) : ℂ) by push_cast; ring,
        golden_eigen_diag0]
      norm_num
    · rw [show (goldenAlpha : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) / 6) * (goldenBeta : ℂ) +
          -((goldenBeta : ℂ) * ((3 - (Real.sqrt 5 : ℂ)) / 6) * (goldenAlpha : ℂ)) =
          ((goldenAlpha * ((3 + Real.sqrt 5) / 6) * goldenBeta +
            -(goldenBeta * ((3 - Real.sqrt 5) / 6) * goldenAlpha) : ℝ) : ℂ) by push_cast; ring,
        golden_eigen_off]
      norm_num
    · rw [show (goldenBeta : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) / 6) * (goldenAlpha : ℂ) +
          -((goldenAlpha : ℂ) * ((3 - (Real.sqrt 5 : ℂ)) / 6) * (goldenBeta : ℂ)) =
          ((goldenAlpha * ((3 + Real.sqrt 5) / 6) * goldenBeta +
            -(goldenBeta * ((3 - Real.sqrt 5) / 6) * goldenAlpha) : ℝ) : ℂ) by push_cast; ring,
        golden_eigen_off]
      norm_num
    · rw [show (goldenBeta : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) / 6) * (goldenBeta : ℂ) +
          (goldenAlpha : ℂ) * ((3 - (Real.sqrt 5 : ℂ)) / 6) * (goldenAlpha : ℂ) =
          ((goldenBeta * ((3 + Real.sqrt 5) / 6) * goldenBeta +
            goldenAlpha * ((3 - Real.sqrt 5) / 6) * goldenAlpha : ℝ) : ℂ) by push_cast; ring,
        golden_eigen_diag1]
      norm_num
  rw [← hconj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]
  exact vonNeumannEntropy_diagonal_fin2 ((3 + Real.sqrt 5) / 6) ((3 - Real.sqrt 5) / 6)

private lemma vonNeumannEntropy_partialTraceC_psi2State :
    (CStarMatrix.ofMatrix.symm
      (partialTraceC (Fin 2) (Fin 2) (Fin 2) psi2State)).vonNeumannEntropy =
      Real.negMulLog ((3 + Real.sqrt 5) / 6) + Real.negMulLog ((3 - Real.sqrt 5) / 6) := by
  let W : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := Matrix.of fun ab j ↦
    match ab, j with
    | (0, 1), 0 => (goldenBeta : ℂ)
    | (1, 0), 0 => (goldenAlpha : ℂ)
    | (0, 1), 1 => (goldenAlpha : ℂ)
    | (1, 0), 1 => -(goldenBeta : ℂ)
    | _, _ => 0
  let D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![(((3 + Real.sqrt 5) / 6 : ℝ) : ℂ), (((3 - Real.sqrt 5) / 6 : ℝ) : ℂ)]
  have hW : Wᴴ * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        RCLike.star_def, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.conj_ofReal,
        Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one,
        one_ne_zero, map_zero, map_neg, mul_zero, zero_add, add_zero, neg_mul, mul_neg,
        neg_neg]
    · rw [add_comm]; exact_mod_cast golden_norm_sq
    · ring
    · ring
    · exact_mod_cast golden_norm_sq
  have hconj : W * D * Wᴴ =
      CStarMatrix.ofMatrix.symm (partialTraceC (Fin 2) (Fin 2) (Fin 2) psi2State) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp only [W, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, CStarMatrix.ofMatrix_symm_apply,
        partialTraceC_apply, psi2State_apply, psi2Vec_apply, RCLike.star_def,
        Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_ofNat, Fin.isValue, Fin.zero_eta, Fin.mk_one, Prod.mk.injEq,
        zero_ne_one, one_ne_zero, and_self, and_false, true_and, false_and, ↓reduceIte,
        or_self, or_true, true_or, map_zero, map_neg, map_inv₀, mul_zero, zero_mul,
        add_zero, zero_add, Finset.sum_const_zero, star_zero, neg_mul, mul_neg, neg_neg,
        neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        inv_sqrt_three_mul_self]
    · rw [show (goldenBeta : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) / 6) * (goldenBeta : ℂ) +
          (goldenAlpha : ℂ) * ((3 - (Real.sqrt 5 : ℂ)) / 6) * (goldenAlpha : ℂ) =
          ((goldenBeta * ((3 + Real.sqrt 5) / 6) * goldenBeta +
            goldenAlpha * ((3 - Real.sqrt 5) / 6) * goldenAlpha : ℝ) : ℂ) by push_cast; ring,
        golden_eigen_diag1]
      norm_num
    · rw [show (goldenBeta : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) / 6) * (goldenAlpha : ℂ) +
          -((goldenAlpha : ℂ) * ((3 - (Real.sqrt 5 : ℂ)) / 6) * (goldenBeta : ℂ)) =
          ((goldenAlpha * ((3 + Real.sqrt 5) / 6) * goldenBeta +
            -(goldenBeta * ((3 - Real.sqrt 5) / 6) * goldenAlpha) : ℝ) : ℂ) by push_cast; ring,
        golden_eigen_off]
      norm_num
    · rw [show (goldenAlpha : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) / 6) * (goldenBeta : ℂ) +
          -((goldenBeta : ℂ) * ((3 - (Real.sqrt 5 : ℂ)) / 6) * (goldenAlpha : ℂ)) =
          ((goldenAlpha * ((3 + Real.sqrt 5) / 6) * goldenBeta +
            -(goldenBeta * ((3 - Real.sqrt 5) / 6) * goldenAlpha) : ℝ) : ℂ) by push_cast; ring,
        golden_eigen_off]
      norm_num
    · rw [show (goldenAlpha : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) / 6) * (goldenAlpha : ℂ) +
          (goldenBeta : ℂ) * ((3 - (Real.sqrt 5 : ℂ)) / 6) * (goldenBeta : ℂ) =
          ((goldenAlpha * ((3 + Real.sqrt 5) / 6) * goldenAlpha +
            goldenBeta * ((3 - Real.sqrt 5) / 6) * goldenBeta : ℝ) : ℂ) by push_cast; ring,
        golden_eigen_diag0]
      norm_num
  rw [← hconj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]
  exact vonNeumannEntropy_diagonal_fin2 ((3 + Real.sqrt 5) / 6) ((3 - Real.sqrt 5) / 6)

private lemma vonNeumannEntropy_partialTraceA_psi2State :
    (CStarMatrix.ofMatrix.symm
      (partialTraceA (Fin 2) (Fin 2) (Fin 2) psi2State)).vonNeumannEntropy =
      Real.negMulLog (2 / 3) + Real.negMulLog (1 / 3) := by
  let W : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := Matrix.of fun bc j ↦
    match bc, j with
    | (1, 0), 0 => (Real.sqrt 2 : ℂ)⁻¹
    | (1, 1), 0 => (Real.sqrt 2 : ℂ)⁻¹
    | (0, 0), 1 => 1
    | _, _ => 0
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((2 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)]
  have hW : Wᴴ * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        inv_sqrt_two_mul_self]; norm_num
  have hconj : W * D * Wᴴ =
      CStarMatrix.ofMatrix.symm (partialTraceA (Fin 2) (Fin 2) (Fin 2) psi2State) := by
    ext ⟨b, c⟩ ⟨b', c'⟩
    fin_cases b <;> fin_cases c <;> fin_cases b' <;> fin_cases c' <;>
      simp only [W, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, CStarMatrix.ofMatrix_symm_apply,
        partialTraceA_apply, psi2State_apply, psi2Vec_apply, RCLike.star_def,
        Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_ofNat, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self,
        and_true, and_false, ↓reduceIte, or_self, or_true, true_or, map_zero, map_one,
        map_inv₀, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
        Finset.sum_const_zero, star_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inv_sqrt_three_mul_self] <;>
      norm_num <;>
      (rw [mul_right_comm, inv_sqrt_two_mul_self]; norm_num)
  rw [← hconj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]
  exact vonNeumannEntropy_diagonal_fin2 (2 / 3) (1 / 3)

private lemma vonNeumannEntropy_partialTraceB_psi2State :
    (CStarMatrix.ofMatrix.symm
      (partialTraceAOfAB (Fin 2) (Fin 2)
        (partialTraceC (Fin 2) (Fin 2) (Fin 2) psi2State))).vonNeumannEntropy =
      Real.negMulLog (1 / 3) + Real.negMulLog (2 / 3) := by
  have heq :
      CStarMatrix.ofMatrix.symm
        (partialTraceAOfAB (Fin 2) (Fin 2)
          (partialTraceC (Fin 2) (Fin 2) (Fin 2) psi2State)) =
        Matrix.diagonal ![((1 / 3 : ℝ) : ℂ), ((2 / 3 : ℝ) : ℂ)] := by
    ext b b'
    fin_cases b <;> fin_cases b' <;>
      simp [partialTraceAOfAB_apply, partialTraceC_apply, psi2State_apply, psi2Vec_apply,
        Fin.sum_univ_two, inv_sqrt_three_mul_self]; norm_num
  rw [heq]
  exact vonNeumannEntropy_diagonal_fin2 (1 / 3) (2 / 3)

/-- Exact formula for `I(A : C | B)_{ψ₁}` in nats. -/
theorem quantumCMI_psi1State_eq :
    quantumCMI psi1State =
      -(((3 + Real.sqrt 5) / 6) * Real.log ((3 + Real.sqrt 5) / 6) +
        ((3 - Real.sqrt 5) / 6) * Real.log ((3 - Real.sqrt 5) / 6)) := by
  rw [quantumCMI_def, vonNeumannEntropy_partialTraceC_psi1State,
    vonNeumannEntropy_partialTraceA_psi1State, vonNeumannEntropy_partialTraceB_psi1State,
    vonNeumannEntropy_psi1State]
  simp only [Real.negMulLog]
  ring

/-- The two states `|ψ₁⟩⟨ψ₁|` and `|ψ₂⟩⟨ψ₂|` have the exact same quantum conditional mutual
information. -/
theorem quantumCMI_psi1State_eq_psi2State : quantumCMI psi1State = quantumCMI psi2State := by
  rw [quantumCMI_def, quantumCMI_def, vonNeumannEntropy_partialTraceC_psi1State,
    vonNeumannEntropy_partialTraceA_psi1State, vonNeumannEntropy_partialTraceB_psi1State,
    vonNeumannEntropy_psi1State, vonNeumannEntropy_partialTraceC_psi2State,
    vonNeumannEntropy_partialTraceA_psi2State, vonNeumannEntropy_partialTraceB_psi2State,
    vonNeumannEntropy_psi2State]
  ring

/-- Numerical bounds `0.55 < I_bits(A : C | B)_{ψ₁} < 0.5501`. -/
theorem quantumCMIBits_psi1State_bounds :
    (0.55 : ℝ) < quantumCMIBits psi1State ∧ quantumCMIBits psi1State < (0.5501 : ℝ) := by
  rw [quantumCMIBits_def, quantumCMI_psi1State_eq]
  set s5 : ℝ := Real.sqrt 5
  have hs5_lo : (2.23606 : ℝ) < s5 := by
    rw [show s5 = Real.sqrt 5 from rfl, Real.lt_sqrt (by norm_num)]
    norm_num
  have hs5_hi : s5 < (2.23607 : ℝ) := by
    rw [show s5 = Real.sqrt 5 from rfl, Real.sqrt_lt' (by norm_num)]
    norm_num
  set pm : ℝ := (3 - s5) / 6
  set pp : ℝ := (3 + s5) / 6
  have hpm_lo : (0.12732 : ℝ) < pm := by dsimp only [pm]; linarith
  have hpm_hi : pm < (0.12733 : ℝ) := by dsimp only [pm]; linarith
  have hpp_eq : pp = 1 - pm := by dsimp only [pp, pm]; ring
  have hprod : pp * pm = 1 / 9 := by
    have hsq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp only [pp, pm]
    nlinarith [hsq]
  have hpp_pos : 0 < pp := by dsimp only [pp]; linarith
  have hpm_pos : 0 < pm := by linarith
  have hlog_pm : Real.log pm = -2 * Real.log 3 - Real.log pp := by
    have h9 : pm = (9 : ℝ)⁻¹ * pp⁻¹ := by
      field_simp [hpp_pos.ne']
      linarith [hprod]
    rw [h9, Real.log_mul (by norm_num) (inv_pos.mpr hpp_pos).ne', Real.log_inv, Real.log_inv]
    have h3 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h3]
    ring
  have hcmi_eq : -(pp * Real.log pp + pm * Real.log pm) =
      2 * pm * Real.log 3 + (s5 / 3) * (-Real.log (1 - pm)) := by
    have hdiff : pp - pm = s5 / 3 := by dsimp only [pp, pm]; ring
    rw [hlog_pm, ← hpp_eq, ← hdiff]
    ring
  rw [hcmi_eq]
  have ha_lo : |(0.12732 : ℝ)| < 1 := by norm_num
  have ha_hi : |(0.12733 : ℝ)| < 1 := by norm_num
  have hser_lo := Real.abs_log_sub_add_sum_range_le ha_lo 5
  have hser_hi := Real.abs_log_sub_add_sum_range_le ha_hi 5
  norm_num [Finset.sum_range_succ] at hser_lo hser_hi
  have hneglog_lo : (0.136180 : ℝ) < -Real.log (1 - pm) := by
    have h1 : (0.136180 : ℝ) < -Real.log (1 - (0.12732 : ℝ)) := by
      linarith [(abs_le.mp hser_lo).2]
    have h2 : Real.log (1 - pm) < Real.log (1 - (0.12732 : ℝ)) :=
      Real.log_lt_log (by linarith) (by linarith)
    linarith
  have hneglog_hi : -Real.log (1 - pm) < (0.136202 : ℝ) := by
    have h1 : -Real.log (1 - (0.12733 : ℝ)) < (0.136202 : ℝ) := by
      linarith [(abs_le.mp hser_hi).1]
    have h2 : Real.log (1 - (0.12733 : ℝ)) < Real.log (1 - pm) :=
      Real.log_lt_log (by linarith) (by linarith)
    linarith
  have hlog3_lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hlog3_hi : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hnum_lo : (0.38125 : ℝ) < 2 * pm * Real.log 3 + (s5 / 3) * (-Real.log (1 - pm)) := by
    nlinarith
  have hnum_hi : 2 * pm * Real.log 3 + (s5 / 3) * (-Real.log (1 - pm)) < (0.38128 : ℝ) := by
    nlinarith
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

end EntropyComputation

end Papers.arxiv_2312_02031

end
