module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guannan Chen, Mohammadali Foroozandeh,
   Chris Budd, Pranav Singh, "Quantum simulation of highly-oscillatory many-body Hamiltonians
   for near-term devices", arXiv:2312.08310 (v1), https://arxiv.org/abs/2312.08310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2312_08310.Defs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exact Three-Layer Euler Factorization of Many-Body Single-Spin Exponentials

Exact closed-form single-qubit Pauli exponentials, tensor-product factorization of multi-qubit
single-spin exponentials, the nonlinear Euler parameter map, forward factorization, universal
$\mathrm{SU}(2)$ surjectivity, sharp parameter inversion on the non-antipodal ball
$\|\mathbf{a}_m\|_2 < \pi$, and the reversed-order inverse layer identity for `arXiv:2312.08310v1`.

## Main declarations

- **Single-qubit Pauli exponentials**: `exp_neg_I_smul_pauliMat`, `exp_neg_I_smul_pauliLinComb`.
- **Multi-qubit tensor and product factorization**: `exp_siteOp`, `exp_sum_siteOp`,
  `commute_exp_neg_I_smul_pauliSite`, `exp_axisSingleSpinTerm_eq_tensorOp`,
  `exp_axisSingleSpinTerm_eq_prod`, `exp_singleSpinTerm_eq_tensorOp`.
- **Euler parameter map and single-qubit product expansion**: `eulerP`, `eulerP_def`, `eulerW`,
  `eulerW_def`, `eulerQ`, `eulerQ_def`, `eulerVecX`, `eulerVecX_def`, `eulerVecY`, `eulerVecY_def`,
  `eulerVecZ`, `eulerVecZ_def`, `eulerParam`, `eulerParam_X`, `eulerParam_Y`, `eulerParam_Z`,
  `eulerW_sq_add_eulerVec_sq`, `exp_pauliX_mul_exp_pauliY_mul_exp_pauliZ`.
- **Three-layer factorization, surjectivity, and inverse layer**:
  `single_spin_euler_factorization`, `exists_euler_angles_single_qubit`,
  `exists_single_spin_euler_factorization`, `exists_single_spin_euler_params`,
  `exp_neg_singleSpinTerm_euler`.

## Source correspondence

- `3_approx_matrix_exp.tex` (`arXiv:2312.08310v1`):
  `\label{thm:single spin}`,
  `\label{eq: Trotter type E parameters}`.
- `A_appendix.tex` (`arXiv:2312.08310v1`):
  `\label{sec: Trotter type E parameters derivation}`,
  `\label{eq: generic group multiplication}`.
- `4_trotterized_circuit.tex` (`arXiv:2312.08310v1`):
  `\label{eq: Trotter type E}` (reversed-order inverse single-spin layer
  `exp_neg_singleSpinTerm_euler`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08310

open scoped Matrix

/-! ### 1. Exact Single-Qubit Pauli Exponentials -/

private lemma eq_zero_of_sq_add_sq_add_sq_eq_zero {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 :=
  ⟨by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z],
   by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z],
   by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]⟩

private lemma mul_I_smul_pauliLinComb (s aX aY aZ : ℝ) :
    (Complex.I * (s : ℂ)) •
      ((aX : ℂ) • pauliMat .X + (aY : ℂ) • pauliMat .Y + (aZ : ℂ) • pauliMat .Z) =
      Complex.I •
        (((s * aX : ℝ) : ℂ) • pauliMat .X + ((s * aY : ℝ) : ℂ) • pauliMat .Y +
          ((s * aZ : ℝ) : ℂ) • pauliMat .Z) := by
  rw [mul_smul]
  simp only [smul_add, smul_smul, ← Complex.ofReal_mul]

private lemma exp_neg_I_smul_of_mul_self_eq_one {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A * A = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) =
      (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin θ : ℂ)) • A := by
  let φ : ℂ × ℂ →+* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun p ↦ ((p.1 + p.2) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((p.1 - p.2) / 2) • A
      map_one' := by
        change ((1 + 1 : ℂ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 - 1 : ℂ) / 2) • A = 1
        norm_num
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm,
          one_mul, mul_one, hA]
        have h1 : (p.1 * q.1 + p.2 * q.2) / 2 =
            (p.1 + p.2) / 2 * ((q.1 + q.2) / 2) + (p.1 - p.2) / 2 * ((q.1 - q.2) / 2) := by ring
        have h2 : (p.1 * q.1 - p.2 * q.2) / 2 =
            (p.1 + p.2) / 2 * ((q.1 - q.2) / 2) + (p.1 - p.2) / 2 * ((q.1 + q.2) / 2) := by ring
        rw [h1, h2, add_smul, add_smul]; abel
      map_zero' := by
        change ((0 + 0 : ℂ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((0 - 0 : ℂ) / 2) • A = 0
        norm_num
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add]
        have h1 : (p.1 + q.1 + (p.2 + q.2)) / 2 = (p.1 + p.2) / 2 + (q.1 + q.2) / 2 := by ring
        have h2 : (p.1 + q.1 - (p.2 + q.2)) / 2 = (p.1 - p.2) / 2 + (q.1 - q.2) / 2 := by ring
        rw [h1, h2, add_smul, add_smul]; abel }
  have hcont : Continuous φ := by
    have h1 : Continuous fun p : ℂ × ℂ ↦ (p.1 + p.2) / 2 := by fun_prop
    have h2 : Continuous fun p : ℂ × ℂ ↦ (p.1 - p.2) / 2 := by fun_prop
    exact (h1.smul continuous_const).add (h2.smul continuous_const)
  have hmap : φ (NormedSpace.exp (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))) =
      NormedSpace.exp (φ (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp φ hcont (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))
  have harg : φ (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ)) = (-Complex.I * (θ : ℂ)) • A := by
    change ((-Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ)) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((-Complex.I * (θ : ℂ) - Complex.I * (θ : ℂ)) / 2) • A = _
    have hc1 : (-Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ)) / 2 = 0 := by ring
    have hc2 : (-Complex.I * (θ : ℂ) - Complex.I * (θ : ℂ)) / 2 = -Complex.I * (θ : ℂ) := by ring
    rw [hc1, hc2, zero_smul, zero_add]
  rw [harg] at hmap; rw [← hmap]
  change (((NormedSpace.exp (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))).1 +
      (NormedSpace.exp (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))).2) / 2) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (((NormedSpace.exp (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))).1 -
      (NormedSpace.exp (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))).2) / 2) • A = _
  rw [Prod.fst_exp, Prod.snd_exp, ← Complex.exp_eq_exp_ℂ]
  have hepos : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have heneg : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have hmul : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hepos, heneg]
  have hc : (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) +
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) / 2 = (Real.cos θ : ℂ) := by ring
  have hs : (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) -
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) / 2 =
      -(Complex.I * (Real.sin θ : ℂ)) := by ring
  rw [hc, hs, neg_smul, sub_eq_add_neg]

/-- Exact closed form of a single-qubit Pauli rotation exponential:
$\exp(-i \theta \alpha) = \cos(\theta) I - i \sin(\theta) \alpha$. -/
theorem exp_neg_I_smul_pauliMat (θ : ℝ) (α : PauliAxis) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • pauliMat α) =
      (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin θ : ℂ)) • pauliMat α :=
  exp_neg_I_smul_of_mul_self_eq_one (pauliMat_mul_self α) θ

private lemma pauliLinComb_mul_self (aX aY aZ : ℝ) :
    ((aX : ℂ) • pauliMat .X + (aY : ℂ) • pauliMat .Y + (aZ : ℂ) • pauliMat .Z) *
      ((aX : ℂ) • pauliMat .X + (aY : ℂ) • pauliMat .Y + (aZ : ℂ) • pauliMat .Z) =
      ((aX ^ 2 + aY ^ 2 + aZ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -((aY : ℂ) ^ 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination -((aY : ℂ) ^ 2) * Complex.I_sq

/-- Exact closed form of a single-qubit $\mathfrak{su}(2)$ exponential:
$\exp(-i (a_X X + a_Y Y + a_Z Z)) = \cos(r) I - i \, \mathrm{sinc}(r) (a_X X + a_Y Y + a_Z Z)$
where $r = \sqrt{a_X^2 + a_Y^2 + a_Z^2}$. -/
theorem exp_neg_I_smul_pauliLinComb (aX aY aZ : ℝ) :
    NormedSpace.exp ((-Complex.I) •
      ((aX : ℂ) • pauliMat .X + (aY : ℂ) • pauliMat .Y + (aZ : ℂ) • pauliMat .Z)) =
      (Real.cos (Real.sqrt (aX ^ 2 + aY ^ 2 + aZ ^ 2)) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I *
          ((if Real.sqrt (aX ^ 2 + aY ^ 2 + aZ ^ 2) = 0 then 1
            else Real.sin (Real.sqrt (aX ^ 2 + aY ^ 2 + aZ ^ 2)) /
              Real.sqrt (aX ^ 2 + aY ^ 2 + aZ ^ 2) : ℝ) : ℂ)) •
          ((aX : ℂ) • pauliMat .X + (aY : ℂ) • pauliMat .Y + (aZ : ℂ) • pauliMat .Z) := by
  set r : ℝ := Real.sqrt (aX ^ 2 + aY ^ 2 + aZ ^ 2)
  set H : Matrix (Fin 2) (Fin 2) ℂ :=
    (aX : ℂ) • pauliMat .X + (aY : ℂ) • pauliMat .Y + (aZ : ℂ) • pauliMat .Z
  have hr_sq : r ^ 2 = aX ^ 2 + aY ^ 2 + aZ ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr0 : r = 0
  · obtain ⟨haX, haY, haZ⟩ := eq_zero_of_sq_add_sq_add_sq_eq_zero (by rw [← hr_sq, hr0]; norm_num)
    have hH0 : H = 0 := by simp [H, haX, haY, haZ]
    simp [hr0, hH0]
  · set A : Matrix (Fin 2) (Fin 2) ℂ := ((r⁻¹ : ℝ) : ℂ) • H
    have hA_sq : A * A = 1 := by
      simp only [A, smul_mul_smul_comm, H, pauliLinComb_mul_self, smul_smul, ← hr_sq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hinv : r⁻¹ * r⁻¹ * r ^ 2 = 1 := by field_simp [hr0]
      rw [hinv, Complex.ofReal_one, one_smul]
    have hH_eq : (-Complex.I) • H = (-Complex.I * (r : ℂ)) • A := by
      simp only [A, smul_smul]; congr 1
      have hrr : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr0, Complex.ofReal_one]
      calc
        -Complex.I = -Complex.I * 1 := (mul_one _).symm
        _ = -Complex.I * ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) := by rw [hrr]
        _ = -Complex.I * (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) := by ring
    rw [hH_eq, exp_neg_I_smul_of_mul_self_eq_one hA_sq r]
    simp only [hr0, ↓reduceIte, A, smul_smul]
    congr 2
    rw [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv, mul_assoc]

/-! ### 2. Multi-Qubit Tensor and Product Factorization -/

private noncomputable def siteOpRingHom {M : ℕ} (k : Fin M) :
    Matrix (Fin 2) (Fin 2) ℂ →+* QubitMat M where
  toFun := siteOp k
  map_one' := siteOp_one k
  map_mul' := fun A B ↦ (siteOp_mul_same k A B).symm
  map_zero' := siteOp_zero k
  map_add' := siteOp_add k

private lemma continuous_siteOp {M : ℕ} (k : Fin M) :
    Continuous (siteOp (M := M) k) := by
  classical
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  by_cases h : ∀ i, i ≠ k → a i = b i
  · have heq : (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ siteOp k A a b) =
        fun A ↦ A (finTwoEquiv.symm (a k)) (finTwoEquiv.symm (b k)) :=
      funext fun A ↦ by rw [siteOp_apply_eq_ite]; split_ifs; rfl
    rw [heq]; exact (continuous_apply _).comp (continuous_apply _)
  · have heq : (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ siteOp k A a b) = fun _ ↦ 0 :=
      funext fun A ↦ by rw [siteOp_apply_eq_ite]; split_ifs; rfl
    rw [heq]; exact continuous_const

/-- The single-site embedding `siteOp k` commutes with the matrix exponential. -/
theorem exp_siteOp {M : ℕ} (k : Fin M) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (siteOp k A) = siteOp k (NormedSpace.exp A) := by
  open scoped Matrix.Norms.Operator in
  exact (NormedSpace.map_exp (siteOpRingHom k) (continuous_siteOp k) A).symm

private lemma exp_sum_siteOp_finset {M : ℕ} (s : Finset (Fin M))
    (A : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (∑ k ∈ s, siteOp k (A k)) =
      tensorOp (fun k ↦ if k ∈ s then NormedSpace.exp (A k) else 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorOp_one]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have hcomm : Commute (siteOp j (A j)) (∑ k ∈ s, siteOp k (A k)) :=
      Commute.sum_right _ _ _ fun k hk ↦
        siteOp_mul_comm_of_ne (fun hjk : j = k ↦ hj (hjk ▸ hk)) _ _
    rw [Matrix.exp_add_of_commute _ _ hcomm, exp_siteOp, ih, siteOp_eq_tensorOp, tensorOp_mul]
    congr 1; funext k
    by_cases hkj : k = j
    · subst hkj; simp [hj]
    · simp [hkj]

/-- The exponential of a sum of single-site operators factorizes as the tensor product of
their single-qubit exponentials. -/
theorem exp_sum_siteOp {M : ℕ} (A : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (∑ k : Fin M, siteOp k (A k)) =
      tensorOp (fun k ↦ NormedSpace.exp (A k)) := by
  simpa using exp_sum_siteOp_finset Finset.univ A

/-- Sitewise Pauli exponentials along the same Pauli axis commute pairwise. -/
lemma commute_exp_neg_I_smul_pauliSite {M : ℕ} (α : PauliAxis) (lam : Fin M → ℝ) (j k : Fin M) :
    Commute (NormedSpace.exp ((-Complex.I * (lam j : ℂ)) • pauliSite M α j))
      (NormedSpace.exp ((-Complex.I * (lam k : ℂ)) • pauliSite M α k)) := by
  refine Commute.exp ?_
  by_cases hjk : j = k
  · subst hjk; exact Commute.refl _
  · exact Commute.smul_right (Commute.smul_left (pauliSite_mul_comm_of_ne hjk) _) _

private lemma axisSingleSpinTerm_eq_sum {M : ℕ} (α : PauliAxis) (lam : Fin M → ℝ) :
    axisSingleSpinTerm α lam = ∑ k : Fin M, (lam k : ℂ) • pauliSite M α k := rfl

private lemma singleSpinTerm_eq_sum {M : ℕ} (a : SpinVec M ℝ) :
    singleSpinTerm a = ∑ α : PauliAxis, axisSingleSpinTerm α (a α) := rfl

/-- Tensor-product factorization of a single-axis multi-qubit rotation layer:
$\exp(-i (\boldsymbol{\lambda}^\alpha)^\top \boldsymbol{\sigma}^\alpha) =
\bigotimes_{m=1}^M \exp(-i \lambda_m^\alpha \alpha)$. -/
theorem exp_axisSingleSpinTerm_eq_tensorOp {M : ℕ} (α : PauliAxis) (lam : Fin M → ℝ) :
    NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm α lam) =
      tensorOp (fun m ↦ NormedSpace.exp ((-Complex.I * (lam m : ℂ)) • pauliMat α)) := by
  have hrew : (-Complex.I) • axisSingleSpinTerm α lam =
      ∑ m : Fin M, siteOp m ((-Complex.I * (lam m : ℂ)) • pauliMat α) := by
    rw [axisSingleSpinTerm_eq_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← siteOp_pauliMat, siteOp_smul, smul_smul]
  rw [hrew, exp_sum_siteOp]

/-- Product factorization of a single-axis multi-qubit rotation layer into commuting sitewise
single-qubit rotation gates. -/
theorem exp_axisSingleSpinTerm_eq_prod {M : ℕ} (α : PauliAxis) (lam : Fin M → ℝ) :
    NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm α lam) =
      Finset.univ.noncommProd
        (fun m : Fin M ↦ NormedSpace.exp ((-Complex.I * (lam m : ℂ)) • pauliSite M α m))
        (fun j _ k _ _ ↦ commute_exp_neg_I_smul_pauliSite α lam j k) := by
  have hrew : (-Complex.I) • axisSingleSpinTerm α lam =
      ∑ m : Fin M, (-Complex.I * (lam m : ℂ)) • pauliSite M α m := by
    rw [axisSingleSpinTerm_eq_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul]
  rw [hrew]
  refine Matrix.exp_sum_of_commute Finset.univ
    (fun m : Fin M ↦ (-Complex.I * (lam m : ℂ)) • pauliSite M α m) ?_
  intro j _ k _ hjk
  exact Commute.smul_right (Commute.smul_left (pauliSite_mul_comm_of_ne hjk) _) _

/-- Tensor-product factorization of a general many-body single-spin exponential:
$\exp(-i \mathbf{a}^\top \boldsymbol{\sigma}) =
\bigotimes_{m=1}^M \exp(-i (a_m^X X + a_m^Y Y + a_m^Z Z))$. -/
theorem exp_singleSpinTerm_eq_tensorOp {M : ℕ} (a : SpinVec M ℝ) :
    NormedSpace.exp ((-Complex.I) • singleSpinTerm a) =
      tensorOp (fun m ↦
        NormedSpace.exp ((-Complex.I) •
          ((a .X m : ℂ) • pauliMat .X + (a .Y m : ℂ) • pauliMat .Y +
            (a .Z m : ℂ) • pauliMat .Z))) := by
  have hrew : (-Complex.I) • singleSpinTerm a =
      ∑ m : Fin M, siteOp m ((-Complex.I) •
        ((a .X m : ℂ) • pauliMat .X + (a .Y m : ℂ) • pauliMat .Y +
          (a .Z m : ℂ) • pauliMat .Z)) := by
    rw [singleSpinTerm_eq_sum, sum_pauliAxis]
    simp only [axisSingleSpinTerm_eq_sum, ← siteOp_pauliMat, ← Finset.sum_add_distrib,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [siteOp_add, siteOp_smul]
  rw [hrew, exp_sum_siteOp]

/-! ### 3. Nonlinear Euler Parameter Map and Single-Qubit Product Expansion -/

/-- Auxiliary scalar scaling factor $p(x) = \arccos(x) / \sin(\arccos(x))$ for the single-spin
Euler-angle map. -/
noncomputable def eulerP (x : ℝ) : ℝ :=
  Real.arccos x / Real.sin (Real.arccos x)

/-- Definitional formula for `eulerP`. -/
lemma eulerP_def (x : ℝ) : eulerP x = Real.arccos x / Real.sin (Real.arccos x) := rfl

/-- Scalar (identity) component $w(\lambda^X, \lambda^Y, \lambda^Z) =
\cos \lambda^X \cos \lambda^Y \cos \lambda^Z - \sin \lambda^X \sin \lambda^Y \sin \lambda^Z$
of the single-qubit $XYZ$ rotation product. -/
noncomputable def eulerW (lX lY lZ : ℝ) : ℝ :=
  Real.cos lX * Real.cos lY * Real.cos lZ - Real.sin lX * Real.sin lY * Real.sin lZ

/-- Definitional formula for `eulerW`. -/
lemma eulerW_def (lX lY lZ : ℝ) :
    eulerW lX lY lZ =
      Real.cos lX * Real.cos lY * Real.cos lZ - Real.sin lX * Real.sin lY * Real.sin lZ := rfl

/-- Combined scalar multiplier $q(\lambda^X, \lambda^Y, \lambda^Z) =
p(w(\lambda^X, \lambda^Y, \lambda^Z))$ for the single-spin Euler parameter map. -/
noncomputable def eulerQ (lX lY lZ : ℝ) : ℝ :=
  eulerP (eulerW lX lY lZ)

/-- Definitional formula for `eulerQ`. -/
lemma eulerQ_def (lX lY lZ : ℝ) : eulerQ lX lY lZ = eulerP (eulerW lX lY lZ) := rfl

/-- Unscaled Pauli-$X$ component $\sin \lambda^Z \sin \lambda^Y \cos \lambda^X +
\sin \lambda^X \cos \lambda^Z \cos \lambda^Y$ of the single-qubit $XYZ$ rotation product. -/
noncomputable def eulerVecX (lX lY lZ : ℝ) : ℝ :=
  Real.sin lZ * Real.sin lY * Real.cos lX + Real.sin lX * Real.cos lZ * Real.cos lY

/-- Definitional formula for `eulerVecX`. -/
lemma eulerVecX_def (lX lY lZ : ℝ) :
    eulerVecX lX lY lZ =
      Real.sin lZ * Real.sin lY * Real.cos lX + Real.sin lX * Real.cos lZ * Real.cos lY := rfl

/-- Unscaled Pauli-$Y$ component $\sin \lambda^Y \cos \lambda^Z \cos \lambda^X -
\sin \lambda^Z \cos \lambda^Y \sin \lambda^X$ of the single-qubit $XYZ$ rotation product. -/
noncomputable def eulerVecY (lX lY lZ : ℝ) : ℝ :=
  Real.sin lY * Real.cos lZ * Real.cos lX - Real.sin lZ * Real.cos lY * Real.sin lX

/-- Definitional formula for `eulerVecY`. -/
lemma eulerVecY_def (lX lY lZ : ℝ) :
    eulerVecY lX lY lZ =
      Real.sin lY * Real.cos lZ * Real.cos lX - Real.sin lZ * Real.cos lY * Real.sin lX := rfl

/-- Unscaled Pauli-$Z$ component $\sin \lambda^Z \cos \lambda^Y \cos \lambda^X +
\sin \lambda^Y \cos \lambda^Z \sin \lambda^X$ of the single-qubit $XYZ$ rotation product. -/
noncomputable def eulerVecZ (lX lY lZ : ℝ) : ℝ :=
  Real.sin lZ * Real.cos lY * Real.cos lX + Real.sin lY * Real.cos lZ * Real.sin lX

/-- Definitional formula for `eulerVecZ`. -/
lemma eulerVecZ_def (lX lY lZ : ℝ) :
    eulerVecZ lX lY lZ =
      Real.sin lZ * Real.cos lY * Real.cos lX + Real.sin lY * Real.cos lZ * Real.sin lX := rfl

/-- Nonlinear parameter map sending Euler angles $\boldsymbol{\lambda} \in \mathbb{R}^{3M}$
to the equivalent single-spin control vector $\mathbf{a} \in \mathbb{R}^{3M}$. -/
noncomputable def eulerParam {M : ℕ} (lam : SpinVec M ℝ) : SpinVec M ℝ
  | .X => fun m ↦ eulerQ (lam .X m) (lam .Y m) (lam .Z m) *
      eulerVecX (lam .X m) (lam .Y m) (lam .Z m)
  | .Y => fun m ↦ eulerQ (lam .X m) (lam .Y m) (lam .Z m) *
      eulerVecY (lam .X m) (lam .Y m) (lam .Z m)
  | .Z => fun m ↦ eulerQ (lam .X m) (lam .Y m) (lam .Z m) *
      eulerVecZ (lam .X m) (lam .Y m) (lam .Z m)

@[simp] lemma eulerParam_X {M : ℕ} (lam : SpinVec M ℝ) (m : Fin M) :
    eulerParam lam .X m =
      eulerQ (lam .X m) (lam .Y m) (lam .Z m) * eulerVecX (lam .X m) (lam .Y m) (lam .Z m) :=
  rfl

@[simp] lemma eulerParam_Y {M : ℕ} (lam : SpinVec M ℝ) (m : Fin M) :
    eulerParam lam .Y m =
      eulerQ (lam .X m) (lam .Y m) (lam .Z m) * eulerVecY (lam .X m) (lam .Y m) (lam .Z m) :=
  rfl

@[simp] lemma eulerParam_Z {M : ℕ} (lam : SpinVec M ℝ) (m : Fin M) :
    eulerParam lam .Z m =
      eulerQ (lam .X m) (lam .Y m) (lam .Z m) * eulerVecZ (lam .X m) (lam .Y m) (lam .Z m) :=
  rfl

/-- Unit-sphere quaternion normalization for the single-qubit $XYZ$ product coefficients:
$w^2 + v_X^2 + v_Y^2 + v_Z^2 = 1$. -/
theorem eulerW_sq_add_eulerVec_sq (lX lY lZ : ℝ) :
    eulerW lX lY lZ ^ 2 + eulerVecX lX lY lZ ^ 2 +
      eulerVecY lX lY lZ ^ 2 + eulerVecZ lX lY lZ ^ 2 = 1 := by
  calc
    eulerW lX lY lZ ^ 2 + eulerVecX lX lY lZ ^ 2 +
        eulerVecY lX lY lZ ^ 2 + eulerVecZ lX lY lZ ^ 2 =
        (Real.sin lX ^ 2 + Real.cos lX ^ 2) * (Real.sin lY ^ 2 + Real.cos lY ^ 2) *
          (Real.sin lZ ^ 2 + Real.cos lZ ^ 2) := by
      simp only [eulerW, eulerVecX, eulerVecY, eulerVecZ]; ring
    _ = 1 := by simp [Real.sin_sq_add_cos_sq]

/-- Exact expansion of a single-qubit $XYZ$ Pauli exponential product in the basis
$\{I, X, Y, Z\}$. -/
theorem exp_pauliX_mul_exp_pauliY_mul_exp_pauliZ (lX lY lZ : ℝ) :
    NormedSpace.exp ((-Complex.I * (lX : ℂ)) • pauliMat .X) *
        NormedSpace.exp ((-Complex.I * (lY : ℂ)) • pauliMat .Y) *
        NormedSpace.exp ((-Complex.I * (lZ : ℂ)) • pauliMat .Z) =
      (eulerW lX lY lZ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Complex.I •
          ((eulerVecX lX lY lZ : ℂ) • pauliMat .X +
            (eulerVecY lX lY lZ : ℂ) • pauliMat .Y +
            (eulerVecZ lX lY lZ : ℂ) • pauliMat .Z) := by
  rw [exp_neg_I_smul_pauliMat, exp_neg_I_smul_pauliMat, exp_neg_I_smul_pauliMat]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [eulerW, eulerVecX, eulerVecY, eulerVecZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-! ### 4. Three-Layer Factorization, Surjectivity, and Inverse Layer -/

private lemma single_qubit_euler_forward (lX lY lZ : ℝ) (hne : eulerW lX lY lZ ≠ -1) :
    NormedSpace.exp ((-Complex.I) •
      (((eulerQ lX lY lZ * eulerVecX lX lY lZ : ℝ) : ℂ) • pauliMat .X +
        ((eulerQ lX lY lZ * eulerVecY lX lY lZ : ℝ) : ℂ) • pauliMat .Y +
        ((eulerQ lX lY lZ * eulerVecZ lX lY lZ : ℝ) : ℂ) • pauliMat .Z)) =
      NormedSpace.exp ((-Complex.I * (lX : ℂ)) • pauliMat .X) *
        NormedSpace.exp ((-Complex.I * (lY : ℂ)) • pauliMat .Y) *
        NormedSpace.exp ((-Complex.I * (lZ : ℂ)) • pauliMat .Z) := by
  set w := eulerW lX lY lZ
  set vX := eulerVecX lX lY lZ
  set vY := eulerVecY lX lY lZ
  set vZ := eulerVecZ lX lY lZ
  set q := eulerQ lX lY lZ
  have hnorm : w ^ 2 + vX ^ 2 + vY ^ 2 + vZ ^ 2 = 1 := eulerW_sq_add_eulerVec_sq lX lY lZ
  have hw_le : w ≤ 1 := by nlinarith [sq_nonneg w, sq_nonneg vX, sq_nonneg vY, sq_nonneg vZ]
  have hw_ge : -1 ≤ w := by nlinarith [sq_nonneg w, sq_nonneg vX, sq_nonneg vY, sq_nonneg vZ]
  have hw_gt : -1 < w := lt_of_le_of_ne hw_ge hne.symm
  rw [exp_neg_I_smul_pauliLinComb, exp_pauliX_mul_exp_pauliY_mul_exp_pauliZ]
  by_cases hw1 : w = 1
  · obtain ⟨hvX, hvY, hvZ⟩ :=
      eq_zero_of_sq_add_sq_add_sq_eq_zero (x := vX) (y := vY) (z := vZ) (by nlinarith)
    simp [w, vX, vY, vZ, hw1, hvX, hvY, hvZ]
  · have hw_lt : w < 1 := lt_of_le_of_ne hw_le hw1
    have h1w : 0 < 1 - w ^ 2 := by nlinarith
    have hsin_eq : Real.sin (Real.arccos w) = Real.sqrt (1 - w ^ 2) := Real.sin_arccos w
    have hsin_pos : 0 < Real.sin (Real.arccos w) := by rw [hsin_eq]; exact Real.sqrt_pos.mpr h1w
    have harccos_pos : 0 < Real.arccos w := Real.arccos_pos.mpr hw_lt
    have hq_eq : q = Real.arccos w / Real.sin (Real.arccos w) := rfl
    have hsum_sq : (q * vX) ^ 2 + (q * vY) ^ 2 + (q * vZ) ^ 2 = Real.arccos w ^ 2 := by
      have hv_sq : vX ^ 2 + vY ^ 2 + vZ ^ 2 = 1 - w ^ 2 := by linarith
      have hsin_sq : Real.sin (Real.arccos w) ^ 2 = 1 - w ^ 2 := by
        rw [hsin_eq, Real.sq_sqrt h1w.le]
      calc
        (q * vX) ^ 2 + (q * vY) ^ 2 + (q * vZ) ^ 2 = q ^ 2 * (vX ^ 2 + vY ^ 2 + vZ ^ 2) := by
          ring
        _ = (Real.arccos w / Real.sin (Real.arccos w)) ^ 2 * Real.sin (Real.arccos w) ^ 2 := by
          rw [hq_eq, hv_sq, hsin_sq]
        _ = Real.arccos w ^ 2 := by field_simp [hsin_pos.ne']
    have hr_eq : Real.sqrt ((q * vX) ^ 2 + (q * vY) ^ 2 + (q * vZ) ^ 2) = Real.arccos w := by
      rw [hsum_sq, Real.sqrt_sq harccos_pos.le]
    rw [hr_eq, Real.cos_arccos hw_ge hw_le]
    simp only [harccos_pos.ne', ↓reduceIte]
    have hcoeff : (Real.sin (Real.arccos w) / Real.arccos w) * q = 1 := by
      rw [hq_eq]; field_simp [harccos_pos.ne', hsin_pos.ne']
    rw [mul_I_smul_pauliLinComb]
    have hx : Real.sin (Real.arccos w) / Real.arccos w * (q * vX) = vX := by
      rw [← mul_assoc, hcoeff, one_mul]
    have hy : Real.sin (Real.arccos w) / Real.arccos w * (q * vY) = vY := by
      rw [← mul_assoc, hcoeff, one_mul]
    have hz : Real.sin (Real.arccos w) / Real.arccos w * (q * vZ) = vZ := by
      rw [← mul_assoc, hcoeff, one_mul]
    rw [hx, hy, hz]

/-- Forward three-layer Euler factorization of a many-body single-spin exponential: whenever
$\mathbf{a} = \mathrm{eulerParam}(\boldsymbol{\lambda})$ and every site avoids the antipodal
singularity $w(\boldsymbol{\lambda}_m) \neq -1$, the exponential $\exp(-i \mathbf{a}^\top
\boldsymbol{\sigma})$ factors exactly into three single-axis layers. -/
theorem single_spin_euler_factorization {M : ℕ} (a lam : SpinVec M ℝ) (hparam : a = eulerParam lam)
    (hne : ∀ m : Fin M, eulerW (lam .X m) (lam .Y m) (lam .Z m) ≠ -1) :
    NormedSpace.exp ((-Complex.I) • singleSpinTerm a) =
      NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .X (lam .X)) *
        NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .Y (lam .Y)) *
        NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .Z (lam .Z)) := by
  subst hparam
  rw [exp_singleSpinTerm_eq_tensorOp, exp_axisSingleSpinTerm_eq_tensorOp,
    exp_axisSingleSpinTerm_eq_tensorOp, exp_axisSingleSpinTerm_eq_tensorOp,
    tensorOp_mul, tensorOp_mul]
  congr 1; funext m
  exact single_qubit_euler_forward (lam .X m) (lam .Y m) (lam .Z m) (hne m)

private lemma exists_cos_sin_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  let z : ℂ := ⟨a, b⟩
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa [z, sq] using h
  have hnorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  refine ⟨z.arg, ?_, ?_⟩
  · have hc := Complex.norm_mul_cos_arg z; rw [hnorm, one_mul] at hc; exact hc
  · have hs := Complex.norm_mul_sin_arg z; rw [hnorm, one_mul] at hs; exact hs

private lemma exists_euler_x_angle {u v : ℂ} (hdet : u.re * u.im - v.re * v.im = 0) :
    ∃ lX : ℝ,
      Real.cos lX * u.im + Real.sin lX * v.re = 0 ∧
      Real.cos lX * v.im + Real.sin lX * u.re = 0 := by
  by_cases h1 : u.im ^ 2 + v.re ^ 2 = 0
  · have hu_im : u.im = 0 := by nlinarith [sq_nonneg u.im, sq_nonneg v.re]
    have hv_re : v.re = 0 := by nlinarith [sq_nonneg u.im, sq_nonneg v.re]
    by_cases h2 : v.im ^ 2 + u.re ^ 2 = 0
    · have hv_im : v.im = 0 := by nlinarith [sq_nonneg v.im, sq_nonneg u.re]
      have hu_re : u.re = 0 := by nlinarith [sq_nonneg v.im, sq_nonneg u.re]
      exact ⟨0, by simp [hu_im, hv_re], by simp [hv_im, hu_re]⟩
    · have hpos : 0 < v.im ^ 2 + u.re ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h2)
      set d := Real.sqrt (v.im ^ 2 + u.re ^ 2)
      have hd_pos : 0 < d := Real.sqrt_pos.mpr hpos
      have hsq : (u.re / d) ^ 2 + (-v.im / d) ^ 2 = 1 := by
        have hd_sq : d ^ 2 = v.im ^ 2 + u.re ^ 2 := Real.sq_sqrt hpos.le
        field_simp [hd_pos.ne']; linarith
      obtain ⟨lX, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hsq
      exact ⟨lX, by simp [hu_im, hv_re], by rw [hc, hs]; ring⟩
  · have hpos : 0 < u.im ^ 2 + v.re ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h1)
    set d := Real.sqrt (u.im ^ 2 + v.re ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hpos
    have hsq : (v.re / d) ^ 2 + (-u.im / d) ^ 2 = 1 := by
      have hd_sq : d ^ 2 = u.im ^ 2 + v.re ^ 2 := Real.sq_sqrt hpos.le
      field_simp [hd_pos.ne']; linarith
    obtain ⟨lX, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hsq
    refine ⟨lX, by rw [hc, hs]; ring, ?_⟩
    rw [hc, hs]
    calc
      v.re / d * v.im + -u.im / d * u.re = (v.re * v.im - u.re * u.im) / d := by ring
      _ = 0 := by rw [show v.re * v.im - u.re * u.im = 0 by linarith, zero_div]

private lemma exists_euler_of_su2_coords {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ∃ lX lY lZ : ℝ,
      (w : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          Complex.I • ((x : ℂ) • pauliMat .X + (y : ℂ) • pauliMat .Y + (z : ℂ) • pauliMat .Z) =
        NormedSpace.exp ((-Complex.I * (lX : ℂ)) • pauliMat .X) *
          NormedSpace.exp ((-Complex.I * (lY : ℂ)) • pauliMat .Y) *
          NormedSpace.exp ((-Complex.I * (lZ : ℂ)) • pauliMat .Z) := by
  let α : ℂ := ⟨w, -z⟩
  let β : ℂ := ⟨y, -x⟩
  let ζ : ℂ := α ^ 2 - β ^ 2
  let lZ : ℝ := -ζ.arg / 2
  let eZ : ℂ := Complex.exp (Complex.I * (lZ : ℂ))
  let u : ℂ := eZ * α
  let v : ℂ := eZ * β
  have hdet : u.re * u.im - v.re * v.im = 0 := by
    have he2 : eZ ^ 2 * ζ = (‖ζ‖ : ℂ) := by
      have hexp : eZ ^ 2 = Complex.exp (-(ζ.arg * Complex.I)) := by
        simp only [eZ, lZ, sq, ← Complex.exp_add]; congr 1; push_cast; ring
      calc
        eZ ^ 2 * ζ = Complex.exp (-(ζ.arg * Complex.I)) *
            (↑‖ζ‖ * Complex.exp (ζ.arg * Complex.I)) := by
          rw [hexp, Complex.norm_mul_exp_arg_mul_I]
        _ = ↑‖ζ‖ * (Complex.exp (-(ζ.arg * Complex.I)) * Complex.exp (ζ.arg * Complex.I)) := by
          ring
        _ = ↑‖ζ‖ * 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        _ = ↑‖ζ‖ := mul_one _
    have huv : u ^ 2 - v ^ 2 = eZ ^ 2 * ζ := by simp only [u, v, ζ]; ring
    have him : (u ^ 2 - v ^ 2).im = 0 := by rw [huv, he2, Complex.ofReal_im]
    simp only [sq, Complex.sub_im, Complex.mul_im] at him; linarith
  have huv_norm : u.re ^ 2 + u.im ^ 2 + v.re ^ 2 + v.im ^ 2 = 1 := by
    have heZ_norm : Complex.normSq eZ = 1 := by
      rw [show eZ = Complex.exp ((lZ : ℂ) * Complex.I) by simp only [eZ, mul_comm],
        Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hns : Complex.normSq u + Complex.normSq v = 1 := by
      simp only [u, v, map_mul, heZ_norm, one_mul, Complex.normSq_apply, α, β]; nlinarith
    simp only [Complex.normSq_apply] at hns; linarith
  obtain ⟨lX, hp_im, hq_im⟩ := exists_euler_x_angle hdet
  let pRe : ℝ := Real.cos lX * u.re - Real.sin lX * v.im
  let qRe : ℝ := Real.cos lX * v.re - Real.sin lX * u.im
  have hpq_sq : pRe ^ 2 + qRe ^ 2 = 1 := by
    have hsum : pRe ^ 2 + (Real.cos lX * u.im + Real.sin lX * v.re) ^ 2 +
        qRe ^ 2 + (Real.cos lX * v.im + Real.sin lX * u.re) ^ 2 =
        (Real.sin lX ^ 2 + Real.cos lX ^ 2) *
          (u.re ^ 2 + u.im ^ 2 + v.re ^ 2 + v.im ^ 2) := by
      simp only [pRe, qRe]; ring
    rw [hp_im, hq_im, Real.sin_sq_add_cos_sq lX, huv_norm] at hsum; linarith
  obtain ⟨lY, hcY, hsY⟩ := exists_cos_sin_of_sq_add_sq_eq_one hpq_sq
  refine ⟨lX, lY, lZ, ?_⟩
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    (w : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      Complex.I • ((x : ℂ) • pauliMat .X + (y : ℂ) • pauliMat .Y + (z : ℂ) • pauliMat .Z)
  have hmid :
      NormedSpace.exp ((-Complex.I * ((-lX : ℝ) : ℂ)) • pauliMat .X) * U *
        NormedSpace.exp ((-Complex.I * ((-lZ : ℝ) : ℂ)) • pauliMat .Z) =
        NormedSpace.exp ((-Complex.I * (lY : ℂ)) • pauliMat .Y) := by
    rw [exp_neg_I_smul_pauliMat, exp_neg_I_smul_pauliMat, exp_neg_I_smul_pauliMat,
      Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg, hcY, hsY]
    have heZ_re : eZ.re = Real.cos lZ := by
      rw [show eZ = Complex.exp ((lZ : ℂ) * Complex.I) by simp only [eZ, mul_comm],
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have heZ_im : eZ.im = Real.sin lZ := by
      rw [show eZ = Complex.exp ((lZ : ℂ) * Complex.I) by simp only [eZ, mul_comm],
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have hu_re : u.re = Real.cos lZ * w + Real.sin lZ * z := by simp [u, α, heZ_re, heZ_im]
    have hu_im : u.im = Real.sin lZ * w - Real.cos lZ * z := by
      simp [u, α, heZ_re, heZ_im]; ring
    have hv_re : v.re = Real.cos lZ * y + Real.sin lZ * x := by simp [v, β, heZ_re, heZ_im]
    have hv_im : v.im = Real.sin lZ * y - Real.cos lZ * x := by
      simp [v, β, heZ_re, heZ_im]; ring
    rw [hu_im, hv_re] at hp_im
    rw [hv_im, hu_re] at hq_im
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [U, pRe, qRe, hu_re, hu_im, hv_re, hv_im, Matrix.mul_apply, Fin.sum_univ_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
    · ring
    · linear_combination hp_im
    · ring
    · linear_combination hq_im
    · ring
    · linear_combination hq_im
    · ring
    · linear_combination -hp_im
  have hcancel : ∀ (θ : ℝ) (P : PauliAxis),
      NormedSpace.exp ((-Complex.I * (θ : ℂ)) • pauliMat P) *
        NormedSpace.exp ((-Complex.I * ((-θ : ℝ) : ℂ)) • pauliMat P) = 1 := fun θ P ↦ by
    rw [← Matrix.exp_add_of_commute _ _
      (((Commute.refl (pauliMat P)).smul_left _).smul_right _), ← add_smul]
    have h0 : -Complex.I * (θ : ℂ) + -Complex.I * ((-θ : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, zero_smul, NormedSpace.exp_zero]
  have hcancelZ :
      NormedSpace.exp ((-Complex.I * ((-lZ : ℝ) : ℂ)) • pauliMat .Z) *
        NormedSpace.exp ((-Complex.I * (lZ : ℂ)) • pauliMat .Z) = 1 := by
    simpa [neg_neg] using hcancel (-lZ) .Z
  calc
    U = 1 * U * 1 := by simp
    _ = (NormedSpace.exp ((-Complex.I * (lX : ℂ)) • pauliMat .X) *
          NormedSpace.exp ((-Complex.I * ((-lX : ℝ) : ℂ)) • pauliMat .X)) * U *
        (NormedSpace.exp ((-Complex.I * ((-lZ : ℝ) : ℂ)) • pauliMat .Z) *
          NormedSpace.exp ((-Complex.I * (lZ : ℂ)) • pauliMat .Z)) := by
      rw [hcancel lX .X, hcancelZ]
    _ = NormedSpace.exp ((-Complex.I * (lX : ℂ)) • pauliMat .X) *
        (NormedSpace.exp ((-Complex.I * ((-lX : ℝ) : ℂ)) • pauliMat .X) * U *
          NormedSpace.exp ((-Complex.I * ((-lZ : ℝ) : ℂ)) • pauliMat .Z)) *
        NormedSpace.exp ((-Complex.I * (lZ : ℂ)) • pauliMat .Z) := by
      simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp ((-Complex.I * (lX : ℂ)) • pauliMat .X) *
        NormedSpace.exp ((-Complex.I * (lY : ℂ)) • pauliMat .Y) *
        NormedSpace.exp ((-Complex.I * (lZ : ℂ)) • pauliMat .Z) := by
      rw [hmid]

/-- Universal single-qubit $XYZ$ Euler decomposition: every single-qubit Pauli exponential
$\exp(-i(a_X X + a_Y Y + a_Z Z)) \in \mathrm{SU}(2)$ admits real Euler angles
$(\lambda^X, \lambda^Y, \lambda^Z)$ with
$\exp(-i(a_X X + a_Y Y + a_Z Z)) = \exp(-i\lambda^X X)\exp(-i\lambda^Y Y)\exp(-i\lambda^Z Z)$. -/
theorem exists_euler_angles_single_qubit (aX aY aZ : ℝ) :
    ∃ lX lY lZ : ℝ,
      NormedSpace.exp ((-Complex.I) •
          ((aX : ℂ) • pauliMat .X + (aY : ℂ) • pauliMat .Y + (aZ : ℂ) • pauliMat .Z)) =
        NormedSpace.exp ((-Complex.I * (lX : ℂ)) • pauliMat .X) *
          NormedSpace.exp ((-Complex.I * (lY : ℂ)) • pauliMat .Y) *
          NormedSpace.exp ((-Complex.I * (lZ : ℂ)) • pauliMat .Z) := by
  set r : ℝ := Real.sqrt (aX ^ 2 + aY ^ 2 + aZ ^ 2)
  set s : ℝ := if r = 0 then 1 else Real.sin r / r
  have hsq : Real.cos r ^ 2 + (s * aX) ^ 2 + (s * aY) ^ 2 + (s * aZ) ^ 2 = 1 := by
    have hr_sq : r ^ 2 = aX ^ 2 + aY ^ 2 + aZ ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hr0 : r = 0
    · obtain ⟨haX, haY, haZ⟩ := eq_zero_of_sq_add_sq_add_sq_eq_zero (by rw [← hr_sq, hr0]; norm_num)
      simp [hr0, haX, haY, haZ]
    · have hs : s = Real.sin r / r := by simp [s, hr0]
      have hpart : (s * aX) ^ 2 + (s * aY) ^ 2 + (s * aZ) ^ 2 = Real.sin r ^ 2 := by
        calc
          (s * aX) ^ 2 + (s * aY) ^ 2 + (s * aZ) ^ 2 = s ^ 2 * (aX ^ 2 + aY ^ 2 + aZ ^ 2) := by
            ring
          _ = (Real.sin r / r) ^ 2 * r ^ 2 := by rw [hs, hr_sq]
          _ = Real.sin r ^ 2 := by field_simp [hr0]
      linarith [Real.sin_sq_add_cos_sq r]
  obtain ⟨lX, lY, lZ, hmat⟩ := exists_euler_of_su2_coords hsq
  refine ⟨lX, lY, lZ, ?_⟩
  rw [exp_neg_I_smul_pauliLinComb]
  simpa only [r, s, mul_I_smul_pauliLinComb] using hmat

/-- Universal multi-qubit three-layer Euler factorization: every many-body single-spin exponential
$\exp(-i \mathbf{a}^\top \boldsymbol{\sigma})$ decomposes exactly into three single-axis layers. -/
theorem exists_single_spin_euler_factorization {M : ℕ} (a : SpinVec M ℝ) :
    ∃ lam : SpinVec M ℝ,
      NormedSpace.exp ((-Complex.I) • singleSpinTerm a) =
        NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .X (lam .X)) *
          NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .Y (lam .Y)) *
          NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .Z (lam .Z)) := by
  choose lX lY lZ hsite using fun m : Fin M ↦
    exists_euler_angles_single_qubit (a .X m) (a .Y m) (a .Z m)
  refine ⟨fun α m ↦ match α with | .X => lX m | .Y => lY m | .Z => lZ m, ?_⟩
  rw [exp_singleSpinTerm_eq_tensorOp, exp_axisSingleSpinTerm_eq_tensorOp,
    exp_axisSingleSpinTerm_eq_tensorOp, exp_axisSingleSpinTerm_eq_tensorOp,
    tensorOp_mul, tensorOp_mul]
  congr 1; funext m
  exact hsite m

private lemma pauli_basis_eq_of_mat_eq {w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℝ}
    (h : (w₁ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Complex.I • ((x₁ : ℂ) • pauliMat .X + (y₁ : ℂ) • pauliMat .Y + (z₁ : ℂ) • pauliMat .Z) =
      (w₂ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Complex.I • ((x₂ : ℂ) • pauliMat .X + (y₂ : ℂ) • pauliMat .Y + (z₂ : ℂ) • pauliMat .Z)) :
    w₁ = w₂ ∧ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have hw : w₁ = w₂ := by simpa using congrArg Complex.re h00
  have hz : -z₁ = -z₂ := by simpa using congrArg Complex.im h00
  have hy : -y₁ = -y₂ := by simpa using congrArg Complex.re h01
  have hx : -x₁ = -x₂ := by simpa using congrArg Complex.im h01
  exact ⟨hw, by linarith, by linarith, by linarith⟩

/-- Sharp parameter inversion and factorization on the non-antipodal domain: whenever every site
satisfies $\|\mathbf{a}_m\|_2 < \pi$, there exists $\boldsymbol{\lambda} \in \mathbb{R}^{3M}$
satisfying the nonlinear parameter map $\mathbf{a} = \mathrm{eulerParam}(\boldsymbol{\lambda})$,
the non-antipodal condition $-1 < w(\boldsymbol{\lambda}_m)$, and the exact three-layer
exponential factorization. -/
theorem exists_single_spin_euler_params {M : ℕ} (a : SpinVec M ℝ)
    (ha : ∀ m : Fin M, siteNorm a m < Real.pi) :
    ∃ lam : SpinVec M ℝ,
      a = eulerParam lam ∧
        (∀ m : Fin M, -1 < eulerW (lam .X m) (lam .Y m) (lam .Z m)) ∧
        NormedSpace.exp ((-Complex.I) • singleSpinTerm a) =
          NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .X (lam .X)) *
            NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .Y (lam .Y)) *
            NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .Z (lam .Z)) := by
  have hsite : ∀ m : Fin M, ∃ lX lY lZ : ℝ,
      a .X m = eulerQ lX lY lZ * eulerVecX lX lY lZ ∧
      a .Y m = eulerQ lX lY lZ * eulerVecY lX lY lZ ∧
      a .Z m = eulerQ lX lY lZ * eulerVecZ lX lY lZ ∧
      -1 < eulerW lX lY lZ := by
    intro m
    obtain ⟨lX, lY, lZ, hfac⟩ := exists_euler_angles_single_qubit (a .X m) (a .Y m) (a .Z m)
    refine ⟨lX, lY, lZ, ?_⟩
    set r := Real.sqrt (a .X m ^ 2 + a .Y m ^ 2 + a .Z m ^ 2)
    set s : ℝ := if r = 0 then 1 else Real.sin r / r
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_lt : r < Real.pi := ha m
    rw [exp_neg_I_smul_pauliLinComb, exp_pauliX_mul_exp_pauliY_mul_exp_pauliZ] at hfac
    have hmat :
        (Real.cos r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            Complex.I •
              (((s * a .X m : ℝ) : ℂ) • pauliMat .X + ((s * a .Y m : ℝ) : ℂ) • pauliMat .Y +
                ((s * a .Z m : ℝ) : ℂ) • pauliMat .Z) =
          (eulerW lX lY lZ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            Complex.I •
              ((eulerVecX lX lY lZ : ℂ) • pauliMat .X +
                (eulerVecY lX lY lZ : ℂ) • pauliMat .Y +
                (eulerVecZ lX lY lZ : ℂ) • pauliMat .Z) := by
      simpa only [r, s, mul_I_smul_pauliLinComb] using hfac
    obtain ⟨hw, hvX, hvY, hvZ⟩ := pauli_basis_eq_of_mat_eq hmat
    have hw_gt : -1 < eulerW lX lY lZ := by
      rw [← hw]
      have hcos_lt : Real.cos Real.pi < Real.cos r :=
        Real.strictAntiOn_cos ⟨hr_nonneg, hr_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hr_lt
      simpa only [Real.cos_pi] using hcos_lt
    by_cases hr0 : r = 0
    · have hsum0 : a .X m ^ 2 + a .Y m ^ 2 + a .Z m ^ 2 = 0 := by
        have hsq : r ^ 2 = a .X m ^ 2 + a .Y m ^ 2 + a .Z m ^ 2 := Real.sq_sqrt (by positivity)
        rw [hr0] at hsq; linarith
      obtain ⟨haX, haY, haZ⟩ := eq_zero_of_sq_add_sq_add_sq_eq_zero hsum0
      rw [haX, mul_zero] at hvX; rw [haY, mul_zero] at hvY; rw [haZ, mul_zero] at hvZ
      exact ⟨by rw [haX, ← hvX, mul_zero], by rw [haY, ← hvY, mul_zero],
        by rw [haZ, ← hvZ, mul_zero], hw_gt⟩
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr_pos hr_lt
      have harccos : Real.arccos (eulerW lX lY lZ) = r := by
        rw [← hw, Real.arccos_cos hr_nonneg hr_lt.le]
      have hq : eulerQ lX lY lZ = r / Real.sin r := by simp only [eulerQ, eulerP, harccos]
      have hs : s = Real.sin r / r := by simp [s, hr0]
      refine ⟨?_, ?_, ?_, hw_gt⟩
      · rw [hq, ← hvX, hs]; field_simp [hr_pos.ne', hsin_pos.ne']
      · rw [hq, ← hvY, hs]; field_simp [hr_pos.ne', hsin_pos.ne']
      · rw [hq, ← hvZ, hs]; field_simp [hr_pos.ne', hsin_pos.ne']
  choose lX lY lZ hX hY hZ hw_gt using hsite
  let lam : SpinVec M ℝ := fun α m ↦ match α with | .X => lX m | .Y => lY m | .Z => lZ m
  have hparam : a = eulerParam lam := by
    funext α m; cases α
    · exact hX m
    · exact hY m
    · exact hZ m
  refine ⟨lam, hparam, hw_gt, ?_⟩
  exact single_spin_euler_factorization a lam hparam fun m ↦ (hw_gt m).ne'

/-- Reversed-order inverse layer identity: negating the exponent of a factored single-spin
exponential reverses the order of the three single-axis layers and negates each layer exponent. -/
theorem exp_neg_singleSpinTerm_euler {M : ℕ} (a lam : SpinVec M ℝ)
    (hfac : NormedSpace.exp ((-Complex.I) • singleSpinTerm a) =
      NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .X (lam .X)) *
        NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .Y (lam .Y)) *
        NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .Z (lam .Z))) :
    NormedSpace.exp (-((-Complex.I) • singleSpinTerm a)) =
      NormedSpace.exp (-((-Complex.I) • axisSingleSpinTerm .Z (lam .Z))) *
        NormedSpace.exp (-((-Complex.I) • axisSingleSpinTerm .Y (lam .Y))) *
        NormedSpace.exp (-((-Complex.I) • axisSingleSpinTerm .X (lam .X))) := by
  have hmul_neg : ∀ A : QubitMat M, NormedSpace.exp A * NormedSpace.exp (-A) = 1 := fun A ↦ by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hneg_mul : ∀ A : QubitMat M, NormedSpace.exp (-A) * NormedSpace.exp A = 1 := fun A ↦ by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  set E := (-Complex.I) • singleSpinTerm a
  set EX := (-Complex.I) • axisSingleSpinTerm .X (lam .X)
  set EY := (-Complex.I) • axisSingleSpinTerm .Y (lam .Y)
  set EZ := (-Complex.I) • axisSingleSpinTerm .Z (lam .Z)
  calc
    NormedSpace.exp (-E) = NormedSpace.exp (-E) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (-E) * (NormedSpace.exp EX * (NormedSpace.exp EY *
          (NormedSpace.exp EZ * NormedSpace.exp (-EZ)) * NormedSpace.exp (-EY)) *
          NormedSpace.exp (-EX)) := by
      rw [hmul_neg EZ, mul_one (NormedSpace.exp EY), hmul_neg EY,
        mul_one (NormedSpace.exp EX), hmul_neg EX]
    _ = (NormedSpace.exp (-E) * (NormedSpace.exp EX * NormedSpace.exp EY * NormedSpace.exp EZ)) *
          (NormedSpace.exp (-EZ) * NormedSpace.exp (-EY) * NormedSpace.exp (-EX)) := by
      simp only [mul_assoc]
    _ = (NormedSpace.exp (-E) * NormedSpace.exp E) *
          (NormedSpace.exp (-EZ) * NormedSpace.exp (-EY) * NormedSpace.exp (-EX)) := by
      rw [← hfac]
    _ = NormedSpace.exp (-EZ) * NormedSpace.exp (-EY) * NormedSpace.exp (-EX) := by
      rw [hneg_mul E, one_mul]

end Papers.arxiv_2312_08310
