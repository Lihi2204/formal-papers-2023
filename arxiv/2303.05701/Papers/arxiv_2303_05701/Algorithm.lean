module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay
   Mishra, Mojtaba Soltanalian, "Quantized Phase-Shift Design of Active IRS for Integrated
   Sensing and Communications", arXiv:2303.05701 (v1), https://arxiv.org/abs/2303.05701, DOI:
   https://doi.org/10.1109/ICASSPW59220.2023.10193039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05701.Marli
public import Papers.arxiv_2303_05701.ProblemFormulation

import Mathlib.Analysis.Matrix.Order

/-!
# Section 4: Bi-Quadratic Splitting and Power-Iteration ISAC Algorithm

This module formalizes Section 4 ("Proposed Algorithm") of Esmaeilbeig, Eamaz, Mishra, and
Soltanalian, *Quantized Phase-Shift Design of Active IRS for Integrated Sensing and
Communications* (`arXiv:2303.05701v1`).

## Main declarations

- `barBarVec`, `prefixSelectMat2`, `prefixSelectMat1`: double-augmented vector
  `[vᵀ, 1, 1]ᵀ` (`ICASSP_2023.tex:373,406`) and coordinate selection matrices
  `\bar{I} = [I_L | 0_{L × 2}]` and `\tilde{I} = [I_{KN} | 0_{KN × 1}]`.
- `regLagrangianB_obj`, `calE`, `calEExact`, `checkCalE`, `powerIterStepB`: bi-quadratic IRS gain
  subproblems `\mathcal{P}_2^{(3)}`–`\mathcal{P}_2^{(5)}` and power iteration `\eqref{St20}`.
- `regLagrangianU_obj`, `calKPre`, `calK`, `calKExact`, `powerIterStepU`,
  `powerIterStepUQuantized`: bi-quadratic IRS phase subproblem `\mathcal{P}_2^{(6)}`
  (`\eqref{St22}`) and MaRLI update `\eqref{St23}`.
- `regLagrangianP_obj`, `calBPre`, `calB`, `powerIterStepP`, `isacStoppingMet`: bi-quadratic
  precoder subproblem `\mathcal{P}_3^{(3)}` (`\eqref{St25}`), power iteration `\eqref{St26}`,
  and outer stopping criterion `|SNR_T^{(t)} - SNR_T^{(t-1)}| ≤ ε`.

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2303.05701v1`):
  - Section 4 (`ICASSP_2023.tex:336-458`), Eqs. (21)–(28) and the precoder power-iteration
    update (`ICASSP_2023.tex:440`).
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2303_05701

/-! ### 1. Double-Augmented Vectors and Prefix Selection Matrices -/

/-- Double-augmented vector `barBarVec v = [barVec vᵀ, 1]ᵀ = [vᵀ, 1, 1]ᵀ` on
`(ι ⊕ Unit) ⊕ Unit`. -/
def barBarVec {ι : Type*} (v : ι → ℂ) : (ι ⊕ Unit) ⊕ Unit → ℂ :=
  Sum.elim (barVec v) (fun _ ↦ 1)

theorem barBarVec_def {ι : Type*} (v : ι → ℂ) :
    barBarVec v = Sum.elim (barVec v) (fun _ ↦ 1) := by
  rfl

@[simp]
theorem barBarVec_inl {ι : Type*} (v : ι → ℂ) (x : ι ⊕ Unit) :
    barBarVec v (Sum.inl x) = barVec v x := by
  rfl

@[simp]
theorem barBarVec_inr {ι : Type*} (v : ι → ℂ) (u : Unit) :
    barBarVec v (Sum.inr u) = 1 := by
  rfl

/-- Euclidean norm squared of `barVec v` equals `‖v‖_2^2 + 1`. -/
theorem euclidNormSq_barVec {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖WithLp.toLp 2 (barVec v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 + 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq]
  have h1 : (∑ x : ι, ‖(WithLp.toLp 2 (barVec v)) (Sum.inl x)‖ ^ 2) =
      ∑ x : ι, ‖(WithLp.toLp 2 v) x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [barVec_inl]
  have h2 : (∑ x : Unit, ‖(WithLp.toLp 2 (barVec v)) (Sum.inr x)‖ ^ 2) = 1 := by
    simp [barVec_inr]
  rw [h1, h2]

/-- Euclidean norm squared of `barBarVec v` equals `‖v‖_2^2 + 2`. -/
theorem euclidNormSq_barBarVec {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖WithLp.toLp 2 (barBarVec v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 + 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have h1 : (∑ x : ι ⊕ Unit, ‖(WithLp.toLp 2 (barBarVec v)) (Sum.inl x)‖ ^ 2) =
      ‖WithLp.toLp 2 (barVec v)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have h2 : (∑ x : Unit, ‖(WithLp.toLp 2 (barBarVec v)) (Sum.inr x)‖ ^ 2) = 1 := by
    simp [barBarVec_inr]
  rw [h1, h2, euclidNormSq_barVec]
  ring

/-- Prefix selector matrix `\bar{I} = [I_L | 0_{L × 2}] : Matrix ι ((ι ⊕ Unit) ⊕ Unit) ℂ`. -/
def prefixSelectMat2 (ι : Type*) [DecidableEq ι] : Matrix ι ((ι ⊕ Unit) ⊕ Unit) ℂ :=
  Matrix.of fun i x ↦ Sum.elim (Sum.elim (fun j ↦ if i = j then 1 else 0) (fun _ ↦ 0))
    (fun _ ↦ 0) x

theorem prefixSelectMat2_def (ι : Type*) [DecidableEq ι] :
    prefixSelectMat2 ι = Matrix.of fun i x ↦
      Sum.elim (Sum.elim (fun j ↦ if i = j then 1 else 0) (fun _ ↦ 0)) (fun _ ↦ 0) x := by
  rfl

/-- Multiplying by `prefixSelectMat2 ι` extracts the first `ι` coordinates. -/
@[simp]
theorem prefixSelectMat2_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι ⊕ Unit) ⊕ Unit → ℂ) (l : ι) :
    (prefixSelectMat2 ι *ᵥ w) l = w (Sum.inl (Sum.inl l)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, prefixSelectMat2_def]
  simp only [Matrix.of_apply, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
    Sum.elim_inl]
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ hjl
    simp [Ne.symm hjl]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- Prefix selector matrix `\tilde{I} = [I_α | 0_{α × 1}] : Matrix α (α ⊕ Unit) ℂ`. -/
def prefixSelectMat1 (α : Type*) [DecidableEq α] : Matrix α (α ⊕ Unit) ℂ :=
  Matrix.of fun i x ↦ Sum.elim (fun j ↦ if i = j then 1 else 0) (fun _ ↦ 0) x

theorem prefixSelectMat1_def (α : Type*) [DecidableEq α] :
    prefixSelectMat1 α = Matrix.of fun i x ↦
      Sum.elim (fun j ↦ if i = j then 1 else 0) (fun _ ↦ 0) x := by
  rfl

/-- Multiplying by `prefixSelectMat1 α` extracts the first `α` coordinates. -/
@[simp]
theorem prefixSelectMat1_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (w : α ⊕ Unit → ℂ) (i : α) :
    (prefixSelectMat1 α *ᵥ w) i = w (Sum.inl i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, prefixSelectMat1_def]
  simp only [Matrix.of_apply, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
    Sum.elim_inl]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### Private Block-Quadratic and Scaling-Norm Helpers -/

private lemma fromBlocks_sumElim_isHermitian {α : Type*} {A : Matrix α α ℂ}
    (hA : A.IsHermitian) (c d : ℝ) (x : α → ℂ) :
    (Matrix.fromBlocks A (Matrix.replicateCol Unit ((c : ℂ) • x))
      (Matrix.replicateRow Unit ((c : ℂ) • star x))
      (Matrix.of fun _ _ : Unit ↦ (d : ℂ))).IsHermitian := by
  ext i j
  rcases i with i₁ | _ <;> rcases j with j₁ | _
  · simp [hA.apply]
  · simp [Complex.conj_ofReal]
  · simp [Complex.conj_ofReal]
  · simp [Complex.conj_ofReal]

private lemma fromBlocks_sumElim_quadForm {α : Type*} [Fintype α]
    (A : Matrix α α ℂ) (c d : ℝ) (x y : α → ℂ) :
    (star (Sum.elim y (fun _ : Unit ↦ (1 : ℂ))) ⬝ᵥ
      (Matrix.fromBlocks A (Matrix.replicateCol Unit ((c : ℂ) • x))
        (Matrix.replicateRow Unit ((c : ℂ) • star x))
        (Matrix.of fun _ _ : Unit ↦ (d : ℂ)) *ᵥ
          Sum.elim y (fun _ : Unit ↦ (1 : ℂ)))).re =
      (star y ⬝ᵥ (A *ᵥ y)).re + c * (star y ⬝ᵥ x + star x ⬝ᵥ y).re + d := by
  have hblk : star (Sum.elim y (fun _ : Unit ↦ (1 : ℂ))) ⬝ᵥ
      (Matrix.fromBlocks A (Matrix.replicateCol Unit ((c : ℂ) • x))
        (Matrix.replicateRow Unit ((c : ℂ) • star x))
        (Matrix.of fun _ _ : Unit ↦ (d : ℂ)) *ᵥ
          Sum.elim y (fun _ : Unit ↦ (1 : ℂ))) =
      star y ⬝ᵥ (A *ᵥ y) + (c : ℂ) * (star y ⬝ᵥ x + star x ⬝ᵥ y) + (d : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      Pi.star_apply, Sum.elim_inl, Sum.elim_inr, star_one, one_mul, mul_one,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, mul_add]
    have h1 : (∑ x_1 : α, star (y x_1) * ((c : ℂ) * x x_1)) =
        (c : ℂ) * (∑ x_1 : α, star (y x_1) * x x_1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have h2 : (∑ x_1 : α, (c : ℂ) * star (x x_1) * y x_1) =
        (c : ℂ) * (∑ x_1 : α, star (x x_1) * y x_1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, h2]
    ring
  rw [hblk]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

private lemma euclidNormSq_eq_re_dotProduct {α : Type*} [Fintype α] (v : α → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]

private lemma euclidNormSq_sub_eq {α : Type*} [Fintype α] (x y : α → ℂ) :
    ‖WithLp.toLp 2 (x - y)‖ ^ 2 =
      ‖WithLp.toLp 2 x‖ ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 - (star y ⬝ᵥ x + star x ⬝ᵥ y).re := by
  rw [euclidNormSq_eq_re_dotProduct, euclidNormSq_eq_re_dotProduct, euclidNormSq_eq_re_dotProduct]
  have hexp : star (x - y) ⬝ᵥ (x - y) =
      star x ⬝ᵥ x + star y ⬝ᵥ y - (star y ⬝ᵥ x + star x ⬝ᵥ y) := by
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, star_sub, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    ring
  rw [hexp, Complex.sub_re, Complex.add_re]

private lemma diagonalLoad_fromBlocks_eq {α : Type*} [DecidableEq α]
    (lam : ℝ) (A : Matrix α α ℂ) (c d : ℝ) (x : α → ℂ) :
    (lam : ℂ) • (1 : Matrix (α ⊕ Unit) (α ⊕ Unit) ℂ) -
      Matrix.fromBlocks A (Matrix.replicateCol Unit ((c : ℂ) • x))
        (Matrix.replicateRow Unit ((c : ℂ) • star x))
        (Matrix.of fun _ _ : Unit ↦ (d : ℂ)) =
      Matrix.fromBlocks ((lam : ℂ) • (1 : Matrix α α ℂ) - A)
        (Matrix.replicateCol Unit (((-c : ℝ) : ℂ) • x))
        (Matrix.replicateRow Unit (((-c : ℝ) : ℂ) • star x))
        (Matrix.of fun _ _ : Unit ↦ ((lam - d : ℝ) : ℂ)) := by
  ext i j
  rcases i with i₁ | _ <;> rcases j with j₁ | _
  · by_cases hij : i₁ = j₁ <;> simp [hij]
  · simp
  · simp
  · simp

private lemma norm_sq_scale_vec {β : Type*} [Fintype β] {P nrm : ℝ} (hP : 0 ≤ P)
    (y : β → ℂ) :
    ‖WithLp.toLp 2 ((Real.sqrt P : ℂ) • ((nrm⁻¹ : ℝ) : ℂ) • y)‖ ^ 2 =
      P * (nrm⁻¹) ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 := by
  have h1 : WithLp.toLp 2 ((Real.sqrt P : ℂ) • ((nrm⁻¹ : ℝ) : ℂ) • y) =
      ((Real.sqrt P * nrm⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 y := by
    ext i
    simp [mul_assoc]
  rw [h1, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt hP]

/-! ### 2. Bi-Quadratic IRS Gain Subproblems `\mathcal{P}_2^{(3)}`–`\mathcal{P}_2^{(5)}` -/

/-- Regularized Lagrangian objective for IRS gain splitting `\mathcal{P}_2^{(4)}` (`\eqref{St17}`):
`Re(barVec b_jᴴ (λ' I - \check{Ω}^{(1)}(b_i, u)) barVec b_j) + τ ‖barVec b_i - barVec b_j‖_2^2`. -/
def regLagrangianB_obj {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq lam' tau : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (u bi bj : ι → ℂ) : ℝ :=
  (star (barVec bj) ⬝ᵥ
    (((lam' : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
      checkOmega1 β σrSq σcSq αT a F H G P bi u) *ᵥ barVec bj)).re +
    tau * ‖WithLp.toLp 2 (barVec bi - barVec bj)‖ ^ 2

theorem regLagrangianB_obj_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq lam' tau : ℝ) (αT : ℂ)
    (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (u bi bj : ι → ℂ) :
    regLagrangianB_obj β σrSq σcSq lam' tau αT a F H G P u bi bj =
      (star (barVec bj) ⬝ᵥ
        (((lam' : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
          checkOmega1 β σrSq σcSq αT a F H G P bi u) *ᵥ barVec bj)).re +
        tau * ‖WithLp.toLp 2 (barVec bi - barVec bj)‖ ^ 2 := by
  rfl

/-- Paper's literal block matrix `\mathcal{E}(b_i)` (`\eqref{St18}`, `(2,2)` entry
`2 τ P_{IRS}`). -/
def calE {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq lam' tau PIRS : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (u bi : ι → ℂ) : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ :=
  Matrix.fromBlocks
    ((lam' : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
      checkOmega1 β σrSq σcSq αT a F H G P bi u)
    (Matrix.replicateCol Unit (((-tau : ℝ) : ℂ) • barVec bi))
    (Matrix.replicateRow Unit (((-tau : ℝ) : ℂ) • star (barVec bi)))
    (Matrix.of fun _ _ ↦ ((2 * tau * PIRS : ℝ) : ℂ))

theorem calE_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq lam' tau PIRS : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (u bi : ι → ℂ) :
    calE β σrSq σcSq lam' tau PIRS αT a F H G P u bi =
      Matrix.fromBlocks
        ((lam' : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
          checkOmega1 β σrSq σcSq αT a F H G P bi u)
        (Matrix.replicateCol Unit (((-tau : ℝ) : ℂ) • barVec bi))
        (Matrix.replicateRow Unit (((-tau : ℝ) : ℂ) • star (barVec bi)))
        (Matrix.of fun _ _ ↦ ((2 * tau * PIRS : ℝ) : ℂ)) := by
  rfl

/-- Exact block matrix `\mathcal{E}_{\mathrm{exact}}(b_i)` with `(2,2)` entry `2 τ (P_{IRS} + 1)`,
matching `‖barVec b_i‖_2^2 = P_{IRS} + 1` in `\eqref{St17}`. -/
def calEExact {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq lam' tau PIRS : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (u bi : ι → ℂ) : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ :=
  Matrix.fromBlocks
    ((lam' : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
      checkOmega1 β σrSq σcSq αT a F H G P bi u)
    (Matrix.replicateCol Unit (((-tau : ℝ) : ℂ) • barVec bi))
    (Matrix.replicateRow Unit (((-tau : ℝ) : ℂ) • star (barVec bi)))
    (Matrix.of fun _ _ ↦ ((2 * tau * (PIRS + 1) : ℝ) : ℂ))

theorem calEExact_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq lam' tau PIRS : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (u bi : ι → ℂ) :
    calEExact β σrSq σcSq lam' tau PIRS αT a F H G P u bi =
      Matrix.fromBlocks
        ((lam' : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
          checkOmega1 β σrSq σcSq αT a F H G P bi u)
        (Matrix.replicateCol Unit (((-tau : ℝ) : ℂ) • barVec bi))
        (Matrix.replicateRow Unit (((-tau : ℝ) : ℂ) • star (barVec bi)))
        (Matrix.of fun _ _ ↦ ((2 * tau * (PIRS + 1) : ℝ) : ℂ)) := by
  rfl

/-- `calE` is Hermitian for all real parameters. -/
theorem calE_isHermitian {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq lam' tau PIRS : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (u bi : ι → ℂ) :
    (calE β σrSq σcSq lam' tau PIRS αT a F H G P u bi).IsHermitian := by
  rw [calE_def]
  have hA := diagonalLoad_isHermitian lam' (checkOmega1_isHermitian β σrSq σcSq αT a F H G P bi u)
  exact fromBlocks_sumElim_isHermitian hA (-tau) (2 * tau * PIRS) (barVec bi)

/-- `calEExact` is Hermitian for all real parameters. -/
theorem calEExact_isHermitian {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq lam' tau PIRS : ℝ) (αT : ℂ)
    (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (u bi : ι → ℂ) :
    (calEExact β σrSq σcSq lam' tau PIRS αT a F H G P u bi).IsHermitian := by
  rw [calEExact_def]
  have hA := diagonalLoad_isHermitian lam' (checkOmega1_isHermitian β σrSq σcSq αT a F H G P bi u)
  exact fromBlocks_sumElim_isHermitian hA (-tau) (2 * tau * (PIRS + 1)) (barVec bi)

/-- Exact equivalence between `\mathcal{P}_2^{(4)}` (`\eqref{St17}`) and `calEExact` when
`‖b_i‖_2^2 = ‖b_j‖_2^2 = P_{IRS}`. -/
theorem regLagrangianB_eq_calEExact_quadForm {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq lam' tau PIRS : ℝ)
    (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (u : ι → ℂ) {bi bj : ι → ℂ}
    (hbi : ‖WithLp.toLp 2 bi‖ ^ 2 = PIRS) (hbj : ‖WithLp.toLp 2 bj‖ ^ 2 = PIRS) :
    regLagrangianB_obj β σrSq σcSq lam' tau αT a F H G P u bi bj =
      (star (barBarVec bj) ⬝ᵥ
        (calEExact β σrSq σcSq lam' tau PIRS αT a F H G P u bi *ᵥ barBarVec bj)).re := by
  rw [regLagrangianB_obj_def, calEExact_def, barBarVec_def]
  have hquad := fromBlocks_sumElim_quadForm
    ((lam' : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
      checkOmega1 β σrSq σcSq αT a F H G P bi u)
    (-tau) (2 * tau * (PIRS + 1)) (barVec bi) (barVec bj)
  have hnorm : ‖WithLp.toLp 2 (barVec bi - barVec bj)‖ ^ 2 =
      (PIRS + 1) + (PIRS + 1) - (star (barVec bj) ⬝ᵥ barVec bi +
        star (barVec bi) ⬝ᵥ barVec bj).re := by
    rw [euclidNormSq_sub_eq, euclidNormSq_barVec, euclidNormSq_barVec, hbi, hbj]
  rw [hquad, hnorm]
  ring

/-- The paper's literal `calE` quadratic form differs from `regLagrangianB_obj` by the constant
`2 * τ` when `‖b_i‖_2^2 = ‖b_j‖_2^2 = P_{IRS}` (`ICASSP_2023.tex:358`). -/
theorem regLagrangianB_eq_calE_quadForm_add {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq lam' tau PIRS : ℝ)
    (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (u : ι → ℂ) {bi bj : ι → ℂ}
    (hbi : ‖WithLp.toLp 2 bi‖ ^ 2 = PIRS) (hbj : ‖WithLp.toLp 2 bj‖ ^ 2 = PIRS) :
    regLagrangianB_obj β σrSq σcSq lam' tau αT a F H G P u bi bj =
      (star (barBarVec bj) ⬝ᵥ
        (calE β σrSq σcSq lam' tau PIRS αT a F H G P u bi *ᵥ barBarVec bj)).re + 2 * tau := by
  rw [regLagrangianB_obj_def, calE_def, barBarVec_def]
  have hquad := fromBlocks_sumElim_quadForm
    ((lam' : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
      checkOmega1 β σrSq σcSq αT a F H G P bi u)
    (-tau) (2 * tau * PIRS) (barVec bi) (barVec bj)
  have hnorm : ‖WithLp.toLp 2 (barVec bi - barVec bj)‖ ^ 2 =
      (PIRS + 1) + (PIRS + 1) - (star (barVec bj) ⬝ᵥ barVec bi +
        star (barVec bi) ⬝ᵥ barVec bj).re := by
    rw [euclidNormSq_sub_eq, euclidNormSq_barVec, euclidNormSq_barVec, hbi, hbj]
  rw [hquad, hnorm]
  ring

/-- Diagonally loaded bi-quadratic gain matrix
`\check{\mathcal{E}}(b_i) = \check{λ} I - \mathcal{E}(b_i)` (`\eqref{St19}`). -/
def checkCalE {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq checkLam lam' tau PIRS : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (u bi : ι → ℂ) : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ :=
  (checkLam : ℂ) • (1 : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ) -
    calE β σrSq σcSq lam' tau PIRS αT a F H G P u bi

theorem checkCalE_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq checkLam lam' tau PIRS : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (u bi : ι → ℂ) :
    checkCalE β σrSq σcSq checkLam lam' tau PIRS αT a F H G P u bi =
      (checkLam : ℂ) • (1 : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ) -
        calE β σrSq σcSq lam' tau PIRS αT a F H G P u bi := by
  rfl

/-- Explicit block decomposition matching `\eqref{St19}` (`ICASSP_2023.tex:369`). -/
theorem checkCalE_eq_blocks {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq checkLam lam' tau PIRS : ℝ)
    (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (u bi : ι → ℂ) :
    checkCalE β σrSq σcSq checkLam lam' tau PIRS αT a F H G P u bi =
      Matrix.fromBlocks
        (((checkLam - lam' : ℝ) : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) +
          checkOmega1 β σrSq σcSq αT a F H G P bi u)
        (Matrix.replicateCol Unit ((tau : ℂ) • barVec bi))
        (Matrix.replicateRow Unit ((tau : ℂ) • star (barVec bi)))
        (Matrix.of fun _ _ ↦ ((checkLam - 2 * tau * PIRS : ℝ) : ℂ)) := by
  rw [checkCalE_def, calE_def]
  have h := diagonalLoad_fromBlocks_eq checkLam
    ((lam' : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
      checkOmega1 β σrSq σcSq αT a F H G P bi u)
    (-tau) (2 * tau * PIRS) (barVec bi)
  simp only [neg_neg] at h
  rw [h]
  congr 1
  ext i j
  by_cases hij : i = j
  · simp [hij, sub_eq_add_neg]; ring
  · simp [hij]

/-- `checkCalE` is Hermitian for all real parameters. -/
theorem checkCalE_isHermitian {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq checkLam lam' tau PIRS : ℝ)
    (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (u bi : ι → ℂ) :
    (checkCalE β σrSq σcSq checkLam lam' tau PIRS αT a F H G P u bi).IsHermitian := by
  rw [checkCalE_def]
  exact diagonalLoad_isHermitian checkLam
    (calE_isHermitian β σrSq σcSq lam' tau PIRS αT a F H G P u bi)

/-- `checkCalE` is positive semidefinite whenever `λ̌ ≥ λ_max(\mathcal{E})`. -/
theorem checkCalE_posSemidef_of_maxEigenvalue_le {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ]
    (β σrSq σcSq checkLam lam' tau PIRS : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (u bi : ι → ℂ)
    (hlam : (calE_isHermitian β σrSq σcSq lam' tau PIRS αT a F H G P u bi).maxEigenvalue ≤
      checkLam) :
    (checkCalE β σrSq σcSq checkLam lam' tau PIRS αT a F H G P u bi).PosSemidef := by
  rw [checkCalE_def]
  exact diagonalLoad_posSemidef_of_maxEigenvalue_le
    (calE_isHermitian β σrSq σcSq lam' tau PIRS αT a F H G P u bi) hlam

/-- Quadratic-form diagonal-loading relation for `checkCalE` on `‖b_j‖_2^2 = P_{IRS}`:
`Re(barBarVec b_jᴴ \check{\mathcal{E}} barBarVec b_j) =`
`\check{λ} (P_{IRS} + 2) - Re(barBarVec b_jᴴ \mathcal{E} barBarVec b_j)`. -/
theorem checkCalE_quadForm_eq {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq checkLam lam' tau PIRS : ℝ)
    (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (u bi : ι → ℂ) {bj : ι → ℂ} (hbj : ‖WithLp.toLp 2 bj‖ ^ 2 = PIRS) :
    (star (barBarVec bj) ⬝ᵥ
      (checkCalE β σrSq σcSq checkLam lam' tau PIRS αT a F H G P u bi *ᵥ
        barBarVec bj)).re =
      checkLam * (PIRS + 2) -
        (star (barBarVec bj) ⬝ᵥ
          (calE β σrSq σcSq lam' tau PIRS αT a F H G P u bi *ᵥ barBarVec bj)).re := by
  rw [checkCalE_def, diagonalLoad_quadForm, euclidNormSq_barBarVec, hbj]

/-- Equivalence between minimizing `regLagrangianB_obj` (`\mathcal{P}_2^{(4)}`) and maximizing
`Re(barBarVec b_jᴴ \check{\mathcal{E}}(b_i) barBarVec b_j)` (`\mathcal{P}_2^{(5)}`) on spheres
`‖b_i‖_2^2 = ‖b_1‖_2^2 = ‖b_2‖_2^2 = P_{IRS}`. -/
theorem p2_argmin_regLagrangianB_iff_argmax_checkCalE {ι κ ν μ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ]
    (β σrSq σcSq checkLam lam' tau PIRS : ℝ) (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (u : ι → ℂ)
    {bi bj₁ bj₂ : ι → ℂ} (hbi : ‖WithLp.toLp 2 bi‖ ^ 2 = PIRS)
    (hbj₁ : ‖WithLp.toLp 2 bj₁‖ ^ 2 = PIRS) (hbj₂ : ‖WithLp.toLp 2 bj₂‖ ^ 2 = PIRS) :
    regLagrangianB_obj β σrSq σcSq lam' tau αT a F H G P u bi bj₁ ≤
      regLagrangianB_obj β σrSq σcSq lam' tau αT a F H G P u bi bj₂ ↔
    (star (barBarVec bj₂) ⬝ᵥ
      (checkCalE β σrSq σcSq checkLam lam' tau PIRS αT a F H G P u bi *ᵥ
        barBarVec bj₂)).re ≤
    (star (barBarVec bj₁) ⬝ᵥ
      (checkCalE β σrSq σcSq checkLam lam' tau PIRS αT a F H G P u bi *ᵥ
        barBarVec bj₁)).re := by
  rw [checkCalE_quadForm_eq β σrSq σcSq checkLam lam' tau PIRS αT a F H G P u bi hbj₁,
    checkCalE_quadForm_eq β σrSq σcSq checkLam lam' tau PIRS αT a F H G P u bi hbj₂,
    regLagrangianB_eq_calE_quadForm_add β σrSq σcSq lam' tau PIRS αT a F H G P u hbi hbj₁,
    regLagrangianB_eq_calE_quadForm_add β σrSq σcSq lam' tau PIRS αT a F H G P u hbi hbj₂]
  constructor <;> intro h <;> linarith

/-- Power-iteration update for `b_j` (`\eqref{St20}`, `ICASSP_2023.tex:376`):
`b_j^{(t+1)} = √P_{IRS} * \bar{I} * (K \bar{\bar{b}}_j^{(t)}) / ‖K \bar{\bar{b}}_j^{(t)}‖_2`. -/
def powerIterStepB {ι : Type*} [Fintype ι] [DecidableEq ι] (PIRS : ℝ)
    (K : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ) (bj : ι → ℂ) : ι → ℂ :=
  let w := K *ᵥ barBarVec bj
  (Real.sqrt PIRS : ℂ) • ((‖WithLp.toLp 2 w‖⁻¹ : ℝ) : ℂ) • (prefixSelectMat2 ι *ᵥ w)

theorem powerIterStepB_def {ι : Type*} [Fintype ι] [DecidableEq ι] (PIRS : ℝ)
    (K : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ) (bj : ι → ℂ) :
    powerIterStepB PIRS K bj =
      let w := K *ᵥ barBarVec bj
      (Real.sqrt PIRS : ℂ) • ((‖WithLp.toLp 2 w‖⁻¹ : ℝ) : ℂ) • (prefixSelectMat2 ι *ᵥ w) := by
  rfl

private lemma euclidNormSq_split_prefix2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι ⊕ Unit) ⊕ Unit → ℂ) :
    ‖WithLp.toLp 2 w‖ ^ 2 =
      ‖WithLp.toLp 2 (prefixSelectMat2 ι *ᵥ w)‖ ^ 2 +
        ‖w (Sum.inl (Sum.inr ()))‖ ^ 2 + ‖w (Sum.inr ())‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type,
    EuclideanSpace.norm_sq_eq]
  have h1 : (∑ l : ι, ‖(WithLp.toLp 2 w) (Sum.inl (Sum.inl l))‖ ^ 2) =
      ∑ l : ι, ‖(WithLp.toLp 2 (prefixSelectMat2 ι *ᵥ w)) l‖ ^ 2 :=
    Finset.sum_congr rfl fun l _ ↦ by
      change ‖w (Sum.inl (Sum.inl l))‖ ^ 2 = ‖(prefixSelectMat2 ι *ᵥ w) l‖ ^ 2
      rw [prefixSelectMat2_mulVec]
  have hu1 : (∑ u : Unit, ‖(WithLp.toLp 2 w) (Sum.inl (Sum.inr u))‖ ^ 2) =
      ‖w (Sum.inl (Sum.inr ()))‖ ^ 2 := by
    simp
  have hu2 : (∑ u : Unit, ‖(WithLp.toLp 2 w) (Sum.inr u)‖ ^ 2) = ‖w (Sum.inr ())‖ ^ 2 := by
    simp
  rw [h1, hu1, hu2]

/-- Exact squared-norm ratio for `powerIterStepB` (`\eqref{St20}`):
when `w = K \bar{\bar{b}}_j ≠ 0` and `0 ≤ P_{IRS}`,
`‖b_j^{(t+1)}‖_2^2 = P_{IRS} * (‖\bar{I} w‖_2^2 / ‖w‖_2^2)`. -/
theorem norm_sq_powerIterStepB_eq_mul_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    {PIRS : ℝ} (hP : 0 ≤ PIRS) (K : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ)
    (bj : ι → ℂ) :
    let w := K *ᵥ barBarVec bj
    ‖WithLp.toLp 2 (powerIterStepB PIRS K bj)‖ ^ 2 =
      PIRS * (‖WithLp.toLp 2 (prefixSelectMat2 ι *ᵥ w)‖ ^ 2 / ‖WithLp.toLp 2 w‖ ^ 2) := by
  intro w
  rw [powerIterStepB_def]
  change ‖WithLp.toLp 2 ((Real.sqrt PIRS : ℂ) • ((‖WithLp.toLp 2 w‖⁻¹ : ℝ) : ℂ) •
    (prefixSelectMat2 ι *ᵥ w))‖ ^ 2 = _
  rw [norm_sq_scale_vec hP]
  ring

/-- Upper bound `‖b_j^{(t+1)}‖_2^2 ≤ P_{IRS}` for `0 ≤ P_{IRS}` (`\eqref{St20}`). -/
theorem norm_sq_powerIterStepB_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {PIRS : ℝ} (hP : 0 ≤ PIRS) (K : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ)
    (bj : ι → ℂ) :
    ‖WithLp.toLp 2 (powerIterStepB PIRS K bj)‖ ^ 2 ≤ PIRS := by
  let w := K *ᵥ barBarVec bj
  rw [norm_sq_powerIterStepB_eq_mul_ratio hP K bj]
  have hle : ‖WithLp.toLp 2 (prefixSelectMat2 ι *ᵥ w)‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [euclidNormSq_split_prefix2 w]
    linarith [sq_nonneg ‖w (Sum.inl (Sum.inr ()))‖, sq_nonneg ‖w (Sum.inr ())‖]
  by_cases hw0 : ‖WithLp.toLp 2 w‖ = 0
  · change PIRS * (‖WithLp.toLp 2 (prefixSelectMat2 ι *ᵥ w)‖ ^ 2 / ‖WithLp.toLp 2 w‖ ^ 2) ≤ PIRS
    simp [hw0, hP]
  · have hpos : 0 < ‖WithLp.toLp 2 w‖ ^ 2 := sq_pos_of_ne_zero hw0
    calc PIRS * (‖WithLp.toLp 2 (prefixSelectMat2 ι *ᵥ w)‖ ^ 2 / ‖WithLp.toLp 2 w‖ ^ 2)
        ≤ PIRS * 1 := by
          gcongr
          exact (div_le_one hpos).mpr hle
      _ = PIRS := mul_one PIRS

/-- Normalization before `\bar{I}` truncation strictly drops below `P_{IRS}` whenever `0 < P_{IRS}`
and either discarded tail component of `w = K \bar{\bar{b}}_j` is nonzero. -/
theorem norm_sq_powerIterStepB_lt_of_tail_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {PIRS : ℝ} (hP : 0 < PIRS) (K : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ)
    (bj : ι → ℂ)
    (htail : (K *ᵥ barBarVec bj) (Sum.inl (Sum.inr ())) ≠ 0 ∨
      (K *ᵥ barBarVec bj) (Sum.inr ()) ≠ 0) :
    ‖WithLp.toLp 2 (powerIterStepB PIRS K bj)‖ ^ 2 < PIRS := by
  let w := K *ᵥ barBarVec bj
  rw [norm_sq_powerIterStepB_eq_mul_ratio hP.le K bj]
  have htail_pos : 0 < ‖w (Sum.inl (Sum.inr ()))‖ ^ 2 + ‖w (Sum.inr ())‖ ^ 2 := by
    rcases htail with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h2))
  have hlt : ‖WithLp.toLp 2 (prefixSelectMat2 ι *ᵥ w)‖ ^ 2 < ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [euclidNormSq_split_prefix2 w]
    linarith
  have hwpos : 0 < ‖WithLp.toLp 2 w‖ ^ 2 := lt_of_le_of_lt (sq_nonneg _) hlt
  calc PIRS * (‖WithLp.toLp 2 (prefixSelectMat2 ι *ᵥ w)‖ ^ 2 / ‖WithLp.toLp 2 w‖ ^ 2)
      < PIRS * 1 := mul_lt_mul_of_pos_left ((div_lt_one hwpos).mpr hlt) hP
    _ = PIRS := mul_one PIRS

/-! ### 3. Bi-Quadratic IRS Phase Subproblem `\mathcal{P}_2^{(6)}` (`\eqref{St22}`, `\eqref{St23}`)
-/

/-- Regularized Lagrangian objective for IRS phase splitting `\mathcal{P}_2^{(6)}`
(`ICASSP_2023.tex:388`): `Re(barVec u_jᴴ (λ I - \check{Ω}^{(2)}(b, u_i)) barVec u_j)`
`+ \breve{τ} ‖barVec u_i - barVec u_j‖_2^2`. -/
def regLagrangianU_obj {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui uj : ι → ℂ) : ℝ :=
  (star (barVec uj) ⬝ᵥ
    (((lamU : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
      checkOmega2 β σrSq σcSq αT a F H G P b ui) *ᵥ barVec uj)).re +
    breveTau * ‖WithLp.toLp 2 (barVec ui - barVec uj)‖ ^ 2

theorem regLagrangianU_obj_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq lamU breveTau : ℝ) (αT : ℂ)
    (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui uj : ι → ℂ) :
    regLagrangianU_obj β σrSq σcSq lamU breveTau αT a F H G P b ui uj =
      (star (barVec uj) ⬝ᵥ
        (((lamU : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
          checkOmega2 β σrSq σcSq αT a F H G P b ui) *ᵥ barVec uj)).re +
        breveTau * ‖WithLp.toLp 2 (barVec ui - barVec uj)‖ ^ 2 := by
  rfl

/-- Pre-loaded phase bi-quadratic block matrix `\mathcal{K}_0(u_i)` such that
`\mathcal{K}(u_i) = \breve{λ} I - \mathcal{K}_0(u_i)`. -/
def calKPre {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui : ι → ℂ) : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ :=
  Matrix.fromBlocks
    ((lamU : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
      checkOmega2 β σrSq σcSq αT a F H G P b ui)
    (Matrix.replicateCol Unit (((-breveTau : ℝ) : ℂ) • barVec ui))
    (Matrix.replicateRow Unit (((-breveTau : ℝ) : ℂ) • star (barVec ui)))
    (Matrix.of fun _ _ ↦ ((2 * breveTau * (Fintype.card ι : ℝ) : ℝ) : ℂ))

theorem calKPre_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui : ι → ℂ) :
    calKPre β σrSq σcSq lamU breveTau αT a F H G P b ui =
      Matrix.fromBlocks
        ((lamU : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
          checkOmega2 β σrSq σcSq αT a F H G P b ui)
        (Matrix.replicateCol Unit (((-breveTau : ℝ) : ℂ) • barVec ui))
        (Matrix.replicateRow Unit (((-breveTau : ℝ) : ℂ) • star (barVec ui)))
        (Matrix.of fun _ _ ↦ ((2 * breveTau * (Fintype.card ι : ℝ) : ℝ) : ℂ)) := by
  rfl

/-- `calKPre` is Hermitian for all real parameters. -/
theorem calKPre_isHermitian {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq lamU breveTau : ℝ) (αT : ℂ)
    (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui : ι → ℂ) :
    (calKPre β σrSq σcSq lamU breveTau αT a F H G P b ui).IsHermitian :=
  fromBlocks_sumElim_isHermitian
    (diagonalLoad_isHermitian lamU (checkOmega2_isHermitian β σrSq σcSq αT a F H G P b ui))
    (-breveTau) (2 * breveTau * (Fintype.card ι : ℝ)) (barVec ui)

/-- Paper's literal MaRLI kernel `\mathcal{K}(u_i)` (`\eqref{St22}`, `(2,2)` entry
`\breve{λ} - 2 \breve{τ} L`). -/
def calK {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui : ι → ℂ) : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ :=
  Matrix.fromBlocks
    (((breveLam - lamU : ℝ) : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) +
      checkOmega2 β σrSq σcSq αT a F H G P b ui)
    (Matrix.replicateCol Unit ((breveTau : ℂ) • barVec ui))
    (Matrix.replicateRow Unit ((breveTau : ℂ) • star (barVec ui)))
    (Matrix.of fun _ _ ↦ ((breveLam - 2 * breveTau * (Fintype.card ι : ℝ) : ℝ) : ℂ))

theorem calK_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui : ι → ℂ) :
    calK β σrSq σcSq breveLam lamU breveTau αT a F H G P b ui =
      Matrix.fromBlocks
        (((breveLam - lamU : ℝ) : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) +
          checkOmega2 β σrSq σcSq αT a F H G P b ui)
        (Matrix.replicateCol Unit ((breveTau : ℂ) • barVec ui))
        (Matrix.replicateRow Unit ((breveTau : ℂ) • star (barVec ui)))
        (Matrix.of fun _ _ ↦ ((breveLam - 2 * breveTau * (Fintype.card ι : ℝ) : ℝ) : ℂ)) := by
  rfl

/-- Exact diagonally loaded MaRLI kernel `\mathcal{K}_{\mathrm{exact}}(u_i)` with `(2,2)` entry
`\breve{λ} - 2 \breve{τ} (L + 1)`. -/
def calKExact {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui : ι → ℂ) : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ :=
  Matrix.fromBlocks
    (((breveLam - lamU : ℝ) : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) +
      checkOmega2 β σrSq σcSq αT a F H G P b ui)
    (Matrix.replicateCol Unit ((breveTau : ℂ) • barVec ui))
    (Matrix.replicateRow Unit ((breveTau : ℂ) • star (barVec ui)))
    (Matrix.of fun _ _ ↦ ((breveLam - 2 * breveTau * ((Fintype.card ι : ℝ) + 1) : ℝ) : ℂ))

theorem calKExact_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui : ι → ℂ) :
    calKExact β σrSq σcSq breveLam lamU breveTau αT a F H G P b ui =
      Matrix.fromBlocks
        (((breveLam - lamU : ℝ) : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) +
          checkOmega2 β σrSq σcSq αT a F H G P b ui)
        (Matrix.replicateCol Unit ((breveTau : ℂ) • barVec ui))
        (Matrix.replicateRow Unit ((breveTau : ℂ) • star (barVec ui)))
        (Matrix.of fun _ _ ↦
          ((breveLam - 2 * breveTau * ((Fintype.card ι : ℝ) + 1) : ℝ) : ℂ)) := by
  rfl

/-- `calK` equals the diagonal loading `\breve{λ} I - calKPre`. -/
theorem calK_eq_diagonalLoad {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ)
    (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui : ι → ℂ) :
    calK β σrSq σcSq breveLam lamU breveTau αT a F H G P b ui =
      (breveLam : ℂ) • (1 : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ) -
        calKPre β σrSq σcSq lamU breveTau αT a F H G P b ui := by
  rw [calK_def, calKPre, diagonalLoad_fromBlocks_eq]
  simp only [neg_neg]
  congr 1
  ext i j
  by_cases hij : i = j
  · simp [hij, sub_eq_add_neg]; ring
  · simp [hij]

/-- `calK` is Hermitian for all real parameters. -/
theorem calK_isHermitian {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui : ι → ℂ) :
    (calK β σrSq σcSq breveLam lamU breveTau αT a F H G P b ui).IsHermitian := by
  rw [calK_eq_diagonalLoad]
  exact diagonalLoad_isHermitian breveLam
    (calKPre_isHermitian β σrSq σcSq lamU breveTau αT a F H G P b ui)

/-- `calKExact` is Hermitian for all real parameters. -/
theorem calKExact_isHermitian {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ)
    (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b ui : ι → ℂ) :
    (calKExact β σrSq σcSq breveLam lamU breveTau αT a F H G P b ui).IsHermitian := by
  rw [calKExact_def]
  have h1 : (((breveLam - lamU : ℝ) : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) +
      checkOmega2 β σrSq σcSq αT a F H G P b ui).IsHermitian := by
    have hI : (((breveLam - lamU : ℝ) : ℂ) •
        (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    exact hI.add (checkOmega2_isHermitian β σrSq σcSq αT a F H G P b ui)
  exact fromBlocks_sumElim_isHermitian h1 breveTau
    (breveLam - 2 * breveTau * ((Fintype.card ι : ℝ) + 1)) (barVec ui)

/-- `calK` is positive semidefinite whenever `\breve{λ} ≥ λ_max(\mathcal{K}_0)`. -/
theorem calK_posSemidef_of_maxEigenvalue_le {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ]
    (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b ui : ι → ℂ)
    (hlam : (calKPre_isHermitian β σrSq σcSq lamU breveTau αT a F H G P b ui).maxEigenvalue ≤
      breveLam) :
    (calK β σrSq σcSq breveLam lamU breveTau αT a F H G P b ui).PosSemidef := by
  rw [calK_eq_diagonalLoad]
  exact diagonalLoad_posSemidef_of_maxEigenvalue_le
    (calKPre_isHermitian β σrSq σcSq lamU breveTau αT a F H G P b ui) hlam

private lemma regLagrangianU_split_aux {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq breveLam lamU breveTau : ℝ)
    (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (b : ι → ℂ) {ui uj : ι → ℂ} (hui : ∀ l, ‖ui l‖ = 1)
    (huj : ∀ l, ‖uj l‖ = 1) (d : ℝ) :
    (star (barBarVec uj) ⬝ᵥ
      (Matrix.fromBlocks
        (((breveLam - lamU : ℝ) : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) +
          checkOmega2 β σrSq σcSq αT a F H G P b ui)
        (Matrix.replicateCol Unit ((breveTau : ℂ) • barVec ui))
        (Matrix.replicateRow Unit ((breveTau : ℂ) • star (barVec ui)))
        (Matrix.of fun _ _ ↦ (d : ℂ)) *ᵥ barBarVec uj)).re =
      breveLam * ((Fintype.card ι : ℝ) + 1) + d +
        2 * breveTau * ((Fintype.card ι : ℝ) + 1) -
        regLagrangianU_obj β σrSq σcSq lamU breveTau αT a F H G P b ui uj := by
  have hni : ‖WithLp.toLp 2 ui‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [show ∀ l, ‖(WithLp.toLp 2 ui) l‖ = 1 from hui]
  have hnj : ‖WithLp.toLp 2 uj‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [show ∀ l, ‖(WithLp.toLp 2 uj) l‖ = 1 from huj]
  have hnorm : ‖WithLp.toLp 2 (barVec ui - barVec uj)‖ ^ 2 =
      ((Fintype.card ι : ℝ) + 1) + ((Fintype.card ι : ℝ) + 1) -
        (star (barVec uj) ⬝ᵥ barVec ui + star (barVec ui) ⬝ᵥ barVec uj).re := by
    rw [euclidNormSq_sub_eq, euclidNormSq_barVec, euclidNormSq_barVec, hni, hnj]
  have hA : (star (barVec uj) ⬝ᵥ ((((breveLam - lamU : ℝ) : ℂ) •
        (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) +
        checkOmega2 β σrSq σcSq αT a F H G P b ui) *ᵥ barVec uj)).re =
      (breveLam - lamU) * ((Fintype.card ι : ℝ) + 1) +
        (star (barVec uj) ⬝ᵥ (checkOmega2 β σrSq σcSq αT a F H G P b ui *ᵥ barVec uj)).re := by
    have hnormj : (star (barVec uj) ⬝ᵥ barVec uj).re = (Fintype.card ι : ℝ) + 1 := by
      rw [← euclidNormSq_eq_re_dotProduct, euclidNormSq_barVec, hnj]
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hnormj]
  have hALHS : (star (barVec uj) ⬝ᵥ (((lamU : ℂ) •
        (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) -
        checkOmega2 β σrSq σcSq αT a F H G P b ui) *ᵥ barVec uj)).re =
      lamU * ((Fintype.card ι : ℝ) + 1) -
        (star (barVec uj) ⬝ᵥ (checkOmega2 β σrSq σcSq αT a F H G P b ui *ᵥ barVec uj)).re := by
    rw [diagonalLoad_quadForm, euclidNormSq_barVec, hnj]
  rw [regLagrangianU_obj_def, barBarVec_def]
  have hquad := fromBlocks_sumElim_quadForm
    (((breveLam - lamU : ℝ) : ℂ) • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) +
      checkOmega2 β σrSq σcSq αT a F H G P b ui)
    breveTau d (barVec ui) (barVec uj)
  rw [hquad, hA, hALHS, hnorm]
  ring

/-- Exact bi-quadratic identity for `calKExact` on unimodular phase vectors (`∀ l, ‖u l‖ = 1`):
`Re(barBarVec u_jᴴ \mathcal{K}_{\mathrm{exact}}(u_i) barBarVec u_j) =`
`\breve{λ} (L + 2) - regLagrangianU_obj`. -/
theorem regLagrangianU_eq_calKExact_quadForm {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ]
    (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b : ι → ℂ) {ui uj : ι → ℂ}
    (hui : ∀ l, ‖ui l‖ = 1) (huj : ∀ l, ‖uj l‖ = 1) :
    (star (barBarVec uj) ⬝ᵥ
      (calKExact β σrSq σcSq breveLam lamU breveTau αT a F H G P b ui *ᵥ
        barBarVec uj)).re =
      breveLam * ((Fintype.card ι : ℝ) + 2) -
        regLagrangianU_obj β σrSq σcSq lamU breveTau αT a F H G P b ui uj := by
  rw [calKExact_def]
  have h := regLagrangianU_split_aux β σrSq σcSq breveLam lamU breveTau αT a F H G P b hui huj
    (breveLam - 2 * breveTau * ((Fintype.card ι : ℝ) + 1))
  linarith

/-- The paper's literal `calK` (`\eqref{St22}`) quadratic form differs from
`\breve{λ} (L + 2) - regLagrangianU_obj` by the constant `2 * \breve{τ}` on unimodular vectors
(`ICASSP_2023.tex:396`). -/
theorem regLagrangianU_eq_calK_quadForm_add {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ]
    (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b : ι → ℂ) {ui uj : ι → ℂ}
    (hui : ∀ l, ‖ui l‖ = 1) (huj : ∀ l, ‖uj l‖ = 1) :
    (star (barBarVec uj) ⬝ᵥ
      (calK β σrSq σcSq breveLam lamU breveTau αT a F H G P b ui *ᵥ barBarVec uj)).re =
      breveLam * ((Fintype.card ι : ℝ) + 2) + 2 * breveTau -
        regLagrangianU_obj β σrSq σcSq lamU breveTau αT a F H G P b ui uj := by
  rw [calK_def]
  have h := regLagrangianU_split_aux β σrSq σcSq breveLam lamU breveTau αT a F H G P b hui huj
    (breveLam - 2 * breveTau * (Fintype.card ι : ℝ))
  linarith

/-- Equivalence between minimizing `regLagrangianU_obj` and maximizing
`Re(barBarVec u_jᴴ \mathcal{K}(u_i) barBarVec u_j)` (`\mathcal{P}_2^{(6)}`) over unimodular phase
vectors. -/
theorem p2_argmin_regLagrangianU_iff_argmax_calK {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ]
    (β σrSq σcSq breveLam lamU breveTau : ℝ) (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b : ι → ℂ)
    {ui uj₁ uj₂ : ι → ℂ} (hui : ∀ l, ‖ui l‖ = 1) (huj₁ : ∀ l, ‖uj₁ l‖ = 1)
    (huj₂ : ∀ l, ‖uj₂ l‖ = 1) :
    regLagrangianU_obj β σrSq σcSq lamU breveTau αT a F H G P b ui uj₁ ≤
      regLagrangianU_obj β σrSq σcSq lamU breveTau αT a F H G P b ui uj₂ ↔
    (star (barBarVec uj₂) ⬝ᵥ
      (calK β σrSq σcSq breveLam lamU breveTau αT a F H G P b ui *ᵥ barBarVec uj₂)).re ≤
    (star (barBarVec uj₁) ⬝ᵥ
      (calK β σrSq σcSq breveLam lamU breveTau αT a F H G P b ui *ᵥ barBarVec uj₁)).re := by
  rw [regLagrangianU_eq_calK_quadForm_add β σrSq σcSq breveLam lamU breveTau αT a F H G P b
      hui huj₁,
    regLagrangianU_eq_calK_quadForm_add β σrSq σcSq breveLam lamU breveTau αT a F H G P b
      hui huj₂]
  constructor <;> intro h <;> linarith

/-- Paper's MaRLI update step (`\eqref{St23}`, `ICASSP_2023.tex:409`):
applying `marliRelaxationStep M ν₁ ν₂ t` to `K *ᵥ barBarVec u_j`. -/
def powerIterStepU {ι : Type*} [Fintype ι] (M : ℕ) (ν₁ ν₂ t : ℝ)
    (K : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ) (uj : ι → ℂ) : ι → ℂ :=
  marliRelaxationStep M ν₁ ν₂ t (K *ᵥ barBarVec uj)

theorem powerIterStepU_def {ι : Type*} [Fintype ι] (M : ℕ) (ν₁ ν₂ t : ℝ)
    (K : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ) (uj : ι → ℂ) :
    powerIterStepU M ν₁ ν₂ t K uj = marliRelaxationStep M ν₁ ν₂ t (K *ᵥ barBarVec uj) := by
  rfl

/-- Exact quantized projection of the MaRLI iterate (`ICASSP_2023.tex:411`). -/
def powerIterStepUQuantized {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (K : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ) (uj : ι → ℂ) : ι → ℂ :=
  fun l ↦ marliQuantize M ((prefixSelectMat2 ι *ᵥ (K *ᵥ barBarVec uj)) l)

theorem powerIterStepUQuantized_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (K : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ) (uj : ι → ℂ) :
    powerIterStepUQuantized M K uj =
      fun l ↦ marliQuantize M ((prefixSelectMat2 ι *ᵥ (K *ᵥ barBarVec uj)) l) := by
  rfl

/-- Requantizing the MaRLI update lands in `polyphaseSet ι M` (`Ω_M^ι`) for `0 < M`. -/
theorem powerIterStepUQuantized_mem_polyphaseSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (hM : 0 < M) (K : Matrix ((ι ⊕ Unit) ⊕ Unit) ((ι ⊕ Unit) ⊕ Unit) ℂ) (uj : ι → ℂ) :
    powerIterStepUQuantized M K uj ∈ polyphaseSet ι M :=
  marliQuantize_mem_polyphaseSet hM _

/-! ### 4. Bi-Quadratic Precoder Subproblem `\mathcal{P}_3^{(3)}` and Cyclic Algorithm -/

section PrecoderAlgorithm

open scoped Matrix.Norms.Frobenius

/-- Regularized Lagrangian objective for precoder splitting (`ICASSP_2023.tex:423`):
`Re(p̃_jᴴ \breve{Ω}(\tilde{p}_i) p̃_j) + \check{τ} ‖p̃_i - p̃_j‖_2^2`. -/
def regLagrangianP_obj {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (β σrSq σcSq lam0 gamma checkTau : ℝ) (R : Matrix ν ν ℂ)
    (C : Matrix κ ν ℂ) (RD : Matrix ν ν ℂ) (Pi Pj : Matrix ν μ ℂ) : ℝ :=
  (star Pj.vec ⬝ᵥ (breveOmega β σrSq σcSq lam0 gamma R C RD Pi *ᵥ Pj.vec)).re +
    checkTau * ‖WithLp.toLp 2 (Pi.vec - Pj.vec)‖ ^ 2

theorem regLagrangianP_obj_def {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lam0 gamma checkTau : ℝ)
    (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) (RD : Matrix ν ν ℂ) (Pi Pj : Matrix ν μ ℂ) :
    regLagrangianP_obj β σrSq σcSq lam0 gamma checkTau R C RD Pi Pj =
      (star Pj.vec ⬝ᵥ (breveOmega β σrSq σcSq lam0 gamma R C RD Pi *ᵥ Pj.vec)).re +
        checkTau * ‖WithLp.toLp 2 (Pi.vec - Pj.vec)‖ ^ 2 := by
  rfl

/-- Pre-loaded bi-quadratic precoder block matrix `\mathcal{B}_0(\tilde{p}_i)` such that
`\mathcal{B}(\tilde{p}_i) = λ I - \mathcal{B}_0(\tilde{p}_i)`. -/
def calBPre {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ] [DecidableEq ν]
    (β σrSq σcSq lam0 gamma checkTau PT : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (RD : Matrix ν ν ℂ) (Pi : Matrix ν μ ℂ) : Matrix ((μ × ν) ⊕ Unit) ((μ × ν) ⊕ Unit) ℂ :=
  Matrix.fromBlocks
    (breveOmega β σrSq σcSq lam0 gamma R C RD Pi)
    (Matrix.replicateCol Unit (((-checkTau : ℝ) : ℂ) • Pi.vec))
    (Matrix.replicateRow Unit (((-checkTau : ℝ) : ℂ) • star Pi.vec))
    (Matrix.of fun _ _ ↦ ((2 * checkTau * PT : ℝ) : ℂ))

theorem calBPre_def {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (β σrSq σcSq lam0 gamma checkTau PT : ℝ) (R : Matrix ν ν ℂ)
    (C : Matrix κ ν ℂ) (RD : Matrix ν ν ℂ) (Pi : Matrix ν μ ℂ) :
    calBPre β σrSq σcSq lam0 gamma checkTau PT R C RD Pi =
      Matrix.fromBlocks
        (breveOmega β σrSq σcSq lam0 gamma R C RD Pi)
        (Matrix.replicateCol Unit (((-checkTau : ℝ) : ℂ) • Pi.vec))
        (Matrix.replicateRow Unit (((-checkTau : ℝ) : ℂ) • star Pi.vec))
        (Matrix.of fun _ _ ↦ ((2 * checkTau * PT : ℝ) : ℂ)) := by
  rfl

/-- `calBPre` is Hermitian whenever `R_D` is Hermitian. -/
theorem calBPre_isHermitian {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (β σrSq σcSq lam0 gamma checkTau PT : ℝ) (R : Matrix ν ν ℂ)
    (C : Matrix κ ν ℂ) {RD : Matrix ν ν ℂ} (hRD : RD.IsHermitian) (Pi : Matrix ν μ ℂ) :
    (calBPre β σrSq σcSq lam0 gamma checkTau PT R C RD Pi).IsHermitian :=
  fromBlocks_sumElim_isHermitian (breveOmega_isHermitian β σrSq σcSq lam0 gamma R C hRD Pi)
    (-checkTau) (2 * checkTau * PT) Pi.vec

/-- Diagonally loaded bi-quadratic precoder kernel `\mathcal{B}(\tilde{p}_i)` (`\eqref{St25}`,
`ICASSP_2023.tex:430-431`). -/
def calB {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ] [DecidableEq ν]
    (β σrSq σcSq lam lam0 gamma checkTau PT : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (RD : Matrix ν ν ℂ) (Pi : Matrix ν μ ℂ) : Matrix ((μ × ν) ⊕ Unit) ((μ × ν) ⊕ Unit) ℂ :=
  Matrix.fromBlocks
    ((lam : ℂ) • (1 : Matrix (μ × ν) (μ × ν) ℂ) -
      breveOmega β σrSq σcSq lam0 gamma R C RD Pi)
    (Matrix.replicateCol Unit ((checkTau : ℂ) • Pi.vec))
    (Matrix.replicateRow Unit ((checkTau : ℂ) • star Pi.vec))
    (Matrix.of fun _ _ ↦ ((lam - 2 * checkTau * PT : ℝ) : ℂ))

theorem calB_def {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (β σrSq σcSq lam lam0 gamma checkTau PT : ℝ) (R : Matrix ν ν ℂ)
    (C : Matrix κ ν ℂ) (RD : Matrix ν ν ℂ) (Pi : Matrix ν μ ℂ) :
    calB β σrSq σcSq lam lam0 gamma checkTau PT R C RD Pi =
      Matrix.fromBlocks
        ((lam : ℂ) • (1 : Matrix (μ × ν) (μ × ν) ℂ) -
          breveOmega β σrSq σcSq lam0 gamma R C RD Pi)
        (Matrix.replicateCol Unit ((checkTau : ℂ) • Pi.vec))
        (Matrix.replicateRow Unit ((checkTau : ℂ) • star Pi.vec))
        (Matrix.of fun _ _ ↦ ((lam - 2 * checkTau * PT : ℝ) : ℂ)) := by
  rfl

/-- `calB` equals the diagonal loading `λ I - calBPre`. -/
theorem calB_eq_diagonalLoad {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (β σrSq σcSq lam lam0 gamma checkTau PT : ℝ) (R : Matrix ν ν ℂ)
    (C : Matrix κ ν ℂ) (RD : Matrix ν ν ℂ) (Pi : Matrix ν μ ℂ) :
    calB β σrSq σcSq lam lam0 gamma checkTau PT R C RD Pi =
      (lam : ℂ) • (1 : Matrix ((μ × ν) ⊕ Unit) ((μ × ν) ⊕ Unit) ℂ) -
        calBPre β σrSq σcSq lam0 gamma checkTau PT R C RD Pi := by
  rw [calB_def, calBPre, diagonalLoad_fromBlocks_eq]
  simp

/-- `calB` is Hermitian whenever `R_D` is Hermitian. -/
theorem calB_isHermitian {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (β σrSq σcSq lam lam0 gamma checkTau PT : ℝ) (R : Matrix ν ν ℂ)
    (C : Matrix κ ν ℂ) {RD : Matrix ν ν ℂ} (hRD : RD.IsHermitian) (Pi : Matrix ν μ ℂ) :
    (calB β σrSq σcSq lam lam0 gamma checkTau PT R C RD Pi).IsHermitian := by
  rw [calB_eq_diagonalLoad]
  exact diagonalLoad_isHermitian lam
    (calBPre_isHermitian β σrSq σcSq lam0 gamma checkTau PT R C hRD Pi)

/-- `calB` is positive semidefinite whenever `λ ≥ λ_max(\mathcal{B}_0)`. -/
theorem calB_posSemidef_of_maxEigenvalue_le {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lam lam0 gamma checkTau PT : ℝ)
    (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) {RD : Matrix ν ν ℂ} (hRD : RD.IsHermitian)
    (Pi : Matrix ν μ ℂ)
    (hlam : (calBPre_isHermitian β σrSq σcSq lam0 gamma checkTau PT R C hRD Pi).maxEigenvalue ≤
      lam) :
    (calB β σrSq σcSq lam lam0 gamma checkTau PT R C RD Pi).PosSemidef := by
  rw [calB_eq_diagonalLoad]
  exact diagonalLoad_posSemidef_of_maxEigenvalue_le
    (calBPre_isHermitian β σrSq σcSq lam0 gamma checkTau PT R C hRD Pi) hlam

/-- Exact bi-quadratic identity for `calB` (`\eqref{St25}`) on transmit-power spheres
`‖P_i‖_F^2 = ‖P_j‖_F^2 = P_T`:
`Re(barVec p̃_jᴴ \mathcal{B}(\tilde{p}_i) barVec p̃_j) = λ (P_T + 1) - regLagrangianP_obj`. -/
theorem regLagrangianP_eq_calB_quadForm {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lam lam0 gamma checkTau PT : ℝ)
    (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) (RD : Matrix ν ν ℂ) {Pi Pj : Matrix ν μ ℂ}
    (hPi : ‖Pi‖ ^ 2 = PT) (hPj : ‖Pj‖ ^ 2 = PT) :
    (star (barVec Pj.vec) ⬝ᵥ
      (calB β σrSq σcSq lam lam0 gamma checkTau PT R C RD Pi *ᵥ barVec Pj.vec)).re =
      lam * (PT + 1) - regLagrangianP_obj β σrSq σcSq lam0 gamma checkTau R C RD Pi Pj := by
  have hni : ‖WithLp.toLp 2 Pi.vec‖ ^ 2 = PT := by
    rw [← frobenius_norm_sq_eq_euclidNormSq_vec, hPi]
  have hnj : ‖WithLp.toLp 2 Pj.vec‖ ^ 2 = PT := by
    rw [← frobenius_norm_sq_eq_euclidNormSq_vec, hPj]
  have hnorm : ‖WithLp.toLp 2 (Pi.vec - Pj.vec)‖ ^ 2 =
      PT + PT - (star Pj.vec ⬝ᵥ Pi.vec + star Pi.vec ⬝ᵥ Pj.vec).re := by
    rw [euclidNormSq_sub_eq, hni, hnj]
  have hA : (star Pj.vec ⬝ᵥ (((lam : ℂ) • (1 : Matrix (μ × ν) (μ × ν) ℂ) -
        breveOmega β σrSq σcSq lam0 gamma R C RD Pi) *ᵥ Pj.vec)).re =
      lam * PT - (star Pj.vec ⬝ᵥ (breveOmega β σrSq σcSq lam0 gamma R C RD Pi *ᵥ Pj.vec)).re := by
    rw [diagonalLoad_quadForm, hnj]
  rw [calB_def, regLagrangianP_obj_def, barVec_def]
  have hquad := fromBlocks_sumElim_quadForm
    ((lam : ℂ) • (1 : Matrix (μ × ν) (μ × ν) ℂ) -
      breveOmega β σrSq σcSq lam0 gamma R C RD Pi)
    checkTau (lam - 2 * checkTau * PT) Pi.vec Pj.vec
  rw [hquad, hA, hnorm]
  ring

/-- Equivalence between minimizing `regLagrangianP_obj` and maximizing
`Re(barVec p̃_jᴴ \mathcal{B}(\tilde{p}_i) barVec p̃_j)` (`\mathcal{P}_3^{(3)}`) on transmit-power
spheres `‖P_i‖_F^2 = ‖P_1‖_F^2 = ‖P_2‖_F^2 = P_T`. -/
theorem p3_argmin_regLagrangianP_iff_argmax_calB {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] [DecidableEq μ] [DecidableEq ν]
    (β σrSq σcSq lam lam0 gamma checkTau PT : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (RD : Matrix ν ν ℂ) {Pi Pj₁ Pj₂ : Matrix ν μ ℂ} (hPi : ‖Pi‖ ^ 2 = PT)
    (hPj₁ : ‖Pj₁‖ ^ 2 = PT) (hPj₂ : ‖Pj₂‖ ^ 2 = PT) :
    regLagrangianP_obj β σrSq σcSq lam0 gamma checkTau R C RD Pi Pj₁ ≤
      regLagrangianP_obj β σrSq σcSq lam0 gamma checkTau R C RD Pi Pj₂ ↔
    (star (barVec Pj₂.vec) ⬝ᵥ
      (calB β σrSq σcSq lam lam0 gamma checkTau PT R C RD Pi *ᵥ barVec Pj₂.vec)).re ≤
    (star (barVec Pj₁.vec) ⬝ᵥ
      (calB β σrSq σcSq lam lam0 gamma checkTau PT R C RD Pi *ᵥ barVec Pj₁.vec)).re := by
  rw [regLagrangianP_eq_calB_quadForm β σrSq σcSq lam lam0 gamma checkTau PT R C RD hPi hPj₁,
    regLagrangianP_eq_calB_quadForm β σrSq σcSq lam lam0 gamma checkTau PT R C RD hPi hPj₂]
  constructor <;> intro h <;> linarith

/-- Power-iteration update for the vectorized DFBS precoder `\tilde{p}_j^{(t+1)}` (`\eqref{St26}`,
`ICASSP_2023.tex:440`, using the conformable selector `prefixSelectMat1 (μ × ν)`). -/
def powerIterStepP {ν μ : Type*} [Fintype ν] [Fintype μ] [DecidableEq μ] [DecidableEq ν]
    (PT : ℝ) (B : Matrix ((μ × ν) ⊕ Unit) ((μ × ν) ⊕ Unit) ℂ) (Pj : Matrix ν μ ℂ) :
    Matrix ν μ ℂ :=
  let w := B *ᵥ barVec Pj.vec
  let v : μ × ν → ℂ :=
    (Real.sqrt PT : ℂ) • ((‖WithLp.toLp 2 w‖⁻¹ : ℝ) : ℂ) • (prefixSelectMat1 (μ × ν) *ᵥ w)
  Matrix.of fun i j ↦ v (j, i)

theorem powerIterStepP_def {ν μ : Type*} [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (PT : ℝ) (B : Matrix ((μ × ν) ⊕ Unit) ((μ × ν) ⊕ Unit) ℂ)
    (Pj : Matrix ν μ ℂ) :
    powerIterStepP PT B Pj =
      let w := B *ᵥ barVec Pj.vec
      let v : μ × ν → ℂ :=
        (Real.sqrt PT : ℂ) • ((‖WithLp.toLp 2 w‖⁻¹ : ℝ) : ℂ) • (prefixSelectMat1 (μ × ν) *ᵥ w)
      Matrix.of fun i j ↦ v (j, i) := by
  rfl

theorem powerIterStepP_vec {ν μ : Type*} [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (PT : ℝ) (B : Matrix ((μ × ν) ⊕ Unit) ((μ × ν) ⊕ Unit) ℂ)
    (Pj : Matrix ν μ ℂ) :
    (powerIterStepP PT B Pj).vec =
      let w := B *ᵥ barVec Pj.vec
      (Real.sqrt PT : ℂ) • ((‖WithLp.toLp 2 w‖⁻¹ : ℝ) : ℂ) • (prefixSelectMat1 (μ × ν) *ᵥ w) := by
  ext ⟨j, i⟩
  rfl

private lemma euclidNormSq_split_prefix1 {α : Type*} [Fintype α] [DecidableEq α]
    (w : α ⊕ Unit → ℂ) :
    ‖WithLp.toLp 2 w‖ ^ 2 =
      ‖WithLp.toLp 2 (prefixSelectMat1 α *ᵥ w)‖ ^ 2 + ‖w (Sum.inr ())‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq]
  have h1 : (∑ p : α, ‖(WithLp.toLp 2 w) (Sum.inl p)‖ ^ 2) =
      ∑ p : α, ‖(WithLp.toLp 2 (prefixSelectMat1 α *ᵥ w)) p‖ ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by
      change ‖w (Sum.inl p)‖ ^ 2 = ‖(prefixSelectMat1 α *ᵥ w) p‖ ^ 2
      rw [prefixSelectMat1_mulVec]
  have hu : (∑ u : Unit, ‖(WithLp.toLp 2 w) (Sum.inr u)‖ ^ 2) = ‖w (Sum.inr ())‖ ^ 2 := by
    simp
  rw [h1, hu]

/-- Exact squared-Frobenius-norm ratio for `powerIterStepP` (`\eqref{St26}`):
for `0 ≤ P_T`, `‖P_j^{(t+1)}‖_F^2 = P_T * (‖\tilde{I} w‖_2^2 / ‖w‖_2^2)`. -/
theorem frobenius_norm_sq_powerIterStepP_eq_mul_ratio {ν μ : Type*} [Fintype ν] [Fintype μ]
    [DecidableEq μ] [DecidableEq ν] {PT : ℝ} (hPT : 0 ≤ PT)
    (B : Matrix ((μ × ν) ⊕ Unit) ((μ × ν) ⊕ Unit) ℂ) (Pj : Matrix ν μ ℂ) :
    let w := B *ᵥ barVec Pj.vec
    ‖powerIterStepP PT B Pj‖ ^ 2 =
      PT * (‖WithLp.toLp 2 (prefixSelectMat1 (μ × ν) *ᵥ w)‖ ^ 2 / ‖WithLp.toLp 2 w‖ ^ 2) := by
  intro w
  rw [frobenius_norm_sq_eq_euclidNormSq_vec, powerIterStepP_vec]
  change ‖WithLp.toLp 2 ((Real.sqrt PT : ℂ) • ((‖WithLp.toLp 2 w‖⁻¹ : ℝ) : ℂ) •
    (prefixSelectMat1 (μ × ν) *ᵥ w))‖ ^ 2 = _
  rw [norm_sq_scale_vec hPT]
  ring

/-- Upper bound `‖P_j^{(t+1)}‖_F^2 ≤ P_T` for `0 ≤ P_T` (`\eqref{St26}`). -/
theorem frobenius_norm_sq_powerIterStepP_le {ν μ : Type*} [Fintype ν] [Fintype μ]
    [DecidableEq μ] [DecidableEq ν] {PT : ℝ} (hPT : 0 ≤ PT)
    (B : Matrix ((μ × ν) ⊕ Unit) ((μ × ν) ⊕ Unit) ℂ) (Pj : Matrix ν μ ℂ) :
    ‖powerIterStepP PT B Pj‖ ^ 2 ≤ PT := by
  let w := B *ᵥ barVec Pj.vec
  rw [frobenius_norm_sq_powerIterStepP_eq_mul_ratio hPT B Pj]
  have hle : ‖WithLp.toLp 2 (prefixSelectMat1 (μ × ν) *ᵥ w)‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [euclidNormSq_split_prefix1 w]
    linarith [sq_nonneg ‖w (Sum.inr ())‖]
  by_cases hw0 : ‖WithLp.toLp 2 w‖ = 0
  · change PT * (‖WithLp.toLp 2 (prefixSelectMat1 (μ × ν) *ᵥ w)‖ ^ 2 / ‖WithLp.toLp 2 w‖ ^ 2) ≤ PT
    simp [hw0, hPT]
  · have hpos : 0 < ‖WithLp.toLp 2 w‖ ^ 2 := sq_pos_of_ne_zero hw0
    calc PT * (‖WithLp.toLp 2 (prefixSelectMat1 (μ × ν) *ᵥ w)‖ ^ 2 / ‖WithLp.toLp 2 w‖ ^ 2)
        ≤ PT * 1 := by
          gcongr
          exact (div_le_one hpos).mpr hle
      _ = PT := mul_one PT

/-- Normalization before `\tilde{I}` truncation strictly drops below `P_T` whenever `0 < P_T`
and the discarded tail coordinate of `w = B \bar{\tilde{p}}_j` is nonzero (`\eqref{St26}`). -/
theorem frobenius_norm_sq_powerIterStepP_lt_of_tail_ne {ν μ : Type*} [Fintype ν] [Fintype μ]
    [DecidableEq μ] [DecidableEq ν] {PT : ℝ} (hPT : 0 < PT)
    (B : Matrix ((μ × ν) ⊕ Unit) ((μ × ν) ⊕ Unit) ℂ) (Pj : Matrix ν μ ℂ)
    (htail : (B *ᵥ barVec Pj.vec) (Sum.inr ()) ≠ 0) :
    ‖powerIterStepP PT B Pj‖ ^ 2 < PT := by
  let w := B *ᵥ barVec Pj.vec
  rw [frobenius_norm_sq_powerIterStepP_eq_mul_ratio hPT.le B Pj]
  have htail_pos : 0 < ‖w (Sum.inr ())‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr htail)
  have hlt : ‖WithLp.toLp 2 (prefixSelectMat1 (μ × ν) *ᵥ w)‖ ^ 2 < ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [euclidNormSq_split_prefix1 w]
    linarith
  have hwpos : 0 < ‖WithLp.toLp 2 w‖ ^ 2 := lt_of_le_of_lt (sq_nonneg _) hlt
  calc PT * (‖WithLp.toLp 2 (prefixSelectMat1 (μ × ν) *ᵥ w)‖ ^ 2 / ‖WithLp.toLp 2 w‖ ^ 2)
      < PT * 1 := mul_lt_mul_of_pos_left ((div_lt_one hwpos).mpr hlt) hPT
    _ = PT := mul_one PT

/-- Outer algorithm stopping criterion `|SNR_T^{(t)} - SNR_T^{(t-1)}| ≤ ε`
(`ICASSP_2023.tex:458`). -/
def isacStoppingMet (snrCurr snrPrev eps : ℝ) : Prop :=
  |snrCurr - snrPrev| ≤ eps

@[simp]
theorem isacStoppingMet_iff (snrCurr snrPrev eps : ℝ) :
    isacStoppingMet snrCurr snrPrev eps ↔ |snrCurr - snrPrev| ≤ eps := by
  rfl

end PrecoderAlgorithm

end Papers.arxiv_2303_05701
