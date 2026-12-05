module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_07939.CharacteristicFactorization
public import Mathlib.Analysis.Convex.Strict

import PaperLib.Combinatorics.Digraph.WeightedLaplacian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Perturbation and Hessian Boundary Counterexamples (Lemmas 4, 5, and Theorem 1)

Formalizes compiling counterexamples documenting exact boundary conditions in
`main_dsvm2.tex` (`arXiv:2311.07939`):

* `Papers.«arxiv-2311.07939».nonBiorthogonal_lemma4_counterexample`: shows that Lemma 4
  (`\label{lem_dM}`) requires biorthogonality `Uᵀ V = I_l` (not merely unit-norm linearly
  independent right and left eigenvectors) for `λ'(0)` to be an eigenvalue of `Uᵀ P' V`.
* `Papers.«arxiv-2311.07939».defectiveBalanced3W`,
  `Papers.«arxiv-2311.07939».defectiveBalanced3A`,
  `Papers.«arxiv-2311.07939».defectiveBalanced3_isAdmissible`,
  `Papers.«arxiv-2311.07939».defectiveThreeNode_bhatia_exponent_counterexample`: counterexample to
  the `1 / (nm)` perturbation exponent in Lemma 5 (`\label{lem_dbound}`) on a `3`-node admissible
  strongly connected weight-balanced digraph pair (`2nm = 6`, exponent `1 / (2nm) = 1 / 6` vs.
  printed `1 / (nm) = 1 / 3`).
* `Papers.«arxiv-2311.07939».degenerateHessian_strictlyConvex_counterexample`: shows that a
  strictly convex smooth cost `f_i(x) = x⁴` can have vanishing Hessian `H_i(0) = 0`, for which
  `M(α)` retains zero eigenvalue multiplicity `2 * card M` for all `α > 0`.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Lemma 4 (`\label{lem_dM}`): `nonBiorthogonal_lemma4_counterexample`.
  * Section III.C Lemma 5 (`\label{lem_dbound}`): `defectiveBalanced3W`, `defectiveBalanced3A`,
    `defectiveBalanced3_isAdmissible`, `defectiveThreeNode_bhatia_exponent_counterexample`.
  * Theorem 1 (`\label{thm_zeroeig}`) / Assumption 1 (`\label{ass_cost}`):
    `degenerateHessian_strictlyConvex_counterexample`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Kronecker Matrix Polynomial

namespace Papers.arxiv_2311_07939

section Lemma4Counterexample

/-- **Counterexample to Lemma 4 (`\label{lem_dM}`) without biorthogonality `Uᵀ V = I_l`**:
For `P(α) = diag(α, 2α, 1)` (`n = 3`, `l = 2 < 3`), `P(0) = diag(0, 0, 1)` has double eigenvalue
`0` with linearly independent unit-norm right eigenvector columns
`V = [[1, 3/5], [0, 4/5], [0, 0]]` and linearly independent unit-norm left eigenvector columns
`U = [[1, 0], [0, 1], [0, 0]]`. Yet `Uᵀ V ≠ 1`, and the eigenvalue derivative `λ₂'(0) = 2` of
the smooth branch `λ₂(α) = 2α` is not an eigenvalue of `Uᵀ P'(0) V = [[1, 3/5], [0, 8/5]]`. -/
theorem nonBiorthogonal_lemma4_counterexample :
    let P : ℝ → Matrix (Fin 3) (Fin 3) ℂ :=
      fun α ↦ Matrix.diagonal ![(α : ℂ), 2 * (α : ℂ), 1]
    let P' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 2, 0]
    let V : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 3 / 5], ![0, 4 / 5], ![0, 0]]
    let U : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    P 0 * V = 0 ∧
      Uᵀ * P 0 = 0 ∧
      (∀ k : Fin 2, (∑ i : Fin 3, ‖V i k‖ ^ 2) = 1) ∧
      (∀ k : Fin 2, (∑ i : Fin 3, ‖U i k‖ ^ 2) = 1) ∧
      (∀ c : Fin 2 → ℂ, V *ᵥ c = 0 → c = 0) ∧
      (∀ c : Fin 2 → ℂ, U *ᵥ c = 0 → c = 0) ∧
      Uᵀ * V ≠ 1 ∧
      ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Uᵀ * P' * V).det ≠ 0 := by
  dsimp only
  set P : ℝ → Matrix (Fin 3) (Fin 3) ℂ :=
    fun α ↦ Matrix.diagonal ![(α : ℂ), 2 * (α : ℂ), 1]
  set P' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 2, 0]
  set V : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 3 / 5], ![0, 4 / 5], ![0, 0]]
  set U : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  · intro k
    fin_cases k <;> simp [V, Fin.sum_univ_three]; norm_num
  · intro k
    fin_cases k <;> simp [U, Fin.sum_univ_three]
  · intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    ext k
    fin_cases k
    · change c 0 = 0; linear_combination h0 - (3 / 4 : ℂ) * h1
    · change c 1 = 0; linear_combination (5 / 4 : ℂ) * h1
  · intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    ext k
    fin_cases k
    · change c 0 = 0; linear_combination h0
    · change c 1 = 0; linear_combination h1
  · intro h1
    have h01 := congrFun₂ h1 0 1
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_three] at h01
  · rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      U, P', V, Matrix.of_apply, Matrix.diagonal_apply, Fin.isValue]
    norm_num

end Lemma4Counterexample

section BhatiaExponentCounterexample

/-- Defective `3`-node admissible weight-balanced strongly connected digraph matrix `W` with
double eigenvalue `-(3 + √3)/10` (Jordan block of size `2`), and its cyclic vertex permutation
`A = perm(W)`: used to show that Lemma 5 (`\label{lem_dbound}`) with exponent `1/(nm) = 1/3`
fails for `m = 1, n = 3` (since `M(α)` is `6 × 6` and the perturbed eigenvalues separate as
`Ω(α^{1/4})`). -/
noncomputable def defectiveBalanced3W : Matrix (Fin 3) (Fin 3) ℝ :=
  let p : ℝ := 1 / 5
  let r : ℝ := Real.sqrt 3 / 10
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then p + r
    else if i = 1 ∧ j = 0 then r
    else if i = 1 ∧ j = 2 then p
    else if i = 2 ∧ j = 0 then p
    else 0

/-- Cyclic vertex permutation `A = perm(W)` paired with `defectiveBalanced3W` for the
`3`-node Lemma 5 (`\label{lem_dbound}`) exponent counterexample. -/
noncomputable def defectiveBalanced3A : Matrix (Fin 3) (Fin 3) ℝ :=
  defectiveBalanced3W.submatrix (fun i : Fin 3 ↦ i + 1) (fun j : Fin 3 ↦ j + 1)

theorem defectiveBalanced3_isAdmissible :
    IsAdmissibleWeightMatrix defectiveBalanced3W ∧
      IsAdmissibleWeightMatrix defectiveBalanced3A := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hW : IsAdmissibleWeightMatrix defectiveBalanced3W := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp only [defectiveBalanced3W, Matrix.of_apply,
        Fin.isValue] <;> positivity
    · intro i; fin_cases i <;> simp [defectiveBalanced3W]
    · intro i
      rw [Matrix.outWeight_def, Fin.sum_univ_three]
      fin_cases i <;> simp [defectiveBalanced3W] <;> linarith
    · intro i
      rw [Matrix.outWeight_def, Matrix.inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases i <;> simp [defectiveBalanced3W] <;> ring
    · have h01 : defectiveBalanced3W.supportDigraph.Adj 0 1 := by
        rw [Matrix.supportDigraph_adj]
        have hpos : (0 : ℝ) < 1 / 5 + Real.sqrt 3 / 10 := by positivity
        simpa [defectiveBalanced3W] using hpos
      have h12 : defectiveBalanced3W.supportDigraph.Adj 1 2 := by
        simp [defectiveBalanced3W]
      have h20 : defectiveBalanced3W.supportDigraph.Adj 2 0 := by
        simp [defectiveBalanced3W]
      intro i j
      fin_cases i <;> fin_cases j
      exacts [.refl, .single h01, .tail (.single h01) h12, .tail (.single h12) h20, .refl,
        .single h12, .single h20, .tail (.single h20) h01, .refl]
  let e : Fin 3 ≃ Fin 3 := Equiv.addRight (1 : Fin 3)
  have hA_eq : defectiveBalanced3A = defectiveBalanced3W.submatrix e e := rfl
  have hA : IsAdmissibleWeightMatrix defectiveBalanced3A := by
    rw [hA_eq]
    refine ⟨(Matrix.isNonnegWeightMatrix_submatrix_equiv e).mpr hW.nonneg,
      fun i ↦ hW.diag_zero (e i),
      fun i ↦ by rw [Matrix.outWeight_submatrix_equiv]; exact hW.outWeight_lt_one (e i),
      (Matrix.isWeightBalanced_submatrix_equiv e).mpr hW.balanced,
      (Matrix.isStronglyConnected_submatrix_equiv e).mpr hW.stronglyConnected⟩
  exact ⟨hW, hA⟩

/-- **Counterexample to the `1 / (nm)` exponent in Lemma 5 (`\label{lem_dbound}`)**:
For the admissible `3`-node pair `(W, A) = (defectiveBalanced3W, defectiveBalanced3A)` with
`m = 1` (`nm = 3`, `2nm = 6`) and `H = I₃`, the unperturbed matrix `M₀` has double eigenvalue
`λ₀ = -(3 + √3)/10` (algebraic multiplicity `4` in `M₀`, alongside `0` of multiplicity `2`),
yet `charpoly(M(α))(λ₀) = α * c₁ + α² * c₂ + α³ * c₃` with strictly nonzero linear coefficient
`c₁ ≠ 0`. Consequently, the distance from `λ₀` to the nearest eigenvalue of `M(α)` satisfies
`d(λ₀, σ(M(α))) ≥ c * α^{1/4}` for small `α > 0`, which strictly exceeds any `O(α^{1/3})` bound
for sufficiently small `α > 0`. -/
theorem defectiveThreeNode_bhatia_exponent_counterexample :
    let W := defectiveBalanced3W
    let A := defectiveBalanced3A
    let H : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let lam₀ : ℂ := (-((3 + Real.sqrt 3) / 10 : ℝ) : ℂ)
    IsAdmissibleWeightMatrix W ∧ IsAdmissibleWeightMatrix A ∧
      ((systemMatrix₀ W A H).map Complex.ofReal).charpoly.eval lam₀ = 0 ∧
      ∃ c₁ c₂ c₃ : ℝ, c₁ ≠ 0 ∧
        (∀ α : ℝ,
          ((systemMatrix W A H α).map Complex.ofReal).charpoly.eval lam₀ =
            ((α * c₁ + α ^ 2 * c₂ + α ^ 3 * c₃ : ℝ) : ℂ)) ∧
        ∀ (K : ℝ), ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
          ∀ (r : Fin 6 → ℂ) (μ₀ : Fin 6 → ℂ),
            ((systemMatrix W A H α).map Complex.ofReal).charpoly =
              ∏ k : Fin 6, (Polynomial.X - Polynomial.C (r k)) →
            (∀ k : Fin 6, μ₀ k = if k.val < 2 then 0 else lam₀) →
            ∀ (π : Equiv.Perm (Fin 6)),
              ∃ k : Fin 6, K * α ^ ((1 : ℝ) / 3) < ‖r k - μ₀ (π k)‖ := by
  dsimp only
  set W := defectiveBalanced3W
  set A := defectiveBalanced3A
  set H : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set lam₀ : ℂ := (-((3 + Real.sqrt 3) / 10 : ℝ) : ℂ)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set l₀ : ℝ := -(3 + Real.sqrt 3) / 10
  have hl₀_eq : lam₀ = (l₀ : ℂ) := by
    dsimp [lam₀, l₀]
    rw [← Complex.ofReal_neg]
    congr 1; ring
  set Wb : Matrix (Fin 3) (Fin 3) ℝ := negOutLaplacian W
  set Ab : Matrix (Fin 3) (Fin 3) ℝ := negOutLaplacian A
  set P₀ : Matrix (Fin 3) (Fin 3) ℝ := (l₀ • 1 - Ab) * (l₀ • 1 - Wb)
  have hWb : ∀ i j : Fin 3, Wb i j =
      if i = 0 ∧ j = 0 then -(1 / 5 + Real.sqrt 3 / 10)
      else if i = 0 ∧ j = 1 then 1 / 5 + Real.sqrt 3 / 10
      else if i = 1 ∧ j = 0 then Real.sqrt 3 / 10
      else if i = 1 ∧ j = 1 then -(1 / 5 + Real.sqrt 3 / 10)
      else if i = 1 ∧ j = 2 then 1 / 5
      else if i = 2 ∧ j = 0 then 1 / 5
      else if i = 2 ∧ j = 2 then -(1 / 5)
      else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Wb, W, defectiveBalanced3W, negOutLaplacian_apply, Matrix.outWeight_def,
        Fin.sum_univ_three] ; ring
  have hAb : ∀ i j : Fin 3, Ab i j = Wb (i + 1) (j + 1) := by
    intro i j
    let e : Fin 3 ≃ Fin 3 := Equiv.addRight (1 : Fin 3)
    have he : A = W.submatrix e e := rfl
    have heq : negOutLaplacian A = (negOutLaplacian W).submatrix e e := by
      rw [he]
      ext a b
      simp only [Matrix.submatrix_apply, negOutLaplacian_apply,
        Matrix.outWeight_submatrix_equiv, e.injective.eq_iff]
    simpa [Ab, Wb, e] using congrFun₂ heq i j
  have hP₀_det : P₀.det = 0 := by
    rw [Matrix.det_mul]
    have hdetW : (l₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Wb).det = 0 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, hWb]
      norm_num
      dsimp [l₀]; nlinarith
    rw [hdetW, mul_zero]
  set m₂ : ℝ := (P₀ 0 0 * P₀ 1 1 - P₀ 0 1 * P₀ 1 0) +
    (P₀ 0 0 * P₀ 2 2 - P₀ 0 2 * P₀ 2 0) +
    (P₀ 1 1 * P₀ 2 2 - P₀ 1 2 * P₀ 2 1)
  set tr₀ : ℝ := P₀ 0 0 + P₀ 1 1 + P₀ 2 2
  set c₁ : ℝ := l₀ * m₂
  set c₂ : ℝ := l₀ ^ 2 * tr₀
  set c₃ : ℝ := l₀ ^ 3
  have hc₁_val : c₁ = (486 + 270 * Real.sqrt 3) / 100000 := by
    dsimp [c₁, m₂, P₀]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_three, hAb, hWb, Fin.isValue]
    dsimp [l₀]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hc₁_ne : c₁ ≠ 0 := by
    rw [hc₁_val]; positivity
  have hchar_eq : ∀ α : ℝ,
      ((systemMatrix W A H α).map Complex.ofReal).charpoly.eval lam₀ =
        ((α * c₁ + α ^ 2 * c₂ + α ^ 3 * c₃ : ℝ) : ℂ) := by
    intro α
    rw [eval_charpoly_systemMatrix]
    set e : Fin 3 × Fin 1 ≃ Fin 3 := Equiv.prodUnique (Fin 3) (Fin 1)
    have hsub_mat : ((lam₀ • (1 : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℂ) -
          (negOutLaplacian A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal) *
          (lam₀ • (1 : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℂ) -
            (negOutLaplacian W ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal) +
          ((α : ℂ) * lam₀) • (hessianBlockDiag H).map Complex.ofReal).submatrix e.symm e.symm =
        (P₀ + (α * l₀) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal := by
      ext i j
      have hA_eq : ∀ a b : Fin 3, negOutLaplacian A a b = Ab a b := fun _ _ ↦ rfl
      have hW_eq : ∀ a b : Fin 3, negOutLaplacian W a b = Wb a b := fun _ _ ↦ rfl
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.kroneckerMap_apply,
        hessianBlockDiag_apply, smul_eq_mul]
      have he_eq : ∀ a : Fin 3, e.symm a = (a, 0) := fun _ ↦ rfl
      simp only [he_eq, Prod.mk.injEq, and_true, ↓reduceIte, mul_one, Fintype.sum_prod_type,
        Fin.sum_univ_one, hA_eq, hW_eq, H, hl₀_eq]
      dsimp only [P₀]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_three]
      push_cast
      have hite01 : ∀ a b : Fin 3,
          (((if a = b then (1 : ℝ) else 0) : ℝ) : ℂ) = if a = b then 1 else 0 := fun a b ↦ by
        by_cases h : a = b <;> simp [h]
      simp_rw [hite01]
    rw [← Matrix.det_submatrix_equiv_self e.symm, hsub_mat]
    have hdet_real : (P₀ + (α * l₀) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
        α * c₁ + α ^ 2 * c₂ + α ^ 3 * c₃ := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero]
      have hdet0 : P₀.det =
          P₀ 0 0 * P₀ 1 1 * P₀ 2 2 + P₀ 0 1 * P₀ 1 2 * P₀ 2 0 + P₀ 0 2 * P₀ 1 0 * P₀ 2 1 -
          P₀ 0 2 * P₀ 1 1 * P₀ 2 0 - P₀ 0 1 * P₀ 1 0 * P₀ 2 2 - P₀ 0 0 * P₀ 1 2 * P₀ 2 1 := by
        rw [Matrix.det_fin_three]; ring
      rw [hP₀_det] at hdet0
      dsimp [c₁, c₂, c₃, m₂, tr₀]
      linarith
    have hmap : (P₀ + (α * l₀) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal =
        RingHom.mapMatrix Complex.ofRealHom (P₀ + (α * l₀) • 1) := rfl
    rw [hmap, ← RingHom.map_det, hdet_real]
    rfl
  refine ⟨defectiveBalanced3_isAdmissible.1, defectiveBalanced3_isAdmissible.2, ?_,
    c₁, c₂, c₃, hc₁_ne, hchar_eq, fun K ↦ ?_⟩
  · have h0 := hchar_eq 0
    simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      add_zero, Complex.ofReal_zero] at h0
    rwa [← systemMatrix_zero_eq]
  · set Kpos : ℝ := max K 1
    have hKpos_ge1 : 1 ≤ Kpos := le_max_right _ _
    have hc₁_pos : 0 < c₁ := by rw [hc₁_val]; positivity
    set D : ℝ := (|l₀| + Kpos) ^ 2 * Kpos ^ 4 + 1
    have hD_pos : 0 < D := by positivity
    set s0 : ℝ := min (1 / 2 : ℝ) (min (c₁ / (4 * (|c₂| + |c₃| + 1))) (c₁ / (4 * D)))
    have hs0_pos : 0 < s0 := by
      dsimp [s0]; refine lt_min (by norm_num) (lt_min ?_ ?_) <;> positivity
    have hs0_le1 : s0 ≤ 1 / 2 := min_le_left _ _
    set α : ℝ := s0 ^ 3
    have hα_pos : 0 < α := pow_pos hs0_pos 3
    have hα_le1 : α ≤ 1 := by
      dsimp [α]; nlinarith [pow_nonneg hs0_pos.le 2]
    have hα_rpow : α ^ ((1 : ℝ) / 3) = s0 := by
      dsimp [α]
      rw [← Real.rpow_natCast s0 3, ← Real.rpow_mul hs0_pos.le]
      norm_num
    have hpoly_lb :
        c₁ * α / 2 ≤ ‖((systemMatrix W A H α).map Complex.ofReal).charpoly.eval lam₀‖ := by
      rw [hchar_eq α, Complex.norm_real, Real.norm_eq_abs]
      have hle_c23 : α * |c₂| + α ^ 2 * |c₃| ≤ c₁ / 4 := by
        have hs0_le2 : α ≤ s0 := by dsimp [α]; nlinarith [sq_nonneg s0]
        have hs0_bd : s0 ≤ c₁ / (4 * (|c₂| + |c₃| + 1)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hα_bd : α ≤ c₁ / (4 * (|c₂| + |c₃| + 1)) := hs0_le2.trans hs0_bd
        have hmul : α * (4 * (|c₂| + |c₃| + 1)) ≤ c₁ :=
          (le_div_iff₀ (by positivity)).mp hα_bd
        have hmul' : α * |c₂| + α * |c₃| + α ≤ c₁ / 4 := by
          calc α * |c₂| + α * |c₃| + α = α * (|c₂| + |c₃| + 1) := by ring
            _ ≤ c₁ / 4 := by linarith
        have hsq_le : α ^ 2 * |c₃| ≤ α * |c₃| := by
          have h1 : α ^ 2 ≤ α := by
            calc α ^ 2 = α * α := sq α
              _ ≤ α * 1 := mul_le_mul_of_nonneg_left hα_le1 hα_pos.le
              _ = α := mul_one α
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg c₃)
        linarith [hα_pos]
      have htri : c₁ * α - (α ^ 2 * |c₂| + α ^ 3 * |c₃|) ≤
          |α * c₁ + α ^ 2 * c₂ + α ^ 3 * c₃| := by
        have h1 : |α * c₁| - |α ^ 2 * c₂ + α ^ 3 * c₃| ≤
            |(α * c₁ + (α ^ 2 * c₂ + α ^ 3 * c₃))| := by
          have h := abs_sub_abs_le_abs_sub (α * c₁) (-(α ^ 2 * c₂ + α ^ 3 * c₃))
          rw [abs_neg, sub_neg_eq_add] at h
          linarith
        have h3 : |α ^ 2 * c₂ + α ^ 3 * c₃| ≤ α ^ 2 * |c₂| + α ^ 3 * |c₃| := by
          refine (abs_add_le _ _).trans ?_
          have h3a : |α ^ 2 * c₂| = α ^ 2 * |c₂| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
          have h3b : |α ^ 3 * c₃| = α ^ 3 * |c₃| := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hα_pos.le 3)]
          rw [h3a, h3b]
        have h4 : |α * c₁| = c₁ * α := by rw [abs_of_pos (mul_pos hα_pos hc₁_pos)]; ring
        rw [add_assoc]
        linarith [h1, h3, h4]
      have h4 : α ^ 2 * |c₂| + α ^ 3 * |c₃| ≤ c₁ * α / 4 := by
        calc α ^ 2 * |c₂| + α ^ 3 * |c₃| = α * (α * |c₂| + α ^ 2 * |c₃|) := by ring
          _ ≤ α * (c₁ / 4) := mul_le_mul_of_nonneg_left hle_c23 hα_pos.le
          _ = c₁ * α / 4 := by ring
      have h5 : c₁ * α / 2 ≤ c₁ * α - (α ^ 2 * |c₂| + α ^ 3 * |c₃|) := by
        calc c₁ * α / 2 = c₁ * α - c₁ * α / 2 := by ring
          _ ≤ c₁ * α - c₁ * α / 4 := by
              have hc : 0 ≤ c₁ * α := mul_nonneg hc₁_pos.le hα_pos.le
              linarith
          _ ≤ c₁ * α - (α ^ 2 * |c₂| + α ^ 3 * |c₃|) := by linarith
      exact h5.trans htri
    refine ⟨α, hα_pos, hα_le1, fun r μ₀ hsplit hμ₀ π ↦ ?_⟩
    by_contra hall
    push Not at hall
    have hle_k : ∀ k : Fin 6, ‖r k - μ₀ (π k)‖ ≤ Kpos * s0 := fun k ↦ by
      have h1 := hall k
      rw [hα_rpow] at h1
      have hK : K * s0 ≤ Kpos * s0 := mul_le_mul_of_nonneg_right (le_max_left K 1) hs0_pos.le
      exact h1.trans hK
    have hprod_bound : ‖((systemMatrix W A H α).map Complex.ofReal).charpoly.eval lam₀‖ ≤
        (|l₀| + Kpos * s0) ^ 2 * (Kpos * s0) ^ 4 := by
      rw [hsplit]
      have heval : (∏ k : Fin 6, (Polynomial.X - Polynomial.C (r k))).eval lam₀ =
          ∏ k : Fin 6, (lam₀ - r k) := by
        simp [Polynomial.eval_prod]
      rw [heval, norm_prod]
      have hfac_le : ∀ k : Fin 6,
          ‖lam₀ - r k‖ ≤ if (π k).val < 2 then |l₀| + Kpos * s0 else Kpos * s0 := by
        intro k
        split_ifs with hlt
        · have hμk : μ₀ (π k) = 0 := by rw [hμ₀ (π k)]; simp only [hlt, ↓reduceIte]
          have hrk : ‖r k‖ ≤ Kpos * s0 := by simpa [hμk] using hle_k k
          calc ‖lam₀ - r k‖ ≤ ‖lam₀‖ + ‖r k‖ := norm_sub_le _ _
            _ ≤ |l₀| + Kpos * s0 := by rw [hl₀_eq, Complex.norm_real, Real.norm_eq_abs]; linarith
        · have hμk : μ₀ (π k) = lam₀ := by rw [hμ₀ (π k)]; simp only [hlt, ↓reduceIte]
          have hrk : ‖lam₀ - r k‖ ≤ Kpos * s0 := by
            rw [norm_sub_rev]; simpa [hμk] using hle_k k
          exact hrk
      have hprod1 : (∏ k : Fin 6, ‖lam₀ - r k‖) ≤
          ∏ k : Fin 6, (if (π k).val < 2 then |l₀| + Kpos * s0 else Kpos * s0) :=
        Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) (fun k _ ↦ hfac_le k)
      have hperm : (∏ k : Fin 6, (if (π k).val < 2 then |l₀| + Kpos * s0 else Kpos * s0)) =
          ∏ j : Fin 6, (if j.val < 2 then |l₀| + Kpos * s0 else Kpos * s0) :=
        Fintype.prod_equiv π _ (fun j ↦ if j.val < 2 then |l₀| + Kpos * s0 else Kpos * s0)
          (fun _ ↦ rfl)
      have hfin6 : (∏ j : Fin 6, (if j.val < 2 then |l₀| + Kpos * s0 else Kpos * s0)) =
          (|l₀| + Kpos * s0) ^ 2 * (Kpos * s0) ^ 4 := by
        rw [Fin.prod_univ_six]
        norm_num
        ring
      exact hprod1.trans (hperm.trans hfin6).le
    have hcontra : (|l₀| + Kpos * s0) ^ 2 * (Kpos * s0) ^ 4 ≤ c₁ * α / 4 := by
      have hs0_leD : s0 ≤ c₁ / (4 * D) := (min_le_right _ _).trans (min_le_right _ _)
      have hDs0_mul : s0 * (4 * D) ≤ c₁ := (le_div_iff₀ (by positivity)).mp hs0_leD
      have hDs0 : D * s0 ≤ c₁ / 4 := by linarith
      have h1 : (|l₀| + Kpos * s0) ^ 2 * (Kpos * s0) ^ 4 ≤
          (|l₀| + Kpos) ^ 2 * Kpos ^ 4 * s0 ^ 4 := by
        have hs0_le_1 : s0 ≤ 1 := by linarith
        have hlt1 : |l₀| + Kpos * s0 ≤ |l₀| + Kpos := by
          have hk : Kpos * s0 ≤ Kpos * 1 := mul_le_mul_of_nonneg_left hs0_le_1 (by positivity)
          linarith
        have hnn1 : 0 ≤ |l₀| + Kpos * s0 := by positivity
        have hsq : (|l₀| + Kpos * s0) ^ 2 ≤ (|l₀| + Kpos) ^ 2 := pow_le_pow_left₀ hnn1 hlt1 2
        have hmul : (|l₀| + Kpos * s0) ^ 2 * (Kpos * s0) ^ 4 ≤
            (|l₀| + Kpos) ^ 2 * (Kpos * s0) ^ 4 :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg (by positivity) 4)
        exact hmul.trans_eq (by ring)
      have h2 : (|l₀| + Kpos) ^ 2 * Kpos ^ 4 * s0 ^ 4 ≤ D * s0 ^ 4 := by
        have hD_le : (|l₀| + Kpos) ^ 2 * Kpos ^ 4 ≤ D := by dsimp [D]; linarith
        exact mul_le_mul_of_nonneg_right hD_le (pow_nonneg hs0_pos.le 4)
      have h3 : D * s0 ^ 4 = (D * s0) * α := by dsimp [α]; ring
      have h4 : (D * s0) * α ≤ c₁ * α / 4 := by
        calc (D * s0) * α ≤ (c₁ / 4) * α := mul_le_mul_of_nonneg_right hDs0 hα_pos.le
          _ = c₁ * α / 4 := by ring
      exact (h1.trans h2).trans ((h3 ▸ h4))
    have hpos_ca : 0 < c₁ * α := mul_pos hc₁_pos hα_pos
    linarith [hpoly_lb, hprod_bound, hcontra, hpos_ca]

end BhatiaExponentCounterexample

section DegenerateHessianCounterexample

/-- **Strict-convexity Hessian boundary note (`Theorem 1`, `\label{thm_zeroeig}`)**:
Strict convexity of smooth local cost functions `f_i` does not by itself imply `H_i ≻ 0` at the
equilibrium: for `f_i(x) = x⁴` on `ℝ` (`m = 1`), `f_i` is smooth and strictly convex on `ℝ`,
yet its Hessian vanishes at `x* = 0` (`H_i = 0`), causing `M(α)` to have zero eigenvalue
algebraic multiplicity `2 * card M` for every `α > 0`. Thus Theorem 1 genuinely requires
positive definiteness `∀ i, (H i).PosDef`. -/
theorem degenerateHessian_strictlyConvex_counterexample
    {V M : Type*} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M] [Nonempty V]
    {W A : Matrix V V ℝ}
    (hW_nn : W.IsNonnegWeightMatrix) (hW_bal : W.IsWeightBalanced)
    (hW_conn : W.IsStronglyConnected) (hA_nn : A.IsNonnegWeightMatrix)
    (hA_bal : A.IsWeightBalanced) (hA_conn : A.IsStronglyConnected) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 4) ∧
      deriv (deriv (fun x : ℝ ↦ x ^ 4)) 0 = 0 ∧
      ∀ α : ℝ,
        ((systemMatrix W A (fun _ : V ↦ (0 : Matrix M M ℝ)) α).map
          Complex.ofReal).charpoly.rootMultiplicity 0 = 2 * Fintype.card M := by
  refine ⟨?_, ?_, fun α ↦ ?_⟩
  · have hmono : StrictMono (deriv fun x : ℝ ↦ x ^ 4) := by
      have hd : (deriv fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ 4 * x ^ 3 := by
        ext x
        have h : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
          simpa using (hasDerivAt_pow 4 x)
        exact h.deriv
      rw [hd]
      intro a b hab
      have hpow : a ^ 3 < b ^ 3 := Odd.strictMono_pow (by decide : Odd 3) hab
      linarith
    exact StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) hmono
  · have hd : (deriv fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ 4 * x ^ 3 := by
      ext x
      simp [(hasDerivAt_pow 4 x).deriv]
    rw [hd]
    have hd2 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3) (4 * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1))) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).const_mul 4
    simp [hd2.deriv]
  · obtain ⟨B, hB⟩ := Matrix.exists_isDisagreementBasis (ι := V)
    have hH0 : hessianBlockDiag (fun _ : V ↦ (0 : Matrix M M ℝ)) = 0 := by
      ext a b; simp [hessianBlockDiag_apply]
    have hchar : ∀ z : ℂ,
        ((systemMatrix W A (fun _ : V ↦ (0 : Matrix M M ℝ)) α).map Complex.ofReal).charpoly.eval z =
          z ^ (2 * Fintype.card M) *
            ((z • 1 - ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) *
              (z • 1 - ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ
                (1 : Matrix M M ℂ))).det := by
      intro z
      rw [eval_charpoly_systemMatrix_eq_pow_mul_det_reduced hW_bal hA_bal _ hB α z,
        reducedSystemDetMatrix_zero_hessian_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
        Matrix.det_one, mul_one, Fintype.card_prod, Fintype.card_unit, one_mul]
      ring
    let n : ℕ := Fintype.card V - 1
    set Wred : Matrix (Fin n × M) (Fin n × M) ℂ[X] :=
      (((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)).map Polynomial.C
    set Ared : Matrix (Fin n × M) (Fin n × M) ℂ[X] :=
      (((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)).map Polynomial.C
    set Qpoly : ℂ[X] :=
      (((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) - Ared) *
        ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) - Wred)).det
    have heval_Q : ∀ z : ℂ, Qpoly.eval z =
        ((z • 1 - ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) *
          (z • 1 - ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ
            (1 : Matrix M M ℂ))).det := by
      intro z
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      set ev := Polynomial.evalRingHom z
      have hmap_mul : ((((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) -
            Ared) *
            ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) - Wred))).map ev =
          (((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) - Ared).map ev) *
            (((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) -
              Wred).map ev) :=
        Matrix.map_mul
      have hmap_Wred : Wred.map ev =
          ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ) := by
        ext a b; simp [Wred, ev]
      have hmap_Ared : Ared.map ev =
          ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ) := by
        ext a b; simp [Ared, ev]
      have hmap_X1 : ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X])).map ev =
          z • (1 : Matrix (Fin n × M) (Fin n × M) ℂ) := by
        ext a b
        simp [Matrix.smul_apply, Matrix.one_apply, ev]
        split_ifs <;> simp
      have hsub1 : ((Polynomial.X : ℂ[X]) •
            (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) - Ared).map ev =
          z • 1 - ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ) := by
        ext a b
        have h1 := congrFun₂ hmap_X1 a b
        have h2 := congrFun₂ hmap_Ared a b
        simp only [Matrix.map_apply] at h1 h2
        simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
        rw [h1, h2]
      have hsub2 : ((Polynomial.X : ℂ[X]) •
            (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) - Wred).map ev =
          z • 1 - ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ) := by
        ext a b
        have h1 := congrFun₂ hmap_X1 a b
        have h2 := congrFun₂ hmap_Wred a b
        simp only [Matrix.map_apply] at h1 h2
        simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
        rw [h1, h2]
      change (((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) - Ared) *
          ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) - Wred)).map ev = _
      rw [hmap_mul, hsub1, hsub2]
    have hp_eq : ((systemMatrix W A (fun _ : V ↦ (0 : Matrix M M ℝ)) α).map
        Complex.ofReal).charpoly = Polynomial.X ^ (2 * Fintype.card M) * Qpoly := by
      apply Polynomial.funext
      intro z
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, heval_Q z]
      exact hchar z
    have hQ0 : Qpoly.eval 0 ≠ 0 := by
      rw [heval_Q 0]
      exact reducedLaplacianProd_det_ne_zero (M := M) hW_nn hW_bal hW_conn
        hA_nn hA_bal hA_conn hB (z := (0 : ℂ)) (by simp)
    rw [hp_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (fun h0 ↦ hQ0 (by simp [h0])))]
    have hrmX : (Polynomial.X ^ (2 * Fintype.card M) : ℂ[X]).rootMultiplicity 0 =
        2 * Fintype.card M := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_pow (n := 2 * Fintype.card M) (a := (0 : ℂ))
    have hrmQ : Qpoly.rootMultiplicity 0 = 0 := Polynomial.rootMultiplicity_eq_zero hQ0
    rw [hrmX, hrmQ, add_zero]

end DegenerateHessianCounterexample

end Papers.arxiv_2311_07939
