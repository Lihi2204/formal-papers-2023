module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.Cl21
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# `Cl(2, 1)` Logarithm Existence `iff` Theorem, Forbidden Regimes, and Examples 10–11

Formalizes the matrix characterization, non-existence boundary, and worked examples of Section 5
(`sec:Cl21`, `logarithm3D.tex:1221-1409`) of `arXiv:2305.09469`:
* Transport of `NormedSpace.exp` across `cl21EquivMatProd : Cl(2, 1) ≃ₐ[ℝ] M₂(ℝ) × M₂(ℝ)` and
  closed-form `M₂(ℝ)` exponential formulas (`mat2_exp_smul_one`, `mat2_exp_smul_of_sq_eq_neg_one`,
  `mat2_exp_smul_of_sq_eq_one`, `mat2_exp_of_sq_eq_zero`).
* Exact `2 × 2` real matrix exponential characterization `mat2_mem_range_exp_iff`:
  for `s = M.trace / 2` and `V = M - s • 1`,
  `M ∈ Set.range NormedSpace.exp ↔ 0 < M.det ∧ (V.det < 0 → 0 < s) ∧ (V.det = 0 → s < 0 → V = 0)`.
* Exact `Cl(2, 1)` existence theorem `cl21_mem_range_exp_iff` (`A ∈ Set.range NormedSpace.exp ↔
  cl21Exists A`), non-existence corollaries for every forbidden regime (`f_± ≤ 0`,
  `a_±^(2) < 0 ∧ s ≤ 0`, `a_±^(2) = 0 ∧ s ≤ 0 ∧ ¬ D_±`), and explicit refutation of the coupled
  condition `D_paper21` (`exists_D_paper21_not_mem_range_exp`).
* Worked Examples 10 and 11 (`example10_cl21`, `example11_cl21`, `example11_cl21_zero_U`),
  including exact exponential inversion and the repaired `𝓝[>] 0` limit.

## Main declarations

* `cl21EquivMatProd_exp`, `mat2_exp_smul_one`, `mat2_exp_smul_of_sq_eq_neg_one`,
  `mat2_exp_smul_of_sq_eq_one`, `mat2_exp_of_sq_eq_zero`: `M₂(ℝ)` exponential transport.
* `mat2_mem_range_exp_iff`, `cl21_mem_range_exp_iff`: exact real-logarithm existence `iff`.
* `not_mem_range_exp_of_fPlus21_nonpos`, `not_mem_range_exp_of_aPlusSq21_neg`,
  `not_mem_range_exp_of_aPlusSq21_zero`, `exists_D_paper21_not_mem_range_exp`: non-existence.
* `example10_cl21`, `example11_cl21`, `example11_cl21_zero_U`: Examples 10 and 11.

## Source correspondence

Corresponds to Section 5 (`sec:Cl21`, `theorem3`, Example 10, Example 11) of A. Acus and
A. Dargys, `arXiv:2305.09469`.

## Formalization Notes

* Coupled condition `D_paper21` (`logarithm3D.tex:1251, 1269, 1282`):
  `exists_D_paper21_not_mem_range_exp` exhibits a multivector with `f_± > 0` and `D_paper21 A`
  (`D_minus21 A` holds, `¬ D_plus21 A`, `a_+^(2) = 0`, `a₀ + a₁₂₃ = -1 < 0`) that has no real
  logarithm (`A ∉ Set.range NormedSpace.exp`).
* Example 10 (`logarithm3D.tex:1357`): states `f₋ = 144` instead of `f₋ = (7 - 5)² = 4`.
* Example 11 (`logarithm3D.tex:1380`): `2 / √35` in `A_{1,2_+}` is a typo for `1 / (2 √35)`.
* Example 11 (`logarithm3D.tex:1389`): `3 √35 π` in `α₁` is a typo for `2 √35 π`; the repaired
  `α₁ = -(1/20)(5 √3 π - 2 √35 π + 2 √35 β)` matches `log21Reg` and converges to `A` as
  `x → 0⁺`.
* Example 11 (`logarithm3D.tex:1389-1398`): line 1398 states `Û = 0`, whereas `α₁..α₂₃` at lines
  1389–1396 retain `Û = unitBiv21 (5 / 2) 1 (3 / 2)` (`Û² = -1`); both `example11_cl21` (with
  `example11_UM`) and `example11_cl21_zero_U` (with `Û = 0`) converge to `A` as `x → 0⁺`.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti Filter Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

/-! ### Exponential Transport Across `cl21EquivMatProd` and `M₂(ℝ)` Closed Forms -/

section Cl21MatrixTransport

private lemma hpq21_cases_eq : (2 : ℕ) + 1 = 3 := by decide

private theorem coeff0_ofCoeffs' {h1 h2 : (2 : ℕ) + 1 = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff0 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a0 := by
  rw [Subsingleton.elim h1 h2, coeff0_ofCoeffs]

private theorem coeff1_ofCoeffs' {h1 h2 : (2 : ℕ) + 1 = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff1 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a1 := by
  rw [Subsingleton.elim h1 h2, coeff1_ofCoeffs]

private theorem coeff2_ofCoeffs' {h1 h2 : (2 : ℕ) + 1 = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff2 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a2 := by
  rw [Subsingleton.elim h1 h2, coeff2_ofCoeffs]

private theorem coeff3_ofCoeffs' {h1 h2 : (2 : ℕ) + 1 = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff3 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a3 := by
  rw [Subsingleton.elim h1 h2, coeff3_ofCoeffs]

private theorem coeff12_ofCoeffs' {h1 h2 : (2 : ℕ) + 1 = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff12 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a12 := by
  rw [Subsingleton.elim h1 h2, coeff12_ofCoeffs]

private theorem coeff13_ofCoeffs' {h1 h2 : (2 : ℕ) + 1 = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff13 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a13 := by
  rw [Subsingleton.elim h1 h2, coeff13_ofCoeffs]

private theorem coeff23_ofCoeffs' {h1 h2 : (2 : ℕ) + 1 = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff23 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a23 := by
  rw [Subsingleton.elim h1 h2, coeff23_ofCoeffs]

private theorem coeff123_ofCoeffs' {h1 h2 : (2 : ℕ) + 1 = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff123 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a123 := by
  rw [Subsingleton.elim h1 h2, coeff123_ofCoeffs]

private theorem ofCoeffs_eq_canon (h : (2 : ℕ) + 1 = 3) (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    ofCoeffs h a0 a1 a2 a3 a12 a13 a23 a123 =
      ofCoeffs hpq21_cases_eq a0 a1 a2 a3 a12 a13 a23 a123 := by
  rw [Subsingleton.elim h hpq21_cases_eq]

private theorem volI_eq_canon (h : (2 : ℕ) + 1 = 3) :
    volI h = volI hpq21_cases_eq := by
  rw [Subsingleton.elim h hpq21_cases_eq]

private def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private theorem mat2_add {α : Type*} [Add α] (a b c d a' b' c' d' : α) :
    mat2 a b c d + mat2 a' b' c' d' = mat2 (a + a') (b + b') (c + c') (d + d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private theorem mat2_smul {R α : Type*} [SMul R α] (r : R) (a b c d : α) :
    r • mat2 a b c d = mat2 (r • a) (r • b) (r • c) (r • d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private theorem mat2_mul {α : Type*} [Semiring α] (a b c d a' b' c' d' : α) :
    mat2 a b c d * mat2 a' b' c' d' =
      mat2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat2_one {α : Type*} [Zero α] [One α] :
    (1 : Matrix (Fin 2) (Fin 2) α) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private theorem algHom_map_exp {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A]
    [Ring B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    [Algebra ℝ B] [ContinuousSMul ℝ B]
    (f : A →ₐ[ℝ] B) (x : A) :
    f (NormedSpace.exp x) = NormedSpace.exp (f x) := by
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).map f.toAddMonoidHom hf
  change f.toAddMonoidHom (NormedSpace.exp x) = NormedSpace.exp (f x)
  rw [← hsum.tsum_eq, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  congr 1 with n
  change f (((Nat.factorial n : ℝ)⁻¹) • x ^ n) = ((Nat.factorial n : ℝ)⁻¹) • (f x) ^ n
  rw [map_smul, map_pow]

/-- `cl21EquivMatProd` intertwines `NormedSpace.exp` on `Cl(2, 1)` and `M₂(ℝ) × M₂(ℝ)`. -/
theorem cl21EquivMatProd_exp (x : CliffordAlgebra (realCliffordForm 2 1)) :
    cl21EquivMatProd (NormedSpace.exp x) = NormedSpace.exp (cl21EquivMatProd x) :=
  algHom_map_exp cl21EquivMatProd.toAlgHom x

/-- First block projection `(cl21EquivMatProd (exp x)).1 = exp (cl21EquivMatProd x).1`. -/
theorem cl21EquivMatProd_fst_exp (x : CliffordAlgebra (realCliffordForm 2 1)) :
    (cl21EquivMatProd (NormedSpace.exp x)).1 = NormedSpace.exp (cl21EquivMatProd x).1 :=
  algHom_map_exp ((AlgHom.fst ℝ _ _).comp cl21EquivMatProd.toAlgHom) x

/-- Second block projection `(cl21EquivMatProd (exp x)).2 = exp (cl21EquivMatProd x).2`. -/
theorem cl21EquivMatProd_snd_exp (x : CliffordAlgebra (realCliffordForm 2 1)) :
    (cl21EquivMatProd (NormedSpace.exp x)).2 = NormedSpace.exp (cl21EquivMatProd x).2 :=
  algHom_map_exp ((AlgHom.snd ℝ _ _).comp cl21EquivMatProd.toAlgHom) x

private noncomputable def mat2ToCl21 :
    Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] CliffordAlgebra (realCliffordForm 2 1) where
  toFun M := cl21EquivMatProd.symm (M, M)
  map_one' := by
    have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ), (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := rfl
    rw [h1, map_one]
  map_mul' M N := by
    have hmul : (M * N, M * N) = (M, M) * (N, N) := rfl
    rw [hmul, map_mul]
  map_zero' := by
    have h0 : ((0 : Matrix (Fin 2) (Fin 2) ℝ), (0 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := rfl
    rw [h0, map_zero]
  map_add' M N := by
    have hadd : (M + N, M + N) = (M, M) + (N, N) := rfl
    rw [hadd, map_add]
  commutes' r := by
    have hcom : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r,
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r) =
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) r := rfl
    rw [hcom, AlgEquiv.commutes]

private theorem fst_cl21EquivMatProd_mat2ToCl21 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (cl21EquivMatProd (mat2ToCl21 M)).1 = M := by
  simp [mat2ToCl21]

/-- Exponential of a real scalar multiple of the `2 × 2` identity matrix. -/
theorem mat2_exp_smul_one (r : ℝ) :
    NormedSpace.exp (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h1 : r • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (cl21EquivMatProd (r • (1 : CliffordAlgebra (realCliffordForm 2 1)))).1 := by
    simp
  rw [h1, ← cl21EquivMatProd_fst_exp, NormedSpace.exp_real_smul_one r]
  simp

/-- Closed-form exponential for a `2 × 2` real matrix `U` with `U * U = -1`. -/
theorem mat2_exp_smul_of_sq_eq_neg_one {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U * U = -1)
    (θ : ℝ) :
    NormedSpace.exp (θ • U) =
      Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • U := by
  have hsq : mat2ToCl21 U * mat2ToCl21 U = -1 := by
    rw [← map_mul, hU, map_neg, map_one]
  have hcl := exp_smul_of_sq_eq_neg_one hsq θ
  have hfst := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ p.1)
    (congrArg cl21EquivMatProd hcl)
  rw [cl21EquivMatProd_fst_exp] at hfst
  simpa [fst_cl21EquivMatProd_mat2ToCl21] using hfst

/-- Closed-form exponential for a `2 × 2` real matrix `U` with `U * U = 1`. -/
theorem mat2_exp_smul_of_sq_eq_one {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U * U = 1) (θ : ℝ) :
    NormedSpace.exp (θ • U) =
      Real.cosh θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sinh θ • U := by
  have hsq : mat2ToCl21 U * mat2ToCl21 U = 1 := by
    rw [← map_mul, hU, map_one]
  have hcl := exp_smul_of_sq_eq_one hsq θ
  have hfst := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ p.1)
    (congrArg cl21EquivMatProd hcl)
  rw [cl21EquivMatProd_fst_exp] at hfst
  simpa [fst_cl21EquivMatProd_mat2ToCl21] using hfst

/-- Closed-form exponential for a square-zero `2 × 2` real matrix `N` (`N * N = 0`). -/
theorem mat2_exp_of_sq_eq_zero {N : Matrix (Fin 2) (Fin 2) ℝ} (hN : N * N = 0) :
    NormedSpace.exp N = (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by
  have hsq : mat2ToCl21 N * mat2ToCl21 N = 0 := by
    rw [← map_mul, hN, map_zero]
  have hcl := exp_of_sq_eq_zero hsq
  have hfst := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ p.1)
    (congrArg cl21EquivMatProd hcl)
  rw [cl21EquivMatProd_fst_exp, fst_cl21EquivMatProd_mat2ToCl21] at hfst
  simpa [fst_cl21EquivMatProd_mat2ToCl21] using hfst

end Cl21MatrixTransport

/-! ### Exact `2 × 2` Real Matrix Exponential Characterization -/

section Mat2ExpRange

/-- Cayley–Hamilton identity for traceless `2 × 2` real matrices:
if `V.trace = 0`, then `V * V = (-V.det) • 1`. -/
theorem mat2_traceless_sq {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.trace = 0) :
    V * V = (-V.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.trace_fin_two] at hV
  have hv11 : V 1 1 = -V 0 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hv11] <;> ring

/-- Decomposition `M = (M.trace / 2) • 1 + V` satisfies `V.trace = 0` and
`M.det = (M.trace / 2)^2 + V.det`. -/
theorem mat2_det_eq_trace_half_sq_add (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let s := M.trace / 2
    let V := M - s • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    V.trace = 0 ∧ M.det = s ^ 2 + V.det := by
  intro s V
  dsimp [s, V]
  constructor
  · simp [Matrix.trace_fin_two]
  · rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp [Matrix.trace_fin_two]
    ring

/-- Exact characterization of `Set.range NormedSpace.exp` in `M₂(ℝ)`:
letting `s = M.trace / 2` and `V = M - s • 1`, `M` is a real matrix exponential iff
`M.det > 0`, `V.det < 0 → 0 < s`, and `V.det = 0 → s < 0 → V = 0`. -/
theorem mat2_mem_range_exp_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let s := M.trace / 2
    let V := M - s • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    M ∈ Set.range (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) ↔
      0 < M.det ∧ (V.det < 0 → 0 < s) ∧ (V.det = 0 → s < 0 → V = 0) := by
  intro s V
  have hdecomp := mat2_det_eq_trace_half_sq_add M
  change V.trace = 0 ∧ M.det = s ^ 2 + V.det at hdecomp
  have hVsq : V * V = (-V.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    mat2_traceless_sq hdecomp.1
  have hMV : M = s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + V := by simp [V]
  constructor
  · rintro ⟨X, hX⟩
    have hXhalf : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • X = X := by
      rw [← add_smul]; norm_num
    have hME : M = NormedSpace.exp ((1 / 2 : ℝ) • X) * NormedSpace.exp ((1 / 2 : ℝ) • X) := by
      rw [← hX]
      conv_lhs => rw [← hXhalf]
      exact Matrix.exp_add_of_commute _ _ (Commute.refl _)
    have hdet_nonneg : 0 ≤ M.det := by
      rw [hME, Matrix.det_mul]; exact mul_self_nonneg _
    have hunit : IsUnit M := hX ▸ Matrix.isUnit_exp X
    have hdet_ne : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero
    have hdet_pos : 0 < M.det := lt_of_le_of_ne hdet_nonneg hdet_ne.symm
    let μ := X.trace / 2
    let Y := X - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hY := mat2_det_eq_trace_half_sq_add X
    change Y.trace = 0 ∧ X.det = μ ^ 2 + Y.det at hY
    have hYsq : Y * Y = (-Y.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := mat2_traceless_sq hY.1
    have hcomm : Commute (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Y :=
      (Commute.one_left Y).smul_left μ
    have hXY : X = μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Y := by simp [Y]
    have hMexp : M = Real.exp μ • NormedSpace.exp Y := by
      rw [← hX, hXY, Matrix.exp_add_of_commute _ _ hcomm, mat2_exp_smul_one, smul_mul_assoc,
        one_mul]
    rcases lt_trichotomy (-Y.det) 0 with hδ_neg | hδ_zero | hδ_pos
    · have hYd_pos : 0 < Y.det := by linarith
      set b := Real.sqrt Y.det
      have hb_pos : 0 < b := Real.sqrt_pos.mpr hYd_pos
      have hb_sq : b ^ 2 = Y.det := Real.sq_sqrt hYd_pos.le
      let U := b⁻¹ • Y
      have hU : U * U = -1 := by
        dsimp [U]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, hYsq, smul_smul]
        have hc : b⁻¹ * b⁻¹ * -Y.det = -1 := by
          rw [← hb_sq]; field_simp [hb_pos.ne']
        rw [hc, neg_smul, one_smul]
      have hYbU : Y = b • U := by
        dsimp [U]; rw [smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]
      have hexpY : NormedSpace.exp Y =
          Real.cos b • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin b • U := by
        rw [hYbU, mat2_exp_smul_of_sq_eq_neg_one hU b]
      have hM_eq : M = (Real.exp μ * Real.cos b) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.exp μ * Real.sin b * b⁻¹) • Y := by
        rw [hMexp, hexpY, smul_add, smul_smul, smul_smul]
        dsimp [U]
        rw [smul_smul]
      have hs_eq : s = Real.exp μ * Real.cos b := by
        have htr : M.trace = 2 * (Real.exp μ * Real.cos b) := by
          rw [hM_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
            hY.1, smul_zero, add_zero, Fintype.card_fin]
          simp [smul_eq_mul]; ring
        dsimp [s]; rw [htr]; ring
      have hV_eq : V = (Real.exp μ * Real.sin b * b⁻¹) • Y := by
        dsimp [V]
        rw [hM_eq, hs_eq]
        abel
      have hVdet : V.det = (Real.exp μ * Real.sin b) ^ 2 := by
        rw [hV_eq, Matrix.det_smul, Fintype.card_fin, ← hb_sq]
        field_simp [hb_pos.ne']
      refine ⟨hdet_pos, fun hVneg ↦ ?_, fun hV0 _ ↦ ?_⟩
      · have h0 : (0 : ℝ) ≤ V.det := by rw [hVdet]; positivity
        linarith
      · rw [hV0] at hVdet
        have hsin0 : Real.exp μ * Real.sin b = 0 := sq_eq_zero_iff.mp hVdet.symm
        rw [hV_eq, hsin0, zero_mul, zero_smul]
    · have hY2 : Y * Y = 0 := by rw [hYsq, hδ_zero, zero_smul]
      have hM_eq : M = Real.exp μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.exp μ • Y := by
        rw [hMexp, mat2_exp_of_sq_eq_zero hY2, smul_add]
      have hs_eq : s = Real.exp μ := by
        have htr : M.trace = 2 * Real.exp μ := by
          rw [hM_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
            hY.1, smul_zero, add_zero, Fintype.card_fin]
          simp [smul_eq_mul]; ring
        dsimp [s]; rw [htr]; ring
      have hs_pos : 0 < s := hs_eq ▸ Real.exp_pos μ
      exact ⟨hdet_pos, fun _ ↦ hs_pos, fun _ hneg ↦ absurd hneg (not_lt_of_gt hs_pos)⟩
    · set b := Real.sqrt (-Y.det)
      have hb_pos : 0 < b := Real.sqrt_pos.mpr hδ_pos
      have hb_sq : b ^ 2 = -Y.det := Real.sq_sqrt hδ_pos.le
      let U := b⁻¹ • Y
      have hU : U * U = 1 := by
        dsimp [U]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, hYsq, smul_smul]
        have hc : b⁻¹ * b⁻¹ * -Y.det = 1 := by
          rw [← hb_sq]; field_simp [hb_pos.ne']
        rw [hc, one_smul]
      have hYbU : Y = b • U := by
        dsimp [U]; rw [smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]
      have hexpY : NormedSpace.exp Y =
          Real.cosh b • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sinh b • U := by
        rw [hYbU, mat2_exp_smul_of_sq_eq_one hU b]
      have hM_eq : M = (Real.exp μ * Real.cosh b) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.exp μ * Real.sinh b * b⁻¹) • Y := by
        rw [hMexp, hexpY, smul_add, smul_smul, smul_smul]
        dsimp [U]
        rw [smul_smul]
      have hs_eq : s = Real.exp μ * Real.cosh b := by
        have htr : M.trace = 2 * (Real.exp μ * Real.cosh b) := by
          rw [hM_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
            hY.1, smul_zero, add_zero, Fintype.card_fin]
          simp [smul_eq_mul]; ring
        dsimp [s]; rw [htr]; ring
      have hs_pos : 0 < s := by rw [hs_eq]; exact mul_pos (Real.exp_pos μ) (Real.cosh_pos b)
      exact ⟨hdet_pos, fun _ ↦ hs_pos, fun _ hneg ↦ absurd hneg (not_lt_of_gt hs_pos)⟩
  · rintro ⟨hdet_pos, hneg_s, hzero_V⟩
    rcases lt_trichotomy V.det 0 with hVd_neg | hVd_zero | hVd_pos
    · have hs_pos : 0 < s := hneg_s hVd_neg
      set a := Real.sqrt (-V.det)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hVd_neg)
      have ha_sq : a ^ 2 = -V.det := Real.sq_sqrt (neg_pos.mpr hVd_neg).le
      have hf_pos : 0 < s ^ 2 + V.det := hdecomp.2 ▸ hdet_pos
      have has : a < s := by nlinarith [sq_nonneg (s - a)]
      have hmem : a / s ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by have : 0 < a / s := div_pos ha_pos hs_pos; linarith, (div_lt_one hs_pos).mpr has⟩
      let U := a⁻¹ • V
      have hU : U * U = 1 := by
        dsimp [U]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, hVsq, smul_smul]
        have hc : a⁻¹ * a⁻¹ * -V.det = 1 := by
          rw [← ha_sq]; field_simp [ha_pos.ne']
        rw [hc, one_smul]
      set r := (1 / 2 : ℝ) * Real.log M.det
      set θ := Real.artanh (a / s)
      refine ⟨r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + θ • U, ?_⟩
      have hcomm : Commute (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (θ • U) :=
        ((Commute.one_left U).smul_left r).smul_right θ
      rw [Matrix.exp_add_of_commute _ _ hcomm, mat2_exp_smul_one,
        mat2_exp_smul_of_sq_eq_one hU θ, smul_mul_assoc, one_mul, smul_add, smul_smul, smul_smul]
      have hexp_r : Real.exp r = Real.sqrt (s ^ 2 + V.det) := by
        rw [show r = Real.log (Real.sqrt (s ^ 2 + V.det)) from by
          dsimp [r]; rw [← hdecomp.2, Real.log_sqrt hdet_pos.le]; ring,
          Real.exp_log (Real.sqrt_pos.mpr hf_pos)]
      have h1sub : Real.sqrt (1 - (a / s) ^ 2) = Real.sqrt (s ^ 2 + V.det) / s := by
        have heq : 1 - (a / s) ^ 2 = (s ^ 2 + V.det) / s ^ 2 := by
          field_simp [hs_pos.ne']; nlinarith [ha_sq]
        rw [heq, Real.sqrt_div hf_pos.le, Real.sqrt_sq hs_pos.le]
      have hne_f : Real.sqrt (s ^ 2 + V.det) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
      rw [hexp_r, Real.cosh_artanh hmem, Real.sinh_artanh hmem, h1sub]
      dsimp [U]
      rw [smul_smul, hMV]
      congr 1
      · congr 1; field_simp [hne_f, hs_pos.ne']
      · have hsc : Real.sqrt (s ^ 2 + V.det) * (a / s / (Real.sqrt (s ^ 2 + V.det) / s)) * a⁻¹ =
            1 := by
          field_simp [hne_f, hs_pos.ne', ha_pos.ne']
        rw [hsc, one_smul]
    · have hs_sq_pos : 0 < s ^ 2 := by linarith [hdecomp.2]
      have hs_ne : s ≠ 0 := sq_pos_iff.mp hs_sq_pos
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · have hV0 : V = 0 := hzero_V hVd_zero hs_neg
        let U : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 (-1) 0
        have hU : U * U = -1 := by
          dsimp [U]; rw [mat2_mul, mat2_one]
          ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]
        refine ⟨Real.log (-s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.pi • U, ?_⟩
        have hcomm : Commute (Real.log (-s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Real.pi • U) :=
          ((Commute.one_left U).smul_left _).smul_right _
        rw [Matrix.exp_add_of_commute _ _ hcomm, mat2_exp_smul_one,
          mat2_exp_smul_of_sq_eq_neg_one hU Real.pi, Real.exp_log (neg_pos.mpr hs_neg),
          Real.cos_pi, Real.sin_pi, zero_smul, add_zero, smul_mul_assoc, one_mul, smul_smul,
          mul_neg_one, neg_neg, hMV, hV0, add_zero]
      · have hV2 : (s⁻¹ • V) * (s⁻¹ • V) = 0 := by
          rw [smul_mul_assoc, mul_smul_comm, hVsq, hVd_zero, neg_zero, zero_smul, smul_zero,
            smul_zero]
        refine ⟨Real.log s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s⁻¹ • V, ?_⟩
        have hcomm : Commute (Real.log s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (s⁻¹ • V) :=
          (Commute.one_left (s⁻¹ • V)).smul_left _
        rw [Matrix.exp_add_of_commute _ _ hcomm, mat2_exp_smul_one, mat2_exp_of_sq_eq_zero hV2,
          Real.exp_log hs_pos, smul_mul_assoc, one_mul, smul_add, smul_smul,
          mul_inv_cancel₀ hs_pos.ne', one_smul, ← hMV]
    · set a := Real.sqrt V.det
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hVd_pos
      have ha_sq : a ^ 2 = V.det := Real.sq_sqrt hVd_pos.le
      let U := a⁻¹ • V
      have hU : U * U = -1 := by
        dsimp [U]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, hVsq, smul_smul]
        have hc : a⁻¹ * a⁻¹ * -V.det = -1 := by
          rw [← ha_sq]; field_simp [ha_pos.ne']
        rw [hc, neg_smul, one_smul]
      set r := (1 / 2 : ℝ) * Real.log M.det
      set θ := Real.arctan2 a s
      refine ⟨r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + θ • U, ?_⟩
      have hcomm : Commute (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (θ • U) :=
        ((Commute.one_left U).smul_left r).smul_right θ
      rw [Matrix.exp_add_of_commute _ _ hcomm, mat2_exp_smul_one,
        mat2_exp_smul_of_sq_eq_neg_one hU θ, smul_mul_assoc, one_mul, smul_add, smul_smul,
        smul_smul]
      have hf_pos : 0 < s ^ 2 + V.det := hdecomp.2 ▸ hdet_pos
      have hexp_r : Real.exp r = Real.sqrt (s ^ 2 + V.det) := by
        rw [show r = Real.log (Real.sqrt (s ^ 2 + V.det)) from by
          dsimp [r]; rw [← hdecomp.2, Real.log_sqrt hdet_pos.le]; ring,
          Real.exp_log (Real.sqrt_pos.mpr hf_pos)]
      have hrad : s ^ 2 + a ^ 2 = s ^ 2 + V.det := by rw [ha_sq]
      rw [hexp_r, ← hrad, Real.norm_mul_cos_arctan2 a s, Real.norm_mul_sin_arctan2 a s]
      dsimp [U]
      rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul, ← hMV]

private theorem cl21BlockExists_iff_matrix_cond (α s : ℝ) (D : Prop) :
    cl21BlockExists α s D ↔
      0 < s ^ 2 + α ∧ (α < 0 → 0 < s) ∧ (α = 0 → s < 0 → D) := by
  rw [cl21BlockExists_def]
  rcases lt_trichotomy α 0 with hlt | rfl | hgt
  · constructor
    · rintro (h | ⟨_, hs, hf⟩ | ⟨h0, _⟩)
      · exact absurd h (not_lt_of_gt hlt)
      · exact ⟨hf, fun _ ↦ hs, fun h0 ↦ absurd h0 (ne_of_lt hlt)⟩
      · exact absurd h0 (ne_of_lt hlt)
    · rintro ⟨hf, hs, _⟩
      exact Or.inr (Or.inl ⟨hlt, hs hlt, hf⟩)
  · simp only [add_zero, lt_irrefl (0 : ℝ), false_and, false_or, true_and, IsEmpty.forall_iff,
      forall_true_left]
    constructor
    · rintro (hs | ⟨hs, hD⟩)
      · exact ⟨sq_pos_of_pos hs, fun hneg ↦ absurd hneg (not_lt_of_gt hs)⟩
      · exact ⟨sq_pos_of_neg hs, fun _ ↦ hD⟩
    · rintro ⟨hs2, hD⟩
      have hne : s ≠ 0 := sq_pos_iff.mp hs2
      rcases lt_or_gt_of_ne hne with hs_neg | hs_pos
      · exact Or.inr ⟨hs_neg, hD hs_neg⟩
      · exact Or.inl hs_pos
  · constructor
    · rintro (h | ⟨hlt, _⟩ | ⟨h0, _⟩)
      · exact ⟨by positivity, fun hlt ↦ absurd hlt (not_lt_of_gt hgt),
          fun h0 ↦ absurd h0 (ne_of_gt hgt)⟩
      · exact absurd hlt (not_lt_of_gt hgt)
      · exact absurd h0 (ne_of_gt hgt)
    · intro _
      exact Or.inl hgt

/-- Block-condition reformulation of `mat2_mem_range_exp_iff`. -/
theorem mat2_mem_range_exp_iff_block (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ∈ Set.range (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) ↔
      cl21BlockExists (M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
        (M.trace / 2) (M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0) := by
  have hiff := mat2_mem_range_exp_iff M
  dsimp only at hiff
  rw [hiff, (mat2_det_eq_trace_half_sq_add M).2, cl21BlockExists_iff_matrix_cond]

end Mat2ExpRange

/-! ### Exact `Cl(2, 1)` Existence `iff` Theorem and Forbidden Regimes -/

section Cl21RangeExp

/-- An element `A : Cl(2, 1)` lies in the range of `NormedSpace.exp` iff both `M₂(ℝ)` blocks
under `cl21EquivMatProd` lie in the range of `NormedSpace.exp`. -/
theorem cl21_mem_range_exp_iff_mat2 (A : CliffordAlgebra (realCliffordForm 2 1)) :
    A ∈ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1)) ↔
      (cl21EquivMatProd A).1 ∈ Set.range (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ →
          Matrix (Fin 2) (Fin 2) ℝ) ∧
        (cl21EquivMatProd A).2 ∈ Set.range (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ →
          Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨⟨(cl21EquivMatProd L).1, (cl21EquivMatProd_fst_exp L).symm⟩,
      ⟨(cl21EquivMatProd L).2, (cl21EquivMatProd_snd_exp L).symm⟩⟩
  · rintro ⟨⟨X1, h1⟩, ⟨X2, h2⟩⟩
    refine ⟨cl21EquivMatProd.symm (X1, X2), cl21EquivMatProd.injective ?_⟩
    ext1
    · rw [cl21EquivMatProd_fst_exp]; simpa using h1
    · rw [cl21EquivMatProd_snd_exp]; simpa using h2

private theorem cl21EquivMatProd_coeffs (A : CliffordAlgebra (realCliffordForm 2 1)) :
    cl21EquivMatProd A =
      (mat2
          (coeff0 hpq21_cases_eq A + coeff123 hpq21_cases_eq A +
            coeff1 hpq21_cases_eq A + coeff23 hpq21_cases_eq A)
          (coeff2 hpq21_cases_eq A - coeff3 hpq21_cases_eq A +
            coeff12 hpq21_cases_eq A - coeff13 hpq21_cases_eq A)
          (coeff2 hpq21_cases_eq A + coeff3 hpq21_cases_eq A -
            coeff12 hpq21_cases_eq A - coeff13 hpq21_cases_eq A)
          (coeff0 hpq21_cases_eq A + coeff123 hpq21_cases_eq A -
            coeff1 hpq21_cases_eq A - coeff23 hpq21_cases_eq A),
       mat2
          (coeff0 hpq21_cases_eq A - coeff123 hpq21_cases_eq A +
            coeff1 hpq21_cases_eq A - coeff23 hpq21_cases_eq A)
          (coeff2 hpq21_cases_eq A + coeff3 hpq21_cases_eq A +
            coeff12 hpq21_cases_eq A + coeff13 hpq21_cases_eq A)
          (coeff2 hpq21_cases_eq A - coeff3 hpq21_cases_eq A -
            coeff12 hpq21_cases_eq A + coeff13 hpq21_cases_eq A)
          (coeff0 hpq21_cases_eq A - coeff123 hpq21_cases_eq A -
            coeff1 hpq21_cases_eq A + coeff23 hpq21_cases_eq A)) := by
  have he12 : cl21EquivMatProd (e12 hpq21_cases_eq) = (mat2 0 1 (-1) 0, mat2 0 1 (-1) 0) := by
    rw [e12_def, map_mul, cl21EquivMatProd_e1, cl21EquivMatProd_e2]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2]
  have he13 : cl21EquivMatProd (e13 hpq21_cases_eq) = (mat2 0 (-1) (-1) 0, mat2 0 1 1 0) := by
    rw [e13_def, map_mul, cl21EquivMatProd_e1, cl21EquivMatProd_e3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2]
  have he23 : cl21EquivMatProd (e23 hpq21_cases_eq) = (mat2 1 0 0 (-1), mat2 (-1) 0 0 1) := by
    rw [e23_def, map_mul, cl21EquivMatProd_e2, cl21EquivMatProd_e3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2]
  conv_lhs => rw [eq_ofCoeffs_coeffs hpq21_cases_eq A, ofCoeffs_def]
  simp only [map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_one,
    cl21EquivMatProd_e1, cl21EquivMatProd_e2, cl21EquivMatProd_e3,
    he12, he13, he23, cl21EquivMatProd_volI]
  ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp [mat2] <;> ring)

private theorem cl21EquivMatProd_block_invariants (A : CliffordAlgebra (realCliffordForm 2 1)) :
    let M1 := (cl21EquivMatProd A).1
    let M2 := (cl21EquivMatProd A).2
    M1.trace / 2 = coeff0 hpq21_cases_eq A + coeff123 hpq21_cases_eq A ∧
      M2.trace / 2 = coeff0 hpq21_cases_eq A - coeff123 hpq21_cases_eq A ∧
      (M1 - (M1.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = aPlusSq21 A ∧
      (M2 - (M2.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = aMinusSq21 A ∧
      (M1 - (M1.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ↔ D_plus21 A) ∧
      (M2 - (M2.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ↔ D_minus21 A) := by
  intro M1 M2
  have hm := cl21EquivMatProd_coeffs A
  have ht1 : M1.trace / 2 = coeff0 hpq21_cases_eq A + coeff123 hpq21_cases_eq A := by
    dsimp [M1]; rw [hm]; simp [Matrix.trace_fin_two, mat2]
  have ht2 : M2.trace / 2 = coeff0 hpq21_cases_eq A - coeff123 hpq21_cases_eq A := by
    dsimp [M2]; rw [hm]; simp [Matrix.trace_fin_two, mat2]
  have hd1 : (M1 - (M1.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = aPlusSq21 A := by
    rw [ht1]; dsimp [M1]; rw [hm, Matrix.det_fin_two, aPlusSq21_eq]
    simp [mat2]; ring
  have hd2 : (M2 - (M2.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = aMinusSq21 A := by
    rw [ht2]; dsimp [M2]; rw [hm, Matrix.det_fin_two, aMinusSq21_eq]
    simp [mat2]; ring
  have hD1 : (M1 - (M1.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ↔ D_plus21 A) := by
    rw [ht1]; dsimp [M1]; rw [hm, D_plus21_def]
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      simp [mat2] at h00 h01 h10
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [mat2] <;> linarith
  have hD2 : (M2 - (M2.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ↔ D_minus21 A) := by
    rw [ht2]; dsimp [M2]; rw [hm, D_minus21_def]
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      simp [mat2] at h00 h01 h10
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [mat2] <;> linarith
  exact ⟨ht1, ht2, hd1, hd2, hD1, hD2⟩

/-- Exact existence and non-existence theorem for real logarithms in `Cl(2, 1)`:
`A ∈ Set.range NormedSpace.exp ↔ cl21Exists A`. -/
theorem cl21_mem_range_exp_iff (A : CliffordAlgebra (realCliffordForm 2 1)) :
    A ∈ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1)) ↔
      cl21Exists A := by
  have hinv := cl21EquivMatProd_block_invariants A
  dsimp only at hinv
  rw [cl21_mem_range_exp_iff_mat2, mat2_mem_range_exp_iff_block,
    mat2_mem_range_exp_iff_block, cl21Exists_def,
    hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2, hinv.1, hinv.2.1]

theorem fPlus21_pos_of_mem_range_exp {A : CliffordAlgebra (realCliffordForm 2 1)}
    (h : A ∈ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1))) :
    0 < fPlus21 A := by
  rw [cl21_mem_range_exp_iff, cl21Exists_def] at h
  rw [fPlus21_def]
  exact ((cl21BlockExists_iff_matrix_cond _ _ _).mp h.1).1

theorem fMinus21_pos_of_mem_range_exp {A : CliffordAlgebra (realCliffordForm 2 1)}
    (h : A ∈ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1))) :
    0 < fMinus21 A := by
  rw [cl21_mem_range_exp_iff, cl21Exists_def] at h
  rw [fMinus21_def]
  exact ((cl21BlockExists_iff_matrix_cond _ _ _).mp h.2).1

theorem not_mem_range_exp_of_fPlus21_nonpos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (h : fPlus21 A ≤ 0) :
    A ∉ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1)) :=
  fun hex ↦ not_lt_of_ge h (fPlus21_pos_of_mem_range_exp hex)

theorem not_mem_range_exp_of_fMinus21_nonpos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (h : fMinus21 A ≤ 0) :
    A ∉ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1)) :=
  fun hex ↦ not_lt_of_ge h (fMinus21_pos_of_mem_range_exp hex)

theorem not_mem_range_exp_of_aPlusSq21_neg {A : CliffordAlgebra (realCliffordForm 2 1)}
    (hα : aPlusSq21 A < 0)
    (hs : coeff0 (p := 2) (q := 1) (by decide) A +
      coeff123 (p := 2) (q := 1) (by decide) A ≤ 0) :
    A ∉ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1)) := by
  intro hex
  simp only [cl21_mem_range_exp_iff, cl21Exists_def, cl21BlockExists_iff_matrix_cond] at hex
  exact not_lt_of_ge hs (hex.1.2.1 hα)

theorem not_mem_range_exp_of_aMinusSq21_neg {A : CliffordAlgebra (realCliffordForm 2 1)}
    (hα : aMinusSq21 A < 0)
    (hs : coeff0 (p := 2) (q := 1) (by decide) A -
      coeff123 (p := 2) (q := 1) (by decide) A ≤ 0) :
    A ∉ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1)) := by
  intro hex
  simp only [cl21_mem_range_exp_iff, cl21Exists_def, cl21BlockExists_iff_matrix_cond] at hex
  exact not_lt_of_ge hs (hex.2.2.1 hα)

theorem not_mem_range_exp_of_aPlusSq21_zero {A : CliffordAlgebra (realCliffordForm 2 1)}
    (hα : aPlusSq21 A = 0)
    (hs : coeff0 (p := 2) (q := 1) (by decide) A +
      coeff123 (p := 2) (q := 1) (by decide) A ≤ 0)
    (hD : ¬ D_plus21 A) :
    A ∉ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1)) := by
  intro hex
  simp only [cl21_mem_range_exp_iff, cl21Exists_def, cl21BlockExists_iff_matrix_cond] at hex
  rcases eq_or_lt_of_le hs with h0 | hneg
  · have hf := hex.1.1
    rw [h0, hα] at hf
    norm_num at hf
  · exact hD (hex.1.2.2 hα hneg)

theorem not_mem_range_exp_of_aMinusSq21_zero {A : CliffordAlgebra (realCliffordForm 2 1)}
    (hα : aMinusSq21 A = 0)
    (hs : coeff0 (p := 2) (q := 1) (by decide) A -
      coeff123 (p := 2) (q := 1) (by decide) A ≤ 0)
    (hD : ¬ D_minus21 A) :
    A ∉ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1)) := by
  intro hex
  simp only [cl21_mem_range_exp_iff, cl21Exists_def, cl21BlockExists_iff_matrix_cond] at hex
  rcases eq_or_lt_of_le hs with h0 | hneg
  · have hf := hex.2.1
    rw [h0, hα] at hf
    norm_num at hf
  · exact hD (hex.2.2.2 hα hneg)

/-- Refutation of the coupled condition `D_paper21`: there exists `A : Cl(2, 1)` with
`0 < fPlus21 A`, `0 < fMinus21 A`, `aPlusSq21 A = 0`, `a₀ + a₁₂₃ < 0`, and `D_paper21 A`
(`D_minus21 A` holds, `¬ D_plus21 A`) such that `A ∉ Set.range NormedSpace.exp`. -/
theorem exists_D_paper21_not_mem_range_exp :
    ∃ A : CliffordAlgebra (realCliffordForm 2 1),
      0 < fPlus21 A ∧ 0 < fMinus21 A ∧
        aPlusSq21 A = 0 ∧
        coeff0 (p := 2) (q := 1) (by decide) A + coeff123 (p := 2) (q := 1) (by decide) A < 0 ∧
        D_paper21 A ∧
        A ∉ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
          CliffordAlgebra (realCliffordForm 2 1)) := by
  let A : CliffordAlgebra (realCliffordForm 2 1) :=
    ofCoeffs hpq21_cases_eq 1 1 0 1 (-1) 0 1 (-2)
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fPlus21_def, aPlusSq21_eq]
    simp only [A, coeff0_ofCoeffs', coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs', coeff123_ofCoeffs']
    norm_num
  · rw [fMinus21_def, aMinusSq21_eq]
    simp only [A, coeff0_ofCoeffs', coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs', coeff123_ofCoeffs']
    norm_num
  · rw [aPlusSq21_eq]
    simp only [A, coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
    norm_num
  · simp only [A, coeff0_ofCoeffs', coeff123_ofCoeffs']; norm_num
  · rw [D_paper21_def, D_minus21_def]
    left
    simp only [A, coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
    norm_num
  · refine not_mem_range_exp_of_aPlusSq21_zero ?_ ?_ ?_
    · rw [aPlusSq21_eq]
      simp only [A, coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
        coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
      norm_num
    · simp only [A, coeff0_ofCoeffs', coeff123_ofCoeffs']; norm_num
    · rw [D_plus21_def]
      simp only [A, coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
        coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
      norm_num

end Cl21RangeExp

/-! ### Worked Examples 10 and 11 (`logarithm3D.tex:1353-1406`) -/

section Cl21Examples

/-- Multivector of Example 10 (`logarithm3D.tex:1355`):
`7 + (2 e₁ + e₂ + 3 e₃) + (2 e₁₂ + 2 e₁₃ - 2 e₂₃) + 5 I`. -/
noncomputable def example10_A : CliffordAlgebra (realCliffordForm 2 1) :=
  ofCoeffs (p := 2) (q := 1) (by decide) 7 2 1 3 2 2 (-2) 5

/-- Closed-form logarithm of Example 10 (`logarithm3D.tex:1363`):
`(1 / 24)(12 log 24 + 24 e₁ + 17 e₂ + 31 e₃ + 29 e₁₂ + 19 e₁₃ - 24 e₂₃ + 12 log 6 I)`. -/
noncomputable def example10_L : CliffordAlgebra (realCliffordForm 2 1) :=
  (24 : ℝ)⁻¹ • ofCoeffs (p := 2) (q := 1) (by decide)
    (12 * Real.log 24) 24 17 31 29 19 (-24) (12 * Real.log 6)

/-- Definitional unfolding of `example10_A`. -/
theorem example10_A_def :
    example10_A = ofCoeffs (p := 2) (q := 1) (by decide) 7 2 1 3 2 2 (-2) 5 := (rfl)

/-- Definitional unfolding of `example10_L`. -/
theorem example10_L_def :
    example10_L = (24 : ℝ)⁻¹ • ofCoeffs (p := 2) (q := 1) (by decide)
      (12 * Real.log 24) 24 17 31 29 19 (-24) (12 * Real.log 6) := (rfl)

/-- Complete verification of Example 10 (`logarithm3D.tex:1353-1367`). -/
theorem example10_cl21 (c1p c1m c2p c2m : ℤ)
    (UP UM : CliffordAlgebra (realCliffordForm 2 1)) :
    aPlusSq21 example10_A = 0 ∧
      aMinusSq21 example10_A = 0 ∧
      fPlus21 example10_A = 144 ∧
      fMinus21 example10_A = 4 ∧
      ¬ D_plus21 example10_A ∧
      ¬ D_minus21 example10_A ∧
      cl21Exists example10_A ∧
      log21_A0Minus example10_A c2m UM = algebraMap ℝ _ (Real.log 2) ∧
      log21_A0Plus example10_A c2p UP = algebraMap ℝ _ (Real.log 12) ∧
      log21Full example10_A c1p c1m c2p c2m UP UM = example10_L ∧
      NormedSpace.exp example10_L = example10_A := by
  have haP : aPlusSq21 example10_A = 0 := by
    rw [example10_A_def, aPlusSq21_eq]
    simp only [coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
    norm_num
  have haM : aMinusSq21 example10_A = 0 := by
    rw [example10_A_def, aMinusSq21_eq]
    simp only [coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
    norm_num
  have hfP : fPlus21 example10_A = 144 := by
    rw [fPlus21_def, haP, example10_A_def]
    simp only [coeff0_ofCoeffs', coeff123_ofCoeffs']
    norm_num
  have hfM : fMinus21 example10_A = 4 := by
    rw [fMinus21_def, haM, example10_A_def]
    simp only [coeff0_ofCoeffs', coeff123_ofCoeffs']
    norm_num
  have hDP : ¬ D_plus21 example10_A := by
    rw [D_plus21_def, example10_A_def]
    simp only [coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
    norm_num
  have hDM : ¬ D_minus21 example10_A := by
    rw [D_minus21_def, example10_A_def]
    simp only [coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
    norm_num
  have hsP : ∀ h : (2 : ℕ) + 1 = 3,
      coeff0 h example10_A + coeff123 h example10_A = 12 := fun h ↦ by
    rw [example10_A_def, coeff0_ofCoeffs', coeff123_ofCoeffs']; norm_num
  have hsM : ∀ h : (2 : ℕ) + 1 = 3,
      coeff0 h example10_A - coeff123 h example10_A = 2 := fun h ↦ by
    rw [example10_A_def, coeff0_ofCoeffs', coeff123_ofCoeffs']; norm_num
  have hex : cl21Exists example10_A := by
    rw [cl21Exists_def, cl21BlockExists_def, cl21BlockExists_def]
    refine ⟨Or.inr (Or.inr ⟨haP, Or.inl ?_⟩), Or.inr (Or.inr ⟨haM, Or.inl ?_⟩)⟩
    · linarith [hsP hpq21_cases_eq]
    · linarith [hsM hpq21_cases_eq]
  have hA0M : log21_A0Minus example10_A c2m UM = algebraMap ℝ _ (Real.log 2) := by
    rw [log21_A0Minus_of_zero_pos c2m UM haM (by linarith [hsM hpq21_cases_eq]), hsM _]
    simp [hDM]
  have hA0P : log21_A0Plus example10_A c2p UP = algebraMap ℝ _ (Real.log 12) := by
    rw [log21_A0Plus_of_zero_pos c2p UP haP (by linarith [hsP hpq21_cases_eq]), hsP _]
    simp [hDP]
  have hA12P : log21_A12Plus example10_A c1p =
      (12 : ℝ)⁻¹ • ofCoeffs hpq21_cases_eq 0 0 (-1) 1 (-1) 1 0 0 := by
    rw [log21_A12Plus_of_zero_pos c1p haP (by linarith [hsP hpq21_cases_eq])]
    have hmul : ∀ h : (2 : ℕ) + 1 = 3,
        (1 + volI h) * vbvPart h example10_A =
          ofCoeffs hpq21_cases_eq 0 0 (-1) 1 (-1) 1 0 0 := fun h ↦ by
      rw [Subsingleton.elim h hpq21_cases_eq, example10_A_def, ofCoeffs_eq_canon,
        vbvPart_ofCoeffs, ofCoeffs_def]
      simp only [add_mul, mul_add, one_mul, mul_smul_comm, volI_mul_e1,
        volI_mul_e2, volI_mul_e3, volI_mul_e12, volI_mul_e13, volI_mul_e23]
      have hw0 : sigWeight 2 1 hpq21_cases_eq 0 = 1 := sigWeight_of_lt hpq21_cases_eq (by decide)
      have hw1 : sigWeight 2 1 hpq21_cases_eq 1 = 1 := sigWeight_of_lt hpq21_cases_eq (by decide)
      have hw2 : sigWeight 2 1 hpq21_cases_eq 2 = -1 := sigWeight_of_le hpq21_cases_eq (by decide)
      simp only [hw0, hw1, hw2, map_zero, zero_add, add_zero, zero_smul]
      module
    rw [hsP _, hmul _]
  have hA12M : log21_A12Minus example10_A c1m =
      (2 : ℝ)⁻¹ • ofCoeffs hpq21_cases_eq 0 4 3 5 5 3 (-4) 0 := by
    rw [log21_A12Minus_of_zero_pos c1m haM (by linarith [hsM hpq21_cases_eq])]
    have hmul : ∀ h : (2 : ℕ) + 1 = 3,
        (1 - volI h) * vbvPart h example10_A =
          ofCoeffs hpq21_cases_eq 0 4 3 5 5 3 (-4) 0 := fun h ↦ by
      rw [Subsingleton.elim h hpq21_cases_eq, example10_A_def, ofCoeffs_eq_canon,
        vbvPart_ofCoeffs, ofCoeffs_def]
      simp only [sub_mul, mul_add, one_mul, mul_smul_comm, volI_mul_e1,
        volI_mul_e2, volI_mul_e3, volI_mul_e12, volI_mul_e13, volI_mul_e23]
      have hw0 : sigWeight 2 1 hpq21_cases_eq 0 = 1 := sigWeight_of_lt hpq21_cases_eq (by decide)
      have hw1 : sigWeight 2 1 hpq21_cases_eq 1 = 1 := sigWeight_of_lt hpq21_cases_eq (by decide)
      have hw2 : sigWeight 2 1 hpq21_cases_eq 2 = -1 := sigWeight_of_le hpq21_cases_eq (by decide)
      simp only [hw0, hw1, hw2, map_zero, zero_add, add_zero, zero_smul]
      module
    rw [hsM _, hmul _]
  have hlog : log21Full example10_A c1p c1m c2p c2m UP UM = example10_L := by
    have hL_canon : example10_L = (24 : ℝ)⁻¹ • ofCoeffs hpq21_cases_eq
        (12 * Real.log 24) 24 17 31 29 19 (-24) (12 * Real.log 6) := by
      rw [example10_L_def, ofCoeffs_eq_canon]
    rw [log21Full_def, volI_eq_canon, hA0P, hA0M, hA12P, hA12M, hL_canon]
    have hlog24 : Real.log 12 • (1 : CliffordAlgebra (realCliffordForm 2 1)) +
        Real.log 2 • 1 = Real.log 24 • 1 := by
      rw [← add_smul, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hlog6 : Real.log 12 • volI hpq21_cases_eq - Real.log 2 • volI hpq21_cases_eq =
        Real.log 6 • volI hpq21_cases_eq := by
      rw [← sub_smul, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    simp only [sub_mul, Algebra.algebraMap_eq_smul_one, one_mul, smul_mul_assoc,
      ofCoeffs_def, map_zero, zero_add, add_zero, zero_smul]
    rw [hlog24, hlog6]
    module
  have hexp : NormedSpace.exp example10_L = example10_A := by
    have he12_sq : e12 hpq21_cases_eq * e12 hpq21_cases_eq = -1 := by
      rw [e12_sq, sigWeight_of_lt hpq21_cases_eq (by decide),
        sigWeight_of_lt hpq21_cases_eq (by decide)]
      simp
    have h0 := theorem51_exp_eq hex he12_sq he12_sq 0 0 0 0
    have hL0 : log21Full example10_A 0 0 0 0 (e12 hpq21_cases_eq) (e12 hpq21_cases_eq) =
        example10_L := by
      rw [log21Full_def]
      have hA0P0 : log21_A0Plus example10_A 0 (e12 hpq21_cases_eq) =
          algebraMap ℝ _ (Real.log 12) := by
        rw [log21_A0Plus_of_zero_pos 0 _ haP (by linarith [hsP hpq21_cases_eq]), hsP _]
        simp [hDP]
      have hA0M0 : log21_A0Minus example10_A 0 (e12 hpq21_cases_eq) =
          algebraMap ℝ _ (Real.log 2) := by
        rw [log21_A0Minus_of_zero_pos 0 _ haM (by linarith [hsM hpq21_cases_eq]), hsM _]
        simp [hDM]
      have hA12P0 : log21_A12Plus example10_A 0 = log21_A12Plus example10_A c1p := by
        rw [log21_A12Plus_of_zero_pos 0 haP (by linarith [hsP hpq21_cases_eq]),
          log21_A12Plus_of_zero_pos c1p haP (by linarith [hsP hpq21_cases_eq])]
      have hA12M0 : log21_A12Minus example10_A 0 = log21_A12Minus example10_A c1m := by
        rw [log21_A12Minus_of_zero_pos 0 haM (by linarith [hsM hpq21_cases_eq]),
          log21_A12Minus_of_zero_pos c1m haM (by linarith [hsM hpq21_cases_eq])]
      rw [hA0P0, hA0M0, hA12P0, hA12M0, ← hA0P, ← hA0M, ← log21Full_def, hlog]
    rw [hL0] at h0
    exact h0
  exact ⟨haP, haM, hfP, hfM, hDP, hDM, hex, hA0M, hA0P, hlog, hexp⟩

/-- Multivector of Example 11 (`logarithm3D.tex:1372`):
`-2 + (7 e₁ + 4 e₂ + 10 e₃) + (-10 e₁₂ - 4 e₁₃ + 7 e₂₃) - 2 I`. -/
noncomputable def example11_A : CliffordAlgebra (realCliffordForm 2 1) :=
  ofCoeffs (p := 2) (q := 1) (by decide) (-2) 7 4 10 (-10) (-4) 7 (-2)

/-- Unit bivector `Û = unitBiv21 (5 / 2) 1 (3 / 2)` matching `α₁..α₂₃` in Example 11. -/
noncomputable def example11_UM : CliffordAlgebra (realCliffordForm 2 1) :=
  unitBiv21 (5 / 2) 1 (3 / 2)

/-- Repaired regularized logarithm family `L₁₁(x)` for Example 11 (`logarithm3D.tex:1387-1397`),
fixing the `α₁` typo `3 √35 π → 2 √35 π`. -/
noncomputable def example11_L (x : ℝ) : CliffordAlgebra (realCliffordForm 2 1) :=
  let β := Real.arctan (Real.sqrt 35 / 2)
  ofCoeffs (p := 2) (q := 1) (by decide)
    ((1 / 2 : ℝ) * (Real.log x + Real.log (Real.sqrt 156)))
    (-(1 / 20 : ℝ) * (5 * Real.sqrt 3 * Real.pi - 2 * Real.sqrt 35 * Real.pi +
      2 * Real.sqrt 35 * β))
    (Real.pi / (2 * Real.sqrt 3) + 2 / Real.sqrt 35 * Real.pi - 2 / Real.sqrt 35 * β)
    (Real.sqrt (5 / 7) * Real.pi + 5 * Real.pi / (4 * Real.sqrt 3) - Real.sqrt (5 / 7) * β)
    (-Real.sqrt (5 / 7) * Real.pi + 5 * Real.pi / (4 * Real.sqrt 3) + Real.sqrt (5 / 7) * β)
    (Real.pi / (2 * Real.sqrt 3) - 2 / Real.sqrt 35 * Real.pi + 2 / Real.sqrt 35 * β)
    ((1 / 20 : ℝ) * (5 * Real.sqrt 3 * Real.pi + 2 * Real.sqrt 35 * Real.pi -
      2 * Real.sqrt 35 * β))
    (-(1 / 4 : ℝ) * (2 * Real.log x - Real.log 156))

/-- Definitional unfolding of `example11_A`. -/
theorem example11_A_def :
    example11_A = ofCoeffs (p := 2) (q := 1) (by decide) (-2) 7 4 10 (-10) (-4) 7 (-2) := (rfl)

/-- Definitional unfolding of `example11_UM`. -/
theorem example11_UM_def :
    example11_UM = unitBiv21 (5 / 2) 1 (3 / 2) := (rfl)

/-- Definitional unfolding of `example11_L`. -/
theorem example11_L_def (x : ℝ) :
    example11_L x =
      let β := Real.arctan (Real.sqrt 35 / 2)
      ofCoeffs (p := 2) (q := 1) (by decide)
        ((1 / 2 : ℝ) * (Real.log x + Real.log (Real.sqrt 156)))
        (-(1 / 20 : ℝ) * (5 * Real.sqrt 3 * Real.pi - 2 * Real.sqrt 35 * Real.pi +
          2 * Real.sqrt 35 * β))
        (Real.pi / (2 * Real.sqrt 3) + 2 / Real.sqrt 35 * Real.pi - 2 / Real.sqrt 35 * β)
        (Real.sqrt (5 / 7) * Real.pi + 5 * Real.pi / (4 * Real.sqrt 3) - Real.sqrt (5 / 7) * β)
        (-Real.sqrt (5 / 7) * Real.pi + 5 * Real.pi / (4 * Real.sqrt 3) +
          Real.sqrt (5 / 7) * β)
        (Real.pi / (2 * Real.sqrt 3) - 2 / Real.sqrt 35 * Real.pi + 2 / Real.sqrt 35 * β)
        ((1 / 20 : ℝ) * (5 * Real.sqrt 3 * Real.pi + 2 * Real.sqrt 35 * Real.pi -
          2 * Real.sqrt 35 * β))
        (-(1 / 4 : ℝ) * (2 * Real.log x - Real.log 156)) := (rfl)

/-- Complete verification of Example 11 (`logarithm3D.tex:1369-1406`) with the repaired
`1 / (2 √35)` prefactor and repaired `α₁` coefficient. -/
theorem example11_cl21 (UP : CliffordAlgebra (realCliffordForm 2 1)) :
    aPlusSq21 example11_A = 140 ∧
      fPlus21 example11_A = 156 ∧
      aMinusSq21 example11_A = 0 ∧
      fMinus21 example11_A = 0 ∧
      ¬ D_plus21 example11_A ∧
      D_minus21 example11_A ∧
      ¬ cl21Exists example11_A ∧
      example11_A ∉ Set.range (NormedSpace.exp : CliffordAlgebra (realCliffordForm 2 1) →
        CliffordAlgebra (realCliffordForm 2 1)) ∧
      cl21RegExists example11_A ∧
      example11_UM * example11_UM = -1 ∧
      (∀ x : ℝ, log21Reg example11_A 0 0 0 0 UP example11_UM x = example11_L x) ∧
      Tendsto (fun x : ℝ ↦ NormedSpace.exp (example11_L x)) (𝓝[>] 0) (𝓝 example11_A) := by
  have haP : aPlusSq21 example11_A = 140 := by
    rw [example11_A_def, aPlusSq21_eq]
    simp only [coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
    norm_num
  have haM : aMinusSq21 example11_A = 0 := by
    rw [example11_A_def, aMinusSq21_eq]
    simp only [coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
    norm_num
  have hfP : fPlus21 example11_A = 156 := by
    rw [fPlus21_def, haP, example11_A_def]
    simp only [coeff0_ofCoeffs', coeff123_ofCoeffs']
    norm_num
  have hfM : fMinus21 example11_A = 0 := by
    rw [fMinus21_def, haM, example11_A_def]
    simp only [coeff0_ofCoeffs', coeff123_ofCoeffs']
    norm_num
  have hDP : ¬ D_plus21 example11_A := by
    rw [D_plus21_def, example11_A_def]
    simp only [coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
    norm_num
  have hDM : D_minus21 example11_A := by
    rw [D_minus21_def, example11_A_def]
    simp only [coeff1_ofCoeffs', coeff2_ofCoeffs', coeff3_ofCoeffs',
      coeff12_ofCoeffs', coeff13_ofCoeffs', coeff23_ofCoeffs']
    norm_num
  have hsP : ∀ h : (2 : ℕ) + 1 = 3,
      coeff0 h example11_A + coeff123 h example11_A = -4 := fun h ↦ by
    rw [example11_A_def, coeff0_ofCoeffs', coeff123_ofCoeffs']; norm_num
  have hsM : ∀ h : (2 : ℕ) + 1 = 3,
      coeff0 h example11_A - coeff123 h example11_A = 0 := fun h ↦ by
    rw [example11_A_def, coeff0_ofCoeffs', coeff123_ofCoeffs']; norm_num
  have hnoex : ¬ cl21Exists example11_A := by
    intro h
    simp only [cl21Exists_def, cl21BlockExists_iff_matrix_cond] at h
    have hf := h.2.1
    rw [← fMinus21_def, hfM] at hf
    exact lt_irrefl 0 hf
  have hnomem : example11_A ∉ Set.range (NormedSpace.exp :
      CliffordAlgebra (realCliffordForm 2 1) → CliffordAlgebra (realCliffordForm 2 1)) :=
    not_mem_range_exp_of_fMinus21_nonpos hfM.le
  have hreg : cl21RegExists example11_A := by
    rw [cl21RegExists_def, cl21BlockRegExists_def, cl21BlockRegExists_def,
      cl21BlockExists_def]
    refine ⟨Or.inl (Or.inl ?_), Or.inr ⟨haM, hsM _, hDM⟩⟩
    linarith
  have hUM : example11_UM * example11_UM = -1 := by
    rw [example11_UM_def]
    exact unitBiv21_mul_self (by norm_num)
  have h140 : Real.sqrt 140 = 2 * Real.sqrt 35 := by
    rw [show (140 : ℝ) = 2 ^ 2 * 35 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h3 : (5 / 2 : ℝ) ^ 2 - 1 ^ 2 - (3 / 2 : ℝ) ^ 2 = 3 := by norm_num
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs35_pos : 0 < Real.sqrt 35 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs35_sq : Real.sqrt 35 ^ 2 = 35 := Real.sq_sqrt (by norm_num)
  have h57 : Real.sqrt (5 / 7) = 5 / Real.sqrt 35 := by
    have h : (5 / 7 : ℝ) = 5 ^ 2 / 35 := by norm_num
    rw [h, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hc0 : ∀ x : ℝ, ((1 / 2 : ℝ) * Real.log 156 + Real.log x) * (2 : ℝ)⁻¹ =
      (1 / 2 : ℝ) * (Real.log x + Real.log (Real.sqrt 156)) := by
    intro x
    have h156 : (1 / 2 : ℝ) * Real.log 156 = Real.log (Real.sqrt 156) := by
      rw [Real.log_sqrt (by norm_num)]; ring
    rw [← h156]; ring
  have hc123 : ∀ x : ℝ, ((1 / 2 : ℝ) * Real.log 156 - Real.log x) * (2 : ℝ)⁻¹ =
      -(1 / 4 : ℝ) * (2 * Real.log x - Real.log 156) := by
    intro x; ring
  have hof_add : ∀ a0 a1 a2 a3 a12 a13 a23 a123 b0 b1 b2 b3 b12 b13 b23 b123 : ℝ,
      ofCoeffs hpq21_cases_eq a0 a1 a2 a3 a12 a13 a23 a123 +
        ofCoeffs hpq21_cases_eq b0 b1 b2 b3 b12 b13 b23 b123 =
      ofCoeffs hpq21_cases_eq (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3)
        (a12 + b12) (a13 + b13) (a23 + b23) (a123 + b123) := by
    intro a0 a1 a2 a3 a12 a13 a23 a123 b0 b1 b2 b3 b12 b13 b23 b123
    simp only [ofCoeffs_def, map_add, add_smul]
    abel
  have hof_sub : ∀ a0 a1 a2 a3 a12 a13 a23 a123 b0 b1 b2 b3 b12 b13 b23 b123 : ℝ,
      ofCoeffs hpq21_cases_eq a0 a1 a2 a3 a12 a13 a23 a123 -
        ofCoeffs hpq21_cases_eq b0 b1 b2 b3 b12 b13 b23 b123 =
      ofCoeffs hpq21_cases_eq (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3)
        (a12 - b12) (a13 - b13) (a23 - b23) (a123 - b123) := by
    intro a0 a1 a2 a3 a12 a13 a23 a123 b0 b1 b2 b3 b12 b13 b23 b123
    simp only [ofCoeffs_def, map_sub, sub_smul]
    abel
  have hof_smul : ∀ r a0 a1 a2 a3 a12 a13 a23 a123 : ℝ,
      r • ofCoeffs hpq21_cases_eq a0 a1 a2 a3 a12 a13 a23 a123 =
      ofCoeffs hpq21_cases_eq (r * a0) (r * a1) (r * a2) (r * a3)
        (r * a12) (r * a13) (r * a23) (r * a123) := by
    intro r a0 a1 a2 a3 a12 a13 a23 a123
    simp only [ofCoeffs_def, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  have hlogL_any : ∀ (U' : CliffordAlgebra (realCliffordForm 2 1)) (x : ℝ),
      log21Reg example11_A 0 0 0 0 U' example11_UM x = example11_L x := by
    intro U' x
    rw [log21Reg_def, volI_eq_canon, log21_A0PlusReg_of_pos 0 U' x (by linarith),
      log21_A0Plus_of_pos 0 U' (by linarith), hfP,
      log21_A0MinusReg_of_zero_zero 0 example11_UM x haM (hsM _) hDM,
      log21_A12Plus_of_pos 0 (by linarith), log21_A12Minus_of_zero_zero 0 haM (hsM _)]
    simp only [Int.cast_zero, mul_zero, add_zero]
    rw [hsP _, haP, h140]
    have harctan : Real.arctan2 (2 * Real.sqrt 35) (-4) =
        Real.pi - Real.arctan (Real.sqrt 35 / 2) := by
      rw [arctan2_of_neg_of_nonneg (by norm_num) (by positivity)]
      rw [show (2 * Real.sqrt 35) / (-4 : ℝ) = -(Real.sqrt 35 / 2) by ring, Real.arctan_neg]
      ring
    rw [harctan]
    have hmul : ∀ h : (2 : ℕ) + 1 = 3,
        (1 + volI h) * vbvPart h example11_A =
          ofCoeffs hpq21_cases_eq 0 14 8 20 (-20) (-8) 14 0 := fun h ↦ by
      rw [Subsingleton.elim h hpq21_cases_eq, example11_A_def, ofCoeffs_eq_canon,
        vbvPart_ofCoeffs, ofCoeffs_def]
      simp only [add_mul, mul_add, one_mul, mul_smul_comm, volI_mul_e1,
        volI_mul_e2, volI_mul_e3, volI_mul_e12, volI_mul_e13, volI_mul_e23]
      have hw0 : sigWeight 2 1 hpq21_cases_eq 0 = 1 := sigWeight_of_lt hpq21_cases_eq (by decide)
      have hw1 : sigWeight 2 1 hpq21_cases_eq 1 = 1 := sigWeight_of_lt hpq21_cases_eq (by decide)
      have hw2 : sigWeight 2 1 hpq21_cases_eq 2 = -1 := sigWeight_of_le hpq21_cases_eq (by decide)
      simp only [hw0, hw1, hw2, map_zero, zero_add, add_zero, zero_smul]
      module
    have hUM_of : example11_UM = ofCoeffs hpq21_cases_eq 0 0 0 0
        ((Real.sqrt 3)⁻¹ * (5 / 2)) (Real.sqrt 3)⁻¹ ((Real.sqrt 3)⁻¹ * (3 / 2)) 0 := by
      rw [example11_UM_def, unitBiv21_def, h3, ofCoeffs_def]
      simp only [map_zero, zero_add, add_zero, zero_smul, smul_add, smul_smul, mul_one]
    have hUM_mul : example11_UM * volI hpq21_cases_eq =
        ofCoeffs hpq21_cases_eq 0 ((Real.sqrt 3)⁻¹ * (3 / 2)) (-(Real.sqrt 3)⁻¹)
          (-((Real.sqrt 3)⁻¹ * (5 / 2))) 0 0 0 0 := by
      rw [example11_UM_def, unitBiv21_def, h3, ofCoeffs_def]
      have hw0 : sigWeight 2 1 hpq21_cases_eq 0 = 1 := sigWeight_of_lt hpq21_cases_eq (by decide)
      have hw1 : sigWeight 2 1 hpq21_cases_eq 1 = 1 := sigWeight_of_lt hpq21_cases_eq (by decide)
      have hw2 : sigWeight 2 1 hpq21_cases_eq 2 = -1 := sigWeight_of_le hpq21_cases_eq (by decide)
      simp only [smul_mul_assoc, add_mul, e12_mul_volI, e13_mul_volI, e23_mul_volI,
        hw0, hw1, hw2, map_zero, zero_add, add_zero, zero_smul, smul_add, smul_smul]
      module
    have halg_of : ∀ r : ℝ,
        algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) r =
          ofCoeffs hpq21_cases_eq r 0 0 0 0 0 0 0 := fun r ↦ by
      simp [ofCoeffs_def]
    have halg_volI : ∀ (h : (2 : ℕ) + 1 = 3) (r : ℝ),
        algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) r * volI h =
          ofCoeffs hpq21_cases_eq 0 0 0 0 0 0 0 r := fun h r ↦ by
      rw [Subsingleton.elim h hpq21_cases_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, ofCoeffs_def]
      simp
    have hL_canon : example11_L x =
        let β := Real.arctan (Real.sqrt 35 / 2)
        ofCoeffs hpq21_cases_eq
          ((1 / 2 : ℝ) * (Real.log x + Real.log (Real.sqrt 156)))
          (-(1 / 20 : ℝ) * (5 * Real.sqrt 3 * Real.pi - 2 * Real.sqrt 35 * Real.pi +
            2 * Real.sqrt 35 * β))
          (Real.pi / (2 * Real.sqrt 3) + 2 / Real.sqrt 35 * Real.pi - 2 / Real.sqrt 35 * β)
          (Real.sqrt (5 / 7) * Real.pi + 5 * Real.pi / (4 * Real.sqrt 3) -
            Real.sqrt (5 / 7) * β)
          (-Real.sqrt (5 / 7) * Real.pi + 5 * Real.pi / (4 * Real.sqrt 3) +
            Real.sqrt (5 / 7) * β)
          (Real.pi / (2 * Real.sqrt 3) - 2 / Real.sqrt 35 * Real.pi + 2 / Real.sqrt 35 * β)
          ((1 / 20 : ℝ) * (5 * Real.sqrt 3 * Real.pi + 2 * Real.sqrt 35 * Real.pi -
            2 * Real.sqrt 35 * β))
          (-(1 / 4 : ℝ) * (2 * Real.log x - Real.log 156)) := by
      rw [example11_L_def]
    rw [hmul _, sub_mul, add_mul,
      show (Real.pi • example11_UM) * volI hpq21_cases_eq =
        Real.pi • (example11_UM * volI hpq21_cases_eq) by rw [smul_mul_assoc],
      hUM_mul, hUM_of, halg_volI _, halg_volI _, halg_of, halg_of,
      hof_smul, hof_smul, hof_smul, hof_add, hof_add, hof_add, hof_add, hof_sub, hof_add,
      hof_smul, hL_canon]
    dsimp only
    rw [ofCoeffs_inj]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [mul_zero, add_zero, sub_zero]
      rw [mul_comm (2 : ℝ)⁻¹]
      exact hc0 x
    · simp only [mul_zero, add_zero, zero_add]
      field_simp [hs3_pos.ne', hs35_pos.ne']
      ring_nf; rw [hs3_sq, hs35_sq]; ring
    · simp only [mul_zero, add_zero, zero_add]
      field_simp [hs3_pos.ne', hs35_pos.ne']
      ring
    · simp only [mul_zero, add_zero, zero_add]
      rw [h57]; field_simp [hs3_pos.ne', hs35_pos.ne']; ring
    · simp only [mul_zero, add_zero, zero_add, sub_zero]
      rw [h57]; field_simp [hs3_pos.ne', hs35_pos.ne']; ring
    · simp only [mul_zero, add_zero, zero_add, sub_zero]
      field_simp [hs3_pos.ne', hs35_pos.ne']
      ring
    · simp only [mul_zero, add_zero, zero_add, sub_zero]
      field_simp [hs3_pos.ne', hs35_pos.ne']
      ring_nf; rw [hs3_sq, hs35_sq]; ring
    · simp only [mul_zero, add_zero, zero_add]
      rw [mul_comm (2 : ℝ)⁻¹]
      exact hc123 x
  have hlogL : ∀ x : ℝ, log21Reg example11_A 0 0 0 0 UP example11_UM x = example11_L x :=
    hlogL_any UP
  have hlim : Tendsto (fun x : ℝ ↦ NormedSpace.exp (example11_L x)) (𝓝[>] 0)
      (𝓝 example11_A) := by
    have he12_sq : e12 hpq21_cases_eq * e12 hpq21_cases_eq = -1 := by
      rw [e12_sq, sigWeight_of_lt hpq21_cases_eq (by decide),
        sigWeight_of_lt hpq21_cases_eq (by decide)]
      simp
    have hmain := theorem51_tendsto_zero hreg he12_sq hUM 0 0 0 0
    have hcongr : (fun x : ℝ ↦ NormedSpace.exp
        (log21Reg example11_A 0 0 0 0 (e12 hpq21_cases_eq) example11_UM x)) =
        (fun x : ℝ ↦ NormedSpace.exp (example11_L x)) := by
      ext1 x; rw [hlogL_any (e12 hpq21_cases_eq)]
    rw [hcongr] at hmain
    exact hmain
  exact ⟨haP, hfP, haM, hfM, hDP, hDM, hnoex, hnomem, hreg, hUM, hlogL, hlim⟩

/-- Example 11 with `Û = 0` (`logarithm3D.tex:1398`): for any `c₁₊, c₁₋, c₂₊, c₂₋` and `UP`,
`exp (log21Reg example11_A c1p c1m c2p c2m UP 0 x) → example11_A` as `x → 0⁺`. -/
theorem example11_cl21_zero_U (c1p c1m c2p c2m : ℤ)
    (UP : CliffordAlgebra (realCliffordForm 2 1)) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp (log21Reg example11_A c1p c1m c2p c2m UP 0 x))
      (𝓝[>] 0) (𝓝 example11_A) := by
  obtain ⟨haP, _, haM, _, _, hDM, _, _, hreg, hUM_sq, _⟩ := example11_cl21 UP
  have he12_sq : e12 hpq21_cases_eq * e12 hpq21_cases_eq = -1 := by
    rw [e12_sq, sigWeight_of_lt hpq21_cases_eq (by decide),
      sigWeight_of_lt hpq21_cases_eq (by decide)]
    simp
  have hlim_UM := theorem51_tendsto_zero hreg he12_sq hUM_sq c1p c1m c2p c2m
  have hsM : ∀ h : (2 : ℕ) + 1 = 3,
      coeff0 h example11_A - coeff123 h example11_A = 0 := fun h ↦ by
    rw [example11_A_def, coeff0_ofCoeffs', coeff123_ofCoeffs']; norm_num
  have hp_lim : Tendsto (fun x : ℝ ↦
      pPlus21 * NormedSpace.exp (log21Reg example11_A c1p c1m c2p c2m UP 0 x))
      (𝓝[>] 0) (𝓝 (pPlus21 * example11_A)) := by
    have hmul_lim : Tendsto (fun x : ℝ ↦
        pPlus21 * NormedSpace.exp
          (log21Reg example11_A c1p c1m c2p c2m (e12 hpq21_cases_eq) example11_UM x))
        (𝓝[>] 0) (𝓝 (pPlus21 * example11_A)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp hlim_UM
    refine hmul_lim.congr fun x ↦ ?_
    have hsplit : ∀ X Y : CliffordAlgebra (realCliffordForm 2 1),
        pPlus21 * X = pPlus21 * Y →
        pPlus21 * NormedSpace.exp X = pPlus21 * NormedSpace.exp Y := by
      intro X Y hXY
      have h1mp : pPlus21 * (1 - pPlus21) = 0 := by
        rw [mul_sub, mul_one, pPlus21_mul_self, sub_self]
      have hmul_p : ∀ Z : CliffordAlgebra (realCliffordForm 2 1),
          pPlus21 * NormedSpace.exp Z = pPlus21 * NormedSpace.exp (pPlus21 * Z) := by
        intro Z
        have hZ : Z = pPlus21 * (pPlus21 * Z) + (1 - pPlus21) * Z := by
          rw [← mul_assoc, pPlus21_mul_self, ← add_mul, add_sub_cancel, one_mul]
        conv_lhs =>
          rw [hZ, exp_idem_split pPlus21_mul_self (commute_pPlus21 _) (commute_pPlus21 _)]
        rw [mul_add, ← mul_assoc, pPlus21_mul_self, ← mul_assoc, h1mp, zero_mul, add_zero]
      rw [hmul_p X, hmul_p Y, hXY]
    refine hsplit _ _ ?_
    rw [log21Reg_def, log21Reg_def,
      log21_A0PlusReg_of_pos c2p (e12 hpq21_cases_eq) x (by linarith),
      log21_A0PlusReg_of_pos c2p UP x (by linarith),
      log21_A0Plus_of_pos c2p (e12 hpq21_cases_eq) (by linarith),
      log21_A0Plus_of_pos c2p UP (by linarith),
      log21_A0MinusReg_of_zero_zero c2m example11_UM x haM (hsM _) hDM,
      log21_A0MinusReg_of_zero_zero c2m 0 x haM (hsM _) hDM,
      log21_A12Minus_of_zero_zero c1m haM (hsM _)]
    have hkill : pPlus21 * (1 - volI hpq21_cases_eq) = 0 := by
      rw [← two_smul_pMinus21, mul_smul_comm, pPlus21_mul_pMinus21, smul_zero]
    have hkill_e : ∀ (h : (2 : ℕ) + 1 = 3) (z : CliffordAlgebra (realCliffordForm 2 1)),
        pPlus21 * (z - z * volI h) = 0 := fun h z ↦ by
      rw [Subsingleton.elim h hpq21_cases_eq]
      have hz : z - z * volI hpq21_cases_eq = z * (1 - volI hpq21_cases_eq) := by
        rw [mul_sub, mul_one]
      rw [hz, ← mul_assoc, (commute_pPlus21 z).eq, mul_assoc, hkill, mul_zero]
    have ha : ∀ (h : (2 : ℕ) + 1 = 3) (a b c d : CliffordAlgebra (realCliffordForm 2 1)),
        (a + b + c + 0 + (d - b) * volI h) =
          (a + c + d * volI h) + (b - b * volI h) := fun h a b c d ↦ by
      rw [sub_mul]; abel
    rw [mul_smul_comm, mul_smul_comm]
    congr 1
    rw [ha _, mul_add, hkill_e _, add_zero]
    symm
    rw [ha _, mul_add, hkill_e _, add_zero]
  have hm_lim : Tendsto (fun x : ℝ ↦
      pMinus21 * NormedSpace.exp (log21Reg example11_A c1p c1m c2p c2m UP 0 x))
      (𝓝[>] 0) (𝓝 (pMinus21 * example11_A)) := by
    have hmA0 : pMinus21 * example11_A = 0 := by
      have hkill := (D_minus21_iff_pMinus21_mul_vbvPart_eq_zero example11_A).mp hDM
      conv_lhs => rw [grade_decomp hpq21_cases_eq example11_A]
      rw [scalPart_apply, pseudoPart_apply, add_assoc (algebraMap ℝ _ _), ← vbvPart_apply,
        mul_add, mul_add, hkill, add_zero]
      have hc0 : coeff0 hpq21_cases_eq example11_A = -2 := by
        rw [example11_A_def, coeff0_ofCoeffs']
      have hc123 : coeff123 hpq21_cases_eq example11_A = -2 := by
        rw [example11_A_def, coeff123_ofCoeffs']
      rw [hc0, hc123, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, mul_smul_comm,
        pMinus21_mul_volI, smul_neg, add_neg_cancel]
    have hcont : Continuous (fun x : ℝ ↦ x • pMinus21) := continuous_id.smul continuous_const
    have hx_lim : Tendsto (fun x : ℝ ↦ x • pMinus21) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_smul] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hEq : ∀ᶠ x : ℝ in 𝓝[>] 0,
        pMinus21 * NormedSpace.exp (log21Reg example11_A c1p c1m c2p c2m UP 0 x) =
          x • pMinus21 := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      set X := log21Reg example11_A c1p c1m c2p c2m UP 0 x
      have hX_split : X = pMinus21 * (Real.log x • (1 : CliffordAlgebra (realCliffordForm 2 1))) +
          (1 - pMinus21) * X := by
        have hmX : pMinus21 * X = Real.log x • pMinus21 := by
          dsimp [X]
          rw [log21Reg_def, log21_A0PlusReg_of_pos c2p UP x (by linarith),
            log21_A0Plus_of_pos c2p UP (by linarith),
            log21_A0MinusReg_of_zero_zero c2m 0 x haM (hsM _) hDM,
            log21_A12Plus_of_pos c1p (by linarith),
            log21_A12Minus_of_zero_zero c1m haM (hsM _)]
          simp only [smul_zero, add_zero]
          have hkill_p : ∀ h : (2 : ℕ) + 1 = 3, pMinus21 * (1 + volI h) = 0 := fun h ↦ by
            rw [Subsingleton.elim h hpq21_cases_eq, ← two_smul_pPlus21, mul_smul_comm,
              pMinus21_mul_pPlus21, smul_zero]
          have hkill_s : ∀ (h : (2 : ℕ) + 1 = 3) (z : CliffordAlgebra (realCliffordForm 2 1)),
              pMinus21 * (z + z * volI h) = 0 := fun h z ↦ by
            have hz : z + z * volI h = z * (1 + volI h) := by
              rw [mul_add, mul_one]
            rw [hz, ← mul_assoc, (commute_pMinus21 z).eq, mul_assoc, hkill_p h, mul_zero]
          have ha : ∀ (h : (2 : ℕ) + 1 = 3) (a b c : CliffordAlgebra (realCliffordForm 2 1)),
              (a + b + c + (a - b) * volI h) =
                (a + a * volI h) + c + (b - b * volI h) :=
            fun h a b c ↦ by rw [sub_mul]; abel
          rw [mul_smul_comm, ha _, mul_add, mul_add, hkill_s _, zero_add]
          have h12z : pMinus21 * (((Real.sqrt (aPlusSq21 example11_A))⁻¹ *
              (Real.arctan2 (Real.sqrt (aPlusSq21 example11_A))
                (coeff0 (p := 2) (q := 1) (by decide) example11_A +
                  coeff123 (p := 2) (q := 1) (by decide) example11_A) +
                2 * Real.pi * (c1p : ℝ))) •
              ((1 + volI (p := 2) (q := 1) (by decide)) *
                vbvPart (p := 2) (q := 1) (by decide) example11_A)) = 0 := by
            rw [mul_smul_comm, ← mul_assoc, hkill_p _, zero_mul, smul_zero]
          have h12z' : pMinus21 * _ = 0 := h12z
          rw [h12z', zero_add, mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
            smul_mul_assoc, one_mul, mul_smul_comm, pMinus21_mul_volI, smul_neg,
            sub_neg_eq_add, ← two_smul ℝ, smul_smul,
            show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, one_smul]
        calc X = pMinus21 * X + (1 - pMinus21) * X := by
              rw [← add_mul, add_sub_cancel, one_mul]
          _ = pMinus21 * (Real.log x • 1) + (1 - pMinus21) * X := by
              rw [hmX, mul_smul_comm, mul_one]
      conv_lhs =>
        rw [hX_split, exp_idem_split pMinus21_mul_self (commute_pMinus21 _) (commute_pMinus21 _)]
      have h1mp : pMinus21 * (1 - pMinus21) = 0 := by
        rw [mul_sub, mul_one, pMinus21_mul_self, sub_self]
      rw [mul_add, ← mul_assoc, pMinus21_mul_self, ← mul_assoc, h1mp, zero_mul, add_zero,
        NormedSpace.exp_real_smul_one, Real.exp_log hx, mul_smul_comm, mul_one]
    rw [hmA0]
    exact hx_lim.congr' (EventuallyEq.symm hEq)
  have hsum := hp_lim.add hm_lim
  have hA : pPlus21 * example11_A + pMinus21 * example11_A = example11_A := by
    rw [← add_mul, pPlus21_add_pMinus21, one_mul]
  rw [hA] at hsum
  refine hsum.congr fun x ↦ ?_
  rw [← add_mul, pPlus21_add_pMinus21, one_mul]

end Cl21Examples

end Papers.arxiv_2305_09469

end
