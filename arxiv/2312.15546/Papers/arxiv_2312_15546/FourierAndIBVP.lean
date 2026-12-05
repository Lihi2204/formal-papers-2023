module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Tadmor, "Runge-Kutta methods are
   stable", arXiv:2312.15546v1, https://arxiv.org/abs/2312.15546. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.FourierSpectral
public import Papers.arxiv_2312_15546.SpectralSetStability

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fourier Differentiation Stability and Initial-Boundary Value Problems

Formalizes Section 5.2 (Proposition 5.8), Section 5.3 (Example 5.9), and the Equation (1.4)
transposed-symmetrizer counterexample of `arXiv:2312.15546v1` (*Runge-Kutta methods are stable*,
Eitan Tadmor, 2023) under standard Lean axioms.

## Source correspondence

- `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 304, 312 (`\label{eq:negative}`), 1225--1268
  (`\label{eq:Fourier-method}`, `\label{prop:Fourier}`, `\label{eq:H1-Fourier}`), and 1272--1313,
  1351--1365 (`\label{exm:IBVP-a}`, `\label{eq:IBVP-1st-order}`, `\label{eq:IBVP-transport-a}`).

## Formalization notes

1. Literal $H^1$ form $I + \mathbb{D}_N^* \mathbb{D}_N$ (`\label{prop:Fourier}`, lines 1241--1267)
   fails $Q^* H + H Q \le H$ ($N = 1$), $H \le 4I$ ($N \ge 2$), and RK3 exp-stability ($N = 2$);
   the GHT symmetrizer $(1 + N^2)^{-1}(I + \mathbb{D}_N^* W \mathbb{D}_N)$ repairs stability.
2. In `\label{eq:negative}` (lines 304, 312), $H_N L_N^\top + L_N H_N \le 0$ fails on
   $\mathrm{ibvpOneSidedDiff}\;2\;1\;1$ and $\mathrm{diag}(1, 2)$; $L^* H + H L \le 0$ holds.
-/

public section
noncomputable section
open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Pointwise
  Polynomial
namespace Papers.arxiv_2312_15546
section Helpers
private abbrev diffC (L : ℕ) [NeZero L] := (Matrix.fourierDiffMatrix1 L).map Complex.ofReal
private lemma real_smul_matrix {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    r • M = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]
private lemma re_wi_rsmul {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ) (M : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ n) : RCLike.re (weightedInner (r • M) x y) =
      r * RCLike.re (weightedInner M x y) := by
  rw [real_smul_matrix, weightedInner_apply, map_smul, LinearMap.smul_apply, inner_smul_right,
    RCLike.re_to_complex, Complex.re_ofReal_mul, ← weightedInner_apply]; rfl
private lemma re_wi_rsmul_one {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ)
    (x : EuclideanSpace ℂ n) : RCLike.re (weightedInner (r • (1 : Matrix n n ℂ)) x x) =
      r * ‖x‖ ^ 2 := by rw [re_wi_rsmul, weightedInner_one, inner_self_eq_norm_sq]
private lemma re_wi_zero {n : Type*} [Fintype n] [DecidableEq n] (x y : EuclideanSpace ℂ n) :
    RCLike.re (weightedInner (0 : Matrix n n ℂ) x y) = 0 := by simp [weightedInner_apply]
private lemma wi_one_add {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ n) : weightedInner (1 + M) x y = ⟪x, y⟫_ℂ + weightedInner M x y := by
  simp [weightedInner_apply, inner_add_right, toEuclideanLin, toLpLin_one]
private lemma wi_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (D M : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ n) : weightedInner (Dᴴ * M * D) x y =
      weightedInner M (D.toEuclideanLin x) (D.toEuclideanLin y) := by
  simp only [weightedInner_apply, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
private lemma loewner_le_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : ∀ x :
    EuclideanSpace ℂ n, RCLike.re (weightedInner A x x) ≤ RCLike.re (weightedInner B x x)) :
    A ≤ B := sub_nonneg.mp <| nonneg_iff_isHermitian_and_re_weightedInner_nonneg.mpr
  ⟨hB.sub hA, fun x ↦ by simpa [weightedInner_apply, map_sub, LinearMap.sub_apply,
    inner_sub_right, sub_nonneg] using h x⟩
private lemma two_re_wi_le_of_semi {n : Type*} [Fintype n] [DecidableEq n]
    {A H : Matrix n n ℂ} (hH : H.IsHermitian) {s : ℝ} (hle : Aᴴ * H + H * A ≤ s • H)
    (x : EuclideanSpace ℂ n) : 2 * RCLike.re (weightedInner H x (A.toEuclideanLin x)) ≤
      s * RCLike.re (weightedInner H x x) := by
  rw [re_weightedInner_self_apply_eq hH, ← re_wi_rsmul]; exact re_weightedInner_le_of_le hle x
private lemma symm_add_rsmul_le {n : Type*} [Fintype n] {c s : ℝ} (hc : 0 ≤ c)
    (A H : Matrix n n ℂ) (h : Aᴴ * H + H * A ≤ s • H) :
    Aᴴ * (c • H) + (c • H) * A ≤ s • (c • H) := by classical
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, show s • (c • H) - (Aᴴ * (c • H) + (c • H) * A)
    = c • (s • H - (Aᴴ * H + H * A)) by simp only [real_smul_matrix, mul_smul_comm,
      smul_mul_assoc, ← smul_add, smul_sub, smul_smul, mul_comm]]
  exact (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).smul hc
private lemma aeval_toEuclideanLin_of_mulVec_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (w : n → ℂ) (μ : ℂ) (hw : A *ᵥ w = μ • w) (P : ℝ[X]) :
    (Polynomial.aeval A P).toEuclideanLin (WithLp.toLp 2 w) =
      (Polynomial.aeval μ P) • WithLp.toLp 2 w := by
  have hpow (k : ℕ) : (A ^ k) *ᵥ w = (μ ^ k) • w := Nat.rec (by simp) (fun k ih ↦ by
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hw, smul_smul, ← pow_succ]) k
  refine WithLp.ofLp_injective 2 ?_
  change Polynomial.aeval A P *ᵥ w = Polynomial.aeval μ P • w
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, map_add, add_smul]
  | monomial k r => rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, real_smul_matrix, smul_mulVec, hpow k, smul_smul,
      Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
end Helpers

/-! ### Periodic Fourier Differentiation Method and Literal Counterexamples -/
section FourierMethodAndCounterexamples
/-- Periodic Fourier grid point `x_j = 2π j / (2N + 1)` for `j : ZMod (2 * N + 1)`. -/
def fourierGridPoint (N : ℕ) (j : ZMod (2 * N + 1)) : ℝ :=
  2 * Real.pi * (j.val : ℝ) / ((2 * N + 1 : ℕ) : ℝ)
theorem fourierGridPoint_def (N : ℕ) : fourierGridPoint N =
    fun j : ZMod (2 * N + 1) ↦ 2 * Real.pi * (j.val : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by rfl
@[simp, grind =] theorem fourierGridPoint_apply (N : ℕ) (j : ZMod (2 * N + 1)) :
    fourierGridPoint N j = 2 * Real.pi * (j.val : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by rfl
/-- Fourier advection operator `diag(sin x_j) D_N` (`\label{eq:Fourier-method}`). -/
def fourierAdvectionOp (N : ℕ) : Matrix (ZMod (2 * N + 1)) (ZMod (2 * N + 1)) ℂ :=
  Matrix.diagonal (fun j ↦ (Real.sin (fourierGridPoint N j) : ℂ)) *
    (Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal
theorem fourierAdvectionOp_def (N : ℕ) : fourierAdvectionOp N =
    Matrix.diagonal (fun j ↦ (Real.sin (fourierGridPoint N j) : ℂ)) *
      (Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal := by rfl
@[simp, grind =] theorem fourierAdvectionOp_apply (N : ℕ) (i j : ZMod (2 * N + 1)) :
    fourierAdvectionOp N i j = (Real.sin (fourierGridPoint N i) : ℂ) *
      ((Matrix.fourierDiffMatrix1 (2 * N + 1) i j : ℝ) : ℂ) := by
  rw [fourierAdvectionOp_def, Matrix.diagonal_mul, Matrix.map_apply]
/-- Standard discrete `H¹` symmetrizer `I + D_N* D_N`. -/
def fourierH1Symmetrizer (N : ℕ) : Matrix (ZMod (2 * N + 1)) (ZMod (2 * N + 1)) ℂ :=
  1 + ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal)ᴴ *
    ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal)
theorem fourierH1Symmetrizer_def (N : ℕ) : fourierH1Symmetrizer N =
    1 + ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal)ᴴ *
      ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal) := by rfl
@[simp, grind =] theorem fourierH1Symmetrizer_apply (N : ℕ) (i j : ZMod (2 * N + 1)) :
    fourierH1Symmetrizer N i j = (1 + ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map
      Complex.ofReal)ᴴ *
      ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal)) i j := by rfl
/-- `fourierH1Symmetrizer N` is Hermitian positive-definite for every `N : ℕ`. -/
theorem fourierH1Symmetrizer_posDef (N : ℕ) : (fourierH1Symmetrizer N).PosDef :=
  Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)
private lemma fourierDiffMatrix1_map_ofReal_eq (L : ℕ) [NeZero L] :
    diffC L = Matrix.fourierMultiplierMatrix L
      (fun k ↦ Complex.I * (Matrix.fourierSignedFreq1 L k : ℂ)) := by
  rw [diffC, Matrix.fourierDiffMatrix1_def]; refine Matrix.realFourierMultiplierMatrix_map_ofReal
    fun k ↦ by simp [Matrix.fourierSignedFreq1_neg]
private lemma dft_diffC_mulVec (L : ℕ) [NeZero L] (w : ZMod L → ℂ) (k : ZMod L) :
    ZMod.dft (diffC L *ᵥ w) k =
      (Complex.I * (Matrix.fourierSignedFreq1 L k : ℂ)) * ZMod.dft w k := by
  rw [fourierDiffMatrix1_map_ofReal_eq L, Matrix.dft_fourierMultiplierMatrix_mulVec]
private lemma sum_norm_diff1_mulVec_sq_le (N : ℕ) (w : ZMod (2 * N + 1) → ℂ) :
    ∑ j : ZMod (2 * N + 1), ‖(diffC (2 * N + 1) *ᵥ w) j‖ ^ 2 ≤
      (N : ℝ) ^ 2 * ∑ j : ZMod (2 * N + 1), ‖w j‖ ^ 2 := by
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (2 * N + 1 : ℝ))
  have h1 := ZMod.sum_norm_dft_sq_eq (diffC (2 * N + 1) *ᵥ w)
  have h2 := ZMod.sum_norm_dft_sq_eq w; push_cast at h1 h2
  rw [← h1, mul_left_comm, ← h2, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [dft_diffC_mulVec, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (by
      exact_mod_cast (by have := Matrix.abs_fourierSignedFreq1_le (2 * N + 1) k; omega :
        |Matrix.fourierSignedFreq1 (2 * N + 1) k| ≤ (N : ℤ))) 2) (sq_nonneg _)
private lemma wi_h1_eq (N : ℕ) (u : EuclideanSpace ℂ (ZMod (2 * N + 1))) :
    weightedInner (fourierH1Symmetrizer N) u u = ⟪u, u⟫_ℂ +
      ⟪(diffC (2 * N + 1)).toEuclideanLin u, (diffC (2 * N + 1)).toEuclideanLin u⟫_ℂ := by
  rw [fourierH1Symmetrizer_def, wi_one_add, ← Matrix.mul_one (diffC (2 * N + 1))ᴴ, wi_conj_mul,
    weightedInner_one]

/-- Plancherel `H¹` norm identity for `fourierH1Symmetrizer` (`\label{eq:H1-Fourier}`). -/
theorem fourierH1Symmetrizer_weightedNorm_sq (N : ℕ) (u : EuclideanSpace ℂ (ZMod (2 * N + 1))) :
    weightedNorm (fourierH1Symmetrizer N) u ^ 2 = ((2 * N + 1 : ℝ)⁻¹) *
      ∑ k : ZMod (2 * N + 1), (1 + (Matrix.fourierSignedFreq1 (2 * N + 1) k : ℝ) ^ 2) *
        ‖ZMod.dft u.ofLp k‖ ^ 2 := by
  have h1 := ZMod.sum_norm_dft_sq_eq u.ofLp
  have h2 := ZMod.sum_norm_dft_sq_eq (diffC (2 * N + 1) *ᵥ u.ofLp); push_cast at h1 h2
  simp_rw [dft_diffC_mulVec, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow,
    sq_abs] at h2
  rw [sq_weightedNorm (Matrix.nonneg_iff_posSemidef.mpr
    (fourierH1Symmetrizer_posDef N).posSemidef), wi_h1_eq, map_add, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, show ‖(diffC (2 * N + 1)).toEuclideanLin u‖
      ^ 2 = ∑ j, ‖(diffC (2 * N + 1) *ᵥ u.ofLp) j‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq]; rfl,
    eq_inv_mul_iff_mul_eq₀ (by positivity : (2 * N + 1 : ℝ) ≠ 0), mul_add, ← h1, ← h2,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
private lemma diff1_mulVec_gridCos (L : ℕ) [NeZero L] {m : ℤ} (hm : 2 * |m| < (L : ℤ)) :
    diffC L *ᵥ (fun j ↦ (Matrix.gridCos L m j : ℂ)) =
      -((m : ℂ) • fun j ↦ (Matrix.gridSin L m j : ℂ)) := by
  ext i; have h := congrFun (Matrix.fourierDiffMatrix1_mulVec_gridCos L hm) i
  simpa [diffC, mulVec, dotProduct] using congrArg Complex.ofReal h
private lemma diff1_mulVec_const (L : ℕ) [NeZero L] :
    diffC L *ᵥ (fun _ : ZMod L ↦ (1 : ℂ)) = 0 := by
  ext i; have h0 := congrFun (Matrix.fourierDiffMatrix1_mulVec_const L 1) i
  simpa [diffC, mulVec, dotProduct] using congrArg Complex.ofReal h0
private lemma zmod3_sum {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
  rw [← (ZMod.finEquiv 3).sum_comp, Fin.sum_univ_three]; rfl
private lemma fourierAdvectionOp_one_basis_action :
    let e₀ : ZMod 3 → ℂ := fun _ ↦ 1; let e₁ : ZMod 3 → ℂ := fun j ↦ if j = 0 then 2 else -1
    fourierAdvectionOp 1 *ᵥ e₀ = 0 ∧ fourierAdvectionOp 1 *ᵥ e₁ = -e₀ + (1 / 2 : ℂ) • e₁ ∧
      diffC 3 *ᵥ e₀ = 0 ∧ ((diffC 3)ᴴ * diffC 3) *ᵥ e₁ = e₁ := by
  intro e₀ e₁; have hz3 : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hne : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide
  have hgrid j : (Matrix.gridCos 3 1 j : ℂ) = e₁ j / 2 ∧ Matrix.gridSin 3 1 j =
      if j = 0 then 0 else if j = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2) := by
    rcases hz3 j with rfl | rfl | rfl <;>
      simp only [e₁, hne, ↓reduceIte, Matrix.gridCos_apply, Matrix.gridSin_apply]
    · simp
    · rw [show (1 : ZMod 3).val = 1 from rfl, show 2 * Real.pi * (1 : ℤ) * (1 : ℕ) / (3 : ℕ) =
          Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three,
        Real.sin_pi_sub, Real.sin_pi_div_three]; push_cast; norm_num
    · rw [show (2 : ZMod 3).val = 2 from rfl, show 2 * Real.pi * (1 : ℤ) * (2 : ℕ) / (3 : ℕ) =
          Real.pi / 3 + Real.pi by push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_three,
        Real.sin_add_pi, Real.sin_pi_div_three]; push_cast; norm_num
  have he₁ : e₁ = (2 : ℂ) • (fun j : ZMod 3 ↦ (Matrix.gridCos 3 1 j : ℂ)) :=
    funext fun j ↦ by rw [Pi.smul_apply, smul_eq_mul, (hgrid j).1]; ring
  have hD_e₁ : diffC 3 *ᵥ e₁ = (-2 : ℂ) • (fun j : ZMod 3 ↦ (Matrix.gridSin 3 1 j : ℂ)) := by
    rw [he₁, mulVec_smul, diff1_mulVec_gridCos 3 (by norm_num)]; ext j; simp [smul_eq_mul]
  refine ⟨by rw [fourierAdvectionOp_def, ← mulVec_mulVec, diff1_mulVec_const 3, mulVec_zero], ?_,
    diff1_mulVec_const 3, ?_⟩
  · rw [fourierAdvectionOp_def, ← mulVec_mulVec, hD_e₁]; ext j
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, show Real.sin (fourierGridPoint 1 j) =
      Matrix.gridSin 3 1 j by simp [fourierGridPoint_apply, Matrix.gridSin_apply], (hgrid j).2]
    have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    rcases hz3 j with rfl | rfl | rfl <;> simp [e₀, e₁, hne] <;>
      linear_combination -(1 / 2 : ℂ) * hsq
  · have hDT : (diffC 3)ᴴ = -diffC 3 := by
      ext i j; simp only [diffC, conjTranspose_apply, Matrix.neg_apply, Matrix.map_apply,
        Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast congrFun (congrFun (Matrix.transpose_fourierDiffMatrix1 3) i) j
    rw [← mulVec_mulVec, hD_e₁, hDT, neg_mulVec, mulVec_smul, he₁]; ext i
    have h0 : (diffC 3 *ᵥ fun j ↦ (Matrix.gridSin 3 1 j : ℂ)) i =
        (Matrix.gridCos 3 1 i : ℂ) := by
      simpa [diffC, mulVec, dotProduct] using congrArg Complex.ofReal
        (congrFun (Matrix.fourierDiffMatrix1_mulVec_gridSin 3 (m := 1) (by norm_num)) i)
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, h0]; ring

/-- Failure of `Q* H + H Q ≤ H` for `fourierH1Symmetrizer 1` at `N = 1`. -/
theorem fourierH1Symmetrizer_fails_semiBounded_one :
    ¬ ((fourierAdvectionOp 1)ᴴ * fourierH1Symmetrizer 1 +
        fourierH1Symmetrizer 1 * fourierAdvectionOp 1 ≤ (1 : ℝ) • fourierH1Symmetrizer 1) := by
  intro hle; obtain ⟨hQ0, hQ1, hD0, hDD1⟩ := fourierAdvectionOp_one_basis_action
  let e₀ : ZMod 3 → ℂ := fun _ ↦ 1; let e₁ : ZMod 3 → ℂ := fun j ↦ if j = 0 then 2 else -1
  let w : ZMod 3 → ℂ := (-1 : ℂ) • e₀ + e₁
  have hH0 : fourierH1Symmetrizer 1 *ᵥ e₀ = e₀ := by
    rw [fourierH1Symmetrizer_def, add_mulVec, one_mulVec, ← mulVec_mulVec, hD0]; simp
  have hH1 : fourierH1Symmetrizer 1 *ᵥ e₁ = (2 : ℂ) • e₁ := by
    rw [fourierH1Symmetrizer_def, add_mulVec, one_mulVec, hDD1]; ext j; simp; ring
  have hineq := two_re_wi_le_of_semi (fourierH1Symmetrizer_posDef 1).isHermitian hle
    (WithLp.toLp 2 w)
  simp_rw [one_mul, weightedInner_apply, inner_toEuclideanLin_eq_dotProduct] at hineq
  change 2 * (star w ⬝ᵥ (fourierH1Symmetrizer 1 *ᵥ (fourierAdvectionOp 1 *ᵥ w))).re ≤
    (star w ⬝ᵥ (fourierH1Symmetrizer 1 *ᵥ w)).re at hineq
  have hne : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 := by decide
  rw [show fourierH1Symmetrizer 1 *ᵥ (fourierAdvectionOp 1 *ᵥ w) = -e₀ + e₁ by
      rw [mulVec_add, mulVec_smul, hQ0, smul_zero, zero_add, hQ1, mulVec_add, mulVec_neg,
        mulVec_smul, hH0, hH1]; ext j; simp,
    show fourierH1Symmetrizer 1 *ᵥ w = -e₀ + (2 : ℂ) • e₁ by
      rw [mulVec_add, mulVec_smul, hH0, hH1]; ext j; simp,
    dotProduct, dotProduct, zmod3_sum, zmod3_sum] at hineq
  simp [w, e₀, e₁, hne] at hineq; norm_num at hineq

/-- Failure of `H_N ≤ 4I` for `fourierH1Symmetrizer N` when `2 ≤ N`. -/
theorem fourierH1Symmetrizer_fails_upper_bound {N : ℕ} (hN : 2 ≤ N) :
    ¬ (fourierH1Symmetrizer N ≤ (4 : ℝ) • 1) := by
  intro hle; let v : ZMod (2 * N + 1) → ℂ :=
    fun j ↦ ZMod.stdAddChar (((N : ℤ) : ZMod (2 * N + 1)) * j); let u := WithLp.toLp 2 v
  have hDv : diffC (2 * N + 1) *ᵥ v = (Complex.I * (N : ℂ)) • v := by
    rw [fourierDiffMatrix1_map_ofReal_eq, Matrix.fourierMultiplierMatrix_mulVec_stdAddChar,
      Matrix.fourierSignedFreq1_intCast (2 * N + 1)
        (by rw [abs_of_nonneg (Int.natCast_nonneg N)]; omega)]
    ext j; simp [v, smul_eq_mul]
  have hnorm_u : ‖u‖ ^ 2 = (2 * N + 1 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [u, v, ZMod.stdAddChar_apply]
  have hineq := re_weightedInner_le_of_le hle u
  rw [wi_h1_eq, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, re_wi_rsmul_one, hnorm_u,
    show (diffC (2 * N + 1)).toEuclideanLin u = (Complex.I * (N : ℂ)) • u from
      WithLp.ofLp_injective 2 hDv, norm_smul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_natCast, mul_pow, hnorm_u] at hineq
  nlinarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]

/-- Impossibility at `N = 1` of any `H.PosDef` with `I ≤ H ≤ 4I` and `Q₁* H + H Q₁ ≤ H`. -/
theorem fourierSymmetrizer_cond_four_impossible_at_one :
    ¬ ∃ H : Matrix (ZMod 3) (ZMod 3) ℂ, H.PosDef ∧ (1 : ℝ) • 1 ≤ H ∧ H ≤ (4 : ℝ) • 1 ∧
      (fourierAdvectionOp 1)ᴴ * H + H * fourierAdvectionOp 1 ≤ H := by
  rintro ⟨H, hH, hlo, hhi, hsemi⟩; obtain ⟨hQ₀, hQ₁, _, _⟩ := fourierAdvectionOp_one_basis_action
  let v₀ : EuclideanSpace ℂ (ZMod 3) := WithLp.toLp 2 (fun _ : ZMod 3 ↦ (1 : ℂ))
  let v₁ : EuclideanSpace ℂ (ZMod 3) := WithLp.toLp 2 (fun j : ZMod 3 ↦ if j = 0 then 2 else -1)
  let a := (weightedInner H v₀ v₀).re; let b := (weightedInner H v₀ v₁).re
  let c := (weightedInner H v₁ v₁).re; have hne : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 := by decide
  have hsym01 : (weightedInner H v₁ v₀).re = b := by
    rw [← weightedInner_conj_symm hH.isHermitian v₀ v₁, RCLike.star_def, Complex.conj_re]
  have hform (x₁ y₁ x₂ y₂ : ℝ) : (weightedInner H ((x₁ : ℂ) • v₀ + (y₁ : ℂ) • v₁)
      ((x₂ : ℂ) • v₀ + (y₂ : ℂ) • v₁)).re =
      x₁ * x₂ * a + (x₁ * y₂ + y₁ * x₂) * b + y₁ * y₂ * c := by
    simp only [weightedInner_add_left, weightedInner_add_right, weightedInner_smul_left,
      weightedInner_smul_right, RCLike.star_def, Complex.conj_ofReal, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsym01]
    dsimp [a, b, c]; ring
  have ha_ge : 3 ≤ a := by
    have h := re_weightedInner_le_of_le hlo v₀; rw [re_wi_rsmul_one, EuclideanSpace.norm_sq_eq,
      zmod3_sum] at h; simp [v₀, RCLike.re_to_complex] at h; linarith
  have hc_le : c ≤ 24 := (re_weightedInner_le_of_le hhi v₁).trans_eq <| by
    rw [re_wi_rsmul_one, EuclideanSpace.norm_sq_eq, zmod3_sum]; simp [v₁, hne]; norm_num
  have hquad (x y : ℝ) : 0 ≤ a * x ^ 2 + (2 * a + b) * x * y + 2 * b * y ^ 2 := by
    let u : EuclideanSpace ℂ (ZMod 3) := (x : ℂ) • v₀ + (y : ℂ) • v₁
    have hineq := re_weightedInner_le_of_le hsemi u
    have hQv₀ : (fourierAdvectionOp 1).toEuclideanLin v₀ = 0 := WithLp.ofLp_injective 2 hQ₀
    have hQv₁ : (fourierAdvectionOp 1).toEuclideanLin v₁ = -v₀ + (1 / 2 : ℂ) • v₁ :=
      WithLp.ofLp_injective 2 hQ₁
    rw [← re_weightedInner_self_apply_eq hH.isHermitian, show (fourierAdvectionOp
        1).toEuclideanLin u = ((-y : ℝ) : ℂ) • v₀ + ((y / 2 : ℝ) : ℂ) • v₁ by
      simp only [u, map_add, map_smul, hQv₀, hQv₁, smul_zero, zero_add, smul_add, smul_neg,
        smul_smul]; push_cast; module] at hineq
    change 2 * (weightedInner H u _).re ≤ (weightedInner H u u).re at hineq
    rw [hform x y (-y) (y / 2), hform x y x y] at hineq; linarith
  have hb_eq : b = 2 * a := by
    have h0 := hquad (-(2 * a + b)) (2 * a)
    rw [show a * (-(2 * a + b)) ^ 2 + (2 * a + b) * (-(2 * a + b)) * (2 * a) +
        2 * b * (2 * a) ^ 2 = -a * (2 * a - b) ^ 2 by ring] at h0
    linarith [sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg (2 * a - b)))]
  let w : EuclideanSpace ℂ (ZMod 3) := ((2 : ℝ) : ℂ) • v₀ + ((-1 : ℝ) : ℂ) • v₁
  have hw := re_weightedInner_le_of_le hlo w
  rw [re_wi_rsmul_one, EuclideanSpace.norm_sq_eq, show 1 * ∑ x : ZMod 3, ‖w.ofLp x‖ ^ 2 = 18 by
      simp [w, v₀, v₁, zmod3_sum, hne]; norm_num, RCLike.re_to_complex,
    show (weightedInner H w w).re = 4 * a - 4 * b + c by
      simpa [w] using (hform 2 (-1) 2 (-1)).trans (by ring)] at hw; linarith

/-- Literal exponential-bound counterexample at `N = 2` (`2N + 1 = 5`) for 3-stage RK with
`Δt = 4/5`: an eigenmode grows faster than `e^{t_m/2}` in every `H`-norm and `ℓ²`. -/
theorem fourierProp58_literal_exp_counterexample :
    let u₀ : ZMod 5 → ℂ := fun j ↦
      -(1 - Complex.I) + (2 : ℂ) * Real.cos (fourierGridPoint 2 j) -
        (1 + Complex.I) * Real.cos (2 * fourierGridPoint 2 j)
    (0 : ℝ) ≤ (4 / 5 : ℝ) ∧ (4 / 5 : ℝ) * (2 : ℝ) ≤ Real.sqrt 3 ∧ u₀ ≠ 0 ∧
      fourierAdvectionOp 2 *ᵥ u₀ = ((1 + Complex.I) / 2) • u₀ ∧
      Real.exp ((4 / 5 : ℝ) / 2) <
        ‖Polynomial.aeval (((4 / 5 : ℝ) : ℂ) * ((1 + Complex.I) / 2)) rkPoly3‖ ∧
      ∀ H : Matrix (ZMod 5) (ZMod 5) ℂ, H.PosDef → ∃ m : ℕ,
        (1 + Real.sqrt 2) * Real.exp ((m : ℝ) * (4 / 5 : ℝ) / 2) *
            weightedNorm H (WithLp.toLp 2 u₀) <
          weightedNorm H
            (rkIterate rkPoly3 (4 / 5) (fourierAdvectionOp 2) (WithLp.toLp 2 u₀) m) ∧
        2 * 2 * (1 + Real.sqrt 2) * Real.exp ((m : ℝ) * (4 / 5 : ℝ) / 2) *
            ‖WithLp.toLp 2 u₀‖ <
          ‖rkIterate rkPoly3 (4 / 5) (fourierAdvectionOp 2) (WithLp.toLp 2 u₀) m‖ := by
  intro u₀; let z₀ : ℂ := ((4 / 5 : ℝ) : ℂ) * ((1 + Complex.I) / 2)
  let lam := Polynomial.aeval z₀ rkPoly3
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hx : 2 * fourierGridPoint 2 (1 : ZMod 5) = 4 * Real.pi / 5 := by
      simp [fourierGridPoint_apply, show (1 : ZMod 5).val = 1 from rfl]; ring
    have h1 : 1 - Real.cos (2 * fourierGridPoint 2 (1 : ZMod 5)) = 0 := by
      simpa [u₀, -fourierGridPoint_apply, -Complex.ofReal_cos] using congrArg
        (fun f : ZMod 5 → ℂ ↦ (f 1).im) h0
    linarith [Real.pi_pos, Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2 * fourierGridPoint 2 1)
      (by rw [hx]; linarith [Real.pi_pos]) (by rw [hx]; linarith [Real.pi_pos])]
  have heig : fourierAdvectionOp 2 *ᵥ u₀ = ((1 + Complex.I) / 2) • u₀ := by
    have hDc (m : ℤ) (hm : 2 * |m| < 5) : diffC 5 *ᵥ (fun j ↦ (Real.cos ((m : ℝ) *
        fourierGridPoint 2 j) : ℂ)) = -((m : ℂ) • fun j ↦ (Real.sin ((m : ℝ) *
        fourierGridPoint 2 j) : ℂ)) := by
      simpa only [Matrix.gridCos_apply, Matrix.gridSin_apply,
        show ∀ j, 2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (5 : ℕ) = (m : ℝ) * fourierGridPoint 2 j
          from fun j ↦ by simp only [fourierGridPoint_apply]; push_cast; ring] using
        diff1_mulVec_gridCos 5 hm
    have hDu₀ : diffC 5 *ᵥ u₀ = (-2 : ℂ) • (fun j ↦ (Real.sin (fourierGridPoint 2 j) : ℂ)) +
        ((2 : ℂ) * (1 + Complex.I)) • (fun j ↦ (Real.sin (2 * fourierGridPoint 2 j) : ℂ)) := by
      rw [show u₀ = (-(1 - Complex.I) : ℂ) • (fun _ : ZMod 5 ↦ (1 : ℂ)) + (2 : ℂ) •
          (fun j ↦ (Real.cos ((1 : ℤ) * fourierGridPoint 2 j) : ℂ)) + (-(1 + Complex.I) : ℂ) •
          (fun j ↦ (Real.cos ((2 : ℤ) * fourierGridPoint 2 j) : ℂ)) by ext j; simp [u₀]; ring,
        mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, diff1_mulVec_const 5,
        smul_zero, zero_add, hDc 1 (by norm_num), hDc 2 (by norm_num)]; ext j; simp; ring
    rw [fourierAdvectionOp_def, ← mulVec_mulVec, hDu₀]; ext j
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; set x := fourierGridPoint 2 j
    have hs2 : (Real.sin x : ℂ) ^ 2 = (1 - (Real.cos (2 * x) : ℂ)) / 2 := by exact_mod_cast
      (by linarith [Real.cos_two_mul x, Real.sin_sq_add_cos_sq x] :
        Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2)
    have hsp : 2 * (Real.sin x : ℂ) * (Real.sin (2 * x) : ℂ) =
        (Real.cos x : ℂ) - (Real.cos (2 * x) : ℂ) := by
      have h1 := Real.cos_sub x (2 * x); have h2 := Real.cos_add x (2 * x)
      rw [show x - 2 * x = -x by ring, Real.cos_neg] at h1
      rw [show x + 2 * x = (j.val : ℝ) * (2 * Real.pi) - 2 * x by
          simp only [x, fourierGridPoint_apply]; norm_num; ring,
        Real.cos_nat_mul_two_pi_sub] at h2
      exact_mod_cast show 2 * Real.sin x * Real.sin (2 * x) = _ by linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₀, x]
    linear_combination (-2 : ℂ) * hs2 + (1 + Complex.I) * hsp -
      ((1 - (Real.cos (2 * x) : ℂ)) / 2) * Complex.I_sq
  have hamp_gt : Real.exp ((4 / 5 : ℝ) / 2) < ‖lam‖ := by
    have hexp := Real.exp_bound' (x := 2 / 5) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have hlam : lam = ((517 / 375 : ℝ) : ℂ) + ((218 / 375 : ℝ) : ℂ) * Complex.I := by
      rw [show lam = Polynomial.aeval z₀ rkPoly3 from rfl, aeval_rkPoly3, Complex.real_smul,
        Complex.real_smul]; apply Complex.ext <;> simp [z₀, pow_succ] <;> norm_num
    have hsq : (1681 / 1125 : ℝ) ^ 2 < ‖lam‖ ^ 2 := by
      rw [hlam, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; norm_num
    rw [show (4 / 5 : ℝ) / 2 = 2 / 5 by norm_num]; nlinarith [norm_nonneg lam]
  refine ⟨by norm_num, Real.le_sqrt_of_sq_le (by norm_num), hu₀_ne, heig, hamp_gt, fun H hH ↦ ?_⟩
  let v₀ : EuclideanSpace ℂ (ZMod 5) := WithLp.toLp 2 u₀
  have hstep : (rkStep rkPoly3 (4 / 5) (fourierAdvectionOp 2)).toEuclideanLin v₀ = lam • v₀ := by
    rw [rkStep_apply]; exact aeval_toEuclideanLin_of_mulVec_smul _ u₀ z₀
      (by rw [real_smul_matrix, smul_mulVec, heig, smul_smul]) rkPoly3
  have hiter (m : ℕ) : rkIterate rkPoly3 (4 / 5) (fourierAdvectionOp 2) v₀ m =
      (lam ^ m) • v₀ := Nat.rec (by simp) (fun m ih ↦ by
    rw [rkIterate_succ, ih, map_smul, hstep, smul_smul, ← pow_succ]) m
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 * (1 + Real.sqrt 2))
    ((one_lt_div (Real.exp_pos ((4 / 5 : ℝ) / 2))).mpr hamp_gt)
  rw [div_pow, ← Real.exp_nat_mul, lt_div_iff₀ (Real.exp_pos _), ← mul_div_assoc] at hm
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ hu₀_ne (funext fun j ↦ congrArg (·.ofLp j) h0)
  refine ⟨m, ?_, by rw [hiter m, norm_smul, norm_pow]; nlinarith [norm_pos_iff.mpr hv₀]⟩
  rw [hiter m, weightedNorm_smul, norm_pow]; exact mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg 2])
      (Real.exp_pos _).le).trans_lt hm) (lt_of_le_of_ne (weightedNorm_nonneg H v₀)
        (Ne.symm ((weightedNorm_eq_zero_iff hH v₀).not.mpr hv₀)))
end FourierMethodAndCounterexamples

/-! ### Goodman--Hou--Tadmor Modified $H^1$ Symmetrizer and Repaired Fourier Stability -/
section RepairedFourierMethod
/-- Goodman--Hou--Tadmor trigonometric weight `W_N = diag((1 + cos x_j) / 2)`. -/
def fourierGHTWeight (N : ℕ) : Matrix (ZMod (2 * N + 1)) (ZMod (2 * N + 1)) ℂ :=
  Matrix.diagonal fun j ↦ (((1 + Real.cos (fourierGridPoint N j)) / 2 : ℝ) : ℂ)
theorem fourierGHTWeight_def (N : ℕ) : fourierGHTWeight N =
    Matrix.diagonal fun j ↦ (((1 + Real.cos (fourierGridPoint N j)) / 2 : ℝ) : ℂ) := by rfl
@[simp, grind =] theorem fourierGHTWeight_apply (N : ℕ) (i j : ZMod (2 * N + 1)) :
    fourierGHTWeight N i j = Matrix.diagonal (fun k ↦
      (((1 + Real.cos (fourierGridPoint N k)) / 2 : ℝ) : ℂ)) i j := by rfl
/-- Goodman--Hou--Tadmor weighted derivative seminorm matrix `D_N* W_N D_N`. -/
def fourierGHTDerivativeForm (N : ℕ) : Matrix (ZMod (2 * N + 1)) (ZMod (2 * N + 1)) ℂ :=
  ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal)ᴴ * fourierGHTWeight N *
    ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal)
theorem fourierGHTDerivativeForm_def (N : ℕ) : fourierGHTDerivativeForm N =
    ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal)ᴴ * fourierGHTWeight N *
      ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal) := by rfl
@[simp, grind =] theorem fourierGHTDerivativeForm_apply (N : ℕ) (i j : ZMod (2 * N + 1)) :
    fourierGHTDerivativeForm N i j = (((Matrix.fourierDiffMatrix1 (2 * N + 1)).map
      Complex.ofReal)ᴴ * fourierGHTWeight N *
      ((Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal)) i j := by rfl
/-- Normalized Goodman--Hou--Tadmor symmetrizer `(1 + N^2)^{-1}(I + D_N* W_N D_N)`. -/
def fourierGHTSymmetrizer (N : ℕ) : Matrix (ZMod (2 * N + 1)) (ZMod (2 * N + 1)) ℂ :=
  (((1 + (N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • (1 + fourierGHTDerivativeForm N)
theorem fourierGHTSymmetrizer_def (N : ℕ) : fourierGHTSymmetrizer N =
    (((1 + (N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • (1 + fourierGHTDerivativeForm N) := by rfl
@[simp, grind =] theorem fourierGHTSymmetrizer_apply (N : ℕ) (i j : ZMod (2 * N + 1)) :
    fourierGHTSymmetrizer N i j =
      ((((1 + (N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • (1 + fourierGHTDerivativeForm N)) i j := by rfl
private lemma fourierGHTDerivativeForm_posSemidef (N : ℕ) :
    (fourierGHTDerivativeForm N).PosSemidef :=
  fourierGHTDerivativeForm_def N ▸ fourierGHTWeight_def N ▸ (Matrix.posSemidef_diagonal_iff.mpr
    fun j ↦ Complex.zero_le_real.mpr (by linarith [Real.neg_one_le_cos (fourierGridPoint N j)])
    ).conjTranspose_mul_mul_same _
/-- `fourierGHTSymmetrizer N` is Hermitian positive-definite for every `N : ℕ`. -/
theorem fourierGHTSymmetrizer_posDef (N : ℕ) : (fourierGHTSymmetrizer N).PosDef := by
  rw [fourierGHTSymmetrizer_def, ← real_smul_matrix]
  exact (Matrix.PosDef.one.add_posSemidef (fourierGHTDerivativeForm_posSemidef N)).smul
    (by positivity)
private lemma re_wi_fourierGHTDerivativeForm (N : ℕ) (u : EuclideanSpace ℂ (ZMod (2 * N + 1))) :
    RCLike.re (weightedInner (fourierGHTDerivativeForm N) u u) = ∑ j : ZMod (2 * N + 1),
      ((1 + Real.cos (fourierGridPoint N j)) / 2) * ‖(diffC (2 * N + 1) *ᵥ u.ofLp) j‖ ^ 2 := by
  rw [fourierGHTDerivativeForm_def, wi_conj_mul, weightedInner_apply,
    inner_toEuclideanLin_eq_dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [fourierGHTWeight_def, mulVec_diagonal]
  change (star ((_ *ᵥ u.ofLp) j) * (((_ : ℝ) : ℂ) * (_ *ᵥ u.ofLp) j)).re = _
  rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Uniform condition-number bounds `(1 + N^2)^{-1} I ≤ H~_N ≤ I`. -/
theorem fourierGHTSymmetrizer_bounds (N : ℕ) :
    (((1 + (N : ℝ) ^ 2)⁻¹ : ℝ) •
        (1 : Matrix (ZMod (2 * N + 1)) (ZMod (2 * N + 1)) ℂ) ≤ fourierGHTSymmetrizer N) ∧
      (fourierGHTSymmetrizer N ≤ (1 : ℝ) • 1) := by
  let c : ℝ := (1 + (N : ℝ) ^ 2)⁻¹; have hc : 0 < c := by positivity
  have hH : fourierGHTSymmetrizer N = c • (1 + fourierGHTDerivativeForm N) :=
    (fourierGHTSymmetrizer_def N).trans (real_smul_matrix c _).symm
  refine ⟨by rw [hH, ← sub_nonneg, ← smul_sub, add_sub_cancel_left,
      Matrix.nonneg_iff_posSemidef]; exact (fourierGHTDerivativeForm_posSemidef N).smul hc.le,
    loewner_le_of_isHermitian (fourierGHTSymmetrizer_posDef N).isHermitian
      (Matrix.PosDef.one.smul zero_lt_one).isHermitian fun u ↦ ?_⟩
  have hd : RCLike.re (weightedInner (fourierGHTDerivativeForm N) u u) ≤ (N : ℝ) ^ 2 * ‖u‖ ^ 2 :=
    (re_wi_fourierGHTDerivativeForm N u).symm ▸ (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left
      (sq_nonneg _) (by linarith [Real.cos_le_one (fourierGridPoint N j)])).trans
      ((sum_norm_diff1_mulVec_sq_le N u.ofLp).trans_eq (by rw [EuclideanSpace.norm_sq_eq]))
  rw [hH, re_wi_rsmul, wi_one_add, map_add, inner_self_eq_norm_sq, re_wi_rsmul_one, one_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hc.le).trans_eq
    (by dsimp [c]; field_simp [(by positivity : (0 : ℝ) < 1 + (N : ℝ) ^ 2).ne'])
private lemma freqModulate_pm_one (N : ℕ) (v : ZMod (2 * N + 1) → ℂ) (j : ZMod (2 * N + 1)) :
    ZMod.freqModulate (1 : ZMod (2 * N + 1)) v j = ((Real.cos (fourierGridPoint N j) : ℂ) +
      (Real.sin (fourierGridPoint N j) : ℂ) * Complex.I) * v j ∧
    ZMod.freqModulate (-1 : ZMod (2 * N + 1)) v j = ((Real.cos (fourierGridPoint N j) : ℂ) -
      (Real.sin (fourierGridPoint N j) : ℂ) * Complex.I) * v j := by
  have hc : ZMod.stdAddChar j = (Real.cos (fourierGridPoint N j) : ℂ) +
      (Real.sin (fourierGridPoint N j) : ℂ) * Complex.I := by
    conv_lhs => rw [show j = ((j.val : ℤ) : ZMod (2 * N + 1)) by simp, ZMod.stdAddChar_coe]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((j.val : ℤ) : ℂ) / ((2 * N + 1 : ℕ) : ℂ) =
        ((fourierGridPoint N j : ℝ) : ℂ) * Complex.I by
          simp only [fourierGridPoint_apply, Complex.ofReal_div, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_natCast, Int.cast_natCast]; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [ZMod.freqModulate_apply, ZMod.freqModulate_apply, one_mul, neg_one_mul,
    ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    ← ZMod.stdAddChar_apply, hc]
  exact ⟨rfl, by simp only [Complex.conj_ofReal, map_add, map_mul, Complex.conj_I]; ring⟩
private lemma dft_sin_mulVec (N : ℕ) (v : ZMod (2 * N + 1) → ℂ) (k : ZMod (2 * N + 1)) :
    ZMod.dft (Matrix.diagonal (fun j : ZMod (2 * N + 1) ↦
        (Real.sin (fourierGridPoint N j) : ℂ)) *ᵥ v) k =
      (ZMod.dft v (k - 1) - ZMod.dft v (k + 1)) / (2 * Complex.I) := by
  rw [show Matrix.diagonal (fun j : ZMod (2 * N + 1) ↦ (Real.sin (fourierGridPoint N j) : ℂ)) *ᵥ
      v = ((2 * Complex.I)⁻¹ : ℂ) • (ZMod.freqModulate (1 : ZMod (2 * N + 1)) v -
        ZMod.freqModulate (-1 : ZMod (2 * N + 1)) v) by
      ext j; simp only [mulVec_diagonal, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        (freqModulate_pm_one N v j).1, (freqModulate_pm_one N v j).2]
      field_simp [Complex.I_ne_zero]; ring]
  simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ZMod.dft_freqModulate,
    ZMod.cyclicTranslate_apply, sub_neg_eq_add, div_eq_inv_mul]
private lemma dft_ghtWeight_mulVec (N : ℕ) (v : ZMod (2 * N + 1) → ℂ) (k : ZMod (2 * N + 1)) :
    ZMod.dft (fourierGHTWeight N *ᵥ v) k =
      (2 * ZMod.dft v k + ZMod.dft v (k - 1) + ZMod.dft v (k + 1)) / 4 := by
  rw [show fourierGHTWeight N *ᵥ v = ((4⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • v + ZMod.freqModulate
      (1 : ZMod (2 * N + 1)) v + ZMod.freqModulate (-1 : ZMod (2 * N + 1)) v) by
      ext j; simp only [fourierGHTWeight_def, mulVec_diagonal, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, (freqModulate_pm_one N v j).1, (freqModulate_pm_one N v j).2]
      push_cast; ring]
  simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ZMod.dft_freqModulate,
    ZMod.cyclicTranslate_apply, sub_neg_eq_add]; push_cast; ring
private lemma fourierSignedFreq1_succ_sub (N : ℕ) (k : ZMod (2 * N + 1)) :
    Matrix.fourierSignedFreq1 (2 * N + 1) (k + 1) - Matrix.fourierSignedFreq1 (2 * N + 1) k =
      1 - if k = (N : ZMod (2 * N + 1)) then ((2 * N + 1 : ℕ) : ℤ) else 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h0 (x : ZMod 1) : x = 0 := Subsingleton.elim _ _; rw [h0 (k + 1), h0 k, h0 0]; simp
  · have : Fact (1 < 2 * N + 1) := ⟨by omega⟩; have := ZMod.val_lt k
    have hNv : (N : ZMod (2 * N + 1)).val = N := ZMod.val_natCast_of_lt (by omega)
    have hk : (k = (N : ZMod (2 * N + 1))) ↔ k.val = N :=
      ⟨fun h ↦ by rw [h, hNv], fun h ↦ ZMod.val_injective _ (h.trans hNv.symm)⟩
    rw [Matrix.fourierSignedFreq1_def]; dsimp only; rw [ZMod.val_add, ZMod.val_one, show
      (k.val + 1) % (2 * N + 1) = if k.val = 2 * N then 0 else k.val + 1 by
      split_ifs with h <;> [rw [h, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]]
    by_cases hkN : k = (N : ZMod (2 * N + 1)) <;>
      [have := hk.mp hkN; have := mt hk.mpr hkN] <;> split_ifs <;> omega

/-- Exact cyclic-DFT energy identity for `fourierGHTDerivativeForm`:
`2 Re ⟨W_N v, D_N A v⟩ - ⟨v, W_N v⟩ = -(1/4) |v^_N + v^_{-N}|^2`. -/
theorem fourierGHTDerivativeForm_exact_identity (N : ℕ) (v : ZMod (2 * N + 1) → ℂ) :
    let Dℂ := (Matrix.fourierDiffMatrix1 (2 * N + 1)).map Complex.ofReal
    let Aℂ := Matrix.diagonal fun j : ZMod (2 * N + 1) ↦ (Real.sin (fourierGridPoint N j) : ℂ)
    let W := fourierGHTWeight N
    2 * (⟪WithLp.toLp 2 (W *ᵥ v), WithLp.toLp 2 (Dℂ *ᵥ (Aℂ *ᵥ v))⟫_ℂ).re -
        (⟪WithLp.toLp 2 v, WithLp.toLp 2 (W *ᵥ v)⟫_ℂ).re =
      -((1 / 4 : ℝ) * ‖ZMod.dft v (N : ZMod (2 * N + 1)) +
        ZMod.dft v (-(N : ZMod (2 * N + 1)))‖ ^ 2) := by
  intro Dℂ Aℂ W; let L : ℕ := 2 * N + 1; let V := ZMod.dft v; let κ := Matrix.fourierSignedFreq1 L
  let f (k : ZMod L) : ℝ := 2 * (⟪ZMod.dft (W *ᵥ v) k, ZMod.dft (Dℂ *ᵥ (Aℂ *ᵥ v)) k⟫_ℂ).re -
    (⟪ZMod.dft v k, ZMod.dft (W *ᵥ v) k⟫_ℂ).re
  have hN_add : (N : ZMod L) + 1 = -(N : ZMod L) := eq_neg_of_add_eq_zero_left <| by
    have h := ZMod.natCast_self L; dsimp [L] at *; push_cast at h; linear_combination h
  have hsum4 : 4 * ∑ k : ZMod L, f k =
      -((L : ℝ) * ‖V (N : ZMod L) + V (-(N : ZMod L))‖ ^ 2) := by
    rw [Finset.mul_sum]
    have hpt (k : ZMod L) : 4 * f k = ((κ k : ℝ) * ‖V (k - 1)‖ ^ 2 - (κ k : ℝ) * ‖V (k + 1)‖ ^ 2 -
        2 * ‖V k‖ ^ 2) + ((2 * (κ k : ℝ) - 1) * (star (V k) * V (k - 1)).re -
          (2 * (κ k : ℝ) + 1) * (star (V k) * V (k + 1)).re) := by
      have hDA : ZMod.dft (Dℂ *ᵥ (Aℂ *ᵥ v)) k =
          (((κ k : ℝ) / 2 : ℝ) : ℂ) * (V (k - 1) - V (k + 1)) := by
        dsimp [Dℂ, Aℂ, V, κ, L]; rw [dft_diffC_mulVec, dft_sin_mulVec]
        push_cast; field_simp [Complex.I_ne_zero]
      dsimp only [f]; rw [hDA, dft_ghtWeight_mulVec N v k, show ∀ z : ℂ, z / 4 =
        ((1 / 4 : ℝ) : ℂ) * z from fun z ↦ by push_cast; ring]
      simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, RCLike.inner_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ k : ZMod L, (κ k : ℝ) * ‖V (k - 1)‖ ^ 2 = ∑ k, (κ (k + 1) : ℝ) * ‖V k‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.subRight 1) _ _ (by simp)
    have hs2 : ∑ k : ZMod L, (κ k : ℝ) * ‖V (k + 1)‖ ^ 2 = ∑ k, (κ (k - 1) : ℝ) * ‖V k‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (by simp)
    have hs4 : ∑ k : ZMod L, (2 * (κ k : ℝ) - 1) * (star (V k) * V (k - 1)).re =
        ∑ k, (2 * (κ (k + 1) : ℝ) - 1) * (star (V k) * V (k + 1)).re :=
      Fintype.sum_equiv (Equiv.subRight 1) _ _ fun k ↦ by simp only [Equiv.subRight_apply,
        sub_add_cancel, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [hs1, hs2, hs4]; simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    trans ∑ k : ZMod L, (-(if k = (N : ZMod L) then (L : ℝ) * ‖V k‖ ^ 2 else 0) -
        (if k = -(N : ZMod L) then (L : ℝ) * ‖V k‖ ^ 2 else 0) -
        (if k = (N : ZMod L) then 2 * (L : ℝ) * (star (V k) * V (k + 1)).re else 0))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1r : (κ (k + 1) : ℝ) - (κ k : ℝ) = 1 - if k = (N : ZMod L) then (L : ℝ) else 0 := by
        exact_mod_cast fourierSignedFreq1_succ_sub N k
      have h2r : (κ k : ℝ) - (κ (k - 1) : ℝ) = 1 - if k = -(N : ZMod L) then (L : ℝ) else 0 := by
        have h := fourierSignedFreq1_succ_sub N (k - 1); rw [sub_add_cancel] at h
        simp_rw [show (k - 1 = (N : ZMod L)) ↔ k = -(N : ZMod L) from
          sub_eq_iff_eq_add.trans (by rw [hN_add])] at h; exact_mod_cast h
      split_ifs at h1r h2r ⊢ <;>
        linear_combination ‖V k‖ ^ 2 * (h1r + h2r) + (star (V k) * V (k + 1)).re * (2 * h1r)
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hN_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hin (x y : ZMod L → ℂ) : (⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ).re =
      (L : ℝ)⁻¹ * ∑ k : ZMod L, (⟪ZMod.dft x k, ZMod.dft y k⟫_ℂ).re :=
    (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (NeZero.ne L))).mpr <| by
      have h := congrArg Complex.re (ZMod.sum_inner_dft_eq x y)
      simpa [PiLp.inner_apply, Complex.re_sum, ← Complex.ofReal_natCast] using h.symm
  rw [hin, hin, mul_left_comm 2 (L : ℝ)⁻¹, ← mul_sub, show 2 * ∑ k, (⟪ZMod.dft (W *ᵥ v) k,
    ZMod.dft (Dℂ *ᵥ (Aℂ *ᵥ v)) k⟫_ℂ).re - ∑ k, (⟪ZMod.dft v k, ZMod.dft (W *ᵥ v) k⟫_ℂ).re =
    ∑ k, f k by simp only [f, Finset.sum_sub_distrib, Finset.mul_sum]; rfl]
  dsimp only [V, L] at hsum4 ⊢
  field_simp [(by positivity : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ)).ne']; linarith

/-- Semi-boundedness of `fourierGHTDerivativeForm N`: `Q_N* H_d + H_d Q_N ≤ H_d`. -/
theorem fourierGHTDerivativeForm_semiBounded (N : ℕ) :
    (fourierAdvectionOp N)ᴴ * fourierGHTDerivativeForm N +
      fourierGHTDerivativeForm N * fourierAdvectionOp N ≤
      (1 : ℝ) • fourierGHTDerivativeForm N := by
  have hHd := (fourierGHTDerivativeForm_posSemidef N).isHermitian
  refine loewner_le_of_isHermitian (by simp [IsHermitian, hHd.eq, add_comm])
    (hHd.smul (star_trivial (1 : ℝ))) fun u ↦ ?_
  rw [← re_weightedInner_self_apply_eq hHd, re_wi_rsmul, one_mul]
  let Aℂ := Matrix.diagonal fun j : ZMod (2 * N + 1) ↦ (Real.sin (fourierGridPoint N j) : ℂ)
  let W := fourierGHTWeight N; let v := diffC (2 * N + 1) *ᵥ u.ofLp
  have hW : W.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ Complex.conj_ofReal _
  change 2 * (weightedInner (fourierGHTDerivativeForm N) u
      ((fourierAdvectionOp N).toEuclideanLin u)).re ≤ (weightedInner _ u u).re
  rw [show weightedInner (fourierGHTDerivativeForm N) u ((fourierAdvectionOp N).toEuclideanLin u)
      = ⟪WithLp.toLp 2 (W *ᵥ v), WithLp.toLp 2 (diffC (2 * N + 1) *ᵥ (Aℂ *ᵥ v))⟫_ℂ by
      rw [fourierGHTDerivativeForm_def, wi_conj_mul, weightedInner_apply, fourierAdvectionOp_def]
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hW.eq]; rfl,
    show weightedInner (fourierGHTDerivativeForm N) u u = ⟪WithLp.toLp 2 v, WithLp.toLp 2
      (W *ᵥ v)⟫_ℂ by rw [fourierGHTDerivativeForm_def, wi_conj_mul, weightedInner_apply]; rfl]
  have hid := fourierGHTDerivativeForm_exact_identity N v; dsimp at hid
  linarith [sq_nonneg ‖ZMod.dft v ↑N + ZMod.dft v (-↑N)‖]
private lemma norm_fourierAdvectionOp_mulVec_sq_le (N : ℕ)
    (u : EuclideanSpace ℂ (ZMod (2 * N + 1))) : ‖(fourierAdvectionOp N).toEuclideanLin u‖ ^ 2 ≤
      4 * RCLike.re (weightedInner (fourierGHTDerivativeForm N) u u) := by
  rw [re_wi_fourierGHTDerivativeForm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : ((fourierAdvectionOp N).toEuclideanLin u).ofLp j =
      (Real.sin (fourierGridPoint N j) : ℂ) * (diffC (2 * N + 1) *ᵥ u.ofLp) j := by
    change (fourierAdvectionOp N *ᵥ u.ofLp) j = _
    rw [fourierAdvectionOp_def, ← mulVec_mulVec, mulVec_diagonal]
  rw [hj, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact (mul_le_mul_of_nonneg_right (by
    nlinarith [Real.sin_sq_add_cos_sq (fourierGridPoint N j),
      sq_nonneg (1 + Real.cos (fourierGridPoint N j))]) (sq_nonneg _)).trans_eq
    (mul_assoc _ _ _)

/-- Semi-boundedness of `fourierGHTSymmetrizer N` with `η = 3/2`:
`Q_N* H~_N + H~_N Q_N ≤ 3 H~_N`. -/
theorem fourierGHTSymmetrizer_semiBounded (N : ℕ) :
    (fourierAdvectionOp N)ᴴ * fourierGHTSymmetrizer N +
      fourierGHTSymmetrizer N * fourierAdvectionOp N ≤ (3 : ℝ) • fourierGHTSymmetrizer N := by
  have h1Hd := Matrix.isHermitian_one.add (fourierGHTDerivativeForm_posSemidef N).isHermitian
  rw [fourierGHTSymmetrizer_def, ← real_smul_matrix]
  refine symm_add_rsmul_le (by positivity) _ _ (loewner_le_of_isHermitian
    (by simp [IsHermitian, h1Hd.eq, add_comm]) (h1Hd.smul (star_trivial (3 : ℝ))) fun u ↦ ?_)
  rw [← re_weightedInner_self_apply_eq h1Hd, re_wi_rsmul, wi_one_add, wi_one_add, map_add,
    map_add, inner_self_eq_norm_sq, mul_add]
  have hHd := two_re_wi_le_of_semi (fourierGHTDerivativeForm_posSemidef N).isHermitian
    (fourierGHTDerivativeForm_semiBounded N) u
  have hcs := (Complex.re_le_norm _).trans
    (norm_inner_le_norm u ((fourierAdvectionOp N).toEuclideanLin u))
  have hQ_sq := norm_fourierAdvectionOp_mulVec_sq_le N u
  simp only [one_mul, RCLike.re_to_complex] at *
  nlinarith [sq_nonneg (2 * ‖u‖ - ‖(fourierAdvectionOp N).toEuclideanLin u‖),
    norm_nonneg u, norm_nonneg ((fourierAdvectionOp N).toEuclideanLin u)]

/-- Weighted numerical radius bound `r_{H~_N}(Q_N) ≤ 2 √(1 + N^2)`. -/
theorem weightedNumericalRadius_fourierAdvectionOp_le (N : ℕ) :
    weightedNumericalRadius (fourierGHTSymmetrizer N) (fourierAdvectionOp N) ≤
      2 * Real.sqrt (1 + (N : ℝ) ^ 2) := by
  rw [weightedNumericalRadius_def]; refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨z, hz, rfl⟩; rcases mem_weightedNumericalRange_iff.mp hz with ⟨u, hu1, rfl⟩
  let c : ℝ := (1 + (N : ℝ) ^ 2)⁻¹; have hc_pos : 0 < c := by positivity
  let w : ZMod (2 * N + 1) → ℝ := fun j ↦ (1 + Real.cos (fourierGridPoint N j)) / 2
  have hw01 j : 0 ≤ w j ∧ w j ≤ 1 :=
    ⟨by dsimp [w]; linarith [Real.neg_one_le_cos (fourierGridPoint N j)],
     by dsimp [w]; linarith [Real.cos_le_one (fourierGridPoint N j)]⟩
  let mkW (v : ZMod (2 * N + 1) → ℂ) :=
    WithLp.toLp 2 (fun j ↦ (Real.sqrt (w j) : ℂ) * (diffC (2 * N + 1) *ᵥ v) j)
  let y := mkW u.ofLp; let zW := mkW (fourierAdvectionOp N *ᵥ u.ofLp); let a := ‖u‖; let b := ‖y‖
  have hmkW (v) : ‖mkW v‖ ^ 2 = ∑ j, w j * ‖(diffC (2 * N + 1) *ᵥ v) j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mkW, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw01 j).1]
  have hb_sq : b ^ 2 = RCLike.re (weightedInner (fourierGHTDerivativeForm N) u u) :=
    (hmkW _).trans (re_wi_fourierGHTDerivativeForm N u).symm
  have hab : a ^ 2 + b ^ 2 = 1 + (N : ℝ) ^ 2 := by
    have h1 := (sq_weightedNorm (Matrix.nonneg_iff_posSemidef.mpr
      (fourierGHTSymmetrizer_posDef N).posSemidef) u).symm.trans (by rw [hu1, one_pow])
    rwa [fourierGHTSymmetrizer_def, ← real_smul_matrix, re_wi_rsmul, wi_one_add, map_add,
      inner_self_eq_norm_sq, ← hb_sq, inv_mul_eq_iff_eq_mul₀ (by positivity), mul_one] at h1
  have hQu : ‖(fourierAdvectionOp N).toEuclideanLin u‖ ≤ 2 * b := (sq_le_sq₀ (norm_nonneg _)
    (by positivity)).mp (by linarith [norm_fourierAdvectionOp_mulVec_sq_le N u, hb_sq])
  have hzW : ‖zW‖ ≤ 2 * (N : ℝ) * b := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    have hq : ∑ j, ‖(fourierAdvectionOp N *ᵥ u.ofLp) j‖ ^ 2 ≤ (2 * b) ^ 2 :=
      (EuclideanSpace.norm_sq_eq ((fourierAdvectionOp N).toEuclideanLin u)).symm.trans_le
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hQu)
    exact (hmkW _).trans_le (((Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg _)
      (hw01 j).2).trans (sum_norm_diff1_mulVec_sq_le N _)).trans
      (by nlinarith [sq_nonneg (N : ℝ)]))
  have hterm2 : ‖weightedInner (fourierGHTDerivativeForm N) u
      ((fourierAdvectionOp N).toEuclideanLin u)‖ ≤ 2 * (N : ℝ) * b ^ 2 := by
    rw [show weightedInner (fourierGHTDerivativeForm N) u
        ((fourierAdvectionOp N).toEuclideanLin u) = ⟪y, zW⟫_ℂ by
      rw [fourierGHTDerivativeForm_def, wi_conj_mul, weightedInner_apply,
        inner_toEuclideanLin_eq_dotProduct, dotProduct, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [fourierGHTWeight_def, mulVec_diagonal]
      have hj : (w j : ℂ) = (Real.sqrt (w j) : ℂ) * (Real.sqrt (w j) : ℂ) := by
        exact_mod_cast (Real.mul_self_sqrt (hw01 j).1).symm
      dsimp only [y, zW, mkW]; change star ((diffC (2 * N + 1) *ᵥ u.ofLp) j) *
        (((w j : ℝ) : ℂ) * (diffC (2 * N + 1) *ᵥ (fourierAdvectionOp N *ᵥ u.ofLp)) j) = _
      rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def, hj]; ring]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hzW (norm_nonneg y)).trans_eq (by ring))
  have htotal : ‖weightedInner (fourierGHTSymmetrizer N) u
      ((fourierAdvectionOp N).toEuclideanLin u)‖ ≤ c * (2 * a * b + 2 * (N : ℝ) * b ^ 2) := by
    rw [fourierGHTSymmetrizer_def, weightedInner_apply, map_smul, LinearMap.smul_apply,
      inner_smul_right, ← weightedInner_apply, wi_one_add, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm
      _ _).trans ((mul_le_mul_of_nonneg_left hQu (norm_nonneg u)).trans_eq (by ring))) hterm2))
      hc_pos.le
  have hbd : 2 * a * b + 2 * (N : ℝ) * b ^ 2 ≤
      2 * (1 + (N : ℝ) ^ 2) * Real.sqrt (1 + (N : ℝ) ^ 2) := by
    nlinarith [mul_nonneg (norm_nonneg y) (sub_nonneg.mpr (by
        nlinarith [sq_nonneg ((N : ℝ) * a - b), hab, norm_nonneg u, norm_nonneg y] :
        a + (N : ℝ) * b ≤ 1 + (N : ℝ) ^ 2)),
      mul_nonneg (sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a, hab]) :
        b ≤ Real.sqrt (1 + (N : ℝ) ^ 2))) (by positivity : (0 : ℝ) ≤ 1 + (N : ℝ) ^ 2)]
  exact htotal.trans ((mul_le_mul_of_nonneg_left hbd hc_pos.le).trans_eq
    (by dsimp [c]; field_simp [(by positivity : (1 + (N : ℝ) ^ 2) ≠ 0)]))

/-- **Repaired Fourier Stability** (`\label{prop:Fourier}`): under
`Δt * (2 √(1 + N^2) + 3/2) ≤ C_s` and `B_{C_s}^- ⊆ A_P`, the RK iterates of `fourierAdvectionOp N`
satisfy both the `H~_N`-norm bound and the `ℓ²` bounds with factors `√(1 + N^2)(1 + √2)` and
`(1 + N^2)(1 + √2)`. -/
theorem fourierAdvectionOp_repaired_rk_stability (N : ℕ) (P : ℝ[X]) {Δt C_s : ℝ}
    (hΔt : 0 ≤ Δt) (hCs : 0 ≤ C_s) (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (hcfl : Δt * (2 * Real.sqrt (1 + (N : ℝ) ^ 2) + 3 / 2) ≤ C_s)
    (u₀ : EuclideanSpace ℂ (ZMod (2 * N + 1))) (m : ℕ) :
    let K_lip : ℝ := ∑ k ∈ Finset.range (P.natDegree + 1),
      |P.coeff k| * k * (C_s + Δt * (3 / 2)) ^ (k - 1)
    weightedNorm (fourierGHTSymmetrizer N) (rkIterate P Δt (fourierAdvectionOp N) u₀ m) ≤
      (1 + Real.sqrt 2) * Real.exp (K_lip * (3 / 2) * (m * Δt)) *
        weightedNorm (fourierGHTSymmetrizer N) u₀ ∧
    ‖rkIterate P Δt (fourierAdvectionOp N) u₀ m‖ ≤
      Real.sqrt (1 + (N : ℝ) ^ 2) * (1 + Real.sqrt 2) *
        Real.exp (K_lip * (3 / 2) * (m * Δt)) * ‖u₀‖ ∧
    ‖rkIterate P Δt (fourierAdvectionOp N) u₀ m‖ ≤
      (1 + Real.sqrt 2) * (1 + (N : ℝ) ^ 2) *
        Real.exp (K_lip * (3 / 2) * (m * Δt)) * ‖u₀‖ := by
  intro K_lip; have hH := fourierGHTSymmetrizer_posDef N; let H := fourierGHTSymmetrizer N
  let S := CFC.sqrt H; let Ls := sqrtConj H (fourierAdvectionOp N)
  have hH0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef
  obtain ⟨hlo, hhi1⟩ := fourierGHTSymmetrizer_bounds N
  have hcfl' : Δt * weightedNumericalRadius 1 (Ls - ((3 / 2 : ℝ) : ℂ) • 1) ≤ C_s := by
    rw [weightedNumericalRadius_one, sub_eq_add_neg, ← neg_smul]
    refine (mul_le_mul_of_nonneg_left ((Matrix.numericalRadius_add_le _ _).trans (add_le_add
      ((weightedNumericalRadius_eq_sqrtConj hH _).symm.trans_le
        (weightedNumericalRadius_fourierAdvectionOp_le N)) <| by
      rw [Matrix.numericalRadius_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]; exact mul_le_of_le_one_right (by norm_num)
        ((Matrix.numericalRadius_le_l2_opNorm _).trans Matrix.l2_opNorm_one_le))) hΔt).trans hcfl
  have h1 := (norm_rkIterate_le_exp_of_semiBounded Matrix.PosDef.one zero_lt_one (by simp)
    (by simp) (by norm_num : (0 : ℝ) ≤ 3 / 2) P hCs hsub
    ((semiBounded_iff_re_weightedNumericalRange_le Matrix.PosDef.one Ls (3 / 2)).mpr fun z hz ↦
      (semiBounded_iff_re_weightedNumericalRange_le hH _ _).mp (by
        simpa [show (2 * (3 / 2 : ℝ)) = 3 by norm_num] using fourierGHTSymmetrizer_semiBounded N)
        z (by rwa [weightedNumericalRange_eq_sqrtConj hH, ← weightedNumericalRange_one]))
    hΔt hcfl').2 (S.toEuclideanLin u₀) m
  have hcomm : rkIterate P Δt Ls (S.toEuclideanLin u₀) m =
      S.toEuclideanLin (rkIterate P Δt (fourierAdvectionOp N) u₀ m) := by
    rw [rkIterate_apply, rkIterate_apply, rkStep_apply, rkStep_apply, ← map_pow, ← map_pow,
      ← sqrtConj_smul, ← sqrtConj_aeval hH, sqrtConj_apply, toEuclideanLin, toLpLin_mul_same,
      toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
      ← LinearMap.comp_apply (S⁻¹.toLpLin 2 2), ← toLpLin_mul_same, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H)),
      toLpLin_one, LinearMap.id_apply]
  have hw : weightedNorm H (rkIterate P Δt (fourierAdvectionOp N) u₀ m) ≤ (1 + Real.sqrt 2) *
      Real.exp (K_lip * (3 / 2) * (m * Δt)) * weightedNorm H u₀ := by
    rwa [hcomm, ← weightedNorm_eq_norm_sqrt hH0, ← weightedNorm_eq_norm_sqrt hH0, mul_one] at h1
  have hsqrt : ‖rkIterate P Δt (fourierAdvectionOp N) u₀ m‖ ≤ Real.sqrt (1 + (N : ℝ) ^ 2) *
      (1 + Real.sqrt 2) * Real.exp (K_lip * (3 / 2) * (m * Δt)) * ‖u₀‖ :=
    (norm_le_sqrt_mul_weightedNorm (by positivity : 0 < 1 + (N : ℝ) ^ 2) hlo _).trans
      ((mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left (by
        simpa using weightedNorm_le_sqrt_mul_norm zero_le_one hH0 hhi1 u₀) (by positivity)))
        (Real.sqrt_nonneg _)).trans_eq (by ring))
  have hsqN : Real.sqrt (1 + (N : ℝ) ^ 2) ≤ 1 + (N : ℝ) ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (N : ℝ)]
  exact ⟨hw, hsqrt, hsqrt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by nlinarith [Real.sqrt_nonneg 2]) (Real.exp_pos _).le) (norm_nonneg u₀))⟩
end RepairedFourierMethod

/-! ### Initial-Boundary Value Problem and Transposed-Order Counterexample -/
section IBVPAndTransposedCounterexample
/-- Outflow-augmented centered-difference IBVP matrix (`\label{eq:IBVP-1st-order}`). -/
def ibvpOneSidedDiff (N : ℕ) (a Δx : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (a / Δx : ℝ) • Matrix.of fun i j : Fin N ↦
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 then -1 else if (j : ℕ) = 1 then 1 else 0)
    else (if (j : ℕ) + 1 = (i : ℕ) then (-1 / 2 : ℂ)
      else if (i : ℕ) + 1 = (j : ℕ) then (1 / 2 : ℂ) else 0)
theorem ibvpOneSidedDiff_def (N : ℕ) (a Δx : ℝ) : ibvpOneSidedDiff N a Δx =
    (a / Δx : ℝ) • Matrix.of fun i j : Fin N ↦
      if (i : ℕ) = 0 then (if (j : ℕ) = 0 then -1 else if (j : ℕ) = 1 then 1 else 0)
      else (if (j : ℕ) + 1 = (i : ℕ) then (-1 / 2 : ℂ)
        else if (i : ℕ) + 1 = (j : ℕ) then (1 / 2 : ℂ) else 0) := by rfl
@[simp, grind =] theorem ibvpOneSidedDiff_apply (N : ℕ) (a Δx : ℝ) (i j : Fin N) :
    ibvpOneSidedDiff N a Δx i j = ((a / Δx : ℝ) : ℂ) *
      (if (i : ℕ) = 0 then (if (j : ℕ) = 0 then -1 else if (j : ℕ) = 1 then 1 else 0)
      else (if (j : ℕ) + 1 = (i : ℕ) then (-1 / 2 : ℂ)
        else if (i : ℕ) + 1 = (j : ℕ) then (1 / 2 : ℂ) else 0)) := by
  rw [ibvpOneSidedDiff_def, real_smul_matrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
/-- Diagonal boundary-weighted symmetrizer `diag(1/2, 1, ..., 1)` (`\label{exm:IBVP-a}`). -/
def ibvpSymmetrizer (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i : Fin N ↦ if (i : ℕ) = 0 then (1 / 2 : ℂ) else 1
theorem ibvpSymmetrizer_def (N : ℕ) : ibvpSymmetrizer N =
    Matrix.diagonal fun i : Fin N ↦ if (i : ℕ) = 0 then (1 / 2 : ℂ) else 1 := by rfl
@[simp, grind =] theorem ibvpSymmetrizer_apply (N : ℕ) (i j : Fin N) : ibvpSymmetrizer N i j =
    Matrix.diagonal (fun k : Fin N ↦ if (k : ℕ) = 0 then (1 / 2 : ℂ) else 1) i j := by rfl
/-- `ibvpSymmetrizer N` is Hermitian positive-definite for every `N : ℕ`. -/
theorem ibvpSymmetrizer_posDef (N : ℕ) : (ibvpSymmetrizer N).PosDef :=
  ibvpSymmetrizer_def N ▸ Matrix.PosDef.diagonal fun i ↦ by
    split_ifs; exacts [Complex.lt_def.mpr (by norm_num), zero_lt_one]

/-- Loewner bounds `(1/2) I ≤ H_N ≤ 2 I` and `(1/4) I ≤ H_N ≤ 4 I` for `ibvpSymmetrizer N`. -/
theorem ibvpSymmetrizer_bounds (N : ℕ) :
    ((2⁻¹ : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ) ≤ ibvpSymmetrizer N ∧
        ibvpSymmetrizer N ≤ (2 : ℝ) • 1) ∧
      ((4⁻¹ : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ) ≤ ibvpSymmetrizer N ∧
        ibvpSymmetrizer N ≤ (4 : ℝ) • 1) := by
  have hbd {a b : ℝ} (ha : a ≤ 1 / 2) (hb : 1 ≤ b) :
      a • (1 : Matrix (Fin N) (Fin N) ℂ) ≤ ibvpSymmetrizer N ∧ ibvpSymmetrizer N ≤ b • 1 := by
    refine ⟨?_, ?_⟩ <;> rw [← sub_nonneg, show ∀ c : ℝ, c • (1 : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.diagonal fun _ ↦ (c : ℂ) from fun c ↦ by ext i j; by_cases h : i = j <;> simp [h],
      ibvpSymmetrizer_def, Matrix.diagonal_sub, Matrix.nonneg_iff_posSemidef,
      Matrix.posSemidef_diagonal_iff] <;>
      exact fun i ↦ by rw [Complex.le_def]; split_ifs <;> exact ⟨by norm_num; linarith, by simp⟩
  exact ⟨hbd (by norm_num) (by norm_num), hbd (by norm_num) (by norm_num)⟩

/-- Exact symmetrizer identity `L_N* H_N + H_N L_N = (a/Δx) diag(-1, 0, ...)`. -/
theorem ibvpOneSidedDiff_weightedNegative_eq (N : ℕ) (a Δx : ℝ) :
    (ibvpOneSidedDiff N a Δx)ᴴ * ibvpSymmetrizer N +
      ibvpSymmetrizer N * ibvpOneSidedDiff N a Δx =
      (a / Δx : ℝ) • Matrix.diagonal (fun i : Fin N ↦ if (i : ℕ) = 0 then (-1 : ℂ) else 0) := by
  let L₁ := ibvpOneSidedDiff N 1 1
  have hcore : L₁ᴴ * ibvpSymmetrizer N + ibvpSymmetrizer N * L₁ =
      Matrix.diagonal (fun i : Fin N ↦ if (i : ℕ) = 0 then (-1 : ℂ) else 0) := by
    ext i j; simp only [ibvpSymmetrizer_def, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, conjTranspose_apply, Matrix.diagonal_apply, L₁, ibvpOneSidedDiff_apply,
      div_one, Complex.ofReal_one, one_mul]
    by_cases hij : i = j <;> [have := congrArg Fin.val hij; have := Fin.val_ne_of_ne hij] <;>
      simp only [hij, ↓reduceIte] <;> split_ifs <;>
      first | omega | norm_num [star_neg, star_one, star_zero, star_div₀, star_ofNat]
  rw [show ibvpOneSidedDiff N a Δx = ((a / Δx : ℝ) : ℂ) • L₁ by ext i j; simp [L₁],
    real_smul_matrix (a / Δx), conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_mul_assoc, mul_smul_comm, ← smul_add, hcore]

/-- Weighted negativity `L_N* H_N + H_N L_N ≤ 0` for `0 ≤ a` and `0 < Δx`. -/
theorem ibvpOneSidedDiff_weightedNegative (N : ℕ) {a Δx : ℝ} (ha : 0 ≤ a) (hΔx : 0 < Δx) :
    (ibvpOneSidedDiff N a Δx)ᴴ * ibvpSymmetrizer N +
      ibvpSymmetrizer N * ibvpOneSidedDiff N a Δx ≤ 0 := by
  rw [ibvpOneSidedDiff_weightedNegative_eq, ← neg_nonneg, ← smul_neg,
    Matrix.nonneg_iff_posSemidef, Matrix.diagonal_neg]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by split_ifs <;> simp).smul
    (div_nonneg ha hΔx.le)

/-- Failure of unweighted negativity `L_N* + L_N ≤ 0` for `2 ≤ N`, `0 < a`, `0 < Δx`. -/
theorem ibvpOneSidedDiff_not_unweighted_negative {N : ℕ} (hN : 2 ≤ N) {a Δx : ℝ}
    (ha : 0 < a) (hΔx : 0 < Δx) :
    ¬ ((ibvpOneSidedDiff N a Δx)ᴴ * 1 + 1 * ibvpOneSidedDiff N a Δx ≤ 0) := by
  intro hle; obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  let v : Fin (m + 2) → ℂ := fun i ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 4 else 0
  have hv0 (j : Fin (m + 2)) (hj : 2 ≤ (j : ℕ)) : v j = 0 := by
    dsimp [v]; split_ifs <;> first | omega | rfl
  have hsum2 (f : Fin (m + 2) → ℂ) (hf : ∀ j : Fin (m + 2), 2 ≤ (j : ℕ) → f j = 0) :
      ∑ j, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun k _ ↦ hf k.succ.succ (by simp), add_zero]; rfl
  have hineq := re_weightedInner_le_of_le hle (WithLp.toLp 2 v)
  let L := ibvpOneSidedDiff (m + 2) a Δx
  rw [← re_weightedInner_self_apply_eq Matrix.isHermitian_one, re_wi_zero, weightedInner_one,
    inner_toEuclideanLin_eq_dotProduct, dotProduct] at hineq
  change 2 * RCLike.re (∑ j, star v j * ∑ k, L j k * v k) ≤ 0 at hineq
  rw [hsum2 _ fun j hj ↦ by simp [hv0 j hj], hsum2 _ fun k hk ↦ by simp [hv0 k hk],
    hsum2 _ fun k hk ↦ by simp [hv0 k hk]] at hineq
  simp [L, v, RCLike.re_to_complex] at hineq; linarith [div_pos ha hΔx]

/-- Weighted numerical radius bound `r_{H_N}(L_N) ≤ 2a / Δx` (`\label{exm:IBVP-a}`). -/
theorem weightedNumericalRadius_ibvpOneSidedDiff_le (N : ℕ) {a Δx : ℝ}
    (ha : 0 ≤ a) (hΔx : 0 < Δx) :
    weightedNumericalRadius (ibvpSymmetrizer N) (ibvpOneSidedDiff N a Δx) ≤ 2 * (a / Δx) := by
  have hc_nn : 0 ≤ a / (2 * Δx) := by positivity
  rw [weightedNumericalRadius_def]; refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨z, hz, rfl⟩; rcases mem_weightedNumericalRange_iff.mp hz with ⟨x, hx1, rfl⟩
  let M := ibvpSymmetrizer N * ibvpOneSidedDiff N a Δx
  have hent i j : M i j = ((a / (2 * Δx) : ℝ) : ℂ) * (if (i : ℕ) = 0 then
      (if (j : ℕ) = 0 then -1 else if (j : ℕ) = 1 then 1 else 0) else (if (j : ℕ) + 1 =
      (i : ℕ) then (-1 : ℂ) else if (i : ℕ) + 1 = (j : ℕ) then 1 else 0)) := by
    rw [show M = ibvpSymmetrizer N * ibvpOneSidedDiff N a Δx from rfl, ibvpSymmetrizer_def,
      Matrix.diagonal_mul, ibvpOneSidedDiff_apply]; split_ifs <;> (push_cast; ring)
  have hM_symm i j : ‖M i j‖ = ‖M j i‖ := by
    rw [hent i j, hent j i, norm_mul, norm_mul]; congr 1
    by_cases hij : i = j; · subst hij; rfl
    · have := Fin.val_ne_of_ne hij; split_ifs <;> first | omega | simp
  have hs (k : ℕ) : ∑ j : Fin N, (if (j : ℕ) = k then a / (2 * Δx) else 0) ≤ a / (2 * Δx) := by
    rcases lt_or_ge k N with hk | hk
    · simpa [Fin.ext_iff] using (Finset.sum_ite_eq' Finset.univ (⟨k, hk⟩ : Fin N) _).le
    · exact (Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr
        fun h ↦ absurd h (by omega)).le.trans hc_nn
  have hrow i : ∑ j : Fin N, ‖M i j‖ ≤ a / Δx := by
    let p₁ := if (i : ℕ) = 0 then 0 else (i : ℕ) - 1
    refine (Finset.sum_le_sum fun j _ ↦ show ‖M i j‖ ≤ (if (j : ℕ) = p₁ then a / (2 * Δx)
        else 0) + (if (j : ℕ) = (i : ℕ) + 1 then a / (2 * Δx) else 0) by
      rw [hent, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc_nn]
      dsimp [p₁]; split_ifs <;> first | omega | norm_num).trans ?_
    rw [Finset.sum_add_distrib]
    linarith [hs p₁, hs ((i : ℕ) + 1), show a / (2 * Δx) + a / (2 * Δx) = a / Δx by ring]
  have h1 : 2 * ‖⟪x, M.toEuclideanLin x⟫_ℂ‖ ≤
      ∑ i, ∑ j, ‖M j i‖ * ‖x.ofLp j‖ ^ 2 + ∑ i, ∑ j, ‖M i j‖ * ‖x.ofLp i‖ ^ 2 := by
    rw [inner_toEuclideanLin_eq_dotProduct, dotProduct, ← Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [norm_mul, Pi.star_apply, norm_star, mulVec, dotProduct, ← Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (norm_nonneg _)) zero_le_two).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul]; nlinarith [norm_nonneg (M i j), hM_symm i j,
      sq_nonneg (‖x.ofLp i‖ - ‖x.ofLp j‖)]
  rw [Finset.sum_comm, ← two_mul, show ⟪x, M.toEuclideanLin x⟫_ℂ = weightedInner
      (ibvpSymmetrizer N) x ((ibvpOneSidedDiff N a Δx).toEuclideanLin x) by
      simp [M, weightedInner_apply, toEuclideanLin, toLpLin_mul_same]] at h1
  simp_rw [← Finset.sum_mul] at h1
  exact ((le_of_mul_le_mul_left h1 zero_lt_two).trans <| by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left (by simpa [hx1] using
      norm_sq_le_mul_weightedNorm_sq zero_lt_two (ibvpSymmetrizer_bounds N).1.1 x : ‖x‖ ^ 2 ≤ 2)
      (div_nonneg ha hΔx.le)).trans_eq (by ring))

/-- **Runge-Kutta IBVP Stability** (`\label{exm:IBVP-a}`): under `a (Δt / Δx) ≤ C_s / 2` and
`B_{C_s}^- ⊆ A_P`, `|u_m| ≤ 2(1 + √2)|u₀| ≤ 4(1 + √2)|u₀|`. -/
theorem ibvpOneSidedDiff_rk_stability (N : ℕ) {a Δt Δx C_s : ℝ}
    (ha : 0 ≤ a) (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (P : ℝ[X])
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (hcfl : a * (Δt / Δx) ≤ C_s / 2) (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate P Δt (ibvpOneSidedDiff N a Δx) u₀ m‖ ≤ 2 * (1 + Real.sqrt 2) * ‖u₀‖ ∧
      ‖rkIterate P Δt (ibvpOneSidedDiff N a Δx) u₀ m‖ ≤ 4 * (1 + Real.sqrt 2) * ‖u₀‖ := by
  obtain ⟨hlo, hhi⟩ := (ibvpSymmetrizer_bounds N).1
  have h2 := stable_rk_methods_of_leftSemiDisc (ibvpSymmetrizer_posDef N) zero_lt_two hlo hhi P
    hsub (ibvpOneSidedDiff_weightedNegative N ha hΔx) hΔt ((mul_le_mul_of_nonneg_left
      (weightedNumericalRadius_ibvpOneSidedDiff_le N ha hΔx) hΔt).trans
      (by linarith [show Δt * (2 * (a / Δx)) = 2 * (a * (Δt / Δx)) by ring])) u₀ m
  exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg 2, norm_nonneg u₀]⟩
/-- Specialization of `ibvpOneSidedDiff_rk_stability` to 3-stage RK (`rkPoly3`, `C_s = √3`). -/
theorem ibvpOneSidedDiff_rk3_stability (N : ℕ) {a Δt Δx : ℝ} (ha : 0 ≤ a) (hΔt : 0 ≤ Δt)
    (hΔx : 0 < Δx) (hcfl : a * (Δt / Δx) ≤ Real.sqrt 3 / 2)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly3 Δt (ibvpOneSidedDiff N a Δx) u₀ m‖ ≤ 2 * (1 + Real.sqrt 2) * ‖u₀‖ ∧
      ‖rkIterate rkPoly3 Δt (ibvpOneSidedDiff N a Δx) u₀ m‖ ≤ 4 * (1 + Real.sqrt 2) * ‖u₀‖ :=
  ibvpOneSidedDiff_rk_stability N ha hΔt hΔx rkPoly3 leftSemiDisc_sqrt_three_subset_rkPoly3 hcfl
    u₀ m
/-- Specialization of `ibvpOneSidedDiff_rk_stability` to 4-stage RK (`rkPoly4`, `C_s = 2.61`). -/
theorem ibvpOneSidedDiff_rk4_stability (N : ℕ) {a Δt Δx : ℝ} (ha : 0 ≤ a) (hΔt : 0 ≤ Δt)
    (hΔx : 0 < Δx) (hcfl : a * (Δt / Δx) ≤ (2.61 : ℝ) / 2)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly4 Δt (ibvpOneSidedDiff N a Δx) u₀ m‖ ≤ 2 * (1 + Real.sqrt 2) * ‖u₀‖ ∧
      ‖rkIterate rkPoly4 Δt (ibvpOneSidedDiff N a Δx) u₀ m‖ ≤ 4 * (1 + Real.sqrt 2) * ‖u₀‖ :=
  ibvpOneSidedDiff_rk_stability N ha hΔt hΔx rkPoly4 leftSemiDisc_rk4_subset_rkPoly4 hcfl u₀ m

/-- Concrete `2 × 2` transposed-symmetrizer counterexample (`\label{eq:negative}`). -/
theorem symmetrizer_transposed_order_counterexample :
    let L : Matrix (Fin 2) (Fin 2) ℂ := ibvpOneSidedDiff 2 1 1
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, (2 : ℂ)]
    let L' : Matrix (Fin 2) (Fin 2) ℂ := Lᴴ
    H.PosDef ∧ Lᴴ * H + H * L ≤ 0 ∧ ¬ (H * Lᴴ + L * H ≤ 0) ∧
      ¬ (H * Lᵀ + L * H ≤ 0) ∧ H * L'ᴴ + L' * H ≤ 0 ∧ ¬ (L'ᴴ * H + H * L' ≤ 0) := by
  intro L H L'; have hH_pos : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i; exacts [zero_lt_one, Complex.zero_lt_real.mpr zero_lt_two]
  have hH2 : (2 : ℝ) • ibvpSymmetrizer 2 = H := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Complex.real_smul]
  have hneg : Lᴴ * H + H * L ≤ 0 := by
    simpa [hH2] using symm_add_rsmul_le (s := 0) zero_le_two L (ibvpSymmetrizer 2)
      (by simpa using ibvpOneSidedDiff_weightedNegative 2 zero_le_one zero_lt_one)
  have hnot_conj : ¬ (H * Lᴴ + L * H ≤ 0) := fun hle ↦ by
    have hineq := re_weightedInner_le_of_le hle (WithLp.toLp 2 ![(1 : ℂ), 1])
    rw [re_wi_zero, weightedInner_apply, inner_toEuclideanLin_eq_dotProduct] at hineq
    simp only [H, L, dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.mul_apply, conjTranspose_apply, Matrix.diagonal_apply,
      ibvpOneSidedDiff_apply] at hineq
    norm_num at hineq
  exact ⟨hH_pos, hneg, hnot_conj,
    by rwa [← (by ext i j; fin_cases i <;> fin_cases j <;> simp [L] : Lᴴ = Lᵀ)],
    by dsimp [L']; rw [conjTranspose_conjTranspose, add_comm]; exact hneg,
    by dsimp [L']; rw [conjTranspose_conjTranspose, add_comm]; exact hnot_conj⟩
end IBVPAndTransposedCounterexample
end Papers.arxiv_2312_15546
