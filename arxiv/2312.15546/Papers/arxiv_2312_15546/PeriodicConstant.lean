module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Tadmor, "Runge-Kutta methods are
   stable", arXiv:2312.15546v1, https://arxiv.org/abs/2312.15546. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import Papers.arxiv_2312_15546.SpectralSetStability

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2312_15546.CoerciveStability

/-!
# Periodic Constant-Coefficient Finite-Difference Schemes and Von Neumann Stability

Formalizes Section 5.1 (`Tadmor_RK_is_stable_2023-12-24_.tex`, lines 982–1155) of
`arXiv:2312.15546v1` (*Runge-Kutta methods are stable*, Eitan Tadmor, 2023) under standard Lean
axioms: periodic shift $\mathbb{E}_N$, constant-coefficient stencils $Q(\mathbb{E}_N)$
(`\label{eq:cE}`), Lemma 5.1 (`\label{lem:Wcirculant}`), Propositions 5.2
(`\label{prop:coercive-QE}`, `\label{eq:CFLQ}`) and 5.3 (`\label{prop:negative-QE}`,
`\label{eq:negative-QE}`, `\label{eq:CFL-negative-QE}`), and Examples 5.4, 5.5
(`\label{eq:5-point-stencil}`), and 5.6 (`\label{eq:LW-scheme}`), including $N = 2$ counterexamples
to the literal CFL bounds in Examples 5.4 (lines 1090–1093) and 5.6 (lines 1148–1150) and their
sharp repairs.
-/

public section

noncomputable section

open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Pointwise Polynomial
open scoped Fin.IntCast Fin.NatCast

namespace Papers.arxiv_2312_15546

section Helpers

private lemma real_smul_mat {n : Type*} (r : ℝ) (M : Matrix n n ℂ) : r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]
private lemma fin_intCast_zero (N : ℕ) [NeZero N] : ((0 : ℤ) : Fin N) = 0 :=
  open scoped Fin.CommRing in Int.cast_zero
private lemma fin_intCast_one (N : ℕ) [NeZero N] : ((1 : ℤ) : Fin N) = 1 :=
  open scoped Fin.CommRing in Int.cast_one
private lemma fin_intCast_add (N : ℕ) [NeZero N] (α β : ℤ) :
    ((α + β : ℤ) : Fin N) = (α : Fin N) + (β : Fin N) :=
  open scoped Fin.CommRing in Int.cast_add α β
private lemma fin_intCast_neg (N : ℕ) [NeZero N] (α : ℤ) :
    ((-α : ℤ) : Fin N) = -(α : Fin N) :=
  open scoped Fin.CommRing in Int.cast_neg α

private lemma rowCirculant_sum {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → Fin N → ℂ) :
    Matrix.rowCirculant (∑ a ∈ s, f a) = ∑ a ∈ s, Matrix.rowCirculant (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rowCirculant_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.rowCirculant_add, ih]

private lemma dftCirculantEigenvalue_sum {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → Fin N → ℂ) (r : Fin N) :
    Matrix.dftCirculantEigenvalue (∑ a ∈ s, f a) r =
      ∑ a ∈ s, Matrix.dftCirculantEigenvalue (f a) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.dftCirculantEigenvalue_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.dftCirculantEigenvalue_add, ih]

private lemma exp_neg_two_pi_I_intCast {N : ℕ} [NeZero N] (r : Fin N) (α : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * ((α : Fin N) : ℂ) / (N : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (α : ℂ) / (N : ℂ)) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : ((α : Fin N) : ℤ) + (N : ℤ) * (α / (N : ℤ)) = α := by
    rw [Fin.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg α hNpos.ne'), add_comm]
    exact Int.mul_ediv_add_emod α N
  have hmod : ((α : Fin N) : ℂ) = (α : ℂ) - ((α / (N : ℤ) : ℤ) : ℂ) * (N : ℂ) := by
    have hC : (((α : Fin N) : ℕ) : ℂ) + (N : ℂ) * ((α / (N : ℤ) : ℤ) : ℂ) = (α : ℂ) := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
        congrArg (Int.cast (R := ℂ)) hdiv
    linear_combination hC
  rw [hmod, show -2 * Real.pi * Complex.I * (r : ℂ) *
      ((α : ℂ) - ((α / (N : ℤ) : ℤ) : ℂ) * (N : ℂ)) / (N : ℂ) =
      -2 * Real.pi * Complex.I * (r : ℂ) * (α : ℂ) / (N : ℂ) +
        (((r : ℤ) * (α / (N : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      rw [Int.cast_mul, Int.cast_natCast]; field_simp [hNne]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def finNegSuccEquiv (N : ℕ) [NeZero N] : Fin N ≃ Fin N where
  toFun j := -(((j : ℕ) + 1 : ℕ) : Fin N)
  invFun r := -r - 1
  left_inv j := by dsimp only; rw [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]; abel
  right_inv r := by dsimp only; rw [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]; abel

private lemma val_finNegSuccEquiv (N : ℕ) [NeZero N] (j : Fin N) :
    (((finNegSuccEquiv N j : Fin N) : ℕ) : ℝ) = (N : ℝ) - ((j : ℕ) + 1 : ℝ) := by
  change (((-(((j : ℕ) + 1 : ℕ) : Fin N) : Fin N) : ℕ) : ℝ) = (N : ℝ) - ((j : ℕ) + 1 : ℝ)
  by_cases hj : (j : ℕ) + 1 < N
  · have hcast : (((j : ℕ) + 1 : ℕ) : Fin N).val = (j : ℕ) + 1 := Nat.mod_eq_of_lt hj
    rw [Fin.val_neg]; split_ifs with h0
    · exact absurd (hcast ▸ congrArg Fin.val h0) (Nat.succ_ne_zero _)
    · rw [hcast, Nat.cast_sub (by omega)]; push_cast; ring
  · have hEq : (j : ℕ) + 1 = N := by omega
    rw [show (((j : ℕ) + 1 : ℕ) : Fin N) = 0 by
      ext; rw [Fin.val_natCast, hEq, Nat.mod_self, Fin.val_zero], neg_zero, Fin.val_zero,
      Nat.cast_zero]
    linarith [(by exact_mod_cast hEq : ((j : ℕ) + 1 : ℝ) = (N : ℝ))]

private lemma sum_finNegSuccEquiv (N : ℕ) [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : Fin N → M) : ∑ r : Fin N, f r = ∑ j : Fin N, f (finNegSuccEquiv N j) :=
  (Fintype.sum_equiv (finNegSuccEquiv N) _ _ fun _ ↦ rfl).symm

private def dftConj {N : ℕ} (d : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.dftMatrix N * Matrix.diagonal d * (Matrix.dftMatrix N)ᴴ

private lemma dftConj_mul {N : ℕ} [NeZero N] (d₁ d₂ : Fin N → ℂ) :
    dftConj d₁ * dftConj d₂ = dftConj (d₁ * d₂) := by
  dsimp only [dftConj]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.dftMatrix N)ᴴ (Matrix.dftMatrix N),
    Matrix.dftMatrix_conjTranspose_mul_self N, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal d₁), Matrix.diagonal_mul_diagonal]; rfl

private lemma dftConj_diag {N : ℕ} [NeZero N] (d : Fin N → ℂ) :
    (Matrix.dftMatrix N)ᴴ * dftConj d * Matrix.dftMatrix N = Matrix.diagonal d := by
  dsimp only [dftConj]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.dftMatrix N)ᴴ (Matrix.dftMatrix N),
    Matrix.dftMatrix_conjTranspose_mul_self N, Matrix.one_mul, Matrix.mul_one]

private lemma eq_dftConj_of_diag {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ)
    (h : (Matrix.dftMatrix N)ᴴ * A * Matrix.dftMatrix N = Matrix.diagonal d) : A = dftConj d := by
  have hU := Matrix.dftMatrix_mul_conjTranspose_self N
  calc A = (Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ) * A *
        (Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.dftMatrix N * ((Matrix.dftMatrix N)ᴴ * A * Matrix.dftMatrix N) *
        (Matrix.dftMatrix N)ᴴ := by simp only [Matrix.mul_assoc]
    _ = dftConj d := by rw [h]; rfl

private lemma isStarNormal_dftConj {N : ℕ} [NeZero N] (d : Fin N → ℂ) :
    IsStarNormal (dftConj d) := by
  have hAdj : (dftConj d)ᴴ = dftConj (star d) := by
    dsimp only [dftConj]; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
  refine ⟨?_⟩; change (dftConj d)ᴴ * dftConj d = dftConj d * (dftConj d)ᴴ
  rw [hAdj, dftConj_mul, dftConj_mul]
  exact congrArg dftConj (funext fun r ↦ mul_comm (star d r) (d r))

private lemma inv_dftConj {N : ℕ} [NeZero N] (d : Fin N → ℂ) (hd : ∀ r : Fin N, d r ≠ 0) :
    IsUnit (dftConj d) ∧ (dftConj d)⁻¹ = dftConj (fun r ↦ (d r)⁻¹) := by
  have hid : dftConj (1 : Fin N → ℂ) = 1 := by
    dsimp only [dftConj]; rw [show (1 : Fin N → ℂ) = fun _ ↦ 1 from rfl, Matrix.diagonal_one,
      Matrix.mul_one, Matrix.dftMatrix_mul_conjTranspose_self N]
  have hlr : dftConj d * dftConj (fun r ↦ (d r)⁻¹) = 1 ∧
      dftConj (fun r ↦ (d r)⁻¹) * dftConj d = 1 :=
    ⟨by rw [dftConj_mul, show d * (fun r ↦ (d r)⁻¹) = 1 from funext fun r ↦ mul_inv_cancel₀ (hd r),
        hid],
     by rw [dftConj_mul, show (fun r ↦ (d r)⁻¹) * d = 1 from funext fun r ↦ inv_mul_cancel₀ (hd r),
        hid]⟩
  exact ⟨⟨⟨dftConj d, dftConj (fun r ↦ (d r)⁻¹), hlr.1, hlr.2⟩, rfl⟩,
    Matrix.inv_eq_right_inv hlr.1⟩

private lemma inner_diagonal_eq {N : ℕ} (d : Fin N → ℂ) (x : EuclideanSpace ℂ (Fin N)) :
    ⟪x, (Matrix.diagonal d).toEuclideanLin x⟫_ℂ = ∑ i : Fin N, (‖x i‖ ^ 2 : ℝ) • d i := by
  simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, mulVec_diagonal,
    RCLike.inner_apply, Complex.real_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : starRingEnd ℂ (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; norm_cast
  linear_combination d i * hsq

private lemma numericalRange_dftConj {N : ℕ} [NeZero N] (d : Fin N → ℂ) :
    (dftConj d).numericalRange = convexHull ℝ (Set.range d) := by
  rw [← Matrix.numericalRange_conjTranspose_mul_mul_unitary (Matrix.dftMatrix_mem_unitaryGroup N),
    dftConj_diag]
  refine le_antisymm ?_
    ((Matrix.convex_numericalRange (Matrix.diagonal d)).convexHull_subset_iff.mpr
      (by rintro _ ⟨i, rfl⟩; simpa [Matrix.diagonal_apply_eq] using
            Matrix.diag_mem_numericalRange (Matrix.diagonal d) i))
  intro z hz; rcases Matrix.mem_numericalRange_iff.mp hz with ⟨x, hx1, rfl⟩
  have hsum1 : ∑ i : Fin N, ‖x i‖ ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) hx1; rw [EuclideanSpace.norm_sq_eq, one_pow] at h2; simpa using h2
  rw [inner_diagonal_eq]
  exact (convex_convexHull ℝ (Set.range d)).sum_mem (fun _ _ ↦ sq_nonneg _) hsum1
    fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

private lemma dftConj_smul_numericalRange_subset {N : ℕ} [NeZero N] (Δt : ℝ) (P : ℝ[X])
    (d : Fin N → ℂ) {S : Set ℂ} (hS : Convex ℝ S) (hsub : S ⊆ absStabilityRegion P)
    (hd : ∀ r : Fin N, (Δt : ℂ) * d r ∈ S) :
    ((Δt : ℂ) • ·) '' weightedNumericalRange (1 : Matrix (Fin N) (Fin N) ℂ) (dftConj d) ⊆
      absStabilityRegion P := by
  let T : Set ℂ := (LinearMap.lsmul ℝ ℂ Δt) ⁻¹' S
  have hT : Convex ℝ T := hS.linear_preimage (LinearMap.lsmul ℝ ℂ Δt)
  have hr : Set.range d ⊆ T := by
    rintro _ ⟨r, rfl⟩; change Δt • d r ∈ S; rw [Complex.real_smul]; exact hd r
  rintro _ ⟨z, hz, rfl⟩
  rw [weightedNumericalRange_one, numericalRange_dftConj] at hz
  exact hsub (convexHull_min hr hT hz)

private lemma exp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
private lemma exp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -(Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring,
    exp_I_mul_real, Real.cos_neg, Real.sin_neg]; push_cast; ring
private lemma exp_I_mul_real_sub_exp_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin θ : ℂ) := by rw [exp_I_mul_real, exp_neg_I_mul_real]; ring
private lemma exp_I_mul_real_add_exp_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * (Real.cos θ : ℂ) := by rw [exp_I_mul_real, exp_neg_I_mul_real]; ring
private lemma exp_I_mul_two_sub_neg (ξ : ℝ) :
    Complex.exp (Complex.I * 2 * (ξ : ℂ)) - Complex.exp (Complex.I * (-2 : ℤ) * (ξ : ℂ)) =
      2 * Complex.I * (Real.sin (2 * ξ) : ℂ) := by
  rw [show Complex.I * 2 * (ξ : ℂ) = Complex.I * ((2 * ξ : ℝ) : ℂ) by push_cast; ring,
    show Complex.I * (-2 : ℤ) * (ξ : ℂ) = -(Complex.I * ((2 * ξ : ℝ) : ℂ)) by push_cast; ring,
    exp_I_mul_real_sub_exp_neg]
private lemma re_I_mul_ofReal (r : ℝ) : (Complex.I * (r : ℂ)).re = 0 := by simp [Complex.mul_re]
private lemma norm_exp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, re_I_mul_ofReal, Real.exp_zero]
private lemma norm_ofReal_mul_I_mul_ofReal (t r : ℝ) :
    ‖(t : ℂ) * (Complex.I * (r : ℂ))‖ = |t| * |r| := by
  rw [← mul_assoc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
private lemma norm_dt_mul_div (Δt a Δx : ℝ) (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (z : ℂ) :
    ‖(Δt : ℂ) * (((a / Δx : ℝ) : ℂ) * z)‖ = |a| * (Δt / Δx) * ‖z‖ := by
  rw [← mul_assoc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hΔt, abs_div, abs_of_pos hΔx]; ring

private lemma rkIterate_finTwo_eigvec (P : ℝ[X]) (Δt : ℝ) (L : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : ℝ) (u₀ : EuclideanSpace ℂ (Fin 2))
    (heig : L *ᵥ u₀.ofLp = (lam : ℂ) • u₀.ofLp) (m : ℕ) :
    ‖rkIterate P Δt L u₀ m‖ = ‖Polynomial.aeval ((Δt * lam : ℝ) : ℂ) P‖ ^ m * ‖u₀‖ := by
  have pow_mv : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
      M *ᵥ u₀.ofLp = c • u₀.ofLp → ∀ n, (M ^ n) *ᵥ u₀.ofLp = (c ^ n) • u₀.ofLp := by
    intro M c hM n; induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hM, Matrix.mulVec_smul, ih, smul_smul,
          mul_comm, ← pow_succ]
  have hsmul := pow_mv ((Δt : ℂ) • L) ((Δt * lam : ℝ) : ℂ) (by
    rw [Matrix.smul_mulVec, heig, smul_smul, Complex.ofReal_mul])
  have hstep : rkStep P Δt L *ᵥ u₀.ofLp = Polynomial.aeval ((Δt * lam : ℝ) : ℂ) P • u₀.ofLp := by
    rw [rkStep_apply, real_smul_mat]
    induction P using Polynomial.induction_on' with
    | add Q₁ Q₂ ih₁ ih₂ => rw [map_add, Matrix.add_mulVec, ih₁, ih₂, map_add, add_smul]
    | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_mulVec, hsmul k, Matrix.mulVec_smul,
          Matrix.smul_mulVec, Matrix.one_mulVec]
        ext i; simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_one]; ring
  have hvec : rkIterate P Δt L u₀ m = (Polynomial.aeval ((Δt * lam : ℝ) : ℂ) P ^ m) • u₀ := by
    ext i; rw [rkIterate_apply]; exact congrFun (pow_mv _ _ hstep m) i
  rw [hvec, norm_smul, norm_pow]

private lemma finTwo_alt_norm_pos :
    0 < ‖(WithLp.toLp 2 (![1, -1] : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2))‖ := by
  have hsq : ‖(WithLp.toLp 2 (![1, -1] : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 (![1, -1] : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2))]
private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Helpers

/-! ### Periodic Shift and Constant-Coefficient Stencil (`\label{eq:cE}`) -/

section PeriodicStencil

/-- The $N \times N$ $1$-periodic translation matrix $\mathbb{E}_N$ (`\label{eq:cE}`). -/
def periodicShift (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ have : NeZero N := i.neZero; if j = i + 1 then 1 else 0
theorem periodicShift_def (N : ℕ) [NeZero N] :
    periodicShift N = Matrix.of fun i j ↦ if j = i + 1 then 1 else 0 := by rfl
@[simp, grind =] theorem periodicShift_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    periodicShift N i j = if j = i + 1 then 1 else 0 := by rfl
theorem periodicShift_eq_rowCirculant (N : ℕ) [NeZero N] :
    periodicShift N = Matrix.rowCirculant (Pi.single (1 : Fin N) 1) := by
  ext i j; rw [periodicShift_apply, Matrix.rowCirculant_apply, Pi.single_apply]
  have hiff : j = i + 1 ↔ j - i = 1 :=
    ⟨fun h ↦ by rw [h, add_sub_cancel_left], fun h ↦ by rw [← h, add_sub_cancel]⟩
  by_cases h : j = i + 1 <;> simp [h, mt hiff.mpr]

/-- Integer powers $\mathbb{E}_N^\alpha$ ($\alpha \in \mathbb{Z}$) of the periodic shift. -/
def periodicShiftPow (N : ℕ) [NeZero N] (α : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.rowCirculant (Pi.single (α : Fin N) 1)
theorem periodicShiftPow_def (N : ℕ) [NeZero N] (α : ℤ) :
    periodicShiftPow N α = Matrix.rowCirculant (Pi.single (α : Fin N) 1) := by rfl
@[simp, grind =] theorem periodicShiftPow_apply (N : ℕ) [NeZero N] (α : ℤ) (i j : Fin N) :
    periodicShiftPow N α i j = (Pi.single (α : Fin N) (1 : ℂ) : Fin N → ℂ) (j - i) := by rfl
@[simp] theorem periodicShiftPow_zero (N : ℕ) [NeZero N] : periodicShiftPow N 0 = 1 := by
  rw [periodicShiftPow_def, fin_intCast_zero, Matrix.rowCirculant_single_one]
theorem periodicShiftPow_one (N : ℕ) [NeZero N] : periodicShiftPow N 1 = periodicShift N := by
  rw [periodicShiftPow_def, fin_intCast_one, periodicShift_eq_rowCirculant]
theorem periodicShiftPow_add (N : ℕ) [NeZero N] (α β : ℤ) :
    periodicShiftPow N (α + β) = periodicShiftPow N α * periodicShiftPow N β := by
  ext i k; rw [periodicShiftPow_apply, Matrix.mul_apply, Finset.sum_eq_single (i + (α : Fin N))]
  · simp only [periodicShiftPow_apply, add_sub_cancel_left, Pi.single_eq_same, one_mul,
      Pi.single_apply, fin_intCast_add]
    have hiff : k - i = (α : Fin N) + (β : Fin N) ↔ k - (i + (α : Fin N)) = (β : Fin N) := by
      simp [sub_eq_iff_eq_add, add_assoc, add_comm]
    by_cases h : k - i = (α : Fin N) + (β : Fin N) <;> simp [h, hiff.mp, mt hiff.mpr]
  · intro j _ hj; simp [periodicShiftPow_apply,
      Pi.single_eq_of_ne (fun hc : j - i = (α : Fin N) ↦ hj (by rw [← hc, add_sub_cancel]))]
  · intro hm; exact absurd (Finset.mem_univ _) hm
theorem periodicShiftPow_conjTranspose (N : ℕ) [NeZero N] (α : ℤ) :
    (periodicShiftPow N α)ᴴ = periodicShiftPow N (-α) := by
  ext i j; simp only [conjTranspose_apply, periodicShiftPow_apply, RCLike.star_def,
    Pi.single_apply, fin_intCast_neg]
  have hiff : i - j = (α : Fin N) ↔ j - i = -(α : Fin N) :=
    ⟨fun h ↦ by rw [← h, neg_sub], fun h ↦ by rw [← neg_neg (i - j), neg_sub, h, neg_neg]⟩
  by_cases h : i - j = (α : Fin N) <;> simp [h, hiff.mp, mt hiff.mpr]
theorem periodicShiftPow_mem_unitaryGroup (N : ℕ) [NeZero N] (α : ℤ) :
    periodicShiftPow N α ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, periodicShiftPow_conjTranspose,
    ← periodicShiftPow_add, add_neg_cancel, periodicShiftPow_zero]
theorem periodicShiftPow_natCast (N : ℕ) [NeZero N] (k : ℕ) :
    periodicShiftPow N (k : ℤ) = (periodicShift N) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, periodicShiftPow_add, ih, periodicShiftPow_one, pow_succ]
theorem periodicShiftPow_neg_natCast (N : ℕ) [NeZero N] (k : ℕ) :
    periodicShiftPow N (-(k : ℤ)) = ((periodicShift N)ᴴ) ^ k := by
  rw [← periodicShiftPow_conjTranspose, periodicShiftPow_natCast, conjTranspose_pow]
theorem periodicShiftPow_neg_one (N : ℕ) [NeZero N] :
    periodicShiftPow N (-1) = (periodicShift N)ᴴ := by
  rw [← periodicShiftPow_conjTranspose, periodicShiftPow_one]

/-- Constant-coefficient periodic finite-difference operator (`\label{eq:cE}`). -/
def periodicStencilOp (N : ℕ) [NeZero N] (Δx : ℝ) (S : Finset ℤ) (q : ℤ → ℂ) :
    Matrix (Fin N) (Fin N) ℂ := ((Δx : ℂ)⁻¹) • ∑ α ∈ S, q α • periodicShiftPow N α
theorem periodicStencilOp_def (N : ℕ) [NeZero N] (Δx : ℝ) (S : Finset ℤ) (q : ℤ → ℂ) :
    periodicStencilOp N Δx S q = ((Δx : ℂ)⁻¹) • ∑ α ∈ S, q α • periodicShiftPow N α := by rfl

/-- Spatial symbol
$\widehat{q}(\xi) = \frac{1}{\Delta x} \sum_{\alpha \in S} q_\alpha e^{i \alpha \xi}$. -/
def periodicStencilSymbol (Δx : ℝ) (S : Finset ℤ) (q : ℤ → ℂ) (ξ : ℝ) : ℂ :=
  ((Δx : ℂ)⁻¹) * ∑ α ∈ S, q α * Complex.exp (Complex.I * (α : ℂ) * (ξ : ℂ))
theorem periodicStencilSymbol_def (Δx : ℝ) (S : Finset ℤ) (q : ℤ → ℂ) (ξ : ℝ) :
    periodicStencilSymbol Δx S q ξ =
      ((Δx : ℂ)⁻¹) * ∑ α ∈ S, q α * Complex.exp (Complex.I * (α : ℂ) * (ξ : ℂ)) := by rfl

private def stencilFirstRow (N : ℕ) [NeZero N] (Δx : ℝ) (S : Finset ℤ) (q : ℤ → ℂ) : Fin N → ℂ :=
  ((Δx : ℂ)⁻¹) • ∑ α ∈ S, q α • Pi.single (α : Fin N) 1

private lemma periodicStencilOp_eq_rowCirculant (N : ℕ) [NeZero N] (Δx : ℝ) (S : Finset ℤ)
    (q : ℤ → ℂ) :
    periodicStencilOp N Δx S q = Matrix.rowCirculant (stencilFirstRow N Δx S q) := by
  rw [periodicStencilOp_def, stencilFirstRow, Matrix.rowCirculant_smul, rowCirculant_sum]
  exact congrArg _ (Finset.sum_congr rfl fun α _ ↦ by
    rw [Matrix.rowCirculant_smul, periodicShiftPow_def])

private lemma dftCirculantEigenvalue_stencilFirstRow (N : ℕ) [NeZero N] (Δx : ℝ)
    (S : Finset ℤ) (q : ℤ → ℂ) (r : Fin N) :
    Matrix.dftCirculantEigenvalue (stencilFirstRow N Δx S q) r =
      periodicStencilSymbol Δx S q (-2 * Real.pi * (r : ℝ) / N) := by
  rw [stencilFirstRow, Matrix.dftCirculantEigenvalue_smul, dftCirculantEigenvalue_sum,
    periodicStencilSymbol_def]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.dftCirculantEigenvalue_smul, Matrix.dftCirculantEigenvalue_single, one_mul,
    exp_neg_two_pi_I_intCast]; congr 2; push_cast; ring

private lemma dftCirculantEigenvalue_stencilFirstRow_finNegSucc (N : ℕ) [NeZero N] (Δx : ℝ)
    (S : Finset ℤ) (q : ℤ → ℂ) (j : Fin N) :
    Matrix.dftCirculantEigenvalue (stencilFirstRow N Δx S q) (finNegSuccEquiv N j) =
      periodicStencilSymbol Δx S q (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dftCirculantEigenvalue_stencilFirstRow, periodicStencilSymbol_def, periodicStencilSymbol_def]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_; congr 1
  rw [val_finNegSuccEquiv,
    show Complex.I * (α : ℂ) * ((-2 * Real.pi * ((N : ℝ) - ((j : ℕ) + 1 : ℝ)) / N : ℝ) : ℂ) =
      Complex.I * (α : ℂ) * ((2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N : ℝ) : ℂ) +
        ((-α : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Unitary DFT diagonalization of $Q(\mathbb{E}_N)$. -/
theorem dftMatrix_conjTranspose_mul_periodicStencilOp_mul_dftMatrix (N : ℕ) [NeZero N] (Δx : ℝ)
    (S : Finset ℤ) (q : ℤ → ℂ) :
    (Matrix.dftMatrix N)ᴴ * periodicStencilOp N Δx S q * Matrix.dftMatrix N =
      Matrix.diagonal fun r : Fin N ↦
        periodicStencilSymbol Δx S q (-2 * Real.pi * (r : ℝ) / N) := by
  rw [periodicStencilOp_eq_rowCirculant,
    Matrix.dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix]
  exact congrArg Matrix.diagonal (funext fun r ↦ dftCirculantEigenvalue_stencilFirstRow N Δx S q r)

/-- Exact DFT eigenvalue of $Q(\mathbb{E}_N)$ at `-(((j : ℕ) + 1 : ℕ) : Fin N)`. -/
theorem dftCirculantEigenvalue_periodicStencilOp (N : ℕ) [NeZero N] (Δx : ℝ) (S : Finset ℤ)
    (q : ℤ → ℂ) (j : Fin N) :
    ((Matrix.dftMatrix N)ᴴ * periodicStencilOp N Δx S q * Matrix.dftMatrix N)
        (-(((j : ℕ) + 1 : ℕ) : Fin N)) (-(((j : ℕ) + 1 : ℕ) : Fin N)) =
      periodicStencilSymbol Δx S q (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N) := by
  rw [periodicStencilOp_eq_rowCirculant,
    Matrix.dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix, diagonal_apply_eq]
  exact dftCirculantEigenvalue_stencilFirstRow_finNegSucc N Δx S q j

/-- Diagonal DFT eigenvalue of $\mathbb{E}_N$ at `-(((j : ℕ) + 1 : ℕ) : Fin N)`
(`\label{eq:cE}`). -/
theorem dftCirculantEigenvalue_periodicShift (N : ℕ) [NeZero N] (j : Fin N) :
    ((Matrix.dftMatrix N)ᴴ * periodicShift N * Matrix.dftMatrix N)
        (-(((j : ℕ) + 1 : ℕ) : Fin N)) (-(((j : ℕ) + 1 : ℕ) : Fin N)) =
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) + 1 : ℂ) / N) := by
  have hshift : periodicShift N = periodicStencilOp N 1 {1} (fun _ ↦ 1) := by
    rw [periodicStencilOp_def]; simp [periodicShiftPow_one]
  rw [hshift, dftCirculantEigenvalue_periodicStencilOp, periodicStencilSymbol_def]
  simp only [Finset.sum_singleton, Complex.ofReal_one, inv_one, Int.cast_one, mul_one, one_mul]
  congr 1; push_cast; ring

/-- Every constant-coefficient periodic stencil operator $Q(\mathbb{E}_N)$ is star-normal. -/
theorem isStarNormal_periodicStencilOp (N : ℕ) [NeZero N] (Δx : ℝ) (S : Finset ℤ) (q : ℤ → ℂ) :
    IsStarNormal (periodicStencilOp N Δx S q) := by
  rw [periodicStencilOp_eq_rowCirculant, Matrix.rowCirculant_eq_dftMatrix_mul_diagonal]
  exact isStarNormal_dftConj _

end PeriodicStencil

/-! ### Lemma 5.1, Proposition 5.2, and Proposition 5.3 -/

section CirculantNumericalRangeAndStability

private lemma periodicStencilOp_eq_dftConj (N : ℕ) [NeZero N] (Δx : ℝ) (S : Finset ℤ)
    (q : ℤ → ℂ) :
    periodicStencilOp N Δx S q =
      dftConj (fun r ↦ periodicStencilSymbol Δx S q (-2 * Real.pi * (r : ℝ) / N)) :=
  eq_dftConj_of_diag _ _ (dftMatrix_conjTranspose_mul_periodicStencilOp_mul_dftMatrix N Δx S q)

private lemma rk_stability_of_imag_dftConj {N : ℕ} [NeZero N] {Δt C_s : ℝ} (P : ℝ[X])
    (hΔt : 0 ≤ Δt) (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (f : Fin N → ℝ) (hf : ∀ r : Fin N, Δt * |f r| ≤ C_s)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate P Δt (dftConj fun r ↦ Complex.I * ((f r : ℝ) : ℂ)) u₀ m‖ ≤
      (1 + Real.sqrt 2) * ‖u₀‖ := by
  have himg := dftConj_smul_numericalRange_subset Δt P
    (fun r ↦ Complex.I * ((f r : ℝ) : ℂ)) (convex_leftSemiDisc C_s) hsub fun r ↦ by
      rw [mem_leftSemiDisc_iff, Complex.re_ofReal_mul, re_I_mul_ofReal, mul_zero,
        norm_ofReal_mul_I_mul_ofReal, abs_of_nonneg hΔt]
      exact ⟨le_rfl, hf r⟩
  simpa using stable_rk_schemes (Matrix.PosDef.one (n := Fin N) (R := ℂ))
    one_pos (by simp) (by simp) P himg u₀ m

/-- **Lemma 5.1** (`\label{lem:Wcirculant}`): $W(Q(\mathbb{E}_N))$ equals the convex hull of
$\{\widehat{q}(2\pi j / N)\}_{j=1}^N$. -/
theorem weightedNumericalRange_one_periodicStencilOp_eq_convexHull (N : ℕ) [NeZero N] (Δx : ℝ)
    (S : Finset ℤ) (q : ℤ → ℂ) :
    weightedNumericalRange (1 : Matrix (Fin N) (Fin N) ℂ) (periodicStencilOp N Δx S q) =
      convexHull ℝ (Set.range fun j : Fin N ↦
        periodicStencilSymbol Δx S q (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N)) := by
  have heq : periodicStencilOp N Δx S q =
      dftConj (Matrix.dftCirculantEigenvalue (stencilFirstRow N Δx S q)) := by
    rw [periodicStencilOp_eq_rowCirculant, Matrix.rowCirculant_eq_dftMatrix_mul_diagonal]; rfl
  rw [weightedNumericalRange_one, heq, numericalRange_dftConj]
  congr 1; ext z; simp only [Set.mem_range]; constructor
  · rintro ⟨r, rfl⟩
    exact ⟨(finNegSuccEquiv N).symm r,
      by rw [← dftCirculantEigenvalue_stencilFirstRow_finNegSucc, Equiv.apply_symm_apply]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨finNegSuccEquiv N j, dftCirculantEigenvalue_stencilFirstRow_finNegSucc N Δx S q j⟩

/-- **Lemma 5.1, Parseval form** (`\label{lem:Wcirculant}`). -/
theorem weightedNumericalRange_one_periodicStencilOp_eq_parseval (N : ℕ) [NeZero N] (Δx : ℝ)
    (S : Finset ℤ) (q : ℤ → ℂ) (z : ℂ) :
    z ∈ weightedNumericalRange (1 : Matrix (Fin N) (Fin N) ℂ) (periodicStencilOp N Δx S q) ↔
      ∃ w : Fin N → ℂ, (∑ j : Fin N, ‖w j‖ ^ 2 = 1) ∧
        z = ∑ j : Fin N, (‖w j‖ ^ 2 : ℝ) •
          periodicStencilSymbol Δx S q (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N) := by
  have hdiag : (Matrix.dftMatrix N)ᴴ * periodicStencilOp N Δx S q * Matrix.dftMatrix N =
      Matrix.diagonal (Matrix.dftCirculantEigenvalue (stencilFirstRow N Δx S q)) := by
    rw [periodicStencilOp_eq_rowCirculant,
      Matrix.dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix]
  rw [weightedNumericalRange_one,
    ← Matrix.numericalRange_conjTranspose_mul_mul_unitary (Matrix.dftMatrix_mem_unitaryGroup N),
    hdiag, Matrix.mem_numericalRange_iff]
  constructor
  · rintro ⟨x, hx1, rfl⟩
    refine ⟨fun j ↦ x (finNegSuccEquiv N j), ?_, ?_⟩
    · dsimp only; rw [← sum_finNegSuccEquiv N (fun r ↦ ‖x r‖ ^ 2)]
      have h2 := congrArg (· ^ 2) hx1; rw [EuclideanSpace.norm_sq_eq, one_pow] at h2; simpa using h2
    · rw [inner_diagonal_eq, sum_finNegSuccEquiv]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [dftCirculantEigenvalue_stencilFirstRow_finNegSucc]
  · rintro ⟨w, hw1, rfl⟩
    let x : EuclideanSpace ℂ (Fin N) :=
      WithLp.toLp 2 (fun r : Fin N ↦ w ((finNegSuccEquiv N).symm r))
    have hx1 : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa [x] using (Fintype.sum_equiv (finNegSuccEquiv N).symm
          (fun r ↦ ‖w ((finNegSuccEquiv N).symm r)‖ ^ 2) (fun j ↦ ‖w j‖ ^ 2)
          (fun _ ↦ rfl)).trans hw1
      nlinarith [norm_nonneg x]
    refine ⟨x, hx1, ?_⟩
    rw [inner_diagonal_eq, sum_finNegSuccEquiv]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [x, dftCirculantEigenvalue_stencilFirstRow_finNegSucc]

/-- Regular $N$-gon numerical range
$W(\mathbb{E}_N) = \mathrm{conv}\{e^{2\pi i j / N}\}_{j=1}^N$. -/
theorem weightedNumericalRange_one_periodicShift (N : ℕ) :
    weightedNumericalRange (1 : Matrix (Fin N) (Fin N) ℂ) (periodicShift N) =
      convexHull ℝ (Set.range fun j : Fin N ↦
        Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) + 1 : ℂ) / N)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [weightedNumericalRange_one, Matrix.numericalRange_eq_empty_of_isEmpty,
      show (Set.range fun j : Fin 0 ↦
        Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) + 1 : ℂ) / (0 : ℕ))) = ∅ by ext; simp,
      convexHull_empty]
  · have : NeZero N := ⟨hN⟩
    have hshift : periodicShift N = periodicStencilOp N 1 {1} (fun _ ↦ 1) := by
      rw [periodicStencilOp_def]; simp [periodicShiftPow_one]
    rw [hshift, weightedNumericalRange_one_periodicStencilOp_eq_convexHull]
    congr 1; ext z; simp only [Set.mem_range]
    constructor <;> rintro ⟨j, rfl⟩ <;> refine ⟨j, ?_⟩ <;>
      · simp only [periodicStencilSymbol_def, Finset.sum_singleton, Complex.ofReal_one, inv_one,
          Int.cast_one, mul_one, one_mul]; congr 1; push_cast; ring

/-- **Proposition 5.2** (`\label{prop:coercive-QE}`, `\label{eq:CFLQ}`): Forward Euler stability. -/
theorem coercive_periodicStencil_forwardEuler_stability {N : ℕ} [NeZero N] {Δx Δt : ℝ}
    {S : Finset ℤ} {q : ℤ → ℂ}
    (hcfl : ∀ j : Fin N,
      ‖1 + (Δt : ℂ) * periodicStencilSymbol Δx S q (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N)‖ ≤ 1)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly1 Δt (periodicStencilOp N Δx S q) u₀ m‖ ≤ 2 * ‖u₀‖ := by
  have hsub := dftConj_smul_numericalRange_subset Δt rkPoly1
    (fun r ↦ periodicStencilSymbol Δx S q (-2 * Real.pi * (r : ℝ) / N))
    (convex_closedBall (-1 : ℂ) 1) absStabilityRegion_rkPoly1_eq.symm.subset fun r ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm,
        ← dftCirculantEigenvalue_stencilFirstRow, ← Equiv.apply_symm_apply (finNegSuccEquiv N) r,
        dftCirculantEigenvalue_stencilFirstRow_finNegSucc]
      exact hcfl _
  rw [periodicStencilOp_eq_dftConj]; simpa using coercive_forwardEuler_stability
    (Matrix.PosDef.one (n := Fin N) (R := ℂ)) one_pos (by simp) (by simp) hsub u₀ m

/-- **Proposition 5.3** (`\label{prop:negative-QE}`, `\label{eq:negative-QE}`,
`\label{eq:CFL-negative-QE}`): multi-stage Runge-Kutta stability. -/
theorem negative_periodicStencil_rk_stability {N : ℕ} [NeZero N] {Δx Δt C_s : ℝ}
    {S : Finset ℤ} {q : ℤ → ℂ} (P : ℝ[X]) (hΔt : 0 ≤ Δt)
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (hre : ∀ j : Fin N,
      (periodicStencilSymbol Δx S q (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N)).re ≤ 0)
    (hcfl : ∀ j : Fin N,
      ‖(Δt : ℂ) * periodicStencilSymbol Δx S q (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N)‖ ≤ C_s)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate P Δt (periodicStencilOp N Δx S q) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ := by
  have himg := dftConj_smul_numericalRange_subset Δt P
    (fun r ↦ periodicStencilSymbol Δx S q (-2 * Real.pi * (r : ℝ) / N))
    (convex_leftSemiDisc C_s) hsub fun r ↦ by
      rw [← dftCirculantEigenvalue_stencilFirstRow, ← Equiv.apply_symm_apply (finNegSuccEquiv N) r,
        dftCirculantEigenvalue_stencilFirstRow_finNegSucc, mem_leftSemiDisc_iff]
      exact ⟨by rw [Complex.re_ofReal_mul]; exact mul_nonpos_of_nonneg_of_nonpos hΔt (hre _),
        hcfl _⟩
  rw [periodicStencilOp_eq_dftConj]; simpa using stable_rk_schemes
    (Matrix.PosDef.one (n := Fin N) (R := ℂ)) one_pos (by simp) (by simp) P himg u₀ m

end CirculantNumericalRangeAndStability

/-! ### Example 5.4: Periodic One-Sided Differences -/

section ExampleOneSided

/-- Periodic one-sided forward difference operator
$Q(\mathbb{E}_N) = \frac{a}{\Delta x}(\mathbb{E}_N - \mathbb{I})$. -/
def periodicOneSidedDiff (N : ℕ) (Δx a : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((a / Δx : ℝ) : ℂ) • (periodicShift N - 1)
theorem periodicOneSidedDiff_def (N : ℕ) (Δx a : ℝ) :
    periodicOneSidedDiff N Δx a = ((a / Δx : ℝ) : ℂ) • (periodicShift N - 1) := by rfl

theorem periodicOneSidedDiff_eq_periodicStencilOp (N : ℕ) [NeZero N] (Δx a : ℝ) :
    periodicOneSidedDiff N Δx a =
      periodicStencilOp N Δx {0, 1}
        (fun α ↦ if α = 0 then -(a : ℂ) else if α = 1 then (a : ℂ) else 0) := by
  rw [periodicOneSidedDiff_def, periodicStencilOp_def, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  simp only [↓reduceIte, periodicShiftPow_zero, periodicShiftPow_one]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  push_cast; ring

theorem periodicOneSidedDiff_symbol (Δx a ξ : ℝ) :
    periodicStencilSymbol Δx {0, 1}
        (fun α ↦ if α = 0 then -(a : ℂ) else if α = 1 then (a : ℂ) else 0) ξ =
      ((a / Δx : ℝ) : ℂ) * (Complex.exp (Complex.I * (ξ : ℂ)) - 1) := by
  rw [periodicStencilSymbol_def, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Int.cast_one]
  push_cast; ring

theorem periodicOneSidedDiff_symbol_re_nonpos {Δx a : ℝ} (ha : 0 ≤ a) (hΔx : 0 < Δx) (ξ : ℝ) :
    (periodicStencilSymbol Δx {0, 1}
        (fun α ↦ if α = 0 then -(a : ℂ) else if α = 1 then (a : ℂ) else 0) ξ).re ≤ 0 := by
  rw [periodicOneSidedDiff_symbol, Complex.re_ofReal_mul,
    show (Complex.exp (Complex.I * (ξ : ℂ)) - 1).re = Real.cos ξ - 1 by
      rw [exp_I_mul_real]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.one_re]; ring]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg ha hΔx.le) (by linarith [Real.cos_le_one ξ])

/-- Forward Euler stability for periodic one-sided differences under
$a \frac{\Delta t}{\Delta x} \le 1$. -/
theorem periodicOneSidedDiff_forwardEuler_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (ha : 0 ≤ a) (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : a * (Δt / Δx) ≤ 1)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly1 Δt (periodicOneSidedDiff N Δx a) u₀ m‖ ≤ 2 * ‖u₀‖ := by
  rw [periodicOneSidedDiff_eq_periodicStencilOp]
  refine coercive_periodicStencil_forwardEuler_stability (fun j ↦ ?_) u₀ m
  rw [periodicOneSidedDiff_symbol]
  set θ : ℝ := 2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N
  set μ : ℝ := a * (Δt / Δx)
  have hμ0 : 0 ≤ μ := mul_nonneg ha (div_nonneg hΔt hΔx.le)
  rw [← mul_assoc, show (Δt : ℂ) * ((a / Δx : ℝ) : ℂ) = (μ : ℂ) by dsimp only [μ]; push_cast; ring,
    show 1 + (μ : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) =
      ((1 - μ : ℝ) : ℂ) + (μ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), abs_of_nonneg hμ0, norm_exp_I_mul_ofReal, mul_one]; linarith

private lemma periodicOneSidedDiff_finTwo_eig :
    periodicStencilSymbol 1 {0, 1}
        (fun α ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0)
        (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) = (-2 : ℂ) ∧
      periodicOneSidedDiff 2 1 1 *ᵥ
        (WithLp.toLp 2 (![1, -1] : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2)).ofLp =
        ((-2 : ℝ) : ℂ) •
          (WithLp.toLp 2 (![1, -1] : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2)).ofLp := by
  refine ⟨?_, ?_⟩
  · have h1 := periodicOneSidedDiff_symbol 1 1 (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2)
    rw [show (fun α : ℤ ↦ if α = 0 then -((1 : ℝ) : ℂ) else if α = 1 then ((1 : ℝ) : ℂ) else 0) =
      (fun α : ℤ ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0) by ext α; simp] at h1
    rw [h1, show 2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2 = Real.pi by simp,
      mul_comm Complex.I, Complex.exp_pi_mul_I]; push_cast; ring
  · ext i; fin_cases i <;>
      simp [periodicOneSidedDiff_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        periodicShift_apply] <;> norm_num

/-- **Counterexample to literal Example 5.4 (RK3)** (lines 1090–1093). -/
theorem periodicOneSidedDiff_literal_cfl_rk3_counterexample :
    let S : Finset ℤ := {0, 1}
    let q : ℤ → ℂ := fun α ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0
    let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    (1 : ℝ) * (Real.sqrt 3 / 1) ≤ Real.sqrt 3 ∧
      ((Real.sqrt 3 : ℝ) : ℂ) *
          periodicStencilSymbol 1 S q (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) =
        ((-2 * Real.sqrt 3 : ℝ) : ℂ) ∧
      ((Real.sqrt 3 : ℝ) : ℂ) *
          periodicStencilSymbol 1 S q (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) ∉
        leftSemiDisc (Real.sqrt 3) ∧
      (1 + Real.sqrt 2) * ‖u₀‖ <
        ‖rkIterate rkPoly3 (Real.sqrt 3) (periodicOneSidedDiff 2 1 1) u₀ 1‖ ∧
      (∀ m : ℕ, ‖rkIterate rkPoly3 (Real.sqrt 3) (periodicOneSidedDiff 2 1 1) u₀ m‖ =
        (6 * Real.sqrt 3 - 7) ^ m * ‖u₀‖) ∧
      3 < 6 * Real.sqrt 3 - 7 := by
  dsimp only; set u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
  obtain ⟨hsym0, heig⟩ := periodicOneSidedDiff_finTwo_eig
  have hsym : ((Real.sqrt 3 : ℝ) : ℂ) *
      periodicStencilSymbol 1 {0, 1}
        (fun α ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0)
        (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) = ((-2 * Real.sqrt 3 : ℝ) : ℂ) := by
    rw [hsym0]; push_cast; ring
  have h3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnot : ((Real.sqrt 3 : ℝ) : ℂ) *
      periodicStencilSymbol 1 {0, 1}
        (fun α ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0)
        (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) ∉ leftSemiDisc (Real.sqrt 3) := by
    rw [hsym, mem_leftSemiDisc_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    rintro ⟨_, hle⟩; linarith
  have hamp : ‖Polynomial.aeval ((Real.sqrt 3 * (-2 : ℝ) : ℝ) : ℂ) rkPoly3‖ =
      6 * Real.sqrt 3 - 7 := by
    let s : ℂ := (Real.sqrt 3 : ℝ)
    have hsq : s ^ 2 = 3 := by
      dsimp only [s]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hev : Polynomial.aeval ((Real.sqrt 3 * (-2 : ℝ) : ℝ) : ℂ) rkPoly3 =
        ((7 - 6 * Real.sqrt 3 : ℝ) : ℂ) := by
      rw [aeval_rkPoly3,
        show ((Real.sqrt 3 * (-2 : ℝ) : ℝ) : ℂ) = -2 * s by dsimp only [s]; push_cast; ring]
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      change 1 + (-2 * s) + ((1 / 2 : ℝ) : ℂ) * (-2 * s) ^ 2 +
        ((1 / 6 : ℝ) : ℂ) * (-2 * s) ^ 3 = 7 - 6 * s
      push_cast; linear_combination (2 - (4 / 3 : ℂ) * s) * hsq
    rw [hev, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have hnorm_m : ∀ m : ℕ, ‖rkIterate rkPoly3 (Real.sqrt 3) (periodicOneSidedDiff 2 1 1) u₀ m‖ =
      (6 * Real.sqrt 3 - 7) ^ m * ‖u₀‖ := fun m ↦ by
    rw [rkIterate_finTwo_eigvec rkPoly3 (Real.sqrt 3) (periodicOneSidedDiff 2 1 1) (-2) u₀ heig m,
      hamp]
  refine ⟨by norm_num, hsym, hnot, ?_, hnorm_m, by linarith⟩
  rw [hnorm_m 1, pow_one]
  exact mul_lt_mul_of_pos_right (by linarith [sqrt_two_lt_three_halves]) finTwo_alt_norm_pos

/-- **Counterexample to literal Example 5.4 (RK4)** (lines 1090–1093). -/
theorem periodicOneSidedDiff_literal_cfl_rk4_counterexample :
    let S : Finset ℤ := {0, 1}
    let q : ℤ → ℂ := fun α ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0
    let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    (1 : ℝ) * (2 / 1) ≤ (2.61 : ℝ) ∧
      (2 : ℂ) *
          periodicStencilSymbol 1 S q (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) =
        (-4 : ℂ) ∧
      (2 : ℂ) *
          periodicStencilSymbol 1 S q (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) ∉
        leftSemiDisc (2.61 : ℝ) ∧
      ‖rkIterate rkPoly4 2 (periodicOneSidedDiff 2 1 1) u₀ 1‖ = 5 * ‖u₀‖ ∧
      (1 + Real.sqrt 2) * ‖u₀‖ <
        ‖rkIterate rkPoly4 2 (periodicOneSidedDiff 2 1 1) u₀ 1‖ := by
  dsimp only; set u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
  obtain ⟨hsym0, heig⟩ := periodicOneSidedDiff_finTwo_eig
  have hsym : (2 : ℂ) * periodicStencilSymbol 1 {0, 1}
      (fun α ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0)
      (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) = (-4 : ℂ) := by rw [hsym0]; ring
  have hnot : (2 : ℂ) * periodicStencilSymbol 1 {0, 1}
      (fun α ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0)
      (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) ∉ leftSemiDisc (2.61 : ℝ) := by
    rw [hsym, mem_leftSemiDisc_iff]; norm_num
  have hnorm1 : ‖rkIterate rkPoly4 2 (periodicOneSidedDiff 2 1 1) u₀ 1‖ = 5 * ‖u₀‖ := by
    rw [rkIterate_finTwo_eigvec rkPoly4 2 (periodicOneSidedDiff 2 1 1) (-2) u₀ heig 1, pow_one,
      aeval_rkPoly4]; simp only [Complex.real_smul]; push_cast; norm_num
  refine ⟨by norm_num, hsym, hnot, hnorm1, ?_⟩
  rw [hnorm1]
  exact mul_lt_mul_of_pos_right (by linarith [sqrt_two_lt_three_halves]) finTwo_alt_norm_pos

/-- **Repaired Example 5.4**: Runge-Kutta stability under
$2 a \frac{\Delta t}{\Delta x} \le \mathcal{C}_s$. -/
theorem periodicOneSidedDiff_rk_stability {N : ℕ} [NeZero N] {Δx Δt C_s a : ℝ} (P : ℝ[X])
    (ha : 0 ≤ a) (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : 2 * a * (Δt / Δx) ≤ C_s)
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate P Δt (periodicOneSidedDiff N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ := by
  rw [periodicOneSidedDiff_eq_periodicStencilOp]
  refine negative_periodicStencil_rk_stability P hΔt hsub
    (fun j ↦ periodicOneSidedDiff_symbol_re_nonpos ha hΔx _) (fun j ↦ ?_) u₀ m
  rw [periodicOneSidedDiff_symbol, norm_dt_mul_div Δt a Δx hΔt hΔx, abs_of_nonneg ha]
  have hexp : ‖Complex.exp (Complex.I *
      ((2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N : ℝ) : ℂ)) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_exp_I_mul_ofReal, norm_one]; norm_num
  calc a * (Δt / Δx) *
        ‖Complex.exp (Complex.I * ((2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N : ℝ) : ℂ)) - 1‖
      ≤ a * (Δt / Δx) * 2 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 * a * (Δt / Δx) := by ring
    _ ≤ C_s := hcfl

/-- Repaired RK3 stability for periodic one-sided differences under
$2 a (\Delta t / \Delta x) \le \sqrt{3}$. -/
theorem periodicOneSidedDiff_rk3_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (ha : 0 ≤ a) (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : 2 * a * (Δt / Δx) ≤ Real.sqrt 3)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly3 Δt (periodicOneSidedDiff N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ :=
  periodicOneSidedDiff_rk_stability rkPoly3 ha hΔt hΔx hcfl
    leftSemiDisc_sqrt_three_subset_rkPoly3 u₀ m

/-- Repaired RK4 stability for periodic one-sided differences under
$2 a (\Delta t / \Delta x) \le 2.61$. -/
theorem periodicOneSidedDiff_rk4_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (ha : 0 ≤ a) (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : 2 * a * (Δt / Δx) ≤ (2.61 : ℝ))
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly4 Δt (periodicOneSidedDiff N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ :=
  periodicOneSidedDiff_rk_stability rkPoly4 ha hΔt hΔx hcfl
    leftSemiDisc_rk4_subset_rkPoly4 u₀ m

end ExampleOneSided

/-! ### Example 5.5: Second-Order, Fourth-Order, and Compact Centered Differences -/

section ExampleCentered

/-- Second-order periodic centered-difference operator
$Q(\mathbb{E}_N) = \frac{a}{2 \Delta x} (\mathbb{E}_N - \mathbb{E}_N^{-1})$. -/
def periodicCenteredDiff2 (N : ℕ) [NeZero N] (Δx a : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((a / (2 * Δx) : ℝ) : ℂ) • (periodicShiftPow N 1 - periodicShiftPow N (-1))
theorem periodicCenteredDiff2_def (N : ℕ) [NeZero N] (Δx a : ℝ) :
    periodicCenteredDiff2 N Δx a =
      ((a / (2 * Δx) : ℝ) : ℂ) • (periodicShiftPow N 1 - periodicShiftPow N (-1)) := by rfl

theorem periodicCenteredDiff2_eq_periodicStencilOp (N : ℕ) [NeZero N] (Δx a : ℝ) :
    periodicCenteredDiff2 N Δx a =
      periodicStencilOp N Δx {1, -1}
        (fun α ↦ if α = 1 then (a / 2 : ℂ) else if α = -1 then -(a / 2 : ℂ) else 0) := by
  rw [periodicCenteredDiff2_def, periodicStencilOp_def, Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
  simp only [↓reduceIte, (by decide : (-1 : ℤ) ≠ 1)]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring

theorem periodicCenteredDiff2_symbol (Δx a ξ : ℝ) :
    periodicStencilSymbol Δx {1, -1}
        (fun α ↦ if α = 1 then (a / 2 : ℂ) else if α = -1 then -(a / 2 : ℂ) else 0) ξ =
      Complex.I * ((a / Δx * Real.sin ξ : ℝ) : ℂ) := by
  rw [periodicStencilSymbol_def, Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
  simp only [↓reduceIte, (by decide : (-1 : ℤ) ≠ 1), Int.cast_one, Int.cast_neg]
  have h1 := exp_I_mul_real_sub_exp_neg ξ
  rw [show Complex.I * 1 * (ξ : ℂ) = Complex.I * (ξ : ℂ) by ring,
    show Complex.I * -1 * (ξ : ℂ) = -(Complex.I * (ξ : ℂ)) by ring]
  push_cast; rw [← Complex.ofReal_sin]; linear_combination ((Δx : ℂ)⁻¹ * ((a : ℂ) / 2)) * h1

/-- Multi-stage Runge-Kutta stability for 2nd-order periodic centered differences (Example 5.5). -/
theorem periodicCenteredDiff2_rk_stability {N : ℕ} [NeZero N] {Δx Δt C_s a : ℝ} (P : ℝ[X])
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : |a| * (Δt / Δx) ≤ C_s)
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate P Δt (periodicCenteredDiff2 N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ := by
  rw [periodicCenteredDiff2_eq_periodicStencilOp]
  refine negative_periodicStencil_rk_stability P hΔt hsub
    (fun j ↦ by rw [periodicCenteredDiff2_symbol, re_I_mul_ofReal]) (fun j ↦ ?_) u₀ m
  rw [periodicCenteredDiff2_symbol, norm_ofReal_mul_I_mul_ofReal, abs_of_nonneg hΔt,
    abs_mul, abs_div, abs_of_pos hΔx]
  calc Δt * (|a| / Δx * |Real.sin _|) ≤ Δt * (|a| / Δx * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (div_nonneg (abs_nonneg a) hΔx.le)) hΔt
    _ = |a| * (Δt / Δx) := by ring
    _ ≤ C_s := hcfl

/-- RK3 stability for 2nd-order periodic centered differences under
$|a| (\Delta t / \Delta x) \le \sqrt{3}$. -/
theorem periodicCenteredDiff2_rk3_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : |a| * (Δt / Δx) ≤ Real.sqrt 3)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly3 Δt (periodicCenteredDiff2 N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ :=
  periodicCenteredDiff2_rk_stability rkPoly3 hΔt hΔx hcfl
    leftSemiDisc_sqrt_three_subset_rkPoly3 u₀ m

/-- RK4 stability for 2nd-order periodic centered differences under
$|a| (\Delta t / \Delta x) \le 2.61$. -/
theorem periodicCenteredDiff2_rk4_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : |a| * (Δt / Δx) ≤ (2.61 : ℝ))
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly4 Δt (periodicCenteredDiff2 N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ :=
  periodicCenteredDiff2_rk_stability rkPoly4 hΔt hΔx hcfl
    leftSemiDisc_rk4_subset_rkPoly4 u₀ m

/-- Fourth-order 5-point periodic centered-difference operator (`\label{eq:5-point-stencil}`). -/
def periodicCenteredDiff4 (N : ℕ) [NeZero N] (Δx a : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((a / (12 * Δx) : ℝ) : ℂ) •
    (-periodicShiftPow N 2 + (8 : ℂ) • periodicShiftPow N 1 -
      (8 : ℂ) • periodicShiftPow N (-1) + periodicShiftPow N (-2))
theorem periodicCenteredDiff4_def (N : ℕ) [NeZero N] (Δx a : ℝ) :
    periodicCenteredDiff4 N Δx a =
      ((a / (12 * Δx) : ℝ) : ℂ) •
        (-periodicShiftPow N 2 + (8 : ℂ) • periodicShiftPow N 1 -
          (8 : ℂ) • periodicShiftPow N (-1) + periodicShiftPow N (-2)) := by rfl

theorem periodicCenteredDiff4_eq_periodicStencilOp (N : ℕ) [NeZero N] (Δx a : ℝ) :
    periodicCenteredDiff4 N Δx a =
      periodicStencilOp N Δx {2, 1, -1, -2}
        (fun α ↦ if α = 2 then -(a / 12 : ℂ) else if α = 1 then (8 * a / 12 : ℂ)
          else if α = -1 then -(8 * a / 12 : ℂ) else if α = -2 then (a / 12 : ℂ) else 0) := by
  rw [periodicCenteredDiff4_def, periodicStencilOp_def, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (-1 : ℤ) ≠ -2)]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  push_cast; ring

theorem periodicCenteredDiff4_symbol (Δx a ξ : ℝ) :
    periodicStencilSymbol Δx {2, 1, -1, -2}
        (fun α ↦ if α = 2 then -(a / 12 : ℂ) else if α = 1 then (8 * a / 12 : ℂ)
          else if α = -1 then -(8 * a / 12 : ℂ) else if α = -2 then (a / 12 : ℂ) else 0) ξ =
      Complex.I * ((a / (6 * Δx) * (8 * Real.sin ξ - Real.sin (2 * ξ)) : ℝ) : ℂ) := by
  rw [periodicStencilSymbol_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (-1 : ℤ) ≠ -2)]
  have hne : (1 : ℤ) ≠ 2 ∧ (-1 : ℤ) ≠ 2 ∧ (-1 : ℤ) ≠ 1 ∧
      (-2 : ℤ) ≠ 2 ∧ (-2 : ℤ) ≠ 1 ∧ (-2 : ℤ) ≠ -1 := by decide
  simp only [↓reduceIte, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
    Int.cast_ofNat, Int.cast_one, Int.cast_neg]
  rw [show Complex.I * 1 * (ξ : ℂ) = Complex.I * (ξ : ℂ) by ring,
    show Complex.I * -1 * (ξ : ℂ) = -(Complex.I * (ξ : ℂ)) by ring,
    show Complex.I * -(2 : ℂ) * (ξ : ℂ) = -(Complex.I * 2 * (ξ : ℂ)) by ring]
  push_cast; rw [← Complex.ofReal_sin,
    show Complex.sin (2 * (ξ : ℂ)) = (Real.sin (2 * ξ) : ℂ) by
      rw [show (2 : ℂ) * (ξ : ℂ) = ((2 * ξ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_sin]]
  have h1 := exp_I_mul_real_sub_exp_neg ξ
  have h2 : Complex.exp (Complex.I * 2 * (ξ : ℂ)) - Complex.exp (-(Complex.I * 2 * (ξ : ℂ))) =
      2 * Complex.I * (Real.sin (2 * ξ) : ℂ) := by
    rw [show Complex.I * 2 * (ξ : ℂ) = Complex.I * ((2 * ξ : ℝ) : ℂ) by push_cast; ring]
    exact exp_I_mul_real_sub_exp_neg (2 * ξ)
  linear_combination ((Δx : ℂ)⁻¹ * (8 * (a : ℂ) / 12)) * h1 -
    ((Δx : ℂ)⁻¹ * ((a : ℂ) / 12)) * h2

/-- Multi-stage Runge-Kutta stability for 4th-order 5-point periodic centered differences
(`\label{eq:5-point-stencil}`). -/
theorem periodicCenteredDiff4_rk_stability {N : ℕ} [NeZero N] {Δx Δt C_s a : ℝ} (P : ℝ[X])
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : (3 / 2 : ℝ) * |a| * (Δt / Δx) ≤ C_s)
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate P Δt (periodicCenteredDiff4 N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ := by
  rw [periodicCenteredDiff4_eq_periodicStencilOp]
  refine negative_periodicStencil_rk_stability P hΔt hsub
    (fun j ↦ by rw [periodicCenteredDiff4_symbol, re_I_mul_ofReal]) (fun j ↦ ?_) u₀ m
  rw [periodicCenteredDiff4_symbol, norm_ofReal_mul_I_mul_ofReal, abs_of_nonneg hΔt,
    abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hΔx]
  set θ : ℝ := 2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N
  have htrig : |8 * Real.sin θ - Real.sin (2 * θ)| ≤ 9 := by
    calc |8 * Real.sin θ - Real.sin (2 * θ)| ≤ |8 * Real.sin θ| + |Real.sin (2 * θ)| := abs_sub _ _
      _ ≤ 8 * 1 + 1 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (by norm_num))
            (Real.abs_sin_le_one (2 * θ))
      _ = 9 := by norm_num
  calc Δt * (|a| / (6 * Δx) * |8 * Real.sin θ - Real.sin (2 * θ)|)
      ≤ Δt * (|a| / (6 * Δx) * 9) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrig
          (div_nonneg (abs_nonneg a) (by positivity))) hΔt
    _ = (3 / 2 : ℝ) * |a| * (Δt / Δx) := by ring
    _ ≤ C_s := hcfl

/-- RK3 stability for 4th-order 5-point centered differences under
$\frac{3}{2} |a| (\Delta t / \Delta x) \le \sqrt{3}$. -/
theorem periodicCenteredDiff4_rk3_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : (3 / 2 : ℝ) * |a| * (Δt / Δx) ≤ Real.sqrt 3)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly3 Δt (periodicCenteredDiff4 N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ :=
  periodicCenteredDiff4_rk_stability rkPoly3 hΔt hΔx hcfl
    leftSemiDisc_sqrt_three_subset_rkPoly3 u₀ m

/-- RK4 stability for 4th-order 5-point centered differences under
$\frac{3}{2} |a| (\Delta t / \Delta x) \le 2.61$. -/
theorem periodicCenteredDiff4_rk4_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : (3 / 2 : ℝ) * |a| * (Δt / Δx) ≤ (2.61 : ℝ))
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly4 Δt (periodicCenteredDiff4 N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ :=
  periodicCenteredDiff4_rk_stability rkPoly4 hΔt hΔx hcfl
    leftSemiDisc_rk4_subset_rkPoly4 u₀ m

/-- Periodic finite-element mass matrix
$M_N = \frac{2}{3} \mathbb{I} + \frac{1}{6}(\mathbb{E}_N + \mathbb{E}_N^{-1})$. -/
def compactFEMMassMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  (2 / 3 : ℂ) • 1 + (1 / 6 : ℂ) • (periodicShiftPow N 1 + periodicShiftPow N (-1))
theorem compactFEMMassMatrix_def (N : ℕ) [NeZero N] :
    compactFEMMassMatrix N =
      (2 / 3 : ℂ) • 1 + (1 / 6 : ℂ) • (periodicShiftPow N 1 + periodicShiftPow N (-1)) := by rfl

private lemma compactFEMMassMatrix_eq_stencil (N : ℕ) [NeZero N] :
    compactFEMMassMatrix N =
      periodicStencilOp N 1 {1, 0, -1} (fun α ↦ if α = 0 then (2 / 3 : ℂ) else (1 / 6 : ℂ)) := by
  rw [compactFEMMassMatrix_def, periodicStencilOp_def,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
  simp only [↓reduceIte, (by decide : (1 : ℤ) ≠ 0), (by decide : (-1 : ℤ) ≠ 0),
    periodicShiftPow_zero, Complex.ofReal_one, inv_one, one_smul]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma compactFEMMass_symbol (ξ : ℝ) :
    periodicStencilSymbol 1 {1, 0, -1} (fun α ↦ if α = 0 then (2 / 3 : ℂ) else (1 / 6 : ℂ)) ξ =
      (((2 + Real.cos ξ) / 3 : ℝ) : ℂ) := by
  rw [periodicStencilSymbol_def, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
  simp only [↓reduceIte, (by decide : (1 : ℤ) ≠ 0), (by decide : (-1 : ℤ) ≠ 0),
    Complex.ofReal_one, inv_one, one_mul, Int.cast_one, Int.cast_zero, Int.cast_neg,
    mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have h1 := exp_I_mul_real_add_exp_neg ξ
  rw [show Complex.I * -1 * (ξ : ℂ) = -(Complex.I * (ξ : ℂ)) by ring]
  push_cast; rw [← Complex.ofReal_cos]; linear_combination (1 / 6 : ℂ) * h1

/-- Unitary DFT diagonalization of the periodic finite-element mass matrix $M_N$. -/
theorem dftMatrix_conjTranspose_mul_compactFEMMassMatrix_mul_dftMatrix (N : ℕ) [NeZero N] :
    (Matrix.dftMatrix N)ᴴ * compactFEMMassMatrix N * Matrix.dftMatrix N =
      Matrix.diagonal (fun r : Fin N ↦
        (((2 + Real.cos (2 * Real.pi * (r : ℝ) / N)) / 3 : ℝ) : ℂ)) := by
  rw [compactFEMMassMatrix_eq_stencil, dftMatrix_conjTranspose_mul_periodicStencilOp_mul_dftMatrix]
  refine congrArg Matrix.diagonal (funext fun r ↦ ?_)
  rw [compactFEMMass_symbol, show -2 * Real.pi * (r : ℝ) / N = -(2 * Real.pi * (r : ℝ) / N) by ring,
    Real.cos_neg]

private lemma compactFEMMass_eig_ne_zero (N : ℕ) (r : Fin N) :
    (((2 + Real.cos (2 * Real.pi * (r : ℝ) / N)) / 3 : ℝ) : ℂ) ≠ 0 := by
  rw [Ne, Complex.ofReal_eq_zero]; linarith [Real.neg_one_le_cos (2 * Real.pi * (r : ℝ) / N)]

/-- Invertibility of $M_N$ for all $N \ge 1$ (since $(2 + \cos \theta) / 3 \in [1/3, 1]$). -/
theorem isUnit_compactFEMMassMatrix (N : ℕ) [NeZero N] : IsUnit (compactFEMMassMatrix N) := by
  rw [eq_dftConj_of_diag _ _ (dftMatrix_conjTranspose_mul_compactFEMMassMatrix_mul_dftMatrix N)]
  exact (inv_dftConj _ (compactFEMMass_eig_ne_zero N)).1

/-- Fourth-order compact finite-element difference operator
$Q(\mathbb{E}_N) = M_N^{-1} Q_{\mathrm{cent}, 2}(\mathbb{E}_N)$. -/
def periodicCompactFEMDiff (N : ℕ) [NeZero N] (Δx a : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (compactFEMMassMatrix N)⁻¹ * periodicCenteredDiff2 N Δx a
theorem periodicCompactFEMDiff_def (N : ℕ) [NeZero N] (Δx a : ℝ) :
    periodicCompactFEMDiff N Δx a =
      (compactFEMMassMatrix N)⁻¹ * periodicCenteredDiff2 N Δx a := by rfl

private lemma periodicCompactFEMDiff_eq_dftConj (N : ℕ) [NeZero N] (Δx a : ℝ) :
    periodicCompactFEMDiff N Δx a =
      dftConj (fun r : Fin N ↦ Complex.I * ((a / Δx *
        (Real.sin (-2 * Real.pi * (r : ℝ) / N) /
          ((2 + Real.cos (-2 * Real.pi * (r : ℝ) / N)) / 3)) : ℝ) : ℂ)) := by
  have hM : compactFEMMassMatrix N =
      dftConj (fun r : Fin N ↦ (((2 + Real.cos (2 * Real.pi * (r : ℝ) / N)) / 3 : ℝ) : ℂ)) :=
    eq_dftConj_of_diag _ _ (dftMatrix_conjTranspose_mul_compactFEMMassMatrix_mul_dftMatrix N)
  have hMinv : (compactFEMMassMatrix N)⁻¹ =
      dftConj (fun r : Fin N ↦
        ((((2 + Real.cos (2 * Real.pi * (r : ℝ) / N)) / 3 : ℝ) : ℂ))⁻¹) := by
    rw [hM]; exact (inv_dftConj _ (compactFEMMass_eig_ne_zero N)).2
  have hC : periodicCenteredDiff2 N Δx a =
      dftConj (fun r : Fin N ↦ periodicStencilSymbol Δx {1, -1}
        (fun α ↦ if α = 1 then (a / 2 : ℂ) else if α = -1 then -(a / 2 : ℂ) else 0)
        (-2 * Real.pi * (r : ℝ) / N)) :=
    eq_dftConj_of_diag _ _ (by rw [periodicCenteredDiff2_eq_periodicStencilOp,
      dftMatrix_conjTranspose_mul_periodicStencilOp_mul_dftMatrix])
  rw [periodicCompactFEMDiff_def, hMinv, hC, dftConj_mul]
  refine congrArg dftConj (funext fun r ↦ ?_); dsimp only [Pi.mul_apply]
  rw [periodicCenteredDiff2_symbol,
    show 2 * Real.pi * (r : ℝ) / N = -(-2 * Real.pi * (r : ℝ) / N) by ring, Real.cos_neg]
  push_cast; ring

/-- Unitary DFT diagonalization of `periodicCompactFEMDiff`. -/
theorem dftMatrix_conjTranspose_mul_periodicCompactFEMDiff_mul_dftMatrix (N : ℕ) [NeZero N]
    (Δx a : ℝ) :
    (Matrix.dftMatrix N)ᴴ * periodicCompactFEMDiff N Δx a * Matrix.dftMatrix N =
      Matrix.diagonal (fun r : Fin N ↦ Complex.I * ((a / Δx *
        (Real.sin (-2 * Real.pi * (r : ℝ) / N) /
          ((2 + Real.cos (-2 * Real.pi * (r : ℝ) / N)) / 3)) : ℝ) : ℂ)) := by
  rw [periodicCompactFEMDiff_eq_dftConj, dftConj_diag]

/-- Exact DFT eigenvalue of `periodicCompactFEMDiff` at `-(((j : ℕ) + 1 : ℕ) : Fin N)`. -/
theorem dftCirculantEigenvalue_periodicCompactFEMDiff (N : ℕ) [NeZero N] (Δx a : ℝ) (j : Fin N) :
    ((Matrix.dftMatrix N)ᴴ * periodicCompactFEMDiff N Δx a * Matrix.dftMatrix N)
        (-(((j : ℕ) + 1 : ℕ) : Fin N)) (-(((j : ℕ) + 1 : ℕ) : Fin N)) =
      Complex.I * ((a / Δx *
        (Real.sin (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N) /
          ((2 + Real.cos (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N)) / 3)) : ℝ) : ℂ) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dftMatrix_conjTranspose_mul_periodicCompactFEMDiff_mul_dftMatrix, diagonal_apply_eq]
  change Complex.I * ((a / Δx *
    (Real.sin (-2 * Real.pi * (((finNegSuccEquiv N j : Fin N) : ℕ) : ℝ) / N) /
      ((2 + Real.cos (-2 * Real.pi * (((finNegSuccEquiv N j : Fin N) : ℕ) : ℝ) / N)) / 3)) : ℝ) :
    ℂ) = _
  rw [val_finNegSuccEquiv,
    show -2 * Real.pi * ((N : ℝ) - ((j : ℕ) + 1 : ℝ)) / N =
      2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N - 2 * Real.pi by field_simp [hNne]; ring,
    Real.sin_sub_two_pi, Real.cos_sub_two_pi]

/-- The 4th-order compact finite-element difference operator is star-normal. -/
theorem isStarNormal_periodicCompactFEMDiff (N : ℕ) [NeZero N] (Δx a : ℝ) :
    IsStarNormal (periodicCompactFEMDiff N Δx a) := by
  rw [periodicCompactFEMDiff_eq_dftConj]; exact isStarNormal_dftConj _

/-- The 4th-order compact finite-element difference operator is skew-Hermitian. -/
theorem conjTranspose_periodicCompactFEMDiff (N : ℕ) [NeZero N] (Δx a : ℝ) :
    (periodicCompactFEMDiff N Δx a)ᴴ = -periodicCompactFEMDiff N Δx a := by
  rw [periodicCompactFEMDiff_eq_dftConj]; dsimp only [dftConj]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_neg, ← Matrix.neg_mul]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq, Matrix.neg_apply, Pi.star_apply, RCLike.star_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  · simp [hij]

/-- Sharp trigonometric dispersion bound $|\sin \theta / ((2 + \cos \theta)/3)| \le \sqrt{3}$. -/
theorem abs_sin_div_compactFEM_le_sqrt_three (θ : ℝ) :
    |Real.sin θ / ((2 + Real.cos θ) / 3)| ≤ Real.sqrt 3 := by
  have hden_pos : 0 < (2 + Real.cos θ) / 3 := by linarith [Real.neg_one_le_cos θ]
  rw [abs_div, abs_of_pos hden_pos]; refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hden_pos)]
  have hsq : 3 * ((2 + Real.cos θ) / 3) ^ 2 - |Real.sin θ| ^ 2 =
      (2 * Real.cos θ + 1) ^ 2 / 3 := by rw [sq_abs, Real.sin_sq θ]; ring
  linarith [show 0 ≤ (2 * Real.cos θ + 1) ^ 2 / 3 by positivity]

/-- Multi-stage Runge-Kutta stability for `periodicCompactFEMDiff` (Example 5.5). -/
theorem periodicCompactFEMDiff_rk_stability {N : ℕ} [NeZero N] {Δx Δt C_s a : ℝ} (P : ℝ[X])
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : Real.sqrt 3 * |a| * (Δt / Δx) ≤ C_s)
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate P Δt (periodicCompactFEMDiff N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ := by
  rw [periodicCompactFEMDiff_eq_dftConj]
  refine rk_stability_of_imag_dftConj P hΔt hsub _ (fun r ↦ ?_) u₀ m
  rw [abs_mul, abs_div, abs_of_pos hΔx]
  calc Δt * (|a| / Δx * |Real.sin _ / ((2 + Real.cos _) / 3)|)
      ≤ Δt * (|a| / Δx * Real.sqrt 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (abs_sin_div_compactFEM_le_sqrt_three _) (div_nonneg (abs_nonneg a) hΔx.le)) hΔt
    _ = Real.sqrt 3 * |a| * (Δt / Δx) := by ring
    _ ≤ C_s := hcfl

/-- RK3 stability for `periodicCompactFEMDiff` under
$\sqrt{3} |a| (\Delta t / \Delta x) \le \sqrt{3}$. -/
theorem periodicCompactFEMDiff_rk3_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : Real.sqrt 3 * |a| * (Δt / Δx) ≤ Real.sqrt 3)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly3 Δt (periodicCompactFEMDiff N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ :=
  periodicCompactFEMDiff_rk_stability rkPoly3 hΔt hΔx hcfl
    leftSemiDisc_sqrt_three_subset_rkPoly3 u₀ m

/-- RK4 stability for `periodicCompactFEMDiff` under
$\sqrt{3} |a| (\Delta t / \Delta x) \le 2.61$. -/
theorem periodicCompactFEMDiff_rk4_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : Real.sqrt 3 * |a| * (Δt / Δx) ≤ (2.61 : ℝ))
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly4 Δt (periodicCompactFEMDiff N Δx a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ :=
  periodicCompactFEMDiff_rk_stability rkPoly4 hΔt hΔx hcfl
    leftSemiDisc_rk4_subset_rkPoly4 u₀ m

/-- Literal $a = 1$ form of Example 5.5 (lines 1109–1120) under
$\sqrt{3} (\Delta t / \Delta x) \le \mathcal{C}_s$. -/
theorem periodicCompactFEMDiff_one_rk_stability {N : ℕ} [NeZero N] {Δx Δt C_s : ℝ} (P : ℝ[X])
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : Real.sqrt 3 * (Δt / Δx) ≤ C_s)
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate P Δt (periodicCompactFEMDiff N Δx 1) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ :=
  periodicCompactFEMDiff_rk_stability P hΔt hΔx (by simpa using hcfl) hsub u₀ m

end ExampleCentered

/-! ### Example 5.6: Lax–Wendroff Differencing -/

section ExampleLaxWendroff

/-- Periodic Lax–Wendroff spatial difference operator (`\label{eq:LW-scheme}`, lines 1122–1125). -/
def periodicLaxWendroff (N : ℕ) [NeZero N] (Δx Δt a : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((a / (2 * Δx) : ℝ) : ℂ) • (periodicShiftPow N 1 - periodicShiftPow N (-1)) +
    ((Δt / Δx * a ^ 2 / (2 * Δx) : ℝ) : ℂ) •
      (periodicShiftPow N 1 - (2 : ℂ) • 1 + periodicShiftPow N (-1))
theorem periodicLaxWendroff_def (N : ℕ) [NeZero N] (Δx Δt a : ℝ) :
    periodicLaxWendroff N Δx Δt a =
      ((a / (2 * Δx) : ℝ) : ℂ) • (periodicShiftPow N 1 - periodicShiftPow N (-1)) +
        ((Δt / Δx * a ^ 2 / (2 * Δx) : ℝ) : ℂ) •
          (periodicShiftPow N 1 - (2 : ℂ) • 1 + periodicShiftPow N (-1)) := by rfl

theorem periodicLaxWendroff_eq_periodicStencilOp (N : ℕ) [NeZero N] (Δx Δt a : ℝ) :
    periodicLaxWendroff N Δx Δt a =
      periodicStencilOp N Δx {1, 0, -1}
        (fun α ↦ if α = 1 then ((a / 2 + Δt / Δx * a ^ 2 / 2 : ℝ) : ℂ)
          else if α = 0 then ((-(Δt / Δx * a ^ 2) : ℝ) : ℂ)
          else if α = -1 then ((-a / 2 + Δt / Δx * a ^ 2 / 2 : ℝ) : ℂ) else 0) := by
  rw [periodicLaxWendroff_def, periodicStencilOp_def,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
  simp only [↓reduceIte, (by decide : (0 : ℤ) ≠ 1), (by decide : (-1 : ℤ) ≠ 1),
    (by decide : (-1 : ℤ) ≠ 0), periodicShiftPow_zero]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

theorem periodicLaxWendroff_symbol (Δx Δt a ξ : ℝ) :
    periodicStencilSymbol Δx {1, 0, -1}
        (fun α ↦ if α = 1 then ((a / 2 + Δt / Δx * a ^ 2 / 2 : ℝ) : ℂ)
          else if α = 0 then ((-(Δt / Δx * a ^ 2) : ℝ) : ℂ)
          else if α = -1 then ((-a / 2 + Δt / Δx * a ^ 2 / 2 : ℝ) : ℂ) else 0) ξ =
      Complex.I * ((a / Δx * Real.sin ξ : ℝ) : ℂ) +
        (((Δt / Δx * a ^ 2 / Δx) * (Real.cos ξ - 1) : ℝ) : ℂ) := by
  rw [periodicStencilSymbol_def, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
  simp only [↓reduceIte, (by decide : (0 : ℤ) ≠ 1), (by decide : (-1 : ℤ) ≠ 1),
    (by decide : (-1 : ℤ) ≠ 0), Int.cast_one, Int.cast_zero, Int.cast_neg,
    mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have h1 := exp_I_mul_real_sub_exp_neg ξ
  have h2 := exp_I_mul_real_add_exp_neg ξ
  rw [show Complex.I * -1 * (ξ : ℂ) = -(Complex.I * (ξ : ℂ)) by ring]
  push_cast; rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
  linear_combination ((Δx : ℂ)⁻¹ * ((a : ℂ) / 2)) * h1 +
    ((Δx : ℂ)⁻¹ * ((Δt : ℂ) / (Δx : ℂ) * (a : ℂ) ^ 2 / 2)) * h2

theorem periodicLaxWendroff_symbol_re_nonpos {Δx Δt a : ℝ} (hΔt : 0 ≤ Δt) (ξ : ℝ) :
    (periodicStencilSymbol Δx {1, 0, -1}
        (fun α ↦ if α = 1 then ((a / 2 + Δt / Δx * a ^ 2 / 2 : ℝ) : ℂ)
          else if α = 0 then ((-(Δt / Δx * a ^ 2) : ℝ) : ℂ)
          else if α = -1 then ((-a / 2 + Δt / Δx * a ^ 2 / 2 : ℝ) : ℂ) else 0) ξ).re ≤ 0 := by
  rw [periodicLaxWendroff_symbol, Complex.add_re, re_I_mul_ofReal, Complex.ofReal_re, zero_add]
  have hc : 0 ≤ Δt / Δx * a ^ 2 / Δx := by
    rw [show Δt / Δx * a ^ 2 / Δx = Δt * (a / Δx) ^ 2 by ring]; exact mul_nonneg hΔt (sq_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos hc (by linarith [Real.cos_le_one ξ])

/-- Forward Euler stability of the periodic Lax–Wendroff scheme (`\label{eq:LW-scheme}`). -/
theorem periodicLaxWendroff_forwardEuler_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : |a| * (Δt / Δx) ≤ 1)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly1 Δt (periodicLaxWendroff N Δx Δt a) u₀ m‖ ≤ 2 * ‖u₀‖ := by
  rw [periodicLaxWendroff_eq_periodicStencilOp]
  refine coercive_periodicStencil_forwardEuler_stability (fun j ↦ ?_) u₀ m
  rw [periodicLaxWendroff_symbol]
  set θ : ℝ := 2 * Real.pi * ((j : ℕ) + 1 : ℝ) / N
  set ν : ℝ := a * (Δt / Δx)
  have hν_abs : |ν| ≤ 1 := by
    dsimp only [ν]; rw [abs_mul, abs_of_nonneg (div_nonneg hΔt hΔx.le)]; exact hcfl
  have hν_sq : ν ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg ν) hν_abs 2; rwa [sq_abs, one_pow] at h
  rw [show 1 + (Δt : ℂ) * (Complex.I * ((a / Δx * Real.sin θ : ℝ) : ℂ) +
      (((Δt / Δx * a ^ 2 / Δx) * (Real.cos θ - 1) : ℝ) : ℂ)) =
      ((1 + ν ^ 2 * (Real.cos θ - 1) : ℝ) : ℂ) + ((ν * Real.sin θ : ℝ) : ℂ) * Complex.I by
    have h1 : Δt * (Δt / Δx * a ^ 2 / Δx * (Real.cos θ - 1)) = ν ^ 2 * (Real.cos θ - 1) := by
      dsimp only [ν]; ring
    have h2 : Δt * (a / Δx * Real.sin θ) = ν * Real.sin θ := by dsimp only [ν]; ring
    rw [mul_add, ← add_assoc, ← mul_assoc, mul_comm (Δt : ℂ) Complex.I, mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, h2]; push_cast; ring]
  have hns : Complex.normSq (((1 + ν ^ 2 * (Real.cos θ - 1) : ℝ) : ℂ) +
      ((ν * Real.sin θ : ℝ) : ℂ) * Complex.I) ≤ 1 := by
    rw [Complex.normSq_add_mul_I]
    have hid : 1 - ((1 + ν ^ 2 * (Real.cos θ - 1)) ^ 2 + (ν * Real.sin θ) ^ 2) =
        ν ^ 2 * (1 - ν ^ 2) * (1 - Real.cos θ) ^ 2 +
          ν ^ 2 * (1 - (Real.sin θ ^ 2 + Real.cos θ ^ 2)) := by ring
    rw [Real.sin_sq_add_cos_sq] at hid
    linarith [show 0 ≤ ν ^ 2 * (1 - ν ^ 2) * (1 - Real.cos θ) ^ 2 by positivity]
  rw [Complex.normSq_eq_norm_sq] at hns
  nlinarith [norm_nonneg (((1 + ν ^ 2 * (Real.cos θ - 1) : ℝ) : ℂ) +
    ((ν * Real.sin θ : ℝ) : ℂ) * Complex.I)]

/-- **Counterexample to literal Example 5.6 for RK4** (lines 1148–1150). -/
theorem periodicLaxWendroff_rk4_literal_cfl_counterexample :
    let q : ℤ → ℂ := fun α ↦ if α = 1 then ((1 / 2 + (13 / 10 : ℝ) / 1 * 1 ^ 2 / 2 : ℝ) : ℂ)
      else if α = 0 then ((-((13 / 10 : ℝ) / 1 * 1 ^ 2) : ℝ) : ℂ)
      else if α = -1 then ((-1 / 2 + (13 / 10 : ℝ) / 1 * 1 ^ 2 / 2 : ℝ) : ℂ) else 0
    let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    2 * |(1 : ℝ)| * ((13 / 10 : ℝ) / 1) ≤ (2.61 : ℝ) ∧
      ((13 / 10 : ℝ) : ℂ) *
          periodicStencilSymbol 1 {1, 0, -1} q
            (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) =
        ((-169 / 50 : ℝ) : ℂ) ∧
      ((13 / 10 : ℝ) : ℂ) *
          periodicStencilSymbol 1 {1, 0, -1} q
            (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) ∉
        leftSemiDisc (2.61 : ℝ) ∧
      (1 + Real.sqrt 2) * ‖u₀‖ <
        ‖rkIterate rkPoly4 (13 / 10) (periodicLaxWendroff 2 1 (13 / 10) 1) u₀ 2‖ := by
  dsimp only; set u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hsym : ((13 / 10 : ℝ) : ℂ) *
      periodicStencilSymbol 1 {1, 0, -1}
        (fun α ↦ if α = 1 then ((1 / 2 + (13 / 10 : ℝ) / 1 * 1 ^ 2 / 2 : ℝ) : ℂ)
          else if α = 0 then ((-((13 / 10 : ℝ) / 1 * 1 ^ 2) : ℝ) : ℂ)
          else if α = -1 then ((-1 / 2 + (13 / 10 : ℝ) / 1 * 1 ^ 2 / 2 : ℝ) : ℂ) else 0)
        (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) = ((-169 / 50 : ℝ) : ℂ) := by
    rw [periodicLaxWendroff_symbol,
      show 2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2 = Real.pi by simp,
      Real.sin_pi, Real.cos_pi]; push_cast; ring
  have hnot : ((13 / 10 : ℝ) : ℂ) *
      periodicStencilSymbol 1 {1, 0, -1}
        (fun α ↦ if α = 1 then ((1 / 2 + (13 / 10 : ℝ) / 1 * 1 ^ 2 / 2 : ℝ) : ℂ)
          else if α = 0 then ((-((13 / 10 : ℝ) / 1 * 1 ^ 2) : ℝ) : ℂ)
          else if α = -1 then ((-1 / 2 + (13 / 10 : ℝ) / 1 * 1 ^ 2 / 2 : ℝ) : ℂ) else 0)
        (2 * Real.pi * (((0 : Fin 2) : ℕ) + 1 : ℝ) / 2) ∉ leftSemiDisc (2.61 : ℝ) := by
    rw [hsym, mem_leftSemiDisc_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have heig : periodicLaxWendroff 2 1 (13 / 10) 1 *ᵥ u₀.ofLp =
      ((-13 / 5 : ℝ) : ℂ) • u₀.ofLp := by
    have h1 : ((1 : ℤ) : Fin 2) = 1 := rfl
    have hm1 : ((-1 : ℤ) : Fin 2) = 1 := rfl
    have hm1' : -(1 : Fin 2) = 1 := rfl
    ext i; fin_cases i <;>
      simp [u₀, periodicLaxWendroff_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        periodicShiftPow_apply, h1, hm1, hm1'] <;> norm_num
  have hamp : (23 / 10 : ℝ) <
      ‖Polynomial.aeval (((13 / 10 : ℝ) * (-13 / 5 : ℝ) : ℝ) : ℂ) rkPoly4‖ := by
    rw [show Polynomial.aeval (((13 / 10 : ℝ) * (-13 / 5 : ℝ) : ℝ) : ℂ) rkPoly4 =
      ((350198921 / 150000000 : ℝ) : ℂ) by
        rw [aeval_rkPoly4]; simp only [Complex.real_smul]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hsq_gt : 1 + Real.sqrt 2 <
      ‖Polynomial.aeval (((13 / 10 : ℝ) * (-13 / 5 : ℝ) : ℝ) : ℂ) rkPoly4‖ ^ 2 := by
    have hpow := pow_lt_pow_left₀ hamp (by norm_num) (by decide : 2 ≠ 0)
    linarith [sqrt_two_lt_three_halves]
  refine ⟨by norm_num, hsym, hnot, ?_⟩
  rw [rkIterate_finTwo_eigvec rkPoly4 (13 / 10) (periodicLaxWendroff 2 1 (13 / 10) 1)
    (-13 / 5) u₀ heig 2]
  exact mul_lt_mul_of_pos_right hsq_gt finTwo_alt_norm_pos

private lemma laxWendroff_symbol_norm_le {Δx Δt a C_s ξ : ℝ} (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx)
    (hCs : 0 ≤ C_s) (h1 : 2 * |a| * (Δt / Δx) ≤ C_s) (h2 : 2 * (a * (Δt / Δx)) ^ 2 ≤ C_s) :
    ‖(Δt : ℂ) * periodicStencilSymbol Δx {1, 0, -1}
      (fun α ↦ if α = 1 then ((a / 2 + Δt / Δx * a ^ 2 / 2 : ℝ) : ℂ)
        else if α = 0 then ((-(Δt / Δx * a ^ 2) : ℝ) : ℂ)
        else if α = -1 then ((-a / 2 + Δt / Δx * a ^ 2 / 2 : ℝ) : ℂ) else 0) ξ‖ ≤ C_s := by
  rw [periodicLaxWendroff_symbol]
  set μ : ℝ := |a| * (Δt / Δx)
  set t : ℝ := 1 - Real.cos ξ
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith [Real.cos_le_one ξ]
  have ht2 : t ≤ 2 := by dsimp only [t]; linarith [Real.neg_one_le_cos ξ]
  have hμ_sq : μ ^ 2 = (a * (Δt / Δx)) ^ 2 := by dsimp only [μ]; rw [mul_pow, mul_pow, sq_abs]
  have h1' : 2 * μ ≤ C_s := by simpa [μ, mul_assoc] using h1
  have h2' : 2 * μ ^ 2 ≤ C_s := by rwa [hμ_sq]
  rw [show (Δt : ℂ) * (Complex.I * ((a / Δx * Real.sin ξ : ℝ) : ℂ) +
      (((Δt / Δx * a ^ 2 / Δx) * (Real.cos ξ - 1) : ℝ) : ℂ)) =
      (((Δt / Δx * a ^ 2 / Δx * Δt) * (Real.cos ξ - 1) : ℝ) : ℂ) +
        ((Δt * (a / Δx) * Real.sin ξ : ℝ) : ℂ) * Complex.I by
    rw [mul_add, ← mul_assoc, mul_comm (Δt : ℂ) Complex.I, mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]; push_cast; ring]
  have hns : Complex.normSq ((((Δt / Δx * a ^ 2 / Δx * Δt) * (Real.cos ξ - 1) : ℝ) : ℂ) +
      ((Δt * (a / Δx) * Real.sin ξ : ℝ) : ℂ) * Complex.I) ≤ C_s ^ 2 := by
    rw [Complex.normSq_add_mul_I,
      show ((Δt / Δx * a ^ 2 / Δx * Δt) * (Real.cos ξ - 1)) ^ 2 = μ ^ 4 * t ^ 2 by
        have hc : Δt / Δx * a ^ 2 / Δx * Δt = μ ^ 2 := by rw [hμ_sq]; ring
        rw [hc, show Real.cos ξ - 1 = -t by dsimp only [t]; ring]; ring,
      show (Δt * (a / Δx) * Real.sin ξ) ^ 2 = μ ^ 2 * (t * (2 - t)) by
        have hc : (Δt * (a / Δx)) ^ 2 = μ ^ 2 := by rw [hμ_sq]; ring
        have hsin : Real.sin ξ ^ 2 = t * (2 - t) := by
          have hp := Real.sin_sq_add_cos_sq ξ; dsimp only [t]; linear_combination hp
        calc (Δt * (a / Δx) * Real.sin ξ) ^ 2 = (Δt * (a / Δx)) ^ 2 * Real.sin ξ ^ 2 := by ring
          _ = μ ^ 2 * (t * (2 - t)) := by rw [hc, hsin]]
    rcases le_total (μ ^ 2) 1 with hle1 | hge1
    · have hpow4 : μ ^ 4 * t ^ 2 ≤ μ ^ 2 * t ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg μ]) (sq_nonneg t)
      exact (by nlinarith [sq_nonneg μ] : μ ^ 4 * t ^ 2 + μ ^ 2 * (t * (2 - t)) ≤ (2 * μ) ^ 2).trans
        (pow_le_pow_left₀ (by positivity) h1' 2)
    · have hpow2 : μ ^ 2 * (t * (2 - t)) ≤ μ ^ 4 * (t * (2 - t)) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg μ]) (mul_nonneg ht0 (by linarith))
      exact (by nlinarith [sq_nonneg μ] : μ ^ 4 * t ^ 2 + μ ^ 2 * (t * (2 - t)) ≤
        (2 * μ ^ 2) ^ 2).trans (pow_le_pow_left₀ (by positivity) h2' 2)
  rw [Complex.normSq_eq_norm_sq] at hns
  exact (Real.le_sqrt_of_sq_le hns).trans_eq (Real.sqrt_sq hCs)

/-- **Repaired Example 5.6 (RK3)**: 3-stage Runge-Kutta stability under
$2 |a| \frac{\Delta t}{\Delta x} \le \sqrt{3}$. -/
theorem periodicLaxWendroff_rk3_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : 2 * |a| * (Δt / Δx) ≤ Real.sqrt 3)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly3 Δt (periodicLaxWendroff N Δx Δt a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ := by
  have hμ0 : 0 ≤ |a| * (Δt / Δx) := mul_nonneg (abs_nonneg a) (div_nonneg hΔt hΔx.le)
  have hsq : (2 * |a| * (Δt / Δx)) ^ 2 ≤ 3 :=
    (pow_le_pow_left₀ (by positivity) hcfl 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hμ2 : 2 * (a * (Δt / Δx)) ^ 2 ≤ Real.sqrt 3 := by
    have h1 : (a * (Δt / Δx)) ^ 2 = (|a| * (Δt / Δx)) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    have h2 : 2 * (a * (Δt / Δx)) ^ 2 ≤ 3 / 2 := by rw [h1]; nlinarith
    exact h2.trans (by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num))
  rw [periodicLaxWendroff_eq_periodicStencilOp]
  exact negative_periodicStencil_rk_stability rkPoly3 hΔt leftSemiDisc_sqrt_three_subset_rkPoly3
    (fun j ↦ periodicLaxWendroff_symbol_re_nonpos hΔt _)
    (fun j ↦ laxWendroff_symbol_norm_le hΔt hΔx (Real.sqrt_nonneg 3) hcfl hμ2) u₀ m

/-- **Repaired Example 5.6 (general RK)**: Runge-Kutta stability under
$2 |a| \frac{\Delta t}{\Delta x} \le \mathcal{C}_s$ and
$2 \left(a \frac{\Delta t}{\Delta x}\right)^2 \le \mathcal{C}_s$. -/
theorem periodicLaxWendroff_rk_stability {N : ℕ} [NeZero N] {Δx Δt C_s a : ℝ} (P : ℝ[X])
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx)
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (hcfl1 : 2 * |a| * (Δt / Δx) ≤ C_s) (hcfl2 : 2 * (a * (Δt / Δx)) ^ 2 ≤ C_s)
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate P Δt (periodicLaxWendroff N Δx Δt a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ := by
  have hCs : 0 ≤ C_s := le_trans (by positivity) hcfl2
  rw [periodicLaxWendroff_eq_periodicStencilOp]
  exact negative_periodicStencil_rk_stability P hΔt hsub
    (fun j ↦ periodicLaxWendroff_symbol_re_nonpos hΔt _)
    (fun j ↦ laxWendroff_symbol_norm_le hΔt hΔx hCs hcfl1 hcfl2) u₀ m

/-- Repaired RK4 stability for the periodic Lax–Wendroff scheme under
$|a| \frac{\Delta t}{\Delta x} \le \sqrt{2.61 / 2}$. -/
theorem periodicLaxWendroff_rk4_stability {N : ℕ} [NeZero N] {Δx Δt a : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hcfl : |a| * (Δt / Δx) ≤ Real.sqrt (2.61 / 2))
    (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly4 Δt (periodicLaxWendroff N Δx Δt a) u₀ m‖ ≤ (1 + Real.sqrt 2) * ‖u₀‖ := by
  have hμ0 : 0 ≤ |a| * (Δt / Δx) := mul_nonneg (abs_nonneg a) (div_nonneg hΔt hΔx.le)
  have hsq : (|a| * (Δt / Δx)) ^ 2 ≤ 2.61 / 2 :=
    (pow_le_pow_left₀ hμ0 hcfl 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hcfl1 : 2 * |a| * (Δt / Δx) ≤ (2.61 : ℝ) := by
    have h2 : (2 * |a| * (Δt / Δx)) ^ 2 ≤ (2.61 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hcfl2 : 2 * (a * (Δt / Δx)) ^ 2 ≤ (2.61 : ℝ) := by
    rw [show (a * (Δt / Δx)) ^ 2 = (|a| * (Δt / Δx)) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]; linarith
  exact periodicLaxWendroff_rk_stability rkPoly4 hΔt hΔx leftSemiDisc_rk4_subset_rkPoly4
    hcfl1 hcfl2 u₀ m

end ExampleLaxWendroff

end Papers.arxiv_2312_15546
