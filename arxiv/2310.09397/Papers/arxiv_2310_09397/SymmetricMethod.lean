module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer L. Gordon, Manav Kant, Eric Ma,
   Leonard J. Schulman, Andrei Staicu, "Identifiability of Product of Experts Models",
   arXiv:2310.09397 (v1), https://arxiv.org/abs/2310.09397. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2310_09397.Model
public import Papers.arxiv_2310_09397.UniformPoly

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Symmetric-Polynomial Identifiability Method and Uniform-Prior Theorem 1
Formalizes local identifiability via IFT, rational-function elimination
(`prop:identifiability of symmetric polynomials`), and `thm:independentinfluence`.
-/

noncomputable section
public section
namespace Papers.arxiv_2310_09397

open scoped BigOperators Matrix
open Polynomial MeasureTheory

/-! ### Local identifiability and polynomial Jacobian criterion -/

/-- A map $f : X \to Y$ is locally identifiable at $x$ if it is injective near $x$. -/
def LocallyIdentifiableAt {X Y : Type*} [TopologicalSpace X] (f : X → Y) (x : X) : Prop :=
  ∃ U ∈ nhds x, Set.InjOn f U
/-- Unfolding characterization of `LocallyIdentifiableAt`. -/
@[simp] theorem locallyIdentifiableAt_iff {X Y : Type*} [TopologicalSpace X] (f : X → Y)
    (x : X) : LocallyIdentifiableAt f x ↔ ∃ U ∈ nhds x, Set.InjOn f U := by rfl

/-- Evaluation of a tuple of multivariate polynomials as $\mathbb{R}^\ell \to \mathbb{R}^m$. -/
def polyMapEval {ℓ m : ℕ} (P : Fin m → MvPolynomial (Fin ℓ) ℝ) (x : Fin ℓ → ℝ) : Fin m → ℝ :=
  fun i ↦ MvPolynomial.eval x (P i)
/-- Unapplied formula for `polyMapEval`. -/
theorem polyMapEval_def {ℓ m : ℕ} (P : Fin m → MvPolynomial (Fin ℓ) ℝ) :
    polyMapEval P = fun x i ↦ MvPolynomial.eval x (P i) := by rfl
/-- Coordinate evaluation of `polyMapEval`. -/
@[simp] theorem polyMapEval_apply {ℓ m : ℕ} (P : Fin m → MvPolynomial (Fin ℓ) ℝ) (x : Fin ℓ → ℝ)
    (i : Fin m) : polyMapEval P x i = MvPolynomial.eval x (P i) := by rfl

/-- Symbolic Jacobian matrix $(\partial P_i / \partial x_j)_{i, j}$. -/
def polyJacobianPoly {ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin ℓ) ℝ) :
    Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin ℓ) ℝ) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv j (P i)
/-- Entrywise formula for `polyJacobianPoly`. -/
@[simp] theorem polyJacobianPoly_apply {ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin ℓ) ℝ)
    (i j : Fin ℓ) : polyJacobianPoly P i j = MvPolynomial.pderiv j (P i) := by rfl

/-- Evaluated Jacobian matrix $(\frac{\partial P_i}{\partial x_j}(x))_{i, j}$. -/
def polyJacobianEval {ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin ℓ) ℝ) (x : Fin ℓ → ℝ) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun i j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (P i))
/-- Entrywise formula for `polyJacobianEval`. -/
@[simp] theorem polyJacobianEval_apply {ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin ℓ) ℝ)
    (x : Fin ℓ → ℝ) (i j : Fin ℓ) :
    polyJacobianEval P x i j = MvPolynomial.eval x (MvPolynomial.pderiv j (P i)) := by rfl

/-- Symbolic determinant polynomial $\det(\partial P_i / \partial x_j)$. -/
def polyJacobianDetPoly {ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin ℓ) ℝ) : MvPolynomial (Fin ℓ) ℝ :=
  Matrix.det (polyJacobianPoly P)
/-- Expansion of `polyJacobianDetPoly`. -/
theorem polyJacobianDetPoly_def {ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin ℓ) ℝ) :
    polyJacobianDetPoly P = Matrix.det (polyJacobianPoly P) := by rfl
/-- Evaluating `polyJacobianDetPoly` gives the determinant of `polyJacobianEval`. -/
theorem eval_polyJacobianDetPoly {ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin ℓ) ℝ) (x : Fin ℓ → ℝ) :
    MvPolynomial.eval x (polyJacobianDetPoly P) = Matrix.det (polyJacobianEval P x) := by
  rw [polyJacobianDetPoly_def, RingHom.map_det]; rfl

/-- Continuous linear map corresponding to the partial-derivative row vector of $P$ at $x$. -/
def mvPolyFDerivCLM {ℓ : ℕ} (P : MvPolynomial (Fin ℓ) ℝ) (x : Fin ℓ → ℝ) :
    (Fin ℓ → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin ℓ, MvPolynomial.eval x (MvPolynomial.pderiv j P) • ContinuousLinearMap.proj j
/-- Evaluation of `mvPolyFDerivCLM` on a tangent vector. -/
@[simp] theorem mvPolyFDerivCLM_apply {ℓ : ℕ} (P : MvPolynomial (Fin ℓ) ℝ) (x v : Fin ℓ → ℝ) :
    mvPolyFDerivCLM P x v = ∑ j : Fin ℓ, MvPolynomial.eval x (MvPolynomial.pderiv j P) * v j := by
  simp [mvPolyFDerivCLM]

/-- Every multivariate polynomial evaluation is $C^1$-smooth with derivative `mvPolyFDerivCLM`. -/
theorem mvPoly_contDiff_and_hasFDerivAt {ℓ : ℕ} (P : MvPolynomial (Fin ℓ) ℝ) :
    ContDiff ℝ 1 (fun x : Fin ℓ → ℝ ↦ MvPolynomial.eval x P) ∧ ∀ x : Fin ℓ → ℝ,
      HasFDerivAt (fun x : Fin ℓ → ℝ ↦ MvPolynomial.eval x P) (mvPolyFDerivCLM P x) x := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨by simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Fin ℓ → ℝ ↦ a)),
      fun x ↦ by simpa [show mvPolyFDerivCLM (MvPolynomial.C a) x = 0 from by ext; simp]
        using hasFDerivAt_const a x⟩
  | add P Q ihP ihQ => refine ⟨by simpa [map_add] using ihP.1.add ihQ.1, fun x ↦ by
      convert (ihP.2 x).add (ihQ.2 x) using 1 <;> [ext y; ext v] <;>
        simp [map_add, add_mul, Finset.sum_add_distrib]⟩
  | mul_X P k ihP =>
    let πk : (Fin ℓ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
    refine ⟨by simpa [map_mul, πk] using ihP.1.mul πk.contDiff, fun x ↦ ?_⟩
    convert (ihP.2 x).mul πk.hasFDerivAt using 1
    · ext y; simp [πk]
    · ext v; simp only [add_apply, smul_apply, πk, ContinuousLinearMap.proj_apply,
        mvPolyFDerivCLM_apply, smul_eq_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        map_add, map_mul, MvPolynomial.eval_X, Pi.single_apply, apply_ite (MvPolynomial.eval x),
        map_zero, mul_ite, mul_zero, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one, Finset.mul_sum]
      simp_rw [mul_left_comm (x k), mul_assoc]; ac_rfl

/-- Every polynomial map `polyMapEval P` is $C^1$-smooth. -/
theorem polyMapEval_contDiff {ℓ m : ℕ} (P : Fin m → MvPolynomial (Fin ℓ) ℝ) :
    ContDiff ℝ 1 (polyMapEval P) :=
  contDiff_pi.mpr fun i ↦ (mvPoly_contDiff_and_hasFDerivAt (P i)).1

/-- The Fréchet derivative of `polyMapEval P` at `x` is induced by `polyJacobianEval P x`. -/
theorem polyMapEval_hasFDerivAt {ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin ℓ) ℝ) (x : Fin ℓ → ℝ) :
    HasFDerivAt (polyMapEval P)
      (Matrix.mulVecLin (polyJacobianEval P x)).toContinuousLinearMap x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  rw [show (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ) i).comp
      (Matrix.mulVecLin (polyJacobianEval P x)).toContinuousLinearMap = mvPolyFDerivCLM (P i) x
    from by ext v; simp [Matrix.mulVec, dotProduct]]
  exact (mvPoly_contDiff_and_hasFDerivAt (P i)).2 x

/-- If `Matrix.det (polyJacobianEval P x) ≠ 0`, `polyMapEval P` is locally identifiable at `x`. -/
theorem locallyIdentifiableAt_polyMapEval_of_det_ne_zero {ℓ : ℕ}
    (P : Fin ℓ → MvPolynomial (Fin ℓ) ℝ) (x : Fin ℓ → ℝ)
    (hdet : Matrix.det (polyJacobianEval P x) ≠ 0) : LocallyIdentifiableAt (polyMapEval P) x := by
  set M := polyJacobianEval P x; have hu := isUnit_iff_ne_zero.mpr hdet
  let eL := (LinearEquiv.ofLinearMap M.mulVecLin M⁻¹.mulVecLin
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu])
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu])
    ).toContinuousLinearEquiv
  have hf' : HasFDerivAt (polyMapEval P) (eL : (Fin ℓ → ℝ) →L[ℝ] (Fin ℓ → ℝ)) x := by
    convert polyMapEval_hasFDerivAt P x; ext v; rfl
  have hcd := (polyMapEval_contDiff P).contDiffAt (x := x)
  let φ := hcd.toOpenPartialHomeomorph (polyMapEval P) hf' (by simp)
  exact ⟨φ.source, φ.open_source.mem_nhds
    (hcd.mem_toOpenPartialHomeomorph_source hf' (by simp)), fun _ ha _ hb ↦ φ.injOn ha hb⟩

/-- Nonsingular Jacobian at one point implies Lebesgue-a.e. local identifiability. -/
theorem ae_locallyIdentifiableAt_polyMapEval_of_exists_det_ne_zero {ℓ : ℕ}
    (P : Fin ℓ → MvPolynomial (Fin ℓ) ℝ) (hex : ∃ x₀, Matrix.det (polyJacobianEval P x₀) ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (Fin ℓ → ℝ)), LocallyIdentifiableAt (polyMapEval P) x := by
  obtain ⟨x₀, hx₀⟩ := hex
  filter_upwards [compl_mem_ae_iff.mpr (MvPolynomial.volume_setOfPred_eval_eq_zero
    (polyJacobianDetPoly P) fun h0 ↦ hx₀ (by rw [← eval_polyJacobianDetPoly]; simp [h0]))]
    with x hx using locallyIdentifiableAt_polyMapEval_of_det_ne_zero P x
      (by rwa [← eval_polyJacobianDetPoly])

/-! ### Vanishing/pole order `orderAt` on `RatFunc` -/

/-- Vanishing (or negative pole) order $M(g, a)$ of $g \in \mathrm{RatFunc}\,K$ at $a$. -/
def orderAt {K : Type*} [Field K] (g : RatFunc K) (a : K) : ℤ :=
  ((RatFunc.num g).rootMultiplicity a : ℤ) - ((RatFunc.denom g).rootMultiplicity a : ℤ)
/-- Unfolding formula for `orderAt`. -/
theorem orderAt_def {K : Type*} [Field K] (g : RatFunc K) (a : K) :
    orderAt g a = ((RatFunc.num g).rootMultiplicity a : ℤ) -
      ((RatFunc.denom g).rootMultiplicity a : ℤ) := by rfl

private lemma denom_eval_ne_zero_of_le_orderAt {K : Type*} [Field K] {g : RatFunc K} {a : K}
    (h : 0 ≤ orderAt g a) : (RatFunc.denom g).eval a ≠ 0 := fun hz ↦ by
  have hnp : 0 < (RatFunc.num g).rootMultiplicity a := by
    have := (rootMultiplicity_pos (RatFunc.denom_ne_zero g)).mpr hz; rw [orderAt_def] at h; omega
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom g
  have hdvd : X - C a ∣ (1 : K[X]) := huv ▸ dvd_add (dvd_mul_of_dvd_right (dvd_iff_isRoot.mpr
    ((rootMultiplicity_pos fun h0 ↦ by simp [h0] at hnp).mp hnp)) u)
    (dvd_mul_of_dvd_right (dvd_iff_isRoot.mpr hz) v)
  simpa using eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp : ((X - C a : K[X])).eval a = 0)

/-- Order of a polynomial embedded in `RatFunc K`. -/
@[simp] theorem orderAt_algebraMap {K : Type*} [Field K] (p : K[X]) (a : K) :
    orderAt (algebraMap K[X] (RatFunc K) p) a = (p.rootMultiplicity a : ℤ) := by
  rw [orderAt_def, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, ← Polynomial.C_1,
    rootMultiplicity_C]; simp
/-- Order of `1 : RatFunc K` is `0`. -/
@[simp] theorem orderAt_one {K : Type*} [Field K] (a : K) : orderAt (1 : RatFunc K) a = 0 := by
  rw [← map_one (algebraMap K[X] (RatFunc K)), orderAt_algebraMap]; simp

/-- Additivity of `orderAt` on nonzero rational function products. -/
theorem orderAt_mul {K : Type*} [Field K] {g h : RatFunc K} (hg : g ≠ 0) (hh : h ≠ 0) (a : K) :
    orderAt (g * h) a = orderAt g a + orderAt h a := by
  have hmul := RatFunc.num_denom_mul g h
  have hdn := mul_ne_zero (RatFunc.denom_ne_zero g) (RatFunc.denom_ne_zero h)
  have h1 := mul_ne_zero (RatFunc.num_ne_zero (mul_ne_zero hg hh)) hdn
  have hrm := congrArg (rootMultiplicity a) hmul
  rw [rootMultiplicity_mul h1, rootMultiplicity_mul hdn, rootMultiplicity_mul (hmul ▸ h1),
    rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hg) (RatFunc.num_ne_zero hh))] at hrm
  simp only [orderAt_def]; omega

/-- Order of the multiplicative inverse `g⁻¹`. -/
@[simp] theorem orderAt_inv {K : Type*} [Field K] (g : RatFunc K) (a : K) :
    orderAt g⁻¹ a = -orderAt g a := by
  by_cases hg : g = 0
  · subst hg; simp [orderAt_def]
  · have h := orderAt_mul (inv_ne_zero hg) hg a; rw [inv_mul_cancel₀ hg, orderAt_one] at h; omega

/-- Order of a quotient `g / h` for nonzero `g` and `h`. -/
theorem orderAt_div {K : Type*} [Field K] {g h : RatFunc K} (hg : g ≠ 0) (hh : h ≠ 0) (a : K) :
    orderAt (g / h) a = orderAt g a - orderAt h a := by
  rw [div_eq_mul_inv, orderAt_mul hg (inv_ne_zero hh), orderAt_inv, sub_eq_add_neg]

/-- Multiplicativity of `orderAt` under integer powers. -/
theorem orderAt_zpow {K : Type*} [Field K] (g : RatFunc K) (n : ℤ) (a : K) :
    orderAt (g ^ n) a = n * orderAt g a := by
  by_cases hg : g = 0
  · subst hg; have h0 : orderAt (0 : RatFunc K) a = 0 := by simp [orderAt_def]
    rcases eq_or_ne n 0 with rfl | hn <;> [simp [h0]; simp [zero_zpow _ hn, h0]]
  · have hpow (k : ℕ) : orderAt (g ^ k) a = (k : ℤ) * orderAt g a := by
      induction k with | zero => simp | succ k ih =>
        rw [pow_succ, orderAt_mul (pow_ne_zero k hg) hg, ih]; push_cast; ring
    cases n with | ofNat k => simpa using hpow k | negSucc k =>
      rw [zpow_negSucc, orderAt_inv, hpow (k + 1), Int.negSucc_eq]; push_cast; ring

/-- Additivity of `orderAt` over finite products of nonzero rational functions. -/
theorem orderAt_prod {K ι : Type*} [Field K] (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, f i ≠ 0) (a : K) :
    orderAt (∏ i ∈ s, f i) a = ∑ i ∈ s, orderAt (f i) a := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert x s hx ih =>
  have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
  rw [Finset.prod_insert hx, Finset.sum_insert hx, orderAt_mul (hf x (Finset.mem_insert_self x s))
    (Finset.prod_ne_zero_iff.mpr hs), ih hs]

/-- A rational function has nonnegative order at $a$ iff its denominator is nonzero at $a$. -/
theorem orderAt_nonneg_iff {K : Type*} [Field K] (g : RatFunc K) (a : K) :
    0 ≤ orderAt g a ↔ (RatFunc.denom g).eval a ≠ 0 :=
  ⟨denom_eval_ne_zero_of_le_orderAt,
    fun hne ↦ by rw [orderAt_def, rootMultiplicity_eq_zero hne]; omega⟩

/-- A nonzero rational function has order $0$ at $a$ iff neither num nor denom vanishes at $a$. -/
theorem orderAt_eq_zero_iff {K : Type*} [Field K] {g : RatFunc K} (hg : g ≠ 0) (a : K) :
    orderAt g a = 0 ↔ (RatFunc.num g).eval a ≠ 0 ∧ (RatFunc.denom g).eval a ≠ 0 :=
  ⟨fun h ↦ let hd := (orderAt_nonneg_iff g a).mp (by omega); ⟨fun hr ↦ by
      have := (rootMultiplicity_pos (RatFunc.num_ne_zero hg)).mpr hr
      rw [orderAt_def, rootMultiplicity_eq_zero hd] at h; omega, hd⟩, fun ⟨hn, hd⟩ ↦ by
    simp [orderAt_def, rootMultiplicity_eq_zero hn, rootMultiplicity_eq_zero hd]⟩

/-- A rational function has order $1$ at $a$ iff its num has a simple root and denom $\ne 0$. -/
theorem orderAt_eq_one_iff {K : Type*} [Field K] (g : RatFunc K) (a : K) :
    orderAt g a = 1 ↔ (RatFunc.num g).rootMultiplicity a = 1 ∧ (RatFunc.denom g).eval a ≠ 0 :=
  ⟨fun h ↦ let hd := (orderAt_nonneg_iff g a).mp (by omega)
    ⟨by rw [orderAt_def, rootMultiplicity_eq_zero hd] at h; omega, hd⟩,
    fun ⟨hn, hd⟩ ↦ by simp [orderAt_def, hn, rootMultiplicity_eq_zero hd]⟩

/-! ### Proposition `prop:identifiability of symmetric polynomials` -/

private lemma eval_aeval_mvX {ℓ : ℕ} (p : ℝ[X]) (y : Fin ℓ → ℝ) (j : Fin ℓ) :
    MvPolynomial.eval y (aeval (MvPolynomial.X j) p) = p.eval (y j) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq] | monomial => simp

/-- Multivariate polynomial tuple $q_i(y) = \prod_{j=1}^\ell \mathbf{p}_i(y_j)$. -/
def symmPolyProdMap {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) : Fin ℓ → MvPolynomial (Fin ℓ) ℝ :=
  fun i ↦ ∏ j : Fin ℓ, aeval (MvPolynomial.X j) (P i)
/-- Coordinate formula for `symmPolyProdMap`. -/
@[simp] theorem symmPolyProdMap_apply {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (i : Fin ℓ) :
    symmPolyProdMap P i = ∏ j : Fin ℓ, aeval (MvPolynomial.X j) (P i) := by rfl
/-- Evaluating `symmPolyProdMap P` at $y$ gives $\prod_{j=1}^\ell P_i(y_j)$. -/
theorem eval_symmPolyProdMap {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (y : Fin ℓ → ℝ) (i : Fin ℓ) :
    polyMapEval (symmPolyProdMap P) y i = ∏ j : Fin ℓ, (P i).eval (y j) := by
  rw [polyMapEval_apply, symmPolyProdMap_apply, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ eval_aeval_mvX (P i) y j

private def elimExpRow {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (η : Fin ℓ → ℝ) (i : ℕ) : Fin ℓ → ℤ :=
  if hi : i < ℓ then fun k ↦ (if k = ⟨i, hi⟩ then 1 else 0) +
    ∑ j ∈ (Finset.univ.filter (fun j : Fin ℓ ↦ j < ⟨i, hi⟩)).attach,
      -(((P ⟨i, hi⟩).rootMultiplicity (η j.1) : ℤ)) * elimExpRow P η j.1.1 k else 0
termination_by i
decreasing_by exact (Finset.mem_filter.mp j.2).2

/-- Integer exponent matrix $E_{i, j}$ expressing $r_i$ as $\prod_j \mathbf{p}_j^{E_{i, j}}$. -/
def elimExpMatrix {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (η : Fin ℓ → ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℤ :=
  Matrix.of fun i k ↦ elimExpRow P η i.1 k

private lemma elimExpMatrix_eq {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (η : Fin ℓ → ℝ) (i k : Fin ℓ) :
    elimExpMatrix P η i k = (if k = i then 1 else 0) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j < i),
        -(((P i).rootMultiplicity (η j) : ℤ)) * elimExpMatrix P η j k := by
  rw [elimExpMatrix, Matrix.of_apply, elimExpRow, dite_eq_left_of_eq_true (eq_true i.2)]
  simp only [Fin.eta, Matrix.of_apply]; congr 1
  exact Finset.sum_attach _ fun j ↦ -(((P i).rootMultiplicity (η j) : ℤ)) * elimExpRow P η j.1 k

/-- Eliminated rational functions $r_i = \prod_k \mathbf{p}_k^{E_{i, k}}$. -/
def elimRatFunc {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (η : Fin ℓ → ℝ) (i : Fin ℓ) : RatFunc ℝ :=
  ∏ k : Fin ℓ, (algebraMap ℝ[X] (RatFunc ℝ) (P k)) ^ (elimExpMatrix P η i k)
/-- Explicit exponent-matrix product formula for `elimRatFunc`. -/
theorem elimRatFunc_eq_prod_zpow {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (η : Fin ℓ → ℝ) (i : Fin ℓ) :
    elimRatFunc P η i =
      ∏ k : Fin ℓ, (algebraMap ℝ[X] (RatFunc ℝ) (P k)) ^ (elimExpMatrix P η i k) := by rfl

/-- Each eliminated rational function is nonzero when every `P m` is nonzero. -/
theorem elimRatFunc_ne_zero {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (η : Fin ℓ → ℝ)
    (hP : ∀ m : Fin ℓ, P m ≠ 0) (i : Fin ℓ) : elimRatFunc P η i ≠ 0 := by
  rw [elimRatFunc_eq_prod_zpow]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (hP k))

/-- Recursive equation $r_i = \mathbf{p}_i \prod_{j < i} r_j^{-M(\mathbf{p}_i, \eta_j)}$. -/
theorem elimRatFunc_eq {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (η : Fin ℓ → ℝ)
    (hP : ∀ m : Fin ℓ, P m ≠ 0) (i : Fin ℓ) :
    elimRatFunc P η i = algebraMap ℝ[X] (RatFunc ℝ) (P i) *
      ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j < i),
        (elimRatFunc P η j) ^ (-(((P i).rootMultiplicity (η j) : ℤ))) := by
  let a (k : Fin ℓ) := algebraMap ℝ[X] (RatFunc ℝ) (P k)
  have ha (k : Fin ℓ) : a k ≠ 0 := RatFunc.algebraMap_ne_zero (hP k)
  let S := Finset.univ.filter (fun j : Fin ℓ ↦ j < i)
  have hprod : (∏ j ∈ S, (elimRatFunc P η j) ^ (-(((P i).rootMultiplicity (η j) : ℤ)))) =
      ∏ k : Fin ℓ, (a k) ^ (∑ j ∈ S, -(((P i).rootMultiplicity (η j) : ℤ)) *
        elimExpMatrix P η j k) := by
    simp_rw [elimRatFunc_eq_prod_zpow, ← Finset.prod_zpow, ← zpow_mul,
      mul_comm (elimExpMatrix P η _ _)]; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun k _ ↦
      Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (isUnit_iff_ne_zero.mpr (ha k)) _
  have hfront : a i = ∏ k : Fin ℓ, (a k) ^ (if k = i then (1 : ℤ) else 0) :=
    ((Finset.prod_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)).trans (by simp)).symm
  rw [elimRatFunc_eq_prod_zpow, hprod, show algebraMap ℝ[X] (RatFunc ℝ) (P i) = a i from rfl,
    hfront, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [← zpow_add₀ (ha k), ← elimExpMatrix_eq]

/-- Eliminated rational functions satisfy $M(r_i, \eta_m) = \delta_{i m}$. -/
theorem orderAt_elimRatFunc {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (η : Fin ℓ → ℝ)
    (hmult : ∀ m : Fin ℓ, (P m).rootMultiplicity (η m) = 1)
    (hne : ∀ i m : Fin ℓ, i < m → (P i).eval (η m) ≠ 0) (i m : Fin ℓ) :
    orderAt (elimRatFunc P η i) (η m) = if i = m then 1 else 0 := by
  have hP : ∀ k : Fin ℓ, P k ≠ 0 := fun k h0 ↦ by have := hmult k; simp [h0] at this
  rcases i with ⟨n, hn⟩; induction n using Nat.strong_induction_on with | ind n ih =>
  have hne0 (j) : (elimRatFunc P η j) ^ (-(((P ⟨n, hn⟩).rootMultiplicity (η j) : ℤ))) ≠ 0 :=
    zpow_ne_zero _ (elimRatFunc_ne_zero P η hP j)
  rw [elimRatFunc_eq P η hP, orderAt_mul (RatFunc.algebraMap_ne_zero (hP ⟨n, hn⟩))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne0 j), orderAt_algebraMap,
    orderAt_prod _ _ (fun j _ ↦ hne0 j), Finset.sum_congr rfl fun j hj ↦ by
      rw [orderAt_zpow, ih j.1 (Finset.mem_filter.mp hj).2 j.2]]
  rcases lt_trichotomy m ⟨n, hn⟩ with hm_lt | rfl | hm_gt
  · rw [Finset.sum_eq_single m (fun j _ hjm ↦ by simp [hjm]) fun h ↦
      absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_lt⟩) h]; simp [ne_of_gt hm_lt]
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [ne_of_lt (Finset.mem_filter.mp hj).2]]
    simp [hmult ⟨n, hn⟩]
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [ne_of_lt (lt_trans (Finset.mem_filter.mp hj).2
      hm_gt)]]; simp [rootMultiplicity_eq_zero (hne ⟨n, hn⟩ m hm_gt), ne_of_lt hm_gt]

private lemma zpow_toNat_div {K : Type*} [Field K] {x : K} (z : ℤ) :
    x ^ z = x ^ z.toNat / x ^ (-z).toNat := by
  cases z with | ofNat _ => simp | negSucc n =>
    rw [zpow_negSucc, Int.toNat_negSucc, pow_zero, one_div,
      show -Int.negSucc n = (n + 1 : ℕ) from by omega, Int.toNat_natCast]

private lemma elimRatFunc_eval_eq_prod_zpow {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (η : Fin ℓ → ℝ)
    (hP : ∀ k : Fin ℓ, P k ≠ 0) {t : ℝ} (ht : ∀ k : Fin ℓ, (P k).eval t ≠ 0) (i : Fin ℓ) :
    (elimRatFunc P η i).num.eval t / (elimRatFunc P η i).denom.eval t =
      ∏ k : Fin ℓ, ((P k).eval t) ^ (elimExpMatrix P η i k) := by
  let numP := ∏ k : Fin ℓ, (P k) ^ (elimExpMatrix P η i k).toNat
  let denP := ∏ k : Fin ℓ, (P k) ^ (-elimExpMatrix P η i k).toNat
  have hdenP0 : denP ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hP k)
  have hdenPt : denP.eval t ≠ 0 := by
    simpa [denP, eval_prod] using Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (ht k)
  have hr_eq : elimRatFunc P η i =
      algebraMap ℝ[X] (RatFunc ℝ) numP / algebraMap ℝ[X] (RatFunc ℝ) denP := by
    simp_rw [elimRatFunc_eq_prod_zpow, zpow_toNat_div, ← map_pow, Finset.prod_div_distrib,
      ← map_prod]; rfl
  have hrden_ne : (elimRatFunc P η i).denom.eval t ≠ 0 := fun h0 ↦ hdenPt
    (eval_eq_zero_of_dvd_of_eval_eq_zero ((RatFunc.denom_dvd hdenP0).mpr ⟨numP, hr_eq⟩) h0)
  rw [show ∏ k : Fin ℓ, ((P k).eval t) ^ (elimExpMatrix P η i k) = numP.eval t / denP.eval t by
      simp [numP, denP, eval_prod, ← Finset.prod_div_distrib, ← zpow_toNat_div],
    div_eq_div_iff hrden_ne hdenPt]
  simpa [eval_mul, mul_comm] using
    congrArg (eval t) ((RatFunc.num_mul_eq_mul_denom_iff hdenP0).mpr hr_eq)

private lemma isOpen_forall_poly_ne_zero {ℓ : ℕ} (q : Fin ℓ → ℝ[X]) :
    IsOpen {y : Fin ℓ → ℝ | ∀ i j : Fin ℓ, (q i).eval (y j) ≠ 0} := by
  simpa [Set.ofPred_forall] using isOpen_iInter_of_finite fun (i : Fin ℓ) ↦
    isOpen_iInter_of_finite fun (j : Fin ℓ) ↦
      isOpen_ne.preimage ((q i).continuous.comp (continuous_apply j))

private lemma symmPoly_elim_nhd {ℓ : ℕ} (P : Fin ℓ → ℝ[X]) (η : Fin ℓ → ℝ)
    (hmult : ∀ m : Fin ℓ, (P m).rootMultiplicity (η m) = 1)
    (hne : ∀ i m : Fin ℓ, i < m → (P i).eval (η m) ≠ 0) :
    let r := elimRatFunc P η; let g (i : Fin ℓ) (t : ℝ) := (r i).num.eval t / (r i).denom.eval t
    let g' (i : Fin ℓ) (t : ℝ) := ((r i).num.derivative.eval t * (r i).denom.eval t -
      (r i).num.eval t * (r i).denom.derivative.eval t) / ((r i).denom.eval t) ^ 2
    let s (y : Fin ℓ → ℝ) (i : Fin ℓ) := ∏ j : Fin ℓ, g i (y j)
    let Js (y : Fin ℓ → ℝ) :=
      Matrix.of fun i j ↦ (∏ k ∈ Finset.univ.erase j, g i (y k)) * g' i (y j)
    ∃ V ∈ nhds η, ∀ y ∈ V, HasFDerivAt s (Matrix.mulVecLin (Js y)).toContinuousLinearMap y ∧
      Matrix.det (Js y) ≠ 0 := by
  intro r g g' s Js
  have hP : ∀ k : Fin ℓ, P k ≠ 0 := fun k h0 ↦ by have := hmult k; simp [h0] at this
  have hord := orderAt_elimRatFunc P η hmult hne
  have hr_diag (i : Fin ℓ) : (r i).num.eval (η i) = 0 ∧
      (r i).num.derivative.eval (η i) ≠ 0 ∧ (r i).denom.eval (η i) ≠ 0 := by
    have h1 := (orderAt_eq_one_iff (r i) (η i)).mp (by simpa using hord i i)
    obtain ⟨q, hq, hnd⟩ := (r i).num.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
      (fun h0 ↦ by simp [h0] at h1) (η i); rw [h1.1, pow_one] at hq
    exact ⟨by simp [hq], fun hd ↦ hnd (dvd_iff_isRoot.mpr
      (by simpa [hq, derivative_mul] using hd)), h1.2⟩
  have hr_off (i j : Fin ℓ) (hij : i ≠ j) :=
    (orderAt_eq_zero_iff (elimRatFunc_ne_zero P η hP i) (η j)).mp (by simp [hord i j, hij])
  let U : Set (Fin ℓ → ℝ) := {y | ∀ i j : Fin ℓ, (r i).denom.eval (y j) ≠ 0}
  let π (j : Fin ℓ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ) j
  have hs_fd : ∀ y ∈ U, HasFDerivAt s (Matrix.mulVecLin (Js y)).toContinuousLinearMap y :=
    fun y hy ↦ hasFDerivAt_pi'' fun i ↦ by
      rw [show (π i).comp (Matrix.mulVecLin (Js y)).toContinuousLinearMap = ∑ j : Fin ℓ,
          (∏ k ∈ Finset.univ.erase j, g i (y k)) • (g' i (y j) • π j)
        from by ext v; simp [π, Js, Matrix.mulVec, dotProduct, mul_assoc]]
      exact HasFDerivAt.finsetProd (u := Finset.univ) fun j _ ↦ by
        simpa [Function.comp_def, π] using (((r i).num.hasDerivAt (y j)).div
          ((r i).denom.hasDerivAt (y j)) (hy i j)).comp_hasFDerivAt y (π j).hasFDerivAt
  have hJs_cont : ContinuousOn (fun y ↦ Matrix.det (Js y)) U := by
    have hc (p : ℝ[X]) (k : Fin ℓ) : ContinuousOn (fun y : Fin ℓ → ℝ ↦ p.eval (y k)) U :=
      (p.continuous.comp (continuous_apply k)).continuousOn
    simp only [Matrix.det_apply']
    exact continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul (continuousOn_finsetProd _
      fun i _ ↦ (continuousOn_finsetProd _ fun k _ ↦ (hc _ k).div (hc _ k) fun y hy ↦
        hy (σ i) k).mul ((((hc _ i).mul (hc _ i)).sub ((hc _ i).mul (hc _ i))).div
          ((hc _ i).pow 2) fun y hy ↦ pow_ne_zero 2 (hy (σ i) i)))
  have hJs_η_det : Matrix.det (Js η) ≠ 0 := by
    have hdiag : Js η = Matrix.diagonal fun i ↦
        (∏ k ∈ Finset.univ.erase i, g i (η k)) * g' i (η i) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Js]
      · have h0 : ∏ k ∈ Finset.univ.erase j, g i (η k) = 0 := Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (by simp [g, (hr_diag i).1])
        simp [Js, hij, h0]
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero (Finset.prod_ne_zero_iff.mpr
      fun k hk ↦ div_ne_zero (hr_off i k (Finset.mem_erase.mp hk).1.symm).1 (hr_off i k
        (Finset.mem_erase.mp hk).1.symm).2) (div_ne_zero (by simp [(hr_diag i).1,
          (hr_diag i).2.1, (hr_diag i).2.2]) (pow_ne_zero 2 (hr_diag i).2.2))
  have hU_mem : U ∈ nhds η := (isOpen_forall_poly_ne_zero fun i ↦ (r i).denom).mem_nhds
    fun i j ↦ by by_cases hij : i = j <;> [exact hij ▸ (hr_diag i).2.2; exact (hr_off i j hij).2]
  exact ⟨U ∩ {y | Matrix.det (Js y) ≠ 0}, Filter.inter_mem hU_mem ((hJs_cont.continuousAt
    hU_mem).eventually_ne hJs_η_det), fun y hy ↦ ⟨hs_fd y hy.1, hy.2⟩⟩

/-- Proposition `prop:identifiability of symmetric polynomials`: if each `P m` has a simple root
`η m` not shared by earlier `P i` ($i < m$), `symmPolyProdMap P` is Lebesgue-a.e. locally
identifiable and has nonsingular Jacobian at some point. -/
theorem prop_identifiability_of_symmetric_polynomials {ℓ : ℕ} (P : Fin ℓ → ℝ[X])
    (η : Fin ℓ → ℝ) (hmult : ∀ m : Fin ℓ, (P m).rootMultiplicity (η m) = 1)
    (hne : ∀ i m : Fin ℓ, i < m → (P i).eval (η m) ≠ 0) :
    (∃ y₀ : Fin ℓ → ℝ, Matrix.det (polyJacobianEval (symmPolyProdMap P) y₀) ≠ 0) ∧
      ∀ᵐ y ∂(volume : Measure (Fin ℓ → ℝ)),
        LocallyIdentifiableAt (polyMapEval (symmPolyProdMap P)) y := by
  have hP : ∀ k : Fin ℓ, P k ≠ 0 := fun k h0 ↦ by have := hmult k; simp [h0] at this
  obtain ⟨V, hV_nhds, hV_spec⟩ := symmPoly_elim_nhd P η hmult hne
  let T : MvPolynomial (Fin ℓ) ℝ := ∏ k : Fin ℓ, symmPolyProdMap P k
  have hT_ne : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ Finset.prod_ne_zero_iff.mpr
    fun j _ h0 ↦ let ⟨t, ht⟩ := Infinite.exists_notMem_finset (P k).roots.toFinset
      ht (Multiset.mem_toFinset.mpr ((mem_roots (hP k)).mpr
        (by simpa [eval_aeval_mvX] using congrArg (MvPolynomial.eval (fun _ ↦ t)) h0)))
  have hW_ae : volume {y : Fin ℓ → ℝ | ∀ k j : Fin ℓ, (P k).eval (y j) ≠ 0}ᶜ = 0 := by
    convert MvPolynomial.volume_setOfPred_eval_eq_zero T hT_ne using 2
    ext y; simp [T, map_prod, eval_aeval_mvX, Finset.prod_eq_zero_iff]
  obtain ⟨y₀, hy₀V, hy₀W⟩ : ∃ y ∈ V, ∀ k j : Fin ℓ, (P k).eval (y j) ≠ 0 := by
    by_contra! hsub; exact (Measure.measure_pos_of_mem_nhds volume hV_nhds).ne' (le_antisymm
      ((measure_mono fun y hy ↦ by simpa using hsub y hy).trans hW_ae.le) bot_le)
  let Ψ (z : Fin ℓ → ℝ) (i : Fin ℓ) : ℝ := ∏ k : Fin ℓ, (z k) ^ (elimExpMatrix P η i k)
  let Q := polyMapEval (symmPolyProdMap P)
  have hs_eq : ∀ y ∈ {y : Fin ℓ → ℝ | ∀ k j : Fin ℓ, (P k).eval (y j) ≠ 0},
      (fun y i ↦ ∏ j : Fin ℓ, (elimRatFunc P η i).num.eval (y j) /
        (elimRatFunc P η i).denom.eval (y j)) y = Ψ (Q y) := fun y hy ↦ funext fun i ↦ by
    simp_rw [elimRatFunc_eval_eq_prod_zpow P η hP (fun k ↦ hy k _) i]; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [Finset.prod_zpow]; dsimp [Ψ, Q]; rw [eval_symmPolyProdMap]
  have hΨ_diff : DifferentiableAt ℝ Ψ (Q y₀) := differentiableAt_pi.mpr fun i ↦
    (HasFDerivAt.finsetProd (u := Finset.univ) fun k _ ↦ ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin ℓ ↦ ℝ) k).differentiableAt.zpow (Or.inl (by
        dsimp [Q]; rw [eval_symmPolyProdMap]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
          hy₀W k j))).hasFDerivAt).differentiableAt
  have hs_comp := (hΨ_diff.hasFDerivAt.comp y₀
    (polyMapEval_hasFDerivAt (symmPolyProdMap P) y₀)).congr_of_eventuallyEq
      (Filter.Eventually.mono ((isOpen_forall_poly_ne_zero P).mem_nhds hy₀W) hs_eq)
  obtain ⟨hs_fd, hdet_s⟩ := hV_spec y₀ hy₀V
  have hdetQ : Matrix.det (polyJacobianEval (symmPolyProdMap P) y₀) ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := DFunLike.congr_fun (hs_fd.unique hs_comp) v
    simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
      Matrix.mulVecLin_apply, hv_zero, map_zero] at h1
    rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_s),
      ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero] at hv_ne; exact hv_ne rfl
  exact ⟨⟨y₀, hdetQ⟩, ae_locallyIdentifiableAt_polyMapEval_of_exists_det_ne_zero _ ⟨y₀, hdetQ⟩⟩

/-! ### Uniform-prior Theorem 1: counterexamples and both sharp repairs -/

/-- Under $\alpha_{j,0} + \alpha_{j,1} = \gamma$, `uniformMoment α t` equals
$\prod_{j=1}^\ell \mathbf{p}_t(\gamma; \alpha_{j,0}\alpha_{j,1})$. -/
theorem uniformMoment_eq_prod_unifPoly {ℓ : ℕ} {α : Fin ℓ → Bool → ℝ} {γ : ℝ}
    (hγ : ∀ j : Fin ℓ, α j false + α j true = γ) (t : ℕ) :
    uniformMoment α t = ∏ j : Fin ℓ, (unifPoly γ t).eval (α j false * α j true) := by
  rw [uniformMoment_def]; exact Finset.prod_congr rfl fun j _ ↦ by rw [prop_recur, hγ j]

private lemma not_locallyIdentifiableAt_of_contDiff_fin_lt {m n : ℕ} (hnm : n < m)
    {g : (Fin m → ℝ) → (Fin n → ℝ)} (hg : ContDiff ℝ 1 g) (a : Fin m → ℝ) :
    ¬ LocallyIdentifiableAt g a := by
  rintro ⟨U, hU, hinj⟩; classical
  let B := interior U; let Df (x : Fin m → ℝ) := (fderiv ℝ g x).toLinearMap
  let rk (x : Fin m → ℝ) := Module.finrank ℝ (LinearMap.range (Df x))
  have hrk_le (x) : rk x ≤ n := (LinearMap.range (Df x)).finrank_le.trans_eq (by simp)
  let Sr := (Finset.range (n + 1)).filter fun k ↦ ∃ x ∈ B, rk x = k
  have hSr {x} (hx : x ∈ B) : rk x ∈ Sr :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le x)), x, hx, rfl⟩
  obtain ⟨_, x₀, hx₀B, hrx₀⟩ := Finset.mem_filter.mp
    (Finset.max'_mem Sr ⟨rk a, hSr (mem_interior_iff_mem_nhds.mpr hU)⟩)
  let L₀ := fderiv ℝ g x₀; let W := LinearMap.range (Df x₀); obtain ⟨W', hW⟩ := W.exists_isCompl
  have hWc : IsCompl (LinearMap.range W.subtype) W' := by simpa using hW
  let PW := LinearMap.linearProjOfIsCompl W' W.subtype Subtype.val_injective hWc
  have hPWl := LinearMap.linearProjOfIsCompl_apply_left W' W.subtype Subtype.val_injective hWc
  obtain ⟨R₀, hR₀⟩ :=
    (Df x₀).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  let R : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := (R₀.comp PW).toContinuousLinearMap
  let PS := R.comp L₀; let Q := ContinuousLinearMap.id ℝ (Fin m → ℝ) - PS
  let PSₗ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := PS
  have hL₀R₀ (w : ↥W) : L₀ (R₀ w) = w.1 := congrArg Subtype.val (DFunLike.congr_fun hR₀ w)
  have hPS_R : PS.comp R = R := ContinuousLinearMap.ext fun y ↦ by
    change R₀ (PW (L₀ (R₀ (PW y)))) = R₀ (PW y); rw [hL₀R₀]; exact congrArg R₀ (hPWl (PW y))
  have hPS_Q : PS.comp Q = 0 := ContinuousLinearMap.ext fun v ↦ by
    change R (L₀ (v - R (L₀ v))) = 0; rw [map_sub, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hPS_R (L₀ v)).symm
  have hr_PS : rk x₀ ≤ Module.finrank ℝ (LinearMap.range PSₗ) := by
    have hLPS : (Df x₀).comp PSₗ = Df x₀ := LinearMap.ext fun v ↦ by
      change L₀ (R₀ (PW (W.subtype ⟨L₀ v, LinearMap.mem_range_self _ v⟩))) = L₀ v
      rw [hPWl, hL₀R₀]
    have hle := Submodule.finrank_map_le (Df x₀) (LinearMap.range PSₗ)
    rwa [← LinearMap.range_comp, hLPS] at hle
  have hK_pos : 0 < Module.finrank ℝ (LinearMap.ker (Df x₀)) := by
    have := LinearMap.finrank_range_add_finrank_ker (Df x₀); have := hrk_le x₀
    rw [Module.finrank_fin_fun] at *; dsimp [rk] at *; omega
  obtain ⟨⟨k₀, hk₀⟩, hk₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hK_pos
  let Φ (x : Fin m → ℝ) := R (g x) + Q x
  let idE : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.refl ℝ (Fin m → ℝ)
  have hΦ_cd : ContDiff ℝ 1 Φ := (R.contDiff.comp hg).add Q.contDiff
  have hΦ_fd : HasFDerivAt Φ idE x₀ := by
    rw [show idE = PS + Q from (add_sub_cancel PS _).symm]
    exact (R.hasFDerivAt.comp x₀ (hg.differentiable (by simp) x₀).hasFDerivAt).add Q.hasFDerivAt
  let φ := hΦ_cd.contDiffAt.toOpenPartialHomeomorph Φ hΦ_fd (by simp)
  have hinv := hΦ_cd.contDiffAt.to_localInverse hΦ_fd (by simp)
  obtain ⟨ψ', ⟨u_inv, hu_inv, hψ'_fd⟩, _⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hinv
  let yline (t : ℝ) := Φ x₀ + t • k₀; let γ (t : ℝ) := φ.symm (yline t)
  have hyline_da (t : ℝ) : HasDerivAt yline k₀ t := by
    simpa [yline] using ((hasDerivAt_id t).smul_const k₀).const_add (Φ x₀)
  have hγ0 : γ 0 = x₀ := by
    dsimp [γ, yline]; rw [zero_smul, add_zero]
    exact hΦ_cd.contDiffAt.localInverse_apply_image hΦ_fd (by simp)
  have hyc : ContinuousAt yline 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hnear : ∀ᶠ t : ℝ in nhds 0, yline t ∈ φ.target ∩ u_inv ∧ γ t ∈ B := by
    have h0 : yline 0 = Φ x₀ := by simp [yline]
    exact (hyc.eventually_mem (Filter.inter_mem (h0 ▸ φ.open_target.mem_nhds
      (hΦ_cd.contDiffAt.image_mem_toOpenPartialHomeomorph_target hΦ_fd (by simp)))
      (h0 ▸ hu_inv))).and ((hinv.continuousAt.comp_of_eq hyc h0).eventually_mem
      (by change B ∈ nhds (γ 0); rw [hγ0]; exact isOpen_interior.mem_nhds hx₀B))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hderiv0 (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : deriv (fun s ↦ g (γ s)) t = 0 := by
    obtain ⟨⟨hyt, hyu⟩, hyB⟩ := hball (by simpa [Real.dist_eq, abs_lt] using ht)
    have hΦ_ψ : (fderiv ℝ Φ (γ t)).comp (ψ' (yline t)) = ContinuousLinearMap.id ℝ (Fin m → ℝ) :=
      ((hΦ_cd.differentiable (by simp) (γ t)).hasFDerivAt.comp (yline t) (hψ'_fd _ hyu)).unique
        ((hasFDerivAt_id (yline t)).congr_of_eventuallyEq
          (Filter.Eventually.mono (φ.open_target.mem_nhds hyt) fun _ hz ↦ φ.right_inv hz))
    have hPS_comp : PS.comp (fderiv ℝ Φ (γ t)) = R.comp (fderiv ℝ g (γ t)) := by
      rw [show fderiv ℝ Φ (γ t) = R.comp (fderiv ℝ g (γ t)) + Q from ((R.hasFDerivAt.comp (γ t)
        (hg.differentiable (by simp) (γ t)).hasFDerivAt).add Q.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, hPS_R, hPS_Q, add_zero]
    let Rg : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := R.comp (fderiv ℝ g (γ t))
    have hker_eq : LinearMap.ker (Df (γ t)) = LinearMap.ker Rg := by
      have hrng : LinearMap.range Rg = LinearMap.range PSₗ := by
        change LinearMap.range (R.comp (fderiv ℝ g (γ t)) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = _
        rw [← hPS_comp]; exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
          fun v ↦ ⟨ψ' (yline t) v, DFunLike.congr_fun hΦ_ψ v⟩)
      have := LinearMap.finrank_range_add_finrank_ker (Df (γ t))
      have := LinearMap.finrank_range_add_finrank_ker Rg
      have hle := (hrx₀.symm ▸ Finset.le_max' Sr _ (hSr hyB)).trans hr_PS
      dsimp [rk] at hle; rw [← hrng] at hle
      exact Submodule.eq_of_le_of_finrank_le (LinearMap.ker_le_ker_comp _ _) (by omega)
    have hgk : fderiv ℝ g (γ t) (ψ' (yline t) k₀) = 0 :=
      show ψ' (yline t) k₀ ∈ LinearMap.ker (Df (γ t)) from hker_eq ▸ by
        have h1 := congrArg PS (DFunLike.congr_fun hΦ_ψ k₀)
        have hPS_k₀ : PS k₀ = 0 := by change R (L₀ k₀) = 0; rw [show L₀ k₀ = 0 from hk₀, map_zero]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hPS_k₀] at h1
        rwa [← ContinuousLinearMap.comp_apply, hPS_comp] at h1
    simpa [Function.comp_def, hgk] using
      ((hg.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
        ((hψ'_fd _ hyu).comp_hasDerivAt t (hyline_da t))).deriv
  have hconst_g : g (γ (ε / 2)) = g x₀ := by
    simpa [Function.comp_def, hγ0] using isOpen_Ioo.is_const_of_deriv_eq_zero
      (convex_Ioo (-ε) ε).isPreconnected (fun s hs ↦ ((hg.differentiable (by simp) (γ s)).comp s
        ((hψ'_fd _ (hball (by simpa [Real.dist_eq, abs_lt] using hs)).1.2).comp_hasDerivAt s
          (hyline_da s)).differentiableAt).differentiableWithinAt)
      hderiv0 ⟨by linarith, by linarith⟩ ⟨neg_lt_zero.mpr hε, hε⟩
  have hmid := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  have hΦ_eq := congrArg φ (hinj (interior_subset hmid.2) (interior_subset hx₀B) hconst_g)
  rw [show γ (ε / 2) = φ.symm (yline (ε / 2)) from rfl, φ.right_inv hmid.1.1] at hΦ_eq
  exact hk₀_ne (Subtype.ext ((smul_eq_zero.mp (add_eq_left.mp hΦ_eq)).resolve_left
    (half_pos hε).ne'))

/-- Fixed-$\gamma$ moment map $a \mapsto (\boldsymbol{\mu}_1, \dots, \boldsymbol{\mu}_\ell)$. -/
def fixedGammaMomentPoly {ℓ : ℕ} (γ : ℝ) : Fin ℓ → MvPolynomial (Fin ℓ) ℝ :=
  symmPolyProdMap fun i : Fin ℓ ↦ unifPoly γ (i.1 + 1)
/-- Coordinate evaluation of `fixedGammaMomentPoly`. -/
theorem eval_fixedGammaMomentPoly {ℓ : ℕ} (γ : ℝ) (a : Fin ℓ → ℝ) (i : Fin ℓ) :
    polyMapEval (fixedGammaMomentPoly γ) a i = ∏ j : Fin ℓ, (unifPoly γ (i.1 + 1)).eval (a j) :=
  eval_symmPolyProdMap _ a i

/-- Theorem 1 fixed-$\gamma$ counterexample: for $\ell \ge 1$ and fixed $\gamma$,
$a \mapsto (\boldsymbol{\mu}_1(a), \dots, \boldsymbol{\mu}_\ell(a))$ has constant first coordinate
$(\gamma/2)^\ell$, identically zero Jacobian determinant, and is nowhere locally identifiable. -/
theorem thm_independentinfluence_fixed_gamma_counterexample {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (γ : ℝ) :
    (∀ a : Fin ℓ → ℝ, polyMapEval (fixedGammaMomentPoly γ) a ⟨0, hℓ⟩ = (γ / 2) ^ ℓ) ∧
      (∀ a : Fin ℓ → ℝ, Matrix.det (polyJacobianEval (fixedGammaMomentPoly γ) a) = 0) ∧
      (∀ a : Fin ℓ → ℝ, ¬ LocallyIdentifiableAt (polyMapEval (fixedGammaMomentPoly γ)) a) := by
  have hc0 (a : Fin ℓ → ℝ) : polyMapEval (fixedGammaMomentPoly γ) a ⟨0, hℓ⟩ = (γ / 2) ^ ℓ := by
    rw [eval_fixedGammaMomentPoly]; simp [unifPoly_one, div_pow]
  have hp0 : fixedGammaMomentPoly γ ⟨0, hℓ⟩ = MvPolynomial.C ((γ / 2) ^ ℓ) := by
    rw [fixedGammaMomentPoly, symmPolyProdMap_apply]
    simp only [zero_add, unifPoly_one, aeval_C, ← MvPolynomial.C_eq_algebraMap,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow]
  refine ⟨hc0, fun a ↦ Matrix.det_eq_zero_of_row_eq_zero ⟨0, hℓ⟩ fun j ↦ by
    simp [polyJacobianEval_apply, hp0], fun a ⟨U, hU, hinj⟩ ↦ ?_⟩
  refine not_locallyIdentifiableAt_of_contDiff_fin_lt (by omega : ℓ - 1 < ℓ) (contDiff_pi.mpr
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ)
      ⟨i.1 + 1, by omega⟩).contDiff.comp (polyMapEval_contDiff (fixedGammaMomentPoly γ)))
    a ⟨U, hU, fun x hx y hy hxy ↦ hinj hx hy (funext fun ⟨k, hk⟩ ↦ ?_)⟩
  rcases k with _ | k; exacts [(hc0 x).trans (hc0 y).symm, congrFun hxy ⟨k, by omega⟩]

/-- Unquotiented $\ell = 1$ counterexample: for $0 < c < 1$, distinct valid parameters
$\alpha(t) = (c - t, c + t)$ ($|t| \le \min(c, 1 - c) > 0$) all yield $\boldsymbol{\mu}_1 = c$. -/
theorem thm_independentinfluence_unquotiented_ell_one_counterexample {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    let α : ℝ → Fin 1 → Bool → ℝ := fun t _ b ↦ if b then c + t else c - t
    0 < min c (1 - c) ∧ (∀ t : ℝ, uniformMoment (α t) 1 = c) ∧
      (∀ t : ℝ, |t| ≤ min c (1 - c) → ∀ j b, α t j b ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t₁ t₂ : ℝ, t₁ ≠ t₂ → α t₁ ≠ α t₂) := by
  intro α; refine ⟨lt_min hc0 (sub_pos.mpr hc1), fun t ↦ by rw [uniformMoment_def]; simp [α],
    fun t ht _ b ↦ ?_, fun t₁ t₂ hne heq ↦ ?_⟩
  · have := abs_le.mp ht; have := min_le_left c (1 - c); have := min_le_right c (1 - c)
    cases b <;> simp [α] <;> constructor <;> linarith
  · have := congrFun (congrFun heq 0) true; simp [α] at this; exact hne (by linarith)

/-- Shifted fixed-$\gamma$ polynomial map
$a \mapsto (\boldsymbol{\mu}_2(a), \dots, \boldsymbol{\mu}_{\ell+1}(a))$. -/
def fixedGammaShiftedMomentPoly {ℓ : ℕ} (γ : ℝ) : Fin ℓ → MvPolynomial (Fin ℓ) ℝ :=
  symmPolyProdMap fun i : Fin ℓ ↦ unifPoly γ (i.1 + 2)
/-- Coordinate evaluation of `fixedGammaShiftedMomentPoly`. -/
theorem eval_fixedGammaShiftedMomentPoly {ℓ : ℕ} (γ : ℝ) (a : Fin ℓ → ℝ) (i : Fin ℓ) :
    polyMapEval (fixedGammaShiftedMomentPoly γ) a i =
      ∏ j : Fin ℓ, (unifPoly γ (i.1 + 2)).eval (a j) := eval_symmPolyProdMap _ a i

private lemma unifRoot_zero_strictAnti {γ : ℝ} (hγ : 0 < γ) {i m : ℕ} (hi : 2 ≤ i) (him : i < m) :
    unifRoot hγ m (by omega) ⟨0, by omega⟩ < unifRoot hγ i hi ⟨0, by omega⟩ := by
  induction m with | zero => omega | succ m ih =>
  have hs := ((interlacesUnifRoots_iff _ _ _).mp (unifRoot_interlaces hγ (m + 1) (by omega))).1
    (by omega) (by omega)
  rcases Nat.lt_succ_iff_lt_or_eq.mp him with h | rfl <;> [exact hs.trans (ih h); exact hs]

/-- For $\gamma > 0$, `fixedGammaShiftedMomentPoly γ` has nonsingular Jacobian at some point. -/
theorem exists_det_ne_zero_fixedGammaShiftedMomentPoly {ℓ : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    ∃ a₀ : Fin ℓ → ℝ, Matrix.det (polyJacobianEval (fixedGammaShiftedMomentPoly γ) a₀) ≠ 0 := by
  refine (prop_identifiability_of_symmetric_polynomials (fun i : Fin ℓ ↦ unifPoly γ (i.1 + 2))
    (fun i : Fin ℓ ↦ unifRoot hγ (i.1 + 2) (by omega) ⟨0, by omega⟩)
    (fun m ↦ unifRoot_rootMultiplicity hγ (m.1 + 2) (by omega) ⟨0, by omega⟩)
    fun i m him h0 ↦ ?_).1
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ((unifPoly_roots hγ (i.1 + 2)
    (by omega)) ▸ (mem_roots (unifPoly_ne_zero hγ (i.1 + 2))).mpr h0))
  have hle := (unifRoot_strictMono hγ (i.1 + 2) (by omega)).monotone
    (show (⟨0, by omega⟩ : Fin ((i.1 + 2) / 2)) ≤ k from Nat.zero_le k.1)
  have := unifRoot_zero_strictAnti hγ (by omega : 2 ≤ i.1 + 2) (by omega : i.1 + 2 < m.1 + 2)
  rw [hk] at hle; linarith

/-- Sharp fixed-$\gamma$ Theorem 1: for $\gamma > 0$,
$a \mapsto (\boldsymbol{\mu}_2(a), \dots, \boldsymbol{\mu}_{\ell+1}(a))$ is Lebesgue-a.e.
locally identifiable. -/
theorem thm_independentinfluence_fixed_gamma_shifted {ℓ : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ a ∂(volume : Measure (Fin ℓ → ℝ)),
      LocallyIdentifiableAt (polyMapEval (fixedGammaShiftedMomentPoly γ)) a :=
  ae_locallyIdentifiableAt_polyMapEval_of_exists_det_ne_zero _
    (exists_det_ne_zero_fixedGammaShiftedMomentPoly hγ)

/-- Bivariate three-term recurrence polynomial representing $\mathbf{p}_m(\gamma; a)$. -/
def unifRecMvPoly {ℓ : ℕ} (G A : MvPolynomial (Fin (ℓ + 1)) ℝ) :
    ℕ → MvPolynomial (Fin (ℓ + 1)) ℝ
  | 0 => 1 | 1 => MvPolynomial.C (1 / 2 : ℝ) * G
  | m + 2 => G * unifRecMvPoly G A (m + 1) - A * unifRecMvPoly G A m

/-- Evaluating `unifRecMvPoly (X 0) (X (Fin.succ j)) m` at $(\gamma, a_1, \dots, a_\ell)$
gives $\mathbf{p}_m(\gamma; a_j)$. -/
theorem eval_unifRecMvPoly {ℓ : ℕ} (x : Fin (ℓ + 1) → ℝ) (j : Fin ℓ) (m : ℕ) :
    MvPolynomial.eval x (unifRecMvPoly (MvPolynomial.X 0) (MvPolynomial.X (Fin.succ j)) m) =
      (unifPoly (x 0) m).eval (x (Fin.succ j)) := by
  induction m using Nat.strong_induction_on with | ind m ih =>
  rcases m with _ | _ | m
  · simp [unifRecMvPoly]
  · simp [unifRecMvPoly]; ring
  · rw [unifRecMvPoly, unifPoly_succ_succ]; simp [ih (m + 1) (by omega), ih m (by omega)]

/-- Free-scale moment map
$(\gamma, a_1, \dots, a_\ell) \mapsto (\boldsymbol{\mu}_1, \dots, \boldsymbol{\mu}_{\ell+1})$. -/
def freeScaleMomentPoly (ℓ : ℕ) : Fin (ℓ + 1) → MvPolynomial (Fin (ℓ + 1)) ℝ :=
  fun i ↦ ∏ j : Fin ℓ, unifRecMvPoly (MvPolynomial.X 0) (MvPolynomial.X (Fin.succ j)) (i.1 + 1)
/-- Evaluating `freeScaleMomentPoly ℓ` computes the product of $\mathbf{p}_{i+1}(\gamma; a_j)$. -/
theorem eval_freeScaleMomentPoly {ℓ : ℕ} (x : Fin (ℓ + 1) → ℝ) (i : Fin (ℓ + 1)) :
    polyMapEval (freeScaleMomentPoly ℓ) x i =
      ∏ j : Fin ℓ, (unifPoly (x 0) (i.1 + 1)).eval (x (Fin.succ j)) := by
  rw [polyMapEval_apply, freeScaleMomentPoly, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ eval_unifRecMvPoly x j (i.1 + 1)

/-- Sharp free-scale Theorem 1: for $\ell \ge 1$, the map
$(\gamma, a_1, \dots, a_\ell) \mapsto (\boldsymbol{\mu}_1, \dots, \boldsymbol{\mu}_{\ell+1})$
is Lebesgue-a.e. locally identifiable. -/
theorem thm_independentinfluence_free_scale {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ᵐ x ∂(volume : Measure (Fin (ℓ + 1) → ℝ)),
      LocallyIdentifiableAt (polyMapEval (freeScaleMomentPoly ℓ)) x := by
  obtain ⟨y₀, hy₀⟩ := exists_det_ne_zero_fixedGammaShiftedMomentPoly (ℓ := ℓ) one_pos
  let x₀ : Fin (ℓ + 1) → ℝ := Fin.cons 1 y₀
  let φ : MvPolynomial (Fin (ℓ + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin ℓ) ℝ :=
    MvPolynomial.aeval (Fin.cons (MvPolynomial.C 1) MvPolynomial.X)
  have hφ_rec (j : Fin ℓ) (m : ℕ) :
      φ (unifRecMvPoly (MvPolynomial.X 0) (MvPolynomial.X (Fin.succ j)) m) =
        aeval (MvPolynomial.X j) (unifPoly 1 m) := by
    induction m using Nat.strong_induction_on with | ind m ih =>
    rcases m with _ | _ | m
    · simp [unifRecMvPoly]
    · simp [unifRecMvPoly, φ]
    · rw [unifRecMvPoly, unifPoly_succ_succ, map_sub, map_mul, map_mul,
        ih (m + 1) (by omega), ih m (by omega)]; simp [φ]
  have hφ_eval (Q : MvPolynomial (Fin (ℓ + 1)) ℝ) :
      MvPolynomial.eval y₀ (φ Q) = MvPolynomial.eval x₀ Q := by
    induction Q using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ hP hQ => simp [map_add, hP, hQ]
    | mul_X _ k hP =>
      simp only [map_mul, hP, MvPolynomial.eval_X]
      exact Fin.cases (by simp [φ, x₀]) (fun _ ↦ by simp [φ, x₀]) k
  have hsub : (polyJacobianEval (freeScaleMomentPoly ℓ) x₀).submatrix Fin.succ Fin.succ =
      polyJacobianEval (fixedGammaShiftedMomentPoly 1) y₀ := by
    ext i j
    have hpd : MvPolynomial.pderiv j (φ (freeScaleMomentPoly ℓ (Fin.succ i))) =
        φ (MvPolynomial.pderiv (Fin.succ j) (freeScaleMomentPoly ℓ (Fin.succ i))) := by
      rw [MvPolynomial.pderiv_aeval, Fin.sum_univ_succ]; simp [φ, MvPolynomial.pderiv_X,
        Pi.single_apply]
    have hq : φ (freeScaleMomentPoly ℓ (Fin.succ i)) = fixedGammaShiftedMomentPoly 1 i := by
      rw [freeScaleMomentPoly, map_prod, fixedGammaShiftedMomentPoly, symmPolyProdMap_apply]
      exact Finset.prod_congr rfl fun k _ ↦ by simpa using hφ_rec k (i.1 + 2)
    rw [Matrix.submatrix_apply, polyJacobianEval_apply, polyJacobianEval_apply, ← hφ_eval,
      ← hpd, hq]
  have hpoly0 : freeScaleMomentPoly ℓ 0 = MvPolynomial.C ((1 / 2 : ℝ) ^ ℓ) *
      (MvPolynomial.X 0) ^ ℓ := by simp [freeScaleMomentPoly, unifRecMvPoly, mul_pow, ← map_pow]
  have hrow0 (j : Fin ℓ) : MvPolynomial.eval x₀
      (MvPolynomial.pderiv (Fin.succ j) (freeScaleMomentPoly ℓ 0)) = 0 := by
    simp [hpoly0, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j).symm]
  have h00 : MvPolynomial.eval x₀ (MvPolynomial.pderiv 0 (freeScaleMomentPoly ℓ 0)) ≠ 0 := by
    rw [hpoly0, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
    simp only [map_mul, MvPolynomial.eval_C, map_natCast, map_pow, MvPolynomial.eval_X, x₀,
      Fin.cons_zero, one_pow, mul_one]
    exact mul_ne_zero (pow_ne_zero ℓ (by norm_num)) (Nat.cast_ne_zero.mpr (by omega))
  have hdet_ne : Matrix.det (polyJacobianEval (freeScaleMomentPoly ℓ) x₀) ≠ 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [polyJacobianEval_apply, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
      Fin.val_succ, hrow0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    change MvPolynomial.eval x₀ (MvPolynomial.pderiv 0 (freeScaleMomentPoly ℓ 0)) *
      Matrix.det ((polyJacobianEval (freeScaleMomentPoly ℓ) x₀).submatrix Fin.succ Fin.succ) ≠ 0
    rw [hsub]; exact mul_ne_zero h00 hy₀
  exact ae_locallyIdentifiableAt_polyMapEval_of_exists_det_ne_zero _ ⟨x₀, hdet_ne⟩

end Papers.arxiv_2310_09397
