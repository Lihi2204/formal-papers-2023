module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Tzounas, Gabriela Hug, "Unified
   Numerical Stability and Accuracy Analysis of the Partitioned-Solution Approach",
   arXiv:2304.05955, https://arxiv.org/abs/2304.05955. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# DAE Matrix Pencils and Classical Stability Preliminaries

This module formalizes the foundational definitions and structural pencil results from
Sections II-C and IV-A (`sec:preliminaries`, `sec:dae:sssa`) of Tzounas and Hug,
*Unified Numerical Stability and Accuracy Analysis of the Partitioned-Solution Approach*
(`arXiv:2304.05955`).

## Main declarations

- `trapezoidalGrowth`, `trapezoidalStep_eq_growth`, and `norm_trapezoidalGrowth_lt_one_iff`:
  the trapezoidal method growth function $\mathcal{R}(z) = (1 + z/2)/(1 - z/2)$ and its classical
  A-stability equivalence $\|\mathcal{R}(\lambda h)\| < 1 \iff \mathrm{Re}(\lambda) < 0$
  for $h > 0$.
- `IsDAEEquilibrium`, `daeMassMatrix`, `daeJacobianMatrix`, `sparseDAEPencil`,
  `schurStateMatrix`, `denseDAEPencil`, `reciprocalDAEPencil`, and `stiffnessRatio`:
  semi-explicit DAE equilibrium, sparse pencil $P(s) = s E - A$, dense Schur-complement pencil
  $P_{\mathrm{dense}}(s) = s I - A_s$, reciprocal pencil $E - \lambda A$, and stiffness ratio
  $\mathcal{S} = \|s_{\max}\| / \|s_{\min}\|$.
- `sparseDAEPencil_mulVec_eq_zero_iff`, `det_sparseDAEPencil_eq`,
  `charpoly_sparseDAEPencil_eq`, `natDegree_charpoly_sparseDAEPencil`,
  `smul_reciprocalDAEPencil_inv`, `det_reciprocalDAEPencil_eq`, and
  `reciprocalDAEPencil_zero_mulVec_eq_zero_iff`: equivalence of finite eigenvalues and
  characteristic polynomials between the sparse and dense DAE pencils, and characterization of the
  infinite-eigenvalue multiplicity and kernel via the reciprocal pencil.

## Source correspondence

- `psastab.tex`, Section II-C (`eq:stabfunc`, `eq:test:region`, `eq:itm:stability`)
- `psastab.tex`, Section IV-A (`sec:dae:sssa`, `eq:dae:lin`, `eq:dae:EA`, `eq:dae:pencil:sparse`,
  `eq:ep`, `eq:stiffness`, `eq:dae:pencil:dense`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_05955

open Matrix Polynomial

-- ### Classical Stability Characterization of the Trapezoidal Method

/-- Growth (stability) function $\mathcal{R}(z) = (1 + \tfrac{1}{2} z)/(1 - \tfrac{1}{2} z)$ of
the trapezoidal integration method applied to the linear scalar test equation $x'(t) = \lambda x(t)$
with $z = \lambda h$. -/
@[expose] noncomputable def trapezoidalGrowth (z : ℂ) : ℂ :=
  (1 + (1 / 2 : ℂ) * z) / (1 - (1 / 2 : ℂ) * z)

/-- Unfolding equation for `trapezoidalGrowth`. -/
lemma trapezoidalGrowth_def (z : ℂ) :
    trapezoidalGrowth z = (1 + (1 / 2 : ℂ) * z) / (1 - (1 / 2 : ℂ) * z) := rfl

/-- One step $x_{n+1} - x_n - \tfrac{1}{2} h (\lambda x_n + \lambda x_{n+1}) = 0$ of the
trapezoidal method on $x'(t) = \lambda x(t)$ satisfies $x_{n+1} = \mathcal{R}(\lambda h) x_n$
whenever $1 - \tfrac{1}{2} \lambda h \neq 0$. -/
theorem trapezoidalStep_eq_growth {h lam x_n x_next : ℂ}
    (hden : 1 - (1 / 2 : ℂ) * (lam * h) ≠ 0)
    (hstep : x_next - x_n - (1 / 2 : ℂ) * h * (lam * x_n + lam * x_next) = 0) :
    x_next = trapezoidalGrowth (lam * h) * x_n := by
  rw [trapezoidalGrowth_def]
  have hlin : (1 - (1 / 2 : ℂ) * (lam * h)) * x_next =
      (1 + (1 / 2 : ℂ) * (lam * h)) * x_n := by
    linear_combination hstep
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm]
  exact hlin

/-- Classical A-stability characterization of the trapezoidal method: for every positive step
size $h > 0$ and every $\lambda \in \mathbb{C}$ with $1 - \tfrac{1}{2}\lambda h \neq 0$, the
growth factor satisfies $\|\mathcal{R}(\lambda h)\| < 1$ if and only if
$\mathrm{Re}(\lambda) < 0$. -/
theorem norm_trapezoidalGrowth_lt_one_iff {lam : ℂ} {h : ℝ} (hh : 0 < h)
    (hden : 1 - (1 / 2 : ℂ) * (lam * (h : ℂ)) ≠ 0) :
    ‖trapezoidalGrowth (lam * (h : ℂ))‖ < 1 ↔ lam.re < 0 := by
  rw [trapezoidalGrowth_def]
  set z : ℂ := lam * (h : ℂ)
  have hzre : z.re = lam.re * h := by
    simp [z]
  have hnorm_diff :
      Complex.normSq (1 - (1 / 2 : ℂ) * z) - Complex.normSq (1 + (1 / 2 : ℂ) * z) =
        -2 * z.re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_re, Complex.mul_im]
    norm_num
    ring
  have hpos : 0 < ‖1 - (1 / 2 : ℂ) * z‖ := norm_pos_iff.mpr hden
  rw [norm_div, div_lt_one hpos, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  constructor
  · intro hlt
    have : -2 * z.re > 0 := by linarith
    have : z.re < 0 := by linarith
    nlinarith
  · intro hlam
    have : z.re < 0 := by nlinarith
    linarith

-- ### Semi-Explicit DAE Equilibrium and Matrix Pencils

/-- Equilibrium condition $f(x_0, y_0) = 0$ and $g(x_0, y_0) = 0$ for a semi-explicit
differential-algebraic system $x'(t) = f(x(t), y(t))$, $0 = g(x(t), y(t))$. -/
@[expose] def IsDAEEquilibrium {X Y : Type*} [Zero X] [Zero Y]
    (f : X → Y → X) (g : X → Y → Y) (x₀ : X) (y₀ : Y) : Prop :=
  f x₀ y₀ = 0 ∧ g x₀ y₀ = 0

/-- Characterization of `IsDAEEquilibrium`. -/
@[simp]
theorem isDAEEquilibrium_iff {X Y : Type*} [Zero X] [Zero Y]
    {f : X → Y → X} {g : X → Y → Y} {x₀ : X} {y₀ : Y} :
    IsDAEEquilibrium f g x₀ y₀ ↔ f x₀ y₀ = 0 ∧ g x₀ y₀ = 0 := Iff.rfl

/-- Singular mass matrix $E = \mathrm{diag}(I, 0)$ of a semi-explicit DAE system. -/
@[expose] def daeMassMatrix (m n R : Type*) [DecidableEq m] [Zero R] [One R] :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks 1 0 0 0

/-- Unfolding equation for `daeMassMatrix`. -/
lemma daeMassMatrix_def (m n R : Type*) [DecidableEq m] [Zero R] [One R] :
    daeMassMatrix m n R = Matrix.fromBlocks 1 0 0 0 := rfl

/-- Block Jacobian matrix $A = \begin{bmatrix} f_x & f_y \\ g_x & g_y \end{bmatrix}$ of a
linearized semi-explicit DAE system. -/
@[expose] def daeJacobianMatrix {m n R : Type*}
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks fx fy gx gy

/-- Unfolding equation for `daeJacobianMatrix`. -/
lemma daeJacobianMatrix_def {m n R : Type*}
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) :
    daeJacobianMatrix fx fy gx gy = Matrix.fromBlocks fx fy gx gy := rfl

/-- Sparse matrix pencil $P(s) = s E - A$ of the linearized semi-explicit DAE system. -/
@[expose] def sparseDAEPencil {m n R : Type*} [DecidableEq m] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) (s : R) :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  s • daeMassMatrix m n R - daeJacobianMatrix fx fy gx gy

/-- Unfolding equation for `sparseDAEPencil`. -/
lemma sparseDAEPencil_def {m n R : Type*} [DecidableEq m] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) (s : R) :
    sparseDAEPencil fx fy gx gy s = s • daeMassMatrix m n R - daeJacobianMatrix fx fy gx gy := rfl

/-- Block form of `sparseDAEPencil`:
$P(s) = \begin{bmatrix} s I - f_x & -f_y \\ -g_x & -g_y \end{bmatrix}$. -/
theorem sparseDAEPencil_eq_fromBlocks {m n R : Type*} [DecidableEq m] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) (s : R) :
    sparseDAEPencil fx fy gx gy s =
      Matrix.fromBlocks (s • (1 : Matrix m m R) - fx) (-fy) (-gx) (-gy) := by
  rw [sparseDAEPencil_def, daeMassMatrix_def, daeJacobianMatrix_def]
  ext (i | i) (j | j) <;> simp

/-- Dense reduced state matrix $A_s = f_x - f_y g_y^{-1} g_x$ obtained by eliminating algebraic
variables via Schur complement when $g_y$ is invertible. -/
@[expose] noncomputable def schurStateMatrix {m n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) :
    Matrix m m R :=
  fx - fy * gy⁻¹ * gx

/-- Unfolding equation for `schurStateMatrix`. -/
lemma schurStateMatrix_def {m n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) :
    schurStateMatrix fx fy gx gy = fx - fy * gy⁻¹ * gx := rfl

/-- Dense matrix pencil $P_{\mathrm{dense}}(s) = s I - A_s$ of the reduced state-space system. -/
@[expose] noncomputable def denseDAEPencil {m n R : Type*} [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) (s : R) :
    Matrix m m R :=
  s • (1 : Matrix m m R) - schurStateMatrix fx fy gx gy

/-- Unfolding equation for `denseDAEPencil`. -/
lemma denseDAEPencil_def {m n R : Type*} [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) (s : R) :
    denseDAEPencil fx fy gx gy s = s • (1 : Matrix m m R) - schurStateMatrix fx fy gx gy := rfl

/-- Reciprocal DAE pencil $E - \lambda A$ (with $\lambda = s^{-1}$) used to characterize the
infinite eigenvalues at $\lambda = 0$. -/
@[expose] def reciprocalDAEPencil {m n R : Type*} [DecidableEq m] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) (lam : R) :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  daeMassMatrix m n R - lam • daeJacobianMatrix fx fy gx gy

/-- Unfolding equation for `reciprocalDAEPencil`. -/
lemma reciprocalDAEPencil_def {m n R : Type*} [DecidableEq m] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R) (lam : R) :
    reciprocalDAEPencil fx fy gx gy lam =
      daeMassMatrix m n R - lam • daeJacobianMatrix fx fy gx gy := rfl

/-- Stiffness ratio $\mathcal{S} = \|s_{\max}\| / \|s_{\min}\|$ defined from the extremal finite
eigenvalues $s_{\max}, s_{\min} \in \mathbb{C}$ of a small-signal stable system. -/
@[expose] noncomputable def stiffnessRatio (sMax sMin : ℂ) : ℝ :=
  ‖sMax‖ / ‖sMin‖

/-- Unfolding equation for `stiffnessRatio`. -/
lemma stiffnessRatio_def (sMax sMin : ℂ) :
    stiffnessRatio sMax sMin = ‖sMax‖ / ‖sMin‖ := rfl

/-- For nonzero extremal eigenvalues $s_{\max}, s_{\min} \neq 0$, the stiffness ratio
`stiffnessRatio sMax sMin` is strictly positive. -/
theorem stiffnessRatio_pos {sMax sMin : ℂ} (hmax : sMax ≠ 0) (hmin : sMin ≠ 0) :
    0 < stiffnessRatio sMax sMin := by
  rw [stiffnessRatio_def]
  exact div_pos (norm_pos_iff.mpr hmax) (norm_pos_iff.mpr hmin)

-- ### Finite-Eigenvalue, Characteristic-Polynomial, and Reciprocal-Pencil Equivalences

private lemma sumElim_eq_zero_iff {m n R : Type*} [Zero R] (u : m → R) (v : n → R) :
    Sum.elim u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simpa using congrFun h (Sum.inl i)
    · simpa using congrFun h (Sum.inr j)
  · rintro ⟨rfl, rfl⟩
    funext x
    cases x <;> rfl

/-- Nullspace equivalence between the sparse DAE pencil $P(s) = s E - A$ and the dense reduced
pencil $P_{\mathrm{dense}}(s) = s I - A_s$: whenever $g_y$ is invertible, a block vector
$(v_x, v_y)$ lies in $\ker P(s)$ if and only if $v_x \in \ker P_{\mathrm{dense}}(s)$ and
$v_y = -g_y^{-1} g_x v_x$. -/
theorem sparseDAEPencil_mulVec_eq_zero_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    {fx : Matrix m m R} {fy : Matrix m n R} {gx : Matrix n m R} {gy : Matrix n n R}
    (hgy : IsUnit gy.det) (s : R) (vx : m → R) (vy : n → R) :
    sparseDAEPencil fx fy gx gy s *ᵥ Sum.elim vx vy = 0 ↔
      denseDAEPencil fx fy gx gy s *ᵥ vx = 0 ∧ vy = -((gy⁻¹ * gx) *ᵥ vx) := by
  rw [sparseDAEPencil_eq_fromBlocks, Matrix.fromBlocks_mulVec, sumElim_eq_zero_iff]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, neg_mulVec]
  have halg : -(gx *ᵥ vx) + -(gy *ᵥ vy) = 0 ↔ vy = -((gy⁻¹ * gx) *ᵥ vx) := by
    constructor
    · intro h
      have h1 : gy *ᵥ vy = -(gx *ᵥ vx) := by
        have hsum : gy *ᵥ vy + gx *ᵥ vx = 0 := by
          have := congrArg Neg.neg h
          simpa [neg_add, add_comm] using this
        exact eq_neg_of_add_eq_zero_left hsum
      calc
        vy = (gy⁻¹ * gy) *ᵥ vy := by simp [Matrix.nonsing_inv_mul gy hgy]
        _ = gy⁻¹ *ᵥ (gy *ᵥ vy) := by rw [Matrix.mulVec_mulVec]
        _ = gy⁻¹ *ᵥ (-(gx *ᵥ vx)) := by rw [h1]
        _ = -((gy⁻¹ * gx) *ᵥ vx) := by rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    · intro hvy
      subst hvy
      rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv gy hgy, Matrix.one_mul]
      abel
  rw [halg]
  constructor
  · rintro ⟨hdiff, hvy⟩
    refine ⟨?_, hvy⟩
    subst hvy
    rw [denseDAEPencil_def, schurStateMatrix_def, Matrix.mul_assoc]
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec vx fy (gy⁻¹ * gx), sub_eq_zero] at hdiff ⊢
    rw [Matrix.mulVec_neg, neg_neg] at hdiff
    linear_combination hdiff
  · rintro ⟨hdense, hvy⟩
    refine ⟨?_, hvy⟩
    subst hvy
    rw [denseDAEPencil_def, schurStateMatrix_def, Matrix.mul_assoc] at hdense
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec vx fy (gy⁻¹ * gx), sub_eq_zero] at hdense ⊢
    rw [Matrix.mulVec_neg, neg_neg, hdense]
    abel

/-- Determinant identity relating the sparse and dense DAE pencils: when $g_y$ is invertible,
$\det(s E - A) = (-1)^{|n|} \det(g_y) \cdot \det(s I - A_s)$. -/
theorem det_sparseDAEPencil_eq {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (hgy : IsUnit gy.det) (s : R) :
    (sparseDAEPencil fx fy gx gy s).det =
      (-1 : R) ^ Fintype.card n * gy.det * (denseDAEPencil fx fy gx gy s).det := by
  rw [sparseDAEPencil_eq_fromBlocks]
  have hneg : IsUnit (-gy).det := by
    rw [Matrix.det_neg]
    exact (IsUnit.pow _ isUnit_one.neg).mul hgy
  let _ : Invertible (-gy).det := hneg.invertible
  let _ : Invertible (-gy) := Matrix.invertibleOfDetInvertible (-gy)
  rw [Matrix.det_fromBlocks₂₂]
  have hinv : ⅟(-gy) = -gy⁻¹ := by
    apply invOf_eq_right_inv
    simp [Matrix.mul_nonsing_inv gy hgy]
  have hschur : (s • (1 : Matrix m m R) - fx) - (-fy) * ⅟(-gy) * (-gx) =
      denseDAEPencil fx fy gx gy s := by
    rw [hinv, denseDAEPencil_def, schurStateMatrix_def]
    simp [sub_eq_add_neg, add_comm, add_assoc]
  rw [hschur, Matrix.det_neg]

/-- Characteristic-polynomial identity for the sparse DAE pencil: lifting $E$ and $A$ to $R[X]$,
$\det(X E - A) = (-1)^{|n|} \det(g_y) \cdot \mathrm{charpoly}(A_s)$. -/
theorem charpoly_sparseDAEPencil_eq {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (hgy : IsUnit gy.det) :
    (sparseDAEPencil (fx.map C) (fy.map C) (gx.map C) (gy.map C) X).det =
      C ((-1 : R) ^ Fintype.card n * gy.det) * (schurStateMatrix fx fy gx gy).charpoly := by
  have hdetC : (gy.map C).det = C gy.det := (RingHom.map_det C gy).symm
  have hgyC : IsUnit (gy.map C).det := by
    rw [hdetC]
    exact hgy.map C
  rw [det_sparseDAEPencil_eq (fx.map C) (fy.map C) (gx.map C) (gy.map C) hgyC X, hdetC]
  have hinvC : (gy.map C)⁻¹ = gy⁻¹.map C := by
    apply Matrix.inv_eq_right_inv
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum]
    have hentry := congrFun (congrFun (Matrix.mul_nonsing_inv gy hgy) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg C hentry
  have hschurC : schurStateMatrix (fx.map C) (fy.map C) (gx.map C) (gy.map C) =
      (schurStateMatrix fx fy gx gy).map C := by
    rw [schurStateMatrix_def, schurStateMatrix_def, hinvC]
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.sub_apply, Matrix.mul_apply]
  rw [denseDAEPencil_def, hschurC]
  have hmat : (X : R[X]) • (1 : Matrix m m R[X]) - (schurStateMatrix fx fy gx gy).map C =
      Matrix.charmatrix (schurStateMatrix fx fy gx gy) := by
    rw [Matrix.charmatrix]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hmat]
  simp [Matrix.charpoly, mul_assoc]

/-- When $g_y$ is invertible, the characteristic polynomial $\det(X E - A)$ of the sparse DAE
pencil has polynomial degree equal to the state dimension $|m|$. -/
theorem natDegree_charpoly_sparseDAEPencil {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R] [Nontrivial R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (hgy : IsUnit gy.det) :
    (sparseDAEPencil (fx.map C) (fy.map C) (gx.map C) (gy.map C) X).det.natDegree =
      Fintype.card m := by
  rw [charpoly_sparseDAEPencil_eq fx fy gx gy hgy]
  have hu : IsUnit ((-1 : R) ^ Fintype.card n * gy.det) :=
    (IsUnit.pow _ isUnit_one.neg).mul hgy
  rcases hu with ⟨u, huc⟩
  rw [← huc]
  apply le_antisymm
  · exact (Polynomial.natDegree_C_mul_le (u : R) _).trans
      (by rw [Matrix.charpoly_natDegree_eq_dim])
  · have hback : (C (u⁻¹ : Rˣ).val * (C (u : R) * (schurStateMatrix fx fy gx gy).charpoly)) =
        (schurStateMatrix fx fy gx gy).charpoly := by
      rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    calc
      Fintype.card m = (schurStateMatrix fx fy gx gy).charpoly.natDegree :=
        (Matrix.charpoly_natDegree_eq_dim _).symm
      _ = (C (u⁻¹ : Rˣ).val * (C (u : R) * (schurStateMatrix fx fy gx gy).charpoly)).natDegree := by
        rw [hback]
      _ ≤ (C (u : R) * (schurStateMatrix fx fy gx gy).charpoly).natDegree :=
        Polynomial.natDegree_C_mul_le _ _

/-- Scaling identity relating the reciprocal DAE pencil and the sparse DAE pencil (`Note 1`,
`psastab.tex:754`): for every unit `s : Rˣ`,
`s.val • reciprocalDAEPencil fx fy gx gy (s⁻¹).val = sparseDAEPencil fx fy gx gy s.val`. -/
theorem smul_reciprocalDAEPencil_inv {m n R : Type*} [DecidableEq m] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (s : Rˣ) :
    (s : R) • reciprocalDAEPencil fx fy gx gy (s⁻¹ : Rˣ).val =
      sparseDAEPencil fx fy gx gy s := by
  rw [reciprocalDAEPencil_def, sparseDAEPencil_def, smul_sub, smul_smul, Units.mul_inv, one_smul]

/-- Determinant factorization for the reciprocal DAE pencil `E - lam * A` (`Note 1`,
`psastab.tex:758-763`): when `gy` is invertible,
`det(E - lam * A) = (-lam)^{|n|} * det(gy) * det(I - lam * A_s)`,
exhibiting the root `lam = 0` of multiplicity `|n|`. -/
theorem det_reciprocalDAEPencil_eq {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (hgy : IsUnit gy.det) (lam : R) :
    (reciprocalDAEPencil fx fy gx gy lam).det =
      (-lam) ^ Fintype.card n * gy.det *
        ((1 : Matrix m m R) - lam • schurStateMatrix fx fy gx gy).det := by
  have hblk :
      reciprocalDAEPencil fx fy gx gy lam =
        Matrix.fromBlocks
          ((1 : Matrix m m R) - lam • fx) (-(lam • fy)) (-(lam • gx)) (-(lam • gy)) := by
    rw [reciprocalDAEPencil_def, daeMassMatrix_def, daeJacobianMatrix_def]
    ext (i | i) (j | j) <;> simp
  have hblk_factor :
      Matrix.fromBlocks
          ((1 : Matrix m m R) - lam • fx) (-(lam • fy)) (-(lam • gx)) (-(lam • gy)) =
        Matrix.fromBlocks (1 : Matrix m m R) 0 0 ((-lam) • (1 : Matrix n n R)) *
          Matrix.fromBlocks
            ((1 : Matrix m m R) - lam • fx) (-(lam • fy)) gx gy := by
    rw [Matrix.fromBlocks_multiply]
    simp
  have hright_blk :
      (Matrix.fromBlocks
          ((1 : Matrix m m R) - lam • fx) (-(lam • fy)) gx gy).det =
        gy.det * ((1 : Matrix m m R) - lam • schurStateMatrix fx fy gx gy).det := by
    let _ : Invertible gy.det := hgy.invertible
    let _ : Invertible gy := Matrix.invertibleOfDetInvertible gy
    rw [Matrix.det_fromBlocks₂₂]
    have hinv : ⅟gy = gy⁻¹ := by
      apply invOf_eq_right_inv
      exact Matrix.mul_nonsing_inv gy hgy
    have hschur :
        ((1 : Matrix m m R) - lam • fx) - (-(lam • fy)) * ⅟gy * gx =
          (1 : Matrix m m R) - lam • schurStateMatrix fx fy gx gy := by
      rw [hinv, schurStateMatrix_def]
      simp only [Matrix.neg_mul, Matrix.smul_mul, sub_neg_eq_add, smul_sub, Matrix.mul_assoc]
      abel
    rw [hschur]
  rw [hblk, hblk_factor, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_smul, Matrix.det_one, mul_one, hright_blk, mul_assoc]

/-- At $\lambda = s^{-1} = 0$, the reciprocal DAE pencil $E - \lambda A$ reduces to $E$, whose
nullspace consists precisely of vectors $(0, v_y) \in \{0\} \times R^n$ (corresponding to the
infinite eigenvalue of multiplicity $|n|$). -/
theorem reciprocalDAEPencil_zero_mulVec_eq_zero_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]
    (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (vx : m → R) (vy : n → R) :
    reciprocalDAEPencil fx fy gx gy 0 *ᵥ Sum.elim vx vy = 0 ↔ vx = 0 := by
  classical
  rw [reciprocalDAEPencil_def, zero_smul, sub_zero, daeMassMatrix_def,
    Matrix.fromBlocks_mulVec, sumElim_eq_zero_iff]
  simp

end Papers.arxiv_2304_05955
