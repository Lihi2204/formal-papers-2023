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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2304_05955.HeunPC

/-!
# Delay-Based PSA Pencils, Deformation Metrics, and Power-System DAE Validation

This module formalizes Section IV-E (`sec:psafm`), the numerical deformation and damping metrics
from Section V (`sec:case`), and a concrete non-degenerate power-system DAE witness validating that
all pencil hypotheses hold jointly on an intended domain model in Tzounas and Hug, *Unified
Numerical Stability and Accuracy Analysis of the Partitioned-Solution Approach*
(`arXiv:2304.05955`).

## Main declarations

- `delayDAESparsePencil`, `delayDAEDensePencil`, `delayDAESparsePencil_mulVec_eq_zero_iff`,
  `det_delayDAESparsePencil_eq`, and `delayDAEDensePencil_sub_denseDAEPencil`: sparse and dense
  one-step delay-DAE matrix pencils $P_d(s)$ (`eq:ddae:pencil:sparse`, `eq:ddae:pencil:dense`),
  their Schur-complement equivalence when $g_y$ is invertible, and exact comparison to
  `denseDAEPencil` as $(1 - e^{-sh}) f_y g_y^{-1} g_x$.
- `relativeEigenvalueError`, `dampingRatio`, `dampingDeformation`, and basic properties
  (`relativeEigenvalueError_nonneg`, `relativeEigenvalueError_self`, `dampingDeformation_self`,
  `dampingRatio_conj`, `dampingDeformation_abs_le`): the relative eigenvalue error
  $100 \cdot \|\hat{s} - s\| / \|s\|$, damping ratio $-\mathrm{Re}(s)/\|s\|$, and damping
  deformation $100 \cdot (\hat{\zeta} - \zeta)$ used in Section V.
- `twoStateOneAlgFx`, `twoStateOneAlgFy`, `twoStateOneAlgGx`, `twoStateOneAlgGy`,
  `twoStateOneAlg_isUnit_gy`, `twoStateOneAlg_schurStateMatrix`, and
  `twoStateOneAlg_joint_pencil_witness`: non-degenerate 2-state, 1-algebraic-variable damped
  swing-equation DAE witness ($\det g_y \neq 0$) on which the sparse, dense, Heun, and delay-DAE
  pencil determinant identities jointly instantiate at $r = 0$ and $r = 1$ with explicit nonzero
  determinants.

## Source correspondence

- `psastab.tex`, Section IV-E (`sec:psafm`, `eq:ddae:lin`, `eq:ddae:pencil:sparse`,
  `eq:ddae:pencil:dense`)
- `psastab.tex`, Section V-A (`sec:case`, `fig:mem_m1m2` / line 1356, `fig:aiits:dz` / line 1426)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_05955

open Matrix

-- ### Delay-Based PSA Matrix Pencils (Section IV-E, eq:ddae:pencil:sparse & eq:ddae:pencil:dense)

/-- Sparse one-step delay-DAE matrix pencil (`eq:ddae:pencil:sparse`, Section IV-E):
$$P_d(s) = s E - \begin{bmatrix} f_x & 0 \\ g_x & g_y \end{bmatrix} -
  \begin{bmatrix} 0 & f_y \\ 0 & 0 \end{bmatrix} e^{-sh}.$$ -/
@[expose] noncomputable def delayDAESparsePencil {m n : Type*} [DecidableEq m]
    (fx : Matrix m m ℂ) (fy : Matrix m n ℂ) (gx : Matrix n m ℂ) (gy : Matrix n n ℂ)
    (h : ℝ) (s : ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  s • daeMassMatrix m n ℂ -
    Matrix.fromBlocks fx 0 gx gy -
    Matrix.fromBlocks 0 (Complex.exp (-(s * (h : ℂ))) • fy) 0 0

/-- Unfolding equation for `delayDAESparsePencil`. -/
lemma delayDAESparsePencil_def {m n : Type*} [DecidableEq m]
    (fx : Matrix m m ℂ) (fy : Matrix m n ℂ) (gx : Matrix n m ℂ) (gy : Matrix n n ℂ)
    (h : ℝ) (s : ℂ) :
    delayDAESparsePencil fx fy gx gy h s =
      s • daeMassMatrix m n ℂ -
        Matrix.fromBlocks fx 0 gx gy -
        Matrix.fromBlocks 0 (Complex.exp (-(s * (h : ℂ))) • fy) 0 0 := rfl

/-- Block decomposition of `delayDAESparsePencil`:
$$P_d(s) = \begin{bmatrix} s I - f_x & -e^{-sh} f_y \\ -g_x & -g_y \end{bmatrix}.$$ -/
theorem delayDAESparsePencil_eq_fromBlocks {m n : Type*} [DecidableEq m]
    (fx : Matrix m m ℂ) (fy : Matrix m n ℂ) (gx : Matrix n m ℂ) (gy : Matrix n n ℂ)
    (h : ℝ) (s : ℂ) :
    delayDAESparsePencil fx fy gx gy h s =
      Matrix.fromBlocks (s • (1 : Matrix m m ℂ) - fx) (-(Complex.exp (-(s * (h : ℂ))) • fy))
        (-gx) (-gy) := by
  rw [delayDAESparsePencil_def, daeMassMatrix_def]
  ext (i | i) (j | j) <;> simp [sub_eq_add_neg]

/-- Dense one-step delay-DAE matrix pencil (`eq:ddae:pencil:dense`, Section IV-E):
$$P_{d,\mathrm{dense}}(s) = s I - f_x + e^{-sh} f_y g_y^{-1} g_x.$$ -/
@[expose] noncomputable def delayDAEDensePencil {m n : Type*} [DecidableEq m] [Fintype n]
    [DecidableEq n]
    (fx : Matrix m m ℂ) (fy : Matrix m n ℂ) (gx : Matrix n m ℂ) (gy : Matrix n n ℂ)
    (h : ℝ) (s : ℂ) : Matrix m m ℂ :=
  s • (1 : Matrix m m ℂ) - fx + Complex.exp (-(s * (h : ℂ))) • (fy * gy⁻¹ * gx)

/-- Unfolding equation for `delayDAEDensePencil`. -/
lemma delayDAEDensePencil_def {m n : Type*} [DecidableEq m] [Fintype n] [DecidableEq n]
    (fx : Matrix m m ℂ) (fy : Matrix m n ℂ) (gx : Matrix n m ℂ) (gy : Matrix n n ℂ)
    (h : ℝ) (s : ℂ) :
    delayDAEDensePencil fx fy gx gy h s =
      s • (1 : Matrix m m ℂ) - fx + Complex.exp (-(s * (h : ℂ))) • (fy * gy⁻¹ * gx) := rfl

private lemma sumElim_eq_zero_iff' {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    Sum.elim u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simpa using congrFun h (Sum.inl i)
    · simpa using congrFun h (Sum.inr j)
  · rintro ⟨rfl, rfl⟩
    funext x
    cases x <;> rfl

/-- Nullspace equivalence between the sparse and dense delay-DAE pencils (`eq:ddae:pencil:sparse`
and `eq:ddae:pencil:dense`): when $g_y$ is invertible, $P_d(s) (v_x, v_y) = 0$ if and only if
$P_{d,\mathrm{dense}}(s) v_x = 0$ and $v_y = -g_y^{-1} g_x v_x$. -/
theorem delayDAESparsePencil_mulVec_eq_zero_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {fx : Matrix m m ℂ} {fy : Matrix m n ℂ} {gx : Matrix n m ℂ} {gy : Matrix n n ℂ}
    (hgy : IsUnit gy.det) (h : ℝ) (s : ℂ) (vx : m → ℂ) (vy : n → ℂ) :
    delayDAESparsePencil fx fy gx gy h s *ᵥ Sum.elim vx vy = 0 ↔
      delayDAEDensePencil fx fy gx gy h s *ᵥ vx = 0 ∧ vy = -((gy⁻¹ * gx) *ᵥ vx) := by
  rw [delayDAESparsePencil_eq_fromBlocks, Matrix.fromBlocks_mulVec, sumElim_eq_zero_iff']
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, neg_mulVec]
  have halg : -(gx *ᵥ vx) + -(gy *ᵥ vy) = 0 ↔ vy = -((gy⁻¹ * gx) *ᵥ vx) := by
    constructor
    · intro h0
      have h1 : gy *ᵥ vy = -(gx *ᵥ vx) := by
        have hsum : gy *ᵥ vy + gx *ᵥ vx = 0 := by
          have := congrArg Neg.neg h0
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
    rw [delayDAEDensePencil_def, Matrix.mul_assoc]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec vx fy (gy⁻¹ * gx), Matrix.mulVec_neg, neg_neg] at hdiff ⊢
    linear_combination hdiff
  · rintro ⟨hdense, hvy⟩
    refine ⟨?_, hvy⟩
    subst hvy
    rw [delayDAEDensePencil_def, Matrix.mul_assoc] at hdense
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec vx fy (gy⁻¹ * gx), Matrix.mulVec_neg, neg_neg] at hdense ⊢
    linear_combination hdense

/-- Determinant identity relating the sparse and dense delay-DAE pencils (`eq:ddae:pencil:sparse`
and `eq:ddae:pencil:dense`): when $g_y$ is invertible,
$\det P_d(s) = (-1)^{|n|} \det(g_y) \cdot \det P_{d,\mathrm{dense}}(s)$. -/
theorem det_delayDAESparsePencil_eq {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (fx : Matrix m m ℂ) (fy : Matrix m n ℂ) (gx : Matrix n m ℂ) (gy : Matrix n n ℂ)
    (hgy : IsUnit gy.det) (h : ℝ) (s : ℂ) :
    (delayDAESparsePencil fx fy gx gy h s).det =
      (-1 : ℂ) ^ Fintype.card n * gy.det * (delayDAEDensePencil fx fy gx gy h s).det := by
  rw [delayDAESparsePencil_eq_fromBlocks]
  have hneg : IsUnit (-gy).det := by
    rw [Matrix.det_neg]
    exact (IsUnit.pow _ isUnit_one.neg).mul hgy
  let _ : Invertible (-gy).det := hneg.invertible
  let _ : Invertible (-gy) := Matrix.invertibleOfDetInvertible (-gy)
  rw [Matrix.det_fromBlocks₂₂]
  have hinv : ⅟(-gy) = -gy⁻¹ := by
    apply invOf_eq_right_inv
    simp [Matrix.mul_nonsing_inv gy hgy]
  have hschur :
      (s • (1 : Matrix m m ℂ) - fx) -
          (-(Complex.exp (-(s * (h : ℂ))) • fy)) * ⅟(-gy) * (-gx) =
        delayDAEDensePencil fx fy gx gy h s := by
    rw [hinv, delayDAEDensePencil_def]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_assoc]
    abel
  rw [hschur, Matrix.det_neg]

/-- Exact algebraic difference between the one-step delay pencil and the continuous-time dense DAE
pencil: $P_d(s) - P_{\mathrm{dense}}(s) = (e^{-sh} - 1) f_y g_y^{-1} g_x$ (`psastab.tex:1098`),
vanishing in the zero-step limit $h \to 0$. -/
theorem delayDAEDensePencil_sub_denseDAEPencil {m n : Type*}
    [DecidableEq m] [Fintype n] [DecidableEq n]
    (fx : Matrix m m ℂ) (fy : Matrix m n ℂ) (gx : Matrix n m ℂ) (gy : Matrix n n ℂ)
    (h : ℝ) (s : ℂ) :
    delayDAEDensePencil fx fy gx gy h s - denseDAEPencil fx fy gx gy s =
      (Complex.exp (-(s * (h : ℂ))) - 1) • (fy * gy⁻¹ * gx) := by
  rw [delayDAEDensePencil_def, denseDAEPencil_def, schurStateMatrix_def]
  simp only [sub_smul, one_smul]
  abel

/-- Zero-delay consistency: at $h = 0$, the delay-DAE dense pencil `delayDAEDensePencil` agrees
identically with the continuous-time DAE dense pencil `denseDAEPencil`. -/
@[simp]
theorem delayDAEDensePencil_zero_step {m n : Type*}
    [DecidableEq m] [Fintype n] [DecidableEq n]
    (fx : Matrix m m ℂ) (fy : Matrix m n ℂ) (gx : Matrix n m ℂ) (gy : Matrix n n ℂ) (s : ℂ) :
    delayDAEDensePencil fx fy gx gy 0 s = denseDAEPencil fx fy gx gy s := by
  have hsub := delayDAEDensePencil_sub_denseDAEPencil fx fy gx gy 0 s
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, sub_self, zero_smul] at hsub
  exact sub_eq_zero.mp hsub

-- ### Numerical Deformation and Damping Ratio Metrics (Section V)

/-- Percentage relative eigenvalue error (`psastab.tex:1356`) between an exact DAE eigenvalue $s$
and its numerically deformed counterpart $\hat{s}$: $100 \cdot \|\hat{s} - s\| / \|s\|$. -/
@[expose] noncomputable def relativeEigenvalueError (s sHat : ℂ) : ℝ :=
  100 * ‖sHat - s‖ / ‖s‖

/-- Unfolding equation for `relativeEigenvalueError`. -/
lemma relativeEigenvalueError_def (s sHat : ℂ) :
    relativeEigenvalueError s sHat = 100 * ‖sHat - s‖ / ‖s‖ := rfl

/-- The percentage relative eigenvalue error is always non-negative. -/
theorem relativeEigenvalueError_nonneg (s sHat : ℂ) :
    0 ≤ relativeEigenvalueError s sHat := by
  rw [relativeEigenvalueError_def]
  positivity

/-- Zero deformation yields zero relative eigenvalue error. -/
@[simp]
theorem relativeEigenvalueError_self (s : ℂ) :
    relativeEigenvalueError s s = 0 := by
  simp [relativeEigenvalueError_def]

/-- Relative eigenvalue error is strictly positive whenever $\hat{s} \neq s$ and $s \neq 0$. -/
theorem relativeEigenvalueError_pos {s sHat : ℂ} (hs : s ≠ 0) (hne : sHat ≠ s) :
    0 < relativeEigenvalueError s sHat := by
  rw [relativeEigenvalueError_def]
  exact div_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    (norm_pos_iff.mpr hs)

/-- Damping ratio $\zeta(s) = -\mathrm{Re}(s) / \|s\|$ of a complex eigenvalue $s \in \mathbb{C}$
(`psastab.tex:1332, 1426`). -/
@[expose] noncomputable def dampingRatio (s : ℂ) : ℝ :=
  -s.re / ‖s‖

/-- Unfolding equation for `dampingRatio`. -/
lemma dampingRatio_def (s : ℂ) :
    dampingRatio s = -s.re / ‖s‖ := rfl

/-- Damping ratio is invariant under complex conjugation (conjugate eigenvalue pairs share the
same damping ratio). -/
@[simp]
theorem dampingRatio_conj (s : ℂ) :
    dampingRatio (starRingEnd ℂ s) = dampingRatio s := by
  simp [dampingRatio_def]

/-- A nonzero complex mode $s \neq 0$ has positive damping ratio if and only if it lies in the
open left half-plane $\mathrm{Re}(s) < 0$. -/
theorem dampingRatio_pos_iff {s : ℂ} (hs : s ≠ 0) :
    0 < dampingRatio s ↔ s.re < 0 := by
  rw [dampingRatio_def, div_pos_iff_of_pos_right (norm_pos_iff.mpr hs)]
  constructor <;> intro h <;> linarith

/-- Magnitude bound $|\zeta(s)| \le 1$ for every $s \in \mathbb{C}$. -/
theorem abs_dampingRatio_le_one (s : ℂ) :
    |dampingRatio s| ≤ 1 := by
  by_cases hs : s = 0
  · simp [hs, dampingRatio_def]
  · rw [dampingRatio_def, abs_div, abs_neg, abs_of_pos (norm_pos_iff.mpr hs),
      div_le_one (norm_pos_iff.mpr hs)]
    exact Complex.abs_re_le_norm s

/-- Percentage damping ratio deformation (`psastab.tex:1426`): $100 \cdot (\zeta(\hat{s}) -
\zeta(s))$. -/
@[expose] noncomputable def dampingDeformation (s sHat : ℂ) : ℝ :=
  100 * (dampingRatio sHat - dampingRatio s)

/-- Unfolding equation for `dampingDeformation`. -/
lemma dampingDeformation_def (s sHat : ℂ) :
    dampingDeformation s sHat = 100 * (dampingRatio sHat - dampingRatio s) := rfl

/-- Zero deformation yields zero damping deformation. -/
@[simp]
theorem dampingDeformation_self (s : ℂ) :
    dampingDeformation s s = 0 := by
  simp [dampingDeformation_def]

/-- Uniform bound $|\Delta \zeta| \le 200$ percentage points on damping deformation. -/
theorem abs_dampingDeformation_le (s sHat : ℂ) :
    |dampingDeformation s sHat| ≤ 200 := by
  rw [dampingDeformation_def, abs_mul, abs_of_nonneg (by norm_num)]
  have h1 := abs_dampingRatio_le_one sHat
  have h2 := abs_dampingRatio_le_one s
  have htri : |dampingRatio sHat - dampingRatio s| ≤ |dampingRatio sHat| + |dampingRatio s| :=
    abs_sub _ _
  linarith

-- ### Intended-Domain Non-Vacuity Witness (Damped Swing-Equation DAE)

/-- Concrete 2-state Jacobian $f_x = \begin{bmatrix} 0 & 1 \\ -2 & -1 \end{bmatrix}$ for a
damped generator swing-equation state subsystem with inertia/damping coupling. -/
@[expose] def twoStateOneAlgFx : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -2, -1]

theorem twoStateOneAlgFx_def : twoStateOneAlgFx = !![0, 1; -2, -1] := rfl

/-- Concrete state-algebraic coupling matrix $f_y = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$. -/
@[expose] def twoStateOneAlgFy : Matrix (Fin 2) (Fin 1) ℂ :=
  !![0; 1]

theorem twoStateOneAlgFy_def : twoStateOneAlgFy = !![0; 1] := rfl

/-- Concrete algebraic-state coupling matrix $g_x = \begin{bmatrix} 1 & 0 \end{bmatrix}$. -/
@[expose] def twoStateOneAlgGx : Matrix (Fin 1) (Fin 2) ℂ :=
  !![1, 0]

theorem twoStateOneAlgGx_def : twoStateOneAlgGx = !![1, 0] := rfl

/-- Concrete invertible algebraic Jacobian $g_y = \begin{bmatrix} -2 \end{bmatrix}$. -/
@[expose] def twoStateOneAlgGy : Matrix (Fin 1) (Fin 1) ℂ :=
  !![-2]

theorem twoStateOneAlgGy_def : twoStateOneAlgGy = !![-2] := rfl

/-- The algebraic Jacobian `twoStateOneAlgGy` is non-singular ($\det g_y = -2 \neq 0$), jointly
satisfying the Schur-complement invertibility hypothesis required across the DAE, Heun, and
delay-DAE pencil theorems. -/
theorem twoStateOneAlg_isUnit_gy : IsUnit twoStateOneAlgGy.det := by
  have hdet : twoStateOneAlgGy.det = (-2 : ℂ) := by
    simp [twoStateOneAlgGy]
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Exact Schur-complement state matrix $A_s = \begin{bmatrix} 0 & 1 \\ -3/2 & -1 \end{bmatrix}$
for the 2-state, 1-algebraic-variable damped swing-equation DAE witness. -/
theorem twoStateOneAlg_schurStateMatrix :
    schurStateMatrix twoStateOneAlgFx twoStateOneAlgFy twoStateOneAlgGx twoStateOneAlgGy =
      !![0, 1; -(3 / 2 : ℂ), -1] := by
  have hinv : twoStateOneAlgGy⁻¹ = !![-(1 / 2 : ℂ)] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    simp [twoStateOneAlgGy]
  rw [schurStateMatrix_def, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoStateOneAlgFx, twoStateOneAlgFy, twoStateOneAlgGx]; norm_num

/-- Non-vacuity check on the intended 2-state, 1-algebraic-variable DAE witness: at $h = 1/10$,
$s = 1$, $z = 2$, and both $r = 0$ and $r = 1$ corrector steps, the sparse DAE, Heun
extrapolation, Heun perfect-interfacing, and delay-DAE determinant identities jointly apply and
yield explicit nonzero determinants. -/
theorem twoStateOneAlg_joint_pencil_witness :
    ((sparseDAEPencil twoStateOneAlgFx twoStateOneAlgFy twoStateOneAlgGx twoStateOneAlgGy 1).det =
        (-1 : ℂ) ^ Fintype.card (Fin 1) * twoStateOneAlgGy.det *
          (denseDAEPencil twoStateOneAlgFx twoStateOneAlgFy twoStateOneAlgGx
            twoStateOneAlgGy 1).det ∧
      (sparseDAEPencil twoStateOneAlgFx twoStateOneAlgFy twoStateOneAlgGx
        twoStateOneAlgGy 1).det ≠ 0) ∧
      ((heunExtrapSparsePencil (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
          twoStateOneAlgGx twoStateOneAlgGy 0 2).det =
        (2 : ℂ) ^ Fintype.card (Fin 1) * twoStateOneAlgGy.det *
          (heunExtrapDensePencil (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
            twoStateOneAlgGx twoStateOneAlgGy 0 2).det ∧
      (heunExtrapSparsePencil (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
          twoStateOneAlgGx twoStateOneAlgGy 1 2).det =
        (2 : ℂ) ^ Fintype.card (Fin 1) * twoStateOneAlgGy.det *
          (heunExtrapDensePencil (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
            twoStateOneAlgGx twoStateOneAlgGy 1 2).det ∧
      (heunExtrapSparsePencil (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
          twoStateOneAlgGx twoStateOneAlgGy 1 2).det ≠ 0) ∧
      ((heunPerfectSparsePencil (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
          twoStateOneAlgGx twoStateOneAlgGy 0 2).det =
        (2 : ℂ) ^ Fintype.card (Fin 1) * twoStateOneAlgGy.det *
          (heunPerfectDensePencil (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
            twoStateOneAlgGx twoStateOneAlgGy 0 2).det ∧
      (heunPerfectSparsePencil (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
          twoStateOneAlgGx twoStateOneAlgGy 1 2).det =
        (2 : ℂ) ^ Fintype.card (Fin 1) * twoStateOneAlgGy.det *
          (heunPerfectDensePencil (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
            twoStateOneAlgGx twoStateOneAlgGy 1 2).det ∧
      (heunPerfectSparsePencil (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
          twoStateOneAlgGx twoStateOneAlgGy 1 2).det ≠ 0) ∧
      ((delayDAESparsePencil twoStateOneAlgFx twoStateOneAlgFy twoStateOneAlgGx
          twoStateOneAlgGy (1 / 10 : ℝ) 1).det =
        (-1 : ℂ) ^ Fintype.card (Fin 1) * twoStateOneAlgGy.det *
          (delayDAEDensePencil twoStateOneAlgFx twoStateOneAlgFy twoStateOneAlgGx
            twoStateOneAlgGy (1 / 10 : ℝ) 1).det ∧
      twoStateOneAlgGy.det ≠ 0) := by
  have hgy := twoStateOneAlg_isUnit_gy
  refine ⟨⟨det_sparseDAEPencil_eq twoStateOneAlgFx twoStateOneAlgFy twoStateOneAlgGx
        twoStateOneAlgGy hgy 1, ?_⟩,
      ⟨det_heunExtrapSparsePencil_eq (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
        twoStateOneAlgGx twoStateOneAlgGy hgy 0 2,
      det_heunExtrapSparsePencil_eq (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
        twoStateOneAlgGx twoStateOneAlgGy hgy 1 2, ?_⟩,
      ⟨det_heunPerfectSparsePencil_eq (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
        twoStateOneAlgGx twoStateOneAlgGy hgy 0 2,
      det_heunPerfectSparsePencil_eq (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
        twoStateOneAlgGx twoStateOneAlgGy hgy 1 2, ?_⟩,
      ⟨det_delayDAESparsePencil_eq twoStateOneAlgFx twoStateOneAlgFy twoStateOneAlgGx
        twoStateOneAlgGy hgy (1 / 10 : ℝ) 1, hgy.ne_zero⟩⟩
  · rw [det_sparseDAEPencil_eq twoStateOneAlgFx twoStateOneAlgFy twoStateOneAlgGx
      twoStateOneAlgGy hgy 1, denseDAEPencil_def, twoStateOneAlg_schurStateMatrix]
    have hgy_det : twoStateOneAlgGy.det = -2 := by simp [twoStateOneAlgGy]
    have hd_det : ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        !![0, 1; -(3 / 2 : ℂ), -1]).det = 7 / 2 := by
      simp [Matrix.det_fin_two]
      norm_num
    rw [hgy_det, hd_det]
    norm_num
  · have hC2 : heunPolyMatrix (1 / 20 : ℂ) twoStateOneAlgFx 2 =
        !![(199 / 200 : ℂ), 19 / 400; -(19 / 200 : ℂ), 379 / 400] := by
      rw [heunPolyMatrix_def]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one, sq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoStateOneAlgFx] <;> norm_num
    rw [det_heunExtrapSparsePencil_eq (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
        twoStateOneAlgGx twoStateOneAlgGy hgy 1 2,
      heunExtrapDensePencil_def, hC2, twoStateOneAlg_schurStateMatrix]
    have hgy_det : twoStateOneAlgGy.det = -2 := by simp [twoStateOneAlgGy]
    have hd_det : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (1 + (2 * (1 / 20 : ℂ)) • (!![(199 / 200 : ℂ), 19 / 400; -(19 / 200 : ℂ), 379 / 400] *
          !![0, 1; -(3 / 2 : ℂ), -1]))).det ≠ 0 := by
      simp [Matrix.det_fin_two]
      norm_num
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by rw [hgy_det]; norm_num)) hd_det
  · have hC1 : heunPolyMatrix (1 / 20 : ℂ) twoStateOneAlgFx 1 =
        !![(1 : ℂ), 1 / 20; -(1 / 10 : ℂ), 19 / 20] := by
      rw [heunPolyMatrix_def]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoStateOneAlgFx] <;> norm_num
    have hC2 : heunPolyMatrix (1 / 20 : ℂ) twoStateOneAlgFx 2 =
        !![(199 / 200 : ℂ), 19 / 400; -(19 / 200 : ℂ), 379 / 400] := by
      rw [heunPolyMatrix_def]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one, sq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoStateOneAlgFx] <;> norm_num
    have hinv : twoStateOneAlgGy⁻¹ = !![-(1 / 2 : ℂ)] := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i
      fin_cases j
      simp [twoStateOneAlgGy]
    rw [det_heunPerfectSparsePencil_eq (1 / 20 : ℂ) twoStateOneAlgFx twoStateOneAlgFy
        twoStateOneAlgGx twoStateOneAlgGy hgy 1 2,
      heunPerfectDensePencil_def, heunPerfectCouplingMatrix_def, hC1, hC2, hinv,
      twoStateOneAlg_schurStateMatrix]
    have hgy_det : twoStateOneAlgGy.det = -2 := by simp [twoStateOneAlgGy]
    have hd_det :
        ((2 : ℂ) • (1 + (1 / 20 : ℂ) • (!![(1 : ℂ), 1 / 20; -(1 / 10 : ℂ), 19 / 20] *
            twoStateOneAlgFy * !![-(1 / 2 : ℂ)] * twoStateOneAlgGx)) -
          (1 + (2 * (1 / 20 : ℂ)) • (!![(199 / 200 : ℂ), 19 / 400; -(19 / 200 : ℂ), 379 / 400] *
            !![0, 1; -(3 / 2 : ℂ), -1]) +
            (1 / 20 : ℂ) • (!![(1 : ℂ), 1 / 20; -(1 / 10 : ℂ), 19 / 20] *
              twoStateOneAlgFy * !![-(1 / 2 : ℂ)] * twoStateOneAlgGx))).det ≠ 0 := by
      simp [Matrix.det_fin_two, twoStateOneAlgFy, twoStateOneAlgGx]
      norm_num
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by rw [hgy_det]; norm_num)) hd_det

end Papers.arxiv_2304_05955
