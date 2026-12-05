module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Mozaffari, Sikan Li, Zhao Zhang,
   Maryam Mehri Dehnavi, "MKOR: Momentum-Enabled Kronecker-Factor-Based Optimizer Using Rank-1
   Updates", arXiv:2306.01685 (v1), https://arxiv.org/abs/2306.01685. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01685.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef

/-!
# MKOR Positive-Definiteness, Stabilization, and Frobenius Gradient Rescaling

Formalization of Lemma 3.1, norm-based factor stabilization,
and Frobenius-norm preconditioned gradient rescaling for *MKOR: Momentum-Enabled
Kronecker-Factor-Based Optimizer Using Rank-1 Updates* (`arXiv:2306.01685v1`), proved under
standard Lean axioms inside `namespace Papers.arxiv_2306_01685`:

1. **Denominator Positivity and Non-Singularity (`src/numerical_stability.tex`,
   `src/appendix.tex` §8.14)**: for any positive-semidefinite `X` and `0 ≤ γ ≤ 1`,
   `1 ≤ mkorDenom γ X v` (`one_le_mkorDenom`), ensuring strict positivity (`mkorDenom_pos`),
   non-vanishing scalar division (`mkorDenom_ne_zero`), and nonnegativity/positivity of the rank-1
   update weight (`mkorCoeff_nonneg`, `mkorCoeff_pos`).
2. **Single-Step Factor Positivity and Lemma 3.1 (`src/background.tex`, `src/appendix.tex`
   §8.14)**: symmetry and positive-(semi)definiteness preservation for `kfacFactorUpdate`
   (`kfacFactorUpdate_isSymm`, `kfacFactorUpdate_posSemidef`, `kfacFactorUpdate_posDef`) and
   `mkorInvUpdate` (`mkorInvUpdate_zero_vec`, `mkorInvUpdate_one`, `mkorInvUpdate_isSymm`,
   `mkorInvUpdate_posSemidef`, `mkorInvUpdate_posDef`, `mkorInvUpdate_inv_posDef`), together with
   the `Fin 2` counterexample `exists_rankOne_term_not_posDef` for the rank-1 outer-product step.
3. **Norm-Based Stabilizer and Full Trajectory Positivity (`src/formulation.tex` Algorithm 1,
   `src/numerical_stability.tex` Lemma 3.1)**: symmetry and positive-(semi)definiteness of
   `normStabilize` (`normStabilize_one_zeta`, `normStabilize_one_matrix`, `normStabilize_isSymm`,
   `normStabilize_posSemidef`, `normStabilize_posDef`), and inductive positive-definiteness across
   all iterations `t : ℕ` for both `mkorInvSeq` (`mkorInvSeq_isSymm`, `mkorInvSeq_posDef`) and
   `mkorStabilizedInvSeq` (`mkorStabilizedInvSeq_isSymm`, `mkorStabilizedInvSeq_posDef`).
4. **Gradient Preconditioning and Frobenius Norm Rescaling (`src/formulation.tex` Algorithm 1,
   `src/appendix.tex` §8.7)**: identity initialization equivalence (`rescaleToNorm_self`,
   `mkorLayerDelta_one_one`), non-vanishing preconditioned gradients (`preconditionedGrad_ne_zero`,
   `mkorLayerDelta_ne_zero`), exact Frobenius norm preservation (`frobenius_norm_rescaleToNorm`,
   `frobenius_norm_mkorLayerDelta`), and strict Frobenius inner-product alignment with the raw
   gradient (`frobenius_inner_preconditionedGrad_pos`, `frobenius_inner_mkorLayerDelta_pos`).
5. **Multi-Step Non-Vacuity Witness**: `exists_mkor_fin_two_trajectory_witness` on `2 × 2` real
   matrices (`Fin 2`) with non-parallel rank-1 updates, active norm stabilization, off-diagonal
   coupling, exact Frobenius norm preservation, and strict descent alignment.

## Main declarations

* `Papers.arxiv_2306_01685.one_le_mkorDenom`, `Papers.arxiv_2306_01685.mkorDenom_pos`,
  `Papers.arxiv_2306_01685.mkorDenom_ne_zero`, `Papers.arxiv_2306_01685.mkorCoeff_nonneg`,
  `Papers.arxiv_2306_01685.mkorCoeff_pos`
* `Papers.arxiv_2306_01685.kfacFactorUpdate_isSymm`,
  `Papers.arxiv_2306_01685.kfacFactorUpdate_posSemidef`,
  `Papers.arxiv_2306_01685.kfacFactorUpdate_posDef`
* `Papers.arxiv_2306_01685.mkorInvUpdate_zero_vec`, `Papers.arxiv_2306_01685.mkorInvUpdate_one`,
  `Papers.arxiv_2306_01685.mkorInvUpdate_isSymm`,
  `Papers.arxiv_2306_01685.mkorInvUpdate_posSemidef`,
  `Papers.arxiv_2306_01685.mkorInvUpdate_posDef`,
  `Papers.arxiv_2306_01685.mkorInvUpdate_inv_posDef`,
  `Papers.arxiv_2306_01685.exists_rankOne_term_not_posDef`
* `Papers.arxiv_2306_01685.normStabilize_one_zeta`,
  `Papers.arxiv_2306_01685.normStabilize_one_matrix`,
  `Papers.arxiv_2306_01685.normStabilize_isSymm`,
  `Papers.arxiv_2306_01685.normStabilize_posSemidef`,
  `Papers.arxiv_2306_01685.normStabilize_posDef`,
  `Papers.arxiv_2306_01685.mkorInvSeq_isSymm`, `Papers.arxiv_2306_01685.mkorInvSeq_posDef`,
  `Papers.arxiv_2306_01685.mkorStabilizedInvSeq_isSymm`,
  `Papers.arxiv_2306_01685.mkorStabilizedInvSeq_posDef`
* `Papers.arxiv_2306_01685.rescaleToNorm_self`,
  `Papers.arxiv_2306_01685.mkorLayerDelta_one_one`,
  `Papers.arxiv_2306_01685.frobenius_inner_preconditionedGrad_pos`,
  `Papers.arxiv_2306_01685.preconditionedGrad_ne_zero`,
  `Papers.arxiv_2306_01685.frobenius_norm_rescaleToNorm`,
  `Papers.arxiv_2306_01685.frobenius_norm_mkorLayerDelta`,
  `Papers.arxiv_2306_01685.frobenius_inner_mkorLayerDelta_pos`,
  `Papers.arxiv_2306_01685.mkorLayerDelta_ne_zero`,
  `Papers.arxiv_2306_01685.exists_mkor_fin_two_trajectory_witness`

## Source correspondence

Formalizes `arXiv:2306.01685v1`:
* `src/background.tex` `\label{eq:left_factor_momentum}`, `\label{eq:right_factor_momentum}`:
  `kfacFactorUpdate_isSymm`, `kfacFactorUpdate_posSemidef`, `kfacFactorUpdate_posDef`
* `src/formulation.tex` `\label{alg:mkor}` (lines 36–37, 59–70, 134–136):
  `normStabilize_one_zeta`, `normStabilize_one_matrix`, `normStabilize_isSymm`,
  `normStabilize_posSemidef`, `normStabilize_posDef`, `rescaleToNorm_self`,
  `preconditionedGrad_ne_zero`, `frobenius_norm_rescaleToNorm`, `frobenius_norm_mkorLayerDelta`,
  `frobenius_inner_preconditionedGrad_pos`, `frobenius_inner_mkorLayerDelta_pos`,
  `mkorLayerDelta_ne_zero`
* `src/numerical_stability.tex` lines 20–26, `\label{leamma:positive_definite}`:
  `one_le_mkorDenom`, `mkorDenom_pos`, `mkorDenom_ne_zero`, `mkorCoeff_nonneg`, `mkorCoeff_pos`,
  `mkorInvSeq_isSymm`, `mkorInvSeq_posDef`, `mkorStabilizedInvSeq_isSymm`,
  `mkorStabilizedInvSeq_posDef`
* `src/appendix.tex` §8.7 line 207 and §8.14
  lines 380–397 (`\label{eq:rank1_factor_inversion}`, Equations (14)–(16)):
  `mkorLayerDelta_one_one`, `mkorInvUpdate_zero_vec`, `mkorInvUpdate_one`, `mkorInvUpdate_isSymm`,
  `mkorInvUpdate_posSemidef`, `mkorInvUpdate_posDef`, `mkorInvUpdate_inv_posDef`,
  `exists_rankOne_term_not_posDef`, `exists_mkor_fin_two_trajectory_witness`

## Formalization Notes

In `src/appendix.tex` §8.14 lines 392–396 (Equation (16), proof of Lemma 3.1), the proof states
that the rank-1 matrix
`J_{t-1}⁻¹ j jᵀ J_{t-1}⁻¹` satisfies `xᵀ J_{t-1}⁻¹ j jᵀ J_{t-1}⁻¹ x > 0` for all `x ≠ 0` and is
therefore positive definite. On dimensions `≥ 2`, a rank-1 matrix has a nontrivial kernel and is
only positive semidefinite (`exists_rankOne_term_not_posDef`); similarly, `jᵀ J_{t-1}⁻¹ j` in
Equation (15) (line 390) is `0` when `j = 0`. Because `γ J_{t-1}⁻¹` is strictly positive definite
for `0 < γ` and adding a nonnegative scalar multiple of a positive-semidefinite matrix to a
positive-definite matrix yields a positive-definite matrix (`PosDef.add_posSemidef`), the
conclusion of Lemma 3.1 holds unconditionally for all `0 < γ ≤ 1` and all vectors `j`
(`mkorInvUpdate_posDef`, `mkorInvUpdate_inv_posDef`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_01685

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Denominator Positivity and Rank-1 Update Coefficient -/

section DenominatorPositivity

variable {m : Type*} [Fintype m]

/-- Lower bound `1 ≤ mkorDenom γ X v` for any positive-semidefinite `X` and `0 ≤ γ ≤ 1`. -/
theorem one_le_mkorDenom {X : Matrix m m ℝ} (hX : X.PosSemidef) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (v : m → ℝ) :
    1 ≤ mkorDenom γ X v := by
  rw [mkorDenom_def]
  have hquad : 0 ≤ v ⬝ᵥ (X *ᵥ v) := by
    simpa using hX.dotProduct_mulVec_nonneg v
  have hγ : 0 ≤ γ * (1 - γ) := mul_nonneg hγ₀ (sub_nonneg.mpr hγ₁)
  linarith [mul_nonneg hγ hquad]

/-- Strict positivity `0 < mkorDenom γ X v` of MKOR's scalar denominator, valid for all vectors `v`
including `v = 0`. -/
theorem mkorDenom_pos {X : Matrix m m ℝ} (hX : X.PosSemidef) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (v : m → ℝ) :
    0 < mkorDenom γ X v :=
  lt_of_lt_of_le zero_lt_one (one_le_mkorDenom hX hγ₀ hγ₁ v)

/-- Non-vanishing of MKOR's scalar division denominator for positive-semidefinite `X` and
`0 ≤ γ ≤ 1`. -/
theorem mkorDenom_ne_zero {X : Matrix m m ℝ} (hX : X.PosSemidef) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (v : m → ℝ) :
    mkorDenom γ X v ≠ 0 :=
  (mkorDenom_pos hX hγ₀ hγ₁ v).ne'

/-- Nonnegativity of the rank-1 update scalar weight `(1 - γ) / (γ ^ 2 * mkorDenom γ X v)` when `X`
is positive semidefinite and `0 < γ ≤ 1` (with strictly positive denominator). -/
theorem mkorCoeff_nonneg {X : Matrix m m ℝ} (hX : X.PosSemidef) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (v : m → ℝ) :
    0 ≤ (1 - γ) / (γ ^ 2 * mkorDenom γ X v) := by
  have hden : 0 < γ ^ 2 * mkorDenom γ X v :=
    mul_pos (sq_pos_of_pos hγ₀) (mkorDenom_pos hX hγ₀.le hγ₁ v)
  exact div_nonneg (sub_nonneg.mpr hγ₁) hden.le

/-- Strict positivity of the rank-1 update scalar weight `(1 - γ) / (γ ^ 2 * mkorDenom γ X v)` when
`X` is positive semidefinite and `0 < γ < 1`. -/
theorem mkorCoeff_pos {X : Matrix m m ℝ} (hX : X.PosSemidef) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (v : m → ℝ) :
    0 < (1 - γ) / (γ ^ 2 * mkorDenom γ X v) :=
  div_pos (sub_pos.mpr hγ₁) (mul_pos (sq_pos_of_pos hγ₀) (mkorDenom_pos hX hγ₀.le hγ₁.le v))

end DenominatorPositivity

/-! ### 2. Single-Step Factor Positivity and Proof of Lemma 3.1 -/

section SingleStepPosDef

/-- Exponential moving average `kfacFactorUpdate γ M C` preserves matrix symmetry. -/
theorem kfacFactorUpdate_isSymm {m : Type*} {M C : Matrix m m ℝ}
    (hM : M.IsSymm) (hC : C.IsSymm) (γ : ℝ) :
    (kfacFactorUpdate γ M C).IsSymm := by
  rw [IsSymm.ext_iff] at hM hC ⊢
  intro i j
  simp [kfacFactorUpdate_apply, hM i j, hC i j]

/-- Exponential moving average `kfacFactorUpdate γ M C` preserves positive semidefiniteness for
`0 ≤ γ ≤ 1`. -/
theorem kfacFactorUpdate_posSemidef {m : Type*} {M C : Matrix m m ℝ}
    (hM : M.PosSemidef) (hC : C.PosSemidef) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    (kfacFactorUpdate γ M C).PosSemidef := by
  rw [kfacFactorUpdate_def]
  exact (hM.smul hγ₀).add (hC.smul (sub_nonneg.mpr hγ₁))

/-- Exponential moving average `kfacFactorUpdate γ M C` preserves positive definiteness whenever
`M` is positive definite, `C` is positive semidefinite, and `0 < γ ≤ 1`. -/
theorem kfacFactorUpdate_posDef {m : Type*} {M C : Matrix m m ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (kfacFactorUpdate γ M C).PosDef := by
  rw [kfacFactorUpdate_def]
  exact (hM.smul hγ₀).add_posSemidef (hC.smul (sub_nonneg.mpr hγ₁))

/-- At a zero rank-1 vector `v = 0`, `mkorInvUpdate γ X 0` reduces to scalar momentum `γ • X`. -/
@[simp, grind =]
theorem mkorInvUpdate_zero_vec {m : Type*} [Fintype m] (γ : ℝ) (X : Matrix m m ℝ) :
    mkorInvUpdate γ X 0 = γ • X := by
  ext i j
  simp [mkorInvUpdate_apply]

/-- At momentum `γ = 1`, `mkorInvUpdate 1 X v` leaves `X` unchanged. -/
@[simp, grind =]
theorem mkorInvUpdate_one {m : Type*} [Fintype m] (X : Matrix m m ℝ) (v : m → ℝ) :
    mkorInvUpdate 1 X v = X := by
  ext i j
  simp [mkorInvUpdate_apply]

/-- `mkorInvUpdate γ X v` preserves symmetry of `X`. -/
theorem mkorInvUpdate_isSymm {m : Type*} [Fintype m] {X : Matrix m m ℝ}
    (hX : X.IsSymm) (γ : ℝ) (v : m → ℝ) :
    (mkorInvUpdate γ X v).IsSymm := by
  rw [IsSymm.ext_iff] at hX ⊢
  intro i j
  simp [mkorInvUpdate_apply, hX i j, mul_comm ((X *ᵥ v) j)]

/-- Single-step positive-semidefiniteness preservation for `mkorInvUpdate γ X v` when `X` is
positive semidefinite and `0 < γ ≤ 1`. -/
theorem mkorInvUpdate_posSemidef {m : Type*} [Fintype m] {X : Matrix m m ℝ}
    (hX : X.PosSemidef) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (v : m → ℝ) :
    (mkorInvUpdate γ X v).PosSemidef := by
  rw [mkorInvUpdate_def]
  have houter : (vecMulVec (X *ᵥ v) (X *ᵥ v)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (X *ᵥ v)
  exact (hX.smul hγ₀.le).add (houter.smul (mkorCoeff_nonneg hX hγ₀ hγ₁ v))

/-- Single-step positive-definiteness preservation: if `X` is positive definite and `0 < γ ≤ 1`,
then `mkorInvUpdate γ X v` is positive definite for every vector `v : m → ℝ`. -/
theorem mkorInvUpdate_posDef {m : Type*} [Fintype m] {X : Matrix m m ℝ}
    (hX : X.PosDef) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (v : m → ℝ) :
    (mkorInvUpdate γ X v).PosDef := by
  rw [mkorInvUpdate_def]
  have houter : (vecMulVec (X *ᵥ v) (X *ᵥ v)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (X *ᵥ v)
  exact (hX.smul hγ₀).add_posSemidef (houter.smul (mkorCoeff_nonneg hX.posSemidef hγ₀ hγ₁ v))

/-- Inverse-factor formulation of single-step positive-definiteness preservation: for any
positive-definite factor `J : Matrix m m ℝ`, momentum `0 < γ ≤ 1`, and vector `j : m → ℝ`,
`mkorInvUpdate γ J⁻¹ j` is positive definite. -/
theorem mkorInvUpdate_inv_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {J : Matrix m m ℝ} (hJ : J.PosDef) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (j : m → ℝ) :
    (mkorInvUpdate γ J⁻¹ j).PosDef :=
  mkorInvUpdate_posDef hJ.inv hγ₀ hγ₁ j

/-- **Concrete `Fin 2` counterexample** showing that for `J = 1` (`J.PosDef`) and `j = ![1, 0]`
(`j ≠ 0`), the rank-1 matrix `J⁻¹ * vecMulVec j j * J⁻¹` is positive semidefinite (`PosSemidef`)
but not positive definite (`¬ PosDef`), because `![0, 1]` lies in its kernel. -/
theorem exists_rankOne_term_not_posDef :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2 → ℝ),
      J.PosDef ∧ j ≠ 0 ∧
        (J⁻¹ * vecMulVec j j * J⁻¹).PosSemidef ∧
        ¬ (J⁻¹ * vecMulVec j j * J⁻¹).PosDef := by
  refine ⟨1, ![1, 0], PosDef.one, ?_, ?_, ?_⟩
  · intro hj
    have h0 : (![(1 : ℝ), 0] : Fin 2 → ℝ) 0 = 0 := congr_fun hj 0
    norm_num at h0
  · rw [inv_one, Matrix.one_mul, Matrix.mul_one]
    simpa using posSemidef_vecMulVec_self_star (![(1 : ℝ), 0] : Fin 2 → ℝ)
  · rw [inv_one, Matrix.one_mul, Matrix.mul_one]
    intro hpd
    have hw : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have h1 : (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 = 0 := congr_fun h 1
      norm_num at h1
    have hpos := hpd.dotProduct_mulVec_pos hw
    simp [mulVec, dotProduct, vecMulVec_apply, Fin.sum_univ_two] at hpos

end SingleStepPosDef

/-! ### 3. Norm-Based Stabilizer and Full Trajectory Positivity (Lemma 3.1) -/

section TrajectoryPosDef

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- At mixing parameter `ζ = 1`, `normStabilize ε 1 X` leaves `X` unchanged regardless of `ε`. -/
@[simp, grind =]
theorem normStabilize_one_zeta (ε : ℝ) (X : Matrix m m ℝ) :
    normStabilize ε 1 X = X := by
  rw [normStabilize_def]
  split_ifs <;> simp

/-- The identity matrix `1` is a fixed point of `normStabilize ε ζ` for all `ε` and `ζ`. -/
@[simp, grind =]
theorem normStabilize_one_matrix (ε ζ : ℝ) :
    normStabilize ε ζ (1 : Matrix m m ℝ) = 1 := by
  rw [normStabilize_def]
  split_ifs
  · rw [← add_smul, add_sub_cancel, one_smul]
  · rfl

/-- `normStabilize ε ζ X` preserves symmetry of `X`. -/
theorem normStabilize_isSymm {X : Matrix m m ℝ} (hX : X.IsSymm) (ε ζ : ℝ) :
    (normStabilize ε ζ X).IsSymm := by
  rw [normStabilize_def]
  split_ifs
  · rw [IsSymm.ext_iff] at hX ⊢
    intro i j
    simp [hX i j, Matrix.one_apply, eq_comm]
  · exact hX

/-- `normStabilize ε ζ X` preserves positive semidefiniteness for `ζ ∈ Set.Icc 0 1`. -/
theorem normStabilize_posSemidef {X : Matrix m m ℝ} (hX : X.PosSemidef)
    {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) (ε : ℝ) :
    (normStabilize ε ζ X).PosSemidef := by
  rw [normStabilize_def]
  split_ifs
  · exact (hX.smul hζ.1).add (PosSemidef.one.smul (sub_nonneg.mpr hζ.2))
  · exact hX

/-- `normStabilize ε ζ X` preserves positive definiteness for every convex mixing parameter
`ζ ∈ Set.Icc 0 1` and threshold `ε : ℝ`. -/
theorem normStabilize_posDef {X : Matrix m m ℝ} (hX : X.PosDef)
    {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) (ε : ℝ) :
    (normStabilize ε ζ X).PosDef := by
  rw [normStabilize_def]
  split_ifs
  · rw [add_comm]
    exact PosDef.one.one_sub_smul_add_smul hX hζ
  · exact hX

/-- Every iterate `mkorInvSeq γ v t` of the unstabilized MKOR trajectory is symmetric. -/
theorem mkorInvSeq_isSymm (γ : ℝ) (v : ℕ → m → ℝ) (t : ℕ) :
    (mkorInvSeq γ v t).IsSymm := by
  induction t with
  | zero =>
      rw [mkorInvSeq_zero]
      exact isSymm_one
  | succ t ih =>
      rw [mkorInvSeq_succ]
      exact mkorInvUpdate_isSymm ih γ (v t)

/-- Initialized at the identity matrix `1`, every unstabilized MKOR inverse-factor iterate
`mkorInvSeq γ v t` is positive definite for `0 < γ ≤ 1`. -/
theorem mkorInvSeq_posDef {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (v : ℕ → m → ℝ) (t : ℕ) :
    (mkorInvSeq γ v t).PosDef := by
  induction t with
  | zero =>
      rw [mkorInvSeq_zero]
      exact PosDef.one
  | succ t ih =>
      rw [mkorInvSeq_succ]
      exact mkorInvUpdate_posDef ih hγ₀ hγ₁ (v t)

/-- Every iterate `mkorStabilizedInvSeq ε ζ γ v t` of the stabilized MKOR trajectory is symmetric.
-/
theorem mkorStabilizedInvSeq_isSymm (ε ζ γ : ℝ) (v : ℕ → m → ℝ) (t : ℕ) :
    (mkorStabilizedInvSeq ε ζ γ v t).IsSymm := by
  induction t with
  | zero =>
      rw [mkorStabilizedInvSeq_zero]
      exact isSymm_one
  | succ t ih =>
      rw [mkorStabilizedInvSeq_succ]
      exact mkorInvUpdate_isSymm (normStabilize_isSymm ih ε ζ) γ (v t)

/-- For `0 < γ ≤ 1`, `ζ ∈ Set.Icc 0 1`, and any threshold `ε : ℝ`, every stabilized inverse-factor
iterate `mkorStabilizedInvSeq ε ζ γ v t` is positive definite across all steps `t : ℕ`. -/
theorem mkorStabilizedInvSeq_posDef {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) (ε : ℝ) (v : ℕ → m → ℝ) (t : ℕ) :
    (mkorStabilizedInvSeq ε ζ γ v t).PosDef := by
  induction t with
  | zero =>
      rw [mkorStabilizedInvSeq_zero]
      exact PosDef.one
  | succ t ih =>
      rw [mkorStabilizedInvSeq_succ]
      exact mkorInvUpdate_posDef (normStabilize_posDef ih hζ ε) hγ₀ hγ₁ (v t)

end TrajectoryPosDef

/-! ### 4. Gradient Preconditioning, Frobenius Norm Rescaling, and Descent Alignment -/

section PreconditioningAndRescaling

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Rescaling any matrix `P` to its own Frobenius norm returns `P` unchanged. -/
@[simp, grind =]
theorem rescaleToNorm_self (P : Matrix m n ℝ) :
    rescaleToNorm P P = P := by
  by_cases hP : P = 0
  · subst hP
    exact rescaleToNorm_zero_left 0
  · rw [rescaleToNorm_def, div_self (norm_ne_zero_iff.mpr hP), one_smul]

/-- Initializing the left and right inverse factors at the identity matrices `1` makes MKOR's layer
update coincide identically with raw first-order gradients. -/
@[simp, grind =]
theorem mkorLayerDelta_one_one [DecidableEq m] [DecidableEq n] (isSecondOrder : Bool)
    (grad : Matrix m n ℝ) :
    mkorLayerDelta isSecondOrder (1 : Matrix m m ℝ) (1 : Matrix n n ℝ) grad = grad := by
  cases isSecondOrder <;> simp

/-- Strict Frobenius inner-product alignment of the unrescaled preconditioned gradient: for
positive-definite `Linv` and `Rinv` and any nonzero gradient `grad ≠ 0`,
`0 < ⟪grad, Linv * grad * Rinv⟫_ℝ`. -/
theorem frobenius_inner_preconditionedGrad_pos {Linv : Matrix m m ℝ} {Rinv : Matrix n n ℝ}
    (hL : Linv.PosDef) (hR : Rinv.PosDef) {grad : Matrix m n ℝ} (hgrad : grad ≠ 0) :
    0 < ⟪grad, Linv * grad * Rinv⟫_ℝ := by
  have hvec : grad.vec ≠ 0 := vec_eq_zero_iff.not.mpr hgrad
  have hgradH : gradᴴ = gradᵀ := rfl
  have hRsymm : Rinvᵀ = Rinv := hR.isHermitian.eq
  have hinner : ⟪grad, Linv * grad * Rinv⟫_ℝ =
      grad.vec ⬝ᵥ ((Rinv ⊗ₖ Linv) *ᵥ grad.vec) := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, hgradH, ← vec_dotProduct_vec,
      kronecker_mulVec_vec, hRsymm]
  rw [hinner]
  simpa using (hR.kronecker hL).dotProduct_mulVec_pos hvec

/-- Preconditioning a nonzero gradient `grad ≠ 0` by positive-definite left and right inverse
factors `Linv` and `Rinv` produces a nonzero matrix `Linv * grad * Rinv ≠ 0`. -/
theorem preconditionedGrad_ne_zero {Linv : Matrix m m ℝ} {Rinv : Matrix n n ℝ}
    (hL : Linv.PosDef) (hR : Rinv.PosDef) {grad : Matrix m n ℝ} (hgrad : grad ≠ 0) :
    Linv * grad * Rinv ≠ 0 := by
  have hpos := frobenius_inner_preconditionedGrad_pos hL hR hgrad
  intro hzero
  rw [hzero, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- Frobenius-norm preservation of `rescaleToNorm target P` for any nonzero direction `P ≠ 0`. -/
theorem frobenius_norm_rescaleToNorm (target : Matrix m n ℝ) {P : Matrix m n ℝ} (hP : P ≠ 0) :
    ‖rescaleToNorm target P‖ = ‖target‖ := by
  rw [rescaleToNorm_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg target) (norm_nonneg P)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hP)]

/-- **Exact Frobenius-norm preservation of `mkorLayerDelta`**: for positive-definite `Linv` and
`Rinv`, `‖mkorLayerDelta isSecondOrder Linv Rinv grad‖ = ‖grad‖` holds unconditionally for all
`grad` (including `grad = 0`) and both second-order and first-order layers. -/
theorem frobenius_norm_mkorLayerDelta (isSecondOrder : Bool)
    {Linv : Matrix m m ℝ} {Rinv : Matrix n n ℝ} (hL : Linv.PosDef) (hR : Rinv.PosDef)
    (grad : Matrix m n ℝ) :
    ‖mkorLayerDelta isSecondOrder Linv Rinv grad‖ = ‖grad‖ := by
  cases isSecondOrder with
  | false => rw [mkorLayerDelta_false]
  | true =>
      rw [mkorLayerDelta_true]
      by_cases hgrad : grad = 0
      · subst hgrad
        simp
      · exact frobenius_norm_rescaleToNorm grad (preconditionedGrad_ne_zero hL hR hgrad)

/-- **Strict first-order descent alignment of `mkorLayerDelta`**: for positive-definite `Linv` and
`Rinv` and any nonzero gradient `grad ≠ 0`, the rescaled MKOR direction has strictly positive
Frobenius inner product with `grad`. -/
theorem frobenius_inner_mkorLayerDelta_pos (isSecondOrder : Bool)
    {Linv : Matrix m m ℝ} {Rinv : Matrix n n ℝ} (hL : Linv.PosDef) (hR : Rinv.PosDef)
    {grad : Matrix m n ℝ} (hgrad : grad ≠ 0) :
    0 < ⟪grad, mkorLayerDelta isSecondOrder Linv Rinv grad⟫_ℝ := by
  cases isSecondOrder with
  | false =>
      rw [mkorLayerDelta_false, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  | true =>
      let P := Linv * grad * Rinv
      have hP : P ≠ 0 := preconditionedGrad_ne_zero hL hR hgrad
      have hsmul : ⟪grad, (‖grad‖ / ‖P‖) • P⟫_ℝ = (‖grad‖ / ‖P‖) * ⟪grad, P⟫_ℝ := by
        simp only [frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [mkorLayerDelta_true, rescaleToNorm_def, hsmul]
      exact mul_pos (div_pos (norm_pos_iff.mpr hgrad) (norm_pos_iff.mpr hP))
        (frobenius_inner_preconditionedGrad_pos hL hR hgrad)

/-- For positive-definite `Linv` and `Rinv`, `mkorLayerDelta isSecondOrder Linv Rinv grad` is
nonzero whenever `grad ≠ 0`. -/
theorem mkorLayerDelta_ne_zero (isSecondOrder : Bool)
    {Linv : Matrix m m ℝ} {Rinv : Matrix n n ℝ} (hL : Linv.PosDef) (hR : Rinv.PosDef)
    {grad : Matrix m n ℝ} (hgrad : grad ≠ 0) :
    mkorLayerDelta isSecondOrder Linv Rinv grad ≠ 0 := by
  rw [← norm_ne_zero_iff, frobenius_norm_mkorLayerDelta isSecondOrder hL hR grad]
  exact norm_ne_zero_iff.mpr hgrad

end PreconditioningAndRescaling

/-! ### 5. Multi-Step `Fin 2` Trajectory Non-Vacuity Witness -/

/-- **Intended-domain `2 × 2` multi-step non-vacuity witness**: concrete 2-step stabilized MKOR
trajectory on `Matrix (Fin 2) (Fin 2) ℝ` with `γ = 1 / 2`, `ζ = 1 / 2`, `ε = 3 / 4`, non-parallel
rank-1 vectors `v 0 = ![1, 1]` and `v 1 = ![1, -1]`, and non-symmetric nonzero gradient `grad`,
exhibiting positive definiteness, off-diagonal coupling, active `normStabilize` damping
(`ε < (mkorStabilizedInvSeq ε ζ γ v 1).maxNorm`), exact Frobenius norm preservation, and strict
Frobenius inner-product alignment. -/
theorem exists_mkor_fin_two_trajectory_witness :
    ∃ (ε ζ γ : ℝ) (v : ℕ → Fin 2 → ℝ) (grad : Matrix (Fin 2) (Fin 2) ℝ),
      0 < γ ∧ γ < 1 ∧ ζ ∈ Set.Icc 0 1 ∧ 0 < ε ∧ grad ≠ 0 ∧
        (mkorStabilizedInvSeq ε ζ γ v 2).PosDef ∧
        (mkorStabilizedInvSeq ε ζ γ v 1) 0 1 ≠ 0 ∧
        ε < (mkorStabilizedInvSeq ε ζ γ v 1).maxNorm ∧
        ‖mkorLayerDelta true (mkorStabilizedInvSeq ε ζ γ v 2)
          (mkorStabilizedInvSeq ε ζ γ v 1) grad‖ = ‖grad‖ ∧
        0 < ⟪grad, mkorLayerDelta true (mkorStabilizedInvSeq ε ζ γ v 2)
          (mkorStabilizedInvSeq ε ζ γ v 1) grad⟫_ℝ := by
  let v : ℕ → Fin 2 → ℝ
    | 0 => ![1, 1]
    | _ + 1 => ![1, -1]
  let grad : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![-1, 3]]
  have hγ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hζ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hgrad : grad ≠ 0 := by
    intro h
    have h00 : grad 0 0 = 0 := congr_fun₂ h 0 0
    simp [grad] at h00
  have hpd1 : (mkorStabilizedInvSeq (3 / 4) (1 / 2) (1 / 2) v 1).PosDef :=
    mkorStabilizedInvSeq_posDef hγ₀ hγ₁.le hζ (3 / 4) v 1
  have hpd2 : (mkorStabilizedInvSeq (3 / 4) (1 / 2) (1 / 2) v 2).PosDef :=
    mkorStabilizedInvSeq_posDef hγ₀ hγ₁.le hζ (3 / 4) v 2
  have hS1_00 : mkorStabilizedInvSeq (3 / 4) (1 / 2) (1 / 2) v 1 0 0 = 11 / 6 := by
    simp [mkorStabilizedInvSeq_succ, mkorStabilizedInvSeq_zero, normStabilize_one_matrix,
      mkorInvUpdate_apply, mkorDenom_def, mulVec, dotProduct, Fin.sum_univ_two, v]
    norm_num
  have hS1_01 : mkorStabilizedInvSeq (3 / 4) (1 / 2) (1 / 2) v 1 0 1 = 4 / 3 := by
    simp [mkorStabilizedInvSeq_succ, mkorStabilizedInvSeq_zero, normStabilize_one_matrix,
      mkorInvUpdate_apply, mkorDenom_def, mulVec, dotProduct, Fin.sum_univ_two, v]
    norm_num
  refine ⟨3 / 4, 1 / 2, 1 / 2, v, grad, hγ₀, hγ₁, hζ, by norm_num, hgrad, hpd2, ?_, ?_, ?_, ?_⟩
  · rw [hS1_01]
    norm_num
  · have hle := abs_apply_le_maxNorm (mkorStabilizedInvSeq (3 / 4) (1 / 2) (1 / 2) v 1) 0 0
    rw [hS1_00] at hle
    linarith [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 6)]
  · exact frobenius_norm_mkorLayerDelta true hpd2 hpd1 grad
  · exact frobenius_inner_mkorLayerDelta_pos true hpd2 hpd1 hgrad

end Papers.arxiv_2306_01685
