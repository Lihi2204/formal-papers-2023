module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J Brust, Philip E Gill, "An
   $LDL^T$ Trust-Region Quasi-Newton Method", arXiv:2312.06884 (v1),
   https://arxiv.org/abs/2312.06884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# Phase-2 Conjugate Gradient, Shift Backtracking, Complexity, and Performance Profiles

Formalization of Sections 2.4–2.6, Section 3.1, and Section 5 of Johannes J. Brust and
Philip E. Gill, *"An $LDL^T$ Trust-Region Quasi-Newton Method"*, `arXiv:2312.06884v1`, under
standard Lean axioms.

## Main declarations

- **Phase-2 operator & CG**: `phaseTwoOp`, `phaseTwoOp_isHermitian`, `phaseTwoOp_posSemidef`,
  `phaseTwoOp_posDef`, `phaseTwoOp_posDef_of_pos_shift`, `phaseTwo_direct_equiv`,
  `phaseTwo_inverse_equiv`, `phaseTwo_cg_exact_of_posDef`, `phaseTwo_cg_exact_of_card_le`,
  `phaseTwo_cg_energyNorm_le_chebyshev_of_posDef`, `phaseTwo_cg_energyNorm_le_chebyshev`,
  `phaseTwo_cg_energyNorm_le_l2CondNumber_of_posDef`, `phaseTwo_cg_energyNorm_le_l2CondNumber`,
  `phaseTwo_dotProduct_neg`, `phaseTwo_trQuadModel_neg`.
- **Shift backtracking**: `shiftedStep`, `shiftedStep_solves_of_posDef`, `shiftedStep_solves`,
  `shiftedStep_zero`, `continuousOn_shiftedStep`, `tendsto_shiftedStep_nhdsWithin_zero`,
  `tendsto_shiftedStep_geom`, `backtrackShiftLoop`, `backtrackShift`, `backtrackShift_shift_eq`,
  `backtrackShift_shift_nonneg`, `backtrackShift_step_eq`, `backtrackShift_decreases`,
  `backtrackShift_le_accepted`, `backtrackShift_idx_le`.
- **Complexity & profiles**: `alg2Mults`, `alg3Mults`, `alg4Mults`, `alg2Mults_eq`,
  `alg4Mults_eq`, `alg4Mults_isBigO_sq`, `alg2Mults_printed_factoring_ne`, `extPerfRatio`,
  `extPerfRatio_pos`, `extPerfRatio_le_one_iff`, `extPerfRatio_lt_one_iff`, `extPerfProfile`,
  `extPerfProfile_nonneg`, `extPerfProfile_le_one`, `monotone_extPerfProfile`,
  `extPerfProfile_eq_one_of_le`, `exists_extPerfProfile_eq_one`,
  `exists_phaseTwo_backtrack_fin_two`.

## Source correspondence

- `article.tex` (`arXiv:2312.06884v1`):
  - Section 2.4 (`\label{sec:phase2}`, `\label{eq:cg1}`–`\label{eq:cg3}`) &
    Section 2.6 (`\label{sec:qn}`, `\label{eq:phase2T1}`–`\label{eq:phase2T3}`):
    `phaseTwoOp`, `phaseTwoOp_posDef`, `phaseTwoOp_posDef_of_pos_shift`, `phaseTwo_direct_equiv`,
    `phaseTwo_inverse_equiv`, `phaseTwo_cg_exact_of_posDef`, `phaseTwo_cg_exact_of_card_le`,
    `phaseTwo_cg_energyNorm_le_chebyshev_of_posDef`, `phaseTwo_cg_energyNorm_le_chebyshev`,
    `phaseTwo_cg_energyNorm_le_l2CondNumber_of_posDef`, `phaseTwo_cg_energyNorm_le_l2CondNumber`,
    `phaseTwo_dotProduct_neg`, `phaseTwo_trQuadModel_neg`.
  - Section 2.5 (`\label{sec:backtrack}`, Algorithm 3):
    `shiftedStep`, `shiftedStep_solves`, `shiftedStep_zero`, `tendsto_shiftedStep_geom`,
    `backtrackShift`, `backtrackShift_decreases`, `backtrackShift_le_accepted`.
  - Section 3.1:
    `alg2Mults`, `alg3Mults`, `alg4Mults`, `alg2Mults_eq`, `alg4Mults_eq`, `alg4Mults_isBigO_sq`,
    `alg2Mults_printed_factoring_ne`.
  - Section 5 (extended performance profiles, lines 900–911):
    `extPerfRatio`, `extPerfRatio_pos`, `extPerfRatio_le_one_iff`, `extPerfRatio_lt_one_iff`,
    `extPerfProfile`, `extPerfProfile_nonneg`, `extPerfProfile_le_one`, `monotone_extPerfProfile`,
    `extPerfProfile_eq_one_of_le`, `exists_extPerfProfile_eq_one`.

## Formalization Notes

In `arXiv:2312.06884v1`, Section 3.1 (line 555 of `article.tex`), `(1 / 2) n² + iAlg2 * ((1 / 2) n²
+ n²)` is factored as `(1 / 2) * (3 + iAlg2) * n²` rather than `(1 / 2) * (1 + 3 * iAlg2) * n²`.
`alg2Mults_eq`, `alg4Mults_eq`, and `alg2Mults_printed_factoring_ne` record the exact factoring
while confirming the `O(n²)` complexity conclusion (`alg4Mults_isBigO_sq`).
-/

public section

namespace Papers.arxiv_2312_06884

open Asymptotics Filter Matrix Optimization Set
open scoped Topology

section PhaseTwoSystem

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The symmetric preconditioned operator `diagonal d + σ • (Tᵀ * T)` for inverse triangular
factor `T`, diagonal entries `d`, and scalar shift `σ`. -/
def phaseTwoOp (T : Matrix m m ℝ) (d : m → ℝ) (σ : ℝ) : Matrix m m ℝ :=
  Matrix.diagonal d + σ • (Tᵀ * T)

lemma phaseTwoOp_def (T : Matrix m m ℝ) (d : m → ℝ) (σ : ℝ) :
    phaseTwoOp T d σ = Matrix.diagonal d + σ • (Tᵀ * T) := by rfl

@[simp, grind =]
lemma phaseTwoOp_zero_shift (T : Matrix m m ℝ) (d : m → ℝ) :
    phaseTwoOp T d 0 = Matrix.diagonal d := by simp [phaseTwoOp]

@[simp, grind =]
lemma phaseTwoOp_zero_factor (d : m → ℝ) (σ : ℝ) :
    phaseTwoOp (0 : Matrix m m ℝ) d σ = Matrix.diagonal d := by simp [phaseTwoOp]

/-- The operator `phaseTwoOp T d σ` is symmetric (`IsHermitian`) for every `T`, `d`, and `σ`. -/
theorem phaseTwoOp_isHermitian (T : Matrix m m ℝ) (d : m → ℝ) (σ : ℝ) :
    (phaseTwoOp T d σ).IsHermitian := by
  simp [phaseTwoOp, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The operator `phaseTwoOp T d σ` is positive semidefinite whenever `d ≥ 0` and `σ ≥ 0`. -/
theorem phaseTwoOp_posSemidef (T : Matrix m m ℝ) {d : m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {σ : ℝ} (hσ : 0 ≤ σ) : (phaseTwoOp T d σ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (phaseTwoOp_isHermitian T d σ) fun x ↦ ?_
  have hdiag := (Matrix.posSemidef_diagonal_iff.mpr hd).dotProduct_mulVec_nonneg x
  have hpg : (Tᵀ * T).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self T
  rw [phaseTwoOp_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  exact add_nonneg hdiag (mul_nonneg hσ (hpg.dotProduct_mulVec_nonneg x))

/-- The operator `phaseTwoOp T d σ` is positive definite whenever `d > 0` and `σ ≥ 0`. -/
theorem phaseTwoOp_posDef (T : Matrix m m ℝ) {d : m → ℝ} (hd : ∀ i, 0 < d i)
    {σ : ℝ} (hσ : 0 ≤ σ) : (phaseTwoOp T d σ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (phaseTwoOp_isHermitian T d σ) fun x hx ↦ ?_
  have hdiag := (Matrix.posDef_diagonal_iff.mpr hd).dotProduct_mulVec_pos hx
  have hpg : (Tᵀ * T).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self T
  rw [phaseTwoOp_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  linarith [mul_nonneg hσ (hpg.dotProduct_mulVec_nonneg x)]

/-- The operator `phaseTwoOp T d σ` is positive definite whenever `d ≥ 0`, `σ > 0`, and `T` is
invertible. -/
theorem phaseTwoOp_posDef_of_pos_shift {T : Matrix m m ℝ} (hT : IsUnit T)
    {d : m → ℝ} (hd : ∀ i, 0 ≤ d i) {σ : ℝ} (hσ : 0 < σ) :
    (phaseTwoOp T d σ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (phaseTwoOp_isHermitian T d σ) fun x hx ↦ ?_
  have hdiag := (Matrix.posSemidef_diagonal_iff.mpr hd).dotProduct_mulVec_nonneg x
  have hTx : T *ᵥ x ≠ 0 := by
    intro hzero
    obtain ⟨u, rfl⟩ := hT
    apply hx
    calc
      x = ((↑u⁻¹ : Matrix m m ℝ) * (↑u : Matrix m m ℝ)) *ᵥ x := by simp
      _ = (↑u⁻¹ : Matrix m m ℝ) *ᵥ ((↑u : Matrix m m ℝ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  have hgram : 0 < star x ⬝ᵥ ((Tᵀ * T) *ᵥ x) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← star_trivial (T *ᵥ x)]
    exact Matrix.dotProduct_star_self_pos_iff.mpr hTx
  rw [phaseTwoOp_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  linarith [mul_pos hσ hgram]

private lemma factor_shifted_eq_mul_phaseTwoOp {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    (d : m → ℝ) (σ : ℝ) :
    L * Matrix.diagonal d * Lᵀ + σ • (1 : Matrix m m ℝ) = L * phaseTwoOp T d σ * Lᵀ := by
  have hTL : T * Lᵀ = 1 := mul_eq_one_comm.mp hLT
  have hL_Tt : L * Tᵀ = 1 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congr_arg Matrix.transpose hTL
  rw [phaseTwoOp_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  calc
    (1 : Matrix m m ℝ) = (L * Tᵀ) * (T * Lᵀ) := by rw [hL_Tt, hTL, Matrix.mul_one]
    _ = L * (Tᵀ * T) * Lᵀ := by simp only [Matrix.mul_assoc]

/-- Direct three-step equivalence: when `Lᵀ * T = 1`, `s` solves
`(L * diagonal d * Lᵀ + σ • 1) *ᵥ s = -g` if and only if there exist `h` and `v` solving
`L *ᵥ h = -g`, `phaseTwoOp T d σ *ᵥ v = h`, and `Lᵀ *ᵥ s = v`. -/
theorem phaseTwo_direct_equiv {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    (d g : m → ℝ) (σ : ℝ) (s : m → ℝ) :
    (L * Matrix.diagonal d * Lᵀ + σ • (1 : Matrix m m ℝ)) *ᵥ s = -g ↔
      ∃ h v : m → ℝ, L *ᵥ h = -g ∧ phaseTwoOp T d σ *ᵥ v = h ∧ Lᵀ *ᵥ s = v := by
  rw [factor_shifted_eq_mul_phaseTwoOp hLT d σ]
  refine ⟨fun hs ↦ ⟨phaseTwoOp T d σ *ᵥ (Lᵀ *ᵥ s), Lᵀ *ᵥ s, ?_, rfl, rfl⟩, ?_⟩
  · simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hs
  · rintro ⟨h, v, hh, hv, hs⟩
    calc
      (L * phaseTwoOp T d σ * Lᵀ) *ᵥ s = L *ᵥ (phaseTwoOp T d σ *ᵥ (Lᵀ *ᵥ s)) := by
        simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = -g := by rw [hs, hv, hh]

/-- Inverse three-step equivalence: when `Lᵀ * T = 1`, `s` solves
`(L * diagonal d * Lᵀ + σ • 1) *ᵥ s = -g` if and only if there exist `h` and `v` solving
`h = -(Tᵀ *ᵥ g)`, `phaseTwoOp T d σ *ᵥ v = h`, and `s = T *ᵥ v`. -/
theorem phaseTwo_inverse_equiv {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    (d g : m → ℝ) (σ : ℝ) (s : m → ℝ) :
    (L * Matrix.diagonal d * Lᵀ + σ • (1 : Matrix m m ℝ)) *ᵥ s = -g ↔
      ∃ h v : m → ℝ, h = -(Tᵀ *ᵥ g) ∧ phaseTwoOp T d σ *ᵥ v = h ∧ s = T *ᵥ v := by
  have hTL : T * Lᵀ = 1 := mul_eq_one_comm.mp hLT
  have hL_Tt : L * Tᵀ = 1 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congr_arg Matrix.transpose hTL
  have hLTt : Tᵀ * L = 1 := mul_eq_one_comm.mp hL_Tt
  rw [phaseTwo_direct_equiv hLT d g σ s]
  constructor
  · rintro ⟨h, v, hh, hv, hs⟩
    refine ⟨h, v, ?_, hv, ?_⟩
    · calc
        h = (Tᵀ * L) *ᵥ h := by rw [hLTt, Matrix.one_mulVec]
        _ = Tᵀ *ᵥ (L *ᵥ h) := by rw [Matrix.mulVec_mulVec]
        _ = -(Tᵀ *ᵥ g) := by rw [hh, Matrix.mulVec_neg]
    · calc
        s = (T * Lᵀ) *ᵥ s := by rw [hTL, Matrix.one_mulVec]
        _ = T *ᵥ v := by rw [← Matrix.mulVec_mulVec, hs]
  · rintro ⟨h, v, hh, hv, hs⟩
    refine ⟨h, v, ?_, hv, ?_⟩
    · calc
        L *ᵥ h = -(L *ᵥ (Tᵀ *ᵥ g)) := by rw [hh, Matrix.mulVec_neg]
        _ = -g := by rw [Matrix.mulVec_mulVec, hL_Tt, Matrix.one_mulVec]
    · rw [hs, Matrix.mulVec_mulVec, hLT, Matrix.one_mulVec]

end PhaseTwoSystem

section PhaseTwoCG

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Finite termination of Conjugate Gradient for any positive definite `phaseTwoOp T d σ`: running
`Matrix.cgIterate` from `0` for at least `Fintype.card m` iterations solves
`(L * diagonal d * Lᵀ + σ • 1) *ᵥ s_j = -g`. -/
theorem phaseTwo_cg_exact_of_posDef {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d : m → ℝ} {σ : ℝ} (hpd : (phaseTwoOp T d σ).PosDef) (g : m → ℝ)
    {j : ℕ} (hj : Fintype.card m ≤ j) :
    let A := phaseTwoOp T d σ; let h : EuclideanSpace ℝ m := WithLp.toLp 2 (-(Tᵀ *ᵥ g))
    (L * Matrix.diagonal d * Lᵀ + σ • (1 : Matrix m m ℝ)) *ᵥ
      (T *ᵥ (A.cgIterate h 0 j).ofLp) = -g := by
  intro A h
  have hv_eq : A.cgIterate h 0 j = A⁻¹.toEuclideanLin h :=
    Matrix.cgIterate_eq_of_card_le hpd h 0 hj
  rw [phaseTwo_inverse_equiv hLT d g σ _]
  refine ⟨-(Tᵀ *ᵥ g), (A.cgIterate h 0 j).ofLp, rfl, ?_, rfl⟩
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hpd.isUnit
  have hv_ofLp : (A.cgIterate h 0 j).ofLp = A⁻¹ *ᵥ (-(Tᵀ *ᵥ g)) := by rw [hv_eq]; rfl
  rw [hv_ofLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- Finite termination of Conjugate Gradient on `phaseTwoOp T d σ` when `d > 0` and `σ ≥ 0`. -/
theorem phaseTwo_cg_exact_of_card_le {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d : m → ℝ} (hd : ∀ i, 0 < d i) {σ : ℝ} (hσ : 0 ≤ σ) (g : m → ℝ)
    {j : ℕ} (hj : Fintype.card m ≤ j) :
    let A := phaseTwoOp T d σ; let h : EuclideanSpace ℝ m := WithLp.toLp 2 (-(Tᵀ *ᵥ g))
    (L * Matrix.diagonal d * Lᵀ + σ • (1 : Matrix m m ℝ)) *ᵥ
      (T *ᵥ (A.cgIterate h 0 j).ofLp) = -g :=
  phaseTwo_cg_exact_of_posDef hLT (phaseTwoOp_posDef T hd hσ) g hj

/-- Chebyshev energy-norm convergence bound for Conjugate Gradient on any positive definite
`phaseTwoOp T d σ` whose eigenvalues lie in `[μ, Lbound]`. -/
theorem phaseTwo_cg_energyNorm_le_chebyshev_of_posDef {T : Matrix m m ℝ} {d : m → ℝ} {σ : ℝ}
    (hpd : (phaseTwoOp T d σ).PosDef) (g : m → ℝ) {μ Lbound : ℝ} (hμ : 0 < μ) (hμL : μ ≤ Lbound)
    (heig : ∀ i : m, Matrix.IsHermitian.eigenvalues hpd.isHermitian i ∈ Set.Icc μ Lbound)
    (j : ℕ) :
    let A := phaseTwoOp T d σ; let h : EuclideanSpace ℝ m := WithLp.toLp 2 (-(Tᵀ *ᵥ g))
    let v_star := A⁻¹.toEuclideanLin h; let κ := Lbound / μ
    A.energyNorm (A.cgIterate h 0 j - v_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ j * A.energyNorm (0 - v_star) :=
  Matrix.energyNorm_cgIterate_sub_le_chebyshev hpd hμ hμL heig
    (WithLp.toLp 2 (-(Tᵀ *ᵥ g))) 0 j

/-- Chebyshev energy-norm convergence bound for Conjugate Gradient on `phaseTwoOp T d σ` when
`d > 0` and `σ ≥ 0`. -/
theorem phaseTwo_cg_energyNorm_le_chebyshev (T : Matrix m m ℝ) {d : m → ℝ}
    (hd : ∀ i, 0 < d i) {σ : ℝ} (hσ : 0 ≤ σ) (g : m → ℝ) {μ Lbound : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ Lbound)
    (heig : ∀ i : m,
      Matrix.IsHermitian.eigenvalues (phaseTwoOp_posDef T hd hσ).isHermitian i ∈ Set.Icc μ Lbound)
    (j : ℕ) :
    let A := phaseTwoOp T d σ; let h : EuclideanSpace ℝ m := WithLp.toLp 2 (-(Tᵀ *ᵥ g))
    let v_star := A⁻¹.toEuclideanLin h; let κ := Lbound / μ
    A.energyNorm (A.cgIterate h 0 j - v_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ j * A.energyNorm (0 - v_star) :=
  phaseTwo_cg_energyNorm_le_chebyshev_of_posDef (phaseTwoOp_posDef T hd hσ) g hμ hμL heig j

/-- Spectral condition-number energy-norm convergence bound for Conjugate Gradient on any positive
definite `phaseTwoOp T d σ` in terms of `(phaseTwoOp T d σ).l2CondNumber`. -/
theorem phaseTwo_cg_energyNorm_le_l2CondNumber_of_posDef [Nonempty m] {T : Matrix m m ℝ}
    {d : m → ℝ} {σ : ℝ} (hpd : (phaseTwoOp T d σ).PosDef) (g : m → ℝ) (j : ℕ) :
    let A := phaseTwoOp T d σ; let h : EuclideanSpace ℝ m := WithLp.toLp 2 (-(Tᵀ *ᵥ g))
    let v_star := A⁻¹.toEuclideanLin h
    A.energyNorm (A.cgIterate h 0 j - v_star) ≤
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ j *
        A.energyNorm (0 - v_star) :=
  Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hpd (WithLp.toLp 2 (-(Tᵀ *ᵥ g))) 0 j

/-- Spectral condition-number energy-norm convergence bound for Conjugate Gradient on
`phaseTwoOp T d σ` when `d > 0` and `σ ≥ 0`. -/
theorem phaseTwo_cg_energyNorm_le_l2CondNumber [Nonempty m] (T : Matrix m m ℝ) {d : m → ℝ}
    (hd : ∀ i, 0 < d i) {σ : ℝ} (hσ : 0 ≤ σ) (g : m → ℝ) (j : ℕ) :
    let A := phaseTwoOp T d σ; let h : EuclideanSpace ℝ m := WithLp.toLp 2 (-(Tᵀ *ᵥ g))
    let v_star := A⁻¹.toEuclideanLin h
    A.energyNorm (A.cgIterate h 0 j - v_star) ≤
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ j *
        A.energyNorm (0 - v_star) :=
  phaseTwo_cg_energyNorm_le_l2CondNumber_of_posDef (phaseTwoOp_posDef T hd hσ) g j

private lemma factored_posDef {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d : m → ℝ} (hd : ∀ i, 0 < d i) : (L * Matrix.diagonal d * Lᵀ).PosDef := by
  have hL_unit : IsUnit Lᵀ := ⟨⟨Lᵀ, T, hLT, mul_eq_one_comm.mp hLT⟩, rfl⟩
  have hconj :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hL_unit).mpr (Matrix.posDef_diagonal_iff.mpr hd)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, Matrix.mul_assoc] using hconj

/-- Strict gradient descent: when `Lᵀ * T = 1`, `d > 0`, `σ ≥ 0`, and `g ≠ 0`, every solution of
`(L * diagonal d * Lᵀ + σ • 1) *ᵥ s = -g` satisfies `g ⬝ᵥ s < 0`. -/
theorem phaseTwo_dotProduct_neg {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d : m → ℝ} (hd : ∀ i, 0 < d i) {σ : ℝ} (hσ : 0 ≤ σ) {g s : m → ℝ} (hg : g ≠ 0)
    (hs : (L * Matrix.diagonal d * Lᵀ + σ • (1 : Matrix m m ℝ)) *ᵥ s = -g) :
    dotProduct g s < 0 := by
  set B := L * Matrix.diagonal d * Lᵀ
  have hs_ne : s ≠ 0 := fun hs0 ↦
    hg (neg_eq_zero.mp (by rw [hs0, Matrix.mulVec_zero] at hs; exact hs.symm))
  have hB_pos : 0 < dotProduct s (B *ᵥ s) := by
    simpa [star_trivial] using (factored_posDef hLT hd).dotProduct_mulVec_pos hs_ne
  have hs_nn : 0 ≤ dotProduct s s := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (s i)
  have hshift_pos : 0 < dotProduct s ((B + σ • (1 : Matrix m m ℝ)) *ᵥ s) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    linarith [mul_nonneg hσ hs_nn]
  rw [hs, dotProduct_neg, dotProduct_comm] at hshift_pos
  linarith

/-- Strict quadratic-model decrease: when `Lᵀ * T = 1`, `d > 0`, `σ ≥ 0`, and `g ≠ 0`, every
solution of `(L * diagonal d * Lᵀ + σ • 1) *ᵥ s = -g` satisfies
`trQuadModel (L * diagonal d * Lᵀ) g s < 0`. -/
theorem phaseTwo_trQuadModel_neg {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d : m → ℝ} (hd : ∀ i, 0 < d i) {σ : ℝ} (hσ : 0 ≤ σ) {g s : m → ℝ} (hg : g ≠ 0)
    (hs : (L * Matrix.diagonal d * Lᵀ + σ • (1 : Matrix m m ℝ)) *ᵥ s = -g) :
    trQuadModel (L * Matrix.diagonal d * Lᵀ) g s < 0 := by
  set B := L * Matrix.diagonal d * Lᵀ
  have hs_ne : s ≠ 0 := fun hs0 ↦
    hg (neg_eq_zero.mp (by rw [hs0, Matrix.mulVec_zero] at hs; exact hs.symm))
  have hB_pos : 0 < dotProduct s (B *ᵥ s) := by
    simpa [star_trivial] using (factored_posDef hLT hd).dotProduct_mulVec_pos hs_ne
  have hs_nn : 0 ≤ dotProduct s s := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (s i)
  have hdot : dotProduct s (-g) = dotProduct s ((B + σ • (1 : Matrix m m ℝ)) *ᵥ s) := by rw [hs]
  rw [dotProduct_neg, dotProduct_comm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  rw [trQuadModel_def]
  linarith [mul_nonneg hσ hs_nn]

end PhaseTwoCG

section ShiftBacktracking

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Exact shifted trial step `T *ᵥ ((phaseTwoOp T d σ)⁻¹ *ᵥ (-(Tᵀ *ᵥ g)))`. -/
noncomputable def shiftedStep (T : Matrix m m ℝ) (d g : m → ℝ) (σ : ℝ) : m → ℝ :=
  T *ᵥ ((phaseTwoOp T d σ)⁻¹ *ᵥ (-(Tᵀ *ᵥ g)))

lemma shiftedStep_def (T : Matrix m m ℝ) (d g : m → ℝ) (σ : ℝ) :
    shiftedStep T d g σ = T *ᵥ ((phaseTwoOp T d σ)⁻¹ *ᵥ (-(Tᵀ *ᵥ g))) := by rfl

@[simp, grind =]
lemma shiftedStep_zero_grad (T : Matrix m m ℝ) (d : m → ℝ) (σ : ℝ) :
    shiftedStep T d 0 σ = 0 := by simp [shiftedStep]

/-- Whenever `Lᵀ * T = 1` and `phaseTwoOp T d σ` is positive definite, `shiftedStep T d g σ` solves
`(L * diagonal d * Lᵀ + σ • 1) *ᵥ s = -g`. -/
theorem shiftedStep_solves_of_posDef {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d : m → ℝ} {σ : ℝ} (hpd : (phaseTwoOp T d σ).PosDef) (g : m → ℝ) :
    (L * Matrix.diagonal d * Lᵀ + σ • (1 : Matrix m m ℝ)) *ᵥ shiftedStep T d g σ = -g := by
  rw [phaseTwo_inverse_equiv hLT d g σ (shiftedStep T d g σ)]
  refine ⟨-(Tᵀ *ᵥ g), (phaseTwoOp T d σ)⁻¹ *ᵥ (-(Tᵀ *ᵥ g)), rfl, ?_, rfl⟩
  have hdet : IsUnit (phaseTwoOp T d σ).det :=
    (phaseTwoOp T d σ).isUnit_iff_isUnit_det.mp hpd.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- For `Lᵀ * T = 1`, `d > 0`, and `σ ≥ 0`, `shiftedStep T d g σ` solves
`(L * diagonal d * Lᵀ + σ • 1) *ᵥ s = -g`. -/
theorem shiftedStep_solves {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d : m → ℝ} (hd : ∀ i, 0 < d i) {σ : ℝ} (hσ : 0 ≤ σ) (g : m → ℝ) :
    (L * Matrix.diagonal d * Lᵀ + σ • (1 : Matrix m m ℝ)) *ᵥ shiftedStep T d g σ = -g :=
  shiftedStep_solves_of_posDef hLT (phaseTwoOp_posDef T hd hσ) g

/-- At shift `σ = 0`, `shiftedStep` reduces to the full quasi-Newton step
`-(T * diagonal gInv * Tᵀ *ᵥ g)` whenever `d i * gInv i = 1` for all `i`. -/
theorem shiftedStep_zero (T : Matrix m m ℝ) {d gInv : m → ℝ}
    (hdg : ∀ i, d i * gInv i = 1) (g : m → ℝ) :
    shiftedStep T d g 0 = -((T * Matrix.diagonal gInv * Tᵀ) *ᵥ g) := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal gInv := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ d i * gInv i) = fun _ ↦ (1 : ℝ) from funext hdg]
    exact Matrix.diagonal_one
  rw [shiftedStep_def, phaseTwoOp_zero_shift, hinv, Matrix.mulVec_neg, Matrix.mulVec_neg]
  simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- For `d > 0`, the map `σ ↦ shiftedStep T d g σ` is continuous on `[0, ∞)`. -/
theorem continuousOn_shiftedStep (T : Matrix m m ℝ) {d : m → ℝ} (hd : ∀ i, 0 < d i) (g : m → ℝ) :
    ContinuousOn (fun σ ↦ shiftedStep T d g σ) (Ici 0) := by
  intro σ hσ
  have hA_cont : Continuous (fun t : ℝ ↦ phaseTwoOp T d t) := by
    unfold phaseTwoOp; exact continuous_const.add (continuous_id.smul continuous_const)
  have hdet_ne : (phaseTwoOp T d σ).det ≠ 0 := ((phaseTwoOp_posDef T hd hσ).det_pos).ne'
  have hring_cont : ContinuousAt Ring.inverse (phaseTwoOp T d σ).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne
  have hinv_cont : ContinuousAt (fun t : ℝ ↦ (phaseTwoOp T d t)⁻¹) σ :=
    (continuousAt_matrix_inv (phaseTwoOp T d σ) hring_cont).comp hA_cont.continuousAt
  have hvec_cont : ContinuousAt (fun t : ℝ ↦ (phaseTwoOp T d t)⁻¹ *ᵥ (-(Tᵀ *ᵥ g))) σ :=
    (continuous_id.matrix_mulVec continuous_const).continuousAt.comp hinv_cont
  exact ((continuous_const.matrix_mulVec continuous_id).continuousAt.comp
    hvec_cont).continuousWithinAt

/-- Right-limit at zero: as `σ → 0⁺`, `shiftedStep T d g σ` converges to `shiftedStep T d g 0`. -/
theorem tendsto_shiftedStep_nhdsWithin_zero (T : Matrix m m ℝ) {d : m → ℝ} (hd : ∀ i, 0 < d i)
    (g : m → ℝ) :
    Tendsto (fun σ ↦ shiftedStep T d g σ) (𝓝[≥] 0) (𝓝 (shiftedStep T d g 0)) :=
  continuousOn_shiftedStep T hd g 0 (le_refl (0 : ℝ))

/-- Convergence along geometric shift backtracking: for `d > 0`, `σ₀ ≥ 0`, and `0 ≤ γ < 1`,
`shiftedStep T d g (γ ^ i * σ₀)` converges to `shiftedStep T d g 0` as `i → ∞`. -/
theorem tendsto_shiftedStep_geom (T : Matrix m m ℝ) {d : m → ℝ} (hd : ∀ i, 0 < d i) (g : m → ℝ)
    {σ₀ γ : ℝ} (hσ₀ : 0 ≤ σ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Tendsto (fun i : ℕ ↦ shiftedStep T d g (γ ^ i * σ₀)) atTop (𝓝 (shiftedStep T d g 0)) := by
  have hpow : Tendsto (fun i : ℕ ↦ γ ^ i * σ₀) atTop (𝓝 (0 * σ₀)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const σ₀
  rw [zero_mul] at hpow
  exact (tendsto_shiftedStep_nhdsWithin_zero T hd g).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow
      (Filter.Eventually.of_forall fun i ↦ mul_nonneg (pow_nonneg hγ0 i) hσ₀))

/-- Recursive shift-backtracking loop over `rem` remaining trials, tracking the best accepted
`(step, shift, iters)` and the next trial shift `σNext` at iteration index `idx`. -/
noncomputable def backtrackShiftLoop (f : (m → ℝ) → ℝ) (x : m → ℝ)
    (T : Matrix m m ℝ) (d g : m → ℝ) (γ : ℝ) :
    ℕ → (m → ℝ) → ℝ → ℕ → ℝ → ℕ → (m → ℝ) × ℝ × ℕ
  | 0, bestStep, bestShift, bestIdx, _, _ => (bestStep, bestShift, bestIdx)
  | rem + 1, bestStep, bestShift, bestIdx, σNext, idx =>
    let sTry := shiftedStep T d g σNext
    if f (x + sTry) < f (x + bestStep) then
      backtrackShiftLoop f x T d g γ rem sTry σNext idx (γ * σNext) (idx + 1)
    else
      (bestStep, bestShift, bestIdx)

@[simp, grind =]
lemma backtrackShiftLoop_zero (f : (m → ℝ) → ℝ) (x : m → ℝ) (T : Matrix m m ℝ) (d g : m → ℝ)
    (γ : ℝ) (bestStep : m → ℝ) (bestShift : ℝ) (bestIdx : ℕ) (σNext : ℝ) (idx : ℕ) :
    backtrackShiftLoop f x T d g γ 0 bestStep bestShift bestIdx σNext idx =
      (bestStep, bestShift, bestIdx) := by rfl

@[simp, grind =]
lemma backtrackShiftLoop_succ (f : (m → ℝ) → ℝ) (x : m → ℝ) (T : Matrix m m ℝ) (d g : m → ℝ)
    (γ : ℝ) (rem : ℕ) (bestStep : m → ℝ) (bestShift : ℝ) (bestIdx : ℕ) (σNext : ℝ) (idx : ℕ) :
    backtrackShiftLoop f x T d g γ (rem + 1) bestStep bestShift bestIdx σNext idx =
      if f (x + shiftedStep T d g σNext) < f (x + bestStep) then
        backtrackShiftLoop f x T d g γ rem (shiftedStep T d g σNext) σNext idx (γ * σNext)
          (idx + 1)
      else
        (bestStep, bestShift, bestIdx) := by rfl

/-- Shift-backtracking routine evaluating trial steps `shiftedStep T d g (γ ^ i * σ₀)` for
`0 ≤ i ≤ iMax` while `f (x + s)` continues to decrease strictly. -/
noncomputable def backtrackShift (f : (m → ℝ) → ℝ) (x : m → ℝ)
    (T : Matrix m m ℝ) (d g : m → ℝ) (σ₀ γ : ℝ) (iMax : ℕ) : (m → ℝ) × ℝ × ℕ :=
  let s₀ := shiftedStep T d g σ₀
  if f (x + s₀) < f x then
    backtrackShiftLoop f x T d g γ iMax s₀ σ₀ 0 (γ * σ₀) 1
  else
    (s₀, σ₀, 0)

lemma backtrackShift_def (f : (m → ℝ) → ℝ) (x : m → ℝ) (T : Matrix m m ℝ) (d g : m → ℝ)
    (σ₀ γ : ℝ) (iMax : ℕ) :
    backtrackShift f x T d g σ₀ γ iMax =
      if f (x + shiftedStep T d g σ₀) < f x then
        backtrackShiftLoop f x T d g γ iMax (shiftedStep T d g σ₀) σ₀ 0 (γ * σ₀) 1
      else
        (shiftedStep T d g σ₀, σ₀, 0) := by rfl

@[simp, grind =]
lemma backtrackShift_zero_iMax (f : (m → ℝ) → ℝ) (x : m → ℝ) (T : Matrix m m ℝ) (d g : m → ℝ)
    (σ₀ γ : ℝ) :
    backtrackShift f x T d g σ₀ γ 0 = (shiftedStep T d g σ₀, σ₀, 0) := by simp [backtrackShift]

private lemma backtrackShiftLoop_spec (f : (m → ℝ) → ℝ) (x : m → ℝ)
    (T : Matrix m m ℝ) (d g : m → ℝ) (σ₀ γ : ℝ) :
    ∀ (rem : ℕ) (bestStep : m → ℝ) (bestShift : ℝ) (bestIdx : ℕ) (σNext : ℝ),
      bestShift = γ ^ bestIdx * σ₀ →
      σNext = γ ^ (bestIdx + 1) * σ₀ →
      bestStep = shiftedStep T d g bestShift →
      let res := backtrackShiftLoop f x T d g γ rem bestStep bestShift bestIdx σNext (bestIdx + 1)
      res.2.1 = γ ^ res.2.2 * σ₀ ∧
        res.1 = shiftedStep T d g res.2.1 ∧
        f (x + res.1) ≤ f (x + bestStep) ∧
        (∀ j, bestIdx ≤ j → j ≤ res.2.2 →
          f (x + res.1) ≤ f (x + shiftedStep T d g (γ ^ j * σ₀))) := by
  intro rem
  induction rem with
  | zero =>
    intro bestStep bestShift bestIdx σNext hbest hnext hstep
    simp only [backtrackShiftLoop_zero]
    refine ⟨hbest, hstep, le_rfl, fun j hj1 hj2 ↦ ?_⟩
    rw [le_antisymm hj2 hj1, ← hbest, ← hstep]
  | succ rem ih =>
    intro bestStep bestShift bestIdx σNext hbest hnext hstep
    simp only [backtrackShiftLoop_succ]
    split_ifs with hlt
    · have hnext' : γ * σNext = γ ^ (bestIdx + 1 + 1) * σ₀ := by
        rw [hnext, pow_succ' γ (bestIdx + 1), mul_assoc]
      obtain ⟨hshift, hstep', hle, hall⟩ :=
        ih (shiftedStep T d g σNext) σNext (bestIdx + 1) (γ * σNext) hnext hnext' rfl
      refine ⟨hshift, hstep', hle.trans (le_of_lt hlt), fun j hj1 hj2 ↦ ?_⟩
      rcases eq_or_lt_of_le hj1 with rfl | hjlt
      · rw [← hbest, ← hstep]; exact hle.trans (le_of_lt hlt)
      · exact hall j (Nat.succ_le_of_lt hjlt) hj2
    · refine ⟨hbest, hstep, le_rfl, fun j hj1 hj2 ↦ ?_⟩
      rw [le_antisymm hj2 hj1, ← hbest, ← hstep]

/-- The shift returned by `backtrackShift` at iteration index `res.2.2` equals
`γ ^ res.2.2 * σ₀`. -/
theorem backtrackShift_shift_eq (f : (m → ℝ) → ℝ) (x : m → ℝ) (T : Matrix m m ℝ) (d g : m → ℝ)
    (σ₀ γ : ℝ) (iMax : ℕ) :
    let res := backtrackShift f x T d g σ₀ γ iMax
    res.2.1 = γ ^ res.2.2 * σ₀ := by
  intro res; dsimp only [res]; rw [backtrackShift_def]
  split_ifs
  · exact (backtrackShiftLoop_spec f x T d g σ₀ γ iMax (shiftedStep T d g σ₀) σ₀ 0 (γ * σ₀)
      (by simp) (by simp) rfl).1
  · simp

/-- When `0 ≤ σ₀` and `0 ≤ γ`, the shift returned by `backtrackShift` is nonnegative. -/
theorem backtrackShift_shift_nonneg (f : (m → ℝ) → ℝ) (x : m → ℝ) (T : Matrix m m ℝ) (d g : m → ℝ)
    {σ₀ γ : ℝ} (hσ₀ : 0 ≤ σ₀) (hγ : 0 ≤ γ) (iMax : ℕ) :
    0 ≤ (backtrackShift f x T d g σ₀ γ iMax).2.1 := by
  rw [backtrackShift_shift_eq]; exact mul_nonneg (pow_nonneg hγ _) hσ₀

/-- The step returned by `backtrackShift` equals `shiftedStep T d g res.2.1` at the returned
shift. -/
theorem backtrackShift_step_eq (f : (m → ℝ) → ℝ) (x : m → ℝ) (T : Matrix m m ℝ) (d g : m → ℝ)
    (σ₀ γ : ℝ) (iMax : ℕ) :
    let res := backtrackShift f x T d g σ₀ γ iMax
    res.1 = shiftedStep T d g res.2.1 := by
  intro res; dsimp only [res]; rw [backtrackShift_def]
  split_ifs
  · exact (backtrackShiftLoop_spec f x T d g σ₀ γ iMax (shiftedStep T d g σ₀) σ₀ 0 (γ * σ₀)
      (by simp) (by simp) rfl).2.1
  · rfl

/-- Whenever the initial trial step strictly decreases `f`, the step returned by `backtrackShift`
strictly decreases `f` relative to `f x`. -/
theorem backtrackShift_decreases (f : (m → ℝ) → ℝ) (x : m → ℝ) (T : Matrix m m ℝ) (d g : m → ℝ)
    (σ₀ γ : ℝ) (iMax : ℕ) (hinit : f (x + shiftedStep T d g σ₀) < f x) :
    f (x + (backtrackShift f x T d g σ₀ γ iMax).1) < f x := by
  rw [backtrackShift_def, ite_eq_left_iff.mpr fun h ↦ (h hinit).elim]
  exact lt_of_le_of_lt (backtrackShiftLoop_spec f x T d g σ₀ γ iMax (shiftedStep T d g σ₀) σ₀ 0
    (γ * σ₀) (by simp) (by simp) rfl).2.2.1 hinit

/-- Optimality among accepted trials: whenever the initial trial step strictly decreases `f`, the
step returned by `backtrackShift` attains an objective value no larger than every accepted
intermediate trial step `0 ≤ j ≤ res.2.2`. -/
theorem backtrackShift_le_accepted (f : (m → ℝ) → ℝ) (x : m → ℝ) (T : Matrix m m ℝ) (d g : m → ℝ)
    (σ₀ γ : ℝ) (iMax : ℕ) (hinit : f (x + shiftedStep T d g σ₀) < f x)
    {j : ℕ} (hj : j ≤ (backtrackShift f x T d g σ₀ γ iMax).2.2) :
    f (x + (backtrackShift f x T d g σ₀ γ iMax).1) ≤
      f (x + shiftedStep T d g (γ ^ j * σ₀)) := by
  rw [backtrackShift_def, ite_eq_left_iff.mpr fun h ↦ (h hinit).elim] at hj ⊢
  exact (backtrackShiftLoop_spec f x T d g σ₀ γ iMax (shiftedStep T d g σ₀) σ₀ 0 (γ * σ₀)
    (by simp) (by simp) rfl).2.2.2 j (Nat.zero_le j) hj

private lemma backtrackShiftLoop_idx_le (f : (m → ℝ) → ℝ) (x : m → ℝ)
    (T : Matrix m m ℝ) (d g : m → ℝ) (γ : ℝ) :
    ∀ (rem : ℕ) (bestStep : m → ℝ) (bestShift : ℝ) (bestIdx : ℕ) (σNext : ℝ),
      (backtrackShiftLoop f x T d g γ rem bestStep bestShift bestIdx σNext (bestIdx + 1)).2.2 ≤
        bestIdx + rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp
  | succ rem ih =>
    intro bestStep bestShift bestIdx σNext
    simp only [backtrackShiftLoop_succ]
    split_ifs
    · exact (ih _ _ (bestIdx + 1) _).trans (by omega)
    · dsimp only; omega

/-- The accepted shift exponent returned by `backtrackShift` never exceeds `iMax`. -/
theorem backtrackShift_idx_le (f : (m → ℝ) → ℝ) (x : m → ℝ) (T : Matrix m m ℝ) (d g : m → ℝ)
    (σ₀ γ : ℝ) (iMax : ℕ) :
    (backtrackShift f x T d g σ₀ γ iMax).2.2 ≤ iMax := by
  rw [backtrackShift_def]
  split_ifs
  · simpa using backtrackShiftLoop_idx_le f x T d g γ iMax (shiftedStep T d g σ₀) σ₀ 0 (γ * σ₀)
  · exact Nat.zero_le iMax

end ShiftBacktracking

section Complexity

/-- Exact leading multiplication count for the modified-shift Newton phase: `(1 / 2) n²` to
precompute `L *ᵥ h = -g`, plus `iAlg2` iterations each costing `(1 / 2) n² + n²`. -/
noncomputable def alg2Mults (iAlg2 n : ℕ) : ℝ :=
  (1 / 2) * (n : ℝ) ^ 2 + (iAlg2 : ℝ) * ((1 / 2) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2)

lemma alg2Mults_def (iAlg2 n : ℕ) :
    alg2Mults iAlg2 n =
      (1 / 2) * (n : ℝ) ^ 2 + (iAlg2 : ℝ) * ((1 / 2) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2) := by rfl

@[simp, grind =]
lemma alg2Mults_zero (iAlg2 : ℕ) : alg2Mults iAlg2 0 = 0 := by simp [alg2Mults]

/-- Exact leading multiplication count for shift backtracking: `n²` for the initial triangular
operations plus `iAlg3 * iCG * n²` for the Conjugate Gradient solves. -/
def alg3Mults (iAlg3 iCG n : ℕ) : ℝ :=
  (1 + (iAlg3 : ℝ) * (iCG : ℝ)) * (n : ℝ) ^ 2

lemma alg3Mults_def (iAlg3 iCG n : ℕ) :
    alg3Mults iAlg3 iCG n = (1 + (iAlg3 : ℝ) * (iCG : ℝ)) * (n : ℝ) ^ 2 := by rfl

@[simp, grind =]
lemma alg3Mults_zero (iAlg3 iCG : ℕ) : alg3Mults iAlg3 iCG 0 = 0 := by simp [alg3Mults]

/-- Combined leading multiplication count per outer trust-region iteration: `2 n²` for the
unconstrained step and triangular solves, `alg2Mults`, `alg3Mults`, and `3 n²` for `H *ᵥ y` plus
two rank-one factor updates. -/
noncomputable def alg4Mults (iAlg2 iAlg3 iCG n : ℕ) : ℝ :=
  2 * (n : ℝ) ^ 2 + alg2Mults iAlg2 n + alg3Mults iAlg3 iCG n + 3 * (n : ℝ) ^ 2

lemma alg4Mults_def (iAlg2 iAlg3 iCG n : ℕ) :
    alg4Mults iAlg2 iAlg3 iCG n =
      2 * (n : ℝ) ^ 2 + alg2Mults iAlg2 n + alg3Mults iAlg3 iCG n + 3 * (n : ℝ) ^ 2 := by rfl

@[simp, grind =]
lemma alg4Mults_zero (iAlg2 iAlg3 iCG : ℕ) : alg4Mults iAlg2 iAlg3 iCG 0 = 0 := by simp [alg4Mults]

/-- Exact algebraic simplification `alg2Mults iAlg2 n = (1 / 2) * (1 + 3 * iAlg2) * n²`. -/
theorem alg2Mults_eq (iAlg2 n : ℕ) :
    alg2Mults iAlg2 n = (1 / 2) * (1 + 3 * (iAlg2 : ℝ)) * (n : ℝ) ^ 2 := by
  rw [alg2Mults_def]; ring

/-- Exact algebraic simplification
`alg4Mults iAlg2 iAlg3 iCG n = (1 / 2) * (13 + 3 * iAlg2 + 2 * iAlg3 * iCG) * n²`. -/
theorem alg4Mults_eq (iAlg2 iAlg3 iCG n : ℕ) :
    alg4Mults iAlg2 iAlg3 iCG n =
      (1 / 2) * (13 + 3 * (iAlg2 : ℝ) + 2 * (iAlg3 : ℝ) * (iCG : ℝ)) * (n : ℝ) ^ 2 := by
  rw [alg4Mults_def, alg2Mults_def, alg3Mults_def]; ring

/-- For fixed iteration caps `iAlg2`, `iAlg3`, `iCG`, the per-iteration multiplication count
`alg4Mults iAlg2 iAlg3 iCG n` is `O(n²)` as `n → ∞`. -/
theorem alg4Mults_isBigO_sq (iAlg2 iAlg3 iCG : ℕ) :
    (fun n : ℕ ↦ alg4Mults iAlg2 iAlg3 iCG n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have hfun : (fun n : ℕ ↦ alg4Mults iAlg2 iAlg3 iCG n) =
      fun n : ℕ ↦
        ((1 / 2) * (13 + 3 * (iAlg2 : ℝ) + 2 * (iAlg3 : ℝ) * (iCG : ℝ))) • ((n : ℝ) ^ 2) := by
    ext n; simpa [smul_eq_mul] using alg4Mults_eq iAlg2 iAlg3 iCG n
  rw [hfun]
  exact IsBigO.const_smul_self _

/-- Arithmetic witness showing that at `iAlg2 = 2` and `n = 1`, `alg2Mults 2 1 = 7 / 2`, whereas
`(1 / 2) * (3 + 2) * 1² = 5 / 2`. -/
theorem alg2Mults_printed_factoring_ne :
    alg2Mults 2 1 ≠ (1 / 2 : ℝ) * (3 + (2 : ℝ)) * (1 : ℝ) ^ 2 := by
  rw [alg2Mults_eq]; norm_num

end Complexity

section ExtendedPerformanceProfiles

variable {P S : Type*} [DecidableEq S]

/-- Extended performance ratio (Mahajan–Leyffer–Kirches / Dolan–Moré) of solver `s` on problem
`p` relative to the best competing solver `i ∈ solvers.erase s`, defined as
`t p s / (solvers.erase s).inf' h (fun i ↦ t p i)`. -/
noncomputable def extPerfRatio (solvers : Finset S) (t : P → S → ℝ) (p : P) (s : S)
    (h : (solvers.erase s).Nonempty) : ℝ :=
  t p s / (solvers.erase s).inf' h (fun i ↦ t p i)

lemma extPerfRatio_def (solvers : Finset S) (t : P → S → ℝ) (p : P) (s : S)
    (h : (solvers.erase s).Nonempty) :
    extPerfRatio solvers t p s h = t p s / (solvers.erase s).inf' h (fun i ↦ t p i) := by rfl

private lemma inf'_erase_pos {solvers : Finset S} {t : P → S → ℝ} {p : P} {s : S}
    (h : (solvers.erase s).Nonempty) (ht : ∀ i ∈ solvers, 0 < t p i) :
    0 < (solvers.erase s).inf' h (fun i ↦ t p i) :=
  (Finset.lt_inf'_iff h).mpr fun i hi ↦ ht i (Finset.mem_of_mem_erase hi)

/-- When every solver output in `solvers` on problem `p` is strictly positive and `s ∈ solvers`,
the extended performance ratio `extPerfRatio solvers t p s h` is strictly positive. -/
theorem extPerfRatio_pos {solvers : Finset S} {t : P → S → ℝ} {p : P} {s : S}
    (hs : s ∈ solvers) (h : (solvers.erase s).Nonempty) (ht : ∀ i ∈ solvers, 0 < t p i) :
    0 < extPerfRatio solvers t p s h := by
  rw [extPerfRatio_def]
  exact div_pos (ht s hs) (inf'_erase_pos h ht)

/-- When every solver output in `solvers` on problem `p` is strictly positive, solver `s` has
extended performance ratio at most `1` if and only if its output is no larger than that of every
competing solver `i ∈ solvers.erase s`. -/
theorem extPerfRatio_le_one_iff {solvers : Finset S} {t : P → S → ℝ} {p : P} {s : S}
    (h : (solvers.erase s).Nonempty) (ht : ∀ i ∈ solvers, 0 < t p i) :
    extPerfRatio solvers t p s h ≤ 1 ↔ ∀ i ∈ solvers.erase s, t p s ≤ t p i := by
  rw [extPerfRatio_def, div_le_one (inf'_erase_pos h ht), Finset.le_inf'_iff]

/-- When every solver output in `solvers` on problem `p` is strictly positive, solver `s` has
extended performance ratio strictly less than `1` if and only if its output is strictly smaller
than that of every competing solver `i ∈ solvers.erase s`. -/
theorem extPerfRatio_lt_one_iff {solvers : Finset S} {t : P → S → ℝ} {p : P} {s : S}
    (h : (solvers.erase s).Nonempty) (ht : ∀ i ∈ solvers, 0 < t p i) :
    extPerfRatio solvers t p s h < 1 ↔ ∀ i ∈ solvers.erase s, t p s < t p i := by
  rw [extPerfRatio_def, div_lt_one (inf'_erase_pos h ht), Finset.lt_inf'_iff]

/-- Extended performance profile `ρ_s(τ) = card {p ∈ problems | π_{p,s} ≤ τ} / card problems`
measuring the fraction of test problems on which solver `s` has extended performance ratio at
most `τ`. -/
noncomputable def extPerfProfile (problems : Finset P) (solvers : Finset S) (t : P → S → ℝ)
    (s : S) (h : (solvers.erase s).Nonempty) (τ : ℝ) : ℝ :=
  ((problems.filter fun p ↦ extPerfRatio solvers t p s h ≤ τ).card : ℝ) / (problems.card : ℝ)

lemma extPerfProfile_def (problems : Finset P) (solvers : Finset S) (t : P → S → ℝ)
    (s : S) (h : (solvers.erase s).Nonempty) (τ : ℝ) :
    extPerfProfile problems solvers t s h τ =
      ((problems.filter fun p ↦ extPerfRatio solvers t p s h ≤ τ).card : ℝ) /
        (problems.card : ℝ) := by rfl

@[simp, grind =]
lemma extPerfProfile_empty (solvers : Finset S) (t : P → S → ℝ) (s : S)
    (h : (solvers.erase s).Nonempty) (τ : ℝ) :
    extPerfProfile (∅ : Finset P) solvers t s h τ = 0 := by simp [extPerfProfile]

/-- Every extended performance profile value is nonnegative. -/
theorem extPerfProfile_nonneg (problems : Finset P) (solvers : Finset S) (t : P → S → ℝ)
    (s : S) (h : (solvers.erase s).Nonempty) (τ : ℝ) :
    0 ≤ extPerfProfile problems solvers t s h τ := by
  rw [extPerfProfile_def]; positivity

/-- Every extended performance profile value is at most `1`. -/
theorem extPerfProfile_le_one (problems : Finset P) (solvers : Finset S) (t : P → S → ℝ)
    (s : S) (h : (solvers.erase s).Nonempty) (τ : ℝ) :
    extPerfProfile problems solvers t s h τ ≤ 1 := by
  rw [extPerfProfile_def]
  by_cases hcard : problems.card = 0
  · simp [hcard]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))]
    exact_mod_cast Finset.card_filter_le problems _

/-- Extended performance profiles are monotone nondecreasing in the ratio threshold `τ`. -/
theorem monotone_extPerfProfile (problems : Finset P) (solvers : Finset S) (t : P → S → ℝ)
    (s : S) (h : (solvers.erase s).Nonempty) :
    Monotone (extPerfProfile problems solvers t s h) := by
  intro τ₁ τ₂ hτ
  rw [extPerfProfile_def, extPerfProfile_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.trans hτ⟩

/-- On a nonempty problem set, if `τ` dominates every problem's extended performance ratio, then
`extPerfProfile problems solvers t s h τ = 1`. -/
theorem extPerfProfile_eq_one_of_le {problems : Finset P} (hP : problems.Nonempty)
    (solvers : Finset S) (t : P → S → ℝ) (s : S) (h : (solvers.erase s).Nonempty) {τ : ℝ}
    (hτ : ∀ p ∈ problems, extPerfRatio solvers t p s h ≤ τ) :
    extPerfProfile problems solvers t s h τ = 1 := by
  rw [extPerfProfile_def, Finset.filter_true_of_mem hτ]
  exact div_self (Nat.cast_ne_zero.mpr hP.card_pos.ne')

/-- On a nonempty problem set, `extPerfProfile problems solvers t s h τ = 1` for all sufficiently
large thresholds `τ`. -/
theorem exists_extPerfProfile_eq_one {problems : Finset P} (hP : problems.Nonempty)
    (solvers : Finset S) (t : P → S → ℝ) (s : S) (h : (solvers.erase s).Nonempty) :
    ∃ τ₀ : ℝ, ∀ τ : ℝ, τ₀ ≤ τ → extPerfProfile problems solvers t s h τ = 1 :=
  ⟨problems.sup' hP (fun p ↦ extPerfRatio solvers t p s h), fun _ hτ ↦
    extPerfProfile_eq_one_of_le hP solvers t s h fun _ hp ↦
      (Finset.le_sup' (fun q ↦ extPerfRatio solvers t q s h) hp).trans hτ⟩

end ExtendedPerformanceProfiles

section FinTwoWitness

/-- Concrete `Fin 2` witness jointly instantiating the preconditioned shifted operator, exact
2-step Conjugate Gradient termination, strict model decrease, and shift backtracking on an
invertible diagonal `LDLᵀ` factorization with positive diagonal entries and nonzero gradient. -/
theorem exists_phaseTwo_backtrack_fin_two :
    ∃ (L T : Matrix (Fin 2) (Fin 2) ℝ) (d g : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ),
      Lᵀ * T = 1 ∧ (∀ i, 0 < d i) ∧ g ≠ 0 ∧
        (phaseTwoOp T d 1).PosDef ∧
        (L * Matrix.diagonal d * Lᵀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
            (T *ᵥ ((phaseTwoOp T d 1).cgIterate (WithLp.toLp 2 (-(Tᵀ *ᵥ g))) 0 2).ofLp) = -g ∧
        dotProduct g (shiftedStep T d g 1) < 0 ∧
        trQuadModel (L * Matrix.diagonal d * Lᵀ) g (shiftedStep T d g 1) < 0 ∧
        f (0 + (backtrackShift f 0 T d g 1 (1 / 2) 2).1) < f 0 := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let T : Matrix (Fin 2) (Fin 2) ℝ := 1
  let d : Fin 2 → ℝ := ![2, 4]
  let g : Fin 2 → ℝ := ![3, 0]
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦ trQuadModel (L * Matrix.diagonal d * Lᵀ) g z
  have hLT : Lᵀ * T = 1 := by simp [L, T]
  have hd : ∀ i, 0 < d i := Fin.forall_fin_two.mpr ⟨by norm_num [d], by norm_num [d]⟩
  have hg : g ≠ 0 := fun h0 ↦ by have h00 := congr_fun h0 0; norm_num [g] at h00
  have hpos : (phaseTwoOp T d 1).PosDef := phaseTwoOp_posDef T hd zero_le_one
  have hcg := phaseTwo_cg_exact_of_card_le hLT hd zero_le_one g (j := 2) (by simp)
  have hsol := shiftedStep_solves hLT hd zero_le_one g
  have hdot := phaseTwo_dotProduct_neg hLT hd zero_le_one hg hsol
  have hmod := phaseTwo_trQuadModel_neg hLT hd zero_le_one hg hsol
  exact ⟨L, T, d, g, f, hLT, hd, hg, hpos, hcg, hdot, hmod,
    backtrackShift_decreases f 0 T d g 1 (1 / 2) 2 (by simpa [f] using hmod)⟩

end FinTwoWitness

end Papers.arxiv_2312_06884
