module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Skuratovskii, "Extended Special
   Linear group $ESL_2(\mathbb{F})$ and square roots in matrix groups $SL_2(\mathbb{F})$,
   $SL_2(\mathbb{Z})$, $ESL_2(\mathbb{F})$, $GL_2(\mathbb{F}_p)$", arXiv:2307.13873,
   https://arxiv.org/abs/2307.13873. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13873/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2307_13873.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Square-Root and Fourth-Root Criteria for `2 × 2` Matrix Groups

Formalizes the square-root existence criteria over arbitrary fields, prime fields `ZMod p`,
`ℚ`, `ℝ`, and characteristic-2 finite fields `GaloisField 2 n`, the coset distribution of
square roots across `SL_2(K)` and `ESL_2(K) \ SL_2(K)`, the explicit closed-form square-root
and repaired fourth-root formulas, and the repaired non-semisimple obstruction in
characteristic `2`. All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_13873.exists_sq_eq_in_SL2_iff`,
  `Papers.arxiv_2307_13873.exists_sq_eq_in_ESL2_iff`,
  `Papers.arxiv_2307_13873.exists_sq_eq_in_GL2_iff`: square-root criteria over an arbitrary
  field `K`.
- `Papers.arxiv_2307_13873.exists_sq_eq_in_ESL2_diff_SL2_iff`,
  `Papers.arxiv_2307_13873.all_sq_roots_in_ESL2_diff_SL2_iff`,
  `Papers.arxiv_2307_13873.all_sq_roots_in_SL2_iff`,
  `Papers.arxiv_2307_13873.exists_sq_roots_in_both_cosets_iff`: coset distribution across
  `SL_2(K)` and `ESL_2(K) \ SL_2(K)` when `(2 : K) ≠ 0`.
- `Papers.arxiv_2307_13873.sq_root_of_SL2_mem_ESL2`,
  `Papers.arxiv_2307_13873.exists_extendedSL_of_sq_eq_SL2`: every square root of an element
  of `SL_2(K)` lies in `ESL_2(K)`.
- `Papers.arxiv_2307_13873.exists_sq_eq_in_SL2_zmod_iff`,
  `Papers.arxiv_2307_13873.exists_sq_eq_in_ESL2_zmod_iff`,
  `Papers.arxiv_2307_13873.exists_sq_eq_in_GL2_zmod_iff`: Legendre-symbol criteria over
  `ZMod p`.
- `Papers.arxiv_2307_13873.isSimpleMatrix_or_isScalarMatrix_of_isDiagonalizable`,
  `Papers.arxiv_2307_13873.exists_sq_eq_of_isDiagonalizable_of_forall_isSquare`:
  diagonalizable criteria over `ℚ`, `ℝ`, `ZMod 2`, and `GaloisField 2 n`.
- `Papers.arxiv_2307_13873.sq_root_formula_SL2`,
  `Papers.arxiv_2307_13873.sq_root_formula_ESL2`,
  `Papers.arxiv_2307_13873.sq_root_formula_GL2`,
  `Papers.arxiv_2307_13873.fourth_root_formula_SL2`,
  `Papers.arxiv_2307_13873.fourth_root_formula_ESL2`: explicit closed-form root formulas.
- `Papers.arxiv_2307_13873.isSimple_or_isScalar_of_sq_charTwo`,
  `Papers.arxiv_2307_13873.not_exists_sq_of_not_isSemisimple_charTwo`,
  `Papers.arxiv_2307_13873.exists_sq_in_GL2_F2_iff_isSemisimple`: repaired non-semisimple
  characterization in characteristic `2`.

## Source correspondence

- `main.tex` (`arXiv:2307.13873v1`):
  - Theorem `\label{CriterionPSL}` (lines 757–806).
  - Storage Corollary & Remark (lines 1167–1172, 1360–1362).
  - Corollary `\label{CriterionSL(2,p)}` (lines 1175–1201).
  - Corollaries and Remark for `𝔽_2`, `ℚ`, `ℝ`, `𝔽_{2^n}` (lines 1204–1225).
  - Proposition `\label{formula}`, Corollary `\label{formulaGL}`, and 4th-root Corollary
    (lines 1229–1358).
  - Non-semisimple `GL_2(𝔽_2)` Proposition (lines 1365–1386).
-/

public section

namespace Papers.arxiv_2307_13873

open Matrix Polynomial

/-! ### Internal Algebraic Helpers -/

section PrivateHelpers

variable {K : Type*} [Field K]

private def antiDiagRoot (d : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -d
    | 1, 0 => 1
    | _, _ => 0

private theorem antiDiagRoot_sq (d : K) :
    antiDiagRoot d ^ 2 = (-d) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antiDiagRoot, Matrix.mul_apply, Fin.sum_univ_two]

private theorem det_antiDiagRoot (d : K) : (antiDiagRoot d).det = d := by
  rw [Matrix.det_fin_two]
  simp [antiDiagRoot]

private theorem trace_sq_add_two_mul_det (B : Matrix (Fin 2) (Fin 2) K) :
    (B ^ 2).trace + 2 * B.det = B.trace ^ 2 := by
  have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two B
  have htr := congrArg Matrix.trace hch
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul] at htr
  rw [htr]
  ring

private theorem sq_root_formula_core {M : Matrix (Fin 2) (Fin 2) K} {d c : K}
    (hd : d ^ 2 = M.det) (hcsq : c ^ 2 = M.trace + 2 * d) (hc : c ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) K := c⁻¹ • (M + d • (1 : Matrix (Fin 2) (Fin 2) K))
    B ^ 2 = M ∧ B.det = d ∧ B.trace = c := by
  intro B
  have hsq : (M + d • (1 : Matrix (Fin 2) (Fin 2) K)) ^ 2 = c ^ 2 • M := by
    have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two M
    calc
      (M + d • (1 : Matrix (Fin 2) (Fin 2) K)) ^ 2
          = M ^ 2 + (2 * d) • M + d ^ 2 • (1 : Matrix (Fin 2) (Fin 2) K) := by
            rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, smul_smul, ← sq, ← sq]
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = (M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) K)) +
            (2 * d) • M + M.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
            rw [hch, hd]
      _ = (M.trace + 2 * d) • M := by
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = c ^ 2 • M := by rw [← hcsq]
  have hBsq : B ^ 2 = M := by
    change (c⁻¹ • (M + d • (1 : Matrix (Fin 2) (Fin 2) K))) ^ 2 = M
    rw [smul_pow, hsq, smul_smul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_smul]
  have hdet_sum : (M + d • (1 : Matrix (Fin 2) (Fin 2) K)).det = d * c ^ 2 := by
    have heq : M + d • (1 : Matrix (Fin 2) (Fin 2) K) =
        (1 : K) • M - (-d) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      simp [sub_eq_add_neg]
    rw [heq, TauCeti.Matrix.det_smul_sub_smul_one_fin_two, ← hd]
    calc
      d ^ 2 * 1 ^ 2 - M.trace * (1 * -d) + (-d) ^ 2 = d * (M.trace + 2 * d) := by ring
      _ = d * c ^ 2 := by rw [← hcsq]
  have hBdet : B.det = d := by
    simp only [B, Matrix.det_smul, Fintype.card_fin, hdet_sum]
    field_simp [hc]
  have hBtr : B.trace = c := by
    simp only [B, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul]
    have htr_sum : M.trace + d * 2 = c ^ 2 := by
      rw [hcsq]
      ring
    rw [htr_sum]
    field_simp [hc]
  exact ⟨hBsq, hBdet, hBtr⟩

private theorem neg_one_ne_one_of_two_ne_zero (h2 : (2 : K) ≠ 0) : (-1 : K) ≠ 1 := by
  intro h
  apply h2
  calc
    (2 : K) = 1 + 1 := by ring
    _ = -1 + 1 := by rw [h]
    _ = 0 := neg_add_cancel 1

private theorem two_ne_zero_zmod {p : ℕ} [hp' : Fact p.Prime] (hp : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := hp'.out.two_le
  exact hp (le_antisymm hle hge)

private theorem exists_sq_eq_in_SL2_in_ESL2_iff
    (A : SpecialLinearGroup (Fin 2) K)
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K))
    (hSL : (∃ B : SpecialLinearGroup (Fin 2) K, B ^ 2 = A) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace + 2)) :
    (∃ B : extendedSpecialLinearGroup (Fin 2) K,
        B ∈ slSubgroup (Fin 2) K ∧ B ^ 2 = slToExtendedSL (Fin 2) K A) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace + 2) := by
  have _ := hA
  rw [← hSL]
  constructor
  · rintro ⟨B, hBmem, hBsq⟩
    refine ⟨slSubgroupEquivSL (Fin 2) K ⟨B, hBmem⟩, ?_⟩
    apply Subtype.ext
    have hmat : (((B ^ 2 : extendedSpecialLinearGroup (Fin 2) K) : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) = (A : Matrix (Fin 2) (Fin 2) K) := by
      rw [hBsq, coe_slToExtendedSL]
    simpa [sq] using hmat
  · rintro ⟨B, rfl⟩
    refine ⟨slToExtendedSL (Fin 2) K B, ?_, by rw [map_pow]⟩
    rw [mem_slSubgroup_iff, Matrix.GeneralLinearGroup.val_det_apply, coe_slToExtendedSL]
    exact B.prop

private theorem isSemisimple_toLin'_of_isSimple_or_isScalar
    {M : Matrix (Fin 2) (Fin 2) K}
    (hM : IsSimpleMatrix M ∨ IsScalarMatrix M) :
    Module.End.IsSemisimple M.toLin' := by
  rcases hM with hsimp | hscal
  · rw [isSimpleMatrix_iff] at hsimp
    have hsqf : Squarefree M.toLin'.charpoly := by
      rw [Matrix.charpoly_toLin']
      exact hsimp.squarefree
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsqf
      (LinearMap.aeval_self_charpoly M.toLin')
  · rw [isScalarMatrix_iff] at hscal
    rcases hscal with ⟨c, rfl⟩
    have hsqf : Squarefree (X - C c : K[X]) := Polynomial.separable_X_sub_C.squarefree
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsqf ?_
    ext v i
    simp

private theorem isSimple_or_isScalar_of_isSemisimple
    [PerfectField K] {M : Matrix (Fin 2) (Fin 2) K}
    (hM : Module.End.IsSemisimple M.toLin') :
    IsSimpleMatrix M ∨ IsScalarMatrix M := by
  have hsqf : Squarefree (minpoly K M.toLin') := hM.minpoly_squarefree
  have hdvd : minpoly K M.toLin' ∣ M.charpoly := by
    rw [← Matrix.charpoly_toLin']
    exact LinearMap.minpoly_dvd_charpoly M.toLin'
  have hint : IsIntegral K M.toLin' := IsIntegral.of_finite K M.toLin'
  have hmon : (minpoly K M.toLin').Monic := minpoly.monic hint
  have hpos : 0 < (minpoly K M.toLin').natDegree := minpoly.natDegree_pos hint
  have hne : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  have hdeg_char : M.charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hle : (minpoly K M.toLin').natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdvd hne).trans_eq hdeg_char
  have hcases : (minpoly K M.toLin').natDegree = 1 ∨
      (minpoly K M.toLin').natDegree = 2 := by omega
  rcases hcases with h1 | h2
  · right
    rw [isScalarMatrix_iff]
    set c : K := -((minpoly K M.toLin').coeff 0)
    have hpoly : minpoly K M.toLin' = X - C c := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
      have hlc : (minpoly K M.toLin').coeff 1 = 1 := by
        rw [← h1]
        exact hmon.leadingCoeff
      rw [hlc, C_1, one_mul] at hlin
      simpa [c, sub_eq_add_neg] using hlin
    have haeval : Polynomial.aeval M.toLin' (X - C c) = 0 := by
      rw [← hpoly]
      exact minpoly.aeval K M.toLin'
    refine ⟨c, ?_⟩
    have hlin_eq : M.toLin' = c • (1 : Module.End K (Fin 2 → K)) := by
      have hsub : M.toLin' - c • (1 : Module.End K (Fin 2 → K)) = 0 := by
        simpa [Algebra.algebraMap_eq_smul_one] using haeval
      exact sub_eq_zero.mp hsub
    ext i j
    have hv := congrFun (congrArg (fun f : Module.End K (Fin 2 → K) ↦ f (Pi.single j 1))
      hlin_eq) i
    simpa [Matrix.toLin'_apply, Matrix.mulVec_single, Pi.single_apply,
      Matrix.one_apply, eq_comm] using hv
  · left
    have heq : minpoly K M.toLin' = M.charpoly := by
      rcases hdvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 ↦ hne (by rw [hq, h0, mul_zero])
      have hq_deg : q.natDegree = 0 := by
        have hsum : (minpoly K M.toLin').natDegree + q.natDegree = M.charpoly.natDegree := by
          rw [hq, Polynomial.natDegree_mul hmon.ne_zero hq_ne]
        omega
      have hq_mon : q.Monic := by
        have hlc : M.charpoly.leadingCoeff =
            (minpoly K M.toLin').leadingCoeff * q.leadingCoeff := by
          rw [hq, Polynomial.leadingCoeff_mul]
        rw [(Matrix.charpoly_monic M).leadingCoeff, hmon.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
      rw [hq, hq_one, mul_one]
    rw [isSimpleMatrix_iff, PerfectField.separable_iff_squarefree, ← heq]
    exact hsqf

end PrivateHelpers

/-! ### Theorem `\label{CriterionPSL}`: Square-Root Criteria over an Arbitrary Field -/

section ArbitraryFieldCriteria

variable {K : Type*} [Field K]

/-- Theorem `\label{CriterionPSL}` (`SL_2` part, `main.tex:757-770`): a simple or scalar matrix
`A ∈ SL_2(K)` has a square root in `SL_2(K)` if and only if `tr A + 2` is a square in `K`. -/
theorem exists_sq_eq_in_SL2_iff
    (A : SpecialLinearGroup (Fin 2) K)
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K)) :
    (∃ B : SpecialLinearGroup (Fin 2) K, B ^ 2 = A) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace + 2) := by
  constructor
  · rintro ⟨B, rfl⟩
    have htr := trace_sq_add_two_mul_det (B : Matrix (Fin 2) (Fin 2) K)
    rw [B.prop, mul_one] at htr
    exact ⟨(B : Matrix (Fin 2) (Fin 2) K).trace, by simpa [sq] using htr⟩
  · rintro ⟨c, hc_sq⟩
    have hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * 1 := by
      rw [sq, ← hc_sq, mul_one]
    have hd : (1 : K) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).det := by rw [one_pow, A.prop]
    by_cases hc : c = 0
    · have htr0 : (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * 1 = 0 := by
        rw [← hcsq, hc, zero_pow (by decide)]
      have hscal : IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K) :=
        hA.resolve_left (not_isSimpleMatrix_of_trace_add_two_mul_eq_zero hd htr0)
      have hAeq : (A : Matrix (Fin 2) (Fin 2) K) = (-1 : K) • (1 : Matrix (Fin 2) (Fin 2) K) :=
        eq_neg_smul_one_of_isScalar_of_trace_add_two_mul_eq_zero hscal hd htr0
      refine ⟨⟨antiDiagRoot 1, det_antiDiagRoot 1⟩, ?_⟩
      apply Subtype.ext
      change (antiDiagRoot (1 : K)) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K)
      rw [antiDiagRoot_sq, hAeq]
    · have hcore := sq_root_formula_core hd hcsq hc
      refine ⟨⟨c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + (1 : K) • 1), hcore.2.1⟩, ?_⟩
      apply Subtype.ext
      change (c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + (1 : K) • 1)) ^ 2 =
        (A : Matrix (Fin 2) (Fin 2) K)
      exact hcore.1

/-- Theorem `\label{CriterionPSL}` (`ESL_2` part, `main.tex:776-783`): a simple or scalar matrix
`A ∈ SL_2(K)` has a square root in `ESL_2(K)` if and only if `tr A + 2` or `tr A - 2` is a
square in `K`. -/
theorem exists_sq_eq_in_ESL2_iff
    (A : SpecialLinearGroup (Fin 2) K)
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K)) :
    (∃ B : extendedSpecialLinearGroup (Fin 2) K, B ^ 2 = slToExtendedSL (Fin 2) K A) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace + 2) ∨
        IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace - 2) := by
  constructor
  · rintro ⟨B, hBsq⟩
    have hmat : (((B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ^ 2) =
        (A : Matrix (Fin 2) (Fin 2) K) := by
      have h := congrArg
        (fun g : extendedSpecialLinearGroup (Fin 2) K ↦
          ((g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) hBsq
      simpa [sq] using h
    have htr := trace_sq_add_two_mul_det ((B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
    rw [hmat] at htr
    rcases det_coe_eq_one_or_neg_one B with hdet | hdet
    · left
      rw [hdet, mul_one] at htr
      exact ⟨((B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).trace, by simpa [sq] using htr⟩
    · right
      rw [hdet, mul_neg_one, ← sub_eq_add_neg] at htr
      exact ⟨((B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).trace, by simpa [sq] using htr⟩
  · rintro (hpos | hneg)
    · rcases (exists_sq_eq_in_SL2_iff A hA).mpr hpos with ⟨B, rfl⟩
      exact ⟨slToExtendedSL (Fin 2) K B, by rw [map_pow]⟩
    · rcases hneg with ⟨c, hc_sq⟩
      have hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * (-1) := by
        rw [sq, ← hc_sq]
        ring
      have hd : (-1 : K) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).det := by
        rw [neg_one_sq, A.prop]
      by_cases hc : c = 0
      · have htr0 : (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * (-1) = 0 := by
          rw [← hcsq, hc, zero_pow (by decide)]
        have hscal : IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K) :=
          hA.resolve_left (not_isSimpleMatrix_of_trace_add_two_mul_eq_zero hd htr0)
        have hAeq : (A : Matrix (Fin 2) (Fin 2) K) = 1 := by
          have h := eq_neg_smul_one_of_isScalar_of_trace_add_two_mul_eq_zero hscal hd htr0
          simpa using h
        refine ⟨reflectionMat K, ?_⟩
        apply Subtype.ext
        apply Units.ext
        rw [reflectionMat_sq]
        change (1 : Matrix (Fin 2) (Fin 2) K) =
          ((slToExtendedSL (Fin 2) K A : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
        rw [coe_slToExtendedSL, hAeq]
      · have hcore := sq_root_formula_core hd hcsq hc
        refine ⟨extendedSLOfMatrix (c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + (-1 : K) • 1))
          (Or.inr hcore.2.1), ?_⟩
        apply Subtype.ext
        apply Units.ext
        simpa [sq, coe_extendedSLOfMatrix, coe_slToExtendedSL] using hcore.1

/-- Theorem `\label{CriterionPSL}` (coset `ESL_2 \ SL_2`, `main.tex:784`): when `(2 : K) ≠ 0`,
a simple or scalar matrix `A ∈ SL_2(K)` has a square root in `ESL_2(K) \ SL_2(K)` if and only
if `tr A - 2` is a square in `K`. -/
theorem exists_sq_eq_in_ESL2_diff_SL2_iff
    (h2 : (2 : K) ≠ 0) (A : SpecialLinearGroup (Fin 2) K)
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K)) :
    (∃ B : extendedSpecialLinearGroup (Fin 2) K,
        B ∉ slSubgroup (Fin 2) K ∧ B ^ 2 = slToExtendedSL (Fin 2) K A) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace - 2) := by
  have hneg1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_two_ne_zero h2
  constructor
  · rintro ⟨B, hBnot, hBsq⟩
    have hne1 : ((B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det ≠ 1 := by
      intro hdet1
      apply hBnot
      rw [mem_slSubgroup_iff, Matrix.GeneralLinearGroup.val_det_apply]
      exact hdet1
    have hdet : ((B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = -1 :=
      (det_coe_eq_one_or_neg_one B).resolve_left hne1
    have hmat : (((B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ^ 2) =
        (A : Matrix (Fin 2) (Fin 2) K) := by
      have h := congrArg
        (fun g : extendedSpecialLinearGroup (Fin 2) K ↦
          ((g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) hBsq
      simpa [sq] using h
    have htr := trace_sq_add_two_mul_det ((B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
    rw [hmat, hdet, mul_neg_one, ← sub_eq_add_neg] at htr
    exact ⟨((B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).trace, by simpa [sq] using htr⟩
  · rintro ⟨c, hc_sq⟩
    have hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * (-1) := by
      rw [sq, ← hc_sq]
      ring
    have hd : (-1 : K) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).det := by
      rw [neg_one_sq, A.prop]
    by_cases hc : c = 0
    · have htr0 : (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * (-1) = 0 := by
        rw [← hcsq, hc, zero_pow (by decide)]
      have hscal : IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K) :=
        hA.resolve_left (not_isSimpleMatrix_of_trace_add_two_mul_eq_zero hd htr0)
      have hAeq : (A : Matrix (Fin 2) (Fin 2) K) = 1 := by
        have h := eq_neg_smul_one_of_isScalar_of_trace_add_two_mul_eq_zero hscal hd htr0
        simpa using h
      refine ⟨reflectionMat K, ?_, ?_⟩
      · rw [mem_slSubgroup_iff, det_reflectionMat]
        exact hneg1
      · apply Subtype.ext
        apply Units.ext
        rw [reflectionMat_sq]
        change (1 : Matrix (Fin 2) (Fin 2) K) =
          ((slToExtendedSL (Fin 2) K A : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
        rw [coe_slToExtendedSL, hAeq]
    · have hcore := sq_root_formula_core hd hcsq hc
      let M : Matrix (Fin 2) (Fin 2) K := c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + (-1 : K) • 1)
      refine ⟨extendedSLOfMatrix M (Or.inr hcore.2.1), ?_, ?_⟩
      · rw [mem_slSubgroup_iff, det_extendedSLOfMatrix, hcore.2.1]
        exact hneg1
      · apply Subtype.ext
        apply Units.ext
        simpa [sq, M, coe_extendedSLOfMatrix, coe_slToExtendedSL] using hcore.1

/-- Theorem `\label{CriterionPSL}` (roots exclusively in `ESL_2 \ SL_2`, `main.tex:784`):
when `(2 : K) ≠ 0`, `A ∈ SL_2(K)` has square roots in `ESL_2(K)` and all of them lie outside
`SL_2(K)` if and only if `tr A - 2` is a square and `tr A + 2` is not a square in `K`. -/
theorem all_sq_roots_in_ESL2_diff_SL2_iff
    (h2 : (2 : K) ≠ 0) (A : SpecialLinearGroup (Fin 2) K)
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K)) :
    ((∃ B : extendedSpecialLinearGroup (Fin 2) K, B ^ 2 = slToExtendedSL (Fin 2) K A) ∧
      (∀ B : extendedSpecialLinearGroup (Fin 2) K,
        B ^ 2 = slToExtendedSL (Fin 2) K A → B ∉ slSubgroup (Fin 2) K)) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace - 2) ∧
        ¬ IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace + 2) := by
  have hSL := exists_sq_eq_in_SL2_in_ESL2_iff A hA (exists_sq_eq_in_SL2_iff A hA)
  have hDiff := exists_sq_eq_in_ESL2_diff_SL2_iff h2 A hA
  constructor
  · rintro ⟨⟨B, hBsq⟩, hall⟩
    refine ⟨hDiff.mp ⟨B, hall B hBsq, hBsq⟩, ?_⟩
    intro hpos
    rcases hSL.mpr hpos with ⟨C, hCmem, hCsq⟩
    exact hall C hCsq hCmem
  · rintro ⟨hneg, hnotpos⟩
    rcases hDiff.mpr hneg with ⟨B, _, hBsq⟩
    refine ⟨⟨B, hBsq⟩, fun C hCsq hCmem ↦ hnotpos (hSL.mp ⟨C, hCmem, hCsq⟩)⟩

/-- Theorem `\label{CriterionPSL}` (roots exclusively in `SL_2`, `main.tex:784`): when
`(2 : K) ≠ 0`, `A ∈ SL_2(K)` has square roots in `ESL_2(K)` and all of them lie in `SL_2(K)`
if and only if `tr A + 2` is a square and `tr A - 2` is not a square in `K`. -/
theorem all_sq_roots_in_SL2_iff
    (h2 : (2 : K) ≠ 0) (A : SpecialLinearGroup (Fin 2) K)
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K)) :
    ((∃ B : extendedSpecialLinearGroup (Fin 2) K, B ^ 2 = slToExtendedSL (Fin 2) K A) ∧
      (∀ B : extendedSpecialLinearGroup (Fin 2) K,
        B ^ 2 = slToExtendedSL (Fin 2) K A → B ∈ slSubgroup (Fin 2) K)) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace + 2) ∧
        ¬ IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace - 2) := by
  have hSL := exists_sq_eq_in_SL2_in_ESL2_iff A hA (exists_sq_eq_in_SL2_iff A hA)
  have hDiff := exists_sq_eq_in_ESL2_diff_SL2_iff h2 A hA
  constructor
  · rintro ⟨⟨B, hBsq⟩, hall⟩
    refine ⟨hSL.mp ⟨B, hall B hBsq, hBsq⟩, ?_⟩
    intro hneg
    rcases hDiff.mpr hneg with ⟨C, hCnot, hCsq⟩
    exact hCnot (hall C hCsq)
  · rintro ⟨hpos, hnotneg⟩
    rcases hSL.mpr hpos with ⟨B, _, hBsq⟩
    refine ⟨⟨B, hBsq⟩, fun C hCsq ↦ ?_⟩
    by_contra hCnot
    exact hnotneg (hDiff.mp ⟨C, hCnot, hCsq⟩)

/-- Theorem `\label{CriterionPSL}` (roots in both cosets, `main.tex:784`): when `(2 : K) ≠ 0`,
`A ∈ SL_2(K)` has square roots in both `SL_2(K)` and `ESL_2(K) \ SL_2(K)` if and only if both
`tr A + 2` and `tr A - 2` are squares in `K`. -/
theorem exists_sq_roots_in_both_cosets_iff
    (h2 : (2 : K) ≠ 0) (A : SpecialLinearGroup (Fin 2) K)
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K)) :
    ((∃ B : extendedSpecialLinearGroup (Fin 2) K,
        B ∈ slSubgroup (Fin 2) K ∧ B ^ 2 = slToExtendedSL (Fin 2) K A) ∧
      (∃ B : extendedSpecialLinearGroup (Fin 2) K,
        B ∉ slSubgroup (Fin 2) K ∧ B ^ 2 = slToExtendedSL (Fin 2) K A)) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace + 2) ∧
        IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace - 2) :=
  (exists_sq_eq_in_SL2_in_ESL2_iff A hA (exists_sq_eq_in_SL2_iff A hA)).and
    (exists_sq_eq_in_ESL2_diff_SL2_iff h2 A hA)

/-- Theorem `\label{CriterionPSL}` (`GL_2` part, `main.tex:793-797`): a simple or scalar matrix
`A ∈ GL_2(K)` has a square root in `GL_2(K)` if and only if there exists `d ∈ K` with
`d ^ 2 = det A` such that `tr A + 2 * d` is a square in `K`. -/
theorem exists_sq_eq_in_GL2_iff
    (A : GL (Fin 2) K)
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K)) :
    (∃ B : GL (Fin 2) K, B ^ 2 = A) ↔
      ∃ d : K, d ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).det ∧
        IsSquare ((A : Matrix (Fin 2) (Fin 2) K).trace + 2 * d) := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨(B : Matrix (Fin 2) (Fin 2) K).det, ?_, ?_⟩
    · simp [sq, Matrix.det_mul]
    · have htr := trace_sq_add_two_mul_det (B : Matrix (Fin 2) (Fin 2) K)
      exact ⟨(B : Matrix (Fin 2) (Fin 2) K).trace, by simpa [sq] using htr⟩
  · rintro ⟨d, hd, ⟨c, hc_sq⟩⟩
    have hd_unit : IsUnit d := by
      have hdet_unit : IsUnit (A : Matrix (Fin 2) (Fin 2) K).det := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply]
        exact (Matrix.GeneralLinearGroup.det A).isUnit
      rw [← hd, sq] at hdet_unit
      exact isUnit_of_mul_isUnit_left hdet_unit
    have hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * d := by
      rw [sq, ← hc_sq]
    by_cases hc : c = 0
    · have htr0 : (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * d = 0 := by
        rw [← hcsq, hc, zero_pow (by decide)]
      have hscal : IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K) :=
        hA.resolve_left (not_isSimpleMatrix_of_trace_add_two_mul_eq_zero hd htr0)
      have hAeq : (A : Matrix (Fin 2) (Fin 2) K) = (-d) • (1 : Matrix (Fin 2) (Fin 2) K) :=
        eq_neg_smul_one_of_isScalar_of_trace_add_two_mul_eq_zero hscal hd htr0
      refine ⟨Matrix.nonsingInvUnit (antiDiagRoot d) (by rwa [det_antiDiagRoot]), ?_⟩
      apply Units.ext
      change (antiDiagRoot d) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K)
      rw [antiDiagRoot_sq, hAeq]
    · have hcore := sq_root_formula_core hd hcsq hc
      let M : Matrix (Fin 2) (Fin 2) K := c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + d • 1)
      refine ⟨Matrix.nonsingInvUnit M (by rwa [hcore.2.1]), ?_⟩
      apply Units.ext
      change M ^ 2 = (A : Matrix (Fin 2) (Fin 2) K)
      exact hcore.1

end ArbitraryFieldCriteria

/-! ### Storage of `SL_2` Square Roots in `ESL_2` -/

section StorageCorollary

variable {K : Type*} [Field K]

/-- Corollary (`main.tex:1167-1172`): every square root in `GL_2(K)` of a matrix in `SL_2(K)`
belongs to `ESL_2(K)`. -/
theorem sq_root_of_SL2_mem_ESL2
    (A : SpecialLinearGroup (Fin 2) K) (B : GL (Fin 2) K)
    (hB : B ^ 2 = SpecialLinearGroup.toGL A) :
    B ∈ extendedSpecialLinearGroup (Fin 2) K := by
  rw [mem_extendedSpecialLinearGroup_iff]
  have hsq : (B.det : K) ^ 2 = 1 := by
    calc
      (B.det : K) ^ 2 = (((B ^ 2).det : Kˣ) : K) := by
        rw [map_pow, Units.val_pow_eq_pow_val]
      _ = ((SpecialLinearGroup.toGL A).det : K) := by rw [hB]
      _ = 1 := by simp
  exact sq_eq_one_iff.mp hsq

/-- Remark (`main.tex:1360-1362`): any `2 × 2` matrix `B` over `K` whose square lies in
`SL_2(K)` arises from an element of `ESL_2(K)`. -/
theorem exists_extendedSL_of_sq_eq_SL2
    (A : SpecialLinearGroup (Fin 2) K) (B : Matrix (Fin 2) (Fin 2) K)
    (hB : B ^ 2 = (A : Matrix (Fin 2) (Fin 2) K)) :
    ∃ g : extendedSpecialLinearGroup (Fin 2) K,
      ((g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = B := by
  have hsq : B.det ^ 2 = 1 := by
    rw [← Matrix.det_pow, hB, A.prop]
  exact ⟨extendedSLOfMatrix B (sq_eq_one_iff.mp hsq), coe_extendedSLOfMatrix B _⟩

end StorageCorollary

/-! ### Corollary `\label{CriterionSL(2,p)}`: Legendre-Symbol Criteria over `ZMod p` -/

section PrimeFieldCriteria

variable {p : ℕ} [Fact p.Prime]

/-- Characterization of squares in `ZMod p` via the Legendre symbol. -/
theorem isSquare_zmod_iff_legendreSym (x : ZMod p) :
    IsSquare x ↔ legendreSym p (x.val : ℤ) = 0 ∨ legendreSym p (x.val : ℤ) = 1 := by
  have hcast : ((x.val : ℤ) : ZMod p) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  by_cases hx : x = 0
  · subst hx
    constructor
    · intro _
      left
      exact (legendreSym.eq_zero_iff p _).mpr hcast
    · intro _
      exact ⟨0, by simp⟩
  · have hne : ((x.val : ℤ) : ZMod p) ≠ 0 := by rwa [hcast]
    have hleg0 : legendreSym p (x.val : ℤ) ≠ 0 := by
      intro h0
      exact hne ((legendreSym.eq_zero_iff p _).mp h0)
    have h1 : IsSquare x ↔ legendreSym p (x.val : ℤ) = 1 := by
      simpa [hcast] using (legendreSym.eq_one_iff p hne).symm
    rw [h1]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hleg0⟩

private theorem isSquare_zmod_iff_legendreSym_eq_one {x : ZMod p} (hx : x ≠ 0) :
    IsSquare x ↔ legendreSym p (x.val : ℤ) = 1 := by
  have hcast : ((x.val : ℤ) : ZMod p) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hne : ((x.val : ℤ) : ZMod p) ≠ 0 := by rwa [hcast]
  simpa [hcast] using (legendreSym.eq_one_iff p hne).symm

private theorem not_isSquare_zmod_iff_legendreSym_eq_neg_one (x : ZMod p) :
    ¬ IsSquare x ↔ legendreSym p (x.val : ℤ) = -1 := by
  have hcast : ((x.val : ℤ) : ZMod p) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simpa [hcast] using (legendreSym.eq_neg_one_iff p (a := (x.val : ℤ))).symm

private theorem trace_add_two_ne_zero_of_isSimple_SL2
    {K : Type*} [Field K] {A : SpecialLinearGroup (Fin 2) K}
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K)) :
    (A : Matrix (Fin 2) (Fin 2) K).trace + 2 ≠ 0 := by
  intro h0
  exact not_isSimpleMatrix_of_trace_add_two_mul_eq_zero
    (d := (1 : K)) (by rw [one_pow, A.prop]) (by simpa using h0) hA

private theorem trace_sub_two_ne_zero_of_isSimple_SL2
    {K : Type*} [Field K] {A : SpecialLinearGroup (Fin 2) K}
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K)) :
    (A : Matrix (Fin 2) (Fin 2) K).trace - 2 ≠ 0 := by
  intro h0
  exact not_isSimpleMatrix_of_trace_add_two_mul_eq_zero
    (d := (-1 : K)) (by rw [neg_one_sq, A.prop])
    (by simpa [sub_eq_add_neg] using h0) hA

/-- Corollary `\label{CriterionSL(2,p)}` (`SL_2` part, `main.tex:1175-1186`): a simple matrix
`A ∈ SL_2(ZMod p)` has a square root in `SL_2(ZMod p)` if and only if
`legendreSym p (tr A + 2) = 1`. -/
theorem exists_sq_eq_in_SL2_zmod_iff
    (A : SpecialLinearGroup (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    (∃ B : SpecialLinearGroup (Fin 2) (ZMod p), B ^ 2 = A) ↔
      legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2).val : ℤ) = 1 := by
  rw [exists_sq_eq_in_SL2_iff A (Or.inl hA),
    isSquare_zmod_iff_legendreSym_eq_one (trace_add_two_ne_zero_of_isSimple_SL2 hA)]

/-- Corollary `\label{CriterionSL(2,p)}` (`ESL_2` part, `main.tex:1188-1192`): a simple matrix
`A ∈ SL_2(ZMod p)` has a square root in `ESL_2(ZMod p)` if and only if
`legendreSym p (tr A + 2) = 1` or `legendreSym p (tr A - 2) = 1`. -/
theorem exists_sq_eq_in_ESL2_zmod_iff
    (A : SpecialLinearGroup (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    (∃ B : extendedSpecialLinearGroup (Fin 2) (ZMod p),
        B ^ 2 = slToExtendedSL (Fin 2) (ZMod p) A) ↔
      legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2).val : ℤ) = 1 ∨
        legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace - 2).val : ℤ) = 1 := by
  rw [exists_sq_eq_in_ESL2_iff A (Or.inl hA),
    isSquare_zmod_iff_legendreSym_eq_one (trace_add_two_ne_zero_of_isSimple_SL2 hA),
    isSquare_zmod_iff_legendreSym_eq_one (trace_sub_two_ne_zero_of_isSimple_SL2 hA)]

/-- Corollary `\label{CriterionSL(2,p)}` (coset `ESL_2 \ SL_2`, `main.tex:1193`): for odd
prime `p`, a simple matrix `A ∈ SL_2(ZMod p)` has a square root in `ESL_2 \ SL_2` iff
`legendreSym p (tr A - 2) = 1`. -/
theorem exists_sq_eq_in_ESL2_diff_SL2_zmod_iff
    (hp : p ≠ 2) (A : SpecialLinearGroup (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    (∃ B : extendedSpecialLinearGroup (Fin 2) (ZMod p),
        B ∉ slSubgroup (Fin 2) (ZMod p) ∧ B ^ 2 = slToExtendedSL (Fin 2) (ZMod p) A) ↔
      legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace - 2).val : ℤ) = 1 := by
  rw [exists_sq_eq_in_ESL2_diff_SL2_iff (two_ne_zero_zmod hp) A (Or.inl hA),
    isSquare_zmod_iff_legendreSym_eq_one (trace_sub_two_ne_zero_of_isSimple_SL2 hA)]

/-- Corollary `\label{CriterionSL(2,p)}` (roots exclusively in `ESL_2 \ SL_2`,
`main.tex:1193`): for odd prime `p`, a simple matrix `A ∈ SL_2(ZMod p)` has all its `ESL_2`
square roots outside `SL_2` iff `legendreSym p (tr A - 2) = 1` and
`legendreSym p (tr A + 2) = -1`. -/
theorem all_sq_roots_in_ESL2_diff_SL2_zmod_iff
    (hp : p ≠ 2) (A : SpecialLinearGroup (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    ((∃ B : extendedSpecialLinearGroup (Fin 2) (ZMod p),
        B ^ 2 = slToExtendedSL (Fin 2) (ZMod p) A) ∧
      (∀ B : extendedSpecialLinearGroup (Fin 2) (ZMod p),
        B ^ 2 = slToExtendedSL (Fin 2) (ZMod p) A → B ∉ slSubgroup (Fin 2) (ZMod p))) ↔
      legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace - 2).val : ℤ) = 1 ∧
        legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2).val : ℤ) = -1 := by
  rw [all_sq_roots_in_ESL2_diff_SL2_iff (two_ne_zero_zmod hp) A (Or.inl hA),
    isSquare_zmod_iff_legendreSym_eq_one (trace_sub_two_ne_zero_of_isSimple_SL2 hA),
    not_isSquare_zmod_iff_legendreSym_eq_neg_one]

/-- Corollary `\label{CriterionSL(2,p)}` (roots exclusively in `SL_2`, `main.tex:1193`): for
odd prime `p`, a simple matrix `A ∈ SL_2(ZMod p)` has all its `ESL_2` square roots in `SL_2`
iff `legendreSym p (tr A + 2) = 1` and `legendreSym p (tr A - 2) = -1`. -/
theorem all_sq_roots_in_SL2_zmod_iff
    (hp : p ≠ 2) (A : SpecialLinearGroup (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    ((∃ B : extendedSpecialLinearGroup (Fin 2) (ZMod p),
        B ^ 2 = slToExtendedSL (Fin 2) (ZMod p) A) ∧
      (∀ B : extendedSpecialLinearGroup (Fin 2) (ZMod p),
        B ^ 2 = slToExtendedSL (Fin 2) (ZMod p) A → B ∈ slSubgroup (Fin 2) (ZMod p))) ↔
      legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2).val : ℤ) = 1 ∧
        legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace - 2).val : ℤ) = -1 := by
  rw [all_sq_roots_in_SL2_iff (two_ne_zero_zmod hp) A (Or.inl hA),
    isSquare_zmod_iff_legendreSym_eq_one (trace_add_two_ne_zero_of_isSimple_SL2 hA),
    not_isSquare_zmod_iff_legendreSym_eq_neg_one]

/-- Corollary `\label{CriterionSL(2,p)}` (roots in both cosets, `main.tex:1194`): for odd
prime `p`, a simple matrix `A ∈ SL_2(ZMod p)` has square roots in both cosets iff
`legendreSym p (tr A + 2) = 1` and `legendreSym p (tr A - 2) = 1`. -/
theorem exists_sq_roots_in_both_cosets_zmod_iff
    (hp : p ≠ 2) (A : SpecialLinearGroup (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    ((∃ B : extendedSpecialLinearGroup (Fin 2) (ZMod p),
        B ∈ slSubgroup (Fin 2) (ZMod p) ∧ B ^ 2 = slToExtendedSL (Fin 2) (ZMod p) A) ∧
      (∃ B : extendedSpecialLinearGroup (Fin 2) (ZMod p),
        B ∉ slSubgroup (Fin 2) (ZMod p) ∧ B ^ 2 = slToExtendedSL (Fin 2) (ZMod p) A)) ↔
      legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2).val : ℤ) = 1 ∧
        legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace - 2).val : ℤ) = 1 := by
  rw [exists_sq_roots_in_both_cosets_iff (two_ne_zero_zmod hp) A (Or.inl hA),
    isSquare_zmod_iff_legendreSym_eq_one (trace_add_two_ne_zero_of_isSimple_SL2 hA),
    isSquare_zmod_iff_legendreSym_eq_one (trace_sub_two_ne_zero_of_isSimple_SL2 hA)]

/-- Corollary `\label{CriterionSL(2,p)}` (`GL_2` part, `main.tex:1197-1200`): a simple matrix
`A ∈ GL_2(ZMod p)` has a square root in `GL_2(ZMod p)` iff there exists `d ∈ ZMod p` with
`d ^ 2 = det A` and `legendreSym p (tr A + 2 * d) = 1`. -/
theorem exists_sq_eq_in_GL2_zmod_iff
    (A : GL (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    (∃ B : GL (Fin 2) (ZMod p), B ^ 2 = A) ↔
      ∃ d : ZMod p, d ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det ∧
        legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2 * d).val : ℤ) = 1 := by
  rw [exists_sq_eq_in_GL2_iff A (Or.inl hA)]
  refine exists_congr fun d ↦ and_congr_right fun hd ↦ ?_
  have hne : (A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2 * d ≠ 0 := fun h0 ↦
    not_isSimpleMatrix_of_trace_add_two_mul_eq_zero hd h0 hA
  exact isSquare_zmod_iff_legendreSym_eq_one hne

/-- Corollary `\label{CriterionSL(2,p)}` (`\in {0, 1}` form for simple or scalar `SL_2`,
`main.tex:1185`): `A ∈ SL_2(ZMod p)` has a square root in `SL_2(ZMod p)` iff
`legendreSym p (tr A + 2) ∈ {0, 1}`. -/
theorem exists_sq_eq_in_SL2_zmod_mem_zero_one_iff
    (A : SpecialLinearGroup (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p)) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    (∃ B : SpecialLinearGroup (Fin 2) (ZMod p), B ^ 2 = A) ↔
      legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2).val : ℤ) ∈
        ({0, 1} : Set ℤ) := by
  rw [exists_sq_eq_in_SL2_iff A hA, isSquare_zmod_iff_legendreSym]
  simp

/-- Corollary `\label{CriterionSL(2,p)}` (`\in {0, 1}` form for simple or scalar `ESL_2`,
`main.tex:1191`): `A ∈ SL_2(ZMod p)` has a square root in `ESL_2(ZMod p)` iff
`legendreSym p (tr A + 2) ∈ {0, 1}` or `legendreSym p (tr A - 2) ∈ {0, 1}`. -/
theorem exists_sq_eq_in_ESL2_zmod_mem_zero_one_iff
    (A : SpecialLinearGroup (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p)) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    (∃ B : extendedSpecialLinearGroup (Fin 2) (ZMod p),
        B ^ 2 = slToExtendedSL (Fin 2) (ZMod p) A) ↔
      legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2).val : ℤ) ∈
          ({0, 1} : Set ℤ) ∨
        legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace - 2).val : ℤ) ∈
          ({0, 1} : Set ℤ) := by
  rw [exists_sq_eq_in_ESL2_iff A hA, isSquare_zmod_iff_legendreSym, isSquare_zmod_iff_legendreSym]
  simp

/-- Corollary `\label{CriterionSL(2,p)}` (`\in {0, 1}` form for simple or scalar `GL_2`,
`main.tex:1199`): `A ∈ GL_2(ZMod p)` has a square root in `GL_2(ZMod p)` iff there exists
`d ∈ ZMod p` with `d ^ 2 = det A` and `legendreSym p (tr A + 2 * d) ∈ {0, 1}`. -/
theorem exists_sq_eq_in_GL2_zmod_mem_zero_one_iff
    (A : GL (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p)) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    (∃ B : GL (Fin 2) (ZMod p), B ^ 2 = A) ↔
      ∃ d : ZMod p, d ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det ∧
        legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2 * d).val : ℤ) ∈
          ({0, 1} : Set ℤ) := by
  rw [exists_sq_eq_in_GL2_iff A hA]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  rw [isSquare_zmod_iff_legendreSym]
  simp

end PrimeFieldCriteria

/-! ### Corollary for `GL_2(𝔽_2)` (`main.tex:1204-1207`) -/

section GL2OverF2

/-- Every element of a finite field of characteristic `2` is a square (Frobenius surjectivity). -/
theorem forall_isSquare_of_finite_charTwo
    {K : Type*} [Field K] [Finite K] [CharP K 2] (x : K) : IsSquare x := by
  have hinj : Function.Injective (fun y : K ↦ y ^ 2) := by
    intro y z hyz
    change y ^ 2 = z ^ 2 at hyz
    have hsub : (y - z) ^ 2 = 0 := by
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      calc
        (y - z) ^ 2 = y ^ 2 - 2 * y * z + z ^ 2 := by ring
        _ = y ^ 2 + z ^ 2 := by rw [h2]; ring
        _ = 2 * z ^ 2 := by rw [hyz]; ring
        _ = 0 := by rw [h2, zero_mul]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  rcases (Finite.injective_iff_surjective.mp hinj) x with ⟨y, hy⟩
  change y ^ 2 = x at hy
  exact ⟨y, by rw [← sq, hy]⟩

/-- Corollary (`main.tex:1204-1207`): for a simple or scalar matrix `A ∈ GL_2(𝔽_2)`, `A` has a
square root in `GL_2(𝔽_2)` iff `tr A` is a square in `𝔽_2`. -/
theorem exists_sq_eq_in_GL2_F2_iff
    (A : GL (Fin 2) (ZMod 2))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 2))) :
    (∃ B : GL (Fin 2) (ZMod 2), B ^ 2 = A) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace) := by
  rw [exists_sq_eq_in_GL2_iff A hA]
  have h2 : (2 : ZMod 2) = 0 := by decide
  constructor
  · rintro ⟨d, _, hsq⟩
    simpa [h2] using hsq
  · intro hsq
    have hdet : (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 := by
      have hu : IsUnit (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).det := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply]
        exact (Matrix.GeneralLinearGroup.det A).isUnit
      have hne : (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ≠ 0 := hu.ne_zero
      generalize (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = x at hne ⊢
      fin_cases x
      · exact absurd rfl hne
      · rfl
    refine ⟨1, by simp [hdet], by simpa [h2] using hsq⟩

/-- Corollary (`main.tex:1204-1207`, Legendre-symbol form): for a simple or scalar matrix
`A ∈ GL_2(𝔽_2)`, `A` has a square root in `GL_2(𝔽_2)` iff
`legendreSym 2 (tr A) ∈ {0, 1}`. -/
theorem exists_sq_eq_in_GL2_F2_iff_legendreSym
    (A : GL (Fin 2) (ZMod 2))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 2))) :
    (∃ B : GL (Fin 2) (ZMod 2), B ^ 2 = A) ↔
      legendreSym 2 (((A : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace).val : ℤ) ∈
        ({0, 1} : Set ℤ) := by
  rw [exists_sq_eq_in_GL2_F2_iff A hA, isSquare_zmod_iff_legendreSym]
  simp

/-- Every simple or scalar matrix in `GL_2(𝔽_2)` has a square root in `GL_2(𝔽_2)`. -/
theorem exists_sq_eq_in_GL2_F2_of_isSimple_or_isScalar
    (A : GL (Fin 2) (ZMod 2))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∨
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 2))) :
    ∃ B : GL (Fin 2) (ZMod 2), B ^ 2 = A :=
  (exists_sq_eq_in_GL2_F2_iff A hA).mpr (forall_isSquare_of_finite_charTwo _)

end GL2OverF2

/-! ### Diagonalizable Matrices over Arbitrary Fields, `ℚ`, `ℝ`, and `𝔽_{2^n}` -/

section DiagonalizableCriteria

/-- Remark (`main.tex:1209-1214`): every diagonalizable `2 × 2` matrix over an arbitrary field
`K` is either simple or scalar. -/
theorem isSimpleMatrix_or_isScalarMatrix_of_isDiagonalizable
    {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K} (hA : A.IsDiagonalizable) :
    IsSimpleMatrix A ∨ IsScalarMatrix A := by
  rcases Matrix.isDiagonalizable_iff.mp hA with ⟨u, d, hconj⟩
  by_cases hd : d 0 = d 1
  · right
    rw [isScalarMatrix_iff]
    refine ⟨d 0, ?_⟩
    have hdiag : Matrix.diagonal d = (d 0) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hd]
    rw [hdiag] at hconj
    have hmul := congrArg (fun M ↦ (u : Matrix (Fin 2) (Fin 2) K) * M *
      ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) hconj
    have hu1 : (u : Matrix (Fin 2) (Fin 2) K) *
        ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hleft : (u : Matrix (Fin 2) (Fin 2) K) *
        (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * A *
          (u : Matrix (Fin 2) (Fin 2) K)) *
        ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = A := by
      calc
        (u : Matrix (Fin 2) (Fin 2) K) *
            (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * A *
              (u : Matrix (Fin 2) (Fin 2) K)) *
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
            = ((u : Matrix (Fin 2) (Fin 2) K) *
                ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) * A *
              ((u : Matrix (Fin 2) (Fin 2) K) *
                ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) := by
              simp only [Matrix.mul_assoc]
        _ = A := by rw [hu1, Matrix.one_mul, Matrix.mul_one]
    have hright : (u : Matrix (Fin 2) (Fin 2) K) *
        ((d 0) • (1 : Matrix (Fin 2) (Fin 2) K)) *
        ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        (d 0) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu1]
    rw [hleft, hright] at hmul
    exact hmul
  · left
    rw [isSimpleMatrix_iff]
    have hcp : A.charpoly = (Matrix.diagonal d).charpoly := by
      have hu1 : (u : Matrix (Fin 2) (Fin 2) K) *
          ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
    rw [hcp, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    have hcop : IsCoprime (X - C (d 0) : K[X]) (X - C (d 1)) := by
      refine ⟨C ((d 1 - d 0)⁻¹), -C ((d 1 - d 0)⁻¹), ?_⟩
      have hne : d 1 - d 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
      calc
        C (d 1 - d 0)⁻¹ * (X - C (d 0)) + -C (d 1 - d 0)⁻¹ * (X - C (d 1))
            = C (d 1 - d 0)⁻¹ * C (d 1 - d 0) := by rw [map_sub]; ring
        _ = C ((d 1 - d 0)⁻¹ * (d 1 - d 0)) := by rw [← map_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
    exact Polynomial.Separable.mul Polynomial.separable_X_sub_C Polynomial.separable_X_sub_C hcop

/-- Remark (`main.tex:1209-1214`): square-root criterion for diagonalizable matrices in
`SL_2(ℚ)`. -/
theorem exists_sq_eq_in_SL2_rat_of_isDiagonalizable
    (A : SpecialLinearGroup (Fin 2) ℚ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℚ).IsDiagonalizable) :
    (∃ B : SpecialLinearGroup (Fin 2) ℚ, B ^ 2 = A) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) ℚ).trace + 2) :=
  exists_sq_eq_in_SL2_iff A (isSimpleMatrix_or_isScalarMatrix_of_isDiagonalizable hA)

/-- Remark (`main.tex:1209-1214`): square-root criterion for diagonalizable matrices in
`GL_2(ℚ)`. -/
theorem exists_sq_eq_in_GL2_rat_of_isDiagonalizable
    (A : GL (Fin 2) ℚ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℚ).IsDiagonalizable) :
    (∃ B : GL (Fin 2) ℚ, B ^ 2 = A) ↔
      ∃ d : ℚ, d ^ 2 = (A : Matrix (Fin 2) (Fin 2) ℚ).det ∧
        IsSquare ((A : Matrix (Fin 2) (Fin 2) ℚ).trace + 2 * d) :=
  exists_sq_eq_in_GL2_iff A (isSimpleMatrix_or_isScalarMatrix_of_isDiagonalizable hA)

/-- Remark (`main.tex:1209-1214`): square-root criterion for diagonalizable matrices in
`SL_2(ℝ)`, stated using the real nonnegativity quadraticity criterion `0 ≤ tr A + 2`. -/
theorem exists_sq_eq_in_SL2_real_of_isDiagonalizable
    (A : SpecialLinearGroup (Fin 2) ℝ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ).IsDiagonalizable) :
    (∃ B : SpecialLinearGroup (Fin 2) ℝ, B ^ 2 = A) ↔
      0 ≤ (A : Matrix (Fin 2) (Fin 2) ℝ).trace + 2 := by
  rw [exists_sq_eq_in_SL2_iff A (isSimpleMatrix_or_isScalarMatrix_of_isDiagonalizable hA),
    Real.isSquare_iff]

/-- Remark (`main.tex:1209-1214`): square-root criterion for diagonalizable matrices in
`GL_2(ℝ)`. -/
theorem exists_sq_eq_in_GL2_real_of_isDiagonalizable
    (A : GL (Fin 2) ℝ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ).IsDiagonalizable) :
    (∃ B : GL (Fin 2) ℝ, B ^ 2 = A) ↔
      ∃ d : ℝ, d ^ 2 = (A : Matrix (Fin 2) (Fin 2) ℝ).det ∧
        0 ≤ (A : Matrix (Fin 2) (Fin 2) ℝ).trace + 2 * d := by
  rw [exists_sq_eq_in_GL2_iff A (isSimpleMatrix_or_isScalarMatrix_of_isDiagonalizable hA)]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ Real.isSquare_iff

/-- Remark (`main.tex:1209-1214`): square-root criterion in `ESL_2(ℚ)` for diagonalizable
matrices `A ∈ SL_2(ℚ)`. -/
theorem exists_sq_eq_in_ESL2_rat_of_isDiagonalizable
    (A : SpecialLinearGroup (Fin 2) ℚ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℚ).IsDiagonalizable) :
    (∃ B : extendedSpecialLinearGroup (Fin 2) ℚ, B ^ 2 = slToExtendedSL (Fin 2) ℚ A) ↔
      IsSquare ((A : Matrix (Fin 2) (Fin 2) ℚ).trace + 2) ∨
        IsSquare ((A : Matrix (Fin 2) (Fin 2) ℚ).trace - 2) :=
  exists_sq_eq_in_ESL2_iff A (isSimpleMatrix_or_isScalarMatrix_of_isDiagonalizable hA)

/-- Remark (`main.tex:1209-1214`): square-root criterion in `ESL_2(ℝ)` for diagonalizable
matrices `A ∈ SL_2(ℝ)`. -/
theorem exists_sq_eq_in_ESL2_real_of_isDiagonalizable
    (A : SpecialLinearGroup (Fin 2) ℝ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ).IsDiagonalizable) :
    (∃ B : extendedSpecialLinearGroup (Fin 2) ℝ, B ^ 2 = slToExtendedSL (Fin 2) ℝ A) ↔
      0 ≤ (A : Matrix (Fin 2) (Fin 2) ℝ).trace + 2 ∨
        0 ≤ (A : Matrix (Fin 2) (Fin 2) ℝ).trace - 2 := by
  rw [exists_sq_eq_in_ESL2_iff A (isSimpleMatrix_or_isScalarMatrix_of_isDiagonalizable hA),
    Real.isSquare_iff, Real.isSquare_iff]

/-- Corollary (`main.tex:1221-1225`, general form): if every element of a field `K` is a square,
then every diagonalizable `2 × 2` matrix over `K` is a square. -/
theorem exists_sq_eq_of_isDiagonalizable_of_forall_isSquare
    {K : Type*} [Field K] (hsq : ∀ x : K, IsSquare x)
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A.IsDiagonalizable) :
    ∃ B : Matrix (Fin 2) (Fin 2) K, B ^ 2 = A := by
  rcases Matrix.isDiagonalizable_iff.mp hA with ⟨u, d, hconj⟩
  rcases hsq (d 0) with ⟨r0, hr0⟩
  rcases hsq (d 1) with ⟨r1, hr1⟩
  let r : Fin 2 → K := fun i ↦ match i with | 0 => r0 | 1 => r1
  have hr_sq : Matrix.diagonal r * Matrix.diagonal r = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i
    · exact hr0.symm
    · exact hr1.symm
  have hu1 : (u : Matrix (Fin 2) (Fin 2) K) *
      ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hu2 : ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      (u : Matrix (Fin 2) (Fin 2) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨(u : Matrix (Fin 2) (Fin 2) K) * Matrix.diagonal r *
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K), ?_⟩
  calc
    ((u : Matrix (Fin 2) (Fin 2) K) * Matrix.diagonal r *
        ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) ^ 2
        = (u : Matrix (Fin 2) (Fin 2) K) * Matrix.diagonal r *
            (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
              (u : Matrix (Fin 2) (Fin 2) K)) *
            Matrix.diagonal r *
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
          rw [sq]; simp only [Matrix.mul_assoc]
    _ = (u : Matrix (Fin 2) (Fin 2) K) * (Matrix.diagonal r * Matrix.diagonal r) *
          ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
          rw [hu2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (u : Matrix (Fin 2) (Fin 2) K) *
          (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * A *
            (u : Matrix (Fin 2) (Fin 2) K)) *
          ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
          rw [hr_sq, hconj]
    _ = ((u : Matrix (Fin 2) (Fin 2) K) *
          ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) * A *
        ((u : Matrix (Fin 2) (Fin 2) K) *
          ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) := by
          simp only [Matrix.mul_assoc]
    _ = A := by rw [hu1, Matrix.one_mul, Matrix.mul_one]

/-- Invertible version of `exists_sq_eq_of_isDiagonalizable_of_forall_isSquare`. -/
theorem exists_sq_eq_in_GL2_of_isDiagonalizable_of_forall_isSquare
    {K : Type*} [Field K] (hsq : ∀ x : K, IsSquare x)
    (A : GL (Fin 2) K) (hA : (A : Matrix (Fin 2) (Fin 2) K).IsDiagonalizable) :
    ∃ B : GL (Fin 2) K, B ^ 2 = A := by
  rcases exists_sq_eq_of_isDiagonalizable_of_forall_isSquare hsq hA with ⟨M, hM⟩
  have hunit : IsUnit M.det := by
    have hdetA : IsUnit (A : Matrix (Fin 2) (Fin 2) K).det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      exact (Matrix.GeneralLinearGroup.det A).isUnit
    rw [← hM, sq, Matrix.det_mul] at hdetA
    exact isUnit_of_mul_isUnit_left hdetA
  refine ⟨Matrix.nonsingInvUnit M hunit, ?_⟩
  apply Units.ext
  change M ^ 2 = (A : Matrix (Fin 2) (Fin 2) K)
  exact hM

/-- Corollary (`main.tex:1221-1225`): every diagonalizable `2 × 2` matrix over `𝔽_2` is a
square over `𝔽_2`. -/
theorem exists_sq_eq_of_isDiagonalizable_F2
    {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} (hA : A.IsDiagonalizable) :
    ∃ B : Matrix (Fin 2) (Fin 2) (ZMod 2), B ^ 2 = A :=
  exists_sq_eq_of_isDiagonalizable_of_forall_isSquare forall_isSquare_of_finite_charTwo hA

/-- Corollary (`main.tex:1221-1225`): every diagonalizable `2 × 2` matrix over `𝔽_{2^n}` is a
square over `𝔽_{2^n}`. -/
theorem exists_sq_eq_of_isDiagonalizable_galoisField_two (n : ℕ)
    {A : Matrix (Fin 2) (Fin 2) (GaloisField 2 n)} (hA : A.IsDiagonalizable) :
    ∃ B : Matrix (Fin 2) (Fin 2) (GaloisField 2 n), B ^ 2 = A :=
  exists_sq_eq_of_isDiagonalizable_of_forall_isSquare forall_isSquare_of_finite_charTwo hA

/-- Invertible version over `𝔽_{2^n}`: every diagonalizable matrix in `GL_2(𝔽_{2^n})` is a
square in `GL_2(𝔽_{2^n})`. -/
theorem exists_sq_eq_in_GL2_of_isDiagonalizable_galoisField_two (n : ℕ)
    (A : GL (Fin 2) (GaloisField 2 n))
    (hA : (A : Matrix (Fin 2) (Fin 2) (GaloisField 2 n)).IsDiagonalizable) :
    ∃ B : GL (Fin 2) (GaloisField 2 n), B ^ 2 = A :=
  exists_sq_eq_in_GL2_of_isDiagonalizable_of_forall_isSquare
    forall_isSquare_of_finite_charTwo A hA

end DiagonalizableCriteria

/-! ### Explicit Square-Root and Fourth-Root Formulas -/

section ExplicitFormulas

variable {K : Type*} [Field K]

/-- Proposition `\label{formula}` (`SL_2` branch, `main.tex:1229-1291`): explicit closed-form
and coordinate formula for the square roots `± c⁻¹ • (A + 1)` in `SL_2(K)` whenever
`c ^ 2 = tr A + 2` and `c ≠ 0`. -/
theorem sq_root_formula_SL2
    (A : SpecialLinearGroup (Fin 2) K) {c : K} (hc : c ≠ 0)
    (hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2) :
    let B : Matrix (Fin 2) (Fin 2) K := c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + 1)
    B ^ 2 = (A : Matrix (Fin 2) (Fin 2) K) ∧ B.det = 1 ∧
      (-B) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K) ∧ (-B).det = 1 ∧
      B = c⁻¹ • Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (A : Matrix (Fin 2) (Fin 2) K) 0 0 + 1
        | 0, 1 => (A : Matrix (Fin 2) (Fin 2) K) 0 1
        | 1, 0 => (A : Matrix (Fin 2) (Fin 2) K) 1 0
        | 1, 1 => (A : Matrix (Fin 2) (Fin 2) K) 1 1 + 1) := by
  have hd : (1 : K) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).det := by rw [one_pow, A.prop]
  have hcsq' : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * 1 := by simpa using hcsq
  have hcore := sq_root_formula_core hd hcsq' hc
  intro B
  have hBeq : B = c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + (1 : K) • 1) := by simp [B]
  have hsq : B ^ 2 = (A : Matrix (Fin 2) (Fin 2) K) := by rw [hBeq]; exact hcore.1
  have hdet : B.det = 1 := by rw [hBeq]; exact hcore.2.1
  refine ⟨hsq, hdet, by rw [neg_sq, hsq], ?_, ?_⟩
  · rw [Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul, hdet]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B] <;> ring

/-- Proposition `\label{formula}` (`ESL_2` branch, `main.tex:1293-1308`): explicit closed-form
and coordinate formula for the square roots `± c⁻¹ • (A - 1)` with determinant `-1` whenever
`c ^ 2 = tr A - 2` and `c ≠ 0`. -/
theorem sq_root_formula_ESL2
    (A : SpecialLinearGroup (Fin 2) K) {c : K} (hc : c ≠ 0)
    (hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace - 2) :
    let B : Matrix (Fin 2) (Fin 2) K := c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) - 1)
    B ^ 2 = (A : Matrix (Fin 2) (Fin 2) K) ∧ B.det = -1 ∧
      (-B) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K) ∧ (-B).det = -1 ∧
      B = c⁻¹ • Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (A : Matrix (Fin 2) (Fin 2) K) 0 0 - 1
        | 0, 1 => (A : Matrix (Fin 2) (Fin 2) K) 0 1
        | 1, 0 => (A : Matrix (Fin 2) (Fin 2) K) 1 0
        | 1, 1 => (A : Matrix (Fin 2) (Fin 2) K) 1 1 - 1) := by
  have hd : (-1 : K) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).det := by rw [neg_one_sq, A.prop]
  have hcsq' : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * (-1) := by
    rw [hcsq]; ring
  have hcore := sq_root_formula_core hd hcsq' hc
  intro B
  have hBeq : B = c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + (-1 : K) • 1) := by
    simp [B, sub_eq_add_neg]
  have hsq : B ^ 2 = (A : Matrix (Fin 2) (Fin 2) K) := by rw [hBeq]; exact hcore.1
  have hdet : B.det = -1 := by rw [hBeq]; exact hcore.2.1
  refine ⟨hsq, hdet, by rw [neg_sq, hsq], ?_, ?_⟩
  · rw [Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul, hdet]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B]

/-- Proposition `\label{formula}` (`ZMod p` `SL_2` specialization, `main.tex:1229-1244`):
for a simple matrix `A ∈ SL_2(ZMod p)` with `legendreSym p (tr A + 2) = 1`, there exists
nonzero `c ∈ ZMod p` with `c ^ 2 = tr A + 2` giving explicit `SL_2` square roots
`± c⁻¹ • (A + 1)`. -/
theorem sq_root_formula_SL2_zmod {p : ℕ} [Fact p.Prime]
    (A : SpecialLinearGroup (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p)))
    (hleg : legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2).val : ℤ) = 1) :
    ∃ c : ZMod p, c ≠ 0 ∧ c ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2 ∧
      let B : Matrix (Fin 2) (Fin 2) (ZMod p) :=
        c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) (ZMod p)) + 1)
      B ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)) ∧ B.det = 1 ∧
        (-B) ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)) ∧ (-B).det = 1 := by
  have hne := trace_add_two_ne_zero_of_isSimple_SL2 hA
  rcases (isSquare_zmod_iff_legendreSym_eq_one hne).mpr hleg with ⟨c, hc_sq⟩
  have hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2 := by rw [sq, ← hc_sq]
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hcsq
    exact hne hcsq.symm
  have hform := sq_root_formula_SL2 A hc hcsq
  exact ⟨c, hc, hcsq, hform.1, hform.2.1, hform.2.2.1, hform.2.2.2.1⟩

/-- Proposition `\label{formula}` (`ZMod p` `ESL_2` specialization, `main.tex:1293-1308`):
for a simple matrix `A ∈ SL_2(ZMod p)` with `legendreSym p (tr A - 2) = 1`, there exists
nonzero `c ∈ ZMod p` with `c ^ 2 = tr A - 2` giving explicit determinant-`-1` square roots
`± c⁻¹ • (A - 1)`. -/
theorem sq_root_formula_ESL2_zmod {p : ℕ} [Fact p.Prime]
    (A : SpecialLinearGroup (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p)))
    (hleg : legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace - 2).val : ℤ) = 1) :
    ∃ c : ZMod p, c ≠ 0 ∧ c ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace - 2 ∧
      let B : Matrix (Fin 2) (Fin 2) (ZMod p) :=
        c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) (ZMod p)) - 1)
      B ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)) ∧ B.det = -1 ∧
        (-B) ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)) ∧ (-B).det = -1 := by
  have hne := trace_sub_two_ne_zero_of_isSimple_SL2 hA
  rcases (isSquare_zmod_iff_legendreSym_eq_one hne).mpr hleg with ⟨c, hc_sq⟩
  have hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace - 2 := by rw [sq, ← hc_sq]
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hcsq
    exact hne hcsq.symm
  have hform := sq_root_formula_ESL2 A hc hcsq
  exact ⟨c, hc, hcsq, hform.1, hform.2.1, hform.2.2.1, hform.2.2.2.1⟩

/-- Corollary `\label{formulaGL}` (`main.tex:1331-1350`): explicit closed-form square-root
formula `± c⁻¹ • (A + d • 1)` in `GL_2(K)` whenever `d ^ 2 = det A`, `c ^ 2 = tr A + 2 * d`,
and `c ≠ 0`. -/
theorem sq_root_formula_GL2
    (A : GL (Fin 2) K) {d c : K}
    (hd : d ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).det)
    (hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * d) (hc : c ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) K := c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + d • 1)
    B ^ 2 = (A : Matrix (Fin 2) (Fin 2) K) ∧ B.det = d ∧ IsUnit B.det ∧
      (-B) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K) ∧ (-B).det = d := by
  have hcore := sq_root_formula_core hd hcsq hc
  have hd_unit : IsUnit d := by
    have hdet_unit : IsUnit (A : Matrix (Fin 2) (Fin 2) K).det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      exact (Matrix.GeneralLinearGroup.det A).isUnit
    rw [← hd, sq] at hdet_unit
    exact isUnit_of_mul_isUnit_left hdet_unit
  intro B
  refine ⟨hcore.1, hcore.2.1, by rwa [hcore.2.1], by rw [neg_sq, hcore.1], ?_⟩
  rw [Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul, hcore.2.1]

/-- Corollary `\label{formulaGL}` (`ZMod p` specialization, `main.tex:1331-1336`): for a simple
matrix `A ∈ GL_2(ZMod p)` with `d ^ 2 = det A` and `tr A + 2 * d` a square in `ZMod p`, the
denominator `c` is automatically nonzero and `± c⁻¹ • (A + d • 1)` gives invertible square
roots of `A`. -/
theorem sq_root_formula_GL2_zmod {p : ℕ} [Fact p.Prime]
    (A : GL (Fin 2) (ZMod p))
    (hA : IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p)))
    {d : ZMod p} (hd : d ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det)
    (hleg : legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2 * d).val : ℤ) = 0 ∨
      legendreSym p (((A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2 * d).val : ℤ) = 1) :
    ∃ c : ZMod p, c ≠ 0 ∧ c ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2 * d ∧
      let B : Matrix (Fin 2) (Fin 2) (ZMod p) :=
        c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) (ZMod p)) + d • 1)
      B ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)) ∧ B.det = d ∧ IsUnit B.det := by
  have hne : (A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2 * d ≠ 0 := fun h0 ↦
    not_isSimpleMatrix_of_trace_add_two_mul_eq_zero hd h0 hA
  rcases (isSquare_zmod_iff_legendreSym _).mpr hleg with ⟨c, hc_sq⟩
  have hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2 * d := by rw [sq, ← hc_sq]
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hcsq
    exact hne hcsq.symm
  have hform := sq_root_formula_GL2 A hd hcsq hc
  exact ⟨c, hc, hcsq, hform.1, hform.2.1, hform.2.2.1⟩

/-- Repaired 4th-root Corollary (`SL_2` branch, `main.tex:1352-1358`): iterating the `SL_2`
square-root formula yields `C = (c * r)⁻¹ • (A + (1 + c) • 1)` with `C ^ 4 = A` and
`det C = 1` (restoring the factor `c` omitted in the preprint's denominator). -/
theorem fourth_root_formula_SL2
    (A : SpecialLinearGroup (Fin 2) K) {c r : K}
    (hc : c ≠ 0) (hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2)
    (hr : r ≠ 0) (hrsq : r ^ 2 = c + 2) :
    let C : Matrix (Fin 2) (Fin 2) K :=
      (c * r)⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + (1 + c) • 1)
    C ^ 4 = (A : Matrix (Fin 2) (Fin 2) K) ∧ C.det = 1 ∧
      (-C) ^ 4 = (A : Matrix (Fin 2) (Fin 2) K) ∧ (-C).det = 1 := by
  have hdA : (1 : K) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).det := by rw [one_pow, A.prop]
  have hcsq' : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * 1 := by simpa using hcsq
  have hB := sq_root_formula_core hdA hcsq' hc
  let B : Matrix (Fin 2) (Fin 2) K := c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + (1 : K) • 1)
  have hdB : (1 : K) ^ 2 = B.det := by rw [one_pow, hB.2.1]
  have hrsq' : r ^ 2 = B.trace + 2 * 1 := by rw [hB.2.2, mul_one]; exact hrsq
  have hC := sq_root_formula_core hdB hrsq' hr
  intro C
  have hCeq : C = r⁻¹ • (B + (1 : K) • 1) := by
    ext i j
    simp only [C, B, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, one_smul]
    field_simp [hc, hr]
    ring
  have hC4 : C ^ 4 = (A : Matrix (Fin 2) (Fin 2) K) := by
    have h4 : C ^ 4 = (C ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h4, hCeq, hC.1]
    exact hB.1
  have hCdet : C.det = 1 := by rw [hCeq]; exact hC.2.1
  refine ⟨hC4, hCdet, ?_, ?_⟩
  · rw [show (-C) ^ 4 = C ^ 4 from (by decide : Even 4).neg_pow C, hC4]
  · rw [Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul, hCdet]

/-- Repaired 4th-root Corollary (`ESL_2` branch, `main.tex:1352-1358`): when `r ^ 2 = c - 2`
and `r ≠ 0`, `C = (c * r)⁻¹ • (A + (1 - c) • 1)` satisfies `C ^ 4 = A` and `det C = -1`. -/
theorem fourth_root_formula_ESL2
    (A : SpecialLinearGroup (Fin 2) K) {c r : K}
    (hc : c ≠ 0) (hcsq : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2)
    (hr : r ≠ 0) (hrsq : r ^ 2 = c - 2) :
    let C : Matrix (Fin 2) (Fin 2) K :=
      (c * r)⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + (1 - c) • 1)
    C ^ 4 = (A : Matrix (Fin 2) (Fin 2) K) ∧ C.det = -1 ∧
      (-C) ^ 4 = (A : Matrix (Fin 2) (Fin 2) K) ∧ (-C).det = -1 := by
  have hdA : (1 : K) ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).det := by rw [one_pow, A.prop]
  have hcsq' : c ^ 2 = (A : Matrix (Fin 2) (Fin 2) K).trace + 2 * 1 := by simpa using hcsq
  have hB := sq_root_formula_core hdA hcsq' hc
  let B : Matrix (Fin 2) (Fin 2) K := c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) K) + (1 : K) • 1)
  have hdB : (-1 : K) ^ 2 = B.det := by rw [neg_one_sq, hB.2.1]
  have hrsq' : r ^ 2 = B.trace + 2 * (-1) := by rw [hB.2.2, hrsq]; ring
  have hC := sq_root_formula_core hdB hrsq' hr
  intro C
  have hCeq : C = r⁻¹ • (B + (-1 : K) • 1) := by
    ext i j
    simp only [C, B, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, one_smul]
    field_simp [hc, hr]
    ring
  have hC4 : C ^ 4 = (A : Matrix (Fin 2) (Fin 2) K) := by
    have h4 : C ^ 4 = (C ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h4, hCeq, hC.1]
    exact hB.1
  have hCdet : C.det = -1 := by rw [hCeq]; exact hC.2.1
  refine ⟨hC4, hCdet, ?_, ?_⟩
  · rw [show (-C) ^ 4 = C ^ 4 from (by decide : Even 4).neg_pow C, hC4]
  · rw [Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul, hCdet]

end ExplicitFormulas

/-! ### Repaired Non-Semisimple `GL_2(𝔽_2)` Proposition (`main.tex:1365-1386`) -/

section NonSemisimpleCharTwo

/-- Over any field `K` of characteristic `2`, the square of any `2 × 2` matrix is either simple
or scalar. -/
theorem isSimple_or_isScalar_of_sq_charTwo
    {K : Type*} [Field K] [CharP K 2] (B : Matrix (Fin 2) (Fin 2) K) :
    IsSimpleMatrix (B ^ 2) ∨ IsScalarMatrix (B ^ 2) := by
  by_cases htr : B.trace = 0
  · right
    rw [isScalarMatrix_iff]
    refine ⟨-B.det, ?_⟩
    have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two B
    rw [htr, zero_smul, zero_sub, ← neg_smul] at hch
    exact hch
  · left
    rw [isSimpleMatrix_iff]
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have htr2 : (B ^ 2).trace = B.trace ^ 2 := by
      have h := trace_sq_add_two_mul_det B
      rw [h2, zero_mul, add_zero] at h
      exact h
    have htr_ne : (B ^ 2).trace ≠ 0 := by
      rw [htr2]
      exact pow_ne_zero 2 htr
    have hderiv : Polynomial.derivative (B ^ 2).charpoly = C (-(B ^ 2).trace) := by
      rw [Matrix.charpoly_fin_two]
      simp only [Polynomial.derivative_add, Polynomial.derivative_sub,
        Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X, zero_mul, zero_add, mul_one, add_zero]
      have h2c : ((2 : ℕ) : K) = 0 := by simpa using h2
      rw [h2c, map_zero, zero_mul, zero_sub, map_neg]
    rw [Polynomial.Separable, hderiv]
    refine ⟨0, C (-(B ^ 2).trace)⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ (neg_ne_zero.mpr htr_ne), map_one]

/-- Over any field `K` of characteristic `2`, the square of any `2 × 2` matrix is semisimple. -/
theorem isSemisimple_toLin'_of_sq_charTwo
    {K : Type*} [Field K] [CharP K 2] (B : Matrix (Fin 2) (Fin 2) K) :
    Module.End.IsSemisimple (B ^ 2).toLin' :=
  isSemisimple_toLin'_of_isSimple_or_isScalar (isSimple_or_isScalar_of_sq_charTwo B)

/-- A `2 × 2` Jordan block `Matrix.upperJordanBlock 2 lam` is never semisimple over any field `K`.
-/
theorem not_isSemisimple_toLin'_upperJordanBlock_two
    {K : Type*} [Field K] (lam : K) :
    ¬ Module.End.IsSemisimple (Matrix.upperJordanBlock 2 lam).toLin' := by
  intro hs
  let N : Matrix (Fin 2) (Fin 2) K := Matrix.upperJordanBlock 2 lam - lam • 1
  have hN_lin : N.toLin' =
      (Matrix.upperJordanBlock 2 lam).toLin' - algebraMap K (Module.End K (Fin 2 → K)) lam := by
    ext v i
    simp [N, Matrix.toLin'_apply, Algebra.algebraMap_eq_smul_one]
  have hN_ss : Module.End.IsSemisimple N.toLin' := by
    rw [hN_lin]
    exact Module.End.isSemisimple_sub_algebraMap_iff.mpr hs
  have hN_sq : N ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hN_nil : IsNilpotent N.toLin' := ⟨2, by rw [← Matrix.toLin'_pow, hN_sq, map_zero]⟩
  have hN_zero : N.toLin' = 0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hN_nil hN_ss
  have h01 : N 0 1 = 0 := by
    have hv := congrFun (congrArg (fun f : Module.End K (Fin 2 → K) ↦ f (Pi.single 1 1))
      hN_zero) 0
    simpa [Matrix.toLin'_apply, Matrix.mulVec_single] using hv
  have h01' : N 0 1 = 1 := by simp [N]
  exact one_ne_zero (h01'.symm.trans h01)

/-- Repaired Proposition (`main.tex:1365-1386`): over any field `K` of characteristic `2`, no
non-semisimple `2 × 2` matrix is a square. -/
theorem not_exists_sq_of_not_isSemisimple_charTwo
    {K : Type*} [Field K] [CharP K 2] {A : Matrix (Fin 2) (Fin 2) K}
    (hA : ¬ Module.End.IsSemisimple A.toLin') :
    ¬ ∃ B : Matrix (Fin 2) (Fin 2) K, B ^ 2 = A := by
  rintro ⟨B, rfl⟩
  exact hA (isSemisimple_toLin'_of_sq_charTwo B)

/-- Special case of `not_exists_sq_of_not_isSemisimple_charTwo`: no matrix conjugate to a
`2 × 2` Jordan block has a square root over a field of characteristic `2`. -/
theorem not_exists_sq_of_isConj_upperJordanBlock_two_charTwo
    {K : Type*} [Field K] [CharP K 2] {A : Matrix (Fin 2) (Fin 2) K} {lam : K}
    (hconj : IsConj A (Matrix.upperJordanBlock 2 lam)) :
    ¬ ∃ B : Matrix (Fin 2) (Fin 2) K, B ^ 2 = A := by
  rintro ⟨B, rfl⟩
  rcases hconj with ⟨u, hu⟩
  let B' : Matrix (Fin 2) (Fin 2) K :=
    (u : Matrix (Fin 2) (Fin 2) K) * B *
      ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K)
  have hB'sq : B' ^ 2 = Matrix.upperJordanBlock 2 lam := by
    have hu1 : ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) *
        (u : Matrix (Fin 2) (Fin 2) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hu2 : (u : Matrix (Fin 2) (Fin 2) K) * B ^ 2 *
        ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) =
        Matrix.upperJordanBlock 2 lam := by
      have hmul := congrArg (fun M ↦ M *
        ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K)) hu
      have hu3 : (u : Matrix (Fin 2) (Fin 2) K) *
          ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      simpa [Matrix.mul_assoc, hu3] using hmul
    calc
      B' ^ 2 = (u : Matrix (Fin 2) (Fin 2) K) * B *
            (((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) *
              (u : Matrix (Fin 2) (Fin 2) K)) * B *
            ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := by
          simp only [B', sq, Matrix.mul_assoc]
      _ = (u : Matrix (Fin 2) (Fin 2) K) * B ^ 2 *
            ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := by
          rw [hu1, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
      _ = Matrix.upperJordanBlock 2 lam := hu2
  exact not_exists_sq_of_not_isSemisimple_charTwo
    (not_isSemisimple_toLin'_upperJordanBlock_two lam) ⟨B', hB'sq⟩

/-- Repaired characterization in `GL_2(𝔽_2)` (`main.tex:1365-1386`): a matrix `A ∈ GL_2(𝔽_2)`
has a square root in `GL_2(𝔽_2)` if and only if `A` is semisimple. -/
theorem exists_sq_in_GL2_F2_iff_isSemisimple
    (A : GL (Fin 2) (ZMod 2)) :
    (∃ B : GL (Fin 2) (ZMod 2), B ^ 2 = A) ↔
      Module.End.IsSemisimple (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).toLin' := by
  constructor
  · rintro ⟨B, rfl⟩
    simpa [sq] using isSemisimple_toLin'_of_sq_charTwo (B : Matrix (Fin 2) (Fin 2) (ZMod 2))
  · intro hss
    exact exists_sq_eq_in_GL2_F2_of_isSimple_or_isScalar A
      (isSimple_or_isScalar_of_isSemisimple hss)

end NonSemisimpleCharTwo

end Papers.arxiv_2307_13873
