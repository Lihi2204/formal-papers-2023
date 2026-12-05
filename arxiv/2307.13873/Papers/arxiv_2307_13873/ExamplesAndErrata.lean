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

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2307_13873.Defs
public import Papers.arxiv_2307_13873.HigherRoots
public import Papers.arxiv_2307_13873.JordanAndSemisimple
public import Papers.arxiv_2307_13873.SquareRootCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Worked Examples, Formalization Counterexamples, and Joint Non-Vacuity Witnesses

Formalizes all ten compiled examples from `arXiv:2307.13873v1`, provides compiling
canonical-carrier counterexamples for statement discrepancies noted in
`Papers/arxiv_2307_13873/README.md`, and exhibits non-degenerate joint-satisfiability witnesses for
the headline criteria across `SL_2`, `ESL_2`, `GL_2`, `𝔽_{p^2}`, and higher matrix roots. All
proofs use only standard Lean axioms.

## Main declarations

- Worked examples (`main.tex` Examples 1–10):
  `example1_fibonacci`, `example1_rotation_zmod3`, `example2_both_cosets_zmod11`,
  `example3_only_ESL2_int`, `example4_only_ESL2_zmod3`, `example5_identity_formula`,
  `example6_jordan_block_one`, `example7_rotation_180_real`, `example7_rotation_180_complex`,
  `example8_zmod3_roots`, `example9_10_diag_one_neg_one_zmod3`.
- Formalization note counterexamples:
  `errata_fourth_root_formula_counterexample`, `errata_non_diag_F2_square_counterexample`,
  `errata_jordan_SL2_counterexample`, `errata_diagonal_form_scalar_counterexample`,
  `errata_cube_root_span_and_formula_counterexample`, `errata_cubic_discriminant_counterexample`.
- Non-degenerate joint witnesses:
  `joint_witness_CriterionPSL_SL2_zmod11`, `joint_witness_CriterionPSLJordan_zmod5`,
  `joint_witness_inFp2_zmod3`, `joint_witness_nthRoots_zmod5`.

## Source correspondence

- `main.tex` (`arXiv:2307.13873v1`):
  - Example 1 (lines 1084–1110): `example1_fibonacci`, `example1_rotation_zmod3`.
  - Example 2 (lines 1112–1114): `example2_both_cosets_zmod11`.
  - Example 3 (lines 1117–1132): `example3_only_ESL2_int`.
  - Example 4 (lines 1135–1165): `example4_only_ESL2_zmod3`.
  - Example 5 (lines 1312–1321): `example5_identity_formula`.
  - Example 6 (lines 1595–1618): `example6_jordan_block_one`.
  - Example 7 (lines 1623–1639): `example7_rotation_180_real`, `example7_rotation_180_complex`.
  - Example 8 (lines 1827–1847): `example8_zmod3_roots`.
  - Examples 9 and 10 (lines 1864–1871, 1886–1893): `example9_10_diag_one_neg_one_zmod3`.
  - Discrepancy witnesses (lines 1352–1358, 1365–1386, 1415–1430, 1897–1905, 1910–1922,
    1966–1968): `errata_*_counterexample`.
-/

public section

namespace Papers.arxiv_2307_13873

open Matrix Polynomial

local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### Private Algebraic Helpers -/

section Helpers

private theorem isSimpleMatrix_of_disc_ne_zero {K : Type*} [Field K]
    {A : Matrix (Fin 2) (Fin 2) K} (hdisc : A.trace ^ 2 - 4 * A.det ≠ 0) :
    IsSimpleMatrix A := by
  rw [isSimpleMatrix_iff, Polynomial.Separable]
  have hcp : A.charpoly = X ^ 2 - C A.trace * X + C A.det := Matrix.charpoly_fin_two A
  have hder : Polynomial.derivative A.charpoly = C (2 : K) * X - C A.trace := by
    rw [hcp]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, zero_mul,
      zero_add, mul_one, add_zero, Nat.cast_ofNat]
    ring
  rw [hder, hcp]
  refine ⟨C (-4 * (A.trace ^ 2 - 4 * A.det)⁻¹),
    C ((A.trace ^ 2 - 4 * A.det)⁻¹) * (C (2 : K) * X - C A.trace), ?_⟩
  have hbez :
      C (-4 : K) * (X ^ 2 - C A.trace * X + C A.det) +
        (C (2 : K) * X - C A.trace) * (C (2 : K) * X - C A.trace) =
      C (A.trace ^ 2 - 4 * A.det) := by
    simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat]
    ring
  calc
    C (-4 * (A.trace ^ 2 - 4 * A.det)⁻¹) * (X ^ 2 - C A.trace * X + C A.det) +
        C (A.trace ^ 2 - 4 * A.det)⁻¹ * (C (2 : K) * X - C A.trace) *
          (C (2 : K) * X - C A.trace)
        = C (A.trace ^ 2 - 4 * A.det)⁻¹ *
            (C (-4 : K) * (X ^ 2 - C A.trace * X + C A.det) +
              (C (2 : K) * X - C A.trace) * (C (2 : K) * X - C A.trace)) := by
          simp only [map_mul, map_neg, map_ofNat]
          ring
    _ = C (A.trace ^ 2 - 4 * A.det)⁻¹ * C (A.trace ^ 2 - 4 * A.det) := by rw [hbez]
    _ = C ((A.trace ^ 2 - 4 * A.det)⁻¹ * (A.trace ^ 2 - 4 * A.det)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hdisc, map_one]

private theorem irreducible_charpoly_of_no_root {K : Type*} [Field K]
    {A : Matrix (Fin 2) (Fin 2) K} (hno : ∀ x : K, A.charpoly.eval x ≠ 0) :
    Irreducible A.charpoly := by
  have hdeg : A.charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne0 : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro g h hgh
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hg_nu, hh_nu⟩
  have hg0 : g ≠ 0 := fun h0 ↦ hne0 (by rw [hgh, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 ↦ hne0 (by rw [hgh, h0, mul_zero])
  have hgpos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hg0, h0]; rfl))
  have hhpos : 0 < h.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hh_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hh0, h0]; rfl))
  have hsum : g.natDegree + h.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hdeg]
  have hg1 : g.natDegree = 1 := by omega
  have hlin : g = C (g.coeff 1) * X + C (g.coeff 0) := by
    have hle : g.degree ≤ 1 := by rw [Polynomial.degree_eq_natDegree hg0, hg1]; rfl
    simpa [add_comm] using Polynomial.eq_X_add_C_of_degree_le_one hle
  have hc1 : g.coeff 1 ≠ 0 := by rw [← hg1]; exact Polynomial.leadingCoeff_ne_zero.mpr hg0
  let r : K := -(g.coeff 0) / g.coeff 1
  have hgr : g.eval r = 0 := by
    rw [hlin]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
    field_simp [hc1]
    ring
  exact hno r (by rw [hgh, Polynomial.eval_mul, hgr, zero_mul])

private theorem exists_root_in_galoisField_of_irreducible_charpoly
    {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hirr : Irreducible A.charpoly) :
    ∃ lam : GaloisField p 2,
      Polynomial.aeval lam A.charpoly = 0 ∧
        lam ∉ Set.range (algebraMap (ZMod p) (GaloisField p 2)) := by
  have : Fact (Irreducible A.charpoly) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hdim : pb.dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let : Fintype (AdjoinRoot A.charpoly) :=
    Fintype.ofEquiv (Fin pb.dim → ZMod p) pb.basis.equivFun.toEquiv.symm
  have hcard1 : Fintype.card (AdjoinRoot A.charpoly) = p ^ 2 := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, hdim]
  let : Fintype (GaloisField p 2) := Fintype.ofFinite (GaloisField p 2)
  have hcard2 : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 (by decide)]
  let e : AdjoinRoot A.charpoly ≃ₐ[ZMod p] GaloisField p 2 :=
    FiniteField.algEquivOfCardEq p (hcard1.trans hcard2.symm)
  let lam : GaloisField p 2 := e (AdjoinRoot.root A.charpoly)
  have hroot : Polynomial.aeval lam A.charpoly = 0 := by
    simp only [lam, Polynomial.aeval_algHom_apply]
    have h0 : Polynomial.aeval (AdjoinRoot.root A.charpoly) A.charpoly = 0 := by
      rw [Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root A.charpoly
    rw [h0, map_zero]
  have hnot : lam ∉ Set.range (algebraMap (ZMod p) (GaloisField p 2)) := by
    rintro ⟨c, hc⟩
    have hcr : Polynomial.aeval c A.charpoly = 0 := by
      apply (algebraMap (ZMod p) (GaloisField p 2)).injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, hc]
      exact hroot
    have hdvd : (X - C c : (ZMod p)[X]) ∣ A.charpoly :=
      Polynomial.dvd_iff_isRoot.mpr (by simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hcr)
    rcases hdvd with ⟨q, hq⟩
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 := Polynomial.natDegree_X_sub_C c
      omega
    · have hq0 : q ≠ 0 := hu.ne_zero
      have hqdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdegA : A.charpoly.natDegree = 2 := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq0
      rw [← hq, hdegA, Polynomial.natDegree_X_sub_C, hqdeg] at hmul
      omega
  exact ⟨lam, hroot, hnot⟩

private theorem not_isSquare_eight_int : ¬ IsSquare (8 : ℤ) := by
  rintro ⟨c, hc⟩
  have habs : c.natAbs * c.natAbs = 8 := by
    have h1 := congrArg Int.natAbs hc.symm
    simpa [Int.natAbs_mul] using h1
  have hlt : c.natAbs < 3 := by nlinarith
  interval_cases c.natAbs <;> norm_num at habs

private theorem not_isSquare_eight_rat : ¬ IsSquare (8 : ℚ) := by
  rintro ⟨q, hq⟩
  have hqsq : q ^ 2 = 8 := by rw [sq, ← hq]
  have hnum : (q.num : ℚ) ^ 2 = 8 * (q.den : ℚ) ^ 2 := by
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hval : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    rw [← hval, div_pow] at hqsq
    exact (div_eq_iff (pow_ne_zero 2 hden0)).mp hqsq
  have hnat : q.num.natAbs ^ 2 = 8 * q.den ^ 2 := by
    have hint : q.num ^ 2 = 8 * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
    have h1 := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have h2a : 2 ∣ q.num.natAbs := by
    have h2sq : 2 ∣ q.num.natAbs ^ 2 := ⟨4 * q.den ^ 2, by omega⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2sq
  rcases h2a with ⟨k, hk⟩
  have hk2 : k ^ 2 = 2 * q.den ^ 2 := by rw [hk] at hnat; nlinarith
  have h2k : 2 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 2, hk2⟩
  rcases h2k with ⟨m, hm⟩
  have h2b : 2 ∣ q.den := by
    have h2bsq : 2 ∣ q.den ^ 2 := ⟨m ^ 2, by rw [hm] at hk2; nlinarith⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2bsq
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd1 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd ⟨k, hk⟩ h2b
  norm_num at hdvd1

private theorem not_isSquare_two_zmod3 : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> contradiction

private theorem isConj_diagonal_swap_fin2 {R : Type*} [CommRing R] (a b : R) :
    IsConj (Matrix.diagonal ![a, b]) (Matrix.diagonal ![b, a]) := by
  let S : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]
  have hS : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨S, S, hS, hS⟩, ?_⟩
  change S * Matrix.diagonal ![a, b] = Matrix.diagonal ![b, a] * S
  ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]

end Helpers

/-! ### 1. All Ten Compiled Examples from `arXiv:2307.13873` -/

section CompiledExamples

/-- Example 1, part 1 (`main.tex:1084-1094`): over any commutative ring `R`, the Fibonacci matrix
`F = !![0, 1; 1, 1]` has determinant `-1` (so `F ∈ ESL_2(R)`, correcting `SL_2` in `main.tex:1089`),
its square `A = !![1, 1; 1, 2]` lies in `SL_2(R)` with `tr A - 2 = 1 = 1 ^ 2`, and `F` is an
`ESL_2(R)` square root of `A`. -/
theorem example1_fibonacci (R : Type*) [CommRing R] :
    let F : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 1]
    let A : Matrix (Fin 2) (Fin 2) R := !![1, 1; 1, 2]
    F.det = -1 ∧ F ^ 2 = A ∧ A.det = 1 ∧ A.trace - 2 = 1 ∧ IsSquare (A.trace - 2) ∧
      ∀ hA : A.det = 1, ∃ g : extendedSpecialLinearGroup (Fin 2) R,
        ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = F ∧
          g ^ 2 = slToExtendedSL (Fin 2) R ⟨A, hA⟩ := by
  intro F A
  have hFdet : F.det = -1 := by rw [Matrix.det_fin_two]; simp [F]
  have hFsq : F ^ 2 = A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [F, A, sq, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
  have hAdet : A.det = 1 := by rw [Matrix.det_fin_two]; simp [A]; ring
  have hAtr : A.trace - 2 = 1 := by rw [Matrix.trace_fin_two]; simp [A]
  refine ⟨hFdet, hFsq, hAdet, hAtr, by rw [hAtr]; exact IsSquare.one, fun hA ↦ ?_⟩
  let Asl : SpecialLinearGroup (Fin 2) R := ⟨A, hA⟩
  refine ⟨extendedSLOfMatrix F (Or.inr hFdet), coe_extendedSLOfMatrix F _, ?_⟩
  apply Subtype.ext; apply Units.ext
  change (((extendedSLOfMatrix F (Or.inr hFdet) : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) ^ 2) =
    ((slToExtendedSL (Fin 2) R Asl : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
  rw [coe_extendedSLOfMatrix, coe_slToExtendedSL]
  exact hFsq

/-- Example 1, part 2 (`main.tex:1096-1110`): over `ZMod 3`, `R = !![0, -2; 2, 0]` belongs to
`SL_2(ZMod 3)` and squares to `-1`, with `tr(R ^ 2) + 2 = 0` (a square in `ZMod 3`) whereas
`tr(R ^ 2) - 2 = 2` is not a square (correcting the sign slip `tr(R ^ 2) - 2 = 0` in the
preprint). -/
theorem example1_rotation_zmod3 :
    let R : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, -2; 2, 0]
    R.det = 1 ∧ R ^ 2 = -1 ∧ (R ^ 2).trace + 2 = 0 ∧ IsSquare ((R ^ 2).trace + 2) ∧
      (R ^ 2).trace - 2 = 2 ∧ ¬ IsSquare ((R ^ 2).trace - 2) := by
  intro R
  have hdet : R.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hsq : R ^ 2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have htr : (R ^ 2).trace = 1 := by rw [hsq, Matrix.trace_fin_two]; decide
  refine ⟨hdet, hsq, by rw [htr]; decide, ?_, by rw [htr]; decide, ?_⟩
  · rw [htr]; exact ⟨0, by decide⟩
  · rw [htr]; exact not_isSquare_two_zmod3

/-- Example 2 (`main.tex:1112-1114`): over `ZMod 11`, `A = !![0, -1; 1, 3] ∈ SL_2(ZMod 11)` has
`tr A = 3`, `tr A - 2 = 1 = 1 ^ 2`, `tr A + 2 = 5 = 4 ^ 2`, is simple, and admits square roots in
both cosets `SL_2(ZMod 11)` and `ESL_2(ZMod 11) \ SL_2(ZMod 11)`. -/
theorem example2_both_cosets_zmod11 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 11) := !![0, -1; 1, 3]
    A.det = 1 ∧ A.trace = 3 ∧ A.trace - 2 = 1 ∧ A.trace + 2 = 5 ∧ IsSimpleMatrix A ∧
      IsSquare (A.trace - 2) ∧ IsSquare (A.trace + 2) ∧
      ∀ hA : A.det = 1,
        (∃ B : extendedSpecialLinearGroup (Fin 2) (ZMod 11),
          B ∈ slSubgroup (Fin 2) (ZMod 11) ∧ B ^ 2 = slToExtendedSL (Fin 2) (ZMod 11) ⟨A, hA⟩) ∧
        (∃ B : extendedSpecialLinearGroup (Fin 2) (ZMod 11),
          B ∉ slSubgroup (Fin 2) (ZMod 11) ∧ B ^ 2 = slToExtendedSL (Fin 2) (ZMod 11) ⟨A, hA⟩) := by
  intro A
  have hdet : A.det = 1 := by rw [Matrix.det_fin_two]; decide
  have htr : A.trace = 3 := by rw [Matrix.trace_fin_two]; decide
  have hsub : A.trace - 2 = 1 := by rw [htr]; decide
  have hadd : A.trace + 2 = 5 := by rw [htr]; decide
  have hsimp : IsSimpleMatrix A :=
    isSimpleMatrix_of_disc_ne_zero (by rw [htr, hdet]; decide)
  have hsq1 : IsSquare (A.trace - 2) := ⟨1, by rw [hsub]; decide⟩
  have hsq5 : IsSquare (A.trace + 2) := ⟨4, by rw [hadd]; decide⟩
  refine ⟨hdet, htr, hsub, hadd, hsimp, hsq1, hsq5, fun hA ↦ ?_⟩
  exact (exists_sq_roots_in_both_cosets_iff (by decide : (2 : ZMod 11) ≠ 0) ⟨A, hA⟩
    (Or.inl hsimp)).mpr ⟨hsq5, hsq1⟩

/-- Example 3 (`main.tex:1117-1132`): `A = !![3, 2; 4, 3] ∈ SL_2(ℤ)` has `tr A - 2 = 4 = 2 ^ 2`
and `tr A + 2 = 8` (non-square in `ℤ` and `ℚ`), square roots `±B` with `B = !![1, 1; 2, 1]` in
`ESL_2(ℤ) \ SL_2(ℤ)`, and no square root in `SL_2(ℤ)` or even `SL_2(ℚ)`. -/
theorem example3_only_ESL2_int :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![3, 2; 4, 3]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 2, 1]
    let AQ : Matrix (Fin 2) (Fin 2) ℚ := !![3, 2; 4, 3]
    A.det = 1 ∧ A.trace - 2 = 4 ∧ IsSquare (A.trace - 2) ∧ A.trace + 2 = 8 ∧
      ¬ IsSquare (A.trace + 2) ∧ B.det = -1 ∧ B ^ 2 = A ∧ (-B) ^ 2 = A ∧
      (∀ hA : A.det = 1, ¬ ∃ C : SpecialLinearGroup (Fin 2) ℤ, C ^ 2 = ⟨A, hA⟩) ∧
      (∀ hAQ : AQ.det = 1, ¬ ∃ C : SpecialLinearGroup (Fin 2) ℚ, C ^ 2 = ⟨AQ, hAQ⟩) := by
  intro A B AQ
  have hAdet : A.det = 1 := by rw [Matrix.det_fin_two]; norm_num [A]
  have hAtr : A.trace = 6 := by rw [Matrix.trace_fin_two]; norm_num [A]
  have hBdet : B.det = -1 := by rw [Matrix.det_fin_two]; norm_num [B]
  have hBsq : B ^ 2 = A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, B, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hnoZ : ∀ hA : A.det = 1, ¬ ∃ C : SpecialLinearGroup (Fin 2) ℤ, C ^ 2 = ⟨A, hA⟩ := by
    rintro hA ⟨C, hC⟩
    have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two (C : Matrix (Fin 2) (Fin 2) ℤ)
    have htrC := congrArg Matrix.trace hch
    have hCsq : (C : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = A := by
      have h := congrArg (fun g : SpecialLinearGroup (Fin 2) ℤ ↦ (g : Matrix (Fin 2) (Fin 2) ℤ)) hC
      simpa [sq] using h
    rw [hCsq, hAtr, C.prop] at htrC
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul] at htrC
    exact not_isSquare_eight_int ⟨(C : Matrix (Fin 2) (Fin 2) ℤ).trace, by linarith⟩
  have hnoQ : ∀ hAQ : AQ.det = 1, ¬ ∃ C : SpecialLinearGroup (Fin 2) ℚ, C ^ 2 = ⟨AQ, hAQ⟩ := by
    intro hAQ
    have htrQ : AQ.trace = 6 := by rw [Matrix.trace_fin_two]; norm_num [AQ]
    have hsimpQ : IsSimpleMatrix AQ :=
      isSimpleMatrix_of_disc_ne_zero (by rw [htrQ, hAQ]; norm_num)
    rw [exists_sq_eq_in_SL2_iff ⟨AQ, hAQ⟩ (Or.inl hsimpQ)]
    change ¬ IsSquare (AQ.trace + 2)
    rw [htrQ]
    simpa only [(by norm_num : (6 : ℚ) + 2 = 8)] using not_isSquare_eight_rat
  refine ⟨hAdet, by rw [hAtr]; norm_num, ⟨2, by rw [hAtr]; norm_num⟩, by rw [hAtr]; norm_num,
    by rw [hAtr]; simpa only [(by norm_num : (6 : ℤ) + 2 = 8)] using not_isSquare_eight_int,
    hBdet, hBsq, by rw [neg_sq, hBsq], hnoZ, hnoQ⟩

/-- Example 4 (`main.tex:1135-1165`): over `ZMod 3`, `A = !![0, -1; 1, 0] ∈ SL_2(ZMod 3)` has
irreducible characteristic polynomial `X ^ 2 + 1`, non-square `tr A + 2 = 2`, square
`tr A - 2 = 1`, explicit `ESL_2 \ SL_2` square roots `±B` with `B = !![2, -1; 1, 2]` given by
the `ESL_2` formula, no square root in `SL_2(ZMod 3)`, and eigenvalues in `𝔽_9 \ 𝔽_3` that are
squares in `𝔽_9`. -/
theorem example4_only_ESL2_zmod3 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, -1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![2, -1; 1, 2]
    A.det = 1 ∧ A.trace + 2 = 2 ∧ ¬ IsSquare (A.trace + 2) ∧ A.trace - 2 = 1 ∧
      IsSquare (A.trace - 2) ∧ B = (1 : ZMod 3)⁻¹ • (A - 1) ∧ B.det = -1 ∧ B ^ 2 = A ∧
      (-B) ^ 2 = A ∧ A.charpoly = X ^ 2 + 1 ∧ Irreducible A.charpoly ∧
      (∀ hA : A.det = 1, ¬ ∃ C : SpecialLinearGroup (Fin 2) (ZMod 3), C ^ 2 = ⟨A, hA⟩) ∧
      ∃ lam : GaloisField 3 2,
        Polynomial.aeval lam A.charpoly = 0 ∧
          lam ∉ Set.range (algebraMap (ZMod 3) (GaloisField 3 2)) ∧ IsSquare lam := by
  intro A B
  have hAdet : A.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hAtr : A.trace = 0 := by rw [Matrix.trace_fin_two]; decide
  have hBform : B = (1 : ZMod 3)⁻¹ • (A - 1) := by
    dsimp only [A, B]
    rw [inv_one, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hform := sq_root_formula_ESL2 ⟨A, hAdet⟩ (c := (1 : ZMod 3)) (by decide)
    (by change (1 : ZMod 3) ^ 2 = A.trace - 2; rw [hAtr]; decide)
  have hBsq : B ^ 2 = A := by rw [hBform]; exact hform.1
  have hBdet : B.det = -1 := by rw [hBform]; exact hform.2.1
  have hcp : A.charpoly = X ^ 2 + 1 := by
    rw [Matrix.charpoly_fin_two, hAtr, hAdet]; simp
  have hirr : Irreducible A.charpoly := by
    refine irreducible_charpoly_of_no_root fun x ↦ ?_
    rw [hcp]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide
  have hsimp : IsSimpleMatrix A :=
    isSimpleMatrix_of_disc_ne_zero (by rw [hAtr, hAdet]; decide)
  have hnoSL : ∀ hA : A.det = 1,
      ¬ ∃ C : SpecialLinearGroup (Fin 2) (ZMod 3), C ^ 2 = ⟨A, hA⟩ := by
    intro hA
    rw [exists_sq_eq_in_SL2_iff ⟨A, hA⟩ (Or.inl hsimp)]
    change ¬ IsSquare (A.trace + 2)
    rw [hAtr, zero_add]
    exact not_isSquare_two_zmod3
  have hlam : ∃ lam : GaloisField 3 2,
      Polynomial.aeval lam A.charpoly = 0 ∧
        lam ∉ Set.range (algebraMap (ZMod 3) (GaloisField 3 2)) ∧ IsSquare lam := by
    rcases exists_root_in_galoisField_of_irreducible_charpoly hirr with ⟨lam, hroot, hnot⟩
    refine ⟨lam, hroot, hnot, ?_⟩
    let Ag : GL (Fin 2) (ZMod 3) := Matrix.nonsingInvUnit A (by rw [hAdet]; exact isUnit_one)
    let Bg : GL (Fin 2) (ZMod 3) := Matrix.nonsingInvUnit B (by rw [hBdet]; exact isUnit_one.neg)
    exact (exists_sq_in_GL2_iff_isSquare_in_galoisField (A := Ag) hroot hnot).mp
      ⟨Bg, Units.ext hBsq⟩
  refine ⟨hAdet, by rw [hAtr]; decide, by rw [hAtr, zero_add]; exact not_isSquare_two_zmod3,
    by rw [hAtr]; decide, ⟨1, by rw [hAtr]; decide⟩, hBform, hBdet, hBsq,
    by rw [neg_sq, hBsq], hcp, hirr, hnoSL, hlam⟩

/-- Example 5 (`main.tex:1312-1321`): for the identity matrix `E = 1 ∈ SL_2(K)` over any field `K`
with `2 ≠ 0`, `tr E = 2` and `sq_root_formula_SL2` with `c = 2` yields `± 1`. -/
theorem example5_identity_formula {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    let E : SpecialLinearGroup (Fin 2) K := 1
    let B : Matrix (Fin 2) (Fin 2) K := (2 : K)⁻¹ • ((E : Matrix (Fin 2) (Fin 2) K) + 1)
    (E : Matrix (Fin 2) (Fin 2) K).trace = 2 ∧
      (2 : K) ^ 2 = (E : Matrix (Fin 2) (Fin 2) K).trace + 2 ∧
      B = 1 ∧ -B = -1 ∧ B ^ 2 = (E : Matrix (Fin 2) (Fin 2) K) ∧ B.det = 1 := by
  intro E B
  have htr : (E : Matrix (Fin 2) (Fin 2) K).trace = 2 := by
    change (1 : Matrix (Fin 2) (Fin 2) K).trace = 2
    rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  have hcsq : (2 : K) ^ 2 = (E : Matrix (Fin 2) (Fin 2) K).trace + 2 := by rw [htr]; ring
  have hform := sq_root_formula_SL2 E h2 hcsq
  have hBeq : B = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, B, E, SpecialLinearGroup.coe_one, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, one_add_one_eq_two]
      exact inv_mul_cancel₀ h2
    · simp [B, E]
    · simp [B, E]
    · simp only [Fin.mk_one, B, E, SpecialLinearGroup.coe_one, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, one_add_one_eq_two]
      exact inv_mul_cancel₀ h2
  exact ⟨htr, hcsq, hBeq, by rw [hBeq], hform.1, hform.2.1⟩

/-- Example 6 (`main.tex:1595-1618`): over any field `K` with `2 ≠ 0` and `μ ^ 2 = 1`, the matrix
`B = !![μ, (2 * μ)⁻¹; 0, μ] ∈ SL_2(K)` squares to `Matrix.upperJordanBlock 2 1` and is conjugate
via the diagonal matrix `diag(2 * μ, 1)` to `Matrix.upperJordanBlock 2 μ` (correcting the scaling
slip in `main.tex:1601-1615`). -/
theorem example6_jordan_block_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {μ : K} (hμ : μ ^ 2 = 1) :
    let B : Matrix (Fin 2) (Fin 2) K := !![μ, (2 * μ)⁻¹; 0, μ]
    let U : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![2 * μ, 1]
    let Uinv : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![(2 * μ)⁻¹, 1]
    B ^ 2 = Matrix.upperJordanBlock 2 (1 : K) ∧ B.det = 1 ∧ U * Uinv = 1 ∧ Uinv * U = 1 ∧
      U * B * Uinv = Matrix.upperJordanBlock 2 μ ∧ IsConj B (Matrix.upperJordanBlock 2 μ) := by
  intro B U Uinv
  have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at hμ; exact zero_ne_one hμ
  have h2μ : 2 * μ ≠ 0 := mul_ne_zero h2 hμ0
  have hBsq : B ^ 2 = Matrix.upperJordanBlock 2 (1 : K) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, B, sq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, upperJordanBlock_two_00, upperJordanBlock_two_01,
        upperJordanBlock_two_10, upperJordanBlock_two_11]
    · simpa [sq] using hμ
    · field_simp [h2, hμ0]; ring
    · simp
    · simpa [sq] using hμ
  have hBdet : B.det = 1 := by rw [Matrix.det_fin_two]; simpa [B, sq] using hμ
  have hUU : U * Uinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [h2, hμ0]
  have hUinvU : Uinv * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [h2, hμ0]
  have hconj : U * B * Uinv = Matrix.upperJordanBlock 2 μ := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, U, B, Uinv, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, upperJordanBlock_two_00,
        ite_true, Fin.zero_ne_one, h10, ite_false]
      field_simp [h2, hμ0]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, U, B, Uinv, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, upperJordanBlock_two_01,
        ite_true, Fin.zero_ne_one, ite_false]
      field_simp [h2, hμ0]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, U, B, Uinv, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, upperJordanBlock_two_10,
        ite_true, h10, ite_false]
      ring
    · simp only [Fin.mk_one, U, B, Uinv, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, upperJordanBlock_two_11,
        ite_true, Fin.zero_ne_one, h10, ite_false]
      ring
  refine ⟨hBsq, hBdet, hUU, hUinvU, hconj, ⟨⟨U, Uinv, hUU, hUinvU⟩, ?_⟩⟩
  change U * B = Matrix.upperJordanBlock 2 μ * U
  rw [← hconj, Matrix.mul_assoc, hUinvU, Matrix.mul_one]

/-- Example 7, real part (`main.tex:1623-1632`): the `180°` rotation `A = -1 ∈ SL_2(ℝ)` satisfies
`tr A + 2 = 0` and has square root `B = !![0, 1; -1, 0] ∈ SL_2(ℝ)`. -/
theorem example7_rotation_180_real :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    A = -1 ∧ A.det = 1 ∧ A.trace + 2 = 0 ∧ B.det = 1 ∧ B ^ 2 = A := by
  intro A B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · rw [Matrix.det_fin_two]; norm_num [A]
  · rw [Matrix.trace_fin_two]; norm_num [A]
  · rw [Matrix.det_fin_two]; norm_num [B]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, B, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Example 7, complex part (`main.tex:1632-1639`): for every `a : ℂ`, both upper-triangular
matrices `!![I, a; 0, -I]` and `!![-I, a; 0, I]` lie in `SL_2(ℂ)` and square to `-1`. -/
theorem example7_rotation_180_complex (a : ℂ) :
    let B₁ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, a; 0, -Complex.I]
    let B₂ : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, a; 0, Complex.I]
    B₁.det = 1 ∧ B₁ ^ 2 = -1 ∧ B₂.det = 1 ∧ B₂ ^ 2 = -1 := by
  intro B₁ B₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp [B₁]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [B₁, sq, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · rw [Matrix.det_fin_two]; simp [B₂]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [B₂, sq, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Example 8 (`main.tex:1827-1847`): over `ZMod 3`, both `I₀ = !![0, 1; -1, 0]` and `2 • I₀`
lie in `SL_2(ZMod 3)` and square to `-1`, while `B = !![1, 1; -1, 1] ∈ GL_2(ZMod 3)` satisfies
`B ^ 2 = 2 • I₀` and `-1` is a square in `𝔽_9`. -/
theorem example8_zmod3_roots :
    let I₀ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; -1, 0]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; -1, 1]
    I₀.det = 1 ∧ I₀ ^ 2 = -1 ∧ (2 • I₀).det = 1 ∧ (2 • I₀) ^ 2 = -1 ∧
      B.det = 2 ∧ IsUnit B.det ∧ B ^ 2 = 2 • I₀ ∧ IsSquare (-1 : GaloisField 3 2) := by
  intro I₀ B
  have hI0det : I₀.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hI0sq : I₀ ^ 2 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have h2I0det : (2 • I₀).det = 1 := by rw [Matrix.det_fin_two]; decide
  have h2I0sq : (2 • I₀) ^ 2 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hBdet : B.det = 2 := by rw [Matrix.det_fin_two]; decide
  have hBsq : B ^ 2 = 2 • I₀ := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hneg1sq : IsSquare (-1 : GaloisField 3 2) := by
    have hcp : I₀.charpoly = X ^ 2 + 1 := by
      have htr : I₀.trace = 0 := by rw [Matrix.trace_fin_two]; decide
      rw [Matrix.charpoly_fin_two, htr, hI0det]; simp
    have hirr : Irreducible I₀.charpoly := by
      refine irreducible_charpoly_of_no_root fun x ↦ ?_
      rw [hcp]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      fin_cases x <;> decide
    rcases exists_root_in_galoisField_of_irreducible_charpoly hirr with ⟨lam, hroot, _⟩
    rw [hcp, map_add, map_pow, Polynomial.aeval_X, map_one] at hroot
    exact ⟨lam, by rw [← sq]; exact (eq_neg_of_add_eq_zero_left hroot).symm⟩
  refine ⟨hI0det, hI0sq, h2I0det, h2I0sq, hBdet,
    by rw [hBdet]; exact isUnit_iff_ne_zero.mpr (by decide), hBsq, hneg1sq⟩

/-- Examples 9 and 10 (`main.tex:1864-1871`, duplicated at `main.tex:1886-1893`): over `ZMod 3`,
`A = diag(1, -1)` has determinant `-1 ≠ 1` (lying in `ESL_2(ZMod 3) \ SL_2(ZMod 3)`, correcting
`SL_2` in `main.tex:1865, 1887`) and admits no square root in `GL_2(ZMod 3)` or `M_2(ZMod 3)`,
witnessing `not_exists_sq_in_GL2_of_legendreSym_neg_one_one`. -/
theorem example9_10_diag_one_neg_one_zmod3 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.diagonal ![1, -1]
    A.det = -1 ∧ A.det ≠ 1 ∧ IsUnit A.det ∧
      legendreSym 3 ((1 : ZMod 3).val : ℤ) = 1 ∧
      legendreSym 3 ((-1 : ZMod 3).val : ℤ) = -1 ∧
      (∀ hA : IsUnit A.det, ¬ ∃ B : GL (Fin 2) (ZMod 3), B ^ 2 = Matrix.nonsingInvUnit A hA) ∧
      ¬ ∃ B : Matrix (Fin 2) (Fin 2) (ZMod 3), B ^ 2 = A := by
  intro A
  have hAdet : A.det = -1 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; decide
  have hleg1 : legendreSym 3 ((1 : ZMod 3).val : ℤ) = 1 := by
    rw [legendreSym.eq_one_iff 3 (by decide)]
    exact IsSquare.one
  have hlegm1 : legendreSym 3 ((-1 : ZMod 3).val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff 3]
    change ¬ IsSquare (((2 : ℕ) : ℤ) : ZMod 3)
    exact not_isSquare_two_zmod3
  have hnoGL : ∀ hA : IsUnit A.det,
      ¬ ∃ B : GL (Fin 2) (ZMod 3), B ^ 2 = Matrix.nonsingInvUnit A hA := fun hA ↦
    not_exists_sq_in_GL2_of_legendreSym_neg_one_one (A := Matrix.nonsingInvUnit A hA)
      (isConj_diagonal_swap_fin2 (1 : ZMod 3) (-1)) hlegm1 hleg1
  have hnoMat : ¬ ∃ B : Matrix (Fin 2) (Fin 2) (ZMod 3), B ^ 2 = A := by
    rintro ⟨B, hB⟩
    have hsq : IsSquare (2 : ZMod 3) := ⟨B.det, by
      have hdet := congrArg Matrix.det hB
      rw [Matrix.det_pow, sq, hAdet] at hdet
      exact hdet.symm⟩
    exact not_isSquare_two_zmod3 hsq
  exact ⟨hAdet, by rw [hAdet]; decide, by rw [hAdet]; exact isUnit_one.neg,
    hleg1, hlegm1, hnoGL, hnoMat⟩

end CompiledExamples

/-! ### 2. Compiling Counterexamples for Statement Discrepancies -/

section ErrataCounterexamples

/-- Counterexample 1 (`main.tex:1352-1358`): for the non-scalar simple matrix
`A = diag(16, 1/16) ∈ SL_2(ℚ)` with `c = 17/4` (`c ^ 2 = tr A + 2`) and `r = 5/2`
(`r ^ 2 = c + 2`), the preprint's 4th-root expression `r⁻¹ • (A + (1 + c) • 1)` (missing the
denominator factor `c`) does NOT satisfy `C ^ 4 = A`, whereas the repaired formula
`fourth_root_formula_SL2` yields `C = (c * r)⁻¹ • (A + (1 + c) • 1) = diag(2, 1/2)` with
`C ^ 4 = A` and `det C = 1`. -/
theorem errata_fourth_root_formula_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![16, 16⁻¹]
    let c : ℚ := 17 / 4
    let r : ℚ := 5 / 2
    let Cpreprint : Matrix (Fin 2) (Fin 2) ℚ := r⁻¹ • (A + (1 + c) • 1)
    let Crepaired : Matrix (Fin 2) (Fin 2) ℚ := (c * r)⁻¹ • (A + (1 + c) • 1)
    A.det = 1 ∧ IsSimpleMatrix A ∧ ¬ IsScalarMatrix A ∧
      c ≠ 0 ∧ c ^ 2 = A.trace + 2 ∧ r ≠ 0 ∧ r ^ 2 = c + 2 ∧
      Cpreprint ^ 4 ≠ A ∧ Crepaired ^ 4 = A ∧ Crepaired.det = 1 := by
  intro A c r Cpreprint Crepaired
  have hAdet : A.det = 1 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hAtr : A.trace = 257 / 16 := by rw [Matrix.trace_fin_two]; norm_num [A]
  have hsimp : IsSimpleMatrix A :=
    isSimpleMatrix_of_disc_ne_zero (by rw [hAtr, hAdet]; norm_num)
  have hnotscal : ¬ IsScalarMatrix A := by
    rw [isScalarMatrix_iff_entries]; norm_num [A]
  have hc0 : c ≠ 0 := by norm_num [c]
  have hcsq : c ^ 2 = A.trace + 2 := by rw [hAtr]; norm_num [c]
  have hr0 : r ≠ 0 := by norm_num [r]
  have hrsq : r ^ 2 = c + 2 := by norm_num [c, r]
  have hbad : Cpreprint ^ 4 ≠ A := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    have hdiag : Cpreprint = Matrix.diagonal ![17 / 2, 17 / 8] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Cpreprint, A, c, r]
    rw [hdiag, Matrix.diagonal_pow] at h00
    norm_num [A] at h00
  have hrep := fourth_root_formula_SL2 ⟨A, hAdet⟩ hc0 hcsq hr0 hrsq
  exact ⟨hAdet, hsimp, hnotscal, hc0, hcsq, hr0, hrsq, hbad, hrep.1, hrep.2.1⟩

/-- Finite-field companion to `errata_fourth_root_formula_counterexample` (`main.tex:1352-1358`):
over `ZMod 11`, for `A = diag(5, 9) ∈ SL_2(ZMod 11)` with `c = 7` (`c ^ 2 = tr A + 2`) and `r = 8`
(`r ^ 2 = c + 2`), the preprint's 4th-root formula fails (`Cpreprint ^ 4 ≠ A`) whereas
`fourth_root_formula_SL2` yields `Crepaired ^ 4 = A` and `Crepaired.det = 1`. -/
theorem errata_fourth_root_formula_zmod11_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 11) := Matrix.diagonal ![5, 9]
    let c : ZMod 11 := 7
    let r : ZMod 11 := 8
    let Cpreprint : Matrix (Fin 2) (Fin 2) (ZMod 11) := r⁻¹ • (A + (1 + c) • 1)
    let Crepaired : Matrix (Fin 2) (Fin 2) (ZMod 11) := (c * r)⁻¹ • (A + (1 + c) • 1)
    A.det = 1 ∧ IsSimpleMatrix A ∧ ¬ IsScalarMatrix A ∧
      c ≠ 0 ∧ c ^ 2 = A.trace + 2 ∧ r ≠ 0 ∧ r ^ 2 = c + 2 ∧
      Cpreprint ^ 4 ≠ A ∧ Crepaired ^ 4 = A ∧ Crepaired.det = 1 := by
  intro A c r Cpreprint Crepaired
  have hAdet : A.det = 1 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; decide
  have hAtr : A.trace = 3 := by rw [Matrix.trace_fin_two]; decide
  have hsimp : IsSimpleMatrix A := isSimpleMatrix_of_disc_ne_zero (by rw [hAtr, hAdet]; decide)
  have hnotscal : ¬ IsScalarMatrix A := by rw [isScalarMatrix_iff_entries]; decide
  have hc0 : c ≠ 0 := by decide
  have hcsq : c ^ 2 = A.trace + 2 := by rw [hAtr]; decide
  have hr0 : r ≠ 0 := by decide
  have hrsq : r ^ 2 = c + 2 := by decide
  have hbad : Cpreprint ^ 4 ≠ A := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    have hrinv : r⁻¹ = (7 : ZMod 11) := inv_eq_of_mul_eq_one_right (by decide)
    have hdiag : Cpreprint = Matrix.diagonal ![3, 9] := by
      dsimp only [Cpreprint, A, c]
      rw [hrinv]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hdiag, Matrix.diagonal_pow] at h00
    have h00' : (3 : ZMod 11) ^ 4 = 5 := by simpa [A] using h00
    exact (by decide : (3 : ZMod 11) ^ 4 ≠ 5) h00'
  have hrep := fourth_root_formula_SL2 ⟨A, hAdet⟩ hc0 hcsq hr0 hrsq
  exact ⟨hAdet, hsimp, hnotscal, hc0, hcsq, hr0, hrsq, hbad, hrep.1, hrep.2.1⟩

/-- Counterexample 2 (`main.tex:1365-1386`): over `ZMod 2`, the companion matrix
`A = !![0, 1; 1, 1] ∈ GL_2(ZMod 2)` is NOT diagonalizable (its characteristic polynomial
`X ^ 2 + X + 1` is irreducible over `ZMod 2`), yet `A` IS a square in `GL_2(ZMod 2)` (namely
`A = !![1, 1; 1, 0] ^ 2`) because `A` is semisimple. -/
theorem errata_non_diag_F2_square_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 0]
    A.det = 1 ∧ ¬ A.IsDiagonalizable ∧ Irreducible A.charpoly ∧
      Module.End.IsSemisimple A.toLin' ∧ B.det = 1 ∧ B ^ 2 = A ∧
      ∀ hA : IsUnit A.det, ∃ g : GL (Fin 2) (ZMod 2), g ^ 2 = Matrix.nonsingInvUnit A hA := by
  intro A B
  have hAdet : A.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hAtr : A.trace = 1 := by rw [Matrix.trace_fin_two]; decide
  have hBdet : B.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hBsq : B ^ 2 = A := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hnotdiag : ¬ A.IsDiagonalizable := by
    rw [Matrix.isDiagonalizable_iff_pow_card_eq_self, ZMod.card]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    have hA2 : (A ^ 2) 0 0 = 1 := by simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
    have hA0 : A 0 0 = 0 := by simp [A]
    rw [hA2, hA0] at h00
    exact one_ne_zero h00
  have hirr : Irreducible A.charpoly := by
    have hcp : A.charpoly = X ^ 2 + X + 1 := by
      rw [Matrix.charpoly_fin_two, hAtr, hAdet, map_one, one_mul, sub_eq_add_neg]
      have hnegX : (-X : (ZMod 2)[X]) = X := CharTwo.neg_eq _
      rw [hnegX]
    refine irreducible_charpoly_of_no_root fun x ↦ ?_
    rw [hcp]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide
  have hss : Module.End.IsSemisimple A.toLin' := by
    rw [← hBsq]
    exact isSemisimple_toLin'_of_sq_charTwo B
  refine ⟨hAdet, hnotdiag, hirr, hss, hBdet, hBsq, fun hA ↦ ?_⟩
  exact ⟨Matrix.nonsingInvUnit B (by rw [hBdet]; exact isUnit_one), Units.ext hBsq⟩

/-- Counterexample 3 (`main.tex:1415-1430`, Theorem `\label{CriterionPSLJordan}`): over `ZMod 5`,
`A = Matrix.upperJordanBlock 2 (-1)` lies in `SL_2(ZMod 5)` and satisfies
`legendreSym 5 (-1) = 1`, yet `A` has NO square root in `SL_2(ZMod 5)`; its square roots (such as
`!![2, 4; 0, 2]`) all have determinant `-1` and lie in `ESL_2(ZMod 5) \ SL_2(ZMod 5)`. -/
theorem errata_jordan_SL2_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.upperJordanBlock 2 (-1 : ZMod 5)
    let B : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![2, 4; 0, 2]
    A.det = 1 ∧ IsConj A (Matrix.upperJordanBlock 2 (-1 : ZMod 5)) ∧
      legendreSym 5 ((-1 : ZMod 5).val : ℤ) = 1 ∧
      (∀ hA : A.det = 1, ¬ ∃ C : SpecialLinearGroup (Fin 2) (ZMod 5), C ^ 2 = ⟨A, hA⟩) ∧
      B.det = -1 ∧ B ^ 2 = A ∧
      ∀ hA : A.det = 1, ∃ g : extendedSpecialLinearGroup (Fin 2) (ZMod 5),
        g ∉ slSubgroup (Fin 2) (ZMod 5) ∧ g ^ 2 = slToExtendedSL (Fin 2) (ZMod 5) ⟨A, hA⟩ := by
  intro A B
  have hAdet : A.det = 1 := by rw [det_upperJordanBlock_two]; decide
  have hleg : legendreSym 5 ((-1 : ZMod 5).val : ℤ) = 1 := by
    rw [legendreSym.eq_one_iff 5 (by decide)]
    exact ⟨2, by decide⟩
  have hnoSL : ∀ hA : A.det = 1,
      ¬ ∃ C : SpecialLinearGroup (Fin 2) (ZMod 5), C ^ 2 = ⟨A, hA⟩ := by
    intro hA
    rw [exists_sq_in_SL2_zmod_of_isConj_upperJordanBlock_two_iff (by decide : 5 ≠ 2)
      (A := ⟨A, hA⟩) (IsConj.refl A)]
    decide
  have hBdet : B.det = -1 := by rw [Matrix.det_fin_two]; decide
  have hBsq : B ^ 2 = A := by
    ext i j; fin_cases i <;> fin_cases j
    · dsimp only [Fin.zero_eta, A, B]; rw [upperJordanBlock_two_00]; decide
    · dsimp only [Fin.zero_eta, Fin.mk_one, A, B]; rw [upperJordanBlock_two_01]; decide
    · dsimp only [Fin.zero_eta, Fin.mk_one, A, B]; rw [upperJordanBlock_two_10]; decide
    · dsimp only [Fin.mk_one, A, B]; rw [upperJordanBlock_two_11]; decide
  refine ⟨hAdet, IsConj.refl A, hleg, hnoSL, hBdet, hBsq, fun hA ↦ ?_⟩
  let Asl : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨A, hA⟩
  refine ⟨extendedSLOfMatrix B (Or.inr hBdet), ?_, ?_⟩
  · rw [mem_slSubgroup_iff, det_extendedSLOfMatrix, hBdet]; decide
  · apply Subtype.ext; apply Units.ext
    change (((extendedSLOfMatrix B (Or.inr hBdet) : GL (Fin 2) (ZMod 5)) :
      Matrix (Fin 2) (Fin 2) (ZMod 5)) ^ 2) =
      ((slToExtendedSL (Fin 2) (ZMod 5) Asl : GL (Fin 2) (ZMod 5)) :
        Matrix (Fin 2) (Fin 2) (ZMod 5))
    rw [coe_extendedSLOfMatrix, coe_slToExtendedSL]
    exact hBsq

/-- Counterexample 4 (`main.tex:1897-1905`, Theorem `\label{diagonal form}`): over `ZMod 3`,
the diagonal scalar matrix `A = diag(-1, -1) ∈ SL_2(ZMod 3)` has both eigenvalues satisfying
`legendreSym 3 (-1) = -1 ≠ 1`, yet `A` admits the square root `!![0, 1; -1, 0] ∈ SL_2(ZMod 3)`,
showing that `lam₁ ≠ lam₂` is necessary. -/
theorem errata_diagonal_form_scalar_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.diagonal ![-1, -1]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; -1, 0]
    A.det = 1 ∧ A.IsDiagonalizable ∧ IsConj A (Matrix.diagonal ![-1, -1]) ∧
      legendreSym 3 ((-1 : ZMod 3).val : ℤ) = -1 ∧ B.det = 1 ∧ B ^ 2 = A ∧
      ∀ hA : A.det = 1, ∃ C : SpecialLinearGroup (Fin 2) (ZMod 3), C ^ 2 = ⟨A, hA⟩ := by
  intro A B
  have hAdet : A.det = 1 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; decide
  have hAdiag : A.IsDiagonalizable :=
    Matrix.isDiagonalizable_iff_exists_isConj.mpr ⟨![-1, -1], IsConj.refl A⟩
  have hleg : legendreSym 3 ((-1 : ZMod 3).val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff 3]
    change ¬ IsSquare (((2 : ℕ) : ℤ) : ZMod 3)
    exact not_isSquare_two_zmod3
  have hBdet : B.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hBsq : B ^ 2 = A := by ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨hAdet, hAdiag, IsConj.refl A, hleg, hBdet, hBsq, fun hA ↦ ⟨⟨B, hBdet⟩, ?_⟩⟩
  exact Subtype.ext (by change B ^ 2 = A; exact hBsq)

/-- Counterexample 5 (`main.tex:1910-1922`, cube-root Hypothesis and Proposition): over
`ZMod 5` (and `ℚ`), `B = !![0, -1; 1, -1] ∈ SL_2` satisfies `B ^ 3 = 1` with vanishing
denominator `(tr B) ^ 2 - det B = 0` and `B ∉ Submodule.span {1, 1}`, refuting the unconditional
span claim and rational formula without a non-singularity / non-scalar hypothesis. -/
theorem errata_cube_root_span_and_formula_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 5) := 1
    let B : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![0, -1; 1, -1]
    B.det = 1 ∧ B ^ 3 = A ∧ B.trace ^ 2 - B.det = 0 ∧
      B ∉ Submodule.span (ZMod 5) ({A, 1} : Set (Matrix (Fin 2) (Fin 2) (ZMod 5))) ∧
      (∀ hB : IsUnit B.det, Matrix.nonsingInvUnit B hB ^ 3 = (1 : GL (Fin 2) (ZMod 5))) ∧
      ∃ BQ : Matrix (Fin 2) (Fin 2) ℚ, BQ.det = 1 ∧ BQ ^ 3 = 1 ∧
        BQ.trace ^ 2 - BQ.det = 0 ∧
        BQ ∉ Submodule.span ℚ ({(1 : Matrix (Fin 2) (Fin 2) ℚ), 1} :
          Set (Matrix (Fin 2) (Fin 2) ℚ)) := by
  intro A B
  have hBdet : B.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hBtr : B.trace = -1 := by rw [Matrix.trace_fin_two]; decide
  have hden : B.trace ^ 2 - B.det = 0 := by rw [hBtr, hBdet]; decide
  have hB3 : B ^ 3 = A := by
    rw [pow_three_eq_fin_two B, hden, zero_smul, zero_sub, hBtr, hBdet]
    simp [A]
  have hnotmem : B ∉ Submodule.span (ZMod 5) ({A, 1} : Set (Matrix (Fin 2) (Fin 2) (ZMod 5))) := by
    have hpair : ({A, 1} : Set (Matrix (Fin 2) (Fin 2) (ZMod 5))) = {1} := by simp [A]
    rw [hpair, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h01 := congrFun (congrFun hc 0) 1
    simp [B] at h01
  refine ⟨hBdet, hB3, hden, hnotmem, fun hB ↦ Units.ext (by change B ^ 3 = 1; exact hB3),
    exists_cube_root_one_not_mem_span ℚ⟩

/-- Counterexample 6 (`main.tex:1966-1968`): for the non-scalar matrix
`A = Matrix.upperJordanBlock 2 (1 : ℚ) ∈ SL_2(ℚ)` (`det A = 1`, `tr A = 2`), the depressed cubic
`X ^ 3 - 3 X - 2 = (X - 2) (X + 1) ^ 2` has a double root at `-1` and true Cardano discriminant
`(tr A / 2) ^ 2 - det A = 0`, whereas the preprint's formula `-27 * det A / 3 + (tr A) ^ 2 / 2`
evaluates to `-7 < 0` (incorrectly predicting three distinct roots). -/
theorem errata_cubic_discriminant_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.upperJordanBlock 2 (1 : ℚ)
    let f : ℚ[X] := X ^ 3 - C (3 : ℚ) * X - C A.trace
    A.det = 1 ∧ A.trace = 2 ∧ ¬ IsScalarMatrix A ∧
      f = (X - C 2) * (X + C 1) ^ 2 ∧ ¬ f.Separable ∧
      (A.trace / 2) ^ 2 - A.det = 0 ∧
      (-27 * A.det / 3 + A.trace ^ 2 / 2 : ℚ) = -7 ∧
      (-27 * A.det / 3 + A.trace ^ 2 / 2 : ℚ) < 0 := by
  intro A f
  have hdet : A.det = 1 := by rw [det_upperJordanBlock_two]; norm_num
  have htr : A.trace = 2 := by rw [trace_upperJordanBlock_two]; norm_num
  have hfac : f = (X - C 2) * (X + C 1) ^ 2 := by
    simp only [f, htr, map_ofNat, map_one]; ring
  have hnotsep : ¬ f.Separable := by
    rw [hfac, Polynomial.Separable]
    intro hsep
    have hdvd1 : (X + C (1 : ℚ)) ∣ (X - C 2) * (X + C 1) ^ 2 :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
    have hdvd2 : (X + C (1 : ℚ)) ∣ Polynomial.derivative ((X - C 2) * (X + C 1) ^ 2) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
        (by simp [dvd_mul_of_dvd_right])
    have hunit : IsUnit (X + C (1 : ℚ)) := isUnit_of_dvd_one (by
      rcases hsep with ⟨u, v, huv⟩
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hdvd1 u) (dvd_mul_of_dvd_right hdvd2 v))
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have h1 := Polynomial.natDegree_X_add_C (1 : ℚ)
    omega
  refine ⟨hdet, htr, not_isScalarMatrix_upperJordanBlock_two 1, hfac, hnotsep,
    by rw [hdet, htr]; norm_num, by rw [hdet, htr]; norm_num, by rw [hdet, htr]; norm_num⟩

end ErrataCounterexamples

/-! ### 3. Joint Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Objects -/

section JointWitnesses

/-- Joint witness for Theorem `\label{CriterionPSL}` and Corollary `\label{CriterionSL(2,p)}`
over `ZMod 11`: the non-scalar simple matrix `A = !![0, -1; 1, 3] ∈ SL_2(ZMod 11)` satisfies
`legendreSym 11 (tr A + 2) = 1` and `legendreSym 11 (tr A - 2) = 1` and has explicit square roots
`!![3, 8; 3, 1] ∈ SL_2(ZMod 11)` and `!![-1, -1; 1, 2] ∈ ESL_2(ZMod 11) \ SL_2(ZMod 11)`. -/
theorem joint_witness_CriterionPSL_SL2_zmod11 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 11) := !![0, -1; 1, 3]
    let B₁ : Matrix (Fin 2) (Fin 2) (ZMod 11) := !![3, 8; 3, 1]
    let B₂ : Matrix (Fin 2) (Fin 2) (ZMod 11) := !![-1, -1; 1, 2]
    A.det = 1 ∧ ¬ IsScalarMatrix A ∧ IsSimpleMatrix A ∧
      legendreSym 11 ((A.trace + 2).val : ℤ) = 1 ∧
      legendreSym 11 ((A.trace - 2).val : ℤ) = 1 ∧
      B₁.det = 1 ∧ B₁ ^ 2 = A ∧ B₂.det = -1 ∧ B₂ ^ 2 = A ∧
      ∀ hA : A.det = 1,
        (∃ g₁ : extendedSpecialLinearGroup (Fin 2) (ZMod 11),
          g₁ ∈ slSubgroup (Fin 2) (ZMod 11) ∧ g₁ ^ 2 = slToExtendedSL (Fin 2) (ZMod 11) ⟨A, hA⟩) ∧
        (∃ g₂ : extendedSpecialLinearGroup (Fin 2) (ZMod 11),
          g₂ ∉ slSubgroup (Fin 2) (ZMod 11) ∧
            g₂ ^ 2 = slToExtendedSL (Fin 2) (ZMod 11) ⟨A, hA⟩) := by
  intro A B₁ B₂
  have hAdet : A.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hAtr : A.trace = 3 := by rw [Matrix.trace_fin_two]; decide
  have hnotscal : ¬ IsScalarMatrix A := by rw [isScalarMatrix_iff_entries]; decide
  have hsimp : IsSimpleMatrix A :=
    isSimpleMatrix_of_disc_ne_zero (by rw [hAtr, hAdet]; decide)
  have hleg5 : legendreSym 11 ((A.trace + 2).val : ℤ) = 1 := by
    rw [hAtr]
    rw [legendreSym.eq_one_iff 11 (by decide)]
    exact ⟨4, by decide⟩
  have hleg1 : legendreSym 11 ((A.trace - 2).val : ℤ) = 1 := by
    rw [hAtr]
    rw [legendreSym.eq_one_iff 11 (by decide)]
    exact ⟨1, by decide⟩
  have hB1det : B₁.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hB1sq : B₁ ^ 2 = A := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hB2det : B₂.det = -1 := by rw [Matrix.det_fin_two]; decide
  have hB2sq : B₂ ^ 2 = A := by ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨hAdet, hnotscal, hsimp, hleg5, hleg1, hB1det, hB1sq, hB2det, hB2sq, fun hA ↦ ?_⟩
  exact (exists_sq_roots_in_both_cosets_zmod_iff (by decide : 11 ≠ 2) ⟨A, hA⟩ hsimp).mpr
    ⟨hleg5, hleg1⟩

/-- Joint witness for the repaired Jordan-block criteria (`JordanAndSemisimple`): over `ZMod 5`,
the non-diagonalizable non-scalar matrix `A = Matrix.upperJordanBlock 2 1 ∈ SL_2(ZMod 5)` satisfies
`legendreSym 5 1 = 1` and admits the explicit square root `!![1, 3; 0, 1] ∈ SL_2(ZMod 5)`. -/
theorem joint_witness_CriterionPSLJordan_zmod5 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.upperJordanBlock 2 (1 : ZMod 5)
    let B : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 3; 0, 1]
    A.det = 1 ∧ ¬ IsScalarMatrix A ∧ ¬ A.IsDiagonalizable ∧
      IsConj A (Matrix.upperJordanBlock 2 (1 : ZMod 5)) ∧
      legendreSym 5 ((1 : ZMod 5).val : ℤ) = 1 ∧
      B.det = 1 ∧ B ^ 2 = A ∧
      ∀ hA : A.det = 1, ∃ C : SpecialLinearGroup (Fin 2) (ZMod 5), C ^ 2 = ⟨A, hA⟩ := by
  intro A B
  have hAdet : A.det = 1 := by rw [det_upperJordanBlock_two]; decide
  have hnotdiag : ¬ A.IsDiagonalizable := fun h ↦
    (isSimpleMatrix_or_isScalarMatrix_of_isDiagonalizable h).elim
      (not_isSimpleMatrix_upperJordanBlock_two 1) (not_isScalarMatrix_upperJordanBlock_two 1)
  have hleg : legendreSym 5 ((1 : ZMod 5).val : ℤ) = 1 := by
    rw [legendreSym.eq_one_iff 5 (by decide)]
    exact IsSquare.one
  have hBdet : B.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hBsq : B ^ 2 = A := by
    ext i j; fin_cases i <;> fin_cases j
    · change (B ^ 2) 0 0 = Matrix.upperJordanBlock 2 (1 : ZMod 5) 0 0
      rw [upperJordanBlock_two_00]; decide
    · change (B ^ 2) 0 1 = Matrix.upperJordanBlock 2 (1 : ZMod 5) 0 1
      rw [upperJordanBlock_two_01]; decide
    · change (B ^ 2) 1 0 = Matrix.upperJordanBlock 2 (1 : ZMod 5) 1 0
      rw [upperJordanBlock_two_10]; decide
    · change (B ^ 2) 1 1 = Matrix.upperJordanBlock 2 (1 : ZMod 5) 1 1
      rw [upperJordanBlock_two_11]; decide
  refine ⟨hAdet, not_isScalarMatrix_upperJordanBlock_two 1, hnotdiag, IsConj.refl A, hleg, hBdet,
    hBsq, fun hA ↦ ⟨⟨B, hBdet⟩, Subtype.ext (by change B ^ 2 = A; exact hBsq)⟩⟩

/-- Joint witness for Theorem `\label{inFp^2}` (`exists_sq_in_GL2_iff_isSquare_in_galoisField`)
over `ZMod 3`: `A = 2 • !![0, 1; -1, 0] ∈ GL_2(ZMod 3)` has irreducible characteristic polynomial
`X ^ 2 + 1`, a root `lam ∈ 𝔽_9 \ 𝔽_3` that is a square in `𝔽_9`, and explicit square root
`B = !![1, 1; -1, 1] ∈ GL_2(ZMod 3)`. -/
theorem joint_witness_inFp2_zmod3 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := (2 : ZMod 3) • !![(0 : ZMod 3), 1; -1, 0]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; -1, 1]
    A.det = 1 ∧ IsUnit A.det ∧ ¬ IsScalarMatrix A ∧ Irreducible A.charpoly ∧
      B.det = 2 ∧ IsUnit B.det ∧ B ^ 2 = A ∧
      ∃ lam : GaloisField 3 2,
        Polynomial.aeval lam A.charpoly = 0 ∧
          lam ∉ Set.range (algebraMap (ZMod 3) (GaloisField 3 2)) ∧ IsSquare lam := by
  intro A B
  have hAdet : A.det = 1 := by rw [Matrix.det_fin_two]; decide
  have hAtr : A.trace = 0 := by rw [Matrix.trace_fin_two]; decide
  have hAunit : IsUnit A.det := by rw [hAdet]; exact isUnit_one
  have hnotscal : ¬ IsScalarMatrix A := by rw [isScalarMatrix_iff_entries]; decide
  have hcp : A.charpoly = X ^ 2 + 1 := by rw [Matrix.charpoly_fin_two, hAtr, hAdet]; simp
  have hirr : Irreducible A.charpoly := by
    refine irreducible_charpoly_of_no_root fun x ↦ ?_
    rw [hcp]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide
  have hBdet : B.det = 2 := by rw [Matrix.det_fin_two]; decide
  have hBunit : IsUnit B.det := by rw [hBdet]; exact isUnit_iff_ne_zero.mpr (by decide)
  have hBsq : B ^ 2 = A := by ext i j; fin_cases i <;> fin_cases j <;> decide
  rcases exists_root_in_galoisField_of_irreducible_charpoly hirr with ⟨lam, hroot, hnot⟩
  have hsq : IsSquare lam :=
    (exists_sq_in_GL2_iff_isSquare_in_galoisField (A := Matrix.nonsingInvUnit A hAunit)
      hroot hnot).mp ⟨Matrix.nonsingInvUnit B hBunit, Units.ext hBsq⟩
  exact ⟨hAdet, hAunit, hnotscal, hirr, hBdet, hBunit, hBsq, ⟨lam, hroot, hnot, hsq⟩⟩

/-- Joint witness for the general `n`-th root inclusion theorem (`nthRoots_subset_zmod`, `n = 3`)
over `ZMod 5`: for `B = !![1, 1; 0, 2]` and `A = B ^ 3 = !![1, 2; 0, 3]`, `A` is non-scalar,
`lucasQ 2 (tr B) (det B) = 2 ≠ 0`, and `B` satisfies the exact Cayley–Hamilton rational
reconstruction and trace/determinant equations. -/
theorem joint_witness_nthRoots_zmod5 :
    let B : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 1; 0, 2]
    let A : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 2; 0, 3]
    (∀ c : ZMod 5, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) ∧
      B ^ 3 = A ∧ lucasQ 2 B.trace B.det ≠ 0 ∧
      B = (lucasQ 2 B.trace B.det)⁻¹ •
        (A + (B.det * lucasQ 1 B.trace B.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) ∧
      B.det ^ 3 = A.det ∧ lucasP 3 B.trace B.det = A.trace := by
  intro B A
  have hnotscal : ∀ c : ZMod 5, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
    intro c hc
    have h01 := congrFun (congrFun hc 0) 1
    have h01' : (2 : ZMod 5) = 0 := by simpa [A] using h01
    exact (by decide : (2 : ZMod 5) ≠ 0) h01'
  have hB3 : B ^ 3 = A := by ext i j; fin_cases i <;> fin_cases j <;> decide
  rcases nthRoots_subset_zmod (p := 5) (n := 3) (by decide) hnotscal hB3 with
    ⟨a, b, rfl, hqne, hform, hdet, htr⟩
  have hb : b = B.det := by
    have hBdet : B.det = 2 := by rw [Matrix.det_fin_two]; decide
    have hAdet : A.det = 3 := by rw [Matrix.det_fin_two]; decide
    rw [hBdet]; rw [hAdet] at hdet
    have hb5 : b ^ 5 = b := ZMod.pow_card b
    have hb2 : b ^ 2 = 4 := by
      calc
        b ^ 2 = b ^ 5 * b := by rw [hb5, sq]
        _ = (b ^ 3) ^ 2 := by ring
        _ = (3 : ZMod 5) ^ 2 := by rw [hdet]
        _ = 4 := by decide
    have h4 : (4 : ZMod 5) * 4 = 1 := by decide
    calc
      b = b * ((4 : ZMod 5) * 4) := by rw [h4, mul_one]
      _ = (b * b ^ 2) * 4 := by rw [hb2]; ring
      _ = b ^ 3 * 4 := by ring
      _ = (3 : ZMod 5) * 4 := by rw [hdet]
      _ = 2 := by decide
  subst hb
  exact ⟨hnotscal, hB3, hqne, hform, hdet, htr⟩

end JointWitnesses

end Papers.arxiv_2307_13873
