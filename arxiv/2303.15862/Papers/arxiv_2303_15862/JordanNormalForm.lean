module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiuzhao Hua, "Canonical forms for pairs of
commuting nilpotent 4x4 matrices under simultaneous similarity", arXiv:2303.15862 (v1),
https://arxiv.org/abs/2303.15862v1. Original paper copyright (c) 2023 Jiuzhao Hua, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_15862/README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.End.JordanChain.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MkOfDetNeZero
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Jordan Normal Form Reductions and Kernel-Dimension Invariants in Sizes Two and Four

This module establishes the Jordan normal form reductions, conjugation invariants, and `2 × 2`
orbit reduction lemmas required for classifying pairs of commuting nilpotent `4 × 4` matrices up
to simultaneous similarity.

Over an arbitrary field `F`:
* Every nilpotent `2 × 2` matrix satisfies `M ^ 2 = 0` and is conjugate under `GL (Fin 2) F` to
  either `single 0 1 1` or `0`, which lie in distinct conjugacy classes.
* Nonzero `1 × 2` row blocks and `2 × 1` column blocks inside `2 × 2` matrices can be normalized to
  `single 0 0 1` and `single 0 1 1` under right and left multiplication by `GL (Fin 2) F`.
* The scalar parameter `l` of a `2 × 2` Jordan block `l • 1 + single 0 1 1` is uniquely determined
  by its `GL (Fin 2) F` conjugacy class (in arbitrary characteristic, via determinant invariance).
* Every `4 × 4` matrix satisfying `A ^ 4 = 0` is conjugate under `GL (Fin 4) F` to one of the five
  superdiagonal Jordan canonical representatives corresponding to the partitions `[4]`, `[3, 1]`,
  `[2, 2]`, `[2, 1, 1]`, and `[1, 1, 1, 1]`, separated by the conjugation-invariant pair of kernel
  dimensions `(finrank (ker M), finrank (ker (M ^ 2)))`.

Over an algebraically closed field `F`:
* Every `2 × 2` matrix is conjugate under `GL (Fin 2) F` to either a diagonal matrix
  `diagonal ![l, a]` or a single Jordan block `l • 1 + single 0 1 1`.

## Main declarations

* `Papers.arxiv_2303_15862.isNilpotent_matrix_fin_two_iff_sq_eq_zero`: a `2 × 2` matrix over a
  field is nilpotent if and only if its square vanishes.
* `Papers.arxiv_2303_15862.sq_eq_zero_matrix_fin_two_iff`: over an integral domain, a `2 × 2`
  matrix squares to zero if and only if its trace and determinant both vanish.
* `Papers.arxiv_2303_15862.exists_conj_fin_two_of_sq_eq_zero`: every square-zero `2 × 2` matrix
  over a field is conjugate under `GL (Fin 2) F` to `single 0 1 1` or `0`.
* `Papers.arxiv_2303_15862.not_exists_conj_single_zero_fin_two`: `single 0 1 1` is not conjugate
  to `0` in size two.
* `Papers.arxiv_2303_15862.commute_single_zero_one_fin_two_iff`: entrywise characterization of
  `2 × 2` matrices commuting with `single 0 1 1`.
* `Papers.arxiv_2303_15862.exists_gl_fin_two_row_mul_eq`: right `GL (Fin 2) F` normalization of
  a nonzero first row to `single 0 0 1`.
* `Papers.arxiv_2303_15862.exists_gl_fin_two_inv_mul_col_eq`: left `GL (Fin 2) F` normalization
  of a nonzero second column to `single 0 1 1`.
* `Papers.arxiv_2303_15862.exists_conj_fin_two_isAlgClosed`: `2 × 2` Jordan normal form over an
  algebraically closed field.
* `Papers.arxiv_2303_15862.eq_of_conj_smul_one_add_single_fin_two`: conjugacy uniqueness of the
  eigenvalue of a `2 × 2` Jordan block `l • 1 + single 0 1 1` over any field.
* `Papers.arxiv_2303_15862.isNilpotent_matrix_fin_four_iff_pow_four_eq_zero`: a `4 × 4` matrix
  over a field is nilpotent if and only if its fourth power vanishes.
* `Papers.arxiv_2303_15862.exists_conj_fin_four_of_pow_four_eq_zero`: every `4 × 4` matrix over
  a field with `A ^ 4 = 0` is conjugate under `GL (Fin 4) F` to one of the five nilpotent Jordan
  blocks.
* `Papers.arxiv_2303_15862.finrank_ker_toLin'_conj`: conjugation by `GL n F` preserves
  `finrank (ker (toLin' A))`.
* `Papers.arxiv_2303_15862.finrank_ker_toLin'_pow_conj`: conjugation by `GL n F` preserves
  `finrank (ker (toLin' (A ^ k)))`.
* `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_conj`: conjugation by `GL n F` preserves the
  kernel-dimension pair `(finrank (ker A), finrank (ker (A ^ 2)))`.
* `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_single_zero_one_add_one_two_add_two_three`,
  `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_single_zero_one_add_one_two_fin_four`,
  `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_single_zero_one_add_two_three_fin_four`,
  `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_single_zero_one_fin_four`,
  `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_zero_fin_four`: explicit `(1, 2)`, `(2, 3)`,
  `(2, 4)`, `(3, 4)`, and `(4, 4)` kernel-dimension pairs for the five `4 × 4` nilpotent Jordan
  representatives.

## Source correspondence

* Section 2, proof of the main classification theorem in `arXiv:2303.15862v1`: initial `4 × 4`
  nilpotent Jordan normal form split (lines 288–332) and Case 5 reduction (lines 1545–1570) via
  `Papers.arxiv_2303_15862.exists_conj_fin_four_of_pow_four_eq_zero` and the five
  kernel-dimension pair theorems; `2 × 2` nilpotent Jordan reductions in Cases 3 and 4
  (lines 662–684 and 1020–1041) via `Papers.arxiv_2303_15862.exists_conj_fin_two_of_sq_eq_zero`;
  general `2 × 2` Jordan normal form in Case 3b (lines 847–869) via
  `Papers.arxiv_2303_15862.exists_conj_fin_two_isAlgClosed` and
  `Papers.arxiv_2303_15862.eq_of_conj_smul_one_add_single_fin_two`; and `2 × 2` row/column orbit
  reductions in Case 4b (lines 1314–1333 and 1500–1519) via
  `Papers.arxiv_2303_15862.exists_gl_fin_two_row_mul_eq` and
  `Papers.arxiv_2303_15862.exists_gl_fin_two_inv_mul_col_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_15862

open Matrix Finset

/-! ### Nilpotent `2 × 2` matrices and `GL (Fin 2)` orbit helpers -/

/-- Over a field, a `2 × 2` matrix is nilpotent if and only if its square is zero. -/
theorem isNilpotent_matrix_fin_two_iff_sq_eq_zero {F : Type*} [Field F]
    {M : Matrix (Fin 2) (Fin 2) F} : IsNilpotent M ↔ M ^ 2 = 0 := by
  refine ⟨fun hM ↦ ?_, fun h ↦ ⟨2, h⟩⟩
  have hch : M.charpoly = Polynomial.X ^ 2 :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero
  simpa [hch] using M.aeval_self_charpoly

/-- Over a commutative integral domain, a `2 × 2` matrix squares to zero if and only if its trace
`M 0 0 + M 1 1` and determinant `M 0 0 * M 1 1 - M 0 1 * M 1 0` both vanish. -/
theorem sq_eq_zero_matrix_fin_two_iff {R : Type*} [CommRing R] [IsDomain R]
    {M : Matrix (Fin 2) (Fin 2) R} :
    M ^ 2 = 0 ↔ M 0 0 + M 1 1 = 0 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
  constructor
  · intro h
    have htr : M.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, h⟩).eq_zero
    have hdet : M.det = 0 :=
      eq_zero_of_pow_eq_zero (n := 2) (by rw [← det_pow, h, det_zero])
    rw [trace_fin_two] at htr
    rw [det_fin_two] at hdet
    exact ⟨htr, hdet⟩
  · rintro ⟨htr, hdet⟩
    rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, trace_fin_two, det_fin_two, htr, hdet,
      zero_smul, zero_smul, sub_self]

/-- Over any field, every square-zero `2 × 2` matrix is conjugate under `GL (Fin 2) F` to either
the superdiagonal Jordan block `single 0 1 1` or the zero matrix. -/
theorem exists_conj_fin_two_of_sq_eq_zero {F : Type*} [Field F]
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M ^ 2 = 0) :
    ∃ G : GL (Fin 2) F,
      ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * M *
          (G : Matrix (Fin 2) (Fin 2) F) = single 0 1 1 ∨
        ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * M *
          (G : Matrix (Fin 2) (Fin 2) F) = 0 := by
  by_cases hM0 : M = 0
  · exact ⟨1, Or.inr (by simp [hM0])⟩
  · have hex : ∃ i j : Fin 2, M i j ≠ 0 := by
      by_contra! h
      exact hM0 (Matrix.ext h)
    obtain ⟨i, j, hij⟩ := hex
    let v : Fin 2 → F := Pi.single j 1
    let u : Fin 2 → F := M *ᵥ v
    have hui : u i ≠ 0 := by simpa [u, v] using hij
    have hMu : M *ᵥ u = 0 := by
      rw [mulVec_mulVec, ← sq, hM, zero_mulVec]
    let P : Matrix (Fin 2) (Fin 2) F := of ![![u 0, v 0], ![u 1, v 1]]
    have hdet : P.det ≠ 0 := by
      intro hd
      rw [det_fin_two] at hd
      simp only [P, of_apply, cons_val_zero, cons_val_one] at hd
      have huv : u i • v = v i • u := by
        ext r
        fin_cases i <;> fin_cases r <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
          Fin.mk_one, Fin.isValue] <;>
          first | ring | linear_combination hd | linear_combination -hd
      have h0 : (M *ᵥ (u i • v)) i = (M *ᵥ (v i • u)) i := congrArg (fun w ↦ (M *ᵥ w) i) huv
      rw [mulVec_smul, mulVec_smul, hMu, smul_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      exact mul_ne_zero hui hui h0
    have hMu0 : (M *ᵥ u) 0 = 0 := congrFun hMu 0
    have hMu1 : (M *ᵥ u) 1 = 0 := congrFun hMu 1
    have hMP : M * P = P * single 0 1 1 := by
      ext r c
      fin_cases r <;> fin_cases c
      · simpa [P, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using hMu0
      · simp [P, u, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      · simpa [P, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using hMu1
      · simp [P, u, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    let G : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero P hdet
    have hMG : M * (G : Matrix (Fin 2) (Fin 2) F) =
        (G : Matrix (Fin 2) (Fin 2) F) * single 0 1 1 := hMP
    refine ⟨G, Or.inl ?_⟩
    rw [Matrix.mul_assoc, hMG, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Over a field, the `2 × 2` nilpotent Jordan block `single 0 1 1` is not conjugate under
`GL (Fin 2) F` to the zero matrix. -/
theorem not_exists_conj_single_zero_fin_two {F : Type*} [Field F] :
    ¬ ∃ G : GL (Fin 2) F,
      ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          (single 0 1 1 : Matrix (Fin 2) (Fin 2) F) *
        (G : Matrix (Fin 2) (Fin 2) F) = 0 := by
  rintro ⟨G, hG⟩
  have h1 : (single 0 1 1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
    calc (single 0 1 1 : Matrix (Fin 2) (Fin 2) F)
        = (G : Matrix (Fin 2) (Fin 2) F) *
            (((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              (single 0 1 1 : Matrix (Fin 2) (Fin 2) F) * (G : Matrix (Fin 2) (Fin 2) F)) *
            ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
            Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = 0 := by rw [hG, Matrix.mul_zero, Matrix.zero_mul]
  have h01 := congrFun (congrFun h1 0) 1
  simp at h01

/-- Over a commutative ring, a `2 × 2` matrix `G` commutes with `single 0 1 1` if and only if
`G 1 0 = 0` and `G 0 0 = G 1 1`. -/
theorem commute_single_zero_one_fin_two_iff {R : Type*} [CommRing R]
    {G : Matrix (Fin 2) (Fin 2) R} :
    G * single 0 1 1 = single 0 1 1 * G ↔ G 1 0 = 0 ∧ G 0 0 = G 1 1 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, single_apply, Fin.isValue, and_self,
      ↓reduceIte, mul_zero, zero_ne_one, and_false, add_zero, one_ne_zero, false_and, one_mul,
      zero_mul, zero_add, mul_one] at h00 h01
    exact ⟨h00.symm, h01⟩
  · rintro ⟨h10, h00⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h00]

/-- Over a field, any `2 × 2` matrix `single 0 0 s + single 0 1 t` whose first row `(s, t)` is
nonzero can be multiplied on the right by an element of `GL (Fin 2) F` to obtain `single 0 0 1`. -/
theorem exists_gl_fin_two_row_mul_eq {F : Type*} [Field F] {s t : F} (hst : s ≠ 0 ∨ t ≠ 0) :
    ∃ G : GL (Fin 2) F,
      (single (0 : Fin 2) 0 s + single 0 1 t) * (G : Matrix (Fin 2) (Fin 2) F) = single 0 0 1 := by
  by_cases hs : s ≠ 0
  · let P : Matrix (Fin 2) (Fin 2) F := of ![![s⁻¹, -t], ![0, s]]
    have hP : P.det ≠ 0 := by
      rw [det_fin_two]
      simp [P, inv_mul_cancel₀ hs]
    let G : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero P hP
    have hGP : (single (0 : Fin 2) 0 s + single 0 1 t) * P = single 0 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hs]
      · simp only [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, single_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, and_self, ↓reduceIte, zero_ne_one, and_false,
          add_zero, of_apply, cons_val_zero, cons_val_one, one_ne_zero, zero_add]
        ring
      · simp [P, Matrix.mul_apply]
      · simp [P, Matrix.mul_apply]
    exact ⟨G, hGP⟩
  · push Not at hs
    have ht : t ≠ 0 := hst.resolve_left (not_not.mpr hs)
    let P : Matrix (Fin 2) (Fin 2) F := of ![![0, 1], ![t⁻¹, 0]]
    have hP : P.det ≠ 0 := by
      rw [det_fin_two]
      simpa [P] using inv_ne_zero ht
    let G : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero P hP
    have hGP : (single (0 : Fin 2) 0 s + single 0 1 t) * P = single 0 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, hs, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ht]
    exact ⟨G, hGP⟩

/-- Over a field, any `2 × 2` matrix `single 0 1 l + single 1 1 m` whose second column `(l, m)` is
nonzero can be multiplied on the left by `G⁻¹` for some `G : GL (Fin 2) F` to obtain
`single 0 1 1`. -/
theorem exists_gl_fin_two_inv_mul_col_eq {F : Type*} [Field F] {l m : F} (hlm : l ≠ 0 ∨ m ≠ 0) :
    ∃ G : GL (Fin 2) F,
      ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (single (0 : Fin 2) (1 : Fin 2) l + single 1 1 m) = single 0 1 1 := by
  by_cases hl : l ≠ 0
  · let P : Matrix (Fin 2) (Fin 2) F := of ![![l, 0], ![m, 1]]
    have hP : P.det ≠ 0 := by
      rw [det_fin_two]
      simpa [P] using hl
    let G : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero P hP
    have hGP : (G : Matrix (Fin 2) (Fin 2) F) * single 0 1 1 =
        single (0 : Fin 2) (1 : Fin 2) l + single 1 1 m := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [G, P, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨G, by rw [← hGP, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩
  · push Not at hl
    have hm : m ≠ 0 := hlm.resolve_left (not_not.mpr hl)
    let P : Matrix (Fin 2) (Fin 2) F := of ![![0, 1], ![m, 0]]
    have hP : P.det ≠ 0 := by
      rw [det_fin_two]
      simpa [P] using hm
    let G : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero P hP
    have hGP : (G : Matrix (Fin 2) (Fin 2) F) * single 0 1 1 =
        single (0 : Fin 2) (1 : Fin 2) l + single 1 1 m := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [G, P, hl, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨G, by rw [← hGP, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩

/-! ### General `2 × 2` Jordan normal form over an algebraically closed field -/

/-- Over an algebraically closed field, every `2 × 2` matrix is conjugate under `GL (Fin 2) F` to
either a diagonal matrix `diagonal ![l, a]` or a `2 × 2` Jordan block `l • 1 + single 0 1 1`. -/
theorem exists_conj_fin_two_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F]
    (M : Matrix (Fin 2) (Fin 2) F) :
    ∃ G : GL (Fin 2) F,
      (∃ l a : F,
        ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * M *
          (G : Matrix (Fin 2) (Fin 2) F) = diagonal ![l, a]) ∨
      (∃ l : F,
        ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * M *
          (G : Matrix (Fin 2) (Fin 2) F) =
            l • (1 : Matrix (Fin 2) (Fin 2) F) + single 0 1 1) := by
  let p : Polynomial F :=
    Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det
  have hp : p.degree ≠ 0 := by
    intro hdeg
    have hc : p.coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_lt (by decide : (0 : WithBot ℕ) < 2))
    simp [p] at hc
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root p hp
  rw [Polynomial.IsRoot.def] at hl
  simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hl
  let a : F := M.trace - l
  have htr : M.trace = l + a := by ring
  have hdet : M.det = l * a := by linear_combination hl
  by_cases hla : l = a
  · rw [← hla] at htr hdet
    have hsq : (M - l • (1 : Matrix (Fin 2) (Fin 2) F)) ^ 2 = 0 := by
      rw [sq, sub_mul, mul_sub, mul_sub, ← sq, sq_eq_trace_smul_sub_det_smul_one_fin_two,
        htr, hdet, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul,
        smul_mul_smul_comm, one_mul, add_smul]
      abel
    have hconj_sub (G : GL (Fin 2) F) :
        ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * (M - l • 1) *
            (G : Matrix (Fin 2) (Fin 2) F) =
          ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * M *
            (G : Matrix (Fin 2) (Fin 2) F) - l • 1 := by
      rw [mul_sub, sub_mul, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc,
        Units.inv_mul]
    obtain ⟨G, hG | hG⟩ := exists_conj_fin_two_of_sq_eq_zero hsq
    · refine ⟨G, Or.inr ⟨l, ?_⟩⟩
      rw [hconj_sub, sub_eq_iff_eq_add'] at hG
      exact hG
    · refine ⟨G, Or.inl ⟨l, l, ?_⟩⟩
      rw [hconj_sub, sub_eq_zero] at hG
      rw [hG]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · by_cases hsc : M ∈ Set.range (Matrix.scalar (Fin 2))
    · obtain ⟨c, rfl⟩ := hsc
      refine ⟨1, Or.inl ⟨c, c, ?_⟩⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · obtain ⟨P₁, hP₁, hMP₁⟩ := TauCeti.exists_det_ne_zero_mul_eq_mul_companionFinTwo hsc
      let V : Matrix (Fin 2) (Fin 2) F := of ![![-a, -l], ![1, 1]]
      have hV : V.det ≠ 0 := by
        rw [det_fin_two]
        simpa [V, sub_eq_add_neg, add_comm] using sub_ne_zero.mpr hla
      have hCV : TauCeti.companionFinTwo M.trace M.det * V = V * diagonal ![l, a] := by
        rw [TauCeti.companionFinTwo_def, htr, hdet]
        ext i j
        fin_cases i <;> fin_cases j
        · rw [mul_comm l a]
          simp [V, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [V, Matrix.mul_apply, Fin.sum_univ_two]
        · rw [add_comm l a]
          simp [V, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [V, Matrix.mul_apply, Fin.sum_univ_two]
      let G : GL (Fin 2) F :=
        GeneralLinearGroup.mkOfDetNeZero P₁ hP₁ * GeneralLinearGroup.mkOfDetNeZero V hV
      have hMG : M * (G : Matrix (Fin 2) (Fin 2) F) =
          (G : Matrix (Fin 2) (Fin 2) F) * diagonal ![l, a] := by
        change M * (P₁ * V) = (P₁ * V) * diagonal ![l, a]
        rw [← Matrix.mul_assoc, hMP₁, Matrix.mul_assoc, hCV, Matrix.mul_assoc]
      refine ⟨G, Or.inl ⟨l, a, ?_⟩⟩
      rw [Matrix.mul_assoc, hMG, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Over any field, two `2 × 2` Jordan blocks `l • 1 + single 0 1 1` and `l' • 1 + single 0 1 1`
are conjugate under `GL (Fin 2) F` only when `l = l'`. -/
theorem eq_of_conj_smul_one_add_single_fin_two {F : Type*} [Field F] {l l' : F}
    {G : GL (Fin 2) F}
    (h : ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          (l • (1 : Matrix (Fin 2) (Fin 2) F) + single 0 1 1) *
        (G : Matrix (Fin 2) (Fin 2) F) =
      l' • (1 : Matrix (Fin 2) (Fin 2) F) + single 0 1 1) :
    l = l' := by
  have hsub : ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (single 0 1 1 : Matrix (Fin 2) (Fin 2) F) * (G : Matrix (Fin 2) (Fin 2) F) =
      (l' - l) • (1 : Matrix (Fin 2) (Fin 2) F) + single 0 1 1 := by
    have h1 : ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          (l • (1 : Matrix (Fin 2) (Fin 2) F) + single 0 1 1) *
          (G : Matrix (Fin 2) (Fin 2) F) =
        l • (1 : Matrix (Fin 2) (Fin 2) F) +
          ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            (single 0 1 1 : Matrix (Fin 2) (Fin 2) F) * (G : Matrix (Fin 2) (Fin 2) F) := by
      rw [mul_add, add_mul, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc,
        Units.inv_mul]
    rw [h1] at h
    calc ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          (single 0 1 1 : Matrix (Fin 2) (Fin 2) F) * (G : Matrix (Fin 2) (Fin 2) F)
        = (l • 1 + ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            (single 0 1 1 : Matrix (Fin 2) (Fin 2) F) * (G : Matrix (Fin 2) (Fin 2) F)) -
            l • 1 := (add_sub_cancel_left _ _).symm
      _ = (l' • 1 + single 0 1 1) - l • 1 := by rw [h]
      _ = (l' - l) • 1 + single 0 1 1 := by rw [sub_smul]; abel
  have hdet := congrArg Matrix.det hsub
  rw [det_units_conj'] at hdet
  simp only [det_fin_two, single_apply, Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false,
    one_ne_zero, false_and, mul_zero, sub_self, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_one, add_zero, sub_zero] at hdet
  exact (sub_eq_zero.mp (mul_self_eq_zero.mp hdet.symm)).symm

/-! ### Nilpotent `4 × 4` Jordan normal form and kernel-dimension invariants -/

/-- Over a field, conjugation of a square matrix by `GL n F` preserves the dimension of the kernel
of `toLin'`. -/
theorem finrank_ker_toLin'_conj {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (X : GL n F) (A : Matrix n n F) :
    Module.finrank F
        (LinearMap.ker
          (toLin' (((X⁻¹ : GL n F) : Matrix n n F) * A * (X : Matrix n n F)))) =
      Module.finrank F (LinearMap.ker (toLin' A)) := by
  have horb :
      ((X⁻¹ : GL n F) : Matrix n n F) * A * (X : Matrix n n F) ∈
        MulAction.orbit (ConjAct (GL n F)) A := by
    refine ⟨ConjAct.toConjAct X⁻¹, ?_⟩
    simp [ConjAct.units_smul_def]
  obtain ⟨e, he⟩ := mem_orbit_conjAct_iff_exists_linearEquiv_conj.mp horb
  rw [← he, LinearEquiv.finrank_ker_conj]

/-- Over a field, conjugation of a square matrix by `GL n F` preserves the dimension of the kernel
of every power. -/
theorem finrank_ker_toLin'_pow_conj {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (X : GL n F) (A : Matrix n n F) (k : ℕ) :
    Module.finrank F
        (LinearMap.ker
          (toLin' ((((X⁻¹ : GL n F) : Matrix n n F) * A * (X : Matrix n n F)) ^ k))) =
      Module.finrank F (LinearMap.ker (toLin' (A ^ k))) := by
  have hpow : (((X⁻¹ : GL n F) : Matrix n n F) * A * (X : Matrix n n F)) ^ k =
      ((X⁻¹ : GL n F) : Matrix n n F) * (A ^ k) * (X : Matrix n n F) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp [Matrix.mul_assoc]
  rw [hpow, finrank_ker_toLin'_conj]

/-- Over a field, conjugation of a square matrix by `GL n F` preserves the pair of kernel
dimensions `(finrank (ker A), finrank (ker (A ^ 2)))`. -/
theorem finrank_ker_toLin'_pair_conj {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (X : GL n F) (A : Matrix n n F) :
    (Module.finrank F
        (LinearMap.ker (toLin' (((X⁻¹ : GL n F) : Matrix n n F) * A * (X : Matrix n n F)))),
      Module.finrank F
        (LinearMap.ker
          (toLin' ((((X⁻¹ : GL n F) : Matrix n n F) * A * (X : Matrix n n F)) ^ 2)))) =
      (Module.finrank F (LinearMap.ker (toLin' A)),
        Module.finrank F (LinearMap.ker (toLin' (A ^ 2)))) := by
  rw [finrank_ker_toLin'_conj, finrank_ker_toLin'_pow_conj]

/-- Over a field, a `4 × 4` matrix is nilpotent if and only if its fourth power is zero. -/
theorem isNilpotent_matrix_fin_four_iff_pow_four_eq_zero {F : Type*} [Field F]
    {A : Matrix (Fin 4) (Fin 4) F} : IsNilpotent A ↔ A ^ 4 = 0 := by
  refine ⟨fun hA ↦ ?_, fun h ↦ ⟨4, h⟩⟩
  have hch : A.charpoly = Polynomial.X ^ 4 :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA).eq_zero
  simpa [hch] using A.aeval_self_charpoly

private lemma toLin'_pow_eq {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommSemiring R]
    (A : Matrix n n R) (k : ℕ) : toLin' (A ^ k) = toLin' A ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, toLin'_one]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, toLin'_mul, ih]
    rfl

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Dimension of the kernel of an endomorphism of `n → F` whose kernel consists of vectors
supported on a finite set `s`. -/
private lemma finrank_ker_eq_card_of_mem_ker_iff {F : Type*} [Field F]
    {n : Type*} (f : (n → F) →ₗ[F] (n → F)) (s : Finset n)
    (hs : ∀ v : n → F, f v = 0 ↔ ∀ i, i ∉ s → v i = 0) :
    Module.finrank F (LinearMap.ker f) = s.card := by
  classical
  let e : LinearMap.ker f ≃ₗ[F] (s → F) :=
    { toFun := fun v i ↦ v.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦
        ⟨fun i ↦ if hi : i ∈ s then w ⟨i, hi⟩ else 0,
          (hs _).mpr fun i hi ↦ dite_eq_right_iff.mpr fun h ↦ (hi h).elim⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext i
        dsimp only
        split_ifs with hi
        · rfl
        · exact ((hs v).mp hv i hi).symm
      right_inv := fun w ↦ by
        ext ⟨i, hi⟩
        simp [hi] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma finrank_ker_single_01_12_23 {F : Type*} [Field F] :
    Module.finrank F (LinearMap.ker (toLin'
      (single 0 1 1 + single 1 2 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F))) = 1 := by
  rw [finrank_ker_eq_card_of_mem_ker_iff _ ({0} : Finset (Fin 4))]
  · rfl
  · intro v
    rw [funext_iff, forall_fin_four, forall_fin_four]
    simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]

private lemma sq_single_01_12_23 {F : Type*} [Field F] :
    (single 0 1 1 + single 1 2 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F) ^ 2 =
      single 0 2 1 + single 1 3 1 := by
  rw [sq]
  simp [add_mul, mul_add]

private lemma cube_single_01_12_23 {F : Type*} [Field F] :
    (single 0 1 1 + single 1 2 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F) ^ 3 =
      single 0 3 1 := by
  rw [pow_succ, sq_single_01_12_23]
  simp [add_mul, mul_add]

private lemma pow_four_single_01_12_23 {F : Type*} [Field F] :
    (single 0 1 1 + single 1 2 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F) ^ 4 = 0 := by
  rw [pow_succ, cube_single_01_12_23]
  simp [mul_add]

private lemma finrank_ker_single_02_13 {F : Type*} [Field F] :
    Module.finrank F (LinearMap.ker (toLin'
      (single 0 2 1 + single 1 3 1 : Matrix (Fin 4) (Fin 4) F))) = 2 := by
  rw [finrank_ker_eq_card_of_mem_ker_iff _ ({0, 1} : Finset (Fin 4))]
  · rfl
  · intro v
    rw [funext_iff, forall_fin_four, forall_fin_four]
    simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]

private lemma finrank_ker_single_03 {F : Type*} [Field F] :
    Module.finrank F (LinearMap.ker (toLin'
      (single 0 3 1 : Matrix (Fin 4) (Fin 4) F))) = 3 := by
  rw [finrank_ker_eq_card_of_mem_ker_iff _ ({0, 1, 2} : Finset (Fin 4))]
  · rfl
  · intro v
    rw [funext_iff, forall_fin_four, forall_fin_four]
    simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]

private lemma finrank_ker_single_01_12 {F : Type*} [Field F] :
    Module.finrank F (LinearMap.ker (toLin'
      (single 0 1 1 + single 1 2 1 : Matrix (Fin 4) (Fin 4) F))) = 2 := by
  rw [finrank_ker_eq_card_of_mem_ker_iff _ ({0, 3} : Finset (Fin 4))]
  · rfl
  · intro v
    rw [funext_iff, forall_fin_four, forall_fin_four]
    simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]

private lemma sq_single_01_12 {F : Type*} [Field F] :
    (single 0 1 1 + single 1 2 1 : Matrix (Fin 4) (Fin 4) F) ^ 2 = single 0 2 1 := by
  rw [sq]
  simp [add_mul, mul_add]

private lemma cube_single_01_12 {F : Type*} [Field F] :
    (single 0 1 1 + single 1 2 1 : Matrix (Fin 4) (Fin 4) F) ^ 3 = 0 := by
  rw [pow_succ, sq_single_01_12]
  simp [mul_add]

private lemma finrank_ker_single_02 {F : Type*} [Field F] :
    Module.finrank F (LinearMap.ker (toLin'
      (single 0 2 1 : Matrix (Fin 4) (Fin 4) F))) = 3 := by
  rw [finrank_ker_eq_card_of_mem_ker_iff _ ({0, 1, 3} : Finset (Fin 4))]
  · rfl
  · intro v
    rw [funext_iff, forall_fin_four, forall_fin_four]
    simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]

private lemma finrank_ker_single_01_23 {F : Type*} [Field F] :
    Module.finrank F (LinearMap.ker (toLin'
      (single 0 1 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F))) = 2 := by
  rw [finrank_ker_eq_card_of_mem_ker_iff _ ({0, 2} : Finset (Fin 4))]
  · rfl
  · intro v
    rw [funext_iff, forall_fin_four, forall_fin_four]
    simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]

private lemma sq_single_01_23 {F : Type*} [Field F] :
    (single 0 1 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F) ^ 2 = 0 := by
  rw [sq]
  simp [add_mul, mul_add]

private lemma finrank_ker_single_01_fin_four {F : Type*} [Field F] :
    Module.finrank F (LinearMap.ker (toLin'
      (single 0 1 1 : Matrix (Fin 4) (Fin 4) F))) = 3 := by
  rw [finrank_ker_eq_card_of_mem_ker_iff _ ({0, 2, 3} : Finset (Fin 4))]
  · rfl
  · intro v
    rw [funext_iff, forall_fin_four, forall_fin_four]
    simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]

private lemma sq_single_01_fin_four {F : Type*} [Field F] :
    (single 0 1 1 : Matrix (Fin 4) (Fin 4) F) ^ 2 = 0 := by
  rw [sq]
  simp

private lemma finrank_ker_zero_fin_four {F : Type*} [Field F] :
    Module.finrank F (LinearMap.ker (toLin' (0 : Matrix (Fin 4) (Fin 4) F))) = 4 := by
  rw [finrank_ker_eq_card_of_mem_ker_iff _ (Finset.univ : Finset (Fin 4))]
  · rfl
  · intro v
    simp

private lemma finrank_ker_one_fin_four {F : Type*} [Field F] :
    Module.finrank F (LinearMap.ker (toLin' (1 : Matrix (Fin 4) (Fin 4) F))) = 0 := by
  simp [toLin'_one, LinearMap.ker_id]

/-- Over a field, the regular nilpotent `4 × 4` Jordan block
`single 0 1 1 + single 1 2 1 + single 2 3 1` has kernel-dimension pair `(1, 2)`. -/
theorem finrank_ker_toLin'_pair_single_zero_one_add_one_two_add_two_three {F : Type*} [Field F] :
    (Module.finrank F (LinearMap.ker (toLin'
        (single 0 1 1 + single 1 2 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F))),
      Module.finrank F (LinearMap.ker (toLin'
        ((single 0 1 1 + single 1 2 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F) ^ 2)))) =
      (1, 2) := by
  rw [finrank_ker_single_01_12_23, sq_single_01_12_23, finrank_ker_single_02_13]

/-- Over a field, the `4 × 4` nilpotent Jordan representative `single 0 1 1 + single 1 2 1` of
partition `[3, 1]` has kernel-dimension pair `(2, 3)`. -/
theorem finrank_ker_toLin'_pair_single_zero_one_add_one_two_fin_four {F : Type*} [Field F] :
    (Module.finrank F (LinearMap.ker (toLin'
        (single 0 1 1 + single 1 2 1 : Matrix (Fin 4) (Fin 4) F))),
      Module.finrank F (LinearMap.ker (toLin'
        ((single 0 1 1 + single 1 2 1 : Matrix (Fin 4) (Fin 4) F) ^ 2)))) =
      (2, 3) := by
  rw [finrank_ker_single_01_12, sq_single_01_12, finrank_ker_single_02]

/-- Over a field, the `4 × 4` nilpotent Jordan representative `single 0 1 1 + single 2 3 1` of
partition `[2, 2]` has kernel-dimension pair `(2, 4)`. -/
theorem finrank_ker_toLin'_pair_single_zero_one_add_two_three_fin_four {F : Type*} [Field F] :
    (Module.finrank F (LinearMap.ker (toLin'
        (single 0 1 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F))),
      Module.finrank F (LinearMap.ker (toLin'
        ((single 0 1 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F) ^ 2)))) =
      (2, 4) := by
  rw [finrank_ker_single_01_23, sq_single_01_23, finrank_ker_zero_fin_four]

/-- Over a field, the `4 × 4` nilpotent Jordan representative `single 0 1 1` of partition
`[2, 1, 1]` has kernel-dimension pair `(3, 4)`. -/
theorem finrank_ker_toLin'_pair_single_zero_one_fin_four {F : Type*} [Field F] :
    (Module.finrank F (LinearMap.ker (toLin'
        (single 0 1 1 : Matrix (Fin 4) (Fin 4) F))),
      Module.finrank F (LinearMap.ker (toLin'
        ((single 0 1 1 : Matrix (Fin 4) (Fin 4) F) ^ 2)))) =
      (3, 4) := by
  rw [finrank_ker_single_01_fin_four, sq_single_01_fin_four, finrank_ker_zero_fin_four]

/-- Over a field, the `4 × 4` zero matrix of partition `[1, 1, 1, 1]` has kernel-dimension pair
`(4, 4)`. -/
theorem finrank_ker_toLin'_pair_zero_fin_four {F : Type*} [Field F] :
    (Module.finrank F (LinearMap.ker (toLin' (0 : Matrix (Fin 4) (Fin 4) F))),
      Module.finrank F (LinearMap.ker (toLin' ((0 : Matrix (Fin 4) (Fin 4) F) ^ 2)))) =
      (4, 4) := by
  rw [zero_pow two_ne_zero, finrank_ker_zero_fin_four]

/-- Helper turning equality of all power kernel dimensions of two `4 × 4` nilpotent matrices into
an explicit `GL (Fin 4) F` conjugator. -/
private lemma exists_conj_of_forall_finrank_ker_pow_eq {F : Type*} [Field F]
    {A B : Matrix (Fin 4) (Fin 4) F} (hA : A ^ 4 = 0) (hB : B ^ 4 = 0)
    (hker : ∀ k : ℕ, Module.finrank F (LinearMap.ker (toLin' A ^ k)) =
      Module.finrank F (LinearMap.ker (toLin' B ^ k))) :
    ∃ X : GL (Fin 4) F,
      ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * A *
        (X : Matrix (Fin 4) (Fin 4) F) = B := by
  have hf : IsNilpotent (toLin' A) := ⟨4, by rw [← toLin'_pow_eq, hA, map_zero]⟩
  have hg : IsNilpotent (toLin' B) := ⟨4, by rw [← toLin'_pow_eq, hB, map_zero]⟩
  have he := (Module.End.exists_linearEquiv_conj_eq_iff hf hg).mpr hker
  rw [← mem_orbit_conjAct_iff_exists_linearEquiv_conj, MulAction.mem_orbit_iff] at he
  obtain ⟨g, hgA⟩ := he
  refine ⟨(ConjAct.ofConjAct g)⁻¹, ?_⟩
  simpa [ConjAct.units_smul_def] using hgA

private lemma nat_quad_sum_eq_four {a₀ a₁ a₂ a₃ : ℕ}
    (h1 : a₁ ≤ a₀) (h2 : a₂ ≤ a₁) (h3 : a₃ ≤ a₂) (hsum : a₀ + a₁ + a₂ + a₃ = 4) :
    (a₀ = 1 ∧ a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 1) ∨
      (a₀ = 2 ∧ a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 0) ∨
      (a₀ = 2 ∧ a₁ = 2 ∧ a₂ = 0 ∧ a₃ = 0) ∨
      (a₀ = 3 ∧ a₁ = 1 ∧ a₂ = 0 ∧ a₃ = 0) ∨
      (a₀ = 4 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) := by
  omega

/-- Over any field, every `4 × 4` matrix satisfying `A ^ 4 = 0` is conjugate under `GL (Fin 4) F`
to one of the five canonical superdiagonal Jordan matrices corresponding to the partitions `[4]`,
`[3, 1]`, `[2, 2]`, `[2, 1, 1]`, and `[1, 1, 1, 1]`. -/
theorem exists_conj_fin_four_of_pow_four_eq_zero {F : Type*} [Field F]
    (A : Matrix (Fin 4) (Fin 4) F) (hA : A ^ 4 = 0) :
    ∃ X : GL (Fin 4) F,
      let A' := ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * A *
        (X : Matrix (Fin 4) (Fin 4) F);
      A' = single 0 1 1 + single 1 2 1 + single 2 3 1 ∨
        A' = single 0 1 1 + single 1 2 1 ∨
        A' = single 0 1 1 + single 2 3 1 ∨
        A' = single 0 1 1 ∨
        A' = 0 := by
  have hf4 : toLin' A ^ 4 = 0 := by
    rw [← toLin'_pow_eq, hA, map_zero]
  obtain ⟨ι, _, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis (f := toLin' A) ⟨4, hf4⟩
  classical
  let a₀ : ℕ := #{i : ι | 0 < c.len i}
  let a₁ : ℕ := #{i : ι | 1 < c.len i}
  let a₂ : ℕ := #{i : ι | 2 < c.len i}
  let a₃ : ℕ := #{i : ι | 3 < c.len i}
  have ha₁₀ : a₁ ≤ a₀ := Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have ha₂₁ : a₂ ≤ a₁ := Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have ha₃₂ : a₃ ≤ a₂ := Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have hd0 : Module.finrank F (LinearMap.ker (toLin' A ^ 0)) = 0 := by
    rw [c.finrank_ker_pow 0]; simp
  have hd1 : Module.finrank F (LinearMap.ker (toLin' A ^ 1)) = a₀ := by
    rw [c.finrank_ker_pow_succ 0, hd0, zero_add]
  have hd2 : Module.finrank F (LinearMap.ker (toLin' A ^ 2)) = a₀ + a₁ := by
    rw [c.finrank_ker_pow_succ 1, hd1]
  have hd3 : Module.finrank F (LinearMap.ker (toLin' A ^ 3)) = a₀ + a₁ + a₂ := by
    rw [c.finrank_ker_pow_succ 2, hd2]
  have hd4 : Module.finrank F (LinearMap.ker (toLin' A ^ 4)) = a₀ + a₁ + a₂ + a₃ := by
    rw [c.finrank_ker_pow_succ 3, hd3]
  have hdge4 : ∀ k ≥ 4, Module.finrank F (LinearMap.ker (toLin' A ^ k)) = 4 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hf4, zero_mul, ← map_zero toLin', finrank_ker_zero_fin_four]
  have hsum : a₀ + a₁ + a₂ + a₃ = 4 := by
    linarith [hd4, hdge4 4 le_rfl]
  rcases nat_quad_sum_eq_four ha₁₀ ha₂₁ ha₃₂ hsum with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3⟩
  · obtain ⟨X, hX⟩ := exists_conj_of_forall_finrank_ker_pow_eq hA pow_four_single_01_12_23
      fun k ↦ by
        rcases k with _ | _ | _ | _ | k
        · rw [hd0, ← toLin'_pow_eq, pow_zero, finrank_ker_one_fin_four]
        · rw [hd1, h0, ← toLin'_pow_eq, pow_one, finrank_ker_single_01_12_23]
        · rw [hd2, h0, h1, ← toLin'_pow_eq, sq_single_01_12_23, finrank_ker_single_02_13]
        · rw [hd3, h0, h1, h2, ← toLin'_pow_eq, cube_single_01_12_23, finrank_ker_single_03]
        · rw [hdge4 (k + 4) (by omega), ← toLin'_pow_eq, show k + 4 = 4 + k by omega, pow_add,
            pow_four_single_01_12_23, zero_mul, finrank_ker_zero_fin_four]
    exact ⟨X, Or.inl hX⟩
  · have hB4 : (single 0 1 1 + single 1 2 1 : Matrix (Fin 4) (Fin 4) F) ^ 4 = 0 := by
      rw [pow_succ, cube_single_01_12, zero_mul]
    obtain ⟨X, hX⟩ := exists_conj_of_forall_finrank_ker_pow_eq hA hB4 fun k ↦ by
      rcases k with _ | _ | _ | k
      · rw [hd0, ← toLin'_pow_eq, pow_zero, finrank_ker_one_fin_four]
      · rw [hd1, h0, ← toLin'_pow_eq, pow_one, finrank_ker_single_01_12]
      · rw [hd2, h0, h1, ← toLin'_pow_eq, sq_single_01_12, finrank_ker_single_02]
      · have hk3 : Module.finrank F (LinearMap.ker (toLin' A ^ (k + 3))) = 4 := by
          rcases k with _ | k
          · rw [hd3, h0, h1, h2]
          · exact hdge4 (k + 4) (by omega)
        rw [hk3, ← toLin'_pow_eq, show k + 3 = 3 + k by omega, pow_add, cube_single_01_12, zero_mul,
          finrank_ker_zero_fin_four]
    exact ⟨X, Or.inr (Or.inl hX)⟩
  · have hB4 : (single 0 1 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F) ^ 4 = 0 := by
      change (single 0 1 1 + single 2 3 1 : Matrix (Fin 4) (Fin 4) F) ^ (2 + 2) = 0
      rw [pow_add, sq_single_01_23, zero_mul]
    obtain ⟨X, hX⟩ := exists_conj_of_forall_finrank_ker_pow_eq hA hB4 fun k ↦ by
      rcases k with _ | _ | k
      · rw [hd0, ← toLin'_pow_eq, pow_zero, finrank_ker_one_fin_four]
      · rw [hd1, h0, ← toLin'_pow_eq, pow_one, finrank_ker_single_01_23]
      · have hk2 : Module.finrank F (LinearMap.ker (toLin' A ^ (k + 2))) = 4 := by
          rcases k with _ | _ | k
          · rw [hd2, h0, h1]
          · rw [hd3, h0, h1, h2]
          · exact hdge4 (k + 4) (by omega)
        rw [hk2, ← toLin'_pow_eq, show k + 2 = 2 + k by omega, pow_add, sq_single_01_23, zero_mul,
          finrank_ker_zero_fin_four]
    exact ⟨X, Or.inr (Or.inr (Or.inl hX))⟩
  · have hB4 : (single 0 1 1 : Matrix (Fin 4) (Fin 4) F) ^ 4 = 0 := by
      change (single 0 1 1 : Matrix (Fin 4) (Fin 4) F) ^ (2 + 2) = 0
      rw [pow_add, sq_single_01_fin_four, zero_mul]
    obtain ⟨X, hX⟩ := exists_conj_of_forall_finrank_ker_pow_eq hA hB4 fun k ↦ by
      rcases k with _ | _ | k
      · rw [hd0, ← toLin'_pow_eq, pow_zero, finrank_ker_one_fin_four]
      · rw [hd1, h0, ← toLin'_pow_eq, pow_one, finrank_ker_single_01_fin_four]
      · have hk2 : Module.finrank F (LinearMap.ker (toLin' A ^ (k + 2))) = 4 := by
          rcases k with _ | _ | k
          · rw [hd2, h0, h1]
          · rw [hd3, h0, h1, h2]
          · exact hdge4 (k + 4) (by omega)
        rw [hk2, ← toLin'_pow_eq, show k + 2 = 2 + k by omega, pow_add, sq_single_01_fin_four,
          zero_mul, finrank_ker_zero_fin_four]
    exact ⟨X, Or.inr (Or.inr (Or.inr (Or.inl hX)))⟩
  · have hB4 : (0 : Matrix (Fin 4) (Fin 4) F) ^ 4 = 0 := by simp
    obtain ⟨X, hX⟩ := exists_conj_of_forall_finrank_ker_pow_eq hA hB4 fun k ↦ by
      rcases k with _ | k
      · rw [hd0, ← toLin'_pow_eq, pow_zero, finrank_ker_one_fin_four]
      · have hk1 : Module.finrank F (LinearMap.ker (toLin' A ^ (k + 1))) = 4 := by
          rcases k with _ | _ | _ | k
          · rw [hd1, h0]
          · rw [hd2, h0, h1]
          · rw [hd3, h0, h1, h2]
          · exact hdge4 (k + 4) (by omega)
        rw [hk1, ← toLin'_pow_eq, zero_pow (Nat.succ_ne_zero k), finrank_ker_zero_fin_four]
    exact ⟨X, Or.inr (Or.inr (Or.inr (Or.inr hX)))⟩

end Papers.arxiv_2303_15862
