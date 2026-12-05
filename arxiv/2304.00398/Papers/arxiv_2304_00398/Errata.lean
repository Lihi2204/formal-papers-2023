module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Mouloua, Mustapha Najmeddine,
   Maria Isabel Garcia-Planas, Hassan Ouazzou, "Monomial codes under linear algebra point of
   view", arXiv:2304.00398 (v1), https://arxiv.org/abs/2304.00398. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2304_00398.CycleBlocks
public import Papers.arxiv_2304_00398.GeneralizedMonomial
public import Papers.arxiv_2304_00398.OrbitDecomposition

/-!
# Formalization Notes Counterexamples and Verified Repairs

Provides compiling counterexamples on canonical finite-field carriers satisfying all standing
paper assumptions (`gcd(q, n) = 1`, nonzero weights `a_i ≠ 0`) for the four discrepancies in
`Manuscript.tex` (`arXiv:2304.00398v1`):

1. **Proposition 1 item 3 (`Manuscript.tex:188-196`)**: the printed similarity matrix `S` mixes
   1-based entries (`a_1`, `a_1 a_2`) with 0-based products (`∏_{i=0}^{n-2} a_i`). Both
   `erratum1_prop1_n3` (`n = 3`, `F = ZMod 5`) and `erratum1_prop1_n4` (`n = 4`, `F = ZMod 5`)
   refute `A * S = S * A_a` and `S⁻¹ * A * S = A_a`, while `similarityDiagMatrix` and
   `similarityShiftMatrix` (`MonomialMatrices.lean`) verify the repaired similarity.
2. **Section 2 Example 1 (`Manuscript.tex:454-476`)**: the text states `a = (1, 1, 1, 3)` whereas
   the displayed matrix is `example1Matrix = simpleMonomialMatrix ![3, 4, 3, 1]` over `ZMod 5`,
   and the claimed basis vectors `(1, 3, 2, 1)` and `(0, 4, 1, 1)` do not belong to
   `ker(A^2 + 3A + 2I)`. Refuted in `erratum2_example1`; repaired in `example1_code_eq`
   (`MonomialCodes.lean`).
3. **Section 4 Proposition `\label{PP.1}` item 2 (`Manuscript.tex:611, 622-623`)**: the identity
   `m_σ(x) = x^{lcm(n_1, ..., n_r)} - 1` fails for `σ = (0 1)(2 3 4) ∈ S_5` over `ZMod 7`
   (`(permMinpoly (ZMod 7) σ).natDegree ≤ 4 < 6`, verified in `erratum3_permMinpoly`). Repaired
   in `permMinpoly_dvd_iff` and `permMinpoly_eq_lcm` (`OrbitDecomposition.lean`).
4. **Section 4 Theorem `\label{TT.2}` (`Manuscript.tex:628-637`)**: the cycle-block decomposition
   `C = ⨁ C_i` and kernel direct sum `F^n = ⨁ ker(m_i(σ))` fail without pairwise coprimality of
   cycle-block characteristic polynomials (`erratum4_decomposition`, `erratum4_perm_kernels`).
   Repaired in `monomialCodeFor_biSup_orbitSubspace_eq` (`OrbitDecomposition.lean`).

## Main declarations

* `Papers.arxiv_2304_00398.erratum1_prop1_n3`,
  `Papers.arxiv_2304_00398.erratum1_prop1_n4`.
* `Papers.arxiv_2304_00398.erratum2_example1`.
* `Papers.arxiv_2304_00398.erratum3_permMinpoly`.
* `Papers.arxiv_2304_00398.erratum4_decomposition`,
  `Papers.arxiv_2304_00398.erratum4_perm_kernels`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2304.00398v1`),
  L188-196, L454-476, L611 & L622-623, L628-637.
-/

public section

open Matrix Polynomial Finset

namespace Papers.arxiv_2304_00398

/-! ### Erratum 1: Proposition 1 item 3 printed similarity matrix -/

section Erratum1

/-- Nonzero weight vector `(2, 3, 4)` over `ZMod 5` for the `n = 3` companion-similarity
counterexample. -/
def err1Vec3 : Fin 3 → ZMod 5 := ![2, 3, 4]

/-- Mixed-index `3 × 3` matrix candidate `S` evaluated at `err1Vec3` over `ZMod 5`. -/
def err1PrintedS3 : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  Matrix.of ![![0, 0, 4], ![3, 0, 0], ![0, 1, 0]]

/-- Nonzero weight vector `(2, 3, 4, 2)` over `ZMod 5` for the `n = 4` companion-similarity
counterexample. -/
def err1Vec4 : Fin 4 → ZMod 5 := ![2, 3, 4, 2]

/-- Mixed-index `4 × 4` matrix candidate `S` evaluated at `err1Vec4` over `ZMod 5`. -/
def err1PrintedS4 : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  Matrix.of ![![0, 0, 0, 3], ![3, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 4, 0]]

private lemma err1_ha3 : ∀ i : Fin 3, err1Vec3 i ≠ 0 := by
  intro i; fin_cases i <;> decide

private lemma err1_prod3 : (∏ i : Fin 3, err1Vec3 i) = 4 := by decide

private lemma err1_ha4 : ∀ i : Fin 4, err1Vec4 i ≠ 0 := by
  intro i; fin_cases i <;> decide

private lemma err1_prod4 : (∏ i : Fin 4, err1Vec4 i) = 3 := by decide

private lemma err1_mul3_ne :
    simpleMonomialMatrix err1Vec3 * err1PrintedS3 ≠
      err1PrintedS3 * simpleMonomialMatrix ![1, 1, 4] := by
  intro h
  have h12 := congrFun (congrFun h 1) 2
  have hc : ∀ j : Fin 3, TauCeti.cyclicShiftPerm 3 j =
      ⟨(j.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ :=
    fun j ↦ Fin.ext (TauCeti.cyclicShiftPerm_apply_val j)
  dsimp only [err1Vec3, err1PrintedS3] at h12
  simp only [Matrix.mul_apply, Fin.sum_univ_three, simpleMonomialMatrix_apply, hc,
    Matrix.of_apply] at h12
  revert h12
  decide

private lemma err1_mul4_ne :
    simpleMonomialMatrix err1Vec4 * err1PrintedS4 ≠
      err1PrintedS4 * simpleMonomialMatrix ![1, 1, 1, 3] := by
  intro h
  have h13 := congrFun (congrFun h 1) 3
  have hc : ∀ j : Fin 4, TauCeti.cyclicShiftPerm 4 j =
      ⟨(j.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ :=
    fun j ↦ Fin.ext (TauCeti.cyclicShiftPerm_apply_val j)
  dsimp only [err1Vec4, err1PrintedS4] at h13
  simp only [Matrix.mul_apply, Fin.sum_univ_four, simpleMonomialMatrix_apply, hc,
    Matrix.of_apply] at h13
  revert h13
  decide

private lemma err1_3_ne_zero : ((3 : ℕ) : ZMod 5) ≠ 0 := by decide

private lemma err1_4_ne_zero : ((4 : ℕ) : ZMod 5) ≠ 0 := by decide

private lemma comp3_eq :
    companionSimpleMonomial 3 (∏ i : Fin 3, err1Vec3 i) =
      simpleMonomialMatrix ![1, 1, (4 : ZMod 5)] := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [err1_prod3, companionSimpleMonomial_eq_simpleMonomialMatrix]
  congr 1
  ext i
  fin_cases i <;> decide

private lemma comp4_eq :
    companionSimpleMonomial 4 (∏ i : Fin 4, err1Vec4 i) =
      simpleMonomialMatrix ![1, 1, 1, (3 : ZMod 5)] := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [err1_prod4, companionSimpleMonomial_eq_simpleMonomialMatrix]
  congr 1
  ext i
  fin_cases i <;> decide

private lemma err1_det3_ne : err1PrintedS3.det ≠ 0 := by
  rw [Matrix.det_fin_three]
  dsimp only [err1PrintedS3]
  decide

/-- Counterexample (`n = 3`, `F = ZMod 5`, `gcd(5, 3) = 1`) showing the mixed-index matrix
`err1PrintedS3` fails both `(A_err * S) ≠ (S * A_a)` and `S⁻¹ * A_err * S ≠ A_a`, whereas
`similarityShiftMatrix` intertwines `simpleMonomialMatrix err1Vec3` with
`companionSimpleMonomial 3 (∏ i, err1Vec3 i)`. -/
theorem erratum1_prop1_n3 :
    ((3 : ℕ) : ZMod 5) ≠ 0 ∧
      (∀ i : Fin 3, err1Vec3 i ≠ 0) ∧
      simpleMonomialMatrix err1Vec3 * err1PrintedS3 ≠
        err1PrintedS3 * companionSimpleMonomial 3 (∏ i : Fin 3, err1Vec3 i) ∧
      err1PrintedS3⁻¹ * simpleMonomialMatrix err1Vec3 * err1PrintedS3 ≠
        companionSimpleMonomial 3 (∏ i : Fin 3, err1Vec3 i) ∧
      simpleMonomialMatrix err1Vec3 * similarityShiftMatrix err1Vec3 =
        similarityShiftMatrix err1Vec3 * companionSimpleMonomial 3 (∏ i : Fin 3, err1Vec3 i) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul : simpleMonomialMatrix err1Vec3 * err1PrintedS3 ≠
      err1PrintedS3 * companionSimpleMonomial 3 (∏ i : Fin 3, err1Vec3 i) := by
    rw [comp3_eq]
    exact err1_mul3_ne
  have hconj : err1PrintedS3⁻¹ * simpleMonomialMatrix err1Vec3 * err1PrintedS3 ≠
      companionSimpleMonomial 3 (∏ i : Fin 3, err1Vec3 i) := by
    intro h
    apply hmul
    have hdet : IsUnit err1PrintedS3.det := isUnit_iff_ne_zero.mpr err1_det3_ne
    have hinv := (Matrix.isUnit_iff_isUnit_det err1PrintedS3).mpr hdet
    let _ : Invertible err1PrintedS3 := hinv.invertible
    calc
      simpleMonomialMatrix err1Vec3 * err1PrintedS3
          = (err1PrintedS3 * err1PrintedS3⁻¹) * simpleMonomialMatrix err1Vec3 * err1PrintedS3 := by
            rw [Matrix.mul_inv_of_invertible, Matrix.one_mul]
      _ = err1PrintedS3 * (err1PrintedS3⁻¹ * simpleMonomialMatrix err1Vec3 * err1PrintedS3) := by
            simp only [Matrix.mul_assoc]
      _ = err1PrintedS3 * companionSimpleMonomial 3 (∏ i : Fin 3, err1Vec3 i) := by rw [h]
  exact ⟨err1_3_ne_zero, err1_ha3, hmul, hconj,
    simpleMonomialMatrix_mul_similarityShiftMatrix err1Vec3⟩

/-- Counterexample (`n = 4`, `F = ZMod 5`, `gcd(5, 4) = 1`) showing the mixed-index `4 × 4`
matrix `err1PrintedS4` (with entries `a_1`, `a_1 a_2`, `∏_{i=0}^{n-2} a_i`, `∏_{i=0}^{n-1} a_i`)
fails to intertwine `simpleMonomialMatrix err1Vec4` with
`companionSimpleMonomial 4 (∏ i, err1Vec4 i)`, while `similarityShiftMatrix err1Vec4` succeeds. -/
theorem erratum1_prop1_n4 :
    ((4 : ℕ) : ZMod 5) ≠ 0 ∧
      (∀ i : Fin 4, err1Vec4 i ≠ 0) ∧
      simpleMonomialMatrix err1Vec4 * err1PrintedS4 ≠
        err1PrintedS4 * companionSimpleMonomial 4 (∏ i : Fin 4, err1Vec4 i) ∧
      simpleMonomialMatrix err1Vec4 * similarityShiftMatrix err1Vec4 =
        similarityShiftMatrix err1Vec4 * companionSimpleMonomial 4 (∏ i : Fin 4, err1Vec4 i) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul : simpleMonomialMatrix err1Vec4 * err1PrintedS4 ≠
      err1PrintedS4 * companionSimpleMonomial 4 (∏ i : Fin 4, err1Vec4 i) := by
    rw [comp4_eq]
    exact err1_mul4_ne
  exact ⟨err1_4_ne_zero, err1_ha4, hmul, simpleMonomialMatrix_mul_similarityShiftMatrix err1Vec4⟩

end Erratum1

/-! ### Erratum 2: Section 2 Example 1 weights and claimed basis -/

section Erratum2

private lemma err2_mat_ne : simpleMonomialMatrix ![1, 1, 1, (3 : ZMod 5)] ≠ example1Matrix := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  have hc : TauCeti.cyclicShiftPerm 4 (0 : Fin 4) = 1 :=
    Fin.ext (by rw [TauCeti.cyclicShiftPerm_apply_val]; rfl)
  rw [example1Matrix_def, simpleMonomialMatrix_apply, simpleMonomialMatrix_apply, hc] at h10
  revert h10
  decide

private lemma err2_prod : (∏ i : Fin 4, (![1, 1, 1, 3] : Fin 4 → ZMod 5) i) = 3 := by decide

private lemma err2_ha : ∀ i : Fin 4, (![1, 1, 1, 3] : Fin 4 → ZMod 5) i ≠ 0 := by
  intro i; fin_cases i <;> decide

private lemma err2_3_ne_1 : (3 : ZMod 5) ≠ 1 := by decide

private lemma err2_v1_fail :
    (example1Matrix ^ 2 + 3 • example1Matrix + 2 • (1 : Matrix (Fin 4) (Fin 4) (ZMod 5))) *ᵥ
        ![1, 3, 2, 1] ≠ 0 := by
  intro h
  have hsymm : ∀ j : Fin 4, (TauCeti.cyclicShiftPerm 4).symm j =
      ⟨(j.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ :=
    fun j ↦ Fin.ext (TauCeti.cyclicShiftPerm_symm_apply_val j)
  have h0 := congrFun h 0
  rw [Matrix.add_mulVec, Matrix.add_mulVec, pow_two, ← Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, example1Matrix_def] at h0
  simp only [Pi.add_apply, Pi.smul_apply, simpleMonomialMatrix_mulVec, hsymm,
    Pi.zero_apply] at h0
  revert h0
  decide

private lemma err2_v2_fail :
    (example1Matrix ^ 2 + 3 • example1Matrix + 2 • (1 : Matrix (Fin 4) (Fin 4) (ZMod 5))) *ᵥ
        ![0, 4, 1, 1] ≠ 0 := by
  intro h
  have hsymm : ∀ j : Fin 4, (TauCeti.cyclicShiftPerm 4).symm j =
      ⟨(j.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ :=
    fun j ↦ Fin.ext (TauCeti.cyclicShiftPerm_symm_apply_val j)
  have h0 := congrFun h 0
  rw [Matrix.add_mulVec, Matrix.add_mulVec, pow_two, ← Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, example1Matrix_def] at h0
  simp only [Pi.add_apply, Pi.smul_apply, simpleMonomialMatrix_mulVec, hsymm,
    Pi.zero_apply] at h0
  revert h0
  decide

/-- Counterexample over `ZMod 5` verifying the discrepancy between weight vector
`![1, 1, 1, 3]` and `example1Matrix`:
1. `simpleMonomialMatrix ![1, 1, 1, 3]` neither equals `example1Matrix` nor has characteristic
   polynomial `X^4 - 1`;
2. neither `![1, 3, 2, 1]` nor `![0, 4, 1, 1]` belongs to `ker(A^2 + 3A + 2I)`. -/
theorem erratum2_example1 :
    simpleMonomialMatrix ![1, 1, 1, (3 : ZMod 5)] ≠ example1Matrix ∧
      (simpleMonomialMatrix ![1, 1, 1, (3 : ZMod 5)]).charpoly ≠ (X : (ZMod 5)[X]) ^ 4 - 1 ∧
      ![1, 3, 2, 1] ∉
        LinearMap.ker (aeval (Matrix.toLin' example1Matrix) (X ^ 2 + 3 * X + 2 : (ZMod 5)[X])) ∧
      ![0, 4, 1, 1] ∉
        LinearMap.ker (aeval (Matrix.toLin' example1Matrix) (X ^ 2 + 3 * X + 2 : (ZMod 5)[X])) ∧
      Submodule.span (ZMod 5) {![1, 3, 2, 1], ![0, 4, 1, 1]} ≠
        LinearMap.ker (aeval (Matrix.toLin' example1Matrix) (X ^ 2 + 3 * X + 2 : (ZMod 5)[X])) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar_ne :
      (simpleMonomialMatrix ![1, 1, 1, (3 : ZMod 5)]).charpoly ≠ (X : (ZMod 5)[X]) ^ 4 - 1 := by
    rw [charpoly_simpleMonomialMatrix (![1, 1, 1, 3] : Fin 4 → ZMod 5) err2_ha, err2_prod]
    intro h
    have h0 := congrArg (fun p : (ZMod 5)[X] ↦ p.eval 0) h
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_one] at h0
    exact err2_3_ne_1 (neg_inj.mp (by simpa using h0))
  have haeval_eq :
      aeval (Matrix.toLin' example1Matrix) (X ^ 2 + 3 * X + 2 : (ZMod 5)[X]) =
        Matrix.toLin' (example1Matrix ^ 2 + 3 • example1Matrix + 2 • 1) := by
    have h2 : (2 : (ZMod 5)[X]) = Polynomial.C (2 : ZMod 5) := (Polynomial.C_ofNat 2).symm
    have h3 : (3 : (ZMod 5)[X]) = Polynomial.C (3 : ZMod 5) := (Polynomial.C_ofNat 3).symm
    have h1 : (1 : Module.End (ZMod 5) (Fin 4 → ZMod 5)) = Matrix.toLin' 1 :=
      Matrix.toLin'_one.symm
    rw [map_add, map_add, map_pow, aeval_X, map_mul, h3, aeval_C, aeval_X, h2, aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, h1,
      ← Matrix.toLin'_pow, ← map_smul, ← map_smul, ← map_add, ← map_add,
      show (3 : ZMod 5) = ((3 : ℕ) : ZMod 5) from rfl,
      show (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) from rfl,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  have hv1 : ![1, 3, 2, 1] ∉
      LinearMap.ker (aeval (Matrix.toLin' example1Matrix) (X ^ 2 + 3 * X + 2 : (ZMod 5)[X])) := by
    rw [LinearMap.mem_ker, haeval_eq, Matrix.toLin'_apply]
    exact err2_v1_fail
  have hv2 : ![0, 4, 1, 1] ∉
      LinearMap.ker (aeval (Matrix.toLin' example1Matrix) (X ^ 2 + 3 * X + 2 : (ZMod 5)[X])) := by
    rw [LinearMap.mem_ker, haeval_eq, Matrix.toLin'_apply]
    exact err2_v2_fail
  have hspan_ne :
      Submodule.span (ZMod 5) {![1, 3, 2, 1], ![0, 4, 1, 1]} ≠
        LinearMap.ker (aeval (Matrix.toLin' example1Matrix) (X ^ 2 + 3 * X + 2 : (ZMod 5)[X])) := by
    intro heq
    apply hv1
    rw [← heq]
    exact Submodule.subset_span (Set.mem_insert _ _)
  exact ⟨err2_mat_ne, hchar_ne, hv1, hv2, hspan_ne⟩

end Erratum2

/-! ### Erratum 3: Proposition PP.1 item 2 minimal polynomial formula -/

section Erratum3

/-- The permutation `(0 1)(2 3 4) ∈ S_5` on `Fin 5` used in the permutation minimal-polynomial
and kernel-independence counterexamples. -/
def err3Perm : Equiv.Perm (Fin 5) :=
  ⟨![1, 0, 3, 4, 2], ![1, 0, 4, 2, 3], by decide, by decide⟩

private lemma err3_ann :
    permMat (ZMod 7) err3Perm ^ 4 + permMat (ZMod 7) err3Perm ^ 3 - permMat (ZMod 7) err3Perm - 1 =
      0 := by
  have hp3 : permMat (ZMod 7) err3Perm ^ 3 = permMat (ZMod 7) (err3Perm * err3Perm * err3Perm) := by
    rw [pow_succ, pow_succ, pow_one, ← permMat_mul, ← permMat_mul]
  have hp4 : permMat (ZMod 7) err3Perm ^ 4 =
      permMat (ZMod 7) (err3Perm * err3Perm * err3Perm * err3Perm) := by
    rw [pow_succ, hp3, ← permMat_mul]
  ext i j
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, hp4, hp3,
    permMat_apply, permMat_apply, permMat_apply, Matrix.one_apply]
  simp only [Equiv.Perm.mul_apply]
  dsimp only [err3Perm]
  fin_cases i <;> fin_cases j <;> decide

private lemma err3_pow_zero_mem (k : ℕ) :
    (err3Perm ^ k) (0 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases Finset.mem_insert.mp ih with h0 | h1
    · rw [h0]; decide
    · rw [Finset.mem_singleton.mp h1]; decide

private lemma err3_pow_two_mem (k : ℕ) :
    (err3Perm ^ k) (2 : Fin 5) ∈ ({2, 3, 4} : Finset (Fin 5)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases Finset.mem_insert.mp ih with h2 | h34
    · rw [h2]; decide
    · rcases Finset.mem_insert.mp h34 with h3 | h4
      · rw [h3]; decide
      · rw [Finset.mem_singleton.mp h4]; decide

private lemma err3_sameCycle_0_iff (x : Fin 5) :
    err3Perm.SameCycle 0 x ↔ x = 0 ∨ x = 1 := by
  match x with
  | 0 => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Equiv.Perm.SameCycle.rfl⟩
  | 1 => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨1, by decide⟩⟩
  | 2 =>
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h⟩
    obtain ⟨k, _, _, hk⟩ := h.exists_pow_eq''
    have hmem := err3_pow_zero_mem k
    rw [hk] at hmem
    simp at hmem
  | 3 =>
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h⟩
    obtain ⟨k, _, _, hk⟩ := h.exists_pow_eq''
    have hmem := err3_pow_zero_mem k
    rw [hk] at hmem
    simp at hmem
  | 4 =>
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h⟩
    obtain ⟨k, _, _, hk⟩ := h.exists_pow_eq''
    have hmem := err3_pow_zero_mem k
    rw [hk] at hmem
    simp at hmem

private lemma err3_sameCycle_2_iff (x : Fin 5) :
    err3Perm.SameCycle 2 x ↔ x = 2 ∨ x = 3 ∨ x = 4 := by
  match x with
  | 0 =>
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h | h <;> cases h⟩
    obtain ⟨k, _, _, hk⟩ := h.exists_pow_eq''
    have hmem := err3_pow_two_mem k
    rw [hk] at hmem
    simp at hmem
  | 1 =>
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h | h <;> cases h⟩
    obtain ⟨k, _, _, hk⟩ := h.exists_pow_eq''
    have hmem := err3_pow_two_mem k
    rw [hk] at hmem
    simp at hmem
  | 2 => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Equiv.Perm.SameCycle.rfl⟩
  | 3 => exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨1, by decide⟩⟩
  | 4 => exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨2, by decide⟩⟩

private lemma err3_lcm_len :
    (Finset.univ.lcm fun o : CycleOrbit err3Perm ↦ orbitLen err3Perm o) = 6 := by
  let o0 : CycleOrbit err3Perm := orbitOf err3Perm 0
  let o2 : CycleOrbit err3Perm := orbitOf err3Perm 2
  have hc0 : orbitLen err3Perm o0 = 2 := by
    have hset : orbitFinset err3Perm o0 = {0, 1} := by
      ext x
      rw [mem_orbitFinset_iff, orbitOf_eq_iff, Equiv.Perm.sameCycle_comm,
        err3_sameCycle_0_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [orbitLen_def, hset]
    decide
  have hc2 : orbitLen err3Perm o2 = 3 := by
    have hset : orbitFinset err3Perm o2 = {2, 3, 4} := by
      ext x
      rw [mem_orbitFinset_iff, orbitOf_eq_iff, Equiv.Perm.sameCycle_comm,
        err3_sameCycle_2_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rw [orbitLen_def, hset]
    decide
  have hcover : ∀ o : CycleOrbit err3Perm, o = o0 ∨ o = o2 := by
    intro o
    rw [← orbitOf_orbitRep err3Perm o]
    match orbitRep err3Perm o with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inl ((orbitOf_eq_iff err3Perm 1 0).mpr ⟨1, by decide⟩)
    | 2 => exact Or.inr rfl
    | 3 => exact Or.inr ((orbitOf_eq_iff err3Perm 3 2).mpr ⟨2, by decide⟩)
    | 4 => exact Or.inr ((orbitOf_eq_iff err3Perm 4 2).mpr ⟨1, by decide⟩)
  have huniv : (Finset.univ : Finset (CycleOrbit err3Perm)) = {o0, o2} := by
    ext o
    simpa [Finset.mem_insert, Finset.mem_singleton] using hcover o
  rw [huniv, Finset.lcm_insert, Finset.lcm_singleton, hc0, hc2]
  decide

private lemma err3_5_ne_zero : ((5 : ℕ) : ZMod 7) ≠ 0 := by decide

/-- Counterexample (`σ = (0 1)(2 3 4) ∈ S_5` over `ZMod 7`, `gcd(7, 5) = 1`) showing that
`(permMinpoly (ZMod 7) err3Perm).natDegree ≤ 4 < 6`, so
`permMinpoly (ZMod 7) err3Perm ≠ X ^ (lcm_o orbitLen σ o) - 1`, whereas the polynomial-LCM formula
`permMinpoly_eq_lcm` holds. -/
theorem erratum3_permMinpoly :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ((5 : ℕ) : ZMod 7) ≠ 0 ∧
      (Finset.univ.lcm fun o : CycleOrbit err3Perm ↦ orbitLen err3Perm o) = 6 ∧
      (permMinpoly (ZMod 7) err3Perm).natDegree ≤ 4 ∧
      permMinpoly (ZMod 7) err3Perm ≠
        (X : (ZMod 7)[X]) ^ (Finset.univ.lcm fun o : CycleOrbit err3Perm ↦ orbitLen err3Perm o) -
          1 ∧
      permMinpoly (ZMod 7) err3Perm =
        Finset.univ.lcm
          (fun o : CycleOrbit err3Perm ↦ (X : (ZMod 7)[X]) ^ orbitLen err3Perm o - 1) :=
  by
  intro _
  let q : (ZMod 7)[X] := X ^ 4 + X ^ 3 - X - 1
  have hq_ne : q ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 4) h0
    simp [q, coeff_X, coeff_one] at hcoeff
  have hq_deg : q.natDegree ≤ 4 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by omega
    have hk1 : (1 : ℕ) ≠ k := by omega
    have hk3 : k ≠ 3 := by omega
    have hk4 : k ≠ 4 := by omega
    simp [q, coeff_X_pow, coeff_X, coeff_one, hk0, hk1, hk3, hk4]
  have hq_ann : aeval (permMat (ZMod 7) err3Perm) q = 0 := by
    simp only [q, map_sub, map_add, map_pow, aeval_X, map_one]
    exact err3_ann
  have hdvd : permMinpoly (ZMod 7) err3Perm ∣ q := by
    rw [permMinpoly_def]
    exact minpoly.dvd _ _ hq_ann
  have hdeg_le : (permMinpoly (ZMod 7) err3Perm).natDegree ≤ 4 :=
    le_trans (Polynomial.natDegree_le_of_dvd hdvd hq_ne) hq_deg
  have hne : permMinpoly (ZMod 7) err3Perm ≠
      (X : (ZMod 7)[X]) ^ (Finset.univ.lcm fun o : CycleOrbit err3Perm ↦ orbitLen err3Perm o) -
        1 := by
    intro heq
    have hdeg6 := congrArg Polynomial.natDegree heq
    rw [err3_lcm_len, show (1 : (ZMod 7)[X]) = C 1 from (map_one Polynomial.C).symm,
      Polynomial.natDegree_X_pow_sub_C] at hdeg6
    omega
  exact ⟨err3_5_ne_zero, err3_lcm_len, hdeg_le, hne, permMinpoly_eq_lcm (ZMod 7) err3Perm⟩

end Erratum3

/-! ### Erratum 4: Theorem TT.2 cycle-block decomposition without coprimality -/

section Erratum4

/-- Disjoint two-3-cycle permutation `(0 1 2)(3 4 5)` on `Fin 6` used in the orbit-decomposition
counterexample. -/
def err4Perm : Equiv.Perm (Fin 6) :=
  ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩

/-- Diagonal-orbit vector `(1, 2, 1, 1, 2, 1)` over `ZMod 5` invariant under `example2Matrix`. -/
def err4DiagVec : Fin 6 → ZMod 5 := ![1, 2, 1, 1, 2, 1]

private lemma err4_mulVec : example2Matrix *ᵥ err4DiagVec = err4DiagVec := by
  ext i
  rw [example2Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  dsimp only [err4DiagVec]
  fin_cases i <;> decide

private lemma err4_6_ne_zero : ((6 : ℕ) : ZMod 5) ≠ 0 := by decide

private lemma err4_pow_zero_mem (k : ℕ) :
    (err4Perm ^ k) (0 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases Finset.mem_insert.mp ih with h0 | h12
    · rw [h0]; decide
    · rcases Finset.mem_insert.mp h12 with h1 | h2
      · rw [h1]; decide
      · rw [Finset.mem_singleton.mp h2]; decide

private lemma err4_not_sameCycle_0_3 : ¬err4Perm.SameCycle 0 3 := by
  intro h
  obtain ⟨k, _, _, hk⟩ := h.exists_pow_eq''
  have hmem := err4_pow_zero_mem k
  rw [hk] at hmem
  simp at hmem

/-- Counterexample (`n = 6`, `F = ZMod 5`, `gcd(5, 6) = 1`) showing that an unconditioned
cycle-block decomposition fails without pairwise coprimality of cycle-block characteristic
polynomials: `example2Matrix` has characteristic polynomial `(X^3 - 1)^2`, and
`C = span {![1, 2, 1, 1, 2, 1]}` is `example2Matrix`-invariant yet satisfies
`C ⊓ orbitSubspace err4Perm o = ⊥` for every orbit `o`, so
`⨆ o, (C ⊓ orbitSubspace err4Perm o) = ⊥ ≠ C`. -/
theorem erratum4_decomposition :
    ((6 : ℕ) : ZMod 5) ≠ 0 ∧
      IsMatrixMonomialCode example2Matrix (Submodule.span (ZMod 5) {err4DiagVec}) ∧
      (∀ o : CycleOrbit err4Perm,
        Submodule.span (ZMod 5) {err4DiagVec} ⊓ orbitSubspace err4Perm o = ⊥) ∧
      (⨆ o : CycleOrbit err4Perm,
        Submodule.span (ZMod 5) {err4DiagVec} ⊓ orbitSubspace err4Perm o) ≠
        Submodule.span (ZMod 5) {err4DiagVec} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let C : TauCeti.LinearCode (ZMod 5) (Fin 6) := Submodule.span (ZMod 5) {err4DiagVec}
  have hinv : C ∈ Module.End.invtSubmodule (Matrix.toLin' example2Matrix) := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro w hw
    rw [Submodule.mem_span_singleton] at hw ⊢
    obtain ⟨c, rfl⟩ := hw
    refine ⟨c, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_smul, err4_mulVec]
  have hmono : IsMonomialMatrix example2Matrix := example2_spec.1
  have horb : ∀ o : CycleOrbit err4Perm, o = orbitOf err4Perm 0 ∨ o = orbitOf err4Perm 3 := by
    intro o
    rw [← orbitOf_orbitRep err4Perm o]
    match orbitRep err4Perm o with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inl ((orbitOf_eq_iff err4Perm 1 0).mpr ⟨2, by decide⟩)
    | 2 => exact Or.inl ((orbitOf_eq_iff err4Perm 2 0).mpr ⟨1, by decide⟩)
    | 3 => exact Or.inr rfl
    | 4 => exact Or.inr ((orbitOf_eq_iff err4Perm 4 3).mpr ⟨2, by decide⟩)
    | 5 => exact Or.inr ((orbitOf_eq_iff err4Perm 5 3).mpr ⟨1, by decide⟩)
  have h0_nmem_3 : (3 : Fin 6) ∉ orbitFinset err4Perm (orbitOf err4Perm 0) := by
    rw [mem_orbitFinset_iff, orbitOf_eq_iff, Equiv.Perm.sameCycle_comm]
    exact err4_not_sameCycle_0_3
  have h3_nmem_0 : (0 : Fin 6) ∉ orbitFinset err4Perm (orbitOf err4Perm 3) := by
    rw [mem_orbitFinset_iff, orbitOf_eq_iff]
    exact err4_not_sameCycle_0_3
  have hinf : ∀ o : CycleOrbit err4Perm, C ⊓ orbitSubspace err4Perm o = ⊥ := by
    intro o
    rw [Submodule.eq_bot_iff]
    rintro w ⟨hwC, hwo⟩
    change w ∈ Submodule.span (ZMod 5) {err4DiagVec} at hwC
    rw [Submodule.mem_span_singleton] at hwC
    obtain ⟨c, rfl⟩ := hwC
    rcases horb o with rfl | rfl
    · have h3 := (mem_orbitSubspace_iff err4Perm _ _).mp hwo 3 h0_nmem_3
      have hc0 : c = 0 := by simpa [err4DiagVec] using h3
      simp [hc0]
    · have h0 := (mem_orbitSubspace_iff err4Perm _ _).mp hwo 0 h3_nmem_0
      have hc0 : c = 0 := by simpa [err4DiagVec] using h0
      simp [hc0]
  have hsup_ne : (⨆ o : CycleOrbit err4Perm, C ⊓ orbitSubspace err4Perm o) ≠ C := by
    have hbot : (⨆ o : CycleOrbit err4Perm, C ⊓ orbitSubspace err4Perm o) = ⊥ := by
      simp_rw [hinf]
      exact iSup_bot
    rw [hbot]
    intro heq
    have hv : err4DiagVec ∈ (⊥ : Submodule (ZMod 5) (Fin 6 → ZMod 5)) := by
      rw [heq]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_bot] at hv
    have hv0 : (1 : ZMod 5) = 0 := by simpa [err4DiagVec] using congrFun hv 0
    exact one_ne_zero hv0
  exact ⟨err4_6_ne_zero, isMatrixMonomialCode_iff.mpr ⟨hmono, hinv⟩, hinf, hsup_ne⟩

/-- Counterexample (`σ = (0 1)(2 3 4) ∈ S_5` over `ZMod 7`, `gcd(7, 5) = 1`) showing that the
cycle-order permutation kernels `ker((permMat (ZMod 7) σ)^{orbitLen σ o} - I)` need not be
independent: the all-ones vector belongs to every cycle-order kernel. -/
theorem erratum4_perm_kernels :
    ((5 : ℕ) : ZMod 7) ≠ 0 ∧
      orbitOf err3Perm 0 ≠ orbitOf err3Perm 2 ∧
      ¬iSupIndep (fun o : CycleOrbit err3Perm ↦
        LinearMap.ker (aeval (Matrix.toLin' (permMat (ZMod 7) err3Perm))
          ((X : (ZMod 7)[X]) ^ orbitLen err3Perm o - 1))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hne : orbitOf err3Perm 0 ≠ orbitOf err3Perm 2 := by
    rw [ne_eq, orbitOf_eq_iff, err3_sameCycle_0_iff]
    decide
  have hall_one : ∀ (m : ℕ),
      (aeval (Matrix.toLin' (permMat (ZMod 7) err3Perm)) ((X : (ZMod 7)[X]) ^ m - 1))
        (fun _ ↦ (1 : ZMod 7)) = 0 := by
    intro m
    rw [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, one_apply_eq_self]
    have hpow : ∀ k : ℕ, ((Matrix.toLin' (permMat (ZMod 7) err3Perm)) ^ k)
        (fun _ ↦ (1 : ZMod 7)) = fun _ ↦ (1 : ZMod 7) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, Matrix.toLin'_apply, permMat_mulVec]
    rw [hpow m, sub_self]
  have hnot_indep :
      ¬iSupIndep (fun o : CycleOrbit err3Perm ↦
        LinearMap.ker (aeval (Matrix.toLin' (permMat (ZMod 7) err3Perm))
          ((X : (ZMod 7)[X]) ^ orbitLen err3Perm o - 1))) := by
    intro hind
    rw [iSupIndep_def] at hind
    have h0 := hind (orbitOf err3Perm 0)
    have hmem0 : (fun _ : Fin 5 ↦ (1 : ZMod 7)) ∈
        LinearMap.ker (aeval (Matrix.toLin' (permMat (ZMod 7) err3Perm))
          ((X : (ZMod 7)[X]) ^ orbitLen err3Perm (orbitOf err3Perm 0) - 1)) := by
      rw [LinearMap.mem_ker]
      exact hall_one _
    have hmem2 : (fun _ : Fin 5 ↦ (1 : ZMod 7)) ∈
        ⨆ (j : CycleOrbit err3Perm) (_ : j ≠ orbitOf err3Perm 0),
          LinearMap.ker (aeval (Matrix.toLin' (permMat (ZMod 7) err3Perm))
            ((X : (ZMod 7)[X]) ^ orbitLen err3Perm j - 1)) := by
      refine Submodule.mem_iSup_of_mem (orbitOf err3Perm 2) ?_
      refine Submodule.mem_iSup_of_mem hne.symm ?_
      rw [LinearMap.mem_ker]
      exact hall_one _
    have hbot := h0.le_bot ⟨hmem0, hmem2⟩
    rw [Submodule.mem_bot] at hbot
    have h0_eq : (1 : ZMod 7) = 0 := congrFun hbot 0
    exact one_ne_zero h0_eq
  exact ⟨err3_5_ne_zero, hne, hnot_indep⟩

end Erratum4

end Papers.arxiv_2304_00398
