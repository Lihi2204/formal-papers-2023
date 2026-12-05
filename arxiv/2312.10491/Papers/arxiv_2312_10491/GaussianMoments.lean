module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Evers, Markus Kontny, "A
   Generalized Representation of Fa\'a di Bruno's Formula Using Multivariate Bell Polynomials",
   arXiv:2312.10491, https://arxiv.org/abs/2312.10491. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_10491.MultivariateFaaDiBruno
public import Papers.arxiv_2312_10491.GaussianMGF

/-!
# Symmetrized Multivariate Normal Moments via Faà di Bruno and Bell Polynomials

This module formalizes the remaining results of Section 6 of Evers and Kontny
(`arXiv:2312.10491v1`) under standard Lean axioms by combining the generalized multivariate Faà di
Bruno formula (`MultivariateFaaDiBruno.lean`) with the Gaussian MGF factorization and
Bell-polynomial reduction (`GaussianMGF.lean`).

## Main declarations

* `totalDifferential_mvMgfVec_zero`: specialization of `faaDiBruno_multivariate` to
  `mvMgfVec (multivariateGaussian μ S) = expVec ∘ gaussianQuadArg μ S` at `0`.
* `mvMomentRow_multivariateGaussian_eq_unsymm_mul_symmetrizer` and
  `mvMomentRow_multivariateGaussian_eq_sum_half`: Holmquist's symmetrized higher-order moment
  formula `m_n = (\sum_{j = 0}^{\lfloor n / 2 \rfloor} \dots) S_{d, n}` for
  `ProbabilityTheory.multivariateGaussian μ S`.
* `unsymmGaussianMomentRow_mul_colKroneckerPow_eq`: agreement of unsymmetrized and symmetrized
  Gaussian moment rows when contracted against `colKroneckerPow n (vecToCol t)`.
* `mvMomentRow_zero_mean_even_multivariateGaussian`, `unsymmGaussianMomentRow_zero_mean_odd`, and
  `mvMomentRow_zero_mean_odd_multivariateGaussian`: centered even and odd Gaussian moments.
* `unsymmGaussianMomentRow_two_four_eq`, `colKroneckerPow_two_four_eq`,
  `mvMomentRow_two_four_eq`, `fourth_mixed_moment_multivariateGaussian_two`, and
  `unsymmGaussianMomentRow_ne_mvMomentRow_stdGaussian_two`: bivariate (`d = 2`) centered
  fourth-order moment vectors (`16` entries), the exact fourth mixed moment
  `∫ x, (x 0)^2 * (x 1)^2 ∂(multivariateGaussian 0 S) = 2 * (S 0 1)^2 + S 0 0 * S 1 1`, and
  non-equality of unsymmetrized and symmetrized fourth-moment rows for `N(0, I_2)`.
* `hasSum_Ici_one_mvMgf_multivariateGaussian` and `tsum_Ici_one_mvMgf_zero_ne_mvMgf_zero`:
  evaluation of the `k ≥ 1` tail of the Gaussian MGF series.

## Source correspondence

* Section 6, Holmquist's symmetrized multivariate normal moment formula and symmetrized Faà di
  Bruno representation (lines 921--925 & 945--953):
  `totalDifferential_mvMgfVec_zero`,
  `mvMomentRow_multivariateGaussian_eq_unsymm_mul_symmetrizer`,
  `unsymmGaussianMomentRow_mul_colKroneckerPow_eq`,
  `mvMomentRow_multivariateGaussian_eq_sum_half`,
  `mvMomentRow_zero_mean_even_multivariateGaussian`,
  `mvMomentRow_zero_mean_odd_multivariateGaussian`.
* Section 6, bivariate (`d = 2`) centered fourth-moment vectors and mixed scalar moment
  `E[X_1^2 X_2^2]` (lines 927--948): `unsymmGaussianMomentRow_two_four_eq`,
  `colKroneckerPow_two_four_eq`, `mvMomentRow_two_four_eq`,
  `fourth_mixed_moment_multivariateGaussian_two`,
  `unsymmGaussianMomentRow_ne_mvMomentRow_stdGaussian_two`.

## Formalization Notes

* Line 933 restates the MGF power series starting at `k = 1` instead of `k = 0` (line 848),
  dropping the constant term `1`; witnessed at `t = 0` by
  `tsum_Ici_one_mvMgf_zero_ne_mvMgf_zero` and `hasSum_Ici_one_mvMgf_multivariateGaussian` (see
  `README.md#formalization-notes`).
-/

@[expose] public section
namespace Papers.arxiv_2312_10491
open MeasureTheory ProbabilityTheory
open scoped ContDiff InnerProductSpace Matrix MeasureTheory ProbabilityTheory Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Symmetrized Gaussian Moment Formulas via Multivariate Faà di Bruno -/

private lemma isSymm_of_posSemidef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    S.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simpa using congrFun (congrFun hS.isHermitian.eq i) j

private lemma gaussianQuadArg_zero {d : ℕ} (μ : Euc d) (S : Matrix (Fin d) (Fin d) ℝ) :
    gaussianQuadArg μ S 0 = 0 := by
  ext i
  simp [gaussianQuadArg_apply]

/-- Specialization of `faaDiBruno_multivariate` to the Gaussian MGF composition
`mvMgfVec (multivariateGaussian μ S) = expVec ∘ gaussianQuadArg μ S` at `0`. -/
theorem totalDifferential_mvMgfVec_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {n : ℕ} (hn : 1 ≤ n)
    (t : EuclideanSpace ℝ (Fin d)) :
    totalDifferential n (mvMgfVec (multivariateGaussian μ S)) 0 t =
      unsymmGaussianMomentRow μ S n * colKroneckerPow n (vecToCol t) := by
  have hg : ContDiffAt ℝ (n : ℕ) (gaussianQuadArg μ S) 0 :=
    ((contDiff_gaussianQuadArg μ S).of_le (by simp)).contDiffAt
  have hf : ContDiffAt ℝ (n : ℕ) expVec (gaussianQuadArg μ S 0) :=
    (contDiff_expVec.of_le (by simp)).contDiffAt
  rw [mvMgfVec_eq_comp μ hS, faaDiBruno_multivariate hn hg hf, gaussianQuadArg_zero,
    unsymmGaussianMomentRow_of_one_le μ S hn, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [derivMatrix_expVec_zero_mul]

/-- The raw `n`-th moment row vector `mvMomentRow (multivariateGaussian μ S) n` equals the
unsymmetrized Bell-polynomial row `unsymmGaussianMomentRow μ S n` right-multiplied by Holmquist's
symmetrizer matrix `symmetrizerMatrix d n`. -/
theorem mvMomentRow_multivariateGaussian_eq_unsymm_mul_symmetrizer {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (n : ℕ) :
    mvMomentRow (multivariateGaussian μ S) n =
      unsymmGaussianMomentRow μ S n * symmetrizerMatrix d n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let z₀ : Fin (d ^ 0) := ⟨0, by simp⟩
    have hz_all : ∀ p : Fin (d ^ 0), p = z₀ := fun p ↦
      Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq p.isLt (pow_zero d)))
    have hrow0 : ∀ x : Euc d, rowKroneckerPow 0 (vecToRow x) 0 z₀ = 1 := fun x ↦ by
      have hp : z₀ = finCongr (Fin.prod_const 0 d) (Matrix.lexMultiIndexEquiv _ Fin.elim0) :=
        (hz_all _).symm
      rw [hp, rowKroneckerPow_def, kroneckerPow_def, Matrix.submatrix_apply,
        Matrix.submatrix_apply, id_eq]
      have h1 : finCongr (Fin.prod_const 0 d).symm
          (finCongr (Fin.prod_const 0 d) (Matrix.lexMultiIndexEquiv _ Fin.elim0)) =
          Matrix.lexMultiIndexEquiv _ Fin.elim0 :=
        (Matrix.lexMultiIndexEquiv _).symm.injective (Subsingleton.elim _ _)
      have h2 : finCongr (Fin.prod_const 0 1).symm (finCongr (one_pow 0).symm 0) =
          Matrix.lexMultiIndexEquiv (fun _ : Fin 0 ↦ 1) Fin.elim0 :=
        (Matrix.lexMultiIndexEquiv _).symm.injective (Subsingleton.elim _ _)
      rw [h1, h2, Matrix.iteratedLexKronecker_apply_lex]
      simp
    refine Matrix.ext fun i j ↦ ?_
    rw [Subsingleton.elim i 0, hz_all j, mvMomentRow_apply, Matrix.mul_apply,
      Finset.sum_eq_single z₀ (fun b _ hb ↦ absurd (hz_all b) hb)
        (fun h ↦ absurd (Finset.mem_univ z₀) h)]
    have hu0 : unsymmGaussianMomentRow μ S 0 0 z₀ = 1 := rfl
    have hs0 : symmetrizerMatrix d 0 z₀ z₀ = 1 := by
      rw [symmetrizerMatrix_def, Matrix.smul_apply, Matrix.sum_apply]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, uniformShuffleMatrix_def,
        Matrix.submatrix_apply, shuffleMatrix_eq_kroneckerPermMatrix,
        Matrix.kroneckerPermMatrix_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))
        (fun σ _ hσ ↦ absurd (Subsingleton.elim σ 1) hσ)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact ite_eq_left_iff.mpr fun h ↦
        absurd ((Matrix.lexMultiIndexEquiv _).symm.injective (Subsingleton.elim _ _)) h
    simp [hrow0, hu0, hs0]
  · have hg : ContDiffAt ℝ (n : ℕ) (gaussianQuadArg μ S) 0 :=
      ((contDiff_gaussianQuadArg μ S).of_le (by simp)).contDiffAt
    have hf : ContDiffAt ℝ (n : ℕ) expVec (gaussianQuadArg μ S 0) :=
      (contDiff_expVec.of_le (by simp)).contDiffAt
    rw [← derivMatrix_mvMgfVec_zero_eq_mvMomentRow μ hS n, mvMgfVec_eq_comp μ hS,
      derivMatrix_comp_eq_sum_mul_symmetrizer hn hg hf, gaussianQuadArg_zero,
      unsymmGaussianMomentRow_of_one_le μ S hn]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [derivMatrix_expVec_zero_mul]

/-- Contracting `unsymmGaussianMomentRow μ S n` or `mvMomentRow (multivariateGaussian μ S) n`
against `colKroneckerPow n (vecToCol t)` yields the exact same directional moment. -/
theorem unsymmGaussianMomentRow_mul_colKroneckerPow_eq {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (n : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    unsymmGaussianMomentRow μ S n * colKroneckerPow n (vecToCol t) =
      mvMomentRow (multivariateGaussian μ S) n * colKroneckerPow n (vecToCol t) := by
  rw [mvMomentRow_multivariateGaussian_eq_unsymm_mul_symmetrizer μ hS n, Matrix.mul_assoc,
    symmetrizerMatrix_mul_colKroneckerPow]

/-- Holmquist's explicit Kronecker-product formula for the `n`-th moment row vector (`1 ≤ n`) of
`multivariateGaussian μ S`, derived via multivariate partial Bell polynomials and right
symmetrization. -/
theorem mvMomentRow_multivariateGaussian_eq_sum_half {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {n : ℕ} (hn : 1 ≤ n) :
    mvMomentRow (multivariateGaussian μ S) n =
      (∑ j : Fin (n / 2 + 1),
        ((n.factorial : ℝ) /
            (((n - 2 * j.val).factorial : ℝ) * (j.val.factorial : ℝ) * (2 : ℝ) ^ j.val)) •
          (flatKronecker (rowKroneckerPow (n - 2 * j.val) (vecToRow μ))
            (rowKroneckerPow j.val (vecRow S))).submatrix id
            (finCongr (by
              rw [← sq, ← pow_mul, ← pow_add]
              exact congrArg (d ^ ·) (by have := j.isLt; omega)))) *
        symmetrizerMatrix d n := by
  rw [mvMomentRow_multivariateGaussian_eq_unsymm_mul_symmetrizer μ hS n,
    unsymmGaussianMomentRow_eq_sum_half μ (isSymm_of_posSemidef hS) hn]

/-- Centered (`\mu = 0`) even-order Gaussian moment row formula with Holmquist's symmetrizer:
`m_n = \frac{n!}{(n / 2)! \, 2^{n / 2}} (\mathrm{vec}(S)')^{\otimes (n / 2)} S_{d, n}`. -/
theorem mvMomentRow_zero_mean_even_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {n : ℕ} (hn : Even n) :
    mvMomentRow (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) n =
      (((n.factorial : ℝ) / (((n / 2).factorial : ℝ) * (2 : ℝ) ^ (n / 2))) •
        (rowKroneckerPow (n / 2) (vecRow S)).submatrix id
          (finCongr (by rw [← sq, ← pow_mul, Nat.two_mul_div_two_of_even hn]))) *
        symmetrizerMatrix d n := by
  rw [mvMomentRow_multivariateGaussian_eq_unsymm_mul_symmetrizer 0 hS n,
    unsymmGaussianMomentRow_zero_mean_even (isSymm_of_posSemidef hS) hn]

/-- Centered (`\mu = 0`) odd-order unsymmetrized Gaussian moment row vanishes. -/
theorem unsymmGaussianMomentRow_zero_mean_odd {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) {n : ℕ} (hn : Odd n) :
    unsymmGaussianMomentRow (0 : EuclideanSpace ℝ (Fin d)) S n = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [unsymmGaussianMomentRow_eq_sum_half 0 hS (by omega)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hpos : 1 ≤ 2 * k + 1 - 2 * j.val := by have := j.isLt; omega
  have hzero_pow : rowKroneckerPow (2 * k + 1 - 2 * j.val) (vecToRow (0 : Euc d)) = 0 := by
    refine Matrix.ext fun z p ↦ ?_
    obtain ⟨idx, hp⟩ := (Matrix.lexMultiIndexEquiv
      (fun _ : Fin (2 * k + 1 - 2 * j.val) ↦ d)).surjective (finCongr (Fin.prod_const _ d).symm p)
    rw [Subsingleton.elim z 0, rowKroneckerPow_def, kroneckerPow_def, Matrix.submatrix_apply,
      Matrix.submatrix_apply, id_eq, ← hp,
      show finCongr (Fin.prod_const _ 1).symm (finCongr (one_pow _).symm 0) =
        Matrix.lexMultiIndexEquiv (fun _ : Fin (2 * k + 1 - 2 * j.val) ↦ 1) (fun _ ↦ 0) by
        ext; simp [Matrix.lexMultiIndexEquiv_val],
      Matrix.iteratedLexKronecker_apply_lex, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩) (by simp)
  rw [hzero_pow]
  ext z c
  simp [flatKronecker_apply]

/-- Centered (`\mu = 0`) odd-order raw moments of `multivariateGaussian 0 S` vanish. -/
theorem mvMomentRow_zero_mean_odd_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {n : ℕ} (hn : Odd n) :
    mvMomentRow (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) n = 0 := by
  rw [mvMomentRow_multivariateGaussian_eq_unsymm_mul_symmetrizer 0 hS n,
    unsymmGaussianMomentRow_zero_mean_odd (isSymm_of_posSemidef hS) hn, Matrix.zero_mul]

/-! ### Bivariate (`d = 2`) Centered Fourth-Order Moments and Symmetrization -/

private lemma rowKroneckerPow_two_four_apply (D : Matrix (Fin 1) (Fin 4) ℝ)
    (a b : Fin 4) (q : Fin (4 ^ 2)) (hq : q.val = b.val + 4 * a.val) :
    rowKroneckerPow 2 D 0 q = D 0 a * D 0 b := by
  have hqe : q = finCongr (Fin.prod_const 2 4)
      (Matrix.lexMultiIndexEquiv (fun _ : Fin 2 ↦ 4) ![a, b]) := by
    ext
    fin_cases a <;> fin_cases b <;> simp +decide [Matrix.lexMultiIndexEquiv_fin_two, hq]
  rw [hqe, rowKroneckerPow_def, kroneckerPow_def, Matrix.submatrix_apply,
    Matrix.submatrix_apply, id_eq, show finCongr (Fin.prod_const 2 4).symm
      (finCongr (Fin.prod_const 2 4) (Matrix.lexMultiIndexEquiv _ ![a, b])) =
      Matrix.lexMultiIndexEquiv _ ![a, b] by ext; simp,
    show finCongr (Fin.prod_const 2 1).symm (finCongr (one_pow 2).symm 0) =
      Matrix.lexMultiIndexEquiv (fun _ : Fin 2 ↦ 1) (fun _ ↦ 0) by
      ext; simp [Matrix.lexMultiIndexEquiv_val],
    Matrix.iteratedLexKronecker_apply_lex, Fin.prod_univ_two]
  rfl

private lemma vecRow_symm_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) :
    vecRow S 0 0 = S 0 0 ∧ vecRow S 0 1 = S 0 1 ∧
      vecRow S 0 2 = S 0 1 ∧ vecRow S 0 3 = S 1 1 :=
  ⟨rfl, hS.apply 0 1, rfl, rfl⟩

/-- Explicit `16`-component row vector of the unsymmetrized bivariate (`d = 2`) centered fourth
moment `unsymmGaussianMomentRow 0 S 4 = 3 (\mathrm{vec}(S)')^{\otimes 2}`. -/
theorem unsymmGaussianMomentRow_two_four_eq {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) :
    unsymmGaussianMomentRow (0 : EuclideanSpace ℝ (Fin 2)) S 4 =
      Matrix.of fun _ : Fin 1 ↦
        ![3 * (S 0 0) ^ 2, 3 * S 0 0 * S 0 1, 3 * S 0 0 * S 0 1, 3 * S 0 0 * S 1 1,
          3 * S 0 0 * S 0 1, 3 * (S 0 1) ^ 2, 3 * (S 0 1) ^ 2, 3 * S 0 1 * S 1 1,
          3 * S 0 0 * S 0 1, 3 * (S 0 1) ^ 2, 3 * (S 0 1) ^ 2, 3 * S 0 1 * S 1 1,
          3 * S 0 0 * S 1 1, 3 * S 0 1 * S 1 1, 3 * S 0 1 * S 1 1, 3 * (S 1 1) ^ 2] := by
  obtain ⟨hv0, hv1, hv2, hv3⟩ := vecRow_symm_two hS
  rw [unsymmGaussianMomentRow_two_four hS]
  have hentry : ∀ q : Fin (4 ^ 2), 3 * rowKroneckerPow 2 (vecRow S) 0 q =
      ![3 * (S 0 0) ^ 2, 3 * S 0 0 * S 0 1, 3 * S 0 0 * S 0 1, 3 * S 0 0 * S 1 1,
        3 * S 0 0 * S 0 1, 3 * (S 0 1) ^ 2, 3 * (S 0 1) ^ 2, 3 * S 0 1 * S 1 1,
        3 * S 0 0 * S 0 1, 3 * (S 0 1) ^ 2, 3 * (S 0 1) ^ 2, 3 * S 0 1 * S 1 1,
        3 * S 0 0 * S 1 1, 3 * S 0 1 * S 1 1, 3 * S 0 1 * S 1 1, 3 * (S 1 1) ^ 2] q := by
    intro q
    fin_cases q <;> dsimp only
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 0 0 ⟨0, by decide⟩ rfl, hv0]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 0 1 ⟨1, by decide⟩ rfl, hv0, hv1]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 0 2 ⟨2, by decide⟩ rfl, hv0, hv2]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 0 3 ⟨3, by decide⟩ rfl, hv0, hv3]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 1 0 ⟨4, by decide⟩ rfl, hv1, hv0]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 1 1 ⟨5, by decide⟩ rfl, hv1]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 1 2 ⟨6, by decide⟩ rfl, hv1, hv2]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 1 3 ⟨7, by decide⟩ rfl, hv1, hv3]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 2 0 ⟨8, by decide⟩ rfl, hv2, hv0]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 2 1 ⟨9, by decide⟩ rfl, hv2, hv1]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 2 2 ⟨10, by decide⟩ rfl, hv2]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 2 3 ⟨11, by decide⟩ rfl, hv2, hv3]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 3 0 ⟨12, by decide⟩ rfl, hv3, hv0]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 3 1 ⟨13, by decide⟩ rfl, hv3, hv1]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 3 2 ⟨14, by decide⟩ rfl, hv3, hv2]; simp; ring
    · rw [rowKroneckerPow_two_four_apply (vecRow S) 3 3 ⟨15, by decide⟩ rfl, hv3]; simp; ring
  refine Matrix.ext fun i q ↦ ?_
  rw [Subsingleton.elim i 0, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  exact hentry q

private lemma colKroneckerPow_four_two_entry (t : Euc 2) (i₀ i₁ i₂ i₃ : Fin 2)
    (q : Fin (2 ^ 4)) (hq : q.val = i₃.val + 2 * (i₂.val + 2 * (i₁.val + 2 * i₀.val))) :
    colKroneckerPow 4 (vecToCol t) q 0 = t i₀ * t i₁ * t i₂ * t i₃ := by
  let idx : Fin 4 → Fin 2 := ![i₀, i₁, i₂, i₃]
  have hqe : q = finCongr (Fin.prod_const 4 2)
      (Matrix.lexMultiIndexEquiv (fun _ : Fin 4 ↦ 2) idx) := by
    ext
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
      simp +decide [idx, Matrix.lexMultiIndexEquiv_val, Matrix.lexStride_def, Fin.sum_univ_four, hq]
  rw [hqe, colKroneckerPow_def, kroneckerPow_def, Matrix.submatrix_apply,
    Matrix.submatrix_apply, id_eq, show finCongr (Fin.prod_const 4 2).symm
      (finCongr (Fin.prod_const 4 2) (Matrix.lexMultiIndexEquiv _ idx)) =
      Matrix.lexMultiIndexEquiv _ idx by ext; simp,
    show finCongr (Fin.prod_const 4 1).symm (finCongr (one_pow 4).symm 0) =
      Matrix.lexMultiIndexEquiv (fun _ : Fin 4 ↦ 1) (fun _ ↦ 0) by
      ext; simp [Matrix.lexMultiIndexEquiv_val],
    Matrix.iteratedLexKronecker_apply_lex, Fin.prod_univ_four]
  simp [idx, mul_assoc]

/-- Explicit `16`-component column vector `t^{\otimes 4}` for `t ∈ ℝ^2`. -/
theorem colKroneckerPow_two_four_eq (t : EuclideanSpace ℝ (Fin 2)) :
    colKroneckerPow 4 (vecToCol t) =
      Matrix.of fun q (_ : Fin 1) ↦
        ![(t 0) ^ 4, (t 0) ^ 3 * t 1, (t 0) ^ 3 * t 1, (t 0) ^ 2 * (t 1) ^ 2,
          (t 0) ^ 3 * t 1, (t 0) ^ 2 * (t 1) ^ 2, (t 0) ^ 2 * (t 1) ^ 2, t 0 * (t 1) ^ 3,
          (t 0) ^ 3 * t 1, (t 0) ^ 2 * (t 1) ^ 2, (t 0) ^ 2 * (t 1) ^ 2, t 0 * (t 1) ^ 3,
          (t 0) ^ 2 * (t 1) ^ 2, t 0 * (t 1) ^ 3, t 0 * (t 1) ^ 3, (t 1) ^ 4] q := by
  have hentry : ∀ q : Fin (2 ^ 4), colKroneckerPow 4 (vecToCol t) q 0 =
      ![(t 0) ^ 4, (t 0) ^ 3 * t 1, (t 0) ^ 3 * t 1, (t 0) ^ 2 * (t 1) ^ 2,
        (t 0) ^ 3 * t 1, (t 0) ^ 2 * (t 1) ^ 2, (t 0) ^ 2 * (t 1) ^ 2, t 0 * (t 1) ^ 3,
        (t 0) ^ 3 * t 1, (t 0) ^ 2 * (t 1) ^ 2, (t 0) ^ 2 * (t 1) ^ 2, t 0 * (t 1) ^ 3,
        (t 0) ^ 2 * (t 1) ^ 2, t 0 * (t 1) ^ 3, t 0 * (t 1) ^ 3, (t 1) ^ 4] q := by
    intro q
    fin_cases q <;> dsimp only
    · rw [colKroneckerPow_four_two_entry t 0 0 0 0 ⟨0, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 0 0 0 1 ⟨1, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 0 0 1 0 ⟨2, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 0 0 1 1 ⟨3, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 0 1 0 0 ⟨4, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 0 1 0 1 ⟨5, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 0 1 1 0 ⟨6, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 0 1 1 1 ⟨7, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 1 0 0 0 ⟨8, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 1 0 0 1 ⟨9, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 1 0 1 0 ⟨10, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 1 0 1 1 ⟨11, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 1 1 0 0 ⟨12, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 1 1 0 1 ⟨13, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 1 1 1 0 ⟨14, by decide⟩ rfl]
      (conv_rhs => simp); ring
    · rw [colKroneckerPow_four_two_entry t 1 1 1 1 ⟨15, by decide⟩ rfl]
      (conv_rhs => simp); ring
  refine Matrix.ext fun q j ↦ ?_
  rw [Subsingleton.elim j 0, Matrix.of_apply]
  exact hentry q

private lemma uniformShuffleMatrix_two_four_eq (σ : Equiv.Perm (Fin 4)) (p q : Fin (2 ^ 4)) :
    uniformShuffleMatrix 2 4 σ p q =
      if (Matrix.lexMultiIndexEquiv (fun _ : Fin 4 ↦ 2)).symm
          (finCongr (Fin.prod_const 4 2).symm p) =
        fun s ↦ (Matrix.lexMultiIndexEquiv (fun _ : Fin 4 ↦ 2)).symm
          (finCongr (Fin.prod_const 4 2).symm q) (σ.symm s) then 1 else 0 := by
  rw [uniformShuffleMatrix_def, Matrix.submatrix_apply, shuffleMatrix_eq_kroneckerPermMatrix,
    Matrix.kroneckerPermMatrix_apply]
  obtain ⟨u, hu⟩ := (Matrix.lexMultiIndexEquiv (fun _ : Fin 4 ↦ 2)).surjective
    (finCongr (Fin.prod_const 4 2).symm p)
  obtain ⟨v, hv⟩ := (Matrix.lexMultiIndexEquiv (fun _ : Fin 4 ↦ 2)).surjective
    (finCongr (Fin.prod_const 4 2).symm q)
  rw [← hu, ← hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact if_congr (by rw [← Equiv.eq_symm_apply, Matrix.lexPermEquiv_symm_lexMultiIndexEquiv,
    EmbeddingLike.apply_eq_iff_eq]) rfl rfl

private def symmFourVal (S : Matrix (Fin 2) (Fin 2) ℝ) : ℕ → ℝ
  | 0 => 3 * (S 0 0) ^ 2
  | 1 => 3 * S 0 0 * S 0 1
  | 2 => 2 * (S 0 1) ^ 2 + S 0 0 * S 1 1
  | 3 => 3 * S 0 1 * S 1 1
  | _ => 3 * (S 1 1) ^ 2

/-- Explicit `16`-component symmetrized fourth-moment row vector
`mvMomentRow (multivariateGaussian 0 S) 4` on `ℝ^2`, matching Holmquist's formula. -/
theorem mvMomentRow_two_four_eq {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    mvMomentRow (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) 4 =
      Matrix.of fun _ : Fin 1 ↦
        ![3 * (S 0 0) ^ 2, 3 * S 0 0 * S 0 1, 3 * S 0 0 * S 0 1,
          2 * (S 0 1) ^ 2 + S 0 0 * S 1 1,
          3 * S 0 0 * S 0 1, 2 * (S 0 1) ^ 2 + S 0 0 * S 1 1,
          2 * (S 0 1) ^ 2 + S 0 0 * S 1 1, 3 * S 0 1 * S 1 1,
          3 * S 0 0 * S 0 1, 2 * (S 0 1) ^ 2 + S 0 0 * S 1 1,
          2 * (S 0 1) ^ 2 + S 0 0 * S 1 1, 3 * S 0 1 * S 1 1,
          2 * (S 0 1) ^ 2 + S 0 0 * S 1 1, 3 * S 0 1 * S 1 1,
          3 * S 0 1 * S 1 1, 3 * (S 1 1) ^ 2] := by
  let R : Matrix (Fin 1) (Fin (2 ^ 4)) ℝ := Matrix.of fun _ : Fin 1 ↦
    ![3 * (S 0 0) ^ 2, 3 * S 0 0 * S 0 1, 3 * S 0 0 * S 0 1,
      2 * (S 0 1) ^ 2 + S 0 0 * S 1 1,
      3 * S 0 0 * S 0 1, 2 * (S 0 1) ^ 2 + S 0 0 * S 1 1,
      2 * (S 0 1) ^ 2 + S 0 0 * S 1 1, 3 * S 0 1 * S 1 1,
      3 * S 0 0 * S 0 1, 2 * (S 0 1) ^ 2 + S 0 0 * S 1 1,
      2 * (S 0 1) ^ 2 + S 0 0 * S 1 1, 3 * S 0 1 * S 1 1,
      2 * (S 0 1) ^ 2 + S 0 0 * S 1 1, 3 * S 0 1 * S 1 1,
      3 * S 0 1 * S 1 1, 3 * (S 1 1) ^ 2]
  change mvMomentRow (multivariateGaussian 0 S) 4 = R
  refine eq_of_isSymmRight_of_forall_colKroneckerPow_eq
    (mvMomentRow_mul_symmetrizerMatrix _ 4) ?_ fun t ↦ ?_
  · refine (mul_symmetrizerMatrix_eq_self_iff R).mpr fun σ ↦ ?_
    let e := (Matrix.lexMultiIndexEquiv (fun _ : Fin 4 ↦ 2)).trans (finCongr (Fin.prod_const 4 2))
    have hev : ∀ a b c d : Fin 2,
        e ![a, b, c, d] = ⟨d.val + 2 * (c.val + 2 * (b.val + 2 * a.val)), by omega⟩ :=
      fun a b c d ↦ by
        ext
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          simp +decide [e, Matrix.lexMultiIndexEquiv_val, Matrix.lexStride_def, Fin.sum_univ_four]
    have hcnt : ∀ u : Fin 4 → Fin 2, R 0 (e u) = symmFourVal S (∑ s : Fin 4, (u s).val) :=
      fun u ↦ by
        have hu : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
        have hueq : u = ![u 0, u 1, u 2, u 3] := by ext s; fin_cases s <;> rfl
        conv_lhs => rw [hueq, hev]
        rw [Fin.sum_univ_four]
        rcases hu (u 0) with h0 | h0 <;> rcases hu (u 1) with h1 | h1 <;>
          rcases hu (u 2) with h2 | h2 <;> rcases hu (u 3) with h3 | h3 <;>
          simp [h0, h1, h2, h3, R, symmFourVal]
    refine Matrix.ext fun z q ↦ ?_
    rw [Subsingleton.elim z 0]
    obtain ⟨idx, rfl⟩ := e.surjective q
    rw [Matrix.mul_apply, ← e.sum_comp]
    have hsh : ∀ u : Fin 4 → Fin 2, uniformShuffleMatrix 2 4 σ (e u) (e idx) =
        if u = fun s ↦ idx (σ.symm s) then 1 else 0 := fun u ↦ by
      rw [uniformShuffleMatrix_two_four_eq]
      simp [e]
    simp_rw [hsh, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (fun s ↦ idx (σ.symm s))]
    simp only [Finset.mem_univ, ↓reduceIte, hcnt]
    exact congrArg (symmFourVal S) (Equiv.sum_comp σ.symm fun s ↦ (idx s).val)
  · rw [← unsymmGaussianMomentRow_mul_colKroneckerPow_eq 0 hS 4 t,
      unsymmGaussianMomentRow_two_four_eq (isSymm_of_posSemidef hS), colKroneckerPow_two_four_eq t]
    refine Matrix.ext fun i j ↦ ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [R, Nat.reducePow]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring

/-- Exact fourth mixed moment `E[X_1^2 X_2^2] = 2 \sigma_{12}^2 + \sigma_{11} \sigma_{22}` of a
centered bivariate normal distribution `multivariateGaussian 0 S`. -/
theorem fourth_mixed_moment_multivariateGaussian_two
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    ∫ x, (x 0) ^ 2 * (x 1) ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) =
      2 * (S 0 1) ^ 2 + S 0 0 * S 1 1 := by
  have hentry := congrFun (congrFun (mvMomentRow_two_four_eq hS) 0) 3
  have hrow3 : ∀ x : Euc 2, rowKroneckerPow 4 (vecToRow x) 0 3 = (x 0) ^ 2 * (x 1) ^ 2 := fun x ↦ by
    have ht : rowKroneckerPow 4 (vecToRow x) 0 3 = colKroneckerPow 4 (vecToCol x) 3 0 := by
      rw [rowKroneckerPow_def, colKroneckerPow_def, kroneckerPow_def]
      change Matrix.iteratedLexKronecker (fun _ : Fin 4 ↦ vecToRow x) _ _ =
        Matrix.iteratedLexKronecker (fun _ : Fin 4 ↦ vecToCol x) _ _
      have htr := Matrix.transpose_iteratedLexKronecker (fun _ : Fin 4 ↦ vecToRow x)
      have hvc : (fun _ : Fin 4 ↦ (vecToRow x)ᵀ) = fun _ : Fin 4 ↦ vecToCol x := by
        funext _; ext a b; rfl
      rw [hvc] at htr
      rw [← htr, Matrix.transpose_apply]
    rw [ht, colKroneckerPow_two_four_eq x]
    simp
  simpa [mvMomentRow_apply, hrow3] using hentry

/-- For the standard bivariate normal distribution `N(0, I_2)`, the unsymmetrized Bell-polynomial
row `unsymmGaussianMomentRow 0 1 4` (`3` at index `3`) differs from the true fourth-moment row
`mvMomentRow (multivariateGaussian 0 1) 4` (`1` at index `3`), demonstrating the necessity of right
multiplication by `symmetrizerMatrix 2 4`. -/
theorem unsymmGaussianMomentRow_ne_mvMomentRow_stdGaussian_two :
    unsymmGaussianMomentRow (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) 4 0 3 =
        3 ∧
      mvMomentRow (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) 4 0 3 = 1 ∧
      unsymmGaussianMomentRow (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) 4 ≠
        mvMomentRow (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) 4 := by
  have h1 : unsymmGaussianMomentRow (0 : Euc 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) 4 0 3 = 3 := by
    rw [unsymmGaussianMomentRow_two_four_eq Matrix.isSymm_one]
    norm_num
  have h2 : mvMomentRow (multivariateGaussian (0 : Euc 2) (1 : Matrix (Fin 2) (Fin 2) ℝ)) 4 0 3 =
      1 := by
    rw [mvMomentRow_two_four_eq Matrix.PosSemidef.one]
    norm_num
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have h31 : (3 : ℝ) = 1 := h1.symm.trans ((congrFun (congrFun heq 0) 3).trans h2)
  norm_num at h31

/-! ### Non-Zero-Order Tail of the Gaussian MGF Series -/

/-- Summing the Gaussian MGF Taylor series from `k = 1` (`n + 1`) yields `M_X(t) - 1`, whereas the
full MGF `M_X(t)` includes the `k = 0` constant term `1` (`hasSum_mvMgf_multivariateGaussian`). -/
theorem hasSum_Ici_one_mvMgf_multivariateGaussian {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (t : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) *
        (mvMomentRow (multivariateGaussian μ S) (k + 1) *
          colKroneckerPow (k + 1) (vecToCol t)) 0 0)
      (mvMgf (multivariateGaussian μ S) t - 1) := by
  have hfull := (hasSum_nat_add_iff' 1).mpr (hasSum_mvMgf_multivariateGaussian μ hS t)
  have h0 : ((Nat.factorial 0 : ℝ)⁻¹) *
      (mvMomentRow (multivariateGaussian μ S) 0 * colKroneckerPow 0 (vecToCol t)) 0 0 = 1 := by
    rw [(mvMomentRow_mul_colKroneckerPow μ hS 0 t).1]
    simp
  rw [Finset.sum_range_one, h0] at hfull
  exact hfull

/-- At `t = 0`, the `k ≥ 1` series `\sum_{k=1}^\infty (k!)^{-1} m_k 0^{\otimes k}` evaluates to
`0`, whereas `mvMgf (multivariateGaussian μ S) 0 = 1 ≠ 0`. -/
theorem tsum_Ici_one_mvMgf_zero_ne_mvMgf_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) *
        (mvMomentRow (multivariateGaussian μ S) (k + 1) *
          colKroneckerPow (k + 1) (vecToCol (0 : EuclideanSpace ℝ (Fin d)))) 0 0) = 0 ∧
      mvMgf (multivariateGaussian μ S) 0 = 1 ∧
      (∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) *
          (mvMomentRow (multivariateGaussian μ S) (k + 1) *
            colKroneckerPow (k + 1) (vecToCol (0 : EuclideanSpace ℝ (Fin d)))) 0 0) ≠
        mvMgf (multivariateGaussian μ S) 0 := by
  have hmgf0 : mvMgf (multivariateGaussian μ S) 0 = 1 := by
    rw [mvMgf_multivariateGaussian μ hS 0]
    simp
  have htsum : (∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) *
      (mvMomentRow (multivariateGaussian μ S) (k + 1) *
        colKroneckerPow (k + 1) (vecToCol (0 : Euc d))) 0 0) = 0 := by
    have hs := (hasSum_Ici_one_mvMgf_multivariateGaussian μ hS 0).tsum_eq
    simpa [hmgf0] using hs
  exact ⟨htsum, hmgf0, by rw [htsum, hmgf0]; norm_num⟩

end Papers.arxiv_2312_10491
