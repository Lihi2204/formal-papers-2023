module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Montoison, Dominique Orban, Michael
   A. Saunders, "M in A res : An Iterative Solver for Symmetric Linear Systems",
   arXiv:2310.01757, https://arxiv.org/abs/2310.01757, DOI: https://doi.org/10.1137/23m1605454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01757.CARProperties
public import Papers.arxiv_2310_01757.MinAresAlgorithm
public import Papers.arxiv_2310_01757.StoppingRules

/-!
# Equivalence of `MinAres` and `cAr`, Monotonicity, and Algorithm Correctness

Bridges Sections 4.5, 5, and 6 of `arXiv:2310.01757` (`\label{alg:minares}`, and
`\label{theorem:monotonic_car}` for `MinAres`):

- Direct stopping-rule norm formulas `\eqref{eq:norm_rk}` (`norm_minaresR_one_eq_sqrt`,
  `norm_minaresR_eq_sqrt`) and `\eqref{eq:Ar_estimate2}` on `minaresR`, bundled into the full
  `\label{alg:minares}` correctness theorem (`minares_algorithm_correctness`).
- Exact arithmetic equivalence of `MinAres` and `cAr` on symmetric positive-definite systems
  (`minaresX_eq_carX`, `minaresR_eq_carR`, `carR_grade_eq_zero`, `carX_eq_inv_mul_of_grade_le`),
  completing `\label{lem:prelim_car}` part (a) (`qrNZeta_smul_minaresD_eq_carAlpha_smul_carP`) and
  the full five-part `car_minares_prelim`.
- Transfer of all four SPD monotonicity laws and $\|A r_k\|$
  monotonicity from `cAr` to `MinAres` (`minaresX_norm_monotone_le_grade`,
  `minaresX_sub_star_norm_antitone_le_grade`, `minaresX_sub_star_aEnergyNorm_antitone_le_grade`,
  `minaresR_norm_antitone_le_grade`, `minares_monotonicity`, `minaresS_norm_antitone`).
- Joint intended-domain `Fin 3` witnesses for SPD equivalence/monotonicity, singular rank-`2`
  consistent (`A⁺ b`) and inconsistent (`A r_{ℓ-1} = 0`, `r_{ℓ-1} ≠ 0`) termination, and
  Algorithm 4.1 (`k ≥ 3` branch, `minares.tex:1025–1031, 1039–1040`) discrepancies.

## Main declarations

- `Papers.arxiv_2310_01757.norm_minaresR_zero_eq_chiBar`,
  `Papers.arxiv_2310_01757.norm_minaresR_one_eq_sqrt`,
  `Papers.arxiv_2310_01757.norm_minaresR_eq_sqrt`,
  `Papers.arxiv_2310_01757.minares_algorithm_correctness`.
- `Papers.arxiv_2310_01757.minaresX_eq_carX`,
  `Papers.arxiv_2310_01757.minaresR_eq_carR`,
  `Papers.arxiv_2310_01757.carR_grade_eq_zero`,
  `Papers.arxiv_2310_01757.carX_eq_inv_mul_of_grade_le`,
  `Papers.arxiv_2310_01757.qrNZeta_smul_minaresD_eq_carAlpha_smul_carP`,
  `Papers.arxiv_2310_01757.car_minares_prelim`.
- `Papers.arxiv_2310_01757.minaresX_norm_monotone_le_grade`,
  `Papers.arxiv_2310_01757.minaresX_sub_star_norm_antitone_le_grade`,
  `Papers.arxiv_2310_01757.minaresX_sub_star_aEnergyNorm_antitone_le_grade`,
  `Papers.arxiv_2310_01757.minaresR_norm_antitone_le_grade`,
  `Papers.arxiv_2310_01757.minaresS_norm_antitone`,
  `Papers.arxiv_2310_01757.minares_monotonicity`.
- `Papers.arxiv_2310_01757.exists_minares_spd_fin_three_witness`,
  `Papers.arxiv_2310_01757.exists_minares_singular_consistent_and_inconsistent_fin_three`,
  `Papers.arxiv_2310_01757.exists_alg_minares_step_three_discrepancies`.

## Source correspondence

- `minares.tex` (`arXiv:2310.01757`, Sections 2.1, 4.5, 5, 6):
  - `\label{alg:minares}` (`minares.tex:926–1048`) & `\eqref{eq:norm_rk}` (`1248–1253`):
    `norm_minaresR_zero_eq_chiBar`, `norm_minaresR_one_eq_sqrt`, `norm_minaresR_eq_sqrt`,
    `minares_algorithm_correctness`, `exists_alg_minares_step_three_discrepancies`.
  - `\label{lem:prelim_car}` (`minares.tex:1522–1533`): `minaresX_eq_carX`, `minaresR_eq_carR`,
    `qrNZeta_smul_minaresD_eq_carAlpha_smul_carP`, `car_minares_prelim`.
  - `\label{theorem:monotonic_car}` (`minares.tex:1631–1640`):
    `minaresX_norm_monotone_le_grade`, `minaresX_sub_star_norm_antitone_le_grade`,
    `minaresX_sub_star_aEnergyNorm_antitone_le_grade`, `minaresR_norm_antitone_le_grade`,
    `minaresS_norm_antitone`, `minares_monotonicity`.
  - Section 2.1 nullvector application (`minares.tex:303`):
    `exists_minares_singular_consistent_and_inconsistent_fin_three`.

## Formalization Notes

- Alg. 4.1 (`k ≥ 3` branch, `minares.tex:1025–1031, 1039–1040`): `\delta_k` is used at
  `1025–1027` before being defined at `1030`, line `1039` writes `\bar{\tau}_{k-1}` instead of
  `\bar{\bar{\tau}}_{k-1}`, and line `1040` repeats `\bar{\tau}_{k-1}` instead of
  `\bar{\bar{\tau}}_{k-1}` (`exists_alg_minares_step_three_discrepancies`), in addition to
  `\eqref{eq:norm_rk}` (`1250`), `\eqref{eq:tau_k}` (`1241, 1020`), and initial `‖Ar₀‖` (`950`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01757

open Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Local Matrix and Lanczos Helpers -/

section Helpers

private lemma isSymm_of_posDef {I : Type*} {A : Matrix I I ℝ} (hA : A.PosDef) : A.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian

private lemma toEuclideanLin_mul_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma mem_range_of_posDef {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) :
    b ∈ LinearMap.range A.toEuclideanLin := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  refine ⟨A⁻¹.toEuclideanLin b, ?_⟩
  rw [← toEuclideanLin_mul_apply, mul_nonsing_inv A hdet]
  simp [toEuclideanLin, toLpLin_one]

private lemma lanczosGrade_eq_finrank_krylovSubmodule {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    lanczosGrade A b = Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin b) := by
  rw [← krylovSubspace_lanczosGrade_eq_krylovSubmodule hA hb,
    ← range_lanczosBasis_toEuclideanLin hA hb le_rfl]
  have hinj : Function.Injective (lanczosBasis A b (lanczosGrade A b)).toEuclideanLin :=
    fun x y hxy ↦ WithLp.ofLp_injective 2
      ((isUnitaryCols_lanczosBasis hA hb le_rfl).mulVec_injective (congr_arg WithLp.ofLp hxy))
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin]

private lemma minaresR_ne_zero_of_not_mem_range {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {b : EuclideanSpace ℝ I} (hinc : b ∉ LinearMap.range A.toEuclideanLin)
    (k : ℕ) : minaresR A b k ≠ 0 := by
  intro hr0
  rw [minaresR_def, sub_eq_zero] at hr0
  exact hinc ⟨minaresX A b k, hr0.symm⟩

end Helpers

/-! ### 2. Direct `‖r_k‖` Formulas and `\label{alg:minares}` Correctness Bundle -/

section AlgorithmCorrectness

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Initial residual norm `‖minaresR A b 0‖ = qrTChiBar A b 0` (line 8 of `\label{alg:minares}`,
`minares.tex:950`). -/
theorem norm_minaresR_zero_eq_chiBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    ‖minaresR A b 0‖ = qrTChiBar A b 0 := by
  rw [minaresR_zero, qrTChiBar_zero, lanczosBeta_zero]

/-- Closed-form step-1 residual norm on `minaresR` (`\eqref{eq:norm_rk}` repaired,
`minares.tex:1042, 1250`), valid whenever `1 < lanczosGrade A b` or
`b ∈ LinearMap.range A.toEuclideanLin`. -/
theorem norm_minaresR_one_eq_sqrt {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) (hcons : 1 < lanczosGrade A b ∨ b ∈ LinearMap.range A.toEuclideanLin) :
    ‖minaresR A b 1‖ =
      Real.sqrt ((lqPiBar A b 0 - lqTauBar A b 0) ^ 2 + qrTChiBar A b 1 ^ 2) := by
  rw [minaresR_def]
  have hpos := lanczosGrade_pos hA hb
  rcases lt_or_eq_of_le hpos with h1lt | h1eq
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1lt) with h2 | h3
    · rw [minaresX_eq_sub2 hA hb h2]
      exact norm_residual_sub2_one_eq hA hb h2
    · rw [minaresX_eq_sub1 hA hb h3]
      exact norm_residual_sub1_one_eq hA hb h3
  · have hrange : b ∈ LinearMap.range A.toEuclideanLin := hcons.resolve_left (by omega)
    have h1 : lanczosGrade A b = 1 := h1eq.symm
    have hx : minaresX A b 1 = minaresX A b (lanczosGrade A b) := by rw [h1]
    have hzero : ‖b - A.toEuclideanLin (minaresX A b 1)‖ = 0 := by
      rw [hx, ← minaresR_def, minaresR_grade_eq_zero_of_mem_range hA hb hrange, norm_zero]
    have hb1 : lanczosBeta A b 1 = 0 := by simpa [h1] using lanczosBeta_grade hA hb
    have hlam_pos : 0 < qrTLambda A b 0 := by
      simpa [h1] using (qrTLambda_pred_grade_pos_iff_mem_range hA hb).mpr hrange
    have hs0 : qrTSin A b 0 = 0 := by rw [qrTSin_eq_div hlam_pos, hb1, zero_div]
    have hchi1 : qrTChiBar A b 1 = 0 := by rw [qrTChiBar_succ, hs0, zero_mul]
    have hmu0 : qrNMu A b 0 = qrTLambda A b 0 := by
      rw [qrNMu_of_succ_eq_grade A b (by omega), qrNMuBar_zero]
    have hz0 : qrNZeta A b 0 = lanczosBeta A b 0 * lanczosAlpha A b 0 := by
      rw [qrNZeta_of_succ_eq_grade A b (by omega), qrNZetaBarBar_zero]
    have hc0 : qrTCos A b 0 = lanczosAlpha A b 0 / qrTLambda A b 0 := by
      rw [qrTCos_eq_div hlam_pos, qrTLambdaBar_zero]
    have hpi_eq_tau : lqPiBar A b 0 = lqTauBar A b 0 := by
      rw [lqPiBar_zero, qrTChi_def, qrTChiBar_zero, hc0, lqTauBar_zero, lqXi_zero, lqPsiBar_zero,
        hz0, hmu0]
      ring
    rw [hzero, hpi_eq_tau, hchi1]
    simp

/-- Closed-form step-`k` residual norm directly on `minaresR` (`\eqref{eq:norm_rk}`,
`minares.tex:1042, 1251`) for `2 ≤ k ≤ lanczosGrade A b`, whenever `k < lanczosGrade A b` or
`b ∈ LinearMap.range A.toEuclideanLin`. -/
theorem norm_minaresR_eq_sqrt {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ lanczosGrade A b)
    (hcons : k < lanczosGrade A b ∨ b ∈ LinearMap.range A.toEuclideanLin) :
    ‖minaresR A b k‖ =
      Real.sqrt ((lqPiBarBar A b (k - 2) - lqTauBarBar A b (k - 2)) ^ 2 +
        (lqPiBar A b (k - 1) - lqTauBar A b (k - 1)) ^ 2 + qrTChiBar A b k ^ 2) := by
  rw [minaresR_def]
  rcases lt_or_eq_of_le hk with hk_lt | rfl
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with hm | hk_sub1
    · rw [minaresX_eq_sub2 hA hb hm]
      exact norm_residual_sub2_eq hA hb hk2 hm
    · rw [minaresX_eq_sub1 hA hb hk_sub1]
      exact norm_residual_sub1_eq hA hb hk2 hk_sub1
  · have hrange : b ∈ LinearMap.range A.toEuclideanLin := hcons.resolve_left (lt_irrefl _)
    rw [minaresX_grade_eq_sub3_of_mem_range hA hb hrange]
    exact norm_residual_eq hA hb hk2 le_rfl
      ((isUnit_qrNU_grade_iff_mem_range hA hb).mpr hrange) (qrNU_mul_qrTR_minaresSub3Y hA hb)

/-- Complete correctness theorem for `\label{alg:minares}` (`minares.tex:926–1048`): for any real
symmetric matrix `A` and nonzero `b`, at `k = 0` the scalar norm formulas give `‖r₀‖` and `‖Ar₀‖`;
at every step `k < lanczosGrade A b`, `minaresX A b k` minimizes `‖A(b - Ay)‖` over `K_k(A, b)`
and the `O(1)` recurrences recover `‖r_k‖` and `‖A r_k‖`; and at termination `ℓ = lanczosGrade A b`,
either `b ∈ range(A)` with `minaresX A b ℓ = A⁺ b` (minimum-norm solution, `r_ℓ = 0`), or
`b ∉ range(A)` with `ζ_ℓ = 0`, `A r_{ℓ-1} = 0`, and `x_{ℓ-1}` solving least squares. -/
theorem minares_algorithm_correctness {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    (‖minaresR A b 0‖ = qrTChiBar A b 0 ∧
      ‖A.toEuclideanLin (minaresR A b 0)‖ =
        Real.sqrt (qrNZetaBarBar A b 0 ^ 2 + qrNZetaBar A b 1 ^ 2)) ∧
    (∀ k < lanczosGrade A b,
      minaresX A b k ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
      (∀ y ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
        ‖A.toEuclideanLin (b - A.toEuclideanLin (minaresX A b k))‖ ≤
          ‖A.toEuclideanLin (b - A.toEuclideanLin y)‖) ∧
      (k = 1 → ‖minaresR A b k‖ =
        Real.sqrt ((lqPiBar A b 0 - lqTauBar A b 0) ^ 2 + qrTChiBar A b 1 ^ 2)) ∧
      (2 ≤ k → ‖minaresR A b k‖ =
        Real.sqrt ((lqPiBarBar A b (k - 2) - lqTauBarBar A b (k - 2)) ^ 2 +
          (lqPiBar A b (k - 1) - lqTauBar A b (k - 1)) ^ 2 + qrTChiBar A b k ^ 2)) ∧
      (k + 2 ≤ lanczosGrade A b → ‖A.toEuclideanLin (minaresR A b k)‖ =
        Real.sqrt (qrNZetaBarBar A b k ^ 2 + qrNZetaBar A b (k + 1) ^ 2)) ∧
      (k + 1 = lanczosGrade A b → ‖A.toEuclideanLin (minaresR A b k)‖ = |qrNZeta A b k|)) ∧
    (b ∈ LinearMap.range A.toEuclideanLin →
      minaresX A b (lanczosGrade A b) = A.pinv.toEuclideanLin b ∧
      A.toEuclideanLin (minaresX A b (lanczosGrade A b)) = b ∧
      minaresR A b (lanczosGrade A b) = 0 ∧
      ∀ x : EuclideanSpace ℝ I, A.toEuclideanLin x = b →
        ‖minaresX A b (lanczosGrade A b)‖ ≤ ‖x‖) ∧
    (b ∉ LinearMap.range A.toEuclideanLin →
      qrNZeta A b (lanczosGrade A b - 1) = 0 ∧
      A.toEuclideanLin (minaresR A b (lanczosGrade A b - 1)) = 0 ∧
      A.IsLeastSquaresSol b (minaresX A b (lanczosGrade A b - 1))) := by
  refine ⟨⟨norm_minaresR_zero_eq_chiBar A b, norm_A_minaresR_zero hA hb⟩, fun k hk ↦ ?_,
    fun hcons ↦ ?_, fun hinc ↦ ?_⟩
  · have hopt := minaresX_isMinOn_norm_A_residual hA hb hk
    refine ⟨hopt.1, hopt.2, fun hk1 ↦ ?_, fun hk2 ↦ ?_, fun hk_sub1 ↦ ?_, fun hk_sub2 ↦ ?_⟩
    · subst hk1; exact norm_minaresR_one_eq_sqrt hA hb (Or.inl hk)
    · exact norm_minaresR_eq_sqrt hA hb hk2 hk.le (Or.inl hk)
    · exact norm_A_minaresR_eq_sqrt hA hb hk_sub1
    · exact norm_A_minaresR_pred_grade_eq_abs hA hb hk_sub2
  · have hsol := minaresX_grade_isMinNormSol hA hb hcons
    exact ⟨minaresX_grade_eq_pinv_of_mem_range hA hb hcons, hsol.1, hsol.2.1, hsol.2.2.1⟩
  · have hz := qrNZeta_grade_eq_zero_and_A_minaresR_pred_grade_eq_zero hA hb hinc
    have hls := (sq_toEuclideanLin_minaresX_grade_sub_one_of_not_mem_range hA hb hinc).2
    exact ⟨hz.1, hz.2, hls⟩

end AlgorithmCorrectness

/-! ### 3. Exact Arithmetic Equivalence of `MinAres` and `cAr` (`Section 6`) -/

section MinAresCarEquiv

open PaperLib.Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact iterate equivalence (`Section 6`): when `A` is SPD and `b ≠ 0`, `minaresX A b k`
agrees identically with `carX A b k` for every `k ≤ lanczosGrade A b`. -/
theorem minaresX_eq_carX {A : Matrix I I ℝ} (hA : A.PosDef) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k : ℕ} (hk : k ≤ lanczosGrade A b) :
    minaresX A b k = carX A b k := by
  have hopt := minaresX_isMinOn_norm_A_residual_of_mem_range
    (isSymm_of_posDef hA) hb (mem_range_of_posDef hA b) hk
  exact carX_eq_of_isMinOn_norm_A_residual hA b k hopt.1 hopt.2

/-- Exact residual equivalence (`Section 6`): when `A` is SPD and `b ≠ 0`, `minaresR A b k`
agrees identically with `carR A b k` for every `k ≤ lanczosGrade A b`. -/
theorem minaresR_eq_carR {A : Matrix I I ℝ} (hA : A.PosDef) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k : ℕ} (hk : k ≤ lanczosGrade A b) :
    minaresR A b k = carR A b k := by
  rw [minaresR_def, carR_eq_sub_apply_carX (isSymm_of_posDef hA), minaresX_eq_carX hA hb hk]

/-- Exact SPD convergence of `cAr` at the Lanczos grade: `carR A b (lanczosGrade A b) = 0`. -/
theorem carR_grade_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) : carR A b (lanczosGrade A b) = 0 := by
  rw [← minaresR_eq_carR hA hb le_rfl]
  exact minaresR_grade_eq_zero_of_mem_range (isSymm_of_posDef hA) hb (mem_range_of_posDef hA b)

/-- Stabilization of `cAr` at and beyond the Lanczos grade: for SPD `A`, `b ≠ 0`, and
`lanczosGrade A b ≤ k`, `carX A b k = A⁻¹ b` (and equals `minaresX A b (lanczosGrade A b)`). -/
theorem carX_eq_inv_mul_of_grade_le {A : Matrix I I ℝ} (hA : A.PosDef) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k : ℕ} (hk : lanczosGrade A b ≤ k) :
    carX A b k = A⁻¹.toEuclideanLin b := by
  have hsym := isSymm_of_posDef hA
  have hr_grade : (conjDirIter A b 3 (lanczosGrade A b)).r = 0 := by
    rw [← conjDirR_def, ← (carIter_eq_conjDirIter hsym b (lanczosGrade A b)).2.1]
    exact carR_grade_eq_zero hA hb
  have hx_grade : carX A b (lanczosGrade A b) = A⁻¹.toEuclideanLin b := by
    rw [← minaresX_eq_carX hA hb le_rfl,
      minaresX_grade_eq_pinv_of_mem_range hsym hb (mem_range_of_posDef hA b), hA.isUnit.pinv_eq_inv]
  have habs := conjDirIter_eq_of_r_eq_zero A b 3 hr_grade hk
  rw [(carIter_eq_conjDirIter hsym b k).1, conjDirX_def, habs.2.2.1, ← conjDirX_def,
    ← (carIter_eq_conjDirIter hsym b (lanczosGrade A b)).1, hx_grade]

/-- At and beyond the Lanczos grade (`lanczosGrade A b ≤ k`), `carX A b k` equals the terminal
MinAres iterate `minaresX A b (lanczosGrade A b)`. -/
theorem carX_eq_minaresX_grade_of_grade_le {A : Matrix I I ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : lanczosGrade A b ≤ k) :
    carX A b k = minaresX A b (lanczosGrade A b) := by
  rw [carX_eq_inv_mul_of_grade_le hA hb hk, minaresX_eq_carX hA hb le_rfl,
    carX_eq_inv_mul_of_grade_le hA hb le_rfl]

/-- Step-update equivalence `\label{lem:prelim_car}` part (a) (`minares.tex:1527`): for SPD `A`,
`b ≠ 0`, and `k < lanczosGrade A b`, `ζ_{k+1} d_{k+1} = α_k p_k`. -/
theorem qrNZeta_smul_minaresD_eq_carAlpha_smul_carP {A : Matrix I I ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b) :
    qrNZeta A b k • minaresD A b k = carAlpha A b k • carP A b k := by
  rw [← minaresX_succ_sub, minaresX_eq_carX hA hb (Nat.succ_le_of_lt hk),
    minaresX_eq_carX hA hb hk.le, carX_succ, add_sub_cancel_left]

/-- Complete five-part `\label{lem:prelim_car}` (`minares.tex:1522–1533`) for SPD `A` and `b ≠ 0`:
(a) `ζ_{k+1} d_{k+1} = α_k p_k` for `k < lanczosGrade A b`, (b) `s_k = A r_k`, (c) `q_k = A p_k`,
(d) `t_k = A s_k`, and (e) `u_k = A q_k`. -/
theorem car_minares_prelim {A : Matrix I I ℝ} (hA : A.PosDef) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) (k : ℕ) :
    (k < lanczosGrade A b → qrNZeta A b k • minaresD A b k = carAlpha A b k • carP A b k) ∧
    carS A b k = A.toEuclideanLin (carR A b k) ∧
    carQ A b k = A.toEuclideanLin (carP A b k) ∧
    carT A b k = A.toEuclideanLin (carS A b k) ∧
    carU A b k = A.toEuclideanLin (carQ A b k) :=
  ⟨fun hk ↦ qrNZeta_smul_minaresD_eq_carAlpha_smul_carP hA hb hk, carS_eq_apply_carR A b k,
    carQ_eq_apply_carP A b k, carT_eq_apply_carS A b k, carU_eq_apply_carQ A b k⟩

end MinAresCarEquiv

/-! ### 4. Monotonicity of `MinAres` on SPD Systems -/

section MinAresMonotonicity

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Monotonicity of `MinAres` iterate norms on SPD systems:
`‖minaresX A b k₁‖ ≤ ‖minaresX A b k₂‖` for `k₁ ≤ k₂ ≤ lanczosGrade A b`. -/
theorem minaresX_norm_monotone_le_grade {A : Matrix I I ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ lanczosGrade A b) :
    ‖minaresX A b k₁‖ ≤ ‖minaresX A b k₂‖ := by
  rw [minaresX_eq_carX hA hb (hk₁₂.trans hk₂), minaresX_eq_carX hA hb hk₂]
  exact carX_norm_monotone hA b hk₁₂

/-- Antitonicity of `MinAres` Euclidean error norms on SPD systems: `‖A⁻¹ b - minaresX A b k₂‖ ≤
‖A⁻¹ b - minaresX A b k₁‖` for
`k₁ ≤ k₂ ≤ lanczosGrade A b`. -/
theorem minaresX_sub_star_norm_antitone_le_grade {A : Matrix I I ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ lanczosGrade A b) :
    ‖A⁻¹.toEuclideanLin b - minaresX A b k₂‖ ≤ ‖A⁻¹.toEuclideanLin b - minaresX A b k₁‖ := by
  rw [minaresX_eq_carX hA hb (hk₁₂.trans hk₂), minaresX_eq_carX hA hb hk₂]
  exact carX_sub_star_norm_antitone hA b hk₁₂

/-- Antitonicity of `MinAres` $A$-energy error norms on SPD systems: `‖A⁻¹ b - minaresX A b
k₂‖_A ≤ ‖A⁻¹ b - minaresX A b k₁‖_A`
for `k₁ ≤ k₂ ≤ lanczosGrade A b`. -/
theorem minaresX_sub_star_aEnergyNorm_antitone_le_grade {A : Matrix I I ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ lanczosGrade A b) :
    aEnergyNorm A (A⁻¹.toEuclideanLin b - minaresX A b k₂) ≤
      aEnergyNorm A (A⁻¹.toEuclideanLin b - minaresX A b k₁) := by
  rw [minaresX_eq_carX hA hb (hk₁₂.trans hk₂), minaresX_eq_carX hA hb hk₂]
  exact carX_sub_star_aEnergyNorm_antitone hA b hk₁₂

/-- Antitonicity of `MinAres` residual norms on SPD systems:
`‖minaresR A b k₂‖ ≤ ‖minaresR A b k₁‖` for `k₁ ≤ k₂ ≤ lanczosGrade A b`. -/
theorem minaresR_norm_antitone_le_grade {A : Matrix I I ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ lanczosGrade A b) :
    ‖minaresR A b k₂‖ ≤ ‖minaresR A b k₁‖ := by
  rw [minaresR_eq_carR hA hb (hk₁₂.trans hk₂), minaresR_eq_carR hA hb hk₂]
  exact carR_norm_antitone hA b hk₁₂

/-- Antitonicity of `MinAres` $A$-residual norms `‖A r_k‖` on SPD systems up to `lanczosGrade A b`.
-/
theorem minaresS_norm_antitone {A : Matrix I I ℝ} (hA : A.PosDef) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ lanczosGrade A b) :
    ‖A.toEuclideanLin (minaresR A b k₂)‖ ≤ ‖A.toEuclideanLin (minaresR A b k₁)‖ :=
  norm_A_minaresR_anti_of_mem_range (isSymm_of_posDef hA) hb (mem_range_of_posDef hA b) hk₁₂ hk₂

/-- Bundled monotonicity theorem for `MinAres` (`\label{theorem:monotonic_car}`,
`minares.tex:1631–1640`) on SPD systems `A x = b`: for `0 ≤ k₁ ≤ k₂ ≤ lanczosGrade A b`,
`‖x_k‖` increases monotonically while `‖A⁻¹ b - x_k‖`, `‖A⁻¹ b - x_k‖_A`, and `‖r_k‖` all
decrease monotonically. -/
theorem minares_monotonicity {A : Matrix I I ℝ} (hA : A.PosDef) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ lanczosGrade A b) :
    ‖minaresX A b k₁‖ ≤ ‖minaresX A b k₂‖ ∧
    ‖A⁻¹.toEuclideanLin b - minaresX A b k₂‖ ≤ ‖A⁻¹.toEuclideanLin b - minaresX A b k₁‖ ∧
    aEnergyNorm A (A⁻¹.toEuclideanLin b - minaresX A b k₂) ≤
      aEnergyNorm A (A⁻¹.toEuclideanLin b - minaresX A b k₁) ∧
    ‖minaresR A b k₂‖ ≤ ‖minaresR A b k₁‖ :=
  ⟨minaresX_norm_monotone_le_grade hA hb hk₁₂ hk₂,
    minaresX_sub_star_norm_antitone_le_grade hA hb hk₁₂ hk₂,
    minaresX_sub_star_aEnergyNorm_antitone_le_grade hA hb hk₁₂ hk₂,
    minaresR_norm_antitone_le_grade hA hb hk₁₂ hk₂⟩

end MinAresMonotonicity

/-! ### 5. Joint Intended-Domain `Fin 3` Witnesses -/

section FinThreeWitnesses

private def lp3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then x else if i = 1 then y else z)

private lemma lp3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    lp3 x₁ y₁ z₁ - lp3 x₂ y₂ z₂ = lp3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [lp3]

private lemma lp3_smul (c x y z : ℝ) : c • lp3 x y z = lp3 (c * x) (c * y) (c * z) := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [lp3]

private lemma lp3_inner (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪lp3 x₁ y₁ z₁, lp3 x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, lp3]; ring

private lemma lp3_norm_sq (x y z : ℝ) : ‖lp3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp3_inner]; ring

private lemma diag_apply_lp3 (d₀ d₁ d₂ x y z : ℝ) :
    (diagonal (fun i : Fin 3 ↦ if i = 0 then d₀ else if i = 1 then d₁ else d₂)).toEuclideanLin
        (lp3 x y z) =
      lp3 (d₀ * x) (d₁ * y) (d₂ * z) := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;> simp [lp3, toEuclideanLin, toLpLin_apply, mulVec_diagonal]

private lemma norm_lt_of_sq_lt {u v : EuclideanSpace ℝ (Fin 3)} (h : ‖u‖ ^ 2 < ‖v‖ ^ 2) :
    ‖u‖ < ‖v‖ := by
  nlinarith [norm_nonneg u, norm_nonneg v]

private lemma diag_grade_eq_three (d₀ d₁ d₂ : ℝ) (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) :
    let d : Fin 3 → ℝ := fun i ↦ if i = 0 then d₀ else if i = 1 then d₁ else d₂
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
    let b : EuclideanSpace ℝ (Fin 3) := lp3 1 1 1
    b ≠ 0 ∧ lanczosGrade A b = 3 := by
  intro d A b
  have hsym : A.IsSymm := diagonal_transpose d
  have hb : b ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [b, lp3] at h0
  have hpow : ∀ m : ℕ, (A.toEuclideanLin ^ m) b = lp3 (d₀ ^ m) (d₁ ^ m) (d₂ ^ m) := by
    intro m; induction m with
    | zero => simp [b]
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, diag_apply_lp3]; simp [pow_succ']
  have hli : LinearIndependent ℝ (fun j : Fin 3 ↦ (A.toEuclideanLin ^ (j : ℕ)) b) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congr_fun (congr_arg WithLp.ofLp hc) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp hc) 1
    have h2 := congr_fun (congr_arg WithLp.ofLp hc) 2
    simp only [Fin.sum_univ_three, hpow, lp3, WithLp.ofLp_zero, Pi.zero_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    have hdiff1 : (d₁ - d₀) * (c 1 + c 2 * (d₁ + d₀)) = 0 := by linear_combination h1 - h0
    have hdiff2 : (d₂ - d₀) * (c 1 + c 2 * (d₂ + d₀)) = 0 := by linear_combination h2 - h0
    have hl1 : c 1 + c 2 * (d₁ + d₀) = 0 :=
      (mul_eq_zero.mp hdiff1).resolve_left (sub_ne_zero.mpr h01.symm)
    have hl2 : c 1 + c 2 * (d₂ + d₀) = 0 :=
      (mul_eq_zero.mp hdiff2).resolve_left (sub_ne_zero.mpr h02.symm)
    have hc2 : c 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hl2 - hl1 : c 2 * (d₂ - d₁) = 0)).resolve_right
        (sub_ne_zero.mpr h12.symm)
    have hc1 : c 1 = 0 := by linear_combination hl1 - (d₁ + d₀) * hc2
    have hc0 : c 0 = 0 := by linear_combination h0 - d₀ * hc1 - d₀ ^ 2 * hc2
    intro j; fin_cases j <;> assumption
  refine ⟨hb, le_antisymm (by simpa using lanczosGrade_le_card hsym hb) ?_⟩
  rw [lanczosGrade_eq_finrank_krylovSubmodule hsym hb]
  calc 3 = Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun j : Fin 3 ↦ (A.toEuclideanLin ^ (j : ℕ)) b)) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
    _ ≤ Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin b) :=
        Submodule.finrank_mono (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦
          hj ▸ Module.End.pow_apply_mem_krylovSubmodule _ _ j)

/-- Concrete $3 \times 3$ SPD witness $A = \mathrm{diag}(1, 2, 5)$ and $b = (1, 1, 1)$ with full
Lanczos grade `3`: verifies `A.PosDef`, `b ≠ 0`, exact `MinAres` ↔ `cAr` equivalence for all
`k ≤ 3`, strict residual decrease `‖minaresR A b 1‖ < ‖minaresR A b 0‖`, and exact termination
`minaresR A b 3 = 0`. -/
theorem exists_minares_spd_fin_three_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      A.PosDef ∧
      b ≠ 0 ∧
      lanczosGrade A b = 3 ∧
      (∀ k ≤ 3, minaresX A b k = carX A b k) ∧
      ‖minaresR A b 1‖ < ‖minaresR A b 0‖ ∧
      minaresR A b 3 = 0 := by
  let d : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 5
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
  let b : EuclideanSpace ℝ (Fin 3) := lp3 1 1 1
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [d]
  have hsym := isSymm_of_posDef hA
  have hdiag := diag_grade_eq_three 1 2 5 (by norm_num) (by norm_num) (by norm_num)
  have hb : b ≠ 0 := hdiag.1
  have hgrade : lanczosGrade A b = 3 := hdiag.2
  have heq : ∀ k ≤ 3, minaresX A b k = carX A b k := fun k hk ↦
    minaresX_eq_carX hA hb (by omega)
  have hdec : ‖minaresR A b 1‖ < ‖minaresR A b 0‖ := by
    rw [minaresR_eq_carR hA hb (by omega), minaresR_eq_carR hA hb (by omega)]
    refine norm_lt_of_sq_lt ?_
    rw [show (1 : ℕ) = 0 + 1 from rfl]
    simp only [carR_succ, carR_zero, carQ_zero, carAlpha_def, carRho_def, carS_zero, carT_zero,
      carU_zero, b, A, d, diag_apply_lp3, lp3_inner, lp3_norm_sq, lp3_smul, lp3_sub]
    norm_num
  have hr3 : minaresR A b 3 = 0 := by
    have hrg := minaresR_grade_eq_zero_of_mem_range hsym hb (mem_range_of_posDef hA b)
    rwa [hgrade] at hrg
  exact ⟨A, b, hA, hb, hgrade, heq, hdec, hr3⟩

/-- Concrete singular rank-`2` symmetric matrix `A = diag(0, 1, 2)` witnessing both termination
regimes of `MinAres` on singular systems:
- consistent `b₁ = (0, 1, 1) ∈ range(A)`: `lanczosGrade A b₁ = 2`,
  `minaresX A b₁ ℓ₁ = A⁺ b₁`, and `minaresR A b₁ ℓ₁ = 0`;
- inconsistent `b₂ = (1, 1, 1) ∉ range(A)`: `lanczosGrade A b₂ = 3`, `ζ_{ℓ₂} = 0`,
  `A r_{ℓ₂ - 1} = 0`, and `r_{ℓ₂ - 1} ≠ 0` (Section 2.1 nullvector generation,
  `minares.tex:303`). -/
theorem exists_minares_singular_consistent_and_inconsistent_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b₁ b₂ : EuclideanSpace ℝ (Fin 3)),
      A.IsSymm ∧ ¬ IsUnit A ∧ A.rank = 2 ∧
      b₁ ≠ 0 ∧ b₁ ∈ LinearMap.range A.toEuclideanLin ∧ lanczosGrade A b₁ = 2 ∧
      minaresX A b₁ (lanczosGrade A b₁) = A.pinv.toEuclideanLin b₁ ∧
      minaresR A b₁ (lanczosGrade A b₁) = 0 ∧
      b₂ ≠ 0 ∧ b₂ ∉ LinearMap.range A.toEuclideanLin ∧ lanczosGrade A b₂ = 3 ∧
      qrNZeta A b₂ (lanczosGrade A b₂ - 1) = 0 ∧
      A.toEuclideanLin (minaresR A b₂ (lanczosGrade A b₂ - 1)) = 0 ∧
      minaresR A b₂ (lanczosGrade A b₂ - 1) ≠ 0 := by
  let d : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 2
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
  let b₁ : EuclideanSpace ℝ (Fin 3) := lp3 0 1 1
  let b₂ : EuclideanSpace ℝ (Fin 3) := lp3 1 1 1
  have hA : A.IsSymm := diagonal_transpose d
  have hns : ¬ IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, not_not]
    simp [Fin.prod_univ_three, d]
  have hrank : A.rank = 2 := by
    have hkrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hkrn
    have hker : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
      let e0 : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
      have hkeq : LinearMap.ker A.mulVecLin = Submodule.span ℝ {e0} := by
        refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
        · intro x hx
          rw [LinearMap.mem_ker, mulVecLin_apply] at hx
          have h1 := congr_fun hx 1
          have h2 := congr_fun hx 2
          simp only [A, mulVec_diagonal, d, Pi.zero_apply] at h1 h2
          norm_num at h1 h2
          rw [show x = x 0 • e0 from funext fun i ↦ by fin_cases i <;> simp [e0, h1, h2]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · rintro _ rfl
          change e0 ∈ LinearMap.ker A.mulVecLin
          rw [LinearMap.mem_ker, mulVecLin_apply]
          ext i; fin_cases i <;> simp [A, d, e0, mulVec_diagonal]
      rw [hkeq, finrank_span_singleton]
      exact fun h0 ↦ by have := congr_fun h0 0; simp [e0] at this
    change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 3 at hkrn
    omega
  have hb₁ : b₁ ≠ 0 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp [b₁, lp3] at h1
  have hb₁_range : b₁ ∈ LinearMap.range A.toEuclideanLin := by
    refine ⟨lp3 0 1 (1 / 2), ?_⟩
    rw [diag_apply_lp3]
    norm_num [b₁]
  have hgrade₁ : lanczosGrade A b₁ = 2 := by
    have hAb₁ : A.toEuclideanLin b₁ = lp3 0 1 2 := by rw [diag_apply_lp3]; norm_num
    have hAAb₁ : A.toEuclideanLin (A.toEuclideanLin b₁) =
        (3 : ℝ) • A.toEuclideanLin b₁ - (2 : ℝ) • b₁ := by
      dsimp only [b₁]; rw [hAb₁, diag_apply_lp3, lp3_smul, lp3_smul, lp3_sub]; norm_num
    let S := Submodule.span ℝ (Set.range ![b₁, A.toEuclideanLin b₁])
    have hpow_mem : ∀ m : ℕ, (A.toEuclideanLin ^ m) b₁ ∈ S := by
      intro m; induction m with
      | zero => exact Submodule.subset_span ⟨0, rfl⟩
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp]
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact S.add_mem hu hv)
          (fun c _ _ hu ↦ by rw [map_smul]; exact S.smul_mem c hu) ih
        rintro _ ⟨j, rfl⟩; fin_cases j
        · exact Submodule.subset_span ⟨1, rfl⟩
        · change A.toEuclideanLin (A.toEuclideanLin b₁) ∈ S
          rw [hAAb₁]
          exact S.sub_mem (S.smul_mem (3 : ℝ) (Submodule.subset_span ⟨1, rfl⟩))
            (S.smul_mem (2 : ℝ) (Submodule.subset_span ⟨0, rfl⟩))
    have hkrylov : Module.End.krylovSubmodule A.toEuclideanLin b₁ = S := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rw [Module.End.krylovSubmodule_def, Submodule.span_le]
        rintro _ ⟨m, rfl⟩; exact hpow_mem m
      · rintro _ ⟨j, rfl⟩; fin_cases j
        · exact Module.End.mem_krylovSubmodule_self _ _
        · simpa using Module.End.pow_apply_mem_krylovSubmodule A.toEuclideanLin b₁ 1
    have hli₁ : LinearIndependent ℝ ![b₁, A.toEuclideanLin b₁] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h1 := congr_fun (congr_arg WithLp.ofLp hc) 1
      have h2 := congr_fun (congr_arg WithLp.ofLp hc) 2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hAb₁,
        WithLp.ofLp_zero, Pi.zero_apply] at h1 h2
      simp only [b₁, lp3] at h1 h2; norm_num at h1 h2
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro j; fin_cases j <;> assumption
    rw [lanczosGrade_eq_finrank_krylovSubmodule hA hb₁, hkrylov, finrank_span_eq_card hli₁,
      Fintype.card_fin]
  have hb₂_not_range : b₂ ∉ LinearMap.range A.toEuclideanLin := by
    rintro ⟨x, hx⟩
    have h0 := congr_fun (congr_arg WithLp.ofLp hx) 0
    simp [A, d, b₂, lp3, toEuclideanLin, toLpLin_apply, mulVec_diagonal] at h0
  have ⟨hb₂, hgrade₂⟩ : b₂ ≠ 0 ∧ lanczosGrade A b₂ = 3 :=
    diag_grade_eq_three 0 1 2 (by norm_num) (by norm_num) (by norm_num)
  have hz₂ := qrNZeta_grade_eq_zero_and_A_minaresR_pred_grade_eq_zero hA hb₂ hb₂_not_range
  exact ⟨A, b₁, b₂, hA, hns, hrank, hb₁, hb₁_range, hgrade₁,
    minaresX_grade_eq_pinv_of_mem_range hA hb₁ hb₁_range,
    minaresR_grade_eq_zero_of_mem_range hA hb₁ hb₁_range,
    hb₂, hb₂_not_range, hgrade₂, hz₂.1, hz₂.2,
    minaresR_ne_zero_of_not_mem_range A hb₂_not_range (lanczosGrade A b₂ - 1)⟩

end FinThreeWitnesses

/-! ### 6. Genuine `Fin 3` SPD Counterexample for Algorithm 4.1 (`k ≥ 3`, `minares.tex:1025–1040`)
-/

section AlgMinaresStepThreeErrata

private def sm3 : Matrix (Fin 3) (Fin 3) ℝ := !![(4 : ℝ), 3, 0; 3, 6, 4; 0, 4, 5]
private def sb3 : EuclideanSpace ℝ (Fin 3) := lp3 1 0 0

private lemma sm3_isSymm : sm3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sm3]

private lemma sm3_posDef : sm3.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨sm3_isSymm, fun x hx ↦ ?_⟩
  have h60 : 60 * dotProduct (star x) (sm3 *ᵥ x) =
      15 * (4 * x 0 + 3 * x 1) ^ 2 + (15 * x 1 + 16 * x 2) ^ 2 + 44 * x 2 ^ 2 := by
    simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, sm3]; ring
  have hnn : 0 ≤ dotProduct (star x) (sm3 *ᵥ x) := by
    nlinarith only [h60, sq_nonneg (4 * x 0 + 3 * x 1),
      sq_nonneg (15 * x 1 + 16 * x 2), sq_nonneg (x 2)]
  refine lt_of_le_of_ne hnn fun h0 ↦ hx (funext fun i ↦ ?_)
  rw [← h0, mul_zero] at h60
  have hx2 : x 2 = 0 := by
    nlinarith only [h60, sq_nonneg (4 * x 0 + 3 * x 1),
      sq_nonneg (15 * x 1 + 16 * x 2), sq_nonneg (x 2)]
  have hx1 : x 1 = 0 := by
    rw [hx2] at h60; nlinarith only [h60, sq_nonneg (4 * x 0 + 3 * x 1)]
  have hx0 : x 0 = 0 := by rw [hx2, hx1] at h60; nlinarith only [h60]
  fin_cases i <;> assumption

private lemma sm3_sb3_ne_zero : sb3 ≠ 0 := fun h ↦ by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [sb3, lp3] at h0

private lemma sm3_sb3_norm : ‖sb3‖ = 1 := by
  have hsq : ‖sb3‖ ^ 2 = 1 := by rw [sb3, lp3_norm_sq]; norm_num
  nlinarith only [hsq, norm_nonneg sb3]

private lemma sm3_apply_lp3 (x y z : ℝ) :
    sm3.toEuclideanLin (lp3 x y z) =
      lp3 (4 * x + 3 * y) (3 * x + 6 * y + 4 * z) (4 * y + 5 * z) := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;>
    simp [sm3, lp3, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_three]

private lemma sm3_lanczos_vals :
    lanczosAlpha sm3 sb3 0 = 4 ∧ lanczosBeta sm3 sb3 1 = 3 ∧
    lanczosAlpha sm3 sb3 1 = 6 ∧ lanczosBeta sm3 sb3 2 = 4 ∧
    lanczosAlpha sm3 sb3 2 = 5 ∧ lanczosGrade sm3 sb3 = 3 := by
  have hv0 : lanczosV sm3 sb3 0 = lp3 1 0 0 := by
    rw [lanczosV_zero, sm3_sb3_norm, inv_one, one_smul]; rfl
  have hq0 : lanczosStepQ sm3 (lanczosInit sb3) = lp3 4 3 0 := by
    rw [lanczosStepQ_def, lanczosInit_vCurr, lanczosInit_vPrev, sm3_sb3_norm, inv_one, one_smul,
      smul_zero, sub_zero, show sb3 = lp3 1 0 0 from rfl, sm3_apply_lp3]; norm_num
  have ha0 : lanczosAlpha sm3 sb3 0 = 4 := by
    rw [lanczosAlpha_def, lanczosIter_zero, lanczosStepAlpha_def, lanczosInit_vCurr, sm3_sb3_norm,
      inv_one, one_smul, hq0, show sb3 = lp3 1 0 0 from rfl, lp3_inner]; norm_num
  have hw0 : lanczosStepW sm3 (lanczosInit sb3) = lp3 0 3 0 := by
    rw [lanczosStepW_def, hq0, ← lanczosIter_zero sm3 sb3, ← lanczosAlpha_def, ha0,
      lanczosIter_zero, lanczosInit_vCurr, sm3_sb3_norm, inv_one, one_smul,
      show sb3 = lp3 1 0 0 from rfl, lp3_smul, lp3_sub]; norm_num
  have hb1 : lanczosBeta sm3 sb3 1 = 3 := by
    rw [lanczosBeta_succ, lanczosIter_zero, hw0]
    have hsq : ‖lp3 0 3 0‖ ^ 2 = 9 := by rw [lp3_norm_sq]; norm_num
    nlinarith [norm_nonneg (lp3 0 3 0)]
  have hv1 : lanczosV sm3 sb3 1 = lp3 0 1 0 := by
    rw [lanczosV_succ, hb1, lanczosIter_zero, hw0, lp3_smul]; norm_num
  have hq1 : lanczosStepQ sm3 (lanczosIter sm3 sb3 1) = lp3 0 6 4 := by
    rw [lanczosStepQ_def, ← lanczosV_def, hv1, lanczosIter_succ_vPrev, hv0,
      ← lanczosBeta_def, hb1, sm3_apply_lp3, lp3_smul, lp3_sub]; norm_num
  have ha1 : lanczosAlpha sm3 sb3 1 = 6 := by
    rw [lanczosAlpha_def, lanczosStepAlpha_def, ← lanczosV_def, hv1, hq1, lp3_inner]; norm_num
  have hw1 : lanczosStepW sm3 (lanczosIter sm3 sb3 1) = lp3 0 0 4 := by
    rw [lanczosStepW_def, hq1, ← lanczosAlpha_def, ha1, ← lanczosV_def, hv1,
      lp3_smul, lp3_sub]; norm_num
  have hb2 : lanczosBeta sm3 sb3 2 = 4 := by
    rw [lanczosBeta_succ, hw1]
    have hsq : ‖lp3 0 0 4‖ ^ 2 = 16 := by rw [lp3_norm_sq]; norm_num
    nlinarith [norm_nonneg (lp3 0 0 4)]
  have hv2 : lanczosV sm3 sb3 2 = lp3 0 0 1 := by
    rw [lanczosV_succ, hb2, hw1, lp3_smul]; norm_num
  have hq2 : lanczosStepQ sm3 (lanczosIter sm3 sb3 2) = lp3 0 0 5 := by
    rw [lanczosStepQ_def, ← lanczosV_def, hv2, lanczosIter_succ_vPrev, hv1,
      ← lanczosBeta_def, hb2, sm3_apply_lp3, lp3_smul, lp3_sub]; norm_num
  have ha2 : lanczosAlpha sm3 sb3 2 = 5 := by
    rw [lanczosAlpha_def, lanczosStepAlpha_def, ← lanczosV_def, hv2, hq2, lp3_inner]; norm_num
  have hpos := lanczosGrade_pos sm3_isSymm sm3_sb3_ne_zero
  have hle : lanczosGrade sm3 sb3 ≤ 3 := by
    simpa using lanczosGrade_le_card sm3_isSymm sm3_sb3_ne_zero
  have h1 : lanczosGrade sm3 sb3 ≠ 1 := fun hg ↦ by
    have h0 := lanczosBeta_grade sm3_isSymm sm3_sb3_ne_zero; rw [hg] at h0; linarith
  have h2 : lanczosGrade sm3 sb3 ≠ 2 := fun hg ↦ by
    have h0 := lanczosBeta_grade sm3_isSymm sm3_sb3_ne_zero; rw [hg] at h0; linarith
  exact ⟨ha0, hb1, ha1, hb2, ha2, by omega⟩

private lemma sm3_qrt_vals :
    qrTLambda sm3 sb3 0 = 5 ∧ qrTCos sm3 sb3 0 = 4 / 5 ∧ qrTSin sm3 sb3 0 = 3 / 5 ∧
    qrTGamma sm3 sb3 0 = 6 ∧ qrTEps sm3 sb3 0 = 12 / 5 ∧
    qrTLambda sm3 sb3 1 = 5 ∧ qrTCos sm3 sb3 1 = -3 / 5 ∧ qrTSin sm3 sb3 1 = 4 / 5 ∧
    qrTGamma sm3 sb3 1 = 148 / 25 ∧ qrTLambda sm3 sb3 2 = 11 / 25 := by
  obtain ⟨ha0, hb1, ha1, hb2, ha2, hgrade⟩ := sm3_lanczos_vals
  have hlam0 : qrTLambda sm3 sb3 0 = 5 := by
    rw [qrTLambda_eq_sqrt, qrTLambdaBar_zero, ha0, hb1,
      show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc0 : qrTCos sm3 sb3 0 = 4 / 5 := by
    rw [qrTCos_eq_div (by rw [hlam0]; norm_num), qrTLambdaBar_zero, ha0, hlam0]
  have hs0 : qrTSin sm3 sb3 0 = 3 / 5 := by
    rw [qrTSin_eq_div (by rw [hlam0]; norm_num), hb1, hlam0]
  have hg0 : qrTGamma sm3 sb3 0 = 6 := by
    rw [qrTGamma_def, hc0, hs0, qrTGammaBar_zero, hb1, ha1]; norm_num
  have he0 : qrTEps sm3 sb3 0 = 12 / 5 := by rw [qrTEps_def, hs0, hb2]; norm_num
  have hlb1 : qrTLambdaBar sm3 sb3 1 = -3 := by
    rw [qrTLambdaBar_succ, hs0, hc0, qrTGammaBar_zero, hb1, ha1]; norm_num
  have hgb1 : qrTGammaBar sm3 sb3 1 = -16 / 5 := by rw [qrTGammaBar_succ, hc0, hb2]; norm_num
  have hlam1 : qrTLambda sm3 sb3 1 = 5 := by
    rw [qrTLambda_eq_sqrt, hlb1, hb2,
      show (-3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc1 : qrTCos sm3 sb3 1 = -3 / 5 := by
    rw [qrTCos_eq_div (by rw [hlam1]; norm_num), hlb1, hlam1]
  have hs1 : qrTSin sm3 sb3 1 = 4 / 5 := by
    rw [qrTSin_eq_div (by rw [hlam1]; norm_num), hb2, hlam1]
  have hg1 : qrTGamma sm3 sb3 1 = 148 / 25 := by
    rw [qrTGamma_def, hc1, hs1, hgb1, ha2]; norm_num
  have hlb2 : qrTLambdaBar sm3 sb3 2 = 11 / 25 := by
    rw [qrTLambdaBar_succ, hs1, hc1, hgb1, ha2]; norm_num
  have hlam2 : qrTLambda sm3 sb3 2 = 11 / 25 := by
    rw [qrTLambda_eq_abs_of_succ_eq_grade sm3_isSymm sm3_sb3_ne_zero (by rw [hgrade]), hlb2]
    norm_num
  exact ⟨hlam0, hc0, hs0, hg0, he0, hlam1, hc1, hs1, hg1, hlam2⟩

private lemma sm3_qrn_vals :
    0 < qrNMuBarBar sm3 sb3 0 ∧ qrNMuBarBar sm3 sb3 0 ^ 2 = 61 ∧
    qrNCos1 sm3 sb3 0 = 5 / qrNMuBarBar sm3 sb3 0 ∧
    qrNSin1 sm3 sb3 0 = 6 / qrNMuBarBar sm3 sb3 0 ∧
    0 < qrNMu sm3 sb3 0 ∧ qrNMu sm3 sb3 0 ^ 2 = 1669 / 25 ∧
    qrNCos2 sm3 sb3 0 = qrNMuBarBar sm3 sb3 0 / qrNMu sm3 sb3 0 ∧
    qrNSin2 sm3 sb3 0 = (12 / 5) / qrNMu sm3 sb3 0 ∧
    qrNPhi sm3 sb3 0 = (5526 / 125) / qrNMu sm3 sb3 0 ∧
    0 < qrNMu sm3 sb3 1 ∧ qrNMu sm3 sb3 1 ^ 2 < 32 ∧
    qrNCos1 sm3 sb3 1 < 0 ∧ qrNSin1 sm3 sb3 1 < 0 ∧
    qrNRho sm3 sb3 0 = (132 / 125) / qrNMu sm3 sb3 0 ∧
    qrNPhi sm3 sb3 1 = ((7228 / 25) * (11 / 25)) /
      (qrNMu sm3 sb3 1 * qrNMu sm3 sb3 0 ^ 2) := by
  obtain ⟨_, _, _, _, _, hgrade⟩ := sm3_lanczos_vals
  obtain ⟨hlam0, _, _, hg0, he0, hlam1, _, _, hg1, hlam2⟩ := sm3_qrt_vals
  have hmubb0_pos : 0 < qrNMuBarBar sm3 sb3 0 := by
    rw [qrNMuBarBar_def]; exact symOrthoRadius_pos (Or.inl (by simp [hlam0]))
  have hmubb0_sq : qrNMuBarBar sm3 sb3 0 ^ 2 = 61 := by
    rw [qrNMuBarBar_def, symOrthoRadius_def, Real.sq_sqrt (by positivity), qrNMuBar_zero,
      qrNGammaHat_zero, hlam0, hg0]; norm_num
  have hct0 : qrNCos1 sm3 sb3 0 = 5 / qrNMuBarBar sm3 sb3 0 := by
    rw [qrNCos1_def, symOrthoCos_eq_div (Or.inl (by simp [hlam0])), ← symOrthoRadius_def,
      ← qrNMuBarBar_def, qrNMuBar_zero, hlam0]
  have hst0 : qrNSin1 sm3 sb3 0 = 6 / qrNMuBarBar sm3 sb3 0 := by
    rw [qrNSin1_def, symOrthoSin_eq_div (Or.inl (by simp [hlam0])), ← symOrthoRadius_def,
      ← qrNMuBarBar_def, qrNGammaHat_zero, hg0]
  have hmu0_eq : qrNMu sm3 sb3 0 = qrNMuStep sm3 sb3 0 :=
    qrNMu_of_ne_grade sm3 sb3 (by rw [hgrade]; omega)
  have hmu0_pos : 0 < qrNMu sm3 sb3 0 :=
    qrNMu_pos_of_succ_lt_grade sm3_isSymm sm3_sb3_ne_zero (by rw [hgrade]; omega)
  have hmu0_sq : qrNMu sm3 sb3 0 ^ 2 = 1669 / 25 := by
    rw [hmu0_eq, qrNMuStep_def, symOrthoRadius_def, Real.sq_sqrt (by positivity), hmubb0_sq, he0]
    norm_num
  have hct1 : qrNCos2 sm3 sb3 0 = qrNMuBarBar sm3 sb3 0 / qrNMu sm3 sb3 0 := by
    rw [qrNCos2_def, symOrthoCos_eq_div (Or.inl hmubb0_pos.ne'), ← symOrthoRadius_def,
      ← qrNMuStep_def, hmu0_eq]
  have hst1 : qrNSin2 sm3 sb3 0 = (12 / 5) / qrNMu sm3 sb3 0 := by
    rw [qrNSin2_def, symOrthoSin_eq_div (Or.inl hmubb0_pos.ne'), ← symOrthoRadius_def,
      ← qrNMuStep_def, hmu0_eq, he0]
  have hphb0 : qrNPhiBar sm3 sb3 0 = 30 / qrNMuBarBar sm3 sb3 0 := by
    rw [qrNPhiBar_def, hst0, qrNLambdaHat_one, hlam1]; ring
  have hphi0 : qrNPhi sm3 sb3 0 = (5526 / 125) / qrNMu sm3 sb3 0 := by
    rw [qrNPhi_def, hct1, hst1, hphb0, hg1]
    field_simp [hmubb0_pos.ne', hmu0_pos.ne']; norm_num
  have hmub1 : qrNMuBar sm3 sb3 1 = -25 / qrNMuBarBar sm3 sb3 0 := by
    rw [qrNMuBar_succ, hct0, qrNLambdaHat_one, hlam1]; ring
  have hgmh1 : qrNGammaHat sm3 sb3 1 =
      -(7228 / 25) / (qrNMuBarBar sm3 sb3 0 * qrNMu sm3 sb3 0) := by
    rw [qrNGammaHat_succ, hst1, hct1, hphb0, hg1]
    field_simp [hmubb0_pos.ne', hmu0_pos.ne']; rw [hmubb0_sq]; norm_num
  have hmu1_eq : qrNMu sm3 sb3 1 = qrNMuBarBar sm3 sb3 1 :=
    qrNMu_eq_qrNMuBarBar_of_add_two_eq_grade sm3_isSymm sm3_sb3_ne_zero (by rw [hgrade])
  have hmu1_pos : 0 < qrNMu sm3 sb3 1 :=
    qrNMu_pos_of_succ_lt_grade sm3_isSymm sm3_sb3_ne_zero (by rw [hgrade]; omega)
  have hmu1_sq_lt : qrNMu sm3 sb3 1 ^ 2 < 32 := by
    have hsq : qrNMu sm3 sb3 1 ^ 2 = qrNMuBar sm3 sb3 1 ^ 2 + qrNGammaHat sm3 sb3 1 ^ 2 := by
      rw [hmu1_eq, qrNMuBarBar_def, symOrthoRadius_def, Real.sq_sqrt (by positivity)]
    rw [hsq, hmub1, hgmh1]
    field_simp [hmubb0_pos.ne', hmu0_pos.ne']
    rw [hmubb0_sq, hmu0_sq]; norm_num
  have hmub1_neg : qrNMuBar sm3 sb3 1 < 0 := by
    rw [hmub1]; exact div_neg_of_neg_of_pos (by norm_num) hmubb0_pos
  have hgmh1_neg : qrNGammaHat sm3 sb3 1 < 0 := by
    rw [hgmh1]; exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hmubb0_pos hmu0_pos)
  have hct2_neg : qrNCos1 sm3 sb3 1 < 0 := by
    rw [qrNCos1_def, symOrthoCos_eq_div (Or.inl hmub1_neg.ne), ← symOrthoRadius_def,
      ← qrNMuBarBar_def, ← hmu1_eq]
    exact div_neg_of_neg_of_pos hmub1_neg hmu1_pos
  have hst2_eq : qrNSin1 sm3 sb3 1 = qrNGammaHat sm3 sb3 1 / qrNMu sm3 sb3 1 := by
    rw [qrNSin1_def, symOrthoSin_eq_div (Or.inr hgmh1_neg.ne), ← symOrthoRadius_def,
      ← qrNMuBarBar_def, ← hmu1_eq]
  have hst2_neg : qrNSin1 sm3 sb3 1 < 0 := by
    rw [hst2_eq]; exact div_neg_of_neg_of_pos hgmh1_neg hmu1_pos
  have hrho0 : qrNRho sm3 sb3 0 = (132 / 125) / qrNMu sm3 sb3 0 := by
    rw [qrNRho_def, hst1, hlam2]; ring
  have hlh2 : qrNLambdaHat sm3 sb3 2 = -(11 / 25) * qrNMuBarBar sm3 sb3 0 / qrNMu sm3 sb3 0 := by
    rw [qrNLambdaHat_add_two, hct1, hlam2]; ring
  have hphi1_eq : qrNPhi sm3 sb3 1 = ((7228 / 25) * (11 / 25)) /
      (qrNMu sm3 sb3 1 * qrNMu sm3 sb3 0 ^ 2) := by
    rw [qrNPhi_eq_qrNPhiBar_of_add_two_eq_grade sm3_isSymm sm3_sb3_ne_zero (by rw [hgrade]),
      qrNPhiBar_def, hst2_eq, hgmh1, hlh2]
    field_simp [hmubb0_pos.ne', hmu0_pos.ne', hmu1_pos.ne']
  exact ⟨hmubb0_pos, hmubb0_sq, hct0, hst0, hmu0_pos, hmu0_sq, hct1, hst1, hphi0,
    hmu1_pos, hmu1_sq_lt, hct2_neg, hst2_neg, hrho0, hphi1_eq⟩

/-- Genuine $3 \times 3$ SPD counterexample for Algorithm 4.1 (`\label{alg:minares}`, `k ≥ 3`
branch): at `k = 3`,
1. $\delta_3 \ne 0$ and replacing $\delta_3$ with $0$ in lines `1025–1027` (which evaluate
   $\bar{\bar{\psi}}_2, \hat{c}_3, \hat{s}_3$ before line `1030` defines $\delta_3$) changes
   $\bar{\bar{\psi}}_2$;
2. step-2 provisional $\bar{\tau}_2$, stale $\bar{\bar{\tau}}_1$, and step-3 $\bar{\bar{\tau}}_2$
   are pairwise distinct (`minares.tex:1039` uses $\bar{\tau}_{k-1}$ for $\bar{\bar{\tau}}_{k-1}$);
3. substituting $\bar{\tau}_2$ for $\bar{\bar{\tau}}_2$ (`minares.tex:1040, 1241`) violates
   $\hat{L}_3 t_3 = z_3$ and $\|r_3\|$. -/
theorem exists_alg_minares_step_three_discrepancies :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      A.PosDef ∧ b ≠ 0 ∧ lanczosGrade A b = 3 ∧
      lqDelta A b 2 ≠ 0 ∧
      symOrthoRadius (lqPsiBar A b 1) 0 ≠ lqPsiBarBar A b 1 ∧
      lqTauBar A b 1 ≠ lqTauBarBar A b 1 ∧
      lqTauBarBar A b 0 ≠ lqTauBarBar A b 1 ∧
      (let tauBar3Paper :=
         (lqXi A b 2 - lqThetaBar A b 1 * lqTauBar A b 1) / lqPsiBar A b 2
       let tPaper : EuclideanSpace ℝ (Fin 3) :=
         WithLp.toLp 2 fun i : Fin 3 ↦
           if (i : ℕ) = 0 then lqTau A b 0
           else if (i : ℕ) = 1 then lqTauBarBar A b 1 else tauBar3Paper
       (lqL A b 3).toEuclideanLin (lqTVec A b 3) = qrNZ A b 3 ∧
       (lqL A b 3).toEuclideanLin tPaper ≠ qrNZ A b 3 ∧
       ‖minaresR A b 3‖ =
         Real.sqrt ((lqPiBarBar A b 1 - lqTauBarBar A b 1) ^ 2 +
           (lqPiBar A b 2 - lqTauBar A b 2) ^ 2 + qrTChiBar A b 3 ^ 2) ∧
       ‖minaresR A b 3‖ ≠
         Real.sqrt ((lqPiBarBar A b 1 - lqTauBarBar A b 1) ^ 2 +
           (lqPiBar A b 2 - tauBar3Paper) ^ 2 + qrTChiBar A b 3 ^ 2)) := by
  obtain ⟨ha0, hb1, _, _, _, hgrade⟩ := sm3_lanczos_vals
  obtain ⟨hmubb0_pos, _, hct0, hst0, hmu0_pos, hmu0_sq, hct1, hst1, hphi0,
    hmu1_pos, hmu1_sq_lt, hct2_neg, hst2_neg, hrho0, hphi1_eq⟩ := sm3_qrn_vals
  have hrange : sb3 ∈ LinearMap.range sm3.toEuclideanLin := mem_range_of_posDef sm3_posDef sb3
  have hU3 : IsUnit (qrNU sm3 sb3 3) := by
    have h := (isUnit_qrNU_grade_iff_mem_range sm3_isSymm sm3_sb3_ne_zero).mpr hrange
    rwa [hgrade] at h
  have hphi0_pos : 0 < qrNPhi sm3 sb3 0 := by rw [hphi0]; positivity
  have hrho0_pos : 0 < qrNRho sm3 sb3 0 := by rw [hrho0]; positivity
  have hphi1_pos : 0 < qrNPhi sm3 sb3 1 := by rw [hphi1_eq]; positivity
  have hpbb0_pos : 0 < lqPsiBarBar sm3 sb3 0 := lqPsiBarBar_pos_of_le (by omega) hU3
  have hpbb0_sq_ge : 1669 / 25 ≤ lqPsiBarBar sm3 sb3 0 ^ 2 := by
    rw [lqPsiBarBar_zero, symOrthoRadius_def, Real.sq_sqrt (by positivity), hmu0_sq]
    linarith only [sq_nonneg (qrNPhi sm3 sb3 0)]
  have hps0_pos : 0 < lqPsi sm3 sb3 0 := lqPsi_pos_of_le (by omega) hU3
  have hch0_pos : 0 < lqCosSub sm3 sb3 0 := by
    rw [lqCosSub_def, lqPsiBar_zero, lqDelta_one, symOrthoCos_eq_div (Or.inl hmu0_pos.ne'),
      ← symOrthoRadius_def, ← lqPsiBarBar_zero]
    exact div_pos hmu0_pos hpbb0_pos
  have hsh0_eq : lqSinSub sm3 sb3 0 = qrNPhi sm3 sb3 0 / lqPsiBarBar sm3 sb3 0 := by
    rw [lqSinSub_def, lqPsiBar_zero, lqDelta_one, symOrthoSin_eq_div (Or.inl hmu0_pos.ne'),
      ← symOrthoRadius_def, ← lqPsiBarBar_zero]
  have hthb0_pos : 0 < lqThetaBar sm3 sb3 0 := by
    rw [lqThetaBar_zero, hsh0_eq]; exact mul_pos (div_pos hphi0_pos hpbb0_pos) hmu1_pos
  have hpsb1_neg : lqPsiBar sm3 sb3 1 < 0 := by
    rw [lqPsiBar_one]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hch0_pos) hmu1_pos
  have hch2_eq : lqCosRho sm3 sb3 0 = lqPsiBarBar sm3 sb3 0 / lqPsi sm3 sb3 0 := by
    rw [lqCosRho_def, symOrthoCos_eq_div (Or.inl hpbb0_pos.ne'), ← symOrthoRadius_def, ← lqPsi_def]
  have hsh2_eq : lqSinRho sm3 sb3 0 = qrNRho sm3 sb3 0 / lqPsi sm3 sb3 0 := by
    rw [lqSinRho_def, symOrthoSin_eq_div (Or.inl hpbb0_pos.ne'), ← symOrthoRadius_def, ← lqPsi_def]
  have hch2_pos : 0 < lqCosRho sm3 sb3 0 := by rw [hch2_eq]; exact div_pos hpbb0_pos hps0_pos
  have hsh2_pos : 0 < lqSinRho sm3 sb3 0 := by rw [hsh2_eq]; exact div_pos hrho0_pos hps0_pos
  have hth0_pos : 0 < lqTheta sm3 sb3 0 := by
    rw [lqTheta_def]; exact add_pos (mul_pos hch2_pos hthb0_pos) (mul_pos hsh2_pos hphi1_pos)
  have hdl2_neg : lqDelta sm3 sb3 2 < 0 := by
    have hexpr : lqPsi sm3 sb3 0 * lqPsiBarBar sm3 sb3 0 * qrNMu sm3 sb3 1 * qrNMu sm3 sb3 0 ^ 2 *
        lqDelta sm3 sb3 2 =
        (132 / 125) * (5526 / 125) * qrNMu sm3 sb3 1 ^ 2 -
          lqPsiBarBar sm3 sb3 0 ^ 2 * ((7228 / 25) * (11 / 25)) := by
      rw [lqDelta_add_two, hsh2_eq, hch2_eq, lqThetaBar_zero, hsh0_eq, hrho0, hphi0, hphi1_eq]
      field_simp [hps0_pos.ne', hpbb0_pos.ne', hmu1_pos.ne', hmu0_pos.ne']
    have hneg_rhs : (132 / 125 : ℝ) * (5526 / 125) * qrNMu sm3 sb3 1 ^ 2 -
        lqPsiBarBar sm3 sb3 0 ^ 2 * ((7228 / 25) * (11 / 25)) < 0 := by
      nlinarith only [hmu1_sq_lt, hpbb0_sq_ge]
    have hden_pos : 0 < lqPsi sm3 sb3 0 * lqPsiBarBar sm3 sb3 0 * qrNMu sm3 sb3 1 *
        qrNMu sm3 sb3 0 ^ 2 := by positivity
    rw [← hexpr] at hneg_rhs
    exact (mul_neg_iff.mp hneg_rhs).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hden_pos.not_gt)
  have hpbb1_pos : 0 < lqPsiBarBar sm3 sb3 1 := lqPsiBarBar_pos_of_le (by omega) hU3
  have hrad_ne : symOrthoRadius (lqPsiBar sm3 sb3 1) 0 ≠ lqPsiBarBar sm3 sb3 1 := by
    intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [lqPsiBarBar_def, symOrthoRadius_def, symOrthoRadius_def, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)] at hsq
    nlinarith only [hsq, sq_pos_of_ne_zero hdl2_neg.ne]
  have hzbb1_pos : 0 < qrNZetaBarBar sm3 sb3 1 := by
    rw [qrNZetaBarBar_succ, qrNZetaBarBar_zero, qrNZetaBar_one, lanczosBeta_zero, sm3_sb3_norm,
      ha0, hb1, hct0, hst0]
    have h9 : (6 / qrNMuBarBar sm3 sb3 0) * (1 * 4) -
        (5 / qrNMuBarBar sm3 sb3 0) * (1 * 3) = 9 / qrNMuBarBar sm3 sb3 0 := by ring
    rw [h9]; exact div_pos (by norm_num) hmubb0_pos
  have hzb2_pos : 0 < qrNZetaBar sm3 sb3 2 := by
    have hzr0_pos : 0 < qrNZetaRing sm3 sb3 0 := by
      rw [qrNZetaRing_def, qrNZetaBarBar_zero, qrNZetaBar_one, lanczosBeta_zero, sm3_sb3_norm,
        ha0, hb1, hct0, hst0]
      positivity
    rw [qrNZetaBar_add_two, hst1]; positivity
  have hz0_pos : 0 < qrNZeta sm3 sb3 0 := by
    have hzr0_pos : 0 < qrNZetaRing sm3 sb3 0 := by
      rw [qrNZetaRing_def, qrNZetaBarBar_zero, qrNZetaBar_one, lanczosBeta_zero, sm3_sb3_norm,
        ha0, hb1, hct0, hst0]
      positivity
    rw [qrNZeta_of_ne_grade sm3 sb3 (by rw [hgrade]; omega), qrNZetaStep_def, hct1]; positivity
  have hz1_neg : qrNZeta sm3 sb3 1 < 0 := by
    rw [qrNZeta_eq_qrNZetaRing_of_add_two_eq_grade sm3_isSymm sm3_sb3_ne_zero (by rw [hgrade]),
      qrNZetaRing_def]
    exact add_neg (mul_neg_of_neg_of_pos hct2_neg hzbb1_pos)
      (mul_neg_of_neg_of_pos hst2_neg hzb2_pos)
  have htbb0_pos : 0 < lqTauBarBar sm3 sb3 0 := by
    rw [lqTauBarBar_zero, lqXi_zero]; exact div_pos hz0_pos hpbb0_pos
  have ht0_pos : 0 < lqTau sm3 sb3 0 := by
    rw [lqTau_def]; exact div_pos (mul_pos htbb0_pos hpbb0_pos) hps0_pos
  have htb1_pos : 0 < lqTauBar sm3 sb3 1 := by
    rw [lqTauBar_succ, lqXi_one]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (lt_trans hz1_neg (mul_pos hthb0_pos htbb0_pos)))
      hpsb1_neg
  have htbb1_neg : lqTauBarBar sm3 sb3 1 < 0 := by
    rw [lqTauBarBar_succ, lqXi_one]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_trans hz1_neg (mul_pos hth0_pos ht0_pos)))
      hpbb1_pos
  have hmu2_ne : qrNMu sm3 sb3 2 ≠ 0 := (isUnit_qrNU_iff sm3 sb3 3).mp hU3 2
  have hthb1_ne : lqThetaBar sm3 sb3 1 ≠ 0 := by
    rw [lqThetaBar_def, lqEta_add_two, lqSinSub_def, symOrthoSin_eq_div (Or.inr hdl2_neg.ne),
      ← symOrthoRadius_def, ← lqPsiBarBar_def]
    exact mul_ne_zero (div_ne_zero hdl2_neg.ne hpbb1_pos.ne')
      (mul_ne_zero (neg_ne_zero.mpr hch2_pos.ne') hmu2_ne)
  have hpsb2_ne : lqPsiBar sm3 sb3 2 ≠ 0 := lqPsiBar_ne_zero_of_isUnit_qrNU sm3 sb3 hU3
  have htau3_ne : (lqXi sm3 sb3 2 - lqThetaBar sm3 sb3 1 * lqTauBar sm3 sb3 1) /
      lqPsiBar sm3 sb3 2 ≠ lqTauBar sm3 sb3 2 := by
    rw [lqTauBar_succ sm3 sb3 1]; intro heq
    have hnum := (div_left_inj₀ hpsb2_ne).mp heq
    exact (htbb1_neg.trans htb1_pos).ne (mul_left_cancel₀ hthb1_ne (by linarith only [hnum])).symm
  have hr3_zero : ‖minaresR sm3 sb3 3‖ = 0 := by
    have h0 := minaresR_grade_eq_zero_of_mem_range sm3_isSymm sm3_sb3_ne_zero hrange
    rw [hgrade] at h0; rw [h0, norm_zero]
  have hr3_rep : ‖minaresR sm3 sb3 3‖ =
      Real.sqrt ((lqPiBarBar sm3 sb3 1 - lqTauBarBar sm3 sb3 1) ^ 2 +
        (lqPiBar sm3 sb3 2 - lqTauBar sm3 sb3 2) ^ 2 + qrTChiBar sm3 sb3 3 ^ 2) :=
    norm_minaresR_eq_sqrt sm3_isSymm sm3_sb3_ne_zero (by omega) (by rw [hgrade]) (Or.inr hrange)
  refine ⟨sm3, sb3, sm3_posDef, sm3_sb3_ne_zero, hgrade, hdl2_neg.ne, hrad_ne,
    (htbb1_neg.trans htb1_pos).ne', (htbb1_neg.trans htbb0_pos).ne',
    lqL_toEuclideanLin_lqTVec sm3 sb3 hU3, ?_, hr3_rep, ?_⟩
  · intro hL_eq; rw [← lqL_toEuclideanLin_lqTVec sm3 sb3 hU3] at hL_eq
    have hdetL :=
      (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_lqL_iff_isUnit_qrNU sm3 sb3 3).mpr hU3)
    have ht_eq := congrArg (lqL sm3 sb3 3)⁻¹.toEuclideanLin hL_eq
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, nonsing_inv_mul _ hdetL] at ht_eq
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] at ht_eq
    have h2 := congrFun (congrArg WithLp.ofLp ht_eq) 2
    simp only [lqTVec_apply, Fin.val_two, ↓reduceIte] at h2; exact htau3_ne h2
  · intro hnorm_eq; rw [hr3_zero] at hr3_rep hnorm_eq
    have hsq_rep := congrArg (· ^ 2) hr3_rep.symm; have hsq_pap := congrArg (· ^ 2) hnorm_eq.symm
    rw [zero_pow two_ne_zero, Real.sq_sqrt (by positivity)] at hsq_rep hsq_pap
    have hpi2_eq : lqPiBar sm3 sb3 2 = lqTauBar sm3 sb3 2 := by
      have hsub := sq_nonneg (lqPiBar sm3 sb3 2 - lqTauBar sm3 sb3 2)
      nlinarith only [hsq_rep, hsub, sq_nonneg (lqPiBarBar sm3 sb3 1 - lqTauBarBar sm3 sb3 1),
        sq_nonneg (qrTChiBar sm3 sb3 3)]
    rw [hpi2_eq] at hsq_pap
    have hdiff_pos : 0 < (lqTauBar sm3 sb3 2 -
        (lqXi sm3 sb3 2 - lqThetaBar sm3 sb3 1 * lqTauBar sm3 sb3 1) / lqPsiBar sm3 sb3 2) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm htau3_ne))
    nlinarith only [hsq_pap, hdiff_pos,
      sq_nonneg (lqPiBarBar sm3 sb3 1 - lqTauBarBar sm3 sb3 1), sq_nonneg (qrTChiBar sm3 sb3 3)]

end AlgMinaresStepThreeErrata

end Papers.arxiv_2310_01757

end
