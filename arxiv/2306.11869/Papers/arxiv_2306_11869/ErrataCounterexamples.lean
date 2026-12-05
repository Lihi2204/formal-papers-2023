module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaerdan Shataer, Amos S. Lawless, Nancy K.
   Nichols, "The Conditioning of Hybrid Variational Data Assimilation", arXiv:2306.11869,
   https://arxiv.org/abs/2306.11869. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11869.UnpreconditionedBounds
public import Papers.arxiv_2306_11869.PreconditionedBounds
public import PaperLib.Statistics.SampleCovariance.Basic
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Counterexamples for Source Statement Discrepancies in Hybrid 4D-Var Conditioning

Concrete positive definite and positive semidefinite matrix counterexamples on canonical
`PaperLib` and `TauCeti` spectral and statistical carriers (`Matrix.IsHermitian.maxEigenvalue`,
`Matrix.IsHermitian.minEigenvalue`, `Matrix.l2CondNumber`, `CFC.sqrt`,
`ProbabilityTheory.besselSampleCov`) illustrating four statement discrepancies in Shaerdan
Shataer, Amos S. Lawless, and Nancy K. Nichols, *"The Conditioning of Hybrid Variational Data
Assimilation"* (`arXiv:2306.11869v1`), and confirming the necessity of the repaired hypotheses in
`UnpreconditionedBounds`, `PreconditionedBounds`, and `ExperimentalModels`.

## Main declarations

* `errata_unpreconditioned_lower_bound_counterexample`: `1 × 1` SPD example (`n = 1`, `p = 1`,
  `N = 0`, `β = 0`) where `κ₂(S_{3D}) = 1` whereas the unguarded lower-bound formula in
  Theorems 3 & 4 evaluates to `2`,
  showing the necessity of `λₙ(H₀ᵀ R₀⁻¹ H₀) = 0` (such as `p < n`).
* `repeatedFirstCoordObs`, `repeatedFirstCoordObs_def`, `repeatedFirstCoordObs_row_unit`,
  `errata_corollary_repeated_obs_counterexample`: `2 × 2` example (`n = 2`, `p = 2`, `R₀ = I₂`)
  where each row of `H₀` has a single unit entry and zeros elsewhere, yet both rows observe the
  first coordinate so `λ₁(H₀ᵀ R₀⁻¹ H₀) = 2 ≠ (1²)⁻¹`, showing why Corollary 1
  requires `IsRowSelectionOp H₀` (`H₀ H₀ᵀ = I_p`).
* `rankOneEnsCov`, `rankOneEnsPert`, `rankOneObsGramian`, `rankOne_preconditioned_cond_eq`,
  `errata_preconditioned_lower_bound_counterexample`: `2 × 2` CVT example (`n = 2`, `m = 1`,
  `β = 1 / 2`) where `κ₂(S_{P4D}) = 3 / 2` whereas the lower bound printed in Theorem 5 with
  `λ₁(P_f)` inside the square root evaluates to `6`.
* `errata_preconditioned_lower_bound_sampleCov_counterexample`: full standing-hypothesis `3 × 3`
  CVT disproof (`n = 3`, `m = 2`, `p = 1`, `β = 1 / 2`) using `ProbabilityTheory.besselSampleCov`
  and `U = CFC.sqrt B₀`, where `m < n`, `p < n`, `m - 1 > 0`, and `κ₂(S_{P4D}) = 3 / 2` while
  the printed Theorem 5 lower bound evaluates to `1 + 5 √2`.
* `errata_soar_paper_diag_ne_one`: verifies that the literal printed SOAR formula in Eq.
  `(\ref{soar})` evaluates to `exp 1 ≠ 1` on the diagonal.

## Source correspondence

* Theorem 3 (`\label{thm jemima 1}`, Eq. `(\ref{ineq 2})`) and Theorem 4
  (`\label{thm unpreconditioned main}`, Eq. `(\ref{ineq unpreconditioned main})`):
  `errata_unpreconditioned_lower_bound_counterexample`.
* Corollary 1 (`\label{coro 2}`, Eq. `(\ref{ineq coro 2})`): `repeatedFirstCoordObs`,
  `errata_corollary_repeated_obs_counterexample`.
* Theorem 5 (`\label{thm preconditioned main}`, Eq. `(\ref{ineq preconditioned main})`):
  `rankOneEnsCov`, `rankOneEnsPert`, `rankOneObsGramian`, `rankOne_preconditioned_cond_eq`,
  `errata_preconditioned_lower_bound_counterexample`,
  `errata_preconditioned_lower_bound_sampleCov_counterexample`.
* Section 4.1 (`\label{soar}`, Eq. `(\ref{soar})`): `errata_soar_paper_diag_ne_one`.

## Formalization notes

Each theorem constructs an explicit matrix instance on canonical `PaperLib` and `TauCeti`
spectral and statistical carriers satisfying all standing and local hypotheses stated in
`arXiv:2306.11869v1` while violating the unguarded printed formula.
-/

public section

namespace Papers.arxiv_2306_11869

open Matrix
open scoped MatrixOrder

section RayleighHelpers

private theorem maxEigenvalue_eq_of_rayleigh {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c : ℝ) (hub : ∀ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ c * (v ⬝ᵥ v))
    (u : Fin n → ℝ) (hu1 : u ⬝ᵥ u = 1) (huA : u ⬝ᵥ (A *ᵥ u) = c) :
    hA.maxEigenvalue = c := by
  refine le_antisymm (maxEigenvalue_le_of_forall hA hub) ?_
  have hle := dotProduct_mulVec_le_maxEigenvalue hA u
  rwa [hu1, mul_one, huA] at hle

private theorem minEigenvalue_eq_of_rayleigh {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c : ℝ) (hlb : ∀ v : Fin n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
    (u : Fin n → ℝ) (hu1 : u ⬝ᵥ u = 1) (huA : u ⬝ᵥ (A *ᵥ u) = c) :
    hA.minEigenvalue = c := by
  refine le_antisymm ?_ (le_minEigenvalue_of_forall hA hlb)
  have hle := minEigenvalue_mul_dotProduct_le hA u
  rwa [hu1, mul_one, huA] at hle

private theorem maxEigenvalue_congr {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.maxEigenvalue = hB.maxEigenvalue := by subst h; rfl

private theorem preconditioned_cond_eq_of_orth {n m : ℕ} [NeZero n] [NeZero m]
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (hKXf : K * Xf = 0) :
    (hessianP4D U Xf β K).l2CondNumber =
      1 + (1 - β) * (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue := by
  have hKt : Kᵀ = K := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  have hUKXf : Uᵀ * K * Xf = 0 := by rw [Matrix.mul_assoc, hKXf, Matrix.mul_zero]
  have hXfKU : Xfᵀ * K * U = 0 := by
    simpa [Matrix.transpose_mul, hKt, Matrix.mul_assoc] using congrArg Matrix.transpose hUKXf
  have hXfKXf : Xfᵀ * K * Xf = 0 := by rw [Matrix.mul_assoc, hKXf, Matrix.mul_zero]
  have hoff : cvtOffDiagBlock U Xf β K = 0 := by
    ext i j
    simp [cvtOffDiagBlock_def, hUKXf, hXfKU]
  have hsplit : cvtObsGramianFin U Xf β K = cvtDiagBlock U Xf β K := by
    rw [cvt_hessian_split U Xf hβ₀ hβ₁ K, hoff, add_zero]
  have hXf_gram : Xfᴴ * K * Xf = 0 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hXfKXf
  have hXf_max : (hK.conjTranspose_mul_mul_same Xf).isHermitian.maxEigenvalue = 0 := by
    rw [maxEigenvalue_congr _ Matrix.isHermitian_zero hXf_gram, IsHermitian.maxEigenvalue_zero]
  have hnn : 0 ≤ (1 - β) * (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue :=
    mul_nonneg (sub_nonneg.mpr hβ₁) (maxEigenvalue_nonneg (hK.conjTranspose_mul_mul_same U))
  rw [← hessianP4DFin_l2CondNumber_eq U Xf β hK, preconditioned_4dvar_cond_fin_eq U Xf β hK,
    maxEigenvalue_congr _ (cvtDiagBlock_isHermitian U Xf β hK.isHermitian) hsplit,
    maxEigenvalue_cvtDiagBlock U Xf hβ₀ hβ₁ hK, hXf_max, mul_zero, max_eq_left hnn]

end RayleighHelpers

section UnpreconditionedLowerBound

/-- Counterexample to the unguarded lower bounds of Theorem 3 (`\label{thm jemima 1}`,
Eq. `(\ref{ineq 2})`) and Theorem 4 in `arXiv:2306.11869v1`:
for `n = 1`, `p = 1`, `N = 0`, `β = 0`, `B₀ = I₁`, `P_f = 0`, `H₀ = I₁`, and `R₀ = I₁`, the
Hessian `S_{3D} = 2 I₁` has condition number `κ₂(S_{3D}) = 1`, whereas the unguarded lower-bound
expression `(1 + λ₁(B) λ₁(H₀ᵀ R₀⁻¹ H₀)) / κ₂(B)` equals `2`. -/
theorem errata_unpreconditioned_lower_bound_counterexample :
    let B₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Pf : Matrix (Fin 1) (Fin 1) ℝ := 0
    let H₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    ∃ (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (hR₀ : R₀.PosDef),
      hybridCov B₀ Pf 0 = 1 ∧
      hessian3D B₀ Pf 0 H₀ R₀ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (hessian3D B₀ Pf 0 H₀ R₀).l2CondNumber = 1 ∧
      (1 + (hybridCov_posDef hB₀ hPf le_rfl zero_lt_one).isHermitian.maxEigenvalue *
          (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue) /
        (hybridCov B₀ Pf 0).l2CondNumber = 2 ∧
      (hessian3D B₀ Pf 0 H₀ R₀).l2CondNumber < 2 := by
  intro B₀ Pf H₀ R₀
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hB_eq : hybridCov B₀ Pf 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := hybridCov_zero B₀ Pf
  have hS_eq : hessian3D B₀ Pf 0 H₀ R₀ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    change (hybridCov B₀ Pf 0)⁻¹ + H₀ᵀ * R₀⁻¹ * H₀ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    rw [hB_eq, two_smul]; simp [H₀, R₀]
  have hM_eq : H₀ᴴ * R₀⁻¹ * H₀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [H₀, R₀]
  have hS_cond : (hessian3D B₀ Pf 0 H₀ R₀).l2CondNumber = 1 := by
    rw [hS_eq, Matrix.l2CondNumber_smul_of_ne_zero _ (by norm_num), Matrix.l2CondNumber_one]
  refine ⟨h1, Matrix.PosSemidef.zero, h1, hB_eq, hS_eq, hS_cond, ?_, by linarith⟩
  rw [maxEigenvalue_congr _ Matrix.isHermitian_one hB_eq,
    maxEigenvalue_congr _ Matrix.isHermitian_one hM_eq,
    IsHermitian.maxEigenvalue_one, hB_eq, Matrix.l2CondNumber_one]
  norm_num

end UnpreconditionedLowerBound

section CorollaryRepeatedObservation

/-- `2 × 2` observation matrix `[[1, 0], [1, 0]]` in which each row has a single unit entry and
zeros elsewhere, while both rows observe the first state coordinate. -/
def repeatedFirstCoordObs : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]

/-- Unfolding lemma for `repeatedFirstCoordObs`. -/
theorem repeatedFirstCoordObs_def :
    repeatedFirstCoordObs = Matrix.of ![![1, 0], ![1, 0]] := by rfl

/-- Every row of `repeatedFirstCoordObs` has a single unit entry and zeros elsewhere. -/
theorem repeatedFirstCoordObs_row_unit (i : Fin 2) :
    ∃ j : Fin 2, ∀ k : Fin 2, repeatedFirstCoordObs i k = if k = j then 1 else 0 := by
  refine ⟨0, fun k ↦ ?_⟩; fin_cases i <;> fin_cases k <;> rfl

/-- Counterexample to the literal row-only hypothesis of Corollary 1 (`\label{coro 2}`,
Eq. `(\ref{ineq coro 2})`) in `arXiv:2306.11869v1`: for `n = 2`, `p = 2`, `R₀ = I₂` (`σ_{R₀} = 1`),
and `H₀ = [[1, 0], [1, 0]]`, every row has one unit entry and zeros elsewhere, yet
`H₀ᵀ R₀⁻¹ H₀ = diag(2, 0)` has largest eigenvalue `2 ≠ (1²)⁻¹`. -/
theorem errata_corollary_repeated_obs_counterexample :
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H₀ := repeatedFirstCoordObs
    ∃ hR₀ : R₀.PosDef,
      (∀ i : Fin 2, ∃ j : Fin 2, ∀ k : Fin 2, H₀ i k = if k = j then 1 else 0) ∧
      H₀ᵀ * R₀⁻¹ * H₀ = Matrix.of ![![2, 0], ![0, 0]] ∧
      (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue = 2 ∧
      (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue ≠
        (1 ^ 2 : ℝ)⁻¹ := by
  intro R₀ H₀
  have hgram : H₀ᵀ * R₀⁻¹ * H₀ = Matrix.of ![![2, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H₀, R₀, repeatedFirstCoordObs_def, Matrix.mul_apply, Matrix.transpose_apply]
  have hgram_conj : H₀ᴴ * R₀⁻¹ * H₀ = Matrix.of ![![2, 0], ![0, 0]] := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hgram
  have hmax :
      ((Matrix.PosDef.one (n := Fin 2) (R := ℝ)).inv.posSemidef.conjTranspose_mul_mul_same
        H₀).isHermitian.maxEigenvalue = 2 := by
    refine maxEigenvalue_eq_of_rayleigh _ 2 (fun v ↦ ?_) ![1, 0] ?_ ?_
    · rw [hgram_conj]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 1)]
    · simp [dotProduct, Fin.sum_univ_two]
    · rw [hgram_conj]; simp [dotProduct, mulVec, Fin.sum_univ_two]
  refine ⟨Matrix.PosDef.one, repeatedFirstCoordObs_row_unit, hgram, hmax, ?_⟩
  rw [hmax]; norm_num

end CorollaryRepeatedObservation

section PreconditionedLowerBound

/-- Rank-one `2 × 2` ensemble covariance matrix `P_f = diag(100, 0)`. -/
def rankOneEnsCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![100, 0], ![0, 0]]
/-- Unfolding lemma for `rankOneEnsCov`. -/
theorem rankOneEnsCov_def : rankOneEnsCov = Matrix.of ![![100, 0], ![0, 0]] := by rfl

/-- `2 × 1` ensemble perturbation matrix `X_f = [[10], [0]]` satisfying `X_f X_fᵀ = P_f`. -/
def rankOneEnsPert : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![10], ![0]]
/-- Unfolding lemma for `rankOneEnsPert`. -/
theorem rankOneEnsPert_def : rankOneEnsPert = Matrix.of ![![10], ![0]] := by rfl

/-- Rank-one `2 × 2` idempotent observation Gramian `K = diag(0, 1)`. -/
def rankOneObsGramian : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
/-- Unfolding lemma for `rankOneObsGramian`. -/
theorem rankOneObsGramian_def : rankOneObsGramian = Matrix.of ![![0, 0], ![0, 1]] := by rfl

/-- Factorization identity `X_f X_fᵀ = P_f` for `rankOneEnsPert` and `rankOneEnsCov`. -/
theorem rankOneEnsPert_mul_transpose : rankOneEnsPert * rankOneEnsPertᵀ = rankOneEnsCov := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [rankOneEnsPert_def, rankOneEnsCov_def, Matrix.mul_apply, Matrix.transpose_apply]

/-- Positive semidefiniteness of `rankOneEnsCov`. -/
theorem rankOneEnsCov_posSemidef : rankOneEnsCov.PosSemidef := by
  have h : rankOneEnsPert * rankOneEnsPertᴴ = rankOneEnsCov := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using rankOneEnsPert_mul_transpose
  exact h ▸ Matrix.posSemidef_self_mul_conjTranspose rankOneEnsPert

/-- Idempotence `K ^ 2 = K` for `rankOneObsGramian`. -/
theorem rankOneObsGramian_sq : rankOneObsGramian ^ 2 = rankOneObsGramian := by
  rw [sq]; ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rankOneObsGramian_def, Matrix.mul_apply]

/-- Positive semidefiniteness of `rankOneObsGramian`. -/
theorem rankOneObsGramian_posSemidef : rankOneObsGramian.PosSemidef := by
  have h : rankOneObsGramianᴴ * rankOneObsGramian = rankOneObsGramian := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rankOneObsGramian_def, Matrix.mul_apply, Matrix.transpose_apply]
  exact h ▸ Matrix.posSemidef_conjTranspose_mul_self rankOneObsGramian

/-- Extreme eigenvalues of `rankOneEnsCov`: `λₙ(P_f) = 0` and `λ₁(P_f) = 100`. -/
theorem rankOneEnsCov_eigenvalues :
    rankOneEnsCov_posSemidef.isHermitian.minEigenvalue = 0 ∧
    rankOneEnsCov_posSemidef.isHermitian.maxEigenvalue = 100 := by
  refine ⟨?_, ?_⟩
  · refine minEigenvalue_eq_of_rayleigh _ 0 (fun v ↦ ?_) ![0, 1] ?_ ?_
    · rw [zero_mul]; exact rankOneEnsCov_posSemidef.dotProduct_mulVec_nonneg v
    · simp [dotProduct, Fin.sum_univ_two]
    · simp [rankOneEnsCov_def, dotProduct, mulVec, Fin.sum_univ_two]
  · refine maxEigenvalue_eq_of_rayleigh _ 100 (fun v ↦ ?_) ![1, 0] ?_ ?_
    · simp only [rankOneEnsCov_def, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 1)]
    · simp [dotProduct, Fin.sum_univ_two]
    · simp [rankOneEnsCov_def, dotProduct, mulVec, Fin.sum_univ_two]

/-- Largest eigenvalues of `rankOneObsGramian` and `rankOneObsGramian ^ 2` both equal `1`. -/
theorem rankOneObsGramian_maxEigenvalue :
    rankOneObsGramian_posSemidef.isHermitian.maxEigenvalue = 1 ∧
    (rankOneObsGramian_posSemidef.pow 2).isHermitian.maxEigenvalue = 1 := by
  have h1 : rankOneObsGramian_posSemidef.isHermitian.maxEigenvalue = 1 := by
    refine maxEigenvalue_eq_of_rayleigh _ 1 (fun v ↦ ?_) ![0, 1] ?_ ?_
    · simp only [rankOneObsGramian_def, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 0)]
    · simp [dotProduct, Fin.sum_univ_two]
    · simp [rankOneObsGramian_def, dotProduct, mulVec, Fin.sum_univ_two]
  exact ⟨h1, by rw [rankOneObsGramian_posSemidef.maxEigenvalue_pow_two, h1, one_pow]⟩

/-- Exact CVT preconditioned Hessian condition number `κ₂(S_{P4D}) = 3 / 2` for `B₀ = I₂`,
`P_f = diag(100, 0)`, `X_f = [[10], [0]]`, `K = diag(0, 1)`, and `β = 1 / 2`. -/
theorem rankOne_preconditioned_cond_eq :
    (hessianP4D (1 : Matrix (Fin 2) (Fin 2) ℝ) rankOneEnsPert (1 / 2)
      rankOneObsGramian).l2CondNumber = 3 / 2 := by
  have hKXf : rankOneObsGramian * rankOneEnsPert = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rankOneObsGramian_def, rankOneEnsPert_def, Matrix.mul_apply]
  rw [preconditioned_cond_eq_of_orth 1 rankOneEnsPert (by norm_num) (by norm_num)
    rankOneObsGramian_posSemidef hKXf,
    maxEigenvalue_congr _ rankOneObsGramian_posSemidef.isHermitian (by simp),
    rankOneObsGramian_maxEigenvalue.1]
  norm_num

/-- Counterexample to the lower bound printed in Theorem 5 (`\label{thm preconditioned main}`,
Eq. `(\ref{ineq preconditioned main})`) in `arXiv:2306.11869v1`: for `n = 2`, `m = 1`, `β = 1 / 2`,
`B₀ = I₂` (`U = I₂`), `P_f = diag(100, 0)` (`X_f = [[10], [0]]`), and `K = diag(0, 1)`, the exact
condition number is `κ₂(S_{P4D}) = 3 / 2`, whereas the lower bound printed with `λ₁(P_f)` inside
`√((β - β²) λₙ(B₀) λ₁(P_f) λ₁(K²))` evaluates to `6`. -/
theorem errata_preconditioned_lower_bound_counterexample :
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Pf := rankOneEnsCov
    let Xf := rankOneEnsPert
    let K := rankOneObsGramian
    ∃ (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (hK : K.PosSemidef),
      U * Uᵀ = B₀ ∧
      Xf * Xfᵀ = Pf ∧
      hPf.isHermitian.minEigenvalue = 0 ∧
      hPf.isHermitian.maxEigenvalue = 100 ∧
      hK.isHermitian.maxEigenvalue = 1 ∧
      (hK.pow 2).isHermitian.maxEigenvalue = 1 ∧
      (hessianP4D U Xf (1 / 2) K).l2CondNumber = 3 / 2 ∧
      1 + max ((1 - (1 / 2 : ℝ)) * hK.isHermitian.maxEigenvalue *
            hB₀.isHermitian.minEigenvalue)
          (Real.sqrt (((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) *
            hB₀.isHermitian.minEigenvalue *
            hPf.isHermitian.maxEigenvalue *
            (hK.pow 2).isHermitian.maxEigenvalue)) = 6 ∧
      (hessianP4D U Xf (1 / 2) K).l2CondNumber < 6 := by
  intro B₀ U Pf Xf K
  obtain ⟨hPf_min, hPf_max⟩ := rankOneEnsCov_eigenvalues
  obtain ⟨hK_max, hK2_max⟩ := rankOneObsGramian_maxEigenvalue
  refine ⟨Matrix.PosDef.one, rankOneEnsCov_posSemidef, rankOneObsGramian_posSemidef,
    by simp [U, B₀], rankOneEnsPert_mul_transpose, hPf_min, hPf_max, hK_max, hK2_max,
    rankOne_preconditioned_cond_eq, ?_, by rw [rankOne_preconditioned_cond_eq]; norm_num⟩
  rw [hK_max, IsHermitian.minEigenvalue_one, hPf_max, hK2_max,
    show ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) * 1 * 100 * 1 = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

end PreconditionedLowerBound

section SampleCovPreconditionedCounterexample

/-- Full standing-hypothesis `3 × 3` CVT counterexample (`n = 3`, `m = 2`, `p = 1`, `β = 1 / 2`)
to the literal printed Theorem 5 lower bound on canonical
`ProbabilityTheory.besselSampleCov` and `CFC.sqrt`: for `X 0 = (10, 0, 0)`, `X 1 = (-10, 0, 0)`
(so `m = 2 < n = 3` and `m - 1 = 1 > 0`), `B₀ = I₃`, `U = CFC.sqrt B₀`, `P_f = besselSampleCov X`,
`H₀ = [0 1 0]` (`p = 1 < n = 3`), and `R₀ = I₁`, we have `κ₂(S_{P4D}) = 3 / 2`, whereas the
literal printed Theorem 5 lower bound evaluates to `1 + 5 √2 > 3 / 2`. -/
theorem errata_preconditioned_lower_bound_sampleCov_counterexample :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ if i = 0 then !₂[10, 0, 0] else !₂[-10, 0, 0]
    let B₀ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let U : Matrix (Fin 3) (Fin 3) ℝ := CFC.sqrt B₀
    let Pf : Matrix (Fin 3) (Fin 3) ℝ := ProbabilityTheory.besselSampleCov X
    let Xf : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![10, -10], ![0, 0], ![0, 0]]
    let H₀ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 1, 0]]
    let R₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 3) (Fin 3) ℝ := H₀ᵀ * R₀⁻¹ * H₀
    ∃ (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (hR₀ : R₀.PosDef) (hK : K.PosSemidef),
      X 0 ≠ X 1 ∧
      U * Uᵀ = B₀ ∧
      Xf * Xfᵀ = Pf ∧
      Pf.rank < 3 ∧
      hPf.isHermitian.minEigenvalue = 0 ∧
      hPf.isHermitian.maxEigenvalue = 200 ∧
      hK.isHermitian.maxEigenvalue = 1 ∧
      (hK.pow 2).isHermitian.maxEigenvalue = 1 ∧
      (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.minEigenvalue = 0 ∧
      (hessianP4D U Xf (1 / 2) K).l2CondNumber = 3 / 2 ∧
      1 + max ((1 - (1 / 2 : ℝ)) * hK.isHermitian.maxEigenvalue *
            hB₀.isHermitian.minEigenvalue)
          (Real.sqrt (((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) *
            hB₀.isHermitian.minEigenvalue *
            hPf.isHermitian.maxEigenvalue *
            (hK.pow 2).isHermitian.maxEigenvalue)) = 1 + 5 * Real.sqrt 2 ∧
      (hessianP4D U Xf (1 / 2) K).l2CondNumber < 1 + 5 * Real.sqrt 2 := by
  intro X B₀ U Pf Xf H₀ R₀ K
  have hB₀ : B₀.PosDef := Matrix.PosDef.one
  have hR₀ : R₀.PosDef := Matrix.PosDef.one
  have hPf : Pf.PosSemidef := ProbabilityTheory.posSemidef_besselSampleCov X
  have hK : K.PosSemidef := by
    simpa [K, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀
  have hXne : X 0 ≠ X 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [X] at h0
  have hmean : TauCeti.finiteMean ℝ X = 0 := by
    ext j
    fin_cases j <;> simp [TauCeti.finiteMean_eq_inv_smul_sum, Fin.sum_univ_two, X]
  have hPf_eq : Pf = Matrix.of ![![200, 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pf, ProbabilityTheory.besselSampleCov_apply, hmean, Fin.sum_univ_two, X];
      norm_num
  have hXf_mul : Xf * Xfᵀ = Pf := by
    rw [hPf_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Xf, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hU_eq : U = 1 := CFC.sqrt_one
  have hU_mul : U * Uᵀ = B₀ := hB₀.posSemidef.sqrt_mul_transpose_sqrt
  have hPf_rank : Pf.rank < 3 :=
    lt_of_le_of_lt (ProbabilityTheory.rank_besselSampleCov_le X (by simp)) (by norm_num)
  have hPf_min : hPf.isHermitian.minEigenvalue = 0 :=
    hPf.minEigenvalue_eq_zero_of_rank_lt (by simpa using hPf_rank)
  have hPf_max : hPf.isHermitian.maxEigenvalue = 200 := by
    refine maxEigenvalue_eq_of_rayleigh _ 200 (fun v ↦ ?_) ![1, 0, 0] ?_ ?_
    · rw [hPf_eq]
      simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    · simp [dotProduct, Fin.sum_univ_three]
    · rw [hPf_eq]; simp [dotProduct, mulVec, Fin.sum_univ_three]
  have hK_eq : K = Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, H₀, R₀, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  have hK_max : hK.isHermitian.maxEigenvalue = 1 := by
    refine maxEigenvalue_eq_of_rayleigh _ 1 (fun v ↦ ?_) ![0, 1, 0] ?_ ?_
    · rw [hK_eq]
      simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    · simp [dotProduct, Fin.sum_univ_three]
    · rw [hK_eq]; simp [dotProduct, mulVec, Fin.sum_univ_three]
  have hK2_max : (hK.pow 2).isHermitian.maxEigenvalue = 1 := by
    rw [hK.maxEigenvalue_pow_two, hK_max, one_pow]
  have hK_min : (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.minEigenvalue = 0 :=
    minEigenvalue_conjTranspose_mul_mul_eq_zero_of_lt (by norm_num) hR₀.inv.posSemidef H₀
  have hKXf : K * Xf = 0 := by
    rw [hK_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Xf, Matrix.mul_apply, Fin.sum_univ_three]
  have hcond : (hessianP4D U Xf (1 / 2) K).l2CondNumber = 3 / 2 := by
    rw [hU_eq, preconditioned_cond_eq_of_orth 1 Xf (by norm_num) (by norm_num) hK hKXf,
      maxEigenvalue_congr _ hK.isHermitian (by simp), hK_max]
    norm_num
  have hsqrt : Real.sqrt (((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) *
      hB₀.isHermitian.minEigenvalue * hPf.isHermitian.maxEigenvalue *
      (hK.pow 2).isHermitian.maxEigenvalue) = 5 * Real.sqrt 2 := by
    rw [IsHermitian.minEigenvalue_one, hPf_max, hK2_max,
      show ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) * 1 * 200 * 1 = 5 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hlb : 1 + max ((1 - (1 / 2 : ℝ)) * hK.isHermitian.maxEigenvalue *
        hB₀.isHermitian.minEigenvalue)
      (Real.sqrt (((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) *
        hB₀.isHermitian.minEigenvalue * hPf.isHermitian.maxEigenvalue *
        (hK.pow 2).isHermitian.maxEigenvalue)) = 1 + 5 * Real.sqrt 2 := by
    rw [hsqrt, hK_max, IsHermitian.minEigenvalue_one,
      max_eq_right (by linarith)]
  refine ⟨hB₀, hPf, hR₀, hK, hXne, hU_mul, hXf_mul, hPf_rank, hPf_min, hPf_max,
    hK_max, hK2_max, hK_min, hcond, hlb, by rw [hcond]; linarith⟩

end SampleCovPreconditionedCounterexample

section SoarCorrelationCounterexample

/-- Counterexample to the literal printed SOAR correlation formula in Eq. `(\ref{soar})` of
`arXiv:2306.11869v1`: on the diagonal (`θ_{i,i} = 0`), the printed expression
`(1 + 2 r L⁻¹ sin(0)) exp(1 + 2 r L⁻¹ sin(0))` evaluates to `exp 1 ≠ 1`, violating unit
diagonal correlation. -/
theorem errata_soar_paper_diag_ne_one (r L : ℝ) :
    (1 + 2 * r * L⁻¹ * Real.sin 0) * Real.exp (1 + 2 * r * L⁻¹ * Real.sin 0) = Real.exp 1 ∧
      (1 + 2 * r * L⁻¹ * Real.sin 0) * Real.exp (1 + 2 * r * L⁻¹ * Real.sin 0) ≠ 1 := by
  have hval :
      (1 + 2 * r * L⁻¹ * Real.sin 0) * Real.exp (1 + 2 * r * L⁻¹ * Real.sin 0) = Real.exp 1 := by
    simp
  refine ⟨hval, ?_⟩
  rw [hval]
  exact ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)

end SoarCorrelationCounterexample

end Papers.arxiv_2306_11869
