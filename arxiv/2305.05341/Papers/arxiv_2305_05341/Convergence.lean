module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bharat Kumar, Deepmala, and A. K. Das, "More on Projected Type Iteration Method and Linear
Complementarity Problem", arXiv:2305.05341 (arXiv:2305.05341v1),
https://arxiv.org/abs/2305.05341. Original paper copyright (c) 2023 Bharat Kumar, Deepmala,
and A. K. Das, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import Papers.arxiv_2305_05341.Method

/-!
# Global Convergence Analysis for P-Matrices and H₊-Matrices

This module formalizes Section 4 of Bharat Kumar, Deepmala, and A. K. Das,
*More on Projected Type Iteration Method and Linear Complementarity Problem*
(`arXiv:2305.05341v1`), proving global convergence of Method 3.1 for both `P`-matrices and
`H₊`-matrices with H-compatible splittings, together with concrete intended-domain non-vacuity
witnesses:

1. **Iteration gain matrix and coordinatewise error bound**:
   `iterationGainMatrix`, `iterationGainMatrix_isEntrywiseNonneg`, `abs_projectedStep_sub_le`,
   `abs_methodSeq_sub_le`, and `tendsto_methodSeq_of_perronRoot_lt_one`.
2. **P-matrix convergence**: `convergence_of_isPMatrix`, `convergence_of_isPMatrix_at`,
   `convergence_of_isPMatrix_spectralRadius`, and `convergence_of_isPMatrix_at_spectralRadius`,
   establishing unique LCP solvability via Berman–Plemmons and global convergence of `methodSeq`
   (and `lcpResidual → 0`) via `T ^ η → 0` (avoiding the false intermediate strict entrywise
   monotone error bound of the source proof).
3. **H₊-matrix convergence**: `isUnit_shifted_of_isHPlusMatrix_of_isHCompatibleSplitting`,
   `perronRoot_iterationGainMatrix_lt_one_of_isHPlusMatrix`, `convergence_of_isHPlusMatrix`, and
   `convergence_of_isHPlusMatrix_at` covering both Case 1 (`D_A ≥ I` with
   `⟨A⟩ + 2I - D_A - |B|` an M-matrix) and Case 2 (`∀ i, A i i < 1`).
4. **Joint intended-domain non-vacuity witnesses**:
   `exists_isPMatrix_convergence_witness_finThree` on a non-symmetric, non-Z-matrix,
   non-H-matrix `Fin 3` `P`-matrix, together with
   `exists_isHPlusMatrix_convergence_case1_witness_finTwo` and
   `exists_isHPlusMatrix_convergence_case2_witness_finTwo` on non-symmetric, non-Z-matrix `Fin 2`
   `H₊`-matrices with nontrivial LCP right-hand sides `σ`.

## Main declarations

* `Papers.arxiv_2305_05341.iterationGainMatrix`,
  `Papers.arxiv_2305_05341.iterationGainMatrix_def`,
  `Papers.arxiv_2305_05341.iterationGainMatrix_isEntrywiseNonneg`,
  `Papers.arxiv_2305_05341.abs_projectedStep_sub_le`,
  `Papers.arxiv_2305_05341.abs_methodSeq_sub_le`,
  `Papers.arxiv_2305_05341.tendsto_methodSeq_of_perronRoot_lt_one`.
* `Papers.arxiv_2305_05341.convergence_of_isPMatrix`,
  `Papers.arxiv_2305_05341.convergence_of_isPMatrix_at`,
  `Papers.arxiv_2305_05341.convergence_of_isPMatrix_spectralRadius`,
  `Papers.arxiv_2305_05341.convergence_of_isPMatrix_at_spectralRadius`.
* `Papers.arxiv_2305_05341.isUnit_shifted_of_isHPlusMatrix_of_isHCompatibleSplitting`,
  `Papers.arxiv_2305_05341.perronRoot_iterationGainMatrix_lt_one_of_isHPlusMatrix`,
  `Papers.arxiv_2305_05341.convergence_of_isHPlusMatrix`,
  `Papers.arxiv_2305_05341.convergence_of_isHPlusMatrix_at`.
* `Papers.arxiv_2305_05341.exists_isPMatrix_convergence_witness_finThree`,
  `Papers.arxiv_2305_05341.exists_isHPlusMatrix_convergence_case1_witness_finTwo`,
  `Papers.arxiv_2305_05341.exists_isHPlusMatrix_convergence_case2_witness_finTwo`.

## Source correspondence

Corresponds to Section 4 (Theorems 4.1 and 4.2, lines 195–265) of `main.tex`
(`arXiv:2305.05341v1`):
* Lines 197–217 (Theorem 4.1): `iterationGainMatrix`, `abs_projectedStep_sub_le`,
  `abs_methodSeq_sub_le`, `tendsto_methodSeq_of_perronRoot_lt_one`,
  `convergence_of_isPMatrix`, `convergence_of_isPMatrix_at`.
* Lines 219–265 (Theorem 4.2): `isUnit_shifted_of_isHPlusMatrix_of_isHCompatibleSplitting`,
  `perronRoot_iterationGainMatrix_lt_one_of_isHPlusMatrix`, `convergence_of_isHPlusMatrix`,
  `convergence_of_isHPlusMatrix_at`.

## Mathematical notes

* In the proof of Theorem 4.1 (`main.tex:213`), strict entrywise one-step error decay
  `|ζ₊^{(η+1)} - ζ₊^*| < |ζ₊^{(η)} - ζ₊^*|` does not follow from `ρ(T) < 1`; the proof here
  proceeds directly via `|(methodSeq ... η) - ζ*| ≤ T ^ η *ᵥ |posPart ζ₀ - ζ*|` and
  `T ^ η → 0`.
* In Theorem 4.2, the Case 1 estimate (`main.tex:249`) holds without the extra factor `2` in
  front of `Q⁻¹ (...)`, and the Case 2 condition `D_A < I` (`main.tex:222`) is formalized on
  diagonal entries as `∀ i, A i i < 1` (since literal entrywise strict inequality fails
  off-diagonally for `n ≥ 2`). Compiling counterexamples appear in
  `Papers/arxiv_2305_05341/Errata.lean`.
-/

public section

namespace Papers.arxiv_2305_05341

open Filter Matrix Complementarity
open scoped ENNReal Topology

/-! ### 1. Iteration gain matrix and P-matrix convergence -/

section PMatrixConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegative contraction matrix `T := |(M + 2I + D_A)⁻¹| (|N + I + D_A| + |A - I|)`
governing error propagation of the projected-splitting iteration `projectedStep`. -/
noncomputable def iterationGainMatrix (M N A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (M + (2 : ℝ) • 1 + A.diagPart)⁻¹.entrywiseAbs *
    ((N + 1 + A.diagPart).entrywiseAbs + (A - 1).entrywiseAbs)

/-- Definitional expansion of `iterationGainMatrix`. -/
theorem iterationGainMatrix_def (M N A : Matrix ι ι ℝ) :
    iterationGainMatrix M N A =
      (M + (2 : ℝ) • 1 + A.diagPart)⁻¹.entrywiseAbs *
        ((N + 1 + A.diagPart).entrywiseAbs + (A - 1).entrywiseAbs) := by
  rfl

/-- `iterationGainMatrix M N A` is entrywise nonnegative. -/
theorem iterationGainMatrix_isEntrywiseNonneg (M N A : Matrix ι ι ℝ) :
    (iterationGainMatrix M N A).IsEntrywiseNonneg :=
  (entrywiseAbs_isEntrywiseNonneg _).mul
    ((entrywiseAbs_isEntrywiseNonneg _).add (entrywiseAbs_isEntrywiseNonneg _))

/-- One-step coordinatewise error domination: for any fixed point `ζStar` of
`projectedStep M N A σ`, `|projectedStep M N A σ x - ζStar| ≤ iterationGainMatrix M N A *ᵥ
|x - ζStar|`. -/
theorem abs_projectedStep_sub_le {M N A : Matrix ι ι ℝ}
    (hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart)) {σ ζStar : ι → ℝ}
    (hfix : ζStar = projectedStep M N A σ ζStar) (x : ι → ℝ) (i : ι) :
    |projectedStep M N A σ x - ζStar| i ≤ (iterationGainMatrix M N A *ᵥ |x - ζStar|) i := by
  let Q : Matrix ι ι ℝ := M + (2 : ℝ) • 1 + A.diagPart
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hQ_step : ∀ y : ι → ℝ, Q *ᵥ projectedStep M N A σ y =
      (N + 1 + A.diagPart) *ᵥ y + |((A - 1) *ᵥ y + σ)| - σ := fun y ↦ by
    rw [projectedStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec]
  have hQ_diff : Q *ᵥ (projectedStep M N A σ x - ζStar) =
      (N + 1 + A.diagPart) *ᵥ (x - ζStar) +
        (|((A - 1) *ᵥ x + σ)| - |((A - 1) *ᵥ ζStar + σ)|) := by
    rw [Matrix.mulVec_sub]
    conv_lhs => rhs; rw [hfix]
    rw [hQ_step x, hQ_step ζStar, Matrix.mulVec_sub]
    ext k
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hinner : ∀ k : ι, |Q *ᵥ (projectedStep M N A σ x - ζStar)| k ≤
      (((N + 1 + A.diagPart).entrywiseAbs + (A - 1).entrywiseAbs) *ᵥ |x - ζStar|) k := by
    intro k
    have hk := congrFun hQ_diff k
    simp only [Pi.abs_apply, Pi.add_apply, Pi.sub_apply] at hk ⊢
    rw [hk]
    have h1 := abs_add_le (((N + 1 + A.diagPart) *ᵥ (x - ζStar)) k)
      (|((A - 1) *ᵥ x) k + σ k| - |((A - 1) *ᵥ ζStar) k + σ k|)
    have h2 : |((N + 1 + A.diagPart) *ᵥ (x - ζStar)) k| ≤
        ((N + 1 + A.diagPart).entrywiseAbs *ᵥ |x - ζStar|) k :=
      Matrix.abs_mulVec_le_entrywiseAbs _ _ k
    have h3 : |(|((A - 1) *ᵥ x) k + σ k| - |((A - 1) *ᵥ ζStar) k + σ k|)| ≤
        ((A - 1).entrywiseAbs *ᵥ |x - ζStar|) k := by
      have hsub := abs_abs_sub_abs_le_abs_sub (((A - 1) *ᵥ x) k + σ k)
        (((A - 1) *ᵥ ζStar) k + σ k)
      have hlin : ((A - 1) *ᵥ x) k + σ k - (((A - 1) *ᵥ ζStar) k + σ k) =
          ((A - 1) *ᵥ (x - ζStar)) k := by
        rw [Matrix.mulVec_sub]
        simp only [Pi.sub_apply]
        ring
      rw [hlin] at hsub
      exact hsub.trans (Matrix.abs_mulVec_le_entrywiseAbs (A - 1) (x - ζStar) k)
    have hsum : ((N + 1 + A.diagPart).entrywiseAbs *ᵥ |x - ζStar|) k +
          ((A - 1).entrywiseAbs *ᵥ |x - ζStar|) k =
        (((N + 1 + A.diagPart).entrywiseAbs + (A - 1).entrywiseAbs) *ᵥ |x - ζStar|) k := by
      rw [Matrix.add_mulVec, Pi.add_apply]
    linarith
  have hrec : projectedStep M N A σ x - ζStar =
      Q⁻¹ *ᵥ (Q *ᵥ (projectedStep M N A σ x - ζStar)) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hdet, Matrix.one_mulVec]
  calc
    |projectedStep M N A σ x - ζStar| i
        = |(Q⁻¹ *ᵥ (Q *ᵥ (projectedStep M N A σ x - ζStar))) i| := by
          conv_lhs => rw [Pi.abs_apply, hrec]
    _ ≤ (Q⁻¹.entrywiseAbs *ᵥ |Q *ᵥ (projectedStep M N A σ x - ζStar)|) i :=
          Matrix.abs_mulVec_le_entrywiseAbs Q⁻¹ _ i
    _ ≤ (Q⁻¹.entrywiseAbs *ᵥ
          (((N + 1 + A.diagPart).entrywiseAbs + (A - 1).entrywiseAbs) *ᵥ |x - ζStar|)) i := by
          rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
          exact Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hinner k) (entrywiseAbs_nonneg Q⁻¹ i k)
    _ = (iterationGainMatrix M N A *ᵥ |x - ζStar|) i := by
          rw [Matrix.mulVec_mulVec, iterationGainMatrix_def]

/-- Iterated coordinatewise error domination: for every `η : ℕ`,
`|methodSeq M N A σ ζ₀ η - ζStar| ≤ (iterationGainMatrix M N A ^ η) *ᵥ |posPart ζ₀ - ζStar|`.
-/
theorem abs_methodSeq_sub_le {M N A : Matrix ι ι ℝ}
    (hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart)) {σ ζStar : ι → ℝ}
    (hfix : ζStar = projectedStep M N A σ ζStar) (ζ₀ : ι → ℝ) (η : ℕ) (i : ι) :
    |methodSeq M N A σ ζ₀ η - ζStar| i ≤
      ((iterationGainMatrix M N A ^ η) *ᵥ |posPart ζ₀ - ζStar|) i := by
  induction η generalizing i with
  | zero =>
    simp [methodSeq_zero]
  | succ η ih =>
    rw [methodSeq_succ]
    refine (abs_projectedStep_sub_le hunit hfix (methodSeq M N A σ ζ₀ η) i).trans ?_
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (ih k) ((iterationGainMatrix_isEntrywiseNonneg M N A).apply i k)

/-- Fixed-point convergence lemma (without `P`-matrix assumption): whenever `ζStar` is a fixed
point of `projectedStep M N A σ` and `perronRoot (iterationGainMatrix M N A) < 1`,
`methodSeq M N A σ ζ₀ η → ζStar` as `η → ∞` for every initial vector `ζ₀`. -/
theorem tendsto_methodSeq_of_perronRoot_lt_one {M N A : Matrix ι ι ℝ}
    (hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart))
    (hρ : perronRoot (iterationGainMatrix M N A) < 1) {σ ζStar : ι → ℝ}
    (hfix : ζStar = projectedStep M N A σ ζStar) (ζ₀ : ι → ℝ) :
    Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar) := by
  have hpow : Tendsto (fun η : ℕ ↦ iterationGainMatrix M N A ^ η) atTop (𝓝 0) :=
    Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ
  have hmul_cont : Continuous (fun T : Matrix ι ι ℝ ↦ T *ᵥ |posPart ζ₀ - ζStar|) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hbound_lim :
      Tendsto (fun η : ℕ ↦ (iterationGainMatrix M N A ^ η) *ᵥ |posPart ζ₀ - ζStar|)
        atTop (𝓝 0) := by
    simpa [Function.comp_def, Matrix.zero_mulVec] using (hmul_cont.tendsto 0).comp hpow
  rw [tendsto_pi_nhds]
  intro i
  rw [← tendsto_sub_nhds_zero_iff]
  have hi_lim : Tendsto (fun η ↦ ((iterationGainMatrix M N A ^ η) *ᵥ |posPart ζ₀ - ζStar|) i)
      atTop (𝓝 0) :=
    (continuous_apply i).tendsto 0 |>.comp hbound_lim
  have hnorm_lim : Tendsto (fun η ↦ ‖methodSeq M N A σ ζ₀ η i - ζStar i‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun η ↦ by
        simpa [Real.norm_eq_abs, Pi.abs_apply, Pi.sub_apply] using
          abs_methodSeq_sub_le hunit hfix ζ₀ η i)
      hi_lim
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim

/-- **Global convergence for `P`-matrices (existence, uniqueness, and convergence)**: if `A` is
a `P`-matrix, `A = (M + I + D_A) - (N + I + D_A)` with `M + 2I + D_A` nonsingular, and
`perronRoot (iterationGainMatrix M N A) < 1`, then `LCP(σ, A)` has a unique solution `ζStar`
which is the unique fixed point of `projectedStep M N A σ`, and for every `ζ₀`, `methodSeq`
converges to `ζStar` (with `lcpResidual → 0`). -/
theorem convergence_of_isPMatrix {A M N : Matrix ι ι ℝ} (hP : A.IsPMatrix)
    (hsplit : A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart))
    (hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart))
    (hρ : perronRoot (iterationGainMatrix M N A) < 1) (σ : ι → ℝ) :
    ∃! ζStar : ι → ℝ,
      IsLCPSolution A σ ζStar ∧
      (∀ y : ι → ℝ, IsLCPSolution A σ y → y = ζStar) ∧
      ζStar = projectedStep M N A σ ζStar ∧
      (∀ y : ι → ℝ, y = projectedStep M N A σ y → y = ζStar) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar)) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ lcpResidual A σ (methodSeq M N A σ ζ₀ η)) atTop (𝓝 0)) := by
  obtain ⟨ζStar, hsol, huniq⟩ := hP.existsUnique_isLCPSolution σ
  have hfix : ζStar = projectedStep M N A σ ζStar :=
    (isLCPSolution_iff_eq_projectedStep hsplit hunit σ ζStar).mp hsol
  have hfix_uniq : ∀ y : ι → ℝ, y = projectedStep M N A σ y → y = ζStar := fun y hy ↦
    huniq y ((isLCPSolution_iff_eq_projectedStep hsplit hunit σ y).mpr hy)
  have hconv : ∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar) :=
    tendsto_methodSeq_of_perronRoot_lt_one hunit hρ hfix
  have hres : ∀ ζ₀ : ι → ℝ,
      Tendsto (fun η ↦ lcpResidual A σ (methodSeq M N A σ ζ₀ η)) atTop (𝓝 0) := fun ζ₀ ↦ by
    have h0 : lcpResidual A σ ζStar = 0 :=
      (lcpResidual_eq_zero_iff_isLCPSolution A σ ζStar).mpr hsol
    exact h0 ▸ (continuous_lcpResidual A σ).continuousAt.tendsto.comp (hconv ζ₀)
  refine ⟨ζStar, ⟨hsol, huniq, hfix, hfix_uniq, hconv, hres⟩, ?_⟩
  rintro y ⟨hy_sol, -, -, -, -, -⟩
  exact huniq y hy_sol

/-- **Global convergence for `P`-matrices (at a fixed point)**: if `A` is a `P`-matrix,
`ζStar` solves the fixed-point equation `ζStar = projectedStep M N A σ ζStar`, and
`perronRoot (iterationGainMatrix M N A) < 1`, then `ζStar` is the unique solution of `LCP(σ, A)`
and `methodSeq M N A σ ζ₀` converges to `ζStar` (with `lcpResidual → 0`) for every `ζ₀`. -/
theorem convergence_of_isPMatrix_at {A M N : Matrix ι ι ℝ} (hP : A.IsPMatrix)
    (hsplit : A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart))
    (hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart))
    (hρ : perronRoot (iterationGainMatrix M N A) < 1) {σ ζStar : ι → ℝ}
    (hsol : ζStar = projectedStep M N A σ ζStar) :
    IsLCPSolution A σ ζStar ∧
      (∀ y : ι → ℝ, IsLCPSolution A σ y → y = ζStar) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar)) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ lcpResidual A σ (methodSeq M N A σ ζ₀ η)) atTop (𝓝 0)) := by
  have hlcp : IsLCPSolution A σ ζStar :=
    (isLCPSolution_iff_eq_projectedStep hsplit hunit σ ζStar).mpr hsol
  have hconv : ∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar) :=
    tendsto_methodSeq_of_perronRoot_lt_one hunit hρ hsol
  have hres : ∀ ζ₀ : ι → ℝ,
      Tendsto (fun η ↦ lcpResidual A σ (methodSeq M N A σ ζ₀ η)) atTop (𝓝 0) := fun ζ₀ ↦ by
    have h0 : lcpResidual A σ ζStar = 0 :=
      (lcpResidual_eq_zero_iff_isLCPSolution A σ ζStar).mpr hlcp
    exact h0 ▸ (continuous_lcpResidual A σ).continuousAt.tendsto.comp (hconv ζ₀)
  exact ⟨hlcp, fun y hy ↦ eq_of_isLCPSolution_of_isPMatrix hP hy hlcp, hconv, hres⟩

/-- Complex spectral-radius formulation of `convergence_of_isPMatrix`. -/
theorem convergence_of_isPMatrix_spectralRadius {A M N : Matrix ι ι ℝ} (hP : A.IsPMatrix)
    (hsplit : A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart))
    (hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart))
    (hρ : spectralRadius ℂ ((iterationGainMatrix M N A).map Complex.ofReal) < 1) (σ : ι → ℝ) :
    ∃! ζStar : ι → ℝ,
      IsLCPSolution A σ ζStar ∧
      (∀ y : ι → ℝ, IsLCPSolution A σ y → y = ζStar) ∧
      ζStar = projectedStep M N A σ ζStar ∧
      (∀ y : ι → ℝ, y = projectedStep M N A σ y → y = ζStar) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar)) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ lcpResidual A σ (methodSeq M N A σ ζ₀ η)) atTop (𝓝 0)) := by
  have hρ_real : perronRoot (iterationGainMatrix M N A) < 1 := by
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hρ
    exact ENNReal.ofReal_lt_one.mp hρ
  exact convergence_of_isPMatrix hP hsplit hunit hρ_real σ

/-- Complex spectral-radius formulation of `convergence_of_isPMatrix_at`. -/
theorem convergence_of_isPMatrix_at_spectralRadius {A M N : Matrix ι ι ℝ} (hP : A.IsPMatrix)
    (hsplit : A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart))
    (hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart))
    (hρ : spectralRadius ℂ ((iterationGainMatrix M N A).map Complex.ofReal) < 1)
    {σ ζStar : ι → ℝ} (hsol : ζStar = projectedStep M N A σ ζStar) :
    IsLCPSolution A σ ζStar ∧
      (∀ y : ι → ℝ, IsLCPSolution A σ y → y = ζStar) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar)) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ lcpResidual A σ (methodSeq M N A σ ζ₀ η)) atTop (𝓝 0)) := by
  have hρ_real : perronRoot (iterationGainMatrix M N A) < 1 := by
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hρ
    exact ENNReal.ofReal_lt_one.mp hρ
  exact convergence_of_isPMatrix_at hP hsplit hunit hρ_real hsol

end PMatrixConvergence

/-! ### 2. Convergence analysis for `H₊`-matrices -/

section HPlusConvergence

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- In an H-compatible splitting `A = M - N` of an H₊-matrix `A`, the shifted matrix
`M + 2I + D_A` is an H₊-matrix and hence invertible (`IsUnit`). -/
theorem isUnit_shifted_of_isHPlusMatrix_of_isHCompatibleSplitting {A M N : Matrix ι ι ℝ}
    (hHp : A.IsHPlusMatrix) (hcompat : A.IsHCompatibleSplitting M N) :
    IsUnit (M + (2 : ℝ) • 1 + A.diagPart) := by
  have hshift : (M + (2 : ℝ) • 1 + A.diagPart).IsHPlusMatrix := by
    rw [diagPart_def]
    exact hHp.add_smul_one_add_diagonal_of_isHCompatibleSplitting hcompat (by norm_num)
      fun i ↦ (hHp.diag_pos i).le
  exact hshift.isHMatrix.isUnit

private lemma inv_mulVec_pos_of_isNonsingularMMatrix {Q : Matrix ι ι ℝ}
    (hQ : Q.IsNonsingularMMatrix) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (i : ι) :
    0 < (Q⁻¹ *ᵥ w) i := by
  have hinv := hQ.inv_isEntrywiseNonneg
  have hdet_ne : Q⁻¹.det ≠ 0 := by
    have hmul : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hQ.isUnit)
    intro h0
    have h1 : (Q * Q⁻¹).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hmul, Matrix.det_one] at h1
    exact one_ne_zero h1
  have hrow_ne : ∃ j : ι, Q⁻¹ i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hdet_ne (Matrix.det_eq_zero_of_row_eq_zero i hall)
  obtain ⟨j, hj⟩ := hrow_ne
  have hpos_ij : 0 < Q⁻¹ i j := lt_of_le_of_ne (hinv.apply i j) hj.symm
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hinv.apply i k) (hw k).le)
    ⟨j, Finset.mem_univ j, mul_pos hpos_ij (hw j)⟩

/-- Spectral-radius contraction for `H₊`-matrices with H-compatible splittings under either the
`1 ≤ A.diagPart` M-matrix condition or the `∀ i, A i i < 1` diagonal condition. -/
theorem perronRoot_iterationGainMatrix_lt_one_of_isHPlusMatrix {A M N : Matrix ι ι ℝ}
    (hHp : A.IsHPlusMatrix) (hcompat₁ : A.IsHCompatibleSplitting M N)
    (hcompat₂ : A.IsHCompatibleSplitting (M + 1 + A.diagPart) (N + 1 + A.diagPart))
    (hcase :
      ((∀ i j, (1 : Matrix ι ι ℝ) i j ≤ A.diagPart i j) ∧
        (A.comparisonMatrix + (2 : ℝ) • 1 - A.diagPart -
          (A.strictLowerNegPart + A.strictUpperNegPart).entrywiseAbs).IsNonsingularMMatrix) ∨
      (∀ i, A i i < 1)) :
    perronRoot (iterationGainMatrix M N A) < 1 := by
  have hMpos : ∀ i, 0 < M i i := hHp.diag_pos_left_of_isHCompatibleSplitting hcompat₁
  have hshift2 : (M + (2 : ℝ) • 1 + A.diagPart).IsHPlusMatrix := by
    rw [diagPart_def]
    exact hHp.add_smul_one_add_diagonal_of_isHCompatibleSplitting hcompat₁ (by norm_num)
      fun i ↦ (hHp.diag_pos i).le
  let Q : Matrix ι ι ℝ := M.comparisonMatrix + (2 : ℝ) • 1 + A.diagPart
  have hQ_eq : (M + (2 : ℝ) • 1 + A.diagPart).comparisonMatrix = Q := by
    let d : ι → ℝ := fun i ↦ 2 + A i i
    have hd : ∀ i, 0 ≤ d i := fun i ↦ by linarith [hHp.diag_pos i]
    have hadd1 : M + (2 : ℝ) • 1 + A.diagPart = M + diagonal d := by
      ext i j
      by_cases hij : i = j <;> simp [d, hij, add_assoc]
    have hadd2 : Q = M.comparisonMatrix + diagonal d := by
      ext i j
      by_cases hij : i = j <;> simp [Q, d, hij, add_assoc]
    rw [hadd1, hadd2]
    exact comparisonMatrix_add_diagonal_of_diag_nonneg (fun i ↦ (hMpos i).le) hd
  have hQ_M : Q.IsNonsingularMMatrix := hQ_eq ▸ hshift2.isHMatrix.isNonsingularMMatrix
  have hQ1_eq : (M + 1 + A.diagPart).comparisonMatrix = M.comparisonMatrix + 1 + A.diagPart := by
    let d : ι → ℝ := fun i ↦ 1 + A i i
    have hd : ∀ i, 0 ≤ d i := fun i ↦ by linarith [hHp.diag_pos i]
    have hadd1 : M + 1 + A.diagPart = M + diagonal d := by
      ext i j
      by_cases hij : i = j <;> simp [d, hij, add_assoc]
    have hadd2 : M.comparisonMatrix + 1 + A.diagPart = M.comparisonMatrix + diagonal d := by
      ext i j
      by_cases hij : i = j <;> simp [d, hij, add_assoc]
    rw [hadd1, hadd2]
    exact comparisonMatrix_add_diagonal_of_diag_nonneg (fun i ↦ (hMpos i).le) hd
  have hOst : ∀ i j, (M + (2 : ℝ) • 1 + A.diagPart)⁻¹.entrywiseAbs i j ≤ Q⁻¹ i j := by
    intro i j
    rw [← hQ_eq]
    exact hshift2.isHMatrix.entrywiseAbs_inv_le i j
  let B : Matrix ι ι ℝ := A.strictLowerNegPart + A.strictUpperNegPart
  have hA_sub : A - 1 = (A.diagPart - 1) - B := by
    have hdec := eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
    ext i j
    have hij := congr_fun₂ hdec i j
    simp only [B, Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    linarith
  have hA1_abs : ∀ i j, (A - 1).entrywiseAbs i j ≤
      ((A.diagPart - 1).entrywiseAbs + B.entrywiseAbs) i j := fun i j ↦ by
    rw [hA_sub]
    exact entrywiseAbs_sub_le (A.diagPart - 1) B i j
  let R : Matrix ι ι ℝ :=
    Q⁻¹ * ((N + 1 + A.diagPart).entrywiseAbs + (A.diagPart - 1).entrywiseAbs + B.entrywiseAbs)
  have hTR : ∀ i j, iterationGainMatrix M N A i j ≤ R i j := fun i j ↦ by
    dsimp only [R]
    rw [iterationGainMatrix_def, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hleft := hOst i k
    have hright : ((N + 1 + A.diagPart).entrywiseAbs + (A - 1).entrywiseAbs) k j ≤
        ((N + 1 + A.diagPart).entrywiseAbs +
          (A.diagPart - 1).entrywiseAbs + B.entrywiseAbs) k j := by
      have hA := hA1_abs k j
      simp only [Matrix.add_apply] at hA ⊢
      linarith
    have hnn_r : 0 ≤ ((N + 1 + A.diagPart).entrywiseAbs + (A - 1).entrywiseAbs) k j :=
      add_nonneg (entrywiseAbs_nonneg _ k j) (entrywiseAbs_nonneg _ k j)
    have hnn_Q : 0 ≤ Q⁻¹ i k := hQ_M.inv_isEntrywiseNonneg.apply i k
    exact mul_le_mul hleft hright hnn_r hnn_Q
  have hQ_inv_mul : Q⁻¹ * Q = 1 :=
    Matrix.nonsing_inv_mul Q (Q.isUnit_iff_isUnit_det.mp hQ_M.isUnit)
  have hcompat_rel : Q - (N + 1 + A.diagPart).entrywiseAbs = A.comparisonMatrix + 1 := by
    have hcmp := hcompat₂.comparisonMatrix_eq
    rw [hQ1_eq] at hcmp
    ext i j
    have hij := congr_fun₂ hcmp i j
    simp only [Q, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hij ⊢
    linarith
  have hT_nonneg : (iterationGainMatrix M N A).IsEntrywiseNonneg :=
    iterationGainMatrix_isEntrywiseNonneg M N A
  rcases hcase with ⟨hDge, hCM⟩ | hDlt
  · have hD1_abs : (A.diagPart - 1).entrywiseAbs = A.diagPart - 1 := by
      rw [entrywiseAbs_eq_self_iff_isEntrywiseNonneg, isEntrywiseNonneg_iff]
      intro i j
      rw [Matrix.sub_apply, sub_nonneg]
      exact hDge i j
    let C₁ : Matrix ι ι ℝ := A.comparisonMatrix + (2 : ℝ) • 1 - A.diagPart - B.entrywiseAbs
    have hR_eq : R = 1 - Q⁻¹ * C₁ := by
      have hbr : (N + 1 + A.diagPart).entrywiseAbs + (A.diagPart - 1).entrywiseAbs +
          B.entrywiseAbs = Q - C₁ := by
        rw [hD1_abs]
        ext i j
        have hij := congr_fun₂ hcompat_rel i j
        simp only [C₁, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul] at hij ⊢
        linarith
      rw [show R = Q⁻¹ * (Q - C₁) by simp only [R, hbr], Matrix.mul_sub, hQ_inv_mul]
    obtain ⟨v, hv_pos, hv_C⟩ := hCM.exists_pos_mulVec_pos
    refine perronRoot_lt_one_of_pos_mulVec_lt hT_nonneg hv_pos fun i ↦ ?_
    have hTv : (iterationGainMatrix M N A *ᵥ v) i ≤ (R *ᵥ v) i :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hTR i j) (hv_pos j).le
    have hRv : (R *ᵥ v) i = v i - (Q⁻¹ *ᵥ (C₁ *ᵥ v)) i := by
      rw [hR_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply]
    have hQpos : 0 < (Q⁻¹ *ᵥ (C₁ *ᵥ v)) i :=
      inv_mulVec_pos_of_isNonsingularMMatrix hQ_M hv_C i
    linarith
  · have hD1_abs : (A.diagPart - 1).entrywiseAbs = 1 - A.diagPart := by
      ext i j
      rw [entrywiseAbs_apply, Real.norm_eq_abs, Matrix.sub_apply, Matrix.sub_apply]
      by_cases hij : i = j
      · subst hij
        simp only [diagPart_apply_eq, Matrix.one_apply_eq]
        rw [abs_of_neg (sub_neg.mpr (hDlt i)), neg_sub]
      · simp [hij]
    have hcomb_eq : Q - ((N + 1 + A.diagPart).entrywiseAbs + (1 - A.diagPart) +
        B.entrywiseAbs) = (2 : ℝ) • A.comparisonMatrix := by
      ext i j
      have hcr := congr_fun₂ hcompat_rel i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hcr ⊢
      by_cases hij : i = j
      · subst hij
        have hBii : B.entrywiseAbs i i = 0 := by
          simp [B, entrywiseAbs_apply]
        have hAi_pos : 0 < A i i := hHp.diag_pos i
        have hcmp_ii : A.comparisonMatrix i i = A i i := by
          rw [comparisonMatrix_apply_self, Real.norm_eq_abs, abs_of_pos hAi_pos]
        rw [hBii]
        simp only [diagPart_apply_eq, Matrix.one_apply_eq] at hcr ⊢
        linarith
      · have hB_ij : B.entrywiseAbs i j = |A i j| := by
          rw [entrywiseAbs_apply, Real.norm_eq_abs]
          simp only [B, Matrix.add_apply, strictLowerNegPart_apply, strictUpperNegPart_apply]
          rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
          · simp [hij_lt, not_lt_of_gt hij_lt]
          · simp [hij_gt, not_lt_of_gt hij_gt]
        have hcmp_ij : A.comparisonMatrix i j = -|A i j| := by
          rw [comparisonMatrix_apply_ne A hij, Real.norm_eq_abs]
        rw [Matrix.one_apply_ne hij] at hcr
        rw [diagPart_apply_ne A hij, Matrix.one_apply_ne hij, hB_ij]
        linarith
    have hR_eq : R = 1 - Q⁻¹ * ((2 : ℝ) • A.comparisonMatrix) := by
      have hbr : (N + 1 + A.diagPart).entrywiseAbs + (A.diagPart - 1).entrywiseAbs +
          B.entrywiseAbs = Q - (2 : ℝ) • A.comparisonMatrix := by
        rw [hD1_abs]
        ext i j
        have hc := congr_fun₂ hcomb_eq i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hc ⊢
        linarith
      rw [show R = Q⁻¹ * (Q - (2 : ℝ) • A.comparisonMatrix) by simp only [R, hbr],
        Matrix.mul_sub, hQ_inv_mul]
    obtain ⟨v, hv_pos, hv_A⟩ := hHp.isHMatrix.isNonsingularMMatrix.exists_pos_mulVec_pos
    have hv_2A : ∀ i, 0 < (((2 : ℝ) • A.comparisonMatrix) *ᵥ v) i := fun i ↦ by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      exact mul_pos two_pos (hv_A i)
    refine perronRoot_lt_one_of_pos_mulVec_lt hT_nonneg hv_pos fun i ↦ ?_
    have hTv : (iterationGainMatrix M N A *ᵥ v) i ≤ (R *ᵥ v) i :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hTR i j) (hv_pos j).le
    have hRv : (R *ᵥ v) i = v i - (Q⁻¹ *ᵥ (((2 : ℝ) • A.comparisonMatrix) *ᵥ v)) i := by
      rw [hR_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply]
    have hQpos : 0 < (Q⁻¹ *ᵥ (((2 : ℝ) • A.comparisonMatrix) *ᵥ v)) i :=
      inv_mulVec_pos_of_isNonsingularMMatrix hQ_M hv_2A i
    linarith

/-- **Global convergence for `H₊`-matrices (existence, uniqueness, and convergence)**: if `A` is
an `H₊`-matrix with H-compatible splittings `⟨A⟩ = ⟨M⟩ - |N| = ⟨M + I + D_A⟩ - |N + I + D_A|`
and satisfies either the `1 ≤ A.diagPart` M-matrix regime or `∀ i, A i i < 1`, then `LCP(σ, A)`
has a unique solution `ζStar` which is the unique fixed point of `projectedStep M N A σ`, and
`methodSeq M N A σ ζ₀` converges to `ζStar` (with `lcpResidual → 0`) for every `ζ₀`. -/
theorem convergence_of_isHPlusMatrix {A M N : Matrix ι ι ℝ} (hHp : A.IsHPlusMatrix)
    (hcompat₁ : A.IsHCompatibleSplitting M N)
    (hcompat₂ : A.IsHCompatibleSplitting (M + 1 + A.diagPart) (N + 1 + A.diagPart))
    (hcase :
      ((∀ i j, (1 : Matrix ι ι ℝ) i j ≤ A.diagPart i j) ∧
        (A.comparisonMatrix + (2 : ℝ) • 1 - A.diagPart -
          (A.strictLowerNegPart + A.strictUpperNegPart).entrywiseAbs).IsNonsingularMMatrix) ∨
      (∀ i, A i i < 1))
    (σ : ι → ℝ) :
    ∃! ζStar : ι → ℝ,
      IsLCPSolution A σ ζStar ∧
      (∀ y : ι → ℝ, IsLCPSolution A σ y → y = ζStar) ∧
      ζStar = projectedStep M N A σ ζStar ∧
      (∀ y : ι → ℝ, y = projectedStep M N A σ y → y = ζStar) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar)) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ lcpResidual A σ (methodSeq M N A σ ζ₀ η)) atTop (𝓝 0)) :=
  convergence_of_isPMatrix hHp.isPMatrix
    (by
      rw [hcompat₁.eq_sub]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply]
      ring)
    (isUnit_shifted_of_isHPlusMatrix_of_isHCompatibleSplitting hHp hcompat₁)
    (perronRoot_iterationGainMatrix_lt_one_of_isHPlusMatrix hHp hcompat₁ hcompat₂ hcase) σ

/-- **Global convergence for `H₊`-matrices (at a fixed point)**: fixed-point version of
`convergence_of_isHPlusMatrix`. -/
theorem convergence_of_isHPlusMatrix_at {A M N : Matrix ι ι ℝ} (hHp : A.IsHPlusMatrix)
    (hcompat₁ : A.IsHCompatibleSplitting M N)
    (hcompat₂ : A.IsHCompatibleSplitting (M + 1 + A.diagPart) (N + 1 + A.diagPart))
    (hcase :
      ((∀ i j, (1 : Matrix ι ι ℝ) i j ≤ A.diagPart i j) ∧
        (A.comparisonMatrix + (2 : ℝ) • 1 - A.diagPart -
          (A.strictLowerNegPart + A.strictUpperNegPart).entrywiseAbs).IsNonsingularMMatrix) ∨
      (∀ i, A i i < 1))
    {σ ζStar : ι → ℝ} (hsol : ζStar = projectedStep M N A σ ζStar) :
    IsLCPSolution A σ ζStar ∧
      (∀ y : ι → ℝ, IsLCPSolution A σ y → y = ζStar) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar)) ∧
      (∀ ζ₀ : ι → ℝ, Tendsto (fun η ↦ lcpResidual A σ (methodSeq M N A σ ζ₀ η)) atTop (𝓝 0)) :=
  convergence_of_isPMatrix_at hHp.isPMatrix
    (by
      rw [hcompat₁.eq_sub]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply]
      ring)
    (isUnit_shifted_of_isHPlusMatrix_of_isHCompatibleSplitting hHp hcompat₁)
    (perronRoot_iterationGainMatrix_lt_one_of_isHPlusMatrix hHp hcompat₁ hcompat₂ hcase) hsol

end HPlusConvergence

/-! ### 3. Joint intended-domain non-vacuity witnesses -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness for `P`-matrix convergence on `Fin 3`:
the circulant `P`-matrix `![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]` is neither symmetric, nor an
`H`-matrix, nor a `Z`-matrix, yet with splitting `(M, N) = (A, 0)` and nontrivial right-hand side
`σ = ![-1, 0, 1]` it satisfies `perronRoot (iterationGainMatrix M N A) < 1` and converges globally
to the unique LCP solution with `lcpResidual → 0`. -/
theorem exists_isPMatrix_convergence_witness_finThree :
    ∃ (A M N : Matrix (Fin 3) (Fin 3) ℝ) (σ : Fin 3 → ℝ),
      A.IsPMatrix ∧ ¬ A.IsSymm ∧ ¬ A.IsHMatrix ∧ ¬ A.IsZMatrix ∧
      A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart) ∧
      IsUnit (M + (2 : ℝ) • 1 + A.diagPart) ∧
      perronRoot (iterationGainMatrix M N A) < 1 ∧
      ∃! ζStar : Fin 3 → ℝ,
        IsLCPSolution A σ ζStar ∧
        (∀ y : Fin 3 → ℝ, IsLCPSolution A σ y → y = ζStar) ∧
        (∀ ζ₀ : Fin 3 → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar)) ∧
        (∀ ζ₀ : Fin 3 →
          ℝ, Tendsto (fun η ↦ lcpResidual A σ (methodSeq M N A σ ζ₀ η)) atTop (𝓝 0)) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 1, 0], ![0, 1, 1], ![1, 0, 1]]
  let M : Matrix (Fin 3) (Fin 3) ℝ := A
  let N : Matrix (Fin 3) (Fin 3) ℝ := 0
  let σ : Fin 3 → ℝ := ![-1, 0, 1]
  have hP : A.IsPMatrix := by
    refine (A.isPMatrix_tfae.out 1 3).mpr fun x hx ↦ ?_
    have hAx0 : (A *ᵥ x) 0 = x 0 + x 1 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hAx1 : (A *ᵥ x) 1 = x 1 + x 2 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hAx2 : (A *ᵥ x) 2 = x 2 + x 0 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_comm]
    have hsum_pos : 0 < x 0 * (A *ᵥ x) 0 + x 1 * (A *ᵥ x) 1 + x 2 * (A *ᵥ x) 2 := by
      by_contra hle
      push Not at hle
      have hsq : (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + (x 2 + x 0) ^ 2 ≤ 0 := by
        rw [hAx0, hAx1, hAx2] at hle
        linarith
      have h01 : x 0 + x 1 = 0 := by nlinarith [sq_nonneg (x 1 + x 2), sq_nonneg (x 2 + x 0)]
      have h12 : x 1 + x 2 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 2 + x 0)]
      have h20 : x 2 + x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2)]
      apply hx
      ext i
      fin_cases i <;> simp <;> linarith
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    linarith
  have hnotSymm : ¬ A.IsSymm := fun hS ↦ by
    have h01 := congr_fun₂ hS 0 1
    norm_num [A] at h01
  have hnotH : ¬ A.IsHMatrix := fun hH ↦ by
    obtain ⟨v, -, hv_cmp⟩ := hH.isNonsingularMMatrix.exists_pos_mulVec_pos
    have h0 := hv_cmp 0
    have h1 := hv_cmp 1
    have h2 := hv_cmp 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    have hc00 : A.comparisonMatrix 0 0 = 1 := by simp [A, comparisonMatrix_apply_self]
    have hc01 : A.comparisonMatrix 0 1 = -1 := by
      rw [comparisonMatrix_apply_ne A (by decide : (0 : Fin 3) ≠ 1)]
      norm_num [A]
    have hc02 : A.comparisonMatrix 0 2 = 0 := by
      rw [comparisonMatrix_apply_ne A (by decide : (0 : Fin 3) ≠ 2)]
      norm_num [A]
    have hc10 : A.comparisonMatrix 1 0 = 0 := by
      rw [comparisonMatrix_apply_ne A (by decide : (1 : Fin 3) ≠ 0)]
      norm_num [A]
    have hc11 : A.comparisonMatrix 1 1 = 1 := by simp [A, comparisonMatrix_apply_self]
    have hc12 : A.comparisonMatrix 1 2 = -1 := by
      rw [comparisonMatrix_apply_ne A (by decide : (1 : Fin 3) ≠ 2)]
      norm_num [A]
    have hc20 : A.comparisonMatrix 2 0 = -1 := by
      rw [comparisonMatrix_apply_ne A (by decide : (2 : Fin 3) ≠ 0)]
      norm_num [A]
    have hc21 : A.comparisonMatrix 2 1 = 0 := by
      rw [comparisonMatrix_apply_ne A (by decide : (2 : Fin 3) ≠ 1)]
      norm_num [A]
    have hc22 : A.comparisonMatrix 2 2 = 1 := by simp [A, comparisonMatrix_apply_self]
    rw [hc00, hc01, hc02] at h0
    rw [hc10, hc11, hc12] at h1
    rw [hc20, hc21, hc22] at h2
    linarith
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    have h01 := hZ.offDiag_nonpos (show (0 : Fin 3) ≠ 1 by decide)
    norm_num [A] at h01
  have hsplit : A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart) := by
    ext i j
    simp [M, N]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := M + (2 : ℝ) • 1 + A.diagPart
  let Qinv : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 65 : ℝ) • Matrix.of ![![(16 : ℝ), -4, 1], ![1, 16, -4], ![-4, 1, 16]]
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Qinv, M, A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQinvQ : Qinv * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Qinv, M, A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart) := ⟨⟨Q, Qinv, hQQinv, hQinvQ⟩, rfl⟩
  have hQ_inv_eq : (M + (2 : ℝ) • 1 + A.diagPart)⁻¹ = Qinv :=
    Matrix.inv_eq_right_inv hQQinv
  let v : Fin 3 → ℝ := fun _ ↦ 1
  have hv_pos : ∀ i : Fin 3, 0 < v i := fun _ ↦ zero_lt_one
  have hρ : perronRoot (iterationGainMatrix M N A) < 1 := by
    refine perronRoot_lt_one_of_pos_mulVec_lt (iterationGainMatrix_isEntrywiseNonneg M N A) hv_pos
      fun i ↦ ?_
    rw [iterationGainMatrix_def, hQ_inv_eq]
    fin_cases i <;>
      simp [v, Qinv, N, A, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
        entrywiseAbs_apply, Real.norm_eq_abs] <;>
      norm_num
  obtain ⟨ζStar, ⟨hsol, huniq_lcp, _, _, hconv, hres⟩, _⟩ :=
    convergence_of_isPMatrix hP hsplit hunit hρ σ
  exact ⟨A, M, N, σ, hP, hnotSymm, hnotH, hnotZ, hsplit, hunit, hρ, ζStar,
    ⟨hsol, huniq_lcp, hconv, hres⟩, fun y ⟨hy_sol, _, _, _⟩ ↦ huniq_lcp y hy_sol⟩

private lemma isNonsingularMMatrix_of_isStrictlyRowDiagDominant_finTwo
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hZ : C.IsZMatrix) (hdom : C.IsStrictlyRowDiagDominant)
    (hdiag : ∀ i, 0 < C i i) : C.IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom hdiag⟩

/-- Joint intended-domain non-vacuity witness for the `1 ≤ A.diagPart` `H₊`-convergence regime:
the non-symmetric, non-Z-matrix `H₊`-matrix `![![2, 1/4], ![-1/4, 2]]` with NPGS splitting
`(M, N)` and nontrivial right-hand side `σ = ![1, -1]` satisfies all `1 ≤ A.diagPart` M-matrix
hypotheses and converges globally to the unique LCP solution. -/
theorem exists_isHPlusMatrix_convergence_case1_witness_finTwo :
    ∃ (A M N : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ),
      A.IsHPlusMatrix ∧ ¬ A.IsZMatrix ∧ ¬ A.IsSymm ∧
      A.IsHCompatibleSplitting M N ∧
      A.IsHCompatibleSplitting (M + 1 + A.diagPart) (N + 1 + A.diagPart) ∧
      (∀ i j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ≤ A.diagPart i j) ∧
      (A.comparisonMatrix + (2 : ℝ) • 1 - A.diagPart -
        (A.strictLowerNegPart + A.strictUpperNegPart).entrywiseAbs).IsNonsingularMMatrix ∧
      perronRoot (iterationGainMatrix M N A) < 1 ∧
      ∃! ζStar : Fin 2 → ℝ,
        IsLCPSolution A σ ζStar ∧
        (∀ y : Fin 2 → ℝ, IsLCPSolution A σ y → y = ζStar) ∧
        ∀ ζ₀ : Fin 2 → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1 / 4], ![-1 / 4, 2]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := npgsM A
  let N : Matrix (Fin 2) (Fin 2) ℝ := npgsN A
  let σ : Fin 2 → ℝ := ![1, -1]
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    have h01 := hZ.offDiag_nonpos (show (0 : Fin 2) ≠ 1 by decide)
    norm_num [A] at h01
  have hnotSymm : ¬ A.IsSymm := fun hS ↦ by
    have h01 := congr_fun₂ hS 0 1
    norm_num [A] at h01
  have hdom_A : A.comparisonMatrix.IsStrictlyRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_two] <;> norm_num
  have hHp : A.IsHPlusMatrix :=
    ⟨isNonsingularMMatrix_of_isStrictlyRowDiagDominant_finTwo
      (comparisonMatrix_isZMatrix A) hdom_A fun i ↦ by fin_cases i <;> norm_num [A],
      fun i ↦ by fin_cases i <;> norm_num [A]⟩
  have hsplit_MN : A = M - N := by
    have h := eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
    ext i j
    have hij := congr_fun₂ h i j
    simp only [M, N, npgsM_def, npgsN_def, Matrix.sub_apply] at hij ⊢
    linarith
  have hcompat₁ : A.IsHCompatibleSplitting M N := by
    refine ⟨hsplit_MN, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, M, N, npgsM_def, npgsN_def]
  have hcompat₂ : A.IsHCompatibleSplitting (M + 1 + A.diagPart) (N + 1 + A.diagPart) := by
    refine ⟨by ext i j; have hij := congr_fun₂ hsplit_MN i j; simp at hij ⊢; linarith, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, M, N, npgsM_def, npgsN_def, Real.norm_eq_abs] <;> norm_num
  have hDge : ∀ i j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ≤ A.diagPart i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hCM : (A.comparisonMatrix + (2 : ℝ) • 1 - A.diagPart -
      (A.strictLowerNegPart + A.strictUpperNegPart).entrywiseAbs).IsNonsingularMMatrix := by
    let C := A.comparisonMatrix + (2 : ℝ) • 1 - A.diagPart -
      (A.strictLowerNegPart + A.strictUpperNegPart).entrywiseAbs
    have hCZ : C.IsZMatrix := by
      rw [isZMatrix_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simp [C, A]
    have hCdom : C.IsStrictlyRowDiagDominant := fun i ↦ by
      fin_cases i <;> simp [C, A, offDiagRowSum_def, Fin.sum_univ_two, Real.norm_eq_abs] <;>
        norm_num
    have hCdiag : ∀ i, 0 < C i i := fun i ↦ by
      fin_cases i <;> simp [C, A]
    exact isNonsingularMMatrix_of_isStrictlyRowDiagDominant_finTwo hCZ hCdom hCdiag
  have hρ : perronRoot (iterationGainMatrix M N A) < 1 :=
    perronRoot_iterationGainMatrix_lt_one_of_isHPlusMatrix hHp hcompat₁ hcompat₂
      (Or.inl ⟨hDge, hCM⟩)
  obtain ⟨ζStar, ⟨hsol, huniq_lcp, _, _, hconv, _⟩, _⟩ :=
    convergence_of_isHPlusMatrix hHp hcompat₁ hcompat₂ (Or.inl ⟨hDge, hCM⟩) σ
  exact ⟨A, M, N, σ, hHp, hnotZ, hnotSymm, hcompat₁, hcompat₂, hDge, hCM, hρ, ζStar,
    ⟨hsol, huniq_lcp, hconv⟩, fun y ⟨hy_sol, _, _⟩ ↦ huniq_lcp y hy_sol⟩

/-- Joint intended-domain non-vacuity witness for the `∀ i, A i i < 1` `H₊`-convergence regime:
the non-symmetric, non-Z-matrix `H₊`-matrix `![![1/2, 1/8], ![-1/8, 1/2]]` with NPGS splitting
`(M, N)` and nontrivial right-hand side `σ = ![1, -1]` satisfies `∀ i, A i i < 1` alongside both
H-compatibility conditions and converges globally to the unique LCP solution. -/
theorem exists_isHPlusMatrix_convergence_case2_witness_finTwo :
    ∃ (A M N : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ),
      A.IsHPlusMatrix ∧ ¬ A.IsZMatrix ∧ ¬ A.IsSymm ∧
      A.IsHCompatibleSplitting M N ∧
      A.IsHCompatibleSplitting (M + 1 + A.diagPart) (N + 1 + A.diagPart) ∧
      (∀ i, A i i < 1) ∧
      perronRoot (iterationGainMatrix M N A) < 1 ∧
      ∃! ζStar : Fin 2 → ℝ,
        IsLCPSolution A σ ζStar ∧
        (∀ y : Fin 2 → ℝ, IsLCPSolution A σ y → y = ζStar) ∧
        ∀ ζ₀ : Fin 2 → ℝ, Tendsto (fun η ↦ methodSeq M N A σ ζ₀ η) atTop (𝓝 ζStar) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 8], ![-1 / 8, 1 / 2]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := npgsM A
  let N : Matrix (Fin 2) (Fin 2) ℝ := npgsN A
  let σ : Fin 2 → ℝ := ![1, -1]
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    have h01 := hZ.offDiag_nonpos (show (0 : Fin 2) ≠ 1 by decide)
    norm_num [A] at h01
  have hnotSymm : ¬ A.IsSymm := fun hS ↦ by
    have h01 := congr_fun₂ hS 0 1
    norm_num [A] at h01
  have hdom_A : A.comparisonMatrix.IsStrictlyRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_two] <;> norm_num
  have hHp : A.IsHPlusMatrix :=
    ⟨isNonsingularMMatrix_of_isStrictlyRowDiagDominant_finTwo
      (comparisonMatrix_isZMatrix A) hdom_A fun i ↦ by fin_cases i <;> norm_num [A],
      fun i ↦ by fin_cases i <;> norm_num [A]⟩
  have hsplit_MN : A = M - N := by
    have h := eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
    ext i j
    have hij := congr_fun₂ h i j
    simp only [M, N, npgsM_def, npgsN_def, Matrix.sub_apply] at hij ⊢
    linarith
  have hcompat₁ : A.IsHCompatibleSplitting M N := by
    refine ⟨hsplit_MN, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, M, N, npgsM_def, npgsN_def]
  have hcompat₂ : A.IsHCompatibleSplitting (M + 1 + A.diagPart) (N + 1 + A.diagPart) := by
    refine ⟨by ext i j; have hij := congr_fun₂ hsplit_MN i j; simp at hij ⊢; linarith, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, M, N, npgsM_def, npgsN_def, Real.norm_eq_abs] <;> norm_num
  have hDlt : ∀ i, A i i < 1 := fun i ↦ by fin_cases i <;> norm_num [A]
  have hρ : perronRoot (iterationGainMatrix M N A) < 1 :=
    perronRoot_iterationGainMatrix_lt_one_of_isHPlusMatrix hHp hcompat₁ hcompat₂ (Or.inr hDlt)
  obtain ⟨ζStar, ⟨hsol, huniq_lcp, _, _, hconv, _⟩, _⟩ :=
    convergence_of_isHPlusMatrix hHp hcompat₁ hcompat₂ (Or.inr hDlt) σ
  exact ⟨A, M, N, σ, hHp, hnotZ, hnotSymm, hcompat₁, hcompat₂, hDlt, hρ, ζStar,
    ⟨hsol, huniq_lcp, hconv⟩, fun y ⟨hy_sol, _, _⟩ ↦ huniq_lcp y hy_sol⟩

end NonVacuity

end Papers.arxiv_2305_05341
