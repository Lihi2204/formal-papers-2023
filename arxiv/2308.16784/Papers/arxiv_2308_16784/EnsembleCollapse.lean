module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuigen Liu, Sebastian Reich, and Xin T. Tong, "Dropout ensemble Kalman inversion for high
dimensional inverse problems", arXiv:2308.16784, https://arxiv.org/abs/2308.16784 (published in
SIAM J. Numer. Anal., 2025, https://doi.org/10.1137/23m159860x). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2308_16784.Defs

import Papers.arxiv_2308_16784.MatrixAnalysis
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Controllable Ensemble Collapse and Diagonal Lower Bounds

Deterministic spectral evolution of the DEKI empirical covariance matrix `C_n^{uu}` under adaptive
step sizes `h_n = θ * ‖C_n^{uu}‖⁻¹`, establishing rank invariance, uniform modified condition
number bounds, exponential operator-norm collapse, range invariance, and uniform diagonal lower
bounds relative to the initial range projector.

## Main declarations
- Linearized deviation and covariance evolution:
  `Papers.arxiv_2308_16784.dekiDevStep_eq_inv_mul`,
  `Papers.arxiv_2308_16784.empCov_mulVec_self`,
  `Papers.arxiv_2308_16784.empCov_dekiDevStep_eq`.
- Sorted eigenvalue cutoffs, modified condition number, and adaptive collapse:
  `Papers.arxiv_2308_16784.eigenvalues₀_pos_iff_lt_rank`,
  `Papers.arxiv_2308_16784.eigenvalues₀_rank_sub_one_pos`,
  `Papers.arxiv_2308_16784.modCondNum`, `Papers.arxiv_2308_16784.one_le_modCondNum`,
  `Papers.arxiv_2308_16784.modCondNum_pos`, `Papers.arxiv_2308_16784.inv_modCondNum_mul_norm`,
  `Papers.arxiv_2308_16784.condUpperBound`, `Papers.arxiv_2308_16784.one_le_condUpperBound`,
  `Papers.arxiv_2308_16784.condUpperBound_pos`,
  `Papers.arxiv_2308_16784.empCov_dekiDevSeq_loewner_step`,
  `Papers.arxiv_2308_16784.eigenvalues₀_empCov_dekiDevSeq_step`,
  `Papers.arxiv_2308_16784.rank_empCov_dekiDevSeq`,
  `Papers.arxiv_2308_16784.modCondNum_dekiDevSeq_le`,
  `Papers.arxiv_2308_16784.l2_opNorm_empCov_dekiDevSeq_step`,
  `Papers.arxiv_2308_16784.l2_opNorm_empCov_dekiDevSeq_le`,
  `Papers.arxiv_2308_16784.empCov_dekiDevSeq_ne_zero`,
  `Papers.arxiv_2308_16784.l2_opNorm_empCov_dekiDevSeq_pos`.
- Range invariance, orthogonal projector matrix, and diagonal lower bounds:
  `Papers.arxiv_2308_16784.range_empCov_eq_span`,
  `Papers.arxiv_2308_16784.span_dekiDevStep_eq`, `Papers.arxiv_2308_16784.span_dekiDevSeq_eq`,
  `Papers.arxiv_2308_16784.range_empCov_dekiDevSeq_eq`, `Papers.arxiv_2308_16784.projMatrix`,
  `Papers.arxiv_2308_16784.toEuclideanLin_projMatrix`,
  `Papers.arxiv_2308_16784.projMatrix_range_eq_mul_covariancePseudoInverse`,
  `Papers.arxiv_2308_16784.projMatrix_diag_mem_Icc`,
  `Papers.arxiv_2308_16784.posSemidef_diag_eq_sum_eigenvalues₀`,
  `Papers.arxiv_2308_16784.projMatrix_diag_eq`, `Papers.arxiv_2308_16784.trace_projMatrix`,
  `Papers.arxiv_2308_16784.diag_empCov_dekiDevSeq_ge`,
  `Papers.arxiv_2308_16784.min_diag_empCov_dekiDevSeq_ge`,
  `Papers.arxiv_2308_16784.projMatrix_diag_pos_iff`,
  `Papers.arxiv_2308_16784.pos_min_diag_projMatrix_iff`.

## Source correspondence
- `DEKI.tex`: Section 3.2.

## Formalization Notes
- In the proof of `\label{prop:ensemble_collapse}`, the intermediate
  matrix-square sandwich `C_n (I + M^2 h_n C_n)^{-2} ⪯ C_{n+1} ⪯ C_n (I + γ^2 h_n C_n)^{-2}`
  relies on `\label{lem:Ccmp}`, which does not hold in the Loewner order for noncommuting matrices
  (see `Papers/arxiv_2308_16784/MatrixAnalysis.lean`). The downstream linear-resolvent Loewner
  sandwich `C_n (I + 3 M^2 h_n C_n)^{-1} ⪯ C_{n+1} ⪯ C_n (I + 2 γ^2 h_n C_n)^{-1}`, the sorted
  eigenvalue sandwich `\label{eq:pfCEigenBound}`, the condition-number bound
  `\label{eq:KappaBound}`, the exponential operator-norm collapse, and all statements of
  `\label{prop:ensemble_collapse}` and `\label{prop:ensemble_collapse_diag}` hold as stated via the
  repaired resolvent and operator-norm bounds `kalman_cov_loewner_lower`,
  `kalman_cov_loewner_upper`, and `l2_opNorm_kalman_cov_le`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16784

open Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Matrix Evolution of the Empirical Covariance (`eq:pfDeviLinear`) -/

section CovarianceEvolution

/-- Sherman-Morrison-Woodbury resolvent form of a single linearized DEKI deviation step: for
`2 ≤ J` and `0 ≤ h`, `dekiDevStep Hlin h τ j = (1 + h • (empCov τ τ * (Hlinᵀ * Hlin)))⁻¹ *ᵥ τ j`. -/
theorem dekiDevStep_eq_inv_mul {d_u d_z J : ℕ} (hJ : 2 ≤ J) {h : ℝ} (hh : 0 ≤ h)
    (τ : Fin J → EuclideanSpace ℝ (Fin d_u)) (Hlin : Matrix (Fin d_z) (Fin d_u) ℝ)
    (j : Fin J) :
    dekiDevStep Hlin h τ j =
      WithLp.toLp 2 ((1 + h • (empCov τ τ * (Hlinᵀ * Hlin)))⁻¹ *ᵥ (τ j).ofLp) := by
  let C := empCov τ τ
  have hC : C.PosSemidef := posSemidef_empCov_self hJ τ
  have hsmw := one_sub_kalmanGain_eq_inv hC Hlin hh
  apply WithLp.ofLp_injective 2
  have hdef : (dekiDevStep Hlin h τ j).ofLp =
      (τ j).ofLp -
        (h • C * Hlinᵀ * (1 + h • (Hlin * C * Hlinᵀ))⁻¹ * Hlin) *ᵥ (τ j).ofLp := rfl
  rw [hdef, WithLp.ofLp_toLp, ← hsmw, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [C, Matrix.smul_mul]

/-- Congruence of the empirical self-covariance under a linear map `M`: transforming every
ensemble member by `M` transforms `empCov τ τ` to `M * empCov τ τ * Mᵀ`. -/
theorem empCov_mulVec_self {d₁ d₂ J : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    (τ : Fin J → EuclideanSpace ℝ (Fin d₂)) :
    empCov (fun j ↦ WithLp.toLp 2 (M *ᵥ (τ j).ofLp))
        (fun j ↦ WithLp.toLp 2 (M *ᵥ (τ j).ofLp)) =
      M * empCov τ τ * Mᵀ := by
  ext s t
  simp only [empCov_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← mul_sum]
  simpa only [mul_sum] using sum_congr rfl fun j _ ↦ by ring

/-- Exact one-step matrix evolution of the empirical covariance under `dekiDevStep`: for `2 ≤ J`
and `0 ≤ h`, `C' = (1 + h • (C * Hlinᵀ * Hlin))⁻¹ * C * (1 + h • (Hlinᵀ * Hlin * C))⁻¹`. -/
theorem empCov_dekiDevStep_eq {d_u d_z J : ℕ} (hJ : 2 ≤ J) {h : ℝ} (hh : 0 ≤ h)
    (τ : Fin J → EuclideanSpace ℝ (Fin d_u)) (Hlin : Matrix (Fin d_z) (Fin d_u) ℝ) :
    empCov (dekiDevStep Hlin h τ) (dekiDevStep Hlin h τ) =
      (1 + h • (empCov τ τ * (Hlinᵀ * Hlin)))⁻¹ * empCov τ τ *
        (1 + h • ((Hlinᵀ * Hlin) * empCov τ τ))⁻¹ := by
  let C := empCov τ τ
  let A := Hlinᵀ * Hlin
  have hstep : dekiDevStep Hlin h τ =
      fun j ↦ WithLp.toLp 2 ((1 + h • (C * A))⁻¹ *ᵥ (τ j).ofLp) :=
    funext fun j ↦ dekiDevStep_eq_inv_mul hJ hh τ Hlin j
  have hCt : Cᵀ = C := empCov_transpose τ τ
  have hAt : Aᵀ = A := by simp [A, Matrix.transpose_mul]
  have htr : ((1 + h • (C * A))⁻¹)ᵀ = (1 + h • (A * C))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_mul, hAt, hCt]
  rw [hstep, empCov_mulVec_self, htr]

end CovarianceEvolution

/-! ### 2. Modified Condition Number and Exponential Collapse -/

section EnsembleCollapse

/-- A decreasingly ordered eigenvalue `λ_k(C)` of a positive-semidefinite matrix `C` is strictly
positive if and only if its zero-based index satisfies `k.1 < C.rank`. -/
theorem eigenvalues₀_pos_iff_lt_rank {d_u : ℕ} {C : Matrix (Fin d_u) (Fin d_u) ℝ}
    (hC : C.PosSemidef) (k : Fin (Fintype.card (Fin d_u))) :
    0 < hC.isHermitian.eigenvalues₀ k ↔ k.1 < C.rank := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge
    have h0 := hC.eigenvalues₀_eq_zero_of_rank_le le_rfl k (Nat.le_of_not_lt hge)
    linarith
  · by_contra hle
    have hk0 : hC.isHermitian.eigenvalues₀ k = 0 :=
      le_antisymm (not_lt.mp hle) (hC.eigenvalues₀_nonneg k)
    have htail : ∀ i : Fin (Fintype.card (Fin d_u)), k.1 ≤ (i : ℕ) →
        hC.isHermitian.eigenvalues₀ i = 0 := fun i hi ↦ by
      have hanti : hC.isHermitian.eigenvalues₀ i ≤ hC.isHermitian.eigenvalues₀ k :=
        hC.isHermitian.eigenvalues₀_antitone hi
      exact le_antisymm (hk0 ▸ hanti) (hC.eigenvalues₀_nonneg i)
    have hrank_le : C.rank ≤ k.1 := (hC.rank_le_iff_eigenvalues₀_eq_zero k.1).mpr htail
    omega

/-- The `r`-th largest eigenvalue `λ_{r-1}(C)` (`r = C.rank > 0`) of a nonzero positive
semidefinite matrix `C` is strictly positive. -/
theorem eigenvalues₀_rank_sub_one_pos {d_u : ℕ} {C : Matrix (Fin d_u) (Fin d_u) ℝ}
    (hC : C.PosSemidef) (hr : 0 < C.rank) :
    0 < hC.isHermitian.eigenvalues₀
      ⟨C.rank - 1, (Nat.sub_lt hr zero_lt_one).trans_le C.rank_le_card_width⟩ :=
  (eigenvalues₀_pos_iff_lt_rank hC _).mpr (Nat.sub_lt hr zero_lt_one)

/-- Modified condition number `κ(C) = λ_1(C) / λ_r(C)` (`r = C.rank > 0`) of a nonzero
positive-semidefinite matrix `C`, defined as the ratio of its largest and smallest positive
eigenvalues. -/
noncomputable def modCondNum {d_u : ℕ} (C : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC : C.PosSemidef) (hr : 0 < C.rank) : ℝ :=
  hC.isHermitian.eigenvalues₀ ⟨0, lt_of_lt_of_le hr C.rank_le_card_width⟩ /
    hC.isHermitian.eigenvalues₀
      ⟨C.rank - 1, (Nat.sub_lt hr zero_lt_one).trans_le C.rank_le_card_width⟩

lemma modCondNum_def {d_u : ℕ} (C : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC : C.PosSemidef) (hr : 0 < C.rank) :
    modCondNum C hC hr =
      hC.isHermitian.eigenvalues₀ ⟨0, lt_of_lt_of_le hr C.rank_le_card_width⟩ /
        hC.isHermitian.eigenvalues₀
          ⟨C.rank - 1, (Nat.sub_lt hr zero_lt_one).trans_le C.rank_le_card_width⟩ :=
  rfl

/-- The modified condition number of any nonzero positive-semidefinite matrix is at least `1`. -/
theorem one_le_modCondNum {d_u : ℕ} (C : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC : C.PosSemidef) (hr : 0 < C.rank) : 1 ≤ modCondNum C hC hr := by
  rw [modCondNum_def, one_le_div (eigenvalues₀_rank_sub_one_pos hC hr)]
  exact hC.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- The modified condition number of any nonzero positive-semidefinite matrix is strictly
positive. -/
theorem modCondNum_pos {d_u : ℕ} (C : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC : C.PosSemidef) (hr : 0 < C.rank) : 0 < modCondNum C hC hr :=
  lt_of_lt_of_le zero_lt_one (one_le_modCondNum C hC hr)

/-- The smallest positive eigenvalue `λ_{r-1}(C)` equals `(modCondNum C hC hr)⁻¹ * ‖C‖`. -/
theorem inv_modCondNum_mul_norm {d_u : ℕ} (C : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC : C.PosSemidef) (hr : 0 < C.rank) :
    (modCondNum C hC hr)⁻¹ * ‖C‖ =
      hC.isHermitian.eigenvalues₀
        ⟨C.rank - 1, (Nat.sub_lt hr zero_lt_one).trans_le C.rank_le_card_width⟩ := by
  have hcard : 0 < Fintype.card (Fin d_u) := lt_of_lt_of_le hr C.rank_le_card_width
  have _ : Nonempty (Fin d_u) := Fintype.card_pos_iff.mp hcard
  have hnorm : ‖C‖ = hC.isHermitian.eigenvalues₀ ⟨0, hcard⟩ := hC.l2_opNorm_eq_eigenvalues₀_zero
  have hevr : 0 < hC.isHermitian.eigenvalues₀
      ⟨C.rank - 1, (Nat.sub_lt hr zero_lt_one).trans_le C.rank_le_card_width⟩ :=
    eigenvalues₀_rank_sub_one_pos hC hr
  have hev0 : 0 < hC.isHermitian.eigenvalues₀ ⟨0, hcard⟩ :=
    lt_of_lt_of_le hevr (hC.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  rw [modCondNum_def, hnorm, inv_div]
  exact div_mul_cancel₀ _ hev0.ne'

/-- Uniform upper bound `κ̄ = max (modCondNum C₀ hC₀ hr) (3 * M ^ 2 / (2 * γ ^ 2))` on the
modified condition number along the adaptive DEKI covariance trajectory. -/
noncomputable def condUpperBound {d_u : ℕ} (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M : ℝ) : ℝ :=
  max (modCondNum C₀ hC₀ hr) (3 * M ^ 2 / (2 * γ ^ 2))

lemma condUpperBound_def {d_u : ℕ} (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M : ℝ) :
    condUpperBound C₀ hC₀ hr γ M = max (modCondNum C₀ hC₀ hr) (3 * M ^ 2 / (2 * γ ^ 2)) := rfl

/-- The uniform condition-number upper bound `condUpperBound` is at least `1`. -/
theorem one_le_condUpperBound {d_u : ℕ} (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M : ℝ) :
    1 ≤ condUpperBound C₀ hC₀ hr γ M :=
  (one_le_modCondNum C₀ hC₀ hr).trans (le_max_left _ _)

/-- The uniform condition-number upper bound `condUpperBound` is strictly positive. -/
theorem condUpperBound_pos {d_u : ℕ} (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M : ℝ) :
    0 < condUpperBound C₀ hC₀ hr γ M :=
  lt_of_lt_of_le zero_lt_one (one_le_condUpperBound C₀ hC₀ hr γ M)

private lemma mul_sq_le_one_of_le_inv_sq {a M θ : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M) (hM : 0 < M)
    (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2) : a ^ 2 * θ ≤ 1 := by
  have ha2 : a ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith) haM
  calc a ^ 2 * θ ≤ M ^ 2 * θ := mul_le_mul_of_nonneg_right ha2 hθ₀
    _ ≤ M ^ 2 * M⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hθM (sq_nonneg M)
    _ = (M * M⁻¹) ^ 2 := (mul_pow M M⁻¹ 2).symm
    _ = 1 := by rw [mul_inv_cancel₀ hM.ne', one_pow]

/-- One-step Loewner resolvent sandwich for the adaptive DEKI covariance sequence: with
`h = θ * ‖C_n‖⁻¹` and `θ ≤ M⁻¹ ^ 2`,
`C_n * (1 + (3 * M ^ 2 * h) • C_n)⁻¹ ≤ C_{n+1} ≤ C_n * (1 + (2 * γ ^ 2 * h) • C_n)⁻¹`. -/
theorem empCov_dekiDevSeq_loewner_step {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {γ M θ : ℝ}
    (hHlin : HasBoundedLinearizations Hlin γ M) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (n : ℕ) :
    let C := empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)
    let C' := empCov (dekiDevSeq Hlin θ τ₀ (n + 1)) (dekiDevSeq Hlin θ τ₀ (n + 1))
    let h := θ * ‖C‖⁻¹
    C * (1 + (3 * M ^ 2 * h) • C)⁻¹ ≤ C' ∧ C' ≤ C * (1 + (2 * γ ^ 2 * h) • C)⁻¹ := by
  rcases hHlin with ⟨hγ, hγM, hH⟩
  obtain ⟨hH_low, hH_high⟩ := hH n
  let τ := dekiDevSeq Hlin θ τ₀ n
  let C := empCov τ τ
  let h := θ * ‖C‖⁻¹
  have hh : 0 ≤ h := mul_nonneg hθ₀ (inv_nonneg.mpr (norm_nonneg C))
  have hC : C.PosSemidef := posSemidef_empCov_self hJ τ
  let A : Matrix (Fin d_u) (Fin d_u) ℝ := h • ((Hlin n)ᵀ * Hlin n)
  have hHtH : ((Hlin n)ᵀ * Hlin n).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (Hlin n)
  have hA : A.PosSemidef := hHtH.smul hh
  have hmA : (γ ^ 2 * h) • (1 : Matrix (Fin d_u) (Fin d_u) ℝ) ≤ A := by
    simpa only [A, smul_smul, mul_comm h (γ ^ 2)] using smul_le_smul_of_nonneg_left hH_low hh
  have hAM : A ≤ (M ^ 2 * h) • (1 : Matrix (Fin d_u) (Fin d_u) ℝ) := by
    simpa only [A, smul_smul, mul_comm h (M ^ 2)] using smul_le_smul_of_nonneg_left hH_high hh
  have hMC : (M ^ 2 * h) * ‖C‖ ≤ 1 := by
    by_cases hC0 : ‖C‖ = 0
    · simp [hC0]
    · have hcancel : h * ‖C‖ = θ := by
        dsimp [h]; rw [mul_assoc, inv_mul_cancel₀ hC0, mul_one]
      rw [mul_assoc, hcancel]
      exact mul_sq_le_one_of_le_inv_sq (lt_of_lt_of_le hγ hγM).le le_rfl
        (lt_of_lt_of_le hγ hγM) hθ₀ hθM
  have hstep : empCov (dekiDevSeq Hlin θ τ₀ (n + 1)) (dekiDevSeq Hlin θ τ₀ (n + 1)) =
      (1 + C * A)⁻¹ * C * (1 + A * C)⁻¹ := by
    rw [dekiDevSeq_succ, empCov_dekiDevStep_eq hJ hh τ (Hlin n)]
    simp only [C, A, h, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_⟩
  · simpa only [C, h, hstep, mul_assoc] using
      kalman_cov_loewner_lower hA hC (by positivity) hAM hMC
  · simpa only [C, h, hstep, mul_assoc] using
      kalman_cov_loewner_upper hA hC (by positivity) hmA

/-- One-step sandwich on every decreasingly ordered eigenvalue `λ_k(C_n)` along the adaptive DEKI
covariance sequence. -/
theorem eigenvalues₀_empCov_dekiDevSeq_step {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {γ M θ : ℝ}
    (hHlin : HasBoundedLinearizations Hlin γ M) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (n : ℕ)
    (k : Fin (Fintype.card (Fin d_u))) :
    let C := empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)
    let hC := posSemidef_empCov_self hJ (dekiDevSeq Hlin θ τ₀ n)
    let hC' := posSemidef_empCov_self hJ (dekiDevSeq Hlin θ τ₀ (n + 1))
    let h := θ * ‖C‖⁻¹
    let evk := hC.isHermitian.eigenvalues₀ k
    evk / (1 + 3 * h * M ^ 2 * evk) ≤ hC'.isHermitian.eigenvalues₀ k ∧
      hC'.isHermitian.eigenvalues₀ k ≤ evk / (1 + 2 * h * γ ^ 2 * evk) := by
  let hC := posSemidef_empCov_self hJ (dekiDevSeq Hlin θ τ₀ n)
  let hC' := posSemidef_empCov_self hJ (dekiDevSeq Hlin θ τ₀ (n + 1))
  let C := empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)
  let h := θ * ‖C‖⁻¹
  have hh : 0 ≤ h := mul_nonneg hθ₀ (inv_nonneg.mpr (norm_nonneg C))
  obtain ⟨hlow, hhigh⟩ := empCov_dekiDevSeq_loewner_step hJ hHlin hθ₀ hθM τ₀ n
  have hc1 : 0 ≤ 3 * M ^ 2 * h := by positivity
  have hc2 : 0 ≤ 2 * γ ^ 2 * h := by positivity
  have heig_low := eigenvalues₀_le_of_le (posSemidef_mul_inv_one_add_smul hC hc1) hC' hlow k
  have heig_high := eigenvalues₀_le_of_le hC' (posSemidef_mul_inv_one_add_smul hC hc2) hhigh k
  rw [eigenvalues₀_mul_inv_one_add_smul hC hc1 k] at heig_low
  rw [eigenvalues₀_mul_inv_one_add_smul hC hc2 k] at heig_high
  refine ⟨?_, ?_⟩
  · convert heig_low using 2; ring
  · convert heig_high using 2; ring

/-- Rank invariance along the adaptive DEKI covariance sequence: `rank(C_n) = rank(C_0)` for every
iteration `n`. -/
theorem rank_empCov_dekiDevSeq {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {γ M θ : ℝ}
    (hHlin : HasBoundedLinearizations Hlin γ M) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (n : ℕ) :
    (empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)).rank = (empCov τ₀ τ₀).rank := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    let hC := posSemidef_empCov_self hJ (dekiDevSeq Hlin θ τ₀ n)
    let hC' := posSemidef_empCov_self hJ (dekiDevSeq Hlin θ τ₀ (n + 1))
    let C := empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)
    let h := θ * ‖C‖⁻¹
    have hh : 0 ≤ h := mul_nonneg hθ₀ (inv_nonneg.mpr (norm_nonneg C))
    have hiff : ∀ k : Fin (Fintype.card (Fin d_u)),
        hC'.isHermitian.eigenvalues₀ k ≠ 0 ↔ hC.isHermitian.eigenvalues₀ k ≠ 0 := fun k ↦ by
      obtain ⟨hlow, hhigh⟩ := eigenvalues₀_empCov_dekiDevSeq_step hJ hHlin hθ₀ hθM τ₀ n k
      have hnonneg : 0 ≤ hC.isHermitian.eigenvalues₀ k := hC.eigenvalues₀_nonneg k
      have hnonneg' : 0 ≤ hC'.isHermitian.eigenvalues₀ k := hC'.eigenvalues₀_nonneg k
      refine ⟨fun hne' h0 ↦ ?_, fun hne h0' ↦ ?_⟩
      · rw [h0, zero_div] at hhigh
        exact hne' (le_antisymm hhigh hnonneg')
      · have hpos : 0 < hC.isHermitian.eigenvalues₀ k := lt_of_le_of_ne hnonneg (Ne.symm hne)
        have hdiv : 0 <
            hC.isHermitian.eigenvalues₀ k /
              (1 + 3 * h * M ^ 2 * hC.isHermitian.eigenvalues₀ k) :=
          div_pos hpos (by positivity)
        linarith
    rw [← ih, hC'.isHermitian.rank_eq_card_non_zero_eigenvalues₀,
      hC.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hiff)

/-- Uniform modified condition number bound along the adaptive DEKI covariance sequence:
`κ(C_n) ≤ max (κ(C_0)) (3 * M ^ 2 / (2 * γ ^ 2))` for every `n`. -/
theorem modCondNum_dekiDevSeq_le {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {γ M θ : ℝ}
    (hHlin : HasBoundedLinearizations Hlin γ M) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hr : 0 < (empCov τ₀ τ₀).rank) (n : ℕ) :
    modCondNum (empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n))
        (posSemidef_empCov_self hJ (dekiDevSeq Hlin θ τ₀ n))
        ((rank_empCov_dekiDevSeq hJ hHlin hθ₀ hθM τ₀ n).symm ▸ hr) ≤
      condUpperBound (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have hγ : 0 < γ := hHlin.1
    let C := empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)
    let C' := empCov (dekiDevSeq Hlin θ τ₀ (n + 1)) (dekiDevSeq Hlin θ τ₀ (n + 1))
    let hC := posSemidef_empCov_self hJ (dekiDevSeq Hlin θ τ₀ n)
    let hC' := posSemidef_empCov_self hJ (dekiDevSeq Hlin θ τ₀ (n + 1))
    have hr_n : 0 < C.rank := (rank_empCov_dekiDevSeq hJ hHlin hθ₀ hθM τ₀ n).symm ▸ hr
    have hr_n' : 0 < C'.rank := (rank_empCov_dekiDevSeq hJ hHlin hθ₀ hθM τ₀ (n + 1)).symm ▸ hr
    have hrank_eq : C'.rank = C.rank :=
      (rank_empCov_dekiDevSeq hJ hHlin hθ₀ hθM τ₀ (n + 1)).trans
        (rank_empCov_dekiDevSeq hJ hHlin hθ₀ hθM τ₀ n).symm
    let i₀ : Fin (Fintype.card (Fin d_u)) := ⟨0, lt_of_lt_of_le hr_n C.rank_le_card_width⟩
    let iᵣ : Fin (Fintype.card (Fin d_u)) :=
      ⟨C.rank - 1, (Nat.sub_lt hr_n zero_lt_one).trans_le C.rank_le_card_width⟩
    have hiᵣ' :
        (⟨C'.rank - 1, (Nat.sub_lt hr_n' zero_lt_one).trans_le C'.rank_le_card_width⟩ :
          Fin (Fintype.card (Fin d_u))) = iᵣ := Fin.ext (by simp [iᵣ, hrank_eq])
    let h := θ * ‖C‖⁻¹
    have hh : 0 ≤ h := mul_nonneg hθ₀ (inv_nonneg.mpr (norm_nonneg C))
    let ev₁ := hC.isHermitian.eigenvalues₀ i₀
    let evᵣ := hC.isHermitian.eigenvalues₀ iᵣ
    have hevᵣ : 0 < evᵣ := eigenvalues₀_rank_sub_one_pos hC hr_n
    have hev₁ : 0 < ev₁ :=
      lt_of_lt_of_le hevᵣ
        (hC.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hb₀ := (eigenvalues₀_empCov_dekiDevSeq_step hJ hHlin hθ₀ hθM τ₀ n i₀).2
    have hbᵣ := (eigenvalues₀_empCov_dekiDevSeq_step hJ hHlin hθ₀ hθM τ₀ n iᵣ).1
    have hden₁ : 0 < 1 + 2 * h * γ ^ 2 * ev₁ := by positivity
    have hdenᵣ : 0 < 1 + 3 * h * M ^ 2 * evᵣ := by positivity
    have hlow_pos : 0 < evᵣ / (1 + 3 * h * M ^ 2 * evᵣ) := div_pos hevᵣ hdenᵣ
    have hmod' : modCondNum C' hC' hr_n' =
        hC'.isHermitian.eigenvalues₀ i₀ / hC'.isHermitian.eigenvalues₀ iᵣ := by
      rw [modCondNum_def, hiᵣ']
    have hstep_div : modCondNum C' hC' hr_n' ≤
        (ev₁ / (1 + 2 * h * γ ^ 2 * ev₁)) / (evᵣ / (1 + 3 * h * M ^ 2 * evᵣ)) := by
      rw [hmod']
      exact div_le_div₀ (div_nonneg hev₁.le hden₁.le) hb₀ hlow_pos hbᵣ
    have hsimp_div : (ev₁ / (1 + 2 * h * γ ^ 2 * ev₁)) / (evᵣ / (1 + 3 * h * M ^ 2 * evᵣ)) =
        (ev₁ + 3 * h * M ^ 2 * ev₁ * evᵣ) / (evᵣ + 2 * h * γ ^ 2 * ev₁ * evᵣ) := by
      field_simp [hden₁.ne', hdenᵣ.ne', hevᵣ.ne']
    let K := condUpperBound (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M
    have hK₁ : ev₁ ≤ K * evᵣ := (div_le_iff₀ hevᵣ).mp ih
    have hK₂ : 3 * M ^ 2 ≤ K * (2 * γ ^ 2) := by
      have hγ2 : 0 < 2 * γ ^ 2 := by positivity
      exact (div_le_iff₀ hγ2).mp (le_max_right _ _)
    have hK_prod : 3 * h * M ^ 2 * ev₁ * evᵣ ≤ K * (2 * h * γ ^ 2 * ev₁ * evᵣ) := by
      have hfac : 0 ≤ h * ev₁ * evᵣ := by positivity
      calc 3 * h * M ^ 2 * ev₁ * evᵣ = (3 * M ^ 2) * (h * ev₁ * evᵣ) := by ring
        _ ≤ (K * (2 * γ ^ 2)) * (h * ev₁ * evᵣ) := mul_le_mul_of_nonneg_right hK₂ hfac
        _ = K * (2 * h * γ ^ 2 * ev₁ * evᵣ) := by ring
    refine hstep_div.trans ?_
    rw [hsimp_div, div_le_iff₀ (by positivity)]
    linarith

/-- One-step `ℓ²` operator-norm contraction for the adaptive DEKI covariance sequence:
`‖C_{n+1}‖ ≤ ‖C_n‖ / (1 + γ ^ 2 * θ) ^ 2`. -/
theorem l2_opNorm_empCov_dekiDevSeq_step {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {γ M θ : ℝ}
    (hHlin : HasBoundedLinearizations Hlin γ M) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (n : ℕ) :
    ‖empCov (dekiDevSeq Hlin θ τ₀ (n + 1)) (dekiDevSeq Hlin θ τ₀ (n + 1))‖ ≤
      ‖empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)‖ / (1 + γ ^ 2 * θ) ^ 2 := by
  rcases hHlin with ⟨hγ, hγM, hH⟩
  let τ := dekiDevSeq Hlin θ τ₀ n
  let C := empCov τ τ
  let h := θ * ‖C‖⁻¹
  have hh : 0 ≤ h := mul_nonneg hθ₀ (inv_nonneg.mpr (norm_nonneg C))
  rw [dekiDevSeq_succ, empCov_dekiDevStep_eq hJ hh τ (Hlin n)]
  by_cases hC0 : C = 0
  · simp [C, τ, hC0]
  · have hnorm_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC0
    have hC : C.PosSemidef := posSemidef_empCov_self hJ τ
    let A : Matrix (Fin d_u) (Fin d_u) ℝ := h • ((Hlin n)ᵀ * Hlin n)
    have hHtH : ((Hlin n)ᵀ * Hlin n).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (Hlin n)
    have hA : A.PosSemidef := hHtH.smul hh
    have hmA : (γ ^ 2 * h) • (1 : Matrix (Fin d_u) (Fin d_u) ℝ) ≤ A := by
      simpa only [A, smul_smul, mul_comm h (γ ^ 2)] using
        smul_le_smul_of_nonneg_left (hH n).1 hh
    have hmC_eq : (γ ^ 2 * h) * ‖C‖ = γ ^ 2 * θ := by
      dsimp [h]; rw [mul_assoc (γ ^ 2), mul_assoc θ, inv_mul_cancel₀ hnorm_pos.ne', mul_one]
    have hmC_le : (γ ^ 2 * h) * ‖C‖ ≤ 1 := by
      rw [hmC_eq]
      exact mul_sq_le_one_of_le_inv_sq hγ.le hγM (lt_of_lt_of_le hγ hγM) hθ₀ hθM
    have hle := l2_opNorm_kalman_cov_le hA hC (by positivity) hmA hmC_le
    simpa only [C, A, h, Matrix.mul_smul, Matrix.smul_mul, hmC_eq] using hle

/-- Exponential `ℓ²` operator-norm collapse of the empirical covariance along `dekiDevSeq`:
`‖C_n‖ ≤ ‖C_0‖ * (1 + γ ^ 2 * θ)⁻¹ ^ (2 * n)` for all `n`. -/
theorem l2_opNorm_empCov_dekiDevSeq_le {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {γ M θ : ℝ}
    (hHlin : HasBoundedLinearizations Hlin γ M) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (n : ℕ) :
    ‖empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)‖ ≤
      ‖empCov τ₀ τ₀‖ * (1 + γ ^ 2 * θ)⁻¹ ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hγ : 0 < γ := hHlin.1
    have hden : 0 < 1 + γ ^ 2 * θ := by positivity
    calc ‖empCov (dekiDevSeq Hlin θ τ₀ (n + 1)) (dekiDevSeq Hlin θ τ₀ (n + 1))‖
        ≤ ‖empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)‖ / (1 + γ ^ 2 * θ) ^ 2 :=
          l2_opNorm_empCov_dekiDevSeq_step hJ hHlin hθ₀ hθM τ₀ n
      _ = ‖empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)‖ *
            (1 + γ ^ 2 * θ)⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ (‖empCov τ₀ τ₀‖ * (1 + γ ^ 2 * θ)⁻¹ ^ (2 * n)) * (1 + γ ^ 2 * θ)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ‖empCov τ₀ τ₀‖ * (1 + γ ^ 2 * θ)⁻¹ ^ (2 * (n + 1)) := by
          rw [mul_assoc, ← pow_add, Nat.mul_succ]

/-- Nonvanishing of the adaptive DEKI empirical covariance sequence whenever `empCov τ₀ τ₀ ≠ 0`. -/
theorem empCov_dekiDevSeq_ne_zero {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hC₀ : empCov τ₀ τ₀ ≠ 0) (n : ℕ) :
    empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n) ≠ 0 := by
  induction n with
  | zero => exact hC₀
  | succ n ih =>
    let τ := dekiDevSeq Hlin θ τ₀ n
    let C := empCov τ τ
    let h := θ * ‖C‖⁻¹
    have hh : 0 ≤ h := mul_nonneg hθ₀ (inv_nonneg.mpr (norm_nonneg C))
    have hC : C.PosSemidef := posSemidef_empCov_self hJ τ
    let U₁ := 1 + h • (C * ((Hlin n)ᵀ * Hlin n))
    let U₂ := 1 + h • (((Hlin n)ᵀ * Hlin n) * C)
    let _ : Invertible U₁ := (isUnit_one_add_smul_mul_transpose_mul hC (Hlin n) hh).invertible
    let _ : Invertible U₂ := (isUnit_one_add_smul_transpose_mul_mul hC (Hlin n) hh).invertible
    rw [dekiDevSeq_succ, empCov_dekiDevStep_eq hJ hh τ (Hlin n)]
    intro hzero
    change U₁⁻¹ * C * U₂⁻¹ = 0 at hzero
    have h1 : U₁ * (U₁⁻¹ * C * U₂⁻¹) * U₂ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
    have h2 : U₁ * (U₁⁻¹ * C * U₂⁻¹) * U₂ = C := by
      calc U₁ * (U₁⁻¹ * C * U₂⁻¹) * U₂
          = (U₁ * U₁⁻¹) * C * (U₂⁻¹ * U₂) := by simp only [Matrix.mul_assoc]
        _ = C := by
            rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul,
              Matrix.mul_one]
    exact ih (h2.symm.trans h1)

/-- Strict positivity of the `ℓ²` operator norm `‖C_n‖` along the adaptive DEKI covariance
sequence whenever `empCov τ₀ τ₀ ≠ 0`. -/
theorem l2_opNorm_empCov_dekiDevSeq_pos {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hC₀ : empCov τ₀ τ₀ ≠ 0) (n : ℕ) :
    0 < ‖empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)‖ :=
  norm_pos_iff.mpr (empCov_dekiDevSeq_ne_zero hJ Hlin hθ₀ hC₀ n)

end EnsembleCollapse

/-! ### 3. Range Invariance, Orthogonal Projector, and Diagonal Lower Bounds -/

section DiagonalLowerBound

private lemma toEuclideanLin_empCov_eq_sum {d_u J : ℕ}
    (τ : Fin J → EuclideanSpace ℝ (Fin d_u)) (x : EuclideanSpace ℝ (Fin d_u)) :
    (empCov τ τ).toEuclideanLin x = ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J, ⟪τ j, x⟫_ℝ • τ j := by
  ext s
  simp only [Matrix.toLpLin_apply, empCov_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
    WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ by ring

/-- The Euclidean range of `empCov τ τ` equals the linear span of the ensemble `{τ j}` (`2 ≤ J`). -/
theorem range_empCov_eq_span {d_u J : ℕ} (hJ : 2 ≤ J)
    (τ : Fin J → EuclideanSpace ℝ (Fin d_u)) :
    LinearMap.range (empCov τ τ).toEuclideanLin = Submodule.span ℝ (Set.range τ) := by
  let V := LinearMap.range (empCov τ τ).toEuclideanLin
  let W := Submodule.span ℝ (Set.range τ)
  have hVW : V ≤ W := by
    rintro _ ⟨x, rfl⟩
    rw [toEuclideanLin_empCov_eq_sum]
    exact Submodule.smul_mem W _ (Submodule.sum_mem W fun j _ ↦
      Submodule.smul_mem W _ (Submodule.subset_span ⟨j, rfl⟩))
  have hperp : Vᗮ ≤ Wᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    have hself : ⟪(empCov τ τ).toEuclideanLin v, v⟫_ℝ = 0 := hv _ ⟨v, rfl⟩
    rw [toEuclideanLin_empCov_eq_sum, inner_smul_left, sum_inner, RCLike.conj_to_real] at hself
    have hsum_sq : ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J, ⟪τ j, v⟫_ℝ ^ 2 = 0 := by
      convert hself using 2
      exact sum_congr rfl fun j _ ↦ by rw [inner_smul_left, RCLike.conj_to_real, sq]
    have hJpos : (0 : ℝ) < ((J : ℝ) - 1)⁻¹ := by
      have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
      exact inv_pos.mpr (by linarith)
    have hsum0 : ∑ j : Fin J, ⟪τ j, v⟫_ℝ ^ 2 = 0 :=
      (mul_eq_zero.mp hsum_sq).resolve_left hJpos.ne'
    have hj0 : ∀ j : Fin J, ⟪τ j, v⟫_ℝ = 0 := fun j ↦
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum0 j (mem_univ j))
    intro w hw
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
    obtain ⟨j, rfl⟩ := hx
    exact hj0 j
  have hWV : W ≤ V := by
    simpa only [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le hperp
  exact le_antisymm hVW hWV

/-- Invariance of the ensemble span under a single linearized DEKI deviation step (`2 ≤ J`,
`0 ≤ h`). -/
theorem span_dekiDevStep_eq {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (Hlin : Matrix (Fin d_z) (Fin d_u) ℝ) {h : ℝ} (hh : 0 ≤ h)
    (τ : Fin J → EuclideanSpace ℝ (Fin d_u)) :
    Submodule.span ℝ (Set.range (dekiDevStep Hlin h τ)) = Submodule.span ℝ (Set.range τ) := by
  let C := empCov τ τ
  let W := Submodule.span ℝ (Set.range τ)
  have hle : Submodule.span ℝ (Set.range (dekiDevStep Hlin h τ)) ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    let w : EuclideanSpace ℝ (Fin d_u) :=
      WithLp.toLp 2 ((Hlinᵀ * (1 + h • (Hlin * C * Hlinᵀ))⁻¹ * Hlin) *ᵥ (τ j).ofLp)
    have hrew : dekiDevStep Hlin h τ j = τ j - h • C.toEuclideanLin w := by
      ext s
      have hdef : (dekiDevStep Hlin h τ j).ofLp s =
          (τ j).ofLp s -
            ((h • C * Hlinᵀ * (1 + h • (Hlin * C * Hlinᵀ))⁻¹ * Hlin) *ᵥ (τ j).ofLp) s := rfl
      rw [hdef]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.toLpLin_apply, w, ← Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.smul_mulVec,
        Matrix.mul_assoc, C]
    rw [hrew]
    have hCw : C.toEuclideanLin w ∈ W := by
      change C.toEuclideanLin w ∈ Submodule.span ℝ (Set.range τ)
      rw [← range_empCov_eq_span hJ τ]
      exact ⟨w, rfl⟩
    exact Submodule.sub_mem W (Submodule.subset_span ⟨j, rfl⟩) (Submodule.smul_mem W h hCw)
  let U := 1 + h • (C * (Hlinᵀ * Hlin))
  let _ : Invertible U :=
    (isUnit_one_add_smul_mul_transpose_mul (posSemidef_empCov_self hJ τ) Hlin hh).invertible
  let L := U⁻¹.toEuclideanLin
  have hLinj : Function.Injective L := by
    intro x y hxy
    have hmul : (U * U⁻¹).toEuclideanLin x = (U * U⁻¹).toEuclideanLin y := by
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
        congrArg U.toEuclideanLin hxy
    simpa only [Matrix.mul_inv_of_invertible, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply] using hmul
  have hrange : Set.range (dekiDevStep Hlin h τ) = L '' Set.range τ := by
    ext v
    simp only [Set.mem_range, Set.mem_image]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨τ j, ⟨j, rfl⟩, ?_⟩, fun ⟨ _, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, ?_⟩⟩
    · rw [← hj, dekiDevStep_eq_inv_mul hJ hh τ Hlin j]; rfl
    · rw [← hj, dekiDevStep_eq_inv_mul hJ hh τ Hlin j]; rfl
  have hmap : Submodule.span ℝ (Set.range (dekiDevStep Hlin h τ)) = W.map L := by
    rw [hrange, LinearMap.map_span]
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (dekiDevStep Hlin h τ))) =
      Module.finrank ℝ W := by
    rw [hmap]
    exact (W.equivMapOfInjective L hLinj).finrank_eq.symm
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

/-- Invariance of the ensemble span along the adaptive DEKI deviation sequence (`2 ≤ J`,
`0 ≤ θ`). -/
theorem span_dekiDevSeq_eq {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (n : ℕ) :
    Submodule.span ℝ (Set.range (dekiDevSeq Hlin θ τ₀ n)) = Submodule.span ℝ (Set.range τ₀) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dekiDevSeq_succ,
      span_dekiDevStep_eq hJ (Hlin n) (mul_nonneg hθ₀ (inv_nonneg.mpr (norm_nonneg _))), ih]

/-- Invariance of the covariance column space `LinearMap.range C_n.toEuclideanLin` along the
adaptive DEKI sequence (`2 ≤ J`, `0 ≤ θ`). -/
theorem range_empCov_dekiDevSeq_eq {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (n : ℕ) :
    LinearMap.range (empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)).toEuclideanLin =
      LinearMap.range (empCov τ₀ τ₀).toEuclideanLin := by
  rw [range_empCov_eq_span hJ, range_empCov_eq_span hJ, span_dekiDevSeq_eq hJ Hlin hθ₀ τ₀ n]

/-- Matrix representation in the standard Euclidean basis of the orthogonal projection
`V.starProjection` onto a subspace `V` of `EuclideanSpace ℝ (Fin d_u)`. -/
noncomputable def projMatrix {d_u : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d_u))) : Matrix (Fin d_u) (Fin d_u) ℝ :=
  Matrix.of (fun s t ↦ (V.starProjection (EuclideanSpace.single t 1)).ofLp s)

lemma projMatrix_def {d_u : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin d_u))) :
    projMatrix V =
      Matrix.of (fun s t ↦ (V.starProjection (EuclideanSpace.single t 1)).ofLp s) := rfl

@[simp]
lemma projMatrix_apply {d_u : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin d_u)))
    (s t : Fin d_u) :
    projMatrix V s t = (V.starProjection (EuclideanSpace.single t 1)).ofLp s := rfl

/-- The Euclidean linear operator induced by `projMatrix V` coincides with `V.starProjection`. -/
theorem toEuclideanLin_projMatrix {d_u : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin d_u))) :
    (projMatrix V).toEuclideanLin = V.starProjection.toLinearMap := by
  ext v s
  have hv : v = ∑ t : Fin d_u, v.ofLp t • EuclideanSpace.single t (1 : ℝ) := by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]
  have hlin : V.starProjection v =
      ∑ t : Fin d_u, v.ofLp t • V.starProjection (EuclideanSpace.single t (1 : ℝ)) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hlin, mul_comm]

/-- For a positive-semidefinite matrix `C`, the orthogonal projection matrix onto its Euclidean
range equals `C * C.covariancePseudoInverse`. -/
theorem projMatrix_range_eq_mul_covariancePseudoInverse {d_u : ℕ}
    {C : Matrix (Fin d_u) (Fin d_u) ℝ} (hC : C.PosSemidef) :
    projMatrix (LinearMap.range C.toEuclideanLin) = C * C.covariancePseudoInverse := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_projMatrix, C.toEuclideanLin_mul_covariancePseudoInverse hC]

private lemma inner_single_one_left {d_u : ℕ} (s : Fin d_u)
    (u : EuclideanSpace ℝ (Fin d_u)) :
    ⟪EuclideanSpace.single s (1 : ℝ), u⟫_ℝ = u.ofLp s := by
  simp [EuclideanSpace.single, PiLp.inner_apply]

private lemma norm_single_one {d_u : ℕ} (s : Fin d_u) :
    ‖EuclideanSpace.single s (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single s (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_single_one_left]
    simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single s (1 : ℝ))]

private lemma projMatrix_diag_eq_norm_sq {d_u : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d_u))) (s : Fin d_u) :
    projMatrix V s s = ‖V.starProjection (EuclideanSpace.single s 1)‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin d_u) := EuclideanSpace.single s 1
  have h1 : projMatrix V s s = ⟪e, V.starProjection e⟫_ℝ := (inner_single_one_left s _).symm
  have horth : ⟪e - V.starProjection e, V.starProjection e⟫_ℝ = 0 :=
    V.starProjection_inner_eq_zero e _ (V.starProjection_apply_mem e)
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [h1, horth, real_inner_self_eq_norm_sq]

/-- Every diagonal entry of an orthogonal projection matrix `projMatrix V` lies in `[0, 1]`. -/
theorem projMatrix_diag_mem_Icc {d_u : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d_u))) (s : Fin d_u) :
    projMatrix V s s ∈ Set.Icc 0 1 := by
  rw [projMatrix_diag_eq_norm_sq]
  refine ⟨sq_nonneg _, ?_⟩
  have hle : ‖V.starProjection (EuclideanSpace.single s 1)‖ ≤ 1 := by
    calc ‖V.starProjection (EuclideanSpace.single s (1 : ℝ))‖
        ≤ ‖EuclideanSpace.single s (1 : ℝ)‖ := V.norm_starProjection_apply_le _
      _ = 1 := norm_single_one s
  nlinarith [norm_nonneg (V.starProjection (EuclideanSpace.single s 1))]

private lemma single_eq_sum_orthonormalBasis {d_u : ℕ}
    (w : OrthonormalBasis (Fin (Fintype.card (Fin d_u))) ℝ (EuclideanSpace ℝ (Fin d_u)))
    (s : Fin d_u) :
    EuclideanSpace.single s (1 : ℝ) =
      ∑ k : Fin (Fintype.card (Fin d_u)), ((w k).ofLp s) • w k := by
  conv_lhs => rw [← w.sum_repr' (EuclideanSpace.single s (1 : ℝ))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm, inner_single_one_left]

/-- Spectral expansion of the diagonal entries of a positive-semidefinite matrix `C` in any
orthonormal eigenbasis aligned with `hC.isHermitian.eigenvalues₀`. -/
theorem posSemidef_diag_eq_sum_eigenvalues₀ {d_u : ℕ} {C : Matrix (Fin d_u) (Fin d_u) ℝ}
    (hC : C.PosSemidef)
    (w : OrthonormalBasis (Fin (Fintype.card (Fin d_u))) ℝ (EuclideanSpace ℝ (Fin d_u)))
    (hw : ∀ k : Fin (Fintype.card (Fin d_u)),
      C.toEuclideanLin (w k) = hC.isHermitian.eigenvalues₀ k • w k)
    (s : Fin d_u) :
    C s s = ∑ k : Fin (Fintype.card (Fin d_u)),
      hC.isHermitian.eigenvalues₀ k * ((w k).ofLp s) ^ 2 := by
  have happ : (C.toEuclideanLin (EuclideanSpace.single s (1 : ℝ))).ofLp s = C s s := by
    simp [Matrix.toLpLin_apply, EuclideanSpace.single, Matrix.mulVec_single]
  rw [← happ, single_eq_sum_orthonormalBasis w s, map_sum]
  simp only [map_smul, hw, smul_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Spectral expansion of the diagonal entries of `projMatrix (LinearMap.range C.toEuclideanLin)`
in any orthonormal eigenbasis aligned with `hC.isHermitian.eigenvalues₀`: the sum of squared
eigenvector coordinates over indices `k.1 < C.rank`. -/
theorem projMatrix_diag_eq {d_u : ℕ} {C : Matrix (Fin d_u) (Fin d_u) ℝ} (hC : C.PosSemidef)
    (w : OrthonormalBasis (Fin (Fintype.card (Fin d_u))) ℝ (EuclideanSpace ℝ (Fin d_u)))
    (hw : ∀ k : Fin (Fintype.card (Fin d_u)),
      C.toEuclideanLin (w k) = hC.isHermitian.eigenvalues₀ k • w k)
    (s : Fin d_u) :
    projMatrix (LinearMap.range C.toEuclideanLin) s s =
      ∑ k : Fin (Fintype.card (Fin d_u)),
        if k.1 < C.rank then ((w k).ofLp s) ^ 2 else 0 := by
  set V := LinearMap.range C.toEuclideanLin
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian
  have hproj_w : ∀ k : Fin (Fintype.card (Fin d_u)),
      V.starProjection (w k) = if k.1 < C.rank then w k else 0 := fun k ↦ by
    by_cases hk : k.1 < C.rank
    · simp only [hk, ↓reduceIte]
      have hpos : 0 < hC.isHermitian.eigenvalues₀ k :=
        (eigenvalues₀_pos_iff_lt_rank hC k).mpr hk
      have hmem : w k ∈ V := ⟨(hC.isHermitian.eigenvalues₀ k)⁻¹ • w k, by
        rw [map_smul, hw k, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]⟩
      exact V.starProjection_eq_self_iff.mpr hmem
    · simp only [hk, ↓reduceIte]
      have h0 : hC.isHermitian.eigenvalues₀ k = 0 :=
        hC.eigenvalues₀_eq_zero_of_rank_le le_rfl k (Nat.le_of_not_lt hk)
      have horth : w k ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal']
        rintro _ ⟨x, rfl⟩
        calc ⟪w k, C.toEuclideanLin x⟫_ℝ
            = ⟪C.toEuclideanLin (w k), x⟫_ℝ := (hT (w k) x).symm
          _ = 0 := by rw [hw k, h0, zero_smul, inner_zero_left]
      exact V.eq_starProjection_of_mem_orthogonal (zero_mem V) (by simpa using horth)
  rw [projMatrix_apply]
  conv_lhs => rw [single_eq_sum_orthonormalBasis w s]
  simp only [map_sum, map_smul, hproj_w, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp [sq]

/-- The trace of the orthogonal projection matrix onto the range of a positive-semidefinite matrix
`C₀` equals `C₀.rank`. -/
theorem trace_projMatrix {d_u : ℕ} {C₀ : Matrix (Fin d_u) (Fin d_u) ℝ} (hC₀ : C₀.PosSemidef) :
    (projMatrix (LinearMap.range C₀.toEuclideanLin)).trace = C₀.rank := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC₀.isHermitian
  let w := hT.eigenvectorBasis finrank_euclideanSpace
  have hw : ∀ k : Fin (Fintype.card (Fin d_u)),
      C₀.toEuclideanLin (w k) = hC₀.isHermitian.eigenvalues₀ k • w k := fun k ↦
    hT.apply_eigenvectorBasis finrank_euclideanSpace k
  simp only [Matrix.trace, Matrix.diag_apply, projMatrix_diag_eq hC₀ w hw]
  rw [Finset.sum_comm]
  have hnorm_sum : ∀ k : Fin (Fintype.card (Fin d_u)),
      ∑ s : Fin d_u, ((w k).ofLp s) ^ 2 = 1 := fun k ↦ by
    have hn : ‖w k‖ = 1 := w.orthonormal.1 k
    have hsq : ‖w k‖ ^ 2 = ∑ s : Fin d_u, ((w k).ofLp s) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [← hsq, hn, one_pow]
  have hsum_ite : (∑ k : Fin (Fintype.card (Fin d_u)),
      ∑ s : Fin d_u, if k.1 < C₀.rank then ((w k).ofLp s) ^ 2 else 0) =
      ∑ k : Fin (Fintype.card (Fin d_u)), if k.1 < C₀.rank then (1 : ℝ) else 0 := by
    refine sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · exact hnorm_sum k
    · simp
  rw [hsum_ite, sum_boole]
  have hcard : #{k : Fin (Fintype.card (Fin d_u)) | k.1 < C₀.rank} = C₀.rank := by
    rw [Fin.card_filter_val_lt, min_eq_right C₀.rank_le_card_width]
  rw [hcard]

private lemma posSemidef_diag_ge_inv_modCondNum_mul_projMatrix {d_u : ℕ}
    {C : Matrix (Fin d_u) (Fin d_u) ℝ} (hC : C.PosSemidef) (hr : 0 < C.rank) (s : Fin d_u) :
    (modCondNum C hC hr)⁻¹ * ‖C‖ * projMatrix (LinearMap.range C.toEuclideanLin) s s ≤ C s s := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian
  let w := hT.eigenvectorBasis finrank_euclideanSpace
  have hw : ∀ k : Fin (Fintype.card (Fin d_u)),
      C.toEuclideanLin (w k) = hC.isHermitian.eigenvalues₀ k • w k := fun k ↦
    hT.apply_eigenvectorBasis finrank_euclideanSpace k
  rw [inv_modCondNum_mul_norm C hC hr, posSemidef_diag_eq_sum_eigenvalues₀ hC w hw s,
    projMatrix_diag_eq hC w hw s, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  by_cases hk : k.1 < C.rank
  · simp only [hk, ↓reduceIte]
    have hle_idx :
        k ≤ ⟨C.rank - 1, (Nat.sub_lt hr zero_lt_one).trans_le C.rank_le_card_width⟩ :=
      Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hk)
    exact mul_le_mul_of_nonneg_right (hC.isHermitian.eigenvalues₀_antitone hle_idx) (sq_nonneg _)
  · simp only [hk, ↓reduceIte, mul_zero]
    exact mul_nonneg (hC.eigenvalues₀_nonneg k) (sq_nonneg _)

/-- Coordinatewise diagonal lower bound for the adaptive DEKI covariance sequence: for every
coordinate `s`, `(condUpperBound ...)⁻¹ * ‖C_n‖ * projMatrix V₀ s s ≤ C_n s s`. -/
theorem diag_empCov_dekiDevSeq_ge {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {γ M θ : ℝ}
    (hHlin : HasBoundedLinearizations Hlin γ M) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hr : 0 < (empCov τ₀ τ₀).rank)
    (n : ℕ) (s : Fin d_u) :
    let C₀ := empCov τ₀ τ₀
    let C := empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)
    (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ * ‖C‖ *
        projMatrix (LinearMap.range C₀.toEuclideanLin) s s ≤ C s s := by
  let C₀ := empCov τ₀ τ₀
  let C := empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)
  let hC₀ := posSemidef_empCov_self hJ τ₀
  let hC := posSemidef_empCov_self hJ (dekiDevSeq Hlin θ τ₀ n)
  have hr_n : 0 < C.rank := (rank_empCov_dekiDevSeq hJ hHlin hθ₀ hθM τ₀ n).symm ▸ hr
  have hrange : LinearMap.range C.toEuclideanLin = LinearMap.range C₀.toEuclideanLin :=
    range_empCov_dekiDevSeq_eq hJ Hlin hθ₀ τ₀ n
  have hinv_le : (condUpperBound C₀ hC₀ hr γ M)⁻¹ ≤ (modCondNum C hC hr_n)⁻¹ :=
    inv_anti₀ (modCondNum_pos C hC hr_n) (modCondNum_dekiDevSeq_le hJ hHlin hθ₀ hθM hr n)
  have hP0 : 0 ≤ projMatrix (LinearMap.range C₀.toEuclideanLin) s s :=
    (projMatrix_diag_mem_Icc _ s).1
  calc (condUpperBound C₀ hC₀ hr γ M)⁻¹ * ‖C‖ *
          projMatrix (LinearMap.range C₀.toEuclideanLin) s s
      ≤ (modCondNum C hC hr_n)⁻¹ * ‖C‖ *
          projMatrix (LinearMap.range C₀.toEuclideanLin) s s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg C)) hP0
    _ = (modCondNum C hC hr_n)⁻¹ * ‖C‖ *
          projMatrix (LinearMap.range C.toEuclideanLin) s s := by rw [hrange]
    _ ≤ C s s := posSemidef_diag_ge_inv_modCondNum_mul_projMatrix hC hr_n s

/-- Minimum-diagonal lower bound along the adaptive DEKI covariance sequence:
`κ̄⁻¹ * ‖C_n‖ * min_s P(s, s) ≤ min_s C_n(s, s)`, where `P` is the orthogonal projector onto the
invariant initial covariance range `LinearMap.range C₀.toEuclideanLin`. -/
theorem min_diag_empCov_dekiDevSeq_ge {d_u d_z J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {γ M θ : ℝ}
    (hHlin : HasBoundedLinearizations Hlin γ M) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hr : 0 < (empCov τ₀ τ₀).rank) (n : ℕ) :
    let C₀ := empCov τ₀ τ₀
    let C := empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)
    let V₀ := LinearMap.range C₀.toEuclideanLin
    (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ * ‖C‖ *
        (Finset.univ.inf' Finset.univ_nonempty fun s ↦ projMatrix V₀ s s) ≤
      Finset.univ.inf' Finset.univ_nonempty fun s ↦ C s s := by
  let C₀ := empCov τ₀ τ₀
  let C := empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)
  let V₀ := LinearMap.range C₀.toEuclideanLin
  have hcoeff : 0 ≤ (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ * ‖C‖ :=
    mul_nonneg (inv_nonneg.mpr (condUpperBound_pos C₀ _ hr γ M).le) (norm_nonneg C)
  refine Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_
  calc (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ * ‖C‖ *
          (Finset.univ.inf' Finset.univ_nonempty fun t ↦ projMatrix V₀ t t)
      ≤ (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ * ‖C‖ *
          projMatrix V₀ s s :=
        mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun t ↦ projMatrix V₀ t t) (Finset.mem_univ s)) hcoeff
    _ ≤ C s s := diag_empCov_dekiDevSeq_ge hJ hHlin hθ₀ hθM hr n s

/-- Coordinatewise equivalence between positive projector diagonal and positive covariance
diagonal: for positive-semidefinite `C₀`, `0 < projMatrix V₀ s s ↔ 0 < C₀ s s`. -/
theorem projMatrix_diag_pos_iff {d_u : ℕ} {C₀ : Matrix (Fin d_u) (Fin d_u) ℝ}
    (hC₀ : C₀.PosSemidef) (s : Fin d_u) :
    0 < projMatrix (LinearMap.range C₀.toEuclideanLin) s s ↔ 0 < C₀ s s := by
  let V₀ := LinearMap.range C₀.toEuclideanLin
  let e : EuclideanSpace ℝ (Fin d_u) := EuclideanSpace.single s 1
  let S : Matrix (Fin d_u) (Fin d_u) ℝ := CFC.sqrt C₀
  have hSsq : S * S = C₀ := CFC.sqrt_mul_sqrt_self C₀ hC₀.nonneg
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C₀)).isHermitian.eq
  have hSsym : S.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hSt])
  have h1 : C₀ s s = ⟪e, C₀.toEuclideanLin e⟫_ℝ := by
    rw [inner_single_one_left]
    simp [e, Matrix.toLpLin_apply, EuclideanSpace.single, Matrix.mulVec_single]
  have hCss : C₀ s s = ‖S.toEuclideanLin e‖ ^ 2 := by
    have h2 : ⟪e, C₀.toEuclideanLin e⟫_ℝ = ⟪S.toEuclideanLin e, S.toEuclideanLin e⟫_ℝ := by
      rw [← hSsq]
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
        (hSsym e (S.toEuclideanLin e)).symm
    rw [h1, h2, real_inner_self_eq_norm_sq]
  have hC0_zero_iff : C₀ s s = 0 ↔ projMatrix V₀ s s = 0 := by
    rw [hCss, projMatrix_diag_eq_norm_sq, sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero,
      norm_eq_zero]
    refine ⟨fun hSe ↦ ?_, fun hPe ↦ ?_⟩
    · have horth : e ∈ V₀ᗮ := by
        rw [Submodule.mem_orthogonal']
        rintro _ ⟨x, rfl⟩
        have hCe : C₀.toEuclideanLin e = 0 := by
          rw [← hSsq]
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, hSe]
        have hT0 := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC₀.isHermitian
        rw [← hT0 e x, hCe, inner_zero_left]
      exact V₀.eq_starProjection_of_mem_orthogonal (zero_mem V₀) (by simpa using horth)
    · have horth : e ∈ V₀ᗮ := by simpa [e, hPe] using V₀.sub_starProjection_mem_orthogonal e
      have h0 : ⟪e, C₀.toEuclideanLin e⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' V₀ e).mp horth _ ⟨e, rfl⟩
      have hnorm0 : ‖S.toEuclideanLin e‖ ^ 2 = 0 := by linarith [hCss, h1]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hP_nonneg : 0 ≤ projMatrix V₀ s s := (projMatrix_diag_mem_Icc V₀ s).1
  have hC_nonneg : 0 ≤ C₀ s s := by rw [hCss]; exact sq_nonneg _
  exact ⟨fun hP ↦ lt_of_le_of_ne hC_nonneg fun h0 ↦ hP.ne' (hC0_zero_iff.mp h0.symm),
    fun hC ↦ lt_of_le_of_ne hP_nonneg fun h0 ↦ hC.ne' (hC0_zero_iff.mpr h0.symm)⟩

/-- Positivity of the minimum projector diagonal is equivalent to strict positivity
of every initial covariance diagonal entry `C₀ s s`. -/
theorem pos_min_diag_projMatrix_iff {d_u : ℕ} [NeZero d_u]
    {C₀ : Matrix (Fin d_u) (Fin d_u) ℝ} (hC₀ : C₀.PosSemidef) :
    0 < Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s) ↔
      ∀ s : Fin d_u, 0 < C₀ s s := by
  rw [Finset.lt_inf'_iff]
  exact ⟨fun h s ↦ (projMatrix_diag_pos_iff hC₀ s).mp (h s (Finset.mem_univ s)),
    fun h s _ ↦ (projMatrix_diag_pos_iff hC₀ s).mpr (h s)⟩

end DiagonalLowerBound

end Papers.arxiv_2308_16784
