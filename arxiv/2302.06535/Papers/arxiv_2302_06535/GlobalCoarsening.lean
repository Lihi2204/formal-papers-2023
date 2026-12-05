module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hudson, Xingjie Helen Li, "Dynamical
   properties of coarse-grained linear SDEs", arXiv:2302.06535v1,
   https://arxiv.org/abs/2302.06535. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06535.Equilibrium
public import Papers.arxiv_2302_06535.GlobalBounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Progressive Coarse-Graining Bounds (Corollary 5) and Spectral-Decay Counterexample

Tower identities, stationary `t → +∞` covariance limit bridges, scalar (`d = 1`), trace, and
spectral-order inequalities, conditional and `RowsSpanEigenvectors` Frobenius monotonicity forms
of Corollary 5 (`cor:coarsening`), and an explicit `N = 3, n = 2, d = 1` spectral-decay
counterexample disproving the unconditional multi-step Loewner and Frobenius monotonicity claims
over `ℝ` under standard Lean axioms.

## Source correspondence & errata

Corresponds to `LinearCG_MMS_accepted.tex`: Section 4.6,
Corollary 5, Appendix A.3. On
`coarseningCounterexampleA`, `coordProj23`, and `coarseningCounterexampleX`, the intermediate
covariance decays slower than both the full and coarsest covariances (`9/5 < 10`), violating both
Frobenius monotonicity inequalities `\eqref{Upper_bound_Coarest}` and
`\eqref{Coarest_vs_intermediate}` for large lag `τ` (see `README.md#formalization-notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2302_06535
open Filter Matrix Topology
open scoped MatrixOrder Matrix.Norms.Frobenius

private lemma isHermitian_of_isSymm'' {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.eq

private lemma exp_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q * Qᵀ = 1) (M : Matrix n n ℝ) :
    NormedSpace.exp (Q * M * Qᵀ) = Q * NormedSpace.exp M * Qᵀ := by
  rw [← Matrix.inv_eq_right_inv hQ,
    Matrix.exp_conj Q M ⟨⟨Q, Qᵀ, hQ, mul_eq_one_comm.mp hQ⟩, rfl⟩]

private lemma inv_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (hd i)

private lemma exp_neg_smul_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ)
    (τ : ℝ) : NormedSpace.exp ((-τ) • Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ Real.exp (-τ * d i)) := by
  rw [← cfc_exp_neg_smul (isHermitian_of_isSymm'' (Matrix.isSymm_diagonal d)) τ, cfc_diagonal]
  rfl

/-! ### 1. Tower Identities and Stationary Limit Bridges -/

section TowerIdentities

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

/-- Effective drift of a composed coarse-graining map `X * Φ` in terms of `cgEffectiveDrift A Φ`.
-/
theorem cgEffectiveDrift_comp {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef)
    (hΦ : Φ * Φᵀ = 1) (X : Matrix ν κ ℝ) :
    cgEffectiveDrift A (X * Φ) = (X * (cgEffectiveDrift A Φ)⁻¹ * Xᵀ)⁻¹ := by
  rw [cgEffectiveDrift_def, Matrix.transpose_mul, inv_cgEffectiveDrift hA hΦ]
  simp only [Matrix.mul_assoc]

/-- Tower identity `cgEffectiveDrift A (X * Φ) = cgEffectiveDrift (cgEffectiveDrift A Φ) X`. -/
theorem cgEffectiveDrift_comp_eq_cgEffectiveDrift {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (X : Matrix ν κ ℝ) :
    cgEffectiveDrift A (X * Φ) = cgEffectiveDrift (cgEffectiveDrift A Φ) X := by
  rw [cgEffectiveDrift_comp hA hΦ X, cgEffectiveDrift_def (cgEffectiveDrift A Φ) X]

/-- Tower identity for Approach 1 autocovariances along composed maps `X * Φ`. -/
theorem cgAutocovApp1_comp_eq (β : ℝ) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef)
    (hΦ : Φ * Φᵀ = 1) (X : Matrix ν κ ℝ) (τ : ℝ) :
    cgAutocovApp1 β A (X * Φ) τ = cgAutocovApp1 β (cgEffectiveDrift A Φ) X τ := by
  rw [cgAutocovApp1_apply, cgAutocovApp1_apply,
    cgEffectiveDrift_comp_eq_cgEffectiveDrift hA hΦ X]

omit [Fintype ν] [DecidableEq ν] in
/-- Projection of the intermediate Approach 1 autocovariance `X * R₁(Φ, τ) * Xᵀ` equals
`cgAutocovFull β (cgEffectiveDrift A Φ) X τ`. -/
theorem cgAutocovFull_cgEffectiveDrift (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ)
    (X : Matrix ν κ ℝ) (τ : ℝ) :
    X * cgAutocovApp1 β A Φ τ * Xᵀ = cgAutocovFull β (cgEffectiveDrift A Φ) X τ := by
  rw [cgAutocovApp1_apply, cgAutocovFull_apply, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

private lemma tendsto_app1_cov_atTop {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (S₀ : Matrix κ κ ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun t : ℝ ↦ ouTwoTimeCov (-cgEffectiveDrift A Φ)
      (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀ (t + τ) t)
      atTop (𝓝 (cgAutocovApp1 β A Φ τ)) := by
  have h := tendsto_cgFullCov_atTop hβ (posDef_cgEffectiveDrift hA hΦ) (1 : Matrix κ κ ℝ) S₀ hτ
  simpa [cgAutocovFull_apply, cgAutocovApp1_apply] using h

private lemma tendsto_norm_diff_atTop {ν' : Type*} [Fintype ν'] {f g : ℝ → Matrix ν' ν' ℝ}
    {L M : Matrix ν' ν' ℝ} (hf : Tendsto f atTop (𝓝 L)) (hg : Tendsto g atTop (𝓝 M)) :
    Tendsto (fun t : ℝ ↦ ‖f t - g t‖) atTop (𝓝 ‖L - M‖) :=
  continuous_norm.continuousAt.tendsto.comp (hf.sub hg)

/-- Stationary `t → +∞` limit of the Frobenius norm between full and intermediate covariances. -/
theorem tendsto_progressive_norm_full_sub_intermediate_atTop {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (X : Matrix ν κ ℝ)
    (M₀ : Matrix ι ι ℝ) (S₀ : Matrix κ κ ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
        (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
      X * ouTwoTimeCov (-cgEffectiveDrift A Φ) (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀
        (t + τ) t * Xᵀ‖)
      atTop (𝓝 ‖cgAutocovFull β A (X * Φ) τ - X * cgAutocovApp1 β A Φ τ * Xᵀ‖) := by
  refine tendsto_norm_diff_atTop (tendsto_cgFullCov_atTop hβ hA (X * Φ) M₀ hτ) ?_
  rw [cgAutocovFull_cgEffectiveDrift]
  exact tendsto_cgFullCov_atTop hβ (posDef_cgEffectiveDrift hA hΦ) X S₀ hτ

/-- Stationary `t → +∞` limit of the Frobenius norm between intermediate and coarsest covariances.
-/
theorem tendsto_progressive_norm_intermediate_sub_coarsest_atTop {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1)
    (hX : X * Xᵀ = 1) (S₀ : Matrix κ κ ℝ) (S₀' : Matrix ν ν ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun t : ℝ ↦ ‖X * ouTwoTimeCov (-cgEffectiveDrift A Φ)
        (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀ (t + τ) t * Xᵀ -
      ouTwoTimeCov (-cgEffectiveDrift A (X * Φ)) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ν ν ℝ)) S₀'
        (t + τ) t‖)
      atTop (𝓝 ‖X * cgAutocovApp1 β A Φ τ * Xᵀ - cgAutocovApp1 β A (X * Φ) τ‖) := by
  refine tendsto_norm_diff_atTop ?_
    (tendsto_app1_cov_atTop hβ hA (mul_transpose_eq_one_comp hX hΦ) S₀' hτ)
  rw [cgAutocovFull_cgEffectiveDrift]
  exact tendsto_cgFullCov_atTop hβ (posDef_cgEffectiveDrift hA hΦ) X S₀ hτ

/-- Stationary `t → +∞` limit of the Frobenius norm between full and coarsest covariances. -/
theorem tendsto_progressive_norm_full_sub_coarsest_atTop {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hX : X * Xᵀ = 1)
    (M₀ : Matrix ι ι ℝ) (S₀' : Matrix ν ν ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
        (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
      ouTwoTimeCov (-cgEffectiveDrift A (X * Φ)) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ν ν ℝ)) S₀'
        (t + τ) t‖)
      atTop (𝓝 ‖cgAutocovFull β A (X * Φ) τ - cgAutocovApp1 β A (X * Φ) τ‖) :=
  tendsto_norm_diff_atTop (tendsto_cgFullCov_atTop hβ hA (X * Φ) M₀ hτ)
    (tendsto_app1_cov_atTop hβ hA (mul_transpose_eq_one_comp hX hΦ) S₀' hτ)

/-- `limUnder` form of `tendsto_progressive_norm_full_sub_intermediate_atTop`. -/
theorem limUnder_progressive_norm_full_sub_intermediate {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (X : Matrix ν κ ℝ)
    (M₀ : Matrix ι ι ℝ) (S₀ : Matrix κ κ ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
        (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
      X * ouTwoTimeCov (-cgEffectiveDrift A Φ) (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀
        (t + τ) t * Xᵀ‖) =
      ‖cgAutocovFull β A (X * Φ) τ - X * cgAutocovApp1 β A Φ τ * Xᵀ‖ :=
  (tendsto_progressive_norm_full_sub_intermediate_atTop hβ hA hΦ X M₀ S₀ hτ).limUnder_eq

/-- `limUnder` form of `tendsto_progressive_norm_intermediate_sub_coarsest_atTop`. -/
theorem limUnder_progressive_norm_intermediate_sub_coarsest {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1)
    (hX : X * Xᵀ = 1) (S₀ : Matrix κ κ ℝ) (S₀' : Matrix ν ν ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    limUnder atTop (fun t : ℝ ↦ ‖X * ouTwoTimeCov (-cgEffectiveDrift A Φ)
        (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀ (t + τ) t * Xᵀ -
      ouTwoTimeCov (-cgEffectiveDrift A (X * Φ)) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ν ν ℝ)) S₀'
        (t + τ) t‖) =
      ‖X * cgAutocovApp1 β A Φ τ * Xᵀ - cgAutocovApp1 β A (X * Φ) τ‖ :=
  (tendsto_progressive_norm_intermediate_sub_coarsest_atTop hβ hA hΦ hX S₀ S₀' hτ).limUnder_eq

/-- `limUnder` form of `tendsto_progressive_norm_full_sub_coarsest_atTop`. -/
theorem limUnder_progressive_norm_full_sub_coarsest {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hX : X * Xᵀ = 1)
    (M₀ : Matrix ι ι ℝ) (S₀' : Matrix ν ν ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
        (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
      ouTwoTimeCov (-cgEffectiveDrift A (X * Φ)) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ν ν ℝ)) S₀'
        (t + τ) t‖) =
      ‖cgAutocovFull β A (X * Φ) τ - cgAutocovApp1 β A (X * Φ) τ‖ :=
  (tendsto_progressive_norm_full_sub_coarsest_atTop hβ hA hΦ hX M₀ S₀' hτ).limUnder_eq

end TowerIdentities

/-! ### 2. Valid Corollary 5 Results (Scalar, Trace, Spectral, Conditional, Invariant) -/

section ValidCorollary5

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

/-- Scalar (`d = 1`, `[Subsingleton ν]`) Loewner bound between coarsest and intermediate
autocovariances: `R₁(X * Φ, τ) ≤ X * R₁(Φ, τ) * Xᵀ`. -/
theorem cgAutocovApp1_comp_le_conj_of_subsingleton [Subsingleton ν] {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1)
    (hX : X * Xᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    cgAutocovApp1 β A (X * Φ) τ ≤ X * cgAutocovApp1 β A Φ τ * Xᵀ := by
  rw [cgAutocovApp1_comp_eq β hA hΦ X τ, cgAutocovFull_cgEffectiveDrift]
  exact cgAutocovApp1_le_cgAutocovFull_of_subsingleton hβ (posDef_cgEffectiveDrift hA hΦ) hX hτ

/-- Trace inequality `tr R₁(X * Φ, τ) ≤ tr (X * R₁(Φ, τ) * Xᵀ)` in arbitrary dimensions. -/
theorem trace_cgAutocovApp1_comp_le_conj {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hX : X * Xᵀ = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (cgAutocovApp1 β A (X * Φ) τ).trace ≤ (X * cgAutocovApp1 β A Φ τ * Xᵀ).trace := by
  rw [cgAutocovApp1_comp_eq β hA hΦ X τ, cgAutocovFull_cgEffectiveDrift]
  exact trace_cgAutocovApp1_le_cgAutocovFull hβ (posDef_cgEffectiveDrift hA hΦ) hX hτ

/-- Spectral-order eigenvalue inequality between `R₁(X * Φ, τ)` and `X * R₁(Φ, τ) * Xᵀ`. -/
theorem eigenvaluesInc_cgAutocovApp1_comp_le_conj {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hX : X * Xᵀ = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (k : Fin (Fintype.card ν)) :
    (isHermitian_cgAutocovApp1 β hA (mul_transpose_eq_one_comp hX hΦ) τ).eigenvaluesInc k ≤
      (isHermitian_conj X (isHermitian_cgAutocovApp1 β hA hΦ τ)).eigenvaluesInc k := by
  have h1 : cgAutocovApp1 β A (X * Φ) τ = cgAutocovApp1 β (cgEffectiveDrift A Φ) X τ :=
    cgAutocovApp1_comp_eq β hA hΦ X τ
  have h2 : X * cgAutocovApp1 β A Φ τ * Xᵀ = cgAutocovFull β (cgEffectiveDrift A Φ) X τ :=
    cgAutocovFull_cgEffectiveDrift β A Φ X τ
  rw [Matrix.IsHermitian.eigenvaluesInc_congr h1 _
      (isHermitian_cgAutocovApp1 β (posDef_cgEffectiveDrift hA hΦ) hX τ),
    Matrix.IsHermitian.eigenvaluesInc_congr h2 _
      (isHermitian_cgAutocovFull β (posDef_cgEffectiveDrift hA hΦ) X τ)]
  exact eigenvaluesInc_cgAutocovApp1_le_cgAutocovFull hβ (posDef_cgEffectiveDrift hA hΦ) hX hτ k

/-- Trace inequality `tr R₁(X * Φ, τ) ≤ tr R(X * Φ, τ)` in arbitrary dimensions. -/
theorem trace_cgAutocovApp1_comp_le_full {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hX : X * Xᵀ = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (cgAutocovApp1 β A (X * Φ) τ).trace ≤ (cgAutocovFull β A (X * Φ) τ).trace :=
  trace_cgAutocovApp1_le_cgAutocovFull hβ hA (mul_transpose_eq_one_comp hX hΦ) hτ

/-- Spectral-order eigenvalue inequality between `R₁(X * Φ, τ)` and `R(X * Φ, τ)`. -/
theorem eigenvaluesInc_cgAutocovApp1_comp_le_full {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hX : X * Xᵀ = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (k : Fin (Fintype.card ν)) :
    (isHermitian_cgAutocovApp1 β hA (mul_transpose_eq_one_comp hX hΦ) τ).eigenvaluesInc k ≤
      (isHermitian_cgAutocovFull β hA (X * Φ) τ).eigenvaluesInc k :=
  eigenvaluesInc_cgAutocovApp1_le_cgAutocovFull hβ hA (mul_transpose_eq_one_comp hX hΦ) hτ k

/-- Corollary 5 (`cor:coarsening`, conditional on the Loewner chain): Frobenius monotonicity
inequalities `\eqref{Upper_bound_Coarest}` and `\eqref{Coarest_vs_intermediate}` hold whenever
`R₁(X * Φ, τ) ≤ X * R₁(Φ, τ) * Xᵀ ≤ R(X * Φ, τ)`. -/
theorem cor_coarsening_of_loewner_chain (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ)
    (X : Matrix ν κ ℝ) (τ : ℝ)
    (h12 : cgAutocovApp1 β A (X * Φ) τ ≤ X * cgAutocovApp1 β A Φ τ * Xᵀ)
    (h23 : X * cgAutocovApp1 β A Φ τ * Xᵀ ≤ cgAutocovFull β A (X * Φ) τ) :
    ‖cgAutocovFull β A (X * Φ) τ - X * cgAutocovApp1 β A Φ τ * Xᵀ‖ ≤
        ‖cgAutocovFull β A (X * Φ) τ - cgAutocovApp1 β A (X * Φ) τ‖ ∧
      ‖X * cgAutocovApp1 β A Φ τ * Xᵀ - cgAutocovApp1 β A (X * Φ) τ‖ ≤
        ‖cgAutocovFull β A (X * Φ) τ - cgAutocovApp1 β A (X * Φ) τ‖ := by
  let R₁ := cgAutocovApp1 β A (X * Φ) τ
  let R₂ := X * cgAutocovApp1 β A Φ τ * Xᵀ
  let R₃ := cgAutocovFull β A (X * Φ) τ
  have hpsd23 : (R₃ - R₂).PosSemidef := Matrix.le_iff.mp h23
  have hpsd12 : (R₂ - R₁).PosSemidef := Matrix.le_iff.mp h12
  have hle₁ : R₃ - R₂ ≤ R₃ - R₁ := Matrix.le_iff.mpr (by
    convert hpsd12 using 1; abel)
  have hle₂ : R₂ - R₁ ≤ R₃ - R₁ := Matrix.le_iff.mpr (by
    convert hpsd23 using 1; abel)
  exact ⟨posSemidef_frobenius_norm_le_of_le hpsd23 hle₁,
    posSemidef_frobenius_norm_le_of_le hpsd12 hle₂⟩

/-- Stationary `limUnder` form of `cor_coarsening_of_loewner_chain`. -/
theorem cor_coarsening_limUnder_of_loewner_chain {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hX : X * Xᵀ = 1)
    (M₀ : Matrix ι ι ℝ) (S₀ : Matrix κ κ ℝ) (S₀' : Matrix ν ν ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (h12 : cgAutocovApp1 β A (X * Φ) τ ≤ X * cgAutocovApp1 β A Φ τ * Xᵀ)
    (h23 : X * cgAutocovApp1 β A Φ τ * Xᵀ ≤ cgAutocovFull β A (X * Φ) τ) :
    limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
        (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
      X * ouTwoTimeCov (-cgEffectiveDrift A Φ) (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀
        (t + τ) t * Xᵀ‖) ≤
      limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
        ouTwoTimeCov (-cgEffectiveDrift A (X * Φ)) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ν ν ℝ)) S₀'
          (t + τ) t‖) ∧
    limUnder atTop (fun t : ℝ ↦ ‖X * ouTwoTimeCov (-cgEffectiveDrift A Φ)
        (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀ (t + τ) t * Xᵀ -
      ouTwoTimeCov (-cgEffectiveDrift A (X * Φ)) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ν ν ℝ)) S₀'
        (t + τ) t‖) ≤
      limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
        ouTwoTimeCov (-cgEffectiveDrift A (X * Φ)) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ν ν ℝ)) S₀'
          (t + τ) t‖) := by
  rw [limUnder_progressive_norm_full_sub_intermediate hβ hA hΦ X M₀ S₀ hτ,
    limUnder_progressive_norm_intermediate_sub_coarsest hβ hA hΦ hX S₀ S₀' hτ,
    limUnder_progressive_norm_full_sub_coarsest hβ hA hΦ hX M₀ S₀' hτ]
  exact cor_coarsening_of_loewner_chain β A Φ X τ h12 h23

/-- Unconditional Corollary 5 Frobenius monotonicity when `RowsSpanEigenvectors A Φ`. -/
theorem cor_coarsening_of_rowsSpanEigenvectors (β : ℝ) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hrows : RowsSpanEigenvectors A Φ) (X : Matrix ν κ ℝ)
    (τ : ℝ) :
    ‖cgAutocovFull β A (X * Φ) τ - X * cgAutocovApp1 β A Φ τ * Xᵀ‖ ≤
        ‖cgAutocovFull β A (X * Φ) τ - cgAutocovApp1 β A (X * Φ) τ‖ ∧
      ‖X * cgAutocovApp1 β A Φ τ * Xᵀ - cgAutocovApp1 β A (X * Φ) τ‖ ≤
        ‖cgAutocovFull β A (X * Φ) τ - cgAutocovApp1 β A (X * Φ) τ‖ := by
  have heq : X * cgAutocovApp1 β A Φ τ * Xᵀ = cgAutocovFull β A (X * Φ) τ := by
    rw [cgAutocovApp1_eq_cgAutocovFull_of_rowsSpanEigenvectors β hA hΦ hrows, cgAutocovFull_apply,
      cgAutocovFull_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [heq, sub_self, norm_zero]
  exact ⟨norm_nonneg _, le_rfl⟩

/-- Stationary `limUnder` form of `cor_coarsening_of_rowsSpanEigenvectors`. -/
theorem cor_coarsening_limUnder_of_rowsSpanEigenvectors {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} {X : Matrix ν κ ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hX : X * Xᵀ = 1)
    (hrows : RowsSpanEigenvectors A Φ) (M₀ : Matrix ι ι ℝ) (S₀ : Matrix κ κ ℝ)
    (S₀' : Matrix ν ν ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
        (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
      X * ouTwoTimeCov (-cgEffectiveDrift A Φ) (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀
        (t + τ) t * Xᵀ‖) ≤
      limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
        ouTwoTimeCov (-cgEffectiveDrift A (X * Φ)) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ν ν ℝ)) S₀'
          (t + τ) t‖) ∧
    limUnder atTop (fun t : ℝ ↦ ‖X * ouTwoTimeCov (-cgEffectiveDrift A Φ)
        (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀ (t + τ) t * Xᵀ -
      ouTwoTimeCov (-cgEffectiveDrift A (X * Φ)) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ν ν ℝ)) S₀'
        (t + τ) t‖) ≤
      limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
        ouTwoTimeCov (-cgEffectiveDrift A (X * Φ)) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ν ν ℝ)) S₀'
          (t + τ) t‖) := by
  rw [limUnder_progressive_norm_full_sub_intermediate hβ hA hΦ X M₀ S₀ hτ,
    limUnder_progressive_norm_intermediate_sub_coarsest hβ hA hΦ hX S₀ S₀' hτ,
    limUnder_progressive_norm_full_sub_coarsest hβ hA hΦ hX M₀ S₀' hτ]
  exact cor_coarsening_of_rowsSpanEigenvectors β hA hΦ hrows X τ

end ValidCorollary5

/-- Non-vacuity witness for `cor_coarsening_of_loewner_chain`: an explicit non-invariant
`N = 3, n = 2, d = 1` block-diagonal SPD system satisfying `A.PosDef`, `Φ * Φᵀ = 1`, `X * Xᵀ = 1`,
`¬ RowsSpanEigenvectors A Φ`, and `R₁(X * Φ, τ) ≤ X * R₁(Φ, τ) * Xᵀ ≤ R(X * Φ, τ)` for all
`0 < β` and `0 ≤ τ`. -/
theorem exists_cor_coarsening_loewner_chain_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (Φ : Matrix (Fin 2) (Fin 3) ℝ) (X : Matrix (Fin 1) (Fin 2) ℝ),
      A.PosDef ∧ Φ * Φᵀ = 1 ∧ X * Xᵀ = 1 ∧ ¬ RowsSpanEigenvectors A Φ ∧
      ∀ {β τ : ℝ}, 0 < β → 0 ≤ τ →
        cgAutocovApp1 β A (X * Φ) τ ≤ X * cgAutocovApp1 β A Φ τ * Xᵀ ∧
          X * cgAutocovApp1 β A Φ τ * Xᵀ ≤ cgAutocovFull β A (X * Φ) τ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 1; 0, 1, 2]
  let Φ : Matrix (Fin 2) (Fin 3) ℝ := coordProj23
  let X : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
  let s : ℝ := (Real.sqrt 2)⁻¹
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, s, s; 0, s, -s]
  let d : Fin 3 → ℝ := fun i ↦ if i = 1 then 3 else 1
  have hd : d 0 = 1 ∧ d 1 = 3 ∧ d 2 = 1 := by simp [d]
  have hsq : s ^ 2 = (2⁻¹ : ℝ) := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hQ : Q * Qᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three]
    all_goals (ring_nf; rw [hsq]; norm_num)
  have hA_eq : A = Q * Matrix.diagonal d * Qᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> norm_num [A, Q, d]
    all_goals (ring_nf; rw [hsq]; norm_num)
  have hA : A.PosDef := by
    rw [hA_eq]
    exact posDef_conj_of_mul_transpose_eq_one hQ
      (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [d])
  have hΦ : Φ * Φᵀ = 1 := coordProj23_mul_transpose_self
  have hX : X * Xᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; norm_num [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hnot_rows : ¬ RowsSpanEigenvectors A Φ := by
    let Ψ : Matrix (Fin 1) (Fin 3) ℝ := !![0, 0, 1]
    have hΦΨ : IsOrthogonalComplementRows Φ Ψ := by
      refine isOrthogonalComplementRows_iff.mpr ⟨hΦ, ?_, ?_, ?_⟩
      · ext i j; fin_cases i; fin_cases j; norm_num [Ψ, Matrix.mul_apply, Fin.sum_univ_three]
      · ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Φ, Ψ, coordProj23_def, Matrix.mul_apply, Fin.sum_univ_three]
      · ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Φ, Ψ, coordProj23_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    intro hrows
    have h0 := ((thm_equivalenceLemma hA hΦΨ).2).mpr hrows
    have h10 := congrFun (congrFun h0 1) 0
    rw [Matrix.zero_apply] at h10
    have hval : cgCoupling A Φ Ψ 1 0 = 1 := by
      rw [cgCoupling_def]
      norm_num [A, Φ, Ψ, coordProj23_def, Matrix.mul_apply, Fin.sum_univ_three]
    linarith
  refine ⟨A, Φ, X, hA, hΦ, hX, hnot_rows, fun {β τ} hβ hτ ↦ ?_⟩
  refine ⟨cgAutocovApp1_comp_le_conj_of_subsingleton hβ hA hΦ hX hτ, ?_⟩
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have hAinv : A⁻¹ = Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ := by
    rw [hA_eq, inv_conj_orthogonal hQ]
    congr 2; exact inv_diagonal_eq (fun i ↦ by fin_cases i <;> simp [d])
  have hB : cgEffectiveDrift A Φ = Matrix.diagonal ![1, (3 / 2 : ℝ)] := by
    rw [cgEffectiveDrift_def, hAinv]
    have hmid : Φ * (Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ) * Φᵀ =
        Matrix.diagonal ![1, (2 / 3 : ℝ)] := by
      ext i j; rw [show Φ = coordProj23 from rfl, coordProj23_conj_apply]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> norm_num [Q, d]
      ring_nf; rw [hsq]; norm_num
    rw [hmid, inv_diagonal_eq (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1; ext i; fin_cases i <;> norm_num
  have hBinv : (cgEffectiveDrift A Φ)⁻¹ = Matrix.diagonal ![1, (2 / 3 : ℝ)] := by
    rw [hB, inv_diagonal_eq (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1; ext i; fin_cases i <;> norm_num
  have hmid_entry : (X * cgAutocovApp1 β A Φ τ * Xᵀ) 0 0 =
      β⁻¹ * ((2 / 3 : ℝ) * Real.exp (-τ * (3 / 2))) := by
    rw [cgAutocovApp1_apply, ← neg_smul, hBinv, hB, Matrix.mul_smul, Matrix.smul_mul,
      exp_neg_smul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    simp [X]
  have hfull_entry : cgAutocovFull β A (X * Φ) τ 0 0 =
      β⁻¹ * ((1 / 2 : ℝ) * ((1 / 3 : ℝ) * Real.exp (-τ * 3)) +
        (1 / 2 : ℝ) * (1 * Real.exp (-τ * 1))) := by
    have hAexp : NormedSpace.exp ((-τ) • A) =
        Q * Matrix.diagonal (fun i ↦ Real.exp (-τ * d i)) * Qᵀ := by
      rw [hA_eq, show (-τ) • (Q * Matrix.diagonal d * Qᵀ) =
          Q * ((-τ) • Matrix.diagonal d) * Qᵀ by rw [Matrix.mul_smul, Matrix.smul_mul],
        exp_conj_orthogonal hQ, exp_neg_smul_diagonal]
    have hprod : A⁻¹ * NormedSpace.exp ((-τ) • A) =
        Q * Matrix.diagonal (fun i ↦ (d i)⁻¹ * Real.exp (-τ * d i)) * Qᵀ := by
      rw [hAinv, hAexp]
      calc (Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ) *
            (Q * Matrix.diagonal (fun i ↦ Real.exp (-τ * d i)) * Qᵀ)
          = Q * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Qᵀ * Q) *
              Matrix.diagonal (fun i ↦ Real.exp (-τ * d i))) * Qᵀ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQtQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    have hXF : X * Φ = !![0, 1, 0] := by
      ext i j; fin_cases i; fin_cases j <;> simp [X, Φ, Matrix.mul_apply, Fin.sum_univ_two]
    have hXQ : ((X * Φ) * Q) 0 0 = 0 ∧ ((X * Φ) * Q) 0 1 = s ∧ ((X * Φ) * Q) 0 2 = s := by
      rw [hXF]
      refine ⟨by simp [Q, Matrix.mul_apply, Fin.sum_univ_three],
        by simp [Q, Matrix.mul_apply, Fin.sum_univ_three],
        by simp [Q, Matrix.mul_apply, Fin.sum_univ_three]⟩
    let M := (X * Φ) * Q
    have hMquad : ∀ f : Fin 3 → ℝ,
        (M * Matrix.diagonal f * Mᵀ) 0 0 = ∑ j : Fin 3, M 0 j ^ 2 * f j := fun f ↦ by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, sq]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [cgAutocovFull_apply, ← neg_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc (X * Φ),
      hprod, show (X * Φ) * (Q * Matrix.diagonal (fun i ↦ (d i)⁻¹ * Real.exp (-τ * d i)) * Qᵀ) *
        (X * Φ)ᵀ = M * Matrix.diagonal (fun i ↦ (d i)⁻¹ * Real.exp (-τ * d i)) * Mᵀ by
        rw [Matrix.transpose_mul (X * Φ) Q]; simp only [M, Matrix.mul_assoc],
      hMquad, Fin.sum_univ_three]
    congr 1
    change M 0 0 = 0 ∧ M 0 1 = s ∧ M 0 2 = s at hXQ
    rw [hXQ.1, hXQ.2.1, hXQ.2.2, hd.1, hd.2.1, hd.2.2, zero_pow (by decide : 2 ≠ 0), zero_mul,
      zero_add, hsq]
    ring
  have hconv := (convexOn_autocovKernel hτ).2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 3))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsum : (1 / 2 : ℝ) * (1 / 3) + (1 / 2) * 1 = 2 / 3 := by norm_num
  have hineq : (2 / 3 : ℝ) * Real.exp (-τ * (3 / 2)) ≤
      (1 / 2 : ℝ) * ((1 / 3 : ℝ) * Real.exp (-τ * 3)) + (1 / 2 : ℝ) * (1 * Real.exp (-τ * 1)) := by
    simp only [smul_eq_mul] at hconv
    rw [hsum, show -τ / (2 / 3 : ℝ) = -τ * (3 / 2) by ring,
      show -τ / (1 / 3 : ℝ) = -τ * 3 by ring, show -τ / (1 : ℝ) = -τ * 1 by ring] at hconv
    exact hconv
  refine Matrix.le_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_)
  · exact (isHermitian_cgAutocovFull β hA (X * Φ) τ).sub
      (isHermitian_conj X (isHermitian_cgAutocovApp1 β hA hΦ τ))
  · rw [star_trivial]
    have hdiff : 0 ≤ (cgAutocovFull β A (X * Φ) τ - X * cgAutocovApp1 β A Φ τ * Xᵀ) 0 0 := by
      rw [Matrix.sub_apply, hfull_entry, hmid_entry]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hβ.le))
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    simpa [mul_comm, mul_assoc] using mul_nonneg hdiff (mul_self_nonneg (v 0))

/-! ### 3. Explicit `N = 3, n = 2, d = 1` Spectral-Decay Counterexample to Corollary 5 -/

section Counterexample

/-- Orthogonal `3 × 3` matrix `(1 / 3) • !![2, -2, 1; 1, 2, 2; 2, 1, -2]` diagonalizing
`coarseningCounterexampleA`. -/
def coarseningCounterexampleQ : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • !![2, -2, 1; 1, 2, 2; 2, 1, -2]

/-- Definitional expansion of `coarseningCounterexampleQ`. -/
theorem coarseningCounterexampleQ_def :
    coarseningCounterexampleQ = (1 / 3 : ℝ) • !![2, -2, 1; 1, 2, 2; 2, 1, -2] := by rfl

/-- Explicit `3 × 3` symmetric positive definite drift matrix `Q * diag(1, 10, 30) * Qᵀ`
disproving Corollary 5 (`cor:coarsening`). -/
def coarseningCounterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  coarseningCounterexampleQ * Matrix.diagonal ![1, 10, 30] * coarseningCounterexampleQᵀ

/-- Definitional expansion of `coarseningCounterexampleA`. -/
theorem coarseningCounterexampleA_def : coarseningCounterexampleA =
    coarseningCounterexampleQ * Matrix.diagonal ![1, 10, 30] * coarseningCounterexampleQᵀ := by
  rfl

/-- Unit-row `1 × 2` secondary coarse-graining projection `!![1 / √5, -2 / √5]` orthogonal to the
slowest eigenvector of `coarseningCounterexampleA`. -/
def coarseningCounterexampleX : Matrix (Fin 1) (Fin 2) ℝ :=
  !![1 / Real.sqrt 5, -2 / Real.sqrt 5]

/-- Definitional expansion of `coarseningCounterexampleX`. -/
theorem coarseningCounterexampleX_def :
    coarseningCounterexampleX = !![1 / Real.sqrt 5, -2 / Real.sqrt 5] := by rfl

private lemma coarseningQ_mul_transpose :
    coarseningCounterexampleQ * coarseningCounterexampleQᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [coarseningCounterexampleQ_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Positive definiteness of `coarseningCounterexampleA`. -/
theorem posDef_coarseningCounterexampleA : coarseningCounterexampleA.PosDef := by
  rw [coarseningCounterexampleA_def]
  exact posDef_conj_of_mul_transpose_eq_one coarseningQ_mul_transpose
    (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num)

/-- Orthonormality of the rows of `coarseningCounterexampleX`. -/
theorem coarseningCounterexampleX_mul_transpose_self :
    coarseningCounterexampleX * coarseningCounterexampleXᵀ = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i; fin_cases j
  simp [coarseningCounterexampleX_def, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp; rw [h5]; norm_num

private lemma inv_B_phi_eq :
    (cgEffectiveDrift coarseningCounterexampleA coordProj23)⁻¹ =
      !![133 / 270, 5 / 27; 5 / 27, 23 / 135] := by
  rw [inv_cgEffectiveDrift posDef_coarseningCounterexampleA coordProj23_mul_transpose_self,
    coarseningCounterexampleA_def, inv_conj_orthogonal coarseningQ_mul_transpose,
    inv_diagonal_eq (fun i ↦ by fin_cases i <;> norm_num)]
  ext i j; rw [coordProj23_conj_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
    coarseningCounterexampleQ_def, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma coarseningY_eq :
    coarseningCounterexampleX * coordProj23 = !![1 / Real.sqrt 5, -2 / Real.sqrt 5, 0] := by
  ext i j; fin_cases i; fin_cases j <;>
    simp [coarseningCounterexampleX_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma yq_entries :
    let Y := coarseningCounterexampleX * coordProj23
    (Y * coarseningCounterexampleQ) 0 0 = 0 ∧
      (Y * coarseningCounterexampleQ) 0 1 = -2 / Real.sqrt 5 ∧
      (Y * coarseningCounterexampleQ) 0 2 = -1 / Real.sqrt 5 := by
  dsimp only; rw [coarseningY_eq]
  norm_num [coarseningCounterexampleQ_def, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨by ring, by ring, by ring⟩

private lemma full_coarsest_entry_le {β : ℝ} (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ) :
    cgAutocovFull β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23) τ 0 0 ≤
      β⁻¹ * (13 / 150) * Real.exp (-10 * τ) := by
  let Q := coarseningCounterexampleQ; let Y := coarseningCounterexampleX * coordProj23
  let d : Fin 3 → ℝ := ![1, 10, 30]
  have hd : d 0 = 1 ∧ d 1 = 10 ∧ d 2 = 30 := ⟨rfl, rfl, rfl⟩
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp coarseningQ_mul_transpose
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hAinv : coarseningCounterexampleA⁻¹ =
      Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ := by
    rw [coarseningCounterexampleA_def, inv_conj_orthogonal coarseningQ_mul_transpose]
    congr 2; exact inv_diagonal_eq (fun i ↦ by fin_cases i <;> norm_num [d])
  have hAexp : NormedSpace.exp ((-τ) • coarseningCounterexampleA) =
      Q * Matrix.diagonal (fun i ↦ Real.exp (-τ * d i)) * Qᵀ := by
    rw [coarseningCounterexampleA_def,
      show (-τ) • (Q * Matrix.diagonal d * Qᵀ) = Q * ((-τ) • Matrix.diagonal d) * Qᵀ by
        rw [Matrix.mul_smul, Matrix.smul_mul],
      exp_conj_orthogonal coarseningQ_mul_transpose, exp_neg_smul_diagonal]
  have hprod : coarseningCounterexampleA⁻¹ * NormedSpace.exp ((-τ) • coarseningCounterexampleA) =
      Q * Matrix.diagonal (fun i ↦ (d i)⁻¹ * Real.exp (-τ * d i)) * Qᵀ := by
    rw [hAinv, hAexp]
    calc (Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ) *
          (Q * Matrix.diagonal (fun i ↦ Real.exp (-τ * d i)) * Qᵀ)
        = Q * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Qᵀ * Q) *
            Matrix.diagonal (fun i ↦ Real.exp (-τ * d i))) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQtQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  let YQ := Y * Q
  have hquad : ∀ f : Fin 3 → ℝ, (Y * (Q * Matrix.diagonal f * Qᵀ) * Yᵀ) 0 0 =
      ∑ i : Fin 3, YQ 0 i ^ 2 * f i := fun f ↦ by
    rw [show Y * (Q * Matrix.diagonal f * Qᵀ) * Yᵀ = YQ * Matrix.diagonal f * YQᵀ by
      rw [Matrix.transpose_mul Y Q]; simp only [YQ, Matrix.mul_assoc]]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, sq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨hy0, hy1, hy2⟩ := yq_entries
  change YQ 0 0 = 0 at hy0; change YQ 0 1 = -2 / Real.sqrt 5 at hy1
  change YQ 0 2 = -1 / Real.sqrt 5 at hy2
  rw [cgAutocovFull_apply, ← neg_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc Y _ _,
    hprod, hquad, Fin.sum_univ_three, hy0, hy1, hy2, hd.1, hd.2.1, hd.2.2]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add]
  have hsq : (-(2 : ℝ) / Real.sqrt 5) ^ 2 = 4 / 5 ∧ (-(1 : ℝ) / Real.sqrt 5) ^ 2 = 1 / 5 := by
    constructor <;> [ (rw [div_pow, neg_sq, h5]; norm_num);
      (rw [div_pow, neg_sq, one_pow, h5]) ]
  rw [hsq.1, hsq.2]
  have hexp30 : Real.exp (-τ * 30) ≤ Real.exp (-10 * τ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp10 : Real.exp (-τ * 10) = Real.exp (-10 * τ) := by ring_nf
  rw [hexp10, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hβ.le)
  linarith [mul_le_mul_of_nonneg_left hexp30 (by norm_num : (0 : ℝ) ≤ 1 / 5 * 30⁻¹)]

private lemma app1_coarsest_entry_le {β : ℝ} (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ) :
    cgAutocovApp1 β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23) τ 0 0 ≤
      β⁻¹ * (13 / 150) * Real.exp (-10 * τ) := by
  let Q := coarseningCounterexampleQ; let Y := coarseningCounterexampleX * coordProj23
  let dInv : Fin 3 → ℝ := ![1, 1 / 10, 1 / 30]
  have hdInv : dInv 0 = 1 ∧ dInv 1 = 1 / 10 ∧ dInv 2 = 1 / 30 := ⟨rfl, rfl, rfl⟩
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hAinv : coarseningCounterexampleA⁻¹ = Q * Matrix.diagonal dInv * Qᵀ := by
    rw [coarseningCounterexampleA_def, inv_conj_orthogonal coarseningQ_mul_transpose,
      inv_diagonal_eq (fun i ↦ by fin_cases i <;> norm_num)]
    congr 3; ext i; fin_cases i <;> norm_num [dInv]
  let YQ := Y * Q
  have hBinv : (cgEffectiveDrift coarseningCounterexampleA Y)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (13 / 150 : ℝ)) := by
    rw [inv_cgEffectiveDrift posDef_coarseningCounterexampleA
        (mul_transpose_eq_one_comp coarseningCounterexampleX_mul_transpose_self
          coordProj23_mul_transpose_self), hAinv,
      show Y * (Q * Matrix.diagonal dInv * Qᵀ) * Yᵀ = YQ * Matrix.diagonal dInv * YQᵀ by
        rw [Matrix.transpose_mul Y Q]; simp only [YQ, Matrix.mul_assoc]]
    obtain ⟨hy0, hy1, hy2⟩ := yq_entries
    change YQ 0 0 = 0 at hy0; change YQ 0 1 = -2 / Real.sqrt 5 at hy1
    change YQ 0 2 = -1 / Real.sqrt 5 at hy2
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    rw [hy0, hy1, hy2, hdInv.1, hdInv.2.1, hdInv.2.2]
    field_simp; rw [h5]; norm_num
  have hB : cgEffectiveDrift coarseningCounterexampleA Y =
      Matrix.diagonal (fun _ : Fin 1 ↦ (150 / 13 : ℝ)) := by
    rw [← Matrix.nonsing_inv_nonsing_inv (cgEffectiveDrift coarseningCounterexampleA Y)
      ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_cgEffectiveDrift
        posDef_coarseningCounterexampleA (mul_transpose_eq_one_comp
          coarseningCounterexampleX_mul_transpose_self coordProj23_mul_transpose_self)).isUnit),
      hBinv, inv_diagonal_eq (fun _ ↦ by norm_num)]
    congr 1; ext _; norm_num
  rw [cgAutocovApp1_apply, ← neg_smul, Matrix.smul_apply, smul_eq_mul, hBinv, hB,
    exp_neg_smul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, mul_assoc]
  have hexp : Real.exp (-τ * (150 / 13)) ≤ Real.exp (-10 * τ) :=
    Real.exp_le_exp.mpr (by linarith)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num))
    (inv_nonneg.mpr hβ.le)

private lemma app1_intermediate_entry_ge {β : ℝ} (hβ : 0 < β) :
    ∃ c_low : ℝ, 0 < c_low ∧ ∀ τ ≥ (0 : ℝ), c_low * Real.exp (-(9 / 5) * τ) ≤
      (coarseningCounterexampleX *
        cgAutocovApp1 β coarseningCounterexampleA coordProj23 τ *
        coarseningCounterexampleXᵀ) 0 0 := by
  let A := coarseningCounterexampleA; let Φ := coordProj23; let X := coarseningCounterexampleX
  let BΦ := cgEffectiveDrift A Φ
  have hBΦ : BΦ.PosDef := posDef_cgEffectiveDrift posDef_coarseningCounterexampleA
    coordProj23_mul_transpose_self
  let U : Matrix (Fin 2) (Fin 2) ℝ := hBΦ.isHermitian.eigenvectorUnitary
  let μ := hBΦ.isHermitian.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [star_eq_conjTranspose, U] using
      Matrix.mem_unitaryGroup_iff'.mp hBΦ.isHermitian.eigenvectorUnitary.2
  have hUUt : U * Uᵀ = 1 := by
    simpa [star_eq_conjTranspose, U] using
      Matrix.mem_unitaryGroup_iff.mp hBΦ.isHermitian.eigenvectorUnitary.2
  let p : Fin 2 → ℝ := fun j ↦ (X * U) 0 j ^ 2
  have hquadX : ∀ d : Fin 2 → ℝ, (X * (U * Matrix.diagonal d * Uᵀ) * Xᵀ) 0 0 =
      ∑ j : Fin 2, p j * d j := fun d ↦ by
    let XU := X * U
    rw [show X * (U * Matrix.diagonal d * Uᵀ) * Xᵀ = XU * Matrix.diagonal d * XUᵀ by
      rw [Matrix.transpose_mul X U]; simp only [XU, Matrix.mul_assoc]]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, sq, p, XU]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hBΦinv_spec : BΦ⁻¹ = U * Matrix.diagonal (fun j ↦ (μ j)⁻¹) * Uᵀ := by
    rw [← cfc_inv_of_posDef hBΦ, cfc_eq_eigenvectorUnitary (fun x : ℝ ↦ x⁻¹) hBΦ.isHermitian]; rfl
  let u : Fin 2 → ℝ := ![2 / Real.sqrt 5, 1 / Real.sqrt 5]
  let q : Fin 2 → ℝ := fun j ↦ (Uᵀ *ᵥ u) j ^ 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hu_norm : u ⬝ᵥ u = 1 := by
    simp [u, dotProduct, Fin.sum_univ_two]; field_simp; rw [h5]; norm_num
  have hq_sum : ∑ j : Fin 2, q j = 1 := by
    calc ∑ j : Fin 2, q j = (Uᵀ *ᵥ u) ⬝ᵥ (Uᵀ *ᵥ u) := by
          simp [q, dotProduct, sq]
      _ = u ⬝ᵥ ((U * Uᵀ) *ᵥ u) := by
          conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = 1 := by rw [hUUt, Matrix.one_mulVec, hu_norm]
  have hq_quad : ∑ j : Fin 2, q j * (μ j)⁻¹ = u ⬝ᵥ (BΦ⁻¹ *ᵥ u) := by
    rw [hBΦinv_spec]
    calc ∑ j : Fin 2, q j * (μ j)⁻¹
        = (Uᵀ *ᵥ u) ⬝ᵥ (Matrix.diagonal (fun j ↦ (μ j)⁻¹) *ᵥ (Uᵀ *ᵥ u)) := by
          simp only [q, dotProduct, Matrix.mulVec_diagonal, sq]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = u ⬝ᵥ ((U * Matrix.diagonal (fun j ↦ (μ j)⁻¹) * Uᵀ) *ᵥ u) := by
          conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
  have huBu : u ⬝ᵥ (BΦ⁻¹ *ᵥ u) = 389 / 675 := by
    rw [inv_B_phi_eq]; simp [u, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    field_simp; rw [h5]; norm_num
  obtain ⟨j₀, hj₀_lt⟩ : ∃ j₀ : Fin 2, 5 / 9 < (μ j₀)⁻¹ := by
    by_contra hle; push Not at hle
    have hsum_le : ∑ j : Fin 2, q j * (μ j)⁻¹ ≤ 5 / 9 := by
      calc ∑ j : Fin 2, q j * (μ j)⁻¹ ≤ ∑ j : Fin 2, q j * (5 / 9) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (sq_nonneg _)
        _ = 5 / 9 := by rw [← Finset.sum_mul, hq_sum, one_mul]
    linarith [hq_quad, huBu]
  have hj₀_pos : 0 < μ j₀ := hBΦ.eigenvalues_pos j₀
  have hμ_lt : μ j₀ < 9 / 5 := by
    have h1 : 1 < (9 / 5 : ℝ) * (μ j₀)⁻¹ := by linarith
    have := mul_lt_mul_of_pos_right h1 hj₀_pos
    simpa [mul_assoc, inv_mul_cancel₀ hj₀_pos.ne'] using this
  have hp_pos : 0 < p j₀ := by
    refine lt_of_le_of_ne (sq_nonneg _) (fun hp0 ↦ ?_)
    have hXU0 : (X * U) 0 j₀ = 0 := sq_eq_zero_iff.mp hp0.symm
    let w : Fin 2 → ℝ := fun i ↦ U i j₀
    let x₀ : Fin 2 → ℝ := fun j ↦ X 0 j
    have hx₀w : x₀ ⬝ᵥ w = 0 := by
      simpa [x₀, w, dotProduct, Matrix.mul_apply] using hXU0
    have hw0 : w 0 = 2 * w 1 := by
      simp only [x₀, X, coarseningCounterexampleX_def, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.of_apply] at hx₀w
      have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have hm := congrArg (· * Real.sqrt 5) hx₀w; field_simp at hm; linarith
    let c : ℝ := w 1 * Real.sqrt 5
    have hwu : w = c • u := by
      ext i; fin_cases i
      · simp [w, c, u, hw0]; field_simp
      · simp [w, c, u]
    have hww : w ⬝ᵥ w = 1 := by
      have h1 := congrFun (congrFun hUtU j₀) j₀
      simpa [w, dotProduct, Matrix.mul_apply, Matrix.one_apply_eq] using h1
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_smul] at hwu; rw [hwu, dotProduct_zero] at hww; norm_num at hww
    have hBw : BΦ⁻¹ *ᵥ w = (μ j₀)⁻¹ • w := by
      have hmul : BΦ⁻¹ * U = U * Matrix.diagonal (fun j ↦ (μ j)⁻¹) := by
        rw [hBΦinv_spec, Matrix.mul_assoc, hUtU, Matrix.mul_one]
      have hvec := congrArg (· *ᵥ Pi.single j₀ (1 : ℝ)) hmul
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one]
        at hvec
      have hw_col : U *ᵥ Pi.single j₀ (1 : ℝ) = w := by ext i; simp [w, Matrix.mulVec_single]
      have hpi : U *ᵥ Pi.single j₀ ((μ j₀)⁻¹ : ℝ) = (μ j₀)⁻¹ • w := by
        rw [show Pi.single j₀ ((μ j₀)⁻¹ : ℝ) = (μ j₀)⁻¹ • Pi.single j₀ 1 by
          ext j; by_cases hj : j = j₀ <;> simp [hj], Matrix.mulVec_smul, hw_col]
      rwa [hw_col, hpi] at hvec
    have hBu : BΦ⁻¹ *ᵥ u = (μ j₀)⁻¹ • u := by
      have h1 : c • (BΦ⁻¹ *ᵥ u) = c • ((μ j₀)⁻¹ • u) := by
        rw [← Matrix.mulVec_smul, ← hwu, hBw, hwu, smul_comm]
      exact smul_right_injective _ hc_ne h1
    have hx₀u : x₀ ⬝ᵥ u = 0 := by
      simp [x₀, X, coarseningCounterexampleX_def, u, dotProduct, Fin.sum_univ_two]; ring
    have h0 : x₀ ⬝ᵥ (BΦ⁻¹ *ᵥ u) = 0 := by rw [hBu, dotProduct_smul, hx₀u, smul_zero]
    have hval : x₀ ⬝ᵥ (BΦ⁻¹ *ᵥ u) = 4 / 225 := by
      rw [inv_B_phi_eq]; simp [x₀, X, coarseningCounterexampleX_def, u, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two]; field_simp; rw [h5]; norm_num
    linarith
  refine ⟨β⁻¹ * (p j₀ * (μ j₀)⁻¹), by positivity, fun τ hτ ↦ ?_⟩
  have hBexp : BΦ⁻¹ * NormedSpace.exp ((-τ) • BΦ) =
      U * Matrix.diagonal (fun j ↦ (μ j)⁻¹ * Real.exp (-τ * μ j)) * Uᵀ := by
    have hexp : NormedSpace.exp ((-τ) • BΦ) =
        U * Matrix.diagonal (fun j ↦ Real.exp (-τ * μ j)) * Uᵀ := by
      rw [← cfc_exp_neg_smul hBΦ.isHermitian τ,
        cfc_eq_eigenvectorUnitary (fun x : ℝ ↦ Real.exp (-τ * x)) hBΦ.isHermitian]; rfl
    rw [hBΦinv_spec, hexp]
    calc (U * Matrix.diagonal (fun j ↦ (μ j)⁻¹) * Uᵀ) *
          (U * Matrix.diagonal (fun j ↦ Real.exp (-τ * μ j)) * Uᵀ)
        = U * (Matrix.diagonal (fun j ↦ (μ j)⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun j ↦ Real.exp (-τ * μ j))) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  rw [cgAutocovApp1_apply, ← neg_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, hBexp, hquadX, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hβ.le)
  have hsingle : p j₀ * ((μ j₀)⁻¹ * Real.exp (-τ * μ j₀)) ≤
      ∑ j : Fin 2, p j * ((μ j)⁻¹ * Real.exp (-τ * μ j)) :=
    Finset.single_le_sum (f := fun j ↦ p j * ((μ j)⁻¹ * Real.exp (-τ * μ j)))
      (fun j _ ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr (hBΦ.eigenvalues_pos j).le)
        (Real.exp_pos _).le)) (Finset.mem_univ j₀)
  have hexp_ge : Real.exp (-(9 / 5) * τ) ≤ Real.exp (-τ * μ j₀) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc (p j₀ * (μ j₀)⁻¹) * Real.exp (-(9 / 5) * τ) =
        p j₀ * ((μ j₀)⁻¹ * Real.exp (-(9 / 5) * τ)) := by ring
    _ ≤ p j₀ * ((μ j₀)⁻¹ * Real.exp (-τ * μ j₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hj₀_pos.le))
          hp_pos.le
    _ ≤ _ := hsingle

private lemma frobenius_norm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ = |M 0 0| := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.rpow_two,
    Real.norm_eq_abs]
  exact Real.sqrt_sq (abs_nonneg _)

private lemma exists_tau_counterexample {β : ℝ} (hβ : 0 < β) :
    let A := coarseningCounterexampleA; let Φ := coordProj23; let X := coarseningCounterexampleX
    let Y := X * Φ
    ∃ τ > 0, 2 * (cgAutocovFull β A Y τ 0 0 + cgAutocovApp1 β A Y τ 0 0) <
      (X * cgAutocovApp1 β A Φ τ * Xᵀ) 0 0 := by
  obtain ⟨c_low, hc_pos, hlow⟩ := app1_intermediate_entry_ge hβ
  have htend : Tendsto (fun τ : ℝ ↦ Real.exp (-(41 / 5) * τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hev := ((htend.const_mul (4 * (β⁻¹ * (13 / 150)))).eventually
    (gt_mem_nhds (by simpa [mul_zero] using hc_pos))).and (eventually_gt_atTop (0 : ℝ))
  obtain ⟨τ, hlt, hτ⟩ := hev.exists
  refine ⟨τ, hτ, ?_⟩
  have h1 := full_coarsest_entry_le hβ hτ.le
  have h2 := app1_coarsest_entry_le hβ hτ.le
  have h3 := hlow τ hτ.le
  have hexp : Real.exp (-10 * τ) = Real.exp (-(41 / 5) * τ) * Real.exp (-(9 / 5) * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcomb : 4 * (β⁻¹ * (13 / 150)) * Real.exp (-10 * τ) < c_low * Real.exp (-(9 / 5) * τ) := by
    rw [hexp, ← mul_assoc]; exact mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
  linarith

/-- Disproof of the intermediate-to-full Loewner inequality `X * R₁(Φ, τ) * Xᵀ ≤ R(X * Φ, τ)`. -/
theorem not_cor_coarsening_intermediate_le_full {β : ℝ} (hβ : 0 < β) :
    ∃ τ > 0, ¬ (coarseningCounterexampleX *
        cgAutocovApp1 β coarseningCounterexampleA coordProj23 τ * coarseningCounterexampleXᵀ ≤
      cgAutocovFull β coarseningCounterexampleA
        (coarseningCounterexampleX * coordProj23) τ) := by
  obtain ⟨τ, hτ, hstrict⟩ := exists_tau_counterexample hβ
  have hpsd_f := posSemidef_cgAutocovFull hβ.le posDef_coarseningCounterexampleA
    (coarseningCounterexampleX * coordProj23) τ
  have hpsd_c := posSemidef_cgAutocovApp1 hβ.le posDef_coarseningCounterexampleA
    (mul_transpose_eq_one_comp coarseningCounterexampleX_mul_transpose_self
      coordProj23_mul_transpose_self) τ
  have hf0 : 0 ≤ cgAutocovFull β coarseningCounterexampleA
      (coarseningCounterexampleX * coordProj23) τ 0 0 := by
    simpa [dotProduct, Matrix.mulVec] using hpsd_f.dotProduct_mulVec_nonneg (fun _ ↦ 1)
  have hc0 : 0 ≤ cgAutocovApp1 β coarseningCounterexampleA
      (coarseningCounterexampleX * coordProj23) τ 0 0 := by
    simpa [dotProduct, Matrix.mulVec] using hpsd_c.dotProduct_mulVec_nonneg (fun _ ↦ 1)
  refine ⟨τ, hτ, fun hle ↦ ?_⟩
  have h0 := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (fun _ ↦ 1)
  simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.sub_apply, star_trivial, one_mul, mul_one] at h0
  linarith

/-- Disproof of Corollary 5 inequality `\eqref{Upper_bound_Coarest}` (`(594)`) in equilibrium
autocovariance form. -/
theorem not_cor_coarsening_upper_bound_coarest {β : ℝ} (hβ : 0 < β) :
    ∃ τ > 0, ¬ (‖cgAutocovFull β coarseningCounterexampleA
          (coarseningCounterexampleX * coordProj23) τ -
        coarseningCounterexampleX * cgAutocovApp1 β coarseningCounterexampleA coordProj23 τ *
          coarseningCounterexampleXᵀ‖ ≤
      ‖cgAutocovFull β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23) τ -
        cgAutocovApp1 β coarseningCounterexampleA
          (coarseningCounterexampleX * coordProj23) τ‖) := by
  obtain ⟨τ, hτ, hstrict⟩ := exists_tau_counterexample hβ
  have hf0 : 0 ≤ cgAutocovFull β coarseningCounterexampleA
      (coarseningCounterexampleX * coordProj23) τ 0 0 := by
    simpa [dotProduct, Matrix.mulVec] using (posSemidef_cgAutocovFull hβ.le
      posDef_coarseningCounterexampleA (coarseningCounterexampleX * coordProj23)
      τ).dotProduct_mulVec_nonneg (fun _ ↦ 1)
  have hc0 : 0 ≤ cgAutocovApp1 β coarseningCounterexampleA
      (coarseningCounterexampleX * coordProj23) τ 0 0 := by
    simpa [dotProduct, Matrix.mulVec] using (posSemidef_cgAutocovApp1 hβ.le
      posDef_coarseningCounterexampleA (mul_transpose_eq_one_comp
        coarseningCounterexampleX_mul_transpose_self coordProj23_mul_transpose_self)
      τ).dotProduct_mulVec_nonneg (fun _ ↦ 1)
  refine ⟨τ, hτ, fun hle ↦ ?_⟩
  rw [frobenius_norm_fin1, frobenius_norm_fin1, Matrix.sub_apply, Matrix.sub_apply] at hle
  have hab : |cgAutocovFull β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23)
      τ 0 0 - cgAutocovApp1 β coarseningCounterexampleA
      (coarseningCounterexampleX * coordProj23) τ 0 0| ≤
      cgAutocovFull β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23) τ 0 0 +
      cgAutocovApp1 β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23) τ 0 0 :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hf0, abs_of_nonneg hc0])
  linarith [neg_le_abs (cgAutocovFull β coarseningCounterexampleA
    (coarseningCounterexampleX * coordProj23) τ 0 0 -
    (coarseningCounterexampleX * cgAutocovApp1 β coarseningCounterexampleA coordProj23 τ *
      coarseningCounterexampleXᵀ) 0 0)]

/-- Disproof of Corollary 5 inequality `\eqref{Coarest_vs_intermediate}` (`(596)`) in equilibrium
autocovariance form. -/
theorem not_cor_coarsening_coarest_vs_intermediate {β : ℝ} (hβ : 0 < β) :
    ∃ τ > 0, ¬ (‖coarseningCounterexampleX *
          cgAutocovApp1 β coarseningCounterexampleA coordProj23 τ * coarseningCounterexampleXᵀ -
        cgAutocovApp1 β coarseningCounterexampleA
          (coarseningCounterexampleX * coordProj23) τ‖ ≤
      ‖cgAutocovFull β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23) τ -
        cgAutocovApp1 β coarseningCounterexampleA
          (coarseningCounterexampleX * coordProj23) τ‖) := by
  obtain ⟨τ, hτ, hstrict⟩ := exists_tau_counterexample hβ
  have hf0 : 0 ≤ cgAutocovFull β coarseningCounterexampleA
      (coarseningCounterexampleX * coordProj23) τ 0 0 := by
    simpa [dotProduct, Matrix.mulVec] using (posSemidef_cgAutocovFull hβ.le
      posDef_coarseningCounterexampleA (coarseningCounterexampleX * coordProj23)
      τ).dotProduct_mulVec_nonneg (fun _ ↦ 1)
  have hc0 : 0 ≤ cgAutocovApp1 β coarseningCounterexampleA
      (coarseningCounterexampleX * coordProj23) τ 0 0 := by
    simpa [dotProduct, Matrix.mulVec] using (posSemidef_cgAutocovApp1 hβ.le
      posDef_coarseningCounterexampleA (mul_transpose_eq_one_comp
        coarseningCounterexampleX_mul_transpose_self coordProj23_mul_transpose_self)
      τ).dotProduct_mulVec_nonneg (fun _ ↦ 1)
  refine ⟨τ, hτ, fun hle ↦ ?_⟩
  rw [frobenius_norm_fin1, frobenius_norm_fin1, Matrix.sub_apply, Matrix.sub_apply] at hle
  have hab : |cgAutocovFull β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23)
      τ 0 0 - cgAutocovApp1 β coarseningCounterexampleA
      (coarseningCounterexampleX * coordProj23) τ 0 0| ≤
      cgAutocovFull β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23) τ 0 0 +
      cgAutocovApp1 β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23) τ 0 0 :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hf0, abs_of_nonneg hc0])
  linarith [le_abs_self ((coarseningCounterexampleX *
    cgAutocovApp1 β coarseningCounterexampleA coordProj23 τ * coarseningCounterexampleXᵀ) 0 0 -
    cgAutocovApp1 β coarseningCounterexampleA (coarseningCounterexampleX * coordProj23) τ 0 0)]

/-- Disproof of Corollary 5 inequality `\eqref{Upper_bound_Coarest}` (`(594)`) in stationary
`limUnder atTop` form. -/
theorem not_cor_coarsening_limUnder_upper_bound_coarest {β : ℝ} (hβ : 0 < β)
    (M₀ : Matrix (Fin 3) (Fin 3) ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (S₀' : Matrix (Fin 1) (Fin 1) ℝ) :
    let A := coarseningCounterexampleA; let Φ := coordProj23; let X := coarseningCounterexampleX
    ∃ τ > 0, ¬ (limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
        X * ouTwoTimeCov (-cgEffectiveDrift A Φ)
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) S₀ (t + τ) t * Xᵀ‖) ≤
      limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
            (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
          ouTwoTimeCov (-cgEffectiveDrift A (X * Φ))
            (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) S₀' (t + τ) t‖)) := by
  obtain ⟨τ, hτ, hnot⟩ := not_cor_coarsening_upper_bound_coarest hβ
  refine ⟨τ, hτ, fun hle ↦ hnot ?_⟩
  rwa [limUnder_progressive_norm_full_sub_intermediate hβ posDef_coarseningCounterexampleA
      coordProj23_mul_transpose_self coarseningCounterexampleX M₀ S₀ hτ.le,
    limUnder_progressive_norm_full_sub_coarsest hβ posDef_coarseningCounterexampleA
      coordProj23_mul_transpose_self coarseningCounterexampleX_mul_transpose_self M₀ S₀' hτ.le]
    at hle

/-- Disproof of Corollary 5 inequality `\eqref{Coarest_vs_intermediate}` (`(596)`) in stationary
`limUnder atTop` form. -/
theorem not_cor_coarsening_limUnder_coarest_vs_intermediate {β : ℝ} (hβ : 0 < β)
    (M₀ : Matrix (Fin 3) (Fin 3) ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (S₀' : Matrix (Fin 1) (Fin 1) ℝ) :
    let A := coarseningCounterexampleA; let Φ := coordProj23; let X := coarseningCounterexampleX
    ∃ τ > 0, ¬ (limUnder atTop (fun t : ℝ ↦ ‖X * ouTwoTimeCov (-cgEffectiveDrift A Φ)
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) S₀ (t + τ) t * Xᵀ -
        ouTwoTimeCov (-cgEffectiveDrift A (X * Φ))
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) S₀' (t + τ) t‖) ≤
      limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
            (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
          ouTwoTimeCov (-cgEffectiveDrift A (X * Φ))
            (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) S₀' (t + τ) t‖)) := by
  obtain ⟨τ, hτ, hnot⟩ := not_cor_coarsening_coarest_vs_intermediate hβ
  refine ⟨τ, hτ, fun hle ↦ hnot ?_⟩
  rwa [limUnder_progressive_norm_intermediate_sub_coarsest hβ posDef_coarseningCounterexampleA
      coordProj23_mul_transpose_self coarseningCounterexampleX_mul_transpose_self S₀ S₀' hτ.le,
    limUnder_progressive_norm_full_sub_coarsest hβ posDef_coarseningCounterexampleA
      coordProj23_mul_transpose_self coarseningCounterexampleX_mul_transpose_self M₀ S₀' hτ.le]
    at hle

/-- `!![2 / √5, 1 / √5]` is an orthonormal-row orthogonal complement to
`coarseningCounterexampleX`. -/
theorem isOrthogonalComplementRows_coarseningCounterexampleX :
    IsOrthogonalComplementRows coarseningCounterexampleX
      !![2 / Real.sqrt 5, 1 / Real.sqrt 5] := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine isOrthogonalComplementRows_iff.mpr
    ⟨coarseningCounterexampleX_mul_transpose_self, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    norm_num; ring_nf; rw [inv_pow, h5]; norm_num
  · ext i j; fin_cases i; fin_cases j
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      coarseningCounterexampleX_def]
    norm_num; ring
  · ext i j
    simp_rw [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      coarseningCounterexampleX_def]
    fin_cases i <;> fin_cases j <;> norm_num <;> ring_nf <;> rw [inv_pow, h5] <;> norm_num

/-- `!![0, 0, 1; 2 / √5, 1 / √5, 0]` is an orthonormal-row orthogonal complement to
`coarseningCounterexampleX * coordProj23`. -/
theorem isOrthogonalComplementRows_coarseningCounterexampleY :
    IsOrthogonalComplementRows (coarseningCounterexampleX * coordProj23)
      !![0, 0, (1 : ℝ); 2 / Real.sqrt 5, 1 / Real.sqrt 5, 0] := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine isOrthogonalComplementRows_iff.mpr
    ⟨mul_transpose_eq_one_comp coarseningCounterexampleX_mul_transpose_self
      coordProj23_mul_transpose_self, ?_, ?_, ?_⟩
  · ext i j
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num; ring_nf; rw [inv_pow, h5]; norm_num
  · ext i j; rw [coarseningY_eq]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i; fin_cases j <;> norm_num; ring
  · ext i j; rw [coarseningY_eq]
    simp_rw [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num <;> ring_nf <;> rw [inv_pow, h5] <;> norm_num

/-- Standing-hypothesis non-vacuity witness for Corollary 5 (`cor:coarsening`): all Section 2
and Corollary 5 hypotheses hold jointly on `(β = 1, τ = 1, d = 1, n = 2, N = 3,
coarseningCounterexampleA, coordProj23, coarseningCounterexampleX)`. -/
theorem exists_cor_coarsening_standing_witness :
    ∃ (β τ : ℝ) (d n N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
      (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ) (X : Matrix (Fin d) (Fin n) ℝ)
      (Ξ : Matrix (Fin (n - d)) (Fin n) ℝ) (ΨY : Matrix (Fin (N - d)) (Fin N) ℝ),
      0 < β ∧ 0 < τ ∧ 0 < d ∧ d < n ∧ n < N ∧ A.PosDef ∧
        IsOrthogonalComplementRows Φ Ψ ∧ IsOrthogonalComplementRows X Ξ ∧
        IsOrthogonalComplementRows (X * Φ) ΨY :=
  ⟨1, 1, 1, 2, 3, coarseningCounterexampleA, coordProj23, !![0, 0, (1 : ℝ)],
    coarseningCounterexampleX, !![2 / Real.sqrt 5, 1 / Real.sqrt 5],
    !![0, 0, (1 : ℝ); 2 / Real.sqrt 5, 1 / Real.sqrt 5, 0],
    zero_lt_one, zero_lt_one, by decide, by decide, by decide,
    posDef_coarseningCounterexampleA, isOrthogonalComplementRows_coordProj23,
    isOrthogonalComplementRows_coarseningCounterexampleX,
    isOrthogonalComplementRows_coarseningCounterexampleY⟩

/-- Literal disproof of Corollary 5 (`cor:coarsening`, `\eqref{Upper_bound_Coarest}`, lines
580–597) under all Section 2 and Corollary 5 hypotheses (with equilibrium initializations). -/
theorem not_cor_coarsening_upper_bound_coarest_universal :
    ¬ (∀ (d n N : ℕ), 0 < d → d < n → n < N → ∀ (β : ℝ), 0 < β →
      ∀ (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
        (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ) (X : Matrix (Fin d) (Fin n) ℝ)
        (Ξ : Matrix (Fin (n - d)) (Fin n) ℝ),
        A.PosDef → IsOrthogonalComplementRows Φ Ψ → IsOrthogonalComplementRows X Ξ →
        ∀ τ > (0 : ℝ),
          let M₀ := β⁻¹ • A⁻¹
          let S₀ := β⁻¹ • (cgEffectiveDrift A Φ)⁻¹
          let S₀' := β⁻¹ • (cgEffectiveDrift A (X * Φ))⁻¹
          limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
                (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin N) (Fin N) ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
              X * ouTwoTimeCov (-cgEffectiveDrift A Φ)
                (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)) S₀ (t + τ) t * Xᵀ‖) ≤
            limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
                  (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin N) (Fin N) ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
                ouTwoTimeCov (-cgEffectiveDrift A (X * Φ))
                  (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) S₀' (t + τ) t‖)) := by
  intro h
  obtain ⟨τ, hτ, hnot⟩ := not_cor_coarsening_limUnder_upper_bound_coarest (β := 1) zero_lt_one
    ((1 : ℝ)⁻¹ • coarseningCounterexampleA⁻¹)
    ((1 : ℝ)⁻¹ • (cgEffectiveDrift coarseningCounterexampleA coordProj23)⁻¹)
    ((1 : ℝ)⁻¹ • (cgEffectiveDrift coarseningCounterexampleA
      (coarseningCounterexampleX * coordProj23))⁻¹)
  exact hnot <| h 1 2 3 (by decide) (by decide) (by decide) 1 zero_lt_one
    coarseningCounterexampleA coordProj23 !![0, 0, (1 : ℝ)]
    coarseningCounterexampleX !![2 / Real.sqrt 5, 1 / Real.sqrt 5]
    posDef_coarseningCounterexampleA isOrthogonalComplementRows_coordProj23
    isOrthogonalComplementRows_coarseningCounterexampleX τ hτ

/-- Literal disproof of Corollary 5 (`cor:coarsening`, `\eqref{Coarest_vs_intermediate}`, lines
580–597) under all Section 2 and Corollary 5 hypotheses (with equilibrium initializations). -/
theorem not_cor_coarsening_coarest_vs_intermediate_universal :
    ¬ (∀ (d n N : ℕ), 0 < d → d < n → n < N → ∀ (β : ℝ), 0 < β →
      ∀ (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
        (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ) (X : Matrix (Fin d) (Fin n) ℝ)
        (Ξ : Matrix (Fin (n - d)) (Fin n) ℝ),
        A.PosDef → IsOrthogonalComplementRows Φ Ψ → IsOrthogonalComplementRows X Ξ →
        ∀ τ > (0 : ℝ),
          let M₀ := β⁻¹ • A⁻¹
          let S₀ := β⁻¹ • (cgEffectiveDrift A Φ)⁻¹
          let S₀' := β⁻¹ • (cgEffectiveDrift A (X * Φ))⁻¹
          limUnder atTop (fun t : ℝ ↦ ‖X * ouTwoTimeCov (-cgEffectiveDrift A Φ)
                (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)) S₀ (t + τ) t * Xᵀ -
              ouTwoTimeCov (-cgEffectiveDrift A (X * Φ))
                (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) S₀' (t + τ) t‖) ≤
            limUnder atTop (fun t : ℝ ↦ ‖(X * Φ) * ouTwoTimeCov (-A)
                  (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin N) (Fin N) ℝ)) M₀ (t + τ) t * (X * Φ)ᵀ -
                ouTwoTimeCov (-cgEffectiveDrift A (X * Φ))
                  (Real.sqrt (2 * β⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) S₀' (t + τ) t‖)) := by
  intro h
  obtain ⟨τ, hτ, hnot⟩ := not_cor_coarsening_limUnder_coarest_vs_intermediate (β := 1) zero_lt_one
    ((1 : ℝ)⁻¹ • coarseningCounterexampleA⁻¹)
    ((1 : ℝ)⁻¹ • (cgEffectiveDrift coarseningCounterexampleA coordProj23)⁻¹)
    ((1 : ℝ)⁻¹ • (cgEffectiveDrift coarseningCounterexampleA
      (coarseningCounterexampleX * coordProj23))⁻¹)
  exact hnot <| h 1 2 3 (by decide) (by decide) (by decide) 1 zero_lt_one
    coarseningCounterexampleA coordProj23 !![0, 0, (1 : ℝ)]
    coarseningCounterexampleX !![2 / Real.sqrt 5, 1 / Real.sqrt 5]
    posDef_coarseningCounterexampleA isOrthogonalComplementRows_coordProj23
    isOrthogonalComplementRows_coarseningCounterexampleX τ hτ

end Counterexample

end Papers.arxiv_2302_06535
