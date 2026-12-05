module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
   "Data-Driven Covariance Steering Control Design", arXiv:2303.17675 (v1),
   https://arxiv.org/abs/2303.17675v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.WillemsFundamentalLemma
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_17675.DirectCovarianceSteering
public import Papers.arxiv_2303_17675.IndirectMeanSteering
public import Papers.arxiv_2303_17675.ModelBasedCovarianceSteering
public import Papers.arxiv_2303_17675.ProblemFormulation

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Certainty Equivalence and Regularization (`arXiv:2303.17675v1`, Section V)

Formalization of Section V (: Subsection V-A  and
Subsection V-B) of Joshua Pilipovsky and Panagiotis Tsiotras, *Data-Driven Covariance Steering
Control Design* (`arXiv:2303.17675v1`), building on the model-based LMI reformulation in
`Papers.arxiv_2303_17675.ModelBasedCovarianceSteering`.

## Main declarations

- **Nullspace shift invariance & gain cosets**: `gainParamEq_iff_eq_pinv_add_proj`,
  `gainParamEq_iff_eq_pinv_add_proj_mul`, `gainParamEq_and_nullspaceProj_eq_zero_iff`,
  `directCovSdpFeasible_add_nullspaceProj`, `directCovSdpFeasible_add_nullspaceProj_with_Y`,
  `isDirectCovSdpOptimal_add_nullspaceProj_with_Y`.
- **Certainty-equivalence direct SDP & bi-level indirect SDP**: `CeDirectCovSdpFeasible`,
  `IsCeDirectCovSdpOptimal`, `ceDirectCovSdpOptVal`, `convex_ceDirectCovSdpFeasible`,
  `directCovSdpOptVal_le_ceDirectCovSdpOptVal`, `directCovSdpFeasible_proj_to_ce`,
  `directCovSdpOptVal_eq_ceDirectCovSdpOptVal`, `sysIdLtiSystem`, `BiLevelIndirectCovFeasible`,
  `BiLevelIndirectCovSchurFeasible`, `biLevelIndirectCovCost`, `IsBiLevelIndirectCovOptimal`,
  `biLevelIndirectCovOptVal`, `CeUnrelaxedFeasible`, `ceUnrelaxedOptVal`,
  `unrelaxedCeDirect_iff_modelCovUFeasible`, `unrelaxedCeDirect_iff_problem2bFeasible`,
  `ceUnrelaxedOptVal_eq_problem2bOptVal`, `biLevelIndirectCovOptVal_le_ceDirectCovSdpOptVal`,
  `counterexample_sectionVA_ceDirect_strictly_gt_biLevel`.
- **Frobenius-norm regularized direct SDP**: `regDirectCovSdpCost`, `IsRegDirectCovSdpOptimal`,
  `regDirectCovSdpOptVal`, `convexOn_regDirectCovSdpCost_feasible`, `regDirectCovSdpOptVal_zero`,
  `regDirectCovSdpOptVal_mono`, `directCovSdpOptVal_le_regDirectCovSdpOptVal`,
  `regDirectCovSdpOptVal_le_ceDirectCovSdpOptVal`, `regDirectCovSdpOptVal_eq_ceDirectCovSdpOptVal`,
  `isCeDirectCovSdpOptimal_of_isRegDirectCovSdpOptimal`,
  `isRegDirectCovSdpOptimal_iff_isCeDirectCovSdpOptimal`, `exists_regDirectCovSdpOptimal_witness`.

## Source correspondence

Formalized from `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`):
- Section V-A, eq. (24)–(25d): nullspace coset parameterization, CE direct
  SDP, bi-level indirect SDP, unrelaxed equivalence, and relaxed gap counterexample.
- Section V-B, eq. (26a)–(26d): Frobenius-norm regularized direct covariance steering SDP.

## Formalization Notes

- Section V-A, lines 427–450 of `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`): adding
  $\Pi_{W_0} S_k = 0$ to the relaxed direct SDP matches the bi-level indirect SDP on tight Schur
  solutions ($Y_k = S_k \Sigma_k^{-1} S_k^\top$), whereas under slack
  $Y_k \succeq S_k \Sigma_k^{-1} S_k^\top$, $X_{1,T} Y_k X_{1,T}^\top = \Sigma_{k+1}$ can strictly
  increase the minimum cost. Witnessed in `counterexample_sectionVA_ceDirect_strictly_gt_biLevel`.
-/

@[expose] public section

namespace Papers.arxiv_2303_17675

open scoped Matrix

/-! ### Section 1: Nullspace Shift Invariance and Gain Coset Structure -/

section NullspaceAndGainCosets

private lemma posDef_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef) : IsUnit Sigmak.det :=
  (Matrix.isUnit_iff_isUnit_det Sigmak).mp hSigma.isUnit

private lemma posDef_transpose_eq {n : Type*} {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef) :
    Sigmakᵀ = Sigmak := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSigma.isHermitian.eq

private lemma posDef_mul_inv_cancel_right {m n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) : B * A * A⁻¹ = B :=
  Matrix.mul_nonsing_inv_cancel_right A B (posDef_isUnit_det hA)

private lemma posDef_inv_mul_cancel_right {m n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) : B * A⁻¹ * A = B :=
  Matrix.nonsing_inv_mul_cancel_right A B (posDef_isUnit_det hA)

private lemma hankel_quad_congr {p T n : Type*} [Fintype T] [Fintype n]
    (H : Matrix p T ℝ) (D : Matrix n n ℝ) {M₁ M₂ : Matrix T n ℝ} (h : H * M₁ = H * M₂) :
    H * (M₁ * D * M₁ᵀ) * Hᵀ = H * (M₂ * D * M₂ᵀ) * Hᵀ := by
  have hQ : ∀ M : Matrix T n ℝ, H * (M * D * Mᵀ) * Hᵀ = (H * M) * D * (H * M)ᵀ := fun M => by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hQ M₁, hQ M₂, h]

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Annihilation of the input Hankel window by the data nullspace projector:
$U_{0,T} \Pi_{W_0} = 0$. -/
@[simp] theorem hankelWindowNat_ctrl_mul_dataNullspaceProj (u : ℕ → m → ℝ) (x : ℕ → n → ℝ)
    (T : ℕ) : Dynamics.hankelWindowNat u 0 T * dataNullspaceProj u x T = 0 := by
  have h := stackedDataMatrix_mul_dataNullspaceProj u x T
  rw [stackedDataMatrix_def, Matrix.fromRows_mul, ← Matrix.fromRows_zero,
    Matrix.fromRows_ext_iff] at h; exact h.1

/-- Annihilation of the state Hankel window by the data nullspace projector:
$X_{0,T} \Pi_{W_0} = 0$. -/
@[simp] theorem hankelWindowNat_state_mul_dataNullspaceProj (u : ℕ → m → ℝ) (x : ℕ → n → ℝ)
    (T : ℕ) : Dynamics.hankelWindowNat x 0 T * dataNullspaceProj u x T = 0 := by
  have h := stackedDataMatrix_mul_dataNullspaceProj u x T
  rw [stackedDataMatrix_def, Matrix.fromRows_mul, ← Matrix.fromRows_zero,
    Matrix.fromRows_ext_iff] at h; exact h.2

/-- Annihilation of the transposed data matrix by the symmetric nullspace projector:
$\Pi_{W_0} W_0^\top = 0$. -/
@[simp] theorem dataNullspaceProj_mul_transpose (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    dataNullspaceProj u x T * (stackedDataMatrix u x T)ᵀ = 0 := by
  have hsymm : (dataNullspaceProj u x T)ᵀ = dataNullspaceProj u x T := by
    have h := dataNullspaceProj_isHermitian u x T
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have ht := congrArg Matrix.transpose (stackedDataMatrix_mul_dataNullspaceProj u x T)
  rw [Matrix.transpose_mul, hsymm, Matrix.transpose_zero] at ht; exact ht

/-- Fixed-point characterization of the nullspace projector: $\Pi_{W_0} G_{\mathrm{hom}} =
G_{\mathrm{hom}}$ if and only if $W_0 G_{\mathrm{hom}} = 0$. -/
theorem dataNullspaceProj_mul_eq_self_iff {p : Type*} (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (Ghom : Matrix (Fin T) p ℝ) :
    dataNullspaceProj u x T * Ghom = Ghom ↔ stackedDataMatrix u x T * Ghom = 0 :=
  ⟨fun h => by
    rw [← h, ← Matrix.mul_assoc, stackedDataMatrix_mul_dataNullspaceProj, Matrix.zero_mul],
   fun h => by rw [dataNullspaceProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h,
     Matrix.mul_zero, sub_zero]⟩

/-- Kernel characterization of $\Pi_{W_0} M = 0$: $\Pi_{W_0} M = 0$ if and only if
$M = W_0^\dagger (W_0 M)$. -/
theorem dataNullspaceProj_mul_eq_zero_iff {p : Type*} (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (M : Matrix (Fin T) p ℝ) : dataNullspaceProj u x T * M = 0 ↔
      M = (stackedDataMatrix u x T).pinv * (stackedDataMatrix u x T * M) := by
  rw [dataNullspaceProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_eq_zero]

/-- Invariance of the nullspace orthogonality condition under right multiplication by a positive
definite covariance matrix: for $\Sigma_k \succ 0$ and $S_k = G_k \Sigma_k$,
$\Pi_{W_0} S_k = 0 \iff \Pi_{W_0} G_k = 0$. -/
theorem dataNullspaceProj_mul_eq_zero_iff_of_posDef (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef) (Gk : Matrix (Fin T) n ℝ) :
    dataNullspaceProj u x T * (Gk * Sigmak) = 0 ↔ dataNullspaceProj u x T * Gk = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]⟩
  rw [← posDef_mul_inv_cancel_right Gk hSigma, ← Matrix.mul_assoc, h, Matrix.zero_mul]

section
variable {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} [DecidableEq n]
  (hCtrl : Matrix.IsControllable sys.A sys.B) (hx : IsLtiTrajectoryData sys u x T)
  (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
  (Kk : Matrix m n ℝ) (Gk : Matrix (Fin T) n ℝ)

include hCtrl hx hPE in
/-- Coset parametrization of data-driven feedback gains: under controllability and persistence of
excitation of order $\dim(x) + 1$, `GainParamEq u x T Kk Gk` holds if and only if
$G_k = W_0^\dagger \begin{bmatrix} K_k \\ I_n \end{bmatrix} + G_{\mathrm{hom}}$ for some
$G_{\mathrm{hom}}$ in the range of $\Pi_{W_0}$ (equivalently, $\ker(W_0)$). -/
theorem gainParamEq_iff_eq_pinv_add_proj :
    GainParamEq u x T Kk Gk ↔ ∃ Ghom : Matrix (Fin T) n ℝ,
      Gk = (stackedDataMatrix u x T).pinv * Matrix.fromRows Kk (1 : Matrix n n ℝ) + Ghom ∧
      dataNullspaceProj u x T * Ghom = Ghom := by
  classical
  set W₀ := stackedDataMatrix u x T
  rw [gainParamEq_iff, ← stackedDataMatrix_def]
  refine ⟨fun hQ => ⟨dataNullspaceProj u x T * Gk, ?_, ?_⟩, ?_⟩
  · rw [dataNullspaceProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← hQ]; abel
  · rw [← Matrix.mul_assoc, dataNullspaceProj_idempotent]
  · rintro ⟨Ghom, rfl, hGhom⟩
    have hRight : W₀ * W₀.pinv = 1 := Dynamics.fromRows_hankelWindow_mul_pinv hCtrl hx hPE
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hRight, Matrix.one_mul,
      (dataNullspaceProj_mul_eq_self_iff u x T Ghom).mp hGhom, add_zero]

include hCtrl hx hPE in
/-- Explicit projector-range form of the feedback gain coset parametrization: under controllability
and persistence of excitation, `GainParamEq u x T Kk Gk` holds if and only if
$G_k = W_0^\dagger \begin{bmatrix} K_k \\ I_n \end{bmatrix} + \Pi_{W_0} Z$ for some
$Z \in \mathbb{R}^{T \times n}$. -/
theorem gainParamEq_iff_eq_pinv_add_proj_mul :
    GainParamEq u x T Kk Gk ↔ ∃ Z : Matrix (Fin T) n ℝ,
      Gk = (stackedDataMatrix u x T).pinv * Matrix.fromRows Kk (1 : Matrix n n ℝ) +
        dataNullspaceProj u x T * Z := by
  rw [gainParamEq_iff_eq_pinv_add_proj hCtrl hx hPE Kk Gk]
  exact ⟨fun ⟨Ghom, hGk, hGhom⟩ => ⟨Ghom, hGhom.symm ▸ hGk⟩, fun ⟨Z, hGk⟩ =>
    ⟨dataNullspaceProj u x T * Z, hGk, by rw [← Matrix.mul_assoc, dataNullspaceProj_idempotent]⟩⟩

include hCtrl hx hPE in
/-- Uniqueness of the minimum-norm gain parameterization when $\Pi_{W_0} G_k = 0$: under
controllability and persistence of excitation, `GainParamEq u x T Kk Gk` and
$\Pi_{W_0} G_k = 0$ hold simultaneously if and only if
$G_k = W_0^\dagger \begin{bmatrix} K_k \\ I_n \end{bmatrix}$. -/
theorem gainParamEq_and_nullspaceProj_eq_zero_iff :
    (GainParamEq u x T Kk Gk ∧ dataNullspaceProj u x T * Gk = 0) ↔
      Gk = (stackedDataMatrix u x T).pinv * Matrix.fromRows Kk (1 : Matrix n n ℝ) := by
  refine ⟨fun ⟨hG, hNull⟩ => ?_, fun hGk => ?_⟩
  · rw [dataNullspaceProj_mul_eq_zero_iff] at hNull
    have hG' := (gainParamEq_iff u x T Kk Gk).mp hG
    rw [← stackedDataMatrix_def] at hG'; rw [hNull, hG']
  · refine ⟨(gainParamEq_iff_eq_pinv_add_proj_mul hCtrl hx hPE Kk Gk).mpr ⟨0, by simp [hGk]⟩, ?_⟩
    rw [hGk, dataNullspaceProj_mul_eq_zero_iff, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.pinv_mul_self_mul_pinv]

end

/-- Nullspace shift invariance of `DirectCovSdpFeasible`: shifting $S_k \mapsto S_k + \Pi_{W_0} Z_k$
preserves `DirectCovSdpFeasible` whenever the shifted Schur-complement inequality holds, leaving
the SDP objective `directCovSdpCost` unchanged. -/
theorem directCovSdpFeasible_add_nullspaceProj [DecidableEq n] {spec : CovarianceSteeringSpec n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} {Sigma : ℕ → Matrix n n ℝ}
    {S : ℕ → Matrix (Fin T) n ℝ} {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hFeas : DirectCovSdpFeasible spec x T Sigma S Y) (Z : ℕ → Matrix (Fin T) n ℝ)
    (hSchur : ∀ k < spec.horizon, (Y k - (S k + dataNullspaceProj u x T * Z k) * (Sigma k)⁻¹ *
      (S k + dataNullspaceProj u x T * Z k)ᵀ).PosSemidef) :
    DirectCovSdpFeasible spec x T Sigma (fun k => S k + dataNullspaceProj u x T * Z k) Y := by
  refine ⟨hFeas.1, hFeas.2.1, fun k hk => ?_⟩
  obtain ⟨⟨hPosk, _⟩, hDyn, hState⟩ := hFeas.2.2 k hk
  refine ⟨⟨hPosk, hSchur k hk⟩, hDyn, ?_⟩
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hankelWindowNat_state_mul_dataNullspaceProj,
    Matrix.zero_mul, add_zero, hState]

/-- Coupled nullspace shift invariance along LTI trajectory data: shifting $S_k \mapsto S_k +
\Pi_{W_0} Z_k$ and adjusting $Y_k$ to preserve the Schur slack $Y_k - S_k \Sigma_k^{-1} S_k^\top$
yields a feasible triple for `DirectCovSdpFeasible` with identical objective value. -/
theorem directCovSdpFeasible_add_nullspaceProj_with_Y [DecidableEq n] {sys : LtiSystem n m}
    {spec : CovarianceSteeringSpec n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : IsLtiTrajectoryData sys u x T) {Sigma : ℕ → Matrix n n ℝ}
    {S : ℕ → Matrix (Fin T) n ℝ} {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hFeas : DirectCovSdpFeasible spec x T Sigma S Y) (Z : ℕ → Matrix (Fin T) n ℝ) :
    let S' : ℕ → Matrix (Fin T) n ℝ := fun k => S k + dataNullspaceProj u x T * Z k
    let Y' : ℕ → Matrix (Fin T) (Fin T) ℝ := fun k =>
      Y k - S k * (Sigma k)⁻¹ * (S k)ᵀ + S' k * (Sigma k)⁻¹ * (S' k)ᵀ
    DirectCovSdpFeasible spec x T Sigma S' Y' ∧
      directCovSdpCost spec u T Sigma Y' = directCovSdpCost spec u T Sigma Y := by
  intro S' Y'
  have hX1 : ∀ k, Dynamics.hankelWindowNat x 1 T * S' k =
      Dynamics.hankelWindowNat x 1 T * S k := fun k => by
    dsimp only [S']; rw [Matrix.mul_add, ← Matrix.mul_assoc,
      hankelWindowNat_succ_mul_dataNullspaceProj hx, Matrix.zero_mul, add_zero]
  have hU0 : ∀ k, Dynamics.hankelWindowNat u 0 T * S' k =
      Dynamics.hankelWindowNat u 0 T * S k := fun k => by
    dsimp only [S']; rw [Matrix.mul_add, ← Matrix.mul_assoc,
      hankelWindowNat_ctrl_mul_dataNullspaceProj, Matrix.zero_mul, add_zero]
  refine ⟨⟨hFeas.1, hFeas.2.1, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨⟨hPosk, hSchur⟩, hDyn, hState⟩ := hFeas.2.2 k hk
    refine ⟨⟨hPosk, by dsimp only [Y']; rwa [add_sub_cancel_right]⟩, ?_, ?_⟩
    · dsimp only [Y']; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        hankel_quad_congr (Dynamics.hankelWindowNat x 1 T) (Sigma k)⁻¹ (hX1 k),
        sub_add_cancel, hDyn]
    · dsimp only [S']; rw [Matrix.mul_add, ← Matrix.mul_assoc,
        hankelWindowNat_state_mul_dataNullspaceProj, Matrix.zero_mul, add_zero, hState]
  · rw [directCovSdpCost_def, directCovSdpCost_def]
    refine Finset.sum_congr rfl fun k _ => ?_; congr 1; dsimp only [Y']
    have hT : (S' k)ᵀ * (Dynamics.hankelWindowNat u 0 T)ᵀ =
        (S k)ᵀ * (Dynamics.hankelWindowNat u 0 T)ᵀ := by
      simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose (hU0 k)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hT, ← Matrix.mul_assoc (Dynamics.hankelWindowNat u 0 T) (S' k), hU0 k]
    simp only [Matrix.mul_assoc, sub_add_cancel]

/-- Nullspace coset optimality invariance along LTI trajectory data: shifting
$S_k \mapsto S_k + \Pi_{W_0} Z_k$ and adjusting $Y_k$ to preserve the Schur slack
$Y_k - S_k \Sigma_k^{-1} S_k^\top$ preserves `IsDirectCovSdpOptimal` and leaves the recovered
feedback gains $K_k = U_{0,T} S_k \Sigma_k^{-1}$ invariant. -/
theorem isDirectCovSdpOptimal_add_nullspaceProj_with_Y [DecidableEq n] {sys : LtiSystem n m}
    {spec : CovarianceSteeringSpec n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : IsLtiTrajectoryData sys u x T) {Sigma : ℕ → Matrix n n ℝ}
    {S : ℕ → Matrix (Fin T) n ℝ} {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hOpt : IsDirectCovSdpOptimal spec u x T Sigma S Y) (Z : ℕ → Matrix (Fin T) n ℝ) :
    let S' : ℕ → Matrix (Fin T) n ℝ := fun k => S k + dataNullspaceProj u x T * Z k
    let Y' : ℕ → Matrix (Fin T) (Fin T) ℝ := fun k =>
      Y k - S k * (Sigma k)⁻¹ * (S k)ᵀ + S' k * (Sigma k)⁻¹ * (S' k)ᵀ
    IsDirectCovSdpOptimal spec u x T Sigma S' Y' ∧
      ∀ k < spec.horizon,
        Dynamics.hankelWindowNat u 0 T * S' k * (Sigma k)⁻¹ =
          Dynamics.hankelWindowNat u 0 T * S k * (Sigma k)⁻¹ := by
  intro S' Y'
  obtain ⟨hFeas', hCost'⟩ := directCovSdpFeasible_add_nullspaceProj_with_Y hx hOpt.1 Z
  refine ⟨⟨hFeas', fun Sigma'' S'' Y'' hFeas'' => ?_⟩, fun k _ => ?_⟩
  · rw [hCost']
    exact hOpt.2 Sigma'' S'' Y'' hFeas''
  · dsimp only [S']
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hankelWindowNat_ctrl_mul_dataNullspaceProj,
      Matrix.zero_mul, add_zero]

end NullspaceAndGainCosets

/-! ### Section 2: Certainty-Equivalence Direct SDP and Bi-Level Indirect Program -/

section CertaintyEquivalenceAndBiLevel

variable {n m : Type*} [Fintype n] [Fintype m]

section
variable (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
  (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ)

/-- Feasibility predicate for the certainty-equivalence (CE) direct data-driven covariance
steering SDP: `DirectCovSdpFeasible` augmented with $\Pi_{W_0} S_k = 0$ for all $0 \le k < N$. -/
noncomputable def CeDirectCovSdpFeasible [DecidableEq n] : Prop :=
  DirectCovSdpFeasible spec x T Sigma S Y ∧
    ∀ k < spec.horizon, dataNullspaceProj u x T * S k = 0
/-- Definitional unfolding of `CeDirectCovSdpFeasible`. -/
lemma ceDirectCovSdpFeasible_def [DecidableEq n] :
    CeDirectCovSdpFeasible spec u x T Sigma S Y = (DirectCovSdpFeasible spec x T Sigma S Y ∧
      ∀ k < spec.horizon, dataNullspaceProj u x T * S k = 0) := rfl
/-- Characterization of `CeDirectCovSdpFeasible`. -/
@[grind =] lemma ceDirectCovSdpFeasible_iff [DecidableEq n] :
    CeDirectCovSdpFeasible spec u x T Sigma S Y ↔ DirectCovSdpFeasible spec x T Sigma S Y ∧
      ∀ k < spec.horizon, dataNullspaceProj u x T * S k = 0 := Iff.rfl

/-- Optimality predicate for the certainty-equivalence (CE) direct data-driven covariance steering
SDP. -/
noncomputable def IsCeDirectCovSdpOptimal [DecidableEq n] : Prop :=
  CeDirectCovSdpFeasible spec u x T Sigma S Y ∧
    ∀ Sigma' S' Y', CeDirectCovSdpFeasible spec u x T Sigma' S' Y' →
      directCovSdpCost spec u T Sigma Y ≤ directCovSdpCost spec u T Sigma' Y'
/-- Definitional unfolding of `IsCeDirectCovSdpOptimal`. -/
lemma isCeDirectCovSdpOptimal_def [DecidableEq n] :
    IsCeDirectCovSdpOptimal spec u x T Sigma S Y = (CeDirectCovSdpFeasible spec u x T Sigma S Y ∧
      ∀ Sigma' S' Y', CeDirectCovSdpFeasible spec u x T Sigma' S' Y' →
        directCovSdpCost spec u T Sigma Y ≤ directCovSdpCost spec u T Sigma' Y') := rfl
/-- Characterization of `IsCeDirectCovSdpOptimal`. -/
@[grind =] lemma isCeDirectCovSdpOptimal_iff [DecidableEq n] :
    IsCeDirectCovSdpOptimal spec u x T Sigma S Y ↔ CeDirectCovSdpFeasible spec u x T Sigma S Y ∧
      ∀ Sigma' S' Y', CeDirectCovSdpFeasible spec u x T Sigma' S' Y' →
        directCovSdpCost spec u T Sigma Y ≤ directCovSdpCost spec u T Sigma' Y' := Iff.rfl

/-- Optimal value $\bar{J}_{\Sigma,\mathrm{CE}}^*$ of the certainty-equivalence direct
data-driven covariance steering SDP. -/
noncomputable def ceDirectCovSdpOptVal [DecidableEq n] : ℝ :=
  sInf { c : ℝ | ∃ Sigma S Y, CeDirectCovSdpFeasible spec u x T Sigma S Y ∧
    c = directCovSdpCost spec u T Sigma Y }
/-- Definitional unfolding of `ceDirectCovSdpOptVal`. -/
lemma ceDirectCovSdpOptVal_def [DecidableEq n] : ceDirectCovSdpOptVal spec u x T =
    sInf { c : ℝ | ∃ Sigma S Y, CeDirectCovSdpFeasible spec u x T Sigma S Y ∧
      c = directCovSdpCost spec u T Sigma Y } := rfl

/-- Feasibility predicate for the unrelaxed certainty-equivalence direct covariance steering
problem (`CeDirectCovSdpFeasible` with exact Schur equality $Y_k = S_k \Sigma_k^{-1} S_k^\top$). -/
noncomputable def CeUnrelaxedFeasible [DecidableEq n] : Prop :=
  CeDirectCovSdpFeasible spec u x T Sigma S (fun k => S k * (Sigma k)⁻¹ * (S k)ᵀ)
/-- Definitional unfolding of `CeUnrelaxedFeasible`. -/
lemma ceUnrelaxedFeasible_def [DecidableEq n] : CeUnrelaxedFeasible spec u x T Sigma S =
    CeDirectCovSdpFeasible spec u x T Sigma S (fun k => S k * (Sigma k)⁻¹ * (S k)ᵀ) := rfl
/-- Characterization of `CeUnrelaxedFeasible`. -/
@[grind =] lemma ceUnrelaxedFeasible_iff [DecidableEq n] :
    CeUnrelaxedFeasible spec u x T Sigma S ↔
      CeDirectCovSdpFeasible spec u x T Sigma S (fun k => S k * (Sigma k)⁻¹ * (S k)ᵀ) := Iff.rfl

/-- Optimal value of the unrelaxed certainty-equivalence direct covariance steering problem. -/
noncomputable def ceUnrelaxedOptVal [DecidableEq n] : ℝ :=
  sInf { c : ℝ | ∃ Sigma S, CeUnrelaxedFeasible spec u x T Sigma S ∧
    c = directCovSdpCost spec u T Sigma (fun k => S k * (Sigma k)⁻¹ * (S k)ᵀ) }
/-- Definitional unfolding of `ceUnrelaxedOptVal`. -/
lemma ceUnrelaxedOptVal_def [DecidableEq n] : ceUnrelaxedOptVal spec u x T =
    sInf { c : ℝ | ∃ Sigma S, CeUnrelaxedFeasible spec u x T Sigma S ∧
      c = directCovSdpCost spec u T Sigma (fun k => S k * (Sigma k)⁻¹ * (S k)ᵀ) } := rfl

end

/-- Projects a feasible solution of `CeDirectCovSdpFeasible` to `DirectCovSdpFeasible`. -/
theorem CeDirectCovSdpFeasible.to_direct [DecidableEq n] {spec : CovarianceSteeringSpec n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} {Sigma : ℕ → Matrix n n ℝ}
    {S : ℕ → Matrix (Fin T) n ℝ} {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (h : CeDirectCovSdpFeasible spec u x T Sigma S Y) :
    DirectCovSdpFeasible spec x T Sigma S Y := h.1

/-- Positive definiteness $\Sigma_k \succ 0$ across $0 \le k \le N$ for `CeDirectCovSdpFeasible`. -/
theorem CeDirectCovSdpFeasible.posDef [DecidableEq n] {spec : CovarianceSteeringSpec n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} {Sigma : ℕ → Matrix n n ℝ}
    {S : ℕ → Matrix (Fin T) n ℝ} {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (h : CeDirectCovSdpFeasible spec u x T Sigma S Y) {k : ℕ} (hk : k ≤ spec.horizon) :
    (Sigma k).PosDef := h.1.posDef hk

/-- Convexity of the feasible set `CeDirectCovSdpFeasible`. -/
theorem convex_ceDirectCovSdpFeasible [DecidableEq n] (spec : CovarianceSteeringSpec n m)
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    Convex ℝ { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) |
      CeDirectCovSdpFeasible spec u x T p.1 p.2.1 p.2.2 } := by
  have hNull : Convex ℝ
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) |
        ∀ k < spec.horizon, dataNullspaceProj u x T * p.2.1 k = 0 } :=
    convex_iff_add_mem.mpr fun p₁ hp₁ p₂ hp₂ a b _ _ _ k hk => by
      change dataNullspaceProj u x T * (a • p₁.2.1 k + b • p₂.2.1 k) = 0
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hp₁ k hk, hp₂ k hk, smul_zero,
        smul_zero, add_zero]
  exact (convex_directCovSdpFeasible spec x T).inter hNull

/-- Ordering between the direct SDP optimal value and the certainty-equivalence direct SDP
optimal value: $\bar{J}_{\Sigma,\mathrm{direct}}^* \le \bar{J}_{\Sigma,\mathrm{CE}}^*$ whenever
`CeDirectCovSdpFeasible` is nonempty. -/
theorem directCovSdpOptVal_le_ceDirectCovSdpOptVal [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ)
    (T : ℕ) (hne : ∃ Sigma S Y, CeDirectCovSdpFeasible spec u x T Sigma S Y) :
    directCovSdpOptVal spec u x T ≤ ceDirectCovSdpOptVal spec u x T := by
  have hB : BddBelow { c : ℝ | ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y ∧
      c = directCovSdpCost spec u T Sigma Y } :=
    ⟨0, by rintro c ⟨_, _, _, h, rfl⟩; exact directCovSdpCost_nonneg_of_feasible h⟩
  obtain ⟨Sigma₀, S₀, Y₀, h₀⟩ := hne
  rw [directCovSdpOptVal_def, ceDirectCovSdpOptVal_def]
  exact le_csInf ⟨directCovSdpCost spec u T Sigma₀ Y₀, Sigma₀, S₀, Y₀, h₀, rfl⟩
    fun c ⟨Sigma, S, Y, hCe, hc⟩ => csInf_le hB ⟨Sigma, S, Y, hCe.1, hc⟩

/-- Projection of any direct SDP feasible triple $(\Sigma, S, Y)$ onto the certainty-equivalence
feasible set `CeDirectCovSdpFeasible` via $S'_k = (I_T - \Pi_{W_0}) S_k = S_k + \Pi_{W_0}(-S_k)$
and Schur-slack-preserving $Y'_k$, leaving `directCovSdpCost` unchanged. -/
theorem directCovSdpFeasible_proj_to_ce [DecidableEq n] {sys : LtiSystem n m}
    {spec : CovarianceSteeringSpec n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : IsLtiTrajectoryData sys u x T) {Sigma : ℕ → Matrix n n ℝ}
    {S : ℕ → Matrix (Fin T) n ℝ} {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hFeas : DirectCovSdpFeasible spec x T Sigma S Y) :
    let S' : ℕ → Matrix (Fin T) n ℝ := fun k => S k + dataNullspaceProj u x T * (-S k)
    let Y' : ℕ → Matrix (Fin T) (Fin T) ℝ := fun k =>
      Y k - S k * (Sigma k)⁻¹ * (S k)ᵀ + S' k * (Sigma k)⁻¹ * (S' k)ᵀ
    CeDirectCovSdpFeasible spec u x T Sigma S' Y' ∧
      directCovSdpCost spec u T Sigma Y' = directCovSdpCost spec u T Sigma Y := by
  intro S' Y'
  obtain ⟨hFeas', hCost'⟩ :=
    directCovSdpFeasible_add_nullspaceProj_with_Y hx hFeas (fun k => -S k)
  refine ⟨⟨hFeas', fun k _ => ?_⟩, hCost'⟩
  dsimp only [S']
  rw [Matrix.mul_add, ← Matrix.mul_assoc, dataNullspaceProj_idempotent, Matrix.mul_neg,
    add_neg_cancel]

/-- Equality of optimal values between the relaxed direct SDP and the certainty-equivalence direct
SDP along LTI trajectory data: $\bar{J}_{\Sigma,\mathrm{direct}}^* = \bar{J}_{\Sigma,\mathrm{CE}}^*$
whenever `DirectCovSdpFeasible` is nonempty. -/
theorem directCovSdpOptVal_eq_ceDirectCovSdpOptVal [DecidableEq n] {sys : LtiSystem n m}
    (spec : CovarianceSteeringSpec n m) {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : IsLtiTrajectoryData sys u x T)
    (hne : ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y) :
    directCovSdpOptVal spec u x T = ceDirectCovSdpOptVal spec u x T := by
  obtain ⟨Sigma₀, S₀, Y₀, h₀⟩ := hne
  obtain ⟨hCe₀, _⟩ := directCovSdpFeasible_proj_to_ce hx h₀
  refine le_antisymm
    (directCovSdpOptVal_le_ceDirectCovSdpOptVal spec u x T ⟨Sigma₀, _, _, hCe₀⟩) ?_
  have hB_ce : BddBelow { c : ℝ | ∃ Sigma S Y, CeDirectCovSdpFeasible spec u x T Sigma S Y ∧
      c = directCovSdpCost spec u T Sigma Y } :=
    ⟨0, by rintro c ⟨_, _, _, h, rfl⟩; exact directCovSdpCost_nonneg_of_feasible h.1⟩
  rw [ceDirectCovSdpOptVal_def, directCovSdpOptVal_def]
  refine le_csInf ⟨directCovSdpCost spec u T Sigma₀ Y₀, Sigma₀, S₀, Y₀, h₀, rfl⟩
    fun c ⟨Sigma, S, Y, hFeas, hc⟩ => ?_
  obtain ⟨hCe, hCost⟩ := directCovSdpFeasible_proj_to_ce hx hFeas
  exact csInf_le hB_ce ⟨Sigma, _, _, hCe, hc.trans hCost.symm⟩

/-- Identified discrete-time LTI system $(\hat{A}, \hat{B}) = (F_\mu, F_v)$ obtained from the
Moore–Penrose least-squares estimator $[F_v \ \ F_\mu] = X_{1,T} W_0^\dagger$. -/
noncomputable def sysIdLtiSystem (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) : LtiSystem n m :=
  ⟨sysIdStateMat u x T, sysIdCtrlMat u x T⟩
/-- Definitional unfolding of `sysIdLtiSystem`. -/
lemma sysIdLtiSystem_def (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    sysIdLtiSystem u x T = ⟨sysIdStateMat u x T, sysIdCtrlMat u x T⟩ := rfl
/-- State transition matrix $\hat{A} = F_\mu$ of `sysIdLtiSystem`. -/
@[simp, grind =] lemma sysIdLtiSystem_A (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    (sysIdLtiSystem u x T).A = sysIdStateMat u x T := rfl
/-- Control input matrix $\hat{B} = F_v$ of `sysIdLtiSystem`. -/
@[simp, grind =] lemma sysIdLtiSystem_B (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    (sysIdLtiSystem u x T).B = sysIdCtrlMat u x T := rfl

/-- Exact system identification `sysIdLtiSystem u x T = sys` under controllability and persistence
of excitation of order $\dim(x) + 1$. -/
theorem sysIdLtiSystem_eq_of_controllable [DecidableEq n] {sys : LtiSystem n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1)) :
    sysIdLtiSystem u x T = sys := by
  ext i j
  · exact congr_fun (congr_fun (sysIdStateMat_eq_A hCtrl hx hPE) i) j
  · exact congr_fun (congr_fun (sysIdCtrlMat_eq_B hCtrl hx hPE) i) j

section
variable (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
  (Sigma : ℕ → Matrix n n ℝ) (U : ℕ → Matrix m n ℝ) (Y : ℕ → Matrix m m ℝ)

/-- LMI feasibility predicate for the bi-level indirect data-driven covariance steering SDP. -/
noncomputable def BiLevelIndirectCovFeasible : Prop :=
  ModelCovLmiFeasible (sysIdLtiSystem u x T) spec Sigma U Y
/-- Definitional unfolding of `BiLevelIndirectCovFeasible`. -/
lemma biLevelIndirectCovFeasible_def : BiLevelIndirectCovFeasible spec u x T Sigma U Y =
    ModelCovLmiFeasible (sysIdLtiSystem u x T) spec Sigma U Y := rfl
/-- Characterization of `BiLevelIndirectCovFeasible`. -/
@[grind =] lemma biLevelIndirectCovFeasible_iff :
    BiLevelIndirectCovFeasible spec u x T Sigma U Y ↔
      ModelCovLmiFeasible (sysIdLtiSystem u x T) spec Sigma U Y := Iff.rfl

/-- Positive-definite Schur-complement feasibility predicate for the bi-level indirect data-driven
covariance steering SDP. -/
noncomputable def BiLevelIndirectCovSchurFeasible [DecidableEq n] : Prop :=
  ModelCovRelaxedFeasible (sysIdLtiSystem u x T) spec Sigma U Y
/-- Definitional unfolding of `BiLevelIndirectCovSchurFeasible`. -/
lemma biLevelIndirectCovSchurFeasible_def [DecidableEq n] :
    BiLevelIndirectCovSchurFeasible spec u x T Sigma U Y =
      ModelCovRelaxedFeasible (sysIdLtiSystem u x T) spec Sigma U Y := rfl
/-- Characterization of `BiLevelIndirectCovSchurFeasible`. -/
@[grind =] lemma biLevelIndirectCovSchurFeasible_iff [DecidableEq n] :
    BiLevelIndirectCovSchurFeasible spec u x T Sigma U Y ↔
      ModelCovRelaxedFeasible (sysIdLtiSystem u x T) spec Sigma U Y := Iff.rfl

/-- Objective function of the bi-level indirect data-driven covariance steering SDP. -/
def biLevelIndirectCovCost : ℝ := modelCovRelaxedCost spec Sigma Y
/-- Definitional unfolding of `biLevelIndirectCovCost`. -/
lemma biLevelIndirectCovCost_def :
    biLevelIndirectCovCost spec Sigma Y = modelCovRelaxedCost spec Sigma Y := rfl

/-- Optimality predicate for the bi-level indirect data-driven covariance steering SDP. -/
noncomputable def IsBiLevelIndirectCovOptimal [DecidableEq n] : Prop :=
  IsModelCovRelaxedOptimal (sysIdLtiSystem u x T) spec Sigma U Y
/-- Definitional unfolding of `IsBiLevelIndirectCovOptimal`. -/
lemma isBiLevelIndirectCovOptimal_def [DecidableEq n] :
    IsBiLevelIndirectCovOptimal spec u x T Sigma U Y =
      IsModelCovRelaxedOptimal (sysIdLtiSystem u x T) spec Sigma U Y := rfl
/-- Characterization of `IsBiLevelIndirectCovOptimal`. -/
@[grind =] lemma isBiLevelIndirectCovOptimal_iff [DecidableEq n] :
    IsBiLevelIndirectCovOptimal spec u x T Sigma U Y ↔
      IsModelCovRelaxedOptimal (sysIdLtiSystem u x T) spec Sigma U Y := Iff.rfl

/-- Optimal value $\bar{J}_{\Sigma,\mathrm{bilevel}}^*$ of the bi-level indirect data-driven
covariance steering SDP. -/
noncomputable def biLevelIndirectCovOptVal [DecidableEq n] : ℝ :=
  modelCovRelaxedOptVal (sysIdLtiSystem u x T) spec
/-- Definitional unfolding of `biLevelIndirectCovOptVal`. -/
lemma biLevelIndirectCovOptVal_def [DecidableEq n] :
    biLevelIndirectCovOptVal spec u x T = modelCovRelaxedOptVal (sysIdLtiSystem u x T) spec := rfl

end

/-- Projects `BiLevelIndirectCovSchurFeasible` to `BiLevelIndirectCovFeasible`. -/
theorem BiLevelIndirectCovSchurFeasible.to_lmi [DecidableEq n] {spec : CovarianceSteeringSpec n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} {Sigma : ℕ → Matrix n n ℝ}
    {U : ℕ → Matrix m n ℝ} {Y : ℕ → Matrix m m ℝ}
    (h : BiLevelIndirectCovSchurFeasible spec u x T Sigma U Y) :
    BiLevelIndirectCovFeasible spec u x T Sigma U Y := ModelCovRelaxedFeasible.to_lmi h

/-- Positive definiteness $\Sigma_k \succ 0$ across $0 \le k \le N$ for
`BiLevelIndirectCovSchurFeasible`. -/
theorem BiLevelIndirectCovSchurFeasible.posDef [DecidableEq n] {spec : CovarianceSteeringSpec n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} {Sigma : ℕ → Matrix n n ℝ}
    {U : ℕ → Matrix m n ℝ} {Y : ℕ → Matrix m m ℝ}
    (h : BiLevelIndirectCovSchurFeasible spec u x T Sigma U Y) {k : ℕ} (hk : k ≤ spec.horizon) :
    (Sigma k).PosDef := ModelCovRelaxedFeasible.posDef h hk

/-- Equivalence between `BiLevelIndirectCovSchurFeasible` and `BiLevelIndirectCovFeasible` when
$\Sigma_k \succ 0$ for all $0 \le k < N$. -/
theorem biLevelIndirectCovSchurFeasible_iff_lmi_of_posDef [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (U : ℕ → Matrix m n ℝ) (Y : ℕ → Matrix m m ℝ)
    (hPos : ∀ k < spec.horizon, (Sigma k).PosDef) :
    BiLevelIndirectCovSchurFeasible spec u x T Sigma U Y ↔
      BiLevelIndirectCovFeasible spec u x T Sigma U Y :=
  modelCovRelaxedFeasible_iff_lmi_of_posDef (sysIdLtiSystem u x T) spec Sigma U Y hPos

/-- Zero-horizon evaluation of `biLevelIndirectCovCost`. -/
@[simp, grind =] lemma biLevelIndirectCovCost_zero_horizon (spec : CovarianceSteeringSpec n m)
    (hN : spec.horizon = 0) (Sigma : ℕ → Matrix n n ℝ) (Y : ℕ → Matrix m m ℝ) :
    biLevelIndirectCovCost spec Sigma Y = 0 := modelCovRelaxedCost_zero_horizon spec hN Sigma Y

/-- Convexity of the LMI-formulated bi-level indirect feasible set
`BiLevelIndirectCovFeasible`. -/
theorem convex_biLevelIndirectCovFeasible (spec : CovarianceSteeringSpec n m)
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    Convex ℝ { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix m n ℝ) × (ℕ → Matrix m m ℝ) |
      BiLevelIndirectCovFeasible spec u x T p.1 p.2.1 p.2.2 } :=
  convex_modelCovLmiFeasible (sysIdLtiSystem u x T) spec

private lemma hankelWindowNat_succ_mul_S_of_null (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigmak : Matrix n n ℝ) (Sk : Matrix (Fin T) n ℝ)
    (hState : Sigmak = Dynamics.hankelWindowNat x 0 T * Sk)
    (hNull : dataNullspaceProj u x T * Sk = 0) :
    Dynamics.hankelWindowNat x 1 T * Sk = sysIdStateMat u x T * Sigmak +
      sysIdCtrlMat u x T * (Dynamics.hankelWindowNat u 0 T * Sk) := by
  have hPin := (dataNullspaceProj_mul_eq_zero_iff u x T Sk).mp hNull
  have hW0S : stackedDataMatrix u x T * Sk =
      Matrix.fromRows (Dynamics.hankelWindowNat u 0 T * Sk) Sigmak := by
    rw [stackedDataMatrix_def, Matrix.fromRows_mul, ← hState]
  conv_lhs => rw [hPin]
  rw [← Matrix.mul_assoc, ← sysIdMatrix_def, hW0S, sysIdMatrix_eq_fromCols,
    Matrix.fromCols_mul_fromRows, add_comm]

private lemma hankelWindowNat_succ_quad_eq_model_step [DecidableEq n]
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef)
    (Sk : Matrix (Fin T) n ℝ) (hState : Sigmak = Dynamics.hankelWindowNat x 0 T * Sk)
    (hNull : dataNullspaceProj u x T * Sk = 0) :
    let Uk := Dynamics.hankelWindowNat u 0 T * Sk
    Dynamics.hankelWindowNat x 1 T * (Sk * Sigmak⁻¹ * Skᵀ) * (Dynamics.hankelWindowNat x 1 T)ᵀ =
      sysIdStateMat u x T * Sigmak * (sysIdStateMat u x T)ᵀ +
        sysIdCtrlMat u x T * Uk * (sysIdStateMat u x T)ᵀ +
        sysIdStateMat u x T * Ukᵀ * (sysIdCtrlMat u x T)ᵀ +
        sysIdCtrlMat u x T * Uk * Sigmak⁻¹ * Ukᵀ * (sysIdCtrlMat u x T)ᵀ := by
  intro Uk
  have hX1S := hankelWindowNat_succ_mul_S_of_null u x T Sigmak Sk hState hNull
  have hX1ST : (Dynamics.hankelWindowNat x 1 T * Sk)ᵀ =
      Sigmak * (sysIdStateMat u x T)ᵀ + Ukᵀ * (sysIdCtrlMat u x T)ᵀ := by
    rw [hX1S, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      posDef_transpose_eq hSigma]
  rw [show Dynamics.hankelWindowNat x 1 T * (Sk * Sigmak⁻¹ * Skᵀ) *
      (Dynamics.hankelWindowNat x 1 T)ᵀ =
      (Dynamics.hankelWindowNat x 1 T * Sk) * Sigmak⁻¹ * (Dynamics.hankelWindowNat x 1 T * Sk)ᵀ by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]]
  dsimp only [Uk]; rw [hX1ST, hX1S]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc,
    posDef_mul_inv_cancel_right _ hSigma, posDef_inv_mul_cancel_right _ hSigma]
  abel

private lemma pinv_fromRows_props [DecidableEq n] {sys : LtiSystem n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (Uk : Matrix m n ℝ) (Sigmak : Matrix n n ℝ) :
    let Sk := (stackedDataMatrix u x T).pinv * Matrix.fromRows Uk Sigmak
    dataNullspaceProj u x T * Sk = 0 ∧ Dynamics.hankelWindowNat u 0 T * Sk = Uk ∧
      Dynamics.hankelWindowNat x 0 T * Sk = Sigmak := by
  classical
  intro Sk
  have hW : stackedDataMatrix u x T * Sk = Matrix.fromRows Uk Sigmak := by
    dsimp only [Sk]
    rw [← Matrix.mul_assoc, stackedDataMatrix_def,
      Dynamics.fromRows_hankelWindow_mul_pinv hCtrl hx hPE, Matrix.one_mul]
  rw [stackedDataMatrix_def, Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at hW
  refine ⟨?_, hW.1, hW.2⟩
  rw [dataNullspaceProj_mul_eq_zero_iff]; dsimp only [Sk]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

section
variable {sys : LtiSystem n m} (spec : CovarianceSteeringSpec n m)
  {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} [DecidableEq n]
  (hCtrl : Matrix.IsControllable sys.A sys.B)
  (hx : IsLtiTrajectoryData sys u x T)
  (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))

include hCtrl hx hPE in
/-- Pointwise equivalence between unrelaxed CE direct feasibility for $S_k = W_0^\dagger
\begin{bmatrix} U_k \\ \Sigma_k \end{bmatrix}$ and `ModelCovUFeasible (sysIdLtiSystem u x T)`. -/
theorem unrelaxedCeDirect_iff_modelCovUFeasible_of_pinv
    (Sigma : ℕ → Matrix n n ℝ) (U : ℕ → Matrix m n ℝ) :
    let S : ℕ → Matrix (Fin T) n ℝ :=
      fun k => (stackedDataMatrix u x T).pinv * Matrix.fromRows (U k) (Sigma k)
    CeUnrelaxedFeasible spec u x T Sigma S ↔
      ModelCovUFeasible (sysIdLtiSystem u x T) spec Sigma U := by
  intro S
  have hProps := fun k => pinv_fromRows_props hCtrl hx hPE (U k) (Sigma k)
  rw [ceUnrelaxedFeasible_iff, ceDirectCovSdpFeasible_iff, directCovSdpFeasible_iff,
    modelCovUFeasible_iff]
  refine ⟨fun ⟨⟨h0, hN, hstep⟩, _⟩ => ⟨h0, hN, fun k hk => ?_⟩,
    fun ⟨h0, hN, hstep⟩ => ⟨⟨h0, hN, fun k hk => ?_⟩, fun k _ => (hProps k).1⟩⟩
  · obtain ⟨⟨hPosk, _⟩, hDyn, hState⟩ := hstep k hk
    have hEq := hankelWindowNat_succ_quad_eq_model_step u x T hPosk (S k) hState (hProps k).1
    dsimp only at hEq; rw [(hProps k).2.1] at hEq; exact ⟨hPosk, hDyn.symm.trans hEq⟩
  · obtain ⟨hPosk, hDyn⟩ := hstep k hk
    have hEq := hankelWindowNat_succ_quad_eq_model_step u x T hPosk (S k) (hProps k).2.2.symm
      (hProps k).1
    dsimp only at hEq; rw [(hProps k).2.1] at hEq
    exact ⟨⟨hPosk, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩, hEq.trans hDyn.symm,
      (hProps k).2.2.symm⟩

include hCtrl hx hPE in
/-- Exact equivalence between the unrelaxed certainty-equivalence direct problem and
`ModelCovUFeasible (sysIdLtiSystem u x T)` under controllability and persistence of excitation. -/
theorem unrelaxedCeDirect_iff_modelCovUFeasible (Sigma : ℕ → Matrix n n ℝ) :
    (∃ S : ℕ → Matrix (Fin T) n ℝ, CeUnrelaxedFeasible spec u x T Sigma S) ↔
      (∃ U : ℕ → Matrix m n ℝ, ModelCovUFeasible (sysIdLtiSystem u x T) spec Sigma U) := by
  refine ⟨fun ⟨S, hFeas, hNull⟩ => ⟨fun k => Dynamics.hankelWindowNat u 0 T * S k,
      ⟨hFeas.1, hFeas.2.1, fun k hk => ?_⟩⟩, fun ⟨U, hU⟩ =>
      ⟨_, (unrelaxedCeDirect_iff_modelCovUFeasible_of_pinv spec hCtrl hx hPE Sigma U).mpr hU⟩⟩
  obtain ⟨⟨hPosk, _⟩, hDyn, hState⟩ := hFeas.2.2 k hk
  exact ⟨hPosk, hDyn.symm.trans
    (hankelWindowNat_succ_quad_eq_model_step u x T hPosk (S k) hState (hNull k hk))⟩

include hCtrl hx hPE in
/-- Exact equivalence between the unrelaxed certainty-equivalence direct problem and
`Problem2bFeasible` under controllability and persistence of excitation. -/
theorem unrelaxedCeDirect_iff_problem2bFeasible (Sigma : ℕ → Matrix n n ℝ) :
    (∃ S : ℕ → Matrix (Fin T) n ℝ, CeUnrelaxedFeasible spec u x T Sigma S) ↔
      (∃ K : ℕ → Matrix m n ℝ, Problem2bFeasible sys spec Sigma K) := by
  rw [unrelaxedCeDirect_iff_modelCovUFeasible spec hCtrl hx hPE Sigma,
    sysIdLtiSystem_eq_of_controllable hCtrl hx hPE]
  refine ⟨fun ⟨U, hU⟩ => ⟨fun k => U k * (Sigma k)⁻¹,
      (problem2bFeasible_iff_modelCovUFeasible_of_eq sys spec Sigma _ U fun k hk =>
        (posDef_inv_mul_cancel_right (U k) (hU.posDef hk.le)).symm).mpr hU⟩,
    fun ⟨K, hK⟩ => ⟨fun k => K k * Sigma k,
      (problem2bFeasible_iff_modelCovUFeasible_of_eq sys spec Sigma K _ fun _ _ => rfl).mp hK⟩⟩

include hCtrl hx hPE in
/-- Equality of optimal values between the unrelaxed certainty-equivalence direct problem and
`Problem2bFeasible` under controllability and persistence of excitation. -/
theorem ceUnrelaxedOptVal_eq_problem2bOptVal :
    ceUnrelaxedOptVal spec u x T = problem2bOptVal sys spec := by
  rw [problem2bOptVal_eq_modelCovUOptVal sys spec, ← sysIdLtiSystem_eq_of_controllable hCtrl hx hPE,
    ceUnrelaxedOptVal_def, modelCovUOptVal_def]
  congr 1; ext c; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨Sigma, S, ⟨hFeas, hNull⟩, hc⟩ => ⟨Sigma, fun k => Dynamics.hankelWindowNat u 0 T *
      S k, ⟨hFeas.1, hFeas.2.1, fun k hk => ?_⟩, hc.trans ?_⟩, fun ⟨Sigma, U, hU, hc⟩ => ?_⟩
  · obtain ⟨⟨hPosk, _⟩, hDyn, hState⟩ := hFeas.2.2 k hk
    exact ⟨hPosk, hDyn.symm.trans
      (hankelWindowNat_succ_quad_eq_model_step u x T hPosk (S k) hState (hNull k hk))⟩
  · rw [directCovSdpCost_def, modelCovUCost_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · let S : ℕ → Matrix (Fin T) n ℝ :=
      fun k => (stackedDataMatrix u x T).pinv * Matrix.fromRows (U k) (Sigma k)
    refine ⟨Sigma, S, (unrelaxedCeDirect_iff_modelCovUFeasible_of_pinv spec hCtrl hx hPE
      Sigma U).mpr hU, hc.trans ?_⟩
    rw [directCovSdpCost_def, modelCovUCost_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hUS := (pinv_fromRows_props hCtrl hx hPE (U k) (Sigma k)).2.1
    simp only [Matrix.mul_assoc]; congr 2
    rw [← Matrix.mul_assoc (Dynamics.hankelWindowNat u 0 T), hUS, ← Matrix.transpose_mul, hUS]

end

/-- Embedding of any certainty-equivalence direct SDP feasible triple $(\Sigma, S, Y)$ into
`BiLevelIndirectCovSchurFeasible` via $U_k = U_{0,T} S_k$ and
$Y_{\mathrm{ind},k} = U_{0,T} Y_k U_{0,T}^\top$ with identical objective value. -/
theorem ceDirectCovSdpFeasible_to_biLevelIndirectCovSchur [DecidableEq n] {sys : LtiSystem n m}
    {spec : CovarianceSteeringSpec n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B) (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    {Sigma : ℕ → Matrix n n ℝ} {S : ℕ → Matrix (Fin T) n ℝ} {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hCe : CeDirectCovSdpFeasible spec u x T Sigma S Y) :
    let U : ℕ → Matrix m n ℝ := fun k => Dynamics.hankelWindowNat u 0 T * S k
    let Yind : ℕ → Matrix m m ℝ :=
      fun k => Dynamics.hankelWindowNat u 0 T * Y k * (Dynamics.hankelWindowNat u 0 T)ᵀ
    BiLevelIndirectCovSchurFeasible spec u x T Sigma U Yind ∧
      biLevelIndirectCovCost spec Sigma Yind = directCovSdpCost spec u T Sigma Y := by
  intro U Yind
  refine ⟨?_, ?_⟩
  · rw [biLevelIndirectCovSchurFeasible_iff, modelCovRelaxedFeasible_iff,
      sysIdLtiSystem_eq_of_controllable hCtrl hx hPE]
    refine ⟨hCe.1.1, hCe.1.2.1, fun k hk => ?_⟩
    obtain ⟨⟨hPosk, hSchur⟩, hDyn, hState⟩ := hCe.1.2.2 k hk
    have hQuad_eq := hankelWindowNat_succ_quad_eq_model_step u x T hPosk (S k) hState (hCe.2 k hk)
    rw [sysIdStateMat_eq_A hCtrl hx hPE, sysIdCtrlMat_eq_B hCtrl hx hPE] at hQuad_eq
    refine ⟨hPosk, ?_, ?_⟩
    · rw [show Yind k - U k * (Sigma k)⁻¹ * (U k)ᵀ = Dynamics.hankelWindowNat u 0 T *
          (Y k - S k * (Sigma k)⁻¹ * (S k)ᵀ) * (Dynamics.hankelWindowNat u 0 T)ᴴ by
        dsimp only [Yind, U]; rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]]
      exact hSchur.mul_mul_conjTranspose_same (Dynamics.hankelWindowNat u 0 T)
    · rw [show ModelCovGamma sys (Sigma (k + 1)) (Sigma k) (U k) -
          (sys.B * U k) * (Sigma k)⁻¹ * (sys.B * U k)ᵀ = Dynamics.hankelWindowNat x 1 T *
          (Y k - S k * (Sigma k)⁻¹ * (S k)ᵀ) * (Dynamics.hankelWindowNat x 1 T)ᴴ by
        rw [modelCovGamma_def, Matrix.transpose_mul sys.B (U k),
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, hDyn]
        dsimp only [U] at hQuad_eq ⊢; rw [hQuad_eq]; simp only [Matrix.mul_assoc]; abel]
      exact hSchur.mul_mul_conjTranspose_same (Dynamics.hankelWindowNat x 1 T)
  · rw [biLevelIndirectCovCost_def, modelCovRelaxedCost_def, directCovSdpCost_def]
    refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [Yind]; simp only [Matrix.mul_assoc]

/-- Lower bound relating the bi-level indirect SDP optimal value and the certainty-equivalence
direct SDP optimal value: under controllability and persistence of excitation,
`biLevelIndirectCovOptVal spec u x T ≤ ceDirectCovSdpOptVal spec u x T` whenever
`CeDirectCovSdpFeasible` is nonempty. -/
theorem biLevelIndirectCovOptVal_le_ceDirectCovSdpOptVal [DecidableEq n] {sys : LtiSystem n m}
    (spec : CovarianceSteeringSpec n m) {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B) (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (hne : ∃ Sigma S Y, CeDirectCovSdpFeasible spec u x T Sigma S Y) :
    biLevelIndirectCovOptVal spec u x T ≤ ceDirectCovSdpOptVal spec u x T := by
  have hB : BddBelow { c : ℝ | ∃ Sigma U Y, BiLevelIndirectCovSchurFeasible spec u x T Sigma U Y ∧
      c = biLevelIndirectCovCost spec Sigma Y } :=
    ⟨0, by rintro c ⟨_, _, _, h, rfl⟩; exact modelCovRelaxedCost_nonneg_of_feasible h⟩
  obtain ⟨Sigma₀, S₀, Y₀, h₀⟩ := hne
  rw [biLevelIndirectCovOptVal_def, modelCovRelaxedOptVal_def, ceDirectCovSdpOptVal_def]
  refine le_csInf ⟨directCovSdpCost spec u T Sigma₀ Y₀, Sigma₀, S₀, Y₀, h₀, rfl⟩
    fun c ⟨Sigma, S, Y, hCe, hc⟩ => ?_
  obtain ⟨hBi, hcost⟩ := ceDirectCovSdpFeasible_to_biLevelIndirectCovSchur hCtrl hx hPE hCe
  exact csInf_le hB ⟨Sigma, _, _, hBi, hc.trans hcost.symm⟩

private def ceGapSys : LtiSystem (Fin 1) (Fin 1) := ⟨0, 1⟩
private def ceGapU : ℕ → Fin 1 → ℝ := fun k _ => if k = 1 then 0 else 1
private def ceGapX : ℕ → Fin 1 → ℝ := fun k _ => if k = 1 ∨ k = 3 then 1 else 0
private def ceGapSigmaf : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 4
private lemma ceGapSigmaf_posDef : ceGapSigmaf.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv => ?_⟩
  have hv0 : v 0 ≠ 0 := fun h => hv (by ext i; fin_cases i; exact h)
  simp only [star_trivial, show v ⬝ᵥ (ceGapSigmaf *ᵥ v) = 4 * (v 0 * v 0) by
    simp [ceGapSigmaf, dotProduct, Matrix.mulVec]; ring]
  exact mul_pos (by norm_num) (mul_self_pos.mpr hv0)
private def ceGapSpec : CovarianceSteeringSpec (Fin 1) (Fin 1) :=
  { horizon := 1, initMean := 0, initCov := 1, initCov_posDef := Matrix.PosDef.one,
    termMean := 0, termCov := ceGapSigmaf, termCov_posDef := ceGapSigmaf_posDef,
    stateWeight := fun _ => 1, stateWeight_posSemidef := fun _ => Matrix.PosSemidef.one,
    ctrlWeight := fun _ => 1, ctrlWeight_posDef := fun _ => Matrix.PosDef.one }
private lemma ceGapSys_controllable : Matrix.IsControllable ceGapSys.A ceGapSys.B := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro y
  rw [show y = y 0 • ((ceGapSys.A ^ 0 * ceGapSys.B) *ᵥ (fun _ : Fin 1 => (1 : ℝ))) by
    ext i; fin_cases i; simp [ceGapSys]]
  exact Submodule.smul_mem _ _
    (Matrix.pow_mul_mulVec_mem_reachableSubmodule ceGapSys.A ceGapSys.B 0 (fun _ => 1))
private lemma ceGapTraj : IsLtiTrajectoryData ceGapSys ceGapU ceGapX 3 := fun k hk => by
  interval_cases k <;> ext i <;> fin_cases i <;> simp [ceGapSys, ceGapU, ceGapX]
private lemma ceGapPE : Dynamics.IsPersistentlyExciting ceGapU 3 (Fintype.card (Fin 1) + 1) := by
  rw [Dynamics.isPersistentlyExciting_iff]; refine ⟨by simp, ?_⟩
  have hinj : Function.Injective (Dynamics.hankelMatrixNat ceGapU 0 2 2).mulVec :=
      fun v₁ v₂ hv => by
    have hdiff := sub_eq_zero.mpr hv; rw [← Matrix.mulVec_sub] at hdiff
    ext i; fin_cases i
    · have h0 := congr_fun hdiff ((0 : Fin 2), (0 : Fin 1))
      simpa [ceGapU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_zero] using h0
    · have h1 := congr_fun hdiff ((1 : Fin 2), (0 : Fin 1))
      simpa [ceGapU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_zero]
        using h1
  change (Dynamics.hankelMatrixNat ceGapU 0 2 2).rank = 2
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj
private def ceGapSigma0 : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k => if k = 0 then 1 else ceGapSigmaf
private def ceGapS0 : ℕ → Matrix (Fin 3) (Fin 1) ℝ :=
  fun _ => Matrix.of fun i _ => if i = 1 then 1 else 0
private def ceGapY0 : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun _ => Matrix.diagonal ![2, 1, 2]
private lemma ceGap_ceFeas :
    CeDirectCovSdpFeasible ceGapSpec ceGapU ceGapX 3 ceGapSigma0 ceGapS0 ceGapY0 := by
  refine ⟨⟨rfl, rfl, fun k hk => ?_⟩, fun k hk => ?_⟩
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    refine ⟨⟨Matrix.PosDef.one, ?_⟩, ?_, ?_⟩
    · rw [show ceGapY0 0 - ceGapS0 0 * (ceGapSigma0 0)⁻¹ * (ceGapS0 0)ᵀ =
          Matrix.diagonal ![2, 0, 2] by ext i j; fin_cases i <;> fin_cases j <;>
          simp [ceGapY0, ceGapS0, ceGapSigma0, inv_one, Matrix.mul_apply]]
      exact Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> norm_num
    · ext i j; fin_cases i; fin_cases j
      simp [ceGapSigma0, ceGapSigmaf, ceGapY0, ceGapX, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    · ext i j; fin_cases i; fin_cases j; simp [ceGapSigma0, ceGapS0, ceGapX, Matrix.mul_apply]
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
      Matrix.of fun r _ => match r with | Sum.inl _ => 0 | Sum.inr _ => 1
    rw [show ceGapS0 0 = (stackedDataMatrix ceGapU ceGapX 3)ᵀ * M by
      ext i j; fin_cases j; fin_cases i <;> simp [ceGapS0, M, ceGapX, Matrix.mul_apply],
      ← Matrix.mul_assoc, dataNullspaceProj_mul_transpose, Matrix.zero_mul]
private lemma ceGap_dirCost (Sigma : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
    (S : ℕ → Matrix (Fin 3) (Fin 1) ℝ) (Y : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (hFeas : DirectCovSdpFeasible ceGapSpec ceGapX 3 Sigma S Y) :
    directCovSdpCost ceGapSpec ceGapU 3 Sigma Y = 5 := by
  obtain ⟨hSig0, hSig1, hstep⟩ := hFeas
  have hU0_eq_X1 : Dynamics.hankelWindowNat ceGapU 0 3 = Dynamics.hankelWindowNat ceGapX 1 3 := by
    ext i j; fin_cases i; fin_cases j <;> simp [ceGapU, ceGapX]
  rw [directCovSdpCost_def, show ceGapSpec.horizon = 1 from rfl, Finset.sum_range_one]
  have hCtrl0 : (ceGapSpec.ctrlWeight 0 * Dynamics.hankelWindowNat ceGapU 0 3 * Y 0 *
      (Dynamics.hankelWindowNat ceGapU 0 3)ᵀ).trace = 4 := by
    rw [hU0_eq_X1]; simp only [ceGapSpec, Matrix.one_mul]
    rw [(hstep 0 (by simp [ceGapSpec])).2.1, show (0 + 1 : ℕ) = ceGapSpec.horizon from rfl, hSig1,
      show ceGapSpec.termCov = ceGapSigmaf from rfl, Matrix.trace_fin_one]; rfl
  have hSt0 : (ceGapSpec.stateWeight 0 * Sigma 0).trace = 1 := by rw [hSig0]; simp [ceGapSpec]
  linarith

/-- Counterexample demonstrating that adding $\Pi_{W_0} S_k = 0$ to the relaxed direct SDP does
not in general coincide with the bi-level indirect SDP: on the controllable 1D LTI system
$A = [0], B = [1]$ with $N = 1, T = 3$, $u = (1, 0, 1)$, $x = (0, 1, 0, 1)$, $\Sigma_0 = [1]$,
$\Sigma_1 = [4]$, $Q_0 = [1]$, and $R_0 = [1]$, both problems are feasible,
`biLevelIndirectCovOptVal spec u x 3 = 1`, and `ceDirectCovSdpOptVal spec u x 3 = 5`. -/
theorem counterexample_sectionVA_ceDirect_strictly_gt_biLevel :
    ∃ (sys : LtiSystem (Fin 1) (Fin 1)) (spec : CovarianceSteeringSpec (Fin 1) (Fin 1))
      (u : ℕ → Fin 1 → ℝ) (x : ℕ → Fin 1 → ℝ),
      Matrix.IsControllable sys.A sys.B ∧ IsLtiTrajectoryData sys u x 3 ∧
      Dynamics.IsPersistentlyExciting u 3 (Fintype.card (Fin 1) + 1) ∧
      (∃ Sigma U Y, BiLevelIndirectCovSchurFeasible spec u x 3 Sigma U Y) ∧
      (∃ Sigma S Y, CeDirectCovSdpFeasible spec u x 3 Sigma S Y) ∧
      biLevelIndirectCovOptVal spec u x 3 = 1 ∧ ceDirectCovSdpOptVal spec u x 3 = 5 ∧
      biLevelIndirectCovOptVal spec u x 3 < ceDirectCovSdpOptVal spec u x 3 := by
  have hBiFeas : BiLevelIndirectCovSchurFeasible ceGapSpec ceGapU ceGapX 3 ceGapSigma0 0 0 := by
    rw [biLevelIndirectCovSchurFeasible_iff, modelCovRelaxedFeasible_iff,
      sysIdLtiSystem_eq_of_controllable ceGapSys_controllable ceGapTraj ceGapPE]
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    refine ⟨Matrix.PosDef.one, ?_, ?_⟩
    · simp only [Pi.zero_apply, zero_mul, Matrix.transpose_zero, mul_zero, sub_self]
      exact Matrix.PosSemidef.zero
    · simpa [ceGapSigma0, ceGapSigmaf, modelCovGamma_def, ceGapSys] using
        ceGapSigmaf_posDef.posSemidef
  have hBiCost : biLevelIndirectCovCost ceGapSpec ceGapSigma0 0 = 1 := by
    simp [biLevelIndirectCovCost_def, modelCovRelaxedCost_def, ceGapSpec, ceGapSigma0]
  have hBiOpt : biLevelIndirectCovOptVal ceGapSpec ceGapU ceGapX 3 = 1 := by
    rw [biLevelIndirectCovOptVal_def, modelCovRelaxedOptVal_def]
    refine le_antisymm (csInf_le ⟨0, fun c ⟨_, _, _, h, hc⟩ =>
        hc ▸ modelCovRelaxedCost_nonneg_of_feasible h⟩
      ⟨ceGapSigma0, 0, 0, hBiFeas, hBiCost.symm⟩)
      (le_csInf ⟨1, ceGapSigma0, 0, 0, hBiFeas, hBiCost.symm⟩ fun c ⟨Sigma, U, Y, hRel, hc⟩ => ?_)
    obtain ⟨hPos0, hSchur0, _⟩ := hRel.2.2 0 (by simp [ceGapSpec])
    have hsum := hSchur0.add (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc] using hPos0.inv.posSemidef.mul_mul_conjTranspose_same (U 0))
    rw [← Matrix.mul_assoc, sub_add_cancel] at hsum
    have hY0_nn : 0 ≤ (Y 0) 0 0 := by simpa using hsum.diag_nonneg (i := 0)
    rw [hc, modelCovRelaxedCost_def, show ceGapSpec.horizon = 1 from rfl,
      Finset.sum_range_one, hRel.1]
    simp only [ceGapSpec, Matrix.one_mul, Matrix.trace_fin_one, Matrix.one_apply_eq]; linarith
  have hCeOpt : ceDirectCovSdpOptVal ceGapSpec ceGapU ceGapX 3 = 5 := by
    rw [ceDirectCovSdpOptVal_def, show { c : ℝ | ∃ Sigma S Y,
        CeDirectCovSdpFeasible ceGapSpec ceGapU ceGapX 3 Sigma S Y ∧
        c = directCovSdpCost ceGapSpec ceGapU 3 Sigma Y } = {5} by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨Sigma, S, Y, hCe, hc⟩ => hc.trans (ceGap_dirCost Sigma S Y hCe.1),
        fun hc => ⟨ceGapSigma0, ceGapS0, ceGapY0, ceGap_ceFeas,
          hc.trans (ceGap_dirCost ceGapSigma0 ceGapS0 ceGapY0 ceGap_ceFeas.1).symm⟩⟩,
      csInf_singleton]
  exact ⟨ceGapSys, ceGapSpec, ceGapU, ceGapX, ceGapSys_controllable, ceGapTraj, ceGapPE,
    ⟨ceGapSigma0, 0, 0, hBiFeas⟩, ⟨ceGapSigma0, ceGapS0, ceGapY0, ceGap_ceFeas⟩,
    hBiOpt, hCeOpt, by linarith⟩

end CertaintyEquivalenceAndBiLevel

/-! ### Section 3: Regularized Direct Covariance Steering SDP -/

section RegularizedCovarianceSdp

open scoped Matrix.Norms.Frobenius

variable {n m : Type*} [Fintype n] [Fintype m]

section
variable (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) (lam : ℝ)
  (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ)

/-- Objective function of the Frobenius-norm regularized direct data-driven covariance steering
SDP: $\bar{J}_{\Sigma,\lambda}(\Sigma, S, Y) = \bar{J}_\Sigma(\Sigma, Y) +
\lambda \sum_{k=0}^{N-1} \|\Pi_{W_0} S_k\|_F$. -/
noncomputable def regDirectCovSdpCost : ℝ :=
  directCovSdpCost spec u T Sigma Y +
    lam * ∑ k ∈ Finset.range spec.horizon, ‖dataNullspaceProj u x T * S k‖
/-- Definitional unfolding of `regDirectCovSdpCost`. -/
lemma regDirectCovSdpCost_def : regDirectCovSdpCost spec u x T lam Sigma S Y =
    directCovSdpCost spec u T Sigma Y +
      lam * ∑ k ∈ Finset.range spec.horizon, ‖dataNullspaceProj u x T * S k‖ := rfl

/-- Optimality predicate for the regularized direct data-driven covariance steering SDP. -/
noncomputable def IsRegDirectCovSdpOptimal [DecidableEq n] : Prop :=
  DirectCovSdpFeasible spec x T Sigma S Y ∧
    ∀ Sigma' S' Y', DirectCovSdpFeasible spec x T Sigma' S' Y' →
      regDirectCovSdpCost spec u x T lam Sigma S Y ≤ regDirectCovSdpCost spec u x T lam Sigma' S' Y'
/-- Definitional unfolding of `IsRegDirectCovSdpOptimal`. -/
lemma isRegDirectCovSdpOptimal_def [DecidableEq n] :
    IsRegDirectCovSdpOptimal spec u x T lam Sigma S Y = (DirectCovSdpFeasible spec x T Sigma S Y ∧
      ∀ Sigma' S' Y', DirectCovSdpFeasible spec x T Sigma' S' Y' →
        regDirectCovSdpCost spec u x T lam Sigma S Y ≤
          regDirectCovSdpCost spec u x T lam Sigma' S' Y') := rfl
/-- Characterization of `IsRegDirectCovSdpOptimal`. -/
@[grind =] lemma isRegDirectCovSdpOptimal_iff [DecidableEq n] :
    IsRegDirectCovSdpOptimal spec u x T lam Sigma S Y ↔ DirectCovSdpFeasible spec x T Sigma S Y ∧
      ∀ Sigma' S' Y', DirectCovSdpFeasible spec x T Sigma' S' Y' →
        regDirectCovSdpCost spec u x T lam Sigma S Y ≤
          regDirectCovSdpCost spec u x T lam Sigma' S' Y' := Iff.rfl

/-- Optimal value $\bar{J}_{\Sigma,\lambda}^*$ of the regularized direct data-driven covariance
steering SDP. -/
noncomputable def regDirectCovSdpOptVal [DecidableEq n] : ℝ :=
  sInf { c : ℝ | ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y ∧
    c = regDirectCovSdpCost spec u x T lam Sigma S Y }
/-- Definitional unfolding of `regDirectCovSdpOptVal`. -/
lemma regDirectCovSdpOptVal_def [DecidableEq n] : regDirectCovSdpOptVal spec u x T lam =
    sInf { c : ℝ | ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y ∧
      c = regDirectCovSdpCost spec u x T lam Sigma S Y } := rfl

end

/-- Zero-horizon evaluation of `regDirectCovSdpCost`. -/
@[simp, grind =] lemma regDirectCovSdpCost_zero_horizon (spec : CovarianceSteeringSpec n m)
    (hN : spec.horizon = 0) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) (lam : ℝ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    regDirectCovSdpCost spec u x T lam Sigma S Y = 0 := by simp [regDirectCovSdpCost_def, hN]

section
variable (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)

/-- Evaluation of `regDirectCovSdpCost` at regularization weight $\lambda = 0$. -/
@[simp, grind =] lemma regDirectCovSdpCost_zero_lam (Sigma : ℕ → Matrix n n ℝ)
    (S : ℕ → Matrix (Fin T) n ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    regDirectCovSdpCost spec u x T 0 Sigma S Y = directCovSdpCost spec u T Sigma Y := by
  simp [regDirectCovSdpCost_def]

/-- Coincidence of `regDirectCovSdpCost` with `directCovSdpCost` whenever $\Pi_{W_0} S_k = 0$
for all $0 \le k < N$. -/
theorem regDirectCovSdpCost_eq_of_nullspaceProj_eq_zero (lam : ℝ) (Sigma : ℕ → Matrix n n ℝ)
    (S : ℕ → Matrix (Fin T) n ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ)
    (hNull : ∀ k < spec.horizon, dataNullspaceProj u x T * S k = 0) :
    regDirectCovSdpCost spec u x T lam Sigma S Y = directCovSdpCost spec u T Sigma Y := by
  rw [regDirectCovSdpCost_def, Finset.sum_eq_zero fun k hk => by
    rw [hNull k (Finset.mem_range.mp hk), norm_zero], mul_zero, add_zero]

/-- Explicit square-root Frobenius-norm representation of `regDirectCovSdpCost`. -/
theorem regDirectCovSdpCost_eq_sqrt (lam : ℝ) (Sigma : ℕ → Matrix n n ℝ)
    (S : ℕ → Matrix (Fin T) n ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    regDirectCovSdpCost spec u x T lam Sigma S Y = directCovSdpCost spec u T Sigma Y +
      lam * ∑ k ∈ Finset.range spec.horizon,
        √(∑ i : Fin T, ∑ j : n, (dataNullspaceProj u x T * S k) i j ^ 2) := by
  rw [regDirectCovSdpCost_def]; congr 2; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Global convexity of the regularized objective `regDirectCovSdpCost` for any $\lambda \ge 0$. -/
theorem convexOn_regDirectCovSdpCost {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ
      (fun p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) =>
        regDirectCovSdpCost spec u x T lam p.1 p.2.1 p.2.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ {a b} ha hb _ => ?_⟩
  change regDirectCovSdpCost spec u x T lam (a • p₁.1 + b • p₂.1)
      (a • p₁.2.1 + b • p₂.2.1) (a • p₁.2.2 + b • p₂.2.2) ≤
    a * regDirectCovSdpCost spec u x T lam p₁.1 p₁.2.1 p₁.2.2 +
      b * regDirectCovSdpCost spec u x T lam p₂.1 p₂.2.1 p₂.2.2
  simp only [regDirectCovSdpCost_def, Pi.add_apply, Pi.smul_apply]
  rw [directCovSdpCost_add, directCovSdpCost_smul, directCovSdpCost_smul]
  have hPen : ∑ k ∈ Finset.range spec.horizon,
      ‖dataNullspaceProj u x T * (a • p₁.2.1 k + b • p₂.2.1 k)‖ ≤
      a * ∑ k ∈ Finset.range spec.horizon, ‖dataNullspaceProj u x T * p₁.2.1 k‖ +
        b * ∑ k ∈ Finset.range spec.horizon, ‖dataNullspaceProj u x T * p₂.2.1 k‖ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  linarith [mul_le_mul_of_nonneg_left hPen hlam]

/-- Convexity of the regularized SDP objective `regDirectCovSdpCost` restricted to the feasible
set `DirectCovSdpFeasible` for any $\lambda \ge 0$. -/
theorem convexOn_regDirectCovSdpCost_feasible [DecidableEq n] {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) |
        DirectCovSdpFeasible spec x T p.1 p.2.1 p.2.2 }
      (fun p => regDirectCovSdpCost spec u x T lam p.1 p.2.1 p.2.2) :=
  ⟨convex_directCovSdpFeasible spec x T, fun p₁ _ p₂ _ {_ _} ha hb hab =>
    (convexOn_regDirectCovSdpCost spec u x T hlam).2 (Set.mem_univ p₁) (Set.mem_univ p₂) ha hb hab⟩

/-- Recovery of the unregularized direct SDP optimal value at $\lambda = 0$:
`regDirectCovSdpOptVal spec u x T 0 = directCovSdpOptVal spec u x T`. -/
@[simp] theorem regDirectCovSdpOptVal_zero [DecidableEq n] :
    regDirectCovSdpOptVal spec u x T 0 = directCovSdpOptVal spec u x T := by
  simp [regDirectCovSdpOptVal_def, directCovSdpOptVal_def]

end

/-- Nonnegativity of `regDirectCovSdpCost` along any feasible SDP trajectory when
$\lambda \ge 0$. -/
theorem regDirectCovSdpCost_nonneg_of_feasible [DecidableEq n] {spec : CovarianceSteeringSpec n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {Sigma : ℕ → Matrix n n ℝ} {S : ℕ → Matrix (Fin T) n ℝ} {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (h : DirectCovSdpFeasible spec x T Sigma S Y) :
    0 ≤ regDirectCovSdpCost spec u x T lam Sigma S Y :=
  add_nonneg (directCovSdpCost_nonneg_of_feasible h)
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ => norm_nonneg _))

section
variable (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)

/-- Monotonicity of `regDirectCovSdpOptVal` in $\lambda$: for $0 \le \lambda_1 \le \lambda_2$,
when `DirectCovSdpFeasible` is nonempty,
$\bar{J}_{\Sigma,\lambda_1}^* \le \bar{J}_{\Sigma,\lambda_2}^*$. -/
theorem regDirectCovSdpOptVal_mono [DecidableEq n] {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hle : lam₁ ≤ lam₂) (hne : ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y) :
    regDirectCovSdpOptVal spec u x T lam₁ ≤ regDirectCovSdpOptVal spec u x T lam₂ := by
  have hB : BddBelow { c : ℝ | ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y ∧
      c = regDirectCovSdpCost spec u x T lam₁ Sigma S Y } :=
    ⟨0, by rintro c ⟨_, _, _, h, rfl⟩; exact regDirectCovSdpCost_nonneg_of_feasible hlam₁ h⟩
  obtain ⟨Sigma₀, S₀, Y₀, h₀⟩ := hne
  rw [regDirectCovSdpOptVal_def, regDirectCovSdpOptVal_def]
  refine le_csInf ⟨regDirectCovSdpCost spec u x T lam₂ Sigma₀ S₀ Y₀, Sigma₀, S₀, Y₀, h₀, rfl⟩
    fun c ⟨Sigma, S, Y, hFeas, hc⟩ => (csInf_le hB ⟨Sigma, S, Y, hFeas, rfl⟩).trans (hc ▸ by
      rw [regDirectCovSdpCost_def, regDirectCovSdpCost_def]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hle
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)) _)

/-- Lower bound relating the unregularized and regularized direct SDP optimal values:
for any $\lambda \ge 0$, when `DirectCovSdpFeasible` is nonempty,
$\bar{J}_{\Sigma,\mathrm{direct}}^* \le \bar{J}_{\Sigma,\lambda}^*$. -/
theorem directCovSdpOptVal_le_regDirectCovSdpOptVal [DecidableEq n] {lam : ℝ} (hlam : 0 ≤ lam)
    (hne : ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y) :
    directCovSdpOptVal spec u x T ≤ regDirectCovSdpOptVal spec u x T lam := by
  rw [← regDirectCovSdpOptVal_zero spec u x T]
  exact regDirectCovSdpOptVal_mono spec u x T le_rfl hlam hne

/-- Upper bound relating the regularized and certainty-equivalence direct SDP optimal values:
for every $\lambda \in \mathbb{R}$, when `CeDirectCovSdpFeasible` is nonempty,
$\bar{J}_{\Sigma,\lambda}^* \le \bar{J}_{\Sigma,\mathrm{CE}}^*$. -/
theorem regDirectCovSdpOptVal_le_ceDirectCovSdpOptVal [DecidableEq n] (lam : ℝ)
    (hne : ∃ Sigma S Y, CeDirectCovSdpFeasible spec u x T Sigma S Y) :
    regDirectCovSdpOptVal spec u x T lam ≤ ceDirectCovSdpOptVal spec u x T := by
  obtain ⟨Sigma₀, S₀, Y₀, h₀⟩ := hne
  have hne_ce : { c : ℝ | ∃ Sigma S Y, CeDirectCovSdpFeasible spec u x T Sigma S Y ∧
      c = directCovSdpCost spec u T Sigma Y }.Nonempty :=
    ⟨directCovSdpCost spec u T Sigma₀ Y₀, Sigma₀, S₀, Y₀, h₀, rfl⟩
  rw [regDirectCovSdpOptVal_def, ceDirectCovSdpOptVal_def]
  set Sreg := { c : ℝ | ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y ∧
    c = regDirectCovSdpCost spec u x T lam Sigma S Y }
  by_cases hB : BddBelow Sreg
  · exact le_csInf hne_ce fun c ⟨Sigma, S, Y, hCe, hc⟩ => csInf_le hB ⟨Sigma, S, Y, hCe.1,
      hc.trans
        (regDirectCovSdpCost_eq_of_nullspaceProj_eq_zero spec u x T lam Sigma S Y hCe.2).symm⟩
  · rw [Real.sInf_of_not_bddBelow hB]
    exact le_csInf hne_ce fun c ⟨_, _, _, hCe, hc⟩ =>
      hc ▸ directCovSdpCost_nonneg_of_feasible hCe.1

end

/-- Equality of optimal values between the regularized direct SDP and the certainty-equivalence
direct SDP along LTI trajectory data for every $\lambda \ge 0$:
$\bar{J}_{\Sigma,\lambda}^* = \bar{J}_{\Sigma,\mathrm{CE}}^*$ whenever
`DirectCovSdpFeasible` is nonempty. -/
theorem regDirectCovSdpOptVal_eq_ceDirectCovSdpOptVal [DecidableEq n] {sys : LtiSystem n m}
    (spec : CovarianceSteeringSpec n m) {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : IsLtiTrajectoryData sys u x T) {lam : ℝ} (hlam : 0 ≤ lam)
    (hne : ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y) :
    regDirectCovSdpOptVal spec u x T lam = ceDirectCovSdpOptVal spec u x T := by
  obtain ⟨Sigma₀, S₀, Y₀, h₀⟩ := hne
  obtain ⟨hCe₀, _⟩ := directCovSdpFeasible_proj_to_ce hx h₀
  refine le_antisymm
    (regDirectCovSdpOptVal_le_ceDirectCovSdpOptVal spec u x T lam ⟨Sigma₀, _, _, hCe₀⟩) ?_
  rw [← directCovSdpOptVal_eq_ceDirectCovSdpOptVal spec hx ⟨Sigma₀, S₀, Y₀, h₀⟩]
  exact directCovSdpOptVal_le_regDirectCovSdpOptVal spec u x T hlam ⟨Sigma₀, S₀, Y₀, h₀⟩

/-- Exactness criterion for regularization: if $(\Sigma, S, Y)$ is optimal for the regularized
direct SDP and satisfies $\Pi_{W_0} S_k = 0$ for all $0 \le k < N$, then $(\Sigma, S, Y)$ is
optimal for the certainty-equivalence direct SDP. -/
theorem isCeDirectCovSdpOptimal_of_isRegDirectCovSdpOptimal [DecidableEq n]
    {spec : CovarianceSteeringSpec n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ} {lam : ℝ}
    {Sigma : ℕ → Matrix n n ℝ} {S : ℕ → Matrix (Fin T) n ℝ} {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hOpt : IsRegDirectCovSdpOptimal spec u x T lam Sigma S Y)
    (hNull : ∀ k < spec.horizon, dataNullspaceProj u x T * S k = 0) :
    IsCeDirectCovSdpOptimal spec u x T Sigma S Y := by
  refine ⟨⟨hOpt.1, hNull⟩, fun Sigma' S' Y' hCe' => ?_⟩
  rw [← regDirectCovSdpCost_eq_of_nullspaceProj_eq_zero spec u x T lam Sigma S Y hNull,
    ← regDirectCovSdpCost_eq_of_nullspaceProj_eq_zero spec u x T lam Sigma' S' Y' hCe'.2]
  exact hOpt.2 Sigma' S' Y' hCe'.1

/-- Equivalence between regularized direct SDP optimality and certainty-equivalence direct SDP
optimality along LTI trajectory data for any strictly positive regularization weight
$\lambda > 0$. -/
theorem isRegDirectCovSdpOptimal_iff_isCeDirectCovSdpOptimal [DecidableEq n]
    {sys : LtiSystem n m} (spec : CovarianceSteeringSpec n m) {u : ℕ → m → ℝ}
    {x : ℕ → n → ℝ} {T : ℕ} (hx : IsLtiTrajectoryData sys u x T)
    {lam : ℝ} (hlam : 0 < lam)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    IsRegDirectCovSdpOptimal spec u x T lam Sigma S Y ↔
      IsCeDirectCovSdpOptimal spec u x T Sigma S Y := by
  constructor
  · intro hReg
    obtain ⟨hCe', hCost'⟩ := directCovSdpFeasible_proj_to_ce hx hReg.1
    have hle := hReg.2 Sigma _ _ hCe'.1
    rw [regDirectCovSdpCost_eq_of_nullspaceProj_eq_zero spec u x T lam Sigma _ _ hCe'.2,
      hCost', regDirectCovSdpCost_def] at hle
    have hmul_le : lam * ∑ k ∈ Finset.range spec.horizon, ‖dataNullspaceProj u x T * S k‖ ≤ 0 := by
      linarith
    have hsum_le : ∑ k ∈ Finset.range spec.horizon, ‖dataNullspaceProj u x T * S k‖ ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul_le hlam
    have hsum_eq : ∑ k ∈ Finset.range spec.horizon, ‖dataNullspaceProj u x T * S k‖ = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hNull : ∀ k < spec.horizon, dataNullspaceProj u x T * S k = 0 := fun k hk =>
      norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).mp
        hsum_eq k (Finset.mem_range.mpr hk))
    exact isCeDirectCovSdpOptimal_of_isRegDirectCovSdpOptimal hReg hNull
  · intro hCe
    refine ⟨hCe.1.1, fun Sigma' S' Y' hFeas' => ?_⟩
    obtain ⟨hCe', hCost'⟩ := directCovSdpFeasible_proj_to_ce hx hFeas'
    rw [regDirectCovSdpCost_eq_of_nullspaceProj_eq_zero spec u x T lam Sigma S Y hCe.1.2,
      regDirectCovSdpCost_def]
    calc
      directCovSdpCost spec u T Sigma Y ≤ directCovSdpCost spec u T Sigma' _ :=
        hCe.2 Sigma' _ _ hCe'
      _ = directCovSdpCost spec u T Sigma' Y' := hCost'
      _ ≤ directCovSdpCost spec u T Sigma' Y' +
          lam * ∑ k ∈ Finset.range spec.horizon, ‖dataNullspaceProj u x T * S' k‖ :=
        le_add_of_nonneg_right (mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-- Non-vacuity benchmark witness on a controllable LTI system: `IsRegDirectCovSdpOptimal` and
`IsCeDirectCovSdpOptimal` are jointly inhabited on a non-degenerate finite-horizon covariance
steering instance for every $\lambda \ge 0$. -/
theorem exists_regDirectCovSdpOptimal_witness :
    ∃ (sys : LtiSystem (Fin 1) (Fin 1)) (spec : CovarianceSteeringSpec (Fin 1) (Fin 1))
      (u : ℕ → Fin 1 → ℝ) (x : ℕ → Fin 1 → ℝ)
      (Sigma : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (S : ℕ → Matrix (Fin 3) (Fin 1) ℝ)
      (Y : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      Matrix.IsControllable sys.A sys.B ∧ IsLtiTrajectoryData sys u x 3 ∧
      Dynamics.IsPersistentlyExciting u 3 (Fintype.card (Fin 1) + 1) ∧
      IsCeDirectCovSdpOptimal spec u x 3 Sigma S Y ∧
      ∀ lam : ℝ, 0 ≤ lam → IsRegDirectCovSdpOptimal spec u x 3 lam Sigma S Y := by
  have hRegOpt : ∀ lam : ℝ, 0 ≤ lam →
      IsRegDirectCovSdpOptimal ceGapSpec ceGapU ceGapX 3 lam ceGapSigma0 ceGapS0 ceGapY0 := by
    intro lam hlam
    refine ⟨ceGap_ceFeas.1, fun Sigma' S' Y' hFeas' => ?_⟩
    rw [regDirectCovSdpCost_eq_of_nullspaceProj_eq_zero ceGapSpec ceGapU ceGapX 3 lam
        ceGapSigma0 ceGapS0 ceGapY0 ceGap_ceFeas.2,
      ceGap_dirCost ceGapSigma0 ceGapS0 ceGapY0 ceGap_ceFeas.1,
      regDirectCovSdpCost_def, ceGap_dirCost Sigma' S' Y' hFeas']
    exact le_add_of_nonneg_right (mul_nonneg hlam (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  exact ⟨ceGapSys, ceGapSpec, ceGapU, ceGapX, ceGapSigma0, ceGapS0, ceGapY0,
    ceGapSys_controllable, ceGapTraj, ceGapPE,
    isCeDirectCovSdpOptimal_of_isRegDirectCovSdpOptimal (hRegOpt 0 le_rfl) ceGap_ceFeas.2, hRegOpt⟩

end RegularizedCovarianceSdp

end Papers.arxiv_2303_17675
