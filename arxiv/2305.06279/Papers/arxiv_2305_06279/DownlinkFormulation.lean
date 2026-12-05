module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie
   Mao, Chunxiao Jiang, Meixia Tao, "Vertical Federated Learning over Cloud-RAN: Convergence
   Analysis and System Optimization", arXiv:2305.06279 (v1), https://arxiv.org/abs/2305.06279.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2305_06279.ZeroForcing

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.RelativeLogDet
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Downlink Fronthaul-Aware Formulation, Capacity Linearization, and Source Discrepancies

Formalizes Problem `(39)` (`\eqref{prob: downlink optimization1}`), Lemma 2 and the linearized
capacity majorant `(40)`–`(41)` (`\eqref{eq: convex constraint}`, `\eqref{eq: optimal sigma}`),
and explicit counterexamples to the source errors in Eqs. `(42)`–`(45)` from Section IV.B.2
(`cran4vfl.tex:836–918`) of Yuanming Shi, Shuhao Xia, Yong Zhou,
Yijie Mao, Chunxiao Jiang, and Meixia Tao, *Vertical Federated Learning over Cloud-RAN:
Convergence Analysis and System Optimization*, `arXiv:2305.06279v1`, under standard Lean axioms.

## Main declarations

- **Problem `(39)`**: `downlinkOptProb1Obj`, `downlinkOptProb1Obj_nonneg`,
  `downlinkOptProb1Obj_eq_two_mul_sum_downlinkNoiseVar`, `downlinkJointCap_raw`,
  `downlinkJointCap_raw_eq_downlinkJointCap`, `downlinkJointCap_raw_eq_sub_log`,
  `isPosDiag_iff_exists_blockDiagonal`, `downlinkOptProb1Feasible`,
  `downlinkOptProb1Feasible_of_perServerCapSum`.
- **Lemma 2 and Eqs. `(40)`–`(41)`**: `lemma2_log_det_le`, `lemma2_log_det_le_prod`,
  `lemma2_log_det_eq_iff`, `lemma2_log_det_eq_iff_prod`, `downlinkCapMajorant`,
  `downlinkJointCap_raw_le_majorant_sub_card`, `downlinkJointCap_raw_le_of_majorant_le`,
  `downlinkJointCap_raw_eq_majorant_sub_card_iff`, `downlinkCapMajorant_eq_at_optimal_sigma`,
  `convexOn_re_dotProduct_mulVec`, `convexOn_downlinkCapMajorant`,
  `strictConvexOn_downlinkCapMajorant_right`.
- **Source discrepancy counterexamples**: `downlinkOmittedNoiseObj`,
  `downlinkOmittedNoiseObj_eq_sum`,
  `downlinkOmittedNoiseObj_eq_prob1Obj_zero`, `exists_counterexample_omitted_sigmaZSq_inequivalent`,
  `exists_counterexample_omitted_sigmaZSq_fixedQ_disjoint`,
  `exists_counterexample_downlink_obj_not_convex_in_u`, `downlinkProb45UnconstrainedFeasible`,
  `downlinkProb44Feasible`, `exists_counterexample_prob45_breaks_capacity_and_infeasible`.

## Formalization Notes

1. Eqs. `(42)`–`(45)` (`cran4vfl.tex:874, 888, 901, 911`) omit additive thermal noise variance
   `\sigma_z^2` from `(39)`; `exists_counterexample_omitted_sigmaZSq_inequivalent` and
   `exists_counterexample_omitted_sigmaZSq_fixedQ_disjoint` show this alters minimizers.
2. `cran4vfl.tex:848, 896, 917` claims `(39)`/`(43)`/`(45)` are convex in vector `u`;
   `exists_counterexample_downlink_obj_not_convex_in_u` refutes this even for `K = M = N = 1`
   on `{u | 0 < Re(h^H u)}` inside the power ball.
3. Subproblem `(45)` (`cran4vfl.tex:909–915`) omits capacity constraint `(40)`;
   `exists_counterexample_prob45_breaks_capacity_and_infeasible` shows its minimizer breaks both
   `(39)` and `(40)` and makes the next `(44)` subproblem infeasible.
-/

public section

namespace Papers.arxiv_2305_06279

open Matrix
open scoped ComplexOrder MatrixOrder

/-! ### Private Helpers -/

section Helpers

private theorem re_det_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ}
    (hQ : Q.PosDef) : 0 < Q.det.re :=
  (Complex.pos_iff.mp hQ.det_pos).1

private theorem re_dotProduct_mulVec_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (x : ι → ℂ) : 0 ≤ (star x ⬝ᵥ A *ᵥ x).re := by
  simpa only [Complex.zero_re] using Complex.re_le_re (hA.dotProduct_mulVec_nonneg x)

private theorem trace_mul_vecMulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    (A * vecMulVec u (star u)).trace = star u ⬝ᵥ A *ᵥ u := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem re_dotProduct_vecMulVec_mulVec {ι : Type*} [Fintype ι] (h u : ι → ℂ) :
    (star u ⬝ᵥ vecMulVec h (star h) *ᵥ u).re = ‖star h ⬝ᵥ u‖ ^ 2 := by
  have h1 : star u ⬝ᵥ vecMulVec h (star h) *ᵥ u = star (star h ⬝ᵥ u) * (star h ⬝ᵥ u) := by
    simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]


private theorem isPosDiag_finOneProdOne_iff (Q : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
    IsPosDiag Q ↔ 0 < (Q (0, 0) (0, 0)).re ∧ (Q (0, 0) (0, 0)).im = 0 := by
  rw [isPosDiag_complex_iff]
  exact ⟨fun ⟨h1, _⟩ ↦ h1 (0, 0), fun h0 ↦ ⟨fun i ↦ by simpa [Subsingleton.elim i (0, 0)] using h0,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩⟩

private theorem det_finOneProdOne (A : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
    A.det = A (0, 0) (0, 0) := by
  let e : Fin 1 × Fin 1 ≃ Fin 1 := ⟨fun _ ↦ 0, fun _ ↦ (0, 0),
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_unique]; rfl

private theorem trace_finOneProdOne (A : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
    A.trace = A (0, 0) (0, 0) := by simp [Matrix.trace, Fintype.sum_prod_type]

private theorem vecNormSq_finOneProdOne (u : Fin 1 × Fin 1 → ℂ) :
    vecNormSq u = ‖u (0, 0)‖ ^ 2 := by simp [vecNormSq_def, Fintype.sum_prod_type]

private theorem dotProduct_finOneProdOne (u v : Fin 1 × Fin 1 → ℂ) :
    u ⬝ᵥ v = u (0, 0) * v (0, 0) := by simp [dotProduct, Fintype.sum_prod_type]

private theorem mulVec_finOneProdOne (A : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
    (v : Fin 1 × Fin 1 → ℂ) (p : Fin 1 × Fin 1) : (A *ᵥ v) p = A p (0, 0) * v (0, 0) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type]

end Helpers

/-! ### Problem (39): Downlink Optimization Formulation and Fischer Comparison -/

section Problem39

variable {K M N : ℕ}

/-- Objective function of downlink optimization problem `\eqref{prob: downlink optimization1}`
(`cran4vfl.tex:840`). -/
noncomputable def downlinkOptProb1Obj (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) : ℝ :=
  ∑ k : Fin K, (Phi2 k / ‖star (h_DL k) ⬝ᵥ u‖ ^ 2) *
    (sigmaZSq + (star (h_DL k) ⬝ᵥ Q_DL *ᵥ h_DL k).re)

theorem downlinkOptProb1Obj_def (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ) :
    downlinkOptProb1Obj Phi2 sigmaZSq h_DL u = fun Q_DL ↦ ∑ k : Fin K,
      (Phi2 k / ‖star (h_DL k) ⬝ᵥ u‖ ^ 2) * (sigmaZSq + (star (h_DL k) ⬝ᵥ Q_DL *ᵥ h_DL k).re) :=
  by rfl

@[simp, grind =]
theorem downlinkOptProb1Obj_apply (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q_DL = ∑ k : Fin K,
      (Phi2 k / ‖star (h_DL k) ⬝ᵥ u‖ ^ 2) * (sigmaZSq + (star (h_DL k) ⬝ᵥ Q_DL *ᵥ h_DL k).re) :=
  by rfl

/-- Nonnegativity of `downlinkOptProb1Obj` when `Φ_2 ≥ 0`, `σ_z² ≥ 0`, and `Q_DL ⪰ 0`. -/
theorem downlinkOptProb1Obj_nonneg {Phi2 : Fin K → ℝ} (hPhi : ∀ k, 0 ≤ Phi2 k)
    {sigmaZSq : ℝ} (hσ : 0 ≤ sigmaZSq) (h_DL : Fin K → Fin M × Fin N → ℂ)
    (u : Fin M × Fin N → ℂ) {Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hQ : Q_DL.PosSemidef) : 0 ≤ downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q_DL :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (hPhi k) (sq_nonneg _))
    (add_nonneg hσ (re_dotProduct_mulVec_nonneg hQ (h_DL k)))

/-- Under zero-forcing scalars `zfDownlinkScalar`, `downlinkOptProb1Obj` equals
`2 * ∑ k, Φ_{2,k} * downlinkNoiseVar (zfDownlinkScalar u (h_DL k)) σ_z² (h_DL k) Q_DL`. -/
theorem downlinkOptProb1Obj_eq_two_mul_sum_downlinkNoiseVar (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ)
    (hne : ∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q_DL = 2 * ∑ k : Fin K,
      Phi2 k * downlinkNoiseVar (zfDownlinkScalar u (h_DL k)) sigmaZSq (h_DL k) Q_DL := by
  rw [downlinkOptProb1Obj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [downlinkNoiseVar_def, norm_sq_zfDownlinkScalar (hne k)]; ring

/-- Stacked downlink compression capacity `log (|u uᴴ + Q_DL| / |Q_DL|)` in matrix form. -/
noncomputable def downlinkJointCap_raw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (Q_DL : Matrix ι ι ℂ) : ℝ :=
  Real.log ((vecMulVec u (star u) + Q_DL).det.re / Q_DL.det.re)

theorem downlinkJointCap_raw_def {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) :
    downlinkJointCap_raw u = fun Q_DL ↦
      Real.log ((vecMulVec u (star u) + Q_DL).det.re / Q_DL.det.re) := by rfl

@[simp, grind =]
theorem downlinkJointCap_raw_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (Q_DL : Matrix ι ι ℂ) : downlinkJointCap_raw u Q_DL =
      Real.log ((vecMulVec u (star u) + Q_DL).det.re / Q_DL.det.re) := by rfl

/-- Bridges `downlinkJointCap_raw` to `CloudRAN.downlinkJointCap` under RRH stacking. -/
theorem downlinkJointCap_raw_eq_downlinkJointCap (u : Fin M × Fin N → ℂ)
    (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    downlinkJointCap_raw u (Matrix.blockDiagonal Q_n) = downlinkJointCap (unstackVec u) Q_n := by
  rw [downlinkJointCap_raw_apply, downlinkJointCap_def, stackVec_unstackVec]

/-- Rewrites `downlinkJointCap_raw` as `log |u uᴴ + Q_DL| - log |Q_DL|` for `Q_DL.PosDef`. -/
theorem downlinkJointCap_raw_eq_sub_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) {Q_DL : Matrix ι ι ℂ} (hQ : Q_DL.PosDef) :
    downlinkJointCap_raw u Q_DL =
      Real.log (vecMulVec u (star u) + Q_DL).det.re - Real.log Q_DL.det.re := by
  have hΩ : (vecMulVec u (star u) + Q_DL).PosDef :=
    hQ.posSemidef_add (Matrix.posSemidef_vecMulVec_self_star u)
  rw [downlinkJointCap_raw_apply,
    Real.log_div (re_det_pos_of_posDef hΩ).ne' (re_det_pos_of_posDef hQ).ne']

/-- A matrix on `Fin M × Fin N` is `IsPosDiag` iff it is block-diagonal with `IsPosDiag` blocks. -/
theorem isPosDiag_iff_exists_blockDiagonal (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    IsPosDiag Q_DL ↔ ∃ Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ,
      (∀ n, IsPosDiag (Q_n n)) ∧ Q_DL = Matrix.blockDiagonal Q_n := by
  constructor
  · intro hQ
    refine ⟨fun n ↦ Q_DL.submatrix (·, n) (·, n), fun n ↦ (isPosDiag_iff _).mpr
      ⟨fun m ↦ hQ.diag_pos (m, n),
       fun _ _ hm ↦ hQ.offDiag_eq_zero (fun h ↦ hm (congrArg Prod.fst h))⟩, ?_⟩
    ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩; rw [Matrix.blockDiagonal_apply]
    split_ifs with hn
    · subst hn; rfl
    · exact hQ.offDiag_eq_zero (fun h ↦ hn (congrArg Prod.snd h))
  · rintro ⟨Q_n, hQ, rfl⟩; exact IsPosDiag.blockDiagonal hQ

/-- Feasible set of problem `(39)` (`\eqref{prob: downlink optimization1}`). -/
def downlinkOptProb1Feasible (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ) :
    Set ((Fin M × Fin N → ℂ) × Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :=
  {p | (∀ k, star (h_DL k) ⬝ᵥ p.1 ≠ 0) ∧ downlinkJointCap_raw p.1 p.2 ≤ C ∧
    IsPosDiag p.2 ∧ vecNormSq p.1 + p.2.trace.re ≤ P_DL}

theorem downlinkOptProb1Feasible_def (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ) :
    downlinkOptProb1Feasible h_DL C P_DL =
      {p | (∀ k, star (h_DL k) ⬝ᵥ p.1 ≠ 0) ∧ downlinkJointCap_raw p.1 p.2 ≤ C ∧
        IsPosDiag p.2 ∧ vecNormSq p.1 + p.2.trace.re ≤ P_DL} := by rfl

theorem mem_downlinkOptProb1Feasible_iff (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ)
    (u : Fin M × Fin N → ℂ) (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    (u, Q_DL) ∈ downlinkOptProb1Feasible h_DL C P_DL ↔
      (∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) ∧ downlinkJointCap_raw u Q_DL ≤ C ∧
        IsPosDiag Q_DL ∧ vecNormSq u + Q_DL.trace.re ≤ P_DL := by rfl

/-- By Fischer's inequality (`downlinkJointCap_le_perServerCapSum`), per-RRH capacity sum
`downlinkPerServerCapSum ≤ C` implies `(39)` feasibility when `Q_DL = blockDiagonal Q_n`. -/
theorem downlinkOptProb1Feasible_of_perServerCapSum (h_DL : Fin K → Fin M × Fin N → ℂ)
    {C P_DL : ℝ} (u : Fin M × Fin N → ℂ) {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ}
    (hne : ∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) (hQ : ∀ n, IsPosDiag (Q_n n))
    (hcap : downlinkPerServerCapSum (unstackVec u) Q_n ≤ C)
    (hpow : vecNormSq u + (Matrix.blockDiagonal Q_n).trace.re ≤ P_DL) :
    (u, Matrix.blockDiagonal Q_n) ∈ downlinkOptProb1Feasible h_DL C P_DL := by
  refine ⟨hne, ?_, IsPosDiag.blockDiagonal hQ, hpow⟩
  rw [downlinkJointCap_raw_eq_downlinkJointCap]
  exact (downlinkJointCap_le_perServerCapSum (unstackVec u) hQ).trans hcap

end Problem39

/-! ### Lemma 2 and Eqs. (40)–(41) Capacity Linearization -/

section Lemma2AndEq40

/-- **Lemma 2 (`cran4vfl.tex:853–859`, inequality)**. -/
theorem lemma2_log_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Omega Sigma_mat : Matrix ι ι ℂ} (hSigma : Sigma_mat.PosDef) (hOmega : Omega.PosDef) :
    Real.log Omega.det.re ≤
      Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * Omega).trace.re - Fintype.card ι :=
  Matrix.log_re_det_le_add_re_trace_inv_mul_sub_card hSigma hOmega

/-- **Lemma 2 (`MN` specialization)** on `Fin M × Fin N` (`cran4vfl.tex:863`). -/
theorem lemma2_log_det_le_prod {M N : ℕ}
    {Omega Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hSigma : Sigma_mat.PosDef) (hOmega : Omega.PosDef) : Real.log Omega.det.re ≤
      Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * Omega).trace.re - (M * N : ℕ) := by
  simpa [Fintype.card_prod, Fintype.card_fin] using lemma2_log_det_le hSigma hOmega

/-- **Lemma 2 (`cran4vfl.tex:853–859`, equality iff)**. -/
theorem lemma2_log_det_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Omega Sigma_mat : Matrix ι ι ℂ} (hSigma : Sigma_mat.PosDef) (hOmega : Omega.PosDef) :
    Real.log Omega.det.re =
        Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * Omega).trace.re - Fintype.card ι ↔
      Sigma_mat = Omega :=
  Matrix.log_re_det_eq_add_re_trace_inv_mul_sub_card_iff hSigma hOmega

/-- **Lemma 2 (`MN` equality iff)** on `Fin M × Fin N`. -/
theorem lemma2_log_det_eq_iff_prod {M N : ℕ}
    {Omega Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hSigma : Sigma_mat.PosDef) (hOmega : Omega.PosDef) : Real.log Omega.det.re =
      Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * Omega).trace.re - (M * N : ℕ) ↔
      Sigma_mat = Omega := by
  simpa [Fintype.card_prod, Fintype.card_fin] using lemma2_log_det_eq_iff hSigma hOmega

/-- Linearized capacity majorant `\eqref{eq: convex constraint}` (`cran4vfl.tex:863`). -/
noncomputable def downlinkCapMajorant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (Q_DL Sigma_mat : Matrix ι ι ℂ) : ℝ :=
  Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * (vecMulVec u (star u) + Q_DL)).trace.re -
    Real.log Q_DL.det.re

theorem downlinkCapMajorant_def {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) :
    downlinkCapMajorant u = fun Q_DL Sigma_mat ↦ Real.log Sigma_mat.det.re +
      (Sigma_mat⁻¹ * (vecMulVec u (star u) + Q_DL)).trace.re - Real.log Q_DL.det.re := by rfl

@[simp, grind =]
theorem downlinkCapMajorant_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (Q_DL Sigma_mat : Matrix ι ι ℂ) : downlinkCapMajorant u Q_DL Sigma_mat =
      Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * (vecMulVec u (star u) + Q_DL)).trace.re -
        Real.log Q_DL.det.re := by rfl

/-- **Inner approximation (`cran4vfl.tex:865`)**. -/
theorem downlinkJointCap_raw_le_majorant_sub_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) {Q_DL Sigma_mat : Matrix ι ι ℂ} (hQ : Q_DL.PosDef) (hSigma : Sigma_mat.PosDef) :
    downlinkJointCap_raw u Q_DL ≤ downlinkCapMajorant u Q_DL Sigma_mat - Fintype.card ι := by
  have hΩ : (vecMulVec u (star u) + Q_DL).PosDef :=
    hQ.posSemidef_add (Matrix.posSemidef_vecMulVec_self_star u)
  rw [downlinkJointCap_raw_eq_sub_log u hQ, downlinkCapMajorant_apply]
  linarith [lemma2_log_det_le hSigma hΩ]

/-- Satisfying `(40)` implies the exact capacity constraint `downlinkJointCap_raw u Q_DL ≤ C`. -/
theorem downlinkJointCap_raw_le_of_majorant_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℂ} {Q_DL Sigma_mat : Matrix ι ι ℂ} {C : ℝ} (hQ : Q_DL.PosDef)
    (hSigma : Sigma_mat.PosDef) (hmaj : downlinkCapMajorant u Q_DL Sigma_mat ≤ C + Fintype.card ι) :
    downlinkJointCap_raw u Q_DL ≤ C := by
  linarith [downlinkJointCap_raw_le_majorant_sub_card u hQ hSigma]

/-- **Tightness (`\eqref{eq: optimal sigma}`, `cran4vfl.tex:866–869`)**: equality holds iff
`Σ = u uᴴ + Q_DL`. -/
theorem downlinkJointCap_raw_eq_majorant_sub_card_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) {Q_DL Sigma_mat : Matrix ι ι ℂ} (hQ : Q_DL.PosDef) (hSigma : Sigma_mat.PosDef) :
    downlinkJointCap_raw u Q_DL = downlinkCapMajorant u Q_DL Sigma_mat - Fintype.card ι ↔
      Sigma_mat = vecMulVec u (star u) + Q_DL := by
  have hΩ : (vecMulVec u (star u) + Q_DL).PosDef :=
    hQ.posSemidef_add (Matrix.posSemidef_vecMulVec_self_star u)
  rw [downlinkJointCap_raw_eq_sub_log u hQ, downlinkCapMajorant_apply,
    ← lemma2_log_det_eq_iff hSigma hΩ]
  constructor <;> intro h <;> linarith

/-- Setting `Σ = u uᴴ + Q_DL` achieves exact capacity equality in `(40)`. -/
theorem downlinkCapMajorant_eq_at_optimal_sigma {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) {Q_DL : Matrix ι ι ℂ} (hQ : Q_DL.PosDef) :
    downlinkCapMajorant u Q_DL (vecMulVec u (star u) + Q_DL) =
      downlinkJointCap_raw u Q_DL + Fintype.card ι := by
  have hΩ : (vecMulVec u (star u) + Q_DL).PosDef :=
    hQ.posSemidef_add (Matrix.posSemidef_vecMulVec_self_star u)
  linarith [(downlinkJointCap_raw_eq_majorant_sub_card_iff u hQ hΩ).mpr rfl]

/-- For positive semidefinite Hermitian `A`, `u ↦ Re(uᴴ A u)` is convex on `ι → ℂ`. -/
theorem convexOn_re_dotProduct_mulVec {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : ConvexOn ℝ Set.univ (fun u : ι → ℂ ↦ (star u ⬝ᵥ A *ᵥ u).re) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm (u v : ι → ℂ) : (star u ⬝ᵥ A *ᵥ v).re = (star v ⬝ᵥ A *ᵥ u).re := by
    have hst : star (star u ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ u := by
      calc star (star u ⬝ᵥ A *ᵥ v) = star (A *ᵥ v) ⬝ᵥ u := by
              simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
              exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = star v ⬝ᵥ A *ᵥ u := by
              simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul',
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              have hconj : star (A i j) = A j i := by
                simpa only [Matrix.conjTranspose_apply] using
                  congrFun (congrFun hA.isHermitian.eq j) i
              rw [hconj]; ring
    simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re hst
  have hexp (c d : ℝ) (u v : ι → ℂ) : (star (c • u + d • v) ⬝ᵥ A *ᵥ (c • u + d • v)).re =
      c ^ 2 * (star u ⬝ᵥ A *ᵥ u).re + 2 * c * d * (star u ⬝ᵥ A *ᵥ v).re +
        d ^ 2 * (star v ⬝ᵥ A *ᵥ v).re := by
    have hcs (r : ℝ) (z : ι → ℂ) : star (r • z) = (r : ℂ) • star z := by
      ext i; simp [Complex.real_smul]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, star_add, hcs, smul_dotProduct,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    rw [hsymm v u]; ring
  have hdiff_nn : 0 ≤ a * b * (star (x - y) ⬝ᵥ A *ᵥ (x - y)).re :=
    mul_nonneg (mul_nonneg ha hb) (re_dotProduct_mulVec_nonneg hA (x - y))
  have hdiff_eq : (star (x - y) ⬝ᵥ A *ᵥ (x - y)).re =
      (star x ⬝ᵥ A *ᵥ x).re - 2 * (star x ⬝ᵥ A *ᵥ y).re + (star y ⬝ᵥ A *ᵥ y).re := by
    simpa [sub_eq_add_neg, neg_one_smul] using hexp 1 (-1) x y
  rw [hdiff_eq] at hdiff_nn
  change (star (a • x + b • y) ⬝ᵥ A *ᵥ (a • x + b • y)).re ≤
    a * (star x ⬝ᵥ A *ᵥ x).re + b * (star y ⬝ᵥ A *ᵥ y).re
  have hid : a * (star x ⬝ᵥ A *ᵥ x).re + b * (star y ⬝ᵥ A *ᵥ y).re -
      (a ^ 2 * (star x ⬝ᵥ A *ᵥ x).re + 2 * a * b * (star x ⬝ᵥ A *ᵥ y).re +
        b ^ 2 * (star y ⬝ᵥ A *ᵥ y).re) =
      a * b * ((star x ⬝ᵥ A *ᵥ x).re - 2 * (star x ⬝ᵥ A *ᵥ y).re +
        (star y ⬝ᵥ A *ᵥ y).re) := by
    calc _ = a * (1 - a) * (star x ⬝ᵥ A *ᵥ x).re + b * (1 - b) * (star y ⬝ᵥ A *ᵥ y).re -
          2 * a * b * (star x ⬝ᵥ A *ᵥ y).re := by ring
      _ = _ := by rw [show 1 - a = b by linarith, show 1 - b = a by linarith]; ring
  rw [hexp a b x y]; linarith

/-- **Joint convexity of `(40)` (`cran4vfl.tex:861–864`)**. -/
theorem convexOn_downlinkCapMajorant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma_mat : Matrix ι ι ℂ} (hSigma : Sigma_mat.PosDef) :
    ConvexOn ℝ (Set.univ ×ˢ {Q_DL : Matrix ι ι ℂ | Q_DL.PosDef})
      (fun p : (ι → ℂ) × Matrix ι ι ℂ ↦ downlinkCapMajorant p.1 p.2 Sigma_mat) := by
  let S : Set ((ι → ℂ) × Matrix ι ι ℂ) := Set.univ ×ˢ {Q_DL : Matrix ι ι ℂ | Q_DL.PosDef}
  have hS : Convex ℝ S := convex_univ.prod TauCeti.convex_setOfPred_posDef
  have hquad : ConvexOn ℝ S
      (fun p : (ι → ℂ) × Matrix ι ι ℂ ↦ (Sigma_mat⁻¹ * vecMulVec p.1 (star p.1)).trace.re) := by
    have hq0 : ConvexOn ℝ Set.univ
        (fun u : ι → ℂ ↦ (Sigma_mat⁻¹ * vecMulVec u (star u)).trace.re) := by
      simpa only [trace_mul_vecMulVec] using convexOn_re_dotProduct_mulVec hSigma.inv.posSemidef
    exact (hq0.comp_linearMap (LinearMap.fst ℝ (ι → ℂ) (Matrix ι ι ℂ))).subset
      (Set.subset_univ _) hS
  let L_tr : ((ι → ℂ) × Matrix ι ι ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ (Sigma_mat⁻¹ * p.2).trace.re
      map_add' := fun p q ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r p ↦ by simp [Complex.real_smul, Matrix.trace_smul, smul_eq_mul] }
  have hneglog : ConvexOn ℝ S (fun p : (ι → ℂ) × Matrix ι ι ℂ ↦ -Real.log p.2.det.re) := by
    have hc := (Matrix.convexOn_neg_log_re_det_posDef (𝕜 := ℂ) (ι := ι)).comp_linearMap
      (LinearMap.snd ℝ (ι → ℂ) (Matrix ι ι ℂ))
    exact (hc.subset (fun p (hp : p ∈ S) ↦ hp.2) hS).congr fun p _ ↦ by simp
  have hsum := (((convexOn_const (Real.log Sigma_mat.det.re) hS).add hquad).add
    (L_tr.convexOn hS)).add hneglog
  refine hsum.congr fun p _ ↦ ?_
  simp only [Pi.add_apply, downlinkCapMajorant_apply, Matrix.mul_add, Matrix.trace_add,
    Complex.add_re, L_tr, LinearMap.coe_mk, AddHom.coe_mk]; ring

/-- For fixed `u`, `Q_DL ↦ downlinkCapMajorant u Q_DL Σ` is strictly convex on
`{Q_DL | Q_DL.PosDef}`. -/
theorem strictConvexOn_downlinkCapMajorant_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (Sigma_mat : Matrix ι ι ℂ) :
    StrictConvexOn ℝ {Q_DL : Matrix ι ι ℂ | Q_DL.PosDef}
      (fun Q_DL ↦ downlinkCapMajorant u Q_DL Sigma_mat) := by
  have hS : Convex ℝ {Q_DL : Matrix ι ι ℂ | Q_DL.PosDef} := TauCeti.convex_setOfPred_posDef
  let L_tr : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun Q ↦ (Sigma_mat⁻¹ * Q).trace.re
      map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r A ↦ by simp [Complex.real_smul, Matrix.trace_smul, smul_eq_mul] }
  have hc := convexOn_const
    (Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * vecMulVec u (star u)).trace.re) hS
  have hsc := (hc.add (L_tr.convexOn hS)).add_strictConvexOn
    (Matrix.strictConvexOn_neg_log_re_det_posDef (𝕜 := ℂ) (ι := ι))
  refine StrictConvexOn.congr hsc fun Q _ ↦ ?_
  simp only [Pi.add_apply, downlinkCapMajorant_apply, Matrix.mul_add, Matrix.trace_add,
    Complex.add_re, L_tr, LinearMap.coe_mk, AddHom.coe_mk, RCLike.re_eq_complex_re]; ring

end Lemma2AndEq40

/-! ### Source Errors in Eqs. (42)–(45) and Explicit Counterexamples -/

section Counterexamples

variable {K M N : ℕ}

/-- The `σ_z²`-omitted objective written in Eqs. `(42)`–`(45)` (`cran4vfl.tex:874, 888, 901,
911`). -/
noncomputable def downlinkOmittedNoiseObj (Phi2 : Fin K → ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) : ℝ :=
  (Q_DL * ∑ k : Fin K,
    ((Phi2 k / (star u ⬝ᵥ vecMulVec (h_DL k) (star (h_DL k)) *ᵥ u).re : ℝ) : ℂ) •
      vecMulVec (h_DL k) (star (h_DL k))).trace.re

theorem downlinkOmittedNoiseObj_def (Phi2 : Fin K → ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ) :
    downlinkOmittedNoiseObj Phi2 h_DL u = fun Q_DL ↦ (Q_DL * ∑ k : Fin K,
      ((Phi2 k / (star u ⬝ᵥ vecMulVec (h_DL k) (star (h_DL k)) *ᵥ u).re : ℝ) : ℂ) •
        vecMulVec (h_DL k) (star (h_DL k))).trace.re := by rfl

@[simp, grind =]
theorem downlinkOmittedNoiseObj_apply (Phi2 : Fin K → ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    downlinkOmittedNoiseObj Phi2 h_DL u Q_DL = (Q_DL * ∑ k : Fin K,
      ((Phi2 k / (star u ⬝ᵥ vecMulVec (h_DL k) (star (h_DL k)) *ᵥ u).re : ℝ) : ℂ) •
        vecMulVec (h_DL k) (star (h_DL k))).trace.re := by rfl

/-- Trace rewrite identity for `downlinkOmittedNoiseObj`. -/
theorem downlinkOmittedNoiseObj_eq_sum (Phi2 : Fin K → ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    downlinkOmittedNoiseObj Phi2 h_DL u Q_DL = ∑ k : Fin K,
      (Phi2 k / ‖star (h_DL k) ⬝ᵥ u‖ ^ 2) * (star (h_DL k) ⬝ᵥ Q_DL *ᵥ h_DL k).re := by
  rw [downlinkOmittedNoiseObj_apply, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    re_dotProduct_vecMulVec_mulVec, trace_mul_vecMulVec]

/-- When `σ_z² = 0`, `downlinkOmittedNoiseObj` equals `downlinkOptProb1Obj Phi2 0`. -/
theorem downlinkOmittedNoiseObj_eq_prob1Obj_zero (Phi2 : Fin K → ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    downlinkOmittedNoiseObj Phi2 h_DL u Q_DL = downlinkOptProb1Obj Phi2 0 h_DL u Q_DL := by
  rw [downlinkOmittedNoiseObj_eq_sum, downlinkOptProb1Obj_apply]; simp

private theorem downlinkJointCap_raw_finOneProdOne (u : Fin 1 × Fin 1 → ℂ)
    (Q : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
    downlinkJointCap_raw u Q =
      Real.log ((‖u (0, 0)‖ ^ 2 + (Q (0, 0) (0, 0)).re) / (Q (0, 0) (0, 0)).re) := by
  rw [downlinkJointCap_raw_apply, det_finOneProdOne, det_finOneProdOne]
  simp [Matrix.vecMulVec_apply, Complex.mul_conj', ← Complex.ofReal_pow]

private theorem downlinkOptProb1Obj_finOneProdOne_const (Phi2 : Fin 1 → ℝ) (s : ℝ)
    (u : Fin 1 × Fin 1 → ℂ) (Q : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
    downlinkOptProb1Obj Phi2 s (fun _ _ ↦ 1) u Q =
      Phi2 0 * (s + (Q (0, 0) (0, 0)).re) / ‖u (0, 0)‖ ^ 2 := by
  simp [downlinkOptProb1Obj_apply, dotProduct_finOneProdOne, mulVec_finOneProdOne]; ring

/-- **Counterexample 1 (omitted `σ_z²` in `\eqref{prob: downlink optimization2}`–`(45)`)**:
for `K = M = N = 1`, `σ_z² = 1`, `P_DL = 2`, `C = log 2`, `(u₁ = 1/2, Q₁ = 1/4 I₁)` minimizes `(42)`
(`= 1`) yet fails to minimize `(39)` (`5 > 2`), while `(u₂ = 1, Q₂ = I₁)` minimizes `(39)` (`2`). -/
theorem exists_counterexample_omitted_sigmaZSq_inequivalent :
    let h_DL : Fin 1 → Fin 1 × Fin 1 → ℂ := fun _ _ ↦ 1
    let Phi2 : Fin 1 → ℝ := fun _ ↦ 1
    let sigmaZSq : ℝ := 1
    let P_DL : ℝ := 2
    let C : ℝ := Real.log 2
    let u₁ : Fin 1 × Fin 1 → ℂ := fun _ ↦ (1 / 2 : ℂ)
    let Q₁ : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := (1 / 4 : ℂ) • 1
    let u₂ : Fin 1 × Fin 1 → ℂ := fun _ ↦ 1
    let Q₂ : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := 1
    (u₁, Q₁) ∈ downlinkOptProb1Feasible h_DL C P_DL ∧
      (u₂, Q₂) ∈ downlinkOptProb1Feasible h_DL C P_DL ∧
      IsMinOn (fun p ↦ downlinkOmittedNoiseObj Phi2 h_DL p.1 p.2)
        (downlinkOptProb1Feasible h_DL C P_DL) (u₁, Q₁) ∧
      downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₂ Q₂ <
        downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₁ Q₁ ∧
      ¬ IsMinOn (fun p ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL p.1 p.2)
        (downlinkOptProb1Feasible h_DL C P_DL) (u₁, Q₁) ∧
      IsMinOn (fun p ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL p.1 p.2)
        (downlinkOptProb1Feasible h_DL C P_DL) (u₂, Q₂) := by
  intro h_DL Phi2 sigmaZSq P_DL C u₁ Q₁ u₂ Q₂
  have hF1 : (u₁, Q₁) ∈ downlinkOptProb1Feasible h_DL C P_DL :=
    ⟨fun _ ↦ by simp [h_DL, u₁, dotProduct_finOneProdOne],
     by rw [downlinkJointCap_raw_finOneProdOne]; norm_num [u₁, Q₁, C],
     (isPosDiag_finOneProdOne_iff Q₁).mpr (by norm_num [Q₁]),
     by rw [vecNormSq_finOneProdOne, trace_finOneProdOne]; norm_num [u₁, Q₁, P_DL]⟩
  have hF2 : (u₂, Q₂) ∈ downlinkOptProb1Feasible h_DL C P_DL :=
    ⟨fun _ ↦ by simp [h_DL, u₂, dotProduct_finOneProdOne],
     by rw [downlinkJointCap_raw_finOneProdOne]; norm_num [u₂, Q₂, C],
     (isPosDiag_finOneProdOne_iff Q₂).mpr (by norm_num [Q₂]),
     by rw [vecNormSq_finOneProdOne, trace_finOneProdOne]; norm_num [u₂, Q₂, P_DL]⟩
  have hbounds : ∀ p ∈ downlinkOptProb1Feasible h_DL C P_DL,
      1 ≤ downlinkOmittedNoiseObj Phi2 h_DL p.1 p.2 ∧
      2 ≤ downlinkOptProb1Obj Phi2 sigmaZSq h_DL p.1 p.2 := by
    rintro ⟨u, Q⟩ ⟨hne, hcap, hQ, hpow⟩
    have hq_pos : 0 < (Q (0, 0) (0, 0)).re := ((isPosDiag_finOneProdOne_iff Q).mp hQ).1
    have hx_pos : 0 < ‖u (0, 0)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (by simpa [h_DL, dotProduct_finOneProdOne] using hne 0))
    rw [downlinkJointCap_raw_finOneProdOne] at hcap
    have hxq : ‖u (0, 0)‖ ^ 2 ≤ (Q (0, 0) (0, 0)).re := by
      have h1 := (Real.log_le_log_iff (div_pos (by linarith) hq_pos) (by norm_num)).mp hcap
      linarith [(div_le_iff₀ hq_pos).mp h1]
    rw [vecNormSq_finOneProdOne, trace_finOneProdOne] at hpow
    have homit : 1 ≤ (Q (0, 0) (0, 0)).re / ‖u (0, 0)‖ ^ 2 := (one_le_div₀ hx_pos).mpr hxq
    have hinv : 1 ≤ 1 / ‖u (0, 0)‖ ^ 2 := (one_le_div hx_pos).mpr (by linarith)
    rw [downlinkOmittedNoiseObj_eq_prob1Obj_zero, downlinkOptProb1Obj_finOneProdOne_const,
      downlinkOptProb1Obj_finOneProdOne_const]
    simp only [Phi2, sigmaZSq, zero_add, one_mul, add_div]; exact ⟨homit, by linarith⟩
  have hv1_o : downlinkOmittedNoiseObj Phi2 h_DL u₁ Q₁ = 1 := by
    rw [downlinkOmittedNoiseObj_eq_prob1Obj_zero, downlinkOptProb1Obj_finOneProdOne_const]
    norm_num [Phi2, u₁, Q₁]
  have hv1_t : downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₁ Q₁ = 5 := by
    rw [downlinkOptProb1Obj_finOneProdOne_const]; norm_num [Phi2, sigmaZSq, u₁, Q₁]
  have hv2_t : downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₂ Q₂ = 2 := by
    rw [downlinkOptProb1Obj_finOneProdOne_const]; norm_num [Phi2, sigmaZSq, u₂, Q₂]
  refine ⟨hF1, hF2, fun p hp ↦ ?_, by linarith, fun hmin ↦ ?_, fun p hp ↦ ?_⟩
  · change downlinkOmittedNoiseObj Phi2 h_DL u₁ Q₁ ≤ downlinkOmittedNoiseObj Phi2 h_DL p.1 p.2
    rw [hv1_o]; exact (hbounds p hp).1
  · have hle := hmin hF2
    change downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₁ Q₁ ≤
      downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₂ Q₂ at hle; linarith
  · change downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₂ Q₂ ≤
      downlinkOptProb1Obj Phi2 sigmaZSq h_DL p.1 p.2
    rw [hv2_t]; exact (hbounds p hp).2

/-- **Disjoint-minimizer strengthening for fixed `Q_DL` in `(45)` (`K = 2, M = 2, N = 1`)**. -/
theorem exists_counterexample_omitted_sigmaZSq_fixedQ_disjoint :
    let h_DL : Fin 2 → Fin 2 × Fin 1 → ℂ := fun k p ↦ if p.1 = k then 1 else 0
    let Phi2 : Fin 2 → ℝ := fun _ ↦ 1
    let sigmaZSq : ℝ := 15
    let P_DL : ℝ := 37
    let Q_DL : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
      Matrix.diagonal fun p ↦ if p.1 = 0 then (1 : ℂ) else 16
    let S : Set (Fin 2 × Fin 1 → ℂ) :=
      {u | (∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) ∧ vecNormSq u + Q_DL.trace.re ≤ P_DL}
    IsPosDiag Q_DL ∧
      ∀ u ∈ S, IsMinOn (fun v ↦ downlinkOmittedNoiseObj Phi2 h_DL v Q_DL) S u →
        ¬ IsMinOn (fun v ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL v Q_DL) S u := by
  intro h_DL Phi2 sigmaZSq P_DL Q_DL S
  refine ⟨(isPosDiag_complex_iff Q_DL).mpr ⟨fun i ↦ by
    fin_cases i <;> simp [Q_DL], fun i j hij ↦ by simp [Q_DL, hij]⟩, ?_⟩
  intro u hu hmin_omit hmin_true
  have hQ_tr : Q_DL.trace.re = 17 := by
    simp [Q_DL, Matrix.trace, Fintype.sum_prod_type]; norm_num
  have hdot0 (v : Fin 2 × Fin 1 → ℂ) : star (h_DL 0) ⬝ᵥ v = v (0, 0) := by
    simp [h_DL, dotProduct, Fintype.sum_prod_type]
  have hdot1 (v : Fin 2 × Fin 1 → ℂ) : star (h_DL 1) ⬝ᵥ v = v (1, 0) := by
    simp [h_DL, dotProduct, Fintype.sum_prod_type]
  have hx_pos : 0 < ‖u (0, 0)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (by simpa [hdot0 u] using hu.1 0))
  have hy_pos : 0 < ‖u (1, 0)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (by simpa [hdot1 u] using hu.1 1))
  have hvnorm (v : Fin 2 × Fin 1 → ℂ) : vecNormSq v = ‖v (0, 0)‖ ^ 2 + ‖v (1, 0)‖ ^ 2 := by
    simp [vecNormSq_def, Fintype.sum_prod_type]
  have hpow : ‖u (0, 0)‖ ^ 2 + ‖u (1, 0)‖ ^ 2 ≤ 20 := by linarith [hu.2, hQ_tr, hvnorm u]
  have heval (v : Fin 2 × Fin 1 → ℂ) :
      downlinkOmittedNoiseObj Phi2 h_DL v Q_DL = 1 / ‖v (0, 0)‖ ^ 2 + 16 / ‖v (1, 0)‖ ^ 2 ∧
      downlinkOptProb1Obj Phi2 sigmaZSq h_DL v Q_DL =
        16 / ‖v (0, 0)‖ ^ 2 + 31 / ‖v (1, 0)‖ ^ 2 := by
    have hq0 : (star (h_DL 0) ⬝ᵥ Q_DL *ᵥ h_DL 0).re = 1 := by
      simp [h_DL, Q_DL, dotProduct, mulVec, Fintype.sum_prod_type]
    have hq1 : (star (h_DL 1) ⬝ᵥ Q_DL *ᵥ h_DL 1).re = 16 := by
      simp [h_DL, Q_DL, dotProduct, mulVec, Fintype.sum_prod_type]
    rw [downlinkOmittedNoiseObj_eq_sum, downlinkOptProb1Obj_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, hdot0, hdot1, hq0, hq1]; simp only [Phi2, sigmaZSq]; constructor <;> ring
  let u_omit : Fin 2 × Fin 1 → ℂ := fun p ↦ if p.1 = 0 then (2 : ℂ) else 4
  have hu_omit_mem : u_omit ∈ S := ⟨fun k ↦ by fin_cases k <;> simp [hdot0, hdot1, u_omit], by
    rw [hvnorm, hQ_tr]; norm_num [u_omit, P_DL]⟩
  have hle_omit := hmin_omit hu_omit_mem
  change downlinkOmittedNoiseObj Phi2 h_DL u Q_DL ≤
    downlinkOmittedNoiseObj Phi2 h_DL u_omit Q_DL at hle_omit
  rw [(heval u).1, (heval u_omit).1,
    show 1 / ‖u_omit (0, 0)‖ ^ 2 + 16 / ‖u_omit (1, 0)‖ ^ 2 =
      5 / 4 by norm_num [u_omit]] at hle_omit
  set x : ℝ := ‖u (0, 0)‖ ^ 2
  set y : ℝ := ‖u (1, 0)‖ ^ 2
  have hclear : 4 * y + 64 * x ≤ 5 * (x * y) := by
    have hmul := mul_le_mul_of_nonneg_right hle_omit (mul_pos hx_pos hy_pos).le
    have h1 : (1 / x + 16 / y) * (x * y) = y + 16 * x := by
      field_simp [hx_pos.ne', hy_pos.ne']
    linarith
  have hsq : (y - 4 * x) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y - 4 * x)]
  have hy_eq : y = 4 * x := by linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))]
  have hx_ge : 4 ≤ x := by nlinarith [hy_eq]
  have hx_eq : x = 4 := by linarith
  have hy_val : y = 16 := by linarith
  let u_better : Fin 2 × Fin 1 → ℂ := fun _ ↦ 3
  have hu_better_mem : u_better ∈ S := ⟨fun k ↦ by fin_cases k <;> simp [hdot0, hdot1, u_better], by
    rw [hvnorm, hQ_tr]; norm_num [u_better, P_DL]⟩
  have hle_true := hmin_true hu_better_mem
  change downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q_DL ≤
    downlinkOptProb1Obj Phi2 sigmaZSq h_DL u_better Q_DL at hle_true
  rw [(heval u).2, (heval u_better).2] at hle_true
  norm_num [x, y, hx_eq, hy_val, u_better] at hle_true

/-- **Counterexample 2 (non-convexity wrt vector `u`, `cran4vfl.tex:848, 896, 917`)**:
for `K = M = N = 1`, `h_DL = 1`, `Φ₂ = 1`, `Q_DL = I₁`, `P_DL = 6`, on `{u | 0 < Re(h_DLᴴ u)}` and
inside `vecNormSq u + Tr(Q_DL) ≤ P_DL`, taking `u₁ = 1 + 2i`, `u₂ = 1 - 2i` with midpoint `1` gives
`f(1) = 1 > 1/5 = (f(u₁) + f(u₂))/2`. -/
theorem exists_counterexample_downlink_obj_not_convex_in_u :
    let h_DL : Fin 1 → Fin 1 × Fin 1 → ℂ := fun _ _ ↦ 1
    let Phi2 : Fin 1 → ℝ := fun _ ↦ 1
    let Q_DL : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := 1
    let P_DL : ℝ := 6
    let H : Set (Fin 1 × Fin 1 → ℂ) := {u | 0 < (star (h_DL 0) ⬝ᵥ u).re}
    let B : Set (Fin 1 × Fin 1 → ℂ) :=
      {u | 0 < (star (h_DL 0) ⬝ᵥ u).re ∧ vecNormSq u + Q_DL.trace.re ≤ P_DL}
    let u₁ : Fin 1 × Fin 1 → ℂ := fun _ ↦ 1 + 2 * Complex.I
    let u₂ : Fin 1 × Fin 1 → ℂ := fun _ ↦ 1 - 2 * Complex.I
    let u_mid : Fin 1 × Fin 1 → ℂ := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
    IsPosDiag Q_DL ∧ Convex ℝ H ∧ Convex ℝ B ∧ u₁ ∈ B ∧ u₂ ∈ B ∧ u_mid = (fun _ ↦ 1) ∧
      downlinkOmittedNoiseObj Phi2 h_DL u₁ Q_DL = 1 / 5 ∧
      downlinkOmittedNoiseObj Phi2 h_DL u₂ Q_DL = 1 / 5 ∧
      downlinkOmittedNoiseObj Phi2 h_DL u_mid Q_DL = 1 ∧
      ¬ ConvexOn ℝ H (fun u ↦ downlinkOmittedNoiseObj Phi2 h_DL u Q_DL) ∧
      ¬ ConvexOn ℝ B (fun u ↦ downlinkOmittedNoiseObj Phi2 h_DL u Q_DL) ∧
      ∀ sigmaZSq : ℝ, 0 ≤ sigmaZSq →
        ¬ ConvexOn ℝ H (fun u ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q_DL) ∧
        ¬ ConvexOn ℝ B (fun u ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q_DL) := by
  intro h_DL Phi2 Q_DL P_DL H B u₁ u₂ u_mid
  have hQ_pd : IsPosDiag Q_DL := (isPosDiag_finOneProdOne_iff Q_DL).mpr (by simp [Q_DL])
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    have hd : (star (h_DL 0) ⬝ᵥ (a • x + b • y)).re =
        a * (star (h_DL 0) ⬝ᵥ x).re + b * (star (h_DL 0) ⬝ᵥ y).re := by
      simp [Complex.real_smul, dotProduct_add, dotProduct_smul]
    change 0 < (star (h_DL 0) ⬝ᵥ (a • x + b • y)).re; rw [hd]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith, one_mul, zero_mul, zero_add]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (le_of_lt hy))
  have hB_conv : Convex ℝ B := by
    have hconv_n := convexOn_re_dotProduct_mulVec (ι := Fin 1 × Fin 1) Matrix.PosSemidef.one
    intro x hx y hy a b ha hb hab
    have hquad := hconv_n.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [Matrix.one_mulVec, ← vecNormSq_eq_re_dotProduct, smul_eq_mul] at hquad
    refine ⟨hH_conv hx.1 hy.1 ha hb hab, ?_⟩
    have h1 := add_le_add (mul_le_mul_of_nonneg_left (show vecNormSq x + Q_DL.trace.re ≤ P_DL
      from hx.2) ha) (mul_le_mul_of_nonneg_left (show vecNormSq y + Q_DL.trace.re ≤ P_DL
      from hy.2) hb)
    have hQ : a * Q_DL.trace.re + b * Q_DL.trace.re = Q_DL.trace.re := by
      rw [← add_mul, hab, one_mul]
    have hP : a * P_DL + b * P_DL = P_DL := by rw [← add_mul, hab, one_mul]
    change vecNormSq (a • x + b • y) + Q_DL.trace.re ≤ P_DL; linarith
  have hu1_norm : ‖(1 : ℂ) + 2 * Complex.I‖ ^ 2 = 5 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hu2_norm : ‖(1 : ℂ) - 2 * Complex.I‖ ^ 2 = 5 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hu1_mem : u₁ ∈ B := ⟨by simp [h_DL, u₁, dotProduct_finOneProdOne], by
    rw [vecNormSq_finOneProdOne, trace_finOneProdOne]; simp [u₁, Q_DL, P_DL]; norm_num [hu1_norm]⟩
  have hu2_mem : u₂ ∈ B := ⟨by simp [h_DL, u₂, dotProduct_finOneProdOne], by
    rw [vecNormSq_finOneProdOne, trace_finOneProdOne]; simp [u₂, Q_DL, P_DL]; norm_num [hu2_norm]⟩
  have hmid_eq : u_mid = fun _ ↦ 1 := by
    ext p; simp [u_mid, u₁, u₂, Complex.real_smul]; ring
  have h_eval_s (s : ℝ) (u : Fin 1 × Fin 1 → ℂ) :
      downlinkOptProb1Obj Phi2 s h_DL u Q_DL = (s + 1) / ‖u (0, 0)‖ ^ 2 := by
    rw [downlinkOptProb1Obj_finOneProdOne_const]; simp [Phi2, Q_DL]
  have hv1 : downlinkOmittedNoiseObj Phi2 h_DL u₁ Q_DL = 1 / 5 := by
    rw [downlinkOmittedNoiseObj_eq_prob1Obj_zero, h_eval_s 0 u₁]; simp [u₁, hu1_norm]
  have hv2 : downlinkOmittedNoiseObj Phi2 h_DL u₂ Q_DL = 1 / 5 := by
    rw [downlinkOmittedNoiseObj_eq_prob1Obj_zero, h_eval_s 0 u₂]; simp [u₂, hu2_norm]
  have hvmid : downlinkOmittedNoiseObj Phi2 h_DL u_mid Q_DL = 1 := by
    rw [downlinkOmittedNoiseObj_eq_prob1Obj_zero, h_eval_s 0 u_mid, hmid_eq]; norm_num
  have not_conv_pair {f : (Fin 1 × Fin 1 → ℂ) → ℝ} (hf1 : f u₁ = f u₂)
      (hgap : f u₁ < f u_mid) : ¬ ConvexOn ℝ H f ∧ ¬ ConvexOn ℝ B f := by
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · have h := hc.2 hu1_mem.1 hu2_mem.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h; change f u_mid ≤ _ at h; linarith
    · have h := hc.2 hu1_mem hu2_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h; change f u_mid ≤ _ at h; linarith
  have hnot_o := not_conv_pair (f := fun u ↦ downlinkOmittedNoiseObj Phi2 h_DL u Q_DL)
    (by rw [hv1, hv2]) (by rw [hv1, hvmid]; norm_num)
  refine ⟨hQ_pd, hH_conv, hB_conv, hu1_mem, hu2_mem, hmid_eq, hv1, hv2, hvmid,
    hnot_o.1, hnot_o.2, fun sigmaZSq hσ ↦ not_conv_pair ?_ ?_⟩
  · rw [h_eval_s, h_eval_s, show ‖u₁ (0, 0)‖ ^ 2 = 5 by simpa [u₁] using hu1_norm,
      show ‖u₂ (0, 0)‖ ^ 2 = 5 by simpa [u₂] using hu2_norm]
  · rw [h_eval_s, h_eval_s, show ‖u₁ (0, 0)‖ ^ 2 = 5 by simpa [u₁] using hu1_norm, hmid_eq]
    simp; linarith

/-- Feasible set of the capacity-omitting subproblem `\eqref{prob: downlink optimization5}`
(`cran4vfl.tex:909–915`). -/
def downlinkProb45UnconstrainedFeasible (h_DL : Fin K → Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (P_DL : ℝ) : Set (Fin M × Fin N → ℂ) :=
  {u | (∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) ∧ vecNormSq u + Q_DL.trace.re ≤ P_DL}

theorem downlinkProb45UnconstrainedFeasible_def (h_DL : Fin K → Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (P_DL : ℝ) :
    downlinkProb45UnconstrainedFeasible h_DL Q_DL P_DL =
      {u | (∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) ∧ vecNormSq u + Q_DL.trace.re ≤ P_DL} := by rfl

theorem mem_downlinkProb45UnconstrainedFeasible_iff (h_DL : Fin K → Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (P_DL : ℝ) (u : Fin M × Fin N → ℂ) :
    u ∈ downlinkProb45UnconstrainedFeasible h_DL Q_DL P_DL ↔
      (∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) ∧ vecNormSq u + Q_DL.trace.re ≤ P_DL := by rfl

/-- Feasible set of subproblem `\eqref{prob: downlink optimization4}` (`cran4vfl.tex:899–907`). -/
def downlinkProb44Feasible (u : Fin M × Fin N → ℂ)
    (Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (C P_DL : ℝ) :
    Set (Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :=
  {Q_DL | IsPosDiag Q_DL ∧
    downlinkCapMajorant u Q_DL Sigma_mat ≤ C + Fintype.card (Fin M × Fin N) ∧
    vecNormSq u + Q_DL.trace.re ≤ P_DL}

theorem downlinkProb44Feasible_def (u : Fin M × Fin N → ℂ)
    (Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (C P_DL : ℝ) :
    downlinkProb44Feasible u Sigma_mat C P_DL = {Q_DL | IsPosDiag Q_DL ∧
      downlinkCapMajorant u Q_DL Sigma_mat ≤ C + Fintype.card (Fin M × Fin N) ∧
      vecNormSq u + Q_DL.trace.re ≤ P_DL} := by rfl

theorem mem_downlinkProb44Feasible_iff (u : Fin M × Fin N → ℂ)
    (Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (C P_DL : ℝ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    Q_DL ∈ downlinkProb44Feasible u Sigma_mat C P_DL ↔ IsPosDiag Q_DL ∧
      downlinkCapMajorant u Q_DL Sigma_mat ≤ C + Fintype.card (Fin M × Fin N) ∧
      vecNormSq u + Q_DL.trace.re ≤ P_DL := by rfl

/-- **Counterexample 3 (omitted capacity constraint in `\eqref{prob: downlink optimization5}`,
`cran4vfl.tex:909–915`)**: for `K = M = N = 1`, `h_DL = 1`, `Φ₂ = 1`, `P_DL = 10`, `C = log 2`,
starting from feasible `Q₁ = I₁`, every minimizer `u` of `(45)` satisfies `‖u‖² = 9` (attained
at `u₁ = 3`), violating `(39)` and `(40)` and rendering the next `(44)` subproblem empty. -/
theorem exists_counterexample_prob45_breaks_capacity_and_infeasible :
    let h_DL : Fin 1 → Fin 1 × Fin 1 → ℂ := fun _ _ ↦ 1
    let Phi2 : Fin 1 → ℝ := fun _ ↦ 1
    let P_DL : ℝ := 10
    let C : ℝ := Real.log 2
    let u₀ : Fin 1 × Fin 1 → ℂ := fun _ ↦ 1
    let Q₁ : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := 1
    let Sigma0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := (2 : ℂ) • 1
    let u₁ : Fin 1 × Fin 1 → ℂ := fun _ ↦ 3
    Sigma0.PosDef ∧ Q₁ ∈ downlinkProb44Feasible u₀ Sigma0 C P_DL ∧
      u₁ ∈ downlinkProb45UnconstrainedFeasible h_DL Q₁ P_DL ∧
      IsMinOn (fun u ↦ downlinkOmittedNoiseObj Phi2 h_DL u Q₁)
        (downlinkProb45UnconstrainedFeasible h_DL Q₁ P_DL) u₁ ∧
      (∀ sigmaZSq : ℝ, 0 ≤ sigmaZSq →
        IsMinOn (fun u ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q₁)
          (downlinkProb45UnconstrainedFeasible h_DL Q₁ P_DL) u₁) ∧
      ∀ u ∈ downlinkProb45UnconstrainedFeasible h_DL Q₁ P_DL,
        (IsMinOn (fun v ↦ downlinkOmittedNoiseObj Phi2 h_DL v Q₁)
            (downlinkProb45UnconstrainedFeasible h_DL Q₁ P_DL) u ∨
          ∃ sigmaZSq : ℝ, 0 ≤ sigmaZSq ∧
            IsMinOn (fun v ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL v Q₁)
              (downlinkProb45UnconstrainedFeasible h_DL Q₁ P_DL) u) →
        vecNormSq u = 9 ∧ ¬ downlinkJointCap_raw u Q₁ ≤ C ∧
          (∀ Sigma_mat : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ, Sigma_mat.PosDef →
            ¬ downlinkCapMajorant u Q₁ Sigma_mat ≤ C + 1) ∧
          (vecMulVec u (star u) + Q₁).PosDef ∧
          downlinkProb44Feasible u (vecMulVec u (star u) + Q₁) C P_DL = ∅ := by
  intro h_DL Phi2 P_DL C u₀ Q₁ Sigma0 u₁
  have hQ1_pd : IsPosDiag Q₁ := (isPosDiag_finOneProdOne_iff Q₁).mpr (by simp [Q₁])
  have hSig0_pd : Sigma0.PosDef := (Matrix.PosDef.one).smul (Complex.zero_lt_real.mpr zero_lt_two)
  have hQ1_mem : Q₁ ∈ downlinkProb44Feasible u₀ Sigma0 C P_DL := by
    refine ⟨hQ1_pd, ?_, by rw [vecNormSq_finOneProdOne, trace_finOneProdOne]; norm_num [u₀, Q₁,
      P_DL]⟩
    have hdetSig : Sigma0.det.re = 2 := by rw [det_finOneProdOne]; simp [Sigma0]
    have htr : (Sigma0⁻¹ * (vecMulVec u₀ (star u₀) + Q₁)).trace.re = 1 := by
      have hinv : Sigma0⁻¹ = (1 / 2 : ℂ) • 1 := by
        apply Matrix.inv_eq_right_inv; ext i j; simp [Sigma0]
      rw [hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_finOneProdOne]
      simp [u₀, Q₁, Matrix.vecMulVec_apply]; norm_num
    rw [downlinkCapMajorant_apply, hdetSig, htr, det_finOneProdOne]; simp [Q₁, C]
  have hu1_mem : u₁ ∈ downlinkProb45UnconstrainedFeasible h_DL Q₁ P_DL :=
    ⟨fun _ ↦ by simp [h_DL, u₁, dotProduct_finOneProdOne],
      by rw [vecNormSq_finOneProdOne, trace_finOneProdOne]; norm_num [u₁, Q₁, P_DL]⟩
  have h_eval (s : ℝ) (u : Fin 1 × Fin 1 → ℂ) :
      downlinkOptProb1Obj Phi2 s h_DL u Q₁ = (s + 1) / ‖u (0, 0)‖ ^ 2 := by
    rw [downlinkOptProb1Obj_finOneProdOne_const]; simp [Phi2, Q₁]
  have hmin_at (s : ℝ) (hs : 0 ≤ s) :
      IsMinOn (fun u ↦ downlinkOptProb1Obj Phi2 s h_DL u Q₁)
        (downlinkProb45UnconstrainedFeasible h_DL Q₁ P_DL) u₁ := by
    intro v hv
    have hv_pos : 0 < ‖v (0, 0)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (by simpa [h_DL, dotProduct_finOneProdOne] using hv.1 0))
    have hv_le : ‖v (0, 0)‖ ^ 2 ≤ 9 := by
      have hp := hv.2; rw [vecNormSq_finOneProdOne, trace_finOneProdOne] at hp
      simp [Q₁, P_DL] at hp; linarith
    change downlinkOptProb1Obj Phi2 s h_DL u₁ Q₁ ≤ downlinkOptProb1Obj Phi2 s h_DL v Q₁
    rw [h_eval s u₁, h_eval s v, show ‖u₁ (0, 0)‖ ^ 2 = 9 by norm_num [u₁]]
    exact div_le_div_of_nonneg_left (by linarith) hv_pos hv_le
  have hu1_omit : IsMinOn (fun u ↦ downlinkOmittedNoiseObj Phi2 h_DL u Q₁)
      (downlinkProb45UnconstrainedFeasible h_DL Q₁ P_DL) u₁ := fun v hv ↦ by
    simpa only [downlinkOmittedNoiseObj_eq_prob1Obj_zero] using hmin_at 0 le_rfl hv
  refine ⟨hSig0_pd, hQ1_mem, hu1_mem, hu1_omit, fun s hs ↦ hmin_at s hs, ?_⟩
  intro u hu hmin
  have hu_pos : 0 < ‖u (0, 0)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (by simpa [h_DL, dotProduct_finOneProdOne] using hu.1 0))
  have hu_le : ‖u (0, 0)‖ ^ 2 ≤ 9 := by
    have hp := hu.2; rw [vecNormSq_finOneProdOne, trace_finOneProdOne] at hp
    simp [Q₁, P_DL] at hp; linarith
  have hu_eq9 : ‖u (0, 0)‖ ^ 2 = 9 := by
    by_contra hne9; have hu_lt : ‖u (0, 0)‖ ^ 2 < 9 := lt_of_le_of_ne hu_le hne9
    rcases hmin with hmo | ⟨s, hs, hms⟩
    · have hle := hmo hu1_mem
      change downlinkOmittedNoiseObj Phi2 h_DL u Q₁ ≤ downlinkOmittedNoiseObj Phi2 h_DL u₁ Q₁ at hle
      rw [downlinkOmittedNoiseObj_eq_prob1Obj_zero, downlinkOmittedNoiseObj_eq_prob1Obj_zero,
        h_eval 0 u, h_eval 0 u₁, show ‖u₁ (0, 0)‖ ^ 2 = 9 by norm_num [u₁]] at hle
      linarith [div_lt_div_of_pos_left zero_lt_one hu_pos hu_lt]
    · have hle := hms hu1_mem
      change downlinkOptProb1Obj Phi2 s h_DL u Q₁ ≤ downlinkOptProb1Obj Phi2 s h_DL u₁ Q₁ at hle
      rw [h_eval s u, h_eval s u₁, show ‖u₁ (0, 0)‖ ^ 2 = 9 by norm_num [u₁]] at hle
      linarith [div_lt_div_of_pos_left (add_pos_of_nonneg_of_pos hs zero_lt_one) hu_pos hu_lt]
  have hvnorm : vecNormSq u = 9 := by simpa [vecNormSq_finOneProdOne] using hu_eq9
  have hcap_u : downlinkJointCap_raw u Q₁ = Real.log 10 := by
    rw [downlinkJointCap_raw_finOneProdOne, hu_eq9]; simp [Q₁]; norm_num
  have hnotcap : ¬ downlinkJointCap_raw u Q₁ ≤ C := by
    rw [hcap_u, not_le]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hc1 : (Fintype.card (Fin 1 × Fin 1) : ℝ) = 1 := by simp
  have hnotmaj : ∀ Sigma_mat : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ,
      Sigma_mat.PosDef → ¬ downlinkCapMajorant u Q₁ Sigma_mat ≤ C + 1 := fun _ hS hle ↦ by
    have h1 := downlinkJointCap_raw_le_majorant_sub_card u hQ1_pd.posDef hS
    rw [hc1] at h1; exact hnotcap (by linarith)
  have hSig1_pd : (vecMulVec u (star u) + Q₁).PosDef :=
    hQ1_pd.posDef.posSemidef_add (Matrix.posSemidef_vecMulVec_self_star u)
  have h44_empty : downlinkProb44Feasible u (vecMulVec u (star u) + Q₁) C P_DL = ∅ := by
    ext Q; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hQ, hmaj, hpowQ⟩
    have hq_pos : 0 < (Q (0, 0) (0, 0)).re := ((isPosDiag_finOneProdOne_iff Q).mp hQ).1
    have hq_le : (Q (0, 0) (0, 0)).re ≤ 1 := by rw [trace_finOneProdOne] at hpowQ; linarith
    have hcapQ : Real.log 10 ≤ downlinkJointCap_raw u Q := by
      rw [downlinkJointCap_raw_finOneProdOne, hu_eq9]
      exact Real.log_le_log (by norm_num) ((le_div_iff₀ hq_pos).mpr (by linarith))
    have hmajQ := downlinkJointCap_raw_le_majorant_sub_card u hQ.posDef hSig1_pd
    rw [hc1] at hmajQ hmaj
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 10)]
  exact ⟨hvnorm, hnotcap, hnotmaj, hSig1_pd, h44_empty⟩

end Counterexamples

end Papers.arxiv_2305_06279
