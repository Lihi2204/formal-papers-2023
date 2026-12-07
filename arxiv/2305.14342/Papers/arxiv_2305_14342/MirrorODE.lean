module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Zhiyuan Li, David Hall, Percy
   Liang, Tengyu Ma, "Sophia: A Scalable Stochastic Second-order Optimizer for Language Model
   Pre-training", arXiv:2305.14342 (v4), https://arxiv.org/abs/2305.14342v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14342.Defs
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Convex.LegendreHessian
import PaperLib.Analysis.Matrix.WeylInequalities
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Mirror ODE, Spectral Loewner Bounds, and Loss-Approximation Lemmas

Formalizes the convex-analytic mirror ODE machinery, spectral Loewner comparisons, coercivity,
local distance/gradient/PL bounds, and truncated-gradient continuation for
*Sophia: A Scalable Stochastic Second-order Optimizer for Language Model Pre-training*
(`arXiv:2305.14342v4`), proved under standard Lean axioms.

## Main declarations

* `inv_mul_le_two_imp_loewner`, `hessianMat_loewner_of_norm_sub_le`,
  `hessianMat_loewner_twoR`: spectral/Loewner bridge.
* `exists_loss_ge_of_norm_ge`, `tendsto_loss_cocompact_atTop`: coercivity.
* `small_loss_imply_small_distance`, `small_gradient_imply_small_loss`: local distance bounds.
* `exists_mirrorODE_solution`: mirror ODE existence on `[0, 1]`.
* `exists_grad_segment_curve_on_closedBall`: truncated-gradient segment inversion.
* `small_loss_or_gradient_imply_loss_approx`, `small_loss_or_gradient_imply_PL`,
  `small_loss_imply_no_clipping`, `no_clipping_imply_loss_approximation`: loss approximation,
  local PL inequality, and no-clipping guarantees.

## Source correspondence

* `appendix.tex`:
  `exists_loss_ge_of_norm_ge`, `tendsto_loss_cocompact_atTop`, `small_loss_imply_small_distance`,
  `small_gradient_imply_small_loss`, `exists_mirrorODE_solution`,
  `small_loss_or_gradient_imply_loss_approx`, `small_loss_or_gradient_imply_PL`,
  `small_loss_imply_no_clipping`, `no_clipping_imply_loss_approximation`.

## Formalization Notes

* `appendix.tex` (`\label{lem:soln_existence_mirror_ode}`,
  line 172): line 172 writes `θ(0) = θ*` alongside `θ(0) = θ` (line 170), a typographical slip for
  `θ(1) = θ*` (as derived on line 183 and cited on line 197). `exists_mirrorODE_solution` states
  `x 0 = θ ∧ x 1 = θstar` (disproof of the literal `θ(0) = θ*` typo in
  `Papers/arxiv_2305_14342/ErrataWitnesses.lean`).
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set Unitary
open PaperLib.Optimization.FirstOrder
open scoped BigOperators MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2305_14342

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Spectral / Loewner Bridge -/

section SpectralLoewner

private lemma loewner_smul_le_smul {ι : Type*} [Finite ι] {A B : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hAB : A ≤ B) : c • A ≤ c • B := by
  have := Fintype.ofFinite ι; rw [Matrix.le_iff] at hAB ⊢; rw [← smul_sub]; exact hAB.smul hc

private lemma hermitian_spectral_eq_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa only [conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.spectral_theorem

private lemma spectral_eigenvec_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ v ⬝ᵥ v = 1 ∧ M *ᵥ v = hM.eigenvalues i • v ∧
      v ⬝ᵥ (M *ᵥ v) = hM.eigenvalues i := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  let e : ι → ℝ := Pi.single i 1
  let v : ι → ℝ := U *ᵥ e
  have hUtv : Uᵀ *ᵥ v = e := by
    dsimp [v, U]; rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mulVec]
  have hvv : v ⬝ᵥ v = 1 := by
    rw [show v = U *ᵥ e from rfl, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose U,
      Matrix.vecMul_transpose, Matrix.transpose_transpose, hUtv]; simp [e]
  have hdiag : Matrix.diagonal hM.eigenvalues *ᵥ e = hM.eigenvalues i • e := by
    ext j; by_cases hij : j = i <;> simp [e, hij]
  have hMv : M *ᵥ v = hM.eigenvalues i • v := by
    nth_rw 1 [hermitian_spectral_eq_transpose hM]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUtv, hdiag,
      Matrix.mulVec_smul]
  refine ⟨v, fun h0 ↦ by rw [h0, dotProduct_zero] at hvv; norm_num at hvv, hvv, hMv, ?_⟩
  rw [hMv, dotProduct_smul, hvv, smul_eq_mul, mul_one]

private lemma loewner_of_spectral_diag_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (U : unitaryGroup ι ℝ) {d : ι → ℝ}
    (hM_eq : M = (U : Matrix ι ι ℝ) * Matrix.diagonal d * (U : Matrix ι ι ℝ)ᵀ)
    {a b : ℝ} (ha : ∀ i : ι, a ≤ d i) (hb : ∀ i : ι, d i ≤ b) :
    a • (1 : Matrix ι ι ℝ) ≤ M ∧ M ≤ b • (1 : Matrix ι ι ℝ) := by
  have hdiag_le {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : Matrix.diagonal f ≤ Matrix.diagonal g := by
    rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    exact fun i ↦ sub_nonneg.mpr (h i)
  have hca := Matrix.transpose_mul_mul_le_of_le (hdiag_le ha) (U : Matrix ι ι ℝ)ᵀ
  have hcb := Matrix.transpose_mul_mul_le_of_le (hdiag_le hb) (U : Matrix ι ι ℝ)ᵀ
  rw [Matrix.transpose_transpose] at hca hcb
  have hsmul (r : ℝ) : (U : Matrix ι ι ℝ) * Matrix.diagonal (fun _ ↦ r) * (U : Matrix ι ι ℝ)ᵀ =
      r • (1 : Matrix ι ι ℝ) := by
    have hdiag_r : Matrix.diagonal (fun _ : ι ↦ r) = r • (1 : Matrix ι ι ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag_r, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (Unitary.mem_iff.mp U.2).2]
  rw [hsmul a, ← hM_eq] at hca; rw [← hM_eq, hsmul b] at hcb; exact ⟨hca, hcb⟩

private lemma posDef_inv_eq_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    C⁻¹ = (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i)⁻¹) *
      (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  let U := hC.isHermitian.eigenvectorUnitary
  let d := hC.isHermitian.eigenvalues
  have hd_pos := hC.isHermitian.posDef_iff_eigenvalues_pos.mp hC
  refine Matrix.inv_eq_right_inv ?_
  nth_rw 1 [hermitian_spectral_eq_transpose hC.isHermitian]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  calc ((U : Matrix ι ι ℝ) * Matrix.diagonal d * star (U : Matrix ι ι ℝ)) *
          ((U : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * star (U : Matrix ι ι ℝ))
      = (U : Matrix ι ι ℝ) * (Matrix.diagonal d * (star (U : Matrix ι ι ℝ) * U) *
          Matrix.diagonal (fun i ↦ (d i)⁻¹)) * star (U : Matrix ι ι ℝ) := by
          simp only [Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ) * star (U : Matrix ι ι ℝ) := by
          rw [Unitary.coe_star_mul_self U, Matrix.mul_one]; congr 2; ext i j
          rw [Matrix.diagonal_mul_diagonal]
          by_cases hij : i = j
          · subst hij; simp only [diagonal_apply_eq, one_apply_eq]
            exact mul_inv_cancel₀ (hd_pos i).ne'
          · simp [hij]
    _ = 1 := by rw [Matrix.mul_one]; exact Unitary.coe_mul_star_self U

private lemma posDef_inv_le_of_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : A.PosDef) (hc : 0 < c)
    (hcA : c • (1 : Matrix ι ι ℝ) ≤ A) : A⁻¹ ≤ c⁻¹ • (1 : Matrix ι ι ℝ) := by
  have hc_le (i : ι) : c ≤ hA.isHermitian.eigenvalues i := by
    obtain ⟨v, _, hvv, _, hvAv⟩ := spectral_eigenvec_eval hA.isHermitian i
    have h1 := Matrix.dotProduct_mulVec_le_of_loewner hcA v
    rwa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hvv, smul_eq_mul, mul_one,
      hvAv] at h1
  have hd_pos := hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA
  exact (loewner_of_spectral_diag_bounds hA.isHermitian.eigenvectorUnitary
    (posDef_inv_eq_spectral hA) (a := (0 : ℝ)) (b := c⁻¹)
    (fun i ↦ (inv_pos.mpr (hd_pos i)).le) (fun i ↦ inv_anti₀ hc (hc_le i))).2

/-- Spectral-to-Loewner bridge: if `A` and `B` are positive definite and both `A⁻¹ * B` and
`B⁻¹ * A` have Euclidean `ℓ²` operator norm at most `2`, then `(1 / 2) • A ≤ B ≤ 2 • A` and
`(1 / 2) • A⁻¹ ≤ B⁻¹ ≤ 2 • A⁻¹`. -/
theorem inv_mul_le_two_imp_loewner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A⁻¹ * B)‖ ≤ 2)
    (hBA : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (B⁻¹ * A)‖ ≤ 2) :
    ((1 / 2 : ℝ) • A ≤ B ∧ B ≤ (2 : ℝ) • A) ∧
      ((1 / 2 : ℝ) • A⁻¹ ≤ B⁻¹ ∧ B⁻¹ ≤ (2 : ℝ) • A⁻¹) := by
  let S : Matrix ι ι ℝ := CFC.sqrt A
  have hS_symm : S.IsSymm :=
    isHermitian_iff_isSymm.mp (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS_det : IsUnit S.det := by
    have hA_det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    rw [← hSS, Matrix.det_mul] at hA_det; exact isUnit_of_mul_isUnit_left hA_det
  let R : Matrix ι ι ℝ := S⁻¹
  have hSR : S * R = 1 := Matrix.mul_nonsing_inv S hS_det
  have hRS : R * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hRT : Rᵀ = R := by dsimp [R]; rw [Matrix.transpose_nonsing_inv, hS_symm.eq]
  have hAinv : A⁻¹ = R * R := Matrix.inv_eq_right_inv <| by
    rw [← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc S R R, hSR, Matrix.one_mul, hSR]
  let C : Matrix ι ι ℝ := R * B * R
  have hB_symm : B.IsSymm := isHermitian_iff_isSymm.mp hB.isHermitian
  have hC_herm : C.IsHermitian := isHermitian_iff_isSymm.mpr <| by
    dsimp [C]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hRT, hB_symm.eq,
      Matrix.mul_assoc]
  have hC_pd : C.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hC_herm fun x hx ↦ by
    rw [star_trivial]
    have hRx_ne : R *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      simpa [Matrix.mulVec_mulVec, hSR] using congrArg (S *ᵥ ·) h0
    have hquad : x ⬝ᵥ (C *ᵥ x) = (R *ᵥ x) ⬝ᵥ (B *ᵥ (R *ᵥ x)) := by
      rw [show C *ᵥ x = Rᵀ *ᵥ (B *ᵥ (R *ᵥ x)) by
        rw [hRT]; simp only [C, Matrix.mul_assoc, Matrix.mulVec_mulVec],
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]; simpa only [star_trivial] using hB.dotProduct_mulVec_pos hRx_ne
  have hB_det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hCinv : C⁻¹ = S * B⁻¹ * S := Matrix.inv_eq_right_inv <| by
    dsimp [C]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R S _, hRS, Matrix.one_mul, ← Matrix.mul_assoc B B⁻¹ S,
      Matrix.mul_nonsing_inv B hB_det, Matrix.one_mul, hRS]
  have hAB_eq : A⁻¹ * B = R * C * S := by
    rw [hAinv, ← Matrix.mul_one (R * R * B), ← hRS]; dsimp [C]; simp only [Matrix.mul_assoc]
  have hBA_eq : B⁻¹ * A = R * C⁻¹ * S := by
    rw [← Matrix.one_mul B⁻¹, ← hRS, ← hSS, hCinv]; simp only [Matrix.mul_assoc]
  let d : ι → ℝ := hC_herm.eigenvalues
  have hd_pos := hC_herm.posDef_iff_eigenvalues_pos.mp hC_pd
  have hC_det := (Matrix.isUnit_iff_isUnit_det C).mp hC_pd.isUnit
  have heig_bounds : ∀ i : ι, (1 / 2 : ℝ) ≤ d i ∧ d i ≤ 2 := fun i ↦ by
    obtain ⟨v, hv_ne, _, hCv, _⟩ := spectral_eigenvec_eval hC_herm i
    let w : ι → ℝ := R *ᵥ v
    have hSw : S *ᵥ w = v := by dsimp [w]; rw [Matrix.mulVec_mulVec, hSR, Matrix.one_mulVec]
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne (by rw [← hSw, hw0, Matrix.mulVec_zero])
    have hbound {M : Matrix ι ι ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hM : M *ᵥ v = ξ • v)
        (h2M : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (R * M * S)‖ ≤ 2) : ξ ≤ 2 := by
      have hnorm := Matrix.norm_le_l2OpNorm_of_mulVec_eq_smul (A := R * M * S) (ξ := ξ) hw_ne
        (by rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSw, hM,
          Matrix.mulVec_smul])
      rw [Real.norm_eq_abs, abs_of_pos hξ] at hnorm; exact hnorm.trans h2M
    have hCinv_v : C⁻¹ *ᵥ v = (d i)⁻¹ • v := by
      calc C⁻¹ *ᵥ v = C⁻¹ *ᵥ ((d i)⁻¹ • (d i • v)) := by
            rw [smul_smul, inv_mul_cancel₀ (hd_pos i).ne', one_smul]
        _ = (d i)⁻¹ • ((C⁻¹ * C) *ᵥ v) := by rw [← hCv, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = (d i)⁻¹ • v := by rw [Matrix.nonsing_inv_mul C hC_det, Matrix.one_mulVec]
    have hd_inv_le := hbound (inv_pos.mpr (hd_pos i)) hCinv_v (hBA_eq ▸ hBA)
    exact ⟨by have := (inv_le_iff_one_le_mul₀ (hd_pos i)).mp hd_inv_le; linarith,
      hbound (hd_pos i) hCv (hAB_eq ▸ hAB)⟩
  have hC_loew := loewner_of_spectral_diag_bounds hC_herm.eigenvectorUnitary
    (hermitian_spectral_eq_transpose hC_herm)
    (fun i ↦ (heig_bounds i).1) (fun i ↦ (heig_bounds i).2)
  have hCinv_loew := loewner_of_spectral_diag_bounds hC_herm.eigenvectorUnitary
    (posDef_inv_eq_spectral hC_pd) (a := (1 / 2 : ℝ)) (b := 2)
    (fun i ↦ by rw [← one_div]; exact one_div_le_one_div_of_le (hd_pos i) (heig_bounds i).2)
    (fun i ↦ (inv_le_iff_one_le_mul₀ (hd_pos i)).mpr (by linarith [(heig_bounds i).1]))
  have hS_conj (r : ℝ) : Sᵀ * (r • (1 : Matrix ι ι ℝ)) * S = r • A := by
    rw [hS_symm.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS]
  have hSCS : Sᵀ * C * S = B := by
    rw [hS_symm.eq]; dsimp [C]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S R _, hSR, Matrix.one_mul, hRS, Matrix.mul_one]
  have hR_conj (r : ℝ) : Rᵀ * (r • (1 : Matrix ι ι ℝ)) * R = r • A⁻¹ := by
    rw [hRT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hAinv]
  have hRCinvR : Rᵀ * C⁻¹ * R = B⁻¹ := by
    rw [hRT, hCinv]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R S _, hRS, Matrix.one_mul, hSR, Matrix.mul_one]
  exact ⟨⟨by simpa only [hS_conj, hSCS] using Matrix.transpose_mul_mul_le_of_le hC_loew.1 S,
      by simpa only [hSCS, hS_conj] using Matrix.transpose_mul_mul_le_of_le hC_loew.2 S⟩,
    ⟨by simpa only [hR_conj, hRCinvR] using Matrix.transpose_mul_mul_le_of_le hCinv_loew.1 R,
      by simpa only [hRCinvR, hR_conj] using Matrix.transpose_mul_mul_le_of_le hCinv_loew.2 R⟩⟩

/-- When `‖θ - θ'‖ ≤ R`, `∇² L(θ)` and `∇² L(θ')` (and their inverses) satisfy two-sided
Loewner sandwiches with constants `1 / 2` and `2`. -/
theorem hessianMat_loewner_of_norm_sub_le {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hdist : ‖θ - θ'‖ ≤ R) :
    ((1 / 2 : ℝ) • Optimization.hessianMat L θ' ≤ Optimization.hessianMat L θ ∧
      Optimization.hessianMat L θ ≤ (2 : ℝ) • Optimization.hessianMat L θ') ∧
      ((1 / 2 : ℝ) • (Optimization.hessianMat L θ')⁻¹ ≤ (Optimization.hessianMat L θ)⁻¹ ∧
        (Optimization.hessianMat L θ)⁻¹ ≤ (2 : ℝ) • (Optimization.hessianMat L θ')⁻¹) :=
  inv_mul_le_two_imp_loewner
    (posDef_hessianMat_of_assumptions h1 h2 θ') (posDef_hessianMat_of_assumptions h1 h2 θ)
    (h2.mult_lipschitz θ θ' hdist) (h2.mult_lipschitz θ' θ (by rwa [norm_sub_rev]))

/-- Midpoint two-step Loewner bound: when `‖θ - θ'‖ ≤ 2 * R`,
`(1 / 4 : ℝ) • ∇² L(θ') ≤ ∇² L(θ)`. -/
theorem hessianMat_loewner_twoR {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hdist : ‖θ - θ'‖ ≤ 2 * R) :
    (1 / 4 : ℝ) • Optimization.hessianMat L θ' ≤ Optimization.hessianMat L θ := by
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (θ + θ')
  have hm1 : ‖θ - m‖ ≤ R := by
    rw [show θ - m = (1 / 2 : ℝ) • (θ - θ') by dsimp [m]; module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]; linarith
  have hm2 : ‖m - θ'‖ ≤ R := by
    rw [show m - θ' = (1 / 2 : ℝ) • (θ - θ') by dsimp [m]; module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]; linarith
  have hscaled := loewner_smul_le_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (hessianMat_loewner_of_norm_sub_le h1 h2 hm2).1.1
  rw [smul_smul, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at hscaled
  exact hscaled.trans (hessianMat_loewner_of_norm_sub_le h1 h2 hm1).1.1

private lemma smul_one_le_hessianMat_at_min {d : ℕ} {L : Vec d → ℝ} {θstar : Vec d} {μ : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) :
    μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Optimization.hessianMat L θstar :=
  (Matrix.IsSymm.le_iff_dotProduct_mulVec (Matrix.isSymm_one.smul μ)
    (Optimization.isSymm_hessianMat (h1.contDiff.contDiffAt (x := θstar)))).mpr fun x ↦ by
    have hray := h1.rayleigh_ge (WithLp.toLp 2 x)
    rw [EuclideanSpace.norm_sq_eq] at hray; simp only [Real.norm_eq_abs, sq_abs] at hray
    have hdot : x ⬝ᵥ ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) = μ * ∑ i, x i ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
      simp [sq]
    exact hdot.le.trans hray

private lemma hessianMat_inv_at_min_le {d : ℕ} {L : Vec d → ℝ} {θstar : Vec d} {μ : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) :
    (Optimization.hessianMat L θstar)⁻¹ ≤ μ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  posDef_inv_le_of_smul_one_le h1.posDef_at_min h1.mu_pos (smul_one_le_hessianMat_at_min h1)

end SpectralLoewner

/-! ### Coercivity and Local Distance / Gradient Bounds -/

section CoercivityAndLocalBounds

private lemma quadFormCLM_continuous {d : ℕ} (g : Fin d → ℝ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ g ⬝ᵥ (M *ᵥ g)) :=
  ({ toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ g ⬝ᵥ (M *ᵥ g)
     map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
     map_smul' := fun r M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] } :
      Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ).continuous_of_finiteDimensional

private lemma continuous_one_sub_mul_quadForm {d : ℕ} {L : Vec d → ℝ}
    (hL : ContDiff ℝ 2 L) (x₀ v : Vec d) :
    Continuous (fun t : ℝ ↦
      (1 - t) * (v.ofLp ⬝ᵥ (Optimization.hessianMat L (x₀ + t • v) *ᵥ v.ofLp))) :=
  (continuous_const.sub continuous_id).mul
    ((quadFormCLM_continuous v.ofLp).comp ((Optimization.continuous_hessianMat hL).comp
      (by fun_prop)))

private lemma intervalIntegrable_one_sub_mul_const (c : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) * c) volume 0 1 :=
  ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1

private lemma integral_one_sub_mul_const (c : ℝ) :
    ∫ t in (0 : ℝ)..1, (1 - t) * c = (1 / 2 : ℝ) * c := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s - s * s / 2) * c) ((1 - t) * c) t := fun t _ ↦ by
    have h1 :=
      ((hasDerivAt_id t).sub (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)).mul_const c
    convert h1 using 1 <;> [funext s; skip] <;> simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_one_sub_mul_const c)]; ring

private lemma hasDerivAt_comp_line {d : ℕ} {L : Vec d → ℝ}
    (hL : ContDiff ℝ 2 L) (x v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ L (x + s • v)) ⟪v, gradient L (x + t • v)⟫_ℝ t ∧
      HasDerivAt (fun s : ℝ ↦ ⟪v, gradient L (x + s • v)⟫_ℝ)
        (v.ofLp ⬝ᵥ (Optimization.hessianMat L (x + t • v) *ᵥ v.ofLp)) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hd := (hL.differentiable (by norm_num) (x + t • v)).hasGradientAt.hasFDerivAt
  have hg := (hL.contDiffAt (x := x + t • v)).hasDerivAt_gradient_comp hγ
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using
      hd.comp_hasDerivAt t hγ
  · simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm,
      Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator] using
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hg

private lemma sub_sub_inner_gradient_eq_integral {d : ℕ} {L : Vec d → ℝ}
    (hL : ContDiff ℝ 2 L) (x v : Vec d) :
    L (x + v) - L x - ⟪gradient L x, v⟫_ℝ =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (v.ofLp ⬝ᵥ (Optimization.hessianMat L (x + t • v) *ᵥ v.ofLp)) := by
  let ψ : ℝ → ℝ := fun t ↦ L (x + t • v) + (1 - t) * ⟪v, gradient L (x + t • v)⟫_ℝ
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt ψ ((1 - t) * (v.ofLp ⬝ᵥ (Optimization.hessianMat L (x + t • v) *ᵥ v.ofLp))) t :=
    fun t _ ↦ by
      have h12 := hasDerivAt_comp_line hL x v t
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        convert (hasDerivAt_id t).const_sub (1 : ℝ) using 1; funext s; simp
      convert h12.1.add (hlin.mul h12.2) using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_one_sub_mul_quadForm hL x v).intervalIntegrable 0 1)
  have hψ1 : ψ 1 = L (x + v) := by simp [ψ]
  have hψ0 : ψ 0 = L x + ⟪gradient L x, v⟫_ℝ := by simp [ψ]
  rw [hψ1, hψ0] at hftc; linarith

private lemma inv_norm_smul_mem_sphere {d : ℕ} {v : Vec d} (hv : 0 < ‖v‖) :
    ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec d) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]
  exact inv_mul_cancel₀ hv.ne'

private lemma rayleigh_half_le_hessianMat {d : ℕ} {L : Vec d → ℝ} {θstar : Vec d} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {y : Vec d} (hy : ‖y - θstar‖ ≤ R) (v : Vec d) :
    (1 / 2 : ℝ) * (μ * ‖v‖ ^ 2) ≤ v.ofLp ⬝ᵥ (Optimization.hessianMat L y *ᵥ v.ofLp) := by
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner
    (hessianMat_loewner_of_norm_sub_le h1 h2 hy).1.1 v.ofLp
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hquad
  exact (mul_le_mul_of_nonneg_left (h1.rayleigh_ge v) (by norm_num)).trans hquad

private lemma loss_gt_min_of_ne {d : ℕ} {L : Vec d → ℝ} {θstar : Vec d} {μ : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) {θ : Vec d} (hne : θ ≠ θstar) : L θstar < L θ := by
  have hmin : gradient L θstar = 0 := (h1.gradient_eq_zero_iff θstar).mpr rfl
  simpa [hmin] using (strictConvexOn_iff_tangent_lt_of_hasGradientAt convex_univ
    (fun x _ ↦ (h1.contDiff.differentiable (by norm_num) x).hasGradientAt)).mp
    h1.strictConvex θstar (mem_univ _) θ (mem_univ _) hne.symm

private lemma gradient_injective {d : ℕ} {L : Vec d → ℝ} {θstar : Vec d} {μ : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) : Function.Injective (gradient L) := fun x y hxy ↦ by
  by_contra hne
  have hpos := (strictConvexOn_iff_inner_sub_pos_of_hasGradientAt convex_univ
    (fun z _ ↦ (h1.contDiff.differentiable (by norm_num) z).hasGradientAt)).mp
    h1.strictConvex x (mem_univ _) y (mem_univ _) hne
  rw [hxy, sub_self, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- Coercive linear growth lower bound: under `HasSophiaMinPD`, `L(θ) → ∞` as `‖θ‖ → ∞`,
explicitly as `∀ M, ∃ K, ∀ θ, K ≤ ‖θ‖ → M ≤ L θ`. -/
theorem exists_loss_ge_of_norm_ge {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (h1 : HasSophiaMinPD L θstar μ) (M : ℝ) :
    ∃ K : ℝ, ∀ θ : EuclideanSpace ℝ (Fin d), K ≤ ‖θ‖ → M ≤ L θ := by
  have : Nonempty (Fin d) := ⟨⟨0, h1.dim_pos⟩⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : Vec d) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (h1.contDiff.continuous.comp (continuous_const.add continuous_id)).continuousOn
  have hu₀_ne : θstar + u₀ ≠ θstar := fun h ↦ by
    have h0 : u₀ = 0 := by simpa using congrArg (· - θstar) h
    have hn := mem_sphere_zero_iff_norm.mp hu₀_mem; rw [h0, norm_zero] at hn; norm_num at hn
  let Δ : ℝ := L (θstar + u₀) - L θstar
  have hΔ_pos : 0 < Δ := sub_pos.mpr (loss_gt_min_of_ne h1 hu₀_ne)
  refine ⟨max (‖θstar‖ + 1) (‖θstar‖ + (M - L θstar) / Δ), fun θ hθ ↦ ?_⟩
  have hdist_ge : 1 ≤ ‖θ - θstar‖ := by
    have := (le_max_left _ _).trans hθ; linarith [norm_sub_norm_le θ θstar]
  have hdist_pos : 0 < ‖θ - θstar‖ := lt_of_lt_of_le zero_lt_one hdist_ge
  let r : ℝ := ‖θ - θstar‖
  have hconv := h1.strictConvex.convexOn.2 (mem_univ θstar) (mem_univ θ)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hdist_ge)) (inv_nonneg.mpr hdist_pos.le)
    (sub_add_cancel 1 r⁻¹)
  rw [show (1 - r⁻¹) • θstar + r⁻¹ • θ = θstar + r⁻¹ • (θ - θstar) by module,
    smul_eq_mul, smul_eq_mul] at hconv
  have hmin_u : L (θstar + u₀) ≤ L (θstar + r⁻¹ • (θ - θstar)) :=
    hu₀_min (inv_norm_smul_mem_sphere hdist_pos)
  have hstep1 : Δ ≤ r⁻¹ * (L θ - L θstar) := by dsimp [Δ]; linarith
  have hstep2 : r * Δ ≤ L θ - L θstar := by
    calc r * Δ ≤ r * (r⁻¹ * (L θ - L θstar)) := mul_le_mul_of_nonneg_left hstep1 hdist_pos.le
      _ = L θ - L θstar := by rw [← mul_assoc, mul_inv_cancel₀ hdist_pos.ne', one_mul]
  have hθ_M : ‖θstar‖ + (M - L θstar) / Δ ≤ ‖θ‖ := (le_max_right _ _).trans hθ
  have hM_le : M - L θstar ≤ r * Δ := (div_mul_cancel₀ _ hΔ_pos.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right (by linarith [norm_sub_norm_le θ θstar]) hΔ_pos.le)
  linarith

/-- Coercivity of `L` along the cocompact filter under `HasSophiaMinPD`. -/
theorem tendsto_loss_cocompact_atTop {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (h1 : HasSophiaMinPD L θstar μ) :
    Filter.Tendsto L (Filter.cocompact (EuclideanSpace ℝ (Fin d))) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M; obtain ⟨K, hK⟩ := exists_loss_ge_of_norm_ge h1 M
  refine Filter.mem_of_superset (isCompact_closedBall (0 : Vec d) K).compl_mem_cocompact
    fun θ hθ ↦ ?_
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hθ; exact hK θ hθ.le

/-- Small suboptimality `L θ - L θstar ≤ μ R² / 4` implies `‖θ - θstar‖ ≤ 2 √((L θ - L θstar) / μ)`
and `2 √((L θ - L θstar) / μ) ≤ R`. -/
theorem small_loss_imply_small_distance {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {θ : EuclideanSpace ℝ (Fin d)} (hloss : L θ - L θstar ≤ μ * R ^ 2 / 4) :
    ‖θ - θstar‖ ≤ 2 * Real.sqrt ((L θ - L θstar) / μ) ∧
      2 * Real.sqrt ((L θ - L θstar) / μ) ≤ R := by
  have hnonneg : 0 ≤ (L θ - L θstar) / μ :=
    div_nonneg (sub_nonneg.mpr (h1.isMin (mem_univ θ))) h1.mu_pos.le
  have hr_le : 2 * Real.sqrt ((L θ - L θstar) / μ) ≤ R := by
    have hdiv : (L θ - L θstar) / μ ≤ (R / 2) ^ 2 := by rw [div_le_iff₀ h1.mu_pos]; linarith
    linarith [(Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by linarith [h2.R_pos]))]
  refine ⟨?_, hr_le⟩; by_contra hlt; rw [not_le] at hlt
  set r : ℝ := 2 * Real.sqrt ((L θ - L θstar) / μ)
  have hr_nonneg : 0 ≤ r := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hdist_pos : 0 < ‖θ - θstar‖ := lt_of_le_of_lt hr_nonneg hlt
  have hL_gt : L θstar < L θ := loss_gt_min_of_ne h1 fun h ↦ by
    rw [h, sub_self, norm_zero] at hdist_pos; exact lt_irrefl 0 hdist_pos
  let α : ℝ := r / ‖θ - θstar‖
  have hα_nonneg : 0 ≤ α := div_nonneg hr_nonneg hdist_pos.le
  have hα_lt : α < 1 := (div_lt_one hdist_pos).mpr hlt
  let θ' : Vec d := θstar + α • (θ - θstar)
  have hconv := h1.strictConvex.convexOn.2 (mem_univ θstar) (mem_univ θ)
    (sub_nonneg.mpr hα_lt.le) hα_nonneg (sub_add_cancel 1 α)
  rw [show (1 - α) • θstar + α • θ = θ' by dsimp [θ']; module, smul_eq_mul, smul_eq_mul] at hconv
  have hL'_lt : L θ' < L θ := by have := sub_pos.mpr hα_lt; nlinarith
  have hnorm_v : ‖θ' - θstar‖ = r := by
    rw [show θ' - θstar = α • (θ - θstar) by dsimp [θ']; module, norm_smul,
      Real.norm_of_nonneg hα_nonneg]; exact div_mul_cancel₀ r hdist_pos.ne'
  have hint_eq := sub_sub_inner_gradient_eq_integral h1.contDiff θstar (θ' - θstar)
  rw [add_sub_cancel, (h1.gradient_eq_zero_iff θstar).mpr rfl, inner_zero_left, sub_zero] at hint_eq
  have hr_sq : r ^ 2 = 4 * ((L θ - L θstar) / μ) := by
    dsimp [r]; rw [mul_pow, Real.sq_sqrt hnonneg]; norm_num
  have hmu_r : μ * r ^ 2 = 4 * (L θ - L θstar) := by rw [hr_sq]; field_simp [h1.mu_pos.ne']
  have hint_le := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    (intervalIntegrable_one_sub_mul_const (2 * (L θ - L θstar)))
    ((continuous_one_sub_mul_quadForm h1.contDiff θstar (θ' - θstar)).intervalIntegrable 0 1)
    fun t ht ↦ by
      have hdist_t : ‖(θstar + t • (θ' - θstar)) - θstar‖ ≤ R := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, hnorm_v]
        exact (mul_le_of_le_one_left hr_nonneg ht.2).trans hr_le
      have hray := rayleigh_half_le_hessianMat h1 h2 hdist_t (θ' - θstar)
      rw [hnorm_v] at hray; exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht.2)
  rw [integral_one_sub_mul_const, ← hint_eq] at hint_le; linarith

/-- Small gradient norm `‖gradient L θ‖ ≤ R μ / 2` implies
`‖θ - θstar‖ ≤ 2 ‖gradient L θ‖ / μ ≤ R`. -/
theorem small_gradient_imply_small_loss {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {θ : EuclideanSpace ℝ (Fin d)} (hgrad : ‖gradient L θ‖ ≤ R * μ / 2) :
    ‖θ - θstar‖ ≤ 2 * ‖gradient L θ‖ / μ ∧ 2 * ‖gradient L θ‖ / μ ≤ R := by
  have hr_le : 2 * ‖gradient L θ‖ / μ ≤ R := by rw [div_le_iff₀ h1.mu_pos]; linarith
  refine ⟨?_, hr_le⟩; by_contra hlt; rw [not_le] at hlt
  set r : ℝ := 2 * ‖gradient L θ‖ / μ
  have hr_nonneg : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) h1.mu_pos.le
  set d0 : ℝ := ‖θ - θstar‖
  have hd0_pos : 0 < d0 := lt_of_le_of_lt hr_nonneg hlt
  let u : Vec d := d0⁻¹ • (θ - θstar)
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (inv_norm_smul_mem_sphere hd0_pos)
  let f : ℝ → ℝ := fun t ↦ ⟪u, gradient L (θstar + t • u)⟫_ℝ
  have hf'_cont : Continuous fun t : ℝ ↦
      u.ofLp ⬝ᵥ (Optimization.hessianMat L (θstar + t • u) *ᵥ u.ofLp) :=
    (quadFormCLM_continuous u.ofLp).comp
      ((Optimization.continuous_hessianMat h1.contDiff).comp (by fun_prop))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hasDerivAt_comp_line h1.contDiff θstar u t).2) (hf'_cont.intervalIntegrable 0 r)
  change _ = f r - f 0 at hftc
  have hf0 : f 0 = 0 := by
    dsimp [f]; rw [zero_smul, add_zero, (h1.gradient_eq_zero_iff θstar).mpr rfl, inner_zero_right]
  have hfr_ge : ‖gradient L θ‖ ≤ f r := by
    have hint := intervalIntegral.integral_mono_on (a := 0) (b := r) (μ := volume) hr_nonneg
      ((continuous_const : Continuous fun _ : ℝ ↦ μ / 2).intervalIntegrable 0 r)
      (hf'_cont.intervalIntegrable 0 r) fun t ht ↦ by
        have hdist_t : ‖(θstar + t • u) - θstar‖ ≤ R := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
          exact ht.2.trans hr_le
        have hray := rayleigh_half_le_hessianMat h1 h2 hdist_t u
        rw [hu_norm, one_pow, mul_one] at hray; linarith
    rw [hftc, hf0, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    have hcalc : r * (μ / 2) = ‖gradient L θ‖ := by dsimp [r]; field_simp [h1.mu_pos.ne']
    linarith
  have hθ_eq : θstar + d0 • u = θ := by
    dsimp [u, d0]; rw [smul_smul, mul_inv_cancel₀ hd0_pos.ne', one_smul, add_sub_cancel]
  have hne : θstar + r • u ≠ θ := fun heq ↦ by
    have hsub : (d0 - r) • u = 0 := by
      have : (θstar + d0 • u) - (θstar + r • u) = 0 := by rw [hθ_eq, heq, sub_self]
      simpa [sub_smul] using this
    rcases smul_eq_zero.mp hsub with h0 | hu0
    · linarith
    · rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
  have hstrict := (strictConvexOn_iff_inner_sub_pos_of_hasGradientAt convex_univ
    (fun x _ ↦ (h1.contDiff.differentiable (by norm_num) x).hasGradientAt)).mp
    h1.strictConvex (θstar + r • u) (mem_univ _) θ (mem_univ _) hne
  have h1' : ⟪gradient L θ, (d0 - r) • u⟫_ℝ = (d0 - r) * f d0 := by
    rw [real_inner_smul_right, real_inner_comm]; dsimp [f]; rw [hθ_eq]
  have h2' : ⟪gradient L (θstar + r • u), (d0 - r) • u⟫_ℝ = (d0 - r) * f r := by
    rw [real_inner_smul_right, real_inner_comm]
  rw [show θ - (θstar + r • u) = (d0 - r) • u by rw [← hθ_eq]; module,
    inner_sub_left, h1', h2'] at hstrict
  have hfr_lt : f r < f d0 := by have := sub_pos.mpr hlt; nlinarith
  have hfd0_le : f d0 ≤ ‖gradient L θ‖ := by
    dsimp [f]; rw [hθ_eq]
    exact (real_inner_le_norm u (gradient L θ)).trans_eq (by rw [hu_norm, one_mul])
  linarith

end CoercivityAndLocalBounds

/-! ### Mirror ODE Existence and Truncated-Gradient Segment Inversion -/

section MirrorODEAndSegment

private lemma hessianOperator_coercive_of_assumptions {d : ℕ} {L : Vec d → ℝ}
    {θstar : Vec d} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R) (x₀ : Vec d) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Vec d, c * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator L x₀ v, v⟫_ℝ := by
  have : Nonempty (Fin d) := ⟨⟨0, h1.dim_pos⟩⟩
  let q : Vec d → ℝ := fun v ↦ ⟪TauCeti.hessianOperator L x₀ v, v⟫_ℝ
  have hq_cont : Continuous q := Continuous.inner (TauCeti.hessianOperator L x₀).continuous
    (continuous_id : Continuous (fun v : Vec d ↦ v))
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hq_cont.continuousOn
  have hv₀_ne : v₀.ofLp ≠ 0 := fun h ↦ by
    have hv0 : v₀ = 0 := (WithLp.ofLp_eq_zero _).mp h
    have hn := mem_sphere_zero_iff_norm.mp hv₀_mem; rw [hv0, norm_zero] at hn; norm_num at hn
  have hc_pos : 0 < q v₀ := by
    dsimp [q]; rw [← Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator]
    simpa only [star_trivial] using
      (posDef_hessianMat_of_assumptions h1 h2 x₀).dotProduct_mulVec_pos hv₀_ne
  refine ⟨q v₀, hc_pos, fun v ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp [q]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hq_scale : q (‖v‖⁻¹ • v) = (‖v‖⁻¹) ^ 2 * q v := by
      dsimp [q]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hqu : q v₀ ≤ (‖v‖⁻¹) ^ 2 * q v := hq_scale ▸ hv₀_min (inv_norm_smul_mem_sphere hv_pos)
    calc q v₀ * ‖v‖ ^ 2 ≤ ((‖v‖⁻¹) ^ 2 * q v) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hqu (sq_nonneg _)
      _ = q v := by field_simp [hv_pos.ne']

private lemma gradient_contDiff_one {d : ℕ} {L : Vec d → ℝ}
    (hL : ContDiff ℝ 2 L) : ContDiff ℝ 1 (gradient L) := by
  have heq : gradient L =
      ⇑(InnerProductSpace.toDual ℝ (Vec d)).symm.toContinuousLinearEquiv ∘ fderiv ℝ L :=
    funext fun y ↦ by
      simp only [Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      exact (InnerProductSpace.toDual ℝ (Vec d)).eq_symm_apply.2 toDual_gradient
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (Vec d)).symm.toContinuousLinearEquiv.contDiff.comp
    (hL.fderiv_right (m := 1) (by norm_num))

private def newtonDir {d : ℕ} (L : Vec d → ℝ) (θ w : Vec d) : Vec d :=
  WithLp.toLp 2 ((Optimization.hessianMat L θ)⁻¹ *ᵥ w.ofLp)

private lemma hessianMat_mulVec_newtonDir {d : ℕ} {L : Vec d → ℝ} {R : ℝ}
    (h2 : HasHessianMultLipschitz L R) (x w : Vec d) :
    Optimization.hessianMat L x *ᵥ (newtonDir L x w).ofLp = w.ofLp := by
  have hH_det := (Matrix.isUnit_iff_isUnit_det _).mp (h2.hessian_isUnit x)
  dsimp [newtonDir]
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH_det, Matrix.one_mulVec]

private lemma exists_localInverse_of_gradient {d : ℕ} {L : Vec d → ℝ} {θstar : Vec d} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R) (x₀ : Vec d) :
    ∃ (φ : Vec d → Vec d) (e : Vec d ≃L[ℝ] Vec d),
      HasStrictFDerivAt φ (e.symm : _ →L[ℝ] _) (gradient L x₀) ∧
      (∀ᶠ y in 𝓝 (gradient L x₀), gradient L (φ y) = y) ∧
      ContinuousAt φ (gradient L x₀) ∧ φ (gradient L x₀) = x₀ ∧
      (∀ w, e.symm w = newtonDir L x₀ w) := by
  obtain ⟨c, hc, hcoerc⟩ := hessianOperator_coercive_of_assumptions h1 h2 x₀
  let e := TauCeti.continuousLinearEquivOfCoercive hc hcoerc
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient L) x₀ := (gradient_contDiff_one h1.contDiff).contDiffAt
  have hgrad_fd : HasFDerivAt (gradient L) (e : _ →L[ℝ] _) x₀ := by
    rw [TauCeti.coe_continuousLinearEquivOfCoercive]
    exact ((h1.contDiff.contDiffAt (x := x₀)).hasStrictFDerivAt_gradient).hasFDerivAt
  have hn1 : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let hstr := hgrad_c1.hasStrictFDerivAt hgrad_fd hn1
  refine ⟨hgrad_c1.localInverse hgrad_fd hn1, e, hstr.to_localInverse,
    hstr.eventually_right_inverse, hstr.localInverse_continuousAt,
    hstr.localInverse_apply_image, fun w ↦ e.symm_apply_eq.mpr ?_⟩
  apply WithLp.ofLp_injective
  rw [show e (newtonDir L x₀ w) = TauCeti.hessianOperator L x₀ (newtonDir L x₀ w) from
    TauCeti.continuousLinearEquivOfCoercive_apply hc hcoerc _, ← Optimization.hessianMat_mulVec,
    hessianMat_mulVec_newtonDir h2]

private lemma hasDerivWithinAt_of_gradient_eq_sub_smul {d : ℕ} {L : Vec d → ℝ}
    {θstar : Vec d} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {s : Set ℝ} {x : ℝ → Vec d} {g₀ w : Vec d}
    (hx : ∀ t ∈ s, gradient L (x t) = g₀ - t • w) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    HasDerivWithinAt x (-newtonDir L (x t₀) w) s t₀ := by
  let x₀ := x t₀
  obtain ⟨φ, e, hφ_deriv, hφ_right, _, hφ_self, he_inv⟩ :=
    exists_localInverse_of_gradient h1 h2 x₀
  let γ : ℝ → Vec d := fun t ↦ g₀ - t • w
  have hγ_t0 : γ t₀ = gradient L x₀ := (hx t₀ ht₀).symm
  have hev_within : x =ᶠ[𝓝[s] t₀] fun t ↦ φ (γ t) := by
    have hγ_cont : ContinuousAt γ t₀ :=
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
    filter_upwards [nhdsWithin_le_nhds (hγ_cont.eventually (by rwa [hγ_t0])),
      self_mem_nhdsWithin] with t hgt hts
    exact gradient_injective h1 ((hx t hts).trans hgt.symm)
  have hγ_deriv : HasDerivAt γ (-w) t₀ := by
    convert ((hasDerivAt_id t₀).smul_const w).const_sub g₀ using 1; · ext t i; rfl
    · simp
  have hcomp_deriv : HasDerivAt (fun t ↦ φ (γ t)) (e.symm (-w)) t₀ :=
    (hγ_t0 ▸ hφ_deriv.hasFDerivAt).comp_hasDerivAt t₀ hγ_deriv
  rw [show e.symm (-w) = -newtonDir L x₀ w by rw [map_neg, he_inv w]] at hcomp_deriv
  exact hcomp_deriv.hasDerivWithinAt.congr_of_eventuallyEq hev_within (by rw [hγ_t0, hφ_self])

private lemma continuousOn_one_sub_quadForm_inv {d : ℕ} {L : Vec d → ℝ}
    {θstar : Vec d} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {s : Set ℝ} {x : ℝ → Vec d} (hx : ContinuousOn x s) (g : Fin d → ℝ) :
    ContinuousOn (fun t ↦ (1 - t) * (g ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ g))) s := by
  refine ((continuous_const.sub continuous_id).continuousOn).mul
    ((quadFormCLM_continuous g).comp_continuousOn fun t ht ↦ ?_)
  have hdet_ne : (Optimization.hessianMat L (x t)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (h2.hessian_isUnit (x t))).ne_zero
  have hring : ContinuousAt (Ring.inverse : ℝ → ℝ) (Optimization.hessianMat L (x t)).det :=
    (continuousAt_id.inv₀ hdet_ne).congr
      (Filter.Eventually.of_forall fun r ↦ (Ring.inverse_eq_inv r).symm)
  exact ContinuousAt.comp_continuousWithinAt (g := Inv.inv)
    (f := fun u ↦ Optimization.hessianMat L (x u))
    (continuousAt_matrix_inv (Optimization.hessianMat L (x t)) hring)
    (ContinuousAt.comp_continuousWithinAt
      ((Optimization.continuous_hessianMat h1.contDiff).continuousAt (x := x t)) (hx t ht))

private lemma exists_unique_grad_eq_one_sub_smul {d : ℕ} {L : Vec d → ℝ}
    {θstar : Vec d} {μ : ℝ} (h1 : HasSophiaMinPD L θstar μ)
    (θ : Vec d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ y : Vec d, gradient L y = (1 - t) • gradient L θ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact ⟨θ, by simp⟩
  let Φ : Vec d → ℝ := fun x ↦ L x - (1 - t) * ⟪gradient L θ, x⟫_ℝ
  have hΦ_cont : Continuous Φ :=
    h1.contDiff.continuous.sub (continuous_const.mul (continuous_const.inner continuous_id))
  have hdiff : ∀ x, HasGradientAt L (gradient L x) x :=
    fun x ↦ (h1.contDiff.differentiable (by norm_num) x).hasGradientAt
  let C₀ : ℝ := (1 - t) * (L θ - ⟪gradient L θ, θ⟫_ℝ)
  have hΦ_lower : ∀ x : Vec d, t * L x + C₀ ≤ Φ x := fun x ↦ by
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hdiff z)).mp
      h1.strictConvex.convexOn θ (mem_univ _) x (mem_univ _)
    rw [inner_sub_right] at htan
    have hmul := mul_le_mul_of_nonneg_left htan (sub_nonneg.mpr ht.2); dsimp [Φ, C₀]; linarith
  obtain ⟨K, hK⟩ := exists_loss_ge_of_norm_ge h1 ((Φ 0 - C₀ + 1) / t)
  have h0B : (0 : Vec d) ∈ Metric.closedBall 0 (max K 0) :=
    Metric.mem_closedBall_self (le_max_right K 0)
  obtain ⟨y, _, hy_min_B⟩ := (isCompact_closedBall (0 : Vec d) (max K 0)).exists_isMinOn
    ⟨0, h0B⟩ hΦ_cont.continuousOn
  have hy_global : IsMinOn Φ Set.univ y := fun x _ ↦ by
    by_cases hxB : x ∈ Metric.closedBall 0 (max K 0)
    · exact hy_min_B hxB
    · have hnorm : K ≤ ‖x‖ := (le_max_left K 0).trans (by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxB; exact hxB.le)
      have hmul : Φ 0 - C₀ + 1 ≤ t * L x := by
        calc Φ 0 - C₀ + 1 = ((Φ 0 - C₀ + 1) / t) * t := (div_mul_cancel₀ _ ht_pos.ne').symm
          _ ≤ t * L x := by linarith [mul_le_mul_of_nonneg_right (hK x hnorm) ht_pos.le]
      exact ((hy_min_B h0B).trans (by linarith)).trans (hΦ_lower x)
  have hzero := (hy_global.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero <|
    (hdiff y).hasFDerivAt.sub ((innerSL ℝ (gradient L θ)).hasFDerivAt.const_smul (1 - t))
  let v : Vec d := gradient L y - (1 - t) • gradient L θ
  have heval := congrArg (fun T : Vec d →L[ℝ] ℝ ↦ T v) hzero
  simp only [sub_apply, smul_apply, smul_eq_mul, zero_apply, toDual_apply_apply,
    innerSL_apply_apply] at heval
  have hv_inner : ⟪v, v⟫_ℝ = 0 := by
    dsimp [v]; rw [inner_sub_left, real_inner_smul_left]; exact heval
  exact ⟨y, sub_eq_zero.mp (inner_self_eq_zero.mp hv_inner)⟩

/-- Existence of a `C¹` mirror ODE solution on `[0, 1]` satisfying `x 0 = θ`, `x 1 = θstar`,
`∇L(x(t)) = (1 - t) ∇L(θ)`, and `x'(t) = -∇²L(x(t))⁻¹ ∇L(θ)`. -/
theorem exists_mirrorODE_solution {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn x (Set.Icc 0 1) ∧ x 0 = θ ∧ x 1 = θstar ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, gradient L (x t) = (1 - t) • gradient L θ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt x
          (-WithLp.toLp 2 ((Optimization.hessianMat L (x t))⁻¹ *ᵥ (gradient L θ).ofLp))
          (Set.Icc 0 1) t) := by
  classical
  let x : ℝ → Vec d := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    Classical.choose (exists_unique_grad_eq_one_sub_smul h1 θ ht) else θ
  have hx_grad : ∀ t ∈ Set.Icc (0 : ℝ) 1, gradient L (x t) = (1 - t) • gradient L θ :=
    fun t ht ↦ by
      dsimp [x]; rw [dite_eq_left ht]
      exact Classical.choose_spec (exists_unique_grad_eq_one_sub_smul h1 θ ht)
  have hx_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt x (-newtonDir L (x t) (gradient L θ))
      (Set.Icc 0 1) t := fun t ht ↦ hasDerivWithinAt_of_gradient_eq_sub_smul h1 h2
    (fun u hu ↦ by rw [hx_grad u hu, sub_smul, one_smul]) ht
  refine ⟨x, fun t ht ↦ (hx_deriv t ht).continuousWithinAt,
    gradient_injective h1 (by rw [hx_grad 0 (left_mem_Icc.mpr zero_le_one), sub_zero, one_smul]),
    (h1.gradient_eq_zero_iff (x 1)).mp
      (by rw [hx_grad 1 (right_mem_Icc.mpr zero_le_one), sub_self, zero_smul]),
    hx_grad, hx_deriv⟩

private lemma mirrorODE_loss_sub_eq_integral {d : ℕ} {L : Vec d → ℝ} {θstar : Vec d} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {θ : Vec d} {x : ℝ → Vec d}
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = θ)
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, gradient L (x t) = (1 - t) • gradient L θ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt x (-newtonDir L (x t) (gradient L θ)) (Set.Icc 0 1) t)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    L θ - L (x b) = ∫ t in (0 : ℝ)..b, (1 - t) * ((gradient L θ).ofLp ⬝ᵥ
      ((Optimization.hessianMat L (x t))⁻¹ *ᵥ (gradient L θ).ofLp)) := by
  let g : Fin d → ℝ := (gradient L θ).ofLp
  let q : ℝ → ℝ := fun t ↦ (1 - t) * (g ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ g))
  have hLx_deriv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt (L ∘ x) (-q t) t := fun t ht ↦ by
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hb.2⟩
    have hcomp :=
      (h1.contDiff.differentiable (by norm_num) (x t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt
        t ((hderiv t ht01).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hb.2)))
    have hval : (toDual ℝ (Vec d)) (gradient L (x t)) (-newtonDir L (x t) (gradient L θ)) =
        -q t := by
      rw [toDual_apply_apply]; dsimp [newtonDir, q, g]
      rw [hgrad t ht01, inner_neg_right, real_inner_smul_left,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct_comm]
    rwa [hval] at hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1
    (h1.contDiff.continuous.comp_continuousOn (hx_cont.mono (Set.Icc_subset_Icc_right hb.2)))
    hLx_deriv
    (((continuousOn_one_sub_quadForm_inv h1 h2 hx_cont g).mono
      (Set.Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc hb.1).neg
  rw [intervalIntegral.integral_neg] at hftc
  dsimp [q, g] at hftc; change -∫ t in (0 : ℝ)..b, _ = L (x b) - L (x 0) at hftc
  rw [hx0] at hftc; linarith

/-- Reusable truncated-gradient segment inversion inside `closedBall θ R`: if
`‖H(θ)⁻¹ w‖ ≤ R / 2`, there is a `C¹` curve `x` on `[0, 1]` with `x 0 = θ`,
`‖x t - θ‖ ≤ R`, `∇L(x t) = ∇L(θ) - t • w`, and `x'(t) = -H(x t)⁻¹ w`. -/
theorem exists_grad_segment_curve_on_closedBall {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (θ w : EuclideanSpace ℝ (Fin d))
    (hw : ‖WithLp.toLp 2 ((Optimization.hessianMat L θ)⁻¹ *ᵥ w.ofLp)‖ ≤ R / 2) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn x (Set.Icc 0 1) ∧ x 0 = θ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t - θ‖ ≤ R) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, gradient L (x t) = gradient L θ - t • w) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt x (-WithLp.toLp 2 ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp))
          (Set.Icc 0 1) t) := by
  classical
  let S : Set ℝ := {T ∈ Set.Icc (0 : ℝ) 1 | ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∃ y : Vec d, ‖y - θ‖ ≤ R ∧ gradient L y = gradient L θ - t • w}
  have hS0 : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, fun t ht ↦ by
    have : t = 0 := le_antisymm ht.2 ht.1; subst this; exact ⟨θ, by simp [h2.R_pos.le], by simp⟩⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hT ↦ hT.1.2⟩
  let T₀ : ℝ := sSup S
  have hT₀_mem_Icc : T₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd hS0, csSup_le ⟨0, hS0⟩ fun _ hT ↦ hT.1.2⟩
  have hT₀_in_S : T₀ ∈ S := ⟨hT₀_mem_Icc, fun t ht ↦ by
    rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
    · obtain ⟨T, hT_mem, htT⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ ht_lt
      exact hT_mem.2 t ⟨ht.1, htT.le⟩
    · by_cases hT0_zero : T₀ = 0
      · rw [hT0_zero]; exact ⟨θ, by simp [h2.R_pos.le], by simp⟩
      · have hT0_pos : 0 < T₀ := lt_of_le_of_ne hT₀_mem_Icc.1 (Ne.symm hT0_zero)
        have hex : ∀ n : ℕ, ∃ T ∈ S, T₀ - T₀ / (n + 1 : ℝ) < T := fun n ↦
          exists_lt_of_lt_csSup ⟨0, hS0⟩ (sub_lt_self T₀ (div_pos hT0_pos (by positivity)))
        let Tseq : ℕ → ℝ := fun n ↦ Classical.choose (hex n)
        have hTseq_mem : ∀ n : ℕ, Tseq n ∈ S := fun n ↦ (Classical.choose_spec (hex n)).1
        have hTseq_tendsto : Filter.Tendsto Tseq Filter.atTop (𝓝 T₀) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
            (fun n ↦ (Classical.choose_spec (hex n)).2.le) (fun n ↦ le_csSup hS_bdd (hTseq_mem n))
          simpa only [mul_zero, sub_zero, mul_one_div] using tendsto_const_nhds.sub
            (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat :
              Filter.Tendsto (fun n : ℕ ↦ T₀ * (1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 (T₀ * 0)))
        have hy_ex : ∀ n : ℕ, ∃ y : Vec d, ‖y - θ‖ ≤ R ∧ gradient L y = gradient L θ - Tseq n • w :=
          fun n ↦ (hTseq_mem n).2 (Tseq n) ⟨(hTseq_mem n).1.1, le_refl _⟩
        let yseq : ℕ → Vec d := fun n ↦ Classical.choose (hy_ex n)
        obtain ⟨y_lim, hy_lim_mem, φ, hφ_mono, hφ_tend⟩ :=
          (isCompact_closedBall θ R).tendsto_subseq fun n ↦ by
            rw [Metric.mem_closedBall, dist_eq_norm]; exact (Classical.choose_spec (hy_ex n)).1
        refine ⟨y_lim, by rwa [Metric.mem_closedBall, dist_eq_norm] at hy_lim_mem, ?_⟩
        have hlhs : Filter.Tendsto (fun k ↦ gradient L (yseq (φ k))) Filter.atTop
            (𝓝 (gradient L y_lim)) :=
          ((gradient_contDiff_one h1.contDiff).continuous.continuousAt.tendsto).comp hφ_tend
        have hrhs : Filter.Tendsto (fun k ↦ gradient L θ - Tseq (φ k) • w) Filter.atTop
            (𝓝 (gradient L θ - T₀ • w)) := tendsto_const_nhds.sub
          ((hTseq_tendsto.comp hφ_mono.tendsto_atTop).smul tendsto_const_nhds)
        have heq : (fun k ↦ gradient L (yseq (φ k))) = fun k ↦ gradient L θ - Tseq (φ k) • w :=
          funext fun k ↦ (Classical.choose_spec (hy_ex (φ k))).2
        rw [heq] at hlhs; exact tendsto_nhds_unique hlhs hrhs⟩
  let xT : ℝ → Vec d := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) T₀ then Classical.choose (hT₀_in_S.2 t ht) else θ
  have hxT_ball : ∀ t ∈ Set.Icc (0 : ℝ) T₀, ‖xT t - θ‖ ≤ R := fun t ht ↦ by
    dsimp [xT]; rw [dite_eq_left ht]; exact (Classical.choose_spec (hT₀_in_S.2 t ht)).1
  have hxT_grad : ∀ t ∈ Set.Icc (0 : ℝ) T₀, gradient L (xT t) = gradient L θ - t • w :=
    fun t ht ↦ by
      dsimp [xT]; rw [dite_eq_left ht]; exact (Classical.choose_spec (hT₀_in_S.2 t ht)).2
  have hxT_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T₀,
      HasDerivWithinAt xT (-newtonDir L (xT t) w) (Set.Icc 0 T₀) t :=
    fun t ht ↦ hasDerivWithinAt_of_gradient_eq_sub_smul h1 h2 hxT_grad ht
  have hderiv_norm : ∀ t ∈ Set.Icc (0 : ℝ) T₀, ‖-newtonDir L (xT t) w‖ ≤ R := fun t ht ↦ by
    rw [norm_neg]
    have hfac : newtonDir L (xT t) w = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((Optimization.hessianMat L (xT t))⁻¹ * Optimization.hessianMat L θ) (newtonDir L θ w) := by
      rw [Matrix.toEuclideanCLM_toLp]; dsimp [newtonDir]; congr 1
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (h2.hessian_isUnit θ)), Matrix.mul_one]
    rw [hfac]
    have hlip := h2.mult_lipschitz θ (xT t) (by rw [norm_sub_rev]; exact hxT_ball t ht)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hlip hw (norm_nonneg _) (by norm_num)).trans (by linarith))
  have hxT_zero : xT 0 = θ := gradient_injective h1 <| by
    rw [hxT_grad 0 (left_mem_Icc.mpr hT₀_mem_Icc.1), zero_smul, sub_zero]
  have hxT_dist_T₀ : ‖xT T₀ - θ‖ ≤ R * T₀ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hxT_deriv hderiv_norm
      (convex_Icc 0 T₀) (left_mem_Icc.mpr hT₀_mem_Icc.1) (right_mem_Icc.mpr hT₀_mem_Icc.1)
    rwa [hxT_zero, sub_zero, Real.norm_of_nonneg hT₀_mem_Icc.1] at hmvt
  have hT₀_eq_one : T₀ = 1 := by
    by_contra hne
    have hT₀_lt_one : T₀ < 1 := lt_of_le_of_ne hT₀_mem_Icc.2 hne
    have hlt_R : ‖xT T₀ - θ‖ < R :=
      hxT_dist_T₀.trans_lt (by simpa using mul_lt_mul_of_pos_left hT₀_lt_one h2.R_pos)
    obtain ⟨φ, _, _, hφ_right, hφ_cont, hφ_self, _⟩ := exists_localInverse_of_gradient h1 h2 (xT T₀)
    let γ : ℝ → Vec d := fun t ↦ gradient L θ - t • w
    have hγ_T₀ : γ T₀ = gradient L (xT T₀) := (hxT_grad T₀ (right_mem_Icc.mpr hT₀_mem_Icc.1)).symm
    have hball_nhds : ∀ᶠ y in 𝓝 (gradient L (xT T₀)), ‖φ y - θ‖ < R := hφ_cont.preimage_mem_nhds
      ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
        (by simpa [hφ_self] using hlt_R))
    have hγ_cont : ContinuousAt γ T₀ :=
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
    obtain ⟨δ, _, hδ_mem⟩ := Metric.mem_nhds_iff.mp
      (hγ_cont.eventually (by rw [hγ_T₀]; exact hφ_right.and hball_nhds))
    let T₁ : ℝ := min 1 (T₀ + δ / 2)
    have hT₀_lt_T₁ : T₀ < T₁ := lt_min hT₀_lt_one (by linarith)
    have hT₁_in_S : T₁ ∈ S :=
      ⟨⟨hT₀_mem_Icc.1.trans hT₀_lt_T₁.le, min_le_left _ _⟩, fun t ht ↦ by
        by_cases ht_le : t ≤ T₀
        · exact hT₀_in_S.2 t ⟨ht.1, ht_le⟩
        · have ht_ball : t ∈ Metric.ball T₀ δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge ht_le))]
            linarith [ht.2.trans (min_le_right _ _)]
          exact ⟨φ (γ t), (hδ_mem ht_ball).2.le, (hδ_mem ht_ball).1⟩⟩
    exact absurd (le_csSup hS_bdd hT₁_in_S) (not_le.mpr hT₀_lt_T₁)
  rw [hT₀_eq_one] at hxT_ball hxT_grad hxT_deriv
  exact ⟨xT, fun t ht ↦ (hxT_deriv t ht).continuousWithinAt, hxT_zero, hxT_ball, hxT_grad,
    hxT_deriv⟩

end MirrorODEAndSegment

/-! ### Loss Approximation, Local PL Inequality, and No-Clipping Bounds -/

section LossApproximationAndPL

private lemma integral_one_sub_quadForm_inv_bounds {d : ℕ} {L : Vec d → ℝ} {θstar : Vec d}
    {μ R : ℝ} (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {x : ℝ → Vec d} (hx_cont : ContinuousOn x (Set.Icc 0 1)) (g : Fin d → ℝ) (c₁ c₂ : ℝ)
    (hc₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, c₁ ≤ g ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ g))
    (hc₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, g ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ g) ≤ c₂) :
    (1 / 2 : ℝ) * c₁ ≤
        ∫ t in (0 : ℝ)..1, (1 - t) * (g ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ g)) ∧
      ∫ t in (0 : ℝ)..1, (1 - t) * (g ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ g)) ≤
        (1 / 2 : ℝ) * c₂ := by
  have hint : IntervalIntegrable
      (fun t ↦ (1 - t) * (g ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ g))) volume 0 1 :=
    (continuousOn_one_sub_quadForm_inv h1 h2 hx_cont g).intervalIntegrable_of_Icc zero_le_one
  refine ⟨?_, ?_⟩
  · have h := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
      (intervalIntegrable_one_sub_mul_const c₁) hint fun t ht ↦
        mul_le_mul_of_nonneg_left (hc₁ t ht) (sub_nonneg.mpr ht.2)
    rwa [integral_one_sub_mul_const] at h
  · have h := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one hint
      (intervalIntegrable_one_sub_mul_const c₂) fun t ht ↦
        mul_le_mul_of_nonneg_left (hc₂ t ht) (sub_nonneg.mpr ht.2)
    rwa [integral_one_sub_mul_const] at h

private lemma mirrorODE_dist_to_min_le {d : ℕ} {L : Vec d → ℝ} {θstar : Vec d} {μ R r : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (hr_pos : 0 < r) (hr_le : r ≤ R) {θ : Vec d} {x : ℝ → Vec d}
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = θ)
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, gradient L (x t) = (1 - t) • gradient L θ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt x (-newtonDir L (x t) (gradient L θ)) (Set.Icc 0 1) t)
    (hcond : L θ - L θstar ≤ μ * r ^ 2 / 4 ∨ ‖gradient L θ‖ ≤ r * μ / 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t - θstar‖ ≤ r := fun t ht ↦ by
  have hsq : r ^ 2 ≤ R ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_pos h2.R_pos]; exact hr_le)
  rcases hcond with hloss | hgnorm
  · have heq := mirrorODE_loss_sub_eq_integral h1 h2 hx_cont hx0 hgrad hderiv ht
    have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..t, (1 - u) * ((gradient L θ).ofLp ⬝ᵥ
        ((Optimization.hessianMat L (x u))⁻¹ *ᵥ (gradient L θ).ofLp)) :=
      intervalIntegral.integral_nonneg ht.1 fun u hu ↦
        mul_nonneg (sub_nonneg.mpr (hu.2.trans ht.2)) <| by
          simpa only [star_trivial] using
            (posDef_hessianMat_of_assumptions h1 h2 (x u)).posSemidef.inv.dotProduct_mulVec_nonneg
              (gradient L θ).ofLp
    have hxt_le : L (x t) - L θstar ≤ μ * r ^ 2 / 4 := by linarith
    have hdist := (small_loss_imply_small_distance h1 h2 (θ := x t) (by nlinarith [h1.mu_pos])).1
    have hdiv : (L (x t) - L θstar) / μ ≤ (r / 2) ^ 2 := by rw [div_le_iff₀ h1.mu_pos]; linarith
    linarith [(Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by linarith))]
  · have hgt_le : ‖gradient L (x t)‖ ≤ r * μ / 2 := by
      rw [hgrad t ht, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (mul_le_mul (by linarith [ht.1]) hgnorm (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    exact (small_gradient_imply_small_loss h1 h2 (θ := x t) (by nlinarith [h1.mu_pos])).1.trans
      (by rw [div_le_iff₀ h1.mu_pos]; linarith)

private lemma loss_approx_of_mirrorODE_on_closedBall {d : ℕ} {L : Vec d → ℝ}
    {θstar : Vec d} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {θ : Vec d} {x : ℝ → Vec d}
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = θ) (hx1 : x 1 = θstar)
    (hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t - θ‖ ≤ R)
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, gradient L (x t) = (1 - t) • gradient L θ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt x (-newtonDir L (x t) (gradient L θ)) (Set.Icc 0 1) t) :
    L θ - L θstar ≤
        (gradient L θ).ofLp ⬝ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ (gradient L θ).ofLp) ∧
      (gradient L θ).ofLp ⬝ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ (gradient L θ).ofLp) ≤
        4 * (L θ - L θstar) := by
  have hint_eq := mirrorODE_loss_sub_eq_integral h1 h2 hx_cont hx0 hgrad hderiv
    (right_mem_Icc.mpr zero_le_one)
  rw [hx1] at hint_eq
  let g : Fin d → ℝ := (gradient L θ).ofLp
  let q₀ : ℝ := g ⬝ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ g)
  have hbnds := integral_one_sub_quadForm_inv_bounds h1 h2 hx_cont g ((1 / 2 : ℝ) * q₀) (2 * q₀)
    (fun t ht ↦ by
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        Matrix.dotProduct_mulVec_le_of_loewner
          (hessianMat_loewner_of_norm_sub_le h1 h2 (hball t ht)).2.1 g)
    (fun t ht ↦ by
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        Matrix.dotProduct_mulVec_le_of_loewner
          (hessianMat_loewner_of_norm_sub_le h1 h2 (hball t ht)).2.2 g)
  rw [← hint_eq] at hbnds; exact ⟨by linarith, by linarith⟩

/-- Small suboptimality or small gradient implies two-sided loss approximation by the Newton
decrement. -/
theorem small_loss_or_gradient_imply_loss_approx {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {θ : EuclideanSpace ℝ (Fin d)}
    (hcond : L θ - L θstar ≤ μ * R ^ 2 / 16 ∨ ‖gradient L θ‖ ≤ R * μ / 4) :
    L θ - L θstar ≤
        (gradient L θ).ofLp ⬝ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ (gradient L θ).ofLp) ∧
      (gradient L θ).ofLp ⬝ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ (gradient L θ).ofLp) ≤
        4 * (L θ - L θstar) := by
  obtain ⟨x, hx_cont, hx0, hx1, hgrad, hderiv⟩ := exists_mirrorODE_solution h1 h2 θ
  have hball_star := mirrorODE_dist_to_min_le h1 h2 (half_pos h2.R_pos) (by linarith [h2.R_pos])
    hx_cont hx0 hgrad hderiv (by rcases hcond with h | h <;> [left; right] <;> linarith)
  have hθ_star : ‖θ - θstar‖ ≤ R / 2 := by
    simpa only [hx0] using hball_star 0 (left_mem_Icc.mpr zero_le_one)
  refine loss_approx_of_mirrorODE_on_closedBall h1 h2 hx_cont hx0 hx1 (fun t ht ↦ ?_) hgrad hderiv
  calc ‖x t - θ‖ = ‖(x t - θstar) - (θ - θstar)‖ := by abel_nf
    _ ≤ ‖x t - θstar‖ + ‖θ - θstar‖ := norm_sub_le _ _
    _ ≤ R / 2 + R / 2 := add_le_add (hball_star t ht) hθ_star
    _ = R := by ring

/-- Local Polyak–Łojasiewicz (PL) inequality under small suboptimality or small gradient norm. -/
theorem small_loss_or_gradient_imply_PL {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {θ : EuclideanSpace ℝ (Fin d)}
    (hcond : L θ - L θstar ≤ μ * R ^ 2 / 4 ∨ ‖gradient L θ‖ ≤ R * μ / 2) :
    L θ - L θstar ≤ μ⁻¹ * ‖gradient L θ‖ ^ 2 := by
  obtain ⟨x, hx_cont, hx0, hx1, hgrad, hderiv⟩ := exists_mirrorODE_solution h1 h2 θ
  have hint_eq := mirrorODE_loss_sub_eq_integral h1 h2 hx_cont hx0 hgrad hderiv
    (right_mem_Icc.mpr zero_le_one)
  rw [hx1] at hint_eq
  have hball_star := mirrorODE_dist_to_min_le h1 h2 h2.R_pos le_rfl hx_cont hx0 hgrad hderiv hcond
  let g : Fin d → ℝ := (gradient L θ).ofLp
  have hup := (integral_one_sub_quadForm_inv_bounds h1 h2 hx_cont g 0 (2 * μ⁻¹ * ‖gradient L θ‖ ^ 2)
    (fun t _ ↦ by simpa only [star_trivial] using
      (posDef_hessianMat_of_assumptions h1 h2 (x t)).posSemidef.inv.dotProduct_mulVec_nonneg g)
    fun t ht ↦ by
      have hscaled := loewner_smul_le_smul (by norm_num : (0 : ℝ) ≤ 2) (hessianMat_inv_at_min_le h1)
      rw [smul_smul] at hscaled
      have hquad := Matrix.dotProduct_mulVec_le_of_loewner
        ((hessianMat_loewner_of_norm_sub_le h1 h2 (hball_star t ht)).2.2.trans hscaled) g
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hquad
      have hgg : g ⬝ᵥ g = ‖gradient L θ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [g, dotProduct, sq]
      rwa [hgg] at hquad).2
  rw [← hint_eq] at hup; linarith

/-- Small suboptimality guarantees a small unclipped Newton step norm. -/
theorem small_loss_imply_no_clipping {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {θ : EuclideanSpace ℝ (Fin d)} (hloss : L θ - L θstar ≤ μ * R ^ 2 / 16) :
    ‖WithLp.toLp 2 ((Optimization.hessianMat L θ)⁻¹ *ᵥ (gradient L θ).ofLp)‖ ≤
      Real.sqrt (8 * (L θ - L θstar) / μ) := by
  have hd := small_loss_imply_small_distance h1 h2 (θ := θ)
    (by have := mul_nonneg h1.mu_pos.le (sq_nonneg R); linarith)
  have hray := rayleigh_half_le_hessianMat h1 h2 (hd.1.trans hd.2) (newtonDir L θ (gradient L θ))
  rw [hessianMat_mulVec_newtonDir h2, dotProduct_comm] at hray
  have happrox := (small_loss_or_gradient_imply_loss_approx h1 h2 (Or.inl hloss)).2
  refine Real.le_sqrt_of_sq_le ?_; rw [le_div_iff₀ h1.mu_pos]
  dsimp [newtonDir] at hray
  change (gradient L θ).ofLp ⬝ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ (gradient L θ).ofLp) ≤
    4 * (L θ - L θstar) at happrox
  linarith

/-- If the unclipped Newton step satisfies `‖H(θ)⁻¹ ∇L(θ)‖ ≤ R / 2`, then the Newton decrement
approximates the suboptimality within a factor of `4`. -/
theorem no_clipping_imply_loss_approximation {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    {θ : EuclideanSpace ℝ (Fin d)}
    (hstep : ‖WithLp.toLp 2 ((Optimization.hessianMat L θ)⁻¹ *ᵥ (gradient L θ).ofLp)‖ ≤ R / 2) :
    L θ - L θstar ≤
        (gradient L θ).ofLp ⬝ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ (gradient L θ).ofLp) ∧
      (gradient L θ).ofLp ⬝ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ (gradient L θ).ofLp) ≤
        4 * (L θ - L θstar) := by
  obtain ⟨x, hx_cont, hx0, hball, hgrad_sub, hderiv⟩ :=
    exists_grad_segment_curve_on_closedBall h1 h2 θ (gradient L θ) hstep
  have hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, gradient L (x t) = (1 - t) • gradient L θ :=
    fun t ht ↦ by rw [hgrad_sub t ht, sub_smul, one_smul]
  have hx1 : x 1 = θstar := (h1.gradient_eq_zero_iff (x 1)).mp <| by
    rw [hgrad 1 (right_mem_Icc.mpr zero_le_one), sub_self, zero_smul]
  exact loss_approx_of_mirrorODE_on_closedBall h1 h2 hx_cont hx0 hx1 hball hgrad hderiv

end LossApproximationAndPL

end Papers.arxiv_2305_14342
