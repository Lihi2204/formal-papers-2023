module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188, https://arxiv.org/abs/2303.16188v7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quasi-Newton Step Contraction and Self-Concordant Hessian Drift Bounds

This module formalizes the one-step quasi-Newton contraction under strong self-concordance and the
matrix Loewner-trace dominance and Hessian drift lemmas of Chengchang Liu, Cheng Chen, and Luo Luo,
*Symmetric Rank-$k$ Methods*, `arXiv:2303.16188`.

## Main declarations

- **Matrix Loewner-trace dominance (`bfgsMeasure` and `srkMeasure`)**:
  - `Papers.arxiv_2303_16188.bfgsMeasure_nonneg`,
    `Papers.arxiv_2303_16188.le_one_add_bfgsMeasure_smul`,
    `Papers.arxiv_2303_16188.bfgsMeasure_le_card_mul_sub_one`,
    `Papers.arxiv_2303_16188.bfgsMeasure_bounds`:
    nonnegativity $\sigma_H(G) \ge 0$, Loewner upper bound $G \preceq (1 + \sigma_H(G)) H$, and
    dimension-scaled bound $\sigma_H(G) \le d(\eta - 1)$ whenever $H \preceq G \preceq \eta H$.
  - `Papers.arxiv_2303_16188.srkMeasure_nonneg`,
    `Papers.arxiv_2303_16188.le_one_add_trace_div_smul`,
    `Papers.arxiv_2303_16188.le_one_add_srkMeasure_smul`,
    `Papers.arxiv_2303_16188.srkMeasure_div_trace_le`:
    Loewner upper bounds $G \preceq (1 + \tau_H(G) / \mu) H$ and
    $G \preceq (1 + \varkappa d \tau_H(G) / \mathrm{tr}(H)) H$, together with the relative trace
    bound $\tau_H(G) / \mathrm{tr}(H) \le \eta - 1$.
- **Hessian drift bounds under strong self-concordance**:
  - `Papers.arxiv_2303_16188.rescaled_hessian_loewner_bounds`,
    `Papers.arxiv_2303_16188.srkMeasure_rescaled_le`,
    `Papers.arxiv_2303_16188.strong_selfConcordant_srk_bounds`:
    for $\tilde{G} = (1 + M r) G$ with $r = \|x - x_+\|_x$, the Loewner sandwich
    $\nabla^2 f(x_+) \preceq \tilde{G} \preceq \eta (1 + M r)^2 \nabla^2 f(x_+)$ and the `SR-k`
    trace drift bound.
  - `Papers.arxiv_2303_16188.bfgsMeasure_rescaled_le`,
    `Papers.arxiv_2303_16188.strong_selfConcordant_bfgs_bounds`:
    the relative trace drift bound
    $\sigma_{\nabla^2 f(x_+)}(\tilde{G}) \le (1 + M r)^2 (\sigma_{\nabla^2 f(x)}(G) + 2 d M r)$.
- **Quasi-Newton step contraction**:
  - `Papers.arxiv_2303_16188.quasiNewton_step_localNorm_le`,
    `Papers.arxiv_2303_16188.quasiNewton_step_newtonDecrement_le`,
    `Papers.arxiv_2303_16188.quasiNewton_step_bounds`,
    `Papers.arxiv_2303_16188.quasiNewton_step_newtonDecrement_le_of_one_add`:
    one-step local step norm bound $\|x_+ - x\|_x \le \lambda(x)$ and Newton decrement contraction
    for $x_+ = x - G^{-1} \nabla f(x)$ under strong self-concordance.

## Source correspondence

- Section 4 (`main.tex`, lines 694–711):
  - Lemma 4.1:
    `Papers.arxiv_2303_16188.quasiNewton_step_localNorm_le`,
    `Papers.arxiv_2303_16188.quasiNewton_step_newtonDecrement_le`,
    `Papers.arxiv_2303_16188.quasiNewton_step_bounds`,
    `Papers.arxiv_2303_16188.quasiNewton_step_newtonDecrement_le_of_one_add`.
- Appendix C (`proof.tex`, lines 4–16):
  - Lemma C.1:
    `Papers.arxiv_2303_16188.rescaled_hessian_loewner_bounds`,
    `Papers.arxiv_2303_16188.srkMeasure_rescaled_le`,
    `Papers.arxiv_2303_16188.strong_selfConcordant_srk_bounds`.
- Appendix D (`proof.tex`, lines 69–92):
  - Lemma D.1:
    `Papers.arxiv_2303_16188.le_one_add_trace_div_smul`,
    `Papers.arxiv_2303_16188.le_one_add_srkMeasure_smul`,
    `Papers.arxiv_2303_16188.srkMeasure_div_trace_le`.
- Appendix E (`main.tex`, lines 1579–1609):
  - Lemma E.2:
    `Papers.arxiv_2303_16188.bfgsMeasure_rescaled_le`,
    `Papers.arxiv_2303_16188.strong_selfConcordant_bfgs_bounds`.
  - Lemma E.3:
    `Papers.arxiv_2303_16188.bfgsMeasure_nonneg`,
    `Papers.arxiv_2303_16188.le_one_add_bfgsMeasure_smul`,
    `Papers.arxiv_2303_16188.bfgsMeasure_le_card_mul_sub_one`,
    `Papers.arxiv_2303_16188.bfgsMeasure_bounds`.
-/

public section

noncomputable section

open Matrix InnerProductSpace Filter Topology
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_16188

/-! ### 1. Private Matrix Order and Functional Calculus Helpers -/

private lemma isUnit_det_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    IsUnit A.det :=
  isUnit_iff_ne_zero.mpr hA.det_pos.ne'

private lemma posSemidef_diag_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (i : Fin d) : 0 ≤ A i i := by
  have h := hA.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa [mulVec, dotProduct, Pi.single_apply] using h

private lemma trace_nonneg_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.trace :=
  Finset.sum_nonneg fun i _ ↦ posSemidef_diag_nonneg hA i

private lemma trace_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A ≤ B) :
    A.trace ≤ B.trace := by
  have h := trace_nonneg_of_posSemidef (Matrix.le_iff.mp hAB)
  rw [Matrix.trace_sub] at h
  linarith

private lemma trace_pos_of_posDef {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : 0 < A.trace := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hi₀_ne : (Pi.single i₀ (1 : ℝ) : Fin d → ℝ) ≠ 0 := by
    intro h0
    have h1 : (Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i₀ = 0 := congrFun h0 i₀
    simp at h1
  have hi₀_pos : 0 < A i₀ i₀ := by
    have h := hA.dotProduct_mulVec_pos hi₀_ne
    simpa [mulVec, dotProduct, Pi.single_apply] using h
  exact Finset.sum_pos' (fun i _ ↦ posSemidef_diag_nonneg hA.posSemidef i)
    ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩

private lemma posDef_of_smul_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) (hle : c • A ≤ B) : B.PosDef := by
  simpa only [add_sub_cancel] using (hA.smul hc).add_posSemidef (Matrix.le_iff.mp hle)

private lemma posDef_of_le_smul {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) (hle : A ≤ c • B) : B.PosDef := by
  have h : c⁻¹ • A ≤ c⁻¹ • (c • B) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hle).smul (inv_nonneg.mpr hc.le)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  exact posDef_of_smul_le (inv_pos.mpr hc) hA h

private lemma posSemidef_conj_of_isSymm {d : ℕ} {A S : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hS : S.IsSymm) : (S * A * S).PosSemidef := by
  have hherm : (S * A * S).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    change (S * A * S)ᵀ = S * A * S
    rw [transpose_mul, transpose_mul, hS.eq, hA.isHermitian.isSymm.eq, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  simp only [star_trivial]
  have hquad : v ⬝ᵥ ((S * A * S) *ᵥ v) = (S *ᵥ v) ⬝ᵥ (A *ᵥ (S *ᵥ v)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hS.eq]
  rw [hquad]
  simpa using hA.dotProduct_mulVec_nonneg (S *ᵥ v)

private lemma conj_le_conj_of_isSymm {d : ℕ} {A B S : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A ≤ B) (hS : S.IsSymm) : S * A * S ≤ S * B * S := by
  rw [Matrix.le_iff]
  have hsub : S * B * S - S * A * S = S * (B - A) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact posSemidef_conj_of_isSymm (Matrix.le_iff.mp hAB) hS

private lemma le_trace_smul_one_of_posSemidef {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosSemidef) : R ≤ R.trace • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let Q : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt R
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)
  have hQ_symm : Qᵀ = Q := hQ_psd.isHermitian.isSymm.eq
  have hQQ : Q * Q = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  have htr : R.trace = ∑ i : Fin d, ∑ j : Fin d, Q i j ^ 2 := by
    rw [← hQQ, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : Q j i = Q i j := by
      have h := congrFun (congrFun hQ_symm i) j
      simpa [transpose_apply] using h
    rw [hji, sq]
  rw [Matrix.le_iff]
  have hherm : (R.trace • (1 : Matrix (Fin d) (Fin d) ℝ) - R).IsHermitian :=
    (by simp [Matrix.IsHermitian] :
      (R.trace • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian).sub hR.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]
  have hquad : v ⬝ᵥ (R *ᵥ v) = ∑ i : Fin d, (∑ j : Fin d, Q i j * v j) ^ 2 := by
    rw [← hQQ, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hQ_symm]
    simp only [dotProduct, mulVec, sq]
  have hvv : v ⬝ᵥ v = ∑ j : Fin d, v j ^ 2 := by simp only [dotProduct, sq]
  have hcs : ∑ i : Fin d, (∑ j : Fin d, Q i j * v j) ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin d, Q i j ^ 2) * (∑ j : Fin d, v j ^ 2) := by
    calc ∑ i : Fin d, (∑ j : Fin d, Q i j * v j) ^ 2
        ≤ ∑ i : Fin d, (∑ j : Fin d, Q i j ^ 2) * (∑ j : Fin d, v j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Q i j) v
      _ = (∑ i : Fin d, ∑ j : Fin d, Q i j ^ 2) * (∑ j : Fin d, v j ^ 2) := by
          rw [← Finset.sum_mul]
  rw [hquad, htr, hvv]
  linarith

/-- Properties of `S = CFC.sqrt H * H⁻¹` acting as the symmetric inverse square root of a
positive-definite matrix `H`. -/
private lemma cfc_sqrt_mul_inv_props {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    let Q := CFC.sqrt H
    let S := Q * H⁻¹
    Q.IsSymm ∧ S.IsSymm ∧ Q * Q = H ∧ S * S = H⁻¹ ∧ S * Q = 1 ∧ Q * S = 1 ∧
      S * H * S = 1 ∧ S * (H * H) * S = H := by
  intro Q S
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hQ_symm : Q.IsSymm := hQ_psd.isHermitian.isSymm
  have hQQ : Q * Q = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hH_unit : IsUnit H.det := isUnit_det_of_posDef hH
  have hHH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_unit
  have hH_invH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_unit
  have hHinv_symm : H⁻¹.IsSymm := hH.inv.isHermitian.isSymm
  have hQH_comm : Q * H = H * Q := by rw [← hQQ, Matrix.mul_assoc]
  have hHinvQ_comm : H⁻¹ * Q = Q * H⁻¹ := by
    calc H⁻¹ * Q
        = H⁻¹ * Q * (H * H⁻¹) := by rw [hHH_inv, Matrix.mul_one]
      _ = H⁻¹ * (Q * H) * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (H⁻¹ * H) * Q * H⁻¹ := by rw [hQH_comm]; simp only [Matrix.mul_assoc]
      _ = Q * H⁻¹ := by rw [hH_invH, Matrix.one_mul]
  have hS_symm : S.IsSymm := by
    change (Q * H⁻¹)ᵀ = Q * H⁻¹
    rw [transpose_mul, hHinv_symm.eq, hQ_symm.eq, hHinvQ_comm]
  have hSQ : S * Q = 1 := by
    change (Q * H⁻¹) * Q = 1
    rw [← hHinvQ_comm, Matrix.mul_assoc, hQQ, hH_invH]
  have hQS : Q * S = 1 := by
    change Q * (Q * H⁻¹) = 1
    rw [← Matrix.mul_assoc, hQQ, hHH_inv]
  have hSS : S * S = H⁻¹ := by
    calc (Q * H⁻¹) * (Q * H⁻¹)
        = (H⁻¹ * Q) * (Q * H⁻¹) := by rw [hHinvQ_comm]
      _ = H⁻¹ * (Q * Q) * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ := by rw [hQQ, hH_invH, Matrix.one_mul]
  have hSHS : S * H * S = 1 := by
    rw [← hQQ]
    calc S * (Q * Q) * S = (S * Q) * (Q * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSQ, hQS, Matrix.mul_one]
  have hSHHS : S * (H * H) * S = H := by
    calc S * (H * H) * S
        = (S * H) * (H * S) := by simp only [Matrix.mul_assoc]
      _ = Q * Q := by
          have hSH : S * H = Q := by
            calc S * H = S * (Q * Q) := by rw [← hQQ]
              _ = (S * Q) * Q := by rw [← Matrix.mul_assoc]
              _ = Q := by rw [hSQ, Matrix.one_mul]
          have hHS : H * S = Q := by
            calc H * S = (Q * Q) * S := by rw [← hQQ]
              _ = Q * (Q * S) := by rw [Matrix.mul_assoc]
              _ = Q := by rw [hQS, Matrix.mul_one]
          rw [hSH, hHS]
      _ = H := hQQ
  exact ⟨hQ_symm, hS_symm, hQQ, hSS, hSQ, hQS, hSHS, hSHHS⟩

private lemma inv_le_inv_of_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  have hAinv_pd : A⁻¹.PosDef := hA.inv
  have hA_unit : IsUnit A.det := isUnit_det_of_posDef hA
  have hAinv_pinv : A⁻¹.hermitianPseudoInverse = A := by
    rw [Matrix.hermitianPseudoInverse_of_posDef hAinv_pd, Matrix.nonsing_inv_nonsing_inv A hA_unit]
  have hB_pinv : B.hermitianPseudoInverse = B⁻¹ := Matrix.hermitianPseudoInverse_of_posDef hB
  have hblock : (Matrix.fromBlocks B I Iᵀ A⁻¹).PosSemidef := by
    rw [Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂]
    refine ⟨hAinv_pd.posSemidef, ?_, ?_⟩
    · rw [hAinv_pinv, Matrix.nonsing_inv_mul A hA_unit, sub_self, Matrix.mul_zero]
    · simp only [I, hAinv_pinv, transpose_one, Matrix.one_mul, Matrix.mul_one]
      exact Matrix.le_iff.mp hAB
  have h11 := (Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁.mp hblock).2.2
  simp only [I, hB_pinv, transpose_one, Matrix.one_mul, Matrix.mul_one] at h11
  exact Matrix.le_iff.mpr h11

private lemma inv_smul_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hmul : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv A (isUnit_det_of_posDef hA)]
  have hleft := congrArg (· * (c⁻¹ • A⁻¹))
    (Matrix.nonsing_inv_mul (c • A) (isUnit_det_of_posDef (hA.smul hc)))
  simpa only [Matrix.mul_assoc, hmul, Matrix.mul_one, Matrix.one_mul] using hleft

private lemma inv_le_smul_inv_of_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) (hB : B.PosDef) (h : A ≤ c • B) :
    B⁻¹ ≤ c • A⁻¹ := by
  have hinv := inv_le_inv_of_posDef hA (hB.smul hc) h
  rw [inv_smul_of_posDef hc hB] at hinv
  have h2 : c • (c⁻¹ • B⁻¹) ≤ c • A⁻¹ := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hinv).smul hc.le
  rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at h2

private lemma trace_mul_le_of_posSemidef {d : ℕ} {X Y G : Matrix (Fin d) (Fin d) ℝ}
    (hXY : X ≤ Y) (hG : G.PosSemidef) : (X * G).trace ≤ (Y * G).trace := by
  let Q := CFC.sqrt G
  have hQ_symm : Q.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.isSymm
  have hQQ : Q * Q = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hle := trace_mono (conj_le_conj_of_isSymm hXY hQ_symm)
  have htrX : (Q * X * Q).trace = (X * G).trace := by
    rw [Matrix.trace_mul_comm (Q * X) Q, ← Matrix.mul_assoc, hQQ, Matrix.trace_mul_comm G X]
  have htrY : (Q * Y * Q).trace = (Y * G).trace := by
    rw [Matrix.trace_mul_comm (Q * Y) Q, ← Matrix.mul_assoc, hQQ, Matrix.trace_mul_comm G Y]
  linarith

/-! ### 2. Matrix Loewner-Trace Dominance (`bfgsMeasure` and `srkMeasure`) -/

/-- Nonnegativity of `bfgsMeasure H G = tr(H⁻¹ * (G - H))` whenever `H` is positive definite and
`H ≤ G`. -/
theorem bfgsMeasure_nonneg {d : ℕ} {H G : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (hHG : H ≤ G) : 0 ≤ bfgsMeasure H G := by
  obtain ⟨_, hS_symm, _, hSS, _, _, _, _⟩ := cfc_sqrt_mul_inv_props hH
  let S := CFC.sqrt H * H⁻¹
  have hpsd : (S * (G - H) * S).PosSemidef :=
    posSemidef_conj_of_isSymm (Matrix.le_iff.mp hHG) hS_symm
  have htr : (S * (G - H) * S).trace = bfgsMeasure H G := by
    rw [bfgsMeasure_def, Matrix.trace_mul_comm (S * (G - H)) S, ← Matrix.mul_assoc, hSS]
  rw [← htr]
  exact trace_nonneg_of_posSemidef hpsd

/-- Loewner upper bound `G ≤ (1 + bfgsMeasure H G) • H` for positive-definite `H` with `H ≤ G`. -/
theorem le_one_add_bfgsMeasure_smul {d : ℕ} {H G : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (hHG : H ≤ G) :
    G ≤ (1 + bfgsMeasure H G) • H := by
  obtain ⟨hQ_symm, hS_symm, hQQ, hSS, hSQ, hQS, _, _⟩ := cfc_sqrt_mul_inv_props hH
  let Q := CFC.sqrt H
  let S := Q * H⁻¹
  let R := S * (G - H) * S
  have hR_psd : R.PosSemidef := posSemidef_conj_of_isSymm (Matrix.le_iff.mp hHG) hS_symm
  have hR_tr : R.trace = bfgsMeasure H G := by
    dsimp only [R]
    rw [bfgsMeasure_def, Matrix.trace_mul_comm (S * (G - H)) S, ← Matrix.mul_assoc, hSS]
  have hR_le : R ≤ bfgsMeasure H G • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← hR_tr]
    exact le_trace_smul_one_of_posSemidef hR_psd
  have hconj := conj_le_conj_of_isSymm hR_le hQ_symm
  have hLHS : Q * R * Q = G - H := by
    dsimp only [R]
    calc Q * (S * (G - H) * S) * Q
        = (Q * S) * (G - H) * (S * Q) := by simp only [Matrix.mul_assoc]
      _ = G - H := by rw [hQS, hSQ, Matrix.one_mul, Matrix.mul_one]
  have hRHS : Q * (bfgsMeasure H G • (1 : Matrix (Fin d) (Fin d) ℝ)) * Q =
      bfgsMeasure H G • H := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]
  rw [hLHS, hRHS] at hconj
  rw [Matrix.le_iff] at hconj ⊢
  have heq : (1 + bfgsMeasure H G) • H - G = bfgsMeasure H G • H - (G - H) := by
    rw [add_smul, one_smul]
    abel
  rw [heq]
  exact hconj

/-- Upper bound `bfgsMeasure H G ≤ d * (η - 1)` whenever `H` is positive definite and
`G ≤ η • H`. -/
theorem bfgsMeasure_le_card_mul_sub_one {d : ℕ} {H G : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hH : H.PosDef) (hGη : G ≤ η • H) :
    bfgsMeasure H G ≤ (d : ℝ) * (η - 1) := by
  obtain ⟨_, hS_symm, _, hSS, _, _, hSHS, _⟩ := cfc_sqrt_mul_inv_props hH
  let S := CFC.sqrt H * H⁻¹
  have hsub : G - H ≤ (η - 1) • H := by
    rw [Matrix.le_iff]
    have heq : (η - 1) • H - (G - H) = η • H - G := by
      rw [sub_smul, one_smul]
      abel
    rw [heq]
    exact Matrix.le_iff.mp hGη
  have hconj := trace_mono (conj_le_conj_of_isSymm hsub hS_symm)
  have hLHS : (S * (G - H) * S).trace = bfgsMeasure H G := by
    rw [bfgsMeasure_def, Matrix.trace_mul_comm (S * (G - H)) S, ← Matrix.mul_assoc, hSS]
  have hRHS : (S * ((η - 1) • H) * S).trace = (d : ℝ) * (η - 1) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hSHS, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  linarith

/-- Combined Loewner-trace sandwich for `bfgsMeasure`: if `H` is positive definite and
`H ≤ G ≤ η • H`, then `G ≤ (1 + bfgsMeasure H G) • H` and `bfgsMeasure H G ≤ d * (η - 1)`. -/
theorem bfgsMeasure_bounds {d : ℕ} {H G : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hH : H.PosDef) (hHG : H ≤ G) (hGη : G ≤ η • H) :
    G ≤ (1 + bfgsMeasure H G) • H ∧ bfgsMeasure H G ≤ (d : ℝ) * (η - 1) :=
  ⟨le_one_add_bfgsMeasure_smul hH hHG, bfgsMeasure_le_card_mul_sub_one hH hGη⟩

/-- Nonnegativity of `srkMeasure H G = tr(G - H)` whenever `H ≤ G`. -/
theorem srkMeasure_nonneg {d : ℕ} {H G : Matrix (Fin d) (Fin d) ℝ} (hHG : H ≤ G) :
    0 ≤ srkMeasure H G := by
  rw [srkMeasure_def]
  exact trace_nonneg_of_posSemidef (Matrix.le_iff.mp hHG)

/-- Loewner upper bound `G ≤ (1 + srkMeasure H G / μ) • H` whenever `0 < μ`, `μ • 1 ≤ H`, and
`H ≤ G`. -/
theorem le_one_add_trace_div_smul {d : ℕ} {H G : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hμH : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H) (hHG : H ≤ G) :
    G ≤ (1 + srkMeasure H G / μ) • H := by
  have htr_le : G - H ≤ (srkMeasure H G) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [srkMeasure_def]
    exact le_trace_smul_one_of_posSemidef (Matrix.le_iff.mp hHG)
  have hdiv_nn : 0 ≤ srkMeasure H G / μ := div_nonneg (srkMeasure_nonneg hHG) hμ.le
  have hsmul_H : (srkMeasure H G) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      (srkMeasure H G / μ) • H := by
    have heq : (srkMeasure H G) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        (srkMeasure H G / μ) • (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [smul_smul, div_mul_cancel₀ _ hμ.ne']
    rw [heq, Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hμH).smul hdiv_nn
  have hGH : G - H ≤ (srkMeasure H G / μ) • H := htr_le.trans hsmul_H
  rw [Matrix.le_iff] at hGH ⊢
  have heq : (1 + srkMeasure H G / μ) • H - G = (srkMeasure H G / μ) • H - (G - H) := by
    rw [add_smul, one_smul]
    abel
  rw [heq]
  exact hGH

/-- Condition-number Loewner upper bound
`G ≤ (1 + condNumber L μ * d * srkMeasure H G / H.trace) • H` whenever `0 < μ`,
`μ • 1 ≤ H ≤ L • 1`, and `H ≤ G`. -/
theorem le_one_add_srkMeasure_smul {d : ℕ} {H G : Matrix (Fin d) (Fin d) ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hμH : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H)
    (hHL : H ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hHG : H ≤ G) :
    G ≤ (1 + condNumber L μ * (d : ℝ) * srkMeasure H G / H.trace) • H := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact le_of_eq (Subsingleton.elim _ _)
  have hH_pd : H.PosDef := posDef_of_smul_le hμ Matrix.PosDef.one hμH
  have htr_pos : 0 < H.trace := trace_pos_of_posDef hd_pos hH_pd
  have htr_le_L : H.trace ≤ (d : ℝ) * L := by
    have h := trace_mono hHL
    simpa [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, mul_comm] using h
  have hcoeff : srkMeasure H G / μ ≤
      condNumber L μ * (d : ℝ) * srkMeasure H G / H.trace := by
    rw [condNumber_def, div_le_div_iff₀ hμ htr_pos]
    have htau_nn : 0 ≤ srkMeasure H G := srkMeasure_nonneg hHG
    have h1 : srkMeasure H G * H.trace ≤ srkMeasure H G * ((d : ℝ) * L) :=
      mul_le_mul_of_nonneg_left htr_le_L htau_nn
    have h2 : (L / μ * (d : ℝ) * srkMeasure H G) * μ = srkMeasure H G * ((d : ℝ) * L) := by
      field_simp [hμ.ne']
    linarith
  refine (le_one_add_trace_div_smul hμ hμH hHG).trans ?_
  rw [Matrix.le_iff, ← sub_smul]
  exact hH_pd.posSemidef.smul (by linarith)

/-- Relative trace bound `srkMeasure H G / H.trace ≤ η - 1` whenever `H` is positive definite,
`1 ≤ η`, and `G ≤ η • H`. -/
theorem srkMeasure_div_trace_le {d : ℕ} {H G : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hH : H.PosDef) (hη : 1 ≤ η) (hGη : G ≤ η • H) :
    srkMeasure H G / H.trace ≤ η - 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have htr0 : H.trace = 0 := by simp [Matrix.trace]
    rw [htr0, div_zero]
    linarith
  have htr_pos : 0 < H.trace := trace_pos_of_posDef hd_pos hH
  rw [srkMeasure_def, div_le_iff₀ htr_pos]
  have htr_le := trace_mono hGη
  rw [Matrix.trace_smul, smul_eq_mul] at htr_le
  rw [Matrix.trace_sub]
  linarith

/-! ### 3. Hessian Drift Bounds under Strong Self-Concordance -/

private lemma hessian_le_one_add_smul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hSC : IsStronglySelfConcordant f M) (u v z : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix f v ≤ (1 + M * localNorm f z (v - u)) • hessianMatrix f u := by
  have hsub := hSC.hessian_sub_le u v u z
  rw [Matrix.le_iff] at hsub ⊢
  have heq : (1 + M * localNorm f z (v - u)) • hessianMatrix f u - hessianMatrix f v =
      (M * localNorm f z (v - u)) • hessianMatrix f u -
        (hessianMatrix f v - hessianMatrix f u) := by
    rw [add_smul, one_smul]; abel
  rwa [heq]

/-- Loewner sandwich for the rescaled matrix `(1 + M * r) • G` at `x_plus`, where
`r = localNorm f x (x - x_plus)`. -/
theorem rescaled_hessian_loewner_bounds {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M η : ℝ} {x x_plus : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hSC : IsStronglySelfConcordant f M) (hη : 0 ≤ η)
    (hHG : hessianMatrix f x ≤ G) (hGη : G ≤ η • hessianMatrix f x) :
    let r := localNorm f x (x - x_plus)
    let G_tilde := (1 + M * r) • G
    hessianMatrix f x_plus ≤ G_tilde ∧
      G_tilde ≤ (η * (1 + M * r) ^ 2) • hessianMatrix f x_plus := by
  intro r G_tilde
  have hMr_nn : 0 ≤ M * r := mul_nonneg hSC.nonneg (localNorm_nonneg f x _)
  have h1Mr_nn : 0 ≤ 1 + M * r := by linarith
  have hH_plus_le : hessianMatrix f x_plus ≤ (1 + M * r) • hessianMatrix f x := by
    simpa only [localNorm_sub_comm f x x_plus x] using hessian_le_one_add_smul hSC x x_plus x
  have hH_le_plus : hessianMatrix f x ≤ (1 + M * r) • hessianMatrix f x_plus :=
    hessian_le_one_add_smul hSC x_plus x x
  constructor
  · refine hH_plus_le.trans ?_
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hHG).smul h1Mr_nn
  · have h1 : G_tilde ≤ (1 + M * r) • (η • hessianMatrix f x) := by
      dsimp only [G_tilde]
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hGη).smul h1Mr_nn
    have h2 : (1 + M * r) • (η • hessianMatrix f x) ≤
        (η * (1 + M * r) ^ 2) • hessianMatrix f x_plus := by
      have heq1 : (1 + M * r) • (η • hessianMatrix f x) =
          ((1 + M * r) * η) • hessianMatrix f x := smul_smul _ _ _
      have heq2 : (η * (1 + M * r) ^ 2) • hessianMatrix f x_plus =
          ((1 + M * r) * η) • ((1 + M * r) • hessianMatrix f x_plus) := by
        rw [smul_smul]; congr 1; ring
      rw [heq1, heq2, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hH_le_plus).smul (mul_nonneg h1Mr_nn hη)
    exact h1.trans h2

/-- Drift bound on `srkMeasure` for the rescaled matrix `(1 + M * r) • G` under strong
self-concordance and `μ`-strong convexity. -/
theorem srkMeasure_rescaled_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x x_plus : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hHG : hessianMatrix f x ≤ G) :
    let r := localNorm f x (x - x_plus)
    srkMeasure (hessianMatrix f x_plus) ((1 + M * r) • G) ≤
      (1 + M * r) ^ 2 *
        (srkMeasure (hessianMatrix f x) G / (hessianMatrix f x).trace + 2 * M * r) *
          (hessianMatrix f x_plus).trace := by
  intro r
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [srkMeasure_def, Matrix.trace]
  let H := hessianMatrix f x
  let H_plus := hessianMatrix f x_plus
  have hH_tr_pos : 0 < H.trace := trace_pos_of_posDef hd_pos (posDef_hessianMatrix hf hμ (h2f x))
  have hHp_tr_pos : 0 < H_plus.trace :=
    trace_pos_of_posDef hd_pos (posDef_hessianMatrix hf hμ (h2f x_plus))
  have hMr_nn : 0 ≤ M * r := mul_nonneg hSC.nonneg (localNorm_nonneg f x _)
  have htr_H_le : H.trace ≤ (1 + M * r) * H_plus.trace := by
    have h := trace_mono (hessian_le_one_add_smul hSC x_plus x x)
    rwa [Matrix.trace_smul, smul_eq_mul] at h
  let g := srkMeasure H G / H.trace
  have hg_nn : 0 ≤ g := div_nonneg (srkMeasure_nonneg hHG) hH_tr_pos.le
  have hG_tr_eq : G.trace = (g + 1) * H.trace := by
    dsimp only [g]
    rw [srkMeasure_def, Matrix.trace_sub]
    field_simp [hH_tr_pos.ne']
    ring
  have hG_tr_le : G.trace ≤ (g + 1) * ((1 + M * r) * H_plus.trace) := by
    rw [hG_tr_eq]
    exact mul_le_mul_of_nonneg_left htr_H_le (by linarith)
  have hLHS : srkMeasure H_plus ((1 + M * r) • G) =
      (1 + M * r) * G.trace - H_plus.trace := by
    rw [srkMeasure_def, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [hLHS]
  have hstep1 : (1 + M * r) * G.trace - H_plus.trace ≤
      ((1 + M * r) ^ 2 * g + (2 * M * r + (M * r) ^ 2)) * H_plus.trace := by
    have hmul := mul_le_mul_of_nonneg_left hG_tr_le (by linarith : 0 ≤ 1 + M * r)
    linarith
  have hstep2 : ((1 + M * r) ^ 2 * g + (2 * M * r + (M * r) ^ 2)) * H_plus.trace ≤
      (1 + M * r) ^ 2 * (g + 2 * M * r) * H_plus.trace := by
    refine mul_le_mul_of_nonneg_right ?_ hHp_tr_pos.le
    nlinarith [sq_nonneg (M * r), mul_nonneg (sq_nonneg (M * r)) hMr_nn]
  exact hstep1.trans hstep2

/-- Combined Hessian Loewner sandwich and `srkMeasure` drift bound for the rescaled matrix
`(1 + M * r) • G` under strong self-concordance. -/
theorem strong_selfConcordant_srk_bounds {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ M η : ℝ} {x x_plus : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη : 1 ≤ η) (hHG : hessianMatrix f x ≤ G) (hGη : G ≤ η • hessianMatrix f x) :
    let r := localNorm f x (x - x_plus)
    let G_tilde := (1 + M * r) • G
    (hessianMatrix f x_plus ≤ G_tilde ∧
      G_tilde ≤ (η * (1 + M * r) ^ 2) • hessianMatrix f x_plus) ∧
      srkMeasure (hessianMatrix f x_plus) G_tilde ≤
        (1 + M * r) ^ 2 *
          (srkMeasure (hessianMatrix f x) G / (hessianMatrix f x).trace + 2 * M * r) *
            (hessianMatrix f x_plus).trace :=
  ⟨rescaled_hessian_loewner_bounds hSC (by linarith) hHG hGη,
    srkMeasure_rescaled_le hf h2f hμ hSC hHG⟩

/-- Drift bound on `bfgsMeasure` for the rescaled matrix `(1 + M * r) • G` under strong
self-concordance and `μ`-strong convexity. -/
theorem bfgsMeasure_rescaled_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x x_plus : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hHG : hessianMatrix f x ≤ G) :
    let r := localNorm f x (x - x_plus)
    bfgsMeasure (hessianMatrix f x_plus) ((1 + M * r) • G) ≤
      (1 + M * r) ^ 2 * (bfgsMeasure (hessianMatrix f x) G + 2 * (d : ℝ) * M * r) := by
  intro r
  let H := hessianMatrix f x
  let H_plus := hessianMatrix f x_plus
  have hH_pd : H.PosDef := posDef_hessianMatrix hf hμ (h2f x)
  have hHp_pd : H_plus.PosDef := posDef_hessianMatrix hf hμ (h2f x_plus)
  have hG_psd : G.PosSemidef := (posDef_of_smul_le one_pos hH_pd (by simpa using hHG)).posSemidef
  have hMr_nn : 0 ≤ M * r := mul_nonneg hSC.nonneg (localNorm_nonneg f x _)
  have h1Mr_pos : 0 < 1 + M * r := by linarith
  have hinv_le : H_plus⁻¹ ≤ (1 + M * r) • H⁻¹ :=
    inv_le_smul_inv_of_posDef h1Mr_pos hH_pd hHp_pd (hessian_le_one_add_smul hSC x_plus x x)
  have htr_le : (H_plus⁻¹ * G).trace ≤ (1 + M * r) * (H⁻¹ * G).trace := by
    have h := trace_mul_le_of_posSemidef hinv_le hG_psd
    rwa [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h
  have hHG_tr : (H⁻¹ * G).trace = bfgsMeasure H G + (d : ℝ) := by
    rw [bfgsMeasure_def, Matrix.mul_sub, Matrix.nonsing_inv_mul H (isUnit_det_of_posDef hH_pd),
      Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    ring
  have hLHS : bfgsMeasure H_plus ((1 + M * r) • G) =
      (1 + M * r) * (H_plus⁻¹ * G).trace - (d : ℝ) := by
    rw [bfgsMeasure_def, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.nonsing_inv_mul H_plus (isUnit_det_of_posDef hHp_pd), Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [hLHS]
  have hstep1 : (1 + M * r) * (H_plus⁻¹ * G).trace - (d : ℝ) ≤
      (1 + M * r) ^ 2 * bfgsMeasure H G + (d : ℝ) * (2 * M * r + (M * r) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left htr_le h1Mr_pos.le
    rw [hHG_tr] at hmul
    linarith
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hstep2 : (1 + M * r) ^ 2 * bfgsMeasure H G + (d : ℝ) * (2 * M * r + (M * r) ^ 2) ≤
      (1 + M * r) ^ 2 * (bfgsMeasure H G + 2 * (d : ℝ) * M * r) := by
    nlinarith [sq_nonneg (M * r), mul_nonneg (sq_nonneg (M * r)) hMr_nn,
      mul_nonneg hd_nn (sq_nonneg (M * r)),
      mul_nonneg hd_nn (mul_nonneg (sq_nonneg (M * r)) hMr_nn)]
  exact hstep1.trans hstep2

/-- Combined Hessian Loewner sandwich and `bfgsMeasure` drift bound for `(1 + M * r) • G` under
strong self-concordance. -/
theorem strong_selfConcordant_bfgs_bounds {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ M η : ℝ} {x x_plus : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη : 1 ≤ η) (hHG : hessianMatrix f x ≤ G) (hGη : G ≤ η • hessianMatrix f x) :
    let r := localNorm f x (x - x_plus)
    let G_tilde := (1 + M * r) • G
    (hessianMatrix f x_plus ≤ G_tilde ∧
      G_tilde ≤ (η * (1 + M * r) ^ 2) • hessianMatrix f x_plus) ∧
      bfgsMeasure (hessianMatrix f x_plus) G_tilde ≤
        (1 + M * r) ^ 2 * (bfgsMeasure (hessianMatrix f x) G + 2 * (d : ℝ) * M * r) :=
  ⟨rescaled_hessian_loewner_bounds hSC (by linarith) hHG hGη,
    bfgsMeasure_rescaled_le hf h2f hμ hSC hHG⟩

/-! ### 4. Quasi-Newton Step Contraction under Strong Self-Concordance -/

private lemma abs_two_dotProduct_mulVec_le {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ} {R : ℝ}
    (hD : D.IsSymm) (hlo : -R • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ D)
    (hhi : D ≤ R • (1 : Matrix (Fin d) (Fin d) ℝ)) (u w : Fin d → ℝ) :
    2 * |u ⬝ᵥ (D *ᵥ w)| ≤ R * (u ⬝ᵥ u + w ⬝ᵥ w) := by
  have h1 : 0 ≤ (u + w) ⬝ᵥ ((R • (1 : Matrix (Fin d) (Fin d) ℝ) - D) *ᵥ (u + w)) := by
    simpa using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg (u + w)
  have h2 : 0 ≤ (u - w) ⬝ᵥ ((D - (-R • (1 : Matrix (Fin d) (Fin d) ℝ))) *ᵥ (u - w)) := by
    simpa using (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg (u - w)
  have h3 : 0 ≤ (u - w) ⬝ᵥ ((R • (1 : Matrix (Fin d) (Fin d) ℝ) - D) *ᵥ (u - w)) := by
    simpa using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg (u - w)
  have h4 : 0 ≤ (u + w) ⬝ᵥ ((D - (-R • (1 : Matrix (Fin d) (Fin d) ℝ))) *ᵥ (u + w)) := by
    simpa using (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg (u + w)
  have hsym : w ⬝ᵥ (D *ᵥ u) = u ⬝ᵥ (D *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hD.eq, dotProduct_comm]
  have hvw : w ⬝ᵥ u = u ⬝ᵥ w := dotProduct_comm w u
  simp only [sub_mulVec, add_mulVec, mulVec_add, mulVec_sub, smul_mulVec, neg_smul, one_mulVec,
    dotProduct_sub, dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_smul,
    smul_eq_mul, sub_neg_eq_add, hsym, hvw] at h1 h2 h3 h4
  rcases le_or_gt 0 (u ⬝ᵥ (D *ᵥ w)) with hnn | hneg
  · rw [abs_of_nonneg hnn]
    linarith
  · rw [abs_of_neg hneg]
    linarith

private lemma posSemidef_sub_mul_sub_of_Icc {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hab : a ≤ b) (ha : a • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ X)
    (hb : X ≤ b • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ((b • (1 : Matrix (Fin d) (Fin d) ℝ) - X) *
      (X - a • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef := by
  have hX_herm : X.IsHermitian := by
    have h1 : (X - a • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
      (Matrix.le_iff.mp ha).isHermitian
    have h2 : (a • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by simp [Matrix.IsHermitian]
    simpa using h1.add h2
  have hX_symm : X.IsSymm := hX_herm.isSymm
  let m : ℝ := (a + b) / 2
  let R : ℝ := (b - a) / 2
  have hR_nn : 0 ≤ R := by dsimp [R]; linarith
  let D : Matrix (Fin d) (Fin d) ℝ := X - m • 1
  have hD_symm : D.IsSymm := by
    change (X - m • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = X - m • 1
    simp [hX_symm.eq]
  have hD_lo : -R • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ D := by
    rw [Matrix.le_iff]
    have heq : D - (-R • (1 : Matrix (Fin d) (Fin d) ℝ)) = X - a • 1 := by
      dsimp [D, m, R]; ext i j; simp; ring
    rw [heq]
    exact Matrix.le_iff.mp ha
  have hD_hi : D ≤ R • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff]
    have heq : R • (1 : Matrix (Fin d) (Fin d) ℝ) - D = b • 1 - X := by
      dsimp [D, m, R]; ext i j; simp; ring
    rw [heq]
    exact Matrix.le_iff.mp hb
  have hprod_eq : (b • (1 : Matrix (Fin d) (Fin d) ℝ) - X) *
      (X - a • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (R ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) - D * D := by
    have hbX : b • (1 : Matrix (Fin d) (Fin d) ℝ) - X = R • 1 - D := by
      dsimp [D, m, R]; ext i j; simp; ring
    have hXa : X - a • (1 : Matrix (Fin d) (Fin d) ℝ) = R • 1 + D := by
      dsimp [D, m, R]; ext i j; simp; ring
    have hRR : (R • (1 : Matrix (Fin d) (Fin d) ℝ)) * (R • 1) = (R ^ 2) • 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq]
    rw [hbX, hXa, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hRR]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hprod_eq]
  have hherm : ((R ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) - D * D).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    change ((R ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) - D * D)ᵀ = (R ^ 2) • 1 - D * D
    simp [transpose_mul, hD_symm.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  have hDD : v ⬝ᵥ ((D * D) *ᵥ v) = (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hD_symm.eq]
  rw [hDD]
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · have hbound := abs_two_dotProduct_mulVec_le hD_symm hD_lo hD_hi (D *ᵥ v) v
    rw [← hR0] at hbound ⊢
    have h0 : 0 ≤ |(D *ᵥ v) ⬝ᵥ (D *ᵥ v)| := abs_nonneg _
    have habs : (D *ᵥ v) ⬝ᵥ (D *ᵥ v) ≤ |(D *ᵥ v) ⬝ᵥ (D *ᵥ v)| := le_abs_self _
    linarith
  · have hbound := abs_two_dotProduct_mulVec_le hD_symm hD_lo hD_hi (D *ᵥ v) (R • v)
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hbound
    have hnn : 0 ≤ R * ((D *ᵥ v) ⬝ᵥ (D *ᵥ v)) :=
      mul_nonneg hR_pos.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    rw [abs_of_nonneg hnn] at hbound
    nlinarith

private lemma whitened_quad_form_le {d : ℕ} {U Y : Matrix (Fin d) (Fin d) ℝ} {c η : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hη : 1 ≤ η) (hY_pd : Y.PosDef)
    (hU_lo : (1 / η) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ U)
    (hU_hi : U ≤ (1 : Matrix (Fin d) (Fin d) ℝ))
    (hY_lo : (1 / (1 + c)) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Y)
    (hY_hi : Y ≤ (1 + c) • (1 : Matrix (Fin d) (Fin d) ℝ)) (v : Fin d → ℝ) :
    v ⬝ᵥ ((Y⁻¹ - (2 : ℝ) • U + U * Y * U) *ᵥ v) ≤
      (1 + c) * (1 - 1 / η + c / η) ^ 2 * (v ⬝ᵥ v) := by
  have h1c_pos : 0 < 1 + c := by linarith
  have hη_pos : 0 < η := by linarith
  have hab_Y : 1 / (1 + c) ≤ 1 + c := by
    rw [div_le_iff₀ h1c_pos]
    nlinarith
  have hU_symm : U.IsSymm := by
    have h1 : ((1 : Matrix (Fin d) (Fin d) ℝ) - U)ᵀ = 1 - U :=
      (Matrix.le_iff.mp hU_hi).isHermitian.isSymm.eq
    change Uᵀ = U
    rw [transpose_sub, transpose_one] at h1
    exact sub_right_inj.mp h1
  have hY_symm : Y.IsSymm := hY_pd.isHermitian.isSymm
  let m : ℝ := (1 + c + 1 / (1 + c)) / 2
  let R : ℝ := (1 + c - 1 / (1 + c)) / 2
  let D : Matrix (Fin d) (Fin d) ℝ := Y - m • 1
  have hD_symm : D.IsSymm := by
    change (Y - m • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = Y - m • 1
    simp [hY_symm.eq]
  have hD_lo : -R • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ D := by
    rw [Matrix.le_iff]
    have heq : D - (-R • (1 : Matrix (Fin d) (Fin d) ℝ)) = Y - (1 / (1 + c)) • 1 := by
      dsimp [D, m, R]; ext i j; simp; ring
    rw [heq]
    exact Matrix.le_iff.mp hY_lo
  have hD_hi : D ≤ R • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff]
    have heq : R • (1 : Matrix (Fin d) (Fin d) ℝ) - D = (1 + c) • 1 - Y := by
      dsimp [D, m, R]; ext i j; simp; ring
    rw [heq]
    exact Matrix.le_iff.mp hY_hi
  have hYinv_le : Y⁻¹ ≤ m • (1 : Matrix (Fin d) (Fin d) ℝ) - D := by
    obtain ⟨_, hS_symm, _, hSS, _, _, hSYS, hSYYS⟩ := cfc_sqrt_mul_inv_props hY_pd
    let S := CFC.sqrt Y * Y⁻¹
    have hprod_psd := posSemidef_sub_mul_sub_of_Icc hab_Y hY_lo hY_hi
    have hconj := posSemidef_conj_of_isSymm hprod_psd hS_symm
    have hsimp : S * (((1 + c) • (1 : Matrix (Fin d) (Fin d) ℝ) - Y) *
        (Y - (1 / (1 + c)) • (1 : Matrix (Fin d) (Fin d) ℝ))) * S =
        (m • (1 : Matrix (Fin d) (Fin d) ℝ) - D) - Y⁻¹ := by
      have hexp : ((1 + c) • (1 : Matrix (Fin d) (Fin d) ℝ) - Y) *
          (Y - (1 / (1 + c)) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
          (2 * m) • Y - Y * Y - 1 := by
        dsimp [m]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        ext i j
        simp
        field_simp [h1c_pos.ne']
        ring
      rw [hexp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, hSYS, hSYYS, Matrix.mul_one, hSS]
      dsimp [D]
      ext i j
      simp
      ring
    rw [hsimp] at hconj
    exact Matrix.le_iff.mpr hconj
  have hY_eq : Y = m • (1 : Matrix (Fin d) (Fin d) ℝ) + D := by
    dsimp [D]
    abel
  have hquad_step1 : v ⬝ᵥ ((Y⁻¹ - (2 : ℝ) • U + U * Y * U) *ᵥ v) ≤
      m * (v ⬝ᵥ v + (U *ᵥ v) ⬝ᵥ (U *ᵥ v)) - 2 * (v ⬝ᵥ (U *ᵥ v)) +
        ((U *ᵥ v) ⬝ᵥ (D *ᵥ (U *ᵥ v)) - v ⬝ᵥ (D *ᵥ v)) := by
    have hle := (Matrix.le_iff.mp hYinv_le).dotProduct_mulVec_nonneg v
    have hUYU : v ⬝ᵥ ((U * Y * U) *ᵥ v) =
        m * ((U *ᵥ v) ⬝ᵥ (U *ᵥ v)) + (U *ᵥ v) ⬝ᵥ (D *ᵥ (U *ᵥ v)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hU_symm.eq,
        hY_eq, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hle ⊢
    rw [hUYU]
    linarith
  have hUDU_diff : (U *ᵥ v) ⬝ᵥ (D *ᵥ (U *ᵥ v)) - v ⬝ᵥ (D *ᵥ v) =
      -(((1 - U) *ᵥ v) ⬝ᵥ (D *ᵥ ((1 + U) *ᵥ v))) := by
    have hsym : (U *ᵥ v) ⬝ᵥ (D *ᵥ v) = v ⬝ᵥ (D *ᵥ (U *ᵥ v)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hD_symm.eq, dotProduct_comm]
    simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, sub_dotProduct, dotProduct_add,
      hsym]
    ring
  rw [hUDU_diff] at hquad_step1
  rcases eq_or_lt_of_le hη with rfl | hη_lt
  · have hU1 : U = 1 := le_antisymm hU_hi (by simpa using hU_lo)
    rw [hU1, sub_self, zero_mulVec, zero_dotProduct, neg_zero, add_zero, one_mulVec] at hquad_step1
    rw [hU1]
    have hscalar : m * 2 - 2 ≤ (1 + c) * (1 - 1 / 1 + c / 1) ^ 2 := by
      dsimp [m]
      have hdiff : (1 + c) * (1 - 1 / 1 + c / 1) ^ 2 - ((1 + c + 1 / (1 + c)) / 2 * 2 - 2) =
          c ^ 3 * (2 + c) / (1 + c) := by
        field_simp [h1c_pos.ne']
        ring
      have hnn : 0 ≤ c ^ 3 * (2 + c) / (1 + c) := by positivity
      linarith
    have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hrew : m * (v ⬝ᵥ v + v ⬝ᵥ v) - 2 * (v ⬝ᵥ v) = (m * 2 - 2) * (v ⬝ᵥ v) := by ring
    rw [hrew] at hquad_step1
    exact hquad_step1.trans (mul_le_mul_of_nonneg_right hscalar hvv_nn)
  · let γ : ℝ := (η + 1) / (η - 1)
    have hη1_pos : 0 < η - 1 := sub_pos.mpr hη_lt
    have hγ_pos : 0 < γ := by dsimp [γ]; positivity
    let sγ : ℝ := √γ
    have hsγ_pos : 0 < sγ := Real.sqrt_pos.mpr hγ_pos
    have hsγ_sq : sγ ^ 2 = γ := Real.sq_sqrt hγ_pos.le
    have hD_term : -(((1 - U) *ᵥ v) ⬝ᵥ (D *ᵥ ((1 + U) *ᵥ v))) ≤
        (R / 2) * (γ * (((1 - U) *ᵥ v) ⬝ᵥ ((1 - U) *ᵥ v)) +
          γ⁻¹ * (((1 + U) *ᵥ v) ⬝ᵥ ((1 + U) *ᵥ v))) := by
      have hb := abs_two_dotProduct_mulVec_le hD_symm hD_lo hD_hi
        (sγ • ((1 - U) *ᵥ v)) (sγ⁻¹ • ((1 + U) *ᵥ v))
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hb
      have hcancel : sγ⁻¹ * (sγ * (((1 - U) *ᵥ v) ⬝ᵥ (D *ᵥ ((1 + U) *ᵥ v)))) =
          ((1 - U) *ᵥ v) ⬝ᵥ (D *ᵥ ((1 + U) *ᵥ v)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsγ_pos.ne', one_mul]
      have hsq1 : sγ * (sγ * (((1 - U) *ᵥ v) ⬝ᵥ ((1 - U) *ᵥ v))) =
          γ * (((1 - U) *ᵥ v) ⬝ᵥ ((1 - U) *ᵥ v)) := by
        rw [← mul_assoc, ← sq, hsγ_sq]
      have hsq2 : sγ⁻¹ * (sγ⁻¹ * (((1 + U) *ᵥ v) ⬝ᵥ ((1 + U) *ᵥ v))) =
          γ⁻¹ * (((1 + U) *ᵥ v) ⬝ᵥ ((1 + U) *ᵥ v)) := by
        rw [← mul_assoc, ← sq, inv_pow, hsγ_sq]
      rw [hcancel, hsq1, hsq2] at hb
      have hneg_le : -(((1 - U) *ᵥ v) ⬝ᵥ (D *ᵥ ((1 + U) *ᵥ v))) ≤
          |((1 - U) *ᵥ v) ⬝ᵥ (D *ᵥ ((1 + U) *ᵥ v))| := neg_le_abs _
      linarith
    let q₀ : ℝ := v ⬝ᵥ v
    let q₁ : ℝ := v ⬝ᵥ (U *ᵥ v)
    let q₂ : ℝ := (U *ᵥ v) ⬝ᵥ (U *ᵥ v)
    have hUv_symm : (U *ᵥ v) ⬝ᵥ v = q₁ := dotProduct_comm _ _
    have h1mU_sq : ((1 - U) *ᵥ v) ⬝ᵥ ((1 - U) *ᵥ v) = q₀ - 2 * q₁ + q₂ := by
      simp only [sub_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub, q₀, q₁, q₂, hUv_symm]
      ring
    have h1pU_sq : ((1 + U) *ᵥ v) ⬝ᵥ ((1 + U) *ᵥ v) = q₀ + 2 * q₁ + q₂ := by
      simp only [add_mulVec, one_mulVec, add_dotProduct, dotProduct_add, q₀, q₁, q₂, hUv_symm]
      ring
    have hab_U : 1 / η ≤ 1 := (div_le_one hη_pos).mpr hη
    have hU_quad_psd :=
      posSemidef_sub_mul_sub_of_Icc hab_U hU_lo (by simpa only [one_smul] using hU_hi)
    rw [one_smul] at hU_quad_psd
    have hz₂ : 0 ≤ (1 + 1 / η) * q₁ - q₂ - (1 / η) * q₀ := by
      have h := hU_quad_psd.dotProduct_mulVec_nonneg v
      simp only [star_trivial] at h
      have hexp : v ⬝ᵥ ((((1 : Matrix (Fin d) (Fin d) ℝ) - U) *
          (U - (1 / η) • (1 : Matrix (Fin d) (Fin d) ℝ))) *ᵥ v) =
          (1 + 1 / η) * q₁ - q₂ - (1 / η) * q₀ := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_smul]
        have hUU : v ⬝ᵥ ((U * U) *ᵥ v) = q₂ := by
          rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hU_symm.eq]
        simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, hUU, q₀, q₁]
        ring
      linarith
    have hz₁ : 0 ≤ q₁ - (1 / η) * q₀ := by
      have h := (Matrix.le_iff.mp hU_lo).dotProduct_mulVec_nonneg v
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at h
      dsimp only [q₀, q₁]
      linarith
    have hz₀ : 0 ≤ q₀ - q₁ := by
      have h := (Matrix.le_iff.mp hU_hi).dotProduct_mulVec_nonneg v
      simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h
      dsimp only [q₀, q₁]
      linarith
    let δ : ℝ := η - 1
    have hδ_pos : 0 < δ := hη1_pos
    let α₂ : ℝ := (c * η + η - 1) * (c * η + η + 1) / ((c + 1) * (η - 1) * (η + 1))
    let num₁ : ℝ := 2 * c ^ 4 + 4 * c ^ 3 + δ ^ 3 * (1 - c ^ 2) +
      δ ^ 2 * (2 * c ^ 3 + 2 * c + 2) + δ * (c ^ 4 + 6 * c ^ 3 + 3 * c ^ 2 + 2 * c)
    let c₁ : ℝ := num₁ / (η * (c + 1) * (η - 1) * (η + 1))
    let c₀ : ℝ := c ^ 2 * (c ^ 2 + 2 * c * η + 2 * δ) / (η * (c + 1) * (η - 1))
    have hα₂_nn : 0 ≤ α₂ := by
      dsimp [α₂]
      exact div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (by positivity)
    have h1mc2_nn : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hc₁_nn : 0 ≤ c₁ := by
      dsimp [c₁, num₁]
      exact div_nonneg (by positivity) (by positivity)
    have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
    have hpoly_id : (1 + c) * (1 - 1 / η + c / η) ^ 2 * q₀ -
        (m * (q₀ + q₂) - 2 * q₁ +
          (R / 2) * (γ * (q₀ - 2 * q₁ + q₂) + γ⁻¹ * (q₀ + 2 * q₁ + q₂))) =
        α₂ * ((1 + 1 / η) * q₁ - q₂ - (1 / η) * q₀) +
          c₁ * (q₁ - (1 / η) * q₀) + c₀ * (q₀ - q₁) := by
      dsimp [m, R, γ, α₂, c₁, c₀, num₁, δ]
      have hc1_ne : c + 1 ≠ 0 := by linarith
      have h1c_ne : 1 + c ≠ 0 := by linarith
      have hη1_ne : η - 1 ≠ 0 := hη1_pos.ne'
      have hηp1_ne : η + 1 ≠ 0 := by linarith
      field_simp [hη_pos.ne', hc1_ne, h1c_ne, hη1_ne, hηp1_ne]
      ring
    have hstep2 : v ⬝ᵥ ((Y⁻¹ - (2 : ℝ) • U + U * Y * U) *ᵥ v) ≤
        m * (q₀ + q₂) - 2 * q₁ +
          (R / 2) * (γ * (q₀ - 2 * q₁ + q₂) + γ⁻¹ * (q₀ + 2 * q₁ + q₂)) := by
      rw [h1mU_sq, h1pU_sq] at hD_term
      dsimp only [q₀, q₁, q₂]
      linarith
    have hrem_nn : 0 ≤ α₂ * ((1 + 1 / η) * q₁ - q₂ - (1 / η) * q₀) +
        c₁ * (q₁ - (1 / η) * q₀) + c₀ * (q₀ - q₁) :=
      add_nonneg (add_nonneg (mul_nonneg hα₂_nn hz₂) (mul_nonneg hc₁_nn hz₁))
        (mul_nonneg hc₀_nn hz₀)
    dsimp only [q₀] at hstep2 hpoly_id hrem_nn
    linarith

/-- Local norm step bound `localNorm f x (x_next - x) ≤ newtonDecrement f x` for the quasi-Newton
step `x_next = x - G⁻¹ ∇f(x)`. -/
theorem quasiNewton_step_localNorm_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG_pd : G.PosDef) (hη : 1 ≤ η)
    (hHG : hessianMatrix f x ≤ G) (hGη : G ≤ η • hessianMatrix f x) :
    localNorm f x ((x - toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x)) - x) ≤
      newtonDecrement f x := by
  let H_x := hessianMatrix f x
  have hHx_pd : H_x.PosDef := posDef_of_le_smul (by linarith) hG_pd hGη
  have hGinv_symm : G⁻¹.IsSymm := hG_pd.inv.isHermitian.isSymm
  have hstep_sub : (x - toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x)) - x =
      -toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x) := by abel
  rw [hstep_sub, localNorm_neg, localNorm_def, newtonDecrement_def, weightedNorm_def,
    weightedNorm_def]
  refine Real.sqrt_le_sqrt ?_
  let g := (gradient f x).ofLp
  change (G⁻¹ *ᵥ g) ⬝ᵥ (H_x *ᵥ (G⁻¹ *ᵥ g)) ≤ g ⬝ᵥ (H_x⁻¹ *ᵥ g)
  have hquad_eq : (G⁻¹ *ᵥ g) ⬝ᵥ (H_x *ᵥ (G⁻¹ *ᵥ g)) = g ⬝ᵥ ((G⁻¹ * H_x * G⁻¹) *ᵥ g) := by
    calc (G⁻¹ *ᵥ g) ⬝ᵥ (H_x *ᵥ (G⁻¹ *ᵥ g))
        = (H_x *ᵥ (G⁻¹ *ᵥ g)) ⬝ᵥ (G⁻¹ *ᵥ g) := dotProduct_comm _ _
      _ = (G⁻¹ᵀ *ᵥ (H_x *ᵥ (G⁻¹ *ᵥ g))) ⬝ᵥ g := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = g ⬝ᵥ ((G⁻¹ * H_x * G⁻¹) *ᵥ g) := by
          rw [dotProduct_comm, hGinv_symm.eq, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have h1 : G⁻¹ * H_x * G⁻¹ ≤ G⁻¹ := by
    have hc := conj_le_conj_of_isSymm hHG hGinv_symm
    have hGGG : G⁻¹ * G * G⁻¹ = G⁻¹ := by
      rw [Matrix.nonsing_inv_mul G (isUnit_det_of_posDef hG_pd), Matrix.one_mul]
    rwa [hGGG] at hc
  have h2 : G⁻¹ ≤ H_x⁻¹ := inv_le_inv_of_posDef hHx_pd hG_pd hHG
  have hle : G⁻¹ * H_x * G⁻¹ ≤ H_x⁻¹ := h1.trans h2
  have hdiff := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg g
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at hdiff
  rw [hquad_eq]
  linarith

/-- Contraction of the Newton decrement `newtonDecrement f x_next` after one quasi-Newton step
`x_next = x - G⁻¹ ∇f(x)` under strong self-concordance. -/
theorem quasiNewton_step_newtonDecrement_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M η : ℝ} {x : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hSC : IsStronglySelfConcordant f M) (hG_pd : G.PosDef) (hη : 1 ≤ η)
    (hHG : hessianMatrix f x ≤ G) (hGη : G ≤ η • hessianMatrix f x)
    (hMlam : M * newtonDecrement f x ≤ 2) :
    let x_next := x - toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x)
    newtonDecrement f x_next ≤
      (1 - 1 / η) * newtonDecrement f x + M * newtonDecrement f x ^ 2 / 2 +
        M ^ 2 * newtonDecrement f x ^ 3 / (4 * η) := by
  intro x_next
  have hη_pos : 0 < η := by linarith
  let H_x := hessianMatrix f x
  let H_next := hessianMatrix f x_next
  have hHx_pd : H_x.PosDef := posDef_of_le_smul hη_pos hG_pd hGη
  have hHnext_pd : H_next.PosDef :=
    posDef_of_le_smul
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hSC.nonneg (localNorm_nonneg f x _)))
      hHx_pd (hessian_le_one_add_smul hSC x_next x x)
  let s : EuclideanSpace ℝ (Fin d) := x_next - x
  let r : ℝ := localNorm f x s
  let lam : ℝ := newtonDecrement f x
  have hr_le_lam : r ≤ lam := quasiNewton_step_localNorm_le hG_pd hη hHG hGη
  have hr_nn : 0 ≤ r := localNorm_nonneg f x s
  have hlam_nn : 0 ≤ lam := newtonDecrement_nonneg f x
  let c : ℝ := M * r / 2
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hSC.nonneg hr_nn) zero_le_two
  have hc_le : c ≤ M * lam / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le_lam hSC.nonneg) zero_le_two
  have hc1 : c ≤ 1 := by dsimp [lam] at hc_le; linarith
  have h1c_pos : 0 < 1 + c := by linarith
  have hcont_path : Continuous (fun t : ℝ ↦ hessianMatrix f (x + t • s)) :=
    (continuous_hessianMatrix_of_stronglySelfConcordant hf h2f hSC).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_entry : ∀ i j : Fin d,
      Continuous (fun t : ℝ ↦ hessianMatrix f (x + t • s) i j) := fun i j ↦
    hcont_path.matrix_elem i j
  have hint_sum_fin : ∀ (I : Finset (Fin d)) (g : Fin d → ℝ → ℝ),
      (∀ i ∈ I, Continuous (g i)) →
      (∫ t in (0 : ℝ)..1, ∑ i ∈ I, g i t) = ∑ i ∈ I, ∫ t in (0 : ℝ)..1, g i t := by
    intro I g hg
    induction I using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have hc_a : IntervalIntegrable (g a) MeasureTheory.volume 0 1 :=
        (hg a (Finset.mem_insert_self a S)).intervalIntegrable 0 1
      have hc_S : IntervalIntegrable (fun t ↦ ∑ i ∈ S, g i t) MeasureTheory.volume 0 1 :=
        (continuous_finsetSum S fun i hi ↦
          hg i (Finset.mem_insert_of_mem hi)).intervalIntegrable 0 1
      have heq : (fun t ↦ ∑ i ∈ insert a S, g i t) = fun t ↦ g a t + ∑ i ∈ S, g i t := by
        ext t; exact Finset.sum_insert ha
      rw [heq, intervalIntegral.integral_add hc_a hc_S, Finset.sum_insert ha,
        ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]
  let H_int : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • s) i j
  have hHint_symm : H_int.IsSymm := by
    ext i j
    simp only [H_int, transpose_apply, of_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hsym := (isSymm_hessianMatrix hf (h2f (x + t • s))).eq
    simpa [transpose_apply] using congrFun (congrFun hsym i) j
  have hHint_herm : H_int.IsHermitian := isHermitian_iff_isSymm.mpr hHint_symm
  have hint_quad_path : ∀ w : Fin d → ℝ, IntervalIntegrable
      (fun t : ℝ ↦ w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w)) MeasureTheory.volume 0 1 := by
    intro w
    have hcont_q : Continuous (fun t : ℝ ↦ w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w)) := by
      simp only [dotProduct, mulVec]
      fun_prop
    exact hcont_q.intervalIntegrable 0 1
  have hHint_quad : ∀ w : Fin d → ℝ,
      w ⬝ᵥ (H_int *ᵥ w) =
        ∫ t in (0 : ℝ)..1, w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) := by
    intro w
    have hsum_eq : (fun t : ℝ ↦ w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w)) =
        fun t : ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, w i * (hessianMatrix f (x + t • s) i j * w j) := by
      ext t
      simp only [dotProduct, mulVec]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum Finset.univ _ (w i)
    rw [hsum_eq, hint_sum_fin Finset.univ _ (fun i _ ↦ by fun_prop)]
    simp only [dotProduct, mulVec, H_int, of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hint_sum_fin Finset.univ _ (fun j _ ↦ by fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hgrad_ftc : (gradient f x_next - gradient f x).ofLp = H_int *ᵥ s.ofLp := by
    ext i
    let P_i : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj i
    let φ : ℝ → ℝ := fun t ↦ P_i (gradient f (x + t • s))
    let φ' : ℝ → ℝ := fun t ↦ ∑ j : Fin d, hessianMatrix f (x + t • s) i j * s.ofLp j
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t _
      have hlin : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
        simpa using ((hasDerivAt_id t).smul_const s).const_add x
      have hg : HasDerivAt (fun τ : ℝ ↦ gradient f (x + τ • s))
          (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (x + t • s)) s) t := by
        exact (hasFDerivAt_gradient_hessianMatrix (h2f (x + t • s))).comp_hasDerivAt t hlin
      have hp : HasDerivAt φ
          (P_i (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (x + t • s)) s)) t := by
        exact P_i.hasFDerivAt.comp_hasDerivAt t hg
      have hval : P_i (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (x + t • s)) s) = φ' t := by
        change (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (x + t • s)) s).ofLp i = φ' t
        simp [mulVec, dotProduct, φ']
      rwa [hval] at hp
    have hcont_φ' : Continuous φ' := by dsimp [φ']; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_φ'.intervalIntegrable 0 1)
    have hφ1 : φ 1 = (gradient f x_next).ofLp i := by
      have hx1 : x + (1 : ℝ) • s = x_next := by dsimp [s]; rw [one_smul, add_sub_cancel]
      change (gradient f (x + (1 : ℝ) • s)).ofLp i = (gradient f x_next).ofLp i
      rw [hx1]
    have hφ0 : φ 0 = (gradient f x).ofLp i := by
      change (gradient f (x + (0 : ℝ) • s)).ofLp i = (gradient f x).ofLp i
      rw [zero_smul, add_zero]
    have hint_sum : ∫ t in (0 : ℝ)..1, φ' t = (H_int *ᵥ s.ofLp) i := by
      dsimp only [φ', H_int, mulVec]
      rw [hint_sum_fin Finset.univ _ (fun j _ ↦ by fun_prop)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [of_apply, intervalIntegral.integral_mul_const]
    rw [hφ1, hφ0, hint_sum] at hftc
    simpa using hftc.symm
  have hHint_le_next : H_int ≤ (1 + c) • H_next := by
    rw [Matrix.le_iff]
    have hherm : ((1 + c) • H_next - H_int).IsHermitian :=
      (hHnext_pd.isHermitian.smul (IsSelfAdjoint.all _)).sub hHint_herm
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun w ↦ ?_
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hHint_quad w]
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ ↦ (1 + (1 - t) * M * r) * (w ⬝ᵥ (H_next *ᵥ w))) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ ↦
        (1 + (1 - t) * M * r) * (w ⬝ᵥ (H_next *ᵥ w)))).intervalIntegrable 0 1
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) ≤
          (1 + (1 - t) * M * r) * (w ⬝ᵥ (H_next *ᵥ w)) := by
      intro t ⟨_, ht1⟩
      have hsub := hSC.hessian_sub_le x_next (x + t • s) x_next x
      have hdiff_vec : x + t • s - x_next = (-(1 - t)) • s := by
        dsimp [s]; ext i; simp; ring
      have hnorm_eq : localNorm f x (x + t • s - x_next) = (1 - t) * r := by
        rw [hdiff_vec, localNorm_def, weightedNorm_smul, abs_of_nonpos (by linarith), neg_neg,
          ← localNorm_def]
      rw [hnorm_eq] at hsub
      have hqd := (Matrix.le_iff.mp hsub).dotProduct_mulVec_nonneg w
      simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at hqd
      dsimp only [H_next] at hqd ⊢
      linarith
    have hint_le := intervalIntegral.integral_mono_on zero_le_one (hint_quad_path w) hint_rhs hpt
    have heval : ∫ t in (0 : ℝ)..1, (1 + (1 - t) * M * r) * (w ⬝ᵥ (H_next *ᵥ w)) =
        (1 + c) * (w ⬝ᵥ (H_next *ᵥ w)) := by
      let F : ℝ → ℝ := fun t ↦ (t + (t - t ^ 2 / 2) * M * r) * (w ⬝ᵥ (H_next *ᵥ w))
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F ((1 + (1 - t) * M * r) * (w ⬝ᵥ (H_next *ᵥ w))) t := by
        intro t _
        have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        have hd1 : HasDerivAt (fun τ : ℝ ↦ τ - τ ^ 2 / 2) (1 - t) t := (hasDerivAt_id t).sub hp
        exact ((hasDerivAt_id t).add ((hd1.mul_const M).mul_const r)).mul_const _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_rhs]
      dsimp [F, c]; ring
    linarith
  have hHint_le_Hx : H_int ≤ (1 + c) • H_x := by
    rw [Matrix.le_iff]
    have hherm : ((1 + c) • H_x - H_int).IsHermitian :=
      (hHx_pd.isHermitian.smul (IsSelfAdjoint.all _)).sub hHint_herm
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun w ↦ ?_
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hHint_quad w]
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ ↦ (1 + t * M * r) * (w ⬝ᵥ (H_x *ᵥ w))) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ ↦
        (1 + t * M * r) * (w ⬝ᵥ (H_x *ᵥ w)))).intervalIntegrable 0 1
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) ≤
          (1 + t * M * r) * (w ⬝ᵥ (H_x *ᵥ w)) := by
      intro t ⟨ht0, _⟩
      have hsub := hSC.hessian_sub_le x (x + t • s) x x
      have hnorm_eq : localNorm f x (x + t • s - x) = t * r := by
        rw [add_sub_cancel_left, localNorm_def, weightedNorm_smul, abs_of_nonneg ht0,
          ← localNorm_def]
      rw [hnorm_eq] at hsub
      have hqd := (Matrix.le_iff.mp hsub).dotProduct_mulVec_nonneg w
      simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at hqd
      dsimp only [H_x] at hqd ⊢
      linarith
    have hint_le := intervalIntegral.integral_mono_on zero_le_one (hint_quad_path w) hint_rhs hpt
    have heval : ∫ t in (0 : ℝ)..1, (1 + t * M * r) * (w ⬝ᵥ (H_x *ᵥ w)) =
        (1 + c) * (w ⬝ᵥ (H_x *ᵥ w)) := by
      let F : ℝ → ℝ := fun t ↦ (t + (t ^ 2 / 2) * M * r) * (w ⬝ᵥ (H_x *ᵥ w))
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F ((1 + t * M * r) * (w ⬝ᵥ (H_x *ᵥ w))) t := by
        intro t _
        have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        exact ((hasDerivAt_id t).add ((hp.mul_const M).mul_const r)).mul_const _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_rhs]
      dsimp [F, c]; ring
    linarith
  have hHint_ge_Hx : (1 / (1 + c)) • H_x ≤ H_int := by
    rw [Matrix.le_iff]
    have hherm : (H_int - (1 / (1 + c)) • H_x).IsHermitian :=
      hHint_herm.sub (hHx_pd.isHermitian.smul (IsSelfAdjoint.all _))
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun w ↦ ?_
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hHint_quad w]
    let ψ : ℝ → ℝ := fun t ↦ 1 / (1 + c) - 2 * c * (t - 1 / 2) / (1 + c) ^ 2
    have hint_lhs : IntervalIntegrable
        (fun t : ℝ ↦ ψ t * (w ⬝ᵥ (H_x *ᵥ w))) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ ↦ ψ t * (w ⬝ᵥ (H_x *ᵥ w)))).intervalIntegrable 0 1
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ψ t * (w ⬝ᵥ (H_x *ᵥ w)) ≤ w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) := by
      intro t ⟨ht0, _⟩
      have hsub := hSC.hessian_sub_le (x + t • s) x (x + t • s) x
      have hdiff_vec : x - (x + t • s) = (-t) • s := by ext i; simp
      have hnorm_eq : localNorm f x (x - (x + t • s)) = t * r := by
        rw [hdiff_vec, localNorm_def, weightedNorm_smul, abs_of_nonpos (by linarith), neg_neg,
          ← localNorm_def]
      rw [hnorm_eq] at hsub
      have hqd := (Matrix.le_iff.mp hsub).dotProduct_mulVec_nonneg w
      simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at hqd
      have h2ct : M * (t * r) = 2 * c * t := by dsimp [c]; ring
      rw [h2ct] at hqd
      have h12ct_pos : 0 < 1 + 2 * c * t := by nlinarith
      have hHx_nn : 0 ≤ w ⬝ᵥ (H_x *ᵥ w) := by
        simpa using hHx_pd.posSemidef.dotProduct_mulVec_nonneg w
      have hdiv_le : 1 / (1 + 2 * c * t) * (w ⬝ᵥ (H_x *ᵥ w)) ≤
          w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h12ct_pos]
        dsimp only [H_x] at hqd ⊢
        linarith
      have hψ_le : ψ t ≤ 1 / (1 + 2 * c * t) := by
        dsimp [ψ]
        have hdiff_ψ : 1 / (1 + 2 * c * t) -
            (1 / (1 + c) - 2 * c * (t - 1 / 2) / (1 + c) ^ 2) =
            (2 * c * (t - 1 / 2)) ^ 2 / ((1 + 2 * c * t) * (1 + c) ^ 2) := by
          field_simp [h12ct_pos.ne', h1c_pos.ne']; ring
        have hnn : 0 ≤ (2 * c * (t - 1 / 2)) ^ 2 / ((1 + 2 * c * t) * (1 + c) ^ 2) := by
          positivity
        linarith
      exact (mul_le_mul_of_nonneg_right hψ_le hHx_nn).trans hdiv_le
    have hint_le := intervalIntegral.integral_mono_on zero_le_one hint_lhs (hint_quad_path w) hpt
    have heval : ∫ t in (0 : ℝ)..1, ψ t * (w ⬝ᵥ (H_x *ᵥ w)) =
        1 / (1 + c) * (w ⬝ᵥ (H_x *ᵥ w)) := by
      let F : ℝ → ℝ := fun t ↦
        (t / (1 + c) - c * (t - 1 / 2) ^ 2 / (1 + c) ^ 2) * (w ⬝ᵥ (H_x *ᵥ w))
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (ψ t * (w ⬝ᵥ (H_x *ᵥ w))) t := by
        intro t _
        have hd1 : HasDerivAt (fun τ : ℝ ↦ τ / (1 + c)) (1 / (1 + c)) t := by
          simpa [one_div] using (hasDerivAt_id t).div_const (1 + c)
        have hd_lin : HasDerivAt (fun τ : ℝ ↦ τ - 1 / 2) 1 t :=
          (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
        have hd_sq0 := (hasDerivAt_pow 2 (t - 1 / 2)).comp t hd_lin
        change HasDerivAt (fun τ : ℝ ↦ (τ - 1 / 2) ^ 2) _ t at hd_sq0
        have hd_sq : HasDerivAt (fun τ : ℝ ↦ (τ - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t := by
          convert hd_sq0 using 1; ring
        have hd2 : HasDerivAt (fun τ : ℝ ↦ c * (τ - 1 / 2) ^ 2 / (1 + c) ^ 2)
            (2 * c * (t - 1 / 2) / (1 + c) ^ 2) t := by
          convert (hd_sq.const_mul c).div_const ((1 + c) ^ 2) using 1; ring
        exact (hd1.sub hd2).mul_const _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_lhs]
      dsimp [F]; ring
    linarith
  have hHint_pd : H_int.PosDef :=
    posDef_of_smul_le (div_pos one_pos h1c_pos) hHx_pd hHint_ge_Hx
  have hHnext_inv_le : H_next⁻¹ ≤ (1 + c) • H_int⁻¹ :=
    inv_le_smul_inv_of_posDef h1c_pos hHint_pd hHnext_pd hHint_le_next
  obtain ⟨hQ_symm, hS_symm, _, hSS, hSQ, hQS, hSHxS, _⟩ := cfc_sqrt_mul_inv_props hHx_pd
  let Q := CFC.sqrt H_x
  let S := Q * H_x⁻¹
  let U : Matrix (Fin d) (Fin d) ℝ := Q * G⁻¹ * Q
  let Y : Matrix (Fin d) (Fin d) ℝ := S * H_int * S
  have hQHxinvQ : Q * H_x⁻¹ * Q = 1 := hSQ
  have hU_hi : U ≤ 1 := by
    have hc := conj_le_conj_of_isSymm (inv_le_inv_of_posDef hHx_pd hG_pd hHG) hQ_symm
    rwa [hQHxinvQ] at hc
  have hU_lo : (1 / η) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ U := by
    have hGinv_ge : (η • H_x)⁻¹ ≤ G⁻¹ := inv_le_inv_of_posDef hG_pd (hHx_pd.smul hη_pos) hGη
    rw [inv_smul_of_posDef hη_pos hHx_pd] at hGinv_ge
    have hc := conj_le_conj_of_isSymm hGinv_ge hQ_symm
    rw [Matrix.mul_smul, Matrix.smul_mul, hQHxinvQ] at hc
    rwa [one_div]
  have hY_lo : (1 / (1 + c)) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Y := by
    have hc := conj_le_conj_of_isSymm hHint_ge_Hx hS_symm
    rwa [Matrix.mul_smul, Matrix.smul_mul, hSHxS] at hc
  have hY_hi : Y ≤ (1 + c) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hc := conj_le_conj_of_isSymm hHint_le_Hx hS_symm
    rwa [Matrix.mul_smul, Matrix.smul_mul, hSHxS] at hc
  have hY_pd : Y.PosDef :=
    posDef_of_smul_le (div_pos one_pos h1c_pos) Matrix.PosDef.one hY_lo
  have hYinv_eq : Y⁻¹ = Q * H_int⁻¹ * Q := by
    have hmul : Y * (Q * H_int⁻¹ * Q) = 1 := by
      dsimp only [Y]
      calc (S * H_int * S) * (Q * H_int⁻¹ * Q)
          = S * H_int * (S * Q) * H_int⁻¹ * Q := by simp only [Matrix.mul_assoc]
        _ = S * (H_int * H_int⁻¹) * Q := by rw [hSQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv H_int (isUnit_det_of_posDef hHint_pd), Matrix.mul_one, hSQ]
    calc Y⁻¹ = Y⁻¹ * (Y * (Q * H_int⁻¹ * Q)) := by rw [hmul, Matrix.mul_one]
      _ = (Y⁻¹ * Y) * (Q * H_int⁻¹ * Q) := by rw [← Matrix.mul_assoc]
      _ = Q * H_int⁻¹ * Q := by
          rw [Matrix.nonsing_inv_mul Y (isUnit_det_of_posDef hY_pd), Matrix.one_mul]
  let g := (gradient f x).ofLp
  let g_next := (gradient f x_next).ofLp
  let v := S *ᵥ g
  have hv_sq : v ⬝ᵥ v = lam ^ 2 := by
    have hlam_sq : lam ^ 2 = g ⬝ᵥ (H_x⁻¹ *ᵥ g) := by
      dsimp only [lam]
      rw [newtonDecrement_def]
      exact sq_weightedNorm_of_posSemidef hHx_pd.inv.posSemidef (gradient f x)
    rw [hlam_sq]
    change (S *ᵥ g) ⬝ᵥ (S *ᵥ g) = g ⬝ᵥ (H_x⁻¹ *ᵥ g)
    rw [dotProduct_mulVec, ← mulVec_transpose, hS_symm.eq, mulVec_mulVec, hSS, dotProduct_comm]
  have hg_eq : g = Q *ᵥ v := by
    change g = Q *ᵥ (S *ᵥ g)
    rw [mulVec_mulVec, hQS, one_mulVec]
  have hs_eq : s.ofLp = -(G⁻¹ *ᵥ g) := by
    have hs_lp : s = -toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x) := by dsimp [s, x_next]; abel
    simp [hs_lp, g]
  have hgnext_eq : g_next = Q *ᵥ (v - (Y * U) *ᵥ v) := by
    have h1 : g_next = g + H_int *ᵥ s.ofLp := by
      have h := hgrad_ftc
      change g_next - g = H_int *ᵥ s.ofLp at h
      calc g_next = (g_next - g) + g := (sub_add_cancel g_next g).symm
        _ = g + H_int *ᵥ s.ofLp := by rw [h, add_comm]
    rw [h1, hs_eq, mulVec_neg, ← sub_eq_add_neg, hg_eq]
    have hmat : H_int * G⁻¹ * Q = Q * (Y * U) := by
      dsimp only [Y, U]
      calc H_int * G⁻¹ * Q
          = (Q * S) * H_int * (S * Q) * G⁻¹ * Q := by
              rw [hQS, hSQ, Matrix.one_mul, Matrix.mul_one]
        _ = Q * ((S * H_int * S) * (Q * G⁻¹ * Q)) := by simp only [Matrix.mul_assoc]
    have h2 : H_int *ᵥ (G⁻¹ *ᵥ (Q *ᵥ v)) = Q *ᵥ ((Y * U) *ᵥ v) := by
      rw [mulVec_mulVec, mulVec_mulVec, hmat, ← mulVec_mulVec v Q (Y * U)]
    rw [h2, ← mulVec_sub]
  have hquad_Hint : g_next ⬝ᵥ (H_int⁻¹ *ᵥ g_next) =
      v ⬝ᵥ ((Y⁻¹ - (2 : ℝ) • U + U * Y * U) *ᵥ v) := by
    let w := v - (Y * U) *ᵥ v
    have hqw : g_next ⬝ᵥ (H_int⁻¹ *ᵥ g_next) = w ⬝ᵥ (Y⁻¹ *ᵥ w) := by
      rw [show g_next = Q *ᵥ w from hgnext_eq]
      calc (Q *ᵥ w) ⬝ᵥ (H_int⁻¹ *ᵥ (Q *ᵥ w))
          = (H_int⁻¹ *ᵥ (Q *ᵥ w)) ⬝ᵥ (Q *ᵥ w) := dotProduct_comm _ _
        _ = (Qᵀ *ᵥ (H_int⁻¹ *ᵥ (Q *ᵥ w))) ⬝ᵥ w := by rw [dotProduct_mulVec, ← mulVec_transpose]
        _ = w ⬝ᵥ (Y⁻¹ *ᵥ w) := by
            rw [dotProduct_comm, hQ_symm.eq, mulVec_mulVec, mulVec_mulVec]
            change w ⬝ᵥ ((Q * H_int⁻¹ * Q) *ᵥ w) = w ⬝ᵥ (Y⁻¹ *ᵥ w)
            rw [← hYinv_eq]
    rw [hqw]
    dsimp only [w]
    have hU_symm : U.IsSymm := by
      change (Q * G⁻¹ * Q)ᵀ = Q * G⁻¹ * Q
      rw [transpose_mul, transpose_mul, hQ_symm.eq, hG_pd.inv.isHermitian.isSymm.eq,
        Matrix.mul_assoc]
    have hYU_T : (Y * U)ᵀ = U * Y := by
      rw [transpose_mul, hU_symm.eq, hY_pd.isHermitian.isSymm.eq]
    have hYinv_Y : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y (isUnit_det_of_posDef hY_pd)
    have hY_Yinv : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y (isUnit_det_of_posDef hY_pd)
    have hcross1 : v ⬝ᵥ (Y⁻¹ *ᵥ ((Y * U) *ᵥ v)) = v ⬝ᵥ (U *ᵥ v) := by
      rw [mulVec_mulVec v Y⁻¹ (Y * U), ← Matrix.mul_assoc Y⁻¹ Y U, hYinv_Y, Matrix.one_mul]
    have hcross2 : ((Y * U) *ᵥ v) ⬝ᵥ (Y⁻¹ *ᵥ v) = v ⬝ᵥ (U *ᵥ v) := by
      calc ((Y * U) *ᵥ v) ⬝ᵥ (Y⁻¹ *ᵥ v)
          = (Y⁻¹ *ᵥ v) ⬝ᵥ ((Y * U) *ᵥ v) := dotProduct_comm _ _
        _ = ((Y * U)ᵀ *ᵥ (Y⁻¹ *ᵥ v)) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
        _ = v ⬝ᵥ (U *ᵥ v) := by
            rw [dotProduct_comm, hYU_T, mulVec_mulVec v (U * Y) Y⁻¹, Matrix.mul_assoc U Y Y⁻¹,
              hY_Yinv, Matrix.mul_one]
    have hquad_end : ((Y * U) *ᵥ v) ⬝ᵥ (Y⁻¹ *ᵥ ((Y * U) *ᵥ v)) = v ⬝ᵥ ((U * Y * U) *ᵥ v) := by
      rw [mulVec_mulVec v Y⁻¹ (Y * U), ← Matrix.mul_assoc Y⁻¹ Y U, hYinv_Y, Matrix.one_mul]
      calc ((Y * U) *ᵥ v) ⬝ᵥ (U *ᵥ v)
          = (U *ᵥ v) ⬝ᵥ ((Y * U) *ᵥ v) := dotProduct_comm _ _
        _ = ((Y * U)ᵀ *ᵥ (U *ᵥ v)) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
        _ = v ⬝ᵥ ((U * Y * U) *ᵥ v) := by rw [dotProduct_comm, hYU_T, mulVec_mulVec v (U * Y) U]
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hcross1, hcross2, hquad_end,
      sub_mulVec, add_mulVec, smul_mulVec, smul_eq_mul, dotProduct_add, dotProduct_smul]
    ring
  have hdec_next_le : newtonDecrement f x_next ≤
      (1 + c) * (1 - 1 / η + c / η) * lam := by
    have h1 : newtonDecrement f x_next ≤
        weightedNorm ((1 + c) • H_int⁻¹) (gradient f x_next) := by
      rw [newtonDecrement_def]
      exact weightedNorm_mono hHnext_inv_le (gradient f x_next)
    have h2 : weightedNorm ((1 + c) • H_int⁻¹) (gradient f x_next) =
        √(1 + c) * √(g_next ⬝ᵥ (H_int⁻¹ *ᵥ g_next)) := by
      rw [weightedNorm_smul_matrix h1c_pos.le, weightedNorm_def]
    have h3 : g_next ⬝ᵥ (H_int⁻¹ *ᵥ g_next) ≤
        (1 + c) * (1 - 1 / η + c / η) ^ 2 * lam ^ 2 := by
      rw [hquad_Hint, ← hv_sq]
      exact whitened_quad_form_le hc0 hc1 hη hY_pd hU_lo hU_hi hY_lo hY_hi v
    have hfac_nn : 0 ≤ 1 - 1 / η + c / η := by
      have h1div : 1 / η ≤ 1 := (div_le_one hη_pos).mpr hη
      have hcdiv : 0 ≤ c / η := div_nonneg hc0 hη_pos.le
      linarith
    have h4 : √(g_next ⬝ᵥ (H_int⁻¹ *ᵥ g_next)) ≤
        √(1 + c) * ((1 - 1 / η + c / η) * lam) := by
      calc √(g_next ⬝ᵥ (H_int⁻¹ *ᵥ g_next))
          ≤ √((1 + c) * ((1 - 1 / η + c / η) * lam) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            calc g_next ⬝ᵥ (H_int⁻¹ *ᵥ g_next)
                ≤ (1 + c) * (1 - 1 / η + c / η) ^ 2 * lam ^ 2 := h3
              _ = (1 + c) * ((1 - 1 / η + c / η) * lam) ^ 2 := by ring
        _ = √(1 + c) * ((1 - 1 / η + c / η) * lam) := by
            rw [Real.sqrt_mul h1c_pos.le, Real.sqrt_sq (mul_nonneg hfac_nn hlam_nn)]
    calc newtonDecrement f x_next
        ≤ √(1 + c) * √(g_next ⬝ᵥ (H_int⁻¹ *ᵥ g_next)) := by rwa [← h2]
      _ ≤ √(1 + c) * (√(1 + c) * ((1 - 1 / η + c / η) * lam)) :=
          mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
      _ = (√(1 + c) * √(1 + c)) * (1 - 1 / η + c / η) * lam := by ring
      _ = (1 + c) * (1 - 1 / η + c / η) * lam := by rw [Real.mul_self_sqrt h1c_pos.le]
  have hc_mono : (1 + c) * (1 - 1 / η + c / η) * lam ≤
      (1 + M * lam / 2) * (1 - 1 / η + (M * lam / 2) / η) * lam := by
    have h1div : 0 ≤ 1 - 1 / η := sub_nonneg.mpr ((div_le_one hη_pos).mpr hη)
    have hdiv_le : c / η ≤ (M * lam / 2) / η := div_le_div_of_nonneg_right hc_le hη_pos.le
    have hprod_le : (1 + c) * (1 - 1 / η + c / η) ≤
        (1 + M * lam / 2) * (1 - 1 / η + (M * lam / 2) / η) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right hprod_le hlam_nn
  have halg : (1 + M * lam / 2) * (1 - 1 / η + (M * lam / 2) / η) * lam =
      (1 - 1 / η) * lam + M * lam ^ 2 / 2 + M ^ 2 * lam ^ 3 / (4 * η) := by
    field_simp [hη_pos.ne']
    ring
  exact hdec_next_le.trans (hc_mono.trans_eq halg)

/-- Full one-step quasi-Newton bounds: both `localNorm f x (x_next - x) ≤ newtonDecrement f x` and
the cubic contraction of `newtonDecrement f x_next` for `x_next = x - G⁻¹ ∇f(x)`. -/
theorem quasiNewton_step_bounds {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M η : ℝ} {x : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hSC : IsStronglySelfConcordant f M) (hG_pd : G.PosDef) (hη : 1 ≤ η)
    (hHG : hessianMatrix f x ≤ G) (hGη : G ≤ η • hessianMatrix f x)
    (hMlam : M * newtonDecrement f x ≤ 2) :
    let x_next := x - toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x)
    localNorm f x (x_next - x) ≤ newtonDecrement f x ∧
      newtonDecrement f x_next ≤
        (1 - 1 / η) * newtonDecrement f x + M * newtonDecrement f x ^ 2 / 2 +
          M ^ 2 * newtonDecrement f x ^ 3 / (4 * η) :=
  ⟨quasiNewton_step_localNorm_le hG_pd hη hHG hGη,
    quasiNewton_step_newtonDecrement_le hf h2f hSC hG_pd hη hHG hGη hMlam⟩

/-- Factored Newton decrement contraction when the upper Loewner factor has the form `η = 1 + δ`
with `0 ≤ δ`. -/
theorem quasiNewton_step_newtonDecrement_le_of_one_add {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M δ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hSC : IsStronglySelfConcordant f M) (hG_pd : G.PosDef) (hδ : 0 ≤ δ)
    (hHG : hessianMatrix f x ≤ G) (hGδ : G ≤ (1 + δ) • hessianMatrix f x)
    (hMlam : M * newtonDecrement f x ≤ 2) :
    let x_next := x - toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x)
    newtonDecrement f x_next ≤
      (1 + M * newtonDecrement f x / 2) *
        ((δ + M * newtonDecrement f x / 2) / (1 + δ)) * newtonDecrement f x := by
  intro x_next
  have h1δ : 1 ≤ 1 + δ := by linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hstep := quasiNewton_step_newtonDecrement_le hf h2f hSC hG_pd h1δ hHG hGδ hMlam
  refine hstep.trans_eq ?_
  field_simp [h1δ_pos.ne']
  ring

end Papers.arxiv_2303_16188
