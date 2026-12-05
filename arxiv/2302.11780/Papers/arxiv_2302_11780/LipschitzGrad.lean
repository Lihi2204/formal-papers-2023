module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Gao, Yunfei Qu, Chunfeng Cui, Deren
   Han, "Improving the generalization via coupled tensor norm regularization", arXiv:2302.11780
   (v1), https://arxiv.org/abs/2302.11780v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2302_11780.LinearSmoothness
import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Matrix.PosDef

/-!
# Unconditional Global Lipschitz Gradients for Linear Coupled Nuclear Regularization

This module completes the gradient smoothness and global Lipschitz-gradient theory for the linear
coupled nuclear regularizers `W ↦ coupledReg X (fun W ↦ X * Wᵀ) W` and
`M ↦ coupledReg X (fun M ↦ X * M) M` from Section 3 (Theorem 3.2(i)) and Subsection 3.1
(Lemma 3.1(i)–(ii)) of Ying Gao, Yunfei Qu, Chunfeng Cui, and Deren Han,
*"Improving the generalization via coupled tensor norm regularization"*, `arXiv:2302.11780v1`.
All declarations in this module are proved in Lean with standard Lean axioms.

## Main declarations

- **Gradient maps and closed-form SVD evaluations (Theorem 3.2(i) & Lemma 3.1(i))**:
  `coupledRegMulTransposeGrad`, `coupledRegMulTransposeGrad_def`,
  `hasGradientAt_coupledReg_mulTranspose`, `coupledRegMulTransposeGrad_eq_of_svd`,
  `coupledRegMulGrad`, `coupledRegMulGrad_def`, `hasGradientAt_coupledReg_mul`,
  `coupledRegMulGrad_eq_of_svd`.
- **Unconditional global `‖X‖₂`-Lipschitz gradients and `C^1` smoothness (Lemma 3.1(ii) repair)**:
  `norm_coupledRegMulTransposeGrad_sub_le`, `lipschitzWith_coupledRegMulTransposeGrad`,
  `hasLipschitzGrad_coupledReg_mulTranspose`, `contDiff_one_coupledReg_mulTranspose`,
  `norm_coupledRegMulGrad_sub_le`, `lipschitzWith_coupledRegMulGrad`,
  `hasLipschitzGrad_coupledReg_mul`, `contDiff_one_coupledReg_mul`.

## Source correspondence

- **Section 3, Theorem 3.2(i)**:
  `coupledRegMulTransposeGrad`, `hasGradientAt_coupledReg_mulTranspose`,
  `coupledRegMulTransposeGrad_eq_of_svd`, `coupledRegMulGrad`, `hasGradientAt_coupledReg_mul`,
  `coupledRegMulGrad_eq_of_svd`.
- **Subsection 3.1, Lemma 3.1(i)–(ii)**:
  `norm_coupledRegMulTransposeGrad_sub_le`, `lipschitzWith_coupledRegMulTransposeGrad`,
  `hasLipschitzGrad_coupledReg_mulTranspose`, `contDiff_one_coupledReg_mulTranspose`,
  `norm_coupledRegMulGrad_sub_le`, `lipschitzWith_coupledRegMulGrad`,
  `hasLipschitzGrad_coupledReg_mul`, `contDiff_one_coupledReg_mul`.

## Formalization Notes

- **Subsection 3.1, Lemma 3.1(ii) (`arXiv:2302.11780v1`, `Manuscript.tex`, lines 469,
  480–507)**:
  Lemma 3.1(ii) conditions Lipschitz continuity of $\nabla R(W)$ on all singular values of
  $X W^\top$ being nonzero for all $W$ (which fails at $W = 0$ whenever $n, c \ge 1$) and bounds
  the Lipschitz difference using a pair-dependent $\sigma_{\min}(E)^{-1}$. Via $\varepsilon$-shifted
  horizontal concatenation $g_\varepsilon(W) = \|(\sqrt{\varepsilon} I_n, X, X W^\top)\|_*$,
  $\nabla R$ is unconditionally globally $\|X\|_2$-Lipschitz on all of $\mathbb{R}^{c \times m}$
  (`norm_coupledRegMulTransposeGrad_sub_le`, `hasLipschitzGrad_coupledReg_mulTranspose`) and
  $R$ is globally $C^1$ (`contDiff_one_coupledReg_mulTranspose`).
-/

@[expose] public section

namespace Papers.arxiv_2302_11780

open Filter Matrix Set Topology
open scoped MatrixOrder ContDiff InnerProductSpace

/-! ### 3. Unconditional Global Lipschitz Gradients for Linear Coupled Regularizers -/

section LinearCoupledLipschitzGrad

noncomputable section

private lemma opNorm_le_of_symm_quad_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (D : E →L[ℝ] E) {L : ℝ} (hL : 0 ≤ L)
    (hsymm : ∀ u v : E, inner ℝ (D u) v = inner ℝ u (D v))
    (hnn : ∀ u : E, 0 ≤ inner ℝ (D u) u)
    (hle : ∀ u : E, inner ℝ (D u) u ≤ L * ‖u‖ ^ 2) :
    ‖D‖ ≤ L := by
  refine D.opNorm_le_bound hL fun u ↦ ?_
  by_cases hDu : ‖D u‖ = 0
  · rw [hDu]; exact mul_nonneg hL (norm_nonneg u)
  have hDu_pos : 0 < ‖D u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hDu)
  let v : E := D u
  have hcs : (inner ℝ (D u) v) ^ 2 ≤ inner ℝ (D u) u * inner ℝ (D v) v := by
    by_cases hvv : inner ℝ (D v) v = 0
    · have h0 : inner ℝ (D u) v = 0 := by
        by_contra hne
        let t : ℝ := (inner ℝ (D u) u + 1) / (2 * inner ℝ (D u) v)
        have hq := hnn (u - t • v)
        have hexp : inner ℝ (D (u - t • v)) (u - t • v) =
            inner ℝ (D u) u - 2 * t * inner ℝ (D u) v + t ^ 2 * inner ℝ (D v) v := by
          rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            starRingEnd_apply, star_trivial, hsymm v u]
          ring
        rw [hexp, hvv, mul_zero, add_zero] at hq
        have ht : 2 * t * inner ℝ (D u) v = inner ℝ (D u) u + 1 := by dsimp [t]; field_simp
        linarith
      rw [h0, hvv]; norm_num
    · have hvv_pos : 0 < inner ℝ (D v) v := lt_of_le_of_ne (hnn v) (Ne.symm hvv)
      let t : ℝ := inner ℝ (D u) v / inner ℝ (D v) v
      have hq := hnn (u - t • v)
      have hexp : inner ℝ (D (u - t • v)) (u - t • v) =
          inner ℝ (D u) u - 2 * t * inner ℝ (D u) v + t ^ 2 * inner ℝ (D v) v := by
        rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, hsymm v u]
        ring
      rw [hexp] at hq
      have hmul := mul_le_mul_of_nonneg_right hq hvv_pos.le
      rw [zero_mul] at hmul
      have hsimp : (inner ℝ (D u) u - 2 * t * inner ℝ (D u) v + t ^ 2 * inner ℝ (D v) v) *
          inner ℝ (D v) v = inner ℝ (D u) u * inner ℝ (D v) v - (inner ℝ (D u) v) ^ 2 := by
        dsimp [t]; field_simp; ring
      linarith
  rw [show inner ℝ (D u) v = ‖D u‖ ^ 2 from real_inner_self_eq_norm_sq (D u)] at hcs
  have hprod : (‖D u‖ ^ 2) ^ 2 ≤ (L * ‖u‖ * ‖D u‖) ^ 2 := by
    calc (‖D u‖ ^ 2) ^ 2 ≤ inner ℝ (D u) u * inner ℝ (D v) v := hcs
      _ ≤ (L * ‖u‖ ^ 2) * (L * ‖v‖ ^ 2) :=
          mul_le_mul (hle u) (hle v) (hnn v) (mul_nonneg hL (sq_nonneg _))
      _ = (L * ‖u‖ * ‖D u‖) ^ 2 := by dsimp [v]; ring
  have hsq : ‖D u‖ ^ 2 ≤ L * ‖u‖ * ‖D u‖ :=
    (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp hprod
  exact (mul_le_mul_iff_left₀ hDu_pos).mp (by linarith)

private lemma hasDerivAt_nonneg_of_Ioi {φ : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt φ d 0)
    (hmono : ∀ t : ℝ, 0 < t → φ 0 ≤ φ t) : 0 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (0 + t) - φ 0)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds d) := by
    simpa [slope_def_module] using hd.tendsto_slope_zero_right
  have hev := hlim.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have ht_pos : 0 < δ / 2 := half_pos hδ
  have ht_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith
  have hsl : (δ / 2)⁻¹ * (φ (0 + δ / 2) - φ 0) < 0 := hball ht_dist ht_pos
  have hge : 0 ≤ (δ / 2)⁻¹ * (φ (0 + δ / 2) - φ 0) :=
    mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr (by rw [zero_add]; exact hmono _ ht_pos))
  linarith

private lemma fderiv_grad_symm_and_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → ℝ} {G : E → E}
    (hcd : ContDiff ℝ 2 g) (hconv : ConvexOn ℝ Set.univ g)
    (hgrad : ∀ x : E, HasFDerivAt g (innerSL ℝ (G x)) x) (hG : Differentiable ℝ G) (x : E) :
    (∀ u v : E, inner ℝ (fderiv ℝ G x u) v = inner ℝ u (fderiv ℝ G x v)) ∧
    (∀ u : E, 0 ≤ inner ℝ (fderiv ℝ G x u) u) := by
  have hfd_eq : fderiv ℝ g = fun y ↦ innerSL ℝ (G y) := by
    ext y v; exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (hgrad y).fderiv
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · have hsymm : IsSymmSndFDerivAt ℝ g x := hcd.contDiffAt.isSymmSndFDerivAt (by simp)
    have h2 : fderiv ℝ (fderiv ℝ g) x = (innerSL ℝ (E := E)).comp (fderiv ℝ G x) := by
      rw [hfd_eq]
      exact ((innerSL ℝ (E := E)).hasFDerivAt.comp x (hG x).hasFDerivAt).fderiv
    have heq := hsymm.eq u v
    rw [h2] at heq
    change inner ℝ (fderiv ℝ G x u) v = inner ℝ (fderiv ℝ G x v) u at heq
    exact heq.trans (real_inner_comm _ _)
  · let γ : ℝ → E := fun t ↦ x + t • u
    have hγ : HasDerivAt γ u 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • u) ((1 : ℝ) • u) 0 := (hasDerivAt_id 0).smul_const u
      rw [one_smul] at h1; exact h1.const_add x
    have hGγ : HasDerivAt (G ∘ γ) (fderiv ℝ G x u) 0 := by
      have hx0 : γ 0 = x := by simp [γ]
      have hGx : HasFDerivAt G (fderiv ℝ G x) (γ 0) := hx0.symm ▸ (hG x).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt 0 hGx hγ
    let L_u : E →L[ℝ] ℝ := innerSL ℝ u
    have hφ_deriv : HasDerivAt (L_u ∘ (G ∘ γ)) (L_u (fderiv ℝ G x u)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 L_u.hasFDerivAt hGγ
    have hmono : ∀ t : ℝ, 0 < t → (L_u ∘ (G ∘ γ)) 0 ≤ (L_u ∘ (G ∘ γ)) t := fun t ht_pos ↦ by
      have h1 := hconv.add_inner_le_of_hasFDerivAt (hgrad x) (γ t)
      have h2 := hconv.add_inner_le_of_hasFDerivAt (hgrad (γ t)) x
      have hd1 : γ t - x = t • u := add_sub_cancel_left x (t • u)
      have hd2 : x - γ t = -(t • u) := by simp [γ]
      rw [hd1, inner_smul_right] at h1
      rw [hd2, inner_neg_right, inner_smul_right] at h2
      have hsum : 0 ≤ t * (inner ℝ (G (γ t)) u - inner ℝ (G x) u) := by linarith
      have hdiff_nn : 0 ≤ inner ℝ (G (γ t)) u - inner ℝ (G x) u :=
        nonneg_of_mul_nonneg_right hsum ht_pos
      change inner ℝ u (G (γ 0)) ≤ inner ℝ u (G (γ t))
      have hx0 : γ 0 = x := by simp [γ]
      rw [hx0, real_inner_comm (G x) u, real_inner_comm (G (γ t)) u]
      linarith
    simpa only [L_u, innerSL_apply_apply, real_inner_comm u] using
      hasDerivAt_nonneg_of_Ioi hφ_deriv hmono

private lemma trace_1d_deriv_le {n m c : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [Fintype c] (X : Matrix n m ℝ) {ε L : ℝ} (hε : 0 < ε)
    (W H : Matrix c m ℝ)
    (hspec : Xᵀ * (CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ))⁻¹ * X ≤ L • (1 : Matrix m m ℝ)) :
    let Q : ℝ → Matrix n n ℝ := fun t ↦
      ε • (1 : Matrix n n ℝ) + X * Xᵀ + (X * (W + t • H)ᵀ) * (X * (W + t • H)ᵀ)ᵀ
    let S : ℝ → Matrix n n ℝ := fun t ↦ CFC.sqrt (Q t)
    let B : Matrix n n ℝ := (X * Wᵀ) * (X * Hᵀ)ᵀ + (X * Hᵀ) * (X * Wᵀ)ᵀ
    let C : Matrix n n ℝ := (X * Hᵀ) * (X * Hᵀ)ᵀ
    ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((S t)⁻¹ * (B + (2 * t) • C)).trace) d 0 ∧
      d ≤ L * (Hᵀ * H).trace := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  intro Q S B C
  have hQ_eq : ∀ t : ℝ, Q t = Q 0 + t • B + (t ^ 2) • C := fun t ↦ by
    dsimp [Q, B, C]
    simp only [zero_smul, add_zero, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hQ_pd : ∀ t : ℝ, (Q t).PosDef := fun t ↦ by
    have h1 : (ε • (1 : Matrix n n ℝ)).PosDef := Matrix.PosDef.one.smul hε
    have h2 : (X * Xᵀ).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_self_mul_conjTranspose X
    have h3 : ((X * (W + t • H)ᵀ) * (X * (W + t • H)ᵀ)ᵀ).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    exact (h1.add_posSemidef h2).add_posSemidef h3
  have hS_pd : ∀ t : ℝ, (S t).PosDef := fun t ↦ by
    have hpsd : (S t).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    rw [hpsd.posDef_iff_isUnit]
    exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self (Q t) (hQ_pd t).posSemidef.nonneg) ▸
      (hQ_pd t).isUnit)).1
  have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) Q := by
    rw [show Q = fun t : ℝ ↦ Q 0 + t • B + (t ^ 2) • C from funext hQ_eq]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.pow 2).smul contDiff_const)
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S :=
    (Matrix.contDiffOn_sqrt (n := n) (𝕜 := ℝ)).comp_contDiff hQ_cd hQ_pd
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun P : Matrix n n ℝ ↦ P⁻¹) {P | IsUnit P} := by
    intro P₀ hP₀
    have hcd := contDiffAt_ringInverse ℝ (n := (⊤ : ℕ∞ω)) hP₀.unit
    rw [IsUnit.unit_spec hP₀] at hcd
    exact ((hcd.of_le le_top).congr_of_eventuallyEq
      (Eventually.of_forall fun P ↦ Matrix.nonsing_inv_eq_ringInverse P)).contDiffWithinAt
  have hSinv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (S t)⁻¹) :=
    hinv_cd.comp_contDiff hS_cd fun t ↦ (hS_pd t).isUnit
  let S' : Matrix n n ℝ := deriv S 0
  let J : Matrix n n ℝ := deriv (fun t : ℝ ↦ (S t)⁻¹) 0
  have hS_hd : HasDerivAt S S' 0 := (hS_cd.differentiable (by decide) 0).hasDerivAt
  have hSinv_hd : HasDerivAt (fun t : ℝ ↦ (S t)⁻¹) J 0 :=
    (hSinv_cd.differentiable (by decide) 0).hasDerivAt
  have hSS : HasDerivAt (fun t ↦ S t * S t) (S 0 * S' + S' * S 0) 0 := by
    have h := hS_hd.mul hS_hd; rw [add_comm] at h; exact h
  have hQ_hd : HasDerivAt Q B 0 := by
    have hB : HasDerivAt (fun t : ℝ ↦ t • B) ((1 : ℝ) • B) 0 := (hasDerivAt_id 0).smul_const B
    rw [one_smul] at hB
    have hC : HasDerivAt (fun t : ℝ ↦ (t ^ 2) • C) (((2 : ℝ) * 0 ^ (2 - 1)) • C) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).smul_const C
    simp only [Nat.add_one_sub_one, pow_one, mul_zero, zero_smul] at hC
    have hsum := (hB.const_add (Q 0)).add hC
    rw [add_zero] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hQ_eq t)
  have hlyap : S 0 * S' + S' * S 0 = B := by
    have hev : (fun t ↦ S t * S t) = Q := by
      ext t i j
      exact congrFun (congrFun (CFC.sqrt_mul_sqrt_self (Q t) (hQ_pd t).posSemidef.nonneg) i) j
    exact (hev ▸ hSS).unique hQ_hd
  have hinv_mul : HasDerivAt (fun t ↦ (S t)⁻¹ * S t) (J * S 0 + (S 0)⁻¹ * S') 0 :=
    hSinv_hd.mul hS_hd
  have hJ_eq : J = - ((S 0)⁻¹ * S' * (S 0)⁻¹) := by
    have hev : (fun t ↦ (S t)⁻¹ * S t) = fun _ ↦ 1 := by
      ext t i j
      exact congrFun (congrFun (Matrix.nonsing_inv_mul (S t) (hS_pd t).det_pos.ne'.isUnit) i) j
    have h0 : J * S 0 + (S 0)⁻¹ * S' = 0 := (hev ▸ hinv_mul).unique (hasDerivAt_const 0 1)
    have hJS : J * S 0 = - ((S 0)⁻¹ * S') := eq_neg_of_add_eq_zero_left h0
    calc J = (J * S 0) * (S 0)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hS_pd 0).det_pos.ne'.isUnit,
            Matrix.mul_one]
      _ = - ((S 0)⁻¹ * S' * (S 0)⁻¹) := by rw [hJS, Matrix.neg_mul]
  have hS'_symm : S'ᵀ = S' := by
    let trCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
        map_smul' := Matrix.transpose_smul, cont := continuous_id.matrix_transpose }
    have htr_hd : HasDerivAt (trCLM ∘ S) (trCLM S') 0 :=
      HasFDerivAt.comp_hasDerivAt 0 trCLM.hasFDerivAt hS_hd
    have hev : (trCLM ∘ S) = S := by
      ext t i j
      have hsym := (hS_pd t).isHermitian.eq
      rw [conjTranspose_eq_transpose_of_trivial] at hsym
      exact congrFun (congrFun hsym i) j
    exact (hev ▸ htr_hd).unique hS_hd
  have hBC_hd : HasDerivAt (fun t : ℝ ↦ B + (2 * t) • C) ((2 : ℝ) • C) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) 0 := (hasDerivAt_id 0).const_mul (2 : ℝ)
    rw [mul_one] at h1; exact (h1.smul_const C).const_add B
  let F1 : ℝ → Matrix n n ℝ := fun t ↦ (S t)⁻¹ * (B + (2 * t) • C)
  have hprod_hd : HasDerivAt F1 (J * (B + (2 * (0 : ℝ)) • C) + (S 0)⁻¹ * ((2 : ℝ) • C)) 0 :=
    hSinv_hd.mul hBC_hd
  let trR : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ (1 / 2 : ℝ) * M.trace,
      map_add' := fun M₁ M₂ ↦ by simp [trace_add, mul_add],
      map_smul' := fun r M ↦ by simp [trace_smul]; ring,
      cont := by unfold Matrix.trace; fun_prop }
  have hfinal_hd : HasDerivAt (trR ∘ F1)
      (trR (J * (B + (2 * (0 : ℝ)) • C) + (S 0)⁻¹ * ((2 : ℝ) • C))) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 trR.hasFDerivAt hprod_hd
  refine ⟨_, hfinal_hd, ?_⟩
  change (1 / 2 : ℝ) * (J * (B + (2 * (0 : ℝ)) • C) + (S 0)⁻¹ * ((2 : ℝ) • C)).trace ≤
    L * (Hᵀ * H).trace
  simp only [mul_zero, zero_smul, add_zero, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, hJ_eq, ← hlyap]
  have hquad_tr : (-((S 0)⁻¹ * S' * (S 0)⁻¹) * (S 0 * S' + S' * S 0)).trace =
      - (2 * (S' * (S 0)⁻¹ * S').trace) := by
    have h1 : (S 0)⁻¹ * S' * (S 0)⁻¹ * (S 0 * S') = (S 0)⁻¹ * S' * S' := by
      calc (S 0)⁻¹ * S' * (S 0)⁻¹ * (S 0 * S')
          = (S 0)⁻¹ * S' * ((S 0)⁻¹ * S 0) * S' := by simp only [Matrix.mul_assoc]
        _ = (S 0)⁻¹ * S' * S' := by
            rw [Matrix.nonsing_inv_mul _ (hS_pd 0).det_pos.ne'.isUnit, Matrix.mul_one]
    have htr1' : ((S 0)⁻¹ * S' * (S 0)⁻¹ * (S 0 * S')).trace = (S' * (S 0)⁻¹ * S').trace := by
      rw [h1, Matrix.trace_mul_comm ((S 0)⁻¹ * S') S', Matrix.mul_assoc]
    have htr2' : ((S 0)⁻¹ * S' * (S 0)⁻¹ * (S' * S 0)).trace = (S' * (S 0)⁻¹ * S').trace := by
      calc ((S 0)⁻¹ * S' * (S 0)⁻¹ * (S' * S 0)).trace
          = (((S 0)⁻¹ * S' * (S 0)⁻¹ * S') * S 0).trace := by simp only [Matrix.mul_assoc]
        _ = (S 0 * ((S 0)⁻¹ * S' * (S 0)⁻¹ * S')).trace := Matrix.trace_mul_comm _ _
        _ = ((S 0 * (S 0)⁻¹) * S' * (S 0)⁻¹ * S').trace := by simp only [Matrix.mul_assoc]
        _ = (S' * (S 0)⁻¹ * S').trace := by
            rw [Matrix.mul_nonsing_inv _ (hS_pd 0).det_pos.ne'.isUnit, Matrix.one_mul]
    rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_add, Matrix.trace_add, htr1', htr2']
    ring
  have hpsd_quad : 0 ≤ (S' * (S 0)⁻¹ * S').trace := by
    have hpsd : (S'ᴴ * (S 0)⁻¹ * S').PosSemidef :=
      (hS_pd 0).inv.posSemidef.conjTranspose_mul_mul_same S'
    rw [conjTranspose_eq_transpose_of_trivial, hS'_symm] at hpsd
    exact hpsd.trace_nonneg
  have hC_bound : ((S 0)⁻¹ * C).trace ≤ L * (Hᵀ * H).trace := by
    have hA_pd : (ε • (1 : Matrix n n ℝ) + X * Xᵀ).PosDef :=
      (Matrix.PosDef.one.smul hε).add_posSemidef <| by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Matrix.posSemidef_self_mul_conjTranspose X
    have hle_Q0 : ε • (1 : Matrix n n ℝ) + X * Xᵀ ≤ Q 0 := by
      rw [Matrix.le_iff]
      have hsub : Q 0 - (ε • (1 : Matrix n n ℝ) + X * Xᵀ) = (X * Wᵀ) * (X * Wᵀ)ᵀ := by
        dsimp [Q]; simp only [zero_smul, add_zero, add_sub_cancel_left]
      rw [hsub, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    have hS0_le : (S 0)⁻¹ ≤ (CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ))⁻¹ :=
      posDef_inv_cfcSqrt_le_inv_cfcSqrt hA_pd hle_Q0
    have hX_le : Xᵀ * (S 0)⁻¹ * X ≤ L • (1 : Matrix m m ℝ) := by
      refine le_trans ?_ hspec
      rw [Matrix.le_iff] at hS0_le ⊢
      have hsub : Xᵀ * (CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ))⁻¹ * X - Xᵀ * (S 0)⁻¹ * X =
          Xᴴ * ((CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ))⁻¹ - (S 0)⁻¹) * X := by
        rw [conjTranspose_eq_transpose_of_trivial]; simp only [Matrix.sub_mul, Matrix.mul_sub]
      exact hsub ▸ hS0_le.conjTranspose_mul_mul_same X
    have htr_C : ((S 0)⁻¹ * C).trace = ((Xᵀ * (S 0)⁻¹ * X) * (Hᵀ * H)).trace := by
      dsimp [C]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc ((S 0)⁻¹ * (X * Hᵀ * (H * Xᵀ))).trace
          = (((S 0)⁻¹ * X * Hᵀ * H) * Xᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (Xᵀ * ((S 0)⁻¹ * X * Hᵀ * H)).trace := Matrix.trace_mul_comm _ _
        _ = ((Xᵀ * (S 0)⁻¹ * X) * (Hᵀ * H)).trace := by simp only [Matrix.mul_assoc]
    have hdiff_psd : (L • (1 : Matrix m m ℝ) - Xᵀ * (S 0)⁻¹ * X).PosSemidef :=
      Matrix.le_iff.mp hX_le
    have htr_nonneg : 0 ≤ ((L • (1 : Matrix m m ℝ) - Xᵀ * (S 0)⁻¹ * X) * (Hᵀ * H)).trace := by
      have hcyc : ((L • (1 : Matrix m m ℝ) - Xᵀ * (S 0)⁻¹ * X) * (Hᵀ * H)).trace =
          (H * (L • (1 : Matrix m m ℝ) - Xᵀ * (S 0)⁻¹ * X) * Hᴴ).trace := by
        rw [conjTranspose_eq_transpose_of_trivial,
          ← Matrix.mul_assoc (L • (1 : Matrix m m ℝ) - Xᵀ * (S 0)⁻¹ * X) Hᵀ H,
          Matrix.trace_mul_comm _ H, ← Matrix.mul_assoc]
      rw [hcyc]
      exact (hdiff_psd.mul_mul_conjTranspose_same H).trace_nonneg
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg] at htr_nonneg
    rw [htr_C]; exact htr_nonneg
  rw [hquad_tr]; linarith

private lemma lipschitz_grad_of_convex_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {R : E → ℝ} {G₀ : E → E} {L : ℝ}
    (hR_grad : ∀ x : E, HasFDerivAt R (innerSL ℝ (G₀ x)) x)
    {g : ℕ → E → ℝ} {G : ℕ → E → E}
    (hg_conv : ∀ k, ConvexOn ℝ Set.univ (g k))
    (hg_grad : ∀ k x, HasFDerivAt (g k) (innerSL ℝ (G k x)) x)
    (hG_zero : ∀ k, G k 0 = 0)
    (hG_lip : ∀ k x y, ‖G k x - G k y‖ ≤ L * ‖x - y‖)
    (hg_lim : ∀ x, Tendsto (fun k ↦ g k x) atTop (nhds (R x)))
    (x y : E) :
    ‖G₀ x - G₀ y‖ ≤ L * ‖x - y‖ := by
  have hmem_x : ∀ k, G k x ∈ Metric.closedBall (0 : E) (L * ‖x‖) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; simpa [hG_zero k] using hG_lip k x 0
  have hmem_y : ∀ k, G k y ∈ Metric.closedBall (0 : E) (L * ‖y‖) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; simpa [hG_zero k] using hG_lip k y 0
  have hcomp : IsCompact (Metric.closedBall (0 : E) (L * ‖x‖) ×ˢ
      Metric.closedBall (0 : E) (L * ‖y‖)) :=
    (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)
  obtain ⟨⟨gx, gy⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (x := fun k ↦ (G k x, G k y)) fun k ↦ ⟨hmem_x k, hmem_y k⟩
  have hgx_lim : Tendsto (fun k ↦ G (φ k) x) atTop (nhds gx) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hgy_lim : Tendsto (fun k ↦ G (φ k) y) atTop (nhds gy) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hsub_eq : ∀ {z gz : E}, Tendsto (fun k ↦ G (φ k) z) atTop (nhds gz) → gz = G₀ z := by
    intro z gz hgz_lim
    have hsub : ∀ w : E, R z + inner ℝ gz (w - z) ≤ R w := fun w ↦ by
      have hineq : ∀ k, g (φ k) z + inner ℝ (G (φ k) z) (w - z) ≤ g (φ k) w := fun k ↦
        (hg_conv (φ k)).add_inner_le_of_hasFDerivAt (hg_grad (φ k) z) w
      have h1 : Tendsto (fun k ↦ g (φ k) z + inner ℝ (G (φ k) z) (w - z)) atTop
          (nhds (R z + inner ℝ gz (w - z))) :=
        ((hg_lim z).comp hφ_mono.tendsto_atTop).add
          (Filter.Tendsto.inner hgz_lim tendsto_const_nhds)
      have h2 : Tendsto (fun k ↦ g (φ k) w) atTop (nhds (R w)) :=
        (hg_lim w).comp hφ_mono.tendsto_atTop
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall hineq)
    have hle_all : ∀ u : E, inner ℝ gz u ≤ inner ℝ (G₀ z) u := fun u ↦ by
      let γ : ℝ → E := fun t ↦ z + t • u
      have hγ : HasDerivAt γ u 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t • u) ((1 : ℝ) • u) 0 := (hasDerivAt_id 0).smul_const u
        rw [one_smul] at h1; exact h1.const_add z
      have hz0 : γ 0 = z := by simp [γ]
      have hRz : HasFDerivAt R (innerSL ℝ (G₀ z)) (γ 0) := hz0.symm ▸ hR_grad z
      have hR_deriv : HasDerivAt (R ∘ γ) (inner ℝ (G₀ z) u) 0 :=
        HasFDerivAt.comp_hasDerivAt 0 hRz hγ
      by_contra hgt
      push Not at hgt
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * ((R ∘ γ) (0 + t) - R z)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (inner ℝ (G₀ z) u)) := by
        refine hR_deriv.tendsto_slope_zero_right.congr fun t ↦ ?_
        simp only [smul_eq_mul, Function.comp_apply, hz0]
      have hev := hlim.eventually (gt_mem_nhds hgt)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have ht_pos : 0 < δ / 2 := half_pos hδ
      have ht_dist : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith
      have hsl : (δ / 2)⁻¹ * ((R ∘ γ) (0 + δ / 2) - R z) < inner ℝ gz u := hball ht_dist ht_pos
      have hs := hsub (z + (δ / 2) • u)
      rw [add_sub_cancel_left, inner_smul_right] at hs
      have hge : inner ℝ gz u ≤ (δ / 2)⁻¹ * ((R ∘ γ) (0 + δ / 2) - R z) := by
        have hγ_eval : (R ∘ γ) (0 + δ / 2) = R (z + (δ / 2) • u) := by simp [γ]
        rw [hγ_eval]
        have hsub_ge : (δ / 2) * inner ℝ gz u ≤ R (z + (δ / 2) • u) - R z := by linarith
        calc inner ℝ gz u = (δ / 2)⁻¹ * ((δ / 2) * inner ℝ gz u) := by
              rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
          _ ≤ (δ / 2)⁻¹ * (R (z + (δ / 2) • u) - R z) :=
              mul_le_mul_of_nonneg_left hsub_ge (inv_nonneg.mpr ht_pos.le)
      linarith
    have hself := hle_all (gz - G₀ z)
    have hdiff : inner ℝ (gz - G₀ z) (gz - G₀ z) ≤ 0 := by rw [inner_sub_left]; linarith
    rw [real_inner_self_eq_norm_sq] at hdiff
    have hn0 : ‖gz - G₀ z‖ = 0 := by nlinarith [norm_nonneg (gz - G₀ z)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  rw [← hsub_eq hgx_lim, ← hsub_eq hgy_lim]
  exact le_of_tendsto ((hgx_lim.sub hgy_lim).norm) (Eventually.of_forall fun k ↦ hG_lip (φ k) x y)

private lemma regConcat_sub_coupledReg_le {n m c : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (X : Matrix n m ℝ) {ε : ℝ} (hε : 0 < ε) (W : Matrix c m ℝ) :
    |concatNuclearFun (Matrix.fromCols (Real.sqrt ε • (1 : Matrix n n ℝ)) X) (X * Wᵀ) -
        coupledReg X (fun N : Matrix c m ℝ ↦ X * Nᵀ) W| ≤
      Fintype.card n * Real.sqrt ε := by
  let E_mat : Matrix n ((n ⊕ m) ⊕ c) ℝ :=
    Matrix.fromCols (Matrix.fromCols (Real.sqrt ε • (1 : Matrix n n ℝ)) (0 : Matrix n m ℝ))
      (0 : Matrix n c ℝ)
  let M_mat : Matrix n ((n ⊕ m) ⊕ c) ℝ :=
    Matrix.fromCols (Matrix.fromCols (0 : Matrix n n ℝ) X) (X * Wᵀ)
  have hsum : Matrix.fromCols (Matrix.fromCols (Real.sqrt ε • (1 : Matrix n n ℝ)) X) (X * Wᵀ) =
      E_mat + M_mat := by
    ext i ((j | j) | k) <;> simp [E_mat, M_mat]
  have hM_eq : Matrix.nuclearNorm M_mat = coupledReg X (fun N : Matrix c m ℝ ↦ X * Nᵀ) W := by
    rw [coupledReg_def, concatNuclearFun_def,
      nuclearNorm_eq_trace_psdSqrt_mul_transpose M_mat,
      nuclearNorm_eq_trace_psdSqrt_mul_transpose (Matrix.fromCols X (X * Wᵀ))]
    congr 2; ext i j; simp [M_mat, Matrix.mul_apply, Fintype.sum_sum_type]
  have hE_eq : Matrix.nuclearNorm E_mat = Fintype.card n * Real.sqrt ε := by
    have heq_psd : psdSqrt (E_mat * E_matᵀ) = CFC.sqrt (E_mat * E_matᵀ) := by
      rw [psdSqrt_def]
    rw [nuclearNorm_eq_trace_psdSqrt_mul_transpose E_mat, heq_psd]
    have hEEt : E_mat * E_matᵀ = ε • (1 : Matrix n n ℝ) := by
      rw [fromCols_mul_transpose, fromCols_mul_transpose, Matrix.zero_mul, Matrix.zero_mul,
        add_zero, add_zero, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm,
        Matrix.mul_one, Real.mul_self_sqrt hε.le]
    have hsqrt_E : CFC.sqrt (ε • (1 : Matrix n n ℝ)) = Real.sqrt ε • (1 : Matrix n n ℝ) := by
      apply CFC.sqrt_unique
      · rw [smul_mul_smul_comm, mul_one, Real.mul_self_sqrt hε.le]
      · rw [Matrix.nonneg_iff_posSemidef]; exact Matrix.PosSemidef.one.smul (Real.sqrt_nonneg ε)
    rw [hEEt, hsqrt_E, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]
  rw [concatNuclearFun_def, hsum, ← hM_eq, ← hE_eq, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [Matrix.nuclearNorm_add_le E_mat M_mat]
  · have h := Matrix.nuclearNorm_add_le (-E_mat) (E_mat + M_mat)
    rw [neg_add_cancel_left, Matrix.nuclearNorm_neg] at h; linarith

private def toEuc {p q : Type*} (M : Matrix p q ℝ) : EuclideanSpace ℝ (p × q) :=
  WithLp.toLp 2 fun ij : p × q ↦ M ij.1 ij.2

private def fromEuc {p q : Type*} (v : EuclideanSpace ℝ (p × q)) : Matrix p q ℝ :=
  Matrix.of fun i j ↦ v.ofLp (i, j)

private lemma fromEuc_toEuc {p q : Type*} (M : Matrix p q ℝ) : fromEuc (toEuc M) = M := by
  ext i j; rfl

private lemma toEuc_fromEuc {p q : Type*} (v : EuclideanSpace ℝ (p × q)) :
    toEuc (fromEuc v) = v := by
  ext ⟨i, j⟩; rfl

private lemma toEuc_norm {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) :
    open scoped Matrix.Norms.Frobenius in ‖toEuc M‖ = ‖M‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← Matrix.frobeniusBilin_self_eq_norm_sq]
  simp only [toEuc, Matrix.frobeniusBilin_apply, Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sq (M i j)

private lemma toEuc_inner {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) :
    open scoped Matrix.Norms.Frobenius in inner ℝ (toEuc A) (toEuc B) = inner ℝ A B := by
  open scoped Matrix.Norms.Frobenius in
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_prod_type,
    Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma hasGradientAt_iff_hasFDerivAt_fromEuc {p q : Type*} [Fintype p] [Fintype q]
    {R : Matrix p q ℝ → ℝ} {G₀ M : Matrix p q ℝ} :
    open scoped Matrix.Norms.Frobenius in
    HasGradientAt R G₀ M ↔
      HasFDerivAt (R ∘ fromEuc) (innerSL ℝ (toEuc G₀)) (toEuc M) := by
  open scoped Matrix.Norms.Frobenius in
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := @hasFDerivAt_iff_isLittleO ℝ _ (Matrix p q ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ R
    ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) G₀) M
  rw [h1, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff, Asymptotics.isLittleO_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hcont_from : Continuous (fromEuc : EuclideanSpace ℝ (p × q) → Matrix p q ℝ) :=
      continuous_matrix fun i j ↦ PiLp.continuous_apply 2 _ (i, j)
    have htend : Tendsto fromEuc (nhds (toEuc M)) (nhds M) := by
      have ht := hcont_from.tendsto (toEuc M)
      rwa [fromEuc_toEuc] at ht
    filter_upwards [htend.eventually (h hε)] with v hv
    have hsub : toEuc (fromEuc v - M) = v - toEuc M := by ext ⟨_, _⟩; rfl
    have hnorm : ‖fromEuc v - M‖ = ‖v - toEuc M‖ := by rw [← toEuc_norm, hsub]
    have hin : ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) G₀) (fromEuc v - M) =
        (innerSL ℝ (toEuc G₀)) (v - toEuc M) := by
      rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, ← hsub, toEuc_inner]
    change ‖R (fromEuc v) - R M -
        ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) G₀) (fromEuc v - M)‖ ≤
      ε * ‖fromEuc v - M‖ at hv
    simpa only [Function.comp_apply, fromEuc_toEuc, hin, hnorm] using hv
  · have hcont_to : Continuous (toEuc : Matrix p q ℝ → EuclideanSpace ℝ (p × q)) :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun ij ↦ (continuous_apply ij.2).comp (continuous_apply ij.1))
    filter_upwards [(hcont_to.tendsto M).eventually (h hε)] with N hN
    have hsub : toEuc N - toEuc M = toEuc (N - M) := by ext ⟨_, _⟩; rfl
    have hnorm : ‖toEuc N - toEuc M‖ = ‖N - M‖ := by rw [hsub, toEuc_norm]
    have hin : (innerSL ℝ (toEuc G₀)) (toEuc N - toEuc M) =
        ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) G₀) (N - M) := by
      rw [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, hsub, toEuc_inner]
    change ‖R (fromEuc (toEuc N)) - R M - (innerSL ℝ (toEuc G₀)) (toEuc N - toEuc M)‖ ≤
      ε * ‖toEuc N - toEuc M‖ at hN
    rwa [fromEuc_toEuc, hin, hnorm] at hN

private lemma hasLipschitzGrad_matrix_of_grad_and_lip {p q : Type*} [Fintype p] [Fintype q]
    {L : ℝ} {R : Matrix p q ℝ → ℝ} {G : Matrix p q ℝ → Matrix p q ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ M : Matrix p q ℝ, open scoped Matrix.Norms.Frobenius in HasGradientAt R (G M) M)
    (hlip : ∀ M₁ M₂ : Matrix p q ℝ,
      open scoped Matrix.Norms.Frobenius in ‖G M₁ - G M₂‖ ≤ L * ‖M₁ - M₂‖) :
    open scoped Matrix.Norms.Frobenius in TauCeti.HasLipschitzGrad L R G := by
  open scoped Matrix.Norms.Frobenius in
  refine (@TauCeti.hasLipschitzGrad_iff (Matrix p q ℝ) _
      Matrix.frobeniusInnerProductSpace L R G).mpr
    ⟨hL, fun M ↦ ?_, hlip⟩
  have hg := hasGradientAt_iff_hasFDerivAt.mp (hgrad M)
  have h1 := @hasFDerivAt_iff_isLittleO ℝ _ (Matrix p q ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ R
    ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) (G M)) M
  have h2 := @hasFDerivAt_iff_isLittleO ℝ _ (Matrix p q ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ R
    ((@innerSL ℝ (Matrix p q ℝ) _ _ Matrix.frobeniusInnerProductSpace) (G M)) M
  exact h2.mpr ((h1.mp hg).congr_left fun _ ↦ rfl)

private lemma contDiff_one_matrix_of_lipschitz_grad {p q : Type*} [Fintype p] [Fintype q]
    {L : NNReal} {R : Matrix p q ℝ → ℝ} {G : Matrix p q ℝ → Matrix p q ℝ}
    (hgrad : ∀ M : Matrix p q ℝ, open scoped Matrix.Norms.Frobenius in HasGradientAt R (G M) M)
    (hlip : open scoped Matrix.Norms.Frobenius in LipschitzWith L G) :
    open scoped Matrix.Norms.Frobenius in ContDiff ℝ 1 R := by
  open scoped Matrix.Norms.Frobenius in
  let toEucCLM : Matrix p q ℝ →L[ℝ] EuclideanSpace ℝ (p × q) :=
    { toFun := toEuc, map_add' := fun _ _ ↦ by ext ⟨_, _⟩; rfl,
      map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; rfl,
      cont := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun ij ↦ (continuous_apply ij.2).comp (continuous_apply ij.1)) }
  have hcd_euc : ContDiff ℝ 1 (R ∘ fromEuc) := by
    rw [contDiff_one_iff_fderiv]
    have hfd_at : ∀ v : EuclideanSpace ℝ (p × q),
        HasFDerivAt (R ∘ fromEuc) (innerSL ℝ (toEuc (G (fromEuc v)))) v := fun v ↦ by
      have hg := hasGradientAt_iff_hasFDerivAt_fromEuc.mp (hgrad (fromEuc v))
      rwa [toEuc_fromEuc] at hg
    refine ⟨fun v ↦ (hfd_at v).differentiableAt, ?_⟩
    have hfd_eq : fderiv ℝ (R ∘ fromEuc) = fun v ↦ innerSL ℝ (toEuc (G (fromEuc v))) := by
      ext v w; exact congrArg (fun T : EuclideanSpace ℝ (p × q) →L[ℝ] ℝ ↦ T w) (hfd_at v).fderiv
    rw [hfd_eq]
    have hcont_from : Continuous (fromEuc : EuclideanSpace ℝ (p × q) → Matrix p q ℝ) :=
      continuous_matrix fun i j ↦ PiLp.continuous_apply 2 _ (i, j)
    exact (innerSL ℝ).continuous.comp (toEucCLM.continuous.comp (hlip.continuous.comp hcont_from))
  have hR_eq : R = (R ∘ fromEuc) ∘ toEucCLM := by
    ext M; change R M = R (fromEuc (toEuc M)); rw [fromEuc_toEuc]
  rw [hR_eq]
  exact hcd_euc.comp toEucCLM.contDiff

private lemma regConcat_lipschitz_grad_euc {n m c : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (X : Matrix n m ℝ) {ε L : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hspec : Xᵀ * (CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ))⁻¹ * X ≤ L • (1 : Matrix m m ℝ)) :
    let Xε : Matrix n (n ⊕ m) ℝ := Matrix.fromCols (Real.sqrt ε • (1 : Matrix n n ℝ)) X
    let g_euc : EuclideanSpace ℝ (c × m) → ℝ := fun v ↦ concatNuclearFun Xε (X * (fromEuc v)ᵀ)
    let G_euc : EuclideanSpace ℝ (c × m) → EuclideanSpace ℝ (c × m) := fun v ↦
      toEuc ((fromEuc v) * Xᵀ *
        (CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ +
          (X * (fromEuc v)ᵀ) * (X * (fromEuc v)ᵀ)ᵀ))⁻¹ * X)
    ConvexOn ℝ Set.univ g_euc ∧
      (∀ v, HasFDerivAt g_euc (innerSL ℝ (G_euc v)) v) ∧
      G_euc 0 = 0 ∧
      (∀ v₁ v₂, ‖G_euc v₁ - G_euc v₂‖ ≤ L * ‖v₁ - v₂‖) := by
  intro Xε g_euc G_euc
  have hXε_gram : Xε * Xεᵀ = ε • (1 : Matrix n n ℝ) + X * Xᵀ := by
    rw [fromCols_mul_transpose]
    have h1 : (Real.sqrt ε • (1 : Matrix n n ℝ)) * (Real.sqrt ε • (1 : Matrix n n ℝ))ᵀ =
        ε • (1 : Matrix n n ℝ) := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, Matrix.mul_one,
        Real.mul_self_sqrt hε.le]
    rw [h1]
  have hXε_pd : (Xε * Xεᵀ).PosDef := by
    rw [hXε_gram]
    refine (Matrix.PosDef.one.smul hε).add_posSemidef ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose X
  have hXε_rank : Xε.rank = Fintype.card n := by
    apply le_antisymm Xε.rank_le_card_height
    have h1 : (1 : Matrix n n ℝ).rank = Fintype.card n := Matrix.rank_one
    have hmul : (Xε * Xεᵀ) * (Xε * Xεᵀ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hXε_pd.det_pos.ne'.isUnit
    calc Fintype.card n = ((Xε * Xεᵀ) * (Xε * Xεᵀ)⁻¹).rank := by rw [hmul, h1]
      _ ≤ (Xε * Xεᵀ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Xε.rank := Matrix.rank_mul_le_left Xε Xεᵀ
  let linX_euc : EuclideanSpace ℝ (c × m) →L[ℝ] Matrix n c ℝ :=
    { toFun := fun v ↦ X * (fromEuc v)ᵀ
      map_add' := fun v₁ v₂ ↦ by
        have h : fromEuc (v₁ + v₂) = fromEuc v₁ + fromEuc v₂ := by ext _ _; rfl
        rw [h, Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun r v ↦ by
        have h : fromEuc (r • v) = r • fromEuc v := by ext _ _; rfl
        rw [h, Matrix.transpose_smul, Matrix.mul_smul]; rfl
      cont := continuous_const.matrix_mul
        ((continuous_matrix fun i j ↦ PiLp.continuous_apply 2 _ (i, j)).matrix_transpose) }
  have hg_conv : ConvexOn ℝ Set.univ g_euc := by
    have hconv_mat : ConvexOn ℝ Set.univ (fun W : Matrix c m ℝ ↦ concatNuclearFun Xε (X * Wᵀ)) :=
      convexOn_coupledReg_of_linearMap Xε
        { toFun := fun W ↦ X * Wᵀ,
          map_add' := fun _ _ ↦ by rw [Matrix.transpose_add, Matrix.mul_add],
          map_smul' := fun _ _ ↦ by rw [Matrix.transpose_smul, Matrix.mul_smul]; rfl }
    refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : fromEuc (a • v₁ + b • v₂) = a • fromEuc v₁ + b • fromEuc v₂ := by ext _ _; rfl
    simpa only [g_euc, hlin] using hconv_mat.2 (mem_univ _) (mem_univ _) ha hb hab
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g_euc := by
    open scoped Matrix.Norms.Frobenius in
    have hcd_ξ : ContDiff ℝ (⊤ : ℕ∞) (concatNuclearFun (c := c) Xε) :=
      contDiff_concatNuclearFun_of_rank_eq (c := c) hXε_rank
    let linX_frob : EuclideanSpace ℝ (c × m) →L[ℝ] Matrix n c ℝ :=
      { toFun := linX_euc, map_add' := linX_euc.map_add, map_smul' := linX_euc.map_smul,
        cont := linX_euc.cont }
    exact hcd_ξ.comp linX_frob.contDiff
  have hg_grad : ∀ v : EuclideanSpace ℝ (c × m), HasFDerivAt g_euc (innerSL ℝ (G_euc v)) v :=
    fun v ↦ by
      let W : Matrix c m ℝ := fromEuc v
      let G_mat : Matrix c m ℝ → Matrix c m ℝ := fun M ↦
        M * Xᵀ * (CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ + (X * Mᵀ) * (X * Mᵀ)ᵀ))⁻¹ * X
      have hgrad_ξ := hasGradientAt_iff_hasFDerivAt_fromEuc.mp
        (hasGradientAt_concatNuclearFun_of_rank_eq (c := c) hXε_rank (X * Wᵀ))
      rw [hXε_gram] at hgrad_ξ
      let map_euc : EuclideanSpace ℝ (c × m) →L[ℝ] EuclideanSpace ℝ (n × c) :=
        { toFun := fun u ↦ toEuc (X * (fromEuc u)ᵀ)
          map_add' := fun u₁ u₂ ↦ by
            have h : fromEuc (u₁ + u₂) = fromEuc u₁ + fromEuc u₂ := by ext _ _; rfl
            rw [h, Matrix.transpose_add, Matrix.mul_add]; ext ⟨_, _⟩; rfl
          map_smul' := fun r u ↦ by
            have h : fromEuc (r • u) = r • fromEuc u := by ext _ _; rfl
            rw [h, Matrix.transpose_smul, Matrix.mul_smul]; ext ⟨_, _⟩; rfl
          cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ij ↦ by
            change Continuous fun a ↦ (linX_euc a) ij.1 ij.2
            exact ((continuous_apply ij.2).comp (continuous_apply ij.1)).comp
              linX_euc.continuous }
      have hcomp := hgrad_ξ.comp v map_euc.hasFDerivAt
      have hfn_g : ((concatNuclearFun (c := c) Xε) ∘ fromEuc) ∘ map_euc = g_euc := by
        ext u; change concatNuclearFun Xε (fromEuc (toEuc (X * (fromEuc u)ᵀ))) = _
        rw [fromEuc_toEuc]
      rw [hfn_g] at hcomp
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      let Δ : Matrix c m ℝ := fromEuc u
      let S₀ : Matrix n n ℝ :=
        CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ + (X * Wᵀ) * (X * Wᵀ)ᵀ)
      have hQ_pd : (ε • (1 : Matrix n n ℝ) + X * Xᵀ + (X * Wᵀ) * (X * Wᵀ)ᵀ).PosDef := by
        rw [← hXε_gram]
        refine hXε_pd.add_posSemidef ?_
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Matrix.posSemidef_self_mul_conjTranspose _
      have hS₀_pd : S₀.PosDef := by
        have hpsd : S₀.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
        rw [hpsd.posDef_iff_isUnit]
        exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self _ hQ_pd.posSemidef.nonneg) ▸
          hQ_pd.isUnit)).1
      have hS₀_inv_symm : S₀⁻¹ᵀ = S₀⁻¹ := by
        rw [Matrix.transpose_nonsing_inv]; congr 1
        simpa only [conjTranspose_eq_transpose_of_trivial] using hS₀_pd.isHermitian.eq
      change inner ℝ (toEuc (S₀⁻¹ * (X * Wᵀ))) (toEuc (X * Δᵀ)) =
        inner ℝ (toEuc (W * Xᵀ * S₀⁻¹ * X)) u
      have hu_eq : u = toEuc Δ := (toEuc_fromEuc u).symm
      rw [hu_eq, toEuc_inner, toEuc_inner]
      open scoped Matrix.Norms.Frobenius in
      have hlhs : inner ℝ (S₀⁻¹ * (X * Wᵀ)) (X * Δᵀ) =
          ((S₀⁻¹ * (X * Wᵀ))ᵀ * (X * Δᵀ)).trace := by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace, Matrix.diag_apply,
          Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_comm
      have hrhs : inner ℝ (W * Xᵀ * S₀⁻¹ * X) Δ =
          ((W * Xᵀ * S₀⁻¹ * X)ᵀ * Δ).trace := by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace, Matrix.diag_apply,
          Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_comm
      rw [hlhs, hrhs]
      calc ((S₀⁻¹ * (X * Wᵀ))ᵀ * (X * Δᵀ)).trace
          = ((W * Xᵀ * S₀⁻¹ * X) * Δᵀ).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                hS₀_inv_symm]
              simp only [Matrix.mul_assoc]
        _ = (((W * Xᵀ * S₀⁻¹ * X) * Δᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (Δ * (W * Xᵀ * S₀⁻¹ * X)ᵀ).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = ((W * Xᵀ * S₀⁻¹ * X)ᵀ * Δ).trace := Matrix.trace_mul_comm _ _
  have hG_zero : G_euc 0 = 0 := by
    have h0 : (fromEuc (0 : EuclideanSpace ℝ (c × m)) : Matrix c m ℝ) = 0 := by ext _ _; rfl
    ext ⟨i, j⟩; simp [G_euc, toEuc, h0]
  have hG_diff : Differentiable ℝ G_euc := by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
    let Q_euc : EuclideanSpace ℝ (c × m) → Matrix n n ℝ :=
      fun v ↦ ε • (1 : Matrix n n ℝ) + X * Xᵀ + (X * (fromEuc v)ᵀ) * (X * (fromEuc v)ᵀ)ᵀ
    let projN : n → n → Matrix n n ℝ →L[ℝ] ℝ := fun a b ↦
      { toFun := fun A ↦ A a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := (continuous_apply b).comp (continuous_apply a) }
    let coordE : c × m → EuclideanSpace ℝ (c × m) →L[ℝ] ℝ := fun ij ↦
      { toFun := fun v ↦ v.ofLp ij, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := PiLp.continuous_apply 2 _ ij }
    have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) Q_euc := by
      let toL2 : (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
        { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          cont := continuous_matrix fun a b ↦ (continuous_apply b).comp (continuous_apply a) }
      have hpi_Q : ContDiff ℝ (⊤ : ℕ∞)
          (fun v : EuclideanSpace ℝ (c × m) ↦ fun a b : n ↦ Q_euc v a b) := by
        refine contDiff_pi.2 fun a ↦ contDiff_pi.2 fun b ↦ ?_
        simp only [Q_euc, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, fromEuc,
          Matrix.of_apply]
        refine contDiff_const.add <| ContDiff.sum fun k _ ↦ ContDiff.mul ?_ ?_
        · exact ContDiff.sum fun j _ ↦ contDiff_const.mul
            (coordE (k, j)).contDiff
        · exact ContDiff.sum fun j _ ↦ contDiff_const.mul
            (coordE (k, j)).contDiff
      exact toL2.contDiff.comp hpi_Q
    have hQ_pd : ∀ v, (Q_euc v).PosDef := fun v ↦ by
      change (ε • (1 : Matrix n n ℝ) + X * Xᵀ + (X * (fromEuc v)ᵀ) * (X * (fromEuc v)ᵀ)ᵀ).PosDef
      rw [← hXε_gram]
      refine hXε_pd.add_posSemidef ?_
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    have hsqrt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v ↦ CFC.sqrt (Q_euc v)) :=
      (Matrix.contDiffOn_sqrt (n := n) (𝕜 := ℝ)).comp_contDiff hQ_cd hQ_pd
    have hS_pd : ∀ v, (CFC.sqrt (Q_euc v)).PosDef := fun v ↦ by
      have hpsd : (CFC.sqrt (Q_euc v)).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      rw [hpsd.posDef_iff_isUnit]
      exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self _ (hQ_pd v).posSemidef.nonneg) ▸
        (hQ_pd v).isUnit)).1
    have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun P : Matrix n n ℝ ↦ P⁻¹) {P | IsUnit P} := by
      intro P₀ hP₀
      have hcd := contDiffAt_ringInverse ℝ (n := (⊤ : ℕ∞ω)) hP₀.unit
      rw [IsUnit.unit_spec hP₀] at hcd
      exact ((hcd.of_le le_top).congr_of_eventuallyEq
        (Eventually.of_forall fun P ↦ Matrix.nonsing_inv_eq_ringInverse P)).contDiffWithinAt
    have hSinv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v ↦ (CFC.sqrt (Q_euc v))⁻¹) :=
      hinv_cd.comp_contDiff hsqrt_cd fun v ↦ (hS_pd v).isUnit
    let toLpCLM : (c × m → ℝ) →L[ℝ] EuclideanSpace ℝ (c × m) :=
      { toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := PiLp.continuous_toLp 2 _ }
    have hpi_G : ContDiff ℝ (⊤ : ℕ∞)
        (fun v : EuclideanSpace ℝ (c × m) ↦ fun ij : c × m ↦ (G_euc v).ofLp ij) := by
      refine contDiff_pi.2 fun ⟨i, j⟩ ↦ ?_
      simp only [G_euc, toEuc, fromEuc, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine ContDiff.sum fun b _ ↦ ContDiff.mul ?_ contDiff_const
      refine ContDiff.sum fun a _ ↦ ContDiff.mul ?_ ((projN a b).contDiff.comp hSinv_cd)
      exact ContDiff.sum fun k _ ↦ (coordE (i, k)).contDiff.mul contDiff_const
    exact (toLpCLM.contDiff.comp hpi_G).differentiable (by decide)
  have hnorm_fderiv : ∀ v : EuclideanSpace ℝ (c × m), ‖fderiv ℝ G_euc v‖ ≤ L := fun v ↦ by
    have hg_cd2 : ContDiff ℝ 2 g_euc := hg_cd.of_le (by decide)
    obtain ⟨hsymm, hnn⟩ := fderiv_grad_symm_and_nonneg hg_cd2 hg_conv hg_grad hG_diff v
    refine opNorm_le_of_symm_quad_bounds (fderiv ℝ G_euc v) hL hsymm hnn fun u ↦ ?_
    let W : Matrix c m ℝ := fromEuc v
    let H : Matrix c m ℝ := fromEuc u
    obtain ⟨d, hd_deriv, hd_le⟩ := trace_1d_deriv_le X hε W H hspec
    let γ : ℝ → EuclideanSpace ℝ (c × m) := fun t ↦ v + t • u
    have hγ : HasDerivAt γ u 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • u) ((1 : ℝ) • u) 0 := (hasDerivAt_id 0).smul_const u
      rw [one_smul] at h1; exact h1.const_add v
    have hx0 : γ 0 = v := by simp [γ]
    have hGv : HasFDerivAt G_euc (fderiv ℝ G_euc v) (γ 0) := hx0.symm ▸ (hG_diff v).hasFDerivAt
    have hGγ : HasDerivAt (G_euc ∘ γ) (fderiv ℝ G_euc v u) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hGv hγ
    let L_u : EuclideanSpace ℝ (c × m) →L[ℝ] ℝ := innerSL ℝ u
    have hφ1 : HasDerivAt (L_u ∘ (G_euc ∘ γ)) (L_u (fderiv ℝ G_euc v u)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 L_u.hasFDerivAt hGγ
    have hfn_eq : (L_u ∘ (G_euc ∘ γ)) = fun t : ℝ ↦ (1 / 2 : ℝ) *
        ((CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ + (X * (W + t • H)ᵀ) * (X * (W + t • H)ᵀ)ᵀ))⁻¹ *
          (((X * Wᵀ) * (X * Hᵀ)ᵀ + (X * Hᵀ) * (X * Wᵀ)ᵀ) +
            (2 * t) • ((X * Hᵀ) * (X * Hᵀ)ᵀ))).trace := by
      ext t
      have hfrom_γ : fromEuc (γ t) = W + t • H := by ext _ _; rfl
      let S_t :=
        CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ + (X * (W + t • H)ᵀ) * (X * (W + t • H)ᵀ)ᵀ)
      have hQt_pd :
          (ε • (1 : Matrix n n ℝ) + X * Xᵀ + (X * (W + t • H)ᵀ) * (X * (W + t • H)ᵀ)ᵀ).PosDef := by
        rw [← hXε_gram]
        refine hXε_pd.add_posSemidef ?_
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Matrix.posSemidef_self_mul_conjTranspose _
      have hSt_pd : S_t.PosDef := by
        have hpsd : S_t.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
        rw [hpsd.posDef_iff_isUnit]
        exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self _ hQt_pd.posSemidef.nonneg) ▸
          hQt_pd.isUnit)).1
      have hSinv_symm : S_t⁻¹ᵀ = S_t⁻¹ := by
        rw [Matrix.transpose_nonsing_inv]; congr 1
        simpa only [conjTranspose_eq_transpose_of_trivial] using hSt_pd.isHermitian.eq
      change inner ℝ u (G_euc (γ t)) = _
      have hu_eq : u = toEuc H := (toEuc_fromEuc u).symm
      have hG_eq : G_euc (γ t) = toEuc ((W + t • H) * Xᵀ * S_t⁻¹ * X) := by
        dsimp [G_euc, S_t]; rw [hfrom_γ]
      rw [real_inner_comm (G_euc (γ t)) u, hG_eq, hu_eq, toEuc_inner]
      open scoped Matrix.Norms.Frobenius in
      have hin : inner ℝ ((W + t • H) * Xᵀ * S_t⁻¹ * X) H =
          (((W + t • H) * Xᵀ * S_t⁻¹ * X)ᵀ * H).trace := by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace, Matrix.diag_apply,
          Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_comm
      have h1 : (((W + t • H) * Xᵀ * S_t⁻¹ * X)ᵀ * H).trace =
          (S_t⁻¹ * ((X * (W + t • H)ᵀ) * (X * Hᵀ)ᵀ)).trace := by
        calc (((W + t • H) * Xᵀ * S_t⁻¹ * X)ᵀ * H).trace
            = ((Xᵀ * S_t⁻¹) * (X * (W + t • H)ᵀ * H)).trace := by
                rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
                  Matrix.transpose_transpose, hSinv_symm]
                simp only [Matrix.mul_assoc]
          _ = ((X * (W + t • H)ᵀ * H) * (Xᵀ * S_t⁻¹)).trace := Matrix.trace_mul_comm _ _
          _ = (((X * (W + t • H)ᵀ) * (H * Xᵀ)) * S_t⁻¹).trace := by simp only [Matrix.mul_assoc]
          _ = (S_t⁻¹ * ((X * (W + t • H)ᵀ) * (X * Hᵀ)ᵀ)).trace := by
                rw [Matrix.trace_mul_comm _ S_t⁻¹, Matrix.transpose_mul, Matrix.transpose_transpose]
      have h2 : (S_t⁻¹ * ((X * Hᵀ) * (X * (W + t • H)ᵀ)ᵀ)).trace =
          (S_t⁻¹ * ((X * (W + t • H)ᵀ) * (X * Hᵀ)ᵀ)).trace := by
        calc (S_t⁻¹ * ((X * Hᵀ) * (X * (W + t • H)ᵀ)ᵀ)).trace
            = ((S_t⁻¹ * ((X * Hᵀ) * (X * (W + t • H)ᵀ)ᵀ))ᵀ).trace :=
                (Matrix.trace_transpose _).symm
          _ = (((X * (W + t • H)ᵀ) * (X * Hᵀ)ᵀ) * S_t⁻¹).trace := by
                rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                  hSinv_symm, Matrix.mul_assoc]
          _ = (S_t⁻¹ * ((X * (W + t • H)ᵀ) * (X * Hᵀ)ᵀ)).trace := Matrix.trace_mul_comm _ _
      have halg : (X * (W + t • H)ᵀ) * (X * Hᵀ)ᵀ + (X * Hᵀ) * (X * (W + t • H)ᵀ)ᵀ =
          ((X * Wᵀ) * (X * Hᵀ)ᵀ + (X * Hᵀ) * (X * Wᵀ)ᵀ) +
            (2 * t) • ((X * Hᵀ) * (X * Hᵀ)ᵀ) := by
        simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hin, ← halg, Matrix.mul_add, Matrix.trace_add, h2, h1]; ring
    have hd_eq : L_u (fderiv ℝ G_euc v u) = d := (hfn_eq ▸ hφ1).unique hd_deriv
    have hHtH : (Hᵀ * H).trace = ‖u‖ ^ 2 := by
      have hu_norm : ‖u‖ = (open scoped Matrix.Norms.Frobenius in ‖H‖) := by
        rw [← toEuc_norm H]; dsimp [H]; rw [toEuc_fromEuc]
      rw [hu_norm]
      open scoped Matrix.Norms.Frobenius in
      rw [← Matrix.frobeniusBilin_self_eq_norm_sq]
      simp only [Matrix.frobeniusBilin_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact Finset.sum_comm
    change inner ℝ (fderiv ℝ G_euc v u) u ≤ L * ‖u‖ ^ 2
    rw [real_inner_comm u (fderiv ℝ G_euc v u),
      show inner ℝ u (fderiv ℝ G_euc v u) = L_u (fderiv ℝ G_euc v u) from rfl, hd_eq, ← hHtH]
    exact hd_le
  refine ⟨hg_conv, hg_grad, hG_zero, fun v₁ v₂ ↦ ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (fun v _ ↦ hG_diff v) (fun v _ ↦ hnorm_fderiv v) convex_univ (mem_univ v₂) (mem_univ v₁)

/-- Frobenius gradient map `W ↦ ∇_W (coupledReg X (fun W ↦ X * Wᵀ))(W)` on `Matrix c m ℝ`. -/
def coupledRegMulTransposeGrad {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (W : Matrix c m ℝ) : Matrix c m ℝ :=
  open scoped Matrix.Norms.Frobenius in
  gradient (coupledReg X (fun N : Matrix c m ℝ ↦ X * Nᵀ)) W

/-- Definitional expansion of `coupledRegMulTransposeGrad`. -/
theorem coupledRegMulTransposeGrad_def {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (W : Matrix c m ℝ) :
    coupledRegMulTransposeGrad X W =
      (open scoped Matrix.Norms.Frobenius in
        gradient (coupledReg X (fun N : Matrix c m ℝ ↦ X * Nᵀ)) W) := rfl

/-- At every `W : Matrix c m ℝ`, `coupledReg X (fun N ↦ X * Nᵀ)` has Frobenius gradient
`coupledRegMulTransposeGrad X W`. -/
theorem hasGradientAt_coupledReg_mulTranspose {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (W : Matrix c m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    HasGradientAt (coupledReg X (fun N : Matrix c m ℝ ↦ X * Nᵀ))
      (coupledRegMulTransposeGrad X W) W := by
  classical
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ :=
    Matrix.exists_compactSVD_pos (Matrix.fromCols X (X * Wᵀ))
  open scoped Matrix.Norms.Frobenius in
  have hg := thm32_hasGradientAt_coupledReg_mulTranspose hU hV hσ hSVD
  rw [coupledRegMulTransposeGrad_def, hg.gradient]
  exact hg

/-- Closed-form SVD evaluation of `coupledRegMulTransposeGrad X W`: for any positive compact SVD
`fromCols X (X * Wᵀ) = U * diagonal σ * Vᵀ`,
`coupledRegMulTransposeGrad X W = V₂ * diagonal σ * V₁ᵀ`. -/
theorem coupledRegMulTransposeGrad_eq_of_svd {n m c r : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] [Fintype r] [DecidableEq r]
    {X : Matrix n m ℝ} {W : Matrix c m ℝ} {U : Matrix n r ℝ} {V : Matrix (m ⊕ c) r ℝ}
    {σ : r → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    (hSVD : Matrix.fromCols X (X * Wᵀ) = U * Matrix.diagonal σ * Vᵀ) :
    coupledRegMulTransposeGrad X W =
      V.submatrix Sum.inr id * Matrix.diagonal σ * (V.submatrix Sum.inl id)ᵀ := by
  open scoped Matrix.Norms.Frobenius in
  exact (hasGradientAt_coupledReg_mulTranspose X W).unique
    (thm32_hasGradientAt_coupledReg_mulTranspose hU hV hσ hSVD)

/-- Unconditional global `‖X‖₂`-Lipschitz bound on the Frobenius gradient
`coupledRegMulTransposeGrad X`: for all `W₁ W₂ : Matrix c m ℝ`,
`‖coupledRegMulTransposeGrad X W₁ - coupledRegMulTransposeGrad X W₂‖_F ≤ ‖X‖₂ * ‖W₁ - W₂‖_F`
without any singular-value hypothesis on `X * Wᵀ`. -/
theorem norm_coupledRegMulTransposeGrad_sub_le {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (W₁ W₂ : Matrix c m ℝ) :
    let L : ℝ := (open scoped Matrix.Norms.L2Operator in ‖X‖)
    open scoped Matrix.Norms.Frobenius in
    ‖coupledRegMulTransposeGrad X W₁ - coupledRegMulTransposeGrad X W₂‖ ≤ L * ‖W₁ - W₂‖ := by
  classical
  intro L
  have hL_nn : 0 ≤ L := by dsimp [L]; open scoped Matrix.Norms.L2Operator in exact norm_nonneg X
  let ε_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε_seq k := fun k ↦ by dsimp [ε_seq]; positivity
  let R_euc : EuclideanSpace ℝ (c × m) → ℝ :=
    (coupledReg X (fun N : Matrix c m ℝ ↦ X * Nᵀ)) ∘ fromEuc
  let G₀_euc : EuclideanSpace ℝ (c × m) → EuclideanSpace ℝ (c × m) :=
    fun v ↦ toEuc (coupledRegMulTransposeGrad X (fromEuc v))
  have hR_grad : ∀ v : EuclideanSpace ℝ (c × m), HasFDerivAt R_euc (innerSL ℝ (G₀_euc v)) v :=
    fun v ↦ by
      have hg := hasGradientAt_iff_hasFDerivAt_fromEuc.mp
        (hasGradientAt_coupledReg_mulTranspose X (fromEuc v))
      rwa [toEuc_fromEuc] at hg
  have hreg := fun k ↦ regConcat_lipschitz_grad_euc (c := c) X hL_nn (hε_pos k)
    (transpose_mul_inv_cfcSqrt_add_mul_le X (hε_pos k))
  let g_seq : ℕ → EuclideanSpace ℝ (c × m) → ℝ := fun k v ↦
    concatNuclearFun (Matrix.fromCols (Real.sqrt (ε_seq k) • (1 : Matrix n n ℝ)) X)
      (X * (fromEuc v)ᵀ)
  have hg_lim : ∀ v : EuclideanSpace ℝ (c × m), Tendsto (fun k ↦ g_seq k v) atTop
      (nhds (R_euc v)) := fun v ↦ by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h0 : Tendsto (fun k : ℕ ↦ (Fintype.card n : ℝ) * Real.sqrt (ε_seq k)) atTop (nhds 0) := by
      have h1 : Tendsto ε_seq atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k ↦ Real.sqrt (ε_seq k)) atTop (nhds (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      simpa only [mul_zero] using h2.const_mul (Fintype.card n : ℝ)
    filter_upwards [h0.eventually (Metric.ball_mem_nhds 0 hδ)] with k hk
    rw [Real.dist_eq]
    have hbd := regConcat_sub_coupledReg_le X (hε_pos k) (fromEuc v)
    have hk' : |(Fintype.card n : ℝ) * Real.sqrt (ε_seq k)| < δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hk
    exact hbd.trans_lt ((le_abs_self _).trans_lt hk')
  have heuc := lipschitz_grad_of_convex_approx hR_grad
    (fun k ↦ (hreg k).1) (fun k v ↦ (hreg k).2.1 v) (fun k ↦ (hreg k).2.2.1)
    (fun k u₁ u₂ ↦ (hreg k).2.2.2 u₁ u₂) hg_lim (toEuc W₁) (toEuc W₂)
  open scoped Matrix.Norms.Frobenius in
  have hsub1 : G₀_euc (toEuc W₁) - G₀_euc (toEuc W₂) =
      toEuc (coupledRegMulTransposeGrad X W₁ - coupledRegMulTransposeGrad X W₂) := by
    dsimp [G₀_euc]; rw [fromEuc_toEuc, fromEuc_toEuc]; ext ⟨_, _⟩; rfl
  have hsub2 : toEuc W₁ - toEuc W₂ = toEuc (W₁ - W₂) := by ext ⟨_, _⟩; rfl
  rw [hsub1, hsub2, toEuc_norm, toEuc_norm] at heuc
  exact heuc

/-- Global `LipschitzWith` formulation of `norm_coupledRegMulTransposeGrad_sub_le`. -/
theorem lipschitzWith_coupledRegMulTransposeGrad {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    let L : NNReal := ⟨(open scoped Matrix.Norms.L2Operator in ‖X‖),
      by open scoped Matrix.Norms.L2Operator in exact norm_nonneg X⟩
    open scoped Matrix.Norms.Frobenius in
    LipschitzWith L (coupledRegMulTransposeGrad (c := c) X) := by
  intro L
  open scoped Matrix.Norms.Frobenius in
  refine LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_coupledRegMulTransposeGrad_sub_le X W₁ W₂

/-- Coordinate-free `HasLipschitzGrad` packaging for `W ↦ coupledReg X (fun W ↦ X * Wᵀ) W` with
global Lipschitz constant `‖X‖₂`. -/
theorem hasLipschitzGrad_coupledReg_mulTranspose {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    let L : ℝ := (open scoped Matrix.Norms.L2Operator in ‖X‖)
    open scoped Matrix.Norms.Frobenius in
    TauCeti.HasLipschitzGrad L (coupledReg X (fun W : Matrix c m ℝ ↦ X * Wᵀ))
      (coupledRegMulTransposeGrad X) := by
  intro L
  have hL : 0 ≤ L := by dsimp [L]; open scoped Matrix.Norms.L2Operator in exact norm_nonneg X
  exact hasLipschitzGrad_matrix_of_grad_and_lip hL
    (hasGradientAt_coupledReg_mulTranspose X) (norm_coupledRegMulTransposeGrad_sub_le X)

/-- Global `C^1` smoothness (`ContDiff ℝ 1`) of `W ↦ coupledReg X (fun W ↦ X * Wᵀ) W` on
`Matrix c m ℝ`. -/
theorem contDiff_one_coupledReg_mulTranspose {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ContDiff ℝ 1 (coupledReg X (fun W : Matrix c m ℝ ↦ X * Wᵀ)) :=
  contDiff_one_matrix_of_lipschitz_grad (hasGradientAt_coupledReg_mulTranspose X)
    (lipschitzWith_coupledRegMulTransposeGrad (c := c) X)

/-- Frobenius gradient map `M ↦ ∇_M (coupledReg X (fun M ↦ X * M))(M)` on `Matrix m c ℝ`. -/
def coupledRegMulGrad {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (M : Matrix m c ℝ) : Matrix m c ℝ :=
  open scoped Matrix.Norms.Frobenius in
  gradient (coupledReg X (fun N : Matrix m c ℝ ↦ X * N)) M

/-- Definitional expansion of `coupledRegMulGrad`. -/
theorem coupledRegMulGrad_def {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (M : Matrix m c ℝ) :
    coupledRegMulGrad X M =
      (open scoped Matrix.Norms.Frobenius in
        gradient (coupledReg X (fun N : Matrix m c ℝ ↦ X * N)) M) := rfl

/-- At every `M : Matrix m c ℝ`, `coupledReg X (fun N ↦ X * N)` has Frobenius gradient
`coupledRegMulGrad X M`. -/
theorem hasGradientAt_coupledReg_mul {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (M : Matrix m c ℝ) :
    open scoped Matrix.Norms.Frobenius in
    HasGradientAt (coupledReg X (fun N : Matrix m c ℝ ↦ X * N)) (coupledRegMulGrad X M) M := by
  classical
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ :=
    Matrix.exists_compactSVD_pos (Matrix.fromCols X (X * M))
  open scoped Matrix.Norms.Frobenius in
  have hg := thm32_hasGradientAt_coupledReg_mul hU hV hσ hSVD
  rw [coupledRegMulGrad_def, hg.gradient]
  exact hg

/-- Closed-form SVD evaluation of `coupledRegMulGrad X M`: for any positive compact SVD
`fromCols X (X * M) = U * diagonal σ * Vᵀ`,
`coupledRegMulGrad X M = V₁ * diagonal σ * V₂ᵀ`. -/
theorem coupledRegMulGrad_eq_of_svd {n m c r : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] [Fintype r] [DecidableEq r]
    {X : Matrix n m ℝ} {M : Matrix m c ℝ} {U : Matrix n r ℝ} {V : Matrix (m ⊕ c) r ℝ}
    {σ : r → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    (hSVD : Matrix.fromCols X (X * M) = U * Matrix.diagonal σ * Vᵀ) :
    coupledRegMulGrad X M =
      V.submatrix Sum.inl id * Matrix.diagonal σ * (V.submatrix Sum.inr id)ᵀ := by
  open scoped Matrix.Norms.Frobenius in
  exact (hasGradientAt_coupledReg_mul X M).unique
    (thm32_hasGradientAt_coupledReg_mul hU hV hσ hSVD)

private lemma coupledRegMulGrad_eq_transpose {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (M : Matrix m c ℝ) :
    coupledRegMulGrad X M = (coupledRegMulTransposeGrad X Mᵀ)ᵀ := by
  classical
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ :=
    Matrix.exists_compactSVD_pos (Matrix.fromCols X (X * M))
  have hSVD_tr : Matrix.fromCols X (X * Mᵀᵀ) = U * Matrix.diagonal σ * Vᵀ := by
    rwa [Matrix.transpose_transpose]
  rw [coupledRegMulGrad_eq_of_svd hU hV hσ hSVD,
    coupledRegMulTransposeGrad_eq_of_svd hU hV hσ hSVD_tr,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Unconditional global `‖X‖₂`-Lipschitz bound on `coupledRegMulGrad X`: for all
`M₁ M₂ : Matrix m c ℝ`,
`‖coupledRegMulGrad X M₁ - coupledRegMulGrad X M₂‖_F ≤ ‖X‖₂ * ‖M₁ - M₂‖_F`. -/
theorem norm_coupledRegMulGrad_sub_le {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (M₁ M₂ : Matrix m c ℝ) :
    let L : ℝ := (open scoped Matrix.Norms.L2Operator in ‖X‖)
    open scoped Matrix.Norms.Frobenius in
    ‖coupledRegMulGrad X M₁ - coupledRegMulGrad X M₂‖ ≤ L * ‖M₁ - M₂‖ := by
  intro L
  open scoped Matrix.Norms.Frobenius in
  have htr_norm1 : ∀ A : Matrix c m ℝ, ‖Aᵀ‖ = ‖A‖ := fun A ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq]
    simp only [Matrix.frobeniusBilin_apply, Matrix.transpose_apply]; exact Finset.sum_comm
  have htr_norm2 : ∀ A : Matrix m c ℝ, ‖Aᵀ‖ = ‖A‖ := fun A ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq]
    simp only [Matrix.frobeniusBilin_apply, Matrix.transpose_apply]; exact Finset.sum_comm
  rw [coupledRegMulGrad_eq_transpose X M₁, coupledRegMulGrad_eq_transpose X M₂,
    ← Matrix.transpose_sub, htr_norm1, ← htr_norm2 (M₁ - M₂), Matrix.transpose_sub]
  exact norm_coupledRegMulTransposeGrad_sub_le X M₁ᵀ M₂ᵀ

/-- Global `LipschitzWith` formulation of `norm_coupledRegMulGrad_sub_le`. -/
theorem lipschitzWith_coupledRegMulGrad {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    let L : NNReal := ⟨(open scoped Matrix.Norms.L2Operator in ‖X‖),
      by open scoped Matrix.Norms.L2Operator in exact norm_nonneg X⟩
    open scoped Matrix.Norms.Frobenius in
    LipschitzWith L (coupledRegMulGrad (c := c) X) := by
  intro L
  open scoped Matrix.Norms.Frobenius in
  refine LipschitzWith.of_dist_le_mul fun M₁ M₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_coupledRegMulGrad_sub_le X M₁ M₂

/-- Coordinate-free `HasLipschitzGrad` packaging for `M ↦ coupledReg X (fun M ↦ X * M) M` with
global Lipschitz constant `‖X‖₂`. -/
theorem hasLipschitzGrad_coupledReg_mul {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    let L : ℝ := (open scoped Matrix.Norms.L2Operator in ‖X‖)
    open scoped Matrix.Norms.Frobenius in
    TauCeti.HasLipschitzGrad L (coupledReg X (fun M : Matrix m c ℝ ↦ X * M))
      (coupledRegMulGrad X) := by
  intro L
  have hL : 0 ≤ L := by dsimp [L]; open scoped Matrix.Norms.L2Operator in exact norm_nonneg X
  exact hasLipschitzGrad_matrix_of_grad_and_lip hL
    (hasGradientAt_coupledReg_mul X) (norm_coupledRegMulGrad_sub_le X)

/-- Global `C^1` smoothness (`ContDiff ℝ 1`) of `M ↦ coupledReg X (fun M ↦ X * M) M` on
`Matrix m c ℝ`. -/
theorem contDiff_one_coupledReg_mul {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ContDiff ℝ 1 (coupledReg X (fun M : Matrix m c ℝ ↦ X * M)) :=
  contDiff_one_matrix_of_lipschitz_grad (hasGradientAt_coupledReg_mul X)
    (lipschitzWith_coupledRegMulGrad (c := c) X)

end

end LinearCoupledLipschitzGrad

end Papers.arxiv_2302_11780
