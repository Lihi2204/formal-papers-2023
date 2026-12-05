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

public import Papers.arxiv_2305_06279.DownlinkFormulation

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Instances.Real.Lemmas
import Papers.arxiv_2305_06279.Convergence
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Downlink Fronthaul-Aware System Optimization and Repaired Algorithm 3

Formalizes the sharp repairs and convergence analysis from Section IV.B.2
(`cran4vfl.tex:836–943`) of Yuanming Shi, Shuhao Xia, Yong Zhou,
Yijie Mao, Chunxiao Jiang, and Meixia Tao, *Vertical Federated Learning over Cloud-RAN:
Convergence Analysis and System Optimization*, `arXiv:2305.06279v1`, under standard Lean axioms,
building on `Papers.arxiv_2305_06279.DownlinkFormulation`.

## Main declarations

- **Repaired problem `(42)` and convex `(44)`**: `downlinkRepairedProb2Feasible`,
  `downlinkOptProb1Feasible_of_repairedProb2`, `repairedProb2_of_downlinkOptProb1Feasible`,
  `downlinkOptProb1Obj_image_eq_repairedProb2`, `isMinOn_downlinkOptProb1_iff_repairedProb2`,
  `downlinkOptProb1Obj_affine_right`, `convexOn_downlinkOptProb1Obj_right`, `convex_isPosDiag`,
  `convex_downlinkProb44Feasible`.
- **Lifted PSD subproblem `(45)`**: `downlinkLiftedObj`, `downlinkLiftedCapMajorant`,
  `downlinkLiftedObj_vecMulVec_eq`, `downlinkLiftedCapMajorant_vecMulVec_eq`,
  `convex_posSemidef`, `convex_downlinkLiftedDomain`, `convexOn_downlinkLiftedObj`,
  `convexOn_downlinkLiftedObj_of_posSemidef`, `convexOn_downlinkLiftedCapMajorant_left`,
  `convex_downlinkLiftedProb45Feasible`, `downlinkRepairedProb45Feasible`.
- **Repaired Algorithm 3 and joint witness**: `IsRepairedAlg3Seq`,
  `isRepairedAlg3Seq_feasible`, `isRepairedAlg3Seq_step_descent`,
  `isRepairedAlg3Seq_antitone`, `isRepairedAlg3Seq_tendsto`,
  `exists_joint_downlink_optimization_witness`.
-/

public section

namespace Papers.arxiv_2305_06279

open Filter Matrix
open scoped ComplexOrder MatrixOrder Topology

/-! ### Private Helpers -/

section Helpers

private theorem trace_mul_vecMulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    (A * vecMulVec u (star u)).trace = star u ⬝ᵥ A *ᵥ u := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem trace_vecMulVec_mul {ι : Type*} [Fintype ι] (h : ι → ℂ) (Q : Matrix ι ι ℂ) :
    (vecMulVec h (star h) * Q).trace = star h ⬝ᵥ Q *ᵥ h := by
  rw [Matrix.trace_mul_comm, trace_mul_vecMulVec]

private theorem re_trace_vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (h u : ι → ℂ) :
    (vecMulVec h (star h) * vecMulVec u (star u)).trace.re = ‖star h ⬝ᵥ u‖ ^ 2 := by
  rw [trace_vecMulVec_mul]
  have h1 : star h ⬝ᵥ vecMulVec u (star u) *ᵥ h = (star h ⬝ᵥ u) * star (star h ⬝ᵥ u) := by
    simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
      star_star]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem re_trace_vecMulVec_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    (vecMulVec u (star u)).trace.re = vecNormSq u := by
  rw [vecNormSq_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem re_trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  classical
  set C : Matrix ι ι ℂ := CFC.sqrt A
  have hCherm : C.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hCB : (Cᴴ * B * C).PosSemidef := hB.conjTranspose_mul_mul_same C
  have htr : (A * B).trace = (Cᴴ * B * C).trace := by
    calc (A * B).trace = (C * (C * B)).trace := by
          rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg, Matrix.mul_assoc]
      _ = (C * B * C).trace := Matrix.trace_mul_comm C (C * B)
      _ = (Cᴴ * B * C).trace := by rw [hCherm.eq]
  rw [htr, Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp (hCB.diag_nonneg (i := i))).1

private theorem trace_re_sublevel_convex {ι : Type*} [Fintype ι] (c P : ℝ) :
    Convex ℝ {M : Matrix ι ι ℂ | c + M.trace.re ≤ P} := by
  intro A hA B hB a b ha hb hab
  have htr : (a • A + b • B).trace.re = a * A.trace.re + b * B.trace.re := by
    simp [Matrix.trace_add, Matrix.trace_smul, Complex.real_smul]
  have h1 := add_le_add (mul_le_mul_of_nonneg_left (show c + A.trace.re ≤ P from hA) ha)
    (mul_le_mul_of_nonneg_left (show c + B.trace.re ≤ P from hB) hb)
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have hP : a * P + b * P = P := by rw [← add_mul, hab, one_mul]
  change c + (a • A + b • B).trace.re ≤ P; linarith

end Helpers

/-! ### Sharp Repairs: Repaired (42), Convex (44), Lifted PSD (45), and Algorithm 3 -/

section SharpRepairs

variable {K M N : ℕ}

/-- Feasible set of the repaired problem `(42)` (`\eqref{prob: downlink optimization2}`). -/
def downlinkRepairedProb2Feasible (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ) :
    Set ((Fin M × Fin N → ℂ) × Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ ×
      Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :=
  {t | (∀ k, star (h_DL k) ⬝ᵥ t.1 ≠ 0) ∧ t.2.2.PosDef ∧ IsPosDiag t.2.1 ∧
    downlinkCapMajorant t.1 t.2.1 t.2.2 ≤ C + Fintype.card (Fin M × Fin N) ∧
    vecNormSq t.1 + t.2.1.trace.re ≤ P_DL}

theorem downlinkRepairedProb2Feasible_def (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ) :
    downlinkRepairedProb2Feasible h_DL C P_DL = {t | (∀ k, star (h_DL k) ⬝ᵥ t.1 ≠ 0) ∧
      t.2.2.PosDef ∧ IsPosDiag t.2.1 ∧ downlinkCapMajorant t.1 t.2.1 t.2.2 ≤
        C + Fintype.card (Fin M × Fin N) ∧ vecNormSq t.1 + t.2.1.trace.re ≤ P_DL} := by rfl

theorem mem_downlinkRepairedProb2Feasible_iff (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ)
    (u : Fin M × Fin N → ℂ) (Q_DL Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    (u, Q_DL, Sigma_mat) ∈ downlinkRepairedProb2Feasible h_DL C P_DL ↔
      (∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) ∧ Sigma_mat.PosDef ∧ IsPosDiag Q_DL ∧
        downlinkCapMajorant u Q_DL Sigma_mat ≤ C + Fintype.card (Fin M × Fin N) ∧
        vecNormSq u + Q_DL.trace.re ≤ P_DL := by rfl

/-- Projection from repaired `(42)` feasibility to original `(39)` feasibility. -/
theorem downlinkOptProb1Feasible_of_repairedProb2 {h_DL : Fin K → Fin M × Fin N → ℂ}
    {C P_DL : ℝ} {u : Fin M × Fin N → ℂ}
    {Q_DL Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (ht : (u, Q_DL, Sigma_mat) ∈ downlinkRepairedProb2Feasible h_DL C P_DL) :
    (u, Q_DL) ∈ downlinkOptProb1Feasible h_DL C P_DL := by
  rcases ht with ⟨hne, hSigma, hQ, hmaj, hpow⟩
  exact (mem_downlinkOptProb1Feasible_iff h_DL C P_DL u Q_DL).mpr
    ⟨hne, downlinkJointCap_raw_le_of_majorant_le hQ.posDef hSigma hmaj, hQ, hpow⟩

/-- Lifting from `(39)` feasibility to repaired `(42)` feasibility via `Σ = u uᴴ + Q_DL`. -/
theorem repairedProb2_of_downlinkOptProb1Feasible {h_DL : Fin K → Fin M × Fin N → ℂ}
    {C P_DL : ℝ} {u : Fin M × Fin N → ℂ} {Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hp : (u, Q_DL) ∈ downlinkOptProb1Feasible h_DL C P_DL) :
    (u, Q_DL, vecMulVec u (star u) + Q_DL) ∈ downlinkRepairedProb2Feasible h_DL C P_DL := by
  rw [mem_downlinkOptProb1Feasible_iff] at hp
  rcases hp with ⟨hne, hcap, hQ, hpow⟩
  refine ⟨hne, hQ.posDef.posSemidef_add (Matrix.posSemidef_vecMulVec_self_star u), hQ, ?_, hpow⟩
  rw [downlinkCapMajorant_eq_at_optimal_sigma u hQ.posDef]; linarith

/-- **Repaired `(42)` equivalence (image of feasible objective values)**. -/
theorem downlinkOptProb1Obj_image_eq_repairedProb2 (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ) :
    (fun p : (Fin M × Fin N → ℂ) × Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ ↦
        downlinkOptProb1Obj Phi2 sigmaZSq h_DL p.1 p.2) ''
        downlinkOptProb1Feasible h_DL C P_DL =
      (fun t : (Fin M × Fin N → ℂ) × Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ ×
          Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ ↦
        downlinkOptProb1Obj Phi2 sigmaZSq h_DL t.1 t.2.1) ''
        downlinkRepairedProb2Feasible h_DL C P_DL := by
  ext y; constructor
  · rintro ⟨⟨u, Q⟩, hp, rfl⟩
    exact ⟨(u, Q, vecMulVec u (star u) + Q), repairedProb2_of_downlinkOptProb1Feasible hp, rfl⟩
  · rintro ⟨⟨u, Q, Sigma_mat⟩, ht, rfl⟩
    exact ⟨(u, Q), downlinkOptProb1Feasible_of_repairedProb2 ht, rfl⟩

/-- **Repaired `(42)` equivalence (minimizers)**: `(u, Q_DL)` minimizes `(39)` iff
`(u, Q_DL, u uᴴ + Q_DL)` minimizes repaired `(42)`. -/
theorem isMinOn_downlinkOptProb1_iff_repairedProb2 (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ)
    (u : Fin M × Fin N → ℂ) (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    IsMinOn (fun p ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL p.1 p.2)
        (downlinkOptProb1Feasible h_DL C P_DL) (u, Q_DL) ↔
      IsMinOn (fun t ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL t.1 t.2.1)
        (downlinkRepairedProb2Feasible h_DL C P_DL)
        (u, Q_DL, vecMulVec u (star u) + Q_DL) := by
  constructor
  · intro hmin t ht; rcases t with ⟨u', Q', Sigma'⟩
    exact @hmin (u', Q') (downlinkOptProb1Feasible_of_repairedProb2 ht)
  · intro hmin p hp; rcases p with ⟨u', Q'⟩
    exact @hmin (u', Q', vecMulVec u' (star u') + Q')
      (repairedProb2_of_downlinkOptProb1Feasible hp)

/-- **Affine / convex objective of `(44)` in `Q_DL`**. -/
theorem downlinkOptProb1Obj_affine_right (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ)
    (Q₁ Q₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) {a b : ℝ} (hab : a + b = 1) :
    downlinkOptProb1Obj Phi2 sigmaZSq h_DL u (a • Q₁ + b • Q₂) =
      a * downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q₁ +
        b * downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q₂ := by
  simp only [downlinkOptProb1Obj_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin : (star (h_DL k) ⬝ᵥ (a • Q₁ + b • Q₂) *ᵥ h_DL k).re =
      a * (star (h_DL k) ⬝ᵥ Q₁ *ᵥ h_DL k).re + b * (star (h_DL k) ⬝ᵥ Q₂ *ᵥ h_DL k).re := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, Complex.real_smul, dotProduct_add, dotProduct_smul]
  have hs : sigmaZSq = a * sigmaZSq + b * sigmaZSq := by rw [← add_mul, hab, one_mul]
  rw [hlin]; conv_lhs => rw [hs]
  ring

/-- For fixed `u`, `Q_DL ↦ downlinkOptProb1Obj Φ₂ σ_z² h_DL u Q_DL` is convex on `Set.univ`. -/
theorem convexOn_downlinkOptProb1Obj_right (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ) :
    ConvexOn ℝ Set.univ (fun Q_DL ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q_DL) :=
  ⟨convex_univ, fun Q₁ _ Q₂ _ _ _ _ _ hab ↦
    le_of_eq (downlinkOptProb1Obj_affine_right Phi2 sigmaZSq h_DL u Q₁ Q₂ hab)⟩

/-- Convexity of the positive-diagonal matrix cone `{Q : Matrix ι ι ℂ | IsPosDiag Q}`. -/
theorem convex_isPosDiag {ι : Type*} : Convex ℝ {Q : Matrix ι ι ℂ | IsPosDiag Q} := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isPosDiag_complex_iff] at hQ₁ hQ₂ ⊢
  refine ⟨fun i ↦ ?_, fun i j hij ↦ by simp [hQ₁.2 i j hij, hQ₂.2 i j hij]⟩
  have hre : ((a • Q₁ + b • Q₂) i i).re = a * (Q₁ i i).re + b * (Q₂ i i).re := by
    simp [Complex.real_smul]
  have him : ((a • Q₁ + b • Q₂) i i).im = a * (Q₁ i i).im + b * (Q₂ i i).im := by
    simp [Complex.real_smul]
  rw [hre, him, (hQ₁.1 i).2, (hQ₂.1 i).2, mul_zero, mul_zero, add_zero]
  refine ⟨?_, rfl⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simpa using (hQ₂.1 i).1
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hQ₁.1 i).1) (mul_nonneg hb (hQ₂.1 i).1.le)

/-- **Convexity of `(44)` feasible set**: for fixed `u` and `Σ`,
`downlinkProb44Feasible u Σ C P_DL` is convex. -/
theorem convex_downlinkProb44Feasible (u : Fin M × Fin N → ℂ)
    (Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (C P_DL : ℝ) :
    Convex ℝ (downlinkProb44Feasible u Sigma_mat C P_DL) := by
  have hdiag : Convex ℝ {Q : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ | IsPosDiag Q} :=
    convex_isPosDiag
  have hcap_conv : Convex ℝ ({Q | Q.PosDef} ∩ {Q | downlinkCapMajorant u Q Sigma_mat ≤
      C + Fintype.card (Fin M × Fin N)}) :=
    (strictConvexOn_downlinkCapMajorant_right u Sigma_mat).convexOn.convex_le
      (C + Fintype.card (Fin M × Fin N))
  have hpow_conv := trace_re_sublevel_convex (ι := Fin M × Fin N) (vecNormSq u) P_DL
  have heq : downlinkProb44Feasible u Sigma_mat C P_DL =
      ({Q | IsPosDiag Q} ∩ ({Q | Q.PosDef} ∩
        {Q | downlinkCapMajorant u Q Sigma_mat ≤ C + Fintype.card (Fin M × Fin N)})) ∩
        {Q | vecNormSq u + Q.trace.re ≤ P_DL} := by
    ext Q; simp only [downlinkProb44Feasible_def, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h1.posDef, h2⟩, h3⟩, fun ⟨⟨h1, _, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [heq]; exact (hdiag.inter hcap_conv).inter hpow_conv

/-- Lifted semidefinite objective of `(45)` in `U = u uᴴ ⪰ 0`. -/
noncomputable def downlinkLiftedObj {ι : Type*} [Fintype ι] (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (H_DL : Fin K → Matrix ι ι ℂ) (U Q_DL : Matrix ι ι ℂ) : ℝ :=
  ∑ k : Fin K, Phi2 k * (sigmaZSq + (H_DL k * Q_DL).trace.re) / (H_DL k * U).trace.re

theorem downlinkLiftedObj_def {ι : Type*} [Fintype ι] (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (H_DL : Fin K → Matrix ι ι ℂ) : downlinkLiftedObj Phi2 sigmaZSq H_DL = fun U Q_DL ↦
      ∑ k : Fin K, Phi2 k * (sigmaZSq + (H_DL k * Q_DL).trace.re) / (H_DL k * U).trace.re :=
  by rfl

@[simp, grind =]
theorem downlinkLiftedObj_apply {ι : Type*} [Fintype ι] (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (H_DL : Fin K → Matrix ι ι ℂ) (U Q_DL : Matrix ι ι ℂ) :
    downlinkLiftedObj Phi2 sigmaZSq H_DL U Q_DL = ∑ k : Fin K,
      Phi2 k * (sigmaZSq + (H_DL k * Q_DL).trace.re) / (H_DL k * U).trace.re := by rfl

/-- Lifted capacity majorant `(40)` in matrix variable `U ⪰ 0`. -/
noncomputable def downlinkLiftedCapMajorant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Q_DL Sigma_mat : Matrix ι ι ℂ) : ℝ :=
  Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * (U + Q_DL)).trace.re - Real.log Q_DL.det.re

theorem downlinkLiftedCapMajorant_def {ι : Type*} [Fintype ι] [DecidableEq ι] :
    downlinkLiftedCapMajorant (ι := ι) = fun U Q_DL Sigma_mat ↦
      Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * (U + Q_DL)).trace.re - Real.log Q_DL.det.re :=
  by rfl

@[simp, grind =]
theorem downlinkLiftedCapMajorant_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Q_DL Sigma_mat : Matrix ι ι ℂ) : downlinkLiftedCapMajorant U Q_DL Sigma_mat =
      Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * (U + Q_DL)).trace.re - Real.log Q_DL.det.re :=
  by rfl

/-- Rank-1 lifting correspondence for `downlinkLiftedObj`. -/
theorem downlinkLiftedObj_vecMulVec_eq (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (u : Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    downlinkLiftedObj Phi2 sigmaZSq (fun k ↦ vecMulVec (h_DL k) (star (h_DL k)))
        (vecMulVec u (star u)) Q_DL = downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q_DL := by
  rw [downlinkLiftedObj_apply, downlinkOptProb1Obj_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [re_trace_vecMulVec_mul_vecMulVec, trace_vecMulVec_mul]; ring

/-- Rank-1 lifting correspondence for `downlinkLiftedCapMajorant`. -/
theorem downlinkLiftedCapMajorant_vecMulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (Q_DL Sigma_mat : Matrix ι ι ℂ) :
    downlinkLiftedCapMajorant (vecMulVec u (star u)) Q_DL Sigma_mat =
      downlinkCapMajorant u Q_DL Sigma_mat := by
  rw [downlinkLiftedCapMajorant_apply, downlinkCapMajorant_apply]

/-- Convexity of the complex positive semidefinite cone `{U : Matrix ι ι ℂ | U.PosSemidef}`. -/
theorem convex_posSemidef {ι : Type*} : Convex ℝ {U : Matrix ι ι ℂ | U.PosSemidef} := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb _
  change (a • U₁ + b • U₂).PosSemidef
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a U₁, RCLike.real_smul_eq_coe_smul (K := ℂ) b U₂]
  exact (hU₁.smul (Complex.zero_le_real.mpr ha)).add (hU₂.smul (Complex.zero_le_real.mpr hb))

/-- Convexity of the lifted PSD domain `{U | U.PosSemidef ∧ ∀ k, 0 < Re Tr(H_{DL,k} U)}`. -/
theorem convex_downlinkLiftedDomain {ι : Type*} [Fintype ι] (H_DL : Fin K → Matrix ι ι ℂ) :
    Convex ℝ {U : Matrix ι ι ℂ | U.PosSemidef ∧ ∀ k, 0 < (H_DL k * U).trace.re} := by
  have hpos : Convex ℝ {U : Matrix ι ι ℂ | ∀ k, 0 < (H_DL k * U).trace.re} := by
    intro U₁ hU₁ U₂ hU₂ a b ha hb hab k
    have htr : (H_DL k * (a • U₁ + b • U₂)).trace.re =
        a * (H_DL k * U₁).trace.re + b * (H_DL k * U₂).trace.re := by
      simp [Matrix.mul_add, Matrix.trace_add, Complex.real_smul, Matrix.mul_smul, Matrix.trace_smul]
    change 0 < (H_DL k * (a • U₁ + b • U₂)).trace.re; rw [htr]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith, one_mul, zero_mul, zero_add]; exact hU₂ k
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hU₁ k)) (mul_nonneg hb (hU₂ k).le)
  exact (convex_posSemidef (ι := ι)).inter hpos

/-- **Convexity of lifted `(45)` objective in `U ⪰ 0`**. -/
theorem convexOn_downlinkLiftedObj {ι : Type*} [Fintype ι] {Phi2 : Fin K → ℝ} {sigmaZSq : ℝ}
    {H_DL : Fin K → Matrix ι ι ℂ} {Q_DL : Matrix ι ι ℂ}
    (hc : ∀ k, 0 ≤ Phi2 k * (sigmaZSq + (H_DL k * Q_DL).trace.re)) :
    ConvexOn ℝ {U : Matrix ι ι ℂ | U.PosSemidef ∧ ∀ k, 0 < (H_DL k * U).trace.re}
      (fun U ↦ downlinkLiftedObj Phi2 sigmaZSq H_DL U Q_DL) := by
  let S : Set (Matrix ι ι ℂ) :=
    {U : Matrix ι ι ℂ | U.PosSemidef ∧ ∀ k, 0 < (H_DL k * U).trace.re}
  have hS : Convex ℝ S := convex_downlinkLiftedDomain H_DL
  have hterm : ∀ k : Fin K, ConvexOn ℝ S (fun U ↦
      Phi2 k * (sigmaZSq + (H_DL k * Q_DL).trace.re) / (H_DL k * U).trace.re) := by
    intro k
    let L_k : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun U ↦ (H_DL k * U).trace.re
        map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r A ↦ by
          simp [Complex.real_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] }
    have hinv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t⁻¹) :=
      (convexOn_zpow (𝕜 := ℝ) (-1)).congr fun t _ ↦ _root_.zpow_neg_one t
    exact ((hinv.smul (hc k)).comp_linearMap L_k).subset
      (fun U (hU : U ∈ S) ↦ hU.2 k) hS |>.congr fun U _ ↦ by simp [L_k, div_eq_mul_inv]
  have hsum : ∀ s : Finset (Fin K), ConvexOn ℝ S (fun U ↦ ∑ k ∈ s,
      Phi2 k * (sigmaZSq + (H_DL k * Q_DL).trace.re) / (H_DL k * U).trace.re) := by
    intro s; classical induction s using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) hS
    | @insert a s ha ih =>
      exact ((hterm a).add ih).congr fun U _ ↦ by simp [Finset.sum_insert ha]
  exact (hsum Finset.univ).congr fun U _ ↦ by simp [downlinkLiftedObj_apply]

/-- Corollary of `convexOn_downlinkLiftedObj` under PSD assumptions. -/
theorem convexOn_downlinkLiftedObj_of_posSemidef {ι : Type*} [Fintype ι]
    {Phi2 : Fin K → ℝ} (hPhi : ∀ k, 0 ≤ Phi2 k) {sigmaZSq : ℝ} (hσ : 0 ≤ sigmaZSq)
    {H_DL : Fin K → Matrix ι ι ℂ} (hH : ∀ k, (H_DL k).PosSemidef)
    {Q_DL : Matrix ι ι ℂ} (hQ : Q_DL.PosSemidef) :
    ConvexOn ℝ {U : Matrix ι ι ℂ | U.PosSemidef ∧ ∀ k, 0 < (H_DL k * U).trace.re}
      (fun U ↦ downlinkLiftedObj Phi2 sigmaZSq H_DL U Q_DL) :=
  convexOn_downlinkLiftedObj fun k ↦ mul_nonneg (hPhi k)
    (add_nonneg hσ (re_trace_mul_nonneg_of_posSemidef (hH k) hQ))

/-- Affine / convex dependence of `downlinkLiftedCapMajorant U Q_DL Σ` on `U`. -/
theorem convexOn_downlinkLiftedCapMajorant_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q_DL Sigma_mat : Matrix ι ι ℂ) :
    ConvexOn ℝ Set.univ (fun U ↦ downlinkLiftedCapMajorant U Q_DL Sigma_mat) := by
  let L_u : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun U ↦ (Sigma_mat⁻¹ * U).trace.re
      map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r A ↦ by simp [Complex.real_smul, Matrix.trace_smul, smul_eq_mul] }
  have hc := convexOn_const
    (Real.log Sigma_mat.det.re + (Sigma_mat⁻¹ * Q_DL).trace.re - Real.log Q_DL.det.re)
    (convex_univ : Convex ℝ (Set.univ : Set (Matrix ι ι ℂ)))
  exact ((L_u.convexOn convex_univ).add hc).congr fun U _ ↦ by
    simp only [Pi.add_apply, L_u, LinearMap.coe_mk, AddHom.coe_mk,
      downlinkLiftedCapMajorant_apply, Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring

/-- **Convexity of lifted `(45)` feasible set** wrt `U ⪰ 0`. -/
theorem convex_downlinkLiftedProb45Feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H_DL : Fin K → Matrix ι ι ℂ) (Q_DL Sigma_mat : Matrix ι ι ℂ) (C P_DL : ℝ) :
    Convex ℝ {U : Matrix ι ι ℂ | U.PosSemidef ∧ (∀ k, 0 < (H_DL k * U).trace.re) ∧
      downlinkLiftedCapMajorant U Q_DL Sigma_mat ≤ C + Fintype.card ι ∧
      U.trace.re + Q_DL.trace.re ≤ P_DL} := by
  have hdom := convex_downlinkLiftedDomain H_DL
  have hcap : Convex ℝ {U : Matrix ι ι ℂ |
      downlinkLiftedCapMajorant U Q_DL Sigma_mat ≤ C + Fintype.card ι} := by
    intro U₁ hU₁ U₂ hU₂ a b ha hb hab
    have h := (convexOn_downlinkLiftedCapMajorant_left Q_DL Sigma_mat).2 (Set.mem_univ U₁)
      (Set.mem_univ U₂) ha hb hab
    have h1 := mul_le_mul_of_nonneg_left (show downlinkLiftedCapMajorant U₁ Q_DL Sigma_mat ≤
      C + Fintype.card ι from hU₁) ha
    have h2 := mul_le_mul_of_nonneg_left (show downlinkLiftedCapMajorant U₂ Q_DL Sigma_mat ≤
      C + Fintype.card ι from hU₂) hb
    have hR : a * (C + Fintype.card ι) + b * (C + Fintype.card ι) = C + Fintype.card ι := by
      rw [← add_mul, hab, one_mul]
    change downlinkLiftedCapMajorant (a • U₁ + b • U₂) Q_DL Sigma_mat ≤ C + Fintype.card ι
    simp only [smul_eq_mul] at h; linarith
  have hpow := trace_re_sublevel_convex (ι := ι) Q_DL.trace.re P_DL
  have heq : {U : Matrix ι ι ℂ | U.PosSemidef ∧ (∀ k, 0 < (H_DL k * U).trace.re) ∧
      downlinkLiftedCapMajorant U Q_DL Sigma_mat ≤ C + Fintype.card ι ∧
      U.trace.re + Q_DL.trace.re ≤ P_DL} =
      ({U | U.PosSemidef ∧ ∀ k, 0 < (H_DL k * U).trace.re} ∩
        {U | downlinkLiftedCapMajorant U Q_DL Sigma_mat ≤ C + Fintype.card ι}) ∩
        {U | Q_DL.trace.re + U.trace.re ≤ P_DL} := by
    ext U; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, by linarith⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, by linarith⟩⟩
  rw [heq]; exact (hdom.inter hcap).inter hpow

/-- Feasible set of repaired `u`-subproblem `(45)` retaining both `σ_z²` and `(40)`. -/
def downlinkRepairedProb45Feasible (h_DL : Fin K → Fin M × Fin N → ℂ)
    (Q_DL Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (C P_DL : ℝ) :
    Set (Fin M × Fin N → ℂ) :=
  {u | (∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) ∧
    downlinkCapMajorant u Q_DL Sigma_mat ≤ C + Fintype.card (Fin M × Fin N) ∧
    vecNormSq u + Q_DL.trace.re ≤ P_DL}

theorem downlinkRepairedProb45Feasible_def (h_DL : Fin K → Fin M × Fin N → ℂ)
    (Q_DL Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (C P_DL : ℝ) :
    downlinkRepairedProb45Feasible h_DL Q_DL Sigma_mat C P_DL = {u | (∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) ∧
      downlinkCapMajorant u Q_DL Sigma_mat ≤ C + Fintype.card (Fin M × Fin N) ∧
      vecNormSq u + Q_DL.trace.re ≤ P_DL} := by rfl

theorem mem_downlinkRepairedProb45Feasible_iff (h_DL : Fin K → Fin M × Fin N → ℂ)
    (Q_DL Sigma_mat : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (C P_DL : ℝ)
    (u : Fin M × Fin N → ℂ) :
    u ∈ downlinkRepairedProb45Feasible h_DL Q_DL Sigma_mat C P_DL ↔
      (∀ k, star (h_DL k) ⬝ᵥ u ≠ 0) ∧
      downlinkCapMajorant u Q_DL Sigma_mat ≤ C + Fintype.card (Fin M × Fin N) ∧
      vecNormSq u + Q_DL.trace.re ≤ P_DL := by rfl

/-- Trajectory predicate for **Repaired Algorithm 3**. -/
def IsRepairedAlg3Seq (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ) (u : ℕ → Fin M × Fin N → ℂ)
    (Q_DL Sigma_mat : ℕ → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) : Prop :=
  (u 0, Q_DL 0, Sigma_mat 0) ∈ downlinkRepairedProb2Feasible h_DL C P_DL ∧ ∀ i : ℕ,
    Q_DL (i + 1) ∈ downlinkProb44Feasible (u i) (Sigma_mat i) C P_DL ∧
    IsMinOn (fun Q ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL (u i) Q)
      (downlinkProb44Feasible (u i) (Sigma_mat i) C P_DL) (Q_DL (i + 1)) ∧
    u (i + 1) ∈ downlinkRepairedProb45Feasible h_DL (Q_DL (i + 1)) (Sigma_mat i) C P_DL ∧
    IsMinOn (fun v ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL v (Q_DL (i + 1)))
      (downlinkRepairedProb45Feasible h_DL (Q_DL (i + 1)) (Sigma_mat i) C P_DL) (u (i + 1)) ∧
    Sigma_mat (i + 1) = vecMulVec (u (i + 1)) (star (u (i + 1))) + Q_DL (i + 1)

theorem isRepairedAlg3Seq_def (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ) (u : ℕ → Fin M × Fin N → ℂ)
    (Q_DL Sigma_mat : ℕ → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    IsRepairedAlg3Seq Phi2 sigmaZSq h_DL C P_DL u Q_DL Sigma_mat =
      ((u 0, Q_DL 0, Sigma_mat 0) ∈ downlinkRepairedProb2Feasible h_DL C P_DL ∧ ∀ i : ℕ,
        Q_DL (i + 1) ∈ downlinkProb44Feasible (u i) (Sigma_mat i) C P_DL ∧
        IsMinOn (fun Q ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL (u i) Q)
          (downlinkProb44Feasible (u i) (Sigma_mat i) C P_DL) (Q_DL (i + 1)) ∧
        u (i + 1) ∈ downlinkRepairedProb45Feasible h_DL (Q_DL (i + 1)) (Sigma_mat i) C P_DL ∧
        IsMinOn (fun v ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL v (Q_DL (i + 1)))
          (downlinkRepairedProb45Feasible h_DL (Q_DL (i + 1)) (Sigma_mat i) C P_DL) (u (i + 1)) ∧
        Sigma_mat (i + 1) = vecMulVec (u (i + 1)) (star (u (i + 1))) + Q_DL (i + 1)) := by rfl

theorem isRepairedAlg3Seq_iff (Phi2 : Fin K → ℝ) (sigmaZSq : ℝ)
    (h_DL : Fin K → Fin M × Fin N → ℂ) (C P_DL : ℝ) (u : ℕ → Fin M × Fin N → ℂ)
    (Q_DL Sigma_mat : ℕ → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    IsRepairedAlg3Seq Phi2 sigmaZSq h_DL C P_DL u Q_DL Sigma_mat ↔
      (u 0, Q_DL 0, Sigma_mat 0) ∈ downlinkRepairedProb2Feasible h_DL C P_DL ∧ ∀ i : ℕ,
        Q_DL (i + 1) ∈ downlinkProb44Feasible (u i) (Sigma_mat i) C P_DL ∧
        IsMinOn (fun Q ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL (u i) Q)
          (downlinkProb44Feasible (u i) (Sigma_mat i) C P_DL) (Q_DL (i + 1)) ∧
        u (i + 1) ∈ downlinkRepairedProb45Feasible h_DL (Q_DL (i + 1)) (Sigma_mat i) C P_DL ∧
        IsMinOn (fun v ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL v (Q_DL (i + 1)))
          (downlinkRepairedProb45Feasible h_DL (Q_DL (i + 1)) (Sigma_mat i) C P_DL) (u (i + 1)) ∧
        Sigma_mat (i + 1) = vecMulVec (u (i + 1)) (star (u (i + 1))) + Q_DL (i + 1) := by rfl

/-- **Feasibility preservation of Repaired Algorithm 3**: every iterate stays feasible for `(40)`
and `(39)`. -/
theorem isRepairedAlg3Seq_feasible {Phi2 : Fin K → ℝ} {sigmaZSq : ℝ}
    {h_DL : Fin K → Fin M × Fin N → ℂ} {C P_DL : ℝ} {u : ℕ → Fin M × Fin N → ℂ}
    {Q_DL Sigma_mat : ℕ → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (halg : IsRepairedAlg3Seq Phi2 sigmaZSq h_DL C P_DL u Q_DL Sigma_mat) (i : ℕ) :
    (u i, Q_DL i, Sigma_mat i) ∈ downlinkRepairedProb2Feasible h_DL C P_DL ∧
      (u i, Q_DL i) ∈ downlinkOptProb1Feasible h_DL C P_DL := by
  have h2 : ∀ n, (u n, Q_DL n, Sigma_mat n) ∈ downlinkRepairedProb2Feasible h_DL C P_DL := by
    intro n; induction n with
    | zero => exact halg.1
    | succ k ih =>
      obtain ⟨hQ44, -, hu45, -, hSig⟩ := halg.2 k
      rw [mem_downlinkProb44Feasible_iff] at hQ44
      have hSig_pd : (Sigma_mat (k + 1)).PosDef := by
        rw [hSig]
        exact hQ44.1.posDef.posSemidef_add (Matrix.posSemidef_vecMulVec_self_star (u (k + 1)))
      have hcap_old := downlinkJointCap_raw_le_of_majorant_le hQ44.1.posDef ih.2.1 hu45.2.1
      have hcap_new : downlinkCapMajorant (u (k + 1)) (Q_DL (k + 1)) (Sigma_mat (k + 1)) ≤
          C + Fintype.card (Fin M × Fin N) := by
        rw [hSig, downlinkCapMajorant_eq_at_optimal_sigma _ hQ44.1.posDef]; linarith
      exact ⟨hu45.1, hSig_pd, hQ44.1, hcap_new, hu45.2.2⟩
  exact ⟨h2 i, downlinkOptProb1Feasible_of_repairedProb2 (h2 i)⟩

/-- **Three-step descent and constraint tightening of Repaired Algorithm 3**. -/
theorem isRepairedAlg3Seq_step_descent {Phi2 : Fin K → ℝ} {sigmaZSq : ℝ}
    {h_DL : Fin K → Fin M × Fin N → ℂ} {C P_DL : ℝ} {u : ℕ → Fin M × Fin N → ℂ}
    {Q_DL Sigma_mat : ℕ → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (halg : IsRepairedAlg3Seq Phi2 sigmaZSq h_DL C P_DL u Q_DL Sigma_mat) (i : ℕ) :
    downlinkOptProb1Obj Phi2 sigmaZSq h_DL (u i) (Q_DL (i + 1)) ≤
        downlinkOptProb1Obj Phi2 sigmaZSq h_DL (u i) (Q_DL i) ∧
      downlinkOptProb1Obj Phi2 sigmaZSq h_DL (u (i + 1)) (Q_DL (i + 1)) ≤
        downlinkOptProb1Obj Phi2 sigmaZSq h_DL (u i) (Q_DL (i + 1)) ∧
      downlinkCapMajorant (u (i + 1)) (Q_DL (i + 1)) (Sigma_mat (i + 1)) ≤
        downlinkCapMajorant (u (i + 1)) (Q_DL (i + 1)) (Sigma_mat i) := by
  have hi := (isRepairedAlg3Seq_feasible halg i).1
  obtain ⟨hQ44, hmin44, hu45, hmin45, hSig⟩ := halg.2 i
  rw [mem_downlinkProb44Feasible_iff] at hQ44
  refine ⟨hmin44 ((mem_downlinkProb44Feasible_iff (u i) (Sigma_mat i) C P_DL (Q_DL i)).mpr
      ⟨hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2⟩),
    hmin45 ⟨hi.1, hQ44.2.1, hQ44.2.2⟩, ?_⟩
  rw [hSig, downlinkCapMajorant_eq_at_optimal_sigma _ hQ44.1.posDef]
  linarith [downlinkJointCap_raw_le_majorant_sub_card (u (i + 1)) hQ44.1.posDef hi.2.1]

/-- **Monotonicity of Repaired Algorithm 3**: the objective sequence is `Antitone`. -/
theorem isRepairedAlg3Seq_antitone {Phi2 : Fin K → ℝ} {sigmaZSq : ℝ}
    {h_DL : Fin K → Fin M × Fin N → ℂ} {C P_DL : ℝ} {u : ℕ → Fin M × Fin N → ℂ}
    {Q_DL Sigma_mat : ℕ → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (halg : IsRepairedAlg3Seq Phi2 sigmaZSq h_DL C P_DL u Q_DL Sigma_mat) :
    Antitone (fun i ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL (u i) (Q_DL i)) :=
  antitone_nat_of_succ_le fun i ↦
    have hd := isRepairedAlg3Seq_step_descent halg i
    hd.2.1.trans hd.1

/-- **Monotone convergence of Repaired Algorithm 3**. -/
theorem isRepairedAlg3Seq_tendsto {Phi2 : Fin K → ℝ} (hPhi : ∀ k, 0 ≤ Phi2 k)
    {sigmaZSq : ℝ} (hσ : 0 ≤ sigmaZSq) {h_DL : Fin K → Fin M × Fin N → ℂ} {C P_DL : ℝ}
    {u : ℕ → Fin M × Fin N → ℂ} {Q_DL Sigma_mat : ℕ → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (halg : IsRepairedAlg3Seq Phi2 sigmaZSq h_DL C P_DL u Q_DL Sigma_mat) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun i ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL (u i) (Q_DL i)) atTop (𝓝 L) := by
  let f : ℕ → ℝ := fun i ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL (u i) (Q_DL i)
  have hanti : Antitone f := isRepairedAlg3Seq_antitone halg
  have hnn : ∀ i, 0 ≤ f i := fun i ↦ downlinkOptProb1Obj_nonneg hPhi hσ h_DL (u i)
    ((isRepairedAlg3Seq_feasible halg i).1.2.2.1.posSemidef)
  have hbdd : BddBelow (f '' Set.Ici (0 : ℕ)) := ⟨0, by rintro _ ⟨i, -, rfl⟩; exact hnn i⟩
  refine ⟨sInf (f '' Set.Ici 0), le_csInf ⟨f 0, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_,
    Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici (hanti.antitoneOn _) hbdd⟩
  rintro _ ⟨i, -, rfl⟩; exact hnn i

end SharpRepairs

/-! ### Joint Non-Vacuity Witness (K = 2, N = 2, M = 1) -/

section NonVacuityWitness

private theorem witness_mat_inv :
    (vecMulVec (fun _ : Fin 1 × Fin 2 ↦ (1 : ℂ))
        (star fun _ : Fin 1 × Fin 2 ↦ (1 : ℂ)) + 1)⁻¹ =
      (1 / 3 : ℂ) • ((3 : ℂ) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) -
        vecMulVec (fun _ ↦ 1) (star fun _ ↦ 1)) := by
  refine Matrix.inv_eq_right_inv ?_
  ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
  obtain rfl : m₁ = 0 := Subsingleton.elim m₁ 0
  obtain rfl : m₂ = 0 := Subsingleton.elim m₂ 0
  fin_cases n₁ <;> fin_cases n₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.vecMulVec_apply,
      Matrix.smul_apply, Matrix.sub_apply] <;> norm_num

private theorem witness_det_finOneProdTwo :
    (vecMulVec (fun _ : Fin 1 × Fin 2 ↦ (1 : ℂ))
      (star fun _ : Fin 1 × Fin 2 ↦ (1 : ℂ)) + 1).det = 3 := by
  let e : Fin 1 × Fin 2 ≃ Fin 2 := ⟨fun p ↦ p.2, fun n ↦ (0, n),
    fun ⟨m, _⟩ ↦ Prod.ext (Subsingleton.elim 0 m) rfl, fun _ ↦ rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_two]
  simp [Matrix.vecMulVec_apply]; norm_num

/-- **Joint `K = 2, N = 2, M = 1` non-vacuity witness** simultaneously satisfying `(39)`, Fischer
separation, `(40)`–`(41)` tightness, `(44)`, repaired & lifted `(45)`, and `IsRepairedAlg3Seq`. -/
theorem exists_joint_downlink_optimization_witness :
    let Phi2 : Fin 2 → ℝ := fun _ ↦ 1
    let sigmaZSq : ℝ := 1
    let P_DL : ℝ := 4
    let C : ℝ := Real.log 3
    let h_DL : Fin 2 → Fin 1 × Fin 2 → ℂ := fun k p ↦ if p.2 = k then 1 else 0
    let H_DL : Fin 2 → Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
      fun k ↦ vecMulVec (h_DL k) (star (h_DL k))
    let u₀ : Fin 1 × Fin 2 → ℂ := fun _ ↦ 1
    let Q_n : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Q₀ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ := Matrix.blockDiagonal Q_n
    let Sigma0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ := vecMulVec u₀ (star u₀) + Q₀
    let U₀ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ := vecMulVec u₀ (star u₀)
    let Lifted45 : Set (Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) :=
      {U | U.PosSemidef ∧ (∀ k, 0 < (H_DL k * U).trace.re) ∧
        downlinkLiftedCapMajorant U Q₀ Sigma0 ≤ C + 2 ∧ U.trace.re + Q₀.trace.re ≤ P_DL}
    (0 < sigmaZSq ∧ 0 < P_DL ∧ 0 < C ∧ ∀ k, 0 < Phi2 k) ∧
      Sigma0.PosDef ∧ Sigma0 (0, 0) (0, 1) ≠ 0 ∧ U₀.PosSemidef ∧
      (u₀, Q₀) ∈ downlinkOptProb1Feasible h_DL C P_DL ∧
      downlinkJointCap (unstackVec u₀) Q_n < downlinkPerServerCapSum (unstackVec u₀) Q_n ∧
      (u₀, Q₀, Sigma0) ∈ downlinkRepairedProb2Feasible h_DL C P_DL ∧
      downlinkCapMajorant u₀ Q₀ Sigma0 = C + 2 ∧
      downlinkJointCap_raw u₀ Q₀ = downlinkCapMajorant u₀ Q₀ Sigma0 - 2 ∧
      Q₀ ∈ downlinkProb44Feasible u₀ Sigma0 C P_DL ∧
      IsMinOn (fun Q ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₀ Q)
        (downlinkProb44Feasible u₀ Sigma0 C P_DL) Q₀ ∧
      u₀ ∈ downlinkRepairedProb45Feasible h_DL Q₀ Sigma0 C P_DL ∧
      IsMinOn (fun u ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q₀)
        (downlinkRepairedProb45Feasible h_DL Q₀ Sigma0 C P_DL) u₀ ∧
      U₀ ∈ Lifted45 ∧ Convex ℝ Lifted45 ∧
      IsMinOn (fun U ↦ downlinkLiftedObj Phi2 sigmaZSq H_DL U Q₀) Lifted45 U₀ ∧
      IsRepairedAlg3Seq Phi2 sigmaZSq h_DL C P_DL
        (fun _ ↦ u₀) (fun _ ↦ Q₀) (fun _ ↦ Sigma0) := by
  intro Phi2 sigmaZSq P_DL C h_DL H_DL u₀ Q_n Q₀ Sigma0 U₀ Lifted45
  have hQ0_eq1 : Q₀ = 1 := by
    ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
    obtain rfl : m₁ = 0 := Subsingleton.elim m₁ 0
    obtain rfl : m₂ = 0 := Subsingleton.elim m₂ 0
    fin_cases n₁ <;> fin_cases n₂ <;> simp [Q₀, Q_n, Matrix.blockDiagonal_apply]
  have hQn_pd : ∀ n : Fin 2, IsPosDiag (Q_n n) := fun n ↦
    (isPosDiag_complex_iff (Q_n n)).mpr ⟨fun _ ↦ by simp [Q_n],
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hQ0_pd : IsPosDiag Q₀ := IsPosDiag.blockDiagonal hQn_pd
  have hSig0_pd : Sigma0.PosDef :=
    hQ0_pd.posDef.posSemidef_add (Matrix.posSemidef_vecMulVec_self_star u₀)
  have hSig0_off : Sigma0 (0, 0) (0, 1) ≠ 0 := by
    simp [Sigma0, u₀, hQ0_eq1, Matrix.vecMulVec_apply]
  have hU0_psd : U₀.PosSemidef := Matrix.posSemidef_vecMulVec_self_star u₀
  have h_u0 (k : Fin 2) : star (h_DL k) ⬝ᵥ u₀ = 1 := by
    rw [dotProduct, Fintype.sum_prod_type]; fin_cases k <;> simp [h_DL, u₀]
  have hne0 : ∀ k : Fin 2, star (h_DL k) ⬝ᵥ u₀ ≠ 0 := fun k ↦ by rw [h_u0 k]; exact one_ne_zero
  have hcap_raw : downlinkJointCap_raw u₀ Q₀ = Real.log 3 := by
    rw [downlinkJointCap_raw_apply, hQ0_eq1]
    have hd : (vecMulVec u₀ (star u₀) + 1).det.re = 3 := by
      simpa [u₀] using congrArg Complex.re witness_det_finOneProdTwo
    rw [hd, Matrix.det_one, Complex.one_re, div_one]
  have hpow0 : vecNormSq u₀ + Q₀.trace.re ≤ P_DL := by
    rw [hQ0_eq1]; simp [vecNormSq_def, u₀, Matrix.trace, P_DL]; norm_num
  have hprob1 : (u₀, Q₀) ∈ downlinkOptProb1Feasible h_DL C P_DL :=
    (mem_downlinkOptProb1Feasible_iff h_DL C P_DL u₀ Q₀).mpr ⟨hne0, hcap_raw.le, hQ0_pd, hpow0⟩
  have hfisch : downlinkJointCap (unstackVec u₀) Q_n <
      downlinkPerServerCapSum (unstackVec u₀) Q_n :=
    downlinkJointCap_lt_perServerCapSum (unstackVec u₀) hQn_pd (by decide : (0 : Fin 2) ≠ 1)
      (fun h ↦ by have h0 := congrFun h 0; rw [unstackVec_apply] at h0; exact one_ne_zero h0)
      (fun h ↦ by have h0 := congrFun h 0; rw [unstackVec_apply] at h0; exact one_ne_zero h0)
  have hcard2 : (Fintype.card (Fin 1 × Fin 2) : ℝ) = 2 := by simp
  have hmaj0 : downlinkCapMajorant u₀ Q₀ Sigma0 = C + 2 := by
    rw [show Sigma0 = vecMulVec u₀ (star u₀) + Q₀ from rfl,
      downlinkCapMajorant_eq_at_optimal_sigma u₀ hQ0_pd.posDef, hcap_raw, hcard2]
  have htight0 : downlinkJointCap_raw u₀ Q₀ = downlinkCapMajorant u₀ Q₀ Sigma0 - 2 := by linarith
  have hprob2 : (u₀, Q₀, Sigma0) ∈ downlinkRepairedProb2Feasible h_DL C P_DL :=
    ⟨hne0, hSig0_pd, hQ0_pd, by rw [hmaj0, hcard2], hpow0⟩
  have h44_mem : Q₀ ∈ downlinkProb44Feasible u₀ Sigma0 C P_DL :=
    (mem_downlinkProb44Feasible_iff u₀ Sigma0 C P_DL Q₀).mpr
      ⟨hQ0_pd, by rw [hmaj0, hcard2], hpow0⟩
  have h_Q_quad (k : Fin 2) (M : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) :
      (star (h_DL k) ⬝ᵥ M *ᵥ h_DL k).re = (M (0, k) (0, k)).re := by
    fin_cases k <;> simp [h_DL, dotProduct, mulVec, Fintype.sum_prod_type]
  have h44_min : IsMinOn (fun Q ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₀ Q)
      (downlinkProb44Feasible u₀ Sigma0 C P_DL) Q₀ := by
    intro Q hQ44
    rw [mem_downlinkProb44Feasible_iff] at hQ44
    obtain ⟨hQ, hmajQ, _⟩ := hQ44
    have hq0_pos : 0 < (Q (0, 0) (0, 0)).re := (Complex.pos_iff.mp (hQ.diag_pos (0, 0))).1
    have hq1_pos : 0 < (Q (0, 1) (0, 1)).re := (Complex.pos_iff.mp (hQ.diag_pos (0, 1))).1
    have hSig_inv : Sigma0⁻¹ = (1 / 3 : ℂ) • ((3 : ℂ) •
        (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) - vecMulVec u₀ (star u₀)) := by
      simpa only [Sigma0, hQ0_eq1, u₀] using witness_mat_inv
    have hdetSig : Sigma0.det.re = 3 := by
      simpa [Sigma0, hQ0_eq1, u₀] using congrArg Complex.re witness_det_finOneProdTwo
    have hQ_det : Q.det.re = (Q (0, 0) (0, 0)).re * (Q (0, 1) (0, 1)).re := by
      rw [hQ.complex_det_re, Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_two]
    have htr_u : (Sigma0⁻¹ * vecMulVec u₀ (star u₀)).trace.re = 2 / 3 := by
      rw [trace_mul_vecMulVec, hSig_inv]
      simp [u₀, dotProduct, mulVec, Fintype.sum_prod_type, Matrix.vecMulVec_apply]; norm_num
    have htr_Q : (Sigma0⁻¹ * Q).trace.re =
        (2 / 3) * ((Q (0, 0) (0, 0)).re + (Q (0, 1) (0, 1)).re) := by
      rw [hQ.eq_diagonal, hSig_inv]
      simp [Matrix.trace, Fintype.sum_prod_type, Matrix.mul_apply, u₀, Matrix.vecMulVec_apply]; ring
    rw [downlinkCapMajorant_apply, hdetSig, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      htr_u, htr_Q, hQ_det, hcard2] at hmajQ
    set s : ℝ := (Q (0, 0) (0, 0)).re + (Q (0, 1) (0, 1)).re
    have hs_pos : 0 < s := add_pos hq0_pos hq1_pos
    have hamgm : (Q (0, 0) (0, 0)).re * (Q (0, 1) (0, 1)).re ≤ (s / 2) ^ 2 := by
      nlinarith [sq_nonneg ((Q (0, 0) (0, 0)).re - (Q (0, 1) (0, 1)).re)]
    have hlog_ub : Real.log ((Q (0, 0) (0, 0)).re * (Q (0, 1) (0, 1)).re) ≤ s - 2 := by
      calc Real.log ((Q (0, 0) (0, 0)).re * (Q (0, 1) (0, 1)).re)
          ≤ Real.log ((s / 2) ^ 2) := Real.log_le_log (mul_pos hq0_pos hq1_pos) hamgm
        _ = 2 * Real.log (s / 2) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (s / 2 - 1) := by gcongr; exact Real.log_le_sub_one_of_pos (half_pos hs_pos)
        _ = s - 2 := by ring
    have hs_ge2 : 2 ≤ s := by linarith
    have hevalQ : downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₀ Q = 2 + s := by
      rw [downlinkOptProb1Obj_apply, Fin.sum_univ_two, h_u0 0, h_u0 1, h_Q_quad 0 Q, h_Q_quad 1 Q]
      simp [Phi2, sigmaZSq, s]; ring
    have hevalQ0 : downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₀ Q₀ = 4 := by
      rw [downlinkOptProb1Obj_apply, Fin.sum_univ_two, hQ0_eq1, h_u0 0, h_u0 1,
        h_Q_quad 0 1, h_Q_quad 1 1]
      simp [Phi2, sigmaZSq]; norm_num
    change downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₀ Q₀ ≤
      downlinkOptProb1Obj Phi2 sigmaZSq h_DL u₀ Q; linarith
  have h45_mem : u₀ ∈ downlinkRepairedProb45Feasible h_DL Q₀ Sigma0 C P_DL :=
    ⟨hne0, by rw [hmaj0, hcard2], hpow0⟩
  have htr_HU (k : Fin 2) (U : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) :
      (H_DL k * U).trace.re = (U (0, k) (0, k)).re := by
    rw [show H_DL k = vecMulVec (h_DL k) (star (h_DL k)) from rfl, trace_vecMulVec_mul]
    fin_cases k <;> simp [h_DL, dotProduct, mulVec, Fintype.sum_prod_type]
  have hLifted_mem : U₀ ∈ Lifted45 := ⟨hU0_psd, fun k ↦ by
    rw [htr_HU]; simp [U₀, u₀, Matrix.vecMulVec_apply],
    by rw [downlinkLiftedCapMajorant_vecMulVec_eq, hmaj0],
    by rw [re_trace_vecMulVec_self]; exact hpow0⟩
  have hLifted_conv : Convex ℝ Lifted45 := by
    simpa [Lifted45, hcard2] using convex_downlinkLiftedProb45Feasible H_DL Q₀ Sigma0 C P_DL
  have hLifted_min : IsMinOn (fun U ↦ downlinkLiftedObj Phi2 sigmaZSq H_DL U Q₀) Lifted45 U₀ := by
    intro U ⟨_, hU_pos, _, hpowU⟩
    have ha_pos : 0 < (U (0, 0) (0, 0)).re := by simpa [htr_HU 0 U] using hU_pos 0
    have hb_pos : 0 < (U (0, 1) (0, 1)).re := by simpa [htr_HU 1 U] using hU_pos 1
    have htr_U : U.trace.re = (U (0, 0) (0, 0)).re + (U (0, 1) (0, 1)).re := by
      simp [Matrix.trace, Fintype.sum_prod_type]
    have htr_Q0 : Q₀.trace.re = 2 := by rw [hQ0_eq1]; simp [Matrix.trace]
    have hab_le : (U (0, 0) (0, 0)).re + (U (0, 1) (0, 1)).re ≤ 2 := by linarith
    have hobj_U : downlinkLiftedObj Phi2 sigmaZSq H_DL U Q₀ =
        2 / (U (0, 0) (0, 0)).re + 2 / (U (0, 1) (0, 1)).re := by
      rw [downlinkLiftedObj_apply, Fin.sum_univ_two, htr_HU 0 U, htr_HU 1 U, htr_HU 0 Q₀,
        htr_HU 1 Q₀, hQ0_eq1]; simp [Phi2, sigmaZSq]; ring
    have hobj_U0 : downlinkLiftedObj Phi2 sigmaZSq H_DL U₀ Q₀ = 4 := by
      rw [downlinkLiftedObj_apply, Fin.sum_univ_two, htr_HU 0 U₀, htr_HU 1 U₀, htr_HU 0 Q₀,
        htr_HU 1 Q₀, hQ0_eq1]; simp [Phi2, sigmaZSq, U₀, u₀, Matrix.vecMulVec_apply]; norm_num
    have hid : (2 / (U (0, 0) (0, 0)).re + 2 / (U (0, 1) (0, 1)).re) *
        ((U (0, 0) (0, 0)).re + (U (0, 1) (0, 1)).re) - 8 =
        2 * ((U (0, 0) (0, 0)).re - (U (0, 1) (0, 1)).re) ^ 2 /
          ((U (0, 0) (0, 0)).re * (U (0, 1) (0, 1)).re) := by field_simp; ring
    have hnn : 0 ≤ 2 * ((U (0, 0) (0, 0)).re - (U (0, 1) (0, 1)).re) ^ 2 /
        ((U (0, 0) (0, 0)).re * (U (0, 1) (0, 1)).re) :=
      div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_pos ha_pos hb_pos).le
    change downlinkLiftedObj Phi2 sigmaZSq H_DL U₀ Q₀ ≤
      downlinkLiftedObj Phi2 sigmaZSq H_DL U Q₀
    rw [hobj_U, hobj_U0]; nlinarith [add_pos ha_pos hb_pos]
  have h45_min : IsMinOn (fun u ↦ downlinkOptProb1Obj Phi2 sigmaZSq h_DL u Q₀)
      (downlinkRepairedProb45Feasible h_DL Q₀ Sigma0 C P_DL) u₀ := by
    intro u ⟨hne, hmaj_u, hpow_u⟩
    have hU_mem : vecMulVec u (star u) ∈ Lifted45 :=
      ⟨Matrix.posSemidef_vecMulVec_self_star u, fun k ↦ by
        rw [show H_DL k = vecMulVec (h_DL k) (star (h_DL k)) from rfl,
          re_trace_vecMulVec_mul_vecMulVec]
        exact sq_pos_of_pos (norm_pos_iff.mpr (hne k)),
        by rw [downlinkLiftedCapMajorant_vecMulVec_eq]; simpa [hcard2] using hmaj_u,
        by rw [re_trace_vecMulVec_self]; exact hpow_u⟩
    have h := hLifted_min hU_mem
    change downlinkLiftedObj Phi2 sigmaZSq H_DL U₀ Q₀ ≤
      downlinkLiftedObj Phi2 sigmaZSq H_DL (vecMulVec u (star u)) Q₀ at h
    rwa [downlinkLiftedObj_vecMulVec_eq, downlinkLiftedObj_vecMulVec_eq] at h
  exact ⟨⟨zero_lt_one, by norm_num, Real.log_pos (by norm_num), fun _ ↦ zero_lt_one⟩,
    hSig0_pd, hSig0_off, hU0_psd, hprob1, hfisch, hprob2, hmaj0, htight0, h44_mem, h44_min,
    h45_mem, h45_min, hLifted_mem, hLifted_conv, hLifted_min,
    ⟨hprob2, fun _ ↦ ⟨h44_mem, h44_min, h45_mem, h45_min, rfl⟩⟩⟩

end NonVacuityWitness

end Papers.arxiv_2305_06279
