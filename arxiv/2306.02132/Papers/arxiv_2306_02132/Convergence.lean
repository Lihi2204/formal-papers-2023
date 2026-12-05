module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhen Li, Yang Tang, Yongqing Fan, and
Tingwen Huang, "Formation Control with Unknown Directions and General Coupling Coefficients",
arXiv:2306.02132 (v1), https://arxiv.org/abs/2306.02132v1. Original paper copyright (c) 2023
Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2306_02132.Contraction
public import Papers.arxiv_2306_02132.VertexMatrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exponential Convergence of Planar Formation Control under Misaligned Frames and Signed Topologies

Formalization of Section III-B (nonnegative vertex-matrix intertwining and exponential formation
convergence) and Section IV (`4`-agent square formation under a switching signed directed graph
and time-varying unknown directions) of Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang,
*Formation Control with Unknown Directions and General Coupling Coefficients*
(`arXiv:2306.02132v1`).

1. **Misalignment distortion and effective ergodic contraction rate**:
   worst-case single-agent rotation $\ell_1$ distortion
   `Papers.arxiv_2306_02132.misalignmentDistortion`, its identity with
   `maxColL1Norm (agentRotBlock θ - 1)`, and the effective ergodic rate
   `Papers.arxiv_2306_02132.effectiveErgodicRate` incorporating $2(1 - \alpha + \beta)\rho$.
2. **One-step polytope contraction and nonnegative vertex-matrix intertwining**:
   centering-projector step decomposition
   `Papers.arxiv_2306_02132.one_sub_smul_outLaplacian_transpose_eq_formationProj`, one-step
   lifted-polytope mapping `Papers.arxiv_2306_02132.misaligned_step_mem_smul_liftedPolytope`,
   repaired nonnegative intertwining factorization
   `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_intertwining` (with strict contraction
   `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_strict_contraction`), and aligned case
   `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_intertwining_aligned`.
3. **Discrete- and continuous-time exponential convergence of formation control**:
   repaired convergence theorem `Papers.arxiv_2306_02132.formation_exponential_convergence`
   (positivity of $-\ln(1 - \delta) / h^M$, discrete geometric bound, continuous exponential bound,
   and pairwise displacement convergence) and aligned specialization
   `Papers.arxiv_2306_02132.formation_exponential_convergence_aligned`.
4. **Switching `4`-agent square formation application and joint non-vacuity witness**:
   desired configuration `Papers.arxiv_2306_02132.squareFormationDesired`, initial state
   `Papers.arxiv_2306_02132.squareFormationInitial`, switching signed coupling matrix
   `Papers.arxiv_2306_02132.switchingFourAgentMatrix`, small-angle misalignment profile
   `Papers.arxiv_2306_02132.squareFormationAngles`, trajectory
   `Papers.arxiv_2306_02132.squareFormationTrajectory`, and joint witness
   `Papers.arxiv_2306_02132.squareFormation_achieves_desired_shape`.

## Main declarations

- `Papers.arxiv_2306_02132.misalignmentDistortion`,
  `Papers.arxiv_2306_02132.misalignmentDistortion_nonneg`,
  `Papers.arxiv_2306_02132.misalignmentDistortion_zero`,
  `Papers.arxiv_2306_02132.misalignmentDistortion_le_iff`,
  `Papers.arxiv_2306_02132.misalignmentDistortion_eq_maxColL1Norm_sub_one`
- `Papers.arxiv_2306_02132.effectiveErgodicRate`,
  `Papers.arxiv_2306_02132.effectiveErgodicRate_zero`
- `Papers.arxiv_2306_02132.one_sub_smul_outLaplacian_transpose_eq_formationProj`,
  `Papers.arxiv_2306_02132.misaligned_step_mem_smul_liftedPolytope`,
  `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_intertwining`,
  `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_strict_contraction`,
  `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_intertwining_aligned`
- `Papers.arxiv_2306_02132.formation_exponential_convergence`,
  `Papers.arxiv_2306_02132.formation_exponential_convergence_aligned`
- `Papers.arxiv_2306_02132.squareFormationDesired`,
  `Papers.arxiv_2306_02132.squareFormationInitial`,
  `Papers.arxiv_2306_02132.switchingFourAgentMatrix`,
  `Papers.arxiv_2306_02132.squareFormationAngles`,
  `Papers.arxiv_2306_02132.misalignmentDistortion_squareFormationAngles_le`,
  `Papers.arxiv_2306_02132.squareFormationTrajectory`,
  `Papers.arxiv_2306_02132.squareFormation_achieves_desired_shape`

## Source correspondence

- `P2a.tex` (`arXiv:2306.02132v1`), `\label{S32}`:
  - `\label{lemma6}` (lines 245–259): `Papers.arxiv_2306_02132.misalignmentDistortion`,
    `Papers.arxiv_2306_02132.effectiveErgodicRate`,
    `Papers.arxiv_2306_02132.one_sub_smul_outLaplacian_transpose_eq_formationProj`,
    `Papers.arxiv_2306_02132.misaligned_step_mem_smul_liftedPolytope`,
    `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_intertwining`,
    `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_strict_contraction`,
    `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_intertwining_aligned`.
  - `\label{theorem1}`, `\label{eq11}` (lines 263–301):
    `Papers.arxiv_2306_02132.formation_exponential_convergence`,
    `Papers.arxiv_2306_02132.formation_exponential_convergence_aligned`.
- `P2a.tex` (`arXiv:2306.02132v1`), Section IV
  (`\label{fig:1}`–`\label{fig:4}`, lines 308–341):
  `Papers.arxiv_2306_02132.squareFormationDesired`,
  `Papers.arxiv_2306_02132.squareFormationInitial`,
  `Papers.arxiv_2306_02132.switchingFourAgentMatrix`,
  `Papers.arxiv_2306_02132.squareFormationAngles`,
  `Papers.arxiv_2306_02132.squareFormationTrajectory`,
  `Papers.arxiv_2306_02132.squareFormation_achieves_desired_shape`.

## Formalization notes

- In Subsection III-B (`arXiv:2306.02132v1`, `\label{lemma6}` and `\label{theorem1}`),
  `\label{lemma6}` writes the unperturbed contraction rate $\eta = 1 - \alpha + 2\beta$ for
  arbitrary angles $\theta_k^i \in (-\pi / 2, \pi / 2]$ (and states the existence of $\mathcal{M}_k$
  as an antecedent, though `\label{theorem1}` uses it as a conclusion). For $\theta_k \neq 0$, the
  rotation deviation $\mathcal{R}_k - I_{2N}$ adds an $\ell_1$ perturbation bounded by
  $\|\mathcal{L}_k^\top \otimes I_2\|_1 \|\mathcal{R}_k - I_{2N}\|_1 \le 2(1 - \alpha + \beta)\rho$
  when $\max_i (1 - \cos \theta_k^i + |\sin \theta_k^i|) \le \rho$. The repaired results
  `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_intertwining` and
  `Papers.arxiv_2306_02132.formation_exponential_convergence` use
  $\eta_{\mathrm{eff}} = (1 - \alpha + 2\beta) + 2(1 - \alpha + \beta)\rho$
  (`Papers.arxiv_2306_02132.effectiveErgodicRate`), specializing at $\theta_k = 0$ ($\rho = 0$) to
  $\eta = 1 - \alpha + 2\beta$ in
  `Papers.arxiv_2306_02132.exists_nonneg_matrix_step_intertwining_aligned` and
  `Papers.arxiv_2306_02132.formation_exponential_convergence_aligned`.
- In `\label{theorem1}` (`P2a.tex:264`), the prose gloss swaps "upper" and "lower" for $h^m$ and
  $h^M$, whereas $h_k \in [h^m, h^M]$, $h^m \ge \delta / (1 - \eta)$, and $h^M \le 1 / (2N)$ make
  $h^m$ the lower bound and $h^M$ the upper bound.
- In Section IV (`P2a.tex:329`), the simulation angles approach $\pm \pi / 2$ (exceeding
  $\eta_{\mathrm{eff}} < 1$); `Papers.arxiv_2306_02132.squareFormationAngles` is a small-angle
  witness for the repaired theorem in
  `Papers.arxiv_2306_02132.squareFormation_achieves_desired_shape`.
-/

public section

namespace Papers.arxiv_2306_02132

open Finset Function Set Convex Matrix PaperLib.Matrix
open scoped Kronecker Pointwise

/-! ### 1. Misalignment Distortion and Effective Ergodic Contraction Rate -/

section MisalignmentRate

/-- Worst-case single-agent planar rotation $\ell_1$ distortion
$\max_{i \in \iota} (1 - \cos \theta_i + |\sin \theta_i|)$ of a misalignment profile `θ : ι → ℝ`
on a nonempty finite agent set. -/
@[expose] noncomputable def misalignmentDistortion {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ 1 - Real.cos (θ i) + |Real.sin (θ i)|)

theorem misalignmentDistortion_def {ι : Type*} [Fintype ι] [Nonempty ι] (θ : ι → ℝ) :
    misalignmentDistortion θ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ 1 - Real.cos (θ i) + |Real.sin (θ i)|) := rfl

/-- `misalignmentDistortion θ` is nonnegative for every misalignment profile `θ`. -/
theorem misalignmentDistortion_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (θ : ι → ℝ) :
    0 ≤ misalignmentDistortion θ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hi₀ : 0 ≤ 1 - Real.cos (θ i₀) + |Real.sin (θ i₀)| :=
    add_nonneg (sub_nonneg.mpr (Real.cos_le_one (θ i₀))) (abs_nonneg _)
  exact hi₀.trans
    (Finset.le_sup' (fun i : ι ↦ 1 - Real.cos (θ i) + |Real.sin (θ i)|) (Finset.mem_univ i₀))

@[simp, grind =]
theorem misalignmentDistortion_zero {ι : Type*} [Fintype ι] [Nonempty ι] :
    misalignmentDistortion (0 : ι → ℝ) = 0 := by
  rw [misalignmentDistortion_def]
  simp only [Pi.zero_apply, Real.cos_zero, sub_self, Real.sin_zero, abs_zero, add_zero]
  exact Finset.sup'_const Finset.univ_nonempty 0

/-- Upper-bound characterization of `misalignmentDistortion θ`: bounded by `ρ` iff each agent's
angle satisfies `1 - Real.cos (θ i) + |Real.sin (θ i)| ≤ ρ`. -/
theorem misalignmentDistortion_le_iff {ι : Type*} [Fintype ι] [Nonempty ι] {θ : ι → ℝ} {ρ : ℝ} :
    misalignmentDistortion θ ≤ ρ ↔ ∀ i : ι, 1 - Real.cos (θ i) + |Real.sin (θ i)| ≤ ρ := by
  rw [misalignmentDistortion_def, Finset.sup'_le_iff]
  simp

/-- Identification of `misalignmentDistortion θ` with `maxColL1Norm (agentRotBlock θ - 1)`. -/
theorem misalignmentDistortion_eq_maxColL1Norm_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (θ : ι → ℝ) :
    misalignmentDistortion θ = maxColL1Norm (agentRotBlock θ - 1) := by
  rw [misalignmentDistortion_def, maxColL1Norm_agentRotBlock_sub_one]

/-- Effective ergodic contraction rate
$\eta_{\mathrm{eff}}(\alpha, \beta, \rho) = (1 - \alpha + 2\beta) + 2(1 - \alpha + \beta)\rho$. -/
@[expose] def effectiveErgodicRate (α β ρ : ℝ) : ℝ :=
  (1 - α + 2 * β) + 2 * (1 - α + β) * ρ

theorem effectiveErgodicRate_def (α β ρ : ℝ) :
    effectiveErgodicRate α β ρ = (1 - α + 2 * β) + 2 * (1 - α + β) * ρ := rfl

@[simp, grind =]
theorem effectiveErgodicRate_zero (α β : ℝ) :
    effectiveErgodicRate α β 0 = 1 - α + 2 * β := by
  simp [effectiveErgodicRate_def]

end MisalignmentRate

/-! ### 2. One-Step Polytope Contraction and Nonnegative Matrix Intertwining -/

section StepIntertwining

private lemma step_upper_bound_le_one {ι : Type*} [Fintype ι] [Nontrivial ι] {h : ℝ}
    (hh : h ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ)))) : h ∈ Set.Ioc 0 1 := by
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hcard : (2 : ℝ) ≤ (Fintype.card ι : ℝ) :=
    Nat.ofNat_le_cast.mpr (Fintype.one_lt_card (α := ι))
  rw [div_le_one (by linarith)]
  linarith

private lemma one_sub_step_rate_nonneg {ι : Type*} [Fintype ι] [Nontrivial ι]
    {α β ρ h : ℝ} {A : Matrix ι ι ℝ} {θ : ι → ℝ} (hA : IsGeneralCouplingMatrix α β A)
    (hθ : misalignmentDistortion θ ≤ ρ)
    (hh : h ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ)))) :
    0 ≤ 1 - (1 - effectiveErgodicRate α β ρ) * h := by
  have hh_unit : h ∈ Set.Ioc 0 1 := step_upper_bound_le_one hh
  have hρ_nn : 0 ≤ ρ := (misalignmentDistortion_nonneg θ).trans hθ
  have hη_nn : 0 ≤ effectiveErgodicRate α β ρ := by
    rw [effectiveErgodicRate_def]
    have h1 : 0 ≤ 1 - α + 2 * β := by linarith [hA.alpha_le_half, hA.beta_nonneg]
    have h2 : 0 ≤ 2 * (1 - α + β) := by linarith [hA.alpha_le_half, hA.beta_nonneg]
    nlinarith
  have h1h_nn : 0 ≤ 1 - h := sub_nonneg.mpr hh_unit.2
  nlinarith [hh_unit.1]

/-- Centering-projector decomposition of the transposed one-step formation operator. -/
theorem one_sub_smul_outLaplacian_transpose_eq_formationProj {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (θ : ι → ℝ) (h : ℝ) :
    1 - h • ((A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * agentRotBlock θ) =
      1 - h • (formationProj ι * agentRotBlock θ) +
        h • (formationProj ι *
          (((1 - A.outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * agentRotBlock θ)) := by
  have htr := congrArg Matrix.transpose (one_sub_smul_add_smul_formationProj_eq A θ h).symm
  simpa only [transpose_add, transpose_sub, transpose_one, transpose_smul, transpose_mul,
    transpose_formationProj, ← kroneckerMap_transpose, transpose_transpose, Matrix.mul_assoc]
    using htr

/-- One-step lifted-polytope contraction under unknown planar misalignments:
`1 - h • ((A.outLaplacianᵀ ⊗ₖ 1) * agentRotBlock θ)` maps
`convexHull ℝ (liftedDiffHalfVertices ι)` into
`(1 - (1 - effectiveErgodicRate α β ρ) * h) • convexHull ℝ (liftedDiffHalfVertices ι)`. -/
theorem misaligned_step_mem_smul_liftedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α β ρ h : ℝ} {A : Matrix ι ι ℝ} {θ : ι → ℝ} {x : ι × Fin 2 → ℝ}
    (hA : IsGeneralCouplingMatrix α β A) (hns : IsNeighborShared A)
    (hθ : misalignmentDistortion θ ≤ ρ)
    (hh : h ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ))))
    (hx : x ∈ convexHull ℝ (liftedDiffHalfVertices ι)) :
    (1 - h • ((A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * agentRotBlock θ)) *ᵥ x ∈
      (1 - (1 - effectiveErgodicRate α β ρ) * h) •
        convexHull ℝ (liftedDiffHalfVertices ι) := by
  have hh_unit : h ∈ Set.Ioc 0 1 := step_upper_bound_le_one hh
  have hc : 0 ≤ 1 - (1 - effectiveErgodicRate α β ρ) * h :=
    one_sub_step_rate_nonneg hA hθ hh
  rw [mem_smul_liftedZeroSumCrosspolytope_iff hc]
  set L₂ : Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
    A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hsplit : (1 - h • (L₂ * agentRotBlock θ)) *ᵥ x =
      (1 - h • L₂) *ᵥ x - h • (L₂ *ᵥ ((agentRotBlock θ - 1) *ᵥ x)) := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec,
      smul_mulVec, sub_mulVec (agentRotBlock θ), one_mulVec, mulVec_sub, smul_sub]
    abel
  obtain ⟨halign_norm, halign_hyp⟩ := aligned_step_mapsTo_smul_liftedPolytope hA hns hh_unit hx
  have hx_norm : vecNormL1 x ≤ 1 := by
    have hx_mem : x ∈ liftedZeroSumCrosspolytope ι := by
      rwa [liftedZeroSumCrosspolytope_eq_convexHull]
    exact (mem_liftedZeroSumCrosspolytope_iff.mp hx_mem).1
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · set y : ι × Fin 2 → ℝ := (agentRotBlock θ - 1) *ᵥ x
    have hy_le : vecNormL1 y ≤ ρ := by
      have hmul : vecNormL1 y ≤ maxColL1Norm (agentRotBlock θ - 1) * vecNormL1 x :=
        vecNormL1_mulVec_le_maxColL1Norm (agentRotBlock θ - 1) x
      rw [← misalignmentDistortion_eq_maxColL1Norm_sub_one θ] at hmul
      calc vecNormL1 y ≤ misalignmentDistortion θ * vecNormL1 x := hmul
        _ ≤ misalignmentDistortion θ * 1 :=
            mul_le_mul_of_nonneg_left hx_norm (misalignmentDistortion_nonneg θ)
        _ = misalignmentDistortion θ := mul_one _
        _ ≤ ρ := hθ
    have hLy_le : vecNormL1 (L₂ *ᵥ y) ≤ 2 * (1 - α + β) * ρ := by
      have hmul : vecNormL1 (L₂ *ᵥ y) ≤ maxColL1Norm L₂ * vecNormL1 y :=
        vecNormL1_mulVec_le_maxColL1Norm L₂ y
      have hL_le : maxColL1Norm L₂ ≤ 2 * (1 - α + β) :=
        maxColL1Norm_outLaplacian_transpose_kronecker_le hA
      have hcoeff_nn : 0 ≤ 2 * (1 - α + β) := by linarith [hA.alpha_le_half, hA.beta_nonneg]
      exact hmul.trans (mul_le_mul hL_le hy_le (vecNormL1_nonneg y) hcoeff_nn)
    calc vecNormL1 ((1 - h • L₂) *ᵥ x - h • (L₂ *ᵥ y))
        ≤ vecNormL1 ((1 - h • L₂) *ᵥ x) + vecNormL1 (h • (L₂ *ᵥ y)) := vecNormL1_sub_le _ _
      _ = vecNormL1 ((1 - h • L₂) *ᵥ x) + h * vecNormL1 (L₂ *ᵥ y) := by
          rw [vecNormL1_smul, Real.norm_of_nonneg hh.1.le]
      _ ≤ (1 - (1 - (1 - α + 2 * β)) * h) + h * (2 * (1 - α + β) * ρ) :=
          add_le_add halign_norm (mul_le_mul_of_nonneg_left hLy_le hh.1.le)
      _ = 1 - (1 - effectiveErgodicRate α β ρ) * h := by rw [effectiveErgodicRate_def]; ring
  · have hpert_hyp : L₂ *ᵥ ((agentRotBlock θ - 1) *ᵥ x) ∈ liftedZeroSumHyperplane ι := by
      have hproj : L₂ *ᵥ ((agentRotBlock θ - 1) *ᵥ x) =
          formationProj ι *ᵥ (L₂ *ᵥ ((agentRotBlock θ - 1) *ᵥ x)) := by
        dsimp only [L₂]
        rw [mulVec_mulVec _ (formationProj ι), formationProj_mul_outLaplacian_transpose_kronecker]
      rw [hproj]
      exact formationProj_mulVec_mem_liftedZeroSumHyperplane _
    have hsub_eq : (1 - h • L₂) *ᵥ x - h • (L₂ *ᵥ ((agentRotBlock θ - 1) *ᵥ x)) =
        (1 - h • L₂) *ᵥ x + (-h) • (L₂ *ᵥ ((agentRotBlock θ - 1) *ᵥ x)) := by
      rw [neg_smul, sub_eq_add_neg]
    rw [hsub_eq]
    exact add_mem_liftedZeroSumHyperplane halign_hyp
      (smul_mem_liftedZeroSumHyperplane (-h) hpert_hyp)

/-- Nonnegative vertex-matrix intertwining under bounded planar misalignments: there exists an
entrywise nonnegative matrix `M` intertwining the transposed step matrix with
`liftedDiffVertexMatrix ι` and satisfying
`maxColL1Norm M ≤ 1 - (1 - effectiveErgodicRate α β ρ) * h k`. -/
theorem exists_nonneg_matrix_step_intertwining {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α β ρ : ℝ} (A : ℕ → Matrix ι ι ℝ) (θ : ℕ → ι → ℝ) (h : ℕ → ℝ) (k : ℕ)
    (hA : IsGeneralCouplingMatrix α β (A k)) (hns : IsNeighborShared (A k))
    (hθ : misalignmentDistortion (θ k) ≤ ρ)
    (hh : h k ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ)))) :
    ∃ M : Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ,
      (∀ r s, 0 ≤ M r s) ∧
        (1 - h k • (((A k).outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          agentRotBlock (θ k))) * liftedDiffVertexMatrix ι =
          liftedDiffVertexMatrix ι * M ∧
        maxColL1Norm M ≤ 1 - (1 - effectiveErgodicRate α β ρ) * h k :=
  exists_nonneg_matrix_mul_liftedDiffVertexMatrix_eq
    (one_sub_step_rate_nonneg hA hθ hh)
    fun _ hw ↦ misaligned_step_mem_smul_liftedPolytope hA hns hθ hh (subset_convexHull ℝ _ hw)

/-- Strict $\ell_1$ contraction form of `exists_nonneg_matrix_step_intertwining` when
`effectiveErgodicRate α β ρ < 1`. -/
theorem exists_nonneg_matrix_step_strict_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α β ρ : ℝ} (A : ℕ → Matrix ι ι ℝ) (θ : ℕ → ι → ℝ) (h : ℕ → ℝ) (k : ℕ)
    (hA : IsGeneralCouplingMatrix α β (A k)) (hns : IsNeighborShared (A k))
    (hθ : misalignmentDistortion (θ k) ≤ ρ) (hη : effectiveErgodicRate α β ρ < 1)
    (hh : h k ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ)))) :
    ∃ M : Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ,
      (∀ r s, 0 ≤ M r s) ∧
        (1 - h k • (((A k).outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          agentRotBlock (θ k))) * liftedDiffVertexMatrix ι =
          liftedDiffVertexMatrix ι * M ∧
        maxColL1Norm M ≤ 1 - (1 - effectiveErgodicRate α β ρ) * h k ∧
        maxColL1Norm M < 1 := by
  obtain ⟨M, hM_nn, hM_eq, hM_le⟩ :=
    exists_nonneg_matrix_step_intertwining A θ h k hA hns hθ hh
  have hlt : 1 - (1 - effectiveErgodicRate α β ρ) * h k < 1 := by
    have hprod_pos : 0 < (1 - effectiveErgodicRate α β ρ) * h k :=
      mul_pos (sub_pos.mpr hη) hh.1
    linarith
  exact ⟨M, hM_nn, hM_eq, hM_le, hM_le.trans_lt hlt⟩

/-- Aligned nonnegative vertex-matrix intertwining (`θ = 0`) with unperturbed contraction bound
`maxColL1Norm M ≤ 1 - (1 - (1 - α + 2 * β)) * h k`. -/
theorem exists_nonneg_matrix_step_intertwining_aligned {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α β : ℝ} (A : ℕ → Matrix ι ι ℝ) (h : ℕ → ℝ) (k : ℕ)
    (hA : IsGeneralCouplingMatrix α β (A k)) (hns : IsNeighborShared (A k))
    (hh : h k ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ)))) :
    ∃ M : Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ,
      (∀ r s, 0 ≤ M r s) ∧
        (1 - h k • ((A k).outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
          liftedDiffVertexMatrix ι =
          liftedDiffVertexMatrix ι * M ∧
        maxColL1Norm M ≤ 1 - (1 - (1 - α + 2 * β)) * h k := by
  have hθ0 : misalignmentDistortion (0 : ι → ℝ) ≤ 0 := by simp
  have hstep := exists_nonneg_matrix_step_intertwining A (fun _ ↦ (0 : ι → ℝ)) h k hA hns hθ0 hh
  have hrot0 : agentRotBlock (0 : ι → ℝ) = 1 := agentRotBlock_zero
  rwa [hrot0, Matrix.mul_one, effectiveErgodicRate_zero] at hstep

end StepIntertwining

/-! ### 3. Exponential Convergence of Planar Formation Control -/

section ExponentialConvergence

private lemma pow_eq_exp_natCast_mul_log {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ k = Real.exp ((k : ℝ) * Real.log x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add, Real.exp_log hx]

private lemma time_elapsed_le_mul_upper {t h : ℕ → ℝ} {hM : ℝ}
    (ht : ∀ k, h k = t (k + 1) - t k) (hh_upper : ∀ k, h k ≤ hM) (k : ℕ) :
    t k - t 0 ≤ (k : ℝ) * hM := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : t (k + 1) - t 0 = (t k - t 0) + h k := by linarith [ht k]
    rw [hstep, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ih (hh_upper k)

/-- Exponential convergence of discrete-time planar formation control under time-varying signed
graphs and unknown planar frame misalignments with `effectiveErgodicRate α β ρ < 1`:
1. `-Real.log (1 - δ) / hM > 0`;
2. `‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖` decays geometrically at rate
   `(1 - δ) ^ k`;
3. `‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖` satisfies the continuous-time
   exponential bound with rate `-Real.log (1 - δ) / hM`;
4. every pairwise relative displacement error `‖p k i - p k j - d i + d j‖` converges to `0`. -/
theorem formation_exponential_convergence {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {α β ρ δ hm hM : ℝ} {A : ℕ → Matrix ι ι ℝ} {θ : ℕ → ι → ℝ} {t h : ℕ → ℝ}
    {p : ℕ → ι → Fin 2 → ℝ} {d : ι → Fin 2 → ℝ}
    (hA : ∀ k, IsGeneralCouplingMatrix α β (A k)) (hns : ∀ k, IsNeighborShared (A k))
    (hθ : ∀ k, misalignmentDistortion (θ k) ≤ ρ) (hη : effectiveErgodicRate α β ρ < 1)
    (hδ : δ ∈ Set.Ioo 0 1) (ht : ∀ k, h k = t (k + 1) - t k)
    (hh : ∀ k, h k ∈ Set.Icc hm hM) (hhM : hM ≤ 1 / (2 * (Fintype.card ι : ℝ)))
    (hhm : δ / (1 - effectiveErgodicRate α β ρ) ≤ hm)
    (hp : ∀ k i, p (k + 1) i = p k i + h k • formationControlInput (A k) (θ k) (p k) d i) :
    0 < -Real.log (1 - δ) / hM ∧
      (∀ k : ℕ,
        ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖ ≤
          (1 - δ) ^ k * maxColL1Norm (liftedDiffVertexMatrix ι) *
            ‖formationErrorVec (p 0) d‖) ∧
      (∀ k : ℕ,
        ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖ ≤
          Real.exp ((Real.log (1 - δ) / hM) * (t k - t 0)) *
            maxColL1Norm (liftedDiffVertexMatrix ι) * ‖formationErrorVec (p 0) d‖) ∧
      (∀ i j : ι,
        Filter.Tendsto (fun k ↦ ‖p k i - p k j - d i + d j‖) Filter.atTop (nhds 0)) := by
  have h1η_pos : 0 < 1 - effectiveErgodicRate α β ρ := sub_pos.mpr hη
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have h1δ_lt : 1 - δ < 1 := sub_lt_self 1 hδ.1
  have hhm_pos : 0 < hm := (div_pos hδ.1 h1η_pos).trans_le hhm
  have hhM_pos : 0 < hM := hhm_pos.trans_le ((hh 0).1.trans (hh 0).2)
  have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg h1δ_pos h1δ_lt
  have hrate_pos : 0 < -Real.log (1 - δ) / hM := div_pos (neg_pos.mpr hlog_neg) hhM_pos
  have hh_ioc : ∀ j, h j ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ))) := fun j ↦
    ⟨hhm_pos.trans_le (hh j).1, (hh j).2.trans hhM⟩
  have hstep_le : ∀ j, 1 - (1 - effectiveErgodicRate α β ρ) * h j ≤ 1 - δ := fun j ↦ by
    have hmul : δ ≤ h j * (1 - effectiveErgodicRate α β ρ) :=
      (div_le_iff₀ h1η_pos).mp (hhm.trans (hh j).1)
    linarith
  have hdisc : ∀ k : ℕ,
      ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖ ≤
        (1 - δ) ^ k * maxColL1Norm (liftedDiffVertexMatrix ι) *
          ‖formationErrorVec (p 0) d‖ := fun k ↦ by
    have hprod := norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le_prod
      (μ := fun _ ↦ 1 - δ) (k := k) hp fun j _ ↦ by
        obtain ⟨M, _, hM_eq, hM_le⟩ :=
          exists_nonneg_matrix_step_intertwining A θ h j (hA j) (hns j) (hθ j) (hh_ioc j)
        exact ⟨M, hM_eq, hM_le.trans (hstep_le j)⟩
    simpa only [Finset.prod_const, Finset.card_range] using hprod
  have hcont : ∀ k : ℕ,
      ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖ ≤
        Real.exp ((Real.log (1 - δ) / hM) * (t k - t 0)) *
          maxColL1Norm (liftedDiffVertexMatrix ι) * ‖formationErrorVec (p 0) d‖ := fun k ↦ by
    have ht_le : t k - t 0 ≤ (k : ℝ) * hM :=
      time_elapsed_le_mul_upper ht (fun j ↦ (hh j).2) k
    have hslope_neg : Real.log (1 - δ) / hM ≤ 0 :=
      (div_neg_of_neg_of_pos hlog_neg hhM_pos).le
    have hexp_arg : (k : ℝ) * Real.log (1 - δ) ≤ (Real.log (1 - δ) / hM) * (t k - t 0) := by
      have hmul := mul_le_mul_of_nonpos_left ht_le hslope_neg
      have hcancel : (Real.log (1 - δ) / hM) * ((k : ℝ) * hM) = (k : ℝ) * Real.log (1 - δ) := by
        have hhM_ne : hM ≠ 0 := hhM_pos.ne'
        field_simp
      rwa [hcancel] at hmul
    have hpow_le : (1 - δ) ^ k ≤ Real.exp ((Real.log (1 - δ) / hM) * (t k - t 0)) := by
      rw [pow_eq_exp_natCast_mul_log h1δ_pos k]
      exact Real.exp_le_exp.mpr hexp_arg
    have hrhs_nn : 0 ≤ maxColL1Norm (liftedDiffVertexMatrix ι) * ‖formationErrorVec (p 0) d‖ :=
      mul_nonneg (maxColL1Norm_nonneg _) (norm_nonneg _)
    calc ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖
        ≤ (1 - δ) ^ k * maxColL1Norm (liftedDiffVertexMatrix ι) *
            ‖formationErrorVec (p 0) d‖ := hdisc k
      _ = (1 - δ) ^ k * (maxColL1Norm (liftedDiffVertexMatrix ι) *
            ‖formationErrorVec (p 0) d‖) := mul_assoc _ _ _
      _ ≤ Real.exp ((Real.log (1 - δ) / hM) * (t k - t 0)) *
            (maxColL1Norm (liftedDiffVertexMatrix ι) * ‖formationErrorVec (p 0) d‖) :=
          mul_le_mul_of_nonneg_right hpow_le hrhs_nn
      _ = Real.exp ((Real.log (1 - δ) / hM) * (t k - t 0)) *
            maxColL1Norm (liftedDiffVertexMatrix ι) * ‖formationErrorVec (p 0) d‖ :=
          (mul_assoc _ _ _).symm
  have htend_vertex :
      Filter.Tendsto
        (fun k ↦ ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖)
        Filter.atTop (nhds 0) := by
    let C : ℝ := maxColL1Norm (liftedDiffVertexMatrix ι) * ‖formationErrorVec (p 0) d‖
    have hpow_zero : Filter.Tendsto (fun k : ℕ ↦ (1 - δ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1δ_pos.le h1δ_lt
    have hbound_zero : Filter.Tendsto (fun k : ℕ ↦ (1 - δ) ^ k * C) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hpow_zero.mul_const C
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hdisc k).trans_eq (mul_assoc _ _ _)) hbound_zero
  exact ⟨hrate_pos, hdisc, hcont, fun i j ↦
    tendsto_sub_formationError_of_tendsto_liftedDiffVertexMatrix htend_vertex i j⟩

/-- Aligned specialization (`θ = 0`) of `formation_exponential_convergence` at rate
`1 - α + 2 * β`. -/
theorem formation_exponential_convergence_aligned {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α β δ hm hM : ℝ} {A : ℕ → Matrix ι ι ℝ} {t h : ℕ → ℝ}
    {p : ℕ → ι → Fin 2 → ℝ} {d : ι → Fin 2 → ℝ}
    (hA : ∀ k, IsGeneralCouplingMatrix α β (A k)) (hns : ∀ k, IsNeighborShared (A k))
    (hδ : δ ∈ Set.Ioo 0 1) (ht : ∀ k, h k = t (k + 1) - t k)
    (hh : ∀ k, h k ∈ Set.Icc hm hM) (hhM : hM ≤ 1 / (2 * (Fintype.card ι : ℝ)))
    (hhm : δ / (1 - (1 - α + 2 * β)) ≤ hm)
    (hp : ∀ k i, p (k + 1) i = p k i + h k • formationControlInput (A k) 0 (p k) d i) :
    0 < -Real.log (1 - δ) / hM ∧
      (∀ k : ℕ,
        ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖ ≤
          (1 - δ) ^ k * maxColL1Norm (liftedDiffVertexMatrix ι) *
            ‖formationErrorVec (p 0) d‖) ∧
      (∀ k : ℕ,
        ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖ ≤
          Real.exp ((Real.log (1 - δ) / hM) * (t k - t 0)) *
            maxColL1Norm (liftedDiffVertexMatrix ι) * ‖formationErrorVec (p 0) d‖) ∧
      (∀ i j : ι,
        Filter.Tendsto (fun k ↦ ‖p k i - p k j - d i + d j‖) Filter.atTop (nhds 0)) := by
  have hη0 : effectiveErgodicRate α β 0 < 1 := by
    rw [effectiveErgodicRate_zero]
    exact (hA 0).one_sub_alpha_add_two_mul_beta_lt_one
  have hhm0 : δ / (1 - effectiveErgodicRate α β 0) ≤ hm := by
    rwa [effectiveErgodicRate_zero]
  exact formation_exponential_convergence (θ := fun _ ↦ (0 : ι → ℝ)) (ρ := 0)
    hA hns (fun _ ↦ by simp) hη0 hδ ht hh hhM hhm0 hp

end ExponentialConvergence

/-! ### 4. Switching `4`-Agent Square Formation Application and Joint Non-Vacuity Witness -/

section SquareFormationExample

/-- Desired planar square formation configuration of side length `5` for `4` agents:
`![0, 0]`, `![5, 0]`, `![5, 5]`, `![0, 5]`. -/
@[expose] def squareFormationDesired : Fin 4 → Fin 2 → ℝ :=
  ![![0, 0], ![5, 0], ![5, 5], ![0, 5]]

theorem squareFormationDesired_def :
    squareFormationDesired = ![![0, 0], ![5, 0], ![5, 5], ![0, 5]] := rfl

@[simp, grind =] theorem squareFormationDesired_zero : squareFormationDesired 0 = ![0, 0] := rfl
@[simp, grind =] theorem squareFormationDesired_one : squareFormationDesired 1 = ![5, 0] := rfl
@[simp, grind =] theorem squareFormationDesired_two : squareFormationDesired 2 = ![5, 5] := rfl
@[simp, grind =] theorem squareFormationDesired_three : squareFormationDesired 3 = ![0, 5] := rfl

/-- Initial planar positions of the `4` agents:
`![-6, 2]`, `![9, -10]`, `![3, 0]`, `![0, 16]`. -/
@[expose] def squareFormationInitial : Fin 4 → Fin 2 → ℝ :=
  ![![-6, 2], ![9, -10], ![3, 0], ![0, 16]]

theorem squareFormationInitial_def :
    squareFormationInitial = ![![-6, 2], ![9, -10], ![3, 0], ![0, 16]] := rfl

@[simp, grind =] theorem squareFormationInitial_zero : squareFormationInitial 0 = ![-6, 2] := rfl
@[simp, grind =] theorem squareFormationInitial_one : squareFormationInitial 1 = ![9, -10] := rfl
@[simp, grind =] theorem squareFormationInitial_two : squareFormationInitial 2 = ![3, 0] := rfl
@[simp, grind =] theorem squareFormationInitial_three : squareFormationInitial 3 = ![0, 16] := rfl

/-- Time-varying `2`-mode switching `4`-agent signed coupling matrix with positive weights `1 / 5`
and negative weights `-(2 / 25)`, alternating between `signedFourAgentMatrix` and its
`Equiv.swap 0 2` vertex-relabeled counterpart. -/
@[expose] noncomputable def switchingFourAgentMatrix (k : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  if Even k then signedFourAgentMatrix
  else signedFourAgentMatrix.submatrix (Equiv.swap 0 2) (Equiv.swap 0 2)

theorem switchingFourAgentMatrix_def (k : ℕ) :
    switchingFourAgentMatrix k =
      if Even k then signedFourAgentMatrix
      else signedFourAgentMatrix.submatrix (Equiv.swap 0 2) (Equiv.swap 0 2) := rfl

@[simp, grind =]
theorem switchingFourAgentMatrix_of_even {k : ℕ} (hk : Even k) :
    switchingFourAgentMatrix k = signedFourAgentMatrix :=
  ite_eq_left hk

@[simp, grind =]
theorem switchingFourAgentMatrix_of_not_even {k : ℕ} (hk : ¬ Even k) :
    switchingFourAgentMatrix k =
      signedFourAgentMatrix.submatrix (Equiv.swap 0 2) (Equiv.swap 0 2) :=
  ite_eq_right hk

private lemma isGeneralCouplingMatrix_submatrix_equiv {ι : Type*} [Fintype ι] {α β : ℝ}
    {A : Matrix ι ι ℝ} (σ : ι ≃ ι) (hA : IsGeneralCouplingMatrix α β A) :
    IsGeneralCouplingMatrix α β (A.submatrix σ σ) := by
  rw [isGeneralCouplingMatrix_iff]
  refine ⟨hA.alpha_mem_Ioc, hA.beta_mem_Ico, fun i ↦ hA.diag_eq_zero (σ i),
    fun i j hij ↦ hA.mem_Ico_of_pos hij, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hsum : (∑ j with 0 < A (σ i) (σ j), A (σ i) (σ j)) =
        ∑ j with 0 < A (σ i) j, A (σ i) j :=
      Finset.sum_equiv σ (fun j ↦ by simp) (fun j _ ↦ rfl)
    exact hsum.trans_le (hA.sum_pos_le (σ i))
  · have hsum : (∑ j with A (σ i) (σ j) < 0, A (σ i) (σ j)) =
        ∑ j with A (σ i) j < 0, A (σ i) j :=
      Finset.sum_equiv σ (fun j ↦ by simp) (fun j _ ↦ rfl)
    exact (hA.neg_beta_le_sum_neg (σ i)).trans_eq hsum.symm

private lemma isNeighborShared_submatrix_equiv {ι : Type*} {A : Matrix ι ι ℝ} (σ : ι ≃ ι)
    (hns : IsNeighborShared A) : IsNeighborShared (A.submatrix σ σ) := by
  intro p q hpq
  obtain ⟨i₀, hp₀, hq₀⟩ := hns (σ.injective.ne hpq)
  refine ⟨σ.symm i₀, fun hp ↦ ?_, fun hq ↦ ?_⟩
  · have hp' : σ p ≠ i₀ := fun h ↦ hp (σ.injective (by simpa using h))
    obtain ⟨hne, hpos⟩ := (mem_posEdgeSet_iff _ _).mp (hp₀ hp')
    exact (mem_posEdgeSet_iff _ _).mpr
      ⟨fun h ↦ hne (by simpa using congrArg σ h), by simpa using hpos⟩
  · have hq' : σ q ≠ i₀ := fun h ↦ hq (σ.injective (by simpa using h))
    obtain ⟨hne, hpos⟩ := (mem_posEdgeSet_iff _ _).mp (hq₀ hq')
    exact (mem_posEdgeSet_iff _ _).mpr
      ⟨fun h ↦ hne (by simpa using congrArg σ h), by simpa using hpos⟩

/-- Nonzero, strictly time- and agent-varying planar misalignment profile
`squareFormationAngles k i = 1 / (300 * (k + 1) * (i + 1))` lying in `(-π / 2, π / 2]`. -/
@[expose] noncomputable def squareFormationAngles (k : ℕ) (i : Fin 4) : ℝ :=
  1 / (300 * ((k : ℝ) + 1) * ((i.val : ℝ) + 1))

theorem squareFormationAngles_def (k : ℕ) (i : Fin 4) :
    squareFormationAngles k i = 1 / (300 * ((k : ℝ) + 1) * ((i.val : ℝ) + 1)) := rfl

private lemma squareFormationAngles_pos (k : ℕ) (i : Fin 4) : 0 < squareFormationAngles k i := by
  rw [squareFormationAngles_def]
  positivity

private lemma squareFormationAngles_le_inv_300 (k : ℕ) (i : Fin 4) :
    squareFormationAngles k i ≤ 1 / 300 := by
  rw [squareFormationAngles_def]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hi : (1 : ℝ) ≤ (i.val : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg i.val)
  have hden : (300 : ℝ) ≤ 300 * ((k : ℝ) + 1) * ((i.val : ℝ) + 1) := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hden

private lemma squareFormationAngles_mem_Ioc (k : ℕ) (i : Fin 4) :
    squareFormationAngles k i ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2) := by
  have hpos := squareFormationAngles_pos k i
  have hle := squareFormationAngles_le_inv_300 k i
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  exact ⟨by linarith, by linarith⟩

private lemma squareFormationAngles_succ_ne (k : ℕ) (i : Fin 4) :
    squareFormationAngles (k + 1) i ≠ squareFormationAngles k i := by
  rw [squareFormationAngles_def, squareFormationAngles_def]
  have hi_pos : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < 300 * ((k : ℝ) + 1) * ((i.val : ℝ) + 1) := by positivity
  have hlt_den : 300 * ((k : ℝ) + 1) * ((i.val : ℝ) + 1) <
      300 * (((k + 1 : ℕ) : ℝ) + 1) * ((i.val : ℝ) + 1) := by
    push_cast
    nlinarith
  exact (one_div_lt_one_div_of_lt hden_pos hlt_den).ne

/-- At every step `k`, `misalignmentDistortion (squareFormationAngles k) ≤ 1 / 100`. -/
theorem misalignmentDistortion_squareFormationAngles_le (k : ℕ) :
    misalignmentDistortion (squareFormationAngles k) ≤ 1 / 100 := by
  rw [misalignmentDistortion_le_iff]
  intro i
  set θ : ℝ := squareFormationAngles k i
  have hθ_pos : 0 < θ := squareFormationAngles_pos k i
  have hθ_le : θ ≤ 1 / 300 := squareFormationAngles_le_inv_300 k i
  have hcos_id : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    have hdouble : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      nth_rw 1 [h2]
      exact Real.cos_two_mul' (θ / 2)
    have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hsin_half_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq := mul_self_le_mul_self (abs_nonneg _) habs
    simpa only [← sq, sq_abs] using hsq
  have hsin_abs : |Real.sin θ| ≤ θ := Real.abs_sin_le_abs.trans_eq (abs_of_pos hθ_pos)
  nlinarith

/-- Closed-loop discrete-time position trajectory of the `4`-agent square formation system
initialized at `squareFormationInitial` under `switchingFourAgentMatrix`, `squareFormationAngles`,
`squareFormationDesired`, and constant sampling step `1 / 8`. -/
@[expose] noncomputable def squareFormationTrajectory : ℕ → Fin 4 → Fin 2 → ℝ
  | 0 => squareFormationInitial
  | k + 1 => fun i ↦ squareFormationTrajectory k i +
      (1 / 8 : ℝ) • formationControlInput (switchingFourAgentMatrix k)
        (squareFormationAngles k) (squareFormationTrajectory k) squareFormationDesired i

@[simp, grind =]
theorem squareFormationTrajectory_zero :
    squareFormationTrajectory 0 = squareFormationInitial := rfl

@[simp, grind =]
theorem squareFormationTrajectory_succ (k : ℕ) (i : Fin 4) :
    squareFormationTrajectory (k + 1) i =
      squareFormationTrajectory k i +
        (1 / 8 : ℝ) • formationControlInput (switchingFourAgentMatrix k)
          (squareFormationAngles k) (squareFormationTrajectory k) squareFormationDesired i := rfl

/-- Joint non-vacuity and convergence witness for the `4`-agent planar square formation system:
time-varying switching topology, nonempty positive and negative edge sets, nonzero strictly
time-varying misalignment angles in `(-π / 2, π / 2]`, nonzero initial formation error,
geometric and continuous exponential error decay with `δ = 7 / 2500` and `h = 1 / 8`, and
asymptotic convergence of all pairwise relative displacements. -/
theorem squareFormation_achieves_desired_shape :
    switchingFourAgentMatrix 0 ≠ switchingFourAgentMatrix 1 ∧
      (∀ k : ℕ, (posEdgeSet (switchingFourAgentMatrix k)).Nonempty ∧
        (negEdgeSet (switchingFourAgentMatrix k)).Nonempty) ∧
      (∀ k : ℕ, ∀ i : Fin 4,
        squareFormationAngles k i ≠ 0 ∧
          squareFormationAngles (k + 1) i ≠ squareFormationAngles k i ∧
          squareFormationAngles k i ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2)) ∧
      0 < ‖(liftedDiffVertexMatrix (Fin 4))ᵀ *ᵥ
        formationErrorVec (squareFormationTrajectory 0) squareFormationDesired‖ ∧
      (∀ k : ℕ,
        ‖(liftedDiffVertexMatrix (Fin 4))ᵀ *ᵥ
          formationErrorVec (squareFormationTrajectory k) squareFormationDesired‖ ≤
          (1 - 7 / 2500 : ℝ) ^ k *
            ‖formationErrorVec squareFormationInitial squareFormationDesired‖) ∧
      (∀ k : ℕ,
        ‖(liftedDiffVertexMatrix (Fin 4))ᵀ *ᵥ
          formationErrorVec (squareFormationTrajectory k) squareFormationDesired‖ ≤
          Real.exp ((Real.log (1 - 7 / 2500) / (1 / 8)) * ((k : ℝ) / 8)) *
            ‖formationErrorVec squareFormationInitial squareFormationDesired‖) ∧
      (∀ i j : Fin 4,
        Filter.Tendsto
          (fun k ↦ ‖squareFormationTrajectory k i - squareFormationTrajectory k j -
            squareFormationDesired i + squareFormationDesired j‖)
          Filter.atTop (nhds 0)) := by
  obtain ⟨hpos₀, hneg₀, hgc₀, hns₀, -, -⟩ := signedFourAgentMatrix_properties
  have hmodes_ne : switchingFourAgentMatrix 0 ≠ switchingFourAgentMatrix 1 := by
    intro heq
    have hval := congrArg (fun M ↦ M 0 3) heq
    rw [switchingFourAgentMatrix_of_even ⟨0, rfl⟩,
      switchingFourAgentMatrix_of_not_even Nat.not_even_one] at hval
    simp [Equiv.swap_apply_def] at hval
  have hedges : ∀ k : ℕ, (posEdgeSet (switchingFourAgentMatrix k)).Nonempty ∧
      (negEdgeSet (switchingFourAgentMatrix k)).Nonempty := fun k ↦ by
    by_cases hk : Even k
    · rw [switchingFourAgentMatrix_of_even hk]
      exact ⟨hpos₀, hneg₀⟩
    · rw [switchingFourAgentMatrix_of_not_even hk]
      exact ⟨⟨(1, 2), by simp [Equiv.swap_apply_def]⟩, ⟨(3, 0), by simp [Equiv.swap_apply_def]⟩⟩
  have hangles : ∀ k : ℕ, ∀ i : Fin 4,
      squareFormationAngles k i ≠ 0 ∧
        squareFormationAngles (k + 1) i ≠ squareFormationAngles k i ∧
        squareFormationAngles k i ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2) := fun k i ↦
    ⟨(squareFormationAngles_pos k i).ne', squareFormationAngles_succ_ne k i,
      squareFormationAngles_mem_Ioc k i⟩
  have hinit_pos :
      0 < ‖(liftedDiffVertexMatrix (Fin 4))ᵀ *ᵥ
        formationErrorVec (squareFormationTrajectory 0) squareFormationDesired‖ := by
    rw [squareFormationTrajectory_zero]
    let pq01 : OffDiagPair (Fin 4) := ⟨(0, 1), by decide⟩
    have hcoord :
        (((liftedDiffVertexMatrix (Fin 4))ᵀ *ᵥ
          formationErrorVec squareFormationInitial squareFormationDesired) (pq01, 0)) = -5 := by
      rw [liftedDiffVertexMatrix_transpose_mulVec_apply]
      norm_num [pq01]
    have hle := norm_le_pi_norm
      ((liftedDiffVertexMatrix (Fin 4))ᵀ *ᵥ
        formationErrorVec squareFormationInitial squareFormationDesired) (pq01, 0)
    rw [hcoord] at hle
    norm_num at hle
    linarith
  have hA_all : ∀ k, IsGeneralCouplingMatrix (1 / 5) (2 / 25) (switchingFourAgentMatrix k) :=
    fun k ↦ by
      by_cases hk : Even k
      · rw [switchingFourAgentMatrix_of_even hk]; exact hgc₀
      · rw [switchingFourAgentMatrix_of_not_even hk]
        exact isGeneralCouplingMatrix_submatrix_equiv (Equiv.swap 0 2) hgc₀
  have hns_all : ∀ k, IsNeighborShared (switchingFourAgentMatrix k) := fun k ↦ by
    by_cases hk : Even k
    · rw [switchingFourAgentMatrix_of_even hk]; exact hns₀
    · rw [switchingFourAgentMatrix_of_not_even hk]
      exact isNeighborShared_submatrix_equiv (Equiv.swap 0 2) hns₀
  have hη : effectiveErgodicRate (1 / 5) (2 / 25) (1 / 100) < 1 := by
    norm_num [effectiveErgodicRate_def]
  have hδ : (7 / 2500 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have ht : ∀ k : ℕ, (1 / 8 : ℝ) = ((k + 1 : ℕ) : ℝ) / 8 - (k : ℝ) / 8 := fun k ↦ by
    push_cast; ring
  have hh : ∀ k : ℕ, (1 / 8 : ℝ) ∈ Set.Icc (1 / 8 : ℝ) (1 / 8 : ℝ) := fun _ ↦ by norm_num
  have hhM : (1 / 8 : ℝ) ≤ 1 / (2 * (Fintype.card (Fin 4) : ℝ)) := by
    norm_num [Fintype.card_fin]
  have hhm : (7 / 2500 : ℝ) / (1 - effectiveErgodicRate (1 / 5) (2 / 25) (1 / 100)) ≤ 1 / 8 := by
    norm_num [effectiveErgodicRate_def]
  obtain ⟨-, hdisc, hcont, htend⟩ :=
    formation_exponential_convergence (t := fun k : ℕ ↦ (k : ℝ) / 8)
      (h := fun _ : ℕ ↦ (1 / 8 : ℝ)) (p := squareFormationTrajectory)
      (d := squareFormationDesired) hA_all hns_all misalignmentDistortion_squareFormationAngles_le
      hη hδ ht hh hhM hhm squareFormationTrajectory_succ
  have hdisc' : ∀ k : ℕ,
      ‖(liftedDiffVertexMatrix (Fin 4))ᵀ *ᵥ
        formationErrorVec (squareFormationTrajectory k) squareFormationDesired‖ ≤
        (1 - 7 / 2500 : ℝ) ^ k *
          ‖formationErrorVec squareFormationInitial squareFormationDesired‖ := fun k ↦ by
    simpa [maxColL1Norm_liftedDiffVertexMatrix] using hdisc k
  have hcont' : ∀ k : ℕ,
      ‖(liftedDiffVertexMatrix (Fin 4))ᵀ *ᵥ
        formationErrorVec (squareFormationTrajectory k) squareFormationDesired‖ ≤
        Real.exp ((Real.log (1 - 7 / 2500) / (1 / 8)) * ((k : ℝ) / 8)) *
          ‖formationErrorVec squareFormationInitial squareFormationDesired‖ := fun k ↦ by
    simpa [maxColL1Norm_liftedDiffVertexMatrix] using hcont k
  exact ⟨hmodes_ne, hedges, hangles, hinit_pos, hdisc', hcont', htend⟩

end SquareFormationExample

end Papers.arxiv_2306_02132
