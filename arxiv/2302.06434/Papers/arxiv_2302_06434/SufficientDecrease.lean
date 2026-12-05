module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Medvedovsky, Eran Treister, Tirza
   Routtenberg, "Efficient Graph Laplacian Estimation by Proximal Newton", arXiv:2302.06434
   (v3), https://arxiv.org/abs/2302.06434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Papers.arxiv_2302_06434.NLCGAndPreconditioner
public import Papers.arxiv_2302_06434.TaylorBounds

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Composite Armijo Line Search and Sufficient Decrease (`arXiv:2302.06434v3`)

Composite Armijo backtracking line search (`\eqref{eq:linesearch}`), specialization equivalence
with `Optimization.SatisfiesArmijo` when `\lambda = 0`, uniform step-size lower bound
`\alpha^{(t)} \ge \alpha_{\min} > 0`, and quadratic sufficient decrease (`Lemma 3`) for
Medvedovsky–Treister–Routtenberg (`arXiv:2302.06434v3`).

## Main declarations

- `armijoCompositeDescent`, `compositeArmijoCond`, `compositeArmijo_lam_zero_iff_satisfiesArmijo`:
  composite Armijo directional descent quantity, backtracking condition, and equivalence with
  `Optimization.SatisfiesArmijo` in the unregularized case `\lambda = 0`.
- `backtrackingStep`, `backtrackingStep_spec`, `backtrackingStep_of_not_exists`: Armijo
  backtracking step length `\alpha_0 \beta^{k_0}` and minimal-exponent specification.
- `lemma3_sufficient_decrease`: uniform positive step-length lower bound
  `\alpha^{(t)} \ge \alpha_{\min} > 0` and quadratic decrease `F(L + \alpha \Delta) - F(L) \le
  -c_{\mathrm{dec}} \|\Delta\|_F^2` across `\mathcal{R}`.
- `newgleOuterStep_posDef`, `newgleOuterStep_mem_connected`: positive definiteness of
  `L + \alpha \mathcal{P}(\delta) + J` and membership of the NewGLE outer iterate in
  `connectedLaplacianSet p` under `compositeArmijoCond`.

## Source correspondence

Corresponds to Subsection D.4 (`\label{sec10:decrease}`,
`paper_AISTATS2024_CameraReady_476.tex:1059-1138`) of
`paper_AISTATS2024_CameraReady_476.tex` (`arXiv:2302.06434v3`).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2302_06434/README.md` for the curvature lower
bound `\gamma^{-1} < \lambda_{\min}^M` and standing assumption `\eqref{eq:assumption}` used in
`\label{lem:decrease}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06434

open scoped Matrix BigOperators Matrix.Norms.Frobenius Topology
open Filter

/-! ### Composite Armijo Backtracking and Sufficient Decrease -/

section ArmijoAndDecrease

/-- Directional composite descent quantity
`\mathrm{Tr}((S - (L + J)^{-1}) \Delta) + \rho_{MCP}(L + \Delta) - \rho_{MCP}(L)`
at iterate `L` along step `\Delta`. -/
def armijoCompositeDescent (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (Δ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ((S - (L + Jmat p)⁻¹) * Δ).trace + mcpMatrixPenalty γ lam (L + Δ) - mcpMatrixPenalty γ lam L

lemma armijoCompositeDescent_def (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (Δ : Matrix (Fin p) (Fin p) ℝ) :
    armijoCompositeDescent p S L γ lam Δ =
      ((S - (L + Jmat p)⁻¹) * Δ).trace +
        mcpMatrixPenalty γ lam (L + Δ) - mcpMatrixPenalty γ lam L := by
  unfold armijoCompositeDescent
  rfl

/-- Composite Armijo sufficient-decrease condition at step length `\alpha` with parameter `c_1`:
`\alpha > 0`, `L + \alpha \Delta + J \succ 0`, and
`F(L + \alpha \Delta) \le F(L) + c_1 \alpha D(L, \Delta)`. -/
def compositeArmijoCond (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (Δ : Matrix (Fin p) (Fin p) ℝ) (c₁ α : ℝ) : Prop :=
  0 < α ∧ (L + α • Δ + Jmat p).PosDef ∧
    mcpObj p S γ lam (L + α • Δ) ≤
      mcpObj p S γ lam L + c₁ * α * armijoCompositeDescent p S L γ lam Δ

lemma compositeArmijoCond_def (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (Δ : Matrix (Fin p) (Fin p) ℝ) (c₁ α : ℝ) :
    compositeArmijoCond p S L γ lam Δ c₁ α ↔
      0 < α ∧ (L + α • Δ + Jmat p).PosDef ∧
        mcpObj p S γ lam (L + α • Δ) ≤
          mcpObj p S γ lam L + c₁ * α * armijoCompositeDescent p S L γ lam Δ := by
  unfold compositeArmijoCond
  rfl

@[simp]
lemma compositeArmijoCond_iff (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (Δ : Matrix (Fin p) (Fin p) ℝ) (c₁ α : ℝ) :
    compositeArmijoCond p S L γ lam Δ c₁ α ↔
      0 < α ∧ (L + α • Δ + Jmat p).PosDef ∧
        mcpObj p S γ lam (L + α • Δ) ≤
          mcpObj p S γ lam L + c₁ * α * armijoCompositeDescent p S L γ lam Δ := by
  unfold compositeArmijoCond
  rfl

private lemma mcpMatrixPenalty_lam_zero {p : ℕ} (γ : ℝ) (L : Matrix (Fin p) (Fin p) ℝ) :
    mcpMatrixPenalty γ 0 L = 0 := by
  rw [mcpMatrixPenalty_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs
  · by_cases hx : L i j = 0
    · rw [hx, mcpScalar_def]; simp
    · rw [mcpScalar_of_gt (by simpa using abs_pos.mpr hx)]; ring
  · rfl

/-- When `\lambda = 0` and `L + J \succ 0`, `compositeArmijoCond` reduces to positive definiteness
of `L + \alpha \Delta + J` together with `Optimization.SatisfiesArmijo` along
`t \mapsto f(L + t \Delta)`. -/
theorem compositeArmijo_lam_zero_iff_satisfiesArmijo {p : ℕ}
    (S L Δ : Matrix (Fin p) (Fin p) ℝ) {γ c₁ α : ℝ} (hLpd : (L + Jmat p).PosDef) :
    compositeArmijoCond p S L γ 0 Δ c₁ α ↔
      (L + α • Δ + Jmat p).PosDef ∧
        Optimization.SatisfiesArmijo (fun t : ℝ ↦ smoothObj p S (L + t • Δ)) c₁ α := by
  have hLpd0 : (L + (0 : ℝ) • Δ + Jmat p).PosDef := by simpa using hLpd
  have hd0 := (hasDerivAt_smoothObj_line S L Δ hLpd0).deriv
  simp only [zero_smul, add_zero] at hd0
  simp only [compositeArmijoCond_def, Optimization.satisfiesArmijo_iff, hd0, mcpObj_def,
    armijoCompositeDescent_def, mcpMatrixPenalty_lam_zero, add_zero, sub_zero, zero_smul]
  tauto

/-- Armijo backtracking step length `\alpha_0 \beta^{k_0}`, where `k_0` is the smallest natural
number satisfying `compositeArmijoCond` (`0` if none exists). -/
noncomputable def backtrackingStep (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (Δ : Matrix (Fin p) (Fin p) ℝ) (c₁ α₀ β : ℝ) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, compositeArmijoCond p S L γ lam Δ c₁ (α₀ * β ^ k) then
    α₀ * β ^ (Nat.find h)
  else 0

/-- Specification of `backtrackingStep`: whenever a valid Armijo exponent exists,
`backtrackingStep` equals `\alpha_0 \beta^{k_0}` for the minimal valid `k_0 \in \mathbb{N}`. -/
lemma backtrackingStep_spec {p : ℕ} {S L : Matrix (Fin p) (Fin p) ℝ} {γ lam : ℝ}
    {Δ : Matrix (Fin p) (Fin p) ℝ} {c₁ α₀ β : ℝ}
    (h : ∃ k : ℕ, compositeArmijoCond p S L γ lam Δ c₁ (α₀ * β ^ k)) :
    ∃ k₀ : ℕ, backtrackingStep p S L γ lam Δ c₁ α₀ β = α₀ * β ^ k₀ ∧
      compositeArmijoCond p S L γ lam Δ c₁ (α₀ * β ^ k₀) ∧
      ∀ m < k₀, ¬ compositeArmijoCond p S L γ lam Δ c₁ (α₀ * β ^ m) := by
  classical
  have hdef : backtrackingStep p S L γ lam Δ c₁ α₀ β = α₀ * β ^ (Nat.find h) := by
    unfold backtrackingStep
    split_ifs
    rfl
  exact ⟨Nat.find h, hdef, Nat.find_spec h, fun m hm ↦ Nat.find_min h hm⟩

lemma backtrackingStep_of_not_exists {p : ℕ} {S L : Matrix (Fin p) (Fin p) ℝ} {γ lam : ℝ}
    {Δ : Matrix (Fin p) (Fin p) ℝ} {c₁ α₀ β : ℝ}
    (h : ¬ ∃ k : ℕ, compositeArmijoCond p S L γ lam Δ c₁ (α₀ * β ^ k)) :
    backtrackingStep p S L γ lam Δ c₁ α₀ β = 0 := by
  classical
  unfold backtrackingStep
  split_ifs
  rfl

private lemma armijoCompositeDescent_le_of_subproblem {p : ℕ}
    {S L Δ : Matrix (Fin p) (Fin p) ℝ} {M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    {γ lam lamMinM : ℝ}
    (hM_lo : (M - lamMinM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)).PosSemidef)
    (hG0 : proxSubproblemObj p S L M γ lam Δ ≤ proxSubproblemObj p S L M γ lam 0) :
    armijoCompositeDescent p S L γ lam Δ ≤ -((1 / 2 : ℝ) * lamMinM * ‖Δ‖ ^ 2) := by
  have hquad := mul_frobenius_sq_le_of_posSemidef_sub hM_lo Δ
  have hhalf := mul_le_mul_of_nonneg_left hquad (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [proxSubproblemObj_def, proxSubproblemObj_def, Matrix.zero_mul, Matrix.trace_zero,
    Matrix.vec_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, add_zero,
    add_zero, Matrix.trace_mul_comm Δ] at hG0
  rw [armijoCompositeDescent_def]
  linarith

private lemma compositeArmijoCond_of_le_threshold {p : ℕ} [Nonempty (Fin p)]
    {S L Δ : Matrix (Fin p) (Fin p) ℝ} {M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    {γ lam β₁ R lamMinM c₁ α : ℝ}
    (hγ : 0 < γ)
    (hL : L ∈ feasibleLaplacianSet p) (hLΔ : L + Δ ∈ feasibleLaplacianSet p)
    (hLpd : (L + Jmat p).PosDef) (hβ₁ : 0 < β₁)
    (hmin_eig : β₁ ≤ hLpd.isHermitian.minEigenvalue)
    (hR : 0 ≤ R) (hΔ_norm : ‖Δ‖ ≤ R)
    (hlamMinM : 0 < lamMinM)
    (hM_lo : (M - lamMinM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)).PosSemidef)
    (hc₁_lt : c₁ < 1 - (γ * lamMinM)⁻¹)
    (hG0 : proxSubproblemObj p S L M γ lam Δ ≤ proxSubproblemObj p S L M γ lam 0)
    (hα_pos : 0 < α)
    (hα_pd : α ≤ min 1 (β₁ / (2 * (R + 1))))
    (hα_arm : α ≤ ((1 - c₁) * lamMinM - γ⁻¹) / (4 / β₁ ^ 2)) :
    compositeArmijoCond p S L γ lam Δ c₁ α := by
  have hL_symm : L.IsSymm := hL.1
  have hΔ_symm : Δ.IsSymm := by
    ext i j
    have h1 := hLΔ.1.apply i j
    have h0 := hL.1.apply i j
    simp only [Matrix.add_apply, Matrix.transpose_apply] at h1 ⊢
    linarith
  have hα1 : α ≤ 1 := hα_pd.trans (min_le_left _ _)
  have hα_bd : α ≤ β₁ / (2 * (R + 1)) := hα_pd.trans (min_le_right _ _)
  obtain ⟨hpd_α, _⟩ :=
    posDef_add_smul_of_norm_le hL_symm hΔ_symm hLpd hβ₁ hmin_eig hR hΔ_norm hα_pos.le hα_bd
  refine ⟨hα_pos, hpd_α, ?_⟩
  have hsmooth :=
    smoothObj_add_smul_le S hL_symm hΔ_symm hLpd hβ₁ hmin_eig hR hΔ_norm hα_pos.le hα_bd
  have hpen := (mcpMatrixPenalty_segment_le (lam := lam) hγ hL hLΔ hα_pos.le hα1).1
  have hc₁_lt_one : c₁ < 1 := by
    have hpos : 0 < (γ * lamMinM)⁻¹ := by positivity
    linarith
  have hdesc := armijoCompositeDescent_le_of_subproblem hM_lo hG0
  have h_gap : (1 - α) / (2 * γ) + (α / 2) * (4 / β₁ ^ 2) ≤ (1 - c₁) * (lamMinM / 2) := by
    have h1 : (1 - α) / (2 * γ) ≤ 1 / (2 * γ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have htheta : 0 < (4 / β₁ ^ 2 : ℝ) := by positivity
    have h2 : α * (4 / β₁ ^ 2) ≤ (1 - c₁) * lamMinM - γ⁻¹ := (le_div_iff₀ htheta).mp hα_arm
    have h3 : (1 / (2 * γ)) + (α / 2) * (4 / β₁ ^ 2) ≤ (1 - c₁) * (lamMinM / 2) := by
      have hinv : (1 / (2 * γ) : ℝ) = γ⁻¹ / 2 := by ring
      linarith
    linarith
  have h_rem :
      (α * (1 - α) / (2 * γ)) * ‖Δ‖ ^ 2 + (α ^ 2 / 2) * (4 / β₁ ^ 2) * ‖Δ‖ ^ 2 ≤
        (1 - c₁) * α * ((1 / 2 : ℝ) * lamMinM * ‖Δ‖ ^ 2) := by
    have heq1 :
        (α * (1 - α) / (2 * γ)) * ‖Δ‖ ^ 2 + (α ^ 2 / 2) * (4 / β₁ ^ 2) * ‖Δ‖ ^ 2 =
          (α * ‖Δ‖ ^ 2) * ((1 - α) / (2 * γ) + (α / 2) * (4 / β₁ ^ 2)) := by ring
    have heq2 :
        (1 - c₁) * α * ((1 / 2 : ℝ) * lamMinM * ‖Δ‖ ^ 2) =
          (α * ‖Δ‖ ^ 2) * ((1 - c₁) * (lamMinM / 2)) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left h_gap (mul_nonneg hα_pos.le (sq_nonneg _))
  have hD_term :
      (1 - c₁) * α * armijoCompositeDescent p S L γ lam Δ ≤
        -((1 - c₁) * α * ((1 / 2 : ℝ) * lamMinM * ‖Δ‖ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hdesc (mul_nonneg (sub_pos.mpr hc₁_lt_one).le hα_pos.le)
    linarith
  rw [mcpObj_def, mcpObj_def]
  rw [armijoCompositeDescent_def] at hD_term ⊢
  linarith

/-- Sufficient decrease (`Lemma 3`,
`paper_AISTATS2024_CameraReady_476.tex:1062-1138`): under `[\mathcal{P}^*(S)]_k > 0` and
`0 < c_1 < 1 - (\gamma \lambda_{\min}^M)^{-1}` (which enforces `\gamma^{-1} < \lambda_{\min}^M`),
backtracking line search terminates with a uniformly positive step length
`\alpha^{(t)} \ge \alpha_{\min} > 0` and produces uniform quadratic decrease
`F(L + \alpha \Delta) - F(L) \le -c_{\mathrm{dec}} \|\Delta\|_F^2` across the entire sublevel set
`\mathcal{R}`. -/
theorem lemma3_sufficient_decrease {p : ℕ} (hp : 2 ≤ p)
    {S L₀ : Matrix (Fin p) (Fin p) ℝ} {γ lam lamMinM c₁ α₀ β : ℝ}
    (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hv : ∀ k : Fin (p * (p - 1) / 2), 0 < laplacianParamAdjoint p S k)
    (hL₀ : L₀ ∈ feasibleLaplacianSet p) (hL₀pd : (L₀ + Jmat p).PosDef)
    (hlamMinM : 0 < lamMinM)
    (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1 - (γ * lamMinM)⁻¹)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    ∃ α_min > 0, ∃ c_dec > 0,
      ∀ L ∈ sublevelSet p S γ lam L₀,
        ∀ (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (Δ : Matrix (Fin p) (Fin p) ℝ),
          (M - lamMinM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)).PosSemidef →
          L + Δ ∈ feasibleLaplacianSet p →
          (∀ Δ' : Matrix (Fin p) (Fin p) ℝ, L + Δ' ∈ feasibleLaplacianSet p →
            proxSubproblemObj p S L M γ lam Δ ≤ proxSubproblemObj p S L M γ lam Δ') →
          let α := backtrackingStep p S L γ lam Δ c₁ α₀ β
          α_min ≤ α ∧ α ≤ α₀ ∧
            L + α • Δ ∈ feasibleLaplacianSet p ∧
            (L + α • Δ + Jmat p).PosDef ∧
            compositeArmijoCond p S L γ lam Δ c₁ α ∧
            mcpObj p S γ lam (L + α • Δ) - mcpObj p S γ lam L ≤ -c_dec * ‖Δ‖ ^ 2 ∧
            L + α • Δ ∈ sublevelSet p S γ lam L₀ := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, hpd_all, ⟨β₁, hβ₁_pos, β₂, _, hspec, _⟩, _⟩ :=
    lemma1_spectral_bounds hp hγ hlam hv hL₀ hL₀pd
  set R : ℝ := subproblemNormBound p S γ lam β₁ lamMinM
  have hR_pos : 0 < R := subproblemNormBound_pos p S hγ hβ₁_pos hlamMinM
  have hcurv_c₁ : γ⁻¹ < (1 - c₁) * lamMinM := by
    have hmul : c₁ * lamMinM < (1 - (γ * lamMinM)⁻¹) * lamMinM :=
      mul_lt_mul_of_pos_right hc₁_lt hlamMinM
    have heq : (1 - (γ * lamMinM)⁻¹) * lamMinM = lamMinM - γ⁻¹ := by
      field_simp [hγ.ne', hlamMinM.ne']
    linarith
  set α_arm : ℝ := min (min 1 (β₁ / (2 * (R + 1)))) (((1 - c₁) * lamMinM - γ⁻¹) / (4 / β₁ ^ 2))
  have hα_arm_pos : 0 < α_arm :=
    lt_min (lt_min one_pos (div_pos hβ₁_pos (by positivity)))
      (div_pos (sub_pos.mpr hcurv_c₁) (by positivity))
  set α_min : ℝ := min α₀ (β * α_arm)
  have hα_min_pos : 0 < α_min := lt_min hα₀_pos (mul_pos hβ_pos hα_arm_pos)
  set c_dec : ℝ := c₁ * α_min * lamMinM / 2
  have hc_dec_pos : 0 < c_dec := by positivity
  refine ⟨α_min, hα_min_pos, c_dec, hc_dec_pos, fun L hL_sub M Δ hM_lo hLΔ hmin ↦ ?_⟩
  have hL_feas : L ∈ feasibleLaplacianSet p := (mem_sublevelSet_iff.mp hL_sub).1
  have hLpd : (L + Jmat p).PosDef := hpd_all L hL_sub
  have hmin_eig : β₁ ≤ hLpd.isHermitian.minEigenvalue := (hspec L hL_sub hLpd.isHermitian).1.1
  have hG0 : proxSubproblemObj p S L M γ lam Δ ≤ proxSubproblemObj p S L M γ lam 0 :=
    hmin 0 (by simpa using hL_feas)
  have hΔ_norm : ‖Δ‖ ≤ R :=
    subproblem_minimizer_norm_le hγ hlam hβ₁_pos hLpd hmin_eig hlamMinM hM_lo hG0
  have hcond_of : ∀ α : ℝ, 0 < α → α ≤ α_arm → compositeArmijoCond p S L γ lam Δ c₁ α := by
    intro α hα_pos hα_le
    exact compositeArmijoCond_of_le_threshold hγ hL_feas hLΔ hLpd hβ₁_pos hmin_eig
      hR_pos.le hΔ_norm hlamMinM hM_lo hc₁_lt hG0 hα_pos
      (hα_le.trans (min_le_left _ _)) (hα_le.trans (min_le_right _ _))
  have hex : ∃ k : ℕ, compositeArmijoCond p S L γ lam Δ c₁ (α₀ * β ^ k) := by
    have htend : Tendsto (fun k : ℕ ↦ α₀ * β ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_lt).const_mul α₀
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hα_arm_pos)).exists
    exact ⟨k, hcond_of _ (mul_pos hα₀_pos (pow_pos hβ_pos k)) hk.le⟩
  obtain ⟨k₀, hα_eq, hk₀_spec, hk₀_min⟩ := backtrackingStep_spec hex
  dsimp only
  rw [hα_eq]
  have hα_lo : α_min ≤ α₀ * β ^ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with hk0 | hk_pos
    · rw [hk0, pow_zero, mul_one]
      exact min_le_left _ _
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hfail : ¬ compositeArmijoCond p S L γ lam Δ c₁ (α₀ * β ^ m) :=
        hk₀_min m (by omega)
      have hm_gt : α_arm < α₀ * β ^ m := by
        by_contra hle
        push Not at hle
        exact hfail (hcond_of _ (mul_pos hα₀_pos (pow_pos hβ_pos m)) hle)
      have hmul : β * α_arm < α₀ * β ^ (m + 1) := by
        calc β * α_arm < β * (α₀ * β ^ m) := mul_lt_mul_of_pos_left hm_gt hβ_pos
          _ = α₀ * β ^ (m + 1) := by rw [pow_succ]; ring
      rw [hm]
      exact (min_le_right _ _).trans hmul.le
  have hα_hi : α₀ * β ^ k₀ ≤ α₀ :=
    mul_le_of_le_one_right hα₀_pos.le (pow_le_one₀ hβ_pos.le hβ_lt.le)
  have hα_pos : 0 < α₀ * β ^ k₀ := hk₀_spec.1
  have hα_le_one : α₀ * β ^ k₀ ≤ 1 := hα_hi.trans hα₀_le
  have hstep_feas : L + (α₀ * β ^ k₀) • Δ ∈ feasibleLaplacianSet p := by
    have hconv := convex_feasibleLaplacianSet p hL_feas hLΔ
      (sub_nonneg.mpr hα_le_one) hα_pos.le (by ring)
    have hcomb : (1 - α₀ * β ^ k₀) • L + (α₀ * β ^ k₀) • (L + Δ) =
        L + (α₀ * β ^ k₀) • Δ := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rwa [hcomb] at hconv
  have hstep_pd : (L + (α₀ * β ^ k₀) • Δ + Jmat p).PosDef := hk₀_spec.2.1
  have hdesc := armijoCompositeDescent_le_of_subproblem hM_lo hG0
  have hdec : mcpObj p S γ lam (L + (α₀ * β ^ k₀) • Δ) - mcpObj p S γ lam L ≤
      -c_dec * ‖Δ‖ ^ 2 := by
    have harm := hk₀_spec.2.2
    have hmul1 : c₁ * (α₀ * β ^ k₀) * armijoCompositeDescent p S L γ lam Δ ≤
        -(c₁ * (α₀ * β ^ k₀) * ((1 / 2 : ℝ) * lamMinM * ‖Δ‖ ^ 2)) := by
      have h := mul_le_mul_of_nonneg_left hdesc (mul_nonneg hc₁_pos.le hα_pos.le)
      linarith
    have hmul2 : c_dec * ‖Δ‖ ^ 2 ≤ c₁ * (α₀ * β ^ k₀) * ((1 / 2 : ℝ) * lamMinM * ‖Δ‖ ^ 2) := by
      have heq1 : c_dec * ‖Δ‖ ^ 2 = (c₁ * (lamMinM / 2) * ‖Δ‖ ^ 2) * α_min := by
        dsimp only [c_dec]; ring
      have heq2 : c₁ * (α₀ * β ^ k₀) * ((1 / 2 : ℝ) * lamMinM * ‖Δ‖ ^ 2) =
          (c₁ * (lamMinM / 2) * ‖Δ‖ ^ 2) * (α₀ * β ^ k₀) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hα_lo (by positivity)
    linarith
  have hsub_mem : L + (α₀ * β ^ k₀) • Δ ∈ sublevelSet p S γ lam L₀ := by
    rw [mem_sublevelSet_iff]
    refine ⟨hstep_feas, ?_⟩
    have hF_le : mcpObj p S γ lam (L + (α₀ * β ^ k₀) • Δ) ≤ mcpObj p S γ lam L := by
      have hnn : 0 ≤ c_dec * ‖Δ‖ ^ 2 := by positivity
      linarith
    have hL_le : mcpObj p S γ lam L ≤ mcpObj p S γ lam L₀ := by
      have hle := (mem_sublevelSet_iff.mp hL_sub).2
      rw [mcpObjEReal_def, regularizedObjEReal_of_posDef S _ hLpd, ← mcpObj_eq_regularizedObj,
        mcpObjEReal_def, regularizedObjEReal_of_posDef S _ hL₀pd, ← mcpObj_eq_regularizedObj,
        EReal.coe_le_coe_iff] at hle
      exact hle
    rw [mcpObjEReal_def, regularizedObjEReal_of_posDef S _ hstep_pd, ← mcpObj_eq_regularizedObj,
      mcpObjEReal_def, regularizedObjEReal_of_posDef S _ hL₀pd, ← mcpObj_eq_regularizedObj,
      EReal.coe_le_coe_iff]
    exact hF_le.trans hL_le
  exact ⟨hα_lo, hα_hi, hstep_feas, hstep_pd, hk₀_spec, hdec, hsub_mem⟩

/-- Under the composite Armijo condition `compositeArmijoCond`, the shifted NewGLE outer iterate
`newgleOuterStep p (laplacianParam p w) delta alpha + Jmat p` is positive definite
(Algorithm 1, `paper_AISTATS2024_CameraReady_476.tex:470`). -/
theorem newgleOuterStep_posDef {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {w delta : Fin (p * (p - 1) / 2) → ℝ} {γ lam c₁ alpha : ℝ}
    (harm : compositeArmijoCond p S (laplacianParam p w) γ lam
      (laplacianParam p delta) c₁ alpha) :
    (newgleOuterStep p (laplacianParam p w) delta alpha + Jmat p).PosDef := by
  rw [newgleOuterStep_def]
  exact harm.2.1

/-- Under `w \ge 0`, `\delta \ge -w`, `\alpha \le 1`, and `compositeArmijoCond` (`1 \le p`), the
NewGLE outer iterate `newgleOuterStep p (laplacianParam p w) delta alpha` lies in
`connectedLaplacianSet p` (`\mathcal{L}`, Algorithm 1,
`paper_AISTATS2024_CameraReady_476.tex:470`). -/
theorem newgleOuterStep_mem_connected {p : ℕ} (hp : 1 ≤ p) {S : Matrix (Fin p) (Fin p) ℝ}
    {w delta : Fin (p * (p - 1) / 2) → ℝ} {γ lam c₁ alpha : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hdelta : ∀ k, -w k ≤ delta k) (halpha1 : alpha ≤ 1)
    (harm : compositeArmijoCond p S (laplacianParam p w) γ lam
      (laplacianParam p delta) c₁ alpha) :
    newgleOuterStep p (laplacianParam p w) delta alpha ∈ connectedLaplacianSet p := by
  have hfeas : newgleOuterStep p (laplacianParam p w) delta alpha ∈ feasibleLaplacianSet p :=
    newgleOuterStep_mem_feasible p hw hdelta harm.1.le halpha1
  exact (posDef_add_Jmat_iff_mem_connected hp hfeas).mp (newgleOuterStep_posDef harm)

end ArmijoAndDecrease

end Papers.arxiv_2302_06434
