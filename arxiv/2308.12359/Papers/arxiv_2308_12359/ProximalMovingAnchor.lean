module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James K. Alcala, Yat Tin Chow, Mahesh
   Sunkula, "Moving Anchor Extragradient Methods For Smooth Structured Minimax Problems",
   arXiv:2308.12359v3, https://arxiv.org/abs/2308.12359. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_12359/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2308_12359.MovingAnchorEAGV

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proximal Moving-Anchor Extragradient Method (Modified EAG-V)

Proximal-point preconditioned moving-anchor extragradient foundations and the modified (proximal)
EAG-V method for smooth structured minimax and variational problems on real inner product and
Hilbert spaces (`arXiv:2308.12359v3`, Section 6.1, commented out in `main.tex`; modified FEG with
moving anchor lives in `ProximalMovingAnchorFEG.lean`):

- The single-valued proximal resolvent operator `proximalStepOp` realizing `(I + t H)⁻¹` via
  `MonotoneOperator.resolvent` for `t > 0` and the identity for `t = 0`, the proximal moving-anchor
  update `proxAnchorStep`, the implicit anchor-difference equation
  `zBar - zBarNext = -(γ • gNext) - t • (H zBar - H zBarNext)`, reduction to the explicit moving
  anchor at `t = 0` or `H = 0`, and the relational and Hilbert-space proximal anchor Lyapunov
  dissipation inequalities.
- The modified (proximal) EAG-V method with moving anchor (`proxMaEagvState`, `proxMaEagvIter`,
  `proxMaEagvAnchor`, `proxMaEagvHalf`), unified directly with the canonical parameter sequences
  `eagvBeta`, `eagvAlpha`, `eagvAlphaInf`, `eagvB`, `eagvA` and Lyapunov functional
  `maEagvLyapunov` from `FixedAnchorEAG` and `MovingAnchorEAGV`, with exact specialization at
  `t = 0` (`proxMaEagvIter_zero_t_eq_maEagvIter`, `proxMaEagvAnchor_zero_t_eq_maEagvAnchor`).
- Relational trajectories (`IsProxMaEagvTrajectory`) for the implicit proximal anchor equation on
  arbitrary real inner product spaces requiring only `IsMonotoneOperator H`
  (`proxMaEagvRel_lyapunov_antitone`, `proxMaEagvRel_convergence_rate`), together with Hilbert-space
  corollaries (`isProxMaEagvTrajectory_proxMaEagv`, `proxMaEagvLyapunov_antitone`,
  `proxMaEagv_convergence_rate`, `proxMaEagv_isBigO_inv_sq`, `proxMaEagv_saddle_convergence_rate`)
  and the self-operator preconditioned specialization `H = G`
  (`proxMaEagv_self_operator_convergence_rate`, `proxMaEagv_saddle_self_operator_convergence_rate`).
- Concrete non-vacuity witness with strictly positive proximal parameter `t_k = 1` separating the
  proximal anchor step from the explicit anchor step for proximal EAG-V (`H = saddleOp L` on
  `almostBilinear 0`).

## Main declarations

- **Proximal anchor resolvent and dissipation**: `proximalStepOp`, `proximalStepOp_zero`,
  `proximalStepOp_spec`, `proximalStepOp_spec_of_monotone_continuous`, `proxAnchorStep`,
  `proxAnchorStep_zero_left`, `proxAnchorStep_zero_op`, `proxAnchorStep_sub_eq`,
  `proxAnchorStep_sub_eq_of_monotone_continuous`, `proxAnchor_rel_inner_eq`,
  `proxAnchor_rel_lyapunov_nonneg`, `proxAnchorStep_inner_eq`, `proxAnchorStep_lyapunov_nonneg`.
- **Modified (proximal) EAG-V with moving anchor**: `proxMaEagvState`, `proxMaEagvIter`,
  `proxMaEagvAnchor`, `proxMaEagvHalf`, `proxMaEagvIter_zero_t_eq_maEagvIter`,
  `proxMaEagvAnchor_zero_t_eq_maEagvAnchor`, `IsProxMaEagvTrajectory`,
  `isProxMaEagvTrajectory_proxMaEagv`, `proxMaEagvRel_lyapunov_antitone`,
  `proxMaEagvRel_convergence_rate`, `proxMaEagvLyapunov_antitone`,
  `proxMaEagvLyapunov_antitone_of_monotone_continuous`, `proxMaEagvLyapunov_saddle_antitone`,
  `proxMaEagv_convergence_rate`, `proxMaEagv_convergence_rate_of_monotone_continuous`,
  `proxMaEagv_isBigO_inv_sq`, `proxMaEagv_saddle_convergence_rate`,
  `proxMaEagv_self_operator_convergence_rate`, `proxMaEagv_saddle_self_operator_convergence_rate`.
- **Concrete non-vacuity witness**: `proxMaEagv_witness_satisfies_hypotheses`.

## Source correspondence

From `main.tex` (`arXiv:2308.12359v3`, Section 6.1, lines 606–655; commented out in `main.tex` and
absent from the compiled PDF):

- Equations `(6.1)–(6.2)` (lines 619–626): `proximalStepOp`, `proximalStepOp_spec`,
  `proxAnchorStep`, `proxAnchorStep_sub_eq`, `IsProxMaEagvTrajectory`,
  `isProxMaEagvTrajectory_proxMaEagv`.
- Proof of Lemma 6.2 (lines 640–645): `proxAnchor_rel_inner_eq`,
  `proxAnchor_rel_lyapunov_nonneg`, `proxAnchorStep_inner_eq`, `proxAnchorStep_lyapunov_nonneg`.
- Definition 6.1 (lines 612–627): `proxMaEagvState`, `proxMaEagvIter`, `proxMaEagvAnchor`,
  `proxMaEagvHalf`, `proxMaEagvIter_zero_t_eq_maEagvIter`,
  `proxMaEagvAnchor_zero_t_eq_maEagvAnchor`.
- Lemma 6.2 (lines 628–647): `proxMaEagvRel_lyapunov_antitone`, `proxMaEagvLyapunov_antitone`,
  `proxMaEagvLyapunov_antitone_of_monotone_continuous`, `proxMaEagvLyapunov_saddle_antitone`.
- Theorem 6.3 (lines 649–651): `proxMaEagvRel_convergence_rate`, `proxMaEagv_convergence_rate`,
  `proxMaEagv_convergence_rate_of_monotone_continuous`, `proxMaEagv_isBigO_inv_sq`,
  `proxMaEagv_saddle_convergence_rate`.
- Remark 6.4 (lines 653–655): `proxMaEagv_self_operator_convergence_rate`,
  `proxMaEagv_saddle_self_operator_convergence_rate`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter InnerProductSpace Set Topology
open scoped Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2308_12359

/-! ### Continuity of Lipschitz operators and single-valued proximal resolvent steps -/

private lemma continuous_of_lipschitz_norm {Z : Type*} [SeminormedAddCommGroup Z] {R : ℝ}
    {G : Z → Z} (hR : 0 ≤ R) (hLip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖) :
    Continuous G := by
  let K : ℝ≥0 := ⟨R, hR⟩
  have hK : LipschitzWith K G := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    change dist (G z₁) (G z₂) ≤ R * dist z₁ z₂
    rw [dist_eq_norm, dist_eq_norm]
    exact hLip z₁ z₂
  exact hK.continuous

section ProximalAnchorStep

section ModuleDefs

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-- Single-valued proximal operator realizing `(I + t H)⁻¹(v)`: returns `v` at `t = 0` and
`MonotoneOperator.resolvent (MonotoneOperator.ofFun H) t v` for `t ≠ 0`. -/
def proximalStepOp (t : ℝ) (H : Z → Z) (v : Z) : Z :=
  if t = 0 then v else MonotoneOperator.resolvent (MonotoneOperator.ofFun H) t v

/-- Definitional unfolding of `proximalStepOp`. -/
theorem proximalStepOp_def (t : ℝ) (H : Z → Z) (v : Z) :
    proximalStepOp t H v =
      if t = 0 then v else MonotoneOperator.resolvent (MonotoneOperator.ofFun H) t v :=
  rfl

/-- At proximal step size `t = 0`, `proximalStepOp 0 H v = v`. -/
@[simp, grind =]
theorem proximalStepOp_zero (H : Z → Z) (v : Z) :
    proximalStepOp 0 H v = v := by
  simp [proximalStepOp]

/-- For nonzero step size `t ≠ 0`, `proximalStepOp t H v` coincides with the set-valued resolvent
`MonotoneOperator.resolvent (MonotoneOperator.ofFun H) t v`. -/
theorem proximalStepOp_of_ne_zero {t : ℝ} (ht : t ≠ 0) (H : Z → Z) (v : Z) :
    proximalStepOp t H v = MonotoneOperator.resolvent (MonotoneOperator.ofFun H) t v := by
  simp [proximalStepOp, ht]

/-- Proximal moving-anchor update
`proxAnchorStep t γ H zBar gNext = (I + t H)⁻¹(zBar + γ • gNext + t • H zBar)`. -/
def proxAnchorStep (t γ : ℝ) (H : Z → Z) (zBar gNext : Z) : Z :=
  proximalStepOp t H (zBar + γ • gNext + t • H zBar)

/-- Definitional unfolding of `proxAnchorStep`. -/
theorem proxAnchorStep_def (t γ : ℝ) (H : Z → Z) (zBar gNext : Z) :
    proxAnchorStep t γ H zBar gNext = proximalStepOp t H (zBar + γ • gNext + t • H zBar) :=
  rfl

/-- At proximal weight `t = 0`, `proxAnchorStep` reduces identically to the explicit moving-anchor
update `zBar + γ • gNext`. -/
@[simp, grind =]
theorem proxAnchorStep_zero_left (γ : ℝ) (H : Z → Z) (zBar gNext : Z) :
    proxAnchorStep 0 γ H zBar gNext = zBar + γ • gNext := by
  simp [proxAnchorStep]

end ModuleDefs

section RelationalDissipation

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Relational inner-product identity along the implicit proximal anchor relation
`zBar - zBarNext = -(γ • gNext) - t • (H zBar - H zBarNext)`: whenever `0 < B (k + 1)`, `0 < c₀`,
`∀ i, 0 ≤ δ i`, and `0 < δ k`, with `γ = anchorGamma B (cSeq c₀ δ) δ (k + 1)`,
`B (k + 1) * ⟪gNext, zBarNext - zBar⟫_ℝ =
(B (k + 1) / γ) * (‖zBar - zBarNext‖ ^ 2 + t * ⟪zBar - zBarNext, H zBar - H zBarNext⟫_ℝ)`. -/
theorem proxAnchor_rel_inner_eq {B δ : ℕ → ℝ} {c₀ t : ℝ} {H : Z → Z} {k : ℕ}
    (hB : 0 < B (k + 1)) (hc₀ : 0 < c₀) (hδ : ∀ i, 0 ≤ δ i) (hδk : 0 < δ k)
    {zBar zBarNext gNext : Z}
    (hrel : zBar - zBarNext =
      -(anchorGamma B (cSeq c₀ δ) δ (k + 1) • gNext) - t • (H zBar - H zBarNext)) :
    B (k + 1) * ⟪gNext, zBarNext - zBar⟫_ℝ =
      (B (k + 1) / anchorGamma B (cSeq c₀ δ) δ (k + 1)) *
        (‖zBar - zBarNext‖ ^ 2 + t * ⟪zBar - zBarNext, H zBar - H zBarNext⟫_ℝ) := by
  set γ := anchorGamma B (cSeq c₀ δ) δ (k + 1)
  have hc_pos : 0 < cSeq c₀ δ (k + 1) := cSeq_pos hc₀ hδ (k + 1)
  have hγ_pos : 0 < γ := anchorGamma_succ_pos hB hc_pos hδk
  have hγ_smul : γ • gNext = -(zBar - zBarNext) - t • (H zBar - H zBarNext) := by
    have h1 : zBar - zBarNext + γ • gNext = -(t • (H zBar - H zBarNext)) := by
      rw [hrel]
      abel
    calc γ • gNext = (zBar - zBarNext + γ • gNext) - (zBar - zBarNext) := by abel
      _ = -(t • (H zBar - H zBarNext)) - (zBar - zBarNext) := by rw [h1]
      _ = -(zBar - zBarNext) - t • (H zBar - H zBarNext) := by abel
  have hinner : γ * ⟪gNext, zBarNext - zBar⟫_ℝ =
      ‖zBar - zBarNext‖ ^ 2 + t * ⟪zBar - zBarNext, H zBar - H zBarNext⟫_ℝ := by
    calc γ * ⟪gNext, zBarNext - zBar⟫_ℝ
        = ⟪γ • gNext, zBarNext - zBar⟫_ℝ := (real_inner_smul_left gNext (zBarNext - zBar) γ).symm
      _ = ⟪-(zBar - zBarNext) - t • (H zBar - H zBarNext), -(zBar - zBarNext)⟫_ℝ := by
          rw [hγ_smul, show zBarNext - zBar = -(zBar - zBarNext) by abel]
      _ = ‖zBar - zBarNext‖ ^ 2 + t * ⟪zBar - zBarNext, H zBar - H zBarNext⟫_ℝ := by
          rw [inner_sub_left, inner_neg_left, inner_neg_right, neg_neg, inner_neg_right,
            real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm (H zBar - H zBarNext)]
          ring
  calc B (k + 1) * ⟪gNext, zBarNext - zBar⟫_ℝ
      = (B (k + 1) / γ) * (γ * ⟪gNext, zBarNext - zBar⟫_ℝ) := by
        rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hγ_pos.ne']
    _ = (B (k + 1) / γ) *
          (‖zBar - zBarNext‖ ^ 2 + t * ⟪zBar - zBarNext, H zBar - H zBarNext⟫_ℝ) := by
        rw [hinner]

/-- Relational proximal moving-anchor Lyapunov dissipation inequality on any real inner product
space (without completeness): for any monotone `H : Z → Z`, `0 ≤ B (k + 1)`, `0 ≤ t`, `0 < c₀`,
`∀ i, 0 ≤ δ i`, `0 < δ k`, and any `zBarNext` satisfying
`zBar - zBarNext = -(γ • gNext) - t • (H zBar - H zBarNext)` with
`γ = anchorGamma B (cSeq c₀ δ) δ (k + 1)`, one has
`0 ≤ B (k + 1) * ⟪gNext, zBarNext - zBar⟫_ℝ + c_k ‖zStar - zBar‖ ^ 2 -
c_{k+1} ‖zStar - zBarNext‖ ^ 2`. -/
theorem proxAnchor_rel_lyapunov_nonneg {B δ : ℕ → ℝ} {c₀ t : ℝ} {H : Z → Z}
    (hH : IsMonotoneOperator H) {k : ℕ} (hB : 0 ≤ B (k + 1)) (ht : 0 ≤ t) (hc₀ : 0 < c₀)
    (hδ : ∀ i, 0 ≤ δ i) (hδk : 0 < δ k) (zStar : Z) {zBar zBarNext gNext : Z}
    (hrel : zBar - zBarNext =
      -(anchorGamma B (cSeq c₀ δ) δ (k + 1) • gNext) - t • (H zBar - H zBarNext)) :
    0 ≤ B (k + 1) * ⟪gNext, zBarNext - zBar⟫_ℝ +
      cSeq c₀ δ k * ‖zStar - zBar‖ ^ 2 - cSeq c₀ δ (k + 1) * ‖zStar - zBarNext‖ ^ 2 := by
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have hγ0 : anchorGamma B (cSeq c₀ δ) δ (k + 1) = 0 := by
      rw [anchorGamma_succ, ← hB0, zero_div]
    have hrel0 : zBar - zBarNext = -(t • (H zBar - H zBarNext)) := by
      rw [hγ0, zero_smul, neg_zero, zero_sub] at hrel
      exact hrel
    have hsq_le : ‖zBar - zBarNext‖ ^ 2 ≤ 0 := by
      calc ‖zBar - zBarNext‖ ^ 2
          = ⟪zBar - zBarNext, zBar - zBarNext⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪zBar - zBarNext, -(t • (H zBar - H zBarNext))⟫_ℝ :=
            congrArg (inner ℝ (zBar - zBarNext)) hrel0
        _ = -(t * ⟪H zBar - H zBarNext, zBar - zBarNext⟫_ℝ) := by
            rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
        _ ≤ 0 := neg_nonpos.2 (mul_nonneg ht (hH zBar zBarNext))
    have hz_eq : zBarNext = zBar := by
      have hn0 : ‖zBar - zBarNext‖ = 0 := by nlinarith [norm_nonneg (zBar - zBarNext)]
      exact (sub_eq_zero.1 (norm_eq_zero.1 hn0)).symm
    subst hz_eq
    rw [← hB0, zero_mul, zero_add, sub_nonneg]
    exact mul_le_mul_of_nonneg_right (antitone_cSeq hc₀.le hδ (Nat.le_succ k)) (sq_nonneg _)
  · have hin := proxAnchor_rel_inner_eq hBpos hc₀ hδ hδk hrel
    have hdiv : B (k + 1) / anchorGamma B (cSeq c₀ δ) δ (k + 1) =
        cSeq c₀ δ (k + 1) * (1 + 1 / δ k) :=
      div_anchorGamma_succ hBpos.ne'
    have hdiss := anchor_step_dissipation_nonneg hc₀.le hδ hδk zStar zBar zBarNext
    have hmono_term :
        0 ≤ cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * (t * ⟪zBar - zBarNext, H zBar - H zBarNext⟫_ℝ) := by
      rw [real_inner_comm]
      exact mul_nonneg (mul_nonneg (cSeq_pos hc₀ hδ (k + 1)).le (by positivity))
        (mul_nonneg ht (hH zBar zBarNext))
    rw [hin, hdiv, mul_add]
    linarith

end RelationalDissipation

section HilbertProximal

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Exact resolvent characterization of `proximalStepOp`: if `0 ≤ t` and either `t = 0` or
`MonotoneOperator.ofFun H` is maximally monotone on a real Hilbert space, then
`w = proximalStepOp t H v ↔ w + t • H w = v`. -/
theorem proximalStepOp_spec {t : ℝ} {H : Z → Z} (ht : 0 ≤ t)
    (hH : t = 0 ∨ MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H)) {w v : Z} :
    w = proximalStepOp t H v ↔ w + t • H w = v := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hmax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H) :=
      hH.resolve_left ht_pos.ne'
    rw [proximalStepOp_of_ne_zero ht_pos.ne', hmax.eq_resolvent_iff ht_pos]
    simp

/-- Convenience wrapper for `proximalStepOp_spec` when `H` is monotone and continuous (hence
maximally monotone via `MonotoneOperator.isMaximalMonotone_ofFun_of_continuous`). -/
theorem proximalStepOp_spec_of_monotone_continuous {t : ℝ} {H : Z → Z} (ht : 0 ≤ t)
    (hmono : IsMonotoneOperator H) (hcont : Continuous H) {w v : Z} :
    w = proximalStepOp t H v ↔ w + t • H w = v :=
  proximalStepOp_spec ht
    (Or.inr (MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hmono hcont))

/-- Forward equation `proximalStepOp t H v + t • H (proximalStepOp t H v) = v` when `0 ≤ t` and
`t = 0 ∨ IsMaximalMonotone (ofFun H)`. -/
theorem proximalStepOp_add_smul_eq {t : ℝ} {H : Z → Z} (ht : 0 ≤ t)
    (hH : t = 0 ∨ MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H)) (v : Z) :
    proximalStepOp t H v + t • H (proximalStepOp t H v) = v :=
  (proximalStepOp_spec ht hH).1 rfl

/-- At the zero operator `H = 0`, `proximalStepOp t 0 v = v` for every `0 ≤ t`. -/
@[simp]
theorem proximalStepOp_zero_op {t : ℝ} (ht : 0 ≤ t) (v : Z) :
    proximalStepOp t (0 : Z → Z) v = v := by
  symm
  rw [proximalStepOp_spec ht (Or.inr MonotoneOperator.isMaximalMonotone_zero)]
  simp

/-- At the zero operator `H = 0`, `proxAnchorStep t γ 0 zBar gNext` reduces identically to the
explicit moving-anchor update `zBar + γ • gNext` for every `0 ≤ t`. -/
@[simp]
theorem proxAnchorStep_zero_op {t : ℝ} (ht : 0 ≤ t) (γ : ℝ) (zBar gNext : Z) :
    proxAnchorStep t γ (0 : Z → Z) zBar gNext = zBar + γ • gNext := by
  rw [proxAnchorStep_def, proximalStepOp_zero_op ht]
  simp

/-- Implicit proximal anchor-difference equation: under `0 ≤ t` and
`t = 0 ∨ IsMaximalMonotone (ofFun H)`,
`zBar - proxAnchorStep t γ H zBar gNext =
-(γ • gNext) - t • (H zBar - H (proxAnchorStep t γ H zBar gNext))`. -/
theorem proxAnchorStep_sub_eq {t γ : ℝ} {H : Z → Z} (ht : 0 ≤ t)
    (hH : t = 0 ∨ MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H))
    (zBar gNext : Z) :
    zBar - proxAnchorStep t γ H zBar gNext =
      -(γ • gNext) - t • (H zBar - H (proxAnchorStep t γ H zBar gNext)) := by
  have heq := proximalStepOp_add_smul_eq ht hH (zBar + γ • gNext + t • H zBar)
  change proxAnchorStep t γ H zBar gNext + t • H (proxAnchorStep t γ H zBar gNext) =
    zBar + γ • gNext + t • H zBar at heq
  calc zBar - proxAnchorStep t γ H zBar gNext
      = zBar - (zBar + γ • gNext + t • H zBar - t • H (proxAnchorStep t γ H zBar gNext)) := by
        rw [← heq, add_sub_cancel_right]
    _ = -(γ • gNext) - t • (H zBar - H (proxAnchorStep t γ H zBar gNext)) := by
        rw [smul_sub]
        abel

/-- Convenience wrapper for `proxAnchorStep_sub_eq` under `IsMonotoneOperator H` and
`Continuous H`. -/
theorem proxAnchorStep_sub_eq_of_monotone_continuous {t γ : ℝ} {H : Z → Z} (ht : 0 ≤ t)
    (hmono : IsMonotoneOperator H) (hcont : Continuous H) (zBar gNext : Z) :
    zBar - proxAnchorStep t γ H zBar gNext =
      -(γ • gNext) - t • (H zBar - H (proxAnchorStep t γ H zBar gNext)) :=
  proxAnchorStep_sub_eq ht
    (Or.inr (MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hmono hcont)) zBar gNext

/-- Explicit Hilbert-space inner-product identity for `proxAnchorStep` when `0 < B (k + 1)`. -/
theorem proxAnchorStep_inner_eq {B δ : ℕ → ℝ} {c₀ t : ℝ} {H : Z → Z}
    (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H)) {k : ℕ}
    (hB : 0 < B (k + 1)) (ht : 0 ≤ t) (hc₀ : 0 < c₀) (hδ : ∀ i, 0 ≤ δ i) (hδk : 0 < δ k)
    (zBar gNext : Z) :
    B (k + 1) *
        ⟪gNext, proxAnchorStep t (anchorGamma B (cSeq c₀ δ) δ (k + 1)) H zBar gNext - zBar⟫_ℝ =
      (B (k + 1) / anchorGamma B (cSeq c₀ δ) δ (k + 1)) *
        (‖zBar - proxAnchorStep t (anchorGamma B (cSeq c₀ δ) δ (k + 1)) H zBar gNext‖ ^ 2 +
          t * ⟪zBar - proxAnchorStep t (anchorGamma B (cSeq c₀ δ) δ (k + 1)) H zBar gNext,
            H zBar - H (proxAnchorStep t (anchorGamma B (cSeq c₀ δ) δ (k + 1)) H zBar gNext)⟫_ℝ) :=
  proxAnchor_rel_inner_eq hB hc₀ hδ hδk (proxAnchorStep_sub_eq ht (Or.inr hH) zBar gNext)

/-- Explicit Hilbert-space proximal moving-anchor Lyapunov dissipation inequality for
`proxAnchorStep`: for maximally monotone `ofFun H`, `0 ≤ B (k + 1)`, `0 ≤ t`, `0 < c₀`,
`∀ i, 0 ≤ δ i`, and `0 < δ k`,
`0 ≤ B (k + 1) * ⟪gNext, zBarNext - zBar⟫_ℝ + c_k ‖zStar - zBar‖ ^ 2 -
c_{k+1} ‖zStar - zBarNext‖ ^ 2` where
`zBarNext = proxAnchorStep t (anchorGamma B (cSeq c₀ δ) δ (k + 1)) H zBar gNext`. -/
theorem proxAnchorStep_lyapunov_nonneg {B δ : ℕ → ℝ} {c₀ t : ℝ} {H : Z → Z}
    (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H)) {k : ℕ}
    (hB : 0 ≤ B (k + 1)) (ht : 0 ≤ t) (hc₀ : 0 < c₀) (hδ : ∀ i, 0 ≤ δ i) (hδk : 0 < δ k)
    (zStar zBar gNext : Z) :
    0 ≤ B (k + 1) *
        ⟪gNext, proxAnchorStep t (anchorGamma B (cSeq c₀ δ) δ (k + 1)) H zBar gNext - zBar⟫_ℝ +
      cSeq c₀ δ k * ‖zStar - zBar‖ ^ 2 -
      cSeq c₀ δ (k + 1) *
        ‖zStar - proxAnchorStep t (anchorGamma B (cSeq c₀ δ) δ (k + 1)) H zBar gNext‖ ^ 2 := by
  have hmono : IsMonotoneOperator H := MonotoneOperator.isSetMonotone_ofFun_iff.1 hH.isSetMonotone
  exact proxAnchor_rel_lyapunov_nonneg hmono hB ht hc₀ hδ hδk zStar
    (proxAnchorStep_sub_eq ht (Or.inr hH) zBar gNext)

end HilbertProximal

end ProximalAnchorStep

/-! ### Modified (Proximal) EAG-V with Moving Anchor -/

section ProximalEAGV

section AlgorithmDefs

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-- Joint iterate-anchor state `(z^k, zBar^k)` of the modified (proximal) EAG-V algorithm with
moving anchor, using the canonical EAG-V parameter schedules `eagvBeta`, `eagvAlpha R α₀`, and
`eagvB`. -/
def proxMaEagvState (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) : ℕ → Z × Z
  | 0 => (z₀, z₀)
  | k + 1 =>
      let z := (proxMaEagvState G H R α₀ c₀ δ t z₀ k).1
      let zBar := (proxMaEagvState G H R α₀ c₀ δ t z₀ k).2
      let zHalf := z + eagvBeta k • (zBar - z) - eagvAlpha R α₀ k • G z
      let zNext := z + eagvBeta k • (zBar - z) - eagvAlpha R α₀ k • G zHalf
      let γNext := anchorGamma eagvB (cSeq c₀ δ) δ (k + 1)
      let zBarNext := proxAnchorStep (t k) γNext H zBar (G zNext)
      (zNext, zBarNext)

/-- Stepwise definitional equation for `proxMaEagvState`. -/
theorem proxMaEagvState_def (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) :
    ∀ k : ℕ, proxMaEagvState G H R α₀ c₀ δ t z₀ k =
      match k with
      | 0 => (z₀, z₀)
      | m + 1 =>
          let z := (proxMaEagvState G H R α₀ c₀ δ t z₀ m).1
          let zBar := (proxMaEagvState G H R α₀ c₀ δ t z₀ m).2
          let zHalf := z + eagvBeta m • (zBar - z) - eagvAlpha R α₀ m • G z
          let zNext := z + eagvBeta m • (zBar - z) - eagvAlpha R α₀ m • G zHalf
          let γNext := anchorGamma eagvB (cSeq c₀ δ) δ (m + 1)
          (zNext, proxAnchorStep (t m) γNext H zBar (G zNext))
  | 0 => rfl
  | _ + 1 => rfl

/-- Primal iterate sequence `z^k` of the modified (proximal) EAG-V algorithm with moving anchor. -/
def proxMaEagvIter (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  (proxMaEagvState G H R α₀ c₀ δ t z₀ k).1

/-- Definitional unfolding of `proxMaEagvIter`. -/
theorem proxMaEagvIter_def (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    proxMaEagvIter G H R α₀ c₀ δ t z₀ k = (proxMaEagvState G H R α₀ c₀ δ t z₀ k).1 := rfl

/-- Moving-anchor sequence `zBar^k` of the modified (proximal) EAG-V algorithm with moving anchor.
-/
def proxMaEagvAnchor (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  (proxMaEagvState G H R α₀ c₀ δ t z₀ k).2

/-- Definitional unfolding of `proxMaEagvAnchor`. -/
theorem proxMaEagvAnchor_def (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    proxMaEagvAnchor G H R α₀ c₀ δ t z₀ k = (proxMaEagvState G H R α₀ c₀ δ t z₀ k).2 := rfl

/-- Extragradient midpoint sequence `z^{k + 1/2}` of the modified (proximal) EAG-V algorithm with
moving anchor. -/
def proxMaEagvHalf (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  proxMaEagvIter G H R α₀ c₀ δ t z₀ k +
    eagvBeta k •
      (proxMaEagvAnchor G H R α₀ c₀ δ t z₀ k - proxMaEagvIter G H R α₀ c₀ δ t z₀ k) -
    eagvAlpha R α₀ k • G (proxMaEagvIter G H R α₀ c₀ δ t z₀ k)

/-- Definitional unfolding of `proxMaEagvHalf`. -/
theorem proxMaEagvHalf_def (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    proxMaEagvHalf G H R α₀ c₀ δ t z₀ k =
      proxMaEagvIter G H R α₀ c₀ δ t z₀ k +
        eagvBeta k •
          (proxMaEagvAnchor G H R α₀ c₀ δ t z₀ k - proxMaEagvIter G H R α₀ c₀ δ t z₀ k) -
        eagvAlpha R α₀ k • G (proxMaEagvIter G H R α₀ c₀ δ t z₀ k) := rfl

/-- Pointwise evaluation formula for `proxMaEagvHalf`. -/
@[simp, grind =]
theorem proxMaEagvHalf_apply (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    proxMaEagvHalf G H R α₀ c₀ δ t z₀ k =
      proxMaEagvIter G H R α₀ c₀ δ t z₀ k +
        eagvBeta k •
          (proxMaEagvAnchor G H R α₀ c₀ δ t z₀ k - proxMaEagvIter G H R α₀ c₀ δ t z₀ k) -
        eagvAlpha R α₀ k • G (proxMaEagvIter G H R α₀ c₀ δ t z₀ k) := rfl

/-- Initial iterate `proxMaEagvIter ... 0 = z₀`. -/
@[simp, grind =]
theorem proxMaEagvIter_zero (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) :
    proxMaEagvIter G H R α₀ c₀ δ t z₀ 0 = z₀ := rfl

/-- Initial anchor `proxMaEagvAnchor ... 0 = z₀`. -/
@[simp, grind =]
theorem proxMaEagvAnchor_zero (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) :
    proxMaEagvAnchor G H R α₀ c₀ δ t z₀ 0 = z₀ := rfl

/-- Stepwise primal update formula for `proxMaEagvIter`. -/
@[simp, grind =]
theorem proxMaEagvIter_succ (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    proxMaEagvIter G H R α₀ c₀ δ t z₀ (k + 1) =
      proxMaEagvIter G H R α₀ c₀ δ t z₀ k +
        eagvBeta k •
          (proxMaEagvAnchor G H R α₀ c₀ δ t z₀ k - proxMaEagvIter G H R α₀ c₀ δ t z₀ k) -
        eagvAlpha R α₀ k • G (proxMaEagvHalf G H R α₀ c₀ δ t z₀ k) :=
  rfl

/-- Stepwise proximal moving-anchor update formula for `proxMaEagvAnchor`:
`zBar^{k+1} = (I + t_k H)⁻¹(zBar^k + γ_{k+1} • G(z^{k+1}) + t_k • H(zBar^k))`. -/
@[simp, grind =]
theorem proxMaEagvAnchor_succ (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    proxMaEagvAnchor G H R α₀ c₀ δ t z₀ (k + 1) =
      proxAnchorStep (t k) (anchorGamma eagvB (cSeq c₀ δ) δ (k + 1)) H
        (proxMaEagvAnchor G H R α₀ c₀ δ t z₀ k)
        (G (proxMaEagvIter G H R α₀ c₀ δ t z₀ (k + 1))) :=
  rfl

/-- Relational specification of a coupled primal-anchor trajectory `(z, zBar)` satisfying the
modified (proximal) moving-anchor EAG-V equations with implicit proximal anchor relation
`zBar k - zBar (k + 1) = -(γ_{k+1} • G(z (k + 1))) - t k • (H (zBar k) - H (zBar (k + 1)))`. -/
def IsProxMaEagvTrajectory (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z)
    (z zBar : ℕ → Z) : Prop :=
  z 0 = z₀ ∧ zBar 0 = z₀ ∧
    ∀ k : ℕ,
      (let zHalf := z k + eagvBeta k • (zBar k - z k) - eagvAlpha R α₀ k • G (z k)
       z (k + 1) = z k + eagvBeta k • (zBar k - z k) - eagvAlpha R α₀ k • G zHalf) ∧
      zBar k - zBar (k + 1) =
        -(anchorGamma eagvB (cSeq c₀ δ) δ (k + 1) • G (z (k + 1))) -
          t k • (H (zBar k) - H (zBar (k + 1)))

/-- Definitional unfolding of `IsProxMaEagvTrajectory`. -/
theorem isProxMaEagvTrajectory_def (G H : Z → Z) (R α₀ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z)
    (z zBar : ℕ → Z) :
    IsProxMaEagvTrajectory G H R α₀ c₀ δ t z₀ z zBar =
      (z 0 = z₀ ∧ zBar 0 = z₀ ∧
        ∀ k : ℕ,
          (let zHalf := z k + eagvBeta k • (zBar k - z k) - eagvAlpha R α₀ k • G (z k)
           z (k + 1) = z k + eagvBeta k • (zBar k - z k) - eagvAlpha R α₀ k • G zHalf) ∧
          zBar k - zBar (k + 1) =
            -(anchorGamma eagvB (cSeq c₀ δ) δ (k + 1) • G (z (k + 1))) -
              t k • (H (zBar k) - H (zBar (k + 1)))) := rfl

/-- Equivalence characterization of `IsProxMaEagvTrajectory`. -/
@[simp, grind =]
theorem isProxMaEagvTrajectory_iff {G H : Z → Z} {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ} {z₀ : Z}
    {z zBar : ℕ → Z} :
    IsProxMaEagvTrajectory G H R α₀ c₀ δ t z₀ z zBar ↔
      z 0 = z₀ ∧ zBar 0 = z₀ ∧
        ∀ k : ℕ,
          (let zHalf := z k + eagvBeta k • (zBar k - z k) - eagvAlpha R α₀ k • G (z k)
           z (k + 1) = z k + eagvBeta k • (zBar k - z k) - eagvAlpha R α₀ k • G zHalf) ∧
          zBar k - zBar (k + 1) =
            -(anchorGamma eagvB (cSeq c₀ δ) δ (k + 1) • G (z (k + 1))) -
              t k • (H (zBar k) - H (zBar (k + 1))) := Iff.rfl

end AlgorithmDefs

section ZeroProximalReduction

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private theorem proxMaEagv_zero_t_eq_maEagv (G H : Z → Z) (R α₀ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ : Z) (k : ℕ) :
    let γ : ℕ → Z → ℝ := fun j _ ↦ anchorGamma eagvB (cSeq c₀ δ) δ j
    proxMaEagvIter G H R α₀ c₀ δ (fun _ ↦ 0) z₀ k = maEagvIter G R α₀ γ z₀ k ∧
      proxMaEagvAnchor G H R α₀ c₀ δ (fun _ ↦ 0) z₀ k = maEagvAnchor G R α₀ γ z₀ k := by
  intro γ
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      have hIter : proxMaEagvIter G H R α₀ c₀ δ (fun _ ↦ 0) z₀ (k + 1) =
          maEagvIter G R α₀ γ z₀ (k + 1) := by
        rw [proxMaEagvIter_succ, proxMaEagvHalf_apply, ih.1, ih.2, maEagvIter_succ,
          maEagvHalf_apply, eagvBeta_apply]
      refine ⟨hIter, ?_⟩
      rw [proxMaEagvAnchor_succ, proxAnchorStep_zero_left, ih.2, hIter, maEagvAnchor_succ]

/-- Setting `t = fun _ ↦ 0` in `proxMaEagvIter` recovers the explicit moving-anchor EAG-V iterate
sequence `maEagvIter` identically. -/
theorem proxMaEagvIter_zero_t_eq_maEagvIter (G H : Z → Z) (R α₀ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ : Z) (k : ℕ) :
    proxMaEagvIter G H R α₀ c₀ δ (fun _ ↦ 0) z₀ k =
      maEagvIter G R α₀ (fun j _ ↦ anchorGamma eagvB (cSeq c₀ δ) δ j) z₀ k :=
  (proxMaEagv_zero_t_eq_maEagv G H R α₀ c₀ δ z₀ k).1

/-- Setting `t = fun _ ↦ 0` in `proxMaEagvAnchor` recovers the explicit moving-anchor EAG-V anchor
sequence `maEagvAnchor` identically. -/
theorem proxMaEagvAnchor_zero_t_eq_maEagvAnchor (G H : Z → Z) (R α₀ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ : Z) (k : ℕ) :
    proxMaEagvAnchor G H R α₀ c₀ δ (fun _ ↦ 0) z₀ k =
      maEagvAnchor G R α₀ (fun j _ ↦ anchorGamma eagvB (cSeq c₀ δ) δ j) z₀ k :=
  (proxMaEagv_zero_t_eq_maEagv G H R α₀ c₀ δ z₀ k).2

end ZeroProximalReduction

section RelationalConvergence

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Relational Lyapunov monotonicity for modified (proximal) EAG-V on any real inner product space
(requiring neither completeness nor maximal monotonicity): for any monotone `R`-Lipschitz operator
`G`, any monotone operator `H`, `∀ k, 0 ≤ t k`, and any trajectory `(z, zBar)` satisfying
`IsProxMaEagvTrajectory G H R α₀ c₀ δ t z₀ z zBar`, the moving-anchor EAG-V Lyapunov functional
`maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar z zBar` is antitone. -/
theorem proxMaEagvRel_lyapunov_antitone {G H : Z → Z} {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (ht : ∀ k, 0 ≤ t k) (hH : IsMonotoneOperator H)
    {z₀ : Z} {z zBar : ℕ → Z}
    (htraj : IsProxMaEagvTrajectory G H R α₀ c₀ δ t z₀ z zBar) (zStar : Z) :
    Antitone (maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar z zBar) := by
  have hαR : α₀ * R ≤ 3 / 4 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * R)).1 hα₀.2
    linarith
  have hα_eq : eagGenAlpha eagvBeta R α₀ = eagvAlpha R α₀ :=
    funext (eagGenAlpha_eagvBeta hR.le hα₀.1 hαR)
  refine antitone_nat_of_succ_le fun k ↦ ?_
  set zk := z k
  set zBark := zBar k
  set βk := eagvBeta k
  set αk := eagvAlpha R α₀ k
  set zHalf := zk + βk • (zBark - zk) - αk • G zk
  set zk1 := z (k + 1)
  set zBark1 := zBar (k + 1)
  have hβ_mem := eagvBeta_mem_Ioo k
  have hβ_next := eagvBeta_mem_Ioo (k + 1)
  have h1β_pos : 0 < 1 - βk := sub_pos.2 hβ_mem.2
  have hα_pos : 0 < αk := eagvAlpha_pos hR.le hα₀.1 hαR k
  have hαR_lt : αk * R < 1 := eagvAlpha_mul_lt_one hR.le hα₀.1 hαR k
  have hr_ne : 1 - αk ^ 2 * R ^ 2 ≠ 0 := by
    have hsq : αk ^ 2 * R ^ 2 = (αk * R) ^ 2 := by ring
    nlinarith [mul_nonneg hα_pos.le hR.le]
  have hzk1_eq : zk1 = zk + βk • (zBark - zk) - αk • G zHalf := (htraj.2.2 k).1
  have hdiff_half : zHalf - zk1 = αk • (G zHalf - G zk) := by
    rw [hzk1_eq]
    dsimp only [zHalf]
    module
  have hdiff_z : zk - zk1 = βk • (zk - zBark) + αk • G zHalf := by
    rw [hzk1_eq]
    module
  have hdiff_zBar : zBark - zk1 = (1 - βk) • (zBark - zk) + αk • G zHalf := by
    rw [hzk1_eq]
    module
  have hlip_step : ‖G zk1 - G zHalf‖ ≤ αk * R * ‖G zk - G zHalf‖ := by
    calc ‖G zk1 - G zHalf‖
        ≤ R * ‖zk1 - zHalf‖ := hG_lip zk1 zHalf
      _ = R * ‖zHalf - zk1‖ := by rw [norm_sub_rev]
      _ = R * (αk * ‖G zHalf - G zk‖) := by
        rw [hdiff_half, norm_smul, Real.norm_of_nonneg hα_pos.le]
      _ = αk * R * ‖G zk - G zHalf‖ := by rw [norm_sub_rev]; ring
  have hsos := yoonRyu_sos_step_nonneg (G zk) (G zHalf) (G zk1)
    hα_pos hR.le hαR_lt hβ_mem.1 hβ_mem.2 (eagvB_pos k).le hlip_step
  dsimp only at hsos
  have hA_cur : αk / (2 * βk) * eagvB k = eagvA R α₀ k := by
    rw [← eagGenB_eagvBeta k, ← eagGenA_apply, eagGenA_eagvBeta]
  have hB_succ : eagvB k / (1 - βk) = eagvB (k + 1) := by
    rw [← eagGenB_eagvBeta k, ← eagGenB_succ, eagGenB_eagvBeta]
  have hA_succ :
      eagvA R α₀ k * (1 - αk ^ 2 * R ^ 2 - βk ^ 2) /
        ((1 - βk) ^ 2 * (1 - αk ^ 2 * R ^ 2)) = eagvA R α₀ (k + 1) := by
    have hrec := eagGenA_succ_eq (R := R) (α₀ := α₀) hβ_mem.1.ne' hβ_next.1.ne' h1β_pos.ne'
      (by simpa only [hα_eq] using hr_ne)
    rw [hα_eq, eagGenA_eagvBeta, eagGenA_eagvBeta] at hrec
    exact hrec.symm
  rw [hA_cur, hB_succ, hA_succ] at hsos
  have hmono_term : 0 ≤ (eagvB k / βk) * ⟪G zk - G zk1, zk - zk1⟫_ℝ :=
    mul_nonneg (div_nonneg (eagvB_pos k).le hβ_mem.1.le) (hG_mono zk zk1)
  have hanchor := proxAnchor_rel_lyapunov_nonneg hH (eagvB_pos (k + 1)).le (ht k) hc₀
    (fun i ↦ (hδ i).le) (hδ k) zStar (htraj.2.2 k).2
  have hin1 :
      ⟪G zk1, zk1 - zBark1⟫_ℝ =
        (1 - βk) * ⟪G zk1, zk - zBark⟫_ℝ - αk * ⟪G zHalf, G zk1⟫_ℝ -
          ⟪G zk1, zBark1 - zBark⟫_ℝ := by
    rw [show zk1 - zBark1 = (zk1 - zBark) - (zBark1 - zBark) by abel, inner_sub_right,
      show zk1 - zBark = -((1 - βk) • (zBark - zk) + αk • G zHalf) by rw [← hdiff_zBar]; abel,
      inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      show zBark - zk = -(zk - zBark) by abel, inner_neg_right,
      real_inner_comm (G zk1) (G zHalf)]
    ring
  have hin2 :
      ⟪G zk - G zk1, zk - zk1⟫_ℝ =
        βk * ⟪G zk, zk - zBark⟫_ℝ - βk * ⟪G zk1, zk - zBark⟫_ℝ +
          αk * ⟪G zHalf, G zk - G zk1⟫_ℝ := by
    rw [hdiff_z, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
      real_inner_comm (G zk - G zk1) (G zHalf)]
    ring
  have hB_cancel : eagvB (k + 1) * (1 - βk) = eagvB k := by
    rw [← hB_succ]
    exact div_mul_cancel₀ _ h1β_pos.ne'
  have hB_eq :
      (eagvB k / βk) * (βk * ⟪G zk, zk - zBark⟫_ℝ - βk * ⟪G zk1, zk - zBark⟫_ℝ +
          αk * ⟪G zHalf, G zk - G zk1⟫_ℝ) =
        eagvB k * ⟪G zk, zk - zBark⟫_ℝ - eagvB (k + 1) * (1 - βk) * ⟪G zk1, zk - zBark⟫_ℝ +
          (αk * eagvB k / βk) * ⟪G zHalf, G zk - G zk1⟫_ℝ := by
    rw [hB_cancel]
    have hβk_ne : βk ≠ 0 := hβ_mem.1.ne'
    field_simp [hβk_ne]
  have hlin_id :
      maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar z zBar k -
          maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar z zBar (k + 1) -
          (eagvB k / βk) * ⟪G zk - G zk1, zk - zk1⟫_ℝ =
        (eagvA R α₀ k * ‖G zk‖ ^ 2 - eagvA R α₀ (k + 1) * ‖G zk1‖ ^ 2 +
            αk * eagvB (k + 1) * ⟪G zHalf, G zk1⟫_ℝ -
            (αk * eagvB k / βk) * ⟪G zHalf, G zk - G zk1⟫_ℝ) +
          (eagvB (k + 1) * ⟪G zk1, zBark1 - zBark⟫_ℝ +
            cSeq c₀ δ k * ‖zStar - zBark‖ ^ 2 -
            cSeq c₀ δ (k + 1) * ‖zStar - zBark1‖ ^ 2) := by
    rw [maEagvLyapunov_apply, maEagvLyapunov_apply]
    change eagvA R α₀ k * ‖G zk‖ ^ 2 + eagvB k * ⟪G zk, zk - zBark⟫_ℝ +
        cSeq c₀ δ k * ‖zStar - zBark‖ ^ 2 -
        (eagvA R α₀ (k + 1) * ‖G zk1‖ ^ 2 + eagvB (k + 1) * ⟪G zk1, zk1 - zBark1⟫_ℝ +
          cSeq c₀ δ (k + 1) * ‖zStar - zBark1‖ ^ 2) -
        (eagvB k / βk) * ⟪G zk - G zk1, zk - zk1⟫_ℝ = _
    rw [hin1, hin2, hB_eq]
    ring
  linarith [hsos, hmono_term, hanchor, hlin_id]

/-- Relational `O(1 / k^2)` squared-operator-norm convergence rate for modified (proximal) EAG-V on
any real inner product space under `IsMonotoneOperator H`: for every `k : ℕ`,
`‖G (z k)‖ ^ 2 ≤ 4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
(eagvAlphaInf R α₀ * (k + 1) * (k + 2))`. -/
theorem proxMaEagvRel_convergence_rate {G H : Z → Z} {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    {zStar : Z} (hzStar : zStar ∈ zeroSetOp G)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hcα : 1 ≤ cInf c₀ δ * eagvAlphaInf R α₀)
    (ht : ∀ k, 0 ≤ t k) (hH : IsMonotoneOperator H)
    {z₀ : Z} {z zBar : ℕ → Z}
    (htraj : IsProxMaEagvTrajectory G H R α₀ c₀ δ t z₀ z zBar) (k : ℕ) :
    ‖G (z k)‖ ^ 2 ≤
      4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
        (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  have hαR : α₀ * R ≤ 3 / 4 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * R)).1 hα₀.2
    linarith
  set αInf := eagvAlphaInf R α₀
  have hαInf_pos : 0 < αInf := eagvAlphaInf_pos hR.le hα₀.1 hαR
  have hanti := proxMaEagvRel_lyapunov_antitone hR hG_mono hG_lip hα₀ hc₀ hδ ht hH htraj zStar
  have hVk_le_V0 :
      maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar z zBar k ≤
        (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 := by
    have h1 := hanti (Nat.zero_le k)
    rw [maEagvLyapunov_zero_of_eq _ _ _ _ htraj.1 htraj.2.1, eagvA_zero, cSeq_zero,
      norm_sub_rev zStar z₀] at h1
    have hGz₀ : ‖G z₀‖ ≤ R * ‖z₀ - zStar‖ := by
      have h0 : G zStar = 0 := hzStar
      simpa only [h0, sub_zero] using hG_lip z₀ zStar
    have hGz₀_sq : ‖G z₀‖ ^ 2 ≤ R ^ 2 * ‖z₀ - zStar‖ ^ 2 := by
      have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hGz₀
      nlinarith
    nlinarith [hα₀.1]
  have hmono_k : 0 ≤ ⟪G (z k), z k - zStar⟫_ℝ := by
    have h0 : G zStar = 0 := hzStar
    simpa only [h0, sub_zero] using hG_mono (z k) zStar
  have hsplit :
      ⟪G (z k), z k - zBar k⟫_ℝ = ⟪G (z k), z k - zStar⟫_ℝ + ⟪G (z k), zStar - zBar k⟫_ℝ := by
    rw [show z k - zBar k = (z k - zStar) + (zStar - zBar k) by abel, inner_add_right]
  have hcs : -⟪G (z k), zStar - zBar k⟫_ℝ ≤ ‖G (z k)‖ * ‖zStar - zBar k‖ := by
    rw [← inner_neg_right]
    exact (real_inner_le_norm (G (z k)) (-(zStar - zBar k))).trans (by rw [norm_neg])
  have hyoung := young_eagv_inner_bound k hαInf_pos ‖G (z k)‖ ‖zStar - zBar k‖
  have hk_ratio : (k + 1 : ℝ) / (αInf * (k + 2 : ℝ)) ≤ 1 / αInf := by
    rw [div_le_div_iff₀ (mul_pos hαInf_pos (by positivity)) hαInf_pos]
    nlinarith [hαInf_pos]
  have hc_ge : (k + 1 : ℝ) / (αInf * (k + 2 : ℝ)) ≤ cSeq c₀ δ k :=
    hk_ratio.trans (((div_le_iff₀ hαInf_pos).2 hcα).trans
      (cInf_le_cSeq hc₀.le (fun i ↦ (hδ i).le) hsum k))
  have hA_ge : αInf / 2 * (k + 1 : ℝ) * (k + 2 : ℝ) ≤
      eagvAlpha R α₀ k * (k + 2 : ℝ) * (k + 1 : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (eagvAlphaInf_le hR.le hα₀.1 hαR k)
      (by positivity : 0 ≤ (k + 2 : ℝ) * (k + 1 : ℝ) / 2)
    linarith
  have hVk_low :
      αInf / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) * ‖G (z k)‖ ^ 2 ≤
        maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar z zBar k := by
    rw [maEagvLyapunov_apply, eagvA_apply, eagvB_apply, hsplit]
    have hA_term := mul_le_mul_of_nonneg_right hA_ge (sq_nonneg ‖G (z k)‖)
    have hB_in : 0 ≤ (k + 1 : ℝ) * ⟪G (z k), z k - zStar⟫_ℝ := mul_nonneg (by positivity) hmono_k
    have hc_term := mul_le_mul_of_nonneg_right hc_ge (sq_nonneg ‖zStar - zBar k‖)
    have hcs_mul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (k + 1 : ℝ))
    nlinarith
  have hmain := hVk_low.trans hVk_le_V0
  have hdenom_pos : 0 < αInf * (k + 1 : ℝ) * (k + 2 : ℝ) := by positivity
  rw [le_div_iff₀ hdenom_pos]
  linarith

end RelationalConvergence

section LyapunovAndRate

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- On any real Hilbert space, when `∀ k, 0 ≤ t k` and `MonotoneOperator.ofFun H` is maximally
monotone, `(proxMaEagvIter, proxMaEagvAnchor)` satisfies `IsProxMaEagvTrajectory`. -/
theorem isProxMaEagvTrajectory_proxMaEagv {G H : Z → Z} {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k)
    (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H)) (z₀ : Z) :
    IsProxMaEagvTrajectory G H R α₀ c₀ δ t z₀
      (proxMaEagvIter G H R α₀ c₀ δ t z₀) (proxMaEagvAnchor G H R α₀ c₀ δ t z₀) := by
  refine ⟨rfl, rfl, fun k ↦ ⟨rfl, ?_⟩⟩
  rw [proxMaEagvAnchor_succ]
  exact proxAnchorStep_sub_eq (ht k) (Or.inr hH) _ _

/-- Nonincreasing property (`Antitone`) of the proximal moving-anchor EAG-V Lyapunov functional
for any monotone `R`-Lipschitz operator `G` and maximally monotone `ofFun H`. -/
theorem proxMaEagvLyapunov_antitone {G H : Z → Z} {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (ht : ∀ k, 0 ≤ t k) (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H))
    (z₀ zStar : Z) :
    Antitone (maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar
      (proxMaEagvIter G H R α₀ c₀ δ t z₀) (proxMaEagvAnchor G H R α₀ c₀ δ t z₀)) :=
  proxMaEagvRel_lyapunov_antitone hR hG_mono hG_lip hα₀ hc₀ hδ ht
    (MonotoneOperator.isSetMonotone_ofFun_iff.1 hH.isSetMonotone)
    (isProxMaEagvTrajectory_proxMaEagv ht hH z₀) zStar

/-- Convenience wrapper for `proxMaEagvLyapunov_antitone` when `H` is single-valued monotone and
continuous. -/
theorem proxMaEagvLyapunov_antitone_of_monotone_continuous {G H : Z → Z} {R α₀ c₀ : ℝ}
    {δ t : ℕ → ℝ} (hR : 0 < R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (ht : ∀ k, 0 ≤ t k) (hH_mono : IsMonotoneOperator H) (hH_cont : Continuous H)
    (z₀ zStar : Z) :
    Antitone (maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar
      (proxMaEagvIter G H R α₀ c₀ δ t z₀) (proxMaEagvAnchor G H R α₀ c₀ δ t z₀)) :=
  proxMaEagvLyapunov_antitone hR hG_mono hG_lip hα₀ hc₀ hδ ht
    (MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hH_mono hH_cont) z₀ zStar

/-- Explicit `O(1 / k^2)` squared-operator-norm convergence rate for the modified (proximal) EAG-V
algorithm with moving anchor: under `Summable (fun k ↦ Real.log (1 + δ k))` and
`1 ≤ cInf c₀ δ * eagvAlphaInf R α₀`, for all `k : ℕ`,
`‖G (proxMaEagvIter G H R α₀ c₀ δ t z₀ k)‖ ^ 2 ≤
4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
(eagvAlphaInf R α₀ * (k + 1) * (k + 2))`. -/
theorem proxMaEagv_convergence_rate {G H : Z → Z} {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    {zStar : Z} (hzStar : zStar ∈ zeroSetOp G)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hcα : 1 ≤ cInf c₀ δ * eagvAlphaInf R α₀)
    (ht : ∀ k, 0 ≤ t k) (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H))
    (z₀ : Z) (k : ℕ) :
    ‖G (proxMaEagvIter G H R α₀ c₀ δ t z₀ k)‖ ^ 2 ≤
      4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
        (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) :=
  proxMaEagvRel_convergence_rate hR hG_mono hG_lip hzStar hα₀ hc₀ hδ hsum hcα ht
    (MonotoneOperator.isSetMonotone_ofFun_iff.1 hH.isSetMonotone)
    (isProxMaEagvTrajectory_proxMaEagv ht hH z₀) k

/-- Convenience wrapper for `proxMaEagv_convergence_rate` when `H` is single-valued monotone and
continuous. -/
theorem proxMaEagv_convergence_rate_of_monotone_continuous {G H : Z → Z} {R α₀ c₀ : ℝ}
    {δ t : ℕ → ℝ} (hR : 0 < R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    {zStar : Z} (hzStar : zStar ∈ zeroSetOp G)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hcα : 1 ≤ cInf c₀ δ * eagvAlphaInf R α₀)
    (ht : ∀ k, 0 ≤ t k) (hH_mono : IsMonotoneOperator H) (hH_cont : Continuous H)
    (z₀ : Z) (k : ℕ) :
    ‖G (proxMaEagvIter G H R α₀ c₀ δ t z₀ k)‖ ^ 2 ≤
      4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
        (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) :=
  proxMaEagv_convergence_rate hR hG_mono hG_lip hzStar hα₀ hc₀ hδ hsum hcα ht
    (MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hH_mono hH_cont) z₀ k

/-- Asymptotic `O(1 / (k + 1)^2)` formulation (`Asymptotics.IsBigO`) of the modified (proximal)
EAG-V squared-operator-norm convergence rate. -/
theorem proxMaEagv_isBigO_inv_sq {G H : Z → Z} {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    {zStar : Z} (hzStar : zStar ∈ zeroSetOp G)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hcα : 1 ≤ cInf c₀ δ * eagvAlphaInf R α₀)
    (ht : ∀ k, 0 ≤ t k) (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H))
    (z₀ : Z) :
    (fun k : ℕ ↦ ‖G (proxMaEagvIter G H R α₀ c₀ δ t z₀ k)‖ ^ 2) =O[atTop]
      (fun k : ℕ ↦ 1 / (k + 1 : ℝ) ^ 2) := by
  have hαR : α₀ * R ≤ 3 / 4 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * R)).1 hα₀.2
    linarith
  let C := 4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 / eagvAlphaInf R α₀
  have hαInf_pos : 0 < eagvAlphaInf R α₀ := eagvAlphaInf_pos hR.le hα₀.1 hαR
  have hC_nn : 0 ≤ C :=
    div_nonneg (mul_nonneg (by nlinarith [hα₀.1, hc₀]) (sq_nonneg _)) hαInf_pos.le
  refine IsBigO.of_bound C (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hrate := proxMaEagv_convergence_rate hR hG_mono hG_lip hzStar hα₀ hc₀ hδ hsum hcα ht hH z₀ k
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc ‖G (proxMaEagvIter G H R α₀ c₀ δ t z₀ k)‖ ^ 2
      ≤ 4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
          (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) := hrate
    _ = C * (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) := by
        dsimp only [C]
        field_simp [hαInf_pos.ne', hk1_pos.ne', hk2_pos.ne']
    _ ≤ C * (1 / (k + 1 : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_nn
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Self-operator preconditioned specialization (`H = G`) of the modified (proximal) EAG-V
convergence rate: since `G` is monotone and `R`-Lipschitz, `G` is automatically continuous and
`MonotoneOperator.ofFun G` is automatically maximally monotone with no extra hypotheses on `G`. -/
theorem proxMaEagv_self_operator_convergence_rate {G : Z → Z} {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    {zStar : Z} (hzStar : zStar ∈ zeroSetOp G)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hcα : 1 ≤ cInf c₀ δ * eagvAlphaInf R α₀)
    (ht : ∀ k, 0 ≤ t k) (z₀ : Z) (k : ℕ) :
    ‖G (proxMaEagvIter G G R α₀ c₀ δ t z₀ k)‖ ^ 2 ≤
      4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
        (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) :=
  proxMaEagv_convergence_rate_of_monotone_continuous hR hG_mono hG_lip hzStar hα₀ hc₀ hδ hsum hcα
    ht hG_mono (continuous_of_lipschitz_norm hR.le hG_lip) z₀ k

end LyapunovAndRate

section SaddleSpecializations

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Smooth convex-concave saddle-function specialization of `proxMaEagvLyapunov_antitone`. -/
theorem proxMaEagvLyapunov_saddle_antitone {L : WithLp 2 (X × Y) → ℝ}
    {H : WithLp 2 (X × Y) → WithLp 2 (X × Y)} {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hSmooth : IsSmoothSaddle R L) (hCC : IsConvexConcave L)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (ht : ∀ k, 0 ≤ t k) (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H))
    (z₀ zStar : WithLp 2 (X × Y)) :
    Antitone (maEagvLyapunov (saddleOp L) (eagvA R α₀) eagvB (cSeq c₀ δ) zStar
      (proxMaEagvIter (saddleOp L) H R α₀ c₀ δ t z₀)
      (proxMaEagvAnchor (saddleOp L) H R α₀ c₀ δ t z₀)) :=
  proxMaEagvLyapunov_antitone hR (isMonotoneOperator_saddleOp hSmooth.differentiable hCC)
    hSmooth.lipschitz_saddleOp hα₀ hc₀ hδ ht hH z₀ zStar

/-- Smooth convex-concave saddle-function specialization of `proxMaEagv_convergence_rate`,
bounding the squared-gradient Hamiltonian `hamiltonian L (z^k) = ‖∇ L(z^k)‖ ^ 2`. -/
theorem proxMaEagv_saddle_convergence_rate {L : WithLp 2 (X × Y) → ℝ}
    {H : WithLp 2 (X × Y) → WithLp 2 (X × Y)} {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hSmooth : IsSmoothSaddle R L) (hCC : IsConvexConcave L)
    {zStar : WithLp 2 (X × Y)} (hzStar : IsSaddlePoint L zStar)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hcα : 1 ≤ cInf c₀ δ * eagvAlphaInf R α₀)
    (ht : ∀ k, 0 ≤ t k) (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H))
    (z₀ : WithLp 2 (X × Y)) (k : ℕ) :
    hamiltonian L (proxMaEagvIter (saddleOp L) H R α₀ c₀ δ t z₀ k) ≤
      4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
        (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  rw [hamiltonian_eq_norm_saddleOp_sq (hSmooth.differentiable _)]
  have hmem : zStar ∈ zeroSetOp (saddleOp L) :=
    saddleOp_eq_zero_of_isSaddlePoint (hSmooth.differentiable zStar) hzStar
  exact proxMaEagv_convergence_rate hR (isMonotoneOperator_saddleOp hSmooth.differentiable hCC)
    hSmooth.lipschitz_saddleOp hmem hα₀ hc₀ hδ hsum hcα ht hH z₀ k

/-- Smooth convex-concave saddle-function specialization of the self-operator preconditioned
(`H = saddleOp L`) modified EAG-V convergence rate. -/
theorem proxMaEagv_saddle_self_operator_convergence_rate {L : WithLp 2 (X × Y) → ℝ}
    {R α₀ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hSmooth : IsSmoothSaddle R L) (hCC : IsConvexConcave L)
    {zStar : WithLp 2 (X × Y)} (hzStar : IsSaddlePoint L zStar)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hcα : 1 ≤ cInf c₀ δ * eagvAlphaInf R α₀)
    (ht : ∀ k, 0 ≤ t k) (z₀ : WithLp 2 (X × Y)) (k : ℕ) :
    hamiltonian L (proxMaEagvIter (saddleOp L) (saddleOp L) R α₀ c₀ δ t z₀ k) ≤
      4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
        (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  rw [hamiltonian_eq_norm_saddleOp_sq (hSmooth.differentiable _)]
  have hmem : zStar ∈ zeroSetOp (saddleOp L) :=
    saddleOp_eq_zero_of_isSaddlePoint (hSmooth.differentiable zStar) hzStar
  exact proxMaEagv_self_operator_convergence_rate (Z := WithLp 2 (X × Y)) hR
    (isMonotoneOperator_saddleOp hSmooth.differentiable hCC)
    hSmooth.lipschitz_saddleOp hmem hα₀ hc₀ hδ hsum hcα ht z₀ k

end SaddleSpecializations

end ProximalEAGV

/-! ### Concrete Non-Vacuity Witness with Strictly Positive Proximal Parameters -/

section NonVacuityWitnesses

/-- Non-vacuity witness for modified (proximal) EAG-V with moving anchor: on the pure bilinear
saddle objective `almostBilinear 0` (`R = 1`, saddle point `zStar = 0`) with self-operator
preconditioner `H = saddleOp (almostBilinear 0)`, strictly positive proximal parameter `t k = 1`
(separating the proximal anchor step from the explicit step), `α₀ = 1 / 2`, `δ = geomDelta 1`, and
`c₀ = (7 / (2 * α₀)) * Real.exp (∑' k, Real.log (1 + geomDelta 1 k))`, every hypothesis of the
convergence rate theorem holds and the explicit `O(1 / k^2)` rate holds at every iteration `k : ℕ`,
with a strictly different anchor step from `t = 0` at `z₀ = (1, 0)`. -/
theorem proxMaEagv_witness_satisfies_hypotheses :
    let L := almostBilinear 0
    let G := saddleOp L
    let α₀ : ℝ := 1 / 2
    let δ := geomDelta 1
    let c₀ : ℝ := 7 / (2 * α₀) * Real.exp (∑' k : ℕ, Real.log (1 + δ k))
    let t : ℕ → ℝ := fun _ ↦ 1
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    (0 < (1 : ℝ) ∧ α₀ ∈ Set.Ioo 0 (3 / (4 * (1 : ℝ))) ∧ 0 < c₀ ∧ (∀ k, 0 < δ k) ∧
        Summable (fun k ↦ Real.log (1 + δ k)) ∧
        1 ≤ cInf c₀ δ * eagvAlphaInf 1 α₀ ∧ (∀ k, 0 < t k)) ∧
      proxMaEagvAnchor G G 1 α₀ c₀ δ t z₀ 1 ≠ proxMaEagvAnchor G G 1 α₀ c₀ δ (fun _ ↦ 0) z₀ 1 ∧
      ∀ k : ℕ,
        hamiltonian L (proxMaEagvIter G G 1 α₀ c₀ δ t z₀ k) ≤
          4 * (α₀ * (1 : ℝ) ^ 2 + c₀) * ‖z₀ - (0 : WithLp 2 (ℝ × ℝ))‖ ^ 2 /
            (eagvAlphaInf 1 α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  dsimp only
  let L := almostBilinear 0
  let G := saddleOp L
  let α₀ : ℝ := 1 / 2
  let δ := geomDelta 1
  let c₀ : ℝ := 7 / (2 * α₀) * Real.exp (∑' k : ℕ, Real.log (1 + δ k))
  let t : ℕ → ℝ := fun _ ↦ 1
  let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * (1 : ℝ))) := by
    dsimp only [α₀]
    norm_num
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀, α₀]
    positivity
  have hδ_pos : ∀ k, 0 < δ k := geomDelta_pos zero_lt_one
  have hsum : Summable (fun k ↦ Real.log (1 + δ k)) := summable_log_one_add_geomDelta zero_le_one
  have hcInf_eq : cInf c₀ δ = 7 / (2 * α₀) := by
    rw [cInf_def]
    dsimp only [c₀]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hαInf_lb : (2 / 7 : ℝ) * α₀ ≤ eagvAlphaInf 1 α₀ :=
    two_sevenths_mul_le_eagvAlphaInf zero_le_one hα₀.1 (by dsimp only [α₀]; norm_num)
  have hcα : 1 ≤ cInf c₀ δ * eagvAlphaInf 1 α₀ := by
    rw [hcInf_eq]
    calc (1 : ℝ) = (7 / (2 * α₀)) * ((2 / 7 : ℝ) * α₀) := by dsimp only [α₀]; norm_num
      _ ≤ (7 / (2 * α₀)) * eagvAlphaInf 1 α₀ :=
          mul_le_mul_of_nonneg_left hαInf_lb (by dsimp only [α₀]; norm_num)
  have hSmooth : IsSmoothSaddle 1 L := isSmoothSaddle_almostBilinear_zero
  have hCC : IsConvexConcave L := isConvexConcave_almostBilinear le_rfl
  have hzStar : IsSaddlePoint L (0 : WithLp 2 (ℝ × ℝ)) := isSaddlePoint_almostBilinear_zero le_rfl
  have hG_mono : IsMonotoneOperator G := isMonotoneOperator_saddleOp hSmooth.differentiable hCC
  have hG_cont : Continuous G := continuous_of_lipschitz_norm zero_le_one hSmooth.lipschitz_saddleOp
  have hsep : proxMaEagvAnchor G G 1 α₀ c₀ δ t z₀ 1 ≠
      proxMaEagvAnchor G G 1 α₀ c₀ δ (fun _ ↦ 0) z₀ 1 := by
    intro heq
    set z1 := proxMaEagvIter G G 1 α₀ c₀ δ t z₀ 1
    set zBar1 := proxMaEagvAnchor G G 1 α₀ c₀ δ t z₀ 1
    set γ1 := anchorGamma eagvB (cSeq c₀ δ) δ 1
    have hz1_eq : proxMaEagvIter G G 1 α₀ c₀ δ (fun _ ↦ 0) z₀ 1 = z1 := rfl
    have hspec1 : zBar1 + (1 : ℝ) • G zBar1 = z₀ + γ1 • G z1 + (1 : ℝ) • G z₀ := by
      have hanc1 : zBar1 = proxAnchorStep (t 0) γ1 G z₀ (G z1) :=
        proxMaEagvAnchor_succ G G 1 α₀ c₀ δ t z₀ 0
      dsimp only [proxAnchorStep, t] at hanc1
      exact (proximalStepOp_spec_of_monotone_continuous zero_le_one hG_mono hG_cont).1 hanc1.symm
    have hanc0 : proxMaEagvAnchor G G 1 α₀ c₀ δ (fun _ ↦ 0) z₀ 1 = z₀ + γ1 • G z1 := by
      rw [proxMaEagvAnchor_succ, proxMaEagvAnchor_zero, hz1_eq, proxAnchorStep_zero_left]
    rw [hanc0] at heq
    have hG_diff : G (z₀ + γ1 • G z1) - G z₀ = 0 := by
      rw [heq] at hspec1
      have h1 : (1 : ℝ) • G (z₀ + γ1 • G z1) = (1 : ℝ) • G z₀ := by
        calc (1 : ℝ) • G (z₀ + γ1 • G z1)
            = (z₀ + γ1 • G z1 + (1 : ℝ) • G (z₀ + γ1 • G z1)) - (z₀ + γ1 • G z1) := by abel
          _ = (z₀ + γ1 • G z1 + (1 : ℝ) • G z₀) - (z₀ + γ1 • G z1) := by rw [hspec1]
          _ = (1 : ℝ) • G z₀ := by abel
      rw [one_smul, one_smul] at h1
      exact sub_eq_zero.2 h1
    have hγ1_pos : 0 < γ1 :=
      anchorGamma_succ_pos (eagvB_pos 1) (cSeq_pos hc₀_pos (fun i ↦ (hδ_pos i).le) 1) (hδ_pos 0)
    have hz1_half : proxMaEagvHalf G G 1 α₀ c₀ δ t z₀ 0 =
        WithLp.toLp 2 (1, (1 / 2 : ℝ)) := by
      rw [proxMaEagvHalf_apply, proxMaEagvIter_zero, proxMaEagvAnchor_zero]
      apply WithLp.ofLp_injective 2
      ext <;> simp [G, L, saddleOp_almostBilinear, z₀, α₀]
    have hz1_val : z1 = WithLp.toLp 2 (3 / 4, (1 / 2 : ℝ)) := by
      dsimp only [z1]
      rw [proxMaEagvIter_succ, proxMaEagvIter_zero, proxMaEagvAnchor_zero, hz1_half]
      apply WithLp.ofLp_injective 2
      ext
      · simp [G, L, saddleOp_almostBilinear, z₀, α₀]; norm_num
      · simp [G, L, saddleOp_almostBilinear, z₀, α₀]
    have hGz1_ne : G z1 ≠ 0 := by
      rw [hz1_val]
      intro h0
      have hfst := congrArg WithLp.fst h0
      simp [G, L, saddleOp_almostBilinear] at hfst
    have hG_inj : G (z₀ + γ1 • G z1) - G z₀ ≠ 0 := by
      intro h0
      have heq_z : z₀ + γ1 • G z1 = z₀ := by
        have hsub : G (z₀ + γ1 • G z1 - z₀) = 0 := by
          have : G (z₀ + γ1 • G z1 - z₀) = G (z₀ + γ1 • G z1) - G z₀ := by
            apply WithLp.ofLp_injective 2
            ext <;> simp [G, L, saddleOp_almostBilinear]
          rwa [this]
        exact sub_eq_zero.1 ((saddleOp_almostBilinear_eq_zero_iff 0 _).1 hsub)
      have hsmul0 : γ1 • G z1 = 0 := by
        calc γ1 • G z1 = (z₀ + γ1 • G z1) - z₀ := by abel
          _ = z₀ - z₀ := by rw [heq_z]
          _ = 0 := sub_self z₀
      exact hGz1_ne ((smul_eq_zero.1 hsmul0).resolve_left hγ1_pos.ne')
    exact hG_inj hG_diff
  refine ⟨⟨zero_lt_one, hα₀, hc₀_pos, hδ_pos, hsum, hcα, fun _ ↦ zero_lt_one⟩, hsep, fun k ↦ ?_⟩
  exact proxMaEagv_saddle_self_operator_convergence_rate zero_lt_one hSmooth hCC hzStar hα₀
    hc₀_pos hδ_pos hsum hcα (fun _ ↦ zero_le_one) z₀ k

end NonVacuityWitnesses

end Papers.arxiv_2308_12359

end
