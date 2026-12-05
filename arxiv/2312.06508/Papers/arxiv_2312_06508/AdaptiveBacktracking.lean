module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06508.AdaptiveStepDefs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Adaptive-Step Back-Tracking Termination (`arxiv.tex:780-786`)

Defines the back-tracking step-size procedure `backtrackUpdate` and proves finite termination
(`exists_backtrack_adaptStepCond`) with a uniform positive step lower bound.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace

section Backtracking

private lemma localSecantLip_nonneg_bt {n d : ℕ} {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ} (hp : AsmProb f h L)
    (i : Fin n) (u v : LocalSpace d) : 0 ≤ localSecantLip f i u v := by
  rw [localSecantLip_def]
  exact div_nonneg ((convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    fun z _ ↦ hp.f_hasGradientAt i z).mp (hp.f_convex i) u (Set.mem_univ _) v (Set.mem_univ _))
    (sq_nonneg _)

/-- Back-tracking step-size sequence (`arxiv.tex:780-786`). -/
noncomputable def backtrackUpdate {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (i : Fin n) (z : NetState n d) (c γ₀ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | m + 1 =>
    let γ := backtrackUpdate W α f h i z c γ₀ m
    let Lk := localSecantLip f i (z i) (adaptProxDgdBlockStep W α f h (fun _ ↦ γ) z i)
    if γ ≤ 1 / (2 * α * Lk + 1 - W i i) then γ else c / (2 * α * Lk + 1 - W i i)

@[simp] theorem backtrackUpdate_zero {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (i : Fin n) (z : NetState n d) (c γ₀ : ℝ) :
    backtrackUpdate W α f h i z c γ₀ 0 = γ₀ := by unfold backtrackUpdate; rfl

theorem backtrackUpdate_succ {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (i : Fin n) (z : NetState n d) (c γ₀ : ℝ) (m : ℕ) :
    backtrackUpdate W α f h i z c γ₀ (m + 1) =
      let γ := backtrackUpdate W α f h i z c γ₀ m
      let Lk := localSecantLip f i (z i) (adaptProxDgdBlockStep W α f h (fun _ ↦ γ) z i)
      if γ ≤ 1 / (2 * α * Lk + 1 - W i i) then γ else c / (2 * α * Lk + 1 - W i i) := by
  rw [backtrackUpdate]

/-- Finite termination of back-tracking (`arxiv.tex:780-786`) with positive lower bound. -/
theorem exists_backtrack_adaptStepCond {n d : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {α : ℝ} (hα : 0 < α) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ} (hp : AsmProb f h L)
    (i : Fin n) (z : NetState n d) {c γ₀ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hγ₀ : 0 < γ₀) :
    ∃ m : ℕ,
      let γ := backtrackUpdate W α f h i z c γ₀ m
      let xNext := adaptProxDgdBlockStep W α f h (fun _ ↦ γ) z i
      0 < min γ₀ (c / (2 * α * L i + 1 - W i i)) ∧ min γ₀ (c / (2 * α * L i + 1 - W i i)) ≤ γ ∧
      γ ≤ 1 / (2 * α * localSecantLip f i (z i) xNext + 1 - W i i) := by
  let bt := backtrackUpdate W α f h i z c γ₀
  let LkOf : ℝ → ℝ :=
    fun γ ↦ localSecantLip f i (z i) (adaptProxDgdBlockStep W α f h (fun _ ↦ γ) z i)
  have hw_pos : 0 < 1 - W i i := sub_pos.mpr (hW.diag_lt_one hn hG i)
  have hLk_bound : ∀ γ : ℝ, 0 ≤ LkOf γ ∧ LkOf γ ≤ L i := fun γ ↦ by
    refine ⟨localSecantLip_nonneg_bt hp i _ _, ?_⟩
    let v := adaptProxDgdBlockStep W α f h (fun _ ↦ γ) z i
    change localSecantLip f i (z i) v ≤ L i; rw [localSecantLip_def]
    by_cases hv : v - z i = 0
    · simp [hv, (hp.smooth_pos i).le]
    · have hnsq : 0 < ‖v - z i‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
      refine (div_le_iff₀ hnsq).mpr ?_
      calc ⟪gradient (f i) v - gradient (f i) (z i), v - z i⟫_ℝ
          ≤ ‖gradient (f i) v - gradient (f i) (z i)‖ * ‖v - z i‖ := real_inner_le_norm _ _
        _ ≤ (L i * ‖v - z i‖) * ‖v - z i‖ :=
          mul_le_mul_of_nonneg_right (hp.f_smooth i v (z i)) (norm_nonneg _)
        _ = L i * ‖v - z i‖ ^ 2 := by ring
  have hB_pos : 0 < 1 / (2 * α * L i + 1 - W i i) :=
    one_div_pos.mpr (by linarith [mul_pos hα (hp.smooth_pos i)])
  have hlb_pos : 0 < min γ₀ (c / (2 * α * L i + 1 - W i i)) :=
    lt_min hγ₀ (div_pos hc0 (by linarith [mul_pos hα (hp.smooth_pos i)]))
  have hlb : ∀ m : ℕ, min γ₀ (c / (2 * α * L i + 1 - W i i)) ≤ bt m := fun m ↦ by
    induction m with
    | zero => exact min_le_left _ _
    | succ m ih =>
      dsimp [bt] at ih ⊢; rw [backtrackUpdate_succ]; dsimp only; split_ifs
      · exact ih
      · refine (min_le_right _ _).trans (div_le_div_of_nonneg_left hc0.le ?_ ?_)
        · linarith [mul_nonneg hα.le (hLk_bound (bt m)).1]
        · linarith [mul_le_mul_of_nonneg_left (hLk_bound (bt m)).2 (by positivity : 0 ≤ 2 * α)]
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (by simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const γ₀))
    (1 / (2 * α * L i + 1 - W i i)) hB_pos
  have hM_le : c ^ M * γ₀ ≤ 1 / (2 * α * L i + 1 - W i i) := by
    have hd := hM M le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg hc0.le M) hγ₀.le)] at hd; exact hd.le
  by_cases hhit : ∃ m < M, bt m ≤ 1 / (2 * α * LkOf (bt m) + 1 - W i i)
  · obtain ⟨m, _, hm⟩ := hhit; exact ⟨m, hlb_pos, hlb m, hm⟩
  · push Not at hhit
    have hgeom : ∀ m ≤ M, bt m ≤ c ^ m * γ₀ := fun m hm ↦ by
      induction m with
      | zero => simp [bt]
      | succ m ih =>
        have hfail := hhit m hm
        have hrec : bt (m + 1) = c / (2 * α * LkOf (bt m) + 1 - W i i) := by
          dsimp [bt]; rw [backtrackUpdate_succ]; dsimp only
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hfail)
        have h2 : bt (m + 1) < c * bt m := by
          rw [hrec, div_eq_mul_one_div]; exact mul_lt_mul_of_pos_left hfail hc0
        exact h2.le.trans
          ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) hc0.le).trans_eq (by ring))
    exact ⟨M, hlb_pos, hlb M, (hgeom M le_rfl).trans (hM_le.trans (one_div_le_one_div_of_le
      (by linarith [mul_nonneg hα.le (hLk_bound (bt M)).1])
      (by linarith [mul_le_mul_of_nonneg_left (hLk_bound (bt M)).2 (by positivity : 0 ≤ 2 * α)])))⟩

end Backtracking

end Papers.arxiv_2312_06508
