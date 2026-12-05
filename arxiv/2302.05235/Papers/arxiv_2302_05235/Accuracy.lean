module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Biswas, David I. Ketcheson,
   "Multiple-Relaxation Runge Kutta Methods for Conservative Dynamical Systems",
   arXiv:2302.05235, https://arxiv.org/abs/2302.05235, DOI:
   https://doi.org/10.1007/s10915-023-02312-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05235.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Temporal Accuracy of Multiple-Relaxation Runge–Kutta Methods

Formalizes Section 4 (`body.tex:230-264`, Theorem on MRRK temporal accuracy) and the Section 2
(`body.tex:115, 125-128`) order specializations of Biswas and Ketcheson (`arXiv:2302.05235`):
- First-order increment expansion `Δt • d_i(Δt) = Δt • u'(t₀ + Δt) + O(Δt²)` (`Eq:theorem1_1`).
- Tangent expansion of the MRRK update (`Eq:theorem1_2`) and shifted-time Taylor expansion
  (`Eq:theorem1_3`).
- Section 4 Theorem: order `p - 1` at `t₀ + Δt`, order `p` at `t₀ + (1 + Γ) Δt`, plus
  minimum-order profile bound (`p_min`), explicit-stage specialization, and single-invariant RRK
  specialization (`body.tex:115`).
- Sharpness of order `p - 1` at `t₀ + Δt` when `u'(t₀) ≠ 0` and `|Γ(Δt)| ≥ c₀ Δt^{p - 1}`.

## Main declarations

- `hasLocalOrderAt_of_hasOrderProfile_min`, `mrrkDirection_smul_sub_deriv_eq_bigO`,
  `mrrkDirection_smul_sub_deriv_of_hasOrder`.
- `mrrkStepUpdate_sub_tangent_bigO`, `mrrkUpdate_sub_tangent_bigO`,
  `mrrkStepUpdate_hasLocalOrderAt_pred_of_local`, `mrrkUpdate_hasLocalOrderAt_pred_of_local`,
  `mrrkStepUpdate_shiftedTime_bigO_of_local`, `mrrkUpdate_shiftedTime_bigO_of_local`,
  `mrrkStepUpdate_accuracy_of_local`.
- `mrrkUpdate_order_pred_at_step`, `mrrkUpdate_order_at_shiftedTime`, `mrrkUpdate_accuracy`,
  `mrrkUpdate_accuracy_of_le`, `explicit_mrrkUpdate_accuracy`, `rrkUpdate_accuracy`.
- `not_mrrkStepUpdate_hasLocalOrderAt_step_of_lowerBound`,
  `not_mrrkUpdate_hasLocalOrderAt_step_of_lowerBound`.

## Source correspondence

- `body.tex` (`arXiv:2302.05235`):
  - Section 2 (`body.tex:115, 125-128`): `rrkUpdate_accuracy`,
    `hasLocalOrderAt_of_hasOrderProfile_min`.
  - Section 4 (`body.tex:230-264`, , ,
    ): `mrrkDirection_smul_sub_deriv_eq_bigO`,
    `mrrkStepUpdate_sub_tangent_bigO`, `mrrkStepUpdate_accuracy_of_local`,
    `mrrkUpdate_order_pred_at_step`, `mrrkUpdate_order_at_shiftedTime`, `mrrkUpdate_accuracy`,
    `not_mrrkStepUpdate_hasLocalOrderAt_step_of_lowerBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_05235

section Accuracy

open scoped Asymptotics Topology
open Filter Metric Finset
open NumericalAnalysis (EmbeddedButcherSet)
open ButcherTableau (HasLocalOrderAt hasLocalOrderAt_iff HasOrder
  contDiffAt_solution_of_hasDerivAt explicitStagesNonauto explicitStepNonauto
  explicitStepNonauto_apply stageOutNonauto stageOutNonauto_apply
  isStageSolutionNonauto_explicitStagesNonauto IsExplicit)
open NumericalAnalysis.EmbeddedButcherSet (HasOrderProfile mrrkDirection mrrkDirection_apply
  mrrkStepUpdate mrrkStepUpdate_apply mrrkTotalGamma mrrkTotalGamma_apply mrrkTotalTime
  mrrkTotalTime_apply mrrkUpdate mrrkUpdate_apply toButcherTableau_nodes
  toButcherTableau_weights)

private lemma isBigO_pow_le_of_le {a b : ℕ} (hab : a ≤ b) :
    (fun h : ℝ ↦ h ^ b) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ a := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with
    h hh0 hh1
  simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ h from hh0)] using
    pow_le_pow_of_le_one hh0 hh1.le hab

private lemma isBigO_mul_sub_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {t₀ : ℝ} (hu : ContDiffAt ℝ 2 u t₀) :
    (fun Δt : ℝ ↦ u (t₀ + Δt) - u t₀ - Δt • deriv u (t₀ + Δt)) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ 2 := by
  have hu1 : ContDiffAt ℝ 1 (deriv u) t₀ := hu.derivWithin (by norm_num)
  have hu2c : ContinuousAt (deriv (deriv u)) t₀ :=
    (hu1.derivWithin (m := 0) (by norm_num)).continuousAt
  rcases eventually_nhds_iff_ball.mp (hu.eventually (by simp)) with ⟨ρ, hρ, hball⟩
  have hdiff : ∀ x ∈ ball t₀ ρ, HasDerivAt u (deriv u x) x := fun x hx ↦
    ((hball x hx).differentiableAt (by norm_num)).hasDerivAt
  have hder_lip : (fun Δt : ℝ ↦ deriv u (t₀ + Δt) - deriv u t₀) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt := by
    have hfd : HasDerivAt (deriv u) (deriv (deriv u) t₀) t₀ :=
      (hu1.differentiableAt one_ne_zero).hasDerivAt
    have hbo := (hfd.hasFDerivAt.isBigO_sub).comp_tendsto
      (show Tendsto (fun Δt : ℝ ↦ t₀ + Δt) (𝓝[≥] 0) (𝓝 t₀) by
        simpa using ((by fun_prop : Continuous fun Δt : ℝ ↦ t₀ + Δt).tendsto 0).mono_left
          nhdsWithin_le_nhds)
    simpa [Function.comp_def, add_sub_cancel_left] using hbo
  have hu_tay : (fun Δt : ℝ ↦ u (t₀ + Δt) - u t₀ - Δt • deriv u t₀) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ 2 := by
    rcases eventually_nhds_iff_ball.mp (Metric.tendsto_nhds.mp hu2c.tendsto 1 zero_lt_one) with
      ⟨ρ₁, hρ₁, hbd1⟩
    rcases eventually_nhds_iff_ball.mp (hu1.eventually (by simp)) with ⟨ρ₂, hρ₂, hball1⟩
    let δ := min ρ (min ρ₁ ρ₂)
    have hδ : 0 < δ := lt_min hρ (lt_min hρ₁ hρ₂)
    refine Asymptotics.isBigO_iff.mpr ⟨‖deriv (deriv u) t₀‖ + 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with Δt hΔt0 hΔtδ
    have hΔt_nn : 0 ≤ Δt := hΔt0
    have hmem : ∀ s ∈ Set.Icc (0 : ℝ) Δt, t₀ + s ∈ ball t₀ δ := fun s hs ↦ by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hΔtδ
    let H (s : ℝ) := u (t₀ + s) - u t₀ - s • deriv u t₀
    have hHd : ∀ s ∈ Set.Icc (0 : ℝ) Δt,
        HasDerivAt H (deriv u (t₀ + s) - deriv u t₀) s := fun s hs ↦ by
      have hm := hmem s hs
      have h1 : HasDerivAt (fun t ↦ u (t₀ + t)) (deriv u (t₀ + s)) s := by
        have h1' := (hdiff (t₀ + s) (ball_subset_ball (min_le_left _ _) hm)).scomp s
          ((hasDerivAt_id s).const_add t₀)
        rw [one_smul] at h1'; exact h1'
      exact (h1.sub_const _).sub (by simpa using (hasDerivAt_id s).smul_const (deriv u t₀))
    have hHb : ∀ s ∈ Set.Icc (0 : ℝ) Δt,
        ‖deriv H s‖ ≤ (‖deriv (deriv u) t₀‖ + 1) * Δt := fun s hs ↦ by
      rw [(hHd s hs).deriv]
      have hsub := (convex_ball t₀ δ).norm_image_sub_le_of_norm_deriv_le (f := deriv u)
        (C := ‖deriv (deriv u) t₀‖ + 1)
        (fun z hz ↦ ((hball1 z (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
          hz)).differentiableAt one_ne_zero))
        (fun z hz ↦ by
          have hz1 := hbd1 z (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
          rw [dist_eq_norm] at hz1
          linarith [norm_sub_norm_le (deriv (deriv u) z) (deriv (deriv u) t₀)])
        (mem_ball_self hδ) (hmem s hs)
      rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hs.1] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    have hmv := (convex_Icc (0 : ℝ) Δt).norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hHd s hs).differentiableAt) hHb (Set.left_mem_Icc.mpr hΔt_nn)
      (Set.right_mem_Icc.mpr hΔt_nn)
    simpa [H, sub_zero, Real.norm_eq_abs, abs_of_nonneg hΔt_nn, pow_two, mul_assoc] using hmv
  have hmul : (fun Δt : ℝ ↦ Δt • (deriv u (t₀ + Δt) - deriv u t₀)) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ 2 := by
    simpa [pow_two] using (Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt) (𝓝[≥] 0)).smul hder_lip
  refine (hu_tay.sub hmul).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with Δt; rw [smul_sub]; abel

private lemma curve_shiftedTime_taylor_bigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {t₀ : ℝ} {p : ℕ} (hp : 2 ≤ p) (hu : ContDiffAt ℝ 2 u t₀)
    {Γ : ℝ → ℝ} (hΓ : Γ =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) :
    (fun Δt : ℝ ↦ u (t₀ + (1 + Γ Δt) * Δt) -
        (u (t₀ + Δt) + (Γ Δt * Δt) • deriv u (t₀ + Δt))) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ (p + 1) := by
  have hu1 : ContDiffAt ℝ 1 (deriv u) t₀ := hu.derivWithin (by norm_num)
  have hu2c : ContinuousAt (deriv (deriv u)) t₀ :=
    (hu1.derivWithin (m := 0) (by norm_num)).continuousAt
  rcases eventually_nhds_iff_ball.mp (hu.eventually (by simp)) with ⟨ρ₀, hρ₀, hball0⟩
  rcases eventually_nhds_iff_ball.mp (hu1.eventually (by simp)) with ⟨ρ₁, hρ₁, hball1⟩
  rcases eventually_nhds_iff_ball.mp (Metric.tendsto_nhds.mp hu2c.tendsto 1 zero_lt_one) with
    ⟨ρ₂, hρ₂, hbd⟩
  let ρ := min ρ₀ (min ρ₁ ρ₂)
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min hρ₁ hρ₂)
  have hΓΔt : (fun Δt : ℝ ↦ Γ Δt * Δt) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ p := by
    have hm := hΓ.mul (Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt) (𝓝[≥] 0))
    simpa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)] using hm
  have hΓ0 : Tendsto (fun Δt : ℝ ↦ Γ Δt * Δt) (𝓝[≥] 0) (𝓝 0) :=
    hΓΔt.trans_tendsto <| by
      simpa [zero_pow (by omega : p ≠ 0)] using
        ((continuous_pow p).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have ha_mem : ∀ᶠ Δt in 𝓝[≥] 0, t₀ + Δt ∈ ball t₀ (ρ / 2) := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) (half_pos hρ))] with Δt hΔt
    simpa [mem_ball, Real.dist_eq] using hΔt
  have hb_mem : ∀ᶠ Δt in 𝓝[≥] 0, t₀ + (1 + Γ Δt) * Δt ∈ ball t₀ ρ := by
    have hb_lim : Tendsto (fun Δt : ℝ ↦ Δt + Γ Δt * Δt) (𝓝[≥] 0) (𝓝 0) := by
      simpa using (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).add hΓ0
    filter_upwards [hb_lim (ball_mem_nhds (0 : ℝ) hρ)] with Δt hΔt
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left] at *
    simpa [add_mul, one_mul] using hΔt
  let M : ℝ := ‖deriv (deriv u) t₀‖ + 1
  have hquad : (fun Δt : ℝ ↦ u (t₀ + (1 + Γ Δt) * Δt) -
      (u (t₀ + Δt) + (Γ Δt * Δt) • deriv u (t₀ + Δt))) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ (Γ Δt * Δt) ^ 2 := by
    refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
    filter_upwards [ha_mem, hb_mem] with Δt ha hb
    let a : ℝ := t₀ + Δt; let w : ℝ := Γ Δt * Δt
    have hab : a + w = t₀ + (1 + Γ Δt) * Δt := by dsimp [a, w]; ring
    have ha' : a ∈ ball t₀ ρ := ball_subset_ball (half_le_self hρ.le) ha
    have hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, a + s * w ∈ ball t₀ ρ := fun s hs ↦ by
      rw [show a + s * w = (1 - s) * a + s * (a + w) by ring]
      exact (convex_ball t₀ ρ) ha' (hab ▸ hb) (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    let H (s : ℝ) := u (a + s * w) - u a - (s * w) • deriv u a
    have hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (w • (deriv u (a + s * w) - deriv u a)) s :=
      fun s hs ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ a + t * w) w s := by
          simpa using ((hasDerivAt_id s).mul_const w).const_add a
        have hu' := ((hball0 _ (ball_subset_ball (min_le_left _ _) (hm s hs))).differentiableAt
          (by norm_num)).hasDerivAt.scomp s hlin
        have h2 : HasDerivAt (fun t : ℝ ↦ (t * w) • deriv u a) (w • deriv u a) s := by
          simpa using ((hasDerivAt_id s).mul_const w).smul_const (deriv u a)
        simpa [H, Pi.sub_def, Function.comp_def, smul_sub] using (hu'.sub_const (u a)).sub h2
    have hHb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv H s‖ ≤ M * |w| ^ 2 := fun s hs ↦ by
      rw [(hHd s hs).deriv, norm_smul, Real.norm_eq_abs]
      have hsub := (convex_ball t₀ ρ).norm_image_sub_le_of_norm_deriv_le (f := deriv u) (C := M)
        (fun z hz ↦ (hball1 z (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
          hz)).differentiableAt one_ne_zero)
        (fun z hz ↦ by
          have hz1 := hbd z (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
          rw [dist_eq_norm] at hz1
          linarith [norm_sub_norm_le (deriv (deriv u) z) (deriv (deriv u) t₀)])
        ha' (hm s hs)
      rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1] at hsub
      have hM0 : 0 ≤ M := by dsimp [M]; positivity
      have hs1 : M * (s * |w|) ≤ M * |w| := by
        simpa [one_mul] using
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg w)) hM0
      exact (mul_le_mul_of_nonneg_left (hsub.trans hs1) (abs_nonneg w)).trans_eq
        (by rw [pow_two]; ring)
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hHd s hs).differentiableAt) hHb (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
    have hH1 : H 1 - H 0 = u (t₀ + (1 + Γ Δt) * Δt) -
        (u (t₀ + Δt) + (Γ Δt * Δt) • deriv u (t₀ + Δt)) := by
      dsimp [H]
      simp only [one_mul, zero_mul, add_zero, zero_smul, sub_self, sub_zero, hab]
      dsimp [a, w]; abel
    rw [← hH1]
    refine hmv.trans_eq ?_
    rw [sub_zero, norm_one, mul_one, Real.norm_eq_abs, abs_pow, sq_abs]
  have hsq : (fun Δt : ℝ ↦ (Γ Δt * Δt) ^ 2) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (2 * p) := by
    simpa [pow_two, two_mul, pow_add] using hΓΔt.mul hΓΔt
  exact hquad.trans (hsq.trans (isBigO_pow_le_of_le (by omega : p + 1 ≤ 2 * p)))

section OrderOneIncrements

/-- Any embedded tableau with order profile `pVec` achieves local truncation order
`pMin = Finset.univ.inf' Finset.univ_nonempty pVec` on every component `i : Fin ℓ`
(`body.tex:125-128`). -/
theorem hasLocalOrderAt_of_hasOrderProfile_min.{u} {s ℓ : ℕ} [NeZero ℓ]
    {T : EmbeddedButcherSet s ℓ} {pVec : Fin ℓ → ℕ} (hProf : T.HasOrderProfile.{u} pVec)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    {Y : ℝ → Fin s → E} (hf : ∀ i : Fin ℓ, ContDiffAt ℝ (max (pVec i) 1 : ℕ)
      (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, (T.toButcherTableau 0).IsStageSolutionNonauto f t₀ Δt (u t₀) (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) (i : Fin ℓ) :
    HasLocalOrderAt (fun Δt ↦ (T.toButcherTableau i).stageOutNonauto f t₀ Δt (u t₀) (Y Δt))
      u t₀ (Finset.univ.inf' Finset.univ_nonempty pVec) := by
  have hYi : ∀ᶠ Δt in 𝓝[≥] 0,
      (T.toButcherTableau i).IsStageSolutionNonauto f t₀ Δt (u t₀) (Y Δt) := hY
  exact (hProf i (hf i) hu hYi hYt).mono (Finset.inf'_le pVec (Finset.mem_univ i))

/-- First-order search-direction expansion `Δt • d_i(Δt) - Δt • u'(t₀ + Δt) = O(Δt²)` from
local truncation order `≥ 1` (`body.tex:239-245`, ). -/
theorem mrrkDirection_smul_sub_deriv_eq_bigO {s ℓ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : EmbeddedButcherSet s ℓ) {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    {Y : ℝ → Fin s → E} (i : Fin ℓ) (hu : ContDiffAt ℝ 2 u t₀)
    (hloc : HasLocalOrderAt
      (fun Δt ↦ (T.toButcherTableau i).stageOutNonauto f t₀ Δt (u t₀) (Y Δt)) u t₀ 1) :
    (fun Δt : ℝ ↦ Δt • T.mrrkDirection f t₀ Δt (Y Δt) i - Δt • deriv u (t₀ + Δt))
      =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2 := by
  have h1 := (hasLocalOrderAt_iff _ _ _ _).mp hloc
  have h2 := isBigO_mul_sub_deriv hu
  refine (h1.add h2).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with Δt
  rw [stageOutNonauto_apply, mrrkDirection_apply, toButcherTableau_weights,
    toButcherTableau_nodes]
  abel

/-- `HasOrder` version of `mrrkDirection_smul_sub_deriv_eq_bigO` for `1 ≤ p_i`. -/
theorem mrrkDirection_smul_sub_deriv_of_hasOrder.{u} {s ℓ : ℕ} (T : EmbeddedButcherSet s ℓ)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    {Y : ℝ → Fin s → E} {i : Fin ℓ} {p_i : ℕ} (hp_i : 1 ≤ p_i)
    (hord : (T.toButcherTableau i).HasOrder.{u} p_i)
    (hf : ContDiffAt ℝ (max p_i 1 : ℕ) (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, (T.toButcherTableau i).IsStageSolutionNonauto f t₀ Δt (u t₀) (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) :
    (fun Δt : ℝ ↦ Δt • T.mrrkDirection f t₀ Δt (Y Δt) i - Δt • deriv u (t₀ + Δt))
      =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2 := by
  have hu2 : ContDiffAt ℝ 2 u t₀ :=
    (contDiffAt_solution_of_hasDerivAt (max p_i 1) hf hu).of_le
      (by exact_mod_cast (by omega : 2 ≤ max p_i 1 + 1))
  exact mrrkDirection_smul_sub_deriv_eq_bigO T i hu2 ((hord hf hu hY hYt).mono hp_i)

end OrderOneIncrements

section ShiftedTaylor

/-- General tangent expansion
`mrrkStepUpdate (uNext Δt) Δt (d Δt) (γ Δt) - (u(t₀ + Δt) + (Γ Δt * Δt) • u'(t₀ + Δt)) =`
`O(Δt^{p+1})` (`body.tex:250-254`, ). -/
theorem mrrkStepUpdate_sub_tangent_bigO {ℓ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {uNext : ℝ → E} {d : ℝ → Fin ℓ → E} {u : ℝ → E} {t₀ : ℝ} {p : ℕ}
    {γ : ℝ → Fin ℓ → ℝ} (h0 : HasLocalOrderAt uNext u t₀ p)
    (hi : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ Δt • d Δt i - Δt • deriv u (t₀ + Δt)) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2)
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) :
    (fun Δt : ℝ ↦ mrrkStepUpdate (uNext Δt) Δt (d Δt) (γ Δt) -
        (u (t₀ + Δt) + (mrrkTotalGamma (γ Δt) * Δt) • deriv u (t₀ + Δt))) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ (p + 1) := by
  have hsum_err : (fun Δt : ℝ ↦ ∑ i : Fin ℓ,
      γ Δt i • (Δt • d Δt i - Δt • deriv u (t₀ + Δt))) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ (p + 1) := by
    have hpow : (fun Δt : ℝ ↦ Δt ^ (p - 1) • Δt ^ 2) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p + 1) := by
      simpa only [smul_eq_mul, ← pow_add] using
        isBigO_pow_le_of_le (by omega : p + 1 ≤ (p - 1) + 2)
    have hsum := Asymptotics.IsBigO.sum
      fun (i : Fin ℓ) (_ : i ∈ (Finset.univ : Finset (Fin ℓ))) ↦ ((hγ i).smul (hi i)).trans hpow
    exact hsum.congr' (Eventually.of_forall fun Δt ↦ by simp [Finset.sum_apply])
      EventuallyEq.rfl
  refine (((hasLocalOrderAt_iff _ _ _ _).mp h0).add hsum_err).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with Δt
  rw [mrrkStepUpdate_apply, mrrkTotalGamma_apply, Finset.sum_mul, Finset.sum_smul]
  simp only [Finset.smul_sum, smul_sub, smul_smul, Finset.sum_sub_distrib, mul_comm]
  abel

/-- Embedded-RK specialization of `mrrkStepUpdate_sub_tangent_bigO` (`body.tex:250-254`,
). -/
theorem mrrkUpdate_sub_tangent_bigO {s ℓ : ℕ} [NeZero ℓ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : EmbeddedButcherSet s ℓ) {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    {Y : ℝ → Fin s → E} {p : ℕ} {γ : ℝ → Fin ℓ → ℝ}
    (h0 : HasLocalOrderAt
      (fun Δt ↦ (T.toButcherTableau 0).stageOutNonauto f t₀ Δt (u t₀) (Y Δt)) u t₀ p)
    (hi : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ Δt • T.mrrkDirection f t₀ Δt (Y Δt) i - Δt • deriv u (t₀ + Δt))
        =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2)
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) :
    (fun Δt : ℝ ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt) -
        (u (t₀ + Δt) + (mrrkTotalGamma (γ Δt) * Δt) • deriv u (t₀ + Δt))) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ (p + 1) := by
  simpa only [mrrkUpdate_apply] using mrrkStepUpdate_sub_tangent_bigO h0 hi hγ

end ShiftedTaylor

section MainAccuracyTheorem

/-- General local-order version of Part 1 of the Section 4 Theorem (`body.tex:233`): interpreting
`mrrkStepUpdate (uNext Δt) Δt (d Δt) (γ Δt)` at `t₀ + Δt` yields order `p - 1` (`O(Δt^p)`). -/
theorem mrrkStepUpdate_hasLocalOrderAt_pred_of_local {ℓ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {uNext : ℝ → E} {d : ℝ → Fin ℓ → E} {u : ℝ → E} {t₀ : ℝ} {p : ℕ}
    (hp : 2 ≤ p) {γ : ℝ → Fin ℓ → ℝ} (hu : ContDiffAt ℝ 2 u t₀)
    (h0 : HasLocalOrderAt uNext u t₀ p)
    (hi : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ Δt • d Δt i - Δt • deriv u (t₀ + Δt)) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2)
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) :
    HasLocalOrderAt (fun Δt ↦ mrrkStepUpdate (uNext Δt) Δt (d Δt) (γ Δt)) u t₀ (p - 1) := by
  rw [hasLocalOrderAt_iff, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have htan := (mrrkStepUpdate_sub_tangent_bigO h0 hi hγ).trans
    (isBigO_pow_le_of_le (Nat.le_succ p))
  have hΓ : (fun Δt : ℝ ↦ mrrkTotalGamma (γ Δt)) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1) := by
    have hsum := Asymptotics.IsBigO.sum
      fun (i : Fin ℓ) (_ : i ∈ (Finset.univ : Finset (Fin ℓ))) ↦ hγ i
    exact hsum.congr'
      (Eventually.of_forall fun Δt ↦ by simp [mrrkTotalGamma_apply, Finset.sum_apply])
      EventuallyEq.rfl
  have hder_bd : (fun Δt : ℝ ↦ deriv u (t₀ + Δt)) =O[𝓝[≥] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hcont : ContinuousAt (fun Δt : ℝ ↦ deriv u (t₀ + Δt)) 0 := by
      have hu1 : ContDiffAt ℝ 1 (deriv u) t₀ := hu.derivWithin (by norm_num)
      exact hu1.continuousAt.comp_of_eq
        (by fun_prop : ContinuousAt (fun Δt : ℝ ↦ t₀ + Δt) 0) (add_zero t₀)
    refine Asymptotics.isBigO_iff.mpr ⟨‖deriv u t₀‖ + 1, ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp hcont.tendsto 1 zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with Δt hΔt
    rw [add_zero, dist_eq_norm] at hΔt
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    linarith [norm_sub_norm_le (deriv u (t₀ + Δt)) (deriv u t₀)]
  have hshift : (fun Δt : ℝ ↦ (mrrkTotalGamma (γ Δt) * Δt) • deriv u (t₀ + Δt)) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ p := by
    have hm := (hΓ.mul (Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt) (𝓝[≥] 0))).smul hder_bd
    simpa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), mul_one] using hm
  refine (htan.add hshift).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with Δt; abel

/-- Local-order version of Part 1 of the Section 4 Theorem (`body.tex:233`): interpreting
`u^{n+1}_γ` at `t₀ + Δt` yields order `p - 1` (`O(Δt^p)`). -/
theorem mrrkUpdate_hasLocalOrderAt_pred_of_local {s ℓ : ℕ} [NeZero ℓ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : EmbeddedButcherSet s ℓ) {f : ℝ → E → E}
    {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E} {p : ℕ} (hp : 2 ≤ p) {γ : ℝ → Fin ℓ → ℝ}
    (hu : ContDiffAt ℝ 2 u t₀)
    (h0 : HasLocalOrderAt
      (fun Δt ↦ (T.toButcherTableau 0).stageOutNonauto f t₀ Δt (u t₀) (Y Δt)) u t₀ p)
    (hi : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ Δt • T.mrrkDirection f t₀ Δt (Y Δt) i - Δt • deriv u (t₀ + Δt))
        =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2)
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) :
    HasLocalOrderAt (fun Δt ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt)) u t₀ (p - 1) := by
  simpa only [mrrkUpdate_apply] using
    mrrkStepUpdate_hasLocalOrderAt_pred_of_local hp hu h0 hi hγ

/-- General local-order version of Part 2 of the Section 4 Theorem (`body.tex:234`): interpreting
`mrrkStepUpdate (uNext Δt) Δt (d Δt) (γ Δt)` at `t₀ + (1 + Γ) Δt` yields order `p`
(`O(Δt^{p+1})`). -/
theorem mrrkStepUpdate_shiftedTime_bigO_of_local {ℓ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {uNext : ℝ → E} {d : ℝ → Fin ℓ → E} {u : ℝ → E} {t₀ : ℝ} {p : ℕ}
    (hp : 2 ≤ p) {γ : ℝ → Fin ℓ → ℝ} (hu : ContDiffAt ℝ 2 u t₀)
    (h0 : HasLocalOrderAt uNext u t₀ p)
    (hi : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ Δt • d Δt i - Δt • deriv u (t₀ + Δt)) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2)
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) :
    (fun Δt : ℝ ↦ mrrkStepUpdate (uNext Δt) Δt (d Δt) (γ Δt) -
        u (mrrkTotalTime t₀ Δt (mrrkTotalGamma (γ Δt)))) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ (p + 1) := by
  have hΓ : (fun Δt : ℝ ↦ mrrkTotalGamma (γ Δt)) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1) := by
    have hsum := Asymptotics.IsBigO.sum
      fun (i : Fin ℓ) (_ : i ∈ (Finset.univ : Finset (Fin ℓ))) ↦ hγ i
    exact hsum.congr'
      (Eventually.of_forall fun Δt ↦ by simp [mrrkTotalGamma_apply, Finset.sum_apply])
      EventuallyEq.rfl
  have h1 := mrrkStepUpdate_sub_tangent_bigO h0 hi hγ
  have h2 := curve_shiftedTime_taylor_bigO hp hu hΓ
  refine (h1.sub h2).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with Δt; rw [mrrkTotalTime_apply]; abel

/-- Local-order version of Part 2 of the Section 4 Theorem (`body.tex:234`): interpreting
`u^{n+1}_γ` at `t₀ + (1 + Γ) Δt` yields order `p` (`O(Δt^{p+1})`). -/
theorem mrrkUpdate_shiftedTime_bigO_of_local {s ℓ : ℕ} [NeZero ℓ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : EmbeddedButcherSet s ℓ) {f : ℝ → E → E}
    {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E} {p : ℕ} (hp : 2 ≤ p) {γ : ℝ → Fin ℓ → ℝ}
    (hu : ContDiffAt ℝ 2 u t₀)
    (h0 : HasLocalOrderAt
      (fun Δt ↦ (T.toButcherTableau 0).stageOutNonauto f t₀ Δt (u t₀) (Y Δt)) u t₀ p)
    (hi : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ Δt • T.mrrkDirection f t₀ Δt (Y Δt) i - Δt • deriv u (t₀ + Δt))
        =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2)
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) :
    (fun Δt : ℝ ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt) -
        u (mrrkTotalTime t₀ Δt (mrrkTotalGamma (γ Δt)))) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ (p + 1) := by
  simpa only [mrrkUpdate_apply] using
    mrrkStepUpdate_shiftedTime_bigO_of_local hp hu h0 hi hγ

/-- Combined local-order accuracy theorem for general MRRK step updates `mrrkStepUpdate`
(`body.tex:230-236`): simultaneous order `p - 1` at `t₀ + Δt` and order `p` at
`t₀ + (1 + Γ) Δt`. -/
theorem mrrkStepUpdate_accuracy_of_local {ℓ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {uNext : ℝ → E} {d : ℝ → Fin ℓ → E} {u : ℝ → E} {t₀ : ℝ} {p : ℕ}
    (hp : 2 ≤ p) {γ : ℝ → Fin ℓ → ℝ} (hu : ContDiffAt ℝ 2 u t₀)
    (h0 : HasLocalOrderAt uNext u t₀ p)
    (hi : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ Δt • d Δt i - Δt • deriv u (t₀ + Δt)) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2)
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) :
    HasLocalOrderAt (fun Δt ↦ mrrkStepUpdate (uNext Δt) Δt (d Δt) (γ Δt)) u t₀ (p - 1) ∧
      (fun Δt : ℝ ↦ mrrkStepUpdate (uNext Δt) Δt (d Δt) (γ Δt) -
        u (mrrkTotalTime t₀ Δt (mrrkTotalGamma (γ Δt)))) =O[𝓝[≥] 0]
        fun Δt : ℝ ↦ Δt ^ (p + 1) :=
  ⟨mrrkStepUpdate_hasLocalOrderAt_pred_of_local hp hu h0 hi hγ,
    mrrkStepUpdate_shiftedTime_bigO_of_local hp hu h0 hi hγ⟩

/-- Section 4 Theorem Part 1 (`body.tex:230-233`): interpreting `u^{n+1}_γ` at `t₀ + Δt` gives
local order `p - 1`. -/
theorem mrrkUpdate_order_pred_at_step.{u} {s ℓ : ℕ} [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    {Y : ℝ → Fin s → E} {pVec : Fin ℓ → ℕ} (hProf : T.HasOrderProfile.{u} pVec)
    (hp0 : 2 ≤ pVec 0) (hpi : ∀ i : Fin ℓ, 1 ≤ pVec i)
    (hf : ∀ i : Fin ℓ, ContDiffAt ℝ (max (pVec i) 1 : ℕ) (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, (T.toButcherTableau 0).IsStageSolutionNonauto f t₀ Δt (u t₀) (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) {γ : ℝ → Fin ℓ → ℝ}
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (pVec 0 - 1)) :
    HasLocalOrderAt (fun Δt ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt)) u t₀ (pVec 0 - 1) := by
  have hu2 : ContDiffAt ℝ 2 u t₀ :=
    (contDiffAt_solution_of_hasDerivAt (max (pVec 0) 1) (hf 0) hu).of_le
      (by exact_mod_cast (by omega : 2 ≤ max (pVec 0) 1 + 1))
  exact mrrkUpdate_hasLocalOrderAt_pred_of_local T hp0 hu2 (hProf 0 (hf 0) hu hY hYt)
    (fun i ↦ mrrkDirection_smul_sub_deriv_of_hasOrder.{u} T (hpi i) (hProf i) (hf i) hu hY hYt)
    hγ

/-- Section 4 Theorem Part 2 (`body.tex:230-234`): interpreting `u^{n+1}_γ` at `t₀ + (1 + Γ) Δt`
gives local order `p`. -/
theorem mrrkUpdate_order_at_shiftedTime.{u} {s ℓ : ℕ} [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    {Y : ℝ → Fin s → E} {pVec : Fin ℓ → ℕ} (hProf : T.HasOrderProfile.{u} pVec)
    (hp0 : 2 ≤ pVec 0) (hpi : ∀ i : Fin ℓ, 1 ≤ pVec i)
    (hf : ∀ i : Fin ℓ, ContDiffAt ℝ (max (pVec i) 1 : ℕ) (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, (T.toButcherTableau 0).IsStageSolutionNonauto f t₀ Δt (u t₀) (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) {γ : ℝ → Fin ℓ → ℝ}
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (pVec 0 - 1)) :
    (fun Δt : ℝ ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt) -
        u (mrrkTotalTime t₀ Δt (mrrkTotalGamma (γ Δt)))) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ (pVec 0 + 1) := by
  have hu2 : ContDiffAt ℝ 2 u t₀ :=
    (contDiffAt_solution_of_hasDerivAt (max (pVec 0) 1) (hf 0) hu).of_le
      (by exact_mod_cast (by omega : 2 ≤ max (pVec 0) 1 + 1))
  exact mrrkUpdate_shiftedTime_bigO_of_local T hp0 hu2 (hProf 0 (hf 0) hu hY hYt)
    (fun i ↦ mrrkDirection_smul_sub_deriv_of_hasOrder.{u} T (hpi i) (hProf i) (hf i) hu hY hYt)
    hγ

/-- Full Section 4 Theorem (`body.tex:230-236`): simultaneous order `p - 1` at `t₀ + Δt` and
order `p` at `t₀ + (1 + Γ) Δt`. -/
theorem mrrkUpdate_accuracy.{u} {s ℓ : ℕ} [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    {Y : ℝ → Fin s → E} {pVec : Fin ℓ → ℕ} (hProf : T.HasOrderProfile.{u} pVec)
    (hp0 : 2 ≤ pVec 0) (hpi : ∀ i : Fin ℓ, 1 ≤ pVec i)
    (hf : ∀ i : Fin ℓ, ContDiffAt ℝ (max (pVec i) 1 : ℕ) (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, (T.toButcherTableau 0).IsStageSolutionNonauto f t₀ Δt (u t₀) (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) {γ : ℝ → Fin ℓ → ℝ}
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (pVec 0 - 1)) :
    HasLocalOrderAt (fun Δt ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt)) u t₀ (pVec 0 - 1) ∧
      (fun Δt : ℝ ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt) -
        u (mrrkTotalTime t₀ Δt (mrrkTotalGamma (γ Δt)))) =O[𝓝[≥] 0]
        fun Δt : ℝ ↦ Δt ^ (pVec 0 + 1) :=
  ⟨mrrkUpdate_order_pred_at_step.{u} T hProf hp0 hpi hf hu hY hYt hγ,
    mrrkUpdate_order_at_shiftedTime.{u} T hProf hp0 hpi hf hu hY hYt hγ⟩

/-- Convenience specialization of `mrrkUpdate_accuracy` when every embedded order satisfies
`pVec i ≤ pVec 0`, needing only `ContDiffAt ℝ (pVec 0) (Function.uncurry f) (t₀, u t₀)`. -/
theorem mrrkUpdate_accuracy_of_le.{u} {s ℓ : ℕ} [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    {Y : ℝ → Fin s → E} {pVec : Fin ℓ → ℕ} (hProf : T.HasOrderProfile.{u} pVec)
    (hp0 : 2 ≤ pVec 0) (hpi : ∀ i : Fin ℓ, 1 ≤ pVec i) (hple : ∀ i : Fin ℓ, pVec i ≤ pVec 0)
    (hf : ContDiffAt ℝ (pVec 0 : ℕ) (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, (T.toButcherTableau 0).IsStageSolutionNonauto f t₀ Δt (u t₀) (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) {γ : ℝ → Fin ℓ → ℝ}
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (pVec 0 - 1)) :
    HasLocalOrderAt (fun Δt ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt)) u t₀ (pVec 0 - 1) ∧
      (fun Δt : ℝ ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt) -
        u (mrrkTotalTime t₀ Δt (mrrkTotalGamma (γ Δt)))) =O[𝓝[≥] 0]
        fun Δt : ℝ ↦ Δt ^ (pVec 0 + 1) :=
  mrrkUpdate_accuracy.{u} T hProf hp0 hpi
    (fun i ↦ hf.of_le (by exact_mod_cast (by have := hple i; omega : max (pVec i) 1 ≤ pVec 0)))
    hu hY hYt hγ

/-- Explicit-RK specialization of `mrrkUpdate_accuracy` using recursive `explicitStagesNonauto`. -/
theorem explicit_mrrkUpdate_accuracy.{u} {s ℓ : ℕ} [NeZero ℓ] {T : EmbeddedButcherSet s ℓ}
    (hExp : T.IsExplicit) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E}
    {u : ℝ → E} {t₀ : ℝ} {pVec : Fin ℓ → ℕ} (hProf : T.HasOrderProfile.{u} pVec)
    (hp0 : 2 ≤ pVec 0) (hpi : ∀ i : Fin ℓ, 1 ≤ pVec i)
    (hf : ∀ i : Fin ℓ, ContDiffAt ℝ (max (pVec i) 1 : ℕ) (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) {γ : ℝ → Fin ℓ → ℝ}
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (pVec 0 - 1)) :
    let Y := fun Δt ↦ (T.toButcherTableau 0).explicitStagesNonauto f t₀ Δt (u t₀)
    HasLocalOrderAt (fun Δt ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt)) u t₀ (pVec 0 - 1) ∧
      (fun Δt : ℝ ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt) -
        u (mrrkTotalTime t₀ Δt (mrrkTotalGamma (γ Δt)))) =O[𝓝[≥] 0]
        fun Δt : ℝ ↦ Δt ^ (pVec 0 + 1) :=
  mrrkUpdate_accuracy.{u} T hProf hp0 hpi hf hu
    (Eventually.of_forall fun Δt ↦
      (T.toButcherTableau 0).isStageSolutionNonauto_explicitStagesNonauto (hExp.toButcherTableau 0)
        f t₀ Δt (u t₀))
    (((hExp.toButcherTableau 0).tendsto_explicitStagesNonauto (hf 0).continuousAt).mono_left
      nhdsWithin_le_nhds)
    hγ

/-- Single-invariant RRK accuracy specialization (`body.tex:115`): when
`γ_RRK(Δt) - 1 = O(Δt^{p-1})`, `rrkUpdate` has order `p - 1` at `t₀ + Δt` and order `p` at
`t₀ + γ_RRK(Δt) * Δt`. -/
theorem rrkUpdate_accuracy.{u} {s : ℕ} (T : ButcherTableau s) {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    {Y : ℝ → Fin s → E} {p : ℕ} (hp : 2 ≤ p) (hord : T.HasOrder.{u} p)
    (hf : ContDiffAt ℝ p (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ Δt (u t₀) (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) {γ_RRK : ℝ → ℝ}
    (hγ : (fun Δt : ℝ ↦ γ_RRK Δt - 1) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) :
    HasLocalOrderAt (fun Δt ↦ rrkUpdate T f t₀ Δt (u t₀) (Y Δt) (γ_RRK Δt)) u t₀ (p - 1) ∧
      (fun Δt : ℝ ↦ rrkUpdate T f t₀ Δt (u t₀) (Y Δt) (γ_RRK Δt) -
        u (rrkTime t₀ Δt (γ_RRK Δt))) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p + 1) := by
  let TE : EmbeddedButcherSet s 1 := ⟨T.matrix, fun _ ↦ T.weights, T.nodes⟩
  have hTE : TE.toButcherTableau 0 = T := by ext <;> rfl
  have hProf : TE.HasOrderProfile.{u} (fun _ ↦ p) := fun i ↦ by
    rw [Fin.eq_zero i, hTE]; exact hord
  let γ₁ : ℝ → Fin 1 → ℝ := fun Δt _ ↦ γ_RRK Δt - 1
  have hacc := mrrkUpdate_accuracy.{u} TE hProf hp (fun _ ↦ by omega)
    (fun _ ↦ by simpa [max_eq_left (by omega : 1 ≤ p)] using hf) hu
    (by simpa [hTE] using hY) hYt (fun _ ↦ hγ)
  have huPt : ∀ Δt, TE.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ₁ Δt) =
      rrkUpdate T f t₀ Δt (u t₀) (Y Δt) (γ_RRK Δt) := fun Δt ↦ by
    rw [mrrkUpdate_finOne_eq_rrkUpdate, hTE]; simp [γ₁]
  have htPt : ∀ Δt, mrrkTotalTime t₀ Δt (mrrkTotalGamma (γ₁ Δt)) =
      rrkTime t₀ Δt (γ_RRK Δt) := fun Δt ↦ by
    rw [mrrkTotalTime_finOne_eq_rrkTime]; simp [γ₁]
  dsimp only [γ₁] at huPt htPt
  simpa only [huPt, htPt] using hacc

/-- General sharpness of Part 1 (`body.tex:233`): if `u'(t₀) ≠ 0` and `|Γ(Δt)| ≥ c₀ Δt^{p - 1}`
(`c₀ > 0`) eventually as `Δt → 0⁺`, then `mrrkStepUpdate (uNext Δt) Δt (d Δt) (γ Δt)` fails
local order `p` at `t₀ + Δt`. -/
theorem not_mrrkStepUpdate_hasLocalOrderAt_step_of_lowerBound {ℓ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {uNext : ℝ → E} {d : ℝ → Fin ℓ → E} {u : ℝ → E}
    {t₀ : ℝ} {p : ℕ} (hp : 2 ≤ p) {γ : ℝ → Fin ℓ → ℝ} (hu : ContDiffAt ℝ 2 u t₀)
    (h0 : HasLocalOrderAt uNext u t₀ p)
    (hi : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ Δt • d Δt i - Δt • deriv u (t₀ + Δt)) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2)
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1))
    (hder0 : deriv u t₀ ≠ 0) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlb : ∀ᶠ Δt in 𝓝[≥] 0, c₀ * Δt ^ (p - 1) ≤ |mrrkTotalGamma (γ Δt)|) :
    ¬ HasLocalOrderAt (fun Δt ↦ mrrkStepUpdate (uNext Δt) Δt (d Δt) (γ Δt)) u t₀ p := by
  intro hp_ord
  have htan := mrrkStepUpdate_sub_tangent_bigO h0 hi hγ
  have hmain : (fun Δt : ℝ ↦ (mrrkTotalGamma (γ Δt) * Δt) • deriv u (t₀ + Δt)) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ (p + 1) := by
    refine (((hasLocalOrderAt_iff _ _ _ _).mp hp_ord).sub htan).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with Δt; abel
  have hlittle : (fun Δt : ℝ ↦ (mrrkTotalGamma (γ Δt) * Δt) • deriv u (t₀ + Δt)) =o[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ p := by
    refine hmain.trans_isLittleO ?_
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (zero_lt_one' ℝ) hc))] with Δt hΔt0 hΔtc
    have hΔt_nn : 0 ≤ Δt := hΔt0
    rw [norm_pow, norm_pow, Real.norm_eq_abs, abs_of_nonneg hΔt_nn, pow_succ]
    calc Δt ^ p * Δt ≤ Δt ^ p * c :=
          mul_le_mul_of_nonneg_left (lt_min_iff.mp hΔtc).2.le (pow_nonneg hΔt_nn p)
      _ = c * Δt ^ p := mul_comm _ _
  have hu1 : ContDiffAt ℝ 1 (deriv u) t₀ := hu.derivWithin (by norm_num)
  have hcont : ContinuousAt (fun Δt : ℝ ↦ deriv u (t₀ + Δt)) 0 :=
    hu1.continuousAt.comp_of_eq (by fun_prop : ContinuousAt (fun Δt : ℝ ↦ t₀ + Δt) 0)
      (add_zero t₀)
  have hdu_lb : ∀ᶠ Δt in 𝓝[≥] 0, ‖deriv u t₀‖ / 2 ≤ ‖deriv u (t₀ + Δt)‖ := by
    have hnd : 0 < ‖deriv u t₀‖ / 2 := half_pos (norm_pos_iff.mpr hder0)
    filter_upwards [(Metric.tendsto_nhds.mp hcont.tendsto (‖deriv u t₀‖ / 2) hnd).filter_mono
      nhdsWithin_le_nhds] with Δt hΔt
    simp only [add_zero, dist_eq_norm] at hΔt
    rw [norm_sub_rev] at hΔt
    linarith [norm_sub_norm_le (deriv u t₀) (deriv u (t₀ + Δt))]
  have hε : 0 < c₀ * (‖deriv u t₀‖ / 2) := mul_pos hc₀ (half_pos (norm_pos_iff.mpr hder0))
  have ho := Asymptotics.isLittleO_iff.mp hlittle (half_pos hε)
  have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≥] 0 := nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
  rcases ((nhdsWithin_Ioi_neBot (a := (0 : ℝ)) (b := (0 : ℝ)) le_rfl).nonempty_of_mem <|
    Filter.inter_mem self_mem_nhdsWithin
      (hmono (Filter.inter_mem hlb (Filter.inter_mem hdu_lb ho)))) with
    ⟨Δt, hΔt_pos, hlbΔt, hduΔt, hoΔt⟩
  have hΔt_pos' : (0 : ℝ) < Δt := hΔt_pos
  have hpow_pos : (0 : ℝ) < Δt ^ p := pow_pos hΔt_pos' p
  have hpow_eq : Δt ^ (p - 1) * Δt = Δt ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hnorm_lhs : ‖(mrrkTotalGamma (γ Δt) * Δt) • deriv u (t₀ + Δt)‖ =
      |mrrkTotalGamma (γ Δt)| * Δt * ‖deriv u (t₀ + Δt)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hΔt_pos', mul_assoc]
  have hnorm_pow : ‖Δt ^ p‖ = Δt ^ p := by
    rw [Real.norm_eq_abs, abs_of_pos hpow_pos]
  simp only [Set.mem_ofPred_eq] at hlbΔt hduΔt hoΔt
  rw [hnorm_lhs, hnorm_pow] at hoΔt
  have hlow : (c₀ * (‖deriv u t₀‖ / 2)) * Δt ^ p ≤
      |mrrkTotalGamma (γ Δt)| * Δt * ‖deriv u (t₀ + Δt)‖ := by
    have h1 : (c₀ * Δt ^ (p - 1)) * Δt * (‖deriv u t₀‖ / 2) ≤
        |mrrkTotalGamma (γ Δt)| * Δt * ‖deriv u (t₀ + Δt)‖ := by gcongr
    calc (c₀ * (‖deriv u t₀‖ / 2)) * Δt ^ p
        = c₀ * (Δt ^ (p - 1) * Δt) * (‖deriv u t₀‖ / 2) := by rw [hpow_eq]; ring
      _ = (c₀ * Δt ^ (p - 1)) * Δt * (‖deriv u t₀‖ / 2) := by ring
      _ ≤ |mrrkTotalGamma (γ Δt)| * Δt * ‖deriv u (t₀ + Δt)‖ := h1
  nlinarith

/-- Sharpness of Part 1 (`body.tex:233`): if `u'(t₀) ≠ 0` and `|Γ(Δt)| ≥ c₀ Δt^{p - 1}` (`c₀ > 0`)
eventually as `Δt → 0⁺`, then `u^{n+1}_γ` fails local order `p` at `t₀ + Δt`. -/
theorem not_mrrkUpdate_hasLocalOrderAt_step_of_lowerBound {s ℓ : ℕ} [NeZero ℓ]
    (T : EmbeddedButcherSet s ℓ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E} {p : ℕ} (hp : 2 ≤ p)
    {γ : ℝ → Fin ℓ → ℝ} (hu : ContDiffAt ℝ 2 u t₀)
    (h0 : HasLocalOrderAt
      (fun Δt ↦ (T.toButcherTableau 0).stageOutNonauto f t₀ Δt (u t₀) (Y Δt)) u t₀ p)
    (hi : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ Δt • T.mrrkDirection f t₀ Δt (Y Δt) i - Δt • deriv u (t₀ + Δt))
        =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2)
    (hγ : ∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1))
    (hder0 : deriv u t₀ ≠ 0) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlb : ∀ᶠ Δt in 𝓝[≥] 0, c₀ * Δt ^ (p - 1) ≤ |mrrkTotalGamma (γ Δt)|) :
    ¬ HasLocalOrderAt (fun Δt ↦ T.mrrkUpdate f t₀ Δt (u t₀) (Y Δt) (γ Δt)) u t₀ p := by
  simpa only [mrrkUpdate_apply] using
    not_mrrkStepUpdate_hasLocalOrderAt_step_of_lowerBound hp hu h0 hi hγ hder0 hc₀ hlb

end MainAccuracyTheorem

end Accuracy

end Papers.arxiv_2302_05235
