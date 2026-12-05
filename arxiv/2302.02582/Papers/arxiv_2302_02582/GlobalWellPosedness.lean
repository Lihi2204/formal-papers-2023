module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import PaperLib.Analysis.PDE.IntervalNeumann.AsymptoticConvergence
public import PaperLib.Analysis.PDE.IntervalNeumann.Comparison
public import PaperLib.Analysis.PDE.IntervalNeumann.CoupledExistence
public import PaperLib.Analysis.PDE.IntervalNeumann.Positivity
public import Papers.arxiv_2302_02582.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Classical Well-Posedness, Positivity, Extinction, and Asymptotic Bounds (§3.1)

This module formalizes §3.1 (Theorem 3 / `\label{prop3}`, `main.tex` lines 343–439) of
`arXiv:2302.02582v1` for the one-dimensional Neumann reaction–diffusion prey–predator system with
reproductive Allee effect and Beddington–DeAngelis functional response:
1. Invariant-rectangle reaction barriers, nonnegativity, a priori box bounds, uniqueness, and
   global `C^{2,1}` classical existence.
2. Theorem 3(a): componentwise strong positivity dichotomy on `[0, L] × (0, ∞)`, joint positivity,
   and the constant semi-trivial counterexample `(axialRoot₁ σ η, 0)`.
3. Theorem 3(b): uniform extinction `(u, v) → (0, 0)` when `sSup (u₀ '' Icc 0 L) < axialRoot₂ σ η`.
4. Theorem 3(c): predator decay `v ≤ M₂ exp(-(1 - γ) t)` and uniform convergence to a scalar Allee
   Neumann steady state `u_A` for `0 < γ < 1`.
5. Theorem 3(d): asymptotic prey upper bound, differentiation of `γ ∫_0^L u + ∫_0^L v` under the
   integral sign, `IsCoboundedUnder` / `IsBoundedUnder` guards, and total-population `limsup`
   bounds.

## Main declarations

* Reaction barriers: `reactionF₁_upper_barrier_nonpos`, `reactionF₂_upper_barrier_nonpos`.
* Well-posedness & box invariance: `classicalSolution_nonneg_of_init_nonneg`,
  `classicalSolution_mem_invariant_rectangle`, `global_classical_solution_unique`,
  `global_classical_solution_exists`.
* Theorem 3(a): `prey_positivity_dichotomy`, `predator_positivity_dichotomy`,
  `joint_positivity_of_both_nontrivial`, `semiTrivial_axialRoot₁_positivity_counterexample`.
* Theorem 3(b): `subAllee_uniform_extinction`.
* Theorem 3(c): `predator_exp_decay_of_gamma_lt_one`,
  `tendsto_scalarAlleeSteadyState_of_gamma_lt_one`.
* Theorem 3(d): `prey_asymptotic_upper_bound`, `total_populations_hasDerivAt`,
  `total_populations_limsup_bounds`.
-/

public section
open Filter MeasureTheory Metric Real Set Topology
noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### 1. Private Algebraic, Regularity, and Comparison Helpers -/

private lemma denom_pos {α β u v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < α + u + β * v := by nlinarith

private lemma allee_roots_and_cubic {σ η : ℝ} (hη : 0 < η) (hσ : 4 * η < σ) :
    0 < σ ∧ 0 < axialRoot₂ σ η ∧ axialRoot₂ σ η < 1 / 2 ∧ 1 / 2 < axialRoot₁ σ η ∧
      axialRoot₁ σ η < 1 ∧ ∀ u : ℝ, σ * u ^ 2 * (1 - u) - η * u =
        -σ * u * (u - axialRoot₁ σ η) * (u - axialRoot₂ σ η) := by
  have hσ_pos : 0 < σ := by linarith
  have hdisc : 0 < σ ^ 2 - 4 * σ * η := by nlinarith
  set s := Real.sqrt (σ ^ 2 - 4 * σ * η) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hsq : s ^ 2 = σ ^ 2 - 4 * σ * η := Real.sq_sqrt hdisc.le
  have hs_lt : s < σ :=
    (Real.sqrt_lt_sqrt hdisc.le (by nlinarith)).trans_eq (Real.sqrt_sq hσ_pos.le)
  have h2σ : 0 < 2 * σ := by linarith
  refine ⟨hσ_pos, by rw [axialRoot₂_def, ← hs_def]; exact div_pos (by linarith) h2σ,
    by rw [axialRoot₂_def, ← hs_def, div_lt_div_iff₀ h2σ two_pos]; linarith,
    by rw [axialRoot₁_def, ← hs_def, div_lt_div_iff₀ two_pos h2σ]; linarith,
    by rw [axialRoot₁_def, ← hs_def, div_lt_one h2σ]; linarith, fun u ↦ ?_⟩
  rw [axialRoot₁_def, axialRoot₂_def, ← hs_def]
  have hp : -σ * u * (u - (σ + s) / (2 * σ)) * (u - (σ - s) / (2 * σ)) =
      σ * u ^ 2 * (1 - u) - u * ((σ ^ 2 - s ^ 2) / (4 * σ)) := by field_simp [hσ_pos.ne']; ring
  rw [hp, hsq]; field_simp [hσ_pos.ne']; ring

private lemma allee_cubic_lip_on_Icc {σ η M : ℝ} (hσ : 0 ≤ σ) {y₁ y₂ : ℝ}
    (hy₂ : 0 ≤ y₂) (hlt : y₂ < y₁) (hy₁ : y₁ ≤ M) :
    (σ * y₁ ^ 2 * (1 - y₁) - η * y₁) - (σ * y₂ ^ 2 * (1 - y₂) - η * y₂) ≤
      (2 * σ * M + |η|) * (y₁ - y₂) := by
  have hy₁_nn : 0 ≤ y₁ := hy₂.trans hlt.le
  rw [show (σ * y₁ ^ 2 * (1 - y₁) - η * y₁) - (σ * y₂ ^ 2 * (1 - y₂) - η * y₂) =
    (σ * (y₁ + y₂) - σ * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) - η) * (y₁ - y₂) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [show σ * (y₁ + y₂) ≤ 2 * σ * M by nlinarith,
    show 0 ≤ σ * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) by positivity, neg_le_abs η]) (sub_pos.mpr hlt).le

private lemma single_neumann_bc {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ → ℝ}
    (hw_c2 : ∀ t > 0, ContDiffOn ℝ 2 (fun y ↦ w y t) (Icc 0 L))
    (hw_bc : ∀ t > 0, derivWithin (fun y ↦ w y t) (Icc 0 L) 0 = 0 ∧
      derivWithin (fun y ↦ w y t) (Icc 0 L) L = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun y ↦ w y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ w y t) 0 (Iic L) L := by
  have hd := (hw_c2 t ht).differentiableOn two_ne_zero
  have h0 := (hd 0 (left_mem_Icc.mpr hL.le)).hasDerivWithinAt; rw [(hw_bc t ht).1] at h0
  have hL' := (hd L (right_mem_Icc.mpr hL.le)).hasDerivWithinAt; rw [(hw_bc t ht).2] at hL'
  exact ⟨(PDE.hasDerivWithinAt_Ici_iff_Icc hL).mpr h0,
    (PDE.hasDerivWithinAt_Iic_iff_Icc hL).mpr hL'⟩

private lemma neumann_bc_of_classical {σ η α β γ d L : ℝ} (hL : 0 < L) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧ HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L ∧
      HasDerivWithinAt (fun y ↦ v y t) 0 (Ici 0) 0 ∧ HasDerivWithinAt (fun y ↦ v y t) 0 (Iic L) L :=
  ⟨(single_neumann_bc hL hsol.u_space_c2 hsol.u_neumann ht).1,
   (single_neumann_bc hL hsol.u_space_c2 hsol.u_neumann ht).2,
   (single_neumann_bc hL hsol.v_space_c2 hsol.v_neumann ht).1,
   (single_neumann_bc hL hsol.v_space_c2 hsol.v_neumann ht).2⟩

private lemma component_nonneg {L D T K_lip : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (hD : 0 ≤ D)
    {w : ℝ → ℝ → ℝ} (hw_c : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc 0 L ×ˢ Ici 0))
    (hw_c2 : ∀ s > 0, ContDiffOn ℝ 2 (fun y ↦ w y s) (Icc 0 L))
    (hw_dt : ∀ s > 0, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (w x) s)
    (hw_bc : ∀ s > 0, derivWithin (fun y ↦ w y s) (Icc 0 L) 0 = 0 ∧
      derivWithin (fun y ↦ w y s) (Icc 0 L) L = 0) (hinit : ∀ x ∈ Icc 0 L, 0 ≤ w x 0)
    (hpde : ∀ x ∈ Ioo 0 L, ∀ s ∈ Ioc 0 T, w x s < 0 →
      K_lip * w x s ≤ deriv (w x) s - D * deriv (deriv (fun y ↦ w y s)) x) :
    ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 T, 0 ≤ w x s :=
  PDE.interval_parabolic_neumann_min_principle_nonneg (v := w) (α := fun _ _ ↦ D)
    (a := 0) (b := L) (t₀ := 0) (T := T) (D₀ := D) (L := K_lip) hL hT hD
    (hw_c.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self)) hinit
    (fun s hs _ hy ↦ (PDE.differentiableAt_and_deriv_of_contDiffOn_two_Icc (hw_c2 s hs.1) hy).1)
    (fun y hy s hs _ ↦ hw_dt s hs.1 y hy)
    (fun _ hy s hs _ ↦ (PDE.differentiableAt_and_deriv_of_contDiffOn_two_Icc (hw_c2 s hs.1) hy).2)
    (fun _ _ _ _ _ ↦ hD) (fun _ _ _ _ _ ↦ le_rfl) hpde
    (fun _ hs _ ↦ ⟨0, (single_neumann_bc hL hw_c2 hw_bc hs.1).1, le_rfl⟩)
    (fun _ hs _ ↦ ⟨0, (single_neumann_bc hL hw_c2 hw_bc hs.1).2, le_rfl⟩)

private lemma component_le_exp_barrier {L D t₀ T K_lip a C μ : ℝ} (hL : 0 < L) (ht₀ : 0 ≤ t₀)
    (ht₀T : t₀ ≤ T) (hD : 0 ≤ D) {w : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hw_c : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc 0 L ×ˢ Ici 0))
    (hw_c2 : ∀ s > 0, ContDiffOn ℝ 2 (fun y ↦ w y s) (Icc 0 L))
    (hw_dt : ∀ s > 0, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (w x) s)
    (hw_bc : ∀ s > 0, derivWithin (fun y ↦ w y s) (Icc 0 L) 0 = 0 ∧
      derivWithin (fun y ↦ w y s) (Icc 0 L) L = 0) (hinit : ∀ x ∈ Icc 0 L, w x t₀ ≤ a + C)
    (hw_pde : ∀ x ∈ Ioo 0 L, ∀ s ∈ Ioc t₀ T, a + C * Real.exp (-μ * (s - t₀)) < w x s →
      deriv (w x) s - D * deriv (deriv (fun y ↦ w y s)) x ≤ g (w x s))
    (hB_ode : ∀ s ∈ Ioc t₀ T,
      g (a + C * Real.exp (-μ * (s - t₀))) ≤ -μ * (C * Real.exp (-μ * (s - t₀))))
    (hg_lip : ∀ x ∈ Ioo 0 L, ∀ s ∈ Ioc t₀ T, a + C * Real.exp (-μ * (s - t₀)) < w x s →
      g (w x s) - g (a + C * Real.exp (-μ * (s - t₀))) ≤
        K_lip * (w x s - (a + C * Real.exp (-μ * (s - t₀))))) :
    ∀ x ∈ Icc 0 L, ∀ s ∈ Icc t₀ T, w x s ≤ a + C * Real.exp (-μ * (s - t₀)) := by
  let B : ℝ → ℝ := fun s ↦ a + C * Real.exp (-μ * (s - t₀))
  have hB_dt : ∀ s, HasDerivAt B (-μ * (C * Real.exp (-μ * (s - t₀)))) s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ -μ * (r - t₀)) (-μ) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (-μ)
    exact ((h1.exp.const_mul C).congr_deriv (by ring)).const_add a
  exact PDE.interval_parabolic_neumann_comparison_le (a := 0) (b := L) (t₀ := t₀) (T := T)
    (D₀ := D) (L := K_lip) (u := w) (v := fun _ s ↦ B s) (α := fun _ _ ↦ D) (g := fun _ _ y ↦ g y)
    hL ht₀T hD (hw_c.mono (Set.prod_mono Subset.rfl fun _ hs ↦ le_trans ht₀ hs.1))
    (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_snd.sub continuous_const)))) |>.continuousOn)
    (fun x hx ↦ by dsimp [B]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]; exact hinit x hx)
    (fun s hs _ hy ↦ (PDE.differentiableAt_and_deriv_of_contDiffOn_two_Icc
      (hw_c2 s (lt_of_le_of_lt ht₀ hs.1)) hy).1) (fun _ _ _ _ ↦ differentiableAt_const _)
    (fun y hy s hs _ ↦ hw_dt s (lt_of_le_of_lt ht₀ hs.1) y hy)
    (fun _ _ s _ _ ↦ (hB_dt s).differentiableAt)
    (fun _ hy s hs _ ↦ (PDE.differentiableAt_and_deriv_of_contDiffOn_two_Icc
      (hw_c2 s (lt_of_le_of_lt ht₀ hs.1)) hy).2)
    (fun _ _ s _ _ ↦ by
      rw [show deriv (fun _ : ℝ ↦ B s) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ deriv_const _ _]
      exact differentiableAt_const 0)
    (fun _ _ _ _ _ ↦ hD) (fun _ _ _ _ _ ↦ le_rfl) hw_pde
    (fun _ _ s hs _ ↦ by
      rw [(hB_dt s).deriv, show deriv (fun _ : ℝ ↦ B s) = fun _ ↦ (0 : ℝ)
        from funext fun _ ↦ deriv_const _ _, deriv_const, mul_zero, sub_zero]; exact hB_ode s hs)
    hg_lip
    (fun s hs _ ↦ ⟨0, 0, (single_neumann_bc hL hw_c2 hw_bc (lt_of_le_of_lt ht₀ hs.1)).1,
      hasDerivWithinAt_const 0 (Ici 0) _, le_rfl⟩)
    (fun s hs _ ↦ ⟨0, 0, (single_neumann_bc hL hw_c2 hw_bc (lt_of_le_of_lt ht₀ hs.1)).2,
      hasDerivWithinAt_const L (Iic L) _, le_rfl⟩)

private lemma le_sSup_image_Icc {L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) : f x ≤ sSup (f '' Icc 0 L) :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf).bddAbove (mem_image_of_mem f hx)

private lemma init_slices_cont {σ η α β γ d L : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v) :
    ContinuousOn (fun x ↦ u x 0) (Icc 0 L) ∧ ContinuousOn (fun x ↦ v x 0) (Icc 0 L) :=
  ⟨hsol.u_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, le_rfl⟩,
   hsol.v_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, le_rfl⟩⟩

private lemma reaction_domain_c1 (σ η α β γ : ℝ) {M₁ M₂ : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let U : Set (ℝ × ℝ) := {p | 0 < α + p.1 + β * p.2}
    IsOpen U ∧ (0 ≤ M₁ → 0 ≤ M₂ → Icc 0 M₁ ×ˢ Icc 0 M₂ ⊆ U) ∧
      ContDiffOn ℝ 1 (Function.uncurry (reactionF₁ σ η α β)) U ∧
      ContDiffOn ℝ 1 (Function.uncurry (reactionF₂ α β γ)) U := by
  let U : Set (ℝ × ℝ) := {p | 0 < α + p.1 + β * p.2}
  have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ α + p.1 + β * p.2) U :=
    (contDiffOn_const.add contDiffOn_fst).add (contDiffOn_const.mul contDiffOn_snd)
  have hne : ∀ p ∈ U, α + p.1 + β * p.2 ≠ 0 := fun _ hp ↦ ne_of_gt hp
  refine ⟨isOpen_lt continuous_const
      ((continuous_const.add continuous_fst).add (continuous_const.mul continuous_snd)),
    fun _ _ p hp ↦ denom_pos hα hβ hp.1.1 hp.2.1, ?_, ?_⟩
  · rw [reactionF₁_def]
    exact (((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul
      (contDiffOn_const.sub contDiffOn_fst)).sub (contDiffOn_const.mul contDiffOn_fst)).sub
      ((contDiffOn_fst.mul contDiffOn_snd).div hden hne)
  · rw [reactionF₂_def]
    exact (((contDiffOn_const.mul contDiffOn_fst).mul contDiffOn_snd).div hden hne).sub
      contDiffOn_snd

/-! ### 2. Invariant-Rectangle Reaction Barrier Inequalities -/

/-- Upper prey barrier inequality (`main.tex`, line 394): whenever `axialRoot₁ σ η ≤ M₁` and
`0 ≤ v`, `reactionF₁ σ η α β M₁ v ≤ 0`. -/
theorem reactionF₁_upper_barrier_nonpos {σ η α β M₁ v : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hσ : 4 * η < σ)
    (hM₁ : axialRoot₁ σ η ≤ M₁) (hv : 0 ≤ v) :
    reactionF₁ σ η α β M₁ v ≤ 0 := by
  obtain ⟨hσ_pos, _, hu2_half, hu1_half, _, hcub⟩ := allee_roots_and_cubic hη hσ
  have hM₁_pos : 0 < M₁ := by linarith
  have hcub_np : σ * M₁ ^ 2 * (1 - M₁) - η * M₁ ≤ 0 := by
    rw [hcub M₁]
    have h1 : 0 ≤ M₁ - axialRoot₁ σ η := sub_nonneg.mpr hM₁
    have h2 : 0 < M₁ - axialRoot₂ σ η := by linarith
    linarith [show 0 ≤ σ * M₁ * (M₁ - axialRoot₁ σ η) * (M₁ - axialRoot₂ σ η) by positivity]
  rw [reactionF₁_apply]
  linarith [div_nonneg (mul_nonneg hM₁_pos.le hv) (denom_pos hα hβ hM₁_pos.le hv).le]

/-- Upper predator barrier inequality (`main.tex`, line 394): whenever `0 ≤ M₁`,
`γ * M₁ / β ≤ M₂`, and `u ∈ Icc 0 M₁`, `reactionF₂ α β γ u M₂ ≤ 0`. -/
theorem reactionF₂_upper_barrier_nonpos {α β γ M₁ M₂ u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hM₁ : 0 ≤ M₁)
    (hM₂ : γ * M₁ / β ≤ M₂) (hu : u ∈ Icc 0 M₁) :
    reactionF₂ α β γ u M₂ ≤ 0 := by
  have hM₂_nn : 0 ≤ M₂ := le_trans (by positivity) hM₂
  have hβM₂ : γ * M₁ ≤ β * M₂ := by linarith [(div_le_iff₀ hβ).mp hM₂]
  have hdiv : γ * u / (α + u + β * M₂) ≤ 1 :=
    (div_le_one (denom_pos hα hβ hu.1 hM₂_nn)).mpr (by nlinarith [hu.1, hu.2])
  rw [reactionF₂_apply]
  linarith [mul_le_mul_of_nonneg_right hdiv hM₂_nn,
    show γ * u * M₂ / (α + u + β * M₂) = γ * u / (α + u + β * M₂) * M₂ by ring]

/-! ### 3. Global Classical Well-Posedness, A Priori Bounds, and Uniqueness -/

/-- Every classical solution of `IsClassicalNeumannPDESolution` with nonnegative initial data on
`[0, L]` remains nonnegative for all `t ≥ 0` and `x ∈ [0, L]`. -/
theorem classicalSolution_nonneg_of_init_nonneg {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hσ : 0 ≤ σ) (hη : 0 ≤ η) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0) :
    ∀ t ≥ 0, ∀ x ∈ Icc 0 L, 0 ≤ u x t ∧ 0 ≤ v x t := by
  by_contra hnot; push Not at hnot
  obtain ⟨Tstar, hTstar, xstar, hxstar, hfail⟩ := hnot
  have hmin_neg : min (u xstar Tstar) (v xstar Tstar) < 0 :=
    (lt_or_ge (u xstar Tstar) 0).elim min_lt_of_left_lt fun hu ↦ min_lt_of_right_lt (hfail hu)
  let δ : ℝ := min (α / 3) (min (α / (3 * β)) (-min (u xstar Tstar) (v xstar Tstar) / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hδ_α : δ ≤ α / 3 := min_le_left _ _
  have hδ_β : β * δ ≤ α / 3 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 3 * β)).mp
      (show δ ≤ α / (3 * β) from (min_le_right _ _).trans (min_le_left _ _))]
  have hδ_star : min (u xstar Tstar) (v xstar Tstar) ≤ -δ := by
    linarith [show δ ≤ -min (u xstar Tstar) (v xstar Tstar) / 2 from
      (min_le_right _ _).trans (min_le_right _ _)]
  let Q : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc 0 Tstar
  let φ : ℝ × ℝ → ℝ := fun p ↦ min (u p.1 p.2) (v p.1 p.2)
  have hφ_c : ContinuousOn φ Q := (continuous_min.comp_continuousOn
    (hsol.u_cont.prodMk hsol.v_cont)).mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self)
  obtain ⟨⟨x₁, t₀⟩, ⟨⟨hx₁, ht₀⟩, hφ₀⟩, hmin₀⟩ := ((isCompact_Icc.prod isCompact_Icc)
    |>.of_isClosed_subset (hφ_c.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      isClosed_Iic) inter_subset_left).exists_isMinOn
    ⟨(xstar, Tstar), ⟨hxstar, hTstar, le_rfl⟩, hδ_star⟩ continuous_snd.continuousOn
  have hφ₀_le : min (u x₁ t₀) (v x₁ t₀) ≤ -δ := hφ₀.out
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ by
    rw [← h0] at hφ₀_le; linarith [le_min (hinit x₁ hx₁).1 (hinit x₁ hx₁).2]
  have hden_ge : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 t₀, α / 3 ≤ α + u x t + β * v x t := fun x hx t ht ↦ by
    have hm : -δ ≤ φ (x, t) := by
      have hIco : ∀ s ∈ Ico 0 t₀, -δ ≤ φ (x, s) := fun s hs ↦ le_of_not_gt fun hlt ↦
        hs.2.not_ge (hmin₀ ⟨⟨hx, hs.1, hs.2.le.trans ht₀.2⟩, hlt.le⟩).out
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · exact hIco t ⟨ht.1, hlt⟩
      · have : (𝓝[Ico 0 t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩)
        exact ge_of_tendsto (((hφ_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ (hs : _ ∈ Icc 0 t) ↦ ⟨hx, hs.1, hs.2.trans ht₀.2⟩) t ⟨ht₀_pos.le, le_rfl⟩).mono
          Ico_subset_Icc_self) (eventually_nhdsWithin_of_forall hIco)
    linarith [hm.trans (min_le_left _ _), show -(β * δ) ≤ β * v x t by
      nlinarith [hm.trans (min_le_right _ _)]]
  obtain ⟨U_max, hU_max⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := t₀)))
    |>.exists_bound_of_continuousOn
      (hsol.u_cont.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
  let B_u : ℝ := max U_max 0
  have hv_nn : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 t₀, 0 ≤ v x t :=
    component_nonneg hL ht₀.1 hd.le (K_lip := 3 * γ * B_u / α) hsol.v_cont hsol.v_space_c2
      hsol.v_time_diff hsol.v_neumann (fun x hx ↦ (hinit x hx).2) fun x hx t ht hv_neg ↦ by
        have hvpde := hsol.v_pde t ht.1 x hx; rw [reactionF₂_apply] at hvpde
        have hden := hden_ge x ⟨hx.1.le, hx.2.le⟩ t ⟨ht.1.le, ht.2⟩
        have hb : |u x t| ≤ U_max := by
          simpa [Real.norm_eq_abs] using hU_max (x, t) ⟨⟨hx.1.le, hx.2.le⟩, ⟨ht.1.le, ht.2⟩⟩
        have hub : u x t ≤ B_u := (le_abs_self _).trans (hb.trans (le_max_left _ _))
        have hBu_nn : 0 ≤ B_u := le_max_right _ _
        have h1 : γ * u x t / (α + u x t + β * v x t) ≤ γ * B_u / (α / 3) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          rcases le_or_gt 0 (u x t) with hu0 | hu0
          · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hub hγ.le)
              (by positivity)).trans (mul_le_mul_of_nonneg_left hden (by positivity))
          · linarith [mul_nonpos_of_nonpos_of_nonneg (by nlinarith : γ * u x t ≤ 0)
              (by positivity : 0 ≤ α / 3),
              mul_nonneg (by positivity : 0 ≤ γ * B_u) (by linarith : 0 ≤ α + u x t + β * v x t)]
        have hq : γ * u x t / (α + u x t + β * v x t) - 1 ≤ 3 * γ * B_u / α := by
          linarith [show γ * B_u / (α / 3) = 3 * γ * B_u / α by ring]
        linarith [mul_le_mul_of_nonpos_right hq hv_neg.le,
          show (γ * u x t / (α + u x t + β * v x t) - 1) * v x t =
            γ * u x t * v x t / (α + u x t + β * v x t) - v x t by ring]
  have hu_nn : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 t₀, 0 ≤ u x t :=
    component_nonneg hL ht₀.1 zero_le_one (K_lip := 0) hsol.u_cont hsol.u_space_c2 hsol.u_time_diff
      hsol.u_neumann (fun x hx ↦ (hinit x hx).1) fun x hx t ht hu_neg ↦ by
        have hupde := hsol.u_pde t ht.1 x hx; rw [reactionF₁_apply] at hupde
        have hden := hden_ge x ⟨hx.1.le, hx.2.le⟩ t ⟨ht.1.le, ht.2⟩
        have ht3 : 0 ≤ -(u x t * v x t / (α + u x t + β * v x t)) := by
          rw [neg_div', neg_mul_eq_neg_mul]
          exact div_nonneg (mul_nonneg (by linarith) (hv_nn x ⟨hx.1.le, hx.2.le⟩ t ⟨ht.1.le, ht.2⟩))
            (by linarith)
        linarith [mul_nonneg (mul_nonneg hσ (sq_nonneg (u x t))) (by linarith : 0 ≤ 1 - u x t),
          neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hη hu_neg.le)]
  linarith [le_min (hu_nn x₁ hx₁ t₀ ⟨ht₀.1, le_rfl⟩) (hv_nn x₁ hx₁ t₀ ⟨ht₀.1, le_rfl⟩)]

/-- **Invariant rectangle bound** (`main.tex`, lines 377 & 390–399): every classical solution
`(u, v)` with nonnegative initial data `(u₀, v₀)` on `[0, L]` remains in `[0, M₁] × [0, M₂]` for
all `t ≥ 0` and `x ∈ [0, L]`. -/
theorem classicalSolution_mem_invariant_rectangle {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0) :
    let u₀ : ℝ → ℝ := fun x ↦ u x 0
    let v₀ : ℝ → ℝ := fun x ↦ v x 0
    let M₁ : ℝ := max (sSup (u₀ '' Icc 0 L)) (axialRoot₁ σ η)
    let M₂ : ℝ := max (sSup (v₀ '' Icc 0 L))
      (max (γ * M₁ / β) (axialRoot₁ σ η * (1 + γ / β + σ / 4 - η)))
    ∀ t ≥ 0, ∀ x ∈ Icc 0 L, u x t ∈ Icc 0 M₁ ∧ v x t ∈ Icc 0 M₂ := by
  intro u₀ v₀ M₁ M₂ t ht x hx
  obtain ⟨hσ_pos, _, _, hu1_half, _, _⟩ := allee_roots_and_cubic hη hσ
  have hnn := classicalSolution_nonneg_of_init_nonneg hL hd hα hβ hγ hσ_pos.le hη.le hsol hinit
  obtain ⟨hu₀_c, hv₀_c⟩ := init_slices_cont hsol
  have hu_le : ∀ y ∈ Icc 0 L, ∀ s ∈ Icc 0 t, u y s ≤ M₁ := fun y hy s hs ↦ by
    simpa using component_le_exp_barrier hL le_rfl ht zero_le_one (K_lip := 0) (a := M₁) (C := 0)
      (μ := 0) (g := fun _ ↦ 0) hsol.u_cont hsol.u_space_c2 hsol.u_time_diff hsol.u_neumann
      (fun z hz ↦ by rw [add_zero]; exact (le_sSup_image_Icc hu₀_c hz).trans (le_max_left _ _))
      (fun z hz r hr hgt ↦ by
        rw [zero_mul, add_zero] at hgt
        linarith [hsol.u_pde r hr.1 z hz, reactionF₁_upper_barrier_nonpos hα hβ hη hσ
          ((le_max_right _ _).trans hgt.le) (hnn r hr.1.le z ⟨hz.1.le, hz.2.le⟩).2])
      (fun _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp) y hy s hs
  have hM₁_nn : 0 ≤ M₁ := le_trans (by linarith) (le_max_right _ _)
  have hv_le : ∀ y ∈ Icc 0 L, ∀ s ∈ Icc 0 t, v y s ≤ M₂ := fun y hy s hs ↦ by
    simpa using component_le_exp_barrier hL le_rfl ht hd.le (K_lip := 0) (a := M₂) (C := 0)
      (μ := 0) (g := fun _ ↦ 0) hsol.v_cont hsol.v_space_c2 hsol.v_time_diff hsol.v_neumann
      (fun z hz ↦ by rw [add_zero]; exact (le_sSup_image_Icc hv₀_c hz).trans (le_max_left _ _))
      (fun z hz r hr hgt ↦ by
        rw [zero_mul, add_zero] at hgt
        linarith [hsol.v_pde r hr.1 z hz, reactionF₂_upper_barrier_nonpos hα hβ hγ hM₁_nn
          (((le_max_left _ _).trans (le_max_right _ _)).trans hgt.le)
          ⟨(hnn r hr.1.le z ⟨hz.1.le, hz.2.le⟩).1, hu_le z ⟨hz.1.le, hz.2.le⟩ r ⟨hr.1.le, hr.2⟩⟩])
      (fun _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp) y hy s hs
  exact ⟨⟨(hnn t ht x hx).1, hu_le x hx t ⟨ht, le_rfl⟩⟩,
    ⟨(hnn t ht x hx).2, hv_le x hx t ⟨ht, le_rfl⟩⟩⟩

/-- **Uniqueness of global classical solutions** (`main.tex`, line 390): any two classical
solutions of `IsClassicalNeumannPDESolution` sharing the same nonnegative initial data on `[0, L]`
coincide everywhere on `[0, L] × [0, ∞)`. -/
theorem global_classical_solution_unique {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsClassicalNeumannPDESolution σ η α β γ d L u₁ v₁)
    (hsol₂ : IsClassicalNeumannPDESolution σ η α β γ d L u₂ v₂)
    (hinit_nn : ∀ x ∈ Icc 0 L, 0 ≤ u₁ x 0 ∧ 0 ≤ v₁ x 0)
    (hinit_eq : ∀ x ∈ Icc 0 L, u₁ x 0 = u₂ x 0 ∧ v₁ x 0 = v₂ x 0) :
    ∀ t ≥ 0, ∀ x ∈ Icc 0 L, u₁ x t = u₂ x t ∧ v₁ x t = v₂ x t := by
  have hbox₁ := classicalSolution_mem_invariant_rectangle hL hd hα hβ hγ hη hσ hsol₁ hinit_nn
  have hbox₂ := classicalSolution_mem_invariant_rectangle hL hd hα hβ hγ hη hσ hsol₂ fun x hx ↦ by
    rw [← (hinit_eq x hx).1, ← (hinit_eq x hx).2]; exact hinit_nn x hx
  dsimp only at hbox₁ hbox₂
  rw [Set.image_congr fun x hx ↦ (hinit_eq x hx).1.symm,
    Set.image_congr fun x hx ↦ (hinit_eq x hx).2.symm] at hbox₂
  let M₁ : ℝ := max (sSup ((fun x ↦ u₁ x 0) '' Icc 0 L)) (axialRoot₁ σ η)
  let M₂ : ℝ := max (sSup ((fun x ↦ v₁ x 0) '' Icc 0 L))
    (max (γ * M₁ / β) (axialRoot₁ σ η * (1 + γ / β + σ / 4 - η)))
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hM₁_nn : 0 ≤ M₁ := (hbox₁ 0 le_rfl 0 h0_mem).1.1.trans (hbox₁ 0 le_rfl 0 h0_mem).1.2
  have hM₂_nn : 0 ≤ M₂ := (hbox₁ 0 le_rfl 0 h0_mem).2.1.trans (hbox₁ 0 le_rfl 0 h0_mem).2.2
  obtain ⟨hU, hsub, hF₁_c1, hF₂_c1⟩ := reaction_domain_c1 σ η α β γ (M₁ := M₁) (M₂ := M₂) hα hβ
  let hpde_pack {u v : ℝ → ℝ → ℝ} (hs : IsClassicalNeumannPDESolution σ η α β γ d L u v)
      (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Ioo 0 L) :=
    And.intro (PDE.differentiableAt_and_deriv_of_contDiffOn_two_Icc (hs.u_space_c2 t ht) hx).1
    (And.intro (PDE.differentiableAt_and_deriv_of_contDiffOn_two_Icc (hs.u_space_c2 t ht) hx).2
    (And.intro (hs.u_time_diff t ht x hx)
    (And.intro (show deriv (u x) t - 1 * deriv (deriv (fun y ↦ u y t)) x =
      reactionF₁ σ η α β (u x t) (v x t) by linarith [hs.u_pde t ht x hx])
    (And.intro (PDE.differentiableAt_and_deriv_of_contDiffOn_two_Icc (hs.v_space_c2 t ht) hx).1
    (And.intro (PDE.differentiableAt_and_deriv_of_contDiffOn_two_Icc (hs.v_space_c2 t ht) hx).2
    (And.intro (hs.v_time_diff t ht x hx)
      (show deriv (v x) t - d * deriv (deriv (fun y ↦ v y t)) x =
        reactionF₂ α β γ (u x t) (v x t) by linarith [hs.v_pde t ht x hx])))))))
  intro t ht x hx
  exact PDE.coupled_neumann_reaction_diffusion_unique hL zero_le_one hd.le hM₁_nn hM₂_nn ht
    hU (hsub hM₁_nn hM₂_nn) hF₁_c1 hF₂_c1
    (hsol₁.u_cont.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
    (hsol₁.v_cont.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
    (hsol₂.u_cont.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
    (hsol₂.v_cont.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
    (fun s hs y hy ↦ hbox₁ s hs.1 y hy) (fun s hs y hy ↦ hbox₂ s hs.1 y hy) hinit_eq
    (fun s hs y hy ↦ hpde_pack hsol₁ s hs.1 y hy) (fun s hs y hy ↦ hpde_pack hsol₂ s hs.1 y hy)
    (fun s hs ↦ neumann_bc_of_classical hL hsol₁ hs.1)
    (fun s hs ↦ neumann_bc_of_classical hL hsol₂ hs.1) t ⟨ht, le_rfl⟩ x hx

private lemma exists_smooth_canonical_solution {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u₀ v₀ : ℝ → ℝ}
    (hu₀_c : ContinuousOn u₀ (Icc 0 L)) (hv₀_c : ContinuousOn v₀ (Icc 0 L))
    (hu₀_nn : ∀ x ∈ Icc 0 L, 0 ≤ u₀ x ∧ 0 ≤ v₀ x) :
    let M₁ : ℝ := max (sSup (u₀ '' Icc 0 L)) (axialRoot₁ σ η)
    let M₂ : ℝ := max (sSup (v₀ '' Icc 0 L))
      (max (γ * M₁ / β) (axialRoot₁ σ η * (1 + γ / β + σ / 4 - η)))
    ∃ u v : ℝ → ℝ → ℝ, IsClassicalNeumannPDESolution σ η α β γ d L u v ∧
      (∀ x ∈ Icc 0 L, u x 0 = u₀ x ∧ v x 0 = v₀ x) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 L, u x t ∈ Icc 0 M₁ ∧ v x t ∈ Icc 0 M₂) ∧
      (∀ t > 0, ContDiff ℝ 2 (fun y ↦ u y t) ∧ ContDiff ℝ 2 (fun y ↦ v y t)) ∧
      (∀ t > 0, ∀ x ∈ Icc 0 L,
        HasDerivAt (u x) (deriv (deriv (fun y ↦ u y t)) x + reactionF₁ σ η α β (u x t) (v x t)) t ∧
        HasDerivAt (v x) (d * deriv (deriv (fun y ↦ v y t)) x +
          reactionF₂ α β γ (u x t) (v x t)) t) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Icc 0 L ×ˢ Ioi 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2) (Icc 0 L ×ˢ Ioi 0) ∧
      (∃ B > 0, ∀ t ≥ 1, ∀ x ∈ Icc 0 L, |deriv (deriv (fun y ↦ u y t)) x| ≤ B) ∧
      ((∃ y₀ ∈ Icc 0 L, 0 < u₀ y₀) → ∀ t > 0, ∀ x ∈ Icc 0 L, 0 < u x t) ∧
      ((∃ y₀ ∈ Icc 0 L, 0 < v₀ y₀) → ∀ t > 0, ∀ x ∈ Icc 0 L, 0 < v x t) := by
  intro M₁ M₂
  obtain ⟨_, _, _, hu1_half, _, _⟩ := allee_roots_and_cubic hη hσ
  have hM₁_nn : 0 ≤ M₁ := le_trans (by linarith) (le_max_right _ _)
  have hM₂_nn : 0 ≤ M₂ := le_trans (by positivity : 0 ≤ γ * M₁ / β)
    ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨hU, hsub, hF₁_c1, hF₂_c1⟩ := reaction_domain_c1 σ η α β γ (M₁ := M₁) (M₂ := M₂) hα hβ
  obtain ⟨u, v, hu_c, hv_c, hinit, hbox, hc2, hpde, hbc, hdt_u, hdt_v, ⟨B, hB_pos, hB_bd, _⟩,
      hpos_u, hpos_v⟩ :=
    PDE.coupled_neumann_reaction_diffusion_existence hL one_pos hd hM₁_nn hM₂_nn hU
      (hsub hM₁_nn hM₂_nn) hF₁_c1 hF₂_c1 (fun _ _ ↦ by simp [reactionF₁_apply])
      (fun _ hv ↦ reactionF₁_upper_barrier_nonpos hα hβ hη hσ (le_max_right _ _) hv.1)
      (fun _ _ ↦ by simp [reactionF₂_apply])
      (fun u hu ↦ reactionF₂_upper_barrier_nonpos hα hβ hγ hM₁_nn
        ((le_max_left _ _).trans (le_max_right _ _)) hu) hu₀_c hv₀_c
      (fun x hx ↦ ⟨⟨(hu₀_nn x hx).1, (le_sSup_image_Icc hu₀_c hx).trans (le_max_left _ _)⟩,
        ⟨(hu₀_nn x hx).2, (le_sSup_image_Icc hv₀_c hx).trans (le_max_left _ _)⟩⟩)
  let hpde' (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Icc 0 L) :=
    And.intro (show HasDerivAt (u x)
      (deriv (deriv (fun y ↦ u y t)) x + reactionF₁ σ η α β (u x t) (v x t)) t by
      simpa [one_mul] using (hpde t ht x hx).1) (hpde t ht x hx).2
  exact ⟨u, v, {
      u_cont := hu_c, v_cont := hv_c,
      u_time_diff := fun t ht x hx ↦ (hpde' t ht x ⟨hx.1.le, hx.2.le⟩).1.differentiableAt,
      v_time_diff := fun t ht x hx ↦ (hpde' t ht x ⟨hx.1.le, hx.2.le⟩).2.differentiableAt,
      u_space_c2 := fun t ht ↦ (hc2 t ht).1.contDiffOn,
      v_space_c2 := fun t ht ↦ (hc2 t ht).2.contDiffOn,
      u_pde := fun t ht x hx ↦ (hpde' t ht x ⟨hx.1.le, hx.2.le⟩).1.deriv,
      v_pde := fun t ht x hx ↦ (hpde' t ht x ⟨hx.1.le, hx.2.le⟩).2.deriv,
      u_neumann := fun t ht ↦
        PDE.derivWithin_Icc_eq_zero_of_hasDerivWithinAt hL (hbc t ht).1 (hbc t ht).2.1,
      v_neumann := fun t ht ↦
        PDE.derivWithin_Icc_eq_zero_of_hasDerivWithinAt hL (hbc t ht).2.2.1 (hbc t ht).2.2.2 },
    hinit, hbox, hc2, hpde', hdt_u, hdt_v,
    ⟨B, hB_pos, fun t ht x hx ↦ (hB_bd t ht x hx).2.2.1⟩, hpos_u, hpos_v⟩

/-- **Global classical `C^{2,1}` existence, invariant rectangle, and uniqueness** (`main.tex`,
§3.1, lines 364–400): for any continuous nonnegative initial data `u₀, v₀` on `[0, L]`, there
exists a unique global classical solution `(u, v)` of `IsClassicalNeumannPDESolution` remaining in
`[0, M₁] × [0, M₂]`. -/
theorem global_classical_solution_exists {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u₀ v₀ : ℝ → ℝ}
    (hu₀_c : ContinuousOn u₀ (Icc 0 L)) (hv₀_c : ContinuousOn v₀ (Icc 0 L))
    (hu₀_nn : ∀ x ∈ Icc 0 L, 0 ≤ u₀ x ∧ 0 ≤ v₀ x) :
    let M₁ : ℝ := max (sSup (u₀ '' Icc 0 L)) (axialRoot₁ σ η)
    let M₂ : ℝ := max (sSup (v₀ '' Icc 0 L))
      (max (γ * M₁ / β) (axialRoot₁ σ η * (1 + γ / β + σ / 4 - η)))
    ∃ u v : ℝ → ℝ → ℝ, IsClassicalNeumannPDESolution σ η α β γ d L u v ∧
      (∀ x ∈ Icc 0 L, u x 0 = u₀ x ∧ v x 0 = v₀ x) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 L, u x t ∈ Icc 0 M₁ ∧ v x t ∈ Icc 0 M₂) ∧
      (∀ u' v' : ℝ → ℝ → ℝ, IsClassicalNeumannPDESolution σ η α β γ d L u' v' →
        (∀ x ∈ Icc 0 L, u' x 0 = u₀ x ∧ v' x 0 = v₀ x) →
        ∀ t ≥ 0, ∀ x ∈ Icc 0 L, u' x t = u x t ∧ v' x t = v x t) := by
  intro M₁ M₂
  obtain ⟨u, v, hsol, hinit, hbox, _, _, _, _, _, _, _⟩ :=
    exists_smooth_canonical_solution hL hd hα hβ hγ hη hσ hu₀_c hv₀_c hu₀_nn
  exact ⟨u, v, hsol, hinit, hbox, fun u' v' hsol' hinit' t ht x hx ↦
    global_classical_solution_unique hL hd hα hβ hγ hη hσ hsol' hsol
      (fun y hy ↦ by rw [(hinit' y hy).1, (hinit' y hy).2]; exact hu₀_nn y hy)
      (fun y hy ↦ ⟨(hinit' y hy).1.trans (hinit y hy).1.symm,
        (hinit' y hy).2.trans (hinit y hy).2.symm⟩) t ht x hx⟩

/-! ### 4. Theorem 3(a): Strong Positivity Dichotomies and Semi-Trivial Counterexample -/

private lemma component_zero_of_init_zero {L D K : ℝ} (hL : 0 < L) (hD : 0 ≤ D) {w : ℝ → ℝ → ℝ}
    (hw_c : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc 0 L ×ˢ Ici 0))
    (hw_c2 : ∀ s > 0, ContDiffOn ℝ 2 (fun y ↦ w y s) (Icc 0 L))
    (hw_dt : ∀ s > 0, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (w x) s)
    (hw_bc : ∀ s > 0, derivWithin (fun y ↦ w y s) (Icc 0 L) 0 = 0 ∧
      derivWithin (fun y ↦ w y s) (Icc 0 L) L = 0)
    (hw0 : ∀ x ∈ Icc 0 L, w x 0 = 0) (hw_nn : ∀ t ≥ 0, ∀ x ∈ Icc 0 L, 0 ≤ w x t)
    (hpde : ∀ y ∈ Ioo 0 L, ∀ s > 0, 0 < w y s →
      deriv (w y) s - D * deriv (deriv (fun z ↦ w z s)) y ≤ K * w y s) :
    ∀ t ≥ 0, ∀ x ∈ Icc 0 L, w x t = 0 := fun t ht x hx ↦
  le_antisymm (by
    simpa using component_le_exp_barrier hL le_rfl ht hD (K_lip := K) (a := 0) (C := 0) (μ := 0)
      (g := fun z ↦ K * z) hw_c hw_c2 hw_dt hw_bc (fun y hy ↦ by rw [add_zero, hw0 y hy])
      (fun y hy s hs hw_pos ↦ hpde y hy s hs.1 (by simpa using hw_pos))
      (fun _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp) x hx t ⟨ht, le_rfl⟩) (hw_nn t ht x hx)

/-- **Theorem 3(a), prey positivity dichotomy** (`main.tex`, line 349): for any classical solution
`(u, v)` with nonnegative initial data on `[0, L]`, either `u(·, 0) ≡ 0` and `u ≡ 0` on
`[0, L] × [0, ∞)`, or `0 < u(x, t)` everywhere on `[0, L] × (0, ∞)`. -/
theorem prey_positivity_dichotomy {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0) :
    ((∀ x ∈ Icc 0 L, u x 0 = 0) ∧ ∀ t ≥ 0, ∀ x ∈ Icc 0 L, u x t = 0) ∨
      (∀ t > 0, ∀ x ∈ Icc 0 L, 0 < u x t) := by
  obtain ⟨hu₀_c, hv₀_c⟩ := init_slices_cont hsol
  obtain ⟨u_ex, v_ex, hsol_ex, hinit_ex, _, _, _, _, _, _, hpos_u, _⟩ :=
    exists_smooth_canonical_solution hL hd hα hβ hγ hη hσ hu₀_c hv₀_c hinit
  have heq := global_classical_solution_unique hL hd hα hβ hγ hη hσ hsol hsol_ex hinit
    fun x hx ↦ ⟨(hinit_ex x hx).1.symm, (hinit_ex x hx).2.symm⟩
  by_cases hpos0 : ∃ y₀ ∈ Icc 0 L, 0 < u y₀ 0
  · exact Or.inr fun t ht x hx ↦ by rw [(heq t ht.le x hx).1]; exact hpos_u hpos0 t ht x hx
  · push Not at hpos0
    have hu0_eq : ∀ x ∈ Icc 0 L, u x 0 = 0 := fun x hx ↦ le_antisymm (hpos0 x hx) (hinit x hx).1
    have hbox := classicalSolution_mem_invariant_rectangle hL hd hα hβ hγ hη hσ hsol hinit
    dsimp only at hbox
    let M₁ : ℝ := max (sSup ((fun x ↦ u x 0) '' Icc 0 L)) (axialRoot₁ σ η)
    obtain ⟨hσ_pos, _, _, _, _, _⟩ := allee_roots_and_cubic hη hσ
    exact Or.inl ⟨hu0_eq, component_zero_of_init_zero hL zero_le_one (K := σ * M₁) hsol.u_cont
      hsol.u_space_c2 hsol.u_time_diff hsol.u_neumann hu0_eq (fun t ht x hx ↦ (hbox t ht x hx).1.1)
      fun y hy s hs hu_pos ↦ by
        have hb := hbox s hs.le y ⟨hy.1.le, hy.2.le⟩
        have hpde := hsol.u_pde s hs y hy; rw [reactionF₁_apply] at hpde
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.1.2 hσ_pos.le) hu_pos.le
        linarith [show σ * u y s ^ 2 * (1 - u y s) ≤ σ * M₁ * u y s by
            nlinarith [show 0 ≤ σ * u y s ^ 3 by positivity], mul_nonneg hη.le hu_pos.le,
          div_nonneg (mul_nonneg hu_pos.le hb.2.1) (denom_pos hα hβ hu_pos.le hb.2.1).le]⟩

/-- **Theorem 3(a), predator positivity dichotomy** (`main.tex`, line 349): for any classical
solution `(u, v)` with nonnegative initial data on `[0, L]`, either `v(·, 0) ≡ 0` and `v ≡ 0` on
`[0, L] × [0, ∞)`, or `0 < v(x, t)` everywhere on `[0, L] × (0, ∞)`. -/
theorem predator_positivity_dichotomy {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0) :
    ((∀ x ∈ Icc 0 L, v x 0 = 0) ∧ ∀ t ≥ 0, ∀ x ∈ Icc 0 L, v x t = 0) ∨
      (∀ t > 0, ∀ x ∈ Icc 0 L, 0 < v x t) := by
  obtain ⟨hu₀_c, hv₀_c⟩ := init_slices_cont hsol
  obtain ⟨u_ex, v_ex, hsol_ex, hinit_ex, _, _, _, _, _, _, _, hpos_v⟩ :=
    exists_smooth_canonical_solution hL hd hα hβ hγ hη hσ hu₀_c hv₀_c hinit
  have heq := global_classical_solution_unique hL hd hα hβ hγ hη hσ hsol hsol_ex hinit
    fun x hx ↦ ⟨(hinit_ex x hx).1.symm, (hinit_ex x hx).2.symm⟩
  by_cases hpos0 : ∃ y₀ ∈ Icc 0 L, 0 < v y₀ 0
  · exact Or.inr fun t ht x hx ↦ by rw [(heq t ht.le x hx).2]; exact hpos_v hpos0 t ht x hx
  · push Not at hpos0
    have hv0_eq : ∀ x ∈ Icc 0 L, v x 0 = 0 := fun x hx ↦ le_antisymm (hpos0 x hx) (hinit x hx).2
    have hbox := classicalSolution_mem_invariant_rectangle hL hd hα hβ hγ hη hσ hsol hinit
    dsimp only at hbox
    let M₁ : ℝ := max (sSup ((fun x ↦ u x 0) '' Icc 0 L)) (axialRoot₁ σ η)
    exact Or.inl ⟨hv0_eq, component_zero_of_init_zero hL hd.le (K := γ * M₁ / α) hsol.v_cont
      hsol.v_space_c2 hsol.v_time_diff hsol.v_neumann hv0_eq (fun t ht x hx ↦ (hbox t ht x hx).2.1)
      fun y hy s hs hv_pos ↦ by
        have hb := hbox s hs.le y ⟨hy.1.le, hy.2.le⟩
        have hpde := hsol.v_pde s hs y hy; rw [reactionF₂_apply] at hpde
        have hq : γ * u y s / (α + u y s + β * v y s) ≤ γ * M₁ / α :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb.1.2 hγ.le)
            (denom_pos hα hβ hb.1.1 hv_pos.le).le).trans
            (div_le_div_of_nonneg_left (mul_nonneg hγ.le (hb.1.1.trans hb.1.2)) hα
              (by nlinarith [hb.1.1, hv_pos]))
        linarith [mul_le_mul_of_nonneg_right hq hv_pos.le,
          show γ * u y s * v y s / (α + u y s + β * v y s) =
            (γ * u y s / (α + u y s + β * v y s)) * v y s by ring]⟩

/-- **Theorem 3(a), strict joint positivity**: whenever both `u(·, 0)` and `v(·, 0)` take strictly
positive values on `[0, L]`, `0 < u(x, t) ∧ 0 < v(x, t)` for all `t > 0` and `x ∈ [0, L]`. -/
theorem joint_positivity_of_both_nontrivial {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0)
    (hu_pos0 : ∃ x ∈ Icc 0 L, 0 < u x 0) (hv_pos0 : ∃ x ∈ Icc 0 L, 0 < v x 0) :
    ∀ t > 0, ∀ x ∈ Icc 0 L, 0 < u x t ∧ 0 < v x t := fun t ht x hx ↦ by
  rcases prey_positivity_dichotomy hL hd hα hβ hγ hη hσ hsol hinit with ⟨hu0, _⟩ | hu_pos
  · obtain ⟨x₀, hx₀, hx₀_pos⟩ := hu_pos0; linarith [hu0 x₀ hx₀]
  · rcases predator_positivity_dichotomy hL hd hα hβ hγ hη hσ hsol hinit with ⟨hv0, _⟩ | hv_pos
    · obtain ⟨x₀, hx₀, hx₀_pos⟩ := hv_pos0; linarith [hv0 x₀ hx₀]
    · exact ⟨hu_pos t ht x hx, hv_pos t ht x hx⟩

/-- **Genuine-carrier counterexample to literal Theorem 3(a)** (`arXiv:2302.02582v1`, §3.1):
for any positive parameters with `4 * η < σ`, the constant semi-trivial solution
`u(x, t) = axialRoot₁ σ η > 0`, `v(x, t) = 0` satisfies `IsClassicalNeumannPDESolution`, has
nonnegative initial data, and satisfies `(u, v) ≢ (0, 0)`, yet `v(x, t) = 0` for all `(x, t)`. -/
theorem semiTrivial_axialRoot₁_positivity_counterexample {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hη : 0 < η) (hσ : 4 * η < σ) :
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ axialRoot₁ σ η
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    0 < axialRoot₁ σ η ∧ IsClassicalNeumannPDESolution σ η α β γ d L u v ∧
      (∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0) ∧
      (∃ x ∈ Icc 0 L, ∃ t > 0, (u x t, v x t) ≠ (0, 0)) ∧ (∀ x t, v x t = 0) := by
  obtain ⟨_, _, _, hu1_half, _, hcub⟩ := allee_roots_and_cubic hη hσ
  have hu1_pos : 0 < axialRoot₁ σ η := by linarith
  have hF1 : reactionF₁ σ η α β (axialRoot₁ σ η) 0 = 0 := by
    rw [reactionF₁_apply, hcub (axialRoot₁ σ η)]; simp
  have hF2 : reactionF₂ α β γ (axialRoot₁ σ η) 0 = 0 := by simp [reactionF₂_apply]
  have hbc : ∀ c : ℝ, derivWithin (fun _ : ℝ ↦ c) (Icc 0 L) 0 = 0 ∧
      derivWithin (fun _ : ℝ ↦ c) (Icc 0 L) L = 0 := fun c ↦
    PDE.derivWithin_Icc_eq_zero_of_hasDerivWithinAt hL
      (hasDerivWithinAt_const 0 (Ici 0) c) (hasDerivWithinAt_const L (Iic L) c)
  exact ⟨hu1_pos, {
      u_cont := continuousOn_const, v_cont := continuousOn_const,
      u_time_diff := fun _ _ _ _ ↦ differentiableAt_const _,
      v_time_diff := fun _ _ _ _ ↦ differentiableAt_const _,
      u_space_c2 := fun _ _ ↦ contDiffOn_const, v_space_c2 := fun _ _ ↦ contDiffOn_const,
      u_pde := fun _ _ _ _ ↦ by
        rw [hF1, show deriv (fun _ : ℝ ↦ axialRoot₁ σ η) = fun _ ↦ (0 : ℝ) from
          funext fun _ ↦ deriv_const _ _, deriv_const, zero_add],
      v_pde := fun _ _ _ _ ↦ by
        rw [hF2, show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) from
          funext fun _ ↦ deriv_const _ _, deriv_const, mul_zero, zero_add],
      u_neumann := fun _ _ ↦ hbc _, v_neumann := fun _ _ ↦ hbc _ },
    fun _ _ ↦ ⟨hu1_pos.le, le_rfl⟩,
    ⟨0, left_mem_Icc.mpr hL.le, 1, one_pos, fun h ↦ hu1_pos.ne' (Prod.mk.inj h).1⟩, fun _ _ ↦ rfl⟩

/-! ### 5. Theorem 3(b): Sub-Allee Uniform Extinction -/

private lemma exists_time_of_exp_decay {C μ ε : ℝ} (_hC : 0 ≤ C) (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ T ≥ 0, ∀ t ≥ T, C * Real.exp (-μ * t) < ε := by
  let R : ℝ := (C + 1) / ε
  have hR_pos : 0 < R := div_pos (by positivity) hε
  refine ⟨max 0 (Real.log R / μ) + 1, by linarith [le_max_left (0 : ℝ) (Real.log R / μ)],
    fun t ht ↦ ?_⟩
  have ht_gt : Real.log R / μ < t := by linarith [le_max_right (0 : ℝ) (Real.log R / μ)]
  have hexp_gt : R < Real.exp (μ * t) := by
    rw [← Real.exp_log hR_pos]; exact Real.exp_lt_exp.mpr (by linarith [(div_lt_iff₀ hμ).mp ht_gt])
  have hexp_lt : Real.exp (-μ * t) < ε / (C + 1) := by
    rw [show -μ * t = -(μ * t) by ring, Real.exp_neg]
    simpa [R, inv_div] using inv_strictAnti₀ hR_pos hexp_gt
  calc C * Real.exp (-μ * t) ≤ (C + 1) * Real.exp (-μ * t) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hexp_lt (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma prey_le_allee_exp_barrier {σ η α β γ d L a C μ : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) (haC_nn : ∀ s ≥ 0, 0 ≤ a + C * Real.exp (-μ * s))
    {u v : ℝ → ℝ → ℝ} (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0)
    (hu0_le : ∀ x ∈ Icc 0 L, u x 0 ≤ a + C)
    (hode : ∀ s > 0, (fun y ↦ σ * y ^ 2 * (1 - y) - η * y) (a + C * Real.exp (-μ * s)) ≤
      -μ * (C * Real.exp (-μ * s))) :
    ∀ t ≥ 0, ∀ x ∈ Icc 0 L, u x t ≤ a + C * Real.exp (-μ * t) := fun t ht x hx ↦ by
  obtain ⟨hσ_pos, _, _, _, _, _⟩ := allee_roots_and_cubic hη hσ
  have hbox := classicalSolution_mem_invariant_rectangle hL hd hα hβ hγ hη hσ hsol hinit
  dsimp only at hbox
  let M₁ : ℝ := max (sSup ((fun x ↦ u x 0) '' Icc 0 L)) (axialRoot₁ σ η)
  simpa using component_le_exp_barrier hL le_rfl ht zero_le_one (K_lip := 2 * σ * M₁ + |η|)
    (a := a) (C := C) (μ := μ) (g := fun y ↦ σ * y ^ 2 * (1 - y) - η * y) hsol.u_cont
    hsol.u_space_c2 hsol.u_time_diff hsol.u_neumann hu0_le
    (fun y hy s hs _ ↦ by
      have hb := hbox s hs.1.le y ⟨hy.1.le, hy.2.le⟩
      have hpde := hsol.u_pde s hs.1 y hy; rw [reactionF₁_apply] at hpde
      linarith [div_nonneg (mul_nonneg hb.1.1 hb.2.1) (denom_pos hα hβ hb.1.1 hb.2.1).le])
    (fun s hs ↦ by simpa using hode s hs.1)
    (fun y hy s hs hlt ↦ allee_cubic_lip_on_Icc hσ_pos.le
      (by simpa using haC_nn s hs.1.le) hlt (hbox s hs.1.le y ⟨hy.1.le, hy.2.le⟩).1.2)
    x hx t ⟨ht, le_rfl⟩

/-- **Theorem 3(b) — Sub-Allee uniform extinction** (`main.tex`, line 350): if
`sSup ((fun x ↦ u x 0) '' Icc 0 L) < axialRoot₂ σ η`, then `(u(x, t), v(x, t)) → (0, 0)` uniformly
on `[0, L]` as `t → ∞`. -/
theorem subAllee_uniform_extinction {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0)
    (hsub_allee : sSup ((fun x ↦ u x 0) '' Icc 0 L) < axialRoot₂ σ η) :
    ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc 0 L, |u x t| < ε ∧ |v x t| < ε := by
  obtain ⟨hσ_pos, _, hu2_half, hu1_half, _, hcub⟩ := allee_roots_and_cubic hη hσ
  have hbox := classicalSolution_mem_invariant_rectangle hL hd hα hβ hγ hη hσ hsol hinit
  dsimp only at hbox
  let U₀ : ℝ := sSup ((fun x ↦ u x 0) '' Icc 0 L)
  let M₁ : ℝ := max U₀ (axialRoot₁ σ η)
  let M₂ : ℝ := max (sSup ((fun x ↦ v x 0) '' Icc 0 L))
    (max (γ * M₁ / β) (axialRoot₁ σ η * (1 + γ / β + σ / 4 - η)))
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hU₀_nn : 0 ≤ U₀ :=
    (hinit 0 h0_mem).1.trans (le_sSup_image_Icc (init_slices_cont hsol).1 h0_mem)
  have hM₂_nn : 0 ≤ M₂ := (hbox 0 le_rfl 0 h0_mem).2.1.trans (hbox 0 le_rfl 0 h0_mem).2.2
  let μ_u : ℝ := σ * (axialRoot₁ σ η - U₀) * (axialRoot₂ σ η - U₀)
  have hμ_u_pos : 0 < μ_u := mul_pos (mul_pos hσ_pos (by linarith)) (sub_pos.mpr hsub_allee)
  have hu_decay : ∀ t ≥ 0, ∀ x ∈ Icc 0 L, u x t ≤ U₀ * Real.exp (-μ_u * t) := fun t ht x hx ↦ by
    simpa using prey_le_allee_exp_barrier hL hd hα hβ hγ hη hσ (a := 0) (C := U₀) (μ := μ_u)
      (fun _ _ ↦ by positivity) hsol hinit
      (fun y hy ↦ by rw [zero_add]; exact le_sSup_image_Icc (init_slices_cont hsol).1 hy)
      (fun s hs ↦ by
        dsimp only; rw [zero_add]; set y := U₀ * Real.exp (-μ_u * s)
        have hy_nn : 0 ≤ y := mul_nonneg hU₀_nn (exp_pos _).le
        have hy_le : y ≤ U₀ := mul_le_of_le_one_right hU₀_nn
          (Real.exp_le_one_iff.mpr (by nlinarith [hs]))
        have hfac : μ_u ≤ σ * (axialRoot₁ σ η - y) * (axialRoot₂ σ η - y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hσ_pos.le) (by linarith)
            (sub_pos.mpr hsub_allee).le (mul_nonneg hσ_pos.le (by linarith))
        rw [hcub y]; linarith [mul_le_mul_of_nonneg_left hfac hy_nn,
          show -σ * y * (y - axialRoot₁ σ η) * (y - axialRoot₂ σ η) =
            -(y * (σ * (axialRoot₁ σ η - y) * (axialRoot₂ σ η - y))) by ring]) t ht x hx
  obtain ⟨T₁, hT₁_nn, hT₁_u⟩ := exists_time_of_exp_decay hU₀_nn hμ_u_pos
    (div_pos hα (mul_pos two_pos hγ))
  have hv_decay : ∀ t ≥ T₁, ∀ x ∈ Icc 0 L, v x t ≤ M₂ * Real.exp (-(1 / 2) * (t - T₁)) :=
    fun t ht x hx ↦ by
      simpa [neg_div] using component_le_exp_barrier hL hT₁_nn ht hd.le (K_lip := 0) (a := 0)
        (C := M₂) (μ := 1 / 2) (g := fun y ↦ -(1 / 2) * y) hsol.v_cont hsol.v_space_c2
        hsol.v_time_diff hsol.v_neumann
        (fun y hy ↦ by rw [zero_add]; exact (hbox T₁ hT₁_nn y hy).2.2)
        (fun y hy s hs _ ↦ by
          have hs_pos : 0 < s := lt_of_le_of_lt hT₁_nn hs.1
          have hb := hbox s hs_pos.le y ⟨hy.1.le, hy.2.le⟩
          have hpde := hsol.v_pde s hs_pos y hy; rw [reactionF₂_apply] at hpde
          have hu_sm := (hu_decay s hs_pos.le y ⟨hy.1.le, hy.2.le⟩).trans (hT₁_u s hs.1.le).le
          have hgu : γ * u y s ≤ α / 2 := by
            linarith [mul_le_mul_of_nonneg_left hu_sm hγ.le,
              show γ * (α / (2 * γ)) = α / 2 by field_simp [hγ.ne']]
          have hq : γ * u y s / (α + u y s + β * v y s) - 1 ≤ -(1 / 2) := by
            linarith [(div_le_div_iff₀ (denom_pos hα hβ hb.1.1 hb.2.1) two_pos).mpr
              (by nlinarith [hb.1.1, hb.2.1] : γ * u y s * 2 ≤ 1 * (α + u y s + β * v y s))]
          linarith [mul_le_mul_of_nonneg_right hq hb.2.1,
            show γ * u y s * v y s / (α + u y s + β * v y s) - v y s =
              (γ * u y s / (α + u y s + β * v y s) - 1) * v y s by ring])
        (fun _ _ ↦ by simp) (fun _ _ _ _ hlt ↦ by linarith) x hx t ⟨ht, le_rfl⟩
  intro ε hε
  obtain ⟨Tu, hTu_nn, hTu⟩ := exists_time_of_exp_decay hU₀_nn hμ_u_pos hε
  obtain ⟨Tv, _, hTv⟩ := exists_time_of_exp_decay hM₂_nn (by norm_num : (0 : ℝ) < 1 / 2) hε
  refine ⟨max Tu (T₁ + Tv), le_max_of_le_left hTu_nn, fun t ht x hx ↦ ?_⟩
  have ht_nn : 0 ≤ t := le_trans (le_max_of_le_left hTu_nn) ht
  rw [abs_of_nonneg (hbox t ht_nn x hx).1.1, abs_of_nonneg (hbox t ht_nn x hx).2.1]
  exact ⟨(hu_decay t ht_nn x hx).trans_lt (hTu t (le_trans (le_max_left _ _) ht)),
    (hv_decay t (by linarith [le_max_right Tu (T₁ + Tv)]) x hx).trans_lt
      (by simpa [neg_div] using hTv (t - T₁) (by linarith [le_max_right Tu (T₁ + Tv)]))⟩

/-! ### 6. Theorem 3(c): Predator Extinction and Scalar Allee Convergence (`0 < γ < 1`) -/

/-- **Theorem 3(c), exponential predator decay** (`main.tex`, lines 404–408): when `0 < γ < 1`,
`0 ≤ v(x, t) ≤ M₂ * Real.exp (-(1 - γ) * t)` for all `t ≥ 0` and `x ∈ [0, L]`. -/
theorem predator_exp_decay_of_gamma_lt_one {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (hη : 0 < η) (hσ : 4 * η < σ) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0) :
    let M₁ : ℝ := max (sSup ((fun x ↦ u x 0) '' Icc 0 L)) (axialRoot₁ σ η)
    let M₂ : ℝ := max (sSup ((fun x ↦ v x 0) '' Icc 0 L))
      (max (γ * M₁ / β) (axialRoot₁ σ η * (1 + γ / β + σ / 4 - η)))
    ∀ t ≥ 0, ∀ x ∈ Icc 0 L, 0 ≤ v x t ∧ v x t ≤ M₂ * Real.exp (-(1 - γ) * t) := by
  intro M₁ M₂ t ht x hx
  have hbox := classicalSolution_mem_invariant_rectangle hL hd hα hβ hγ_pos hη hσ hsol hinit
  dsimp only at hbox; refine ⟨(hbox t ht x hx).2.1, ?_⟩
  simpa using component_le_exp_barrier hL le_rfl ht hd.le (K_lip := 0) (a := 0) (C := M₂)
    (μ := 1 - γ) (g := fun y ↦ -(1 - γ) * y) hsol.v_cont hsol.v_space_c2 hsol.v_time_diff
    hsol.v_neumann (fun y hy ↦ by rw [zero_add]; exact (hbox 0 le_rfl y hy).2.2)
    (fun y hy s hs _ ↦ by
      have hb := hbox s hs.1.le y ⟨hy.1.le, hy.2.le⟩
      have hpde := hsol.v_pde s hs.1 y hy; rw [reactionF₂_apply] at hpde
      have hq := (div_le_one (denom_pos hα hβ hb.1.1 hb.2.1)).mpr (by nlinarith [hb.2.1] :
        u y s ≤ α + u y s + β * v y s)
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hγ_pos.le) hb.2.1,
        show γ * u y s * v y s / (α + u y s + β * v y s) =
          γ * (u y s / (α + u y s + β * v y s)) * v y s by ring])
    (fun _ _ ↦ by simp) (fun _ _ _ _ hlt ↦ by nlinarith) x hx t ⟨ht, le_rfl⟩

/-- **Theorem 3(c) — Scalar Allee steady-state convergence for `0 < γ < 1`** (`main.tex`,
lines 352–358): when `0 < γ < 1`, there exists `u_A : ℝ → ℝ` solving
`IsScalarAlleeSteadyState σ η L u_A` (`0 ≤ u_A ≤ M₁` on `[0, L]`) such that
`(u(x, t), v(x, t)) → (u_A(x), 0)` uniformly on `[0, L]` as `t → ∞`. -/
theorem tendsto_scalarAlleeSteadyState_of_gamma_lt_one {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (hη : 0 < η) (hσ : 4 * η < σ) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0) :
    let M₁ : ℝ := max (sSup ((fun x ↦ u x 0) '' Icc 0 L)) (axialRoot₁ σ η)
    let M₂ : ℝ := max (sSup ((fun x ↦ v x 0) '' Icc 0 L))
      (max (γ * M₁ / β) (axialRoot₁ σ η * (1 + γ / β + σ / 4 - η)))
    (∀ t ≥ 0, ∀ x ∈ Icc 0 L, 0 ≤ v x t ∧ v x t ≤ M₂ * Real.exp (-(1 - γ) * t)) ∧
      ∃ u_A : ℝ → ℝ, IsScalarAlleeSteadyState σ η L u_A ∧
        (∀ x ∈ Icc 0 L, 0 ≤ u_A x ∧ u_A x ≤ M₁) ∧
        (∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc 0 L, |u x t - u_A x| < ε ∧ |v x t| < ε) := by
  intro M₁ M₂
  have hv_exp := predator_exp_decay_of_gamma_lt_one hL hd hα hβ hγ_pos hγ_lt hη hσ hsol hinit
  dsimp only at hv_exp
  obtain ⟨hu₀_c, hv₀_c⟩ := init_slices_cont hsol
  obtain ⟨u_ex, v_ex, hsol_ex, hinit_ex, hbox_ex, hc2_ex, hpde_ex, _, _, ⟨B, hB_pos, hB_bd⟩,
      _, _⟩ := exists_smooth_canonical_solution hL hd hα hβ hγ_pos hη hσ hu₀_c hv₀_c hinit
  have heq := global_classical_solution_unique hL hd hα hβ hγ_pos hη hσ hsol hsol_ex hinit
    fun x hx ↦ ⟨(hinit_ex x hx).1.symm, (hinit_ex x hx).2.symm⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hM₁_nn : 0 ≤ M₁ := (hbox_ex 0 le_rfl 0 h0_mem).1.1.trans (hbox_ex 0 le_rfl 0 h0_mem).1.2
  have hM₂_nn : 0 ≤ M₂ := (hbox_ex 0 le_rfl 0 h0_mem).2.1.trans (hbox_ex 0 le_rfl 0 h0_mem).2.2
  obtain ⟨_, hsub, hF₁_c1, _⟩ := reaction_domain_c1 σ η α β γ (M₁ := M₁) (M₂ := M₂) hα hβ
  let f : ℝ → ℝ := fun y ↦ σ * y ^ 2 * (1 - y) - η * y
  have hf_anal : AnalyticOnNhd ℝ f Set.univ :=
    (((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).mul
      (analyticOnNhd_const.sub analyticOnNhd_id)).sub (analyticOnNhd_const.mul analyticOnNhd_id))
  obtain ⟨u_A, huA_c2, huA_bds, huA_eq, huA_bc, huA_lim⟩ :=
    PDE.coupled_neumann_tendsto_scalar_steadyState_of_exp_decay (L := L) (d₁ := 1) (T₀ := 0)
      (M₁ := M₁) (M₂ := M₂) (U := Set.univ) f (reactionF₁ σ η α β) u_ex v_ex hL one_pos le_rfl
      hM₁_nn isOpen_univ (subset_univ _) hf_anal (hF₁_c1.continuousOn.mono (hsub hM₁_nn hM₂_nn))
      ⟨M₁ / α, div_nonneg hM₁_nn hα.le, fun a ha b hb ↦ by
        have hden := denom_pos hα hβ ha.1 hb.1
        dsimp only [f]; rw [reactionF₁_apply, sub_sub_cancel_left, abs_neg, abs_div, abs_mul,
          abs_of_nonneg ha.1, abs_of_pos hden]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha.2 (abs_nonneg b))
          hden.le).trans ((div_le_div_of_nonneg_left (mul_nonneg hM₁_nn (abs_nonneg b)) hα
            (by nlinarith [ha.1, hb.1])).trans_eq (by ring))⟩
      hsol_ex.u_cont hsol_ex.v_cont hbox_ex (fun t ht ↦ (hc2_ex t ht).1.contDiffOn)
      (fun t ht x hx ↦ ⟨(hpde_ex t ht x ⟨hx.1.le, hx.2.le⟩).1.differentiableAt,
        by linarith [(hpde_ex t ht x ⟨hx.1.le, hx.2.le⟩).1.deriv]⟩)
      (fun t ht ↦ ⟨(neumann_bc_of_classical hL hsol_ex ht).1,
        (neumann_bc_of_classical hL hsol_ex ht).2.1⟩)
      ⟨B, hB_pos.le, fun t ht x hx ↦ hB_bd t (by linarith) x hx⟩
      ⟨M₂, 1 - γ, hM₂_nn, sub_pos.mpr hγ_lt, fun t ht x hx ↦ by
        rw [← (heq t ht x hx).2]; exact (hv_exp t ht x hx).2⟩
  have huA_ss : IsScalarAlleeSteadyState σ η L u_A :=
    { u_c2 := huA_c2, u_eq := fun x hx ↦ by simpa [one_mul, f] using huA_eq x hx,
      u_neumann := PDE.derivWithin_Icc_eq_zero_of_hasDerivWithinAt hL huA_bc.1 huA_bc.2 }
  refine ⟨hv_exp, u_A, huA_ss, huA_bds, fun ε hε ↦ ?_⟩
  obtain ⟨T₁, hT₁_nn, hT₁⟩ := huA_lim ε hε
  obtain ⟨T₂, _, hT₂⟩ := exists_time_of_exp_decay hM₂_nn (sub_pos.mpr hγ_lt) hε
  refine ⟨max T₁ T₂, le_max_of_le_left hT₁_nn, fun t ht x hx ↦ ?_⟩
  have ht_nn : 0 ≤ t := le_trans (le_max_of_le_left hT₁_nn) ht
  rw [(heq t ht_nn x hx).1, abs_of_nonneg (hv_exp t ht_nn x hx).1]
  exact ⟨hT₁ t (le_trans (le_max_left _ _) ht) x hx,
    (hv_exp t ht_nn x hx).2.trans_lt (hT₂ t (le_trans (le_max_right _ _) ht))⟩

/-! ### 7. Theorem 3(d): Asymptotic `limsup` Bounds on Total Populations -/

/-- **Theorem 3(d), asymptotic pointwise prey bound** (`main.tex`, line 421): for every `ε > 0`,
there exists `T ≥ 0` such that `u(x, t) ≤ axialRoot₁ σ η + ε` for all `t ≥ T` and `x ∈ [0, L]`. -/
theorem prey_asymptotic_upper_bound {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0) :
    ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc 0 L, u x t ≤ axialRoot₁ σ η + ε := by
  obtain ⟨hσ_pos, _, hu2_half, hu1_half, _, hcub⟩ := allee_roots_and_cubic hη hσ
  have hbox := classicalSolution_mem_invariant_rectangle hL hd hα hβ hγ hη hσ hsol hinit
  dsimp only at hbox
  let M₁ : ℝ := max (sSup ((fun x ↦ u x 0) '' Icc 0 L)) (axialRoot₁ σ η)
  have hu1_pos : 0 < axialRoot₁ σ η := by linarith
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hu1_pos (le_max_right _ _)
  intro ε hε
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  let δ : ℝ := σ * axialRoot₁ σ η * ε' * (axialRoot₁ σ η - axialRoot₂ σ η)
  have hδ_pos : 0 < δ := mul_pos (mul_pos (mul_pos hσ_pos hu1_pos) hε') (by linarith)
  let c : ℝ := δ / M₁
  have hc_pos : 0 < c := div_pos hδ_pos hM₁_pos
  have hu_le_U := prey_le_allee_exp_barrier hL hd hα hβ hγ hη hσ (a := axialRoot₁ σ η + ε')
    (C := M₁) (μ := c) (fun _ _ ↦ by positivity) hsol hinit
    (fun y hy ↦ by linarith [(hbox 0 le_rfl y hy).1.2]) fun s hs ↦ by
      dsimp only; set y := axialRoot₁ σ η + ε' + M₁ * Real.exp (-c * s)
      have hy_ge : axialRoot₁ σ η + ε' ≤ y := by
        dsimp [y]; linarith [mul_pos hM₁_pos (exp_pos (-c * s))]
      have hy_pos : 0 ≤ σ * y := mul_nonneg hσ_pos.le (by linarith)
      have hprod : δ ≤ σ * y * (y - axialRoot₁ σ η) * (y - axialRoot₂ σ η) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hσ_pos.le) (by linarith)
          hε'.le hy_pos) (by linarith) (by linarith) (mul_nonneg hy_pos (by linarith))
      have hcm : c * (M₁ * Real.exp (-c * s)) ≤ δ := by
        rw [← mul_assoc, div_mul_cancel₀ δ hM₁_pos.ne']
        exact mul_le_of_le_one_right hδ_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [hs, hc_pos]))
      rw [hcub y]; linarith [show -σ * y * (y - axialRoot₁ σ η) * (y - axialRoot₂ σ η) =
        -(σ * y * (y - axialRoot₁ σ η) * (y - axialRoot₂ σ η)) by ring]
  obtain ⟨T, hT_nn, hT_exp⟩ := exists_time_of_exp_decay hM₁_pos.le hc_pos hε'
  exact ⟨T, hT_nn, fun t ht x hx ↦ by
    linarith [hu_le_U t (le_trans hT_nn ht) x hx, hT_exp t ht,
      show ε' + ε' = ε by dsimp [ε']; ring]⟩

private lemma hasDerivAt_neumann_component_integral {L D : ℝ} (hL : 0 < L) {w : ℝ → ℝ → ℝ}
    {F : ℝ → ℝ} (hw_c : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc 0 L ×ˢ Ici 0))
    (hw_dt_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Icc 0 L ×ˢ Ioi 0))
    (hw_diff : ∀ t > 0, ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (w x) t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hw_c2 : ContDiff ℝ 2 (fun y ↦ w y t₀))
    (h0 : HasDerivWithinAt (fun y ↦ w y t₀) 0 (Ici 0) 0)
    (hL_bc : HasDerivWithinAt (fun y ↦ w y t₀) 0 (Iic L) L)
    (hF_int : IntervalIntegrable F volume 0 L)
    (hpde : ∀ x ∈ Icc 0 L, deriv (w x) t₀ = D * deriv (deriv (fun y ↦ w y t₀)) x + F x) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..L, w x t) (∫ x in (0 : ℝ)..L, F x) t₀ := by
  let s : Set ℝ := Icc (t₀ / 2) (t₀ + 1)
  have hs_nhds : s ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hs_pos : ∀ t ∈ s, 0 < t := fun _ ht ↦ lt_of_lt_of_le (half_pos ht₀) ht.1
  obtain ⟨C_b, hC_b⟩ := (isCompact_Icc.prod (isCompact_Icc (a := t₀ / 2) (b := t₀ + 1)))
    |>.exists_bound_of_continuousOn (hw_dt_c.mono (Set.prod_mono Subset.rfl fun t ht ↦ hs_pos t ht))
  let μ := volume.restrict (Ioc 0 L)
  have hF_m : ∀ t ∈ s, Integrable (fun x ↦ w x t) μ := fun t ht ↦
    (hw_c.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, (hs_pos t ht).le⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF'_m : Integrable (fun x ↦ deriv (w x) t₀) μ :=
    (hw_dt_c.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, ht₀⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hae : ∀ᵐ x ∂μ, x ∈ Icc 0 L :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ Ioc_subset_Icc_self hx
  have hd_raw : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..L, w x t)
      (∫ x in (0 : ℝ)..L, deriv (w x) t₀) t₀ := by
    simpa only [μ, intervalIntegral.integral_of_le hL.le] using
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x ↦ w x t)
        (F' := fun t x ↦ deriv (w x) t) (bound := fun _ ↦ max C_b 0) hs_nhds
        (Filter.Eventually.mono hs_nhds fun t ht ↦ (hF_m t ht).aestronglyMeasurable)
        (hF_m t₀ ⟨by linarith, by linarith⟩) hF'_m.aestronglyMeasurable
        (hae.mono fun x hx t ht ↦ (hC_b (x, t) ⟨hx, ht⟩).trans (le_max_left _ _))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hae.mono fun x hx t ht ↦ (hw_diff t (hs_pos t ht) x hx).hasDerivAt)).2
  have hd_diff : Differentiable ℝ (fun y ↦ w y t₀) := hw_c2.differentiable two_ne_zero
  have hd1_cd : ContDiff ℝ 1 (deriv (fun y ↦ w y t₀)) := by
    simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        (hw_c2.fderiv_right (m := 1) (by norm_num))
  have hd2_int : IntervalIntegrable (deriv (deriv (fun y ↦ w y t₀))) volume 0 L :=
    (hd1_cd.continuous_deriv le_rfl).intervalIntegrable 0 L
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ (hd1_cd.differentiable one_ne_zero) x) hd2_int
  have hg0 : deriv (fun y ↦ w y t₀) 0 = 0 :=
    (((hd_diff 0).hasDerivAt.hasDerivWithinAt (s := Ici 0)).derivWithin
      (uniqueDiffWithinAt_Ici 0)).symm.trans (h0.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hgL : deriv (fun y ↦ w y t₀) L = 0 :=
    (((hd_diff L).hasDerivAt.hasDerivWithinAt (s := Iic L)).derivWithin
      (uniqueDiffWithinAt_Iic L)).symm.trans (hL_bc.derivWithin (uniqueDiffWithinAt_Iic L))
  refine hd_raw.congr_deriv ?_
  rw [intervalIntegral.integral_congr fun x hx ↦ hpde x (by rwa [uIcc_of_le hL.le] at hx),
    intervalIntegral.integral_add (hd2_int.const_mul D) hF_int, intervalIntegral.integral_const_mul,
    hftc, hgL, hg0, sub_self, mul_zero, zero_add]

/-- **Differentiation of weighted total population under the integral sign** (`main.tex`,
lines 423–432): for any classical solution `(u, v)` with nonnegative initial data and any `t > 0`,
`s ↦ γ * ∫_0^L u(x, s) dx + ∫_0^L v(x, s) dx` has derivative
`∫_0^L (γ * (σ u² (1 - u) - η u) - v) dx` at `t`. -/
theorem total_populations_hasDerivAt {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ γ * (∫ x in (0 : ℝ)..L, u x s) + ∫ x in (0 : ℝ)..L, v x s)
      (∫ x in (0 : ℝ)..L, (γ * (σ * u x t ^ 2 * (1 - u x t) - η * u x t) - v x t)) t := by
  obtain ⟨hu₀_c, hv₀_c⟩ := init_slices_cont hsol
  obtain ⟨u_ex, v_ex, hsol_ex, hinit_ex, hbox_ex, hc2_ex, hpde_ex, hdt_u, hdt_v, _, _, _⟩ :=
    exists_smooth_canonical_solution hL hd hα hβ hγ hη hσ hu₀_c hv₀_c hinit
  have heq := global_classical_solution_unique hL hd hα hβ hγ hη hσ hsol hsol_ex hinit
    fun x hx ↦ ⟨(hinit_ex x hx).1.symm, (hinit_ex x hx).2.symm⟩
  have hbc_t := neumann_bc_of_classical hL hsol_ex ht
  have hu_c : ContinuousOn (fun x ↦ u_ex x t) (Icc 0 L) := (hc2_ex t ht).1.continuous.continuousOn
  have hv_c : ContinuousOn (fun x ↦ v_ex x t) (Icc 0 L) := (hc2_ex t ht).2.continuous.continuousOn
  have hden_ne : ∀ x ∈ Icc 0 L, α + u_ex x t + β * v_ex x t ≠ 0 := fun x hx ↦
    (denom_pos hα hβ (hbox_ex t ht.le x hx).1.1 (hbox_ex t ht.le x hx).2.1).ne'
  have hden_c : ContinuousOn (fun x ↦ α + u_ex x t + β * v_ex x t) (Icc 0 L) :=
    (continuousOn_const.add hu_c).add (continuousOn_const.mul hv_c)
  have huIcc : uIcc 0 L = Icc 0 L := uIcc_of_le hL.le
  have hF1_int : IntervalIntegrable (fun x ↦ reactionF₁ σ η α β (u_ex x t) (v_ex x t))
      volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
    exact ((((continuousOn_const.mul (hu_c.pow 2)).mul (continuousOn_const.sub hu_c)).sub
      (continuousOn_const.mul hu_c)).sub ((hu_c.mul hv_c).div hden_c hden_ne)).congr
      fun _ _ ↦ reactionF₁_apply _ _ _ _ _ _
  have hF2_int : IntervalIntegrable (fun x ↦ reactionF₂ α β γ (u_ex x t) (v_ex x t))
      volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
    exact ((((continuousOn_const.mul hu_c).mul hv_c).div hden_c hden_ne).sub hv_c).congr
      fun _ _ ↦ reactionF₂_apply _ _ _ _ _
  have hP := hasDerivAt_neumann_component_integral (D := 1) hL hsol_ex.u_cont hdt_u
    (fun s hs x hx ↦ (hpde_ex s hs x hx).1.differentiableAt) ht (hc2_ex t ht).1 hbc_t.1 hbc_t.2.1
    hF1_int fun x hx ↦ by simpa [one_mul] using (hpde_ex t ht x hx).1.deriv
  have hQ := hasDerivAt_neumann_component_integral (D := d) hL hsol_ex.v_cont hdt_v
    (fun s hs x hx ↦ (hpde_ex s hs x hx).2.differentiableAt) ht (hc2_ex t ht).2
    hbc_t.2.2.1 hbc_t.2.2.2 hF2_int fun x hx ↦ (hpde_ex t ht x hx).2.deriv
  refine (((hP.const_mul γ).add hQ).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hF1_int.const_mul γ) hF2_int]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    rw [← (heq t ht.le x hx).1, ← (heq t ht.le x hx).2, reactionF₁_apply, reactionF₂_apply]; ring
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    have hu_eq : ∫ x in (0 : ℝ)..L, u x s = ∫ x in (0 : ℝ)..L, u_ex x s :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [huIcc] at hx; exact (heq s hs.out.le x hx).1
    have hv_eq : ∫ x in (0 : ℝ)..L, v x s = ∫ x in (0 : ℝ)..L, v_ex x s :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [huIcc] at hx; exact (heq s hs.out.le x hx).2
    dsimp only [Pi.add_apply]; rw [hu_eq, hv_eq]

/-- **Theorem 3(d) — Asymptotic `limsup` bounds on total prey and predator populations**
(`main.tex`, lines 359–361 & 421–438): both total population integrals satisfy `IsCoboundedUnder`
and `IsBoundedUnder` at `atTop`, with
`limsup_{t → ∞} ∫_0^L u(x, t) dx ≤ u₁ L` and
`limsup_{t → ∞} ∫_0^L v(x, t) dx ≤ γ (1 + σ / 4 - η) u₁ L`. -/
theorem total_populations_limsup_bounds {σ η α β γ d L : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hσ : 4 * η < σ) {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalNeumannPDESolution σ η α β γ d L u v)
    (hinit : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 ∧ 0 ≤ v x 0) :
    let P : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, u x t
    let Q : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, v x t
    Filter.IsCoboundedUnder (· ≤ ·) atTop P ∧ Filter.IsBoundedUnder (· ≤ ·) atTop P ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop Q ∧ Filter.IsBoundedUnder (· ≤ ·) atTop Q ∧
      Filter.limsup P atTop ≤ axialRoot₁ σ η * L ∧
      Filter.limsup Q atTop ≤ γ * (1 + σ / 4 - η) * axialRoot₁ σ η * L := by
  intro P Q
  obtain ⟨hσ_pos, _, _, _, _, _⟩ := allee_roots_and_cubic hη hσ
  have hbox := classicalSolution_mem_invariant_rectangle hL hd hα hβ hγ hη hσ hsol hinit
  dsimp only at hbox
  let M₁ : ℝ := max (sSup ((fun x ↦ u x 0) '' Icc 0 L)) (axialRoot₁ σ η)
  let M₂ : ℝ := max (sSup ((fun x ↦ v x 0) '' Icc 0 L))
    (max (γ * M₁ / β) (axialRoot₁ σ η * (1 + γ / β + σ / 4 - η)))
  have huIcc : uIcc 0 L = Icc 0 L := uIcc_of_le hL.le
  have huc_on : ∀ t ≥ 0, ContinuousOn (fun x ↦ u x t) (uIcc 0 L) := fun t ht ↦ by
    rw [huIcc]
    exact hsol.u_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩
  have hvc_on : ∀ t ≥ 0, ContinuousOn (fun x ↦ v x t) (uIcc 0 L) := fun t ht ↦ by
    rw [huIcc]
    exact hsol.v_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩
  have h_int : ∀ t ≥ 0, IntervalIntegrable (fun x ↦ u x t) volume 0 L ∧
      IntervalIntegrable (fun x ↦ v x t) volume 0 L := fun t ht ↦
    ⟨(huc_on t ht).intervalIntegrable, (hvc_on t ht).intervalIntegrable⟩
  have int_ub : ∀ {f : ℝ → ℝ} {c : ℝ}, IntervalIntegrable f volume 0 L →
      (∀ x ∈ Icc 0 L, f x ≤ c) → ∫ x in (0 : ℝ)..L, f x ≤ c * L := fun hf hc ↦
    (intervalIntegral.integral_mono_on hL.le hf intervalIntegrable_const hc).trans_eq
      (by simp; ring)
  have hPQ_bds : ∀ t ≥ 0, (0 ≤ P t ∧ P t ≤ M₁ * L) ∧ (0 ≤ Q t ∧ Q t ≤ M₂ * L) := fun t ht ↦
    ⟨⟨intervalIntegral.integral_nonneg hL.le fun x hx ↦ (hbox t ht x hx).1.1,
      int_ub (h_int t ht).1 fun x hx ↦ (hbox t ht x hx).1.2⟩,
     ⟨intervalIntegral.integral_nonneg hL.le fun x hx ↦ (hbox t ht x hx).2.1,
      int_ub (h_int t ht).2 fun x hx ↦ (hbox t ht x hx).2.2⟩⟩
  have bdd_pair : ∀ {G : ℝ → ℝ} {M : ℝ}, (∀ t ≥ 0, 0 ≤ G t ∧ G t ≤ M) →
      Filter.IsCoboundedUnder (· ≤ ·) atTop G ∧ Filter.IsBoundedUnder (· ≤ ·) atTop G := fun hG ↦
    ⟨Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.mpr ((eventually_ge_atTop 0).mono fun t ht ↦ (hG t ht).1)⟩,
     ⟨_, Filter.eventually_map.mpr ((eventually_ge_atTop 0).mono fun t ht ↦ (hG t ht).2)⟩⟩
  obtain ⟨hP_cobdd, hP_bdd⟩ := bdd_pair fun t ht ↦ (hPQ_bds t ht).1
  obtain ⟨hQ_cobdd, hQ_bdd⟩ := bdd_pair fun t ht ↦ (hPQ_bds t ht).2
  have hP_limsup : Filter.limsup P atTop ≤ axialRoot₁ σ η * L := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨T, hT_nn, hT⟩ := prey_asymptotic_upper_bound hL hd hα hβ hγ hη hσ hsol hinit
      (ε / L) (div_pos hε hL)
    refine Filter.limsup_le_of_le hP_cobdd ((eventually_ge_atTop T).mono fun t ht ↦ ?_)
    exact (int_ub (h_int t (le_trans hT_nn ht)).1 (hT t ht)).trans_eq
      (by rw [show (axialRoot₁ σ η + ε / L) * L = axialRoot₁ σ η * L + L * (ε / L) by ring,
            mul_div_cancel₀ ε hL.ne'])
  have hQ_limsup : Filter.limsup Q atTop ≤ γ * (1 + σ / 4 - η) * axialRoot₁ σ η * L := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcoeff_pos : 0 < γ * (1 + σ / 4 - η) := mul_pos hγ (by linarith)
    let A : ℝ := γ * (1 + σ / 4 - η) * L
    have hA_pos : 0 < A := mul_pos hcoeff_pos hL
    let δ : ℝ := (ε / 2) / A
    obtain ⟨T₀', _, hT₀'⟩ :=
      prey_asymptotic_upper_bound hL hd hα hβ hγ hη hσ hsol hinit δ (div_pos (half_pos hε) hA_pos)
    let T₀ : ℝ := T₀' + 1
    have hT₀_pos : 0 < T₀ := by dsimp [T₀]; linarith
    let C_δ : ℝ := γ * (1 + σ / 4 - η) * (axialRoot₁ σ η + δ) * L
    let W : ℝ → ℝ := fun s ↦ γ * P s + Q s
    let H : ℝ → ℝ := fun s ↦ Real.exp (s - T₀) * (W s - C_δ)
    have hH_deriv : ∀ s ≥ T₀, ∃ D ≤ 0, HasDerivAt H D s := fun s hs ↦ by
      have hs_pos : 0 < s := lt_of_lt_of_le hT₀_pos hs
      have hW_d := total_populations_hasDerivAt hL hd hα hβ hγ hη hσ hsol hinit hs_pos
      have he_d : HasDerivAt (fun r ↦ Real.exp (r - T₀)) (Real.exp (s - T₀)) s := by
        simpa using ((hasDerivAt_id s).sub_const T₀).exp
      refine ⟨Real.exp (s - T₀) * ((∫ x in (0 : ℝ)..L,
          (γ * (σ * u x s ^ 2 * (1 - u x s) - η * u x s) - v x s)) + W s - C_δ),
          mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_,
          (he_d.mul (hW_d.sub_const C_δ)).congr_deriv (by ring)⟩
      have huc := huc_on s hs_pos.le
      have hcub_int : IntervalIntegrable
          (fun x ↦ γ * (σ * u x s ^ 2 * (1 - u x s) - η * u x s) - v x s) volume 0 L :=
        (continuousOn_const.mul (((continuousOn_const.mul (huc.pow 2)).mul
          (continuousOn_const.sub huc)).sub (continuousOn_const.mul huc))).intervalIntegrable.sub
          (h_int s hs_pos.le).2
      let κ : ℝ := γ * (1 + σ / 4 - η) - γ
      have hineq : ∫ x in (0 : ℝ)..L, (γ * (σ * u x s ^ 2 * (1 - u x s) - η * u x s) - v x s) ≤
          -W s + γ * (1 + σ / 4 - η) * P s := by
        refine (intervalIntegral.integral_mono_on hL.le hcub_int
          (((h_int s hs_pos.le).1.const_mul κ).sub (h_int s hs_pos.le).2) fun x hx ↦ ?_).trans_eq ?_
        · have hu0 := (hbox s hs_pos.le x hx).1.1
          linarith [show 0 ≤ γ * σ * u x s * (u x s - 1 / 2) ^ 2 by positivity,
            show γ * (σ * u x s ^ 2 * (1 - u x s) - η * u x s) - v x s =
              (κ * u x s - v x s) - γ * σ * u x s * (u x s - 1 / 2) ^ 2 by dsimp [κ]; ring]
        · rw [intervalIntegral.integral_sub ((h_int s hs_pos.le).1.const_mul κ)
            (h_int s hs_pos.le).2, intervalIntegral.integral_const_mul]; dsimp [W, κ, P, Q]; ring
      have hPs_le := int_ub (h_int s hs_pos.le).1 (hT₀' s (by dsimp [T₀] at hs; linarith))
      have hC_eq' : γ * (1 + σ / 4 - η) * ((axialRoot₁ σ η + δ) * L) = C_δ := by dsimp [C_δ]; ring
      linarith [mul_le_mul_of_nonneg_left hPs_le hcoeff_pos.le]
    have hH_anti : AntitoneOn H (Ici T₀) := antitoneOn_of_deriv_nonpos (convex_Ici T₀)
      (fun s hs ↦ (hH_deriv s hs).choose_spec.2.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hH_deriv s (interior_Ici (a := T₀) ▸ hs).le).choose_spec.2
        |>.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        obtain ⟨D, hD_np, hd_s⟩ := hH_deriv s (interior_Ici (a := T₀) ▸ hs).le; rwa [hd_s.deriv])
    obtain ⟨T₁, _, hT₁_exp⟩ :=
      exists_time_of_exp_decay (abs_nonneg (W T₀ - C_δ)) one_pos (half_pos hε)
    refine Filter.limsup_le_of_le hQ_cobdd ((eventually_ge_atTop (T₀ + T₁)).mono fun t ht ↦ ?_)
    have ht_T₀ : T₀ ≤ t := by linarith
    have hmul := mul_le_mul_of_nonneg_right ((hH_anti le_rfl ht_T₀ ht_T₀).trans_eq
      (by dsimp [H]; rw [sub_self, Real.exp_zero, one_mul] : H T₀ = W T₀ - C_δ))
      (exp_pos (-(t - T₀))).le
    rw [show H t * Real.exp (-(t - T₀)) = W t - C_δ by
      dsimp [H]
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]] at hmul
    have hWt_le : W t - C_δ ≤ |W T₀ - C_δ| * Real.exp (-1 * (t - T₀)) := by
      rw [show -1 * (t - T₀) = -(t - T₀) by ring]
      exact hmul.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)
    have hC_eq : C_δ = γ * (1 + σ / 4 - η) * axialRoot₁ σ η * L + ε / 2 := by
      have : A * δ = ε / 2 := mul_div_cancel₀ (ε / 2) hA_pos.ne'
      linarith [show C_δ = A * axialRoot₁ σ η + A * δ by dsimp [C_δ, A]; ring,
        show A * axialRoot₁ σ η = γ * (1 + σ / 4 - η) * axialRoot₁ σ η * L by dsimp [A]; ring]
    dsimp [W] at hWt_le
    linarith [hT₁_exp (t - T₀) (by linarith),
      mul_nonneg hγ.le (hPQ_bds t (le_trans hT₀_pos.le ht_T₀)).1.1]
  exact ⟨hP_cobdd, hP_bdd, hQ_cobdd, hQ_bdd, hP_limsup, hQ_limsup⟩

end Papers.arxiv_2302_02582
