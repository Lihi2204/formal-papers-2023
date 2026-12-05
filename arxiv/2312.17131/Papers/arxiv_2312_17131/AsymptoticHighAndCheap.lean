module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   "An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company",
   arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.PiecewiseSmoothFit
public import Papers.arxiv_2312_17131.ReinsuranceGamma
public import Papers.arxiv_2312_17131.NonCheapHighMargin
public import Papers.arxiv_2312_17131.CheapHighGamma
public import Papers.arxiv_2312_17131.CheapLowGamma

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotic Behavior for High-Margin Non-Cheap and Cheap Reinsurance

This module formalizes the high-margin non-cheap and cheap-reinsurance asymptotic limits
summarized in Remark 8 of `Document_5.tex` (`arXiv:2312.17131v2`) by Kelbert and Moreno-Franco
(originally detailed in Subsections 4.1.1 and 4.2 of `arXiv:2312.17131v1`), under standard Lean
axioms.

## Main results

* **High-margin non-cheap (`μ ≥ 2η`, `\gamma \uparrow \infty`)**: `highMarginSingularBarrier`,
  `continuousOn_highMarginBarrier`, `strictMonoOn_highMarginBarrier`,
  `tendsto_highMarginBarrier_gamma0`, `tendsto_highMarginBarrier_atTop`,
  `highMarginSingularSol`, `tendsto_highMarginSol_atTop`.
* **Cheap reinsurance (`η = μ`, `\gamma \uparrow \infty`)**: `cheapHighBarrier`,
  `continuousOn_cheapHighBarrier`, `strictMonoOn_cheapHighBarrier`, `cheapSingularBarrier`,
  `tendsto_cheapHighBarrier_atTop`, `cheapSingularSol`, `tendsto_cheapHighGammaSol_atTop`.
* **Cheap critical limit (`\gamma = \bar{\gamma}_1`)**: `cheapCriticalSol`,
  `cheapCriticalSol_isHjbSolution`, `tendsto_cheapHighGammaSol_nhdsGT_gamma1Bar`,
  `tendsto_cheapLowGammaSol_nhdsLT_gamma1Bar`, and `erratum_cheapCriticalSol_x_sub_b`
  (line 1018 typo `x - b` vs. `x - \hat{x}`).

## Source correspondence

* `Document_5.tex` (`arXiv:2312.17131v2`): Remark 8 (detailed in Subsections 4.1.1 and 4.2 of
  `OPR_one_barrier_claims_12_12_23.tex`, `arXiv:2312.17131v1`).
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2312_17131

/-! ### Private Calculus and Limit Helpers -/

private lemma hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (a * Real.exp (a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).const_mul a).exp

private lemma hasDerivAt_exp_sub (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * (t - b))) (a * Real.exp (a * (x - b))) x := by
  simpa [mul_comm] using (((hasDerivAt_id' x).sub_const b).const_mul a).exp

private lemma hasDerivAt_if_lt_Ioi {f₁ f₂ f₁' f₂' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf₁ : ∀ x ∈ Set.Ioc 0 c, HasDerivAt f₁ (f₁' x) x) (hf₂ : ∀ x ≥ c, HasDerivAt f₂ (f₂' x) x)
    (hval : f₁ c = f₂ c) (hd : f₁' c = f₂' c) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ if t < c then f₁ t else f₂ t) (if x < c then f₁' x else f₂' x) x :=
  ((hasDerivAt_piecewise_two_knots_Ioi (half_pos hc) (half_lt_self hc)
    (fun _ hy ↦ hf₁ _ ⟨hy.1, hy.2.trans (half_le_self hc.le)⟩) (fun _ hy ↦ hf₁ _
      ⟨(half_pos hc).trans_le hy.1, hy.2⟩) hf₂ rfl hval rfl hd hx).congr_of_eventuallyEq
    (.of_forall fun _ ↦ by dsimp only; split_ifs <;> first | rfl | linarith)).congr_deriv
    (by split_ifs <;> first | rfl | linarith)

private lemma continuousOn_if_lt_of_continuousOn {f₁ f₂ : ℝ → ℝ} {c : ℝ} {s : Set ℝ}
    (hf₁ : ContinuousOn f₁ s) (hf₂ : Continuous f₂) (hmatch : f₁ c = f₂ c) :
    ContinuousOn (fun x ↦ if x < c then f₁ x else f₂ x) s :=
  ContinuousOn.if (p := fun x ↦ x < c) (fun _ ha ↦ by
    rw [show {x : ℝ | x < c} = Set.Iio c from rfl, frontier_Iio] at ha
    exact (Set.mem_singleton_iff.mp ha.2) ▸ hmatch)
    (hf₁.mono Set.inter_subset_left) hf₂.continuousOn

private lemma tendsto_within_div_add {a b g : ℝ} {s : Set ℝ} (hne : a + g ≠ 0) :
    Tendsto (fun γ : ℝ ↦ b / (a + γ)) (𝓝[s] g) (𝓝 (b / (a + g))) :=
  (continuousAt_const.div (continuousAt_const.add continuousAt_id) hne).continuousWithinAt

private lemma tendsto_within_self_div_add {a g : ℝ} {s : Set ℝ} (hne : g + a ≠ 0) :
    Tendsto (fun γ : ℝ ↦ γ / (γ + a)) (𝓝[s] g) (𝓝 (g / (g + a))) :=
  (continuousAt_id.div (continuousAt_id.add continuousAt_const) hne).continuousWithinAt

private lemma antitoneOn_Ioi_of_two_pieces {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (h1 : AntitoneOn f (Set.Ioc 0 a)) (h2 : AntitoneOn f (Set.Ici a)) :
    AntitoneOn f (Set.Ioi 0) := fun _ hx _ hy hxy ↦ by
  rcases le_or_gt _ a with hxa | hax
  · rcases le_or_gt _ a with hya | hay
    exacts [h1 ⟨hx, hxa⟩ ⟨hy, hya⟩ hxy,
      (h2 le_rfl hay.le hay.le).trans (h1 ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa)]
  · exact h2 hax.le (hax.le.trans hxy) hxy

private lemma strictMonoOn_Ici_of_Ioi {g : ℝ → ℝ} (hmono : StrictMonoOn g (Set.Ioi 0))
    (htend0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0))) : StrictMonoOn g (Set.Ici 0) := fun _ hx _ _ hxy ↦ by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact (le_of_tendsto_of_tendsto htend0 tendsto_const_nhds (Eventually.mono (Ioo_mem_nhdsGT
      (half_pos hxy)) fun _ ht ↦ (hmono ht.1 (half_pos hxy) ht.2).le)).trans_lt
      (hmono (half_pos hxy) hxy (half_lt_self hxy))
  · exact hmono hx_pos (hx_pos.trans hxy) hxy

private lemma continuousOn_inv_of {f g gInv : ℝ → ℝ} {lo hi : ℝ} {s : Set ℝ}
    (hg : StrictMonoOn g (Set.Ici 0)) (hf : ContinuousOn f s) (hs : IsOpen s)
    (hmem : ∀ γ ∈ s, f γ ∈ Set.Ioo lo hi)
    (hspec : ∀ y ∈ Set.Ioo lo hi, 0 < gInv y ∧ g (gInv y) = y) :
    ContinuousOn (fun γ ↦ gInv (f γ)) s := fun γ₀ hγ₀ ↦
  ((continuousAt_inv_of_strictMonoOn hg (hspec _ (hmem γ₀ hγ₀)).1 (Eventually.mono (Ioo_mem_nhds
    (hmem γ₀ hγ₀).1 (hmem γ₀ hγ₀).2) fun y hy ↦ ⟨(hspec y hy).2, (hspec y hy).1.le⟩)).comp
    (hf.continuousAt (hs.mem_nhds hγ₀))).continuousWithinAt

private lemma strictMonoOn_inv_of {f g u : ℝ → ℝ} {s : Set ℝ} (hg : StrictMonoOn g (Set.Ici 0))
    (hf : StrictMonoOn f s) (hspec : ∀ γ ∈ s, 0 < u γ ∧ g (u γ) = f γ) : StrictMonoOn u s :=
  fun _ h₁ _ h₂ hlt ↦ by
    by_contra hle; push Not at hle; have := hg.monotoneOn (hspec _ h₂).1.le (hspec _ h₁).1.le hle
    rw [(hspec _ h₁).2, (hspec _ h₂).2] at this; linarith [hf h₁ h₂ hlt]

private lemma ratio_exp_eval {a₁ a₂ θ₁ θ₂ η δ u : ℝ} (ha1 : 0 < a₁) (ha2 : 0 < a₂) (ht : θ₂ < θ₁)
    (hδ : 0 < δ) (hden : 0 < δ - η * θ₁) (hnum : 0 < δ - η * θ₂)
    (hu : u = (1 / (θ₁ - θ₂)) * Real.log ((a₂ * (δ - η * θ₂)) / (a₁ * (δ - η * θ₁)))) :
    (a₁ * Real.exp (θ₁ * u) - a₂ * Real.exp (θ₂ * u)) /
      (a₁ * θ₁ * Real.exp (θ₁ * u) - a₂ * θ₂ * Real.exp (θ₂ * u)) = η / δ := by
  have hexp : Real.exp ((θ₁ - θ₂) * u) = (a₂ * (δ - η * θ₂)) / (a₁ * (δ - η * θ₁)) := by
    rw [hu, ← mul_assoc, mul_one_div_cancel (sub_pos.mpr ht).ne', one_mul,
      Real.exp_log (div_pos (mul_pos ha2 hnum) (mul_pos ha1 hden))]
  set B : ℝ := a₂ * Real.exp (θ₂ * u) / (δ - η * θ₁); have hB : 0 < B := by positivity
  rw [mul_right_comm a₁, mul_right_comm a₂, show a₁ * Real.exp (θ₁ * u) = (δ - η * θ₂) * B by
      rw [show θ₁ * u = (θ₁ - θ₂) * u + θ₂ * u by ring, Real.exp_add, hexp]; dsimp only [B]
      field_simp [ha1.ne', hden.ne'],
    show a₂ * Real.exp (θ₂ * u) = (δ - η * θ₁) * B by dsimp only [B]; field_simp [hden.ne'],
    div_eq_div_iff (by rw [show (δ - η * θ₂) * B * θ₁ - (δ - η * θ₁) * B * θ₂ =
      δ * (θ₁ - θ₂) * B by ring]; positivity) hδ.ne']; ring

private lemma tendsto_inv_right_of_strictMono {g u f : ℝ → ℝ} {F : Filter ℝ}
    (hg : StrictMonoOn g (Set.Ici 0)) (hf : Tendsto f F (𝓝 (g 0)))
    (hfg : ∀ᶠ γ in F, 0 < u γ ∧ g (u γ) = f γ) : Tendsto u F (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hf (Iio_mem_nhds (hg le_rfl hε.le hε)), hfg] with γ (h : f γ < g ε) ⟨hp, he⟩
  have hlt : u γ < ε := by
    by_contra hle; push Not at hle; have := hg.monotoneOn hε.le hp.le hle; rw [he] at this; linarith
  rwa [Real.dist_eq, sub_zero, abs_of_pos hp]

private lemma tendsto_inv_atTop_of_strictMono {g u f : ℝ → ℝ} {F : Filter ℝ} {uInf : ℝ}
    (hg : StrictMonoOn g (Set.Ici 0)) (huInf : 0 < uInf)
    (hfg : ∀ᶠ γ in F, 0 < u γ ∧ u γ < uInf ∧ g (u γ) = f γ) (hf : Tendsto f F (𝓝 (g uInf))) :
    Tendsto u F (𝓝 uInf) := by
  rw [Metric.tendsto_nhds]; intro ε hε; set u₁ := max (uInf / 2) (uInf - ε / 2)
  have hu₁ : 0 < u₁ := lt_max_of_lt_left (half_pos huInf)
  filter_upwards [hf (Ioi_mem_nhds (hg hu₁.le huInf.le (max_lt (half_lt_self huInf)
    (sub_lt_self uInf (half_pos hε))))), hfg] with γ (h : g u₁ < f γ) ⟨hp, _, he⟩
  have hlt : u₁ < u γ := by
    by_contra hle; push Not at hle
    have := hg.monotoneOn hp.le hu₁.le hle; rw [he] at this; linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (uInf / 2) (uInf - ε / 2)], by linarith⟩

private lemma tendsto_exp_decay_mul_zero {c lam d : ℝ → ℝ} {F : Filter ℝ}
    (hc : Tendsto c F (𝓝 0)) (hlam : ∀ᶠ γ in F, lam γ ≤ 0) (hd : ∀ᶠ γ in F, 0 ≤ d γ) :
    Tendsto (fun γ ↦ c γ * Real.exp (lam γ * d γ)) F (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_zero_iff_norm_tendsto_zero.mp hc)
    (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hlam, hd] with γ hl hdn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hl hdn))

private lemma tendsto_lambdaGamma_div_add {δ σ η : ℝ} (_hσ : 0 < σ) :
    Tendsto (fun γ : ℝ ↦ lambdaGamma δ σ η γ / (γ + δ)) atTop (𝓝 0) := by
  have hev : (fun γ : ℝ ↦ lambdaGamma δ σ η γ / (γ + δ)) =ᶠ[atTop] fun γ : ℝ ↦
      (-η / (γ + δ) - Real.sqrt (η ^ 2 / (γ + δ) ^ 2 + 2 * σ ^ 2 / (γ + δ))) / σ ^ 2 := by
    filter_upwards [eventually_gt_atTop (-δ)] with γ hγ
    have hγδ : 0 < γ + δ := by linarith
    have hδγ : 0 ≤ δ + γ := by linarith
    rw [lambdaGamma_def, ← show Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)) / (γ + δ) =
      Real.sqrt (η ^ 2 / (γ + δ) ^ 2 + 2 * σ ^ 2 / (γ + δ)) by
      rw [show η ^ 2 / (γ + δ) ^ 2 + 2 * σ ^ 2 / (γ + δ) = (η ^ 2 + 2 * σ ^ 2 * (δ + γ)) /
        (γ + δ) ^ 2 by field_simp [hγδ.ne']; ring, Real.sqrt_div (by positivity),
        Real.sqrt_sq hγδ.le]]; ring
  have hadd : Tendsto (fun γ : ℝ ↦ γ + δ) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
  rw [tendsto_congr' hev]; simpa using (((tendsto_const_nhds (x := -η)).div_atTop hadd).sub
    (Real.continuous_sqrt.continuousAt.tendsto.comp (((tendsto_const_nhds (x := η ^ 2)).div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hadd)).add
      ((tendsto_const_nhds (x := 2 * σ ^ 2)).div_atTop hadd)))).div_const (σ ^ 2)

private lemma tendsto_div_add_atTop (δ : ℝ) : Tendsto (fun γ : ℝ ↦ γ / (γ + δ)) atTop (𝓝 1) := by
  rw [tendsto_congr' ((eventually_gt_atTop (max 0 (-δ))).mono fun γ hγ ↦ by
    have := (le_max_left 0 (-δ)).trans_lt hγ
    have : 0 < γ + δ := by linarith [le_max_right 0 (-δ)]
    change γ / (γ + δ) = (1 + δ / γ)⁻¹; field_simp [this.ne'])]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := δ)).div_atTop tendsto_id)).inv₀ (by norm_num)

private lemma tendsto_one_div_add_atTop (δ : ℝ) : Tendsto (fun γ : ℝ ↦ 1 / (γ + δ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)

private lemma gamma1BarThreshold_pos_local {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    0 < gamma1BarThreshold δ σ μ := by rw [gamma1BarThreshold_def]; positivity

private lemma continuous_sub_exp_div (a b θ₁ θ₂ d : ℝ) :
    Continuous (fun x ↦ (a * Real.exp (θ₁ * x) - b * Real.exp (θ₂ * x)) / d) :=
  ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))).div_const d

private lemma continuousOn_f1_core {δ σ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ContinuousOn (fun γ ↦ η * γ / (δ * (δ + γ)) -
      σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))) (Set.Ioi 0) :=
  ((continuousOn_const.mul continuousOn_id).div (continuousOn_const.mul (continuousOn_const.add
    continuousOn_id)) fun _ (hγ : 0 < _) ↦ mul_ne_zero hδ.ne' (add_pos hδ hγ).ne').sub
    (continuousOn_const.div (continuousOn_const.add ((continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id))).sqrt))
      fun _ _ ↦ (add_pos_of_pos_of_nonneg hη (Real.sqrt_nonneg _)).ne')

/-! ### Part A: Non-Cheap High-Margin Asymptotics (`\mu \ge 2\eta`, Section 4.1.1) -/

section HighMarginAsymptotics

private lemma hasDerivAt_h1Func_local (δ σ η x : ℝ) :
    HasDerivAt (h1Func δ σ η) (thetaPos δ σ η * Real.exp (thetaPos δ σ η * x) -
      thetaNeg δ σ η * Real.exp (thetaNeg δ σ η * x)) x := by
  rw [show h1Func δ σ η = _ from funext (h1Func_def δ σ η)]
  exact (hasDerivAt_exp_mul _ x).sub (hasDerivAt_exp_mul _ x)

private lemma deriv_h1Func_pos_local {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (x : ℝ) : 0 < deriv (h1Func δ σ η) x := by
  rw [(hasDerivAt_h1Func_local δ σ η x).deriv]
  linarith [mul_pos (thetaPos_pos (η := η) hδ hσ) (Real.exp_pos (thetaPos δ σ η * x)),
    mul_neg_of_neg_of_pos (thetaNeg_neg hδ.le hσ hη) (Real.exp_pos (thetaNeg δ σ η * x))]

private lemma continuous_h1Func_local (δ σ η : ℝ) : Continuous (h1Func δ σ η) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_h1Func_local δ σ η x).continuousAt

private lemma strictMonoOn_g1Func_Ici {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    StrictMonoOn (g1Func δ σ η) (Set.Ici 0) := strictMonoOn_Ici_of_Ioi (l1 hδ hσ hη).1
  (by simpa [g1Func_def, h1Func_def] using (l1 hδ hσ hη).2.1)

private lemma delta_sub_eta_thetaPos_pos {δ σ : ℝ} (η : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) :
    0 < δ - η * thetaPos δ σ η := by
  have := thetaPos_pos (η := η) hδ hσ; linarith [thetaPos_quad_eq (η := η) hδ.le hσ.ne',
    show 0 < (1 / 2) * σ ^ 2 * (thetaPos δ σ η) ^ 2 by positivity]

private lemma f1Func_lt_div_local {δ σ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hγ : 0 < γ) : f1Func δ σ η γ < η / δ := by
  rw [f1Func_eq hδ hσ hη hγ]; have h1 : η * γ / (δ * (δ + γ)) < η / δ := by
    rw [div_lt_div_iff₀ (mul_pos hδ (add_pos hδ hγ)) hδ]; nlinarith [mul_pos hη (sq_pos_of_pos hδ)]
  linarith [show 0 < σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) by positivity]

private lemma continuousOn_f1Func {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    ContinuousOn (f1Func δ σ η) (Set.Ioi 0) :=
  (continuousOn_f1_core hδ hη).congr fun _ hγ ↦ f1Func_eq hδ hσ hη hγ

/-- Limiting singular-control dividend barrier `b_\infty = g_1^{-1}(\eta / \delta)` in the
high-margin regime (`\mu \ge 2\eta`). -/
def highMarginSingularBarrier (δ σ η : ℝ) : ℝ := (1 / (thetaPos δ σ η - thetaNeg δ σ η)) *
  Real.log ((δ - η * thetaNeg δ σ η) / (δ - η * thetaPos δ σ η))
/-- Definitional unfolding lemma for `highMarginSingularBarrier`. -/
theorem highMarginSingularBarrier_def : highMarginSingularBarrier = fun δ σ η ↦
    (1 / (thetaPos δ σ η - thetaNeg δ σ η)) *
      Real.log ((δ - η * thetaNeg δ σ η) / (δ - η * thetaPos δ σ η)) := by rfl
@[simp] theorem highMarginSingularBarrier_apply (δ σ η : ℝ) :
    highMarginSingularBarrier δ σ η = (1 / (thetaPos δ σ η - thetaNeg δ σ η)) *
      Real.log ((δ - η * thetaNeg δ σ η) / (δ - η * thetaPos δ σ η)) := by rfl

/-- Positivity of `highMarginSingularBarrier` for positive `\delta, \sigma, \eta`. -/
theorem highMarginSingularBarrier_pos {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    0 < highMarginSingularBarrier δ σ η := by
  have htp := thetaPos_pos (η := η) hδ hσ; have htn := thetaNeg_neg hδ.le hσ hη
  rw [highMarginSingularBarrier_apply]
  exact mul_pos (one_div_pos.mpr (sub_pos.mpr (htn.trans htp)))
    (Real.log_pos ((one_lt_div (delta_sub_eta_thetaPos_pos η hδ hσ)).mpr (by nlinarith)))

/-- Smooth-fit evaluation `g_1(b_\infty) = \eta / \delta`. -/
theorem g1Func_highMarginSingularBarrier {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    g1Func δ σ η (highMarginSingularBarrier δ σ η) = η / δ := by
  have htp := thetaPos_pos (η := η) hδ hσ; have htn := thetaNeg_neg hδ.le hσ hη
  rw [g1Func_def, h1Func_def, (hasDerivAt_h1Func_local δ σ η _).deriv]
  simpa [mul_comm] using ratio_exp_eval (u := highMarginSingularBarrier δ σ η) zero_lt_one
    zero_lt_one (htn.trans htp) hδ (delta_sub_eta_thetaPos_pos η hδ hσ)
    (by linarith [mul_neg_of_pos_of_neg hη htn]) (by simp)

/-- Continuity of the optimal barrier `\gamma \mapsto b_\gamma` on `(\gamma_0, \infty)`. -/
theorem continuousOn_highMarginBarrier {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    ContinuousOn (highMarginBarrier δ σ η) (Set.Ioi (gamma0Threshold δ σ η)) := by
  obtain ⟨hf_mono, _, _, _, hηtp, hγ0_pos, hf_zero⟩ := l2 hδ hσ hη
  exact (continuousOn_inv_of (gInv := fun y ↦ Classical.epsilon (fun b : ℝ ↦
    0 < b ∧ g1Func δ σ η b = y)) (strictMonoOn_g1Func_Ici hδ hσ hη) ((continuousOn_f1Func hδ hσ
      hη).mono fun _ hγ ↦ hγ0_pos.trans hγ) isOpen_Ioi (fun _ hγ ↦ ⟨hf_zero ▸ hf_mono hγ0_pos
      (hγ0_pos.trans hγ) hγ, (f1Func_lt_div_local hδ hσ hη (hγ0_pos.trans hγ)).trans hηtp⟩)
    fun _ hy ↦ Classical.epsilon_spec (exists_unique_g1Func_eq hδ hσ hη hy).exists).congr
    fun _ _ ↦ rfl

/-- Strict monotonicity of the optimal barrier `\gamma \mapsto b_\gamma` on `(\gamma_0, \infty)`. -/
theorem strictMonoOn_highMarginBarrier {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    StrictMonoOn (highMarginBarrier δ σ η) (Set.Ioi (gamma0Threshold δ σ η)) := by
  obtain ⟨hf_mono, _, _, _, _, hγ0_pos, _⟩ := l2 hδ hσ hη
  exact strictMonoOn_inv_of (strictMonoOn_g1Func_Ici hδ hσ hη) (fun _ h₁ _ h₂ hlt ↦ hf_mono
    (hγ0_pos.trans h₁) (hγ0_pos.trans h₂) hlt) fun _ hγ ↦
    ⟨highMarginBarrier_pos hδ hσ hη hγ, g1Func_highMarginBarrier hδ hσ hη hγ⟩

/-- Right limit `\lim_{\gamma \downarrow \gamma_0} b_\gamma = 0`. -/
theorem tendsto_highMarginBarrier_gamma0 {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    Tendsto (highMarginBarrier δ σ η) (𝓝[>] (gamma0Threshold δ σ η)) (𝓝 0) := by
  obtain ⟨_, _, _, _, _, hγ0_pos, hf_zero⟩ := l2 hδ hσ hη
  have hf_tend : Tendsto (f1Func δ σ η) (𝓝[>] (gamma0Threshold δ σ η)) (𝓝 (g1Func δ σ η 0)) := by
    rw [show g1Func δ σ η 0 = 0 by rw [g1Func_def, h1Func_def]; simp, ← hf_zero]
    exact ((continuousOn_f1Func hδ hσ hη).continuousAt
      (isOpen_Ioi.mem_nhds hγ0_pos)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_inv_right_of_strictMono (strictMonoOn_g1Func_Ici hδ hσ hη) hf_tend
    (eventually_nhdsWithin_of_forall fun _ hγ ↦
      ⟨highMarginBarrier_pos hδ hσ hη hγ, g1Func_highMarginBarrier hδ hσ hη hγ⟩)

private lemma highMarginBarrier_lt_singular {δ σ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hγ : gamma0Threshold δ σ η < γ) :
    highMarginBarrier δ σ η γ < highMarginSingularBarrier δ σ η := by
  have hf_lt := f1Func_lt_div_local hδ hσ hη ((l2 hδ hσ hη).2.2.2.2.2.1.trans hγ)
  by_contra hle; push Not at hle; have h1 := (l1 hδ hσ hη).1.monotoneOn
    (highMarginSingularBarrier_pos hδ hσ hη) (highMarginBarrier_pos hδ hσ hη hγ) hle
  rw [g1Func_highMarginSingularBarrier hδ hσ hη, g1Func_highMarginBarrier hδ hσ hη hγ] at h1
  linarith

/-- Convergence `\lim_{\gamma \uparrow \infty} b_\gamma = b_\infty`. -/
theorem tendsto_highMarginBarrier_atTop {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    Tendsto (highMarginBarrier δ σ η) atTop (𝓝 (highMarginSingularBarrier δ σ η)) :=
  tendsto_inv_atTop_of_strictMono (f := f1Func δ σ η) (strictMonoOn_g1Func_Ici hδ hσ hη)
    (highMarginSingularBarrier_pos hδ hσ hη) ((eventually_gt_atTop (gamma0Threshold δ σ η)).mono
      fun _ hγ ↦ ⟨highMarginBarrier_pos hδ hσ hη hγ, highMarginBarrier_lt_singular hδ hσ hη hγ,
        g1Func_highMarginBarrier hδ hσ hη hγ⟩)
    ((g1Func_highMarginSingularBarrier hδ hσ hη).symm ▸ (l2 hδ hσ hη).2.2.1)

/-- Limit `\lim_{\gamma \uparrow \infty} \delta \lambda_\gamma / (\gamma + \delta) = 0`
(`\eqref{eq3.16}`). -/
theorem tendsto_delta_mul_lambdaGamma_div {δ σ η : ℝ} (hσ : 0 < σ) :
    Tendsto (fun γ : ℝ ↦ δ * lambdaGamma δ σ η γ / (γ + δ)) atTop (𝓝 0) := by
  simpa [mul_div_assoc'] using
    (tendsto_const_nhds (x := δ)).mul (tendsto_lambdaGamma_div_add (δ := δ) (η := η) hσ)

/-- Limit `\lim_{\gamma \uparrow \infty} (\gamma / (\gamma + \delta)) (1 - \eta \lambda_\gamma /
(\gamma + \delta)) = 1` (`\eqref{eq3.16}`). -/
theorem tendsto_gamma_div_one_sub_eta_lambdaGamma {δ σ η : ℝ} (hσ : 0 < σ) :
    Tendsto (fun γ : ℝ ↦ (γ / (γ + δ)) * (1 - η * lambdaGamma δ σ η γ / (γ + δ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun γ : ℝ ↦ η * lambdaGamma δ σ η γ / (γ + δ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc'] using
      (tendsto_const_nhds (x := η)).mul (tendsto_lambdaGamma_div_add (δ := δ) (η := η) hσ)
  simpa using (tendsto_div_add_atTop δ).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)

/-- Limit `\lim_{\gamma \uparrow \infty} c_{1,1}(b_\gamma) = 1 / h'_1(b_\infty)`
(`\eqref{eq3.10}`). -/
theorem tendsto_c11Coeff_highMarginBarrier {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    Tendsto (fun γ ↦ c11Coeff δ σ η γ (highMarginBarrier δ σ η γ)) atTop
      (𝓝 (1 / deriv (h1Func δ σ η) (highMarginSingularBarrier δ σ η))) := by
  set bInf := highMarginSingularBarrier δ σ η; have hb := tendsto_highMarginBarrier_atTop hδ hσ hη
  have hcont_dh : Continuous (deriv (h1Func δ σ η)) := by
    rw [show deriv (h1Func δ σ η) = _ from funext fun x ↦ (hasDerivAt_h1Func_local δ σ η x).deriv]
    simpa only [div_one] using continuous_sub_exp_div _ _ _ _ 1
  have hden := (hcont_dh.continuousAt.tendsto.comp hb).sub ((tendsto_delta_mul_lambdaGamma_div
    (δ := δ) (η := η) hσ).mul ((continuous_h1Func_local δ σ η).continuousAt.tendsto.comp hb))
  rw [zero_mul, sub_zero] at hden; simp_rw [c11Coeff_def]
  exact (tendsto_gamma_div_one_sub_eta_lambdaGamma hσ).div hden
    (deriv_h1Func_pos_local hδ hσ hη bInf).ne'

/-- Limit `\lim_{\gamma \uparrow \infty} c_{1,2}(b_\gamma) = 0` (`\eqref{eq3.10}`). -/
theorem tendsto_c12Coeff_highMarginBarrier {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    Tendsto (fun γ ↦ c12Coeff δ σ η γ (highMarginBarrier δ σ η γ)) atTop (𝓝 0) := by
  have hh := (continuous_h1Func_local δ σ η).continuousAt.tendsto.comp
    (tendsto_highMarginBarrier_atTop hδ hσ hη)
  have h2 : Tendsto (fun γ : ℝ ↦ γ * η / (γ + δ)) atTop (𝓝 η) := by
    simpa [div_mul_eq_mul_div] using (tendsto_div_add_atTop δ).mul_const η
  simp_rw [c12Coeff_def]
  simpa only [Function.comp_def, one_div, mul_assoc, mul_sub, mul_one, mul_zero, zero_mul,
    sub_self] using (tendsto_one_div_add_atTop δ).mul ((((tendsto_const_nhds (x := δ)).mul
      (tendsto_c11Coeff_highMarginBarrier hδ hσ hη)).mul hh).sub h2)

/-- Singular-control limiting value function `v_{b_\infty}(x)` in `\eqref{opt_sin_1}` for
`\mu \ge 2\eta`. -/
def highMarginSingularSol (δ σ η x : ℝ) : ℝ := let bInf := highMarginSingularBarrier δ σ η
  if x ≤ 0 then 0 else if x < bInf then h1Func δ σ η x / deriv (h1Func δ σ η) bInf
  else x - bInf + h1Func δ σ η bInf / deriv (h1Func δ σ η) bInf
/-- Definitional unfolding lemma for `highMarginSingularSol`. -/
theorem highMarginSingularSol_def : highMarginSingularSol = fun δ σ η x ↦
    let bInf := highMarginSingularBarrier δ σ η
    if x ≤ 0 then 0 else if x < bInf then h1Func δ σ η x / deriv (h1Func δ σ η) bInf
    else x - bInf + h1Func δ σ η bInf / deriv (h1Func δ σ η) bInf := by rfl
@[simp] theorem highMarginSingularSol_apply (δ σ η x : ℝ) :
    highMarginSingularSol δ σ η x = let bInf := highMarginSingularBarrier δ σ η
      if x ≤ 0 then 0 else if x < bInf then h1Func δ σ η x / deriv (h1Func δ σ η) bInf
      else x - bInf + h1Func δ σ η bInf / deriv (h1Func δ σ η) bInf := by rfl

/-- Pointwise convergence `v_{\gamma, b_\gamma}(x) \to v_{b_\infty}(x)` as
`\gamma \uparrow \infty` for every `x \ge 0` (`\eqref{opt_sin_1}`). -/
theorem tendsto_highMarginSol_atTop {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    ∀ x ≥ 0, Tendsto (fun γ ↦ highMarginSol δ σ η γ (highMarginBarrier δ σ η γ) x)
      atTop (𝓝 (highMarginSingularSol δ σ η x)) := by
  intro x hx; set bInf := highMarginSingularBarrier δ σ η; set g0 := gamma0Threshold δ σ η
  have hb := tendsto_highMarginBarrier_atTop hδ hσ hη
  have hc11 := tendsto_c11Coeff_highMarginBarrier hδ hσ hη
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [highMarginSingularSol_apply, ite_eq_left le_rfl]; exact tendsto_const_nhds.congr'
      ((eventually_gt_atTop g0).mono fun γ hγ ↦ by dsimp only; rw [highMarginSol_def,
        ite_eq_left (highMarginBarrier_pos hδ hσ hη hγ), h1Func_def]; simp)
  · by_cases hxb : x < bInf
    · rw [highMarginSingularSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_left hxb]
      simpa only [bInf, one_div_mul_eq_div] using (hc11.mul tendsto_const_nhds).congr'
        (Eventually.mono (hb.eventually (Ioi_mem_nhds hxb)) fun γ (hγ : x < _) ↦ by
          rw [highMarginSol_def, ite_eq_left hγ])
    · rw [highMarginSingularSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_right hxb]
      have hx_ge := not_lt.mp hxb
      have hterm1 := tendsto_exp_decay_mul_zero (tendsto_c12Coeff_highMarginBarrier hδ hσ hη)
        ((eventually_gt_atTop g0).mono fun γ hγ ↦
          (lambdaGamma_neg hδ.le hσ hη ((l2 hδ hσ hη).2.2.2.2.2.1.trans hγ)).le)
        ((eventually_gt_atTop g0).mono fun γ hγ ↦
          sub_nonneg.mpr ((highMarginBarrier_lt_singular hδ hσ hη hγ).le.trans hx_ge))
      have hlim := hterm1.add ((tendsto_div_add_atTop δ).mul ((((tendsto_const_nhds (x := x)).sub
        hb).add (hc11.mul ((continuous_h1Func_local δ σ η).continuousAt.tendsto.comp hb))).add
        ((tendsto_const_nhds (x := η)).mul (tendsto_one_div_add_atTop δ))))
      simp only [Function.comp_def, one_mul, add_zero, zero_add, one_div_mul_eq_div,
        mul_zero] at hlim
      exact hlim.congr' ((eventually_gt_atTop g0).mono fun γ hγ ↦ by
        dsimp only; rw [highMarginSol_def, ite_eq_right (not_lt_of_gt
          ((highMarginBarrier_lt_singular hδ hσ hη hγ).trans_le hx_ge)), mul_one_div])

end HighMarginAsymptotics

/-! ### Part B: Cheap Reinsurance Asymptotics (`\eta = \mu`, Section 4.2) -/

section CheapAsymptotics

private lemma hasDerivAt_h3Func_local (δ σ μ x : ℝ) :
    HasDerivAt (h3Func δ σ μ) ((aBar1Cheap δ σ μ * thetaPosCheap δ σ μ *
      Real.exp (thetaPosCheap δ σ μ * x) - aBar2Cheap δ σ μ * thetaNegCheap δ σ μ *
      Real.exp (thetaNegCheap δ σ μ * x)) / (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ)) x := by
  rw [show h3Func δ σ μ = _ from funext (h3Func_def δ σ μ)]
  exact (((hasDerivAt_exp_mul _ x).const_mul _).sub
    ((hasDerivAt_exp_mul _ x).const_mul _)).div_const _ |>.congr_deriv (by ring)

private lemma continuous_h3Func_local (δ σ μ : ℝ) : Continuous (h3Func δ σ μ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_h3Func_local δ σ μ x).continuousAt

private lemma continuous_deriv_h3Func_local (δ σ μ : ℝ) : Continuous (deriv (h3Func δ σ μ)) := by
  rw [show deriv (h3Func δ σ μ) = _ from funext fun x ↦ (hasDerivAt_h3Func_local δ σ μ x).deriv]
  exact continuous_sub_exp_div _ _ _ _ _

private lemma thetaPosCheap_quad_local {δ σ : ℝ} (μ : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) :
    (1 / 2) * σ ^ 2 * (thetaPosCheap δ σ μ) ^ 2 + μ * thetaPosCheap δ σ μ - δ = 0 := by
  rw [thetaPosCheap_def]; have hsq := Real.sq_sqrt (by positivity : 0 ≤ μ ^ 2 + 2 * σ ^ 2 * δ)
  field_simp [hσ.ne']; nlinarith

private lemma aBar1Cheap_pos_local {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    0 < aBar1Cheap δ σ μ := by
  have hη := etaBar_pos hσ hμ; have hx := xHatCheap_pos hδ hσ hμ; rw [aBar1Cheap_def]
  linarith [mul_pos (neg_pos.mpr (thetaNegCheap_neg δ hσ hμ)) (Real.rpow_pos_of_pos hx
    (δ * etaBar σ μ / (1 + δ * etaBar σ μ))), show 0 < (δ * etaBar σ μ /
      (1 + δ * etaBar σ μ)) * (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) by positivity]

private lemma aBar2Cheap_pos_local {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    0 < aBar2Cheap δ σ μ := by
  have hη := etaBar_pos hσ hμ; have hx := xHatCheap_pos hδ hσ hμ
  have htp := thetaPosCheap_pos hδ hσ hμ; have hden : 0 < 1 + δ * etaBar σ μ := by positivity
  have hpow : (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) =
      (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) * xHatCheap δ σ μ := by
    rw [← Real.rpow_add_one hx.ne']; congr 1; field_simp [hden.ne']; ring
  have hsub : thetaPosCheap δ σ μ * xHatCheap δ σ μ < δ * etaBar σ μ / (1 + δ * etaBar σ μ) := by
    have : μ * thetaPosCheap δ σ μ < δ := by linarith [thetaPosCheap_quad_local μ hδ hσ,
      show 0 < (1 / 2) * σ ^ 2 * (thetaPosCheap δ σ μ) ^ 2 by positivity]
    rw [xHatCheap_def, mul_div_assoc', div_lt_div_iff₀ (mul_pos hμ hden) hden, etaBar_def]
    field_simp [hμ.ne']; nlinarith [mul_pos (sq_pos_of_pos hσ) (mul_pos hμ hden)]
  rw [aBar2Cheap_def, hpow]; nlinarith [Real.rpow_pos_of_pos hx (-1 / (1 + δ * etaBar σ μ))]

private lemma deriv_h3Func_pos_local {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (x : ℝ) : 0 < deriv (h3Func δ σ μ) x := by
  have htp := thetaPosCheap_pos hδ hσ hμ; have htn := thetaNegCheap_neg δ hσ hμ
  rw [(hasDerivAt_h3Func_local δ σ μ x).deriv]
  exact div_pos (sub_pos.mpr (lt_trans (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (aBar2Cheap_pos_local hδ hσ hμ) htn) (Real.exp_pos _)) (mul_pos (mul_pos
    (aBar1Cheap_pos_local hδ hσ hμ) htp) (Real.exp_pos _)))) (sub_pos.mpr (htn.trans htp))

private lemma h3Func_zero_local {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    h3Func δ σ μ 0 = (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) := by
  have hdiff := (sub_pos.mpr ((thetaNegCheap_neg δ hσ hμ).trans (thetaPosCheap_pos hδ hσ hμ))).ne'
  rw [h3Func_def, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one,
    aBar1Cheap_def, aBar2Cheap_def]; field_simp [hdiff]; ring

private lemma g4Func_zero_local {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    g4Func δ σ μ 0 = μ / (2 * δ) := by
  have hc : Continuous (g4Func δ σ μ) := by
    rw [show g4Func δ σ μ = _ from funext (g4Func_def δ σ μ)]
    exact (continuous_h3Func_local δ σ μ).div (continuous_deriv_h3Func_local δ σ μ)
      fun b ↦ (deriv_h3Func_pos_local hδ hσ hμ b).ne'
  exact tendsto_nhds_unique (hc.continuousWithinAt (s := Set.Ioi 0)) (l3_1 hδ hσ hμ).2.1

private lemma strictMono_g4Func_Ici {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    StrictMonoOn (g4Func δ σ μ) (Set.Ici 0) := strictMonoOn_Ici_of_Ioi (l3_1 hδ hσ hμ).1
  (by simpa [g4Func_zero_local hδ hσ hμ] using (l3_1 hδ hσ hμ).2.1)

private lemma continuousOn_f1Cheap {δ σ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) :
    ContinuousOn (f1Cheap δ σ μ) (Set.Ioi 0) :=
  (continuousOn_f1_core hδ hμ).congr fun _ _ ↦ f1Cheap_def _ _ _ _

private lemma f1Cheap_lt_div_local {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) : f1Cheap δ σ μ γ < μ / δ := by
  rw [f1Cheap_def]; have h1 : μ * γ / (δ * (δ + γ)) < μ / δ := by
    rw [div_lt_div_iff₀ (mul_pos hδ (add_pos hδ hγ)) hδ]; nlinarith [mul_pos hμ (sq_pos_of_pos hδ)]
  linarith [show 0 < σ ^ 2 / (μ + Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))) by positivity]

private lemma continuous_lambdaGammaCheap (δ σ μ : ℝ) : Continuous (lambdaGammaCheap δ σ μ) := by
  rw [show lambdaGammaCheap δ σ μ = _ from funext (lambdaGammaCheap_def δ σ μ)]
  exact (continuous_const.sub ((continuous_const.add
    (continuous_const.mul (continuous_const.add continuous_id))).sqrt)).div_const _

/-- Optimal high-`\gamma` cheap-reinsurance barrier
`b_\gamma = \hat{x} + g_4^{-1}(f_1(\gamma))`. -/
def cheapHighBarrier (δ σ μ γ : ℝ) : ℝ := xHatCheap δ σ μ + g4Inv δ σ μ (f1Cheap δ σ μ γ)
/-- Definitional unfolding lemma for `cheapHighBarrier`. -/
theorem cheapHighBarrier_def : cheapHighBarrier = fun δ σ μ γ ↦
    xHatCheap δ σ μ + g4Inv δ σ μ (f1Cheap δ σ μ γ) := by rfl
@[simp] theorem cheapHighBarrier_apply (δ σ μ γ : ℝ) :
    cheapHighBarrier δ σ μ γ = xHatCheap δ σ μ + g4Inv δ σ μ (f1Cheap δ σ μ γ) := by rfl

private lemma f1Cheap_mem_g4_range {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : gamma1BarThreshold δ σ μ < γ) :
    f1Cheap δ σ μ γ ∈ Set.Ioo (μ / (2 * δ)) (1 / thetaPosCheap δ σ μ) := by
  have hγ1 := gamma1BarThreshold_pos_local hδ hσ hμ; have htp := thetaPosCheap_pos hδ hσ hμ
  have hdiv_lt : μ / δ < 1 / thetaPosCheap δ σ μ := by
    rw [div_lt_div_iff₀ hδ htp, one_mul]; linarith [thetaPosCheap_quad_local μ hδ hσ,
      show 0 < (1 / 2) * σ ^ 2 * (thetaPosCheap δ σ μ) ^ 2 by positivity]
  exact ⟨f1Cheap_gamma1BarThreshold hδ hσ hμ ▸ strictMonoOn_f1Cheap hδ hσ hμ hγ1 (hγ1.trans hγ)
    hγ, (f1Cheap_lt_div_local hδ hσ hμ (hγ1.trans hγ)).trans hdiv_lt⟩

/-- Continuity of the optimal cheap-reinsurance barrier `\gamma \mapsto b_\gamma` on
`(\bar{\gamma}_1, \infty)`. -/
theorem continuousOn_cheapHighBarrier {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    ContinuousOn (cheapHighBarrier δ σ μ) (Set.Ioi (gamma1BarThreshold δ σ μ)) :=
  (continuousOn_const.add (continuousOn_inv_of (strictMono_g4Func_Ici hδ hσ hμ)
    ((continuousOn_f1Cheap hδ hμ).mono fun _ hγ ↦
      (gamma1BarThreshold_pos_local hδ hσ hμ).trans hγ) isOpen_Ioi
    (fun _ hγ ↦ f1Cheap_mem_g4_range hδ hσ hμ hγ)
    fun _ hy ↦ g4Inv_spec hδ hσ hμ hy)).congr fun γ _ ↦ (cheapHighBarrier_apply _ _ _ γ).symm

/-- Strict monotonicity of `\gamma \mapsto b_\gamma` on `(\bar{\gamma}_1, \infty)`. -/
theorem strictMonoOn_cheapHighBarrier {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    StrictMonoOn (cheapHighBarrier δ σ μ) (Set.Ioi (gamma1BarThreshold δ σ μ)) := by
  have hγ1 := gamma1BarThreshold_pos_local hδ hσ hμ
  have hmono := strictMonoOn_inv_of (s := Set.Ioi (gamma1BarThreshold δ σ μ))
    (strictMono_g4Func_Ici hδ hσ hμ) (fun _ h₁ _ h₂ hlt ↦ strictMonoOn_f1Cheap hδ hσ hμ
      (hγ1.trans h₁) (hγ1.trans h₂) hlt) fun _ hγ ↦ g4Inv_spec hδ hσ hμ
      (f1Cheap_mem_g4_range hδ hσ hμ hγ)
  exact fun _ h₁ _ h₂ hlt ↦ by
    rw [cheapHighBarrier_apply, cheapHighBarrier_apply]; linarith [hmono h₁ h₂ hlt]

/-- Right limit `\lim_{\gamma \downarrow \bar{\gamma}_1} b_\gamma = \hat{x}`. -/
theorem tendsto_cheapHighBarrier_gamma1Bar {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    Tendsto (cheapHighBarrier δ σ μ) (𝓝[>] (gamma1BarThreshold δ σ μ)) (𝓝 (xHatCheap δ σ μ)) := by
  have hf_tend : Tendsto (f1Cheap δ σ μ) (𝓝[>] (gamma1BarThreshold δ σ μ))
      (𝓝 (g4Func δ σ μ 0)) := by
    rw [g4Func_zero_local hδ hσ hμ, ← f1Cheap_gamma1BarThreshold hδ hσ hμ]
    exact ((continuousOn_f1Cheap hδ hμ).continuousAt (isOpen_Ioi.mem_nhds
      (gamma1BarThreshold_pos_local hδ hσ hμ))).tendsto.mono_left nhdsWithin_le_nhds
  have h0 := tendsto_inv_right_of_strictMono (strictMono_g4Func_Ici hδ hσ hμ) hf_tend
    (eventually_nhdsWithin_of_forall fun _ hγ ↦
      g4Inv_spec hδ hσ hμ (f1Cheap_mem_g4_range hδ hσ hμ hγ))
  exact (by simpa only [add_zero] using (tendsto_const_nhds (x := xHatCheap δ σ μ)).add h0
    |>.congr fun _ ↦ (cheapHighBarrier_apply _ _ _ _).symm)

/-- Singular-control limiting barrier
`b_\infty = \hat{x} + g_4^{-1}(\mu / \delta)` in the cheap-reinsurance regime (L999). -/
def cheapSingularBarrier (δ σ μ : ℝ) : ℝ :=
  xHatCheap δ σ μ + (1 / (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ)) *
    Real.log ((aBar2Cheap δ σ μ * (δ - μ * thetaNegCheap δ σ μ)) /
      (aBar1Cheap δ σ μ * (δ - μ * thetaPosCheap δ σ μ)))
/-- Definitional unfolding lemma for `cheapSingularBarrier`. -/
theorem cheapSingularBarrier_def : cheapSingularBarrier = fun δ σ μ ↦
    xHatCheap δ σ μ + (1 / (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ)) *
      Real.log ((aBar2Cheap δ σ μ * (δ - μ * thetaNegCheap δ σ μ)) /
        (aBar1Cheap δ σ μ * (δ - μ * thetaPosCheap δ σ μ))) := by rfl
@[simp] theorem cheapSingularBarrier_apply (δ σ μ : ℝ) :
    cheapSingularBarrier δ σ μ = xHatCheap δ σ μ + (1 / (thetaPosCheap δ σ μ -
      thetaNegCheap δ σ μ)) * Real.log ((aBar2Cheap δ σ μ * (δ - μ * thetaNegCheap δ σ μ)) /
        (aBar1Cheap δ σ μ * (δ - μ * thetaPosCheap δ σ μ))) := by rfl

private lemma delta_sub_mu_thetaPosCheap_pos {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    0 < δ - μ * thetaPosCheap δ σ μ := by
  have := thetaPosCheap_pos hδ hσ hμ; linarith [thetaPosCheap_quad_local μ hδ hσ,
    show 0 < (1 / 2) * σ ^ 2 * (thetaPosCheap δ σ μ) ^ 2 by positivity]

/-- Strict ordering `\hat{x} < b_\infty` for cheap reinsurance. -/
theorem cheapSingularBarrier_gt_xHat {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    xHatCheap δ σ μ < cheapSingularBarrier δ σ μ := by
  have ha1 := aBar1Cheap_pos_local hδ hσ hμ; have htp := thetaPosCheap_pos hδ hσ hμ
  have htn := thetaNegCheap_neg δ hσ hμ; have hden := delta_sub_mu_thetaPosCheap_pos hδ hσ hμ
  have hdiff : 0 < thetaPosCheap δ σ μ - thetaNegCheap δ σ μ := sub_pos.mpr (htn.trans htp)
  have h0_lt : δ * h3Func δ σ μ 0 - μ * deriv (h3Func δ σ μ) 0 < 0 := by
    have hd0 := deriv_h3Func_pos_local hδ hσ hμ 0
    have hh0 := (div_eq_iff hd0.ne').mp (by rw [← g4Func_def, g4Func_zero_local hδ hσ hμ])
    rw [hh0, show δ * ((μ / (2 * δ)) * deriv (h3Func δ σ μ) 0) =
      (1 / 2) * μ * deriv (h3Func δ σ μ) 0 by field_simp [hδ.ne']]; linarith [mul_pos hμ hd0]
  have hratio_gt : 1 < (aBar2Cheap δ σ μ * (δ - μ * thetaNegCheap δ σ μ)) /
      (aBar1Cheap δ σ μ * (δ - μ * thetaPosCheap δ σ μ)) := by
    rw [h3Func_def, (hasDerivAt_h3Func_local δ σ μ 0).deriv] at h0_lt
    simp only [mul_zero, Real.exp_zero, mul_one] at h0_lt
    have hmul := mul_neg_of_neg_of_pos h0_lt hdiff; field_simp [hdiff.ne'] at hmul
    rw [one_lt_div (mul_pos ha1 hden)]; linarith
  rw [cheapSingularBarrier_apply]
  exact lt_add_of_pos_right _ (mul_pos (one_div_pos.mpr hdiff) (Real.log_pos hratio_gt))

/-- Smooth-fit evaluation `g_4(b_\infty - \hat{x}) = \mu / \delta`. -/
theorem g4Func_cheapSingularBarrier {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    g4Func δ σ μ (cheapSingularBarrier δ σ μ - xHatCheap δ σ μ) = μ / δ := by
  have htp := thetaPosCheap_pos hδ hσ hμ; have htn := thetaNegCheap_neg δ hσ hμ
  rw [g4Func_def, h3Func_def, (hasDerivAt_h3Func_local δ σ μ _).deriv,
    div_div_div_cancel_right₀ (sub_pos.mpr (htn.trans htp)).ne']
  exact ratio_exp_eval (aBar1Cheap_pos_local hδ hσ hμ) (aBar2Cheap_pos_local hδ hσ hμ)
    (htn.trans htp) hδ (delta_sub_mu_thetaPosCheap_pos hδ hσ hμ)
    (by linarith [mul_neg_of_pos_of_neg hμ htn]) (by simp)

private lemma cheapHighBarrier_lt_singular {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : gamma1BarThreshold δ σ μ < γ) :
    cheapHighBarrier δ σ μ γ < cheapSingularBarrier δ σ μ := by
  have hs := g4Inv_spec hδ hσ hμ (f1Cheap_mem_g4_range hδ hσ hμ hγ)
  have hu := sub_pos.mpr (cheapSingularBarrier_gt_xHat hδ hσ hμ)
  rw [cheapHighBarrier_apply]; by_contra hle; push Not at hle
  have h1 := (l3_1 hδ hσ hμ).1.monotoneOn hu hs.1 (by linarith)
  rw [hs.2, g4Func_cheapSingularBarrier hδ hσ hμ] at h1
  linarith [f1Cheap_lt_div_local hδ hσ hμ ((gamma1BarThreshold_pos_local hδ hσ hμ).trans hγ)]

/-- Convergence `\lim_{\gamma \uparrow \infty} b_\gamma = b_\infty` in cheap reinsurance. -/
theorem tendsto_cheapHighBarrier_atTop {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    Tendsto (cheapHighBarrier δ σ μ) atTop (𝓝 (cheapSingularBarrier δ σ μ)) := by
  set uInf := cheapSingularBarrier δ σ μ - xHatCheap δ σ μ
  have hf1_top : Tendsto (f1Cheap δ σ μ) atTop (𝓝 (μ / δ)) := by
    have hev : f1Cheap δ σ μ =ᶠ[atTop] fun γ ↦ (μ / δ) * (γ / (γ + δ)) -
        σ ^ 2 / (μ + Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))) := (eventually_gt_atTop 0).mono
      fun γ hγ ↦ by rw [f1Cheap_def]; field_simp [hδ.ne', (add_pos hδ hγ).ne']; ring
    rw [tendsto_congr' hev]; simpa using ((tendsto_const_nhds (x := μ / δ)).mul
      (tendsto_div_add_atTop δ)).sub ((tendsto_const_nhds (x := σ ^ 2)).div_atTop
      ((tendsto_const_nhds (x := μ)).add_atTop (Real.tendsto_sqrt_atTop.comp
      ((tendsto_const_nhds (x := μ ^ 2)).add_atTop (Tendsto.const_mul_atTop
        (by positivity : 0 < 2 * σ ^ 2) ((tendsto_const_nhds (x := δ)).add_atTop tendsto_id))))))
  have h0 := tendsto_inv_atTop_of_strictMono (strictMono_g4Func_Ici hδ hσ hμ)
    (sub_pos.mpr (cheapSingularBarrier_gt_xHat hδ hσ hμ))
    ((eventually_gt_atTop (gamma1BarThreshold δ σ μ)).mono fun γ hγ ↦ by
      have hs := g4Inv_spec hδ hσ hμ (f1Cheap_mem_g4_range hδ hσ hμ hγ)
      have hlt := cheapHighBarrier_lt_singular hδ hσ hμ hγ; rw [cheapHighBarrier_apply] at hlt
      exact ⟨hs.1, by linarith, hs.2⟩)
    (by rwa [g4Func_cheapSingularBarrier hδ hσ hμ])
  have hlim := (tendsto_const_nhds (x := xHatCheap δ σ μ)).add h0
  rw [add_sub_cancel] at hlim; exact hlim.congr fun _ ↦ (cheapHighBarrier_apply _ _ _ _).symm

/-- Limit `\lim_{\gamma \uparrow \infty} c_{4,1}(b_\gamma) = 1 / h'_3(b_\infty - \hat{x})`. -/
theorem tendsto_c41Coeff_cheapHighBarrier {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    Tendsto (fun γ ↦ c41Coeff δ σ μ γ (cheapHighBarrier δ σ μ γ)) atTop
      (𝓝 (1 / deriv (h3Func δ σ μ) (cheapSingularBarrier δ σ μ - xHatCheap δ σ μ))) := by
  set uInf := cheapSingularBarrier δ σ μ - xHatCheap δ σ μ
  have hu := (tendsto_cheapHighBarrier_atTop hδ hσ hμ).sub_const (xHatCheap δ σ μ)
  have hlam : Tendsto (fun γ ↦ lambdaGammaCheap δ σ μ γ / (γ + δ)) atTop (𝓝 0) := by
    simpa [lambdaGammaCheap_def, lambdaGamma_def] using tendsto_lambdaGamma_div_add (η := μ) hσ
  have hnum_sub : Tendsto (fun γ : ℝ ↦ μ * γ * lambdaGammaCheap δ σ μ γ / (δ + γ) ^ 2)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = μ * 1 * 0 by ring]
    exact (((tendsto_const_nhds (x := μ)).mul (tendsto_div_add_atTop δ)).mul hlam).congr'
      ((eventually_gt_atTop (-δ)).mono fun γ hγ ↦ by
        dsimp only; rw [add_comm δ γ]; field_simp [(by linarith : γ + δ ≠ 0)])
  have hmul : Tendsto (fun γ ↦ lambdaGammaCheap δ σ μ γ * δ / (γ + δ)) atTop (𝓝 0) := by
    simpa [mul_comm, mul_div_assoc'] using (tendsto_const_nhds (x := δ)).mul hlam
  have hden := ((continuous_deriv_h3Func_local δ σ μ).continuousAt.tendsto.comp hu).sub
    (hmul.mul ((continuous_h3Func_local δ σ μ).continuousAt.tendsto.comp hu))
  have hnum := (tendsto_div_add_atTop δ).sub hnum_sub
  rw [zero_mul, sub_zero] at hden; rw [sub_zero] at hnum; simp_rw [c41Coeff_def]
  exact hnum.div hden (deriv_h3Func_pos_local hδ hσ hμ uInf).ne'

/-- Limit `\lim_{\gamma \uparrow \infty} c_{4,2}(b_\gamma) = 0`. -/
theorem tendsto_c42Coeff_cheapHighBarrier {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    Tendsto (fun γ ↦ c42Coeff δ σ μ γ (cheapHighBarrier δ σ μ γ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun γ : ℝ ↦ 1 / (δ + γ)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop δ).congr fun _ ↦ by rw [add_comm]
  have ht1 := (((tendsto_const_nhds (x := δ)).mul hinv).mul
    (tendsto_c41Coeff_cheapHighBarrier hδ hσ hμ)).mul ((continuous_h3Func_local δ σ
      μ).continuousAt.tendsto.comp ((tendsto_cheapHighBarrier_atTop hδ hσ hμ).sub_const
        (xHatCheap δ σ μ)))
  simp only [Function.comp_def, mul_one_div, mul_zero, zero_div, zero_mul] at ht1
  have ht2 : Tendsto (fun γ : ℝ ↦ μ * γ / (δ + γ) ^ 2) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = μ * 1 * 0 by ring]
    exact (((tendsto_const_nhds (x := μ)).mul (tendsto_div_add_atTop δ)).mul hinv).congr'
      ((eventually_gt_atTop 0).mono fun γ hγ ↦ by
        dsimp only; rw [add_comm γ δ]; field_simp [(by positivity : δ + γ ≠ 0)])
  simp_rw [c42Coeff_def]; simpa only [sub_zero] using ht1.sub ht2

/-- Singular-control limiting value function `v_{b_\infty}(x)` in `\eqref{v_inf2}` for cheap
reinsurance (`\eta = \mu`). -/
def cheapSingularSol (δ σ μ x : ℝ) : ℝ :=
  let xHat := xHatCheap δ σ μ; let bInf := cheapSingularBarrier δ σ μ
  let h3b := deriv (h3Func δ σ μ) (bInf - xHat)
  if x ≤ 0 then 0 else if x < xHat then x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) / h3b
  else if x < bInf then h3Func δ σ μ (x - xHat) / h3b
  else x - bInf + h3Func δ σ μ (bInf - xHat) / h3b
/-- Definitional unfolding lemma for `cheapSingularSol`. -/
theorem cheapSingularSol_def : cheapSingularSol = fun δ σ μ x ↦
    let xHat := xHatCheap δ σ μ; let bInf := cheapSingularBarrier δ σ μ
    let h3b := deriv (h3Func δ σ μ) (bInf - xHat)
    if x ≤ 0 then 0 else if x < xHat then x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) / h3b
    else if x < bInf then h3Func δ σ μ (x - xHat) / h3b
    else x - bInf + h3Func δ σ μ (bInf - xHat) / h3b := by rfl
@[simp] theorem cheapSingularSol_apply (δ σ μ x : ℝ) :
    cheapSingularSol δ σ μ x = let xHat := xHatCheap δ σ μ; let bInf := cheapSingularBarrier δ σ μ
      let h3b := deriv (h3Func δ σ μ) (bInf - xHat)
      if x ≤ 0 then 0 else if x < xHat then x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) / h3b
      else if x < bInf then h3Func δ σ μ (x - xHat) / h3b
      else x - bInf + h3Func δ σ μ (bInf - xHat) / h3b := by rfl

/-- Pointwise convergence `v_{\gamma, b_\gamma}(x) \to v_{b_\infty}(x)` as
`\gamma \uparrow \infty` for every `x \ge 0` (`\eqref{v_inf2}`). -/
theorem tendsto_cheapHighGammaSol_atTop {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    ∀ x ≥ 0, Tendsto (fun γ ↦ cheapHighGammaSol δ σ μ γ (cheapHighBarrier δ σ μ γ) x)
      atTop (𝓝 (cheapSingularSol δ σ μ x)) := by
  intro x hx; set xHat := xHatCheap δ σ μ; set bInf := cheapSingularBarrier δ σ μ
  set h3b := deriv (h3Func δ σ μ) (bInf - xHat); set g1 := gamma1BarThreshold δ σ μ
  have hxHat := xHatCheap_pos hδ hσ hμ; have hη := etaBar_pos hσ hμ
  have hb := tendsto_cheapHighBarrier_atTop hδ hσ hμ
  have hc41 := tendsto_c41Coeff_cheapHighBarrier hδ hσ hμ
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [cheapSingularSol_apply, ite_eq_left le_rfl]; exact tendsto_const_nhds.congr'
      (.of_forall fun γ ↦ by dsimp only; rw [cheapHighGammaSol_def, ite_eq_left hxHat,
        Real.zero_rpow (by positivity : δ * etaBar σ μ / (1 + δ * etaBar σ μ) ≠ 0), mul_zero])
  · by_cases hxxHat : x < xHat
    · rw [cheapSingularSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_left hxxHat]
      simpa only [bInf, xHat, h3b, one_div_mul_eq_div] using (hc41.mul tendsto_const_nhds).congr'
        (.of_forall fun γ ↦ by rw [cheapHighGammaSol_def, ite_eq_left hxxHat])
    · by_cases hxbInf : x < bInf
      · rw [cheapSingularSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_right hxxHat,
          ite_eq_left hxbInf]
        simpa only [bInf, xHat, h3b, one_div_mul_eq_div] using (hc41.mul tendsto_const_nhds).congr'
          (Eventually.mono (hb.eventually (Ioi_mem_nhds hxbInf)) fun γ (hγ : x < _) ↦ by
            rw [cheapHighGammaSol_def, ite_eq_right hxxHat, ite_eq_left hγ])
      · rw [cheapSingularSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_right hxxHat,
          ite_eq_right hxbInf]
        have hx_ge := not_lt.mp hxbInf
        have hterm1 := tendsto_exp_decay_mul_zero (tendsto_c42Coeff_cheapHighBarrier hδ hσ hμ)
          (.of_forall fun γ ↦ (lambdaGammaCheap_neg δ γ hσ hμ).le)
          ((eventually_gt_atTop g1).mono fun γ hγ ↦
            sub_nonneg.mpr ((cheapHighBarrier_lt_singular hδ hσ hμ hγ).le.trans hx_ge))
        have hlim := hterm1.add ((tendsto_div_add_atTop δ).mul ((((tendsto_const_nhds (x := x)).sub
          hb).add (hc41.mul ((continuous_h3Func_local δ σ μ).continuousAt.tendsto.comp
            (hb.sub_const xHat)))).add ((tendsto_const_nhds (x := μ)).mul
              (tendsto_one_div_add_atTop δ))))
        simp only [Function.comp_def, one_mul, add_zero, zero_add, one_div_mul_eq_div,
          mul_zero] at hlim
        exact hlim.congr' ((eventually_gt_atTop g1).mono fun γ hγ ↦ by
          dsimp only; rw [cheapHighGammaSol_def, ite_eq_right hxxHat, ite_eq_right (not_lt_of_gt
            ((cheapHighBarrier_lt_singular hδ hσ hμ hγ).trans_le hx_ge)), mul_one_div,
            add_comm γ δ])

/-! #### Critical Boundary `\gamma = \bar{\gamma}_1` and Two-Sided Convergence -/

/-- Critical cheap-reinsurance HJB value function `v_{\bar{\gamma}_1, \hat{x}}(x)`
at `\gamma = \bar{\gamma}_1` (repaired from L1018's printed `x - b` to `x - \hat{x}`). -/
def cheapCriticalSol (δ σ μ x : ℝ) : ℝ :=
  let xHat := xHatCheap δ σ μ; let g1 := gamma1BarThreshold δ σ μ
  let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
  if x ≤ 0 then 0 else if x < xHat then c41Coeff δ σ μ g1 xHat * x ^ p
  else c42Coeff δ σ μ g1 xHat * Real.exp (lambdaGammaCheap δ σ μ g1 * (x - xHat)) +
    (g1 / (g1 + δ)) * (x - xHat + c41Coeff δ σ μ g1 xHat * xHat ^ p + μ / (δ + g1))
/-- Definitional unfolding lemma for `cheapCriticalSol`. -/
theorem cheapCriticalSol_def : cheapCriticalSol = fun δ σ μ x ↦
    let xHat := xHatCheap δ σ μ; let g1 := gamma1BarThreshold δ σ μ
    let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
    if x ≤ 0 then 0 else if x < xHat then c41Coeff δ σ μ g1 xHat * x ^ p
    else c42Coeff δ σ μ g1 xHat * Real.exp (lambdaGammaCheap δ σ μ g1 * (x - xHat)) +
      (g1 / (g1 + δ)) * (x - xHat + c41Coeff δ σ μ g1 xHat * xHat ^ p + μ / (δ + g1)) := by rfl
@[simp] theorem cheapCriticalSol_apply (δ σ μ x : ℝ) :
    cheapCriticalSol δ σ μ x = let xHat := xHatCheap δ σ μ; let g1 := gamma1BarThreshold δ σ μ
      let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
      if x ≤ 0 then 0 else if x < xHat then c41Coeff δ σ μ g1 xHat * x ^ p
      else c42Coeff δ σ μ g1 xHat * Real.exp (lambdaGammaCheap δ σ μ g1 * (x - xHat)) +
        (g1 / (g1 + δ)) * (x - xHat + c41Coeff δ σ μ g1 xHat * xHat ^ p + μ / (δ + g1)) := by rfl

/-- Literal printed formula for `v_{\gamma, \hat{x}}` at L1014–1019 containing the typo `x - b` on
`(\hat{x}, \infty)`. -/
def cheapCriticalSolPrinted (δ σ μ b x : ℝ) : ℝ :=
  let xHat := xHatCheap δ σ μ; let g1 := gamma1BarThreshold δ σ μ
  let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
  if x ≤ 0 then 0 else if x < xHat then c41Coeff δ σ μ g1 xHat * x ^ p
  else c42Coeff δ σ μ g1 xHat * Real.exp (lambdaGammaCheap δ σ μ g1 * (x - xHat)) +
    (g1 / (g1 + δ)) * (x - b + c41Coeff δ σ μ g1 xHat * xHat ^ p + μ / (δ + g1))
/-- Definitional unfolding lemma for `cheapCriticalSolPrinted`. -/
theorem cheapCriticalSolPrinted_def : cheapCriticalSolPrinted = fun δ σ μ b x ↦
    let xHat := xHatCheap δ σ μ; let g1 := gamma1BarThreshold δ σ μ
    let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
    if x ≤ 0 then 0 else if x < xHat then c41Coeff δ σ μ g1 xHat * x ^ p
    else c42Coeff δ σ μ g1 xHat * Real.exp (lambdaGammaCheap δ σ μ g1 * (x - xHat)) +
      (g1 / (g1 + δ)) * (x - b + c41Coeff δ σ μ g1 xHat * xHat ^ p + μ / (δ + g1)) := by rfl
@[simp] theorem cheapCriticalSolPrinted_apply (δ σ μ b x : ℝ) :
    cheapCriticalSolPrinted δ σ μ b x = let xHat := xHatCheap δ σ μ
      let g1 := gamma1BarThreshold δ σ μ; let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
      if x ≤ 0 then 0 else if x < xHat then c41Coeff δ σ μ g1 xHat * x ^ p
      else c42Coeff δ σ μ g1 xHat * Real.exp (lambdaGammaCheap δ σ μ g1 * (x - xHat)) +
        (g1 / (g1 + δ)) * (x - b + c41Coeff δ σ μ g1 xHat * xHat ^ p + μ / (δ + g1)) := by rfl

/-- Explicit reciprocal identity for `\lambda_{\bar{\gamma}_1}` (L1023–1024):
`1 / \lambda_{\bar{\gamma}_1} = \mu / (2\delta) - \mu \bar{\gamma}_1 / (\delta(\delta +
\bar{\gamma}_1)) = -(\delta \sigma^2) / (\mu(\delta + \bar{\gamma}_1))`. -/
theorem inv_lambdaGammaCheap_gamma1Bar {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    1 / lambdaGammaCheap δ σ μ (gamma1BarThreshold δ σ μ) =
      μ / (2 * δ) - μ * gamma1BarThreshold δ σ μ / (δ * (δ + gamma1BarThreshold δ σ μ)) ∧
    1 / lambdaGammaCheap δ σ μ (gamma1BarThreshold δ σ μ) =
      -(δ * σ ^ 2) / (μ * (δ + gamma1BarThreshold δ σ μ)) := by
  have hγ1 := gamma1BarThreshold_pos_local hδ hσ hμ
  have hlam := (lambdaGammaCheap_neg δ (gamma1BarThreshold δ σ μ) hσ hμ).ne; refine ⟨?_, ?_⟩
  · rw [← f1Cheap_gamma1BarThreshold hδ hσ hμ, f1Cheap_eq hδ hσ hμ hγ1]
    field_simp [hδ.ne', hlam, (add_pos hδ hγ1).ne']; ring
  · have hrad : μ ^ 2 + 2 * σ ^ 2 * (δ + gamma1BarThreshold δ σ μ) =
        (μ + 2 * δ * σ ^ 2 / μ) ^ 2 := by rw [gamma1BarThreshold_def]; field_simp [hμ.ne']; ring
    rw [show lambdaGammaCheap δ σ μ (gamma1BarThreshold δ σ μ) =
        -(2 * (μ ^ 2 + δ * σ ^ 2)) / (μ * σ ^ 2) by
        rw [lambdaGammaCheap_def, hrad, Real.sqrt_sq (by positivity)]
        field_simp [hμ.ne', hσ.ne']; ring,
      show δ + gamma1BarThreshold δ σ μ = 2 * (μ ^ 2 + δ * σ ^ 2) * δ / μ ^ 2 by
        rw [gamma1BarThreshold_def]; field_simp [hμ.ne']; ring]
    field_simp [hδ.ne', hσ.ne', hμ.ne', (by positivity : 2 * (μ ^ 2 + δ * σ ^ 2) ≠ 0)]

private lemma alphaGammaCheap_gamma1Bar {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    alphaGammaCheap δ σ μ (gamma1BarThreshold δ σ μ) = 1 := by
  set g1 := gamma1BarThreshold δ σ μ
  rw [alphaGammaCheap_def, show μ / (σ ^ 2 * lambdaGammaCheap δ σ μ g1) = (μ / σ ^ 2) *
    (1 / lambdaGammaCheap δ σ μ g1) by ring, (inv_lambdaGammaCheap_gamma1Bar hδ hσ hμ).2]
  dsimp only [g1]; rw [gamma1BarThreshold_def]
  field_simp [hμ.ne', hσ.ne', hδ.ne', (by positivity : 2 * δ * σ ^ 2 / μ + μ ≠ 0),
    (by positivity : δ + δ / μ * (2 * δ * σ ^ 2 / μ + μ) ≠ 0)]; ring

/-- Closed-form evaluation `c_{4,1}(\hat{x}) = ((1 + \delta\bar{\eta}) / (\delta\bar{\eta}))
\hat{x}^{1 / (1 + \delta\bar{\eta})}` at `\gamma = \bar{\gamma}_1` (L1022–1023). -/
theorem c41Coeff_at_xHat {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    c41Coeff δ σ μ (gamma1BarThreshold δ σ μ) (xHatCheap δ σ μ) =
      ((1 + δ * etaBar σ μ) / (δ * etaBar σ μ)) *
        (xHatCheap δ σ μ) ^ (1 / (1 + δ * etaBar σ μ)) := by
  set xHat := xHatCheap δ σ μ; set g1 := gamma1BarThreshold δ σ μ
  have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ; have hx := xHatCheap_pos hδ hσ hμ
  have hlam := lambdaGammaCheap_neg δ g1 hσ hμ
  have hdiff := (sub_pos.mpr ((thetaNegCheap_neg δ hσ hμ).trans (thetaPosCheap_pos hδ hσ hμ))).ne'
  have hd0 : deriv (h3Func δ σ μ) 0 = (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
      xHat ^ (-1 / (1 + δ * etaBar σ μ)) := by
    rw [(hasDerivAt_h3Func_local δ σ μ 0).deriv, mul_zero, mul_zero, Real.exp_zero, mul_one,
      mul_one, aBar1Cheap_def, aBar2Cheap_def]; field_simp [hdiff]; ring
  have hh0 : h3Func δ σ μ 0 = (μ / (2 * δ)) * deriv (h3Func δ σ μ) 0 :=
    (div_eq_iff (deriv_h3Func_pos_local hδ hσ hμ 0).ne').mp
      (by rw [← g4Func_def, g4Func_zero_local hδ hσ hμ])
  have hnum_pos : 0 < g1 / (g1 + δ) - μ * g1 * lambdaGammaCheap δ σ μ g1 / (δ + g1) ^ 2 := by
    linarith [div_pos hg1 (add_pos hg1 hδ), div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hμ hg1) hlam) (sq_pos_of_pos (add_pos hδ hg1))]
  have hden_eq : deriv (h3Func δ σ μ) (xHat - xHat) - (lambdaGammaCheap δ σ μ g1 * δ / (g1 + δ)) *
      h3Func δ σ μ (xHat - xHat) = deriv (h3Func δ σ μ) 0 *
        (g1 / (g1 + δ) - μ * g1 * lambdaGammaCheap δ σ μ g1 / (δ + g1) ^ 2) := by
    have h1 : μ / (2 * δ) = 1 / lambdaGammaCheap δ σ μ g1 + μ * g1 / (δ * (δ + g1)) := by
      linarith [(inv_lambdaGammaCheap_gamma1Bar hδ hσ hμ).1]
    rw [sub_self, hh0, h1, add_comm g1 δ]; dsimp only [g1] at *
    field_simp [hδ.ne', hlam.ne, (add_pos hδ hg1).ne']; ring
  rw [c41Coeff_def, hden_eq, div_mul_cancel_right₀ hnum_pos.ne', hd0]; dsimp only [xHat]
  rw [mul_inv_rev, inv_div, ← Real.rpow_neg hx.le, neg_div, neg_neg, mul_comm]

private lemma cheapCriticalSol_eq_left_eval {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    let xHat := xHatCheap δ σ μ; let g1 := gamma1BarThreshold δ σ μ
    let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
    c41Coeff δ σ μ g1 xHat * xHat ^ p = μ / (2 * δ) ∧
    c41Coeff δ σ μ g1 xHat * p * xHat ^ (p - 1) = 1 ∧
    c41Coeff δ σ μ g1 xHat * p * (p - 1) * xHat ^ (p - 2) = -μ / σ ^ 2 := by
  set xHat := xHatCheap δ σ μ; set g1 := gamma1BarThreshold δ σ μ
  set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ); have hx := xHatCheap_pos hδ hσ hμ
  have hη := etaBar_pos hσ hμ; have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  have hc41 := c41Coeff_at_xHat hδ hσ hμ
  have hp1 : p - 1 = -1 / (1 + δ * etaBar σ μ) := by dsimp only [p]; field_simp [hden]; ring
  have h1 : c41Coeff δ σ μ g1 xHat * xHat ^ p = μ / (2 * δ) := by
    rw [hc41, mul_assoc, ← Real.rpow_add hx, show 1 / (1 + δ * etaBar σ μ) + p = 1 by
      dsimp only [p]; field_simp [hden], Real.rpow_one, xHatCheap_def, etaBar_def]
    field_simp [hδ.ne', hσ.ne', hμ.ne', hden]
  have h2 : c41Coeff δ σ μ g1 xHat * p * xHat ^ (p - 1) = 1 := by
    rw [hc41, hp1, mul_assoc _ _ (xHat ^ (-1 / (1 + δ * etaBar σ μ))), mul_comm p, ← mul_assoc,
      mul_assoc _ (xHat ^ (1 / (1 + δ * etaBar σ μ))), ← Real.rpow_add hx,
      show 1 / (1 + δ * etaBar σ μ) + -1 / (1 + δ * etaBar σ μ) = 0 by ring, Real.rpow_zero,
      mul_one]; dsimp only [p]; field_simp [hδ.ne', hη.ne', hden]
  refine ⟨h1, h2, ?_⟩; rw [show xHat ^ (p - 2) = xHat ^ (p - 1) / xHat by
    rw [eq_div_iff hx.ne', ← Real.rpow_add_one hx.ne']; congr 1; ring,
    show c41Coeff δ σ μ g1 xHat * p * (p - 1) * (xHat ^ (p - 1) / xHat) =
      (c41Coeff δ σ μ g1 xHat * p * xHat ^ (p - 1)) * ((p - 1) / xHat) by ring, h2, one_mul, hp1]
  dsimp only [xHat]; rw [xHatCheap_def]; field_simp [hσ.ne', hμ.ne', hden]

/-- Coincidence `c_{4,2}(\hat{x}) = c_{3,2}(\alpha_{\bar{\gamma}_1}) = c_{3,2}(1)` at
`\gamma = \bar{\gamma}_1` (L1024). -/
theorem c42Coeff_at_xHat {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    c42Coeff δ σ μ (gamma1BarThreshold δ σ μ) (xHatCheap δ σ μ) =
      c32CheapCoeff δ σ μ (gamma1BarThreshold δ σ μ) := by
  set xHat := xHatCheap δ σ μ; set g1 := gamma1BarThreshold δ σ μ
  have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ
  have hc41_h3 : c41Coeff δ σ μ g1 xHat * h3Func δ σ μ (xHat - xHat) = μ / (2 * δ) := by
    rw [sub_self, h3Func_zero_local hδ hσ hμ]; exact (cheapCriticalSol_eq_left_eval hδ hσ hμ).1
  have hc32 : c32CheapCoeff δ σ μ g1 = -(δ ^ 2 * σ ^ 2) / (μ * (δ + g1) ^ 2) := by
    rw [c32CheapCoeff_def, alphaGammaCheap_gamma1Bar hδ hσ hμ, mul_one,
      show -μ / (σ ^ 2 * lambdaGammaCheap δ σ μ g1 ^ 2) = -(μ / σ ^ 2) *
        (1 / lambdaGammaCheap δ σ μ g1) ^ 2 by ring, (inv_lambdaGammaCheap_gamma1Bar hδ hσ hμ).2]
    dsimp only [g1]; field_simp [hσ.ne', hμ.ne', (add_pos hδ hg1).ne']
  rw [c42Coeff_def, mul_assoc (δ / (δ + g1)), hc41_h3, hc32,
    show (δ / (δ + g1)) * (μ / (2 * δ)) - μ * g1 / (δ + g1) ^ 2 = μ * (δ - g1) /
      (2 * (δ + g1) ^ 2) by field_simp [hδ.ne', (add_pos hδ hg1).ne']; ring,
    show δ - g1 = -2 * δ ^ 2 * σ ^ 2 / μ ^ 2 by
      dsimp only [g1]; rw [gamma1BarThreshold_def]; field_simp [hμ.ne']; ring]
  field_simp [hμ.ne', (add_pos hδ hg1).ne']

private lemma cheapCriticalSol_match_xHat {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    let xHat := xHatCheap δ σ μ; let g1 := gamma1BarThreshold δ σ μ
    let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
    let c41 := c41Coeff δ σ μ g1 xHat; let c42 := c42Coeff δ σ μ g1 xHat
    let lam := lambdaGammaCheap δ σ μ g1
    c41 * xHat ^ p = c42 * Real.exp (lam * (xHat - xHat)) +
        (g1 / (g1 + δ)) * (xHat - xHat + c41 * xHat ^ p + μ / (δ + g1)) ∧
    c41 * p * xHat ^ (p - 1) = c42 * lam * Real.exp (lam * (xHat - xHat)) + g1 / (g1 + δ) ∧
    c41 * p * (p - 1) * xHat ^ (p - 2) = c42 * lam ^ 2 * Real.exp (lam * (xHat - xHat)) := by
  dsimp only; set xHat := xHatCheap δ σ μ; set g1 := gamma1BarThreshold δ σ μ
  set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ); set lam := lambdaGammaCheap δ σ μ g1
  set c41 := c41Coeff δ σ μ g1 xHat; set c42 := c42Coeff δ σ μ g1 xHat
  have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ; have hδg1 := (add_pos hδ hg1).ne'
  have hg1δ := (add_pos hg1 hδ).ne'; have hlam := (lambdaGammaCheap_neg δ g1 hσ hμ).ne
  obtain ⟨hv_eq, hd1_eq, hd2_eq⟩ := cheapCriticalSol_eq_left_eval hδ hσ hμ
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_add]
  have hc42_c32 : c42 = -μ / (σ ^ 2 * lam ^ 2) := by
    dsimp only [c42]; rw [c42Coeff_at_xHat hδ hσ hμ, c32CheapCoeff_def,
      alphaGammaCheap_gamma1Bar hδ hσ hμ, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have hc42_val : c42 = (δ / (δ + g1)) * (μ / (2 * δ)) - μ * g1 / (δ + g1) ^ 2 := by
      dsimp only [c42]; rw [c42Coeff_def, show h3Func δ σ μ (xHat - xHat) = xHat ^ p by
        rw [sub_self, h3Func_zero_local hδ hσ hμ], mul_assoc (δ / (δ + g1)), hv_eq]
    rw [hc42_val, hv_eq]; dsimp only [g1] at hδg1 hg1δ ⊢; field_simp [hδ.ne', hδg1, hg1δ]; ring
  · rw [hd1_eq, hc42_c32, show (-μ / (σ ^ 2 * lam ^ 2)) * lam = -(μ / σ ^ 2) * (1 / lam) by
      field_simp [hσ.ne', hlam], (inv_lambdaGammaCheap_gamma1Bar hδ hσ hμ).2]
    dsimp only [g1] at hδg1 hg1δ ⊢; field_simp [hσ.ne', hμ.ne', hδg1, hg1δ]; ring
  · rw [hd2_eq, hc42_c32]; field_simp [hσ.ne', hlam]; rw [div_self hlam]

/-- Smoothness, monotonicity, concavity, and HJB verification for `cheapCriticalSol` at the
critical intensity `\gamma = \bar{\gamma}_1` with `x_{\bar{\gamma}_1} = b_{\bar{\gamma}_1} =
\hat{x}`. -/
theorem cheapCriticalSol_isHjbSolution {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    let v := cheapCriticalSol δ σ μ; let g1 := gamma1BarThreshold δ σ μ
    let xHat := xHatCheap δ σ μ
    isHjbSolution δ σ μ μ g1 v ∧ ContDiffOn ℝ 2 v (Set.Ioi 0) ∧ ContinuousOn v (Set.Ici 0) ∧
    StrictMonoOn v (Set.Ioi 0) ∧ (∀ x > 0, deriv (deriv v) x < 0) ∧
    AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
    maxRetentionThreshold σ μ v = xHat ∧ dividendBarrierThreshold v = xHat := by
  intro v g1 xHat; have hxHat := xHatCheap_pos hδ hσ hμ; have hη := etaBar_pos hσ hμ
  have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ; have hlam := lambdaGammaCheap_neg δ g1 hσ hμ
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ); set lam := lambdaGammaCheap δ σ μ g1
  set c41 := c41Coeff δ σ μ g1 xHat; set c42 := c42Coeff δ σ μ g1 xHat
  have hc41 : 0 < c41 := by dsimp only [c41]; rw [c41Coeff_at_xHat hδ hσ hμ]; positivity
  have hc42 : c42 < 0 := by
    dsimp only [c42]; rw [c42Coeff_at_xHat hδ hσ hμ, c32CheapCoeff_def,
      alphaGammaCheap_gamma1Bar hδ hσ hμ, mul_one]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hμ)
      (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_neg hlam))
  let f₂ := fun x ↦ c42 * Real.exp (lam * (x - xHat)) +
    (g1 / (g1 + δ)) * (x - xHat + c41 * xHat ^ p + μ / (δ + g1))
  let f₁' := fun x ↦ c41 * p * x ^ (p - 1); let f₁'' := fun x ↦ c41 * p * (p - 1) * x ^ (p - 2)
  let f₂' := fun x ↦ c42 * lam * Real.exp (lam * (x - xHat)) + g1 / (g1 + δ)
  let f₂'' := fun x ↦ c42 * lam ^ 2 * Real.exp (lam * (x - xHat))
  obtain ⟨m0, m1, m2⟩ := cheapCriticalSol_match_xHat hδ hσ hμ
  obtain ⟨_, h1x, h2x⟩ := cheapCriticalSol_eq_left_eval hδ hσ hμ
  have hv_eq_Ioi : Set.EqOn v (fun x ↦ if x < xHat then c41 * x ^ p else f₂ x) (Set.Ioi 0) :=
    fun _ hx ↦ by dsimp only [v]; rw [cheapCriticalSol_apply, ite_eq_right hx.not_ge]
  have hv_has : ∀ x > 0, HasDerivAt v (if x < xHat then f₁' x else f₂' x) x := fun x hx ↦
    (hasDerivAt_if_lt_Ioi hxHat (fun _ hy ↦ hasDerivAt_const_mul_rpow hy.1) (fun y _ ↦
      (((hasDerivAt_exp_sub lam xHat y).const_mul c42).add (((((hasDerivAt_id' y).sub_const
        xHat).add_const _).add_const _).const_mul _)).congr_deriv (by dsimp only [f₂']; ring)) m0 m1
      hx).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hv_eq_Ioi)
  have hv'_has : ∀ x > 0, HasDerivAt (fun t ↦ if t < xHat then f₁' t else f₂' t)
      (if x < xHat then f₁'' x else f₂'' x) x := fun x hx ↦ hasDerivAt_if_lt_Ioi hxHat
    (fun _ hy ↦ (hasDerivAt_const_mul_rpow hy.1).congr_deriv
      (by rw [show p - 1 - 1 = p - 2 by ring]))
    (fun y _ ↦ (((hasDerivAt_exp_sub lam xHat y).const_mul (c42 * lam)).add_const _).congr_deriv
      (by dsimp only [f₂'']; ring)) m1 m2 hx
  have hexp_c : Continuous fun x ↦ Real.exp (lam * (x - xHat)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hc2 := contDiffOn_Ioi_of_hasDerivAt hv_has hv'_has (continuousOn_if_lt_of_continuousOn
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hy ↦ Or.inl hy.ne'))
    (continuous_const.mul hexp_c) m2)
  have hcont : ContinuousOn v (Set.Ici 0) := (continuousOn_if_lt_of_continuousOn
    (f₁ := fun x ↦ c41 * x ^ p) (f₂ := f₂) (continuous_const.mul (Real.continuous_rpow_const
      (q := p) (by positivity))).continuousOn ((continuous_const.mul hexp_c).add
        (continuous_const.mul (((continuous_id.sub continuous_const).add continuous_const).add
          continuous_const))) m0).congr fun _ hx ↦ hx.eq_or_lt.elim (by
      rintro rfl; dsimp only [v]; rw [cheapCriticalSol_apply, ite_eq_left le_rfl, ite_eq_left hxHat,
        Real.zero_rpow (by positivity : p ≠ 0), mul_zero]) fun h ↦ hv_eq_Ioi h
  have hdv_eq := fun x (hx : 0 < x) ↦ (hv_has x hx).deriv
  have hd2v_eq := fun x (hx : 0 < x) ↦ deriv2_eq_on_Ioi hv_has hv'_has hx
  have hp_sub : p - 1 < 0 := sub_lt_zero.mpr
    ((div_lt_one (by positivity)).mpr (by linarith [mul_pos hδ hη]))
  have hconc : ∀ x > 0, deriv (deriv v) x < 0 := fun x hx ↦ by
    rw [hd2v_eq x hx]; split_ifs
    · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hc41 (by positivity)) hp_sub)
        (Real.rpow_pos_of_pos hx _)
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc42 (sq_pos_of_neg hlam)) (Real.exp_pos _)
  have hmono : StrictMonoOn v (Set.Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (hcont.mono Set.Ioi_subset_Ici_self) fun x hx ↦ by
      rw [interior_Ioi] at hx; rw [hdv_eq x hx]; split_ifs
      · exact mul_pos (mul_pos hc41 (by positivity)) (Real.rpow_pos_of_pos hx _)
      · linarith [mul_pos (mul_pos_of_neg_of_neg hc42 hlam) (Real.exp_pos (lam * (x - xHat))),
          show 0 < g1 / (g1 + δ) by positivity]
  have hdv_xHat : deriv v xHat = 1 := by
    rw [hdv_eq xHat hxHat, ite_eq_right (lt_irrefl xHat)]; dsimp only [f₂']; rw [← m1]; exact h1x
  have hd2v_xHat : deriv (deriv v) xHat = -μ / σ ^ 2 := by
    rw [hd2v_eq xHat hxHat, ite_eq_right (lt_irrefl xHat)]; dsimp only [f₂'']; rw [← m2]; exact h2x
  let q : ℝ → ℝ := fun x ↦ deriv v x / deriv (deriv v) x
  have hq_left : ∀ x ∈ Set.Ioc 0 xHat, q x = -(1 + δ * etaBar σ μ) * x := fun x hx ↦ by
    dsimp only [q]; rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [hdv_xHat, hd2v_xHat]; dsimp only [xHat]; rw [xHatCheap_def]
      field_simp [hσ.ne', hμ.ne', hden]
    · have hpow : x ^ (p - 1) / x ^ (p - 2) = x := by
        rw [← Real.rpow_sub hx.1, show p - 1 - (p - 2) = 1 by ring, Real.rpow_one]
      rw [hdv_eq x hx.1, ite_eq_left hlt, hd2v_eq x hx.1, ite_eq_left hlt]; dsimp only [f₁', f₁'']
      rw [show (c41 * p * x ^ (p - 1)) / (c41 * p * (p - 1) * x ^ (p - 2)) = (x ^ (p - 1) /
        x ^ (p - 2)) / (p - 1) by field_simp [hc41.ne', (by positivity : p ≠ 0), hp_sub.ne,
        (Real.rpow_pos_of_pos hx.1 (p - 2)).ne'], hpow]
      dsimp only [p] at hp_sub ⊢; field_simp [hden, hp_sub.ne]; ring
  have hq_right : ∀ x ∈ Set.Ici xHat, q x =
      1 / lam + (g1 / (c42 * lam ^ 2 * (g1 + δ))) * Real.exp (-lam * (x - xHat)) := fun x hx ↦ by
    have hx_pos := hxHat.trans_le hx; dsimp only [q]
    rw [hdv_eq x hx_pos, ite_eq_right hx.not_gt, hd2v_eq x hx_pos, ite_eq_right hx.not_gt]
    dsimp only [f₂', f₂'']; rw [show Real.exp (-lam * (x - xHat)) = (Real.exp (lam * (x - xHat)))⁻¹
      by rw [← Real.exp_neg]; congr 1; ring]
    field_simp [hc42.ne, hlam.ne, (add_pos hg1 hδ).ne', Real.exp_ne_zero _]
  have hratio : AntitoneOn q (Set.Ioi 0) := antitoneOn_Ioi_of_two_pieces hxHat
    (fun x hx y hy _ ↦ by rw [hq_left x hx, hq_left y hy]; nlinarith [mul_pos hδ hη])
    (fun x hx y hy _ ↦ by
      rw [hq_right x hx, hq_right y hy]
      have hcoeff : g1 / (c42 * lam ^ 2 * (g1 + δ)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hg1.le
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc42.le (sq_nonneg lam))
          (add_pos hg1 hδ).le)
      linarith [mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith : x - xHat ≤ y - xHat) (by linarith : 0 ≤ -lam))) hcoeff])
  have hat_xHat : -μ * deriv v xHat / (σ ^ 2 * deriv (deriv v) xHat) = 1 := by
    rw [hdv_xHat, hd2v_xHat]; field_simp [hσ.ne', hμ.ne']
  have hxγ_eq := maxRetentionThreshold_eq_of hxHat (fun x hx ↦ by
    rw [show -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) = (-μ / σ ^ 2) * q x by
        dsimp only [q]; ring, hq_left x ⟨hx.1, hx.2.le⟩,
      show (-μ / σ ^ 2) * (-(1 + δ * etaBar σ μ) * x) = x / xHat by
        dsimp only [xHat]; rw [xHatCheap_def]; field_simp [hσ.ne', hμ.ne', hden]]
    exact (div_lt_one hxHat).mpr hx.2) fun x hx ↦ by
    have := mul_le_mul_of_nonpos_left (hratio hxHat (hxHat.trans_le hx) hx)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg σ))
    linarith [show (-μ / σ ^ 2) * q xHat = 1 by dsimp only [q]; rw [← hat_xHat]; ring,
      show (-μ / σ ^ 2) * q x = -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) by
        dsimp only [q]; ring]
  have hanti_dv := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (hc2.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).continuousOn
    fun x hx ↦ by rw [interior_Ioi] at hx; exact hconc x hx
  have hbγ_eq := dividendBarrierThreshold_eq_of hxHat
    (fun _ hx ↦ hdv_xHat ▸ (hanti_dv hx.1 hxHat hx.2).le) hdv_xHat
    fun _ hx ↦ hdv_xHat ▸ hanti_dv hxHat (hxHat.trans hx) hx
  have hnlpds : isNlpdsSolution δ σ μ μ g1 v xHat xHat := by
    rw [isNlpdsSolution_def]; refine ⟨by dsimp only [v]; rw [cheapCriticalSol_apply,
      ite_eq_left le_rfl], fun x hx ↦ ?_, fun x (hx : xHat < x) ↦ ?_⟩
    · rw [ite_eq_right hx.2.not_gt, add_zero, hdv_eq x hx.1, ite_eq_left hx.2,
        hd2v_eq x hx.1, ite_eq_left hx.2, hv_eq_Ioi hx.1]; dsimp only; rw [ite_eq_left hx.2]
      have hpow_sq : (x ^ (p - 1)) ^ 2 = x ^ p * x ^ (p - 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.1.le, ← Real.rpow_add hx.1]; congr 1; ring
      have h1 : -μ ^ 2 * (c41 * p * x ^ (p - 1)) ^ 2 / (2 * σ ^ 2 * (c41 * p * (p - 1) *
          x ^ (p - 2))) = -(μ ^ 2 / (2 * σ ^ 2)) * (p / (p - 1)) * (c41 * x ^ p) := by
        rw [show (c41 * p * x ^ (p - 1)) ^ 2 = c41 ^ 2 * p ^ 2 * (x ^ (p - 1)) ^ 2 by ring, hpow_sq]
        field_simp [hσ.ne', hc41.ne', (by positivity : p ≠ 0), hp_sub.ne,
          (Real.rpow_pos_of_pos hx.1 (p - 2)).ne']
      rw [h1, show -(μ ^ 2 / (2 * σ ^ 2)) * (p / (p - 1)) = δ by
        dsimp only [p]; rw [etaBar_def]; field_simp [hσ.ne', hμ.ne', hden]; ring]; ring
    · have hx0 := hxHat.trans hx; rw [ite_eq_left hx, hdv_eq x hx0, ite_eq_right hx.not_gt,
        hd2v_eq x hx0, ite_eq_right hx.not_gt, hv_eq_Ioi hx0, hv_eq_Ioi hxHat]
      dsimp only; rw [ite_eq_right hx.not_gt, ite_eq_right (lt_irrefl xHat)]
      dsimp only [f₂, f₂', f₂'']; rw [← m0]
      have hq := lambdaGammaCheap_quad hδ hσ hg1 (μ := μ)
      have hδg1 : δ + g1 ≠ 0 := (add_pos hδ hg1).ne'; have hg1δ : g1 + δ ≠ 0 := (add_pos hg1 hδ).ne'
      trans c42 * Real.exp (lam * (x - xHat)) * ((1 / 2) * σ ^ 2 * lam ^ 2 + μ * lam - (δ + g1))
      · field_simp [hδg1, hg1δ]; ring
      · rw [hq, mul_zero]
  have hp1 := p1 (δ := δ) hσ hμ le_rfl hg1 hc2 hcont hmono.monotoneOn hconc hratio
    ⟨xHat, hxHat, hat_xHat.ge⟩ ⟨xHat + 1, add_pos hxHat zero_lt_one,
      by linarith [hanti_dv hxHat (add_pos hxHat zero_lt_one) (lt_add_one xHat), hdv_xHat]⟩
  rw [hxγ_eq, hbγ_eq] at hp1
  exact ⟨hp1.mpr hnlpds, hc2, hcont, hmono, hconc, hratio, hxγ_eq, hbγ_eq⟩

/-- **Source Erratum (L1018)**: When `b \ne \hat{x}`, the printed formula
`cheapCriticalSolPrinted δ σ μ b` disagrees with `cheapCriticalSol δ σ μ` on `[\hat{x}, \infty)`,
is discontinuous at `\hat{x}`, and fails the HJB equation (demonstrated on Table 1 Row 3
`(\delta, \sigma, \mu) = (3/2, 1/2, 7/10)` at `b = 0`). -/
theorem erratum_cheapCriticalSol_x_sub_b :
    (∀ {δ σ μ b : ℝ}, 0 < δ → 0 < σ → 0 < μ → b ≠ xHatCheap δ σ μ →
      (∀ x ≥ xHatCheap δ σ μ,
        cheapCriticalSolPrinted δ σ μ b x ≠ cheapCriticalSol δ σ μ x) ∧
      ¬ ContinuousAt (cheapCriticalSolPrinted δ σ μ b) (xHatCheap δ σ μ)) ∧
    (let δ : ℝ := 3 / 2; let σ : ℝ := 1 / 2; let μ : ℝ := 7 / 10
     0 ≠ xHatCheap δ σ μ ∧ ¬ ContinuousAt (cheapCriticalSolPrinted δ σ μ 0) (xHatCheap δ σ μ) ∧
       ¬ isHjbSolution δ σ μ μ (gamma1BarThreshold δ σ μ)
         (cheapCriticalSolPrinted δ σ μ 0)) := by
  have hdiff_eq : ∀ {δ σ μ b x : ℝ}, 0 < δ → 0 < σ → 0 < μ → xHatCheap δ σ μ ≤ x →
      cheapCriticalSolPrinted δ σ μ b x = cheapCriticalSol δ σ μ x +
        (gamma1BarThreshold δ σ μ / (gamma1BarThreshold δ σ μ + δ)) * (xHatCheap δ σ μ - b) := by
    intro δ σ μ b x hδ hσ hμ hx; have hxHat := xHatCheap_pos hδ hσ hμ
    rw [cheapCriticalSolPrinted_apply, cheapCriticalSol_apply, ite_eq_right
      (hxHat.trans_le hx).not_ge, ite_eq_right hx.not_gt, ite_eq_right (hxHat.trans_le hx).not_ge,
      ite_eq_right hx.not_gt]; ring
  have hgen : ∀ {δ σ μ b : ℝ}, 0 < δ → 0 < σ → 0 < μ → b ≠ xHatCheap δ σ μ →
      (∀ x ≥ xHatCheap δ σ μ, cheapCriticalSolPrinted δ σ μ b x ≠ cheapCriticalSol δ σ μ x) ∧
      ¬ ContinuousAt (cheapCriticalSolPrinted δ σ μ b) (xHatCheap δ σ μ) := by
    intro δ σ μ b hδ hσ hμ hb; set xHat := xHatCheap δ σ μ; set g1 := gamma1BarThreshold δ σ μ
    have hxHat := xHatCheap_pos hδ hσ hμ; have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ
    have hne : g1 / (g1 + δ) ≠ 0 := (div_pos hg1 (add_pos hg1 hδ)).ne'
    refine ⟨fun x hx heq ↦ ?_, fun hcont ↦ ?_⟩
    · have h0 := hdiff_eq (b := b) hδ hσ hμ hx; rw [heq, left_eq_add] at h0
      exact hb (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne)).symm
    · have hlim : Tendsto (cheapCriticalSolPrinted δ σ μ b) (𝓝[<] xHat)
          (𝓝 (cheapCriticalSol δ σ μ xHat)) :=
        (((cheapCriticalSol_isHjbSolution hδ hσ hμ).2.2.1.continuousAt
          (Ici_mem_nhds hxHat)).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Eventually.mono (Ioo_mem_nhdsLT hxHat) fun _ hx ↦ by rw [cheapCriticalSol_apply,
          cheapCriticalSolPrinted_apply, ite_eq_right hx.1.not_ge, ite_eq_left hx.2,
          ite_eq_right hx.1.not_ge, ite_eq_left hx.2])
      have h0 := hdiff_eq (b := b) hδ hσ hμ (le_rfl : xHat ≤ xHat)
      rw [tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim, left_eq_add] at h0
      exact hb (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne)).symm
  refine ⟨hgen, ?_⟩; dsimp only; set δ : ℝ := 3 / 2; set σ : ℝ := 1 / 2; set μ : ℝ := 7 / 10
  have ⟨hδ, hσ, hμ⟩ : 0 < δ ∧ 0 < σ ∧ 0 < μ := by norm_num
  set xHat := xHatCheap δ σ μ; set g1 := gamma1BarThreshold δ σ μ
  have hxHat := xHatCheap_pos hδ hσ hμ; have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ
  refine ⟨hxHat.ne, (hgen hδ hσ hμ hxHat.ne).2, fun hhjb ↦ ?_⟩
  set vp := cheapCriticalSolPrinted δ σ μ 0; set vt := cheapCriticalSol δ σ μ
  set c : ℝ := (g1 / (g1 + δ)) * xHat; set x₀ : ℝ := xHat + 1; have hx₀ := lt_add_one xHat
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hvp_eq : ∀ x ≥ xHat, vp x = vt x + c := fun x hx ↦ by
    simpa only [vp, vt, c, sub_zero] using hdiff_eq (b := 0) hδ hσ hμ hx
  obtain ⟨u, hu, ξ, hξ, heq⟩ :=
    ((isHjbSolution_def δ σ μ μ g1 vp).mp hhjb).2 x₀ (hxHat.trans hx₀) |>.2
  have hd1 : deriv vp x₀ = deriv vt x₀ := by rw [(Filter.eventuallyEq_of_mem
    (isOpen_Ioi.mem_nhds hx₀) fun y hy ↦ hvp_eq y hy.le).deriv_eq, deriv_add_const]
  have hd2 : deriv (deriv vp) x₀ = deriv (deriv vt) x₀ := Filter.EventuallyEq.deriv_eq
    (Eventually.mono (isOpen_Ioi.mem_nhds hx₀) fun y hy ↦ by rw [(Filter.eventuallyEq_of_mem
      (isOpen_Ioi.mem_nhds hy) fun z hz ↦ hvp_eq z hz.le).deriv_eq, deriv_add_const])
  have hL : hjbOperator δ σ μ μ vp u x₀ = hjbOperator δ σ μ μ vt u x₀ - δ * c := by
    rw [hjbOperator_def, hjbOperator_def, hd1, hd2, hvp_eq x₀ hx₀.le]; ring
  have hdiff : vp (x₀ - ξ) - vp x₀ ≤ vt (x₀ - ξ) - vt x₀ := by
    rw [hvp_eq x₀ hx₀.le]; by_cases hle : xHat ≤ x₀ - ξ
    · rw [hvp_eq _ hle]; linarith
    · have hvp_eq_pt : vp (x₀ - ξ) = vt (x₀ - ξ) := by
        dsimp only [vp, vt]; rw [cheapCriticalSolPrinted_apply, cheapCriticalSol_apply]
        rcases le_or_gt (x₀ - ξ) 0 with hx0 | hx0
        · rw [ite_eq_left hx0, ite_eq_left hx0]
        · rw [ite_eq_right hx0.not_ge, ite_eq_right hx0.not_ge,
            ite_eq_left (not_le.mp hle), ite_eq_left (not_le.mp hle)]
      rw [hvp_eq_pt]; linarith
  have hvt_le := ((isHjbSolution_def δ σ μ μ g1 vt).mp
    (cheapCriticalSol_isHjbSolution hδ hσ hμ).1).2 x₀ (hxHat.trans hx₀) |>.1 u hu ξ hξ
  linarith [mul_le_mul_of_nonneg_left hdiff hg1.le, mul_pos hδ hc_pos]

/-- Right-side convergence `v_{\gamma, b_\gamma}(x) \to v_{\bar{\gamma}_1, \hat{x}}(x)` as
`\gamma \downarrow \bar{\gamma}_1` for every `x \ge 0`. -/
theorem tendsto_cheapHighGammaSol_nhdsGT_gamma1Bar {δ σ μ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    ∀ x ≥ 0, Tendsto (fun γ ↦ cheapHighGammaSol δ σ μ γ (cheapHighBarrier δ σ μ γ) x)
      (𝓝[>] (gamma1BarThreshold δ σ μ)) (𝓝 (cheapCriticalSol δ σ μ x)) := by
  intro x hx; set xHat := xHatCheap δ σ μ; set g1 := gamma1BarThreshold δ σ μ
  set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ); have hxHat := xHatCheap_pos hδ hσ hμ
  have hη := etaBar_pos hσ hμ; have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ
  have hδg1 := (add_pos hδ hg1).ne'; have hg1δ := (add_pos hg1 hδ).ne'
  have hb := tendsto_cheapHighBarrier_gamma1Bar hδ hσ hμ
  have hlam := ((continuous_lambdaGammaCheap δ σ μ).continuousAt (x := g1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi g1))
  have hu := hb.sub_const xHat; rw [sub_self] at hu
  have hdh := (continuous_deriv_h3Func_local δ σ μ).continuousAt.tendsto.comp hu
  have hh := (continuous_h3Func_local δ σ μ).continuousAt.tendsto.comp hu
  have hid := (continuousAt_id (x := g1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi g1))
  have hγ_div := tendsto_within_self_div_add (s := Set.Ioi g1) hg1δ
  have hc41_den : deriv (h3Func δ σ μ) 0 -
      (lambdaGammaCheap δ σ μ g1 * δ / (g1 + δ)) * h3Func δ σ μ 0 ≠ 0 := by
    have h2 : 0 < h3Func δ σ μ 0 := by rw [h3Func_zero_local hδ hσ hμ]; positivity
    linarith [deriv_h3Func_pos_local hδ hσ hμ 0, mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (lambdaGammaCheap_neg δ g1 hσ hμ) hδ) (add_pos hg1 hδ)) h2]
  have hc41 : Tendsto (fun γ ↦ c41Coeff δ σ μ γ (cheapHighBarrier δ σ μ γ))
      (𝓝[>] g1) (𝓝 (c41Coeff δ σ μ g1 xHat)) := by
    simp_rw [c41Coeff_def]; rw [sub_self]
    exact (hγ_div.sub (((tendsto_const_nhds.mul hid).mul hlam).div
      ((tendsto_const_nhds.add hid).pow 2) (pow_ne_zero 2 hδg1))).div
      (hdh.sub (((hlam.mul tendsto_const_nhds).div (hid.add tendsto_const_nhds) hg1δ).mul hh))
      hc41_den
  have hc42 : Tendsto (fun γ ↦ c42Coeff δ σ μ γ (cheapHighBarrier δ σ μ γ))
      (𝓝[>] g1) (𝓝 (c42Coeff δ σ μ g1 xHat)) := by
    simp_rw [c42Coeff_def]; rw [sub_self]
    exact (((tendsto_within_div_add hδg1).mul hc41).mul hh).sub
      ((tendsto_const_nhds.mul hid).div ((tendsto_const_nhds.add hid).pow 2) (pow_ne_zero 2 hδg1))
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [cheapCriticalSol_apply, ite_eq_left le_rfl]; exact tendsto_const_nhds.congr'
      (.of_forall fun γ ↦ by dsimp only; rw [cheapHighGammaSol_def, ite_eq_left hxHat,
        Real.zero_rpow (by positivity : p ≠ 0), mul_zero])
  · rcases lt_trichotomy x xHat with hlt | rfl | hgt
    · rw [cheapCriticalSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_left hlt]
      exact (hc41.mul tendsto_const_nhds).congr'
        (.of_forall fun γ ↦ by dsimp only; rw [cheapHighGammaSol_def, ite_eq_left hlt])
    · rw [cheapCriticalSol_apply, ite_eq_right hxHat.not_ge, ite_eq_right (lt_irrefl xHat),
        ← (cheapCriticalSol_match_xHat hδ hσ hμ).1, ← h3Func_zero_local hδ hσ hμ]
      refine (hc41.mul tendsto_const_nhds).congr'
        (Eventually.mono self_mem_nhdsWithin fun γ hγ ↦ ?_)
      have hb_gt : xHat < cheapHighBarrier δ σ μ γ := cheapHighBarrier_apply _ _ _ _ ▸
        lt_add_of_pos_right _ (g4Inv_spec hδ hσ hμ (f1Cheap_mem_g4_range hδ hσ hμ hγ)).1
      dsimp only
      rw [cheapHighGammaSol_def, ite_eq_right (lt_irrefl xHat), ite_eq_left hb_gt, sub_self]
    · rw [cheapCriticalSol_apply, ite_eq_right (hxHat.trans hgt).not_ge, ite_eq_right hgt.not_gt]
      have hmid := (((tendsto_const_nhds (x := x)).sub hb).add (hc41.mul hh)).add
        (tendsto_within_div_add (s := Set.Ioi g1) (b := μ) hδg1)
      rw [h3Func_zero_local hδ hσ hμ] at hmid
      exact ((hc42.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (hlam.mul ((tendsto_const_nhds (x := x)).sub hb)))).add (hγ_div.mul hmid)).congr'
        (Eventually.mono (hb.eventually (Iio_mem_nhds hgt)) fun γ (hγ : _ < x) ↦ by
          dsimp only [Function.comp_def, xHat]
          rw [cheapHighGammaSol_def, ite_eq_right hgt.not_gt, ite_eq_right hγ.not_gt])

private lemma tendsto_alphaGammaCheap_gamma1Bar {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    Tendsto (alphaGammaCheap δ σ μ) (𝓝[<] (gamma1BarThreshold δ σ μ)) (𝓝 1) := by
  set g1 := gamma1BarThreshold δ σ μ; have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ
  have hsq : ContinuousAt (fun γ : ℝ ↦ Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))) g1 :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)))
  have hc0 : ContinuousAt (fun γ ↦ (γ + δ) * Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ)) /
      (γ * (Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ)) + μ))) g1 :=
    ((continuousAt_id.add continuousAt_const).mul hsq).div
      (continuousAt_id.mul (hsq.add continuousAt_const))
      (mul_ne_zero hg1.ne' (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hμ).ne')
  have hlim := (hc0.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioi.mem_nhds hg1)
    fun _ hγ ↦ alphaGammaCheap_eq hδ hσ hμ hγ)).tendsto
  rw [alphaGammaCheap_gamma1Bar hδ hσ hμ] at hlim; exact hlim.mono_left nhdsWithin_le_nhds

private lemma gammaPdf_ratio_one_cheap {δ σ μ γ y : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (hy : 0 < y) :
    reinsuranceGammaPdf δ σ μ γ 1 / reinsuranceGammaPdf δ σ μ γ y =
      Real.exp (etaBar σ μ * γ * (y - 1)) / y ^ (etaBar σ μ * (δ + γ)) := by
  have hG := Real.Gamma_pos_of_pos (zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ))
  have hr := Real.rpow_pos_of_pos (reinsuranceGammaRate_pos hσ hμ hγ)
    (reinsuranceGammaShape δ σ μ γ); have hyp := Real.rpow_pos_of_pos hy (etaBar σ μ * (δ + γ))
  rw [reinsuranceGammaPdf_eq_of_pos zero_lt_one, reinsuranceGammaPdf_eq_of_pos hy, Real.one_rpow,
    show Real.exp (-(γ * etaBar σ μ * 1)) = Real.exp (etaBar σ μ * γ * (y - 1)) *
      Real.exp (-(γ * etaBar σ μ * y)) by rw [← Real.exp_add]; congr 1; ring]
  field_simp [hG.ne', hr.ne', hyp.ne']

/-- Left-side barrier limit `\lim_{\gamma \uparrow \bar{\gamma}_1} b_\gamma = \hat{x}` (L1024). -/
theorem tendsto_cheapBarrierLow_nhdsLT_gamma1Bar {δ σ μ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    Tendsto (cheapBarrierLow δ σ μ) (𝓝[<] (gamma1BarThreshold δ σ μ)) (𝓝 (xHatCheap δ σ μ)) := by
  set g1 := gamma1BarThreshold δ σ μ; have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ
  have hη := etaBar_pos hσ hμ; have hden1 : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  have hα := tendsto_alphaGammaCheap_gamma1Bar hδ hσ hμ
  have hid := (continuousAt_id (x := g1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio g1))
  have hnum := Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := etaBar σ μ)).mul hid).mul (hα.sub_const 1))
  have hpow := hα.rpow ((tendsto_const_nhds (x := etaBar σ μ)).mul
    ((tendsto_const_nhds (x := δ)).add hid)) (Or.inl one_ne_zero)
  simp only [Function.comp_def, id_eq, sub_self, mul_zero, Real.exp_zero,
    Real.one_rpow] at hnum hpow
  have hdiv := (hnum.div hpow one_ne_zero).congr' (Eventually.mono (Ioo_mem_nhdsLT hg1) fun γ hγ ↦
    (gammaPdf_ratio_one_cheap hδ hσ hμ hγ.1
      (zero_lt_one.trans (one_lt_alphaGammaCheap hδ hσ hμ hγ))).symm)
  have hlim := ((tendsto_const_nhds (x := xHatCheap δ σ μ)).mul (hα.inv₀ one_ne_zero)).mul hdiv
  simp only [div_one, inv_one, mul_one] at hlim
  refine hlim.congr' (Eventually.mono (Ioo_mem_nhdsLT hg1) fun γ hγ ↦ ?_)
  have hα_pos := zero_lt_one.trans (one_lt_alphaGammaCheap hδ hσ hμ hγ)
  rw [cheapBarrierLow_def, c51Coeff_def, xHatCheap_def]
  field_simp [hμ.ne', hden1, hα_pos.ne', (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hα_pos).ne']

/-- Left-side retention threshold limit
`\lim_{\gamma \uparrow \bar{\gamma}_1} x_\gamma = \hat{x}` (L1024). -/
theorem tendsto_cheapRetentionLow_nhdsLT_gamma1Bar {δ σ μ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    Tendsto (cheapRetentionLow δ σ μ) (𝓝[<] (gamma1BarThreshold δ σ μ)) (𝓝 (xHatCheap δ σ μ)) := by
  set g1 := gamma1BarThreshold δ σ μ; have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ
  have hη := etaBar_pos hσ hμ; have hα := tendsto_alphaGammaCheap_gamma1Bar hδ hσ hμ
  have hbnd := (tendsto_const_nhds (x := σ ^ 2 / μ * Real.exp (g1 * etaBar σ μ))).mul
    (hα.sub_const 1)
  rw [sub_self, mul_zero] at hbnd
  have hdiff_tend : Tendsto (fun γ ↦ c51Coeff δ σ μ γ * (reinsuranceGammaCdf δ σ μ γ
      (alphaGammaCheap δ σ μ γ) - reinsuranceGammaCdf δ σ μ γ 1)) (𝓝[<] g1) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbnd (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsLT hg1, hα.eventually (Iio_mem_nhds one_lt_two)] with γ hγ hα2
    set α := alphaGammaCheap δ σ μ γ; have hα_gt1 : 1 < α := one_lt_alphaGammaCheap hδ hσ hμ hγ
    have hα_pos := zero_lt_one.trans hα_gt1
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (reinsuranceGammaCdf δ σ μ γ)
      (reinsuranceGammaPdf δ σ μ γ) hα_gt1 (continuous_reinsuranceGammaCdf δ σ μ γ).continuousOn
      fun y hy ↦ hasDerivAt_reinsuranceGammaCdf hδ hσ hμ hγ.1 (zero_lt_one.trans hy.1)
    have hcdf_eq : reinsuranceGammaCdf δ σ μ γ α - reinsuranceGammaCdf δ σ μ γ 1 =
        reinsuranceGammaPdf δ σ μ γ ξ * (α - 1) := by
      rw [eq_div_iff (sub_pos.mpr hα_gt1).ne'] at hξ_eq; linarith
    have hξ_pos := zero_lt_one.trans hξ_mem.1
    have hpdf_ξ := reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hξ_pos
    have hpdf_α := reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hα_pos
    have hpdf_ratio : reinsuranceGammaPdf δ σ μ γ ξ /
        reinsuranceGammaPdf δ σ μ γ α ≤ Real.exp (g1 * etaBar σ μ) := by
      rw [reinsuranceGammaPdf_eq_of_pos hξ_pos, reinsuranceGammaPdf_eq_of_pos hα_pos]
      have hC := div_pos (Real.rpow_pos_of_pos (reinsuranceGammaRate_pos hσ hμ hγ.1)
          (reinsuranceGammaShape δ σ μ γ))
        (Real.Gamma_pos_of_pos (zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ.1)))
      have hexp : Real.exp (-(γ * etaBar σ μ * ξ)) / Real.exp (-(γ * etaBar σ μ * α)) ≤
          Real.exp (g1 * etaBar σ μ) := by
        rw [← Real.exp_sub, show -(γ * etaBar σ μ * ξ) - -(γ * etaBar σ μ * α) =
          γ * etaBar σ μ * (α - ξ) by ring]
        exact Real.exp_le_exp.mpr ((mul_le_mul (mul_le_mul_of_nonneg_right hγ.2.le hη.le)
          (by linarith [hξ_mem.1, hα2]) (sub_nonneg.mpr hξ_mem.2.le) (by positivity)).trans_eq
          (mul_one _))
      have hpow := (div_le_one (Real.rpow_pos_of_pos hα_pos (etaBar σ μ * (δ + γ)))).mpr
        (Real.rpow_le_rpow hξ_pos.le hξ_mem.2.le (mul_pos hη (add_pos hδ hγ.1)).le)
      rw [mul_assoc _ (ξ ^ _), mul_assoc _ (_ ^ _), mul_div_mul_left _ _ hC.ne', mul_div_mul_comm]
      exact (mul_le_mul hpow hexp (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        zero_le_one).trans_eq (one_mul _)
    have hcdf_nn := sub_nonneg.mpr (strictMonoOn_reinsuranceGammaCdf
      hδ hσ hμ hγ.1 zero_le_one hα_pos.le hα_gt1).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (c51Coeff_pos hδ hσ hμ hγ).le hcdf_nn),
      hcdf_eq, c51Coeff_def, show σ ^ 2 / (μ * α * reinsuranceGammaPdf δ σ μ γ α) *
        (reinsuranceGammaPdf δ σ μ γ ξ * (α - 1)) = (σ ^ 2 / μ) * ((1 / α) *
          (reinsuranceGammaPdf δ σ μ γ ξ / reinsuranceGammaPdf δ σ μ γ α)) * (α - 1) by
        field_simp [hμ.ne', hα_pos.ne', hpdf_α.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((mul_le_mul
      ((div_le_one hα_pos).mpr hα_gt1.le) hpdf_ratio (div_nonneg hpdf_ξ.le hpdf_α.le)
      zero_le_one).trans_eq (one_mul _)) (by positivity)) (sub_pos.mpr hα_gt1).le
  rw [show cheapRetentionLow δ σ μ = fun γ ↦ c51Coeff δ σ μ γ * (reinsuranceGammaCdf δ σ μ γ
      (alphaGammaCheap δ σ μ γ) - reinsuranceGammaCdf δ σ μ γ 1) + cheapBarrierLow δ σ μ γ from
    funext (cheapRetentionLow_def δ σ μ)]
  simpa only [zero_add] using hdiff_tend.add (tendsto_cheapBarrierLow_nhdsLT_gamma1Bar hδ hσ hμ)

/-- Left-side value-function convergence
`v_{\gamma, b_\gamma}(x) \to v_{\bar{\gamma}_1, \hat{x}}(x)` as `\gamma \uparrow \bar{\gamma}_1`
for every `x \ge 0` (L1024). -/
theorem tendsto_cheapLowGammaSol_nhdsLT_gamma1Bar {δ σ μ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    ∀ x ≥ 0, Tendsto (fun γ ↦ cheapLowGammaSol δ σ μ γ (cheapBarrierLow δ σ μ γ) x)
      (𝓝[<] (gamma1BarThreshold δ σ μ)) (𝓝 (cheapCriticalSol δ σ μ x)) := by
  intro x hx; set xHat := xHatCheap δ σ μ; set g1 := gamma1BarThreshold δ σ μ
  set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ); set e := 1 / (1 + δ * etaBar σ μ)
  have hxHat := xHatCheap_pos hδ hσ hμ; have hη := etaBar_pos hσ hμ
  have hg1 := gamma1BarThreshold_pos_local hδ hσ hμ; have hden : 1 + δ * etaBar σ μ ≠ 0 := by
    positivity
  have hb := tendsto_cheapBarrierLow_nhdsLT_gamma1Bar hδ hσ hμ
  have hxγ := tendsto_cheapRetentionLow_nhdsLT_gamma1Bar hδ hσ hμ
  have hα := tendsto_alphaGammaCheap_gamma1Bar hδ hσ hμ
  have hm2_zero : ∀ γ ∈ Set.Ioo 0 g1, cheapM2 δ σ μ γ (cheapBarrierLow δ σ μ γ) = 0 := fun γ hγ ↦
    (cheapM2_spec hδ hσ hμ hγ ⟨b1BarThreshold_pos hδ hσ hμ hγ, le_rfl⟩).2.2.2 rfl
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [cheapCriticalSol_apply, ite_eq_left le_rfl]; refine tendsto_const_nhds.congr'
      (Eventually.mono (Ioo_mem_nhdsLT hg1) fun γ hγ ↦ by dsimp only; rw [cheapLowGammaSol_def,
        ite_eq_left (cheapBarrierLow_def δ σ μ γ ▸ b1BarThreshold_pos hδ hσ hμ hγ),
        Real.zero_rpow (by positivity : p ≠ 0), mul_zero])
  · rcases lt_trichotomy x xHat with hlt | rfl | hgt
    · rw [cheapCriticalSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_left hlt,
        c41Coeff_at_xHat hδ hσ hμ, div_mul_eq_mul_div]
      have hpow := ((Real.continuousAt_rpow_const xHat e (Or.inl hxHat.ne')).tendsto).comp hb
      have hlim := (((tendsto_const_nhds (x := 1 + δ * etaBar σ μ)).mul hpow).div_const
        (δ * etaBar σ μ)).mul (tendsto_const_nhds (x := x ^ p))
      refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsLT hg1, hb.eventually (Ioi_mem_nhds hlt)]
        with γ hγ (hxb : x < cheapBarrierLow δ σ μ γ)
      dsimp only [Function.comp_def, e]
      rw [cheapLowGammaSol_def, ite_eq_left hxb, hm2_zero γ hγ, Real.exp_zero, mul_one]
    · rw [cheapCriticalSol_apply, ite_eq_right hxHat.not_ge, ite_eq_right (lt_irrefl xHat),
        ← (cheapCriticalSol_match_xHat hδ hσ hμ).1, (cheapCriticalSol_eq_left_eval hδ hσ hμ).1,
        show μ / (2 * δ) = ((1 + δ * etaBar σ μ) / (δ * etaBar σ μ)) * xHat by
          dsimp only [xHat]; rw [xHatCheap_def, etaBar_def]
          field_simp [hδ.ne', hσ.ne', hμ.ne', hden]]
      set K : ℝ := (4 : ℝ) ^ e
      have hvb_tend : Tendsto (fun γ ↦ cheapLowGammaSol δ σ μ γ (cheapBarrierLow δ σ μ γ)
          (cheapBarrierLow δ σ μ γ)) (𝓝[<] g1)
          (𝓝 (((1 + δ * etaBar σ μ) / (δ * etaBar σ μ)) * xHat)) := by
        refine (tendsto_const_nhds.mul hb).congr'
          (Eventually.mono (Ioo_mem_nhdsLT hg1) fun γ hγ ↦ ?_)
        have hxb : cheapBarrierLow δ σ μ γ <
            cheapXBThreshold δ σ μ γ (cheapBarrierLow δ σ μ γ) := by
          rw [cheapXBThreshold_def, hm2_zero γ hγ, neg_zero, Real.exp_zero]
          exact (prop6 hδ hσ hμ hγ).2.1
        dsimp only; rw [cheapLowGammaSol_def, ite_eq_right (lt_irrefl _), ite_eq_left hxb,
          hm2_zero γ hγ, Real.exp_zero, mul_one, sub_self, zero_div, zero_add, neg_zero,
          Real.exp_zero, reinsuranceGammaCdfInv_comp hδ hσ hμ hγ.1 zero_le_one, show (c51Coeff
            δ σ μ γ / etaBar σ μ) * reinsuranceGammaPdf δ σ μ γ 1 = ((1 + δ * etaBar σ μ) *
              cheapBarrierLow δ σ μ γ) / etaBar σ μ by
            rw [cheapBarrierLow_def]; field_simp [hden]]
        field_simp [hδ.ne', hη.ne', (add_pos hδ hγ.1).ne']; ring
      have hbound := (tendsto_const_nhds (x := K)).mul ((tendsto_const_nhds (x := xHat)).sub hb).abs
      rw [sub_self, abs_zero, mul_zero] at hbound
      have hdiff_zero : Tendsto (fun γ ↦ cheapLowGammaSol δ σ μ γ (cheapBarrierLow δ σ μ γ) xHat -
          cheapLowGammaSol δ σ μ γ (cheapBarrierLow δ σ μ γ) (cheapBarrierLow δ σ μ γ))
          (𝓝[<] g1) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds hbound (.of_forall fun _ ↦ norm_nonneg _) ?_)
        filter_upwards [Ioo_mem_nhdsLT hg1, hb.eventually (Ioo_mem_nhds (half_lt_self hxHat)
          (lt_two_mul_self hxHat))] with γ hγ hb_bd
        set bγ := cheapBarrierLow δ σ μ γ; set vγ := cheapLowGammaSol δ σ μ γ bγ
        obtain ⟨_, _, _, _, hc2, _, hmono, hconc, _⟩ := prop6 hδ hσ hμ hγ
        have hdc2 := hc2.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)
        have hdv_anti : AntitoneOn (deriv vγ) (Set.Ioi 0) := antitoneOn_of_deriv_nonpos
          (convex_Ioi 0) hdc2.continuousOn (fun t ht ↦ ((hdc2.differentiableOn
            (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds
              (interior_subset ht))).differentiableWithinAt) fun t ht ↦
          (hconc t (interior_subset ht)).le
        have hdv_half : deriv vγ (xHat / 2) ≤ K := by
          have hx2 := half_pos hxHat
          have hev_left : vγ =ᶠ[𝓝 (xHat / 2)] fun t : ℝ ↦
              ((1 + δ * etaBar σ μ) * bγ ^ e / (δ * etaBar σ μ)) * t ^ p :=
            Eventually.mono (Ioo_mem_nhds hx2 hb_bd.1) fun t ht ↦ by dsimp only [vγ, e]; rw
              [cheapLowGammaSol_def, ite_eq_left ht.2, hm2_zero γ hγ, Real.exp_zero, mul_one]
          have hp_mul : (1 + δ * etaBar σ μ) / (δ * etaBar σ μ) * p = 1 := by
            dsimp only [p]; field_simp [hδ.ne', hη.ne', hden]
          rw [((hasDerivAt_const_mul_rpow hx2).congr_of_eventuallyEq hev_left).deriv,
            show p - 1 = -e by dsimp only [p, e]; field_simp [hden]; ring, Real.rpow_neg hx2.le,
            show ((1 + δ * etaBar σ μ) * bγ ^ e / (δ * etaBar σ μ)) * p * ((xHat / 2) ^ e)⁻¹ =
              ((1 + δ * etaBar σ μ) / (δ * etaBar σ μ) * p) * (bγ / (xHat / 2)) ^ e by
              rw [Real.div_rpow (hx2.trans hb_bd.1).le hx2.le]; ring, hp_mul, one_mul]
          exact Real.rpow_le_rpow (div_nonneg (hx2.trans hb_bd.1).le hx2.le)
            ((div_le_iff₀ hx2).mpr (by linarith [hb_bd.2])) (by positivity)
        have hlo_ge := lt_min hb_bd.1 (half_lt_self hxHat)
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (fun t (ht : t ∈ Set.Icc (min bγ xHat) (max bγ xHat)) ↦
            (hc2.differentiableOn (by norm_num)).differentiableAt
              (isOpen_Ioi.mem_nhds ((half_pos hxHat).trans (hlo_ge.trans_le ht.1))))
          (fun t ht ↦ by
            have ht_pos := (half_pos hxHat).trans (hlo_ge.trans_le ht.1)
            have hdv_nn : 0 ≤ deriv vγ t := by
              have := hmono.monotoneOn.derivWithin_nonneg (x := t)
              rwa [derivWithin_of_isOpen isOpen_Ioi ht_pos] at this
            rw [Real.norm_eq_abs, abs_of_nonneg hdv_nn]
            exact (hdv_anti (half_pos hxHat) ht_pos (hlo_ge.le.trans ht.1)).trans hdv_half)
          (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
        rw [norm_sub_rev (vγ bγ), norm_sub_rev bγ] at hmvt; simpa [Real.norm_eq_abs] using hmvt
      simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hvb_tend
    · rw [cheapCriticalSol_apply, ite_eq_right (hxHat.trans hgt).not_ge, ite_eq_right hgt.not_gt]
      have hlam := ((continuous_lambdaGammaCheap δ σ μ).continuousAt (x := g1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio g1))
      have hc32 : Tendsto (c32CheapCoeff δ σ μ) (𝓝[<] g1) (𝓝 (c42Coeff δ σ μ g1 xHat)) := by
        rw [c42Coeff_at_xHat hδ hσ hμ, c32CheapCoeff_def, alphaGammaCheap_gamma1Bar hδ hσ hμ,
          show c32CheapCoeff δ σ μ = _ from funext (c32CheapCoeff_def δ σ μ)]
        exact tendsto_const_nhds.div (((tendsto_const_nhds (x := σ ^ 2)).mul hα).mul (hlam.pow 2))
          (mul_ne_zero (mul_ne_zero (sq_pos_of_pos hσ).ne' one_ne_zero)
            (sq_pos_of_neg (lambdaGammaCheap_neg δ g1 hσ hμ)).ne')
      have hvb_eq : (1 + δ * etaBar σ μ) * xHat / (δ * etaBar σ μ) =
          c41Coeff δ σ μ g1 xHat * xHat ^ p := by
        rw [(cheapCriticalSol_eq_left_eval hδ hσ hμ).1]; dsimp only [xHat]
        rw [xHatCheap_def, etaBar_def]; field_simp [hδ.ne', hσ.ne', hμ.ne', hden]
      have hmid := (((tendsto_const_nhds (x := x)).sub hb).add
        ((tendsto_const_nhds (x := 1 + δ * etaBar σ μ)).mul hb |>.div_const (δ * etaBar σ μ))).add
        (tendsto_within_div_add (s := Set.Iio g1) (b := μ) (add_pos hδ hg1).ne')
      rw [hvb_eq] at hmid
      refine ((hc32.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (hlam.mul ((tendsto_const_nhds (x := x)).sub hxγ)))).add
        ((tendsto_within_self_div_add (s := Set.Iio g1) (add_pos hg1 hδ).ne').mul hmid)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hg1, hxγ.eventually (Iio_mem_nhds hgt)] with γ hγ
        (hxx : cheapRetentionLow δ σ μ γ < x)
      have hxb_eq : cheapXBThreshold δ σ μ γ (cheapBarrierLow δ σ μ γ) =
          cheapRetentionLow δ σ μ γ := by
        rw [cheapXBThreshold_def, hm2_zero γ hγ, neg_zero, Real.exp_zero]; rfl
      dsimp only [Function.comp_def]
      rw [cheapLowGammaSol_def, ite_eq_right ((prop6 hδ hσ hμ hγ).2.1.trans hxx).not_gt,
        hxb_eq, ite_eq_right hxx.not_gt, hm2_zero γ hγ, Real.exp_zero, mul_one]

end CheapAsymptotics

end Papers.arxiv_2312_17131

end
