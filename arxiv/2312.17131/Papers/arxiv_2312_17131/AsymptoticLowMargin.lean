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
public import Papers.arxiv_2312_17131.NonCheapLowMarginHighGamma
public import Papers.arxiv_2312_17131.NonCheapLowMarginThresholds
public import Papers.arxiv_2312_17131.NonCheapLowMarginRoots

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Asymptotic Behavior for Low-Margin Non-Cheap Reinsurance

Formalizes the low-margin non-cheap (`\eta < \mu < 2\eta`) asymptotic limits summarized in
Remark 8 of `Document_5.tex` (`arXiv:2312.17131v2`) by Kelbert and Moreno-Franco (originally
detailed in Subsection 4.1.2 of `arXiv:2312.17131v1`), under standard Lean axioms.

## Main declarations

* High-`\gamma` trajectory and singular limit: `continuousOn_lowMarginBarrierHigh`,
  `strictMonoOn_lowMarginBarrierHigh`, `tendsto_lowMarginBarrierHigh_gamma1`,
  `lowMarginSingularBarrier`, `lowMarginSingularBarrier_gt_xBar`,
  `g2Func_sub_lowMarginSingularBarrier`, `tendsto_lowMarginBarrierHigh_atTop`,
  `lowMarginSingularM`, `tendsto_lowMarginM_lowMarginBarrierHigh`,
  `tendsto_c23Coeff_lowMarginBarrierHigh`, `lowMarginSingularSol`,
  `tendsto_lowMarginHighGammaSol_atTop`.
* Critical boundary `\gamma = \gamma_1` from above: `inv_lambdaGamma_gamma1_eq_1`,
  `inv_lambdaGamma_gamma1_eq_2`, `lowMarginCriticalM`, `lowMarginM_at_xBarThreshold`,
  `c23Coeff_at_xBarThreshold`, `lowMarginCriticalSol`, `lowMarginCriticalSol_isHjbSolution`,
  `tendsto_lowMarginHighGammaSol_nhdsGT_gamma1`.
* Below-`\gamma_1` trajectories `\eqref{r3.16}` and boundary limits:
  `lowMarginZeroGammaM_eq_f3_sub_f4`, `lowMarginBMax_eq_f3_sub_f4`,
  `continuousOn_lowMarginZeroGammaM`, `continuousOn_lowMarginBMax`,
  `tendsto_lowMarginZeroGammaM_gamma2`, `tendsto_lowMarginBMax_gamma2`,
  `tendsto_lowMarginZeroGammaM_gamma1`, `tendsto_lowMarginBMax_gamma1`,
  `tendsto_fBarFunc_alphaGamma_gamma1`.

## Source correspondence

* `Document_5.tex` (`arXiv:2312.17131v2`): Remark 8 (detailed in Subsection 4.1.2 of
  `OPR_one_barrier_claims_12_12_23.tex`, `arXiv:2312.17131v1`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2312_17131

/-! ### Private Limit, Shift-Invariance, and Continuity Helpers -/

private lemma hasDerivAt_exp_sub (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * (t - b))) (a * Real.exp (a * (x - b))) x := by
  simpa [mul_comm] using (((hasDerivAt_id' x).sub_const b).const_mul a).exp

private lemma hasDerivAt_if_lt_Ioi {f₁ f₂ f₁' f₂' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf₁ : ∀ x ∈ Set.Ioc 0 c, HasDerivAt f₁ (f₁' x) x) (hf₂ : ∀ x ≥ c, HasDerivAt f₂ (f₂' x) x)
    (hval : f₁ c = f₂ c) (hd : f₁' c = f₂' c) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ if t < c then f₁ t else f₂ t) (if x < c then f₁' x else f₂' x) x :=
  ((hasDerivAt_piecewise_two_knots_Ioi (half_pos hc) (half_lt_self hc)
    (fun y hy ↦ hf₁ y ⟨hy.1, hy.2.trans (half_le_self hc.le)⟩)
    (fun y hy ↦ hf₁ y ⟨(half_pos hc).trans_le hy.1, hy.2⟩) hf₂ rfl hval rfl hd hx)
    |>.congr_of_eventuallyEq (.of_forall fun _ ↦ by
      dsimp only; split_ifs <;> first | rfl | linarith))
    |>.congr_deriv (by split_ifs <;> first | rfl | linarith)

private lemma continuousOn_if_lt_of_continuous {f₁ f₂ : ℝ → ℝ} {c : ℝ} {s : Set ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hmatch : f₁ c = f₂ c) :
    ContinuousOn (fun x ↦ if x < c then f₁ x else f₂ x) s :=
  ContinuousOn.if (p := fun x ↦ x < c) (fun _ ha ↦ by
    rw [show {x : ℝ | x < c} = Set.Iio c from rfl, frontier_Iio] at ha
    exact (Set.mem_singleton_iff.mp ha.2) ▸ hmatch)
    (hf₁.continuousOn.mono Set.inter_subset_left) hf₂.continuousOn

private lemma tendsto_within_div_add {a b g : ℝ} {s : Set ℝ} (hne : a + g ≠ 0) :
    Tendsto (fun γ : ℝ ↦ b / (a + γ)) (𝓝[s] g) (𝓝 (b / (a + g))) :=
  (continuousAt_const.div (continuousAt_const.add continuousAt_id) hne).continuousWithinAt

private lemma tendsto_within_self_div_add {a g : ℝ} {s : Set ℝ} (hne : g + a ≠ 0) :
    Tendsto (fun γ : ℝ ↦ γ / (γ + a)) (𝓝[s] g) (𝓝 (g / (g + a))) :=
  (continuousAt_id.div (continuousAt_id.add continuousAt_const) hne).continuousWithinAt

private lemma tendsto_within_mul_div_add_sq {a b g : ℝ} {s : Set ℝ} (hne : a + g ≠ 0) :
    Tendsto (fun γ : ℝ ↦ b * γ / (a + γ) ^ 2) (𝓝[s] g) (𝓝 (b * g / (a + g) ^ 2)) :=
  ((continuousAt_const.mul continuousAt_id).div ((continuousAt_const.add continuousAt_id).pow 2)
    (pow_ne_zero 2 hne)).continuousWithinAt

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
  · exact (le_of_tendsto_of_tendsto htend0 tendsto_const_nhds (Eventually.mono
      (Ioo_mem_nhdsGT (half_pos hxy)) fun _ ht ↦ (hmono ht.1 (half_pos hxy) ht.2).le)).trans_lt
      (hmono (half_pos hxy) hxy (half_lt_self hxy))
  · exact hmono hx_pos (hx_pos.trans hxy) hxy

private lemma continuousOn_inv_of {f g gInv : ℝ → ℝ} {lo hi : ℝ} {s : Set ℝ}
    (hg : StrictMonoOn g (Set.Ici 0)) (hf : ContinuousOn f s) (hs : IsOpen s)
    (hmem : ∀ γ ∈ s, f γ ∈ Set.Ioo lo hi)
    (hspec : ∀ y ∈ Set.Ioo lo hi, 0 < gInv y ∧ g (gInv y) = y) :
    ContinuousOn (fun γ ↦ gInv (f γ)) s := fun γ₀ hγ₀ ↦
  ((continuousAt_inv_of_strictMonoOn hg (hspec _ (hmem γ₀ hγ₀)).1 (Eventually.mono
    (Ioo_mem_nhds (hmem γ₀ hγ₀).1 (hmem γ₀ hγ₀).2) fun y hy ↦ ⟨(hspec y hy).2,
      (hspec y hy).1.le⟩)).comp (hf.continuousAt (hs.mem_nhds hγ₀))).continuousWithinAt

private lemma strictMonoOn_inv_of {f g u : ℝ → ℝ} {s : Set ℝ} (hg : StrictMonoOn g (Set.Ici 0))
    (hf : StrictMonoOn f s) (hspec : ∀ γ ∈ s, 0 < u γ ∧ g (u γ) = f γ) : StrictMonoOn u s :=
  fun γ₁ h₁ γ₂ h₂ hlt ↦ by
    by_contra hle; push Not at hle
    have := hg.monotoneOn (hspec γ₂ h₂).1.le (hspec γ₁ h₁).1.le hle
    rw [(hspec γ₁ h₁).2, (hspec γ₂ h₂).2] at this; linarith [hf h₁ h₂ hlt]

private lemma ratio_exp_eval {a₁ a₂ θ₁ θ₂ η δ u : ℝ} (ha1 : 0 < a₁) (ha2 : 0 < a₂) (ht : θ₂ < θ₁)
    (hδ : 0 < δ) (hden : 0 < δ - η * θ₁) (hnum : 0 < δ - η * θ₂)
    (hu : u = (1 / (θ₁ - θ₂)) * Real.log ((a₂ * (δ - η * θ₂)) / (a₁ * (δ - η * θ₁)))) :
    (a₁ * Real.exp (θ₁ * u) - a₂ * Real.exp (θ₂ * u)) /
      (a₁ * θ₁ * Real.exp (θ₁ * u) - a₂ * θ₂ * Real.exp (θ₂ * u)) = η / δ := by
  have hexp : Real.exp ((θ₁ - θ₂) * u) = (a₂ * (δ - η * θ₂)) / (a₁ * (δ - η * θ₁)) := by
    rw [hu, show (θ₁ - θ₂) * ((1 / (θ₁ - θ₂)) *
        Real.log ((a₂ * (δ - η * θ₂)) / (a₁ * (δ - η * θ₁)))) =
        Real.log ((a₂ * (δ - η * θ₂)) / (a₁ * (δ - η * θ₁))) by
      rw [← mul_assoc, mul_one_div_cancel (sub_pos.mpr ht).ne', one_mul],
      Real.exp_log (div_pos (mul_pos ha2 hnum) (mul_pos ha1 hden))]
  set B : ℝ := a₂ * Real.exp (θ₂ * u) / (δ - η * θ₁); have hB : 0 < B := by positivity
  have he1 : a₁ * Real.exp (θ₁ * u) = (δ - η * θ₂) * B := by
    rw [show θ₁ * u = (θ₁ - θ₂) * u + θ₂ * u by ring, Real.exp_add, hexp]
    dsimp only [B]; field_simp [ha1.ne', hden.ne']
  have he2 : a₂ * Real.exp (θ₂ * u) = (δ - η * θ₁) * B := by dsimp only [B]; field_simp [hden.ne']
  rw [mul_right_comm a₁, mul_right_comm a₂, he1, he2, div_eq_div_iff (by
    rw [show (δ - η * θ₂) * B * θ₁ - (δ - η * θ₁) * B * θ₂ = δ * (θ₁ - θ₂) * B by ring]
    positivity) hδ.ne']; ring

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
    (hfg : ∀ᶠ γ in F, 0 < u γ ∧ u γ < uInf ∧ g (u γ) = f γ)
    (hf : Tendsto f F (𝓝 (g uInf))) : Tendsto u F (𝓝 uInf) := by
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
    tendsto_const_nhds (tendsto_zero_iff_norm_tendsto_zero.mp hc) (.of_forall fun _ ↦ norm_nonneg _)
    ?_)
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
    have hdiv : Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)) / (γ + δ) =
        Real.sqrt (η ^ 2 / (γ + δ) ^ 2 + 2 * σ ^ 2 / (γ + δ)) := by
      rw [show η ^ 2 / (γ + δ) ^ 2 + 2 * σ ^ 2 / (γ + δ) = (η ^ 2 + 2 * σ ^ 2 * (δ + γ)) /
        (γ + δ) ^ 2 by field_simp [hγδ.ne']; ring, Real.sqrt_div (by positivity),
        Real.sqrt_sq hγδ.le]
    rw [lambdaGamma_def, ← hdiv]; ring
  have hadd : Tendsto (fun γ : ℝ ↦ γ + δ) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
  rw [tendsto_congr' hev]; simpa using (((tendsto_const_nhds (x := -η)).div_atTop hadd).sub
    (Real.continuous_sqrt.continuousAt.tendsto.comp (((tendsto_const_nhds (x := η ^ 2)).div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hadd)).add
      ((tendsto_const_nhds (x := 2 * σ ^ 2)).div_atTop hadd)))).div_const (σ ^ 2)

private lemma tendsto_div_add_atTop (δ : ℝ) : Tendsto (fun γ : ℝ ↦ γ / (γ + δ)) atTop (𝓝 1) := by
  have hev : (fun γ : ℝ ↦ γ / (γ + δ)) =ᶠ[atTop] fun γ : ℝ ↦ (1 + δ / γ)⁻¹ := by
    filter_upwards [eventually_gt_atTop (max 0 (-δ))] with γ hγ
    have := (le_max_left 0 (-δ)).trans_lt hγ; have : 0 < γ + δ := by linarith [le_max_right 0 (-δ)]
    field_simp [this.ne']
  rw [tendsto_congr' hev]; simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := δ)).div_atTop tendsto_id)).inv₀ (by norm_num)

private lemma rpow_inv_mul_neg_inv {a b : ℝ} (ha : 0 < a) : a ^ (1 / b) * a ^ (-1 / b) = 1 := by
  rw [← Real.rpow_add ha, show 1 / b + -1 / b = 0 by ring, Real.rpow_zero]

private lemma continuous_lambdaGamma_local (δ σ η : ℝ) : Continuous (lambdaGamma δ σ η) := by
  rw [show lambdaGamma δ σ η = _ from funext (lambdaGamma_def δ σ η)]
  exact (continuous_const.sub ((continuous_const.add
    (continuous_const.mul (continuous_const.add continuous_id))).sqrt)).div_const _

private lemma continuousOn_f1Func_local {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    ContinuousOn (f1Func δ σ η) (Set.Ioi 0) :=
  (((continuousOn_const.mul continuousOn_id).div
    (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
    fun _ (hγ : 0 < _) ↦ mul_ne_zero hδ.ne' (add_pos hδ hγ).ne').sub
    (continuousOn_const.div (continuousOn_const.add ((continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id))).sqrt))
      fun _ _ ↦ (add_pos_of_pos_of_nonneg hη (Real.sqrt_nonneg _)).ne')).congr
    fun _ hγ ↦ f1Func_eq hδ hσ hη hγ

private lemma lowMarginLeftBranch_shift {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M x : ℝ) :
    lowMarginLeftBranch δ σ μ η M x = Real.exp M * lowMarginLeftBranch δ σ μ η 0 x := by
  have heq : eqxoParamInv δ σ μ η M x = eqxoParamInv δ σ μ η 0 x - M := by
    refine eq_sub_of_add_eq ((strictMono_eqxoParam hδ hσ hη hημ 0).injective ?_)
    have hs : ∀ z, eqxoParam δ σ μ η M z = eqxoParam δ σ μ η 0 (z + M) := fun _ ↦ by
      simp only [eqxoParam_apply, add_zero]; ring
    rw [← hs, eqxoParam_eqxoParamInv hδ hσ hη hημ M x, eqxoParam_eqxoParamInv hδ hσ hη hημ 0 x]
  rw [lowMarginLeftBranch_apply, lowMarginLeftBranch_apply, heq,
    show -(eqxoParamInv δ σ μ η 0 x - M) = M + -eqxoParamInv δ σ μ η 0 x by ring, Real.exp_add,
    show M + (eqxoParamInv δ σ μ η 0 x - M) = 0 + eqxoParamInv δ σ μ η 0 x by ring]; ring

/-! ### Part 1: High-`\gamma` Regime (`\gamma > \gamma_1`) and Singular Limit -/

section HighMarginAsymptotics

private lemma continuous_sub_exp_div (a b θ₁ θ₂ d : ℝ) :
    Continuous (fun x ↦ (a * Real.exp (θ₁ * x) - b * Real.exp (θ₂ * x)) / d) :=
  ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      continuous_id)))).div_const d

private lemma continuous_h2Func_local (δ σ μ η : ℝ) : Continuous (h2Func δ σ μ η) := by
  rw [show h2Func δ σ μ η = _ from funext (h2Func_apply δ σ μ η)]
  exact continuous_sub_exp_div _ _ _ _ _

private lemma continuous_deriv_h2Func_local (δ σ μ η : ℝ) :
    Continuous (deriv (h2Func δ σ μ η)) := by
  rw [show deriv (h2Func δ σ μ η) = _ from funext (deriv_h2Func δ σ μ η)]
  exact continuous_sub_exp_div _ _ _ _ _

private lemma strictMonoOn_g2Func_Ici {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) : StrictMonoOn (g2Func δ σ μ η) (Set.Ici 0) :=
  strictMonoOn_Ici_of_Ioi (l3 hδ hσ hη hημ hμ2η).1 (by
    rw [show g2Func δ σ μ η 0 = (2 * η - μ) / (2 * δ) by
      rw [g2Func_apply, h2Func_zero hδ hσ hη, deriv_h2Func_zero hδ hσ hη, div_one]]
    exact (l3 hδ hσ hη hημ hμ2η).2.1)

private lemma f1Func_lt_div_local {δ σ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hγ : 0 < γ) : f1Func δ σ η γ < η / δ := by
  rw [f1Func_eq hδ hσ hη hγ]
  have h1 : η * γ / (δ * (δ + γ)) < η / δ := by
    rw [div_lt_div_iff₀ (mul_pos hδ (add_pos hδ hγ)) hδ]; nlinarith [mul_pos hη (sq_pos_of_pos hδ)]
  linarith [show 0 < σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) by positivity]

private lemma f1Func_mem_g2_range_local {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : gamma1Threshold δ σ μ η < γ) :
    f1Func δ σ η γ ∈ Set.Ioo ((2 * η - μ) / (2 * δ)) (1 / thetaPos δ σ η) := by
  have hμ := hη.trans hημ; have hγ1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  obtain ⟨hf_mono, _, _, _, hηδ_tp, _, _⟩ := l2 hδ hσ hη
  exact ⟨by rw [← f1Func_gamma1Threshold hδ hσ hη hμ hμ2η]; exact hf_mono hγ1 (hγ1.trans hγ) hγ,
    (f1Func_lt_div_local hδ hσ hη (hγ1.trans hγ)).trans hηδ_tp⟩

/-- Continuity of `\gamma \mapsto b_\gamma` on `(\gamma_1, \infty)`. -/
theorem continuousOn_lowMarginBarrierHigh {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    ContinuousOn (lowMarginBarrierHigh δ σ μ η) (Set.Ioi (gamma1Threshold δ σ μ η)) := by
  have hγ1 := gamma1Threshold_pos hδ hσ (hη.trans hημ) hμ2η
  rw [show lowMarginBarrierHigh δ σ μ η = fun γ ↦
    xBarThreshold δ σ μ η + g2Inv δ σ μ η (f1Func δ σ η γ) from
      funext (lowMarginBarrierHigh_apply δ σ μ η)]
  exact continuousOn_const.add (continuousOn_inv_of (strictMonoOn_g2Func_Ici hδ hσ hη hημ hμ2η)
    ((continuousOn_f1Func_local hδ hσ hη).mono fun _ hγ ↦ hγ1.trans hγ) isOpen_Ioi
    (fun _ hγ ↦ f1Func_mem_g2_range_local hδ hσ hη hημ hμ2η hγ)
    fun _ hy ↦ g2Inv_spec hδ hσ hη hημ hμ2η hy)

/-- Strict monotonicity of `\gamma \mapsto b_\gamma` on `(\gamma_1, \infty)`. -/
theorem strictMonoOn_lowMarginBarrierHigh {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    StrictMonoOn (lowMarginBarrierHigh δ σ μ η) (Set.Ioi (gamma1Threshold δ σ μ η)) := by
  have hγ1 := gamma1Threshold_pos hδ hσ (hη.trans hημ) hμ2η
  have hmono := strictMonoOn_inv_of (s := Set.Ioi (gamma1Threshold δ σ μ η))
    (strictMonoOn_g2Func_Ici hδ hσ hη hημ hμ2η)
    (fun _ h₁ _ h₂ hlt ↦ (l2 hδ hσ hη).1 (hγ1.trans h₁) (hγ1.trans h₂) hlt)
    fun _ hγ ↦ g2Inv_spec hδ hσ hη hημ hμ2η (f1Func_mem_g2_range_local hδ hσ hη hημ hμ2η hγ)
  exact fun _ h₁ _ h₂ hlt ↦ by
    rw [lowMarginBarrierHigh_apply, lowMarginBarrierHigh_apply]; linarith [hmono h₁ h₂ hlt]

/-- Right limit `\lim_{\gamma \downarrow \gamma_1} b_\gamma = \bar{x}`. -/
theorem tendsto_lowMarginBarrierHigh_gamma1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (lowMarginBarrierHigh δ σ μ η) (𝓝[>] (gamma1Threshold δ σ μ η))
      (𝓝 (xBarThreshold δ σ μ η)) := by
  have hμ := hη.trans hημ; have hγ1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  have hf_tend : Tendsto (f1Func δ σ η) (𝓝[>] (gamma1Threshold δ σ μ η))
      (𝓝 (g2Func δ σ μ η 0)) := by
    rw [show g2Func δ σ μ η 0 = (2 * η - μ) / (2 * δ) by
        rw [g2Func_apply, h2Func_zero hδ hσ hη, deriv_h2Func_zero hδ hσ hη, div_one],
      ← f1Func_gamma1Threshold hδ hσ hη hμ hμ2η]
    exact ((continuousOn_f1Func_local hδ hσ hη).continuousAt
      (isOpen_Ioi.mem_nhds hγ1)).tendsto.mono_left nhdsWithin_le_nhds
  have h0 := tendsto_inv_right_of_strictMono (strictMonoOn_g2Func_Ici hδ hσ hη hημ hμ2η) hf_tend
    (eventually_nhdsWithin_of_forall fun _ hγ ↦
      g2Inv_spec hδ hσ hη hημ hμ2η (f1Func_mem_g2_range_local hδ hσ hη hημ hμ2η hγ))
  have ht := (tendsto_const_nhds (x := xBarThreshold δ σ μ η)).add h0; rw [add_zero] at ht
  exact ht.congr fun _ ↦ (lowMarginBarrierHigh_apply _ _ _ _ _).symm

/-- Singular-control limiting barrier
`b_\infty = \bar{x} + g_2^{-1}(\eta / \delta)` in the low-margin regime (L948). -/
def lowMarginSingularBarrier (δ σ μ η : ℝ) : ℝ :=
  xBarThreshold δ σ μ η + (1 / (thetaPos δ σ η - thetaNeg δ σ η)) *
    Real.log ((a2Coeff δ σ μ η * (δ - η * thetaNeg δ σ η)) /
      (a1Coeff δ σ μ η * (δ - η * thetaPos δ σ η)))
/-- Definitional unfolding lemma for `lowMarginSingularBarrier`. -/
theorem lowMarginSingularBarrier_def : lowMarginSingularBarrier = fun δ σ μ η ↦
    xBarThreshold δ σ μ η + (1 / (thetaPos δ σ η - thetaNeg δ σ η)) *
      Real.log ((a2Coeff δ σ μ η * (δ - η * thetaNeg δ σ η)) /
        (a1Coeff δ σ μ η * (δ - η * thetaPos δ σ η))) := by rfl
@[simp] theorem lowMarginSingularBarrier_apply (δ σ μ η : ℝ) :
    lowMarginSingularBarrier δ σ μ η = xBarThreshold δ σ μ η +
      (1 / (thetaPos δ σ η - thetaNeg δ σ η)) *
        Real.log ((a2Coeff δ σ μ η * (δ - η * thetaNeg δ σ η)) /
          (a1Coeff δ σ μ η * (δ - η * thetaPos δ σ η))) := by rfl

private lemma delta_sub_eta_thetaPos_pos_local {δ σ : ℝ} (η : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) :
    0 < δ - η * thetaPos δ σ η := by
  have := thetaPos_pos (η := η) hδ hσ
  linarith [thetaPos_quad_eq (η := η) hδ.le hσ.ne',
    show 0 < (1 / 2) * σ ^ 2 * (thetaPos δ σ η) ^ 2 by positivity]

/-- Strict ordering `\bar{x} < b_\infty` in the low-margin regime `\eta < \mu < 2\eta`. -/
theorem lowMarginSingularBarrier_gt_xBar {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    xBarThreshold δ σ μ η < lowMarginSingularBarrier δ σ μ η := by
  have ha1 := a1Coeff_pos hδ hσ hη hμ2η; have htp := thetaPos_pos (η := η) hδ hσ
  have htn := thetaNeg_neg hδ.le hσ hη; have hden := delta_sub_eta_thetaPos_pos_local η hδ hσ
  have h0_lt : δ * h2Func δ σ μ η 0 - η * deriv (h2Func δ σ μ η) 0 < 0 := by
    rw [h2Func_zero hδ hσ hη, deriv_h2Func_zero hδ hσ hη, mul_one,
      show δ * ((2 * η - μ) / (2 * δ)) = η - μ / 2 by field_simp [hδ.ne']]; linarith
  have hratio_gt : 1 < (a2Coeff δ σ μ η * (δ - η * thetaNeg δ σ η)) /
      (a1Coeff δ σ μ η * (δ - η * thetaPos δ σ η)) := by
    rw [one_lt_div (mul_pos ha1 hden), h2Func_apply, deriv_h2Func] at *
    simp only [mul_zero, Real.exp_zero, mul_one] at h0_lt
    rw [show δ * ((a1Coeff δ σ μ η - a2Coeff δ σ μ η) / (thetaPos δ σ η - thetaNeg δ σ η)) -
        η * ((a1Coeff δ σ μ η * thetaPos δ σ η - a2Coeff δ σ μ η * thetaNeg δ σ η) /
          (thetaPos δ σ η - thetaNeg δ σ η)) = (a1Coeff δ σ μ η * (δ - η * thetaPos δ σ η) -
          a2Coeff δ σ μ η * (δ - η * thetaNeg δ σ η)) / (thetaPos δ σ η - thetaNeg δ σ η) by ring,
      div_neg_iff] at h0_lt
    rcases h0_lt with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  rw [lowMarginSingularBarrier_apply]
  exact lt_add_of_pos_right _ (mul_pos (one_div_pos.mpr (sub_pos.mpr (htn.trans htp)))
    (Real.log_pos hratio_gt))

/-- Smooth-fit evaluation `g_2(b_\infty - \bar{x}) = \eta / \delta`. -/
theorem g2Func_sub_lowMarginSingularBarrier {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    g2Func δ σ μ η (lowMarginSingularBarrier δ σ μ η - xBarThreshold δ σ μ η) = η / δ := by
  have htp := thetaPos_pos (η := η) hδ hσ; have htn := thetaNeg_neg hδ.le hσ hη
  rw [g2Func_apply, h2Func_apply, deriv_h2Func,
    div_div_div_cancel_right₀ (sub_pos.mpr (htn.trans htp)).ne']
  exact ratio_exp_eval (u := lowMarginSingularBarrier δ σ μ η - xBarThreshold δ σ μ η)
    (a1Coeff_pos hδ hσ hη hμ2η) (a2Coeff_pos hδ hσ hη hημ hμ2η) (htn.trans htp) hδ
    (delta_sub_eta_thetaPos_pos_local η hδ hσ) (by linarith [mul_neg_of_pos_of_neg hη htn])
    (by simp only [lowMarginSingularBarrier_apply, add_sub_cancel_left])

private lemma lowMarginBarrierHigh_lt_singular {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : gamma1Threshold δ σ μ η < γ) :
    lowMarginBarrierHigh δ σ μ η γ < lowMarginSingularBarrier δ σ μ η := by
  have hf_lt := f1Func_lt_div_local hδ hσ hη
    ((gamma1Threshold_pos hδ hσ (hη.trans hημ) hμ2η).trans hγ)
  have hs := g2Inv_spec hδ hσ hη hημ hμ2η (f1Func_mem_g2_range_local hδ hσ hη hημ hμ2η hγ)
  have hu := sub_pos.mpr (lowMarginSingularBarrier_gt_xBar hδ hσ hη hημ hμ2η)
  rw [lowMarginBarrierHigh_apply]; by_contra hle; push Not at hle
  have h1 := (l3 hδ hσ hη hημ hμ2η).1.monotoneOn hu hs.1 (by linarith)
  rw [hs.2, g2Func_sub_lowMarginSingularBarrier hδ hσ hη hημ hμ2η] at h1; linarith

/-- Convergence `\lim_{\gamma \uparrow \infty} b_\gamma = b_\infty` in the low-margin regime. -/
theorem tendsto_lowMarginBarrierHigh_atTop {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (lowMarginBarrierHigh δ σ μ η) atTop (𝓝 (lowMarginSingularBarrier δ σ μ η)) := by
  set uInf := lowMarginSingularBarrier δ σ μ η - xBarThreshold δ σ μ η
  have h0 : Tendsto (fun γ ↦ g2Inv δ σ μ η (f1Func δ σ η γ)) atTop (𝓝 uInf) := by
    refine tendsto_inv_atTop_of_strictMono (f := f1Func δ σ η)
      (strictMonoOn_g2Func_Ici hδ hσ hη hημ hμ2η)
      (sub_pos.mpr (lowMarginSingularBarrier_gt_xBar hδ hσ hη hημ hμ2η))
      ((eventually_gt_atTop (gamma1Threshold δ σ μ η)).mono fun γ hγ ↦ ?_)
      ((g2Func_sub_lowMarginSingularBarrier hδ hσ hη hημ hμ2η).symm ▸ (l2 hδ hσ hη).2.2.1)
    have hs := g2Inv_spec hδ hσ hη hημ hμ2η (f1Func_mem_g2_range_local hδ hσ hη hημ hμ2η hγ)
    have hlt := lowMarginBarrierHigh_lt_singular hδ hσ hη hημ hμ2η hγ
    rw [lowMarginBarrierHigh_apply] at hlt; exact ⟨hs.1, by dsimp only [uInf]; linarith, hs.2⟩
  have ht := (tendsto_const_nhds (x := xBarThreshold δ σ μ η)).add h0
  dsimp only [uInf] at ht; rw [add_sub_cancel] at ht
  exact ht.congr fun _ ↦ (lowMarginBarrierHigh_apply _ _ _ _ _).symm

/-- Limiting shift parameter `M(b_\infty) = \ln(c_{2,2}^{1/(1+\delta\bar{\eta})} /
h'_2(b_\infty - \bar{x}))` (L950). -/
def lowMarginSingularM (δ σ μ η : ℝ) : ℝ :=
  Real.log ((c22Coeff δ σ μ η) ^ (1 / (1 + δ * etaBar σ μ)) /
    deriv (h2Func δ σ μ η) (lowMarginSingularBarrier δ σ μ η - xBarThreshold δ σ μ η))
/-- Definitional unfolding lemma for `lowMarginSingularM`. -/
theorem lowMarginSingularM_def : lowMarginSingularM = fun δ σ μ η ↦
    Real.log ((c22Coeff δ σ μ η) ^ (1 / (1 + δ * etaBar σ μ)) /
      deriv (h2Func δ σ μ η) (lowMarginSingularBarrier δ σ μ η - xBarThreshold δ σ μ η)) := by rfl
@[simp] theorem lowMarginSingularM_apply (δ σ μ η : ℝ) :
    lowMarginSingularM δ σ μ η = Real.log ((c22Coeff δ σ μ η) ^ (1 / (1 + δ * etaBar σ μ)) /
      deriv (h2Func δ σ μ η) (lowMarginSingularBarrier δ σ μ η - xBarThreshold δ σ μ η)) := by rfl

private lemma tendsto_const_div_add_atTop (a b : ℝ) :
    Tendsto (fun γ : ℝ ↦ b / (a + γ)) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := b)).div_atTop ((tendsto_const_nhds (x := a)).add_atTop tendsto_id)

private lemma tendsto_exp_lowMarginM_atTop {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (fun γ ↦ Real.exp (lowMarginM δ σ μ η γ (lowMarginBarrierHigh δ σ μ η γ))) atTop
      (𝓝 ((c22Coeff δ σ μ η) ^ (1 / (1 + δ * etaBar σ μ)) /
        deriv (h2Func δ σ μ η) (lowMarginSingularBarrier δ σ μ η - xBarThreshold δ σ μ η))) := by
  set uInf := lowMarginSingularBarrier δ σ μ η - xBarThreshold δ σ μ η
  let c := (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ))
  have hμ := hη.trans hημ; have hc22 := c22Coeff_pos hδ hσ hη hημ hμ2η
  have hu :=
    (tendsto_lowMarginBarrierHigh_atTop hδ hσ hη hημ hμ2η).sub_const (xBarThreshold δ σ μ η)
  have hlam := tendsto_lambdaGamma_div_add (δ := δ) (η := η) hσ
  have hnum_sub0 : Tendsto (fun γ : ℝ ↦ η * (γ / (γ + δ)) * (lambdaGamma δ σ η γ / (γ + δ)))
      atTop (𝓝 0) := by
    simpa only [mul_one, mul_zero] using
      ((tendsto_const_nhds (x := η)).mul (tendsto_div_add_atTop δ)).mul hlam
  have hnum_sub : Tendsto (fun γ : ℝ ↦ lambdaGamma δ σ η γ * η * γ / (δ + γ) ^ 2) atTop (𝓝 0) :=
    hnum_sub0.congr' ((eventually_gt_atTop (-δ)).mono fun γ hγ ↦ by
      dsimp only; rw [add_comm δ γ]; field_simp [(by linarith : γ + δ ≠ 0)])
  have hmul_lam : Tendsto (fun γ : ℝ ↦ lambdaGamma δ σ η γ * δ / (δ + γ)) atTop (𝓝 0) :=
    (by simpa [mul_comm, mul_div_assoc'] using (tendsto_const_nhds (x := δ)).mul hlam :
      Tendsto (fun γ : ℝ ↦ lambdaGamma δ σ η γ * δ / (γ + δ)) atTop (𝓝 0)).congr
      fun γ ↦ by rw [add_comm δ γ]
  have hden := (tendsto_const_nhds (x := c)).mul (((continuous_deriv_h2Func_local δ σ μ
    η).continuousAt.tendsto.comp hu).sub (hmul_lam.mul
      ((continuous_h2Func_local δ σ μ η).continuousAt.tendsto.comp hu)))
  simp only [Function.comp_def, zero_mul, sub_zero] at hden
  have hden_ne : c * deriv (h2Func δ σ μ η) uInf ≠ 0 := by
    have := deriv_h2Func_pos hδ hσ hη hημ hμ2η uInf; dsimp only [c]; positivity
  have hlim := ((tendsto_div_add_atTop δ).sub hnum_sub).div hden hden_ne
  rw [sub_zero, show 1 / (c * deriv (h2Func δ σ μ η) uInf) = (c22Coeff δ σ μ η) ^
      (1 / (1 + δ * etaBar σ μ)) / deriv (h2Func δ σ μ η) uInf by
    dsimp only [c]; rw [div_eq_div_iff hden_ne (deriv_h2Func_pos hδ hσ hη hημ hμ2η uInf).ne',
      one_mul, ← mul_assoc, rpow_inv_mul_neg_inv hc22 (b := 1 + δ * etaBar σ μ), one_mul]] at hlim
  exact hlim.congr' ((eventually_gt_atTop (gamma1Threshold δ σ μ η)).mono fun γ hγ ↦
    (exp_lowMarginM hδ hσ hη hημ hμ2η ((gamma1Threshold_pos hδ hσ hμ hμ2η).trans hγ)
      (xBarThreshold_lt_lowMarginBarrierHigh hδ hσ hη hημ hμ2η hγ).le).symm)

/-- Convergence `\lim_{\gamma \uparrow \infty} M(b_\gamma) = M(b_\infty)`. -/
theorem tendsto_lowMarginM_lowMarginBarrierHigh {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (fun γ ↦ lowMarginM δ σ μ η γ (lowMarginBarrierHigh δ σ μ η γ)) atTop
      (𝓝 (lowMarginSingularM δ σ μ η)) := by
  have hpos := div_pos (Real.rpow_pos_of_pos (c22Coeff_pos hδ hσ hη hημ hμ2η)
    (1 / (1 + δ * etaBar σ μ))) (deriv_h2Func_pos hδ hσ hη hημ hμ2η
      (lowMarginSingularBarrier δ σ μ η - xBarThreshold δ σ μ η))
  rw [lowMarginSingularM_apply]; exact ((Real.continuousAt_log hpos.ne').tendsto.comp
    (tendsto_exp_lowMarginM_atTop hδ hσ hη hημ hμ2η)).congr fun _ ↦ by simp

/-- Limit `\lim_{\gamma \uparrow \infty} c_{2,3}(b_\gamma) = 0`. -/
theorem tendsto_c23Coeff_lowMarginBarrierHigh {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (fun γ ↦ c23Coeff δ σ μ η γ (lowMarginBarrierHigh δ σ μ η γ)) atTop (𝓝 0) := by
  have hh := (continuous_h2Func_local δ σ μ η).continuousAt.tendsto.comp
    ((tendsto_lowMarginBarrierHigh_atTop hδ hσ hη hημ hμ2η).sub_const (xBarThreshold δ σ μ η))
  have ht1 := ((((tendsto_exp_lowMarginM_atTop hδ hσ hη hημ hμ2η).mul_const δ).mul_const
    ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)))).mul
    (tendsto_const_div_add_atTop δ 1)).mul hh
  simp only [Function.comp_def, mul_one_div, mul_zero, zero_mul] at ht1
  have ht2_0 : Tendsto (fun γ : ℝ ↦ η * (γ / (γ + δ)) * (1 / (δ + γ))) atTop (𝓝 0) := by
    simpa only [mul_one, mul_zero] using ((tendsto_const_nhds (x := η)).mul
      (tendsto_div_add_atTop δ)).mul (tendsto_const_div_add_atTop δ 1)
  have ht2 : Tendsto (fun γ : ℝ ↦ η * γ / (δ + γ) ^ 2) atTop (𝓝 0) :=
    ht2_0.congr' ((eventually_gt_atTop 0).mono fun γ hγ ↦ by
      dsimp only; rw [add_comm δ γ]; field_simp [(by positivity : γ + δ ≠ 0)])
  rw [show (fun γ ↦ c23Coeff δ σ μ η γ (lowMarginBarrierHigh δ σ μ η γ)) = _ from
    funext fun γ ↦ c23Coeff_apply δ σ μ η γ _]; simpa only [sub_zero] using ht1.sub ht2

/-- Singular-control limiting value function `v_{b_\infty}(x)` in `\eqref{v_inf1}` for
low-margin non-cheap reinsurance (`\eta < \mu < 2\eta`). -/
def lowMarginSingularSol (δ σ μ η x : ℝ) : ℝ :=
  let xBar := xBarThreshold δ σ μ η; let bInf := lowMarginSingularBarrier δ σ μ η
  let mInf := lowMarginSingularM δ σ μ η; let h2b := deriv (h2Func δ σ μ η) (bInf - xBar)
  if x ≤ 0 then 0 else if x < xBar then lowMarginLeftBranch δ σ μ η mInf x
  else if x < bInf then h2Func δ σ μ η (x - xBar) / h2b
  else x - bInf + h2Func δ σ μ η (bInf - xBar) / h2b
/-- Definitional unfolding lemma for `lowMarginSingularSol`. -/
theorem lowMarginSingularSol_def : lowMarginSingularSol = fun δ σ μ η x ↦
    let xBar := xBarThreshold δ σ μ η; let bInf := lowMarginSingularBarrier δ σ μ η
    let mInf := lowMarginSingularM δ σ μ η; let h2b := deriv (h2Func δ σ μ η) (bInf - xBar)
    if x ≤ 0 then 0 else if x < xBar then lowMarginLeftBranch δ σ μ η mInf x
    else if x < bInf then h2Func δ σ μ η (x - xBar) / h2b
    else x - bInf + h2Func δ σ μ η (bInf - xBar) / h2b := by rfl
@[simp] theorem lowMarginSingularSol_apply (δ σ μ η x : ℝ) :
    lowMarginSingularSol δ σ μ η x =
      let xBar := xBarThreshold δ σ μ η; let bInf := lowMarginSingularBarrier δ σ μ η
      let mInf := lowMarginSingularM δ σ μ η; let h2b := deriv (h2Func δ σ μ η) (bInf - xBar)
      if x ≤ 0 then 0 else if x < xBar then lowMarginLeftBranch δ σ μ η mInf x
      else if x < bInf then h2Func δ σ μ η (x - xBar) / h2b
      else x - bInf + h2Func δ σ μ η (bInf - xBar) / h2b := by rfl

/-- Pointwise convergence `v_{\gamma, b_\gamma}(x) \to v_{b_\infty}(x)` as
`\gamma \uparrow \infty` for every `x \ge 0` (`\eqref{v_inf1}`). -/
theorem tendsto_lowMarginHighGammaSol_atTop {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    ∀ x ≥ 0, Tendsto (fun γ ↦ lowMarginHighGammaSol δ σ μ η γ (lowMarginBarrierHigh δ σ μ η γ) x)
      atTop (𝓝 (lowMarginSingularSol δ σ μ η x)) := by
  intro x hx; set xBar := xBarThreshold δ σ μ η; set bInf := lowMarginSingularBarrier δ σ μ η
  set mInf := lowMarginSingularM δ σ μ η; set h2b := deriv (h2Func δ σ μ η) (bInf - xBar)
  have hxBar := xBarThreshold_pos hδ hσ hη hημ hμ2η; have hc22 := c22Coeff_pos hδ hσ hη hημ hμ2η
  have hγ1 := gamma1Threshold_pos hδ hσ (hη.trans hημ) hμ2η
  have hb := tendsto_lowMarginBarrierHigh_atTop hδ hσ hη hημ hμ2η
  have hexpM := tendsto_exp_lowMarginM_atTop hδ hσ hη hημ hμ2η
  have hK := hexpM.mul_const ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)))
  simp only [div_mul_eq_mul_div, rpow_inv_mul_neg_inv hc22 (b := 1 + δ * etaBar σ μ)] at hK
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [lowMarginSingularSol_apply, ite_eq_left le_rfl]
    exact tendsto_const_nhds.congr' (.of_forall fun γ ↦ by
      dsimp only; rw [lowMarginHighGammaSol_apply, ite_eq_left hxBar,
        lowMarginLeftBranch_zero hδ hσ hη hημ])
  · by_cases hxxBar : x < xBar
    · have hmInf : Real.exp mInf = (c22Coeff δ σ μ η) ^ (1 / (1 + δ * etaBar σ μ)) / h2b := by
        dsimp only [mInf, h2b]; rw [lowMarginSingularM_apply, Real.exp_log
          (div_pos (Real.rpow_pos_of_pos hc22 _) (deriv_h2Func_pos hδ hσ hη hημ hμ2η _))]
      rw [lowMarginSingularSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_left hxxBar,
        lowMarginLeftBranch_shift hδ hσ hη hημ mInf x, hmInf]
      exact (hexpM.mul tendsto_const_nhds).congr' (.of_forall fun γ ↦ by
        dsimp only; rw [lowMarginHighGammaSol_apply, ite_eq_left hxxBar]
        exact (lowMarginLeftBranch_shift hδ hσ hη hημ _ x).symm)
    · by_cases hxbInf : x < bInf
      · rw [lowMarginSingularSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_right hxxBar,
          ite_eq_left hxbInf]
        have ht := hK.mul (tendsto_const_nhds (x := h2Func δ σ μ η (x - xBar)))
        rw [one_div, inv_mul_eq_div] at ht
        exact ht.congr' (Eventually.mono (hb (Ioi_mem_nhds hxbInf)) fun γ
          (hγ : x < lowMarginBarrierHigh δ σ μ η γ) ↦ by
          dsimp only; rw [lowMarginHighGammaSol_apply, ite_eq_right hxxBar, ite_eq_left hγ])
      · rw [lowMarginSingularSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_right hxxBar,
          ite_eq_right hxbInf]; have hx_ge := not_lt.mp hxbInf
        have hterm1 := tendsto_exp_decay_mul_zero
          (tendsto_c23Coeff_lowMarginBarrierHigh hδ hσ hη hημ hμ2η)
          ((eventually_gt_atTop (gamma1Threshold δ σ μ η)).mono fun γ hγ ↦
            (lambdaGamma_neg hδ.le hσ hη (hγ1.trans hγ)).le)
          ((eventually_gt_atTop (gamma1Threshold δ σ μ η)).mono fun γ hγ ↦ sub_nonneg.mpr
            ((lowMarginBarrierHigh_lt_singular hδ hσ hη hημ hμ2η hγ).le.trans hx_ge))
        have hh := (continuous_h2Func_local δ σ μ η).continuousAt.tendsto.comp (hb.sub_const xBar)
        have ht2 := hterm1.add ((tendsto_div_add_atTop δ).mul
          ((((tendsto_const_nhds (x := x)).sub hb).add (hK.mul hh)).add
            (tendsto_const_div_add_atTop δ η)))
        simp only [xBar, Function.comp_def, one_mul, add_zero, zero_add, one_div,
          inv_mul_eq_div] at ht2
        exact ht2.congr' ((eventually_gt_atTop (gamma1Threshold δ σ μ η)).mono fun γ hγ ↦ by
          dsimp only [Function.comp_def, xBar]; rw [lowMarginHighGammaSol_apply,
            ite_eq_right hxxBar, ite_eq_right (not_lt_of_gt
              ((lowMarginBarrierHigh_lt_singular hδ hσ hη hημ hμ2η hγ).trans_le hx_ge))])

end HighMarginAsymptotics

/-! ### Part 2: Critical Boundary `\gamma = \gamma_1` from Above (`\gamma \downarrow \gamma_1`) -/

section CriticalGamma1

/-- Reciprocal identity `\eqref{a39}` at `\gamma = \gamma_1` (L981). -/
theorem inv_lambdaGamma_gamma1_eq_1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hμ2η : μ < 2 * η) :
    1 / lambdaGamma δ σ η (gamma1Threshold δ σ μ η) =
      (2 * η - μ) / (2 * δ) -
        η * gamma1Threshold δ σ μ η / (δ * (δ + gamma1Threshold δ σ μ η)) := by
  let g1 := gamma1Threshold δ σ μ η; let lam := lambdaGamma δ σ η g1
  have hγ1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  have hlam : lam ≠ 0 := (lambdaGamma_neg hδ.le hσ hη hγ1).ne
  have hδg1 : δ + g1 ≠ 0 := (add_pos hδ hγ1).ne'
  have hf := f1Func_gamma1Threshold hδ hσ hη hμ hμ2η; rw [f1Func_def] at hf
  have hpoly : (2 * η - μ) * lam * (δ + g1) = 2 * (δ * (δ + g1) + lam * η * g1) := by
    calc (2 * η - μ) * lam * (δ + g1)
        = ((2 * η - μ) / (2 * δ)) * (2 * δ * lam * (δ + g1)) := by field_simp [hδ.ne']
      _ = ((1 / (lam * δ)) * (δ + lam * η * g1 / (δ + g1))) * (2 * δ * lam * (δ + g1)) := by
        dsimp only [lam, g1]; rw [← hf]
      _ = 2 * (δ * (δ + g1) + lam * η * g1) := by field_simp [hδ.ne', hlam, hδg1]
  rw [show (2 * η - μ) / (2 * δ) - η * g1 / (δ * (δ + g1)) =
      ((2 * η - μ) * (δ + g1) - 2 * η * g1) / (2 * δ * (δ + g1)) by field_simp [hδ.ne', hδg1],
    div_eq_div_iff hlam (mul_ne_zero (mul_ne_zero two_ne_zero hδ.ne') hδg1)]
  linarith

/-- Reciprocal identity `\eqref{a40}` at `\gamma = \gamma_1` (L986). -/
theorem inv_lambdaGamma_gamma1_eq_2 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hμ2η : μ < 2 * η) :
    1 / lambdaGamma δ σ η (gamma1Threshold δ σ μ η) =
      -(δ * σ ^ 2) / ((gamma1Threshold δ σ μ η + δ) * μ) := by
  have _ := gamma1Threshold_pos hδ hσ hμ hμ2η; have hS : 0 < η * μ + δ * σ ^ 2 := by positivity
  have hδγ1 : gamma1Threshold δ σ μ η + δ = 2 * δ * (η * μ + δ * σ ^ 2) / μ ^ 2 := by
    rw [gamma1Threshold_apply]; field_simp [hμ.ne']; ring
  rw [lambdaGamma_gamma1Threshold hδ.le hσ hη.le hμ, hδγ1]
  field_simp [hδ.ne', hσ.ne', hμ.ne', hS.ne']

/-- Critical shift parameter `M(\bar{x}) = (1 / (1 + \delta \bar{\eta})) \ln(c_{2,2})`
(L977). -/
def lowMarginCriticalM (δ σ μ η : ℝ) : ℝ :=
  (1 / (1 + δ * etaBar σ μ)) * Real.log (c22Coeff δ σ μ η)
/-- Definitional unfolding lemma for `lowMarginCriticalM`. -/
theorem lowMarginCriticalM_def : lowMarginCriticalM = fun δ σ μ η ↦
    (1 / (1 + δ * etaBar σ μ)) * Real.log (c22Coeff δ σ μ η) := by rfl
@[simp] theorem lowMarginCriticalM_apply (δ σ μ η : ℝ) :
    lowMarginCriticalM δ σ μ η =
      (1 / (1 + δ * etaBar σ μ)) * Real.log (c22Coeff δ σ μ η) := by rfl

/-- Evaluation `M_{\gamma_1}(\bar{x}) = M(\bar{x})` (L977). -/
theorem lowMarginM_at_xBarThreshold {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    lowMarginM δ σ μ η (gamma1Threshold δ σ μ η) (xBarThreshold δ σ μ η) =
      lowMarginCriticalM δ σ μ η := by
  have hμ := hη.trans hημ; let g1 := gamma1Threshold δ σ μ η
  have hg1 : 0 < g1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  have hlam := lambdaGamma_neg hδ.le hσ hη hg1; have hc22 := c22Coeff_pos hδ hσ hη hημ hμ2η
  have hnum_pos : 0 < g1 / (g1 + δ) - lambdaGamma δ σ η g1 * η * g1 / (δ + g1) ^ 2 := by
    have := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam hη) hg1)
      (sq_pos_of_pos (add_pos hδ hg1))
    linarith [div_pos hg1 (add_pos hg1 hδ)]
  have hmatch : 1 - lambdaGamma δ σ η g1 * δ / (δ + g1) * ((2 * η - μ) / (2 * δ)) =
      g1 / (g1 + δ) - lambdaGamma δ σ η g1 * η * g1 / (δ + g1) ^ 2 := by
    have h1 : (2 * η - μ) / (2 * δ) = 1 / lambdaGamma δ σ η g1 + η * g1 / (δ * (δ + g1)) := by
      linarith [inv_lambdaGamma_gamma1_eq_1 hδ hσ hη hμ hμ2η]
    rw [h1, show g1 / (g1 + δ) = g1 / (δ + g1) from congrArg (g1 / ·) (add_comm g1 δ)]
    field_simp [hδ.ne', hlam.ne, (add_pos hδ hg1).ne']; ring
  rw [lowMarginM_apply, sub_self, deriv_h2Func_zero hδ hσ hη, h2Func_zero hδ hσ hη, hmatch,
    mul_comm ((c22Coeff δ σ μ η) ^ _), div_mul_cancel_left₀ hnum_pos.ne',
    ← Real.rpow_neg hc22.le, show -(-1 / (1 + δ * etaBar σ μ)) = 1 / (1 + δ * etaBar σ μ) by ring,
    Real.rpow_def_of_pos hc22, Real.log_exp, lowMarginCriticalM_apply]; ring

/-- Critical coefficient `c_{2,3}(\bar{x}) = -\mu / (\lambda_{\gamma_1}^2 \sigma^2)` (L983). -/
theorem c23Coeff_at_xBarThreshold {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    c23Coeff δ σ μ η (gamma1Threshold δ σ μ η) (xBarThreshold δ σ μ η) =
      -μ / ((lambdaGamma δ σ η (gamma1Threshold δ σ μ η)) ^ 2 * σ ^ 2) := by
  have hμ := hη.trans hημ; let g1 := gamma1Threshold δ σ μ η
  have hg1 : 0 < g1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  have hlam := lambdaGamma_neg hδ.le hσ hη hg1; have hc22 := c22Coeff_pos hδ hσ hη hημ hμ2η
  have hexp_c22 : Real.exp (lowMarginCriticalM δ σ μ η) *
      (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) = 1 := by
    rw [lowMarginCriticalM_apply, Real.rpow_def_of_pos hc22, ← Real.exp_add]
    convert Real.exp_zero using 2; ring
  rw [c23Coeff_apply, sub_self, h2Func_zero hδ hσ hη, lowMarginM_at_xBarThreshold hδ hσ hη hημ hμ2η,
    mul_assoc _ δ, mul_comm δ, ← mul_assoc, hexp_c22, one_mul]
  have hδg1 : δ + gamma1Threshold δ σ μ η ≠ 0 := (add_pos hδ hg1).ne'
  have hprod : (δ / (δ + g1)) * ((2 * η - μ) / (2 * δ)) - η * g1 / (δ + g1) ^ 2 =
      (δ / (δ + g1)) * (1 / lambdaGamma δ σ η g1) := by
    rw [inv_lambdaGamma_gamma1_eq_1 hδ hσ hη hμ hμ2η]; dsimp only [g1]; field_simp [hδ.ne', hδg1]
  have hlam_ratio : δ / (δ + g1) = -μ / (σ ^ 2 * lambdaGamma δ σ η g1) := by
    have h2 := inv_lambdaGamma_gamma1_eq_2 hδ hσ hη hμ hμ2η; dsimp only [g1] at hlam ⊢
    rw [add_comm (gamma1Threshold δ σ μ η) δ,
      div_eq_div_iff hlam.ne (mul_ne_zero hδg1 hμ.ne')] at h2
    rw [div_eq_div_iff hδg1 (mul_ne_zero (sq_pos_of_pos hσ).ne' hlam.ne)]; linarith
  rw [hprod, hlam_ratio]; dsimp only [g1]; field_simp [hσ.ne', hlam.ne]

/-- Critical HJB value function `v_{\gamma_1, \bar{x}}(x)` (`\eqref{c6.1}`, L967–974). -/
def lowMarginCriticalSol (δ σ μ η x : ℝ) : ℝ :=
  let xBar := xBarThreshold δ σ μ η; let g1 := gamma1Threshold δ σ μ η
  let mCrit := lowMarginCriticalM δ σ μ η
  if x ≤ 0 then 0 else if x < xBar then lowMarginLeftBranch δ σ μ η mCrit x
  else c23Coeff δ σ μ η g1 xBar * Real.exp (lambdaGamma δ σ η g1 * (x - xBar)) +
    (g1 / (g1 + δ)) * (x - xBar + lowMarginLeftBranch δ σ μ η mCrit xBar + η / (δ + g1))
/-- Definitional unfolding lemma for `lowMarginCriticalSol`. -/
theorem lowMarginCriticalSol_def : lowMarginCriticalSol = fun δ σ μ η x ↦
    let xBar := xBarThreshold δ σ μ η; let g1 := gamma1Threshold δ σ μ η
    let mCrit := lowMarginCriticalM δ σ μ η
    if x ≤ 0 then 0 else if x < xBar then lowMarginLeftBranch δ σ μ η mCrit x
    else c23Coeff δ σ μ η g1 xBar * Real.exp (lambdaGamma δ σ η g1 * (x - xBar)) +
      (g1 / (g1 + δ)) * (x - xBar + lowMarginLeftBranch δ σ μ η mCrit xBar + η / (δ + g1)) := by
  rfl
@[simp] theorem lowMarginCriticalSol_apply (δ σ μ η x : ℝ) :
    lowMarginCriticalSol δ σ μ η x =
      let xBar := xBarThreshold δ σ μ η; let g1 := gamma1Threshold δ σ μ η
      let mCrit := lowMarginCriticalM δ σ μ η
      if x ≤ 0 then 0 else if x < xBar then lowMarginLeftBranch δ σ μ η mCrit x
      else c23Coeff δ σ μ η g1 xBar * Real.exp (lambdaGamma δ σ η g1 * (x - xBar)) +
        (g1 / (g1 + δ)) * (x - xBar + lowMarginLeftBranch δ σ μ η mCrit xBar + η / (δ + g1)) := by
  rfl

private lemma deriv_eqxoParam_zero_critical {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    deriv (eqxoParam δ σ μ η (lowMarginCriticalM δ σ μ η)) 0 = σ ^ 2 / μ := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have h1δ : 1 + δ * etaBar σ μ ≠ 0 := by
    positivity
  rw [deriv_eqxoParam, zero_add, lowMarginCriticalM_apply,
    show (1 + δ * etaBar σ μ) * ((1 / (1 + δ * etaBar σ μ)) * Real.log (c22Coeff δ σ μ η)) =
      Real.log (c22Coeff δ σ μ η) by field_simp [h1δ],
    Real.exp_log (c22Coeff_pos hδ hσ hη hημ hμ2η), c21Coeff_apply, c22Coeff_apply, etaBar_def]
  field_simp [hδ.ne', hσ.ne', hμ.ne', (sub_pos.mpr hημ).ne',
    (by positivity : 1 + δ * (2 * σ ^ 2 / μ ^ 2) ≠ 0)]; ring

private lemma lowMarginCriticalLeft_xBar_eval {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    let xBar := xBarThreshold δ σ μ η; let mCrit := lowMarginCriticalM δ σ μ η
    eqxoParamInv δ σ μ η mCrit xBar = 0 ∧
    lowMarginLeftBranch δ σ μ η mCrit xBar = (2 * η - μ) / (2 * δ) ∧
    deriv (lowMarginLeftBranch δ σ μ η mCrit) xBar = 1 ∧
    deriv (deriv (lowMarginLeftBranch δ σ μ η mCrit)) xBar = -μ / σ ^ 2 := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have h1δ : 1 + δ * etaBar σ μ ≠ 0 := by
    positivity
  let xBar := xBarThreshold δ σ μ η; let mCrit := lowMarginCriticalM δ σ μ η
  have hz : eqxoParamInv δ σ μ η mCrit xBar = 0 := by
    dsimp only [mCrit, xBar]; rw [eqxoParamInv_xBarThreshold hδ hσ hη hημ hμ2η,
      lowMarginCriticalM_apply]; ring
  have hv : lowMarginLeftBranch δ σ μ η mCrit xBar = (2 * η - μ) / (2 * δ) := by
    dsimp only [mCrit]; rw [lowMarginLeftBranch_apply, hz, neg_zero, Real.exp_zero, mul_one,
      add_zero, lowMarginCriticalM_apply, show (1 + δ * etaBar σ μ) * ((1 / (1 + δ * etaBar σ μ)) *
        Real.log (c22Coeff δ σ μ η)) = Real.log (c22Coeff δ σ μ η) by field_simp [h1δ],
      Real.exp_log (c22Coeff_pos hδ hσ hη hημ hμ2η), c22Coeff_sub_one hδ hσ hη hημ, c21Coeff_apply]
    field_simp [hδ.ne', hηb.ne', h1δ, (sub_pos.mpr hημ).ne']
  exact ⟨hz, hv, by rw [deriv_lowMarginLeftBranch hδ hσ hη hημ, hz, neg_zero, Real.exp_zero],
    by rw [deriv2_lowMarginLeftBranch hδ hσ hη hημ, hz, neg_zero, Real.exp_zero,
         deriv_eqxoParam_zero_critical hδ hσ hη hημ hμ2η]; field_simp [hσ.ne', hμ.ne']⟩

private lemma c23Coeff_xBar_eq_lam {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    let g1 := gamma1Threshold δ σ μ η
    c23Coeff δ σ μ η g1 (xBarThreshold δ σ μ η) = (δ / (δ + g1)) * (1 / lambdaGamma δ σ η g1) := by
  dsimp only; have hμ := hη.trans hημ; have hg1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  have hlam := (lambdaGamma_neg hδ.le hσ hη hg1).ne; have hδg1 := (add_pos hδ hg1).ne'
  have h2 := inv_lambdaGamma_gamma1_eq_2 hδ hσ hη hμ hμ2η
  rw [add_comm (gamma1Threshold δ σ μ η) δ, div_eq_div_iff hlam (mul_ne_zero hδg1 hμ.ne')] at h2
  rw [c23Coeff_at_xBarThreshold hδ hσ hη hημ hμ2η, div_mul_div_comm, mul_one,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hlam) (sq_pos_of_pos hσ).ne')
      (mul_ne_zero hδg1 hlam)]
  linear_combination -lambdaGamma δ σ η (gamma1Threshold δ σ μ η) * h2

private lemma lowMarginCritical_match_xBar {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    let xBar := xBarThreshold δ σ μ η; let g1 := gamma1Threshold δ σ μ η
    let mCrit := lowMarginCriticalM δ σ μ η
    c23Coeff δ σ μ η g1 xBar * Real.exp (lambdaGamma δ σ η g1 * (xBar - xBar)) +
      (g1 / (g1 + δ)) * (xBar - xBar + lowMarginLeftBranch δ σ μ η mCrit xBar + η / (δ + g1)) =
      lowMarginLeftBranch δ σ μ η mCrit xBar := by
  dsimp only; have hμ := hη.trans hημ; let g1 := gamma1Threshold δ σ μ η
  have hg1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  have hlam := (lambdaGamma_neg hδ.le hσ hη hg1).ne; have hδg1 := (add_pos hδ hg1).ne'
  have h3 : (2 * η - μ) / (2 * δ) = 1 / lambdaGamma δ σ η g1 + η * g1 / (δ * (δ + g1)) := by
    linarith [inv_lambdaGamma_gamma1_eq_1 hδ hσ hη hμ hμ2η]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, zero_add,
    (lowMarginCriticalLeft_xBar_eval hδ hσ hη hημ hμ2η).2.1,
    c23Coeff_xBar_eq_lam hδ hσ hη hημ hμ2η, h3,
    show g1 / (g1 + δ) = g1 / (δ + g1) from congrArg (g1 / ·) (add_comm g1 δ)]
  dsimp only [g1]; field_simp [hδ.ne', hlam, hδg1]; ring

/-- Smoothness, monotonicity, concavity, and HJB verification for `lowMarginCriticalSol` at
`\gamma = \gamma_1` with `x_{\gamma_1} = b_{\gamma_1} = \bar{x}`. -/
theorem lowMarginCriticalSol_isHjbSolution {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    let v := lowMarginCriticalSol δ σ μ η; let g1 := gamma1Threshold δ σ μ η
    let xBar := xBarThreshold δ σ μ η
    isHjbSolution δ σ μ η g1 v ∧ ContDiffOn ℝ 2 v (Set.Ioi 0) ∧ ContinuousOn v (Set.Ici 0) ∧
    StrictMonoOn v (Set.Ioi 0) ∧ (∀ x > 0, deriv (deriv v) x < 0) ∧
    AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
    Tendsto (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x))
      (𝓝[>] 0) (𝓝 (-2 * (μ - η) / μ)) ∧ -1 < -2 * (μ - η) / μ ∧
    maxRetentionThreshold σ μ v = xBar ∧ dividendBarrierThreshold v = xBar := by
  intro v g1 xBar; have hμ := hη.trans hημ; have hxBar := xBarThreshold_pos hδ hσ hη hημ hμ2η
  have hg1 := gamma1Threshold_pos hδ hσ hμ hμ2η; have hlam := lambdaGamma_neg hδ.le hσ hη hg1
  have hlam_ne := hlam.ne; have hδg1 := (add_pos hδ hg1).ne'; have hg1δ := (add_pos hg1 hδ).ne'
  let mCrit := lowMarginCriticalM δ σ μ η; let lam := lambdaGamma δ σ η g1
  let c23 := c23Coeff δ σ μ η g1 xBar
  have hc23_val : c23 = -μ / (lam ^ 2 * σ ^ 2) := c23Coeff_at_xBarThreshold hδ hσ hη hημ hμ2η
  have hc23 : c23 < 0 := hc23_val ▸ div_neg_of_neg_of_pos (neg_neg_of_pos hμ) (by positivity)
  obtain ⟨hz0, _, _, hd20⟩ := lowMarginCriticalLeft_xBar_eval hδ hσ hη hημ hμ2η
  have hEd_at0 := deriv_eqxoParam_zero_critical hδ hσ hη hημ hμ2η
  let f₁ := lowMarginLeftBranch δ σ μ η mCrit
  let f₁' : ℝ → ℝ := fun x ↦ Real.exp (-eqxoParamInv δ σ μ η mCrit x)
  let f₁'' : ℝ → ℝ := fun x ↦ -Real.exp (-eqxoParamInv δ σ μ η mCrit x) /
    deriv (eqxoParam δ σ μ η mCrit) (eqxoParamInv δ σ μ η mCrit x)
  let f₂ : ℝ → ℝ := fun x ↦ c23 * Real.exp (lam * (x - xBar)) +
    (g1 / (g1 + δ)) * (x - xBar + f₁ xBar + η / (δ + g1))
  let f₂' : ℝ → ℝ := fun x ↦ c23 * lam * Real.exp (lam * (x - xBar)) + g1 / (g1 + δ)
  let f₂'' : ℝ → ℝ := fun x ↦ c23 * lam ^ 2 * Real.exp (lam * (x - xBar))
  have m0 : f₁ xBar = f₂ xBar := (lowMarginCritical_match_xBar hδ hσ hη hημ hμ2η).symm
  have m1 : f₁' xBar = f₂' xBar := by
    dsimp only [f₁', f₂', c23, xBar]; rw [hz0, neg_zero, Real.exp_zero, sub_self, mul_zero,
      Real.exp_zero, mul_one, c23Coeff_xBar_eq_lam hδ hσ hη hημ hμ2η, add_comm g1 δ]
    dsimp only [lam, g1] at hlam_ne hδg1 ⊢; field_simp [hlam_ne, hδg1]
  have m2 : f₁'' xBar = f₂'' xBar := by
    dsimp only [f₁'', f₂'']; rw [← deriv2_lowMarginLeftBranch hδ hσ hη hημ mCrit xBar, hd20,
      sub_self, mul_zero, Real.exp_zero, mul_one, hc23_val]
    dsimp only [lam, g1]; field_simp [hσ.ne', hlam_ne]
  have hv_eq_Ioi : Set.EqOn v (fun x ↦ if x < xBar then f₁ x else f₂ x) (Set.Ioi 0) :=
    fun _ hx ↦ by dsimp only [v, f₁, f₂]; rw [lowMarginCriticalSol_apply, ite_eq_right hx.not_ge]
  have hv_has : ∀ x > 0, HasDerivAt v (if x < xBar then f₁' x else f₂' x) x := fun x hx ↦
    (hasDerivAt_if_lt_Ioi hxBar (fun y _ ↦ hasDerivAt_lowMarginLeftBranch hδ hσ hη hημ mCrit y)
      (fun y _ ↦ (((hasDerivAt_exp_sub lam xBar y).const_mul c23).add
        (((((hasDerivAt_id' y).sub_const xBar).add_const _).add_const _).const_mul _)).congr_deriv
        (by dsimp only [f₂']; ring)) m0 m1 hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hv_eq_Ioi)
  have hv'_has : ∀ x > 0, HasDerivAt (fun t ↦ if t < xBar then f₁' t else f₂' t)
      (if x < xBar then f₁'' x else f₂'' x) x := fun x hx ↦
    hasDerivAt_if_lt_Ioi hxBar
      (fun y _ ↦ (hasDerivAt_deriv_lowMarginLeftBranch hδ hσ hη hημ mCrit y).congr_of_eventuallyEq
        (.of_forall fun t ↦ (deriv_lowMarginLeftBranch hδ hσ hη hημ mCrit t).symm))
      (fun y _ ↦ (((hasDerivAt_exp_sub lam xBar y).const_mul (c23 * lam)).add_const _).congr_deriv
        (by dsimp only [f₂'']; ring)) m1 m2 hx
  have hd_eqxo_cont : Continuous (fun z ↦ deriv (eqxoParam δ σ μ η mCrit) z) := by
    rw [show (fun z ↦ deriv (eqxoParam δ σ μ η mCrit) z) = _ from
      funext (deriv_eqxoParam δ σ μ η mCrit)]
    exact continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.add continuous_const)))).add continuous_const)
  have hc2 := contDiffOn_Ioi_of_hasDerivAt hv_has hv'_has (continuousOn_if_lt_of_continuous
    ((Real.continuous_exp.comp (continuous_eqxoParamInv hδ hσ hη hημ mCrit).neg).neg.div
      (hd_eqxo_cont.comp (continuous_eqxoParamInv hδ hσ hη hημ mCrit))
      fun _ ↦ (deriv_eqxoParam_pos hδ hσ hη hημ mCrit _).ne')
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))) m2)
  have hcont : ContinuousOn v (Set.Ici 0) :=
    (continuousOn_if_lt_of_continuous (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_lowMarginLeftBranch hδ hσ hη hημ mCrit t).continuousAt)
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const)))).add (continuous_const.mul
        (((continuous_id.sub continuous_const).add continuous_const).add continuous_const)))
      m0).congr fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · dsimp only [v, f₁]; rw [lowMarginCriticalSol_apply, ite_eq_left le_rfl, ite_eq_left hxBar,
          lowMarginLeftBranch_zero hδ hσ hη hημ]
      · exact hv_eq_Ioi hx_pos
  have hdv_eq := fun x (hx : 0 < x) ↦ (hv_has x hx).deriv
  have hd2v_eq := fun x (hx : 0 < x) ↦ deriv2_eq_on_Ioi hv_has hv'_has hx
  have hconc : ∀ x > 0, deriv (deriv v) x < 0 := fun x hx ↦ by
    rw [hd2v_eq x hx]; split_ifs
    · exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _))
        (deriv_eqxoParam_pos hδ hσ hη hημ mCrit _)
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc23 (sq_pos_of_neg hlam)) (Real.exp_pos _)
  have hmono : StrictMonoOn v (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) (hcont.mono Set.Ioi_subset_Ici_self) fun x hx ↦ by
      rw [interior_Ioi] at hx; rw [hdv_eq x hx]; split_ifs
      · exact Real.exp_pos _
      · linarith [mul_pos (mul_pos_of_neg_of_neg hc23 hlam) (Real.exp_pos (lam * (x - xBar))),
          show 0 < g1 / (g1 + δ) by positivity]
  have hdv_xBar : deriv v xBar = 1 := by
    rw [hdv_eq xBar hxBar, ite_eq_right (lt_irrefl xBar), ← m1]
    dsimp only [f₁']; rw [hz0, neg_zero, Real.exp_zero]
  have hd2v_xBar : deriv (deriv v) xBar = -μ / σ ^ 2 := by
    rw [hd2v_eq xBar hxBar, ite_eq_right (lt_irrefl xBar), ← m2]
    dsimp only [f₁'']; rw [← deriv2_lowMarginLeftBranch hδ hσ hη hημ mCrit xBar, hd20]
  let q : ℝ → ℝ := fun x ↦ deriv v x / deriv (deriv v) x
  have hq_left : ∀ x ∈ Set.Ioc 0 xBar,
      q x = -deriv (eqxoParam δ σ μ η mCrit) (eqxoParamInv δ σ μ η mCrit x) := fun x hx ↦ by
    dsimp only [q]; rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [hdv_xBar, hd2v_xBar, hz0, hEd_at0]; field_simp [hσ.ne', hμ.ne']
    · rw [hdv_eq x hx.1, ite_eq_left hlt, hd2v_eq x hx.1, ite_eq_left hlt]; dsimp only [f₁', f₁'']
      field_simp [Real.exp_ne_zero _, (deriv_eqxoParam_pos hδ hσ hη hημ mCrit _).ne']
  have hq_right : ∀ x ∈ Set.Ici xBar,
      q x = 1 / lam + (g1 / (c23 * lam ^ 2 * (g1 + δ))) * Real.exp (-lam * (x - xBar)) := by
    intro x hx; dsimp only [q]; have hx0 := hxBar.trans_le hx
    rw [hdv_eq x hx0, ite_eq_right (not_lt_of_ge hx), hd2v_eq x hx0,
      ite_eq_right (not_lt_of_ge hx)]; dsimp only [f₂', f₂'']
    rw [show Real.exp (-lam * (x - xBar)) = (Real.exp (lam * (x - xBar)))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring]
    field_simp [hc23.ne, hlam_ne, hg1δ, Real.exp_ne_zero _]
  have hratio : AntitoneOn q (Set.Ioi 0) := antitoneOn_Ioi_of_two_pieces hxBar
    (fun x hx y hy hxy ↦ by
      rw [hq_left x hx, hq_left y hy, neg_le_neg_iff, deriv_eqxoParam, deriv_eqxoParam]
      have := (strictMono_eqxoParamInv hδ hσ hη hημ mCrit).monotone hxy
      have := (etaBar_pos hσ hμ).le; have := (c21Coeff_pos hδ hσ hη hημ).le; gcongr)
    (fun x hx y hy hxy ↦ by
      rw [hq_right x hx, hq_right y hy]
      have hcoeff : g1 / (c23 * lam ^ 2 * (g1 + δ)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hg1.le
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc23.le (sq_nonneg lam))
          (add_pos hg1 hδ).le)
      linarith [mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith : x - xBar ≤ y - xBar) (by linarith : 0 ≤ -lam))) hcoeff])
  have hat_xBar : -μ * deriv v xBar / (σ ^ 2 * deriv (deriv v) xBar) = 1 := by
    rw [hdv_xBar, hd2v_xBar]; field_simp [hσ.ne', hμ.ne']
  have hxγ_eq := maxRetentionThreshold_eq_of hxBar (fun x hx ↦ by
    rw [show -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) = (-μ / σ ^ 2) * q x by
        dsimp only [q]; ring, hq_left x ⟨hx.1, hx.2.le⟩]
    have := hz0 ▸ strictMono_eqxoParamInv hδ hσ hη hημ mCrit hx.2
    have hEd_lt : deriv (eqxoParam δ σ μ η mCrit) (eqxoParamInv δ σ μ η mCrit x) <
        deriv (eqxoParam δ σ μ η mCrit) 0 := by
      rw [deriv_eqxoParam, deriv_eqxoParam]; have := etaBar_pos hσ hμ
      have := c21Coeff_pos hδ hσ hη hημ; gcongr
    have hmul := mul_lt_mul_of_pos_left (hEd_at0 ▸ hEd_lt) (div_pos hμ (sq_pos_of_pos hσ))
    rw [show (μ / σ ^ 2) * (σ ^ 2 / μ) = 1 by field_simp [hμ.ne', hσ.ne']] at hmul
    rw [show (-μ / σ ^ 2) * -deriv (eqxoParam δ σ μ η mCrit) (eqxoParamInv δ σ μ η mCrit x) =
      (μ / σ ^ 2) * deriv (eqxoParam δ σ μ η mCrit) (eqxoParamInv δ σ μ η mCrit x) by ring]
    exact hmul)
    fun x hx ↦ by
      have := mul_le_mul_of_nonpos_left (hratio hxBar (hxBar.trans_le hx) hx)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg σ))
      linarith [show (-μ / σ ^ 2) * q xBar = 1 by dsimp only [q]; rw [← hat_xBar]; ring,
        show (-μ / σ ^ 2) * q x = -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) by
          dsimp only [q]; ring]
  have hanti_dv := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (hc2.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).continuousOn fun x hx ↦ by
      rw [interior_Ioi] at hx; exact hconc x hx
  have hbγ_eq := dividendBarrierThreshold_eq_of hxBar
    (fun _ hx ↦ hdv_xBar ▸ (hanti_dv hx.1 hxBar hx.2).le) hdv_xBar
    fun _ hx ↦ hdv_xBar ▸ hanti_dv hxBar (hxBar.trans hx) hx
  have htend0 : Tendsto (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x))
      (𝓝[>] 0) (𝓝 (-2 * (μ - η) / μ)) := by
    have hF0 : -(μ / σ ^ 2) * deriv (eqxoParam δ σ μ η mCrit) (eqxoParamInv δ σ μ η mCrit 0) =
        -2 * (μ - η) / μ := by
      rw [eqxoParamInv_zero hδ hσ hη hημ mCrit, deriv_eqxoParam, neg_add_cancel, mul_zero,
        Real.exp_zero, mul_one, c21Coeff_apply, etaBar_def]
      field_simp [hσ.ne', hμ.ne', (by positivity : 1 + δ * (2 * σ ^ 2 / μ ^ 2) ≠ 0)]; ring
    rw [← hF0]; refine (((hd_eqxo_cont.comp (continuous_eqxoParamInv hδ hσ hη hημ
      mCrit)).continuousAt.tendsto.const_mul (-(μ / σ ^ 2))).mono_left
      nhdsWithin_le_nhds).congr' (Eventually.mono (Ioo_mem_nhdsGT hxBar) fun x hx ↦ ?_)
    have hqx := hq_left x ⟨hx.1, hx.2.le⟩; dsimp only [Function.comp_def, q] at hqx ⊢
    rw [show μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) =
      (μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) by ring, hqx]; ring
  have hnlpds : isNlpdsSolution δ σ μ η g1 v xBar xBar := by
    rw [isNlpdsSolution_def]; refine ⟨by dsimp only [v]; rw [lowMarginCriticalSol_apply,
      ite_eq_left le_rfl], fun x hx ↦ ?_, fun x (hx_gt : xBar < x) ↦ ?_⟩
    · rw [ite_eq_right hx.2.not_gt, add_zero, hdv_eq x hx.1, ite_eq_left hx.2,
        hd2v_eq x hx.1, ite_eq_left hx.2, hv_eq_Ioi hx.1]; dsimp only; rw [ite_eq_left hx.2]
      have hode := lowMarginLeftBranch_ode hδ hσ hη hημ mCrit x
      rwa [deriv_lowMarginLeftBranch hδ hσ hη hημ, deriv2_lowMarginLeftBranch hδ hσ hη hημ] at hode
    · have hx0 := hxBar.trans hx_gt
      rw [ite_eq_left hx_gt, hdv_eq x hx0, ite_eq_right hx_gt.not_gt, hd2v_eq x hx0,
        ite_eq_right hx_gt.not_gt, hv_eq_Ioi hx0]; dsimp only
      rw [ite_eq_right hx_gt.not_gt, hv_eq_Ioi hxBar]; dsimp only
      rw [ite_eq_right (lt_irrefl xBar), m0.symm]; dsimp only [f₂, f₂', f₂'']
      have hq : (1 / 2) * σ ^ 2 * lam ^ 2 + η * lam - (δ + g1) = 0 :=
        lambdaGamma_quad_eq (η := η) (add_pos hδ hg1).le hσ.ne'
      rw [show (1 / 2) * σ ^ 2 * (c23 * lam ^ 2 * Real.exp (lam * (x - xBar))) +
          η * (c23 * lam * Real.exp (lam * (x - xBar)) + g1 / (g1 + δ)) -
          δ * (c23 * Real.exp (lam * (x - xBar)) + (g1 / (g1 + δ)) *
            (x - xBar + f₁ xBar + η / (δ + g1))) +
          g1 * (x - xBar + f₁ xBar - (c23 * Real.exp (lam * (x - xBar)) +
            (g1 / (g1 + δ)) * (x - xBar + f₁ xBar + η / (δ + g1)))) =
          c23 * Real.exp (lam * (x - xBar)) * ((1 / 2) * σ ^ 2 * lam ^ 2 + η * lam - (δ + g1)) by
        field_simp [(by positivity : δ + g1 ≠ 0), (by positivity : g1 + δ ≠ 0)]; ring, hq, mul_zero]
  have hdv_lt1 : deriv v (xBar + 1) < 1 := by
    linarith [hanti_dv hxBar (add_pos hxBar zero_lt_one) (lt_add_one xBar), hdv_xBar]
  have hp1 := p1 (δ := δ) hσ hη hημ.le hg1 hc2 hcont hmono.monotoneOn hconc hratio
    ⟨xBar, hxBar, hat_xBar.ge⟩ ⟨xBar + 1, add_pos hxBar zero_lt_one, hdv_lt1⟩
  rw [hxγ_eq, hbγ_eq] at hp1
  exact ⟨hp1.mpr hnlpds, hc2, hcont, hmono, hconc, hratio, htend0,
    by rw [lt_div_iff₀ hμ]; linarith, hxγ_eq, hbγ_eq⟩

/-- Right-side convergence `v_{\gamma, b_\gamma}(x) \to v_{\gamma_1, \bar{x}}(x)` as
`\gamma \downarrow \gamma_1` for every `x \ge 0`. -/
theorem tendsto_lowMarginHighGammaSol_nhdsGT_gamma1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    ∀ x ≥ 0, Tendsto (fun γ ↦ lowMarginHighGammaSol δ σ μ η γ (lowMarginBarrierHigh δ σ μ η γ) x)
      (𝓝[>] (gamma1Threshold δ σ μ η)) (𝓝 (lowMarginCriticalSol δ σ μ η x)) := by
  intro x hx; have hμ := hη.trans hημ; let xBar := xBarThreshold δ σ μ η
  let g1 := gamma1Threshold δ σ μ η; let mCrit := lowMarginCriticalM δ σ μ η
  have hxBar := xBarThreshold_pos hδ hσ hη hημ hμ2η; have hg1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  have hc22 := c22Coeff_pos hδ hσ hη hημ hμ2η; have hlam0 := lambdaGamma_neg hδ.le hσ hη hg1
  have hδg1 := (add_pos hδ hg1).ne'; have hg1δ := (add_pos hg1 hδ).ne'
  have hb := tendsto_lowMarginBarrierHigh_gamma1 hδ hσ hη hημ hμ2η
  have hlam : Tendsto (lambdaGamma δ σ η) (𝓝[>] g1) (𝓝 (lambdaGamma δ σ η g1)) :=
    (continuous_lambdaGamma_local δ σ η).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun γ ↦ lowMarginBarrierHigh δ σ μ η γ - xBar) (𝓝[>] g1) (𝓝 0) := by
    simpa only [xBar, sub_self] using hb.sub_const xBar
  have hdh := (continuous_deriv_h2Func_local δ σ μ η).continuousAt.tendsto.comp hu
  have hh := (continuous_h2Func_local δ σ μ η).continuousAt.tendsto.comp hu
  have hγ_div := tendsto_within_self_div_add (a := δ) (s := Set.Ioi g1) hg1δ
  have hnum_sub := hlam.mul (tendsto_within_mul_div_add_sq (a := δ) (b := η) hδg1)
  have hden := (tendsto_const_nhds (x := (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)))).mul
    (hdh.sub ((hlam.mul (tendsto_within_div_add (a := δ) (b := δ) hδg1)).mul hh))
  have hden_ne : (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) * (deriv (h2Func δ σ μ η) 0 -
      lambdaGamma δ σ η g1 * (δ / (δ + g1)) * h2Func δ σ μ η 0) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hc22 _).ne' (by
      have := deriv_h2Func_pos hδ hσ hη hημ hμ2η 0
      have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam0 (div_pos hδ (add_pos hδ hg1)))
        (h2Func_pos_of_nonneg hδ hσ hη hημ hμ2η le_rfl); linarith)
  have hm_at : mCrit = lowMarginM δ σ μ η g1 xBar :=
    (lowMarginM_at_xBarThreshold hδ hσ hη hημ hμ2η).symm
  have hexpM : Tendsto (fun γ ↦ Real.exp (lowMarginM δ σ μ η γ (lowMarginBarrierHigh δ σ μ η γ)))
      (𝓝[>] g1) (𝓝 (Real.exp mCrit)) := by
    have hlim := (hγ_div.sub hnum_sub).div hden hden_ne
    change Tendsto (fun γ ↦ (γ / (γ + δ) - lambdaGamma δ σ η γ * (η * γ / (δ + γ) ^ 2)) /
        ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
          (deriv (h2Func δ σ μ η) (lowMarginBarrierHigh δ σ μ η γ - xBar) -
            lambdaGamma δ σ η γ * (δ / (δ + γ)) *
              h2Func δ σ μ η (lowMarginBarrierHigh δ σ μ η γ - xBar))))
      (𝓝[>] g1) (𝓝 ((g1 / (g1 + δ) - lambdaGamma δ σ η g1 * (η * g1 / (δ + g1) ^ 2)) /
        ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) * (deriv (h2Func δ σ μ η) 0 -
          lambdaGamma δ σ η g1 * (δ / (δ + g1)) * h2Func δ σ μ η 0)))) at hlim
    rw [show (g1 / (g1 + δ) - lambdaGamma δ σ η g1 * (η * g1 / (δ + g1) ^ 2)) /
        ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) * (deriv (h2Func δ σ μ η) 0 -
          lambdaGamma δ σ η g1 * (δ / (δ + g1)) * h2Func δ σ μ η 0)) = Real.exp mCrit by
      rw [hm_at, exp_lowMarginM hδ hσ hη hημ hμ2η hg1 le_rfl, sub_self]; ring] at hlim
    refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun γ (hγ : g1 < γ) ↦ ?_)
    dsimp only
    rw [exp_lowMarginM hδ hσ hη hημ hμ2η (hg1.trans hγ)
      (xBarThreshold_lt_lowMarginBarrierHigh hδ hσ hη hημ hμ2η hγ).le]; ring
  have hK := hexpM.mul_const ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)))
  rw [show Real.exp mCrit * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) = 1 by
    dsimp only [mCrit]; rw [lowMarginCriticalM_apply, Real.rpow_def_of_pos hc22, ← Real.exp_add]
    convert Real.exp_zero using 2; ring] at hK
  have hc23 := ((((hexpM.mul_const δ).mul_const ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ))))
    |>.mul (tendsto_within_div_add (a := δ) (b := (1 : ℝ)) hδg1)).mul hh).sub
    (tendsto_within_mul_div_add_sq (a := δ) (b := η) hδg1)
  rw [hm_at] at hc23; simp only [Function.comp_def, mul_one_div] at hc23
  rw [← sub_self xBar, ← c23Coeff_apply δ σ μ η g1 xBar] at hc23
  have hc23' := hc23.congr fun γ ↦ (c23Coeff_apply δ σ μ η γ _).symm
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [lowMarginCriticalSol_apply, ite_eq_left le_rfl]
    exact tendsto_const_nhds.congr' (.of_forall fun γ ↦ by
      dsimp only; rw [lowMarginHighGammaSol_apply, ite_eq_left hxBar,
        lowMarginLeftBranch_zero hδ hσ hη hημ])
  · rcases lt_trichotomy x xBar with hlt | rfl | hgt
    · rw [lowMarginCriticalSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_left hlt,
        lowMarginLeftBranch_shift hδ hσ hη hημ mCrit x]
      exact (hexpM.mul tendsto_const_nhds).congr' (.of_forall fun γ ↦ by
        dsimp only; rw [lowMarginHighGammaSol_apply, ite_eq_left hlt]
        exact (lowMarginLeftBranch_shift hδ hσ hη hημ _ x).symm)
    · rw [lowMarginCriticalSol_apply, ite_eq_right hxBar.not_ge, ite_eq_right (lt_irrefl xBar),
        lowMarginCritical_match_xBar hδ hσ hη hημ hμ2η,
        (lowMarginCriticalLeft_xBar_eval hδ hσ hη hημ hμ2η).2.1, ← h2Func_zero hδ hσ hη]
      have ht := hK.mul (tendsto_const_nhds (x := h2Func δ σ μ η 0)); rw [one_mul] at ht
      exact ht.congr' (Eventually.mono self_mem_nhdsWithin fun γ hγ ↦ by
        dsimp only; rw [lowMarginHighGammaSol_apply, ite_eq_right (lt_irrefl xBar),
          ite_eq_left (xBarThreshold_lt_lowMarginBarrierHigh hδ hσ hη hημ hμ2η hγ), sub_self])
    · rw [lowMarginCriticalSol_apply, ite_eq_right (hxBar.trans hgt).not_ge,
        ite_eq_right hgt.not_gt]
      have hv0_eq : h2Func δ σ μ η 0 = lowMarginLeftBranch δ σ μ η mCrit xBar := by
        rw [(lowMarginCriticalLeft_xBar_eval hδ hσ hη hημ hμ2η).2.1, h2Func_zero hδ hσ hη]
      have hmid := (((tendsto_const_nhds (x := x)).sub hb).add (hK.mul hh)).add
        (tendsto_within_div_add (a := δ) (b := η) hδg1)
      simp only [Function.comp_def, one_mul, hv0_eq] at hmid
      refine ((hc23'.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (hlam.mul ((tendsto_const_nhds (x := x)).sub hb)))).add (hγ_div.mul hmid)).congr'
        (Eventually.mono (hb (Iio_mem_nhds hgt)) fun γ
          (hγ : lowMarginBarrierHigh δ σ μ η γ < x) ↦ by
          dsimp only [Function.comp_def]
          rw [lowMarginHighGammaSol_apply, ite_eq_right hgt.not_gt, ite_eq_right hγ.not_gt])

end CriticalGamma1

/-! ### Part 3: Below-`\gamma_1` Trajectories `\eqref{r3.16}` and Boundary Limits -/

section BelowGamma1

/-- Exact rewrite of `lowMarginZeroGammaM` (`M_\gamma` at `M_2 = 0`) in terms of
`f_3(\gamma) - f_4(\gamma)` (`\eqref{r3.16}`, L990). -/
theorem lowMarginZeroGammaM_eq_f3_sub_f4 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) :
    lowMarginZeroGammaM δ σ μ η γ = (1 / (1 + δ * etaBar σ μ)) *
      Real.log (Real.exp (-γ * etaBar σ μ) * (f3Func δ σ μ η γ - f4Func σ μ η γ) /
        (δ * etaBar σ μ * c21Coeff δ σ μ η) + 1) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have h1δ : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  rw [lowMarginZeroGammaM_apply, lowMarginF6_zero_eq hδ hσ hη hημ hμ2η hγ]; congr 2
  rw [f4Func_apply, c21Coeff_apply, show Real.exp (-γ * etaBar σ μ) =
    (Real.exp (etaBar σ μ * γ))⁻¹ by rw [← Real.exp_neg]; ring_nf]
  field_simp [hδ.ne', hηb.ne', hsub.ne', h1δ, Real.exp_ne_zero (etaBar σ μ * γ)]; ring

/-- Exact rewrite of `lowMarginBMax` (`b_\gamma`) in terms of `f_3(\gamma) - f_4(\gamma)`
(`\eqref{r3.16}`, L991) for `f_4(\gamma) \le f_3(\gamma)`. -/
theorem lowMarginBMax_eq_f3_sub_f4 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ)
    (hf : f4Func σ μ η γ ≤ f3Func δ σ μ η γ) :
    lowMarginBMax δ σ μ η γ =
      Real.exp (-γ * etaBar σ μ) * (f3Func δ σ μ η γ - f4Func σ μ η γ) /
          ((c21Coeff δ σ μ η)⁻¹ * etaBar σ μ * (μ - η)) +
        (c21Coeff δ σ μ η / (1 + δ * etaBar σ μ)) *
          Real.log (Real.exp (-γ * etaBar σ μ) * (f3Func δ σ μ η γ - f4Func σ μ η γ) /
            (δ * etaBar σ μ * c21Coeff δ σ μ η) + 1) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have hc21 := c21Coeff_pos hδ hσ hη hημ; have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  let arg := Real.exp (-γ * etaBar σ μ) * (f3Func δ σ μ η γ - f4Func σ μ η γ) /
      (δ * etaBar σ μ * c21Coeff δ σ μ η) + 1
  have harg_ge : 1 ≤ arg := by
    have hnum := mul_nonneg (Real.exp_pos (-γ * etaBar σ μ)).le (sub_nonneg.mpr hf)
    have hden : 0 ≤ δ * etaBar σ μ * c21Coeff δ σ μ η := by positivity
    dsimp only [arg]; linarith [div_nonneg hnum hden]
  have hM := lowMarginZeroGammaM_eq_f3_sub_f4 hδ hσ hη hημ hμ2η hγ
  have hexp : Real.exp (lowMarginZeroGammaM δ σ μ η γ * (1 + δ * etaBar σ μ)) = arg := by
    rw [hM, show (1 / (1 + δ * etaBar σ μ)) * Real.log arg * (1 + δ * etaBar σ μ) =
      Real.log arg by field_simp [h1δ.ne'], Real.exp_log (zero_lt_one.trans_le harg_ge)]
  rw [lowMarginBMax_apply, hexp, hM]; dsimp only [arg]; rw [c21Coeff_apply]
  field_simp [hδ.ne', hηb.ne', hsub.ne', h1δ.ne']; ring

private lemma continuousOn_f2Func_local {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    ContinuousOn (f2Func δ σ μ η) (Set.Ioi 0) :=
  (((continuousOn_id.add continuousOn_const).div continuousOn_id fun _ (hγ : 0 < _) ↦
    hγ.ne').mul (continuousOn_const.sub (continuousOn_const.div (continuousOn_const.add
      ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add
        continuousOn_id))).sqrt)) fun _ _ ↦
      (add_pos_of_pos_of_nonneg hη (Real.sqrt_nonneg _)).ne'))).congr
    fun γ _ ↦ f2Func_eq (μ := μ) (γ := γ) hδ hσ hη.le

private lemma continuousOn_f3Func_local {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    ContinuousOn (f3Func δ σ μ η) (Set.Ioo 0 (gamma1Threshold δ σ μ η)) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; let g1 := gamma1Threshold δ σ μ η
  obtain ⟨hf2_anti, _, _, _, _, _, _, _, _⟩ := l4 hδ hσ hη hημ hμ2η
  have hf2_gt1 : ∀ γ ∈ Set.Ioo 0 g1, 1 < f2Func δ σ μ η γ := fun γ hγ ↦ by
    rw [f2Func_apply]; exact one_lt_alphaGamma_of_lt_gamma1Threshold hδ hσ hη hημ hμ2η hγ.1 hγ.2
  have hf2_cont := continuousOn_f2Func_local (μ := μ) hδ hσ hη
  have ht1 : ContinuousOn (fun γ ↦ σ ^ 2 * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) /
      (μ * (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1))) (Set.Ioo 0 g1) :=
    (continuousOn_const.mul (ContinuousOn.rexp ((continuousOn_const.mul continuousOn_id).mul
      (hf2_cont.mono Set.Ioo_subset_Ioi_self)))).div (continuousOn_const.mul
      ((hf2_cont.mono Set.Ioo_subset_Ioi_self).rpow ((continuousOn_const.mul
        (continuousOn_const.add continuousOn_id)).add continuousOn_const) fun γ hγ ↦
        Or.inl (zero_lt_one.trans (hf2_gt1 γ hγ)).ne')) fun γ hγ ↦
      mul_ne_zero hμ.ne' (Real.rpow_pos_of_pos (zero_lt_one.trans (hf2_gt1 γ hγ)) _).ne'
  rw [show f3Func δ σ μ η = _ from funext (f3Func_apply δ σ μ η)]
  refine ht1.add (continuousOn_const.mul fun γ₀ (hγ₀' : γ₀ ∈ Set.Ioo 0 g1) ↦ ?_)
  let a := γ₀ / 2; let b := (γ₀ + g1) / 2; let M := f2Func δ σ μ η a
  have ha_mem : a ∈ Set.Ioo 0 g1 :=
    ⟨half_pos hγ₀'.1, by dsimp only [a]; linarith [hγ₀'.1, hγ₀'.2]⟩
  have hb_mem : b ∈ Set.Ioo 0 g1 :=
    ⟨by dsimp only [b]; linarith [hγ₀'.1, hγ₀'.2], by dsimp only [b]; linarith [hγ₀'.1, hγ₀'.2]⟩
  have hM_gt1 := hf2_gt1 a ha_mem
  have hf2_bd : ∀ γ ∈ Set.Icc a b, f2Func δ σ μ η γ ∈ Set.Icc 1 M := fun γ hγ ↦
    ⟨(hf2_gt1 γ ⟨ha_mem.1.trans_le hγ.1, hγ.2.trans_lt hb_mem.2⟩).le,
      hf2_anti.antitoneOn ha_mem ⟨ha_mem.1.trans_le hγ.1, hγ.2.trans_lt hb_mem.2⟩ hγ.1⟩
  let K : ℝ × ℝ → ℝ := fun p ↦ Real.exp (etaBar σ μ * p.1 * p.2) /
    p.2 ^ (etaBar σ μ * (δ + p.1) + 2)
  have hK : ContinuousOn K (Set.Icc a b ×ˢ Set.Icc 1 M) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).mul
      continuous_snd)).continuousOn.div (continuousOn_snd.rpow ((continuousOn_const.mul
        (continuousOn_const.add continuousOn_fst)).add continuousOn_const) fun p hp ↦
      Or.inl (zero_lt_one.trans_le hp.2.1).ne') fun p hp ↦
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hp.2.1) _).ne'
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(a, 1), ⟨le_rfl, by dsimp only [a, b]; linarith [hγ₀'.1, hγ₀'.2]⟩, ⟨le_rfl, hM_gt1.le⟩⟩
    hK.norm
  let C := ‖K p₀‖; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK) (ε / (2 * M))
    (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    (hf2_cont.continuousAt (isOpen_Ioi.mem_nhds hγ₀'.1)) (ε / (2 * (C + 1))) (by positivity)
  have hrad : 0 < min (min (γ₀ - a) (b - γ₀)) (min δ₁ δ₂) :=
    lt_min (lt_min (by dsimp only [a]; linarith [hγ₀'.1]) (by dsimp only [b]; linarith [hγ₀'.2]))
      (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨min (min (γ₀ - a) (b - γ₀)) (min δ₁ δ₂), hrad, fun {γ} _ hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have hmin_ab := min_le_left (min (γ₀ - a) (b - γ₀)) (min δ₁ δ₂)
  have hmin_δ := min_le_right (min (γ₀ - a) (b - γ₀)) (min δ₁ δ₂)
  have hγ_Icc : γ ∈ Set.Icc a b := ⟨by linarith [hmin_ab.trans (min_le_left (γ₀ - a) (b - γ₀))],
    by linarith [hmin_ab.trans (min_le_right (γ₀ - a) (b - γ₀))]⟩
  have hγ₀_Icc : γ₀ ∈ Set.Icc a b :=
    ⟨by dsimp only [a]; linarith [hγ₀'.1], by dsimp only [b]; linarith [hγ₀'.2]⟩
  have hint_fn : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc (1 : ℝ) M, ∀ v ∈ Set.Icc (1 : ℝ) M,
      IntervalIntegrable (fun y ↦ K (t, y)) volume u v := fun t ht u hu v hv ↦
    ContinuousOn.intervalIntegrable (hK.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy ↦ ⟨ht, Set.uIcc_subset_Icc hu hv hy⟩)
  have h1 := hint_fn γ hγ_Icc 1 ⟨le_rfl, hM_gt1.le⟩ _ (hf2_bd γ₀ hγ₀_Icc)
  have h2 := hint_fn γ hγ_Icc _ (hf2_bd γ₀ hγ₀_Icc) _ (hf2_bd γ hγ_Icc)
  have h3 := hint_fn γ₀ hγ₀_Icc 1 ⟨le_rfl, hM_gt1.le⟩ _ (hf2_bd γ₀ hγ₀_Icc)
  have hb1 : ‖∫ y in (1 : ℝ)..(f2Func δ σ μ η γ₀), (K (γ, y) - K (γ₀, y))‖ ≤ ε / 2 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * M))
      (f := fun y ↦ K (γ, y) - K (γ₀, y)) fun y hy ↦ by
        have hm := Set.uIcc_subset_Icc ⟨le_rfl, hM_gt1.le⟩ (hf2_bd γ₀ hγ₀_Icc)
          (Set.uIoc_subset_uIcc hy)
        have hpd : dist (γ, y) (γ₀, y) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]
          have := hmin_δ.trans (min_le_left δ₁ δ₂); exact ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ₁ (γ, y) ⟨hγ_Icc, hm⟩ (γ₀, y) ⟨hγ₀_Icc, hm⟩ hpd).le
    have hm := hf2_bd γ₀ hγ₀_Icc
    have h_abs : |f2Func δ σ μ η γ₀ - 1| ≤ M := by
      rw [abs_of_nonneg (sub_nonneg.mpr hm.1)]; linarith [hm.2]
    exact hnorm.trans ((mul_le_mul_of_nonneg_left h_abs (by positivity)).trans_eq (by
      field_simp [(zero_lt_one.trans hM_gt1).ne']; exact div_self (zero_lt_one.trans hM_gt1).ne'))
  have hb2 : ‖∫ y in (f2Func δ σ μ η γ₀)..(f2Func δ σ μ η γ), K (γ, y)‖ < ε / 2 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun y hy ↦
      isMaxOn_iff.mp hp₀ (γ, y) ⟨hγ_Icc, Set.uIcc_subset_Icc (hf2_bd γ₀ hγ₀_Icc) (hf2_bd γ hγ_Icc)
        (Set.uIoc_subset_uIcc hy)⟩
    have := hmin_δ.trans (min_le_right δ₁ δ₂)
    have hf2_d := @hδ₂ γ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    rw [Real.dist_eq] at hf2_d
    exact hnorm.trans_lt (((mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
      (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hf2_d (by positivity))).trans_eq
      (by field_simp [(by positivity : C + 1 ≠ 0)]))
  rw [Real.dist_eq, ← Real.norm_eq_abs, show (∫ y in (1 : ℝ)..(f2Func δ σ μ η γ),
        Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2)) -
      (∫ y in (1 : ℝ)..(f2Func δ σ μ η γ₀),
        Real.exp (etaBar σ μ * γ₀ * y) / y ^ (etaBar σ μ * (δ + γ₀) + 2)) =
      (∫ y in (1 : ℝ)..(f2Func δ σ μ η γ₀), (K (γ, y) - K (γ₀, y))) +
        (∫ y in (f2Func δ σ μ η γ₀)..(f2Func δ σ μ η γ), K (γ, y)) by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_sub h1 h3]; ring]
  exact (norm_add_le _ _).trans_lt (by linarith [add_halves ε])

private lemma continuous_f4Func_local (σ μ η : ℝ) : Continuous (f4Func σ μ η) := by
  rw [show f4Func σ μ η = _ from funext (f4Func_apply σ μ η)]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private lemma lowMarginBMax_fun_eq (δ σ μ η : ℝ) : lowMarginBMax δ σ μ η = fun γ ↦
    c21Coeff δ σ μ η * ((δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
      (Real.exp (lowMarginZeroGammaM δ σ μ η γ * (1 + δ * etaBar σ μ)) - 1) +
      lowMarginZeroGammaM δ σ μ η γ) := funext (lowMarginBMax_apply δ σ μ η)

/-- Continuity of `\gamma \mapsto M_\gamma` (`lowMarginZeroGammaM`) on `(\gamma_2, \gamma_1)`. -/
theorem continuousOn_lowMarginZeroGammaM {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    ContinuousOn (lowMarginZeroGammaM δ σ μ η)
      (Set.Ioo (gamma2Threshold δ σ μ η) (gamma1Threshold δ σ μ η)) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hc21 := c21Coeff_pos hδ hσ hη hημ
  obtain ⟨hγ₂_mem, _, _, _, hrem⟩ := rem3_13 hδ hσ hη hημ hμ2η
  have harg : ContinuousOn (fun γ ↦ Real.exp (-γ * etaBar σ μ) *
      (f3Func δ σ μ η γ - f4Func σ μ η γ) / (δ * etaBar σ μ * c21Coeff δ σ μ η) + 1)
      (Set.Ioo (gamma2Threshold δ σ μ η) (gamma1Threshold δ σ μ η)) :=
    (((ContinuousOn.rexp (continuousOn_id.neg.mul continuousOn_const)).mul
      (((continuousOn_f3Func_local hδ hσ hη hημ hμ2η).mono
        (Set.Ioo_subset_Ioo_left hγ₂_mem.1.le)).sub
      (continuous_f4Func_local σ μ η).continuousOn)).div_const _).add continuousOn_const
  exact (continuousOn_const.mul (harg.log fun γ hγ ↦ by
    linarith [div_pos (mul_pos (Real.exp_pos (-γ * etaBar σ μ))
      (sub_pos.mpr ((holdsE12_iff_f4_lt_f3 δ σ μ η γ).mp (hrem γ hγ).1)))
      (by positivity : 0 < δ * etaBar σ μ * c21Coeff δ σ μ η)])).congr
    fun _ hγ ↦ lowMarginZeroGammaM_eq_f3_sub_f4 hδ hσ hη hημ hμ2η (hγ₂_mem.1.trans hγ.1)

/-- Continuity of `\gamma \mapsto b_\gamma` (`lowMarginBMax`) on `(\gamma_2, \gamma_1)`. -/
theorem continuousOn_lowMarginBMax {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    ContinuousOn (lowMarginBMax δ σ μ η)
      (Set.Ioo (gamma2Threshold δ σ μ η) (gamma1Threshold δ σ μ η)) := by
  have hM := continuousOn_lowMarginZeroGammaM hδ hσ hη hημ hμ2η; rw [lowMarginBMax_fun_eq]
  exact continuousOn_const.mul ((continuousOn_const.mul
    ((ContinuousOn.rexp (hM.mul continuousOn_const)).sub continuousOn_const)).add hM)

/-- Right limit `\lim_{\gamma \downarrow \gamma_2} M_\gamma = 0` (L992). -/
theorem tendsto_lowMarginZeroGammaM_gamma2 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (lowMarginZeroGammaM δ σ μ η) (𝓝[>] (gamma2Threshold δ σ μ η)) (𝓝 0) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hc21 := c21Coeff_pos hδ hσ hη hημ
  obtain ⟨hγ₂_mem, hf3_γ₂, _, _, _⟩ := rem3_13 hδ hσ hη hημ hμ2η; let g2 := gamma2Threshold δ σ μ η
  have hsub0 : Tendsto (fun γ ↦ f3Func δ σ μ η γ - f4Func σ μ η γ) (𝓝[>] g2)
      (𝓝 (f3Func δ σ μ η g2 - f4Func σ μ η g2)) :=
    (((continuousOn_f3Func_local hδ hσ hη hημ hμ2η).continuousAt
      (isOpen_Ioo.mem_nhds hγ₂_mem)).tendsto.mono_left nhdsWithin_le_nhds).sub
      ((continuous_f4Func_local σ μ η).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hsub : Tendsto (fun γ ↦ f3Func δ σ μ η γ - f4Func σ μ η γ) (𝓝[>] g2) (𝓝 0) := by
    rwa [hf3_γ₂, sub_self] at hsub0
  have hexp : Tendsto (fun γ ↦ Real.exp (-γ * etaBar σ μ)) (𝓝[>] g2)
      (𝓝 (Real.exp (-g2 * etaBar σ μ))) :=
    ((Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  have harg : Tendsto (fun γ ↦ Real.exp (-γ * etaBar σ μ) * (f3Func δ σ μ η γ - f4Func σ μ η γ) /
      (δ * etaBar σ μ * c21Coeff δ σ μ η) + 1) (𝓝[>] g2) (𝓝 1) := by
    simpa using ((hexp.mul hsub).div_const _).add (tendsto_const_nhds (x := (1 : ℝ)))
  have ht := (tendsto_const_nhds (x := 1 / (1 + δ * etaBar σ μ))).mul
    ((Real.continuousAt_log one_ne_zero).tendsto.comp harg)
  simp only [Function.comp_def, Real.log_one, mul_zero] at ht
  exact ht.congr' (Eventually.mono (Ioo_mem_nhdsGT hγ₂_mem.2) fun γ hγ ↦
    (lowMarginZeroGammaM_eq_f3_sub_f4 hδ hσ hη hημ hμ2η (hγ₂_mem.1.trans hγ.1)).symm)

/-- Right limit `\lim_{\gamma \downarrow \gamma_2} b_\gamma = 0` (L992). -/
theorem tendsto_lowMarginBMax_gamma2 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (lowMarginBMax δ σ μ η) (𝓝[>] (gamma2Threshold δ σ μ η)) (𝓝 0) := by
  have hM := tendsto_lowMarginZeroGammaM_gamma2 hδ hσ hη hημ hμ2η; rw [lowMarginBMax_fun_eq]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hM.mul_const (1 + δ * etaBar σ μ))
  simpa using (tendsto_const_nhds (x := c21Coeff δ σ μ η)).mul
    (((tendsto_const_nhds (x := δ * etaBar σ μ / (1 + δ * etaBar σ μ))).mul
      (hexp.sub_const 1)).add hM)

/-- Left limit `\lim_{\gamma \uparrow \gamma_1} M_\gamma = M(\bar{x})` (L993). -/
theorem tendsto_lowMarginZeroGammaM_gamma1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (lowMarginZeroGammaM δ σ μ η) (𝓝[<] (gamma1Threshold δ σ μ η))
      (𝓝 (lowMarginCriticalM δ σ μ η)) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have hc21 := c21Coeff_pos hδ hσ hη hημ; have hc22 := c22Coeff_pos hδ hσ hη hημ hμ2η
  let g1 := gamma1Threshold δ σ μ η; have hg1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  obtain ⟨_, _, _, _, _, _, hf3_1, _, hf4_1⟩ := l4 hδ hσ hη hημ hμ2η
  have hexp_t : Tendsto (fun γ ↦ Real.exp (-γ * etaBar σ μ)) (𝓝[<] g1)
      (𝓝 (Real.exp (-g1 * etaBar σ μ))) :=
    (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hdiff := hexp_t.mul (hf3_1.sub hf4_1)
  have hexp1 : Real.exp (-g1 * etaBar σ μ) * Real.exp (etaBar σ μ * g1) = 1 := by
    rw [← Real.exp_add, show -g1 * etaBar σ μ + etaBar σ μ * g1 = 0 by ring, Real.exp_zero]
  rw [show Real.exp (-g1 * etaBar σ μ) * (σ ^ 2 * Real.exp (etaBar σ μ * g1) / μ -
      etaBar σ μ * (μ - η) * Real.exp (etaBar σ μ * g1)) = etaBar σ μ * (2 * η - μ) / 2 by
    rw [show Real.exp (-g1 * etaBar σ μ) * (σ ^ 2 * Real.exp (etaBar σ μ * g1) / μ -
      etaBar σ μ * (μ - η) * Real.exp (etaBar σ μ * g1)) = (σ ^ 2 / μ - etaBar σ μ * (μ - η)) *
      (Real.exp (-g1 * etaBar σ μ) * Real.exp (etaBar σ μ * g1)) by ring, hexp1, mul_one,
      etaBar_def]; field_simp [hμ.ne']; ring] at hdiff
  have harg := (hdiff.div_const (δ * etaBar σ μ * c21Coeff δ σ μ η)).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [show (etaBar σ μ * (2 * η - μ) / 2) / (δ * etaBar σ μ * c21Coeff δ σ μ η) + 1 =
    c22Coeff δ σ μ η by
    rw [c21Coeff_apply, c22Coeff_apply]; field_simp [hδ.ne', hηb.ne', hsub.ne']; ring] at harg
  have ht := (tendsto_const_nhds (x := 1 / (1 + δ * etaBar σ μ))).mul
    ((Real.continuousAt_log hc22.ne').tendsto.comp harg)
  simp only [Function.comp_def] at ht; rw [← lowMarginCriticalM_apply] at ht
  exact ht.congr' (Eventually.mono (Ioo_mem_nhdsLT hg1) fun γ hγ ↦
    (lowMarginZeroGammaM_eq_f3_sub_f4 hδ hσ hη hημ hμ2η hγ.1).symm)

/-- Left limit `\lim_{\gamma \uparrow \gamma_1} b_\gamma = \bar{x}` (L993). -/
theorem tendsto_lowMarginBMax_gamma1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (lowMarginBMax δ σ μ η) (𝓝[<] (gamma1Threshold δ σ μ η))
      (𝓝 (xBarThreshold δ σ μ η)) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  have hc22 := c22Coeff_pos hδ hσ hη hημ hμ2η
  have hM := tendsto_lowMarginZeroGammaM_gamma1 hδ hσ hη hημ hμ2η; rw [lowMarginBMax_fun_eq]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hM.mul_const (1 + δ * etaBar σ μ))
  rw [lowMarginCriticalM_apply, show (1 / (1 + δ * etaBar σ μ)) * Real.log (c22Coeff δ σ μ η) *
    (1 + δ * etaBar σ μ) = Real.log (c22Coeff δ σ μ η) by field_simp [h1δ.ne'],
    Real.exp_log hc22] at hexp
  have hlim := (tendsto_const_nhds (x := c21Coeff δ σ μ η)).mul
    (((tendsto_const_nhds (x := δ * etaBar σ μ / (1 + δ * etaBar σ μ))).mul
      (hexp.sub_const 1)).add hM)
  rwa [show c21Coeff δ σ μ η * ((δ * etaBar σ μ / (1 + δ * etaBar σ μ)) * (c22Coeff δ σ μ η - 1) +
      lowMarginCriticalM δ σ μ η) = xBarThreshold δ σ μ η by
    rw [lowMarginCriticalM_apply, xBarThreshold_apply, c22Coeff_sub_one hδ hσ hη hημ,
      c21Coeff_apply]; field_simp [hδ.ne', hηb.ne', hsub.ne', h1δ.ne']; ring] at hlim

/-- Coordinate-span convergence `\lim_{\gamma \uparrow \gamma_1} \bar{f}_0(\alpha_\gamma) = 0`
(L993). -/
theorem tendsto_fBarFunc_alphaGamma_gamma1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (fun γ ↦ fBarFunc δ σ μ η γ 0 (alphaGamma δ σ μ η γ))
      (𝓝[<] (gamma1Threshold δ σ μ η)) (𝓝 0) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  let g1 := gamma1Threshold δ σ μ η; have hg1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  have hα_tend : Tendsto (alphaGamma δ σ μ η) (𝓝[<] g1) (𝓝 1) := by
    rw [show alphaGamma δ σ μ η = f2Func δ σ μ η from funext fun γ ↦ (f2Func_apply _ _ _ _ γ).symm]
    exact (l4 hδ hσ hη hημ hμ2η).2.2.1
  let K : Set (ℝ × ℝ) := Set.Icc (g1 / 2) g1 ×ˢ Set.Icc (1 : ℝ) 2
  let G : ℝ × ℝ → ℝ := fun p ↦ (p.1 * etaBar σ μ) ^ (etaBar σ μ * (δ + p.1) + 1) *
    (Real.Gamma (etaBar σ μ * (δ + p.1) + 1))⁻¹ * p.2 ^ (etaBar σ μ * (δ + p.1)) *
    Real.exp (-(p.1 * etaBar σ μ * p.2))
  have hG_eq : ∀ p ∈ K, G p = reinsuranceGammaPdf δ σ μ p.1 p.2 := fun p hp ↦ by
    rw [reinsuranceGammaPdf_eq_of_pos (zero_lt_one.trans_le hp.2.1),
      reinsuranceGammaRate_apply, reinsuranceGammaShape_apply]; dsimp only [G]; rw [div_eq_mul_inv]
  have hG_cont : ContinuousOn G K :=
    ((((continuousOn_fst.mul continuousOn_const).rpow (s := K)
      ((continuousOn_const.mul (continuousOn_const.add continuousOn_fst)).add continuousOn_const)
      fun p hp ↦ Or.inl (mul_pos ((half_pos hg1).trans_le hp.1.1) hηb).ne').mul
      (Real.continuous_inv_Gamma.comp ((continuous_const.mul (continuous_const.add
        continuous_fst)).add continuous_const)).continuousOn).mul
      (continuousOn_snd.rpow (s := K) (continuousOn_const.mul (continuousOn_const.add
        continuousOn_fst)) fun p hp ↦ Or.inl (zero_lt_one.trans_le hp.2.1).ne')).mul
      (Real.continuous_exp.comp
        (((continuous_fst.mul continuous_const).mul continuous_snd).neg)).continuousOn
  obtain ⟨pMin, hpMin_mem, hpMin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(g1, 1), ⟨by linarith, le_rfl⟩, ⟨le_rfl, one_le_two⟩⟩ hG_cont
  obtain ⟨pMax, _, hpMax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(g1, 1), ⟨by linarith, le_rfl⟩, ⟨le_rfl, one_le_two⟩⟩ hG_cont
  dsimp only at hpMin_mem hpMin hpMax
  let Gmin := G pMin; let Gmax := G pMax
  have hGmin_pos : 0 < Gmin := by
    dsimp only [Gmin]; rw [hG_eq pMin hpMin_mem]
    exact reinsuranceGammaPdf_pos hδ hσ hμ ((half_pos hg1).trans_le hpMin_mem.1.1)
      (zero_lt_one.trans_le hpMin_mem.2.1)
  let C₁ : ℝ := σ ^ 2 / (μ * Gmin) + etaBar σ μ * (μ - η) / Gmin
  have hbnd : Tendsto (fun γ ↦ Gmax * C₁ * (alphaGamma δ σ μ η γ - 1)) (𝓝[<] g1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Gmax * C₁)).mul (hα_tend.sub_const 1)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbnd (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ioo_mem_nhdsLT hg1, Ioo_mem_nhdsLT (half_lt_self hg1),
    hα_tend.eventually (Iic_mem_nhds one_lt_two)] with γ hγ hγ_half
    (hα_le2 : alphaGamma δ σ μ η γ ≤ 2)
  have hα_gt1 := one_lt_alphaGamma_of_lt_gamma1Threshold hδ hσ hη hημ hμ2η hγ.1 hγ.2
  have hpdf_bd : ∀ y ∈ Set.Icc (1 : ℝ) (alphaGamma δ σ μ η γ),
      Gmin ≤ reinsuranceGammaPdf δ σ μ γ y ∧ reinsuranceGammaPdf δ σ μ γ y ≤ Gmax := fun y hy ↦ by
    have hpK : (γ, y) ∈ K := ⟨⟨hγ_half.1.le, hγ.2.le⟩, ⟨hy.1, hy.2.trans hα_le2⟩⟩
    rw [← hG_eq (γ, y) hpK]; exact ⟨hpMin hpK, hpMax hpK⟩
  have hH_le : lowMarginHFunc δ σ μ γ 0 (alphaGamma δ σ μ η γ) ≤ 1 / Gmin := by
    rw [lowMarginHFunc_apply, neg_zero, Real.exp_zero]
    have hc : ContinuousOn (fun y : ℝ ↦ 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
        (Set.Icc 1 (alphaGamma δ σ μ η γ)) :=
      (continuousOn_const.div ((continuousOn_pow 2).mul (continuousOn_reinsuranceGammaPdf δ σ μ γ))
        fun y (hy : 0 < y) ↦ mul_ne_zero (pow_ne_zero 2 hy.ne')
          (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hy).ne').mono fun _ hy ↦
        zero_lt_one.trans_le hy.1
    have hle := intervalIntegral.integral_mono_on hα_gt1.le
      (hc.mono (Set.uIcc_of_le hα_gt1.le).subset).intervalIntegrable
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ 1 / Gmin) volume 1 _)
      fun y hy ↦ div_le_div_of_nonneg_left zero_le_one hGmin_pos
        (by simpa using mul_le_mul (one_le_pow₀ hy.1) (hpdf_bd y hy).1 hGmin_pos.le (by positivity))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans (mul_le_of_le_one_left (one_div_nonneg.mpr hGmin_pos.le) (by linarith))
  have hc31_le : c31Coeff δ σ μ η γ 0 ≤ C₁ := by
    rw [c31Coeff_apply]
    have hden_ge : μ * Gmin ≤ μ * (alphaGamma δ σ μ η γ *
        reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) := by
      have h1 : Gmin ≤ alphaGamma δ σ μ η γ *
          reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ) := by
        simpa using mul_le_mul hα_gt1.le (hpdf_bd _ ⟨hα_gt1.le, le_rfl⟩).1
          hGmin_pos.le (by positivity)
      exact mul_le_mul_of_nonneg_left h1 hμ.le
    have ht1_le : σ ^ 2 / (μ * alphaGamma δ σ μ η γ *
        reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) ≤ σ ^ 2 / (μ * Gmin) := by
      rw [mul_assoc μ (alphaGamma δ σ μ η γ)]
      exact div_le_div_of_nonneg_left (sq_nonneg σ) (mul_pos hμ hGmin_pos) hden_ge
    have ht2_le :=
      (mul_le_mul_of_nonneg_left hH_le (mul_pos hηb hsub).le).trans_eq (mul_one_div _ _)
    dsimp only [C₁]; linarith
  have hg_c := (continuousOn_reinsuranceGammaPdf δ σ μ γ).mono
    fun _ (hy : _ ∈ Set.Icc 1 (alphaGamma δ σ μ η γ)) ↦ zero_lt_one.trans_le hy.1
  have hfn_c : ContinuousOn (fun y ↦ c31Coeff δ σ μ η γ 0 * reinsuranceGammaPdf δ σ μ γ y -
      etaBar σ μ * (μ - η) * reinsuranceGammaPdf δ σ μ γ y * lowMarginHFunc δ σ μ γ 0 y)
      (Set.Icc 1 (alphaGamma δ σ μ η γ)) :=
    (((continuousOn_const : ContinuousOn (fun _ ↦ c31Coeff δ σ μ η γ 0) _).mul hg_c).sub
      (((continuousOn_const : ContinuousOn (fun _ ↦ etaBar σ μ * (μ - η)) _).mul hg_c).mul
        fun y hy ↦ (hasDerivAt_lowMarginHFunc hδ hσ hμ hγ.1 0
          (zero_lt_one.trans_le hy.1)).continuousAt.continuousWithinAt)).congr
      fun _ _ ↦ by simp [mul_assoc]
  have hpt : ∀ y ∈ Set.Icc 1 (alphaGamma δ σ μ η γ),
      c31Coeff δ σ μ η γ 0 * reinsuranceGammaPdf δ σ μ γ y -
        etaBar σ μ * (μ - η) * reinsuranceGammaPdf δ σ μ γ y * lowMarginHFunc δ σ μ γ 0 y ≤
      Gmax * C₁ := fun y hy ↦ by
    have hpdf := (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 (zero_lt_one.trans_le hy.1)).le
    have hH_nn : 0 ≤ lowMarginHFunc δ σ μ γ 0 y := by
      rw [lowMarginHFunc_apply, neg_zero, Real.exp_zero]
      exact intervalIntegral.integral_nonneg hy.1 fun t ht ↦ div_nonneg zero_le_one (mul_nonneg
        (sq_nonneg t) (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 (zero_lt_one.trans_le ht.1)).le)
    have := (mul_le_mul hc31_le (hpdf_bd y hy).2 hpdf (by positivity : 0 ≤ C₁)).trans_eq
      (mul_comm _ _)
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hηb.le hsub.le) hpdf) hH_nn]
  rw [Real.norm_eq_abs, abs_of_nonneg (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ.1 0
    (by rwa [neg_zero, Real.exp_zero])).2.le, fBarFunc_apply, fBarGeneral_apply, neg_zero,
    Real.exp_zero]
  have hint := intervalIntegral.integral_mono_on hα_gt1.le
    (hfn_c.mono (Set.uIcc_of_le hα_gt1.le).subset).intervalIntegrable
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ Gmax * C₁) volume 1 _) hpt
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ (Gmax * C₁)] at hint

end BelowGamma1

end Papers.arxiv_2312_17131

end
