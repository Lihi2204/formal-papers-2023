module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fasondini, J. R. King, J. A. C.
   Weideman, "Complex-plane singularity dynamics for blow up in a nonlinear heat equation:
   analysis and computation", arXiv:2308.03452, https://arxiv.org/abs/2308.03452, DOI:
   https://doi.org/10.1088/1361-6544/ad700b. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03452.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import PaperLib.Analysis.ODE.RiccatiBlowUp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Initial Data, Threshold Behavior, and Open Conjecture for the Quadratic NLH

Formalization of Appendix F of `arXiv:2308.03452` on general `2 * π`-periodic and
`α cos x + β` initial data for `u_t = u_{xx} + u^2`: two-mode ODE reduction, Riccati blow-up and
heat-death dichotomy, small- and large-amplitude general regimes, the Appendix F.4 whole-line
threshold open conjecture, Appendix F.5's exponentially small blow-up shift, Errata 4 & 5, and
complex-plane singularity speeds.

## Main declarations

* `IsTwoModeNLHSol`, `isTwoModeNLHSol_neg_alpha`, `twoMode_blowup_lifespan_le`,
  `twoMode_heatDeath_zero_alpha`, `separableHeatSol_pde`, `smallTime_abt0_approx`
* `abSmallAmpV0`, `abSmallAmpV1`, `abSmallAmp_v0_v1_pde`
* `abLargeAmpV0`, `abLargeAmpV1`, `abLargeAmp_v0_v1_pde`, `abLargeAmp_rescaled_pde_iff`,
  `abLargeAmp_borderline_init_and_matching`, `erratum4_abLargeAmp_pos_quad_counterexample`,
  `abLargeAmp_nu0_rescale_iff`, `abLargeAmp_similarity_iff`
* `IsWholeLineNLHSol`, `LargeAmpAsymptI`, `LargeAmpThresholdConjecture`
* `regime5U0`, `regime5U1`, `regime5V0`, `regime5V0Tex`, `regime5_u0_u1_pde`, `regime5_v0_corr`,
  `erratum5_v0_tex_counterexample`, `heatDeath_singularity_balance`

## Source correspondence

`main_Nonlinearity.tex` (`arXiv:2308.03452`), Appendix F
(`sect:appicab`, 3161–3373): F.1 (`eq:heatdeath`, `eq:heatsolint`, `eq:NLH2modesystem`,
3163–3220), F.2 (3225–3230), F.3 (`sec:absmallamp`, 3236–3278), F.4 (`eq:n6`–`eq:n8`, 3280–3333),
F.5 (3335–3355), and F.6 (`eq:n9`, `eq:n11`, 3357–3372).

## Formalization Notes

* **Erratum 4 (`App. F.4`, lines 3296 & 3300)**: line 3296 prints `V₀(x) ~ ν₀ x^2` (`ν₀ > 0`)
  instead of `V₀(x) ~ -ν₀ x^2` for a global maximum at `x = 0`
  (`erratum4_abLargeAmp_pos_quad_counterexample`, `abLargeAmp_borderline_init_and_matching`), and
  `eq:n6` (line 3300) prints `x = ε^{-1/4} ξ` instead of `x = ε^{1/4} ξ`
  (`abLargeAmp_rescaled_pde_iff`).
* **Erratum 5 (`App. F.5`, line 3347)**: printed `v₀ = 1 / (-T - (1 / β^2) exp(-β) cos x)` has
  `exp(-β)` instead of `exp(-1/β)`, failing to match `u₀ + ε u₁` near `t = 1/β` and the `x = 0`
  blow-up time `T = -exp(-1/β) / β^2` (line 3351) whenever `β ≠ 1`
  (`erratum5_v0_tex_counterexample`).
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval Topology
namespace Papers.arxiv_2308_03452

private lemma hasDerivAt_id' (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
private lemma hasDerivAt_exp_mul (a s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (a * r)) (a * Real.exp (a * s)) s :=
  ((Real.hasDerivAt_exp (a * s)).comp s ((hasDerivAt_id' s).const_mul a)).congr_deriv (by ring)
private lemma deriv2_cos_add (c a k b m x : ℝ) :
    deriv (deriv (fun y ↦ c + a * Real.cos (k * y) + b * Real.cos (m * y))) x =
      -(a * k ^ 2 * Real.cos (k * x) + b * m ^ 2 * Real.cos (m * x)) := by
  have hc (q y : ℝ) := (Real.hasDerivAt_cos (q * y)).comp y ((hasDerivAt_id' y).const_mul q)
  have hs (q y : ℝ) := (Real.hasDerivAt_sin (q * y)).comp y ((hasDerivAt_id' y).const_mul q)
  rw [show deriv (fun y ↦ c + a * Real.cos (k * y) + b * Real.cos (m * y)) = fun y ↦
      -(a * k * Real.sin (k * y) + b * m * Real.sin (m * y)) from funext fun y ↦
    ((((hc k y).const_mul a).const_add c).fun_add ((hc m y).const_mul b)).deriv.trans (by ring)]
  exact ((((hs k x).const_mul (a * k)).fun_add
    ((hs m x).const_mul (b * m))).fun_neg).deriv.trans (by ring)
private lemma deriv2_affine_mul {F : ℝ → ℝ} {a c y y' : ℝ} (hy' : a * y = y')
    (hF1 : ∀ᶠ ξ in 𝓝 y', DifferentiableAt ℝ F ξ) (hF2 : DifferentiableAt ℝ (deriv F) y') :
    deriv (fun z ↦ c * F (a * z)) y = c * a * deriv F y' ∧
      deriv (deriv (fun z ↦ c * F (a * z))) y = c * a ^ 2 * deriv (deriv F) y' := by
  subst hy'
  have hev : (fun z ↦ deriv (fun w ↦ c * F (a * w)) z) =ᶠ[𝓝 y]
      fun z ↦ c * a * deriv F (a * z) :=
    ((by fun_prop : Continuous fun z ↦ a * z).continuousAt.tendsto.eventually hF1).mono
      fun z hz ↦ ((hz.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul a)).const_mul
        c).deriv.trans (by ring)
  have h2 : HasDerivAt (fun z ↦ c * a * deriv F (a * z)) (c * a ^ 2 * deriv (deriv F) (a * y)) y :=
    ((hF2.hasDerivAt.comp y (by simpa using ((hasDerivAt_id' y).const_mul a) :
      HasDerivAt (fun z ↦ a * z) a y)).const_mul (c * a)).congr_deriv (by ring)
  exact ⟨hev.self_of_nhds, (h2.congr_of_eventuallyEq hev).deriv⟩

/-! ### 1. Two-Mode ODE Approximation, Riccati Blow-Up, and Heat Death -/

/-- Classical solution `(α, β)` on `[0, T)` to the two-mode NLH Galerkin ODE system
`β' = β^2 + α^2 / 2`, `α' = (2 β - 1) α`. -/
def IsTwoModeNLHSol (α β : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ ContinuousOn α (Ico 0 T) ∧ ContinuousOn β (Ico 0 T) ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt β (β t ^ 2 + α t ^ 2 / 2) t ∧ HasDerivAt α ((2 * β t - 1) * α t) t
/-- Definitional unfolding of `IsTwoModeNLHSol`. -/
theorem isTwoModeNLHSol_def (α β : ℝ → ℝ) (T : ℝ) : IsTwoModeNLHSol α β T ↔
    0 < T ∧ ContinuousOn α (Ico 0 T) ∧ ContinuousOn β (Ico 0 T) ∧
      ∀ t ∈ Ioo 0 T,
        HasDerivAt β (β t ^ 2 + α t ^ 2 / 2) t ∧ HasDerivAt α ((2 * β t - 1) * α t) t :=
  Iff.rfl
/-- Sign-flip symmetry `α ↦ -α` of the two-mode ODE system (corresponding to `x ↦ x + π`
in `β + α cos x`). -/
theorem isTwoModeNLHSol_neg_alpha {α β : ℝ → ℝ} {T : ℝ} (h : IsTwoModeNLHSol α β T) :
    IsTwoModeNLHSol (fun t ↦ -α t) β T ∧
      ∀ x t : ℝ, β t + (-α t) * Real.cos x = β t + α t * Real.cos (x + π) := by
  obtain ⟨hT, hα, hβ, hode⟩ := h
  refine ⟨⟨hT, hα.neg, hβ, fun t ht ↦ ?_⟩, fun x t ↦ by rw [Real.cos_add_pi]; ring⟩
  obtain ⟨hdβ, hdα⟩ := hode t ht
  exact ⟨hdβ.congr_deriv (by ring), (hdα.neg.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)⟩
/-- **Two-mode finite-time blow-up**: if `0 < β 0`, then `T ≤ (β 0)⁻¹`; more generally, for any
non-zero initial datum `(α 0, β 0) ≠ (0, 0)` with `0 ≤ β 0`, no global two-mode solution exists. -/
theorem twoMode_blowup_lifespan_le (α β : ℝ → ℝ) :
    (∀ T : ℝ, IsTwoModeNLHSol α β T → 0 < β 0 → T ≤ (β 0)⁻¹) ∧
      (0 ≤ β 0 → (α 0 ≠ 0 ∨ β 0 ≠ 0) → ¬ ∀ T > 0, IsTwoModeNLHSol α β T) := by
  have hpos_bound : ∀ (α' β' : ℝ → ℝ) (T' : ℝ),
      IsTwoModeNLHSol α' β' T' → 0 < β' 0 → T' ≤ (β' 0)⁻¹ := by
    intro α' β' T' ⟨_, _, hβ', hode'⟩ hβ₀
    have hm_cont : ContinuousOn (fun t ↦ -β' t) (Ico 0 T') := hβ'.neg
    have hlife := ODE.pure_riccati_subsolution_lifespan_le (c := 1) (T := T') one_pos hm_cont
      (fun t ht ↦ (hode' t ht).1.neg) (fun t ht ↦ by nlinarith [sq_nonneg (α' t)]) (by linarith)
    calc T' ≤ -1 / (1 * -β' 0) := hlife
      _ = (β' 0)⁻¹ := by field_simp [hβ₀.ne']
  refine ⟨hpos_bound α β, fun hβ₀ hne hall ↦ ?_⟩
  rcases hne with hα₀ | hβ₀_ne
  · obtain ⟨_, hα1, hβ1, hode1⟩ := hall 1 one_pos
    let g : ℝ → ℝ := fun t ↦ β t ^ 2 + α t ^ 2 / 2
    have hIco_mem : Ico (0 : ℝ) 1 ∈ 𝓝[≥] 0 := Set.ordConnected_Ico.mem_nhdsGE
      (⟨le_rfl, one_pos⟩ : (0 : ℝ) ∈ Ico 0 1) (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ico 0 1)
      (by norm_num)
    have htend : Tendsto g (𝓝[≥] 0) (𝓝 (g 0)) :=
      (((hβ1.pow 2).add ((hα1.pow 2).div_const 2)).continuousWithinAt
        ⟨le_rfl, one_pos⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hIco_mem)
    obtain ⟨u₀, hu₀, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      (htend.eventually (lt_mem_nhds (by dsimp [g]; positivity : 0 < g 0)))
    let δ : ℝ := min u₀ (1 / 2)
    have hδ_pos : 0 < δ := lt_min hu₀ (by norm_num)
    have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hβ_half_pos : 0 < β (δ / 2) := by
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope β g (by positivity)
        (hβ1.mono (Icc_subset_Ico_right (by linarith : δ / 2 < 1)))
        fun t ht ↦ (hode1 t ⟨ht.1, ht.2.trans (by linarith)⟩).1
      have hc_lt : c < u₀ := hc.2.trans_le (by dsimp [δ]; linarith [min_le_left u₀ (1 / 2)])
      have hdiff_pos : 0 < (β (δ / 2) - β 0) / (δ / 2 - 0) := hslope ▸ hsub ⟨hc.1.le, hc_lt⟩
      linarith [(div_pos_iff_of_pos_right (by linarith : 0 < δ / 2 - 0)).mp hdiff_pos]
    have hinv_pos : 0 < (β (δ / 2))⁻¹ := inv_pos.mpr hβ_half_pos
    let Tbig : ℝ := δ / 2 + (β (δ / 2))⁻¹ + 1
    obtain ⟨_, hαb, hβb, hodeb⟩ := hall Tbig (by dsimp [Tbig]; linarith)
    have hmap : Continuous (fun t : ℝ ↦ t + δ / 2) := continuous_id.add continuous_const
    have hshift : IsTwoModeNLHSol (fun t ↦ α (t + δ / 2)) (fun t ↦ β (t + δ / 2))
        (Tbig - δ / 2) :=
      ⟨by dsimp [Tbig]; linarith,
        hαb.comp hmap.continuousOn fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        hβb.comp hmap.continuousOn fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        fun t ht ↦ let ⟨hdβ, hdα⟩ := hodeb (t + δ / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by simpa [Function.comp_def, mul_one] using hdβ.comp t ((hasDerivAt_id' t).add_const _),
           by simpa [Function.comp_def, mul_one] using hdα.comp t ((hasDerivAt_id' t).add_const _)⟩⟩
    have hbd := hpos_bound _ _ (Tbig - δ / 2) hshift (by simpa using hβ_half_pos)
    dsimp only [Tbig] at hbd; rw [zero_add] at hbd; linarith
  · have hpos : 0 < β 0 := lt_of_le_of_ne hβ₀ (Ne.symm hβ₀_ne)
    have hbd := hpos_bound α β ((β 0)⁻¹ + 1) (hall ((β 0)⁻¹ + 1) (by positivity)) hpos
    linarith
/-- **Two-mode heat-death solution**: when `α ≡ 0` and `β₀ < 0`, `β(t) = (β₀⁻¹ - t)⁻¹`
solves the two-mode system globally for all `T > 0` with `β(0) = β₀` and `t * β(t) → -1` as
`t → +∞`. -/
theorem twoMode_heatDeath_zero_alpha {β₀ : ℝ} (hβ₀ : β₀ < 0) :
    let β : ℝ → ℝ := fun t ↦ (β₀⁻¹ - t)⁻¹;
    β 0 = β₀ ∧ (∀ T > 0, IsTwoModeNLHSol (fun _ ↦ 0) β T) ∧
      Tendsto (fun t ↦ t * β t) atTop (𝓝 (-1)) := by
  dsimp only
  have hden_ne : ∀ t : ℝ, 0 ≤ t → β₀⁻¹ - t ≠ 0 := fun t ht ↦ by
    have : β₀⁻¹ < 0 := inv_neg''.mpr hβ₀; linarith
  refine ⟨by simp, fun T hT ↦ ⟨hT, continuousOn_const,
      (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ hden_ne t ht.1, fun t ht ↦ ?_⟩, ?_⟩
  · have hd : HasDerivAt (fun s ↦ (β₀⁻¹ - s)⁻¹) ((β₀⁻¹ - t)⁻¹ ^ 2 + 0 ^ 2 / 2) t :=
      (((hasDerivAt_id' t).const_sub β₀⁻¹).inv (hden_ne t ht.1.le)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
        (by field_simp [hden_ne t ht.1.le]; ring)
    exact ⟨hd, by simpa using hasDerivAt_const t (0 : ℝ)⟩
  · have hden : Tendsto (fun t : ℝ ↦ β₀⁻¹ * t⁻¹ - 1) atTop (𝓝 (-1)) := by
      simpa using (tendsto_inv_atTop_zero.const_mul β₀⁻¹).sub (tendsto_const_nhds (x := (1 : ℝ)))
    refine (by simpa using hden.inv₀ (by norm_num : (-1 : ℝ) ≠ 0) :
        Tendsto (fun t : ℝ ↦ (β₀⁻¹ * t⁻¹ - 1)⁻¹) atTop (𝓝 (-1))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hne := hden_ne t ht.le
    rw [show β₀⁻¹ * t⁻¹ - 1 = (β₀⁻¹ - t) / t by field_simp [ht.ne'], inv_div, div_eq_mul_inv]
/-- Separable linear heat eigenmodes `C * exp(-k^2 t) * cos(k x)` (in particular
`A * exp(-t) * cos x` and `B * exp(-4 t) * cos(2 x)`) solve `u_t = u_{xx}` globally, while
`u(x, t) = -1 / t` solves `u_t = u_{xx} + u^2` on `(0, ∞)`. -/
theorem separableHeatSol_pde (A : ℝ) :
    (∀ x t : ℝ, let u : ℝ → ℝ → ℝ := fun y s ↦ A * Real.exp (-s) * Real.cos y;
      deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x) ∧
    (∀ (k : ℕ) (C x t : ℝ),
      let u : ℝ → ℝ → ℝ := fun y s ↦ C * Real.exp (-(k : ℝ) ^ 2 * s) * Real.cos ((k : ℝ) * y);
      deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x) ∧
    (∀ x t : ℝ, t ≠ 0 → let u : ℝ → ℝ → ℝ := fun _ s ↦ -1 / s;
      deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x + (u x t) ^ 2) := by
  have hmode : ∀ (k : ℕ) (C x t : ℝ),
      let u : ℝ → ℝ → ℝ := fun y s ↦ C * Real.exp (-(k : ℝ) ^ 2 * s) * Real.cos ((k : ℝ) * y);
      deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x := fun k C x t ↦ by
    have hdt : deriv (fun s ↦ C * Real.exp (-(k : ℝ) ^ 2 * s) * Real.cos ((k : ℝ) * x)) t =
        -(k : ℝ) ^ 2 * C * Real.exp (-(k : ℝ) ^ 2 * t) * Real.cos ((k : ℝ) * x) :=
      (((hasDerivAt_exp_mul (-(k : ℝ) ^ 2) t).const_mul C).mul_const
        (Real.cos ((k : ℝ) * x))).deriv.trans (by ring)
    have hxx : deriv (deriv (fun y ↦ C * Real.exp (-(k : ℝ) ^ 2 * t) * Real.cos ((k : ℝ) * y))) x =
        -(k : ℝ) ^ 2 * C * Real.exp (-(k : ℝ) ^ 2 * t) * Real.cos ((k : ℝ) * x) := by
      rw [show (fun y ↦ C * Real.exp (-(k : ℝ) ^ 2 * t) * Real.cos ((k : ℝ) * y)) = fun y ↦ 0 +
          (C * Real.exp (-(k : ℝ) ^ 2 * t)) * Real.cos ((k : ℝ) * y) + 0 * Real.cos ((k : ℝ) * y)
          from funext fun y ↦ by ring, deriv2_cos_add]; ring
    dsimp only; rw [hdt, hxx]
  refine ⟨fun x t ↦ by simpa using hmode 1 A x t, hmode, fun x t ht ↦ ?_⟩
  have hdt : deriv (fun s : ℝ ↦ -1 / s) t = 1 / t ^ 2 := by
    simp only [one_div, neg_div]; exact (hasDerivAt_inv ht).neg.deriv.trans (by ring)
  have hxx : deriv (deriv (fun _ : ℝ ↦ (-1 / t : ℝ))) x = 0 := by simp only [deriv_const']
  dsimp only; rw [hdt, hxx]; ring
/-- Small-time two-term approximation for `u(x, 0) = α * cos x + β`: matches the initial datum
at `t = 0` and satisfies `∂_t u_{approx} |_{t = 0} = ∂_{xx}(α cos x + β) + (α cos x + β)^2`. -/
theorem smallTime_abt0_approx (α β x : ℝ) :
    let u₀ : ℝ → ℝ → ℝ := fun y t ↦ α * Real.cos y + β + t * (β ^ 2 + (1 / 2 : ℝ) * α ^ 2 +
      (2 * β - 1) * α * Real.cos y + (1 / 2 : ℝ) * α ^ 2 * Real.cos (2 * y));
    u₀ x 0 = α * Real.cos x + β ∧ deriv (u₀ x) 0 =
      deriv (deriv (fun y ↦ α * Real.cos y + β)) x + (α * Real.cos x + β) ^ 2 := by
  dsimp only
  let c₁ : ℝ := β ^ 2 + (1 / 2 : ℝ) * α ^ 2 + (2 * β - 1) * α * Real.cos x +
    (1 / 2 : ℝ) * α ^ 2 * Real.cos (2 * x)
  have hdt : deriv (fun t ↦ α * Real.cos x + β + t * c₁) 0 = c₁ :=
    (((hasDerivAt_const (0 : ℝ) (α * Real.cos x + β)).fun_add
      ((hasDerivAt_id' 0).mul_const c₁)).deriv).trans (by ring)
  have hxx : deriv (deriv (fun y ↦ α * Real.cos y + β)) x = -(α * Real.cos x) := by
    rw [show (fun y ↦ α * Real.cos y + β) = fun y ↦ β + α * Real.cos (1 * y) +
        0 * Real.cos (1 * y) from funext fun y ↦ by simp; ring, deriv2_cos_add]; simp
  refine ⟨by ring, ?_⟩
  rw [hdt, hxx]; dsimp [c₁]; rw [Real.cos_two_mul]; ring

/-! ### 2. Small- and Large-Amplitude General Regimes -/

/-- Leading-order small-amplitude solution `v₀(x, t) = b + a * exp(-t) * cos x`. -/
def abSmallAmpV0 (a b x t : ℝ) : ℝ := b + a * Real.exp (-t) * Real.cos x
/-- Definitional unfolding of `abSmallAmpV0`. -/
theorem abSmallAmpV0_def (a b x t : ℝ) :
    abSmallAmpV0 a b x t = b + a * Real.exp (-t) * Real.cos x := rfl
/-- First-order small-amplitude correction `v₁(x, t)` for `u(x, 0) = ε (a cos x + b)`. -/
def abSmallAmpV1 (a b x t : ℝ) : ℝ :=
  b ^ 2 * t + (1 / 4 : ℝ) * a ^ 2 * (1 - Real.exp (-2 * t)) +
    2 * a * b * t * Real.exp (-t) * Real.cos x +
    (1 / 4 : ℝ) * a ^ 2 * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x)
/-- Definitional unfolding of `abSmallAmpV1`. -/
theorem abSmallAmpV1_def (a b x t : ℝ) : abSmallAmpV1 a b x t =
    b ^ 2 * t + (1 / 4 : ℝ) * a ^ 2 * (1 - Real.exp (-2 * t)) +
      2 * a * b * t * Real.exp (-t) * Real.cos x +
      (1 / 4 : ℝ) * a ^ 2 * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x) := rfl
/-- Small-amplitude general regime: `v₀` solves `∂_t v₀ = ∂_{xx} v₀`, `v₁` solves
`∂_t v₁ = ∂_{xx} v₁ + v₀^2` with `v₀(x, 0) = b + a cos x` and `v₁(x, 0) = 0`, the spatial
mean and first cosine projection extract `b` and `a`, and for `t = T / ε` the `ε`-expansion
matches `k / (1 - k * T)` (`k = b + (1/4) ε a^2`). -/
theorem abSmallAmp_v0_v1_pde (a b x t : ℝ) :
    abSmallAmpV0 a b x 0 = b + a * Real.cos x ∧ abSmallAmpV1 a b x 0 = 0 ∧
      deriv (abSmallAmpV0 a b x) t = deriv (deriv (fun y ↦ abSmallAmpV0 a b y t)) x ∧
      deriv (abSmallAmpV1 a b x) t =
        deriv (deriv (fun y ↦ abSmallAmpV1 a b y t)) x + (abSmallAmpV0 a b x t) ^ 2 ∧
      (let V : ℝ → ℝ := fun y ↦ a * Real.cos y + b;
        spatialMean (fun y _ ↦ V y) 0 = b ∧ 2 * spatialMean (fun y _ ↦ V y * Real.cos y) 0 = a) ∧
      (∀ {ε T : ℝ}, ε ≠ 0 → let k : ℝ := b + (1 / 4 : ℝ) * ε * a ^ 2; 1 - k * T ≠ 0 →
        deriv (fun S ↦ k / (1 - k * S)) T = (k / (1 - k * T)) ^ 2 ∧
        (b + ε * (b ^ 2 * (T / ε) + (1 / 4 : ℝ) * a ^ 2) = k + b ^ 2 * T)) := by
  have hv0_t : deriv (abSmallAmpV0 a b x) t = -(a * Real.exp (-t) * Real.cos x) :=
    ((((hasDerivAt_const t b).fun_add (((hasDerivAt_exp_mul (-1) t).const_mul a).mul_const
      (Real.cos x))).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      rw [abSmallAmpV0_def]; simp)).congr_deriv (by simp)).deriv
  have hv0_xx : deriv (deriv (fun y ↦ abSmallAmpV0 a b y t)) x =
      -(a * Real.exp (-t) * Real.cos x) := by
    rw [show (fun y ↦ abSmallAmpV0 a b y t) = fun y ↦ b + (a * Real.exp (-t)) * Real.cos (1 * y) +
        0 * Real.cos (1 * y) from funext fun y ↦ by rw [abSmallAmpV0_def]; simp, deriv2_cos_add]
    simp
  have hv1_t : deriv (abSmallAmpV1 a b x) t =
      b ^ 2 + (1 / 2 : ℝ) * a ^ 2 * Real.exp (-2 * t) +
        2 * a * b * (1 - t) * Real.exp (-t) * Real.cos x +
        (1 / 4 : ℝ) * a ^ 2 * (-2 * Real.exp (-2 * t) + 4 * Real.exp (-4 * t)) *
          Real.cos (2 * x) := by
    have h0 : HasDerivAt (fun s ↦ b ^ 2 * s) (b ^ 2) t := by
      simpa using (hasDerivAt_id' t).const_mul (b ^ 2)
    have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_exp_mul (-2) t)).const_mul
      ((1 / 4 : ℝ) * a ^ 2)
    have h2 : HasDerivAt (fun s ↦ 2 * a * b * s * Real.exp (-s) * Real.cos x)
        (2 * a * b * (1 - t) * Real.exp (-t) * Real.cos x) t :=
      ((((hasDerivAt_id' t).const_mul (2 * a * b)).mul
        (hasDerivAt_exp_mul (-1) t)).mul_const (Real.cos x)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp) |>.congr_deriv (by simp only [neg_one_mul]; ring)
    have h3 := (((hasDerivAt_exp_mul (-2) t).fun_sub (hasDerivAt_exp_mul (-4) t)).const_mul
      ((1 / 4 : ℝ) * a ^ 2)).mul_const (Real.cos (2 * x))
    refine (((((h0.fun_add h1).fun_add h2).fun_add h3).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (abSmallAmpV1_def a b x s).symm)).deriv).trans ?_
    ring
  have hv1_xx : deriv (deriv (fun y ↦ abSmallAmpV1 a b y t)) x =
      -(2 * a * b * t * Real.exp (-t) * Real.cos x +
        a ^ 2 * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x)) := by
    rw [show (fun y ↦ abSmallAmpV1 a b y t) = fun y ↦
        (b ^ 2 * t + (1 / 4 : ℝ) * a ^ 2 * (1 - Real.exp (-2 * t))) +
          (2 * a * b * t * Real.exp (-t)) * Real.cos (1 * y) +
          ((1 / 4 : ℝ) * a ^ 2 * (Real.exp (-2 * t) - Real.exp (-4 * t))) * Real.cos (2 * y) from
        funext fun y ↦ by rw [abSmallAmpV1_def]; simp, deriv2_cos_add, one_mul]
    ring
  have hexp2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  refine ⟨by simp [abSmallAmpV0_def], by simp [abSmallAmpV1_def], by rw [hv0_t, hv0_xx],
    ?_, ⟨?_, ?_⟩, fun {ε T} hε hk ↦ ⟨?_, by field_simp [hε]; ring⟩⟩
  · rw [hv1_t, hv1_xx, abSmallAmpV0_def, Real.cos_two_mul, hexp2]; ring
  · rw [spatialMean_def]; dsimp only
    rw [intervalIntegral.integral_add (f := fun y ↦ a * Real.cos y) (g := fun _ ↦ b)
        ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_cos, Real.sin_neg, Real.sin_pi, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hpi]; ring
  · rw [spatialMean_def]; dsimp only
    have hcos2 : (∫ y in (-π)..π, (a / 2 : ℝ) * Real.cos (2 * y)) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ Real.sin (2 * y) / 2)
          (f' := fun y ↦ Real.cos (2 * y))
          (fun y _ ↦ (((Real.hasDerivAt_sin (2 * y)).comp y
            ((hasDerivAt_id' y).const_mul 2)).div_const 2).congr_deriv (by ring))
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hs1 : Real.sin (2 * π) = 0 := Real.sin_two_pi
      have hs2 : Real.sin (2 * -π) = 0 := by rw [mul_neg, Real.sin_neg, hs1, neg_zero]
      rw [hs1, hs2]; norm_num
    have hcongr : (∫ y in (-π)..π, (a * Real.cos y + b) * Real.cos y) =
        ∫ y in (-π)..π, ((a / 2 : ℝ) + (a / 2 : ℝ) * Real.cos (2 * y) + b * Real.cos y) :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [Real.cos_two_mul]; ring
    have hc1 : Continuous fun y : ℝ ↦ (a / 2 : ℝ) + (a / 2 : ℝ) * Real.cos (2 * y) := by fun_prop
    have hc2 : Continuous fun y : ℝ ↦ b * Real.cos y := by fun_prop
    have hc3 : Continuous fun y : ℝ ↦ (a / 2 : ℝ) * Real.cos (2 * y) := by fun_prop
    rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hc3.intervalIntegrable _ _), hcos2, add_zero, intervalIntegral.integral_const_mul,
      integral_cos, Real.sin_neg, Real.sin_pi, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hpi]; ring
  · let k : ℝ := b + (1 / 4 : ℝ) * ε * a ^ 2
    have hd := ((hasDerivAt_id' T).const_mul k).const_sub (1 : ℝ)
    exact (((hasDerivAt_const T k).fun_div hd hk).deriv).trans
      (by dsimp only [k]; field_simp [hk]; ring)

/-- Leading-order large-amplitude outer term `v₀(x, T) = V₀(x) / (1 - T * V₀(x))`. -/
def abLargeAmpV0 (V₀ : ℝ → ℝ) (x T : ℝ) : ℝ := V₀ x / (1 - T * V₀ x)
/-- Definitional unfolding of `abLargeAmpV0`. -/
theorem abLargeAmpV0_def (V₀ : ℝ → ℝ) (x T : ℝ) :
    abLargeAmpV0 V₀ x T = V₀ x / (1 - T * V₀ x) := rfl
/-- First-order large-amplitude outer term `v₁(x, T) = V₁(x) / (1 - T * V₀(x))^2`. -/
def abLargeAmpV1 (V₀ V₁ : ℝ → ℝ) (x T : ℝ) : ℝ := V₁ x / (1 - T * V₀ x) ^ 2
/-- Definitional unfolding of `abLargeAmpV1`. -/
theorem abLargeAmpV1_def (V₀ V₁ : ℝ → ℝ) (x T : ℝ) :
    abLargeAmpV1 V₀ V₁ x T = V₁ x / (1 - T * V₀ x) ^ 2 := rfl
/-- Large-amplitude outer hierarchy: `v₀ = V₀ / (1 - T V₀)` and `v₁ = V₁ / (1 - T V₀)^2` solve
`∂_T v₀ = v₀^2` and `∂_T v₁ = 2 v₀ v₁`, and under `t = ε T`, `u = v / ε` the NLH
`∂_t u = ∂_{xx} u + u^2` holds iff `∂_T v = ε ∂_{xx} v + v^2`. -/
theorem abLargeAmp_v0_v1_pde (V₀ V₁ : ℝ → ℝ) (x T : ℝ) :
    abLargeAmpV0 V₀ x 0 = V₀ x ∧ abLargeAmpV1 V₀ V₁ x 0 = V₁ x ∧
      (1 - T * V₀ x ≠ 0 →
        deriv (abLargeAmpV0 V₀ x) T = (abLargeAmpV0 V₀ x T) ^ 2 ∧
        deriv (abLargeAmpV1 V₀ V₁ x) T = 2 * abLargeAmpV0 V₀ x T * abLargeAmpV1 V₀ V₁ x T) ∧
      (∀ (v : ℝ → ℝ → ℝ) {ε : ℝ}, 0 < ε →
        (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ v z T) y) →
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ v z T) y) x →
        DifferentiableAt ℝ (v x) T →
        let u : ℝ → ℝ → ℝ := fun y s ↦ v y (s / ε) / ε; let t : ℝ := ε * T;
        deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x + (u x t) ^ 2 ↔
          deriv (v x) T = ε * deriv (deriv (fun y ↦ v y T)) x + (v x T) ^ 2) := by
  refine ⟨by simp [abLargeAmpV0_def], by simp [abLargeAmpV1_def], fun hD ↦ ?_,
    fun v {ε} hε hvx hvxx hvt ↦ ?_⟩
  · have hlin : HasDerivAt (fun S ↦ 1 - S * V₀ x) (-V₀ x) T := by
      simpa using (hasDerivAt_const T (1 : ℝ)).fun_sub ((hasDerivAt_id' T).mul_const (V₀ x))
    rw [show deriv (abLargeAmpV0 V₀ x) T = deriv (fun S ↦ V₀ x / (1 - S * V₀ x)) T from rfl,
      show deriv (abLargeAmpV1 V₀ V₁ x) T = deriv (fun S ↦ V₁ x / (1 - S * V₀ x) ^ 2) T from rfl,
      ((hasDerivAt_const T (V₀ x)).fun_div hlin hD).deriv,
      ((hasDerivAt_const T (V₁ x)).fun_div (hlin.fun_pow 2) (pow_ne_zero 2 hD)).deriv,
      abLargeAmpV0_def, abLargeAmpV1_def]
    simp only [Nat.reduceSub, pow_one]
    exact ⟨by field_simp [hD]; ring, by field_simp [hD]; ring⟩
  · dsimp only
    have ht_eq : ε * T / ε = T := by field_simp [hε.ne']
    have hdt : deriv (fun s ↦ v x (s / ε) / ε) (ε * T) = deriv (v x) T / ε ^ 2 := by
      have hd := (((ht_eq ▸ hvt).hasDerivAt.comp (ε * T)
        ((hasDerivAt_id' (ε * T)).div_const ε)).div_const ε).deriv
      rw [Function.comp_def, ht_eq] at hd; exact hd.trans (by ring)
    have hxx : deriv (deriv (fun y ↦ v y (ε * T / ε) / ε)) x =
        deriv (deriv (fun y ↦ v y T)) x / ε := by
      have hev : (fun y ↦ deriv (fun z ↦ v z (ε * T / ε) / ε) y) =ᶠ[𝓝 x]
          fun y ↦ deriv (fun z ↦ v z T) y / ε :=
        hvx.mono fun y hy ↦ by simp_rw [ht_eq]; exact (hy.hasDerivAt.div_const ε).deriv
      exact ((hvxx.hasDerivAt.div_const ε).congr_of_eventuallyEq hev).deriv
    rw [hdt, hxx, ht_eq]
    constructor <;> intro h <;> { field_simp [hε.ne'] at h ⊢; linarith }

private lemma largeAmp_scale_pde_equiv (p : ℝ) (φ : ℝ → ℝ → ℝ) {ε ξ τ : ℝ} (hε : 0 < ε)
    (h1 : ∀ᶠ ζ in 𝓝 ξ, DifferentiableAt ℝ (fun z ↦ φ z τ) ζ)
    (h2 : DifferentiableAt ℝ (fun ζ ↦ deriv (fun z ↦ φ z τ) ζ) ξ)
    (hτ : DifferentiableAt ℝ (φ ξ) τ) :
    let v : ℝ → ℝ → ℝ := fun y s ↦ ε ^ (1 / 2 : ℝ) * φ (ε ^ p * y) (ε ^ (1 / 2 : ℝ) * s);
    let x : ℝ := ε ^ (-p) * ξ; let T : ℝ := ε ^ (-(1 / 2 : ℝ)) * τ;
    deriv (v x) T = ε * deriv (deriv (fun y ↦ v y T)) x + (v x T) ^ 2 ↔
      deriv (φ ξ) τ = ε ^ (1 / 2 + 2 * p) * deriv (deriv (fun ζ ↦ φ ζ τ)) ξ + (φ ξ τ) ^ 2 := by
  dsimp only
  have hp_inv : ε ^ p * ε ^ (-p) = 1 := by rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
  have h12_inv : ε ^ (1 / 2 : ℝ) * ε ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
  have hs12 : (ε ^ (1 / 2 : ℝ)) ^ 2 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have hx_eq : ε ^ p * (ε ^ (-p) * ξ) = ξ := by rw [← mul_assoc, hp_inv, one_mul]
  have hT_eq : ε ^ (1 / 2 : ℝ) * (ε ^ (-(1 / 2 : ℝ)) * τ) = τ := by
    rw [← mul_assoc, h12_inv, one_mul]
  have hdt : deriv (fun s ↦ ε ^ (1 / 2 : ℝ) * φ (ε ^ p * (ε ^ (-p) * ξ))
      (ε ^ (1 / 2 : ℝ) * s)) (ε ^ (-(1 / 2 : ℝ)) * τ) = ε * deriv (φ ξ) τ := by
    rw [hx_eq]
    have hd := (((hT_eq ▸ hτ).hasDerivAt.comp (ε ^ (-(1 / 2 : ℝ)) * τ)
      ((hasDerivAt_id' _).const_mul (ε ^ (1 / 2 : ℝ)))).const_mul (ε ^ (1 / 2 : ℝ))).deriv
    rw [Function.comp_def, hT_eq] at hd
    rw [hd, show ε ^ (1 / 2 : ℝ) * (deriv (φ ξ) τ * (ε ^ (1 / 2 : ℝ) * 1)) =
      (ε ^ (1 / 2 : ℝ)) ^ 2 * deriv (φ ξ) τ by ring, hs12]
  have hxx : deriv (deriv (fun y ↦ ε ^ (1 / 2 : ℝ) * φ (ε ^ p * y)
      (ε ^ (1 / 2 : ℝ) * (ε ^ (-(1 / 2 : ℝ)) * τ)))) (ε ^ (-p) * ξ) =
      ε ^ (1 / 2 + 2 * p) * deriv (deriv (fun ζ ↦ φ ζ τ)) ξ := by
    rw [hT_eq]
    obtain ⟨_, hd2⟩ := deriv2_affine_mul (F := fun ζ ↦ φ ζ τ) (a := ε ^ p)
      (c := ε ^ (1 / 2 : ℝ)) hx_eq h1 h2
    rw [hd2, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    congr 2; push_cast; ring
  rw [hdt, hxx, hx_eq, hT_eq, mul_pow, hs12]
  constructor <;> intro h <;> { field_simp [hε.ne'] at h ⊢; linarith }

/-- **Large-amplitude borderline PDE rescaling** (with corrected `x = ε^{1/4} ξ`,
`T = ε^{-1/2} τ`, `v = ε^{1/2} φ`): `∂_T v = ε ∂_{xx} v + v^2 ↔ ∂_τ φ = ∂_{ξξ} φ + φ^2`,
whereas `x = ε^{-1/4} ξ` yields `∂_τ φ = ε ∂_{ξξ} φ + φ^2` and fails at `ε = 1 / 16`. -/
theorem abLargeAmp_rescaled_pde_iff :
    (∀ (φ : ℝ → ℝ → ℝ) {ε ξ τ : ℝ}, 0 < ε →
      (∀ᶠ ζ in 𝓝 ξ, DifferentiableAt ℝ (fun z ↦ φ z τ) ζ) →
      DifferentiableAt ℝ (fun ζ ↦ deriv (fun z ↦ φ z τ) ζ) ξ →
      DifferentiableAt ℝ (φ ξ) τ →
      let v : ℝ → ℝ → ℝ := fun y s ↦
        ε ^ (1 / 2 : ℝ) * φ (ε ^ (-(1 / 4 : ℝ)) * y) (ε ^ (1 / 2 : ℝ) * s);
      let x : ℝ := ε ^ (1 / 4 : ℝ) * ξ; let T : ℝ := ε ^ (-(1 / 2 : ℝ)) * τ;
      deriv (v x) T = ε * deriv (deriv (fun y ↦ v y T)) x + (v x T) ^ 2 ↔
        deriv (φ ξ) τ = deriv (deriv (fun ζ ↦ φ ζ τ)) ξ + (φ ξ τ) ^ 2) ∧
    (∀ (φ : ℝ → ℝ → ℝ) {ε ξ τ : ℝ}, 0 < ε →
      (∀ᶠ ζ in 𝓝 ξ, DifferentiableAt ℝ (fun z ↦ φ z τ) ζ) →
      DifferentiableAt ℝ (fun ζ ↦ deriv (fun z ↦ φ z τ) ζ) ξ →
      DifferentiableAt ℝ (φ ξ) τ →
      let v_tex : ℝ → ℝ → ℝ := fun y s ↦
        ε ^ (1 / 2 : ℝ) * φ (ε ^ (1 / 4 : ℝ) * y) (ε ^ (1 / 2 : ℝ) * s);
      let x_tex : ℝ := ε ^ (-(1 / 4 : ℝ)) * ξ; let T : ℝ := ε ^ (-(1 / 2 : ℝ)) * τ;
      deriv (v_tex x_tex) T = ε * deriv (deriv (fun y ↦ v_tex y T)) x_tex + (v_tex x_tex T) ^ 2 ↔
        deriv (φ ξ) τ = ε * deriv (deriv (fun ζ ↦ φ ζ τ)) ξ + (φ ξ τ) ^ 2) ∧
    (let ε : ℝ := 1 / 16; let φ : ℝ → ℝ → ℝ := fun ζ s ↦ ε * s + ζ ^ 2 / 2;
      let v_tex : ℝ → ℝ → ℝ := fun y s ↦
        ε ^ (1 / 2 : ℝ) * φ (ε ^ (1 / 4 : ℝ) * y) (ε ^ (1 / 2 : ℝ) * s);
      deriv (v_tex 0) 0 = ε * deriv (deriv (fun y ↦ v_tex y 0)) 0 + (v_tex 0 0) ^ 2 ∧
      deriv (φ 0) 0 ≠ deriv (deriv (fun ζ ↦ φ ζ 0)) 0 + (φ 0 0) ^ 2) := by
  refine ⟨fun φ {ε ξ τ} hε h1 h2 hτ ↦ ?_, fun φ {ε ξ τ} hε h1 h2 hτ ↦ ?_, ?_⟩
  · have h := largeAmp_scale_pde_equiv (-(1 / 4 : ℝ)) φ hε h1 h2 hτ
    rw [show -(-(1 / 4 : ℝ)) = 1 / 4 by ring,
      show (1 / 2 + 2 * -(1 / 4 : ℝ) : ℝ) = 0 by ring, Real.rpow_zero, one_mul] at h
    exact h
  · have h := largeAmp_scale_pde_equiv (1 / 4 : ℝ) φ hε h1 h2 hτ
    rw [show (1 / 2 + 2 * (1 / 4 : ℝ) : ℝ) = 1 by ring, Real.rpow_one] at h
    exact h
  · dsimp only
    let ε : ℝ := 1 / 16; let φ : ℝ → ℝ → ℝ := fun ζ s ↦ ε * s + ζ ^ 2 / 2
    have hfn : deriv (fun z ↦ φ z 0) = id := funext fun ζ ↦ by
      dsimp [φ]; exact (((hasDerivAt_pow 2 ζ).div_const 2).const_add _).deriv.trans (by ring)
    have heq := largeAmp_scale_pde_equiv (1 / 4 : ℝ) φ (ε := ε) (by norm_num)
      (Eventually.of_forall fun ζ ↦ (by fun_prop : Differentiable ℝ (fun z ↦ φ z 0)) ζ)
      (by rw [hfn]; exact differentiableAt_id) ((by fun_prop : Differentiable ℝ (φ 0)) 0)
    have h14 : ε ^ (-(1 / 4 : ℝ)) * 0 = 0 := mul_zero _
    have h12 : ε ^ (-(1 / 2 : ℝ)) * 0 = 0 := mul_zero _
    dsimp only at heq
    rw [show (1 / 2 + 2 * (1 / 4 : ℝ) : ℝ) = 1 by ring, Real.rpow_one, h14, h12] at heq
    dsimp only [ε, φ] at heq
    have hφt : deriv (φ 0) 0 = ε :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul ε).add_const _).deriv.trans (by ring)
    have hφxx : deriv (deriv (fun ζ ↦ φ ζ 0)) 0 = 1 := by rw [hfn, deriv_id]
    refine ⟨heq.mpr ?_, by rw [hφt, hφxx]; dsimp [φ, ε]; norm_num⟩
    dsimp only [ε, φ] at hφt hφxx; rw [hφt, hφxx]; ring

/-- **Borderline initial datum (`eq:n7`) and similarity matching condition (I)**: when `V₀(0) = 0`,
`V₀(x) ~ -ν₀ x^2` (`ν₀ > 0`) as `x → 0`, and `V₁(x) → μ₁` continuously at `0`, the rescaled
outer expansion `ε^{-1/2} (v₀ + ε^{1/2} v₁)` at `x = ε^{1/4} ξ`, `T = 0` converges to
`μ₁ - ν₀ ξ^2` as `ε → 0⁺`; for `ν₀ = 1` and `τ > 0`, `τ ε^{-1/2} v₀(ε^{1/4} η / √τ, ε^{-1/2} τ)`
converges to `-η^2 / (1 + η^2)`. -/
theorem abLargeAmp_borderline_init_and_matching {V₀ V₁ : ℝ → ℝ} {μ₁ ν₀ : ℝ}
    (hV₀0 : V₀ 0 = 0) (hV₁_cont : ContinuousAt V₁ 0) (hV₁0 : V₁ 0 = μ₁)
    (hquad : Tendsto (fun x : ℝ ↦ V₀ x / x ^ 2) (𝓝[≠] 0) (𝓝 (-ν₀))) (hν₀ : 0 < ν₀) :
    (∀ ξ : ℝ, Tendsto (fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ)) *
        (abLargeAmpV0 V₀ (ε ^ (1 / 4 : ℝ) * ξ) 0 +
          ε ^ (1 / 2 : ℝ) * abLargeAmpV1 V₀ V₁ (ε ^ (1 / 4 : ℝ) * ξ) 0))
      (𝓝[>] 0) (𝓝 (μ₁ - ν₀ * ξ ^ 2))) ∧
    (ν₀ = 1 → ∀ η τ : ℝ, 0 < τ →
      Tendsto (fun ε : ℝ ↦ τ * (ε ^ (-(1 / 2 : ℝ)) *
          abLargeAmpV0 V₀ (ε ^ (1 / 4 : ℝ) * (η / Real.sqrt τ)) (ε ^ (-(1 / 2 : ℝ)) * τ)))
        (𝓝[>] 0) (𝓝 (-η ^ 2 / (1 + η ^ 2)))) := by
  have h14_0 : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt
    have ht : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] at ht
  have h_inv_half : ∀ {ε : ℝ}, 0 < ε → ε ^ (-(1 / 2 : ℝ)) * ε ^ (1 / 2 : ℝ) = 1 := fun {ε} hε ↦ by
    rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
  have h_sq_14 : ∀ {ε : ℝ}, 0 < ε → (ε ^ (1 / 4 : ℝ)) ^ 2 = ε ^ (1 / 2 : ℝ) := fun {ε} hε ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have hlim_V0 : ∀ c : ℝ,
      Tendsto (fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ)) * V₀ (ε ^ (1 / 4 : ℝ) * c))
        (𝓝[>] 0) (𝓝 (-ν₀ * c ^ 2)) := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp [hV₀0]
    · have htend_c : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ) * c) (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using h14_0.mul_const c,
          eventually_mem_nhdsWithin.mono fun ε hε ↦
            mul_ne_zero (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne' hc⟩
      have hq := (hquad.comp htend_c).const_mul (c ^ 2)
      rw [show c ^ 2 * -ν₀ = -ν₀ * c ^ 2 by ring] at hq
      refine hq.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
      have hε0 : 0 < ε := mem_Ioi.mp hε
      dsimp only [Function.comp_def]
      rw [mul_pow, h_sq_14 hε0]
      field_simp [(Real.rpow_pos_of_pos hε0 _).ne', hc]
      rw [mul_assoc, mul_comm (ε ^ (1 / 2 : ℝ)) (ε ^ (-(1 / 2 : ℝ))), h_inv_half hε0, mul_one]
  have hlim_V1 : ∀ c : ℝ,
      Tendsto (fun ε : ℝ ↦ V₁ (ε ^ (1 / 4 : ℝ) * c)) (𝓝[>] 0) (𝓝 μ₁) := fun c ↦ by
    rw [← hV₁0]
    exact hV₁_cont.tendsto.comp (by simpa using h14_0.mul_const c)
  refine ⟨fun ξ ↦ ?_, fun hν η τ hτ ↦ ?_⟩
  · have hsum := (hlim_V1 ξ).add (hlim_V0 ξ)
    rw [show μ₁ + -ν₀ * ξ ^ 2 = μ₁ - ν₀ * ξ ^ 2 by ring] at hsum
    refine hsum.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
    have hε0 : 0 < ε := mem_Ioi.mp hε
    simp only [abLargeAmpV0_def, abLargeAmpV1_def, zero_mul, sub_zero, div_one]
    rw [mul_add, ← mul_assoc, h_inv_half hε0, one_mul, add_comm]
    ring
  · subst hν
    set c : ℝ := η / Real.sqrt τ
    have hc2 : c ^ 2 = η ^ 2 / τ := by dsimp [c]; rw [div_pow, Real.sq_sqrt hτ.le]
    have hV0_c := hlim_V0 c
    rw [hc2, show -(1 : ℝ) * (η ^ 2 / τ) = -(η ^ 2 / τ) by ring] at hV0_c
    have hden_lim : Tendsto (fun ε : ℝ ↦ 1 - τ * (ε ^ (-(1 / 2 : ℝ)) * V₀ (ε ^ (1 / 4 : ℝ) * c)))
        (𝓝[>] 0) (𝓝 (1 + η ^ 2)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hV0_c.const_mul τ)
      simpa [mul_neg, sub_neg_eq_add, mul_div_cancel₀ _ hτ.ne'] using h1
    have hdiv := (hV0_c.const_mul τ).div hden_lim (by positivity)
    have hnum : τ * -(η ^ 2 / τ) = -η ^ 2 := by
      field_simp [hτ.ne']
    rw [hnum] at hdiv
    refine (hdiv.congr fun _ ↦ rfl).congr' (eventually_mem_nhdsWithin.mono fun ε _ ↦ ?_)
    simp only [abLargeAmpV0_def, Pi.div_apply]; ring

/-- **Erratum 4 (`App. F.4`, line 3296)**: printing `V₀(x) ~ ν₀ x^2` with `ν₀ > 0` makes `x = 0` a
local minimum rather than a global maximum of `V₀`, reverses the sign of `ξ^2` in `eq:n7`
(`μ₁ + ν₀` at `ξ = 1` instead of `μ₁ - ν₀`), and induces a finite-time denominator pole
`1 - ε^{-1/2} V₀(ε^{1/4}/√ν₀) = 0` at `T = 1`. -/
theorem erratum4_abLargeAmp_pos_quad_counterexample {ν₀ μ₁ : ℝ} (hν₀ : 0 < ν₀) :
    let V₀_tex : ℝ → ℝ := fun x ↦ ν₀ * x ^ 2; let V₁ : ℝ → ℝ := fun _ ↦ μ₁
    (∀ δ > 0, ∃ x : ℝ, |x| < δ ∧ V₀_tex 0 < V₀_tex x) ∧
    (∀ ε > 0, ε ^ (-(1 / 2 : ℝ)) * (abLargeAmpV0 V₀_tex (ε ^ (1 / 4 : ℝ) * 1) 0 +
        ε ^ (1 / 2 : ℝ) * abLargeAmpV1 V₀_tex V₁ (ε ^ (1 / 4 : ℝ) * 1) 0) = μ₁ + ν₀ ∧
      μ₁ + ν₀ ≠ μ₁ - ν₀) ∧
    (∀ ε > 0, 1 - (1 : ℝ) * V₀_tex (ε ^ (1 / 4 : ℝ) / Real.sqrt ν₀) * ε ^ (-(1 / 2 : ℝ)) = 0) := by
  dsimp only
  refine ⟨fun δ hδ ↦ ⟨δ / 2, by rw [abs_of_pos (by linarith)]; linarith, by
      have hsq : 0 < (δ / 2) ^ 2 := by positivity
      simpa using mul_pos hν₀ hsq⟩,
    fun ε hε ↦ ⟨?_, by linarith⟩, fun ε hε ↦ ?_⟩
  · have hinv : ε ^ (-(1 / 2 : ℝ)) * ε ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
    have hsq : (ε ^ (1 / 4 : ℝ)) ^ 2 = ε ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
    simp only [abLargeAmpV0_def, abLargeAmpV1_def, zero_mul, sub_zero, div_one, mul_one, hsq]
    rw [mul_add, ← mul_assoc, mul_right_comm (ε ^ (-(1 / 2 : ℝ))) ν₀ (ε ^ (1 / 2 : ℝ)), hinv,
      one_mul, ← mul_assoc, hinv, one_mul]; ring
  · have hsq : (ε ^ (1 / 4 : ℝ)) ^ 2 = ε ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
    have hinv : ε ^ (1 / 2 : ℝ) * ε ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    rw [one_mul, div_pow, Real.sq_sqrt hν₀.le, hsq, mul_div_cancel₀ _ hν₀.ne', hinv, sub_self]

/-- **Normalization of `ν₀ > 0` to `1` (`App. F.4`, line 3310)**: under `φ₀(ξ, τ) = ν₀^{1/2} *`
`ψ(ν₀^{1/4} ξ, ν₀^{1/2} τ)` and `μ̃ = ν₀^{-1/2} μ₁`, the initial condition `φ₀(ξ, 0) = μ₁ - ν₀ ξ^2`
reduces to `ψ(ζ, 0) = μ̃ - ζ^2` and `∂_τ φ₀ = ∂_{ξξ} φ₀ + φ₀^2 ↔ ∂_τ ψ = ∂_{ζζ} ψ + ψ^2`. -/
theorem abLargeAmp_nu0_rescale_iff {ν₀ μ₁ : ℝ} (hν₀ : 0 < ν₀) (ψ : ℝ → ℝ → ℝ) :
    let φ₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ ν₀ ^ (1 / 2 : ℝ) * ψ (ν₀ ^ (1 / 4 : ℝ) * ξ)
      (ν₀ ^ (1 / 2 : ℝ) * τ)
    let μ_tilde : ℝ := ν₀ ^ (-(1 / 2 : ℝ)) * μ₁
    ((∀ ξ : ℝ, φ₀ ξ 0 = μ₁ - ν₀ * ξ ^ 2) ↔ (∀ ζ : ℝ, ψ ζ 0 = μ_tilde - ζ ^ 2)) ∧
    (∀ ξ τ : ℝ, (∀ᶠ ζ in 𝓝 (ν₀ ^ (1 / 4 : ℝ) * ξ), DifferentiableAt ℝ (fun z ↦
        ψ z (ν₀ ^ (1 / 2 : ℝ) * τ)) ζ) →
      DifferentiableAt ℝ (fun ζ ↦ deriv (fun z ↦ ψ z (ν₀ ^ (1 / 2 : ℝ) * τ)) ζ)
        (ν₀ ^ (1 / 4 : ℝ) * ξ) →
      DifferentiableAt ℝ (ψ (ν₀ ^ (1 / 4 : ℝ) * ξ)) (ν₀ ^ (1 / 2 : ℝ) * τ) →
      (deriv (φ₀ ξ) τ = deriv (deriv (fun y ↦ φ₀ y τ)) ξ + (φ₀ ξ τ) ^ 2 ↔
        deriv (ψ (ν₀ ^ (1 / 4 : ℝ) * ξ)) (ν₀ ^ (1 / 2 : ℝ) * τ) =
          deriv (deriv (fun ζ ↦ ψ ζ (ν₀ ^ (1 / 2 : ℝ) * τ))) (ν₀ ^ (1 / 4 : ℝ) * ξ) +
            (ψ (ν₀ ^ (1 / 4 : ℝ) * ξ) (ν₀ ^ (1 / 2 : ℝ) * τ)) ^ 2)) := by
  have h14 : 0 < ν₀ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hν₀ _
  have h12 : 0 < ν₀ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hν₀ _
  have hsq14 : (ν₀ ^ (1 / 4 : ℝ)) ^ 2 = ν₀ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν₀.le]; norm_num
  have hsq12 : (ν₀ ^ (1 / 2 : ℝ)) ^ 2 = ν₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν₀.le]; norm_num
  have hinv : ν₀ ^ (-(1 / 2 : ℝ)) * ν₀ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hν₀, neg_add_cancel, Real.rpow_zero]
  have hinv' : ν₀ ^ (1 / 2 : ℝ) * ν₀ ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hν₀, add_neg_cancel, Real.rpow_zero]
  refine ⟨?_, fun ξ τ h1 h2 hτ ↦ ?_⟩
  · constructor <;> intro h
    · intro ζ
      have hξ := h (ν₀ ^ (-(1 / 4 : ℝ)) * ζ)
      have hmul : ν₀ ^ (1 / 4 : ℝ) * (ν₀ ^ (-(1 / 4 : ℝ)) * ζ) = ζ := by
        rw [← mul_assoc, ← Real.rpow_add hν₀, add_neg_cancel, Real.rpow_zero, one_mul]
      have hsq' : ν₀ * (ν₀ ^ (-(1 / 4 : ℝ)) * ζ) ^ 2 = ν₀ ^ (1 / 2 : ℝ) * ζ ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hν₀.le, ← mul_assoc]
        conv_lhs =>
          lhs; lhs
          rw [← Real.rpow_one ν₀]
        rw [← Real.rpow_add hν₀]; norm_num
      dsimp only at hξ; rw [mul_zero, hmul, hsq'] at hξ
      have hmul2 := congrArg (fun r ↦ ν₀ ^ (-(1 / 2 : ℝ)) * r) hξ
      have hlhs : ν₀ ^ (-(1 / 2 : ℝ)) * (ν₀ ^ (1 / 2 : ℝ) * ψ ζ 0) = ψ ζ 0 := by
        rw [← mul_assoc, hinv, one_mul]
      have hrhs : ν₀ ^ (-(1 / 2 : ℝ)) * (μ₁ - ν₀ ^ (1 / 2 : ℝ) * ζ ^ 2) =
          ν₀ ^ (-(1 / 2 : ℝ)) * μ₁ - ζ ^ 2 := by
        rw [mul_sub, ← mul_assoc, hinv, one_mul]
      rw [hlhs, hrhs] at hmul2
      exact hmul2
    · intro ξ; change ν₀ ^ (1 / 2 : ℝ) * ψ (ν₀ ^ (1 / 4 : ℝ) * ξ) (ν₀ ^ (1 / 2 : ℝ) * 0) = _
      rw [mul_zero, h (ν₀ ^ (1 / 4 : ℝ) * ξ), mul_sub, ← mul_assoc, hinv', one_mul, mul_pow,
        hsq14, ← mul_assoc, ← sq, hsq12]
  · set ζ : ℝ := ν₀ ^ (1 / 4 : ℝ) * ξ; set s : ℝ := ν₀ ^ (1 / 2 : ℝ) * τ
    have hdt : deriv (fun r ↦ ν₀ ^ (1 / 2 : ℝ) * ψ ζ (ν₀ ^ (1 / 2 : ℝ) * r)) τ =
        ν₀ * deriv (ψ ζ) s := by
      have hc0 : HasDerivAt (fun r : ℝ ↦ ν₀ ^ (1 / 2 : ℝ) * r) (ν₀ ^ (1 / 2 : ℝ)) τ := by
        simpa using (hasDerivAt_id' τ).const_mul (ν₀ ^ (1 / 2 : ℝ))
      have hd : HasDerivAt (fun r ↦ ν₀ ^ (1 / 2 : ℝ) * ψ ζ (ν₀ ^ (1 / 2 : ℝ) * r))
          (ν₀ ^ (1 / 2 : ℝ) * (deriv (ψ ζ) s * ν₀ ^ (1 / 2 : ℝ))) τ :=
        (hτ.hasDerivAt.comp τ hc0).const_mul (ν₀ ^ (1 / 2 : ℝ))
      rw [hd.deriv]
      calc ν₀ ^ (1 / 2 : ℝ) * (deriv (ψ ζ) s * ν₀ ^ (1 / 2 : ℝ))
          = (ν₀ ^ (1 / 2 : ℝ)) ^ 2 * deriv (ψ ζ) s := by ring
        _ = ν₀ * deriv (ψ ζ) s := by rw [hsq12]
    obtain ⟨_, hxx⟩ := deriv2_affine_mul (F := fun z ↦ ψ z s) (a := ν₀ ^ (1 / 4 : ℝ))
      (c := ν₀ ^ (1 / 2 : ℝ)) rfl h1 h2
    dsimp only; rw [hdt, hxx, hsq14, ← pow_two, hsq12, mul_pow, hsq12]
    constructor <;> intro h <;> { field_simp [hν₀.ne'] at h ⊢; linarith }

/-- **Forward self-similar reduction**: for `τ > 0` and `φ₀(ξ, τ) = f(ξ / √τ) / τ`,
`∂_τ φ₀ = ∂_{ξξ} φ₀ + φ₀^2` holds iff `-f(η) - (1/2) η f'(η) = f''(η) + f(η)^2`
with `η = ξ / √τ`. -/
theorem abLargeAmp_similarity_iff {f : ℝ → ℝ} {ξ τ : ℝ} (hτ : 0 < τ)
    (hf1 : ∀ᶠ ζ in 𝓝 (ξ / Real.sqrt τ), DifferentiableAt ℝ f ζ)
    (hf2 : DifferentiableAt ℝ (deriv f) (ξ / Real.sqrt τ)) :
    let φ₀ : ℝ → ℝ → ℝ := fun y s ↦ f (y / Real.sqrt s) / s; let η : ℝ := ξ / Real.sqrt τ;
    deriv (φ₀ ξ) τ = deriv (deriv (fun y ↦ φ₀ y τ)) ξ + (φ₀ ξ τ) ^ 2 ↔
      -f η - (1 / 2 : ℝ) * η * deriv f η = deriv (deriv f) η + (f η) ^ 2 := by
  set η : ℝ := ξ / Real.sqrt τ
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hg : HasDerivAt (fun s : ℝ ↦ ξ / Real.sqrt s) (-(η / (2 * τ))) τ := by
    refine ((hasDerivAt_const τ ξ).fun_div (Real.hasDerivAt_sqrt hτ.ne')
      (Real.sqrt_pos.mpr hτ).ne').congr_deriv ?_
    rw [show (0 * Real.sqrt τ - ξ * (1 / (2 * Real.sqrt τ))) / Real.sqrt τ ^ 2 =
      -(ξ / Real.sqrt τ / (2 * Real.sqrt τ ^ 2)) by ring, hsq]
  have hf_comp : HasDerivAt (fun s ↦ f (ξ / Real.sqrt s)) (deriv f η * -(η / (2 * τ))) τ :=
    hf1.self_of_nhds.hasDerivAt.comp τ hg
  have hdt : deriv (fun s ↦ f (ξ / Real.sqrt s) / s) τ =
      (-f η - (1 / 2 : ℝ) * η * deriv f η) / τ ^ 2 := by
    refine ((hf_comp.fun_div (hasDerivAt_id' τ) hτ.ne').deriv).trans ?_
    field_simp [hτ.ne']; ring
  obtain ⟨_, hd2⟩ := deriv2_affine_mul (F := f) (a := (Real.sqrt τ)⁻¹) (c := τ⁻¹)
    (y := ξ) (y' := η) (by dsimp [η]; ring) hf1 hf2
  have hxx : deriv (deriv (fun y ↦ f (y / Real.sqrt τ) / τ)) ξ = deriv (deriv f) η / τ ^ 2 := by
    rw [show (fun y ↦ f (y / Real.sqrt τ) / τ) = fun y ↦ τ⁻¹ * f ((Real.sqrt τ)⁻¹ * y) from
        funext fun y ↦ by simp only [div_eq_inv_mul], hd2, inv_pow, hsq]
    field_simp [hτ.ne']
  dsimp only
  rw [hdt, hxx, show deriv (deriv f) η / τ ^ 2 + (f η / τ) ^ 2 =
      (deriv (deriv f) η + (f η) ^ 2) / τ ^ 2 by ring, div_left_inj₀ (pow_ne_zero 2 hτ.ne')]

/-! ### 3. Whole-Line Large-Amplitude Threshold Conjecture -/

/-- A classical whole-line solution `φ(ξ, τ)` to `∂_τ φ = ∂_{ξξ} φ + φ ^ 2` on `ℝ × [0, T)`. -/
def IsWholeLineNLHSol (φ : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ ContinuousOn (fun p : ℝ × ℝ ↦ φ p.2 p.1) (Ico 0 T ×ˢ univ) ∧
    (∀ τ ∈ Ico 0 T, ContDiff ℝ 2 (fun ξ ↦ φ ξ τ)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun ξ ↦ φ ξ p.1)) p.2) (Ico 0 T ×ˢ univ) ∧
    ∀ τ ∈ Ioo 0 T, ∀ ξ : ℝ, DifferentiableAt ℝ (φ ξ) τ ∧
      deriv (φ ξ) τ = deriv (deriv (fun ζ ↦ φ ζ τ)) ξ + (φ ξ τ) ^ 2
/-- Definitional unfolding of `IsWholeLineNLHSol`. -/
theorem isWholeLineNLHSol_def (φ : ℝ → ℝ → ℝ) (T : ℝ) : IsWholeLineNLHSol φ T ↔
    0 < T ∧ ContinuousOn (fun p : ℝ × ℝ ↦ φ p.2 p.1) (Ico 0 T ×ˢ univ) ∧
      (∀ τ ∈ Ico 0 T, ContDiff ℝ 2 (fun ξ ↦ φ ξ τ)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun ξ ↦ φ ξ p.1)) p.2) (Ico 0 T ×ˢ univ) ∧
      ∀ τ ∈ Ioo 0 T, ∀ ξ : ℝ, DifferentiableAt ℝ (φ ξ) τ ∧
        deriv (φ ξ) τ = deriv (deriv (fun ζ ↦ φ ζ τ)) ξ + (φ ξ τ) ^ 2 :=
  Iff.rfl
/-- Asymptotic condition (I) of the whole-line large-amplitude threshold problem on `[0, T)`:
`φ₀(ξ, τ) → -1 / τ` as `|ξ| → ∞` for `τ ∈ (0, T)`, and
`τ * φ₀(η / √τ, τ) → -η^2 / (1 + η^2)` as `τ → 0⁺` for every similarity parameter `η`. -/
def LargeAmpAsymptI (φ₀ : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ τ ∈ Ioo 0 T, Tendsto (fun ξ ↦ φ₀ ξ τ) atTop (𝓝 (-1 / τ)) ∧
    Tendsto (fun ξ ↦ φ₀ ξ τ) atBot (𝓝 (-1 / τ))) ∧
  ∀ η : ℝ, Tendsto (fun τ ↦ τ * φ₀ (η / Real.sqrt τ) τ) (𝓝[>] 0) (𝓝 (-η ^ 2 / (1 + η ^ 2)))
/-- Definitional unfolding of `LargeAmpAsymptI`. -/
theorem largeAmpAsymptI_def (φ₀ : ℝ → ℝ → ℝ) (T : ℝ) : LargeAmpAsymptI φ₀ T ↔
    (∀ τ ∈ Ioo 0 T, Tendsto (fun ξ ↦ φ₀ ξ τ) atTop (𝓝 (-1 / τ)) ∧
      Tendsto (fun ξ ↦ φ₀ ξ τ) atBot (𝓝 (-1 / τ))) ∧
    ∀ η : ℝ, Tendsto (fun τ ↦ τ * φ₀ (η / Real.sqrt τ) τ) (𝓝[>] 0)
      (𝓝 (-η ^ 2 / (1 + η ^ 2))) :=
  Iff.rfl
/-- **Open large-amplitude threshold conjecture**: for `∂_τ φ₀ = ∂_{ξξ} φ₀ + φ₀^2` on
`ℝ × [0, ∞)` with `φ₀(ξ, 0) = μ₁ - ξ^2`, there exists a unique threshold `μ_* < 0` separating
global heat-death decay `τ * φ₀(ξ, τ) → -1` (`μ₁ < μ_*`), finite-time blow-up (`μ₁ > μ_*`), and
a global borderline solution (`μ₁ = μ_*`) satisfying `τ * φ₀(η √τ, τ) → f η` for a nontrivial
`C^2` self-similar profile `f` with `-f - (1/2) η f' = f'' + f^2`, `f'(0) = 0`, `f(±∞) = -1`. -/
def LargeAmpThresholdConjecture : Prop :=
  ∃! μ_star : ℝ, μ_star < 0 ∧
    (∀ μ₁ : ℝ, μ₁ ≤ μ_star → ∃ φ₀ : ℝ → ℝ → ℝ,
      (∀ T > 0, IsWholeLineNLHSol φ₀ T ∧ LargeAmpAsymptI φ₀ T) ∧
      (∀ ξ : ℝ, φ₀ ξ 0 = μ₁ - ξ ^ 2) ∧
      (μ₁ < μ_star → ∀ ξ : ℝ, Tendsto (fun τ ↦ τ * φ₀ ξ τ) atTop (𝓝 (-1))) ∧
      (μ₁ = μ_star → ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
        (∀ η : ℝ, -f η - (1 / 2 : ℝ) * η * deriv f η = deriv (deriv f) η + (f η) ^ 2) ∧
        deriv f 0 = 0 ∧ Tendsto f atTop (𝓝 (-1)) ∧ Tendsto f atBot (𝓝 (-1)) ∧
        (∃ η : ℝ, f η ≠ -1) ∧
        ∀ η : ℝ, Tendsto (fun τ ↦ τ * φ₀ (η * Real.sqrt τ) τ) atTop (𝓝 (f η)))) ∧
    (∀ μ₁ : ℝ, μ_star < μ₁ →
      (∃ T_star > 0, ∃ φ₀ : ℝ → ℝ → ℝ, IsWholeLineNLHSol φ₀ T_star ∧
        LargeAmpAsymptI φ₀ T_star ∧ (∀ ξ : ℝ, φ₀ ξ 0 = μ₁ - ξ ^ 2)) ∧
      ¬ ∃ ψ : ℝ → ℝ → ℝ, (∀ T > 0, IsWholeLineNLHSol ψ T) ∧ ∀ ξ : ℝ, ψ ξ 0 = μ₁ - ξ ^ 2)
/-- Definitional unfolding of `LargeAmpThresholdConjecture`. -/
theorem largeAmpThresholdConjecture_def : LargeAmpThresholdConjecture ↔
    ∃! μ_star : ℝ, μ_star < 0 ∧
      (∀ μ₁ : ℝ, μ₁ ≤ μ_star → ∃ φ₀ : ℝ → ℝ → ℝ,
        (∀ T > 0, IsWholeLineNLHSol φ₀ T ∧ LargeAmpAsymptI φ₀ T) ∧
        (∀ ξ : ℝ, φ₀ ξ 0 = μ₁ - ξ ^ 2) ∧
        (μ₁ < μ_star → ∀ ξ : ℝ, Tendsto (fun τ ↦ τ * φ₀ ξ τ) atTop (𝓝 (-1))) ∧
        (μ₁ = μ_star → ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
          (∀ η : ℝ, -f η - (1 / 2 : ℝ) * η * deriv f η = deriv (deriv f) η + (f η) ^ 2) ∧
          deriv f 0 = 0 ∧ Tendsto f atTop (𝓝 (-1)) ∧ Tendsto f atBot (𝓝 (-1)) ∧
          (∃ η : ℝ, f η ≠ -1) ∧
          ∀ η : ℝ, Tendsto (fun τ ↦ τ * φ₀ (η * Real.sqrt τ) τ) atTop (𝓝 (f η)))) ∧
      (∀ μ₁ : ℝ, μ_star < μ₁ →
        (∃ T_star > 0, ∃ φ₀ : ℝ → ℝ → ℝ, IsWholeLineNLHSol φ₀ T_star ∧
          LargeAmpAsymptI φ₀ T_star ∧ (∀ ξ : ℝ, φ₀ ξ 0 = μ₁ - ξ ^ 2)) ∧
        ¬ ∃ ψ : ℝ → ℝ → ℝ, (∀ T > 0, IsWholeLineNLHSol ψ T) ∧ ∀ ξ : ℝ, ψ ξ 0 = μ₁ - ξ ^ 2) :=
  Iff.rfl

/-! ### 4. Small-Oscillation, Order-One-Mean Regime and Exponential Shift -/

/-- Leading-order outer profile `u₀(t) = β / (1 - β * t)` in the `|α| ≪ 1, β = O(1)` regime. -/
def regime5U0 (β t : ℝ) : ℝ := β / (1 - β * t)
/-- Definitional unfolding of `regime5U0`. -/
theorem regime5U0_def (β t : ℝ) : regime5U0 β t = β / (1 - β * t) := rfl
/-- First-order outer profile `u₁(x, t) = exp(-t) * cos x / (1 - β * t)^2`. -/
def regime5U1 (β x t : ℝ) : ℝ := Real.exp (-t) * Real.cos x / (1 - β * t) ^ 2
/-- Definitional unfolding of `regime5U1`. -/
theorem regime5U1_def (β x t : ℝ) :
    regime5U1 β x t = Real.exp (-t) * Real.cos x / (1 - β * t) ^ 2 := rfl
/-- Repaired inner profile `v₀(x, T) = 1 / (-T - exp(-1 / β) / β^2 * cos x)`. -/
def regime5V0 (β x T : ℝ) : ℝ := 1 / (-T - Real.exp (-1 / β) / β ^ 2 * Real.cos x)
/-- Definitional unfolding of `regime5V0`. -/
theorem regime5V0_def (β x T : ℝ) :
    regime5V0 β x T = 1 / (-T - Real.exp (-1 / β) / β ^ 2 * Real.cos x) := rfl
/-- Inner-region formula `1 / (-T - exp(-β) / β^2 * cos x)` with `exp(-β)` replacing `exp(-1/β)`. -/
def regime5V0Tex (β x T : ℝ) : ℝ := 1 / (-T - Real.exp (-β) / β ^ 2 * Real.cos x)
/-- Definitional unfolding of `regime5V0Tex`. -/
theorem regime5V0Tex_def (β x T : ℝ) :
    regime5V0Tex β x T = 1 / (-T - Real.exp (-β) / β ^ 2 * Real.cos x) := rfl
/-- Outer equations for `|α| ≪ 1, β = O(1)`: for `β > 0` and `t < 1 / β`, `u₀(0) = β`,
`u₁(x, 0) = cos x`, `u₀' = u₀^2`, and `∂_t u₁ = ∂_{xx} u₁ + 2 u₀ u₁`. -/
theorem regime5_u0_u1_pde {β x t : ℝ} (hβ : 0 < β) (ht : t < 1 / β) :
    regime5U0 β 0 = β ∧ regime5U1 β x 0 = Real.cos x ∧
      deriv (regime5U0 β) t = (regime5U0 β t) ^ 2 ∧
      deriv (regime5U1 β x) t =
        deriv (deriv (fun y ↦ regime5U1 β y t)) x + 2 * regime5U0 β t * regime5U1 β x t := by
  have hden : 1 - β * t ≠ 0 := by
    have hlt : β * t < 1 := by
      simpa [mul_one_div, mul_inv_cancel₀ hβ.ne'] using mul_lt_mul_of_pos_left ht hβ
    linarith
  have hlin : HasDerivAt (fun s ↦ 1 - β * s) (-β) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul β)
  have hu0 : deriv (regime5U0 β) t = (regime5U0 β t) ^ 2 := by
    rw [show deriv (regime5U0 β) t = deriv (fun s ↦ β / (1 - β * s)) t from rfl,
      ((hasDerivAt_const t β).fun_div hlin hden).deriv, regime5U0_def]
    field_simp [hden]; ring
  have hu1_t : deriv (regime5U1 β x) t = (-Real.exp (-t) * Real.cos x * (1 - β * t) ^ 2 -
      Real.exp (-t) * Real.cos x * (2 * (1 - β * t) * (-β))) / (1 - β * t) ^ 4 := by
    have hnum : HasDerivAt (fun s ↦ Real.exp (-s) * Real.cos x) (-Real.exp (-t) * Real.cos x) t :=
      (((hasDerivAt_exp_mul (-1) t).mul_const (Real.cos x)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp)).congr_deriv (by simp)
    have hpow : HasDerivAt (fun s ↦ (1 - β * s) ^ 2) (2 * (1 - β * t) * (-β)) t := by
      simpa using hlin.fun_pow 2
    rw [show deriv (regime5U1 β x) t = deriv (fun s ↦ Real.exp (-s) * Real.cos x /
      (1 - β * s) ^ 2) t from rfl, (hnum.fun_div hpow (pow_ne_zero 2 hden)).deriv]; ring
  have hu1_xx : deriv (deriv (fun y ↦ regime5U1 β y t)) x = -regime5U1 β x t := by
    rw [show (fun y ↦ regime5U1 β y t) = fun y ↦ 0 + (Real.exp (-t) / (1 - β * t) ^ 2) *
        Real.cos (1 * y) + 0 * Real.cos (1 * y) from
        funext fun y ↦ by rw [regime5U1_def]; simp; ring,
      deriv2_cos_add, regime5U1_def]; simp; ring
  refine ⟨by simp [regime5U0_def], by simp [regime5U1_def], hu0, ?_⟩
  rw [hu1_t, hu1_xx, regime5U0_def, regime5U1_def]; field_simp [hden]; ring

private lemma hasDerivAt_inv_neg_sub (c T : ℝ) (hden : -T - c ≠ 0) :
    HasDerivAt (fun S ↦ 1 / (-S - c)) (1 / (-T - c) ^ 2) T := by
  have hlin : HasDerivAt (fun S ↦ -S - c) (-1) T := by
    simpa using (hasDerivAt_id' T).neg.sub_const c
  exact ((hasDerivAt_const T (1 : ℝ)).fun_div hlin hden).congr_deriv (by ring)
private lemma tendsto_inv_neg_sub_atTop (c : ℝ) :
    Tendsto (fun T : ℝ ↦ 1 / (-T - c)) (𝓝[<] (-c)) atTop := by
  have hcont : Continuous fun T : ℝ ↦ -T - c := by fun_prop
  have h0 : Tendsto (fun T : ℝ ↦ -T - c) (𝓝[<] (-c)) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := -c)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (-c)))
  have hden : Tendsto (fun T : ℝ ↦ -T - c) (𝓝[<] (-c)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0,
      eventually_mem_nhdsWithin.mono fun T hT ↦ by change 0 < -T - c; linarith [mem_Iio.mp hT]⟩
  exact (tendsto_inv_nhdsGT_zero.comp hden).congr fun T ↦ by simp [one_div]
private lemma tendsto_sq_mul_inv_neg_sub_atBot (c : ℝ) :
    Tendsto (fun T : ℝ ↦ T ^ 2 * (1 / (-T - c) - (-1 / T))) atBot (𝓝 c) := by
  have hden : Tendsto (fun T : ℝ ↦ 1 + c / T) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atBot tendsto_id)
  have h1 : Tendsto (fun T : ℝ ↦ c / (1 + c / T)) atBot (𝓝 c) :=
    (by simpa using (tendsto_const_nhds (x := c)).div hden one_ne_zero :
      Tendsto ((fun _ ↦ c) / fun T ↦ 1 + c / T) atBot (𝓝 c)).congr fun _ ↦ rfl
  refine h1.congr' ((eventually_lt_atBot (min (-1) (-2 * |c| - 1))).mono fun T hT ↦ ?_)
  have hT_neg : T < 0 := hT.trans_le ((min_le_left _ _).trans (by norm_num))
  have h2c : 2 * |c| < -T := by linarith [hT, min_le_right (-1 : ℝ) (-2 * |c| - 1)]
  have hden1 : -T - c ≠ 0 := by linarith [neg_le_abs c, le_abs_self c]
  have hdiv_bd : |c / T| ≤ 1 / 2 := by
    rw [abs_div, abs_of_neg hT_neg, div_le_iff₀ (neg_pos.mpr hT_neg)]; linarith
  have hden2 : 1 + c / T ≠ 0 := by linarith [(abs_le.mp hdiv_bd).1]
  have hden3 : T + c ≠ 0 := fun h ↦ hden1 (by linarith)
  have hrew : 1 + c / T = (T + c) / T := by field_simp [hT_neg.ne]
  dsimp only; rw [hrew]; field_simp [hT_neg.ne, hden1, hden3]; ring

/-- **Repaired inner solution (`regime5V0`)**: solves `∂_T v₀ = v₀^2`, blows up at `x = 0` at
`T = -exp(-1 / β) / β^2`, and matches both the `ε → 0⁺` limit of
`ε * (u₀(1/β + ε T) + ε * u₁(x, 1/β + ε T))` and its `T → -∞` asymptotics. -/
theorem regime5_v0_corr (β x : ℝ) :
    (∀ T : ℝ, -T - Real.exp (-1 / β) / β ^ 2 * Real.cos x ≠ 0 →
      deriv (regime5V0 β x) T = (regime5V0 β x T) ^ 2) ∧
    (0 < β → (-(-Real.exp (-1 / β) / β ^ 2) - Real.exp (-1 / β) / β ^ 2 * Real.cos 0 = 0) ∧
      Tendsto (regime5V0 β 0) (𝓝[<] (-Real.exp (-1 / β) / β ^ 2)) atTop) ∧
    (∀ {T : ℝ}, 0 < β → T < 0 →
      Tendsto (fun ε : ℝ ↦ ε * (regime5U0 β (1 / β + ε * T) + ε * regime5U1 β x (1 / β + ε * T)))
        (𝓝[>] 0) (𝓝 (-1 / T + Real.exp (-1 / β) * Real.cos x / (β ^ 2 * T ^ 2)))) ∧
    Tendsto (fun T : ℝ ↦ T ^ 2 * (regime5V0 β x T - (-1 / T))) atBot
      (𝓝 (Real.exp (-1 / β) * Real.cos x / β ^ 2)) := by
  refine ⟨fun T hden ↦ ?_, fun _ ↦ ⟨by rw [Real.cos_zero, mul_one]; ring, ?_⟩,
    fun {T} hβ hT ↦ ?_, ?_⟩
  · rw [show deriv (regime5V0 β x) T = deriv (fun S ↦ 1 / (-S - Real.exp (-1 / β) /
      β ^ 2 * Real.cos x)) T from rfl,
      (hasDerivAt_inv_neg_sub (Real.exp (-1 / β) / β ^ 2 * Real.cos x) T hden).deriv,
      regime5V0_def]
    field_simp [hden]
  · rw [show (-Real.exp (-1 / β) / β ^ 2 : ℝ) = -(Real.exp (-1 / β) / β ^ 2) by ring]
    exact (tendsto_inv_neg_sub_atTop (Real.exp (-1 / β) / β ^ 2)).congr fun T ↦ by
      rw [regime5V0_def, Real.cos_zero, mul_one]
  · have hlim : Tendsto (fun ε : ℝ ↦ -1 / T + Real.exp (-1 / β - ε * T) * Real.cos x /
        (β ^ 2 * T ^ 2)) (𝓝[>] 0) (𝓝 (-1 / T + Real.exp (-1 / β) * Real.cos x /
        (β ^ 2 * T ^ 2))) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ -1 / T + Real.exp (-1 / β - ε * T) *
        Real.cos x / (β ^ 2 * T ^ 2)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
    have hε_pos : 0 < ε := mem_Ioi.mp hε
    have hsub : 1 - β * (1 / β + ε * T) = -(β * ε * T) := by field_simp [hβ.ne']; ring
    simp only [regime5U0_def, regime5U1_def]
    rw [hsub, neg_add']; field_simp [hβ.ne', hε_pos.ne', hT.ne]
  · rw [show Real.exp (-1 / β) * Real.cos x / β ^ 2 =
      Real.exp (-1 / β) / β ^ 2 * Real.cos x by ring]
    exact (tendsto_sq_mul_inv_neg_sub_atBot (Real.exp (-1 / β) / β ^ 2 * Real.cos x)).congr
      fun T ↦ by rw [regime5V0_def]

/-- **Erratum 5 (`App. F.5`, line 3347)**: counterexample to the `exp(-β)` inner-profile formula
(`regime5V0Tex`): at `β = 2, x = 0`, blow-up occurs at `T = -exp(-2) / 4 ≠ -exp(-1/2) / 4`, and
`T^2 * (regime5V0Tex 2 0 T - (-1/T)) → exp(-2) / 4 ≠ exp(-1/2) / 4` as `T → -∞`. -/
theorem erratum5_v0_tex_counterexample :
    Tendsto (regime5V0Tex 2 0) (𝓝[<] (-Real.exp (-2) / 4)) atTop ∧
      (-Real.exp (-2) / 4 ≠ -Real.exp (-(1 / 2 : ℝ)) / 4) ∧
      Tendsto (fun T : ℝ ↦ T ^ 2 * (regime5V0Tex 2 0 T - (-1 / T))) atBot
        (𝓝 (Real.exp (-2) / 4)) ∧
      (Real.exp (-2) / 4 ≠ Real.exp (-(1 / 2 : ℝ)) / 4) := by
  have hlt : Real.exp (-2) < Real.exp (-(1 / 2 : ℝ)) := Real.exp_lt_exp.mpr (by norm_num)
  refine ⟨?_, by linarith, ?_, by linarith⟩
  · rw [show (-Real.exp (-2) / 4 : ℝ) = -(Real.exp (-2) / 2 ^ 2) by ring]
    exact (tendsto_inv_neg_sub_atTop (Real.exp (-2) / 2 ^ 2)).congr fun T ↦ by
      rw [regime5V0Tex_def, Real.cos_zero, mul_one]
  · rw [show (Real.exp (-2) / 4 : ℝ) = Real.exp (-2) / 2 ^ 2 by ring]
    exact (tendsto_sq_mul_inv_neg_sub_atBot (Real.exp (-2) / 2 ^ 2)).congr fun T ↦ by
      rw [regime5V0Tex_def, Real.cos_zero, mul_one]

/-! ### 5. Complex-Plane Singularity Locations in Heat-Death Regimes -/

/-- Imaginary-axis amplitude balances in heat-death regimes: along `z = I * (t + y)`,
`A * exp(-t) * cosh(t + y) → (A / 2) * exp y`, and along `z = I * (t + 2 log t + y)`,
`-1 / t + (A / t^2) * exp(-t) * cosh(t + 2 log t + y) → (A / 2) * exp y`. -/
theorem heatDeath_singularity_balance (A y : ℝ) :
    Tendsto (fun t : ℝ ↦ A * Real.exp (-t) * Real.cosh (t + y)) atTop (𝓝 ((A / 2) * Real.exp y)) ∧
      Tendsto (fun t : ℝ ↦ -1 / t + (A / t ^ 2) * Real.exp (-t) *
          Real.cosh (t + 2 * Real.log t + y))
        atTop (𝓝 ((A / 2) * Real.exp y)) := by
  have hexp_neg2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t - y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop (-y)
      (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id))
  have hbase : Tendsto (fun t : ℝ ↦ A * Real.exp (-t) * Real.cosh (t + y)) atTop
      (𝓝 ((A / 2) * Real.exp y)) := by
    have hlim : Tendsto (fun t : ℝ ↦ (A / 2) * (Real.exp y + Real.exp (-2 * t - y))) atTop
        (𝓝 ((A / 2) * Real.exp y)) := by
      simpa using ((tendsto_const_nhds (x := Real.exp y)).add hexp_neg2).const_mul (A / 2)
    refine hlim.congr fun t ↦ ?_
    rw [Real.cosh_eq, show A * Real.exp (-t) * ((Real.exp (t + y) + Real.exp (-(t + y))) / 2) =
      (A / 2) * (Real.exp (-t) * Real.exp (t + y) + Real.exp (-t) * Real.exp (-(t + y))) by ring,
      ← Real.exp_add, ← Real.exp_add, show -t + (t + y) = y by ring,
      show -t + -(t + y) = -2 * t - y by ring]
  refine ⟨hbase, ?_⟩
  have hinv : Tendsto (fun t : ℝ ↦ -1 / t) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hsq : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hlog_neg4 : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * (t ^ 2)⁻¹ * Real.exp (-2 * t - y))
      atTop (𝓝 0) := by
    simpa using (hsq.mul hsq).mul hexp_neg2
  have hprod : Tendsto (fun t : ℝ ↦ (A / 2) * Real.exp y +
      (A / 2) * ((t ^ 2)⁻¹ * (t ^ 2)⁻¹ * Real.exp (-2 * t - y))) atTop
      (𝓝 ((A / 2) * Real.exp y)) := by
    simpa using (tendsto_const_nhds (x := (A / 2) * Real.exp y)).add (hlog_neg4.const_mul (A / 2))
  have hsum := hinv.add hprod
  rw [zero_add] at hsum
  refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  have hlog_t : Real.exp (2 * Real.log t) = t ^ 2 := by
    rw [show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos ht 2)]
  have hlog_neg : Real.exp (-(2 * Real.log t)) = (t ^ 2)⁻¹ := by rw [Real.exp_neg, hlog_t]
  dsimp only; rw [Real.cosh_eq, show (A / t ^ 2) * Real.exp (-t) *
      ((Real.exp (t + 2 * Real.log t + y) + Real.exp (-(t + 2 * Real.log t + y))) / 2) =
      (A / 2) * (t ^ 2)⁻¹ * (Real.exp (-t) * Real.exp (t + 2 * Real.log t + y) +
        Real.exp (-t) * Real.exp (-(t + 2 * Real.log t + y))) by ring,
    ← Real.exp_add, ← Real.exp_add, show -t + (t + 2 * Real.log t + y) = 2 * Real.log t + y by ring,
    show -t + -(t + 2 * Real.log t + y) = -(2 * Real.log t) + (-2 * t - y) by ring,
    Real.exp_add, Real.exp_add, hlog_t, hlog_neg]
  field_simp [ht.ne']

end Papers.arxiv_2308_03452
