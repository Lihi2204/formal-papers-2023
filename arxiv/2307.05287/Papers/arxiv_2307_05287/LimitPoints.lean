module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Papers.arxiv_2307_05287.LyapunovSubgradient
public import Papers.arxiv_2307_05287.Minibatch

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Limit-Point Properties and Expectation Kurdyka–Łojasiewicz Inequality

Formalization of Section 4 of Chenzheng Guo, Jing Zhao, and Qiao-Li Dong, *"A stochastic two-step
inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and nonsmooth
problems"* (`arXiv:2307.05287v1`), under standard Lean axioms: Lemma 4.3 (`lemma43_limit_points`
and all seven claims) and repaired Lemma 4.4 (`HasExpectationKLExponent`, exponent monotonicity,
and unconditional proofs on finite and deterministic probability spaces).
-/

public section

namespace TauCeti
export PaperLib.Optimization (omegaLimitSet)
end TauCeti

open Filter InnerProductSpace MeasureTheory Optimization Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2307_05287

/-! ### 0. Internal Analytic, Probabilistic, and Variational Helpers -/

private abbrev hDiff {Ω E : Type*} [Sub E] (z : ℕ → Ω → E) (j : ℤ) (ω : Ω) : E :=
  histAt (fun m ↦ z m ω) j - histAt (fun m ↦ z m ω) (j - 1)
private noncomputable abbrev proxLin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ϕ : E → ℝ) (seq : ℕ → E) (est : E) (a₁ a₂ : ℝ) (k : ℕ) (w : E) : ℝ :=
  ⟪w, est⟫ + bregmanDivergence ϕ w (seq k) + a₁ * ⟪w, histAt seq ((k : ℤ) - 1) - seq k⟫ +
    a₂ * ⟪w, histAt seq ((k : ℤ) - 2) - histAt seq ((k : ℤ) - 1)⟫
private lemma int_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
private lemma int_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω - g ω) μ := hf.sub hg
private lemma ereal_add_le_toReal {a b : EReal} {c d : ℝ}
    (ha₀ : a ≠ ⊥) (ha₁ : a ≠ ⊤) (hb₀ : b ≠ ⊥) (hb₁ : b ≠ ⊤)
    (h : a + (c : EReal) ≤ b + (d : EReal)) : a.toReal + c ≤ b.toReal + d := by
  rwa [← EReal.coe_toReal ha₁ ha₀, ← EReal.coe_toReal hb₁ hb₀, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
private lemma continuous_mkBlock {Ex Ey : Type*} [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Ey] [NormedSpace ℝ Ey] :
    Continuous (fun p : Ex × Ey ↦ mkBlock p.1 p.2) := by
  convert (WithLp.prodContinuousLinearEquiv 2 ℝ Ex Ey).symm.continuous using 1
  ext; simp [mkBlock_def]
private lemma continuous_of_lip' {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {g : E → F} {η : ℝ} (hη : 0 ≤ η) (hlip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ η * ‖x₁ - x₂‖) :
    Continuous g := Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (η + 1), div_pos hε (by linarith),
  fun x' hx' ↦ by rw [dist_eq_norm] at hx' ⊢; have := mul_lt_mul_of_pos_left hx'
                    (show 0 < η + 1 by linarith); rw [mul_div_cancel₀ ε (by linarith)] at this
                  nlinarith [hlip x' x, norm_nonneg (x' - x)]⟩
private lemma continuous_bregman {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ϕ : E → ℝ} {gradϕ : E → E} {η : ℝ} (hϕ : Continuous ϕ) (hη : 0 ≤ η)
    (hlip : ∀ x₁ x₂, ‖gradϕ x₁ - gradϕ x₂‖ ≤ η * ‖x₁ - x₂‖)
    (hbreg : ∀ x x', bregmanDivergence ϕ x x' = ϕ x - ϕ x' - ⟪gradϕ x', x - x'⟫) (x₀ : E) :
    Continuous (fun x : E ↦ bregmanDivergence ϕ x₀ x) := by
  simp_rw [hbreg]; exact (continuous_const.sub hϕ).sub
    ((continuous_of_lip' hη hlip).inner (continuous_const.sub continuous_id))
private lemma int_hDiff_comp {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {z : ℕ → Ω → E} (φ : ℝ → ℝ) (hφ0 : φ 0 = 0)
    (hint : ∀ m, Integrable (fun ω ↦ φ ‖z (m + 1) ω - z m ω‖) μ) (j : ℤ) :
    Integrable (fun ω ↦ φ ‖hDiff z j ω‖) μ := by
  by_cases hj : j ≤ 0
  · convert integrable_zero Ω ℝ μ using 1; ext ω; simp only [hDiff, Pi.zero_apply,
      histAt_of_nonpos _ hj, histAt_of_nonpos _ (by omega : j - 1 ≤ 0), sub_self, norm_zero, hφ0]
  · set m := (j - 1).toNat; convert hint m using 1; ext ω; simp only [hDiff]
    rw [show j - 1 = (m : ℤ) by omega, show j = ((m + 1 : ℕ) : ℤ) by omega, histAt_natCast,
      histAt_natCast]
private lemma integral_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) : ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  set t := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, ((f ω) ^ 2 - 2 * t * f ω + t ^ 2) ∂μ := integral_nonneg fun ω ↦ by
    rw [show (f ω) ^ 2 - 2 * t * f ω + t ^ 2 = (f ω - t) ^ 2 by ring]; exact sq_nonneg _
  rw [integral_add (int_sub hf2 (hf.const_mul (2 * t))) (integrable_const (t ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * t)), integral_const_mul, integral_const, probReal_univ,
    one_smul] at hnn
  exact (le_abs_self t).trans ((Real.sqrt_sq_eq_abs t).symm.le.trans (Real.sqrt_le_sqrt
    (by linarith)))
private lemma histAt_shift_diff {E : Type*} [Sub E] (x : ℕ → E) (k j : ℕ) :
    histAt x (((k + (j + 1) : ℕ) : ℤ) - (j : ℤ)) -
      histAt x (((k + (j + 1) : ℕ) : ℤ) - (j : ℤ) - 1) = x (k + 1) - x k := by
  rw [show (((k + (j + 1) : ℕ) : ℤ) - (j : ℤ)) = ((k + 1 : ℕ) : ℤ) by omega,
    show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, histAt_natCast, histAt_natCast]
private lemma tendsto_hDiff_norm_zero_of_tendsto {E : Type*} [NormedAddCommGroup E] (x : ℕ → E)
    (h : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun k : ℕ ↦ ‖histAt x ((k : ℤ) - j) - histAt x ((k : ℤ) - j - 1)‖) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat (j + 1)]; exact h.congr fun k ↦ by rw [histAt_shift_diff]
private lemma tendsto_integral_hDiff_sq_zero {Ω E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {z : ℕ → Ω → E}
    (hsum : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) (j : ℕ) :
    Tendsto (fun k : ℕ ↦ ∫ ω, ‖hDiff z ((k : ℤ) - (j : ℤ)) ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat (j + 1)]
  exact hsum.tendsto_atTop_zero.congr fun k ↦ by congr 1; ext ω; rw [hDiff, histAt_shift_diff]
private lemma tendsto_integral_hDiff_norm_zero {Ω E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {z : ℕ → Ω → E}
    (hd : ∀ m, Integrable (fun ω ↦ ‖z (m + 1) ω - z m ω‖) μ)
    (hd2 : ∀ m, Integrable (fun ω ↦ ‖z (m + 1) ω - z m ω‖ ^ 2) μ)
    (hsum : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) (j : ℕ) :
    Tendsto (fun k : ℕ ↦ ∫ ω, ‖hDiff z ((k : ℤ) - (j : ℤ)) ω‖ ∂μ) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ integral_le_sqrt_integral_sq (int_hDiff_comp (fun x ↦ x) rfl hd ((k : ℤ) - j))
      (int_hDiff_comp (· ^ 2) (by norm_num) hd2 ((k : ℤ) - j)))
    (by simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_integral_hDiff_sq_zero hsum j))
private lemma mem_closedBall_zero {E : Type*} [SeminormedAddCommGroup E] {x : E} {r : ℝ}
    (h : ‖x‖ ≤ r) : x ∈ Metric.closedBall 0 r := by rwa [Metric.mem_closedBall, dist_zero_right]
private lemma isBounded_range_of_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} {R : ℝ} (hf : ∀ a, ‖f a‖ ≤ R) : Bornology.IsBounded (Set.range f) :=
  (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, fun _ ⟨a, h⟩ ↦ h ▸ mem_closedBall_zero (hf a)⟩
private lemma lsc_add_of_ne_bot {X : Type*} [TopologicalSpace X] {u v : X → EReal}
    (hu : LowerSemicontinuous u) (hv : LowerSemicontinuous v)
    (hub : ∀ x, u x ≠ ⊥) (hvb : ∀ x, v x ≠ ⊥) : LowerSemicontinuous (fun x ↦ u x + v x) := by
  intro x y hy; cases y with
  | bot => exact Eventually.of_forall fun x' ↦
      bot_lt_iff_ne_bot.mpr fun h ↦ (EReal.add_eq_bot_iff.mp h).elim (hub x') (hvb x')
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe r =>
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : ℝ, a + b = r ∧ (a : EReal) < u x ∧ (b : EReal) < v x := by
      dsimp only at hy; cases hu' : u x <;> cases hv' : v x <;>
        try first | exact absurd hu' (hub x) | exact absurd hv' (hvb x)
      · rename_i u₀ v₀; rw [hu', hv', ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hy
        exact ⟨u₀ - (u₀ + v₀ - r) / 2, v₀ - (u₀ + v₀ - r) / 2, by ring,
          EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      · rename_i u₀; exact ⟨u₀ - 1, r - (u₀ - 1), by ring,
          EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
      · rename_i v₀; exact ⟨r - (v₀ - 1), v₀ - 1, by ring,
          EReal.coe_lt_top _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      · exact ⟨r, 0, by ring, EReal.coe_lt_top r, EReal.coe_lt_top 0⟩
    filter_upwards [hu x (a : EReal) ha, hv x (b : EReal) hb] with x' ha' hb'
    rw [← hab]; cases hu' : u x' <;> cases hv' : v x' <;> simp_all only [gt_iff_lt, not_lt_bot,
      EReal.coe_lt_top, EReal.top_add_coe, EReal.coe_add_top, EReal.top_add_top, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]; linarith
private lemma lsc_fullObj {n : ℕ} {Ex Ey : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    (P : StandingAssumptions n Ex Ey) : LowerSemicontinuous P.fullObj := by
  rw [show P.fullObj = fun w : BlockSpace Ex Ey ↦ (P.f w.fst + (P.fullH w.fst w.snd : EReal)) +
    P.g w.snd from funext fun w ↦ by rw [StandingAssumptions.fullObj_def, compositeObj_def]]
  exact lsc_add_of_ne_bot (lsc_add_of_ne_bot
    (fun _ y hy ↦ (WithLp.continuous_fst 2 Ex Ey).continuousAt.tendsto.eventually (P.f_lsc _ y hy))
    (continuous_coe_real_ereal.comp P.contDiff_fullH.continuous).lowerSemicontinuous
    (fun w ↦ P.f_ne_bot w.fst) (fun _ ↦ EReal.coe_ne_bot _))
    (fun _ y hy ↦ (WithLp.continuous_snd 2 Ex Ey).continuousAt.tendsto.eventually (P.g_lsc _ y hy))
    (fun w h ↦ (EReal.add_eq_bot_iff.mp h).elim (P.f_ne_bot w.fst) (EReal.coe_ne_bot _))
    (fun w ↦ P.g_ne_bot w.snd)
private lemma lsc_le_of_tendsto_toReal {X : Type*} [TopologicalSpace X] {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥) {u : ℕ → X} {x : X} {l : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (htop : ∀ k, φ (u k) ≠ ⊤)
    (hval : Tendsto (fun k ↦ (φ (u k)).toReal) atTop (𝓝 l)) : φ x ≤ (l : EReal) := by
  by_contra hlt; push Not at hlt
  obtain ⟨c, hlc, hcφ⟩ : ∃ c : ℝ, l < c ∧ (c : EReal) < φ x := by
    cases hφ : φ x with
    | bot => rw [hφ] at hlt; exact absurd hlt (not_lt_of_ge bot_le)
    | top => exact ⟨l + 1, by linarith, EReal.coe_lt_top _⟩
    | coe r => rw [hφ, EReal.coe_lt_coe_iff] at hlt
               exact ⟨(l + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨k, hk1, hk2⟩ :=
    ((hu.eventually (hlsc x (c : EReal) hcφ)).and (hval.eventually (Iio_mem_nhds hlc))).exists
  rw [gt_iff_lt, ← EReal.coe_toReal (htop k) (hbot (u k)), EReal.coe_lt_coe_iff] at hk1; linarith
private lemma tendsto_toReal_of_lsc_of_le_add {X : Type*} [TopologicalSpace X] {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥) {u : ℕ → X} {x : X} {R : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (htop_u : ∀ k, φ (u k) ≠ ⊤) (htop_x : φ x ≠ ⊤)
    (hle : ∀ k, (φ (u k)).toReal ≤ (φ x).toReal + R k) (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun k ↦ (φ (u k)).toReal) atTop (𝓝 (φ x).toReal) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hc : (((φ x).toReal - ε : ℝ) : EReal) < φ x := by
    conv_rhs => rw [← EReal.coe_toReal htop_x (hbot x)]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hu.eventually (hlsc x _ hc)).and (hR.eventually (Iio_mem_nhds hε)))
  refine ⟨N, fun k hk ↦ ?_⟩; obtain ⟨hk1, hk2⟩ := hN k hk
  rw [gt_iff_lt, ← EReal.coe_toReal (htop_u k) (hbot (u k)), EReal.coe_lt_coe_iff] at hk1
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hle k]⟩
private lemma tendsto_extrap_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {seq ext : ℕ → E} {xStar : E} {kj : ℕ → ℕ} {γ₁ γ₂ : ℝ}
    (hkj : Tendsto kj atTop atTop) (hxk : Tendsto (fun j ↦ seq (kj j)) atTop (𝓝 xStar))
    (hdx : Tendsto (fun k ↦ ‖seq (k + 1) - seq k‖) atTop (𝓝 0))
    (hext : ∀ k, ‖ext k - seq k‖ ≤ γ₁ * ‖seq k - histAt seq ((k : ℤ) - 1)‖ +
      γ₂ * ‖histAt seq ((k : ℤ) - 1) - histAt seq ((k : ℤ) - 2)‖) :
    Tendsto (fun j ↦ ext (kj j)) atTop (𝓝 xStar) := by
  simpa only [add_sub_cancel, add_zero] using hxk.add (tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hext (kj j)) (by
      simpa only [Function.comp_def, Nat.cast_zero, sub_zero, Nat.cast_one, histAt_natCast,
        sub_sub, one_add_one_eq_two, mul_zero, add_zero] using
        (((tendsto_hDiff_norm_zero_of_tendsto seq hdx 0).comp hkj).const_mul γ₁).add
          (((tendsto_hDiff_norm_zero_of_tendsto seq hdx 1).comp hkj).const_mul γ₂))))
private lemma tendsto_reg_toReal_of_opt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E → EReal} {ϕ : E → ℝ} {gradϕ : E → E} {seq : ℕ → E} (est : ℕ → E)
    {a₁seq a₂seq : ℕ → ℝ} {a₁ a₂ η : ℝ} {xStar gLim : E} {kj τ : ℕ → ℕ}
    (hG_lsc : LowerSemicontinuous G) (hG_bot : ∀ x, G x ≠ ⊥)
    (hG_top_u : ∀ j, G (seq (τ j)) ≠ ⊤) (hG_top_star : G xStar ≠ ⊤) (hϕ_cont : Continuous ϕ)
    (hη : 0 ≤ η) (hgradϕ_lip : ∀ x₁ x₂, ‖gradϕ x₁ - gradϕ x₂‖ ≤ η * ‖x₁ - x₂‖)
    (hbreg : ∀ x x', bregmanDivergence ϕ x x' = ϕ x - ϕ x' - ⟪gradϕ x', x - x'⟫)
    (ha₁_nn : 0 ≤ a₁) (ha₂_nn : 0 ≤ a₂) (ha₁_mem : ∀ k, a₁seq k ∈ Set.Icc 0 a₁)
    (ha₂_mem : ∀ k, a₂seq k ∈ Set.Icc 0 a₂) (hkj_top : Tendsto kj atTop atTop)
    (hx_lim : Tendsto (fun j ↦ seq (τ j)) atTop (𝓝 xStar))
    (hxk_lim : Tendsto (fun j ↦ seq (kj j)) atTop (𝓝 xStar))
    (hest_lim : Tendsto (fun j ↦ est (kj j)) atTop (𝓝 gLim))
    (hdx : Tendsto (fun k ↦ ‖seq (k + 1) - seq k‖) atTop (𝓝 0))
    (hopt : ∀ j, G (seq (τ j)) +
        (proxLin ϕ seq (est (kj j)) (a₁seq (kj j)) (a₂seq (kj j)) (kj j) (seq (τ j)) : EReal) ≤
      G xStar + (proxLin ϕ seq (est (kj j)) (a₁seq (kj j)) (a₂seq (kj j)) (kj j) xStar : EReal)) :
    Tendsto (fun j ↦ (G (seq (τ j))).toReal) atTop (𝓝 (G xStar).toReal) := by
  let R : ℕ → ℝ := fun j ↦ ⟪xStar - seq (τ j), est (kj j)⟫ + bregmanDivergence ϕ xStar (seq (kj j))
    - bregmanDivergence ϕ (seq (τ j)) (seq (kj j))
    + a₁seq (kj j) * ⟪xStar - seq (τ j), histAt seq ((kj j : ℤ) - 1) - seq (kj j)⟫
    + a₂seq (kj j) * ⟪xStar - seq (τ j), histAt seq ((kj j : ℤ) - 2) - histAt seq ((kj j : ℤ) - 1)⟫
  refine tendsto_toReal_of_lsc_of_le_add (R := R) hG_lsc hG_bot hx_lim hG_top_u hG_top_star
    (fun j ↦ by
      have h := ereal_add_le_toReal (hG_bot _) (hG_top_u j) (hG_bot _) hG_top_star (hopt j)
      dsimp only [R, proxLin] at h ⊢; simp only [inner_sub_left] at *; linarith) ?_
  have hiner : ∀ {as : ℕ → ℝ} {am : ℝ} (d : ℕ → E) (_ : 0 ≤ am) (_ : ∀ k, as k ∈ Set.Icc 0 am)
      (_ : Tendsto (fun k ↦ ‖d k‖) atTop (𝓝 0)),
      Tendsto (fun j ↦ as (kj j) * ⟪xStar - seq (τ j), d (kj j)⟫) atTop (𝓝 0) :=
    fun {as am} d ham has hd ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (g := fun j ↦ am * (‖xStar - seq (τ j)‖ * ‖d (kj j)‖)) (fun _ ↦ norm_nonneg _) (fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (has (kj j)).1]
        exact mul_le_mul (has (kj j)).2 (abs_real_inner_le_norm _ _) (abs_nonneg _) ham) (by
        simpa only [Function.comp_def, sub_self, norm_zero, mul_zero] using
          ((((tendsto_const_nhds (x := xStar)).sub hx_lim).norm).mul
            (hd.comp hkj_top)).const_mul am))
  have ht1 : Tendsto (fun j ↦ ⟪xStar - seq (τ j), est (kj j)⟫) atTop (𝓝 0) := by
    simpa only [sub_self, inner_zero_left] using
      Tendsto.inner (𝕜 := ℝ) ((tendsto_const_nhds (x := xStar)).sub hx_lim) hest_lim
  have hb1 : Tendsto (fun j ↦ bregmanDivergence ϕ xStar (seq (kj j))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hbreg xStar xStar, sub_self, inner_zero_right, sub_zero] using
      ((continuous_bregman hϕ_cont hη hgradϕ_lip hbreg xStar).tendsto xStar).comp hxk_lim
  have hb2 : Tendsto (fun j ↦ bregmanDivergence ϕ (seq (τ j)) (seq (kj j))) atTop (𝓝 0) := by
    simp_rw [hbreg]; simpa only [Function.comp_def, sub_self, inner_zero_right, sub_zero] using
      (((hϕ_cont.tendsto xStar).comp hx_lim).sub ((hϕ_cont.tendsto xStar).comp hxk_lim)).sub
        ((((continuous_of_lip' hη hgradϕ_lip).tendsto xStar).comp hxk_lim).inner
          (hx_lim.sub hxk_lim))
  simpa only [add_zero, sub_zero] using ((((ht1.add hb1).sub hb2).add
    (hiner (fun k ↦ histAt seq ((k : ℤ) - 1) - seq k) ha₁_nn ha₁_mem
      ((tendsto_hDiff_norm_zero_of_tendsto seq hdx 0).congr fun _ ↦ by
        simp only [Nat.cast_zero, sub_zero, histAt_natCast, norm_sub_rev]))).add
    (hiner (fun k ↦ histAt seq ((k : ℤ) - 2) - histAt seq ((k : ℤ) - 1)) ha₂_nn ha₂_mem
      ((tendsto_hDiff_norm_zero_of_tendsto seq hdx 1).congr fun _ ↦ by
        simp only [Nat.cast_one, sub_sub, one_add_one_eq_two, norm_sub_rev])))
private lemma reg_toReal_le_of_opt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E → EReal} {ϕ : E → ℝ} {seq : ℕ → E} {est gRef x₀ : E}
    {a₁k a₂k a₁ a₂ R B_g B_b : ℝ} {k : ℕ} (hG_bot : ∀ x, G x ≠ ⊥)
    (hG_top_k : G (seq (k + 1)) ≠ ⊤) (hG_top_0 : G x₀ ≠ ⊤) (hR : 0 ≤ R)
    (hseq_le : ∀ m, ‖seq m‖ ≤ R) (ha₁ : a₁k ∈ Set.Icc 0 a₁) (ha₂ : a₂k ∈ Set.Icc 0 a₂)
    (hb_nn : 0 ≤ bregmanDivergence ϕ (seq (k + 1)) (seq k))
    (hb_x0 : bregmanDivergence ϕ x₀ (seq k) ≤ |B_b|) (hg_le : ‖gRef‖ ≤ |B_g|)
    (hopt : G (seq (k + 1)) + (proxLin ϕ seq est a₁k a₂k k (seq (k + 1)) : EReal) ≤
      G x₀ + (proxLin ϕ seq est a₁k a₂k k x₀ : EReal)) :
    (G (seq (k + 1))).toReal ≤ (G x₀).toReal +
      (‖x₀‖ + R) * (1 + ‖est - gRef‖ ^ 2 + |B_g|) + |B_b| + (‖x₀‖ + R) * (2 * (a₁ + a₂) * R) := by
  set D : ℝ := ‖x₀‖ + R; have hD_nn : 0 ≤ D := add_nonneg (norm_nonneg _) hR
  have hopt' := ereal_add_le_toReal (hG_bot _) hG_top_k (hG_bot _) hG_top_0 hopt
  have hh : ∀ j : ℤ, ‖histAt seq j‖ ≤ R := fun j ↦ by rw [histAt_def]; split_ifs <;> exact hseq_le _
  have hd_le : ‖x₀ - seq (k + 1)‖ ≤ D := (norm_sub_le _ _).trans (add_le_add le_rfl (hseq_le _))
  have hinner_est := (real_inner_le_norm (x₀ - seq (k + 1)) est).trans
    (mul_le_mul hd_le (show ‖est‖ ≤ 1 + ‖est - gRef‖ ^ 2 + |B_g| by
      have h := norm_add_le (est - gRef) gRef; rw [sub_add_cancel] at h
      nlinarith [sq_nonneg (‖est - gRef‖ - 1 / 2)]) (norm_nonneg _) hD_nn)
  have hiner : ∀ {c cm : ℝ} (d : E), c ∈ Set.Icc 0 cm → ‖d‖ ≤ 2 * R →
      c * ⟪x₀ - seq (k + 1), d⟫ ≤ D * (2 * cm * R) := fun {c cm} d hc hd ↦ by
    have := mul_le_mul_of_nonneg_left
      ((real_inner_le_norm _ _).trans (mul_le_mul hd_le hd (norm_nonneg _) hD_nn)) hc.1
    nlinarith [mul_le_mul_of_nonneg_right hc.2 (mul_nonneg hD_nn (mul_nonneg zero_le_two hR))]
  have ha1 := hiner (histAt seq ((k : ℤ) - 1) - seq k) ha₁
    (by linarith [norm_sub_le (histAt seq ((k : ℤ) - 1)) (seq k), hh ((k : ℤ) - 1), hseq_le k])
  have ha2 := hiner (histAt seq ((k : ℤ) - 2) - histAt seq ((k : ℤ) - 1)) ha₂
    (by linarith [norm_sub_le (histAt seq ((k : ℤ) - 2)) (histAt seq ((k : ℤ) - 1)),
      hh ((k : ℤ) - 2), hh ((k : ℤ) - 1)])
  dsimp only [proxLin] at hopt'; rw [inner_sub_left] at hinner_est ha1 ha2; linarith
private lemma integrable_tsum_of_nonneg_of_summable_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {g : ℕ → Ω → ℝ} (hg_int : ∀ k, Integrable (g k) μ)
    (hg_nn : ∀ k ω, 0 ≤ g k ω) (hsum : Summable (fun k ↦ ∫ ω, g k ω ∂μ)) :
    Integrable (fun ω ↦ ∑' k, g k ω) μ := by
  have hae := ae_summable_of_nonneg_of_summable_integral hg_int (fun k ↦ ae_of_all _ (hg_nn k)) hsum
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (f := fun N ω ↦ ∑ k ∈ Finset.range N, g k ω)
    (fun _ ↦ (integrable_finsetSum _ fun k _ ↦ hg_int k).aestronglyMeasurable)
    (hae.mono fun _ hω ↦ hω.hasSum.tendsto_sum_nat), ?_⟩
  have hae_eq : (fun ω ↦ ‖∑' k, g k ω‖ₑ) =ᵐ[μ] fun ω ↦ ∑' k, ENNReal.ofReal (g k ω) :=
    hae.mono fun ω hω ↦ by dsimp only; rw [Real.eNorm_eq_ofReal (tsum_nonneg fun k ↦ hg_nn k ω),
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn k ω) hω]
  rw [HasFiniteIntegral, lintegral_congr_ae hae_eq,
    lintegral_tsum fun k ↦ (hg_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  simp_rw [fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hg_int k)
    (ae_of_all _ (hg_nn k))).symm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun ω ↦ hg_nn k ω) hsum]
  exact ENNReal.ofReal_lt_top
private lemma rpow_sum_le_sum_rpow {ι : Type*} {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (s : Finset ι) {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, u i) ^ ϑ ≤ ∑ i ∈ s, (u i) ^ ϑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hϑ0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hu a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)) hϑ0.le hϑ1).trans
      (add_le_add le_rfl (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)))
/-! ### 1. Lemma 4.3 (Limit Points and Asymptotic Properties) -/

/-- **Lemma 4.3(5)**: `dist(z_k(ω), Ω(ω)) → 0` almost surely (in fact, for every `ω`). -/
theorem ae_tendsto_infDist_omegaLimitSet_zero {Ex Ey : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [FiniteDimensional ℝ Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [FiniteDimensional ℝ Ey]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {z : ℕ → Ω → BlockSpace Ex Ey}
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Metric.infDist (z k ω) (TauCeti.omegaLimitSet (fun m ↦ z m ω)))
      atTop (𝓝 0) := by
  obtain ⟨R, _, hz_le⟩ := hbdd
  exact ae_of_all _ fun ω ↦ PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded
    (isBounded_range_of_norm_le fun k ↦ hz_le k ω)

section Lemma43

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : StandingAssumptions n Ex Ey} {sched : InertialSchedule}
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
  {z : ℕ → Ω → BlockSpace Ex Ey} {estX : ℕ → Ω → Ex} {estY : ℕ → Ω → Ey}
  {s : ℕ} {v : ℕ → Fin s → Ω → ℝ} {V₁ V₂ V_Υ ρ L ε : ℝ}

private noncomputable abbrev errSq (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (estY : ℕ → Ω → Ey) (k : ℕ) (ω : Ω) : ℝ :=
  ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
    ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2
private lemma hrun_fullObj_ne_top (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) (ω : Ω) :
    P.fullObj (z k ω) ≠ ⊤ := StandingAssumptions.fullObj_def P (z k ω) ▸ compositeObj_def .. ▸
  EReal.add_ne_top (EReal.add_ne_top (hrun.f_ne_top k ω) (EReal.coe_ne_top _)) (hrun.g_ne_top k ω)
private lemma hrun_fullObj_toReal (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) (ω : Ω) :
    (P.fullObj (z k ω)).toReal = (P.f (z k ω).fst).toReal + P.fullH (z k ω).fst (z k ω).snd +
      (P.g (z k ω).snd).toReal := StandingAssumptions.fullObj_def P (z k ω) ▸
  compositeObj_toReal (P.f_ne_bot _) (hrun.f_ne_top k ω) (P.g_ne_bot _) (hrun.g_ne_top k ω)
private lemma lyapunovSeq_eq_hDiff (k : ℕ) (ω : Ω) :
    lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω = (P.fullObj (z k ω)).toReal +
      (1 / (L * lyapLambda L V₁ V_Υ ρ sched.γ₁ sched.γ₂ * ρ)) * vUpsilon s v k ω +
      lyapC1 L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε * ‖hDiff z ((k : ℤ) - (0 : ℕ)) ω‖ ^ 2
      + lyapC2 L sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε * ‖hDiff z ((k : ℤ) - (1 : ℕ)) ω‖ ^ 2 +
      lyapC3 L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε * ‖hDiff z ((k : ℤ) - (2 : ℕ)) ω‖ ^ 2 := by
  simp only [lyapunovSeq_def, hDiff, Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat,
    sub_sub, one_add_one_eq_two, show (2 : ℤ) + 1 = 3 by norm_num]
private lemma sm_subgrad_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {seq : ℕ → Ω → E} {gradH est : Ω → E} {gradPhi : E → E} {a₁ a₂ : ℝ} {k : ℕ}
    (hseq : StronglyAdapted ℱ seq) (hg : StronglyMeasurable[ℱ (k + 1)] gradH)
    (he : StronglyMeasurable[ℱ (k + 1)] est) (hφ : Continuous gradPhi) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ gradH ω - est ω + gradPhi (seq k ω) -
      gradPhi (seq (k + 1) ω) + a₁ • (seq k ω - histAt (fun m ↦ seq m ω) ((k : ℤ) - 1)) +
      a₂ • (histAt (fun m ↦ seq m ω) ((k : ℤ) - 1) - histAt (fun m ↦ seq m ω) ((k : ℤ) - 2))) := by
  have hm := ℱ.mono (Nat.le_succ k); have hk := (hseq k).mono hm
  have h1 := (StronglyMeasurable.histAt hseq k 1).mono hm
  exact (((((hg.sub he).add (hφ.comp_stronglyMeasurable hk)).sub
    (hφ.comp_stronglyMeasurable (hseq (k + 1)))).add ((hk.sub h1).const_smul a₁)).add
    ((h1.sub ((StronglyMeasurable.histAt hseq k 2).mono hm)).const_smul a₂))
private lemma stronglyMeasurable_subgradBlock_local
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (subgradBlock P sched z estX estY k) := by
  have hgh := P.continuous_fullGradH.comp_stronglyMeasurable (hrun.adapted_z (k + 1))
  rw [show subgradBlock P sched z estX estY k = _ from funext fun _ ↦ subgradBlock_def ..]
  refine continuous_mkBlock.comp_stronglyMeasurable (StronglyMeasurable.prodMk ?_ ?_)
  · rw [show subgradX P sched z estX k = _ from funext fun _ ↦ subgradX_def ..]
    exact sm_subgrad_comp hrun.adapted_fst (by
      convert (WithLp.continuous_fst 2 Ex Ey).comp_stronglyMeasurable hgh using 1
      ext _; simp only [mkBlock_fst])
      (hrun.stronglyMeasurable_estX k) (continuous_of_lip' P.η₁_nonneg P.lip_gradPhi₁)
  · rw [show subgradY P sched z estY k = _ from funext fun _ ↦ subgradY_def ..]
    exact sm_subgrad_comp hrun.adapted_snd (by
      convert (WithLp.continuous_snd 2 Ex Ey).comp_stronglyMeasurable hgh using 1
      ext _; simp only [mkBlock_snd])
      (hrun.stronglyMeasurable_estY k) (continuous_of_lip' P.η₂_nonneg P.lip_gradPhi₂)
private lemma norm_extrap_le_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {seq ext : ℕ → E} {γ₁ γ₂ R : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hseq : ∀ m, ‖seq m‖ ≤ R)
    (hext : ∀ k, ‖ext k - seq k‖ ≤ γ₁ * ‖seq k - histAt seq ((k : ℤ) - 1)‖ +
      γ₂ * ‖histAt seq ((k : ℤ) - 1) - histAt seq ((k : ℤ) - 2)‖) (k : ℕ) :
    ‖ext k‖ ≤ (1 + 2 * γ₁ + 2 * γ₂) * R := by
  have hh : ∀ j : ℤ, ‖histAt seq j‖ ≤ R := fun j ↦ by rw [histAt_def]; split_ifs <;> exact hseq _
  have h1 := norm_add_le (seq k) (ext k - seq k); rw [add_sub_cancel] at h1
  linarith [hseq k, hext k, mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (hseq k) (hh ((k : ℤ) - 1)))) hγ₁,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hh ((k : ℤ) - 1)) (hh ((k : ℤ) - 2)))) hγ₂]
private lemma exists_lipConst_fullGradHX_of_norm_le {R : ℝ} (hR : 0 ≤ R)
    (hz_le : ∀ k ω, ‖z k ω‖ ≤ R) :
    ∃ M > 0, ∀ k ω,
      ‖P.fullGradHX (z (k + 1) ω).fst (z (k + 1) ω).snd -
          P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ≤
        M * ‖z (k + 1) ω - mkBlock (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ := by
  set R₁ := (1 + 2 * sched.γ₁ + 2 * sched.γ₂) * R
  have hR01 : R ≤ R₁ := by dsimp only [R₁]; nlinarith [sched.γ₁_nonneg, sched.γ₂_nonneg]
  obtain ⟨M, hM_pos, hM_lip⟩ := P.lipOn_fullGradH (B₁ := Metric.closedBall 0 R₁)
    (B₂ := Metric.closedBall 0 R) Metric.isBounded_closedBall Metric.isBounded_closedBall
  exact ⟨M, hM_pos, fun k ω ↦ by
    simpa only [mkBlock_fst, mkBlock_snd] using (hM_lip (z (k + 1) ω)
      ⟨mem_closedBall_zero (((norm_fst_le_block _).trans (hz_le (k + 1) ω)).trans hR01),
        mem_closedBall_zero ((norm_snd_le_block _).trans (hz_le (k + 1) ω))⟩
      (mkBlock (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd)
      ⟨mem_closedBall_zero (by
        rw [mkBlock_fst]; exact norm_extrap_le_of_norm_le sched.γ₁_nonneg sched.γ₂_nonneg
          (fun m ↦ (norm_fst_le_block _).trans (hz_le m ω)) (norm_extrapX_sub_le sched _) k),
        mem_closedBall_zero (by rw [mkBlock_snd]; exact (norm_snd_le_block _).trans (hz_le k ω))⟩
      ).2.2.1⟩

/-- `μ`-integrability of `ω ↦ ‖subgradBlock P sched z estX estY k ω‖` along any uniformly bounded
STiBPALM run with a variance-reduced gradient estimator. -/
theorem integrable_norm_subgradBlock (hass41 : Assumption41 P z L)
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R) (k : ℕ) :
    Integrable (fun ω ↦ ‖subgradBlock P sched z estX estY k ω‖) μ := by
  obtain ⟨R, hR, hz_le⟩ := hbdd
  obtain ⟨M, hM_pos, hM⟩ := exists_lipConst_fullGradHX_of_norm_le (P := P) (sched := sched) hR hz_le
  set N := max M L; set η := max P.η₁ P.η₂
  refine (int_add (int_add (int_add (hvr.integrable_err k)
    ((hvr.integrable_diff k).const_mul (2 * (2 * N + η))))
    ((int_hDiff_comp (fun x ↦ x) rfl hvr.integrable_diff k).const_mul
      (2 * (N * sched.γ₁ + sched.α₁))))
    ((int_hDiff_comp (fun x ↦ x) rfl hvr.integrable_diff ((k : ℤ) - 1)).const_mul
      (2 * (N * sched.γ₂ + sched.α₂)))).mono'
    ((stronglyMeasurable_subgradBlock_local hrun k).norm.mono (ℱ.le (k + 1))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa only [N, η, hDiff, sub_sub, one_add_one_eq_two] using
        ((norm_block_le_add _).trans_eq (by rw [subgradBlock_def, mkBlock_fst, mkBlock_snd])).trans
          (norm_subgradX_add_norm_subgradY_le hass41 hM_pos.le (hM k ω)))

section Lemma43Main

variable [IsProbabilityMeasure μ]
  (hass41 : Assumption41 P z L) (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
  (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
  (hobj_int : ∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ) (hε : 0 < ε)
  (hR_pos : 0 < 10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2))
  (hθ : L + 2 * sched.α₁ + 2 * sched.α₂ +
    2 * Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) + 6 * ε <
    min P.θ₁ P.θ₂)

include hass41 hrun hvr hobj_int hε hR_pos hθ

/-- **Lemma 4.3(1)**: almost sure `ℓ²`-summability of step differences and convergence
`‖z_{k+1} - z_k‖ → 0` a.s. -/
theorem ae_summable_diff_sq_and_tendsto_zero :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ ‖z (k + 1) ω - z k ω‖ ^ 2)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖z (k + 1) ω - z k ω‖) atTop (𝓝 0) := by
  have hae := ae_summable_of_nonneg_of_summable_integral hvr.integrable_diff_sq
    (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _)
    (lyapunov_summable_diff_sq hass41 hrun hvr hobj_int hε hR_pos hθ).1
  exact ⟨hae, hae.mono fun ω hω ↦ by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hω.tendsto_atTop_zero⟩

private lemma condExp_lyapunovSeq_le (k : ℕ) :
    μ[lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (k + 1) | ℱ k] ≤ᵐ[μ]
      lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k := by
  set κ := lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set Z := lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  have hΨ_int := integrable_lyapunovSeq (L := L) (ε := ε) hvr hobj_int
  have hZ := lyapZ_pos (L := L) (γ₁ := sched.γ₁) (γ₂ := sched.γ₂)
    hvr.V₁_nonneg hvr.V_Υ_nonneg hvr.ρ_mem.1 hε
  have hi := fun j : ℤ ↦ int_hDiff_comp (· ^ 2) (by norm_num) hvr.integrable_diff_sq j
  have hrhs := int_add (int_add (int_add (int_add (hΨ_int (k + 1))
    ((hvr.integrable_diff_sq k).const_mul κ)) ((hi k).const_mul ε))
    ((hi ((k : ℤ) - 1)).const_mul ε)) ((hi ((k : ℤ) - 2)).const_mul Z)
  simp only [hDiff, sub_sub, one_add_one_eq_two, show (2 : ℤ) + 1 = 3 by norm_num] at hrhs
  exact (condExp_mono (m := ℱ k) (hΨ_int (k + 1)) hrhs (ae_of_all _ fun ω ↦
    le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (mul_nonneg (lyapKappa_pos hθ).le (sq_nonneg _)))
      (mul_nonneg hε.le (sq_nonneg _))) (mul_nonneg hε.le (sq_nonneg _)))
      (mul_nonneg hZ.le (sq_nonneg _)))).trans
    (lyapunov_condExp_descent (ε := ε) hass41 hrun hvr hobj_int hR_pos k)

/-- Monotonicity of the expected Lyapunov sequence `k ↦ 𝔼 Ψ_k` under Lemma 4.1. -/
theorem antitone_integral_lyapunovSeq :
    Antitone (fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hle := integral_mono_ae integrable_condExp
      (integrable_lyapunovSeq (L := L) (ε := ε) hvr hobj_int k)
      (condExp_lyapunovSeq_le hass41 hrun hvr hobj_int hε hR_pos hθ k)
    rwa [integral_condExp (ℱ.le k)] at hle

/-- **Lemma 4.3(2)**: convergence of the expected objective `𝔼 Φ(z_k)` and expected Lyapunov
sequence `𝔼 Ψ_k` to a common finite limit `Φ_star ≥ P.phiLow`. -/
theorem exists_tendsto_integral_fullObj :
    ∃ Φ_star : ℝ, P.phiLow ≤ Φ_star ∧
      Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star) ∧
      Tendsto (fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ) atTop (𝓝 Φ_star) := by
  set Ψ := lyapunovSeq P sched L z s v V₁ V_Υ ρ ε
  have hlow : ∀ k, P.phiLow ≤ ∫ ω, Ψ k ω ∂μ := fun k ↦ by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const P.phiLow) (integrable_lyapunovSeq (L := L) (ε := ε) hvr
        hobj_int k) fun ω ↦ phiLow_le_lyapunovSeq hass41.L_pos hvr.V₁_nonneg hvr.V_Υ_nonneg
          hvr.ρ_mem.1 hε.le hrun k ω
  set Φ_star : ℝ := ⨅ k, ∫ ω, Ψ k ω ∂μ
  have hΨ_lim : Tendsto (fun k ↦ ∫ ω, Ψ k ω ∂μ) atTop (𝓝 Φ_star) :=
    tendsto_atTop_ciInf (antitone_integral_lyapunovSeq hass41 hrun hvr hobj_int hε hR_pos hθ)
      ⟨P.phiLow, by rintro _ ⟨k, rfl⟩; exact hlow k⟩
  have hsum := (lyapunov_summable_diff_sq hass41 hrun hvr hobj_int hε hR_pos hθ).1
  set cΥ := 1 / (L * lyapLambda L V₁ V_Υ ρ sched.γ₁ sched.γ₂ * ρ)
  set C₁ := lyapC1 L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set C₂ := lyapC2 L sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set C₃ := lyapC3 L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  have hsplit : ∀ k, ∫ ω, (P.fullObj (z k ω)).toReal ∂μ = (∫ ω, Ψ k ω ∂μ) -
      cΥ * (∫ ω, vUpsilon s v k ω ∂μ) - C₁ * (∫ ω, ‖hDiff z ((k : ℤ) - (0 : ℕ)) ω‖ ^ 2 ∂μ) -
      C₂ * (∫ ω, ‖hDiff z ((k : ℤ) - (1 : ℕ)) ω‖ ^ 2 ∂μ) -
      C₃ * (∫ ω, ‖hDiff z ((k : ℤ) - (2 : ℕ)) ω‖ ^ 2 ∂μ) := fun k ↦ by
    have hi := fun j : ℕ ↦ int_hDiff_comp (· ^ 2) (by norm_num) hvr.integrable_diff_sq ((k : ℤ) - j)
    have a1 := int_add (hobj_int k) ((hvr.integrable_vUpsilon k).const_mul cΥ)
    have a2 := int_add a1 ((hi 0).const_mul C₁); have a3 := int_add a2 ((hi 1).const_mul C₂)
    simp_rw [Ψ, lyapunovSeq_eq_hDiff]
    rw [integral_add a3 ((hi 2).const_mul C₃), integral_add a2 ((hi 1).const_mul C₂),
      integral_add a1 ((hi 0).const_mul C₁),
      integral_add (hobj_int k) ((hvr.integrable_vUpsilon k).const_mul cΥ),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]; ring
  exact ⟨Φ_star, le_ciInf hlow, by
    simp_rw [hsplit]; simpa only [mul_zero, sub_zero] using
      (((hΨ_lim.sub ((hvr.estimator_conv (tendsto_integral_diff_sq_zero hsum)).1.const_mul cΥ)).sub
        ((tendsto_integral_hDiff_sq_zero hsum 0).const_mul C₁)).sub
        ((tendsto_integral_hDiff_sq_zero hsum 1).const_mul C₂)).sub
        ((tendsto_integral_hDiff_sq_zero hsum 2).const_mul C₃), hΨ_lim⟩

/-- **Lemma 4.3(3a)**: expected norm of the limiting subgradient vector `subgradBlock` vanishes. -/
theorem tendsto_integral_norm_subgradBlock_zero (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R) :
    Tendsto (fun k ↦ ∫ ω, ‖subgradBlock P sched z estX estY k ω‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨R, _, hz_le⟩ := hbdd
  obtain ⟨M, _, hce⟩ := exists_condExp_subgradBlock_le_of_isBounded hass41 hrun hvr
    (isBounded_range_of_norm_le fun p : ℕ × Ω ↦ hz_le p.1 p.2)
  set p := subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
  have hsum := (lyapunov_summable_diff_sq hass41 hrun hvr hobj_int hε hR_pos hθ).1
  have hd := tendsto_integral_hDiff_norm_zero hvr.integrable_diff hvr.integrable_diff_sq hsum
  have h0_lim : Tendsto (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) atTop (𝓝 0) :=
    ((hd 0).comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Function.comp_apply]; congr 1; ext ω
      simp only [hDiff, Nat.cast_zero, sub_zero, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
        histAt_natCast]
  refine squeeze_zero (g := fun k ↦ p * ((∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) +
      (∫ ω, ‖hDiff z ((k : ℤ) - (0 : ℕ)) ω‖ ∂μ) + (∫ ω, ‖hDiff z ((k : ℤ) - (1 : ℕ)) ω‖ ∂μ) +
      (∫ ω, ‖hDiff z ((k : ℤ) - (2 : ℕ)) ω‖ ∂μ)) + ∫ ω, vGamma s v k ω ∂μ)
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
      simpa only [add_zero, mul_zero] using ((((h0_lim.add (hd 0)).add (hd 1)).add
        (hd 2)).const_mul p).add (hvr.estimator_conv (tendsto_integral_diff_sq_zero hsum)).2)
  have ic : Integrable (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ | ℱ k]) μ := integrable_condExp
  have hi := fun j : ℤ ↦ int_hDiff_comp (fun x ↦ x) rfl hvr.integrable_diff j
  have a1 := int_add ic (hi k); have a2 := int_add a1 (hi ((k : ℤ) - 1))
  have a3 := int_add a2 (hi ((k : ℤ) - 2))
  have hle := integral_mono_ae integrable_condExp
    (int_add (a3.const_mul p) (hvr.integrable_vGamma k)) (by
      simpa only [hDiff, sub_sub, one_add_one_eq_two, show (2 : ℤ) + 1 = 3 by norm_num] using hce k)
  rw [integral_condExp (ℱ.le k), integral_add (a3.const_mul p) (hvr.integrable_vGamma k),
    integral_const_mul, integral_add a2 (hi ((k : ℤ) - 2)), integral_add a1 (hi ((k : ℤ) - 1)),
    integral_add ic (hi k), integral_condExp (ℱ.le k)] at hle
  simpa only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat] using hle

/-- **Lemma 4.3(3b)**: unconditional upper-Lebesgue convergence of `subgradDist` to `0`. -/
theorem tendsto_lintegral_subgradDist_zero (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R) :
    Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal (subgradDist P.fullObj (z (k + 1) ω)) ∂μ)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_integral_norm_subgradBlock_zero hass41 hrun hvr hobj_int hε hR_pos hθ hbdd))
    (fun _ ↦ bot_le) fun k ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_subgradBlock hass41 hrun hvr hbdd k)
    (ae_of_all _ fun _ ↦ norm_nonneg _)]
  exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (subgradDist_le_norm_subgradBlock hrun k ω)

/-- **Lemma 4.3(3c)**: Bochner-integral convergence `𝔼 dist(0, ∂Φ(z_{k+1})) → 0` when the
subgradient distance is `μ`-a.e. strongly measurable. -/
theorem tendsto_integral_subgradDist_zero (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hsm_dist : ∀ k, AEStronglyMeasurable (fun ω ↦ subgradDist P.fullObj (z (k + 1) ω)) μ) :
    Tendsto (fun k ↦ ∫ ω, subgradDist P.fullObj (z (k + 1) ω) ∂μ) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ subgradDist_nonneg _ _) (fun k ↦ by
    have hsub := integrable_norm_subgradBlock hass41 hrun hvr hbdd k
    exact integral_mono (hsub.mono' (hsm_dist k) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (subgradDist_nonneg _ _)]
      exact subgradDist_le_norm_subgradBlock hrun k ω))
      hsub fun ω ↦ subgradDist_le_norm_subgradBlock hrun k ω)
    (tendsto_integral_norm_subgradBlock_zero hass41 hrun hvr hobj_int hε hR_pos hθ hbdd)

private lemma ae_supermartingale_and_errors :
    ∀ᵐ ω ∂μ, Summable (fun k ↦ ‖z (k + 1) ω - z k ω‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖z (k + 1) ω - z k ω‖) atTop (𝓝 0) ∧ Summable (fun k ↦ vUpsilon s v k ω) ∧
      Summable (fun k ↦ errSq P sched z estX estY k ω) ∧
      ∃ ψ_lim : ℝ, P.phiLow ≤ ψ_lim ∧
        Tendsto (fun k ↦ (P.fullObj (z k ω)).toReal) atTop (𝓝 ψ_lim) := by
  have hsum := (lyapunov_summable_diff_sq hass41 hrun hvr hobj_int hε hR_pos hθ).1
  have ⟨hae_ds, hae_dl⟩ :=
    ae_summable_diff_sq_and_tendsto_zero hass41 hrun hvr hobj_int hε hR_pos hθ
  have hae_Υ := ae_summable_of_nonneg_of_summable_integral hvr.integrable_vUpsilon
    (fun k ↦ ae_of_all _ (vUpsilon_nonneg s v k)) (summable_integral_vUpsilon hvr hsum)
  have hae_err := ae_summable_of_nonneg_of_summable_integral hvr.integrable_err_sq
    (fun _ ↦ ae_of_all _ fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (summable_integral_err_sq hvr hsum)
  set Ψ := lyapunovSeq P sched L z s v V₁ V_Υ ρ ε; have hΨ_int := integrable_lyapunovSeq (L := L)
    (ε := ε) hvr hobj_int
  have hsm_conv := (supermartingale_convergence (ℱ := ℱ) (μ := μ)
    (X := fun k ω ↦ Ψ k ω - P.phiLow) (Y := fun _ _ ↦ 0)
    (fun k ↦ (adapted_lyapunovSeq hrun hvr k).sub stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const) (fun k ↦ int_sub (hΨ_int k) (integrable_const P.phiLow))
    (fun k ↦ ae_of_all _ fun ω ↦ sub_nonneg.mpr
      (phiLow_le_lyapunovSeq hass41.L_pos hvr.V₁_nonneg hvr.V_Υ_nonneg hvr.ρ_mem.1 hε.le hrun k ω))
    (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl) (fun k ↦ by
      filter_upwards [condExp_sub (hΨ_int (k + 1)) (integrable_const P.phiLow) (ℱ k),
        condExp_lyapunovSeq_le hass41 hrun hvr hobj_int hε hR_pos hθ k] with ω hωs hωm
      change μ[Ψ (k + 1) - fun _ ↦ P.phiLow | ℱ k] ω + 0 ≤ Ψ k ω - P.phiLow
      rw [hωs, Pi.sub_apply, condExp_const (ℱ.le k) P.phiLow]; linarith)).2
  filter_upwards [hae_ds, hae_dl, hae_Υ, hae_err, hsm_conv] with
    ω hds hdl hΥ herr ⟨x_lim, hx_nn, hX_lim⟩
  refine ⟨hds, hdl, hΥ, herr, x_lim + P.phiLow, by linarith, ?_⟩
  have hΨ_lim : Tendsto (fun k ↦ Ψ k ω) atTop (𝓝 (x_lim + P.phiLow)) := by
    simpa only [sub_add_cancel] using hX_lim.add (tendsto_const_nhds (x := P.phiLow))
  have hd := tendsto_hDiff_norm_zero_of_tendsto (fun m ↦ z m ω) hdl
  have hsub : Tendsto (fun k ↦ Ψ k ω - (P.fullObj (z k ω)).toReal) atTop (𝓝 0) := by
    simp_rw [Ψ, lyapunovSeq_eq_hDiff, add_assoc, add_sub_cancel_left]
    simpa only [hDiff, zero_pow two_ne_zero, mul_zero, add_zero] using
      (hΥ.tendsto_atTop_zero.const_mul _).add ((((hd 0).pow 2).const_mul _).add
        ((((hd 1).pow 2).const_mul _).add (((hd 2).pow 2).const_mul _)))
  simpa only [sub_sub_cancel, sub_zero] using hΨ_lim.sub hsub

omit hvr hobj_int hε hR_pos hθ in
private lemma tendsto_fullObj_and_zero_mem_at_omegaLimit {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ k ω, ‖P.fullGradHX (z (k + 1) ω).fst (z (k + 1) ω).snd -
        P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ≤
      M * ‖z (k + 1) ω - mkBlock (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖)
    {ω : Ω} {ψ_lim : ℝ} (hdl : Tendsto (fun k ↦ ‖z (k + 1) ω - z k ω‖) atTop (𝓝 0))
    (herr : Summable (fun k ↦ errSq P sched z estX estY k ω))
    (hobj_lim : Tendsto (fun k ↦ (P.fullObj (z k ω)).toReal) atTop (𝓝 ψ_lim))
    {zStar : BlockSpace Ex Ey} (hzStar : zStar ∈ TauCeti.omegaLimitSet (fun k ↦ z k ω)) :
    P.fullObj zStar ≠ ⊥ ∧ P.fullObj zStar ≠ ⊤ ∧ (P.fullObj zStar).toReal = ψ_lim ∧
      (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff P.fullObj zStar := by
  obtain ⟨σ₀, hσ₀_mono, hσ₀_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hzStar
  let τ : ℕ → ℕ := fun j ↦ σ₀ (j + 1); let kj : ℕ → ℕ := fun j ↦ τ j - 1
  have hτ_mono : StrictMono τ := fun _ _ h ↦ hσ₀_mono (Nat.add_lt_add_right h 1)
  have hkj_succ : ∀ j, kj j + 1 = τ j := fun j ↦
    Nat.sub_add_cancel (by have h : j + 1 ≤ σ₀ (j + 1) := hσ₀_mono.id_le (j + 1); dsimp [τ]; omega)
  have hτ_lim : Tendsto (fun j ↦ z (τ j) ω) atTop (𝓝 zStar) :=
    hσ₀_lim.comp (tendsto_add_atTop_nat 1)
  have hkj_top : Tendsto kj atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun j hj ↦ by
    have h : j ≤ τ j := hτ_mono.id_le j; dsimp only [kj]; omega⟩
  have hfull_top : P.fullObj zStar ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top ψ_lim)
    (lsc_le_of_tendsto_toReal (lsc_fullObj P) P.fullObj_ne_bot hτ_lim
      (fun j ↦ hrun_fullObj_ne_top hrun (τ j) ω) (hobj_lim.comp hτ_mono.tendsto_atTop))
  have hf_top : P.f zStar.fst ≠ ⊤ := fun hf ↦ hfull_top <| by
    rw [StandingAssumptions.fullObj_def, compositeObj_def, hf, EReal.top_add_coe,
      EReal.top_add_of_ne_bot (P.g_ne_bot _)]
  have hg_top : P.g zStar.snd ≠ ⊤ := fun hg ↦ hfull_top <| by
    rw [StandingAssumptions.fullObj_def, compositeObj_def, hg, EReal.add_top_of_ne_bot fun h ↦
      (EReal.add_eq_bot_iff.mp h).elim (P.f_ne_bot _) (EReal.coe_ne_bot _)]
  set xSeq : ℕ → Ex := fun m ↦ (z m ω).fst; set ySeq : ℕ → Ey := fun m ↦ (z m ω).snd
  have hsq0 : ∀ {u : ℕ → ℝ}, (∀ k, 0 ≤ u k) → (∀ k, (u k) ^ 2 ≤ errSq P sched z estX estY k ω) →
      Tendsto u atTop (𝓝 0) := fun {u} hnn hle ↦ by
    simpa only [Function.comp_def, Real.sqrt_sq (hnn _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp
        (squeeze_zero (fun _ ↦ sq_nonneg _) hle herr.tendsto_atTop_zero)
  have herrX0 := hsq0 (u := fun k ↦ ‖estX k ω - P.fullGradHX (extrapX sched xSeq k) (ySeq k)‖)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _))
  have herrY0 := hsq0 (u := fun k ↦ ‖estY k ω - P.fullGradHY (xSeq (k + 1)) (extrapY sched ySeq k)‖)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ le_add_of_nonneg_left (sq_nonneg _))
  have hzkj_lim : Tendsto (fun j ↦ z (kj j) ω) atTop (𝓝 zStar) := by
    have hdiff : Tendsto (fun j ↦ z (τ j) ω - z (kj j) ω) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        ((hdl.comp hkj_top).congr fun j ↦ by simp only [Function.comp_apply, hkj_succ])
    simpa only [sub_sub_cancel, sub_zero] using hτ_lim.sub hdiff
  have hcf := (WithLp.continuous_fst 2 Ex Ey).tendsto zStar
  have hcs := (WithLp.continuous_snd 2 Ex Ey).tendsto zStar
  have hx_lim := hcf.comp hτ_lim; have hy_lim := hcs.comp hτ_lim
  have hxk_lim := hcf.comp hzkj_lim; have hyk_lim := hcs.comp hzkj_lim
  have hdx := squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_fst_le_block (z (k + 1) ω - z k ω)) hdl
  have hdy := squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_snd_le_block (z (k + 1) ω - z k ω)) hdl
  have hu_lim := tendsto_extrap_of_tendsto hkj_top hxk_lim hdx (norm_extrapX_sub_le sched xSeq)
  have hv_lim := tendsto_extrap_of_tendsto hkj_top hyk_lim hdy (norm_extrapY_sub_le sched ySeq)
  have hgc := P.continuous_fullGradH.comp continuous_mkBlock
  have hestX_lim : Tendsto (fun j ↦ estX (kj j) ω) atTop (𝓝 (P.fullGradHX zStar.fst zStar.snd)) :=
    by simpa only [Function.comp_def, mkBlock_fst, mkBlock_snd, ySeq, sub_add_cancel, zero_add]
      using (tendsto_zero_iff_norm_tendsto_zero.mpr (herrX0.comp hkj_top)).add
        ((((WithLp.continuous_fst 2 Ex Ey).comp hgc).tendsto (zStar.fst, zStar.snd)).comp
          (hu_lim.prodMk_nhds hyk_lim))
  have hestY_lim : Tendsto (fun j ↦ estY (kj j) ω) atTop (𝓝 (P.fullGradHY zStar.fst zStar.snd)) :=
    by have he : Tendsto (fun j ↦ estY (kj j) ω - P.fullGradHY (xSeq (τ j))
          (extrapY sched ySeq (kj j))) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
            ((herrY0.comp hkj_top).congr fun j ↦ by simp only [Function.comp_apply, hkj_succ])
       simpa only [Function.comp_def, mkBlock_fst, mkBlock_snd, xSeq, sub_add_cancel, zero_add]
         using he.add ((((WithLp.continuous_snd 2 Ex Ey).comp hgc).tendsto
           (zStar.fst, zStar.snd)).comp (hx_lim.prodMk_nhds hv_lim))
  have hf_lim := tendsto_reg_toReal_of_opt (seq := xSeq) (fun k ↦ estX k ω) P.f_lsc P.f_ne_bot
    (fun j ↦ hrun.f_ne_top (τ j) ω) hf_top P.contDiff_ϕ₁.continuous P.η₁_nonneg P.lip_gradPhi₁
    P.bregmanDivergence_ϕ₁_eq sched.α₁_nonneg sched.α₂_nonneg sched.α₁seq_mem sched.α₂seq_mem
    hkj_top hx_lim hxk_lim hestX_lim hdx fun j ↦ by
      simpa only [Set.mem_ofPred_eq, xSeq, hkj_succ j, stibpalmXObj_def, proxLin] using
        hrun.x_opt (kj j) ω (Set.mem_univ zStar.fst)
  have hg_lim := tendsto_reg_toReal_of_opt (seq := ySeq) (fun k ↦ estY k ω) P.g_lsc P.g_ne_bot
    (fun j ↦ hrun.g_ne_top (τ j) ω) hg_top P.contDiff_ϕ₂.continuous P.η₂_nonneg P.lip_gradPhi₂
    P.bregmanDivergence_ϕ₂_eq sched.α₁_nonneg sched.α₂_nonneg sched.β₁seq_mem sched.β₂seq_mem
    hkj_top hy_lim hyk_lim hestY_lim hdy fun j ↦ by
      simpa only [Set.mem_ofPred_eq, ySeq, hkj_succ j, stibpalmYObj_def, proxLin] using
        hrun.y_opt (kj j) ω (Set.mem_univ zStar.snd)
  have hobj_subseq : Tendsto (fun j ↦ (P.fullObj (z (τ j) ω)).toReal) atTop
      (𝓝 (P.fullObj zStar).toReal) := by
    have h2 : (P.fullObj zStar).toReal = (P.f zStar.fst).toReal + P.fullH zStar.fst zStar.snd +
        (P.g zStar.snd).toReal := StandingAssumptions.fullObj_def P zStar ▸
      compositeObj_toReal (P.f_ne_bot _) hf_top (P.g_ne_bot _) hg_top
    simpa only [Function.comp_def, hrun_fullObj_toReal hrun, h2] using
      (hf_lim.add ((P.contDiff_fullH.continuous.tendsto zStar).comp hτ_lim)).add hg_lim
  have hsubg0 : Tendsto (fun k ↦ ‖subgradBlock P sched z estX estY k ω‖) atTop (𝓝 0) := by
    set N := max M L; set η := max P.η₁ P.η₂
    have hd := tendsto_hDiff_norm_zero_of_tendsto (fun m ↦ z m ω) hdl
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      ((norm_block_le_add _).trans_eq (by rw [subgradBlock_def, mkBlock_fst, mkBlock_snd])).trans
        (norm_subgradX_add_norm_subgradY_le hass41 hM_pos.le (hM k ω))) (by
      simpa only [Nat.cast_zero, sub_zero, Nat.cast_one, histAt_natCast, sub_sub,
        one_add_one_eq_two, mul_zero, add_zero] using
        ((((herrX0.add herrY0).add (hdl.const_mul (2 * (2 * N + η)))).add
        ((hd 0).const_mul (2 * (N * sched.γ₁ + sched.α₁)))).add
        ((hd 1).const_mul (2 * (N * sched.γ₂ + sched.α₂)))))
  exact ⟨P.fullObj_ne_bot zStar, hfull_top,
    tendsto_nhds_unique hobj_subseq (hobj_lim.comp hτ_mono.tendsto_atTop),
    VariationalAnalysis.mem_limitingSubdiff_of_tendsto (P.fullObj_ne_bot zStar) hfull_top
      (fun j ↦ hkj_succ j ▸ toDual_subgradBlock_mem_limitingSubdiff hrun (kj j) ω)
      hτ_lim hobj_subseq (tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Function.comp_def, LinearIsometryEquiv.norm_map] using hsubg0.comp hkj_top))⟩

/-- **Lemma 4.3(4a)**: almost surely `TauCeti.omegaLimitSet (fun k ↦ z k ω)` is nonempty and every
limit point `zStar ∈ Ω(ω)` is a finite-valued critical point (`0 ∈ limitingSubdiff P.fullObj zStar`,
`subgradDist P.fullObj zStar = 0`). -/
theorem ae_omegaLimitSet_nonempty_and_critical [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, (TauCeti.omegaLimitSet (fun k ↦ z k ω)).Nonempty ∧
      ∀ zStar ∈ TauCeti.omegaLimitSet (fun k ↦ z k ω),
        P.fullObj zStar ≠ ⊥ ∧ P.fullObj zStar ≠ ⊤ ∧
        (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff P.fullObj zStar ∧
        subgradDist P.fullObj zStar = 0 := by
  obtain ⟨R, hR, hz_le⟩ := hbdd
  obtain ⟨M, hM_pos, hM⟩ := exists_lipConst_fullGradHX_of_norm_le (P := P) (sched := sched) hR hz_le
  filter_upwards [ae_supermartingale_and_errors hass41 hrun hvr hobj_int hε hR_pos hθ] with
    ω ⟨_, hdl, _, herr, _, _, hobj_lim⟩
  refine ⟨PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded
    (isBounded_range_of_norm_le (hz_le · ω)),
    fun _ hz ↦ by obtain ⟨hb, ht, _, h0⟩ := tendsto_fullObj_and_zero_mem_at_omegaLimit hass41 hrun
                    hM_pos hM hdl herr hobj_lim hz
                  exact ⟨hb, ht, h0, subgradDist_eq_zero_of_zero_mem h0⟩⟩

/-- **Lemma 4.3(4b)**: for any random limit-point selection `zStar : Ω → BlockSpace Ex Ey` with
`zStar ω ∈ Ω(ω)` a.s., `𝔼 dist(0, ∂Φ(zStar)) = 0`. -/
theorem integral_subgradDist_eq_zero_of_ae_mem_omegaLimitSet
    [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R) {zStar : Ω → BlockSpace Ex Ey}
    (hzStar : ∀ᵐ ω ∂μ, zStar ω ∈ TauCeti.omegaLimitSet (fun k ↦ z k ω)) :
    ∫ ω, subgradDist P.fullObj (zStar ω) ∂μ = 0 := by
  rw [integral_congr_ae (show (fun ω ↦ subgradDist P.fullObj (zStar ω)) =ᵐ[μ] fun _ ↦ (0 : ℝ) by
      filter_upwards [ae_omegaLimitSet_nonempty_and_critical hass41 hrun hvr hobj_int hε hR_pos hθ
        hbdd, hzStar] with ω ⟨_, hcrit⟩ hmem; exact (hcrit (zStar ω) hmem).2.2.2), integral_zero]

/-- **Lemma 4.3(6)**: the ω-limit set `Ω(ω)` is almost surely compact and connected. -/
theorem ae_isCompact_and_isConnected_omegaLimitSet
    [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, IsCompact (TauCeti.omegaLimitSet (fun k ↦ z k ω)) ∧
      IsConnected (TauCeti.omegaLimitSet (fun k ↦ z k ω)) := by
  obtain ⟨R, _, hz_le⟩ := hbdd
  filter_upwards [(ae_summable_diff_sq_and_tendsto_zero hass41 hrun hvr hobj_int hε hR_pos hθ).2]
    with ω hdl
  have hω := isBounded_range_of_norm_le fun k ↦ hz_le k ω
  exact ⟨PaperLib.Optimization.isCompact_omegaLimitSet_of_isBounded hω,
    isConnected_omegaLimitSet_of_isBounded_of_tendsto_dist_zero hω (by simpa [dist_eq_norm])⟩

/-- **Lemma 4.3(7a)**: almost sure constancy of `P.fullObj` on `Ω(ω)` and dominated-convergence
identification of the expected limit value `∫ Ψ_lim = Φ_star`. -/
theorem ae_fullObj_const_on_omegaLimitSet_and_integral_eq
    [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R) :
    ∃ (Φ_star : ℝ) (Ψ_lim : Ω → ℝ), P.phiLow ≤ Φ_star ∧ Integrable Ψ_lim μ ∧
      Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ (P.fullObj (z k ω)).toReal) atTop (𝓝 (Ψ_lim ω)) ∧
        ∀ zStar ∈ TauCeti.omegaLimitSet (fun k ↦ z k ω), (P.fullObj zStar).toReal = Ψ_lim ω) ∧
      ∫ ω, Ψ_lim ω ∂μ = Φ_star := by
  obtain ⟨R, hR, hz_le⟩ := hbdd
  obtain ⟨Φ_star, hΦ_ge, hΦ_lim, _⟩ :=
    exists_tendsto_integral_fullObj hass41 hrun hvr hobj_int hε hR_pos hθ
  obtain ⟨M, hM_pos, hM⟩ := exists_lipConst_fullGradHX_of_norm_le (P := P) (sched := sched) hR hz_le
  let Ψ_lim : Ω → ℝ := fun ω ↦ limUnder atTop (fun k ↦ (P.fullObj (z k ω)).toReal)
  have hae_good := ae_supermartingale_and_errors hass41 hrun hvr hobj_int hε hR_pos hθ
  have hae_const : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ (P.fullObj (z k ω)).toReal) atTop (𝓝 (Ψ_lim ω)) ∧
      ∀ zStar ∈ TauCeti.omegaLimitSet (fun k ↦ z k ω), (P.fullObj zStar).toReal = Ψ_lim ω := by
    filter_upwards [hae_good] with ω ⟨_, hdl, _, herr, ψ_lim, _, hobj_lim⟩
    rw [show Ψ_lim ω = ψ_lim from hobj_lim.limUnder_eq]
    exact ⟨hobj_lim, fun zStar hzStar ↦
      (tendsto_fullObj_and_zero_mem_at_omegaLimit hass41 hrun hM_pos hM hdl herr hobj_lim
        hzStar).2.2.1⟩
  let G_sq : Ω → ℝ := fun ω ↦ ∑' k, errSq P sched z estX estY k ω
  have hG_int : Integrable G_sq μ :=
    integrable_tsum_of_nonneg_of_summable_integral hvr.integrable_err_sq
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (summable_integral_err_sq hvr
        (lyapunov_summable_diff_sq hass41 hrun hvr hobj_int hε hR_pos hθ).1)
  obtain ⟨x₀, hx₀⟩ := P.f_proper; obtain ⟨y₀, hy₀⟩ := P.g_proper
  set R₁ := (1 + 2 * sched.γ₁ + 2 * sched.γ₂) * R
  obtain ⟨B_H, hB_H⟩ := (isCompact_closedBall (0 : BlockSpace Ex Ey) R
    ).exists_bound_of_continuousOn P.contDiff_fullH.continuous.continuousOn
  obtain ⟨B_gH, hB_gH⟩ := (isCompact_closedBall (0 : BlockSpace Ex Ey) (R₁ + R)
    ).exists_bound_of_continuousOn P.continuous_fullGradH.continuousOn
  obtain ⟨B_b1, hB_b1⟩ := (isCompact_closedBall (0 : Ex) R).exists_bound_of_continuousOn
    (continuous_bregman P.contDiff_ϕ₁.continuous P.η₁_nonneg P.lip_gradPhi₁
      P.bregmanDivergence_ϕ₁_eq x₀).continuousOn
  obtain ⟨B_b2, hB_b2⟩ := (isCompact_closedBall (0 : Ey) R).exists_bound_of_continuousOn
    (continuous_bregman P.contDiff_ϕ₂.continuous P.η₂_nonneg P.lip_gradPhi₂
      P.bregmanDivergence_ϕ₂_eq y₀).continuousOn
  set D_x : ℝ := ‖x₀‖ + R; set D_y : ℝ := ‖y₀‖ + R; set C₁ : ℝ := D_x + D_y
  set C₀ : ℝ := |P.phiLow| + |(P.f x₀).toReal| + |(P.g y₀).toReal| + |B_H| + |B_b1| + |B_b2| +
      C₁ * (1 + |B_gH| + 2 * (sched.α₁ + sched.α₂) * R)
  have hbound_int := int_add (integrable_const C₀) (hG_int.const_mul C₁)
  have hgH : ∀ u v, ‖u‖ + ‖v‖ ≤ R₁ + R →
      ‖P.fullGradHX u v‖ ≤ |B_gH| ∧ ‖P.fullGradHY u v‖ ≤ |B_gH| := fun u v huv ↦ by
    have h := hB_gH (mkBlock u v) (mem_closedBall_zero <|
      (norm_block_le_add _).trans (by rwa [mkBlock_fst, mkBlock_snd]))
    rw [mkBlock_fst, mkBlock_snd] at h
    exact ⟨(le_trans (by simpa only [mkBlock_fst] using (norm_fst_le_block _).trans h)
      (le_abs_self _)), (le_trans (by simpa only [mkBlock_snd] using (norm_snd_le_block _).trans h)
      (le_abs_self _))⟩
  have hbound_ae : ∀ k, ∀ᵐ ω ∂μ, ‖(P.fullObj (z (k + 1) ω)).toReal‖ ≤ C₀ + C₁ * G_sq ω := fun k ↦ by
    filter_upwards [hae_good] with ω ⟨_, _, _, herr, _, _, _⟩
    set xSeq : ℕ → Ex := fun m ↦ (z m ω).fst; set ySeq : ℕ → Ey := fun m ↦ (z m ω).snd
    set gX := P.fullGradHX (extrapX sched xSeq k) (ySeq k)
    set gY := P.fullGradHY (xSeq (k + 1)) (extrapY sched ySeq k)
    have hlow : P.phiLow ≤ (P.fullObj (z (k + 1) ω)).toReal := by
      simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal
        (P.fullObj_bddBelow (z (k + 1) ω)) (EReal.coe_ne_bot _) (hrun_fullObj_ne_top hrun (k + 1) ω)
    have hreal_abs : ∀ {t b : ℝ}, ‖t‖ ≤ b → t ≤ |b| := fun h ↦
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h).trans (le_abs_self _))
    have huk := norm_extrap_le_of_norm_le sched.γ₁_nonneg sched.γ₂_nonneg
      (fun m ↦ (norm_fst_le_block _).trans (hz_le m ω)) (norm_extrapX_sub_le sched xSeq) k
    have hvk := norm_extrap_le_of_norm_le sched.γ₁_nonneg sched.γ₂_nonneg
      (fun m ↦ (norm_snd_le_block _).trans (hz_le m ω)) (norm_extrapY_sub_le sched ySeq) k
    have hf_le := reg_toReal_le_of_opt (G := P.f) (ϕ := P.ϕ₁) (seq := xSeq) (est := estX k ω)
      (gRef := gX) (x₀ := x₀) (a₁ := sched.α₁) (a₂ := sched.α₂) (B_g := B_gH) (B_b := B_b1)
      P.f_ne_bot (hrun.f_ne_top (k + 1) ω) hx₀ hR (fun m ↦ (norm_fst_le_block _).trans (hz_le m ω))
      (sched.α₁seq_mem k) (sched.α₂seq_mem k)
      ((mul_nonneg (half_pos P.θ₁_pos).le (sq_nonneg _)).trans (P.bregmanDivergence_ϕ₁_ge _ _))
      (hreal_abs (hB_b1 (xSeq k) (mem_closedBall_zero ((norm_fst_le_block _).trans (hz_le k ω)))))
      (hgH _ _ (add_le_add huk ((norm_snd_le_block _).trans (hz_le k ω)))).1 (by
        simpa only [Set.mem_ofPred_eq, xSeq, stibpalmXObj_def, proxLin] using
          hrun.x_opt k ω (Set.mem_univ x₀))
    have hg_le := reg_toReal_le_of_opt (G := P.g) (ϕ := P.ϕ₂) (seq := ySeq) (est := estY k ω)
      (gRef := gY) (x₀ := y₀) (a₁ := sched.α₁) (a₂ := sched.α₂) (B_g := B_gH) (B_b := B_b2)
      P.g_ne_bot (hrun.g_ne_top (k + 1) ω) hy₀ hR (fun m ↦ (norm_snd_le_block _).trans (hz_le m ω))
      (sched.β₁seq_mem k) (sched.β₂seq_mem k)
      ((mul_nonneg (half_pos P.θ₂_pos).le (sq_nonneg _)).trans (P.bregmanDivergence_ϕ₂_ge _ _))
      (hreal_abs (hB_b2 (ySeq k) (mem_closedBall_zero ((norm_snd_le_block _).trans (hz_le k ω)))))
      (hgH _ _ (by linarith [hvk, (norm_fst_le_block _).trans (hz_le (k + 1) ω)])).2 (by
        simpa only [Set.mem_ofPred_eq, ySeq, stibpalmYObj_def, proxLin] using
          hrun.y_opt k ω (Set.mem_univ y₀))
    have hH_le := hreal_abs (hB_H (z (k + 1) ω) (mem_closedBall_zero (hz_le (k + 1) ω)))
    have hobj_eq := hrun_fullObj_toReal hrun (k + 1) ω
    have hDx : 0 ≤ D_x := add_nonneg (norm_nonneg _) hR
    have hDy : 0 ≤ D_y := add_nonneg (norm_nonneg _) hR; have hC1_nn : 0 ≤ C₁ := add_nonneg hDx hDy
    have hG_nn : 0 ≤ G_sq ω := tsum_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsum_le := mul_le_mul_of_nonneg_left
      (herr.le_tsum k fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hC1_nn
    rw [Real.norm_eq_abs, abs_le]; refine ⟨by
      have hB : 0 ≤ 1 + |B_gH| + 2 * (sched.α₁ + sched.α₂) * R := by
        nlinarith [sched.α₁_nonneg, sched.α₂_nonneg, abs_nonneg B_gH]
      dsimp only [C₀]; linarith [mul_nonneg hC1_nn hB, mul_nonneg hC1_nn hG_nn, neg_abs_le P.phiLow,
        abs_nonneg (P.f x₀).toReal, abs_nonneg (P.g y₀).toReal, abs_nonneg B_H, abs_nonneg B_b1,
        abs_nonneg B_b2], by
      dsimp only [C₀, C₁, errSq] at hsum_le ⊢
      nlinarith [sq_nonneg ‖estX k ω - gX‖, sq_nonneg ‖estY k ω - gY‖,
        le_abs_self (P.f x₀).toReal, le_abs_self (P.g y₀).toReal, abs_nonneg P.phiLow]⟩
  exact ⟨Φ_star, Ψ_lim, hΦ_ge, hbound_int.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hobj_int k).aestronglyMeasurable)
      (hae_const.mono fun _ hω ↦ hω.1))
    (by filter_upwards [hae_const, ae_all_iff.mpr hbound_ae] with ω hω hall
        exact le_of_tendsto ((hω.1.comp (tendsto_add_atTop_nat 1)).norm)
          (Eventually.of_forall hall)),
    hΦ_lim, hae_const, tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
      (fun ω ↦ C₀ + C₁ * G_sq ω) (fun k ↦ (hobj_int (k + 1)).aestronglyMeasurable) hbound_int
      hbound_ae (hae_const.mono fun ω hω ↦ hω.1.comp (tendsto_add_atTop_nat 1)))
      (hΦ_lim.comp (tendsto_add_atTop_nat 1))⟩

/-- **Lemma 4.3(7b)**: for any random limit-point selection `zStar : Ω → BlockSpace Ex Ey` with
`zStar ω ∈ Ω(ω)` a.s., `𝔼 Φ(zStar) = Φ_star`. -/
theorem integral_fullObj_eq_of_ae_mem_omegaLimitSet
    [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    {Φ_star : ℝ} (hΦ_lim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star))
    {zStar : Ω → BlockSpace Ex Ey}
    (hzStar : ∀ᵐ ω ∂μ, zStar ω ∈ TauCeti.omegaLimitSet (fun k ↦ z k ω)) :
    ∫ ω, (P.fullObj (zStar ω)).toReal ∂μ = Φ_star := by
  obtain ⟨Φ', Ψ_lim, _, _, hΦ'_lim, hae_const, hint_eq⟩ :=
    ae_fullObj_const_on_omegaLimitSet_and_integral_eq hass41 hrun hvr hobj_int hε hR_pos hθ hbdd
  rw [integral_congr_ae (show (fun ω ↦ (P.fullObj (zStar ω)).toReal) =ᵐ[μ] Ψ_lim by
      filter_upwards [hae_const, hzStar] with ω hω hmem; exact hω.2 (zStar ω) hmem),
    hint_eq, tendsto_nhds_unique hΦ'_lim hΦ_lim]

/-- **Lemma 4.3**: combined summary of all seven asymptotic and limit-point
properties of a uniformly bounded STiBPALM sequence with a variance-reduced gradient estimator. -/
theorem lemma43_limit_points [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R) :
    ∃ Φ_star : ℝ, P.phiLow ≤ Φ_star ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ ‖z (k + 1) ω - z k ω‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖z (k + 1) ω - z k ω‖) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star) ∧
      Tendsto (fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ) atTop (𝓝 Φ_star) ∧
      Tendsto (fun k ↦ ∫ ω, ‖subgradBlock P sched z estX estY k ω‖ ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal (subgradDist P.fullObj (z (k + 1) ω)) ∂μ)
        atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, (TauCeti.omegaLimitSet (fun k ↦ z k ω)).Nonempty ∧
        ∀ zStar ∈ TauCeti.omegaLimitSet (fun k ↦ z k ω),
          P.fullObj zStar ≠ ⊥ ∧ P.fullObj zStar ≠ ⊤ ∧
          (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff P.fullObj zStar ∧
          subgradDist P.fullObj zStar = 0) ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun k ↦ Metric.infDist (z k ω) (TauCeti.omegaLimitSet (fun m ↦ z m ω))) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, IsCompact (TauCeti.omegaLimitSet (fun k ↦ z k ω)) ∧
        IsConnected (TauCeti.omegaLimitSet (fun k ↦ z k ω))) ∧
      (∀ zStar : Ω → BlockSpace Ex Ey,
        (∀ᵐ ω ∂μ, zStar ω ∈ TauCeti.omegaLimitSet (fun k ↦ z k ω)) →
        ∫ ω, subgradDist P.fullObj (zStar ω) ∂μ = 0 ∧
        ∫ ω, (P.fullObj (zStar ω)).toReal ∂μ = Φ_star) := by
  obtain ⟨Φ_star, hΦ_ge, hΦ_lim, hΨ_lim⟩ :=
    exists_tendsto_integral_fullObj hass41 hrun hvr hobj_int hε hR_pos hθ
  have ⟨h1a, h1b⟩ := ae_summable_diff_sq_and_tendsto_zero hass41 hrun hvr hobj_int hε hR_pos hθ
  exact ⟨Φ_star, hΦ_ge, h1a, h1b, hΦ_lim, hΨ_lim,
    tendsto_integral_norm_subgradBlock_zero hass41 hrun hvr hobj_int hε hR_pos hθ hbdd,
    tendsto_lintegral_subgradDist_zero hass41 hrun hvr hobj_int hε hR_pos hθ hbdd,
    ae_omegaLimitSet_nonempty_and_critical hass41 hrun hvr hobj_int hε hR_pos hθ hbdd,
    ae_tendsto_infDist_omegaLimitSet_zero hbdd,
    ae_isCompact_and_isConnected_omegaLimitSet hass41 hrun hvr hobj_int hε hR_pos hθ hbdd,
    fun _ hz ↦ ⟨integral_subgradDist_eq_zero_of_ae_mem_omegaLimitSet hass41 hrun hvr hobj_int hε
      hR_pos hθ hbdd hz, integral_fullObj_eq_of_ae_mem_omegaLimitSet hass41 hrun hvr hobj_int hε
      hR_pos hθ hbdd hΦ_lim hz⟩⟩

end Lemma43Main

/-! ### 2. Repaired Lemma 4.4 (Expectation Kurdyka–Łojasiewicz Inequality) -/

/-- **Expectation Kurdyka–Łojasiewicz property (`ϑ ∈ [0, 1)`)**: there exist `m`, `a > 0`, and
nondecreasing `Φ_seq → Φ_star` bounded by `Φ_star` after `m` such that for all `k > m` with
`Φ_seq k < 𝔼 Φ(z_k)` and integrable `ξ(ω) ∈ ∂Φ(z_k(ω))`, `1 ≤ φ'(𝔼 Φ(z_k) - Φ_seq k) * 𝔼 ‖ξ‖`. -/
def HasExpectationKLExponent (P : StandingAssumptions n Ex Ey) (μ : Measure Ω)
    (z : ℕ → Ω → BlockSpace Ex Ey) (Φ_star ϑ : ℝ) : Prop :=
  ϑ ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ (m : ℕ) (a : ℝ) (Φ_seq : ℕ → ℝ),
    0 < a ∧ Monotone Φ_seq ∧ Tendsto Φ_seq atTop (𝓝 Φ_star) ∧ (∀ k > m, Φ_seq k ≤ Φ_star) ∧
    (∀ k > m, Φ_seq k < ∫ ω, (P.fullObj (z k ω)).toReal ∂μ → ∀ ξ : Ω → BlockSpace Ex Ey,
      (∀ ω, InnerProductSpace.toDual ℝ (BlockSpace Ex Ey) (ξ ω) ∈
        VariationalAnalysis.limitingSubdiff P.fullObj (z k ω)) →
      Integrable (fun ω ↦ ‖ξ ω‖) μ → 1 ≤ deriv (TauCeti.lojasiewiczProfile a ϑ)
        ((∫ ω, (P.fullObj (z k ω)).toReal ∂μ) - Φ_seq k) * (∫ ω, ‖ξ ω‖ ∂μ))

theorem hasExpectationKLExponent_def (P : StandingAssumptions n Ex Ey) (μ : Measure Ω)
    (z : ℕ → Ω → BlockSpace Ex Ey) (Φ_star ϑ : ℝ) :
    HasExpectationKLExponent P μ z Φ_star ϑ =
      (ϑ ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ (m : ℕ) (a : ℝ) (Φ_seq : ℕ → ℝ),
        0 < a ∧ Monotone Φ_seq ∧ Tendsto Φ_seq atTop (𝓝 Φ_star) ∧ (∀ k > m, Φ_seq k ≤ Φ_star) ∧
        (∀ k > m, Φ_seq k < ∫ ω, (P.fullObj (z k ω)).toReal ∂μ → ∀ ξ : Ω → BlockSpace Ex Ey,
          (∀ ω, InnerProductSpace.toDual ℝ (BlockSpace Ex Ey) (ξ ω) ∈
            VariationalAnalysis.limitingSubdiff P.fullObj (z k ω)) →
          Integrable (fun ω ↦ ‖ξ ω‖) μ → 1 ≤ deriv (TauCeti.lojasiewiczProfile a ϑ)
            ((∫ ω, (P.fullObj (z k ω)).toReal ∂μ) - Φ_seq k) * (∫ ω, ‖ξ ω‖ ∂μ))) := by rfl

@[simp, grind =]
theorem hasExpectationKLExponent_iff {P : StandingAssumptions n Ex Ey} {μ : Measure Ω}
    {z : ℕ → Ω → BlockSpace Ex Ey} {Φ_star ϑ : ℝ} :
    HasExpectationKLExponent P μ z Φ_star ϑ ↔
      ϑ ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ (m : ℕ) (a : ℝ) (Φ_seq : ℕ → ℝ),
        0 < a ∧ Monotone Φ_seq ∧ Tendsto Φ_seq atTop (𝓝 Φ_star) ∧ (∀ k > m, Φ_seq k ≤ Φ_star) ∧
        (∀ k > m, Φ_seq k < ∫ ω, (P.fullObj (z k ω)).toReal ∂μ → ∀ ξ : Ω → BlockSpace Ex Ey,
          (∀ ω, InnerProductSpace.toDual ℝ (BlockSpace Ex Ey) (ξ ω) ∈
            VariationalAnalysis.limitingSubdiff P.fullObj (z k ω)) →
          Integrable (fun ω ↦ ‖ξ ω‖) μ → 1 ≤ deriv (TauCeti.lojasiewiczProfile a ϑ)
            ((∫ ω, (P.fullObj (z k ω)).toReal ∂μ) - Φ_seq k) * (∫ ω, ‖ξ ω‖ ∂μ)) := Iff.rfl

/-- Monotonicity of `HasExpectationKLExponent` in `0 ≤ ϑ₁ ≤ ϑ₂ < 1` when `𝔼 Φ(z_k) → Φ_star`. -/
theorem HasExpectationKLExponent.mono_exponent {P : StandingAssumptions n Ex Ey} {μ : Measure Ω}
    {z : ℕ → Ω → BlockSpace Ex Ey} {Φ_star ϑ₁ ϑ₂ : ℝ}
    (h : HasExpectationKLExponent P μ z Φ_star ϑ₁) (hle : ϑ₁ ≤ ϑ₂) (hlt : ϑ₂ < 1)
    (hlim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star)) :
    HasExpectationKLExponent P μ z Φ_star ϑ₂ := by
  rw [hasExpectationKLExponent_iff] at h ⊢
  rcases h with ⟨hϑ₁, m, a, Φ_seq, ha, hmono, hΦ_lim, hΦ_le, hkl⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((by simpa only [sub_self] using hlim.sub hΦ_lim :
    Tendsto (fun k ↦ (∫ ω, (P.fullObj (z k ω)).toReal ∂μ) - Φ_seq k) atTop (𝓝 0))).eventually
      (Iio_mem_nhds zero_lt_one))
  refine ⟨⟨hϑ₁.1.trans hle, hlt⟩, max m N, a, Φ_seq, ha, hmono, hΦ_lim,
    fun k hk ↦ hΦ_le k (lt_of_le_of_lt (le_max_left m N) hk), fun k hk hlt_k ξ hξ hξ_int ↦ ?_⟩
  have hr_pos : 0 < (∫ ω, (P.fullObj (z k ω)).toReal ∂μ) - Φ_seq k := sub_pos.mpr hlt_k
  have h1 := hkl k (lt_of_le_of_lt (le_max_left m N) hk) hlt_k ξ hξ hξ_int
  rw [TauCeti.deriv_lojasiewiczProfile hϑ₁.2 hr_pos] at h1
  rw [TauCeti.deriv_lojasiewiczProfile hlt hr_pos]
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr_pos
      (hN k (lt_of_le_of_lt (le_max_right m N) hk).le).le (by linarith)) ha.le)
    (integral_nonneg fun _ ↦ norm_nonneg _))

/-- Reduction of any expectation KŁ exponent `ϑ ∈ [0, 1/2]` to exponent `1/2`. -/
theorem HasExpectationKLExponent.to_exponent_half {P : StandingAssumptions n Ex Ey} {μ : Measure Ω}
    {z : ℕ → Ω → BlockSpace Ex Ey} {Φ_star ϑ : ℝ}
    (h : HasExpectationKLExponent P μ z Φ_star ϑ) (hle : ϑ ≤ 1 / 2)
    (hlim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star)) :
    HasExpectationKLExponent P μ z Φ_star (1 / 2) := h.mono_exponent hle (by norm_num) hlim

private lemma uniform_kl_exponent_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {K : Set E} {c_star ϑ : ℝ} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hconst : ∀ z ∈ K, (φ z).toReal = c_star) (hkl : ∀ z ∈ K, HasKLExponentAt φ z ϑ) :
    ϑ ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ (V : Set E) (η C : ℝ), IsOpen V ∧ K ⊆ V ∧ 0 < η ∧ 0 < C ∧
      ∀ x ∈ V, φ x ≠ ⊥ → φ x ≠ ⊤ → (φ x).toReal ∈ Set.Ioo c_star (c_star + η) →
        ∀ ξ ∈ VariationalAnalysis.limitingSubdiff φ x, ((φ x).toReal - c_star) ^ ϑ ≤ C * ‖ξ‖ := by
  obtain ⟨z₀, hz₀⟩ := hK_ne
  have hloc : ∀ z ∈ K, ∃ (U : Set E) (η C : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < η ∧ 0 < C ∧
      ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ → (φ x).toReal ∈ Set.Ioo c_star (c_star + η) →
        ∀ ξ ∈ VariationalAnalysis.limitingSubdiff φ x, ((φ x).toReal - c_star) ^ ϑ ≤ C * ‖ξ‖ :=
    fun z hz ↦ by
      obtain ⟨_, _, _, U₀, hU₀, η, hη, C, hC, hb⟩ :=
        hasKLExponentAt_iff_exists_rpow_le_norm.mp (hkl z hz)
      obtain ⟨U, hUU₀, hUo, hzU⟩ := mem_nhds_iff.mp hU₀
      exact ⟨U, η, C, hUo, hzU, hη, hC, fun x hx hbot htop hval ξ hξ ↦ by
        rw [← hconst z hz] at hval ⊢; exact hb x (hUU₀ hx) hbot htop hval ξ hξ⟩
  choose U η C hU_open hzU hη_pos hC_pos hbound using hloc
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover (fun z : K ↦ U z.1 z.2)
    (fun z ↦ hU_open z.1 z.2) (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU z hz⟩)
  have hF_ne : F.Nonempty := let ⟨w, hwF, _⟩ := Set.mem_iUnion₂.mp (hF_cov hz₀); ⟨w, hwF⟩
  refine ⟨(hasKLExponentAt_iff.mp (hkl z₀ hz₀)).1, ⋃ z ∈ F, U z.1 z.2,
    F.inf' hF_ne (fun z ↦ η z.1 z.2), F.sup' hF_ne (fun z ↦ C z.1 z.2),
    isOpen_biUnion fun z _ ↦ hU_open z.1 z.2, hF_cov,
    (Finset.lt_inf'_iff hF_ne).mpr fun z _ ↦ hη_pos z.1 z.2,
    (Finset.lt_sup'_iff hF_ne).mpr ⟨hF_ne.choose, hF_ne.choose_spec, hC_pos _ _⟩,
    fun x hx hbot htop hval ξ hξ ↦ ?_⟩
  obtain ⟨z, hzF, hxU⟩ := Set.mem_iUnion₂.mp hx
  exact (hbound z.1 z.2 x hxU hbot htop ⟨hval.1,
    lt_of_lt_of_le hval.2 (add_le_add le_rfl (Finset.inf'_le (f := fun w : K ↦ η w.1 w.2) hzF))⟩
    ξ hξ).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (f := fun w : K ↦ C w.1 w.2) hzF) (norm_nonneg ξ))

section FiniteSpace
variable [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey] [IsProbabilityMeasure μ] {ϑ : ℝ}
  (hass41 : Assumption41 P z L) (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
  (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
  (hobj_int : ∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ) (hε : 0 < ε)
  (hR_pos : 0 < 10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2))
  (hθ : L + 2 * sched.α₁ + 2 * sched.α₂ +
    2 * Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) + 6 * ε <
    min P.θ₁ P.θ₂) (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
include hass41 hrun hvr hobj_int hε hR_pos hθ hbdd

/-- **Repaired Lemma 4.4 on finite probability spaces**: under Lemma 4.3,
pointwise KŁ exponent `ϑ` on every positive-probability limit set yields `HasExpectationKLExponent`
unconditionally (with constant reference sequence `Φ_seq k = Φ_star`). -/
theorem hasExpectationKLExponent_of_fintype [Finite Ω] [MeasurableSingletonClass Ω]
    {Φ_star : ℝ} (hΦ_lim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star))
    (hkl : ∀ ω, μ {ω} ≠ 0 → ∀ zStar ∈ TauCeti.omegaLimitSet (fun k ↦ z k ω),
      HasKLExponentAt P.fullObj zStar ϑ) :
    HasExpectationKLExponent P μ z Φ_star ϑ := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨Φ', Ψ_lim, _, hΨ_int, hΦ'_lim, hae_const, hint_eq⟩ :=
    ae_fullObj_const_on_omegaLimitSet_and_integral_eq hass41 hrun hvr hobj_int hε hR_pos hθ hbdd
  obtain ⟨R, _, hz_le⟩ := hbdd
  have hΦ_eq : Φ' = Φ_star := tendsto_nhds_unique hΦ'_lim hΦ_lim; subst hΦ_eq
  have hae_pos : ∀ {Q : Ω → Prop}, (∀ᵐ ω ∂μ, Q ω) → ∀ ω, μ {ω} ≠ 0 → Q ω := fun hQ ω hω ↦
    by_contra fun hnot ↦ hω (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp hQ))
  let S : Finset Ω := Finset.univ.filter (fun ω ↦ μ {ω} ≠ 0)
  have hS_ne : S.Nonempty := by_contra fun hSe ↦ one_ne_zero <| (measure_univ (μ := μ)).symm.trans
    (by rw [show (Set.univ : Set Ω) = ⋃ ω ∈ (Finset.univ : Finset Ω), {ω} by ext; simp,
          measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
            (fun _ _ ↦ measurableSet_singleton _)]
        exact Finset.sum_eq_zero fun ω _ ↦ by_contra fun hne ↦
          hSe ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
  have hreal_pos : ∀ ω ∈ S, 0 < μ.real {ω} := fun ω hω ↦
    Measure.real_def .. ▸ ENNReal.toReal_pos (Finset.mem_filter.mp hω).2 (measure_ne_top μ {ω})
  have hint_S : ∀ f : Ω → ℝ, Integrable f μ → ∫ ω, f ω ∂μ = ∑ ω ∈ S, μ.real {ω} * f ω :=
    fun f hf ↦ (integral_fintype hf).trans <| (by simp only [smul_eq_mul] :
      (∑ ω, μ.real {ω} • f ω) = ∑ ω, μ.real {ω} * f ω).trans <| (Finset.sum_subset
        (Finset.filter_subset _ _) fun ω _ hnot ↦ by
          have h0 : μ {ω} = 0 :=
            by_contra fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [Measure.real_def, h0]).symm
  have hper_ω : ∀ ω ∈ S, ϑ ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ k > N, Ψ_lim ω < (P.fullObj (z k ω)).toReal →
        ∀ ξ ∈ VariationalAnalysis.limitingSubdiff P.fullObj (z k ω),
          ((P.fullObj (z k ω)).toReal - Ψ_lim ω) ^ ϑ ≤ C * ‖ξ‖ := fun ω hω ↦ by
    have hμω := (Finset.mem_filter.mp hω).2; have hconst_ω := hae_pos hae_const ω hμω
    have hω_bdd := isBounded_range_of_norm_le fun k ↦ hz_le k ω
    have hK_comp := PaperLib.Optimization.isCompact_omegaLimitSet_of_isBounded hω_bdd
    have hK_ne := PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hω_bdd
    obtain ⟨hϑ, V, η, C, hV_open, hKV, hη_pos, hC_pos, hV_kl⟩ :=
      uniform_kl_exponent_of_isCompact hK_comp hK_ne hconst_ω.2 (hkl ω hμω)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_comp.exists_thickening_subset_open hV_open hKV
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hω_bdd).eventually
        (Iio_mem_nhds hδ_pos)).and (hconst_ω.1.eventually
          (Iio_mem_nhds (by linarith : Ψ_lim ω < Ψ_lim ω + η))))
    exact ⟨hϑ, N, C, hC_pos, fun k hk hgt ξ hξ ↦
      hV_kl (z k ω) (hδ_sub ((Metric.mem_thickening_iff_infDist_lt hK_ne).mpr (hN k hk.le).1))
        (P.fullObj_ne_bot _) (hrun_fullObj_ne_top hrun k ω) ⟨hgt, (hN k hk.le).2⟩ ξ hξ⟩
  have hϑ := (hper_ω hS_ne.choose hS_ne.choose_spec).1
  choose N C hC_pos hkl_ω using fun ω (hω : ω ∈ S) ↦ (hper_ω ω hω).2
  let m : ℕ := S.sup' hS_ne fun ω ↦ if hω : ω ∈ S then N ω hω else 0
  let C_max : ℝ := S.sup' hS_ne fun ω ↦ if hω : ω ∈ S then C ω hω else 1
  let p_min : ℝ := S.inf' hS_ne fun ω ↦ μ.real {ω}; let a : ℝ := p_min ^ (ϑ - 1) * C_max
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff hS_ne).mpr hreal_pos
  have hC_max_pos : 0 < C_max := (Finset.lt_sup'_iff hS_ne).mpr
    ⟨hS_ne.choose, hS_ne.choose_spec, by simp [hS_ne.choose_spec, hC_pos]⟩
  have ha_pos : 0 < a := mul_pos (Real.rpow_pos_of_pos hp_min_pos _) hC_max_pos
  rw [hasExpectationKLExponent_iff]
  refine ⟨hϑ, m, a, fun _ ↦ Φ', ha_pos, monotone_const, tendsto_const_nhds,
    fun _ _ ↦ le_rfl, fun k hk hlt_k ξ hξ hξ_int ↦ ?_⟩
  set r := (∫ ω, (P.fullObj (z k ω)).toReal ∂μ) - Φ'; have hr_pos : 0 < r := sub_pos.mpr hlt_k
  rw [TauCeti.deriv_lojasiewiczProfile hϑ.2 hr_pos, Real.rpow_neg hr_pos.le]
  have hrϑ_pos : 0 < r ^ ϑ := Real.rpow_pos_of_pos hr_pos ϑ
  suffices hrpow_le : r ^ ϑ ≤ a * (∫ ω, ‖ξ ω‖ ∂μ) by
    have := mul_le_mul_of_nonneg_left hrpow_le (inv_pos.mpr hrϑ_pos).le
    rw [inv_mul_cancel₀ hrϑ_pos.ne'] at this; linarith
  let P_pos : Finset Ω := S.filter (fun ω ↦ Ψ_lim ω < (P.fullObj (z k ω)).toReal)
  have hr_le_Ppos : r ≤ ∑ ω ∈ P_pos, μ.real {ω} * ((P.fullObj (z k ω)).toReal - Ψ_lim ω) := by
    have hr_eq : r = ∑ ω ∈ S, μ.real {ω} * ((P.fullObj (z k ω)).toReal - Ψ_lim ω) := by
      dsimp only [r]; rw [hint_S _ (hobj_int k), ← hint_eq, hint_S _ hΨ_int,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hr_eq, ← Finset.sum_filter_add_sum_filter_not S
      (fun ω ↦ Ψ_lim ω < (P.fullObj (z k ω)).toReal)]
    linarith [Finset.sum_nonpos (s := S.filter (fun ω ↦ ¬ Ψ_lim ω < (P.fullObj (z k ω)).toReal))
      (f := fun ω ↦ μ.real {ω} * ((P.fullObj (z k ω)).toReal - Ψ_lim ω)) fun ω hω ↦
        mul_nonpos_of_nonneg_of_nonpos (hreal_pos ω (Finset.mem_filter.mp hω).1).le
          (sub_nonpos.mpr (not_lt.mp (Finset.mem_filter.mp hω).2))]
  have hterm_kl : ∀ ω ∈ P_pos, ((P.fullObj (z k ω)).toReal - Ψ_lim ω) ^ ϑ ≤ C_max * ‖ξ ω‖ := by
    intro ω hω; obtain ⟨hωS, hω_gt⟩ := Finset.mem_filter.mp hω
    have h1 := hkl_ω ω hωS k (lt_of_le_of_lt (by
      simpa only [hωS, ↓reduceDIte] using
        Finset.le_sup' (f := fun ω' ↦ if h : ω' ∈ S then N ω' h else 0) hωS) hk) hω_gt
      (InnerProductSpace.toDual ℝ (BlockSpace Ex Ey) (ξ ω)) (hξ ω)
    rw [LinearIsometryEquiv.norm_map] at h1; exact h1.trans (mul_le_mul_of_nonneg_right (by
      simpa only [hωS, ↓reduceDIte] using
        Finset.le_sup' (f := fun ω' ↦ if h : ω' ∈ S then C ω' h else 1) hωS) (norm_nonneg _))
  rw [hint_S _ hξ_int]
  by_cases hϑ0 : ϑ = 0
  · subst hϑ0
    obtain ⟨ω₀, hω₀⟩ : P_pos.Nonempty := by_contra fun hPe ↦ by
      rw [Finset.not_nonempty_iff_eq_empty.mp hPe, Finset.sum_empty] at hr_le_Ppos; linarith
    have hω₀S := (Finset.mem_filter.mp hω₀).1
    have hstep1 := mul_le_mul (Finset.inf'_le (f := fun ω' ↦ μ.real {ω'}) hω₀S)
      (by simpa only [Real.rpow_zero] using hterm_kl ω₀ hω₀) zero_le_one (hreal_pos ω₀ hω₀S).le
    have hstep3 := mul_le_mul_of_nonneg_left
      ((show p_min ≤ C_max * (μ.real {ω₀} * ‖ξ ω₀‖) by linarith).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun ω ↦ μ.real {ω} * ‖ξ ω‖)
          (fun ω hω ↦ mul_nonneg (hreal_pos ω hω).le (norm_nonneg _)) hω₀S) hC_max_pos.le))
      (inv_pos.mpr hp_min_pos).le
    rw [Real.rpow_zero, show a = p_min⁻¹ * C_max by dsimp only [a]; simp [Real.rpow_neg_one]]
    rw [inv_mul_cancel₀ hp_min_pos.ne'] at hstep3; linarith
  · calc r ^ ϑ
        ≤ (∑ ω ∈ P_pos, μ.real {ω} * ((P.fullObj (z k ω)).toReal - Ψ_lim ω)) ^ ϑ :=
          Real.rpow_le_rpow hr_pos.le hr_le_Ppos hϑ.1
      _ ≤ ∑ ω ∈ P_pos, (μ.real {ω} * ((P.fullObj (z k ω)).toReal - Ψ_lim ω)) ^ ϑ :=
          rpow_sum_le_sum_rpow (lt_of_le_of_ne hϑ.1 (Ne.symm hϑ0)) hϑ.2.le P_pos fun ω hω ↦
            mul_nonneg (hreal_pos ω (Finset.mem_filter.mp hω).1).le
              (sub_pos.mpr (Finset.mem_filter.mp hω).2).le
      _ ≤ ∑ ω ∈ P_pos, a * (μ.real {ω} * ‖ξ ω‖) := Finset.sum_le_sum fun ω hω ↦ by
          have hωS := (Finset.mem_filter.mp hω).1; have hp_pos := hreal_pos ω hωS
          have hd_pos : 0 < (P.fullObj (z k ω)).toReal - Ψ_lim ω :=
            sub_pos.mpr (Finset.mem_filter.mp hω).2
          have hp_split : (μ.real {ω}) ^ ϑ = (μ.real {ω}) ^ (ϑ - 1) * μ.real {ω} := by
            conv_lhs => rw [show ϑ = (ϑ - 1) + 1 by ring, Real.rpow_add hp_pos, Real.rpow_one]
          rw [Real.mul_rpow hp_pos.le hd_pos.le, hp_split]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hp_min_pos
            (Finset.inf'_le (f := fun ω' ↦ μ.real {ω'}) hωS) (by linarith [hϑ.2])) hp_pos.le)
            (hterm_kl ω hω) (Real.rpow_nonneg hd_pos.le _)
            (mul_nonneg (Real.rpow_nonneg hp_min_pos.le _) hp_pos.le)).trans_eq
            (by dsimp only [a]; ring)
      _ = a * ∑ ω ∈ P_pos, μ.real {ω} * ‖ξ ω‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ a * ∑ ω ∈ S, μ.real {ω} * ‖ξ ω‖ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun ω hω _ ↦ mul_nonneg (hreal_pos ω hω).le (norm_nonneg _)) ha_pos.le

/-- **Repaired Lemma 4.4 on deterministic (subsingleton) probability spaces**:
immediate specialization of `hasExpectationKLExponent_of_fintype` to `[Subsingleton Ω]`. -/
theorem hasExpectationKLExponent_of_subsingleton [Subsingleton Ω]
    {Φ_star : ℝ} (hΦ_lim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star))
    (hkl : ∀ ω, ∀ zStar ∈ TauCeti.omegaLimitSet (fun k ↦ z k ω),
      HasKLExponentAt P.fullObj zStar ϑ) :
    HasExpectationKLExponent P μ z Φ_star ϑ :=
  let _ : MeasurableSingletonClass Ω := ⟨fun ω ↦
    (show ({ω} : Set Ω) = Set.univ by ext ω'; simp [Subsingleton.elim ω' ω]) ▸ MeasurableSet.univ⟩
  hasExpectationKLExponent_of_fintype hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΦ_lim
    (fun ω _ ↦ hkl ω)

end FiniteSpace

end Lemma43

end Papers.arxiv_2307_05287
