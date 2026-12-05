module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Hao Sun, Liang Ding,
   Dacheng Tao, "Efficient Federated Learning via Local Adaptive Amended Optimizer with Linear
   Speedup", arXiv:2308.00522 (v1), https://arxiv.org/abs/2308.00522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00522.Counterexamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

/-!
# Stochastic & Partial-Participation Counterexamples for `arXiv:2308.00522v1`

Constructs compiling counterexamples on canonical `EuclideanSpace ℝ (Fin 1)` and product
trajectory probability spaces `(TrajSample m K Ω, trajMeasure m S K μ)` for two stochastic and
partial-participation discrepancies in `arXiv:2308.00522v1`:

1. `theorem_3_5_beta1_variance_counterexample`: On `Ω = Bool` with fair Rademacher noise
   (`boolUniformMeasure`, `σ_l = 1`) and `β₁ = 0`, all standing assumptions and step-size
   bounds of Theorem 3.5 hold on `trigObj1D`, yet the literal `β₁^2` local-variance scaling in
   `constGc` (`src/convergence_analysis.tex:50`) and `constPsi_stated`
   (`src/convergence_analysis.tex:47`, `src/appendix.tex:592, 601`) vanishes while
   `𝔼‖∇F(z^t)‖^2` remains bounded away from zero (`≥ 1 / 10240000`), refuting both
   `constPsi_stated` and its `ϑ_min`-denominator variant (`constGc_repaired` is required).
2. `theorem_3_5_repaired_partial_counterexample`: Under partial participation (`m = 2, S = 1`) with
   heterogeneous 1D objectives (`σ_g = 1/2`, `σ_l = 0`), every standing assumption and
   step-size condition holds, yet omitting the `partialRatio m S * σ_g^2` residual
   (`constPsi_repaired`) fails while `constPsi_partial` holds.

## Main declarations

- `Papers.arxiv_2308_00522.boolUniformMeasure`
- `Papers.arxiv_2308_00522.beta1StochGrad1D`, `Papers.arxiv_2308_00522.beta1Params`,
  `Papers.arxiv_2308_00522.beta1T`,
  `Papers.arxiv_2308_00522.theorem_3_5_beta1_variance_counterexample`
- `Papers.arxiv_2308_00522.partialHetObj1D`, `Papers.arxiv_2308_00522.partialHetGrad1D`,
  `Papers.arxiv_2308_00522.partialParams`, `Papers.arxiv_2308_00522.partialT`,
  `Papers.arxiv_2308_00522.theorem_3_5_repaired_partial_counterexample`
-/

@[expose] public section

open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2308_00522

noncomputable section

/-! ## Section 1: Sinusoidal Separation and Probability-Space Lifting Helpers -/

section Helpers

private lemma sum_apply_ce {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma abs_sin_add_ge_of_abs_sin_le {x δ ε a : ℝ}
    (hsin : |Real.sin x| ≤ ε) (hε : ε ≤ 1 / 2)
    (ha0 : 0 ≤ a) (hδ_low : a ≤ |δ|) (hδ_high : |δ| ≤ 1) :
    (5 / 12 : ℝ) * a - ε ≤ |Real.sin (x + δ)| := by
  have hsin_le_half : |Real.sin x| ≤ 1 / 2 := hsin.trans hε
  have hsin_sq : Real.sin x ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.sin x)]
  have hcos_sq : (5 / 6 : ℝ) ^ 2 ≤ Real.cos x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hcos_ge : (5 / 6 : ℝ) ≤ |Real.cos x| := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcos_sq
  have hsin_δ_ge : (5 / 6 : ℝ) * a ≤ |Real.sin δ| := by
    have habs_sub := Real.abs_sub_sin_le δ
    have hδ3 : |δ| ^ 3 ≤ |δ| := by
      have hsq : |δ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg δ]
      have hnonneg : 0 ≤ |δ| := abs_nonneg δ
      nlinarith
    have htri : |δ| - |Real.sin δ| ≤ |δ - Real.sin δ| := abs_sub_abs_le_abs_sub δ (Real.sin δ)
    have hlow_δ : (5 / 6 : ℝ) * |δ| ≤ |Real.sin δ| := by linarith
    have ha_mul : (5 / 6 : ℝ) * a ≤ (5 / 6 : ℝ) * |δ| := by nlinarith
    exact ha_mul.trans hlow_δ
  have hprod : (5 / 12 : ℝ) * a ≤ |Real.cos x * Real.sin δ| := by
    rw [abs_mul]
    have hmul := mul_le_mul hcos_ge hsin_δ_ge (by positivity) (abs_nonneg _)
    nlinarith
  have hcos_le : |Real.sin x * Real.cos δ| ≤ ε := by
    rw [abs_mul]
    have h1 := Real.abs_cos_le_one δ
    nlinarith [abs_nonneg (Real.sin x)]
  have htri : |Real.cos x * Real.sin δ| ≤ |Real.sin (x + δ)| + |Real.sin x * Real.cos δ| := by
    have hrew : Real.cos x * Real.sin δ = Real.sin (x + δ) - Real.sin x * Real.cos δ := by
      rw [Real.sin_add]; ring
    rw [hrew]
    exact abs_sub_le (Real.sin (x + δ)) 0 (Real.sin x * Real.cos δ) |>.trans_eq (by simp)
  linarith

private def PrefixGoodCE (m S t : ℕ) {K : ℕ} {Ω : Type*}
    (hist : Fin t → RoundSample m K Ω) : Prop :=
  ∀ r : Fin t, (hist r).1.Nonempty ∧ (hist r).1.card = S

private lemma prefixRollout_v_bounds {d m S : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    {G_g : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (hist : Fin t → RoundSample m cfg.K Ω)
    (hgood : PrefixGoodCE m S t hist) :
    ∀ j : Fin d,
      cfg.ε_v ^ 2 ≤ (prefixRollout cfg gradF_loc g_est x₀ t hist).v j ∧
        (prefixRollout cfg gradF_loc g_est x₀ t hist).v j ≤ G_g ^ 2 := by
  induction t with
  | zero =>
    intro j
    simp only [prefixRollout_zero, fedLADAGlobalInit_v, constVec_apply]
    exact ⟨le_rfl, pow_le_pow_left₀ hε.le hεG 2⟩
  | succ n ih =>
    have hgood' : PrefixGoodCE m S n (Fin.init hist) := fun r ↦ hgood r.castSucc
    have ihv := ih (Fin.init hist) hgood'
    let prev := prefixRollout cfg gradF_loc g_est x₀ n (Fin.init hist)
    let sample := hist (Fin.last n)
    have hne : sample.1.Nonempty := (hgood (Fin.last n)).1
    have hcard_pos : (0 : ℝ) < sample.1.card := Nat.cast_pos.mpr hne.card_pos
    intro j
    change cfg.ε_v ^ 2 ≤ (fedLADARoundStep cfg sample.1 prev
        (roundLocalGrad cfg prev gradF_loc g_est sample.2)).v j ∧
      (fedLADARoundStep cfg sample.1 prev
        (roundLocalGrad cfg prev gradF_loc g_est sample.2)).v j ≤ G_g ^ 2
    rw [fedLADARoundStep_v, serverAverage_def, PiLp.smul_apply, smul_eq_mul, sum_apply_ce]
    refine ⟨?_, ?_⟩
    · calc
        cfg.ε_v ^ 2 = 1 / (sample.1.card : ℝ) * ∑ _i ∈ sample.1, cfg.ε_v ^ 2 := by
          simp [inv_mul_cancel_left₀ hcard_pos.ne']
        _ ≤ 1 / (sample.1.card : ℝ) * ∑ i ∈ sample.1,
              (fedLADALocalRollout cfg prev.x prev.v prev.g_a
                (roundLocalGrad cfg prev gradF_loc g_est sample.2 i) cfg.K).vHat j :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              fedLADALocalRollout_vHat_ge_of_init cfg _ _ _ _ _ (ihv j).1 cfg.K)
              (by positivity)
    · calc
        1 / (sample.1.card : ℝ) * ∑ i ∈ sample.1,
            (fedLADALocalRollout cfg prev.x prev.v prev.g_a
              (roundLocalGrad cfg prev gradF_loc g_est sample.2 i) cfg.K).vHat j
          ≤ 1 / (sample.1.card : ℝ) * ∑ _i ∈ sample.1, G_g ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 _ _ _ _ (ihv j).2 cfg.K
              fun s _ ↦ (sq_apply_le_linfNorm_sq _ j).trans (pow_le_pow_left₀
                (linfNorm_nonneg _) (linfNorm_roundClientOracle_le cfg h2 _ i s _) 2)).2
        _ = G_g ^ 2 := by simp [inv_mul_cancel_left₀ hcard_pos.ne']

private lemma roundMeasure_singleton_toReal {m S K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S₀ : Finset (Fin m)} (hS_mem : S₀ ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)))
    (ξ₀ : RoundNoise m K Ω) :
    (roundMeasure m S K μ {(S₀, ξ₀)}).toReal =
      (Nat.choose m S : ℝ)⁻¹ * ∏ i : Fin m × Fin K, (μ {ξ₀ i}).toReal := by
  have _ : IsProbabilityMeasure (roundNoiseMeasure m K μ) :=
    isProbabilityMeasure_roundNoiseMeasure m K μ
  have _ : IsFiniteMeasure (uniformSubsetMeasure m S) :=
    isFiniteMeasure_uniformSubsetMeasure m S
  have hset : ({(S₀, ξ₀)} : Set (RoundSample m K Ω)) = ({S₀} : Set _) ×ˢ ({ξ₀} : Set _) := by
    ext ⟨a, b⟩
    simp
  have hξ : ({ξ₀} : Set (RoundNoise m K Ω)) = Set.univ.pi (fun i ↦ {ξ₀ i}) := by
    ext ξ
    simp [funext_iff]
  rw [hset, roundMeasure_def, Measure.prod_prod, hξ, roundNoiseMeasure_def, Measure.pi_pi]
  rw [uniformSubsetMeasure_def, Measure.uniformOfFinset_apply_singleton_of_mem hS_mem]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_prod]

private lemma integrable_prefixRollout_grad_sq_x {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hSm : S ≤ m)
    {G_g : ℝ}
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun hist : Fin t → RoundSample m cfg.K Ω ↦
        ‖globalGrad gradF_loc ((prefixRollout cfg gradF_loc g_est x₀ t hist).x)‖ ^ 2)
      (Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ) := by
  have _ : ∀ _ : Fin t, IsProbabilityMeasure (roundMeasure m S cfg.K μ) :=
    fun _ ↦ isProbabilityMeasure_roundMeasure hSm μ
  have hx_meas := (measurable_prefixRollout cfg gradF_loc g_est hGrad_meas hGest_meas x₀ t).1
  have hGlob_meas : Measurable (globalGrad gradF_loc) := by
    have hrew : globalGrad gradF_loc = fun x ↦ (1 / (m : ℝ)) • ∑ i : Fin m, gradF_loc i x :=
      funext (globalGrad_def gradF_loc)
    rw [hrew]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ hGrad_meas i).const_smul (1 / (m : ℝ))
  refine Integrable.of_bound ((hGlob_meas.comp hx_meas).norm.pow_const 2).aestronglyMeasurable
    ((d : ℝ) * G_g ^ 2) (Filter.Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (h2.globalGrad_bounds hm _).2

private lemma integrable_roundStep_grad_sq_x {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hSm : S ≤ m) {G_g : ℝ} (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    Integrable (fun p : RoundSample m cfg.K Ω ↦
        ‖globalGrad gradF_loc
          ((fedLADARoundStep cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)).x)‖ ^ 2)
      (roundMeasure m S cfg.K μ) := by
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hstep_meas := measurable_roundStep cfg gradF_loc g_est hGrad_meas hGest_meas
    (fun p : RoundSample m cfg.K Ω ↦ p.1) measurable_fst (fun _ ↦ st)
    measurable_const measurable_const measurable_const (fun p : RoundSample m cfg.K Ω ↦ p.2)
    measurable_snd
  have hGlob_meas : Measurable (globalGrad gradF_loc) := by
    have hrew : globalGrad gradF_loc = fun x ↦ (1 / (m : ℝ)) • ∑ i : Fin m, gradF_loc i x :=
      funext (globalGrad_def gradF_loc)
    rw [hrew]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ hGrad_meas i).const_smul (1 / (m : ℝ))
  refine Integrable.of_bound ((hGlob_meas.comp hstep_meas.1).norm.pow_const 2).aestronglyMeasurable
    ((d : ℝ) * G_g ^ 2) (Filter.Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (h2.globalGrad_bounds hm _).2

private lemma traj_pair_grad_sq_ge {d m S : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hS : 0 < S) (hSm : S ≤ m)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1) (hα1 : cfg.α = 1)
    {G_g : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {p₀ : RoundSample m cfg.K Ω} {q₀ c₀ : ℝ}
    (hq₀_le : q₀ ≤ (roundMeasure m S cfg.K μ {p₀}).toReal) (hc₀_nn : 0 ≤ c₀)
    (h_pt : ∀ st : FedLADAGlobalState d,
      (∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j ∧ st.v j ≤ G_g ^ 2) →
      c₀ ≤ ‖globalGrad gradF_loc
          (fedLADARoundStep cfg p₀.1 st (roundLocalGrad cfg st gradF_loc g_est p₀.2)).x‖ ^ 2 +
        ‖globalGrad gradF_loc st.x‖ ^ 2)
    {T : ℕ} (hT : 2 ≤ T) :
    ((T - 1 : ℕ) : ℝ) / (2 * (T : ℝ)) * (q₀ * c₀) ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω : TrajSample m cfg.K Ω,
          ‖globalGrad gradF_loc ((trajRollout cfg gradF_loc g_est x₀ ω t).z cfg)‖ ^ 2
          ∂trajMeasure m S cfg.K μ := by
  let rm := roundMeasure m S cfg.K μ
  let τM := trajMeasure m S cfg.K μ
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hτ_prob := isProbabilityMeasure_trajMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hz_eq_x : ∀ st : FedLADAGlobalState d, st.z cfg = st.x := fun st ↦ by
    rw [FedLADAGlobalState.z_def, hα1]; simp
  let e : ℕ → ℝ := fun t ↦
    ∫ ω : TrajSample m cfg.K Ω,
      ‖globalGrad gradF_loc ((trajRollout cfg gradF_loc g_est x₀ ω t).z cfg)‖ ^ 2 ∂τM
  have he_nn : ∀ t, 0 ≤ e t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hpair : ∀ t : ℕ, q₀ * c₀ ≤ e (t + 1) + e t := by
    intro t
    let Φ : (Fin (t + 1) → RoundSample m cfg.K Ω) → ℝ := fun h ↦
      -‖globalGrad gradF_loc ((prefixRollout cfg gradF_loc g_est x₀ (t + 1) h).x)‖ ^ 2
    let Ψ : (Fin t → RoundSample m cfg.K Ω) → ℝ := fun hist ↦
      ‖globalGrad gradF_loc ((prefixRollout cfg gradF_loc g_est x₀ t hist).x)‖ ^ 2 - q₀ * c₀
    have hΦ_int : Integrable Φ (Measure.pi fun _ : Fin (t + 1) ↦ rm) :=
      (integrable_prefixRollout_grad_sq_x μ cfg hm hSm gradF_loc g_est hGrad_meas hGest_meas
        h2 x₀ (t + 1)).neg
    have hΨ_int : Integrable Ψ (Measure.pi fun _ : Fin t ↦ rm) :=
      (integrable_prefixRollout_grad_sq_x μ cfg hm hSm gradF_loc g_est hGrad_meas hGest_meas
        h2 x₀ t).sub (integrable_const _)
    have hstep : ∀ᵐ hist ∂(Measure.pi fun _ : Fin t ↦ rm),
        ∫ p, Φ (Fin.snoc hist p) ∂rm ≤ Ψ hist := by
      filter_upwards [ae_pi_roundMeasure_nonempty (n := t) hS μ] with hist hgood
      let pst := prefixRollout cfg gradF_loc g_est x₀ t hist
      have hv := prefixRollout_v_bounds cfg hβ₂0 hβ₂1 hε hεG gradF_loc g_est h2 x₀ t
        hist hgood
      have hstep_int := integrable_roundStep_grad_sq_x μ cfg hm hSm pst gradF_loc g_est
        hGrad_meas hGest_meas h2
      have hg_int : Integrable (fun p : RoundSample m cfg.K Ω ↦
          ‖globalGrad gradF_loc
            ((fedLADARoundStep cfg p.1 pst (roundLocalGrad cfg pst gradF_loc g_est p.2)).x)‖ ^ 2 +
          ‖globalGrad gradF_loc pst.x‖ ^ 2) rm :=
        hstep_int.add (integrable_const _)
      have hind_le : ∀ p : RoundSample m cfg.K Ω,
          Set.indicator {p₀} (fun _ ↦ c₀) p ≤
            ‖globalGrad gradF_loc ((fedLADARoundStep cfg p.1 pst
              (roundLocalGrad cfg pst gradF_loc g_est p.2)).x)‖ ^ 2 +
            ‖globalGrad gradF_loc pst.x‖ ^ 2 := by
        intro p
        by_cases hp : p = p₀
        · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hp), hp]; exact h_pt pst hv
        · rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hp)]
          exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hmono := integral_mono ((integrable_const c₀).indicator (MeasurableSet.singleton p₀))
        hg_int hind_le
      rw [integral_indicator_const c₀ (MeasurableSet.singleton p₀), measureReal_def,
        smul_eq_mul, integral_add hstep_int (integrable_const _),
        integral_const, probReal_univ, one_smul] at hmono
      have hq_le : q₀ * c₀ ≤ (rm {p₀}).toReal * c₀ :=
        mul_le_mul_of_nonneg_right hq₀_le hc₀_nn
      have hrew : (fun p : RoundSample m cfg.K Ω ↦ Φ (Fin.snoc hist p)) = fun p ↦
          -‖globalGrad gradF_loc ((fedLADARoundStep cfg p.1 pst
            (roundLocalGrad cfg pst gradF_loc g_est p.2)).x)‖ ^ 2 := by
        ext p; dsimp only [Φ, pst]; rw [prefixRollout_snoc]
      rw [hrew, integral_neg]
      dsimp only [Ψ, pst]
      linarith
    have hlift := traj_step_cond_le_ae rm t Φ Ψ hΦ_int hΨ_int hstep
    have hmp0 := measurePreserving_prefixRestrict rm t
    have hT_int : Integrable (fun ω : TrajSample m cfg.K Ω ↦
        ‖globalGrad gradF_loc ((trajRollout cfg gradF_loc g_est x₀ ω t).x)‖ ^ 2) τM := by
      have hpi := integrable_prefixRollout_grad_sq_x μ cfg hm hSm gradF_loc g_est hGrad_meas
        hGest_meas h2 x₀ t
      have hc := (hmp0.integrable_comp hpi.aestronglyMeasurable).mpr hpi
      simpa only [Function.comp_def, ← trajRollout_eq_prefixRollout, τM, trajMeasure_def] using hc
    have hLHS_eq :
        ∫ ω, Φ (prefixRestrict (t + 1) ω) ∂(Measure.infinitePi fun _ ↦ rm) = -e (t + 1) := by
      have hrew : (fun ω ↦ Φ (prefixRestrict (t + 1) ω)) = fun ω ↦
          -‖globalGrad gradF_loc ((trajRollout cfg gradF_loc g_est x₀ ω (t + 1)).z cfg)‖ ^ 2 := by
        ext ω; dsimp only [Φ]; rw [← trajRollout_eq_prefixRollout, hz_eq_x]
      rw [hrew, integral_neg, ← trajMeasure_def]
    have hRHS_eq :
        ∫ ω, Ψ (prefixRestrict t ω) ∂(Measure.infinitePi fun _ ↦ rm) = e t - q₀ * c₀ := by
      have hrew : (fun ω ↦ Ψ (prefixRestrict t ω)) = fun ω ↦
          ‖globalGrad gradF_loc ((trajRollout cfg gradF_loc g_est x₀ ω t).x)‖ ^ 2 - q₀ * c₀ := by
        ext ω; dsimp only [Ψ]; rw [← trajRollout_eq_prefixRollout]
      have he_eq : e t = ∫ ω, ‖globalGrad gradF_loc
          ((trajRollout cfg gradF_loc g_est x₀ ω t).x)‖ ^ 2 ∂τM := by
        dsimp only [e]; simp_rw [hz_eq_x]
      rw [hrew, ← trajMeasure_def, integral_sub hT_int (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul, he_eq]
    rw [hLHS_eq, hRHS_eq] at hlift
    linarith
  have hsum_pairs :
      ((T - 1 : ℕ) : ℝ) * (q₀ * c₀) ≤ ∑ t ∈ Finset.range (T - 1), (e (t + 1) + e t) := by
    calc
      ((T - 1 : ℕ) : ℝ) * (q₀ * c₀)
        = ∑ _t ∈ Finset.range (T - 1), (q₀ * c₀) := by simp
      _ ≤ ∑ t ∈ Finset.range (T - 1), (e (t + 1) + e t) :=
          Finset.sum_le_sum fun t _ ↦ hpair t
  have hsplit :
      ∑ t ∈ Finset.range (T - 1), (e (t + 1) + e t) =
        ∑ t ∈ Finset.range (T - 1), e (t + 1) + ∑ t ∈ Finset.range (T - 1), e t :=
    Finset.sum_add_distrib
  have h1_le : ∑ t ∈ Finset.range (T - 1), e t ≤ ∑ t ∈ Finset.range T, e t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1))
      fun _ _ _ ↦ he_nn _
  have h2_le : ∑ t ∈ Finset.range (T - 1), e (t + 1) ≤ ∑ t ∈ Finset.range T, e t := by
    have hT1 : T - 1 + 1 = T := Nat.sub_add_cancel (by omega)
    have hdecomp : ∑ t ∈ Finset.range T, e t = e 0 + ∑ t ∈ Finset.range (T - 1), e (t + 1) := by
      conv_lhs => rw [← hT1, Finset.sum_range_succ']
      ring
    linarith [he_nn 0]
  have h2sum : ((T - 1 : ℕ) : ℝ) * (q₀ * c₀) ≤ 2 * ∑ t ∈ Finset.range T, e t := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hmul :
      (1 / (2 * (T : ℝ))) * (((T - 1 : ℕ) : ℝ) * (q₀ * c₀)) ≤
        (1 / (2 * (T : ℝ))) * (2 * ∑ t ∈ Finset.range T, e t) :=
    mul_le_mul_of_nonneg_left h2sum (by positivity)
  have hL :
      (1 / (2 * (T : ℝ))) * (((T - 1 : ℕ) : ℝ) * (q₀ * c₀)) =
        ((T - 1 : ℕ) : ℝ) / (2 * (T : ℝ)) * (q₀ * c₀) := by ring
  have hR :
      (1 / (2 * (T : ℝ))) * (2 * ∑ t ∈ Finset.range T, e t) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, e t := by
    field_simp [hT_pos.ne']
  rwa [hL, hR] at hmul

end Helpers

/-! ## Section 2: `β₁ = 0` Stochastic Variance Counterexample -/

section Beta1VarianceCounterexample

/-- Fair Rademacher (`{true, false}`) probability measure on `Bool`. -/
def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- `boolUniformMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBoolUniform : IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  simp only [boolUniformMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply', MeasurableSet.univ, Set.indicator_of_mem, Set.mem_univ]
  norm_num
  rw [← two_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- Fair `±1` unbiased stochastic gradient on `trigObj1D`: `g(x, b) = (sin(x₀) ± 1)`. -/
def beta1StochGrad1D (_ : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  trigGrad1D x + constVec 1 (if b then (1 : ℝ) else (-1 : ℝ))

@[simp]
theorem beta1StochGrad1D_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) (j : Fin 1) :
    (beta1StochGrad1D i x b).ofLp j = Real.sin (x.ofLp 0) + (if b then (1 : ℝ) else (-1 : ℝ)) :=
  rfl

theorem beta1_assumptionBoundedStochGrad1 :
    AssumptionBoundedStochGrad1 (d := 1) (m := 2) boolUniformMeasure
      (fun _ : Fin 2 ↦ trigGrad1D) beta1StochGrad1D 1 where
  σ_l_nonneg := zero_le_one
  meas := fun _ ↦ by
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦ trigGrad1D p.1) :=
      ((measurable_of_assumptionSmoothness trig1D_assumptionSmoothness).1 0).comp measurable_fst
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦
        constVec 1 (if p.2 then (1 : ℝ) else (-1 : ℝ))) :=
      (measurable_of_finite (fun b : Bool ↦ constVec 1 (if b then (1 : ℝ) else (-1 : ℝ)))).comp
        measurable_snd
    exact h1.add h2
  integrable := fun _ _ ↦ Integrable.of_finite
  integrable_sq := fun _ _ ↦ Integrable.of_finite
  unbiased := fun i x ↦ by
    rw [integral_fintype Integrable.of_finite]
    have ht : boolUniformMeasure.real {true} = 1 / 2 := by
      rw [measureReal_def, boolUniformMeasure]
      simp [ENNReal.toReal_inv]
    have hf : boolUniformMeasure.real {false} = 1 / 2 := by
      rw [measureReal_def, boolUniformMeasure]
      simp [ENNReal.toReal_inv]
    rw [Fintype.sum_bool, ht, hf]
    ext j
    simp only [beta1StochGrad1D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, trigGrad1D_apply,
      constVec_apply, Bool.false_eq_true, ↓reduceIte]
    ring
  variance_le := fun i x ↦ by
    rw [integral_fintype Integrable.of_finite]
    have ht : boolUniformMeasure.real {true} = 1 / 2 := by
      rw [measureReal_def, boolUniformMeasure]
      simp [ENNReal.toReal_inv]
    have hf : boolUniformMeasure.real {false} = 1 / 2 := by
      rw [measureReal_def, boolUniformMeasure]
      simp [ENNReal.toReal_inv]
    rw [Fintype.sum_bool, ht, hf]
    have hn1 : ‖beta1StochGrad1D i x true - trigGrad1D x‖ ^ 2 = 1 := by
      rw [norm_eq_abs_of_fin_one]
      simp [beta1StochGrad1D]
    have hn2 : ‖beta1StochGrad1D i x false - trigGrad1D x‖ ^ 2 = 1 := by
      rw [norm_eq_abs_of_fin_one]
      simp [beta1StochGrad1D]
    rw [hn1, hn2]
    norm_num

theorem beta1_assumptionBoundedStochGrad2 :
    AssumptionBoundedStochGrad2 (d := 1) (m := 2) (Ω := Bool)
      (fun _ : Fin 2 ↦ trigGrad1D) beta1StochGrad1D 2 where
  G_g_nonneg := by norm_num
  stoch_linf_le := fun i x b ↦ by
    rw [linfNorm_eq_abs_of_fin_one, beta1StochGrad1D_apply]
    have hsin := Real.abs_sin_le_one (x.ofLp 0)
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      exact (abs_add_le _ _).trans (by norm_num at *; linarith [abs_le.mp hsin])
  local_linf_le := fun _ x ↦ (linfNorm_trigGrad1D_le_one x).trans (by norm_num)

/-- Hyperparameters for the `β₁ = 0` variance counterexample (`K = 2, β₁ = 0, β₂ = 0, α = 1`,
`ε_v = 1/2`, `η_l = 10^-10`, `η_g = 10^10 / 16` so `η_eff = 1/8`). -/
def beta1Params : FedLADAParams where
  η_l := 1 / (10 : ℝ) ^ 10
  η_g := (10 : ℝ) ^ 10 / 16
  K := 2
  ε_v := 1 / 2
  α := 1
  β₁ := 0
  β₂ := 0

/-- Round count `T = 10^12` for the `β₁ = 0` variance counterexample. -/
def beta1T : ℕ := 10 ^ 12

private lemma beta1_step_pair_lb (st : FedLADAGlobalState 1)
    (hv : ∀ j : Fin 1, (1 / 2 : ℝ) ^ 2 ≤ st.v j ∧ st.v j ≤ (2 : ℝ) ^ 2) :
    (1 / 160000 : ℝ) ≤
      ‖globalGrad (fun _ : Fin 2 ↦ trigGrad1D)
          ((fedLADARoundStep beta1Params (Finset.univ : Finset (Fin 2)) st
            (roundLocalGrad beta1Params st (fun _ : Fin 2 ↦ trigGrad1D) beta1StochGrad1D
              (fun _ ↦ true))).x)‖ ^ 2 +
        ‖globalGrad (fun _ : Fin 2 ↦ trigGrad1D) st.x‖ ^ 2 := by
  let cfg := beta1Params
  let gradF_loc : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ trigGrad1D
  let ξ₀ : RoundNoise 2 cfg.K Bool := fun _ ↦ true
  let step := fedLADARoundStep cfg (Finset.univ : Finset (Fin 2)) st
    (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀)
  by_cases hsin : |Real.sin (st.x.ofLp 0)| ≤ 1 / 400
  · have hloc_step : ∀ i : Fin 2, ∀ τ ∈ Finset.Icc 1 cfg.K,
        let loc := fedLADALocalRollout cfg st.x st.v st.g_a
          (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀ i) τ
        199 / 400 ≤ loc.m.ofLp 0 * loc.vartheta.ofLp 0 ∧
          loc.m.ofLp 0 * loc.vartheta.ofLp 0 ≤ 4 := by
      intro i τ hτ
      have hτ_cases : τ = 1 ∨ τ = 2 := by
        have h12 : τ ∈ Finset.Icc 1 2 := hτ
        rw [Finset.mem_Icc] at h12
        omega
      let g_i := roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀ i
      have hlow : ∀ τ' : ℕ, ∀ j : Fin 1,
          (1 / 2 : ℝ) ^ 2 ≤ (fedLADALocalRollout cfg st.x st.v st.g_a g_i τ').vHat j :=
        fun τ' j ↦ fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.g_a g_i
          ((1 / 2 : ℝ) ^ 2) (hv j).1 τ'
      have hhigh : ∀ τ' : ℕ, ∀ j : Fin 1,
          (fedLADALocalRollout cfg st.x st.v st.g_a g_i τ').vHat j ≤ (2 : ℝ) ^ 2 :=
        fun τ' j ↦ (fedLADALocalRollout_vHat_le_of_init cfg (by norm_num [cfg, beta1Params])
          (by norm_num [cfg, beta1Params]) st.x st.v st.g_a g_i (hv j).2 τ' fun s _ ↦ by
            refine (sq_apply_le_linfNorm_sq (g_i s) j).trans ?_
            exact pow_le_pow_left₀ (linfNorm_nonneg _)
              (linfNorm_roundClientOracle_le cfg beta1_assumptionBoundedStochGrad2 ξ₀ i s _)
              2).2
      have hϑ_bd : ∀ τ' : ℕ,
          (1 / 2 : ℝ) ≤ (fedLADALocalRollout cfg st.x st.v st.g_a g_i τ').vartheta.ofLp 0 ∧
          (fedLADALocalRollout cfg st.x st.v st.g_a g_i τ').vartheta.ofLp 0 ≤ 2 := by
        intro τ'
        have hb := (fedLADALocalRollout_vartheta_bounds (ε_v := 1 / 2) (G_g := 2)
          (by norm_num) (by norm_num) (hlow τ') (hhigh τ')).1 0
        simp only [FedLADALocalState.vartheta_apply]
        norm_num at hb ⊢
        exact hb
      have hg1_eq : (g_i 1).ofLp 0 = Real.sin (st.x.ofLp 0) + 1 := by
        dsimp only [g_i]
        have h1_mem : 1 ≤ cfg.K := by norm_num [cfg, beta1Params]
        rw [roundLocalGrad_def, roundClientOracle_apply_of_mem cfg _ _ _ _ le_rfl h1_mem]
        simp [ξ₀, beta1StochGrad1D]
      have hm1_eq : (fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).m.ofLp 0 =
          Real.sin (st.x.ofLp 0) + 1 := by
        simp only [fedLADALocalRollout_succ, fedLADALocalStep_m, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, hg1_eq]
        norm_num [cfg, beta1Params]
      have hm1_bd : 399 / 400 ≤ (fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).m.ofLp 0 ∧
          (fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).m.ofLp 0 ≤ 401 / 400 := by
        rw [hm1_eq]
        have hab := abs_le.mp hsin
        constructor <;> linarith
      rcases hτ_cases with rfl | rfl
      · have hϑ1 := hϑ_bd 1
        refine ⟨?_, ?_⟩
        · nlinarith [hm1_bd.1, hϑ1.1]
        · nlinarith [hm1_bd.2, hϑ1.2]
      · have hx1_diff :
            |(fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).x.ofLp 0 - st.x.ofLp 0| ≤
              4 * (1 / (10 : ℝ) ^ 10) := by
          have hϑ1 := hϑ_bd 1
          have hx1_eq : (fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).x.ofLp 0 - st.x.ofLp 0 =
              -cfg.η_l * ((fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).m.ofLp 0 *
                (fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).vartheta.ofLp 0) := by
            simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_x,
              fedLADALocalInit_x, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              hadamard_apply]
            have hα : cfg.α = 1 := rfl
            rw [hα]
            ring
          rw [hx1_eq, abs_mul, abs_neg, abs_of_nonneg (by norm_num [cfg, beta1Params])]
          have hprod_abs :
              |(fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).m.ofLp 0 *
                (fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).vartheta.ofLp 0| ≤ 4 := by
            rw [abs_of_nonneg (by nlinarith [hm1_bd.1, hϑ1.1])]
            nlinarith [hm1_bd.2, hϑ1.2]
          have hη_eq : cfg.η_l = 1 / (10 : ℝ) ^ 10 := rfl
          rw [hη_eq]
          nlinarith
        have hsin1_bd : |Real.sin ((fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).x.ofLp 0)| ≤
            1 / 200 := by
          have hlip := Real.abs_sin_sub_sin_le
            ((fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).x.ofLp 0) (st.x.ofLp 0)
          have h1 : |Real.sin ((fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).x.ofLp 0)| ≤
              |Real.sin ((fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).x.ofLp 0) -
                Real.sin (st.x.ofLp 0)| + |Real.sin (st.x.ofLp 0)| := by
            have := abs_add_le
              (Real.sin ((fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).x.ofLp 0) -
                Real.sin (st.x.ofLp 0))
              (Real.sin (st.x.ofLp 0))
            simpa using this
          linarith
        have hg2_eq : (g_i 2).ofLp 0 =
            Real.sin ((fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).x.ofLp 0) + 1 := by
          dsimp only [g_i]
          have h2_mem : 2 ≤ cfg.K := by norm_num [cfg, beta1Params]
          rw [roundLocalGrad_def,
            roundClientOracle_apply_of_mem cfg _ _ _ _ (by decide) h2_mem,
            roundLocalRollout_eq_fedLADALocalRollout]
          simp [ξ₀, beta1StochGrad1D]
        have hm2_eq : (fedLADALocalRollout cfg st.x st.v st.g_a g_i 2).m.ofLp 0 =
            Real.sin ((fedLADALocalRollout cfg st.x st.v st.g_a g_i 1).x.ofLp 0) + 1 := by
          simp only [fedLADALocalRollout_succ, fedLADALocalStep_m, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, hg2_eq]
          norm_num [cfg, beta1Params]
        have hm2_bd : 199 / 200 ≤ (fedLADALocalRollout cfg st.x st.v st.g_a g_i 2).m.ofLp 0 ∧
            (fedLADALocalRollout cfg st.x st.v st.g_a g_i 2).m.ofLp 0 ≤ 201 / 200 := by
          rw [hm2_eq]
          have hab := abs_le.mp hsin1_bd
          constructor <;> linarith
        have hϑ2 := hϑ_bd 2
        refine ⟨?_, ?_⟩
        · nlinarith [hm2_bd.1, hϑ2.1]
        · nlinarith [hm2_bd.2, hϑ2.2]
    have hdir_bd :
        199 / 400 ≤ (roundAdaptiveDirection cfg (Finset.univ : Finset (Fin 2)) st
          (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀)).ofLp 0 ∧
        (roundAdaptiveDirection cfg (Finset.univ : Finset (Fin 2)) st
          (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀)).ofLp 0 ≤ 4 := by
      rw [roundAdaptiveDirection_def, PiLp.smul_apply, smul_eq_mul, sum_apply_ce]
      have hcard : ((Finset.univ : Finset (Fin 2)).card : ℝ) * (cfg.K : ℝ) = 4 := by
        norm_num [cfg, beta1Params]
      rw [hcard]
      have hIcc : Finset.Icc 1 cfg.K = {1, 2} := by decide
      have hsum_low : 4 * (199 / 400 : ℝ) ≤
          ∑ i : Fin 2, ∑ τ ∈ Finset.Icc 1 cfg.K,
            (hadamard (fedLADALocalRollout cfg st.x st.v st.g_a
              (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀ i) τ).m
              (fedLADALocalRollout cfg st.x st.v st.g_a
                (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀ i) τ).vartheta).ofLp 0 := by
        have hs1 : ∑ _i : Fin 2, ∑ _τ ∈ Finset.Icc 1 cfg.K, (199 / 400 : ℝ) = 4 * (199 / 400) := by
          rw [hIcc]
          simp
          norm_num
        rw [← hs1]
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ hτ ↦ by
          simpa only [sum_apply_ce, hadamard_apply] using (hloc_step i τ hτ).1
      have hsum_high :
          ∑ i : Fin 2, ∑ τ ∈ Finset.Icc 1 cfg.K,
            (hadamard (fedLADALocalRollout cfg st.x st.v st.g_a
              (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀ i) τ).m
              (fedLADALocalRollout cfg st.x st.v st.g_a
                (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀ i) τ).vartheta).ofLp 0 ≤
            4 * 4 := by
        have hs2 : ∑ _i : Fin 2, ∑ _τ ∈ Finset.Icc 1 cfg.K, (4 : ℝ) = 4 * 4 := by
          rw [hIcc]
          simp
          norm_num
        rw [← hs2]
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ hτ ↦ by
          simpa only [sum_apply_ce, hadamard_apply] using (hloc_step i τ hτ).2
      have hsumm_eq :
          (∑ i : Fin 2, (∑ τ ∈ Finset.Icc 1 cfg.K,
            hadamard (fedLADALocalRollout cfg st.x st.v st.g_a
              (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀ i) τ).m
              (fedLADALocalRollout cfg st.x st.v st.g_a
                (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀ i) τ).vartheta).ofLp 0) =
            ∑ i : Fin 2, ∑ τ ∈ Finset.Icc 1 cfg.K,
              (hadamard (fedLADALocalRollout cfg st.x st.v st.g_a
                (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀ i) τ).m
                (fedLADALocalRollout cfg st.x st.v st.g_a
                  (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀ i) τ).vartheta).ofLp 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ sum_apply_ce _ _ 0
      rw [hsumm_eq]
      constructor <;> linarith
    have hstep_sub :
        st.x.ofLp 0 - step.x.ofLp 0 =
          (1 / 8 : ℝ) * (roundAdaptiveDirection cfg (Finset.univ : Finset (Fin 2)) st
            (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀)).ofLp 0 := by
      have hx := fedLADARoundStep_x_sub_eq cfg Finset.univ_nonempty st
        (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀)
      have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hx
      have hα : cfg.α = 1 := rfl
      have hprod : cfg.η_g * cfg.η_l * (cfg.K : ℝ) = 1 / 8 := by
        norm_num [cfg, beta1Params]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hα, hprod,
        one_mul, sub_self, zero_mul, add_zero] at hx0
      exact hx0
    let δ := step.x.ofLp 0 - st.x.ofLp 0
    have hδ_abs : 1 / 20 ≤ |δ| ∧ |δ| ≤ 1 := by
      have hδ_neg : δ = -(1 / 8 : ℝ) * (roundAdaptiveDirection cfg (Finset.univ : Finset (Fin 2)) st
          (roundLocalGrad cfg st gradF_loc beta1StochGrad1D ξ₀)).ofLp 0 := by
        dsimp only [δ]
        have h1 : step.x.ofLp 0 - st.x.ofLp 0 = -(st.x.ofLp 0 - step.x.ofLp 0) := by ring
        rw [h1, hstep_sub]
        ring
      rw [hδ_neg, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      rw [abs_of_nonneg (by linarith [hdir_bd.1])]
      constructor <;> linarith [hdir_bd.1, hdir_bd.2]
    have hsep := abs_sin_add_ge_of_abs_sin_le hsin (by norm_num) (by norm_num) hδ_abs.1 hδ_abs.2
    have hadd_eq : st.x.ofLp 0 + δ = step.x.ofLp 0 := by dsimp only [δ]; ring
    rw [hadd_eq] at hsep
    have hsin_step : (1 / 100 : ℝ) ≤ |Real.sin (step.x.ofLp 0)| := by linarith
    have hsq_step : (1 / 160000 : ℝ) ≤ ‖globalGrad gradF_loc step.x‖ ^ 2 := by
      rw [globalGrad_const (by decide : 0 < 2), norm_eq_abs_of_fin_one, trigGrad1D_apply]
      nlinarith [sq_nonneg |Real.sin (step.x.ofLp 0)|]
    exact hsq_step.trans (le_add_of_nonneg_right (sq_nonneg _))
  · have hsin_gt : (1 / 400 : ℝ) < |Real.sin (st.x.ofLp 0)| := lt_of_not_ge hsin
    have hsq_st : (1 / 160000 : ℝ) ≤ ‖globalGrad gradF_loc st.x‖ ^ 2 := by
      rw [globalGrad_const (by decide : 0 < 2), norm_eq_abs_of_fin_one, trigGrad1D_apply]
      nlinarith [sq_nonneg |Real.sin (st.x.ofLp 0)|]
    exact hsq_st.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- **Counterexample to the `β₁^2` Variance Scaling in Theorem 3.5 (`constPsi_stated` &
`constGc`)**:
On `EuclideanSpace ℝ (Fin 1)` with `Ω = Bool` (`boolUniformMeasure`, `σ_l = 1`), `m = 2`, `S = 2`,
`K = 2`, `β₁ = 0`, `β₂ = 0`, `α = 1`, `ε_v = 1/2`, `G_ϑ = 2`, `ϑ_min = 1/2`, `η_l = 10^-10`,
`η_g = 10^10 / 16` (`η_eff = 1/8`), `T = 10^12`, and `x₀ = 0`:
1. All standing assumptions and step-size bounds hold (`4 * L * G_ϑ * η_eff ≤ 1` included);
2. Yet both the literal `constPsi_stated` bound and its `ϑ_min`-denominator variant are strictly
   less than the trajectory expectation average `1 / T ∑ 𝔼‖∇F(z^t)‖^2`, proving `constGc_repaired`
   is necessary. -/
theorem theorem_3_5_beta1_variance_counterexample :
    let cfg := beta1Params
    let T := beta1T
    let F_loc : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ trigObj1D
    let gradF_loc : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ trigGrad1D
    let g_est := beta1StochGrad1D
    let μ := boolUniformMeasure
    let L : ℝ := 1
    let G_g : ℝ := 2
    let f_star : ℝ := 0
    let σ_l : ℝ := 1
    let σ_g : ℝ := 0
    let σ_u : ℝ := 1
    let G_ϑ : ℝ := 2
    let ϑ_min : ℝ := 1 / 2
    let a : ℝ := 1
    let m : ℕ := 2
    let S : ℕ := 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let C := constC cfg.β₁ cfg.K
    let C2 := constC2 cfg.α a cfg.K G_ϑ
    let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
    let Gc := constGc S cfg.K cfg.β₁ G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
    let σ2 := constSigmaSq σ_l σ_g σ_u
    let rhs_stated : ℝ :=
      (globalObj F_loc x₀ - f_star) / (cfg.effLR * cfg.η_l * C * G_ϑ * (T : ℝ)) +
        constPsi_stated cfg 1 S T L G_g G_ϑ σ_l σ_g σ_u a
    let rhs_stated_ϑmin : ℝ :=
      (globalObj F_loc x₀ - f_star) / (cfg.effLR * cfg.η_l * C * ϑ_min * (T : ℝ)) +
        (cfg.effLR * cfg.η_l) *
            (2 * cfg.β₁ ^ 2 * G_ϑ * L * σ_l ^ 2 / (C * (S : ℝ) * (cfg.K : ℝ)) +
              (1 : ℝ) * G_g ^ 4 * L / (cfg.ε_v ^ 4 * C * ϑ_min * (T : ℝ))) +
          (1 : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C * ϑ_min * (T : ℝ)) +
          cfg.η_l ^ 2 * (L ^ 2 * C2 * Gc / C + L ^ 2 * C3 * σ2 / C) +
          (cfg.effLR * cfg.η_l) ^ 2 * ((1 - cfg.α) ^ 2 * L ^ 2 * Gc / (cfg.α ^ 2 * C))
    AssumptionSmoothness F_loc gradF_loc L ∧
      AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l ∧
      AssumptionBoundedStochGrad2 gradF_loc g_est G_g ∧
      AssumptionBoundedHeterogeneity gradF_loc σ_g ∧
      (∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) ∧
      (∀ x, f_star ≤ globalObj F_loc x) ∧
      4 * L * G_ϑ * (cfg.effLR * cfg.η_l) ≤ 1 ∧
      cfg.η_l ≤ 1 / (2 * √(2 * cfg.α * (1 - cfg.β₁) * (cfg.K : ℝ)) * G_ϑ * L) ∧
      16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1 ∧
      rhs_stated ≤ rhs_stated_ϑmin ∧
      rhs_stated_ϑmin <
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω : TrajSample m cfg.K Bool,
            ‖globalGrad gradF_loc ((trajRollout cfg gradF_loc g_est x₀ ω t).z cfg)‖ ^ 2
            ∂trajMeasure m S cfg.K μ := by
  dsimp only
  have hGrad_meas : ∀ i : Fin 2, Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ trigGrad1D x) :=
    (measurable_of_assumptionSmoothness trig1D_assumptionSmoothness).1
  have hp₀_mass :
      (roundMeasure 2 2 beta1Params.K boolUniformMeasure
        {((Finset.univ : Finset (Fin 2)), fun _ ↦ true)}).toReal = 1 / 16 := by
    have hmem : (Finset.univ : Finset (Fin 2)) ∈
        Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) := by
      simp
    rw [roundMeasure_singleton_toReal boolUniformMeasure hmem (fun _ ↦ true)]
    have htrue : (boolUniformMeasure {true}).toReal = 1 / 2 := by
      rw [boolUniformMeasure]
      simp [ENNReal.toReal_inv]
    have hcard : Fintype.card (Fin 2 × Fin beta1Params.K) = 4 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      norm_num [beta1Params]
    rw [Finset.prod_const, Finset.card_univ, hcard, htrue]
    norm_num
  have havg_lb :
      ((beta1T - 1 : ℕ) : ℝ) / (2 * (beta1T : ℝ)) * ((1 / 16 : ℝ) * (1 / 160000 : ℝ)) ≤
        (1 / (beta1T : ℝ)) * ∑ t ∈ Finset.range beta1T,
          ∫ ω : TrajSample 2 beta1Params.K Bool,
            ‖globalGrad (fun _ : Fin 2 ↦ trigGrad1D)
              ((trajRollout beta1Params (fun _ : Fin 2 ↦ trigGrad1D) beta1StochGrad1D 0 ω t).z
                beta1Params)‖ ^ 2
            ∂trajMeasure 2 2 beta1Params.K boolUniformMeasure :=
    traj_pair_grad_sq_ge boolUniformMeasure beta1Params (by decide) (by decide) (le_rfl)
      (by norm_num [beta1Params]) (by norm_num [beta1Params]) rfl
      (by norm_num [beta1Params]) (by norm_num [beta1Params])
      (fun _ ↦ trigGrad1D) beta1StochGrad1D hGrad_meas
      beta1_assumptionBoundedStochGrad1.meas beta1_assumptionBoundedStochGrad2
      0 hp₀_mass.symm.le (by norm_num) beta1_step_pair_lb (by decide : 2 ≤ beta1T)
  refine ⟨trig1D_assumptionSmoothness, beta1_assumptionBoundedStochGrad1,
    beta1_assumptionBoundedStochGrad2, trig1D_assumptionBoundedHeterogeneity,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [globalGrad_const (by decide : 0 < 2)]
    have h := norm_trigGrad1D_le_one x
    nlinarith [norm_nonneg (trigGrad1D x)]
  · intro x
    rw [globalObj_const (by decide : 0 < 2)]
    exact trigObj1D_nonneg x
  · norm_num [beta1Params, FedLADAParams.effLR_def]
  · have hsqrt : √(2 * beta1Params.α * (1 - beta1Params.β₁) * (beta1Params.K : ℝ)) = 2 := by
      have : 2 * beta1Params.α * (1 - beta1Params.β₁) * (beta1Params.K : ℝ) = 2 ^ 2 := by
        norm_num [beta1Params]
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num [beta1Params]
  · norm_num [beta1Params]
  · rw [globalObj_const (by decide : 0 < 2)]
    have h0 : trigObj1D 0 = 0 := by
      change 1 - Real.cos ((0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) = 0
      simp
    rw [h0]
    norm_num [beta1Params, beta1T, FedLADAParams.effLR_def, constPsi_stated_def,
      constC_def, constC1_def, constC2_def, constC3_def, constGc_def, constSigmaSq_def]
  · have hrhs_lt :
        (globalObj (fun _ : Fin 2 ↦ trigObj1D) 0 - 0) /
              (beta1Params.effLR * beta1Params.η_l * constC beta1Params.β₁ beta1Params.K *
                (1 / 2) * (beta1T : ℝ)) +
            (beta1Params.effLR * beta1Params.η_l) *
                (2 * beta1Params.β₁ ^ 2 * 2 * 1 * 1 ^ 2 /
                    (constC beta1Params.β₁ beta1Params.K * (2 : ℝ) * (beta1Params.K : ℝ)) +
                  (1 : ℝ) * 2 ^ 4 * 1 /
                    (beta1Params.ε_v ^ 4 * constC beta1Params.β₁ beta1Params.K * (1 / 2) *
                      (beta1T : ℝ))) +
              (1 : ℝ) * 2 ^ 4 /
                (2 * beta1Params.ε_v ^ 3 * constC beta1Params.β₁ beta1Params.K * (1 / 2) *
                  (beta1T : ℝ)) +
              beta1Params.η_l ^ 2 *
                (1 ^ 2 * constC2 beta1Params.α 1 beta1Params.K 2 *
                    constGc 2 beta1Params.K beta1Params.β₁ 2 beta1Params.ε_v 2 1 0 1 /
                    constC beta1Params.β₁ beta1Params.K +
                  1 ^ 2 * constC3 beta1Params.α beta1Params.β₁ 1 beta1Params.K 2 *
                    constSigmaSq 1 0 1 / constC beta1Params.β₁ beta1Params.K) +
              (beta1Params.effLR * beta1Params.η_l) ^ 2 *
                ((1 - beta1Params.α) ^ 2 * 1 ^ 2 *
                  constGc 2 beta1Params.K beta1Params.β₁ 2 beta1Params.ε_v 2 1 0 1 /
                  (beta1Params.α ^ 2 * constC beta1Params.β₁ beta1Params.K)) <
          ((beta1T - 1 : ℕ) : ℝ) / (2 * (beta1T : ℝ)) * ((1 / 16 : ℝ) * (1 / 160000 : ℝ)) := by
      rw [globalObj_const (by decide : 0 < 2)]
      have h0 : trigObj1D 0 = 0 := by
        change 1 - Real.cos ((0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) = 0
        simp
      rw [h0]
      norm_num [beta1Params, beta1T, FedLADAParams.effLR_def, constC_def, constC1_def,
        constC2_def, constC3_def, constGc_def, constSigmaSq_def]
    exact lt_of_lt_of_le hrhs_lt havg_lb

end Beta1VarianceCounterexample

/-! ## Section 3: Partial-Participation (`S < m, σ_g > 0`) Counterexample to `constPsi_repaired` -/

section PartialParticipationCounterexample

/-- Heterogeneous 2-client 1D objectives: `F₀(x) = 1 - cos(x₀) + (1/2) sin(x₀)` and
`F₁(x) = 1 - cos(x₀) - (1/2) sin(x₀)`, so `F(x) = (F₀ + F₁)/2 = 1 - cos(x₀)`. -/
def partialHetObj1D (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if i = 0 then 1 - Real.cos (x.ofLp 0) + (1 / 2) * Real.sin (x.ofLp 0)
  else 1 - Real.cos (x.ofLp 0) - (1 / 2) * Real.sin (x.ofLp 0)

/-- Local gradients of `partialHetObj1D`: `sin(x₀) ± (1/2) cos(x₀)`. -/
def partialHetGrad1D (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  constVec 1 (if i = 0 then Real.sin (x.ofLp 0) + (1 / 2) * Real.cos (x.ofLp 0)
    else Real.sin (x.ofLp 0) - (1 / 2) * Real.cos (x.ofLp 0))

@[simp]
theorem partialHetGrad1D_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    (partialHetGrad1D i x).ofLp j =
      if i = 0 then Real.sin (x.ofLp 0) + (1 / 2) * Real.cos (x.ofLp 0)
      else Real.sin (x.ofLp 0) - (1 / 2) * Real.cos (x.ofLp 0) := rfl

theorem globalObj_partialHetObj1D (x : EuclideanSpace ℝ (Fin 1)) :
    globalObj partialHetObj1D x = trigObj1D x := by
  rw [globalObj_def, Fin.sum_univ_two]
  simp only [partialHetObj1D, Fin.isValue, ↓reduceIte]
  have h01 : ((1 : Fin 2) = 0) ↔ False := by decide
  simp only [h01, ↓reduceIte]
  change (1 / (2 : ℝ)) *
      (1 - Real.cos (x.ofLp 0) + 1 / 2 * Real.sin (x.ofLp 0) +
        (1 - Real.cos (x.ofLp 0) - 1 / 2 * Real.sin (x.ofLp 0))) =
    1 - Real.cos (x.ofLp 0)
  ring

theorem globalGrad_partialHetGrad1D (x : EuclideanSpace ℝ (Fin 1)) :
    globalGrad partialHetGrad1D x = trigGrad1D x := by
  rw [globalGrad_def, Fin.sum_univ_two]
  ext j
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, partialHetGrad1D_apply,
    trigGrad1D_apply, Fin.isValue, ↓reduceIte]
  have h01 : ((1 : Fin 2) = 0) ↔ False := by decide
  simp only [h01, ↓reduceIte]
  norm_num
  ring

theorem hasGradientAt_partialHetObj1D (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (partialHetObj1D i) (partialHetGrad1D i x) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hcos : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin (x.ofLp 0)) (x.ofLp 0) := by
    convert (hasDerivAt_const (x.ofLp 0) (1 : ℝ)).sub (Real.hasDerivAt_cos (x.ofLp 0)) using 1
    ring
  have hsin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sin s)
      ((1 / 2 : ℝ) * Real.cos (x.ofLp 0)) (x.ofLp 0) :=
    (Real.hasDerivAt_sin (x.ofLp 0)).const_mul (1 / 2 : ℝ)
  fin_cases i
  · have hder : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s + (1 / 2 : ℝ) * Real.sin s)
        (Real.sin (x.ofLp 0) + (1 / 2) * Real.cos (x.ofLp 0)) (x.ofLp 0) :=
      hcos.add hsin
    have hcomp := hder.comp_hasFDerivAt x hproj
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1
    · ext y; simp [partialHetObj1D]
    · ext v; simp [PiLp.inner_apply, partialHetGrad1D, mul_comm]
  · have hder : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s - (1 / 2 : ℝ) * Real.sin s)
        (Real.sin (x.ofLp 0) - (1 / 2) * Real.cos (x.ofLp 0)) (x.ofLp 0) :=
      hcos.sub hsin
    have hcomp := hder.comp_hasFDerivAt x hproj
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1
    · ext y; simp [partialHetObj1D]
    · ext v; simp [PiLp.inner_apply, partialHetGrad1D, mul_comm]

theorem partialHet1D_assumptionSmoothness :
    AssumptionSmoothness (d := 1) (m := 2) partialHetObj1D partialHetGrad1D 2 where
  L_nonneg := by norm_num
  hasGrad := hasGradientAt_partialHetObj1D
  lipschitz := fun i x y ↦ by
    rw [norm_eq_abs_of_fin_one, norm_eq_abs_of_fin_one]
    simp only [PiLp.sub_apply, partialHetGrad1D_apply]
    have hsin_lip := Real.abs_sin_sub_sin_le (x.ofLp 0) (y.ofLp 0)
    have hcos_lip : |Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)| ≤ |x.ofLp 0 - y.ofLp 0| := by
      have h1 := Real.abs_sin_sub_sin_le (Real.pi / 2 - x.ofLp 0) (Real.pi / 2 - y.ofLp 0)
      rw [Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub] at h1
      have hrew : Real.pi / 2 - x.ofLp 0 - (Real.pi / 2 - y.ofLp 0) = y.ofLp 0 - x.ofLp 0 := by
        ring
      rw [hrew, abs_sub_comm (y.ofLp 0) (x.ofLp 0)] at h1
      exact h1
    split_ifs
    · have hrew : Real.sin (x.ofLp 0) + 1 / 2 * Real.cos (x.ofLp 0) -
          (Real.sin (y.ofLp 0) + 1 / 2 * Real.cos (y.ofLp 0)) =
          (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) +
            (1 / 2 : ℝ) * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)) := by ring
      rw [hrew]
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
      have htri :
          |(Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) +
              (1 / 2 : ℝ) * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0))| ≤
            |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| +
              |(1 / 2 : ℝ)| * |Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      rw [hhalf] at htri
      linarith [abs_nonneg (x.ofLp 0 - y.ofLp 0)]
    · have hrew : Real.sin (x.ofLp 0) - 1 / 2 * Real.cos (x.ofLp 0) -
          (Real.sin (y.ofLp 0) - 1 / 2 * Real.cos (y.ofLp 0)) =
          (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) +
            (-(1 / 2 : ℝ)) * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)) := by ring
      rw [hrew]
      have hhalf : |(-(1 / 2 : ℝ))| = 1 / 2 := by norm_num
      have htri :
          |(Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) +
              (-(1 / 2 : ℝ)) * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0))| ≤
            |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| +
              |(-(1 / 2 : ℝ))| * |Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      rw [hhalf] at htri
      linarith [abs_nonneg (x.ofLp 0 - y.ofLp 0)]

theorem partialHet1D_assumptionBoundedStochGrad1 :
    AssumptionBoundedStochGrad1 (d := 1) (m := 2) (Measure.dirac ())
      partialHetGrad1D (fun i x _ ↦ partialHetGrad1D i x) 0 where
  σ_l_nonneg := le_rfl
  meas := fun i ↦
    ((measurable_of_assumptionSmoothness partialHet1D_assumptionSmoothness).1 i).comp
      measurable_fst
  integrable := fun _ _ ↦ integrable_const _
  integrable_sq := fun _ _ ↦ integrable_const _
  unbiased := fun _ _ ↦ by simp
  variance_le := fun _ _ ↦ by simp

theorem partialHet1D_assumptionBoundedStochGrad2 :
    AssumptionBoundedStochGrad2 (d := 1) (m := 2) (Ω := Unit)
      partialHetGrad1D (fun i x _ ↦ partialHetGrad1D i x) 2 where
  G_g_nonneg := by norm_num
  stoch_linf_le := fun i x _ ↦ by
    rw [linfNorm_eq_abs_of_fin_one, partialHetGrad1D_apply]
    have hsin := Real.abs_sin_le_one (x.ofLp 0)
    have hcos := Real.abs_cos_le_one (x.ofLp 0)
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [(abs_le.mp hsin).1, (abs_le.mp hsin).2, (abs_le.mp hcos).1, (abs_le.mp hcos).2]
  local_linf_le := fun i x ↦ by
    rw [linfNorm_eq_abs_of_fin_one, partialHetGrad1D_apply]
    have hsin := Real.abs_sin_le_one (x.ofLp 0)
    have hcos := Real.abs_cos_le_one (x.ofLp 0)
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [(abs_le.mp hsin).1, (abs_le.mp hsin).2, (abs_le.mp hcos).1, (abs_le.mp hcos).2]

theorem partialHet1D_assumptionBoundedHeterogeneity :
    AssumptionBoundedHeterogeneity (d := 1) (m := 2) partialHetGrad1D (1 / 2) where
  σ_g_nonneg := by norm_num
  heterogeneity_le := fun i x ↦ by
    rw [globalGrad_partialHetGrad1D, norm_eq_abs_of_fin_one]
    simp only [PiLp.sub_apply, partialHetGrad1D_apply, trigGrad1D_apply]
    have hcos := Real.abs_cos_le_one (x.ofLp 0)
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, add_sub_cancel_left, abs_mul, hhalf]
      nlinarith [abs_nonneg (Real.cos (x.ofLp 0))]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      have hrew : Real.sin (x.ofLp 0) - 1 / 2 * Real.cos (x.ofLp 0) - Real.sin (x.ofLp 0) =
          -(1 / 2 * Real.cos (x.ofLp 0)) := by ring
      rw [hrew, abs_neg, abs_mul, hhalf]
      nlinarith [abs_nonneg (Real.cos (x.ofLp 0))]

/-- Hyperparameters for the partial-participation (`S < m, σ_g > 0`) counterexample:
`K = 2, β₁ = 1/2, β₂ = 0, α = 1, ε_v = 1/2, η_l = 10^-10, η_g = 5 * 10^6` (`η_eff = 10^-3`). -/
def partialParams : FedLADAParams where
  η_l := 1 / (10 : ℝ) ^ 10
  η_g := 5 * (10 : ℝ) ^ 6
  K := 2
  ε_v := 1 / 2
  α := 1
  β₁ := 1 / 2
  β₂ := 0

/-- Round count `T = 10^16` for the partial-participation counterexample. -/
def partialT : ℕ := 10 ^ 16

private lemma partial_step_pair_lb (st : FedLADAGlobalState 1)
    (hv : ∀ j : Fin 1, (1 / 2 : ℝ) ^ 2 ≤ st.v j ∧ st.v j ≤ (2 : ℝ) ^ 2) :
    (1 / (10 : ℝ) ^ 10) ≤
      ‖globalGrad partialHetGrad1D
          ((fedLADARoundStep partialParams ({0} : Finset (Fin 2)) st
            (roundLocalGrad partialParams st partialHetGrad1D
              (fun i x (_ : Unit) ↦ partialHetGrad1D i x) (fun _ ↦ ()))).x)‖ ^ 2 +
        ‖globalGrad partialHetGrad1D st.x‖ ^ 2 := by
  let cfg := partialParams
  let g_est : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun i x _ ↦ partialHetGrad1D i x
  let ξ₀ : RoundNoise 2 cfg.K Unit := fun _ ↦ ()
  by_cases hsin : |Real.sin (st.x.ofLp 0)| ≤ 1 / (10 : ℝ) ^ 5
  · have hsin_sq : Real.sin (st.x.ofLp 0) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      have hle : |Real.sin (st.x.ofLp 0)| ≤ 1 / 2 := hsin.trans (by norm_num)
      nlinarith only [hle, abs_nonneg (Real.sin (st.x.ofLp 0))]
    have hcos_sq : (5 / 6 : ℝ) ^ 2 ≤ Real.cos (st.x.ofLp 0) ^ 2 := by
      linarith only [Real.sin_sq_add_cos_sq (st.x.ofLp 0), hsin_sq]
    have hcos_ge : (5 / 6 : ℝ) ≤ |Real.cos (st.x.ofLp 0)| := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcos_sq
    let g_0 := roundLocalGrad cfg st partialHetGrad1D g_est ξ₀ 0
    have hg1_eq : (g_0 1).ofLp 0 =
        Real.sin (st.x.ofLp 0) + (1 / 2 : ℝ) * Real.cos (st.x.ofLp 0) := by
      dsimp only [g_0]
      have h1_mem : 1 ≤ cfg.K := by norm_num [cfg, partialParams]
      rw [roundLocalGrad_def, roundClientOracle_apply_of_mem cfg _ _ _ _ le_rfl h1_mem]
      simp [g_est, partialHetGrad1D]
    have hg1_abs_ge : (1 / 3 : ℝ) ≤ |(g_0 1).ofLp 0| := by
      rw [hg1_eq]
      have htri : |(1 / 2 : ℝ) * Real.cos (st.x.ofLp 0)| - |Real.sin (st.x.ofLp 0)| ≤
          |Real.sin (st.x.ofLp 0) + (1 / 2) * Real.cos (st.x.ofLp 0)| := by
        have := abs_add_le (Real.sin (st.x.ofLp 0) + (1 / 2) * Real.cos (st.x.ofLp 0))
          (-Real.sin (st.x.ofLp 0))
        have h1 : Real.sin (st.x.ofLp 0) + 1 / 2 * Real.cos (st.x.ofLp 0) +
            -Real.sin (st.x.ofLp 0) = 1 / 2 * Real.cos (st.x.ofLp 0) := by ring
        rw [h1, abs_neg] at this
        linarith only [this]
      rw [abs_mul, abs_of_nonneg (by norm_num)] at htri
      linarith only [htri, hcos_ge, hsin]
    have hg1_abs_le : |(g_0 1).ofLp 0| ≤ 2 := by
      rw [← linfNorm_eq_abs_of_fin_one]
      exact linfNorm_roundClientOracle_le cfg partialHet1D_assumptionBoundedStochGrad2 ξ₀ 0 1 _
    have hlow : ∀ τ' : ℕ, ∀ j : Fin 1,
        (1 / 2 : ℝ) ^ 2 ≤ (fedLADALocalRollout cfg st.x st.v st.g_a g_0 τ').vHat j :=
      fun τ' j ↦ fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.g_a g_0
        ((1 / 2 : ℝ) ^ 2) (hv j).1 τ'
    have hhigh : ∀ τ' : ℕ, ∀ j : Fin 1,
        (fedLADALocalRollout cfg st.x st.v st.g_a g_0 τ').vHat j ≤ (2 : ℝ) ^ 2 :=
      fun τ' j ↦ (fedLADALocalRollout_vHat_le_of_init cfg (by norm_num [cfg, partialParams])
        (by norm_num [cfg, partialParams]) st.x st.v st.g_a g_0 (hv j).2 τ' fun s _ ↦ by
          refine (sq_apply_le_linfNorm_sq (g_0 s) j).trans ?_
          exact pow_le_pow_left₀ (linfNorm_nonneg _)
            (linfNorm_roundClientOracle_le cfg
              partialHet1D_assumptionBoundedStochGrad2 ξ₀ 0 s _) 2).2
    have hϑ_bd : ∀ τ' : ℕ,
        (1 / 2 : ℝ) ≤ (fedLADALocalRollout cfg st.x st.v st.g_a g_0 τ').vartheta.ofLp 0 ∧
        (fedLADALocalRollout cfg st.x st.v st.g_a g_0 τ').vartheta.ofLp 0 ≤ 2 := by
      intro τ'
      have hb := (fedLADALocalRollout_vartheta_bounds (ε_v := 1 / 2) (G_g := 2)
        (by norm_num) (by norm_num) (hlow τ') (hhigh τ')).1 0
      simp only [FedLADALocalState.vartheta_apply]
      norm_num at hb ⊢
      exact hb
    have hm1_eq : (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).m.ofLp 0 =
        (1 / 2 : ℝ) * (g_0 1).ofLp 0 := by
      simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_m,
        fedLADALocalInit_m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num [cfg, partialParams]
    have hx1_diff :
        |(fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).x.ofLp 0 - st.x.ofLp 0| ≤
          2 * (1 / (10 : ℝ) ^ 10) := by
      have hϑ1 := hϑ_bd 1
      have hx1_eq : (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).x.ofLp 0 - st.x.ofLp 0 =
          -cfg.η_l * ((fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).m.ofLp 0 *
            (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).vartheta.ofLp 0) := by
        simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_x,
          fedLADALocalInit_x, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hadamard_apply]
        have hα : cfg.α = 1 := rfl
        rw [hα]
        ring
      have hhalf_abs : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
      have hϑ1_abs : |(fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).vartheta.ofLp 0| =
          (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).vartheta.ofLp 0 :=
        abs_of_nonneg (by linarith only [hϑ1.1])
      rw [hx1_eq, abs_mul, abs_neg, abs_of_nonneg (by norm_num [cfg, partialParams]),
        abs_mul, hm1_eq, abs_mul, hhalf_abs, hϑ1_abs]
      have hprod : (1 / 2 : ℝ) * |(g_0 1).ofLp 0| *
          (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).vartheta.ofLp 0 ≤ 2 := by
        nlinarith only [hg1_abs_le, hϑ1.1, hϑ1.2, abs_nonneg ((g_0 1).ofLp 0)]
      have hη_eq : cfg.η_l = 1 / (10 : ℝ) ^ 10 := rfl
      rw [hη_eq]
      nlinarith only [hprod]
    have hg2_eq : (g_0 2).ofLp 0 =
        Real.sin ((fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).x.ofLp 0) +
          (1 / 2 : ℝ) * Real.cos ((fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).x.ofLp 0) := by
      dsimp only [g_0]
      have h2_mem : 2 ≤ cfg.K := by norm_num [cfg, partialParams]
      rw [roundLocalGrad_def,
        roundClientOracle_apply_of_mem cfg _ _ _ _ (by decide) h2_mem,
        roundLocalRollout_eq_fedLADALocalRollout]
      simp [g_est, partialHetGrad1D]
    have hg2_diff : |(g_0 2).ofLp 0 - (g_0 1).ofLp 0| ≤ 4 * (1 / (10 : ℝ) ^ 10) := by
      have hlip := partialHet1D_assumptionSmoothness.lipschitz 0
        (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).x st.x
      rw [norm_eq_abs_of_fin_one, norm_eq_abs_of_fin_one] at hlip
      simp only [PiLp.sub_apply, partialHetGrad1D_apply, Fin.isValue, ↓reduceIte] at hlip
      rw [hg2_eq, hg1_eq]
      exact hlip.trans (by linarith only [hx1_diff])
    have hm2_eq : (fedLADALocalRollout cfg st.x st.v st.g_a g_0 2).m.ofLp 0 =
        (1 / 2 : ℝ) * (g_0 2).ofLp 0 + (1 / 4 : ℝ) * (g_0 1).ofLp 0 := by
      simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_m,
        fedLADALocalInit_m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      have hβ1 : cfg.β₁ = 1 / 2 := rfl
      rw [hβ1]
      ring
    let D := (roundAdaptiveDirection cfg ({0} : Finset (Fin 2)) st
      (roundLocalGrad cfg st partialHetGrad1D g_est ξ₀)).ofLp 0
    have hdir_eq :
        D = (1 / 2 : ℝ) * ((fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).m.ofLp 0 *
            (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).vartheta.ofLp 0 +
          (fedLADALocalRollout cfg st.x st.v st.g_a g_0 2).m.ofLp 0 *
            (fedLADALocalRollout cfg st.x st.v st.g_a g_0 2).vartheta.ofLp 0) := by
      dsimp only [D]
      rw [roundAdaptiveDirection_def, PiLp.smul_apply, smul_eq_mul, sum_apply_ce]
      have hIcc : Finset.Icc 1 cfg.K = {1, 2} := by decide
      have hcard : (({0} : Finset (Fin 2)).card : ℝ) * (cfg.K : ℝ) = 2 := by
        norm_num [cfg, partialParams]
      rw [hcard, Finset.sum_singleton, sum_apply_ce, hIcc, Finset.sum_pair (by decide)]
      simp only [hadamard_apply, g_0]
    have hsign : ∀ sgn : ℝ, |sgn| = 1 → (1 / 3 : ℝ) ≤ sgn * (g_0 1).ofLp 0 →
        1 / 12 ≤ sgn * D ∧ sgn * D ≤ 4 := by
      intro sgn hsgn hsg1
      have hg2_sgn : (1 / 4 : ℝ) ≤ sgn * (g_0 2).ofLp 0 := by
        have hsub : |sgn * (g_0 2).ofLp 0 - sgn * (g_0 1).ofLp 0| ≤ 4 * (1 / (10 : ℝ) ^ 10) := by
          have : sgn * (g_0 2).ofLp 0 - sgn * (g_0 1).ofLp 0 =
              sgn * ((g_0 2).ofLp 0 - (g_0 1).ofLp 0) := by ring
          rw [this, abs_mul, hsgn, one_mul]
          exact hg2_diff
        linarith only [(abs_le.mp hsub).1, hsg1]
      have hm1_sg : (1 / 6 : ℝ) ≤ sgn * (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).m.ofLp 0 ∧
          sgn * (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).m.ofLp 0 ≤ 2 := by
        rw [hm1_eq]
        have hle2 : sgn * (g_0 1).ofLp 0 ≤ 2 := by
          have : sgn * (g_0 1).ofLp 0 ≤ |sgn * (g_0 1).ofLp 0| := le_abs_self _
          rw [abs_mul, hsgn, one_mul] at this
          linarith only [this, hg1_abs_le]
        constructor <;> linarith only [hsg1, hle2]
      have hm2_sg : (1 / 6 : ℝ) ≤ sgn * (fedLADALocalRollout cfg st.x st.v st.g_a g_0 2).m.ofLp 0 ∧
          sgn * (fedLADALocalRollout cfg st.x st.v st.g_a g_0 2).m.ofLp 0 ≤ 2 := by
        rw [hm2_eq]
        have hg2_abs : |(g_0 2).ofLp 0| ≤ 2 := by
          rw [← linfNorm_eq_abs_of_fin_one]
          exact linfNorm_roundClientOracle_le cfg partialHet1D_assumptionBoundedStochGrad2 ξ₀ 0 2 _
        have hle2_1 : sgn * (g_0 1).ofLp 0 ≤ 2 := by
          have : sgn * (g_0 1).ofLp 0 ≤ |sgn * (g_0 1).ofLp 0| := le_abs_self _
          rw [abs_mul, hsgn, one_mul] at this
          linarith only [this, hg1_abs_le]
        have hle2_2 : sgn * (g_0 2).ofLp 0 ≤ 2 := by
          have : sgn * (g_0 2).ofLp 0 ≤ |sgn * (g_0 2).ofLp 0| := le_abs_self _
          rw [abs_mul, hsgn, one_mul] at this
          linarith only [this, hg2_abs]
        constructor <;> linarith only [hsg1, hg2_sgn, hle2_1, hle2_2]
      have hϑ1 := hϑ_bd 1
      have hϑ2 := hϑ_bd 2
      rw [hdir_eq]
      have hmul1_low : (1 / 12 : ℝ) ≤
          (sgn * (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).m.ofLp 0) *
            (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).vartheta.ofLp 0 := by
        nlinarith only [hm1_sg.1, hϑ1.1]
      have hmul1_hi :
          (sgn * (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).m.ofLp 0) *
            (fedLADALocalRollout cfg st.x st.v st.g_a g_0 1).vartheta.ofLp 0 ≤ 4 := by
        nlinarith only [hm1_sg.1, hm1_sg.2, hϑ1.1, hϑ1.2]
      have hmul2_low : (1 / 12 : ℝ) ≤
          (sgn * (fedLADALocalRollout cfg st.x st.v st.g_a g_0 2).m.ofLp 0) *
            (fedLADALocalRollout cfg st.x st.v st.g_a g_0 2).vartheta.ofLp 0 := by
        nlinarith only [hm2_sg.1, hϑ2.1]
      have hmul2_hi :
          (sgn * (fedLADALocalRollout cfg st.x st.v st.g_a g_0 2).m.ofLp 0) *
            (fedLADALocalRollout cfg st.x st.v st.g_a g_0 2).vartheta.ofLp 0 ≤ 4 := by
        nlinarith only [hm2_sg.1, hm2_sg.2, hϑ2.1, hϑ2.2]
      constructor <;> linarith only [hmul1_low, hmul1_hi, hmul2_low, hmul2_hi]
    have hdir_abs : 1 / 12 ≤ |D| ∧ |D| ≤ 4 := by
      rcases le_or_gt 0 ((g_0 1).ofLp 0) with hg1_nn | hg1_neg
      · have h1 := hsign 1 (by norm_num) (by rwa [one_mul, ← abs_of_nonneg hg1_nn])
        rw [one_mul] at h1
        rw [abs_of_nonneg (by linarith only [h1.1])]
        exact h1
      · have hg1_rew : (-1 : ℝ) * (g_0 1).ofLp 0 = |(g_0 1).ofLp 0| := by
          rw [abs_of_neg hg1_neg]; ring
        have h1 := hsign (-1) (by norm_num) (by rw [hg1_rew]; exact hg1_abs_ge)
        have hneg_abs : |D| = -1 * D := by
          rw [← abs_neg, neg_eq_neg_one_mul]
          exact abs_of_nonneg (by linarith only [h1.1])
        rw [hneg_abs]
        exact h1
    let step := fedLADARoundStep cfg ({0} : Finset (Fin 2)) st
      (roundLocalGrad cfg st partialHetGrad1D g_est ξ₀)
    have hstep_sub : st.x.ofLp 0 - step.x.ofLp 0 = (1 / 1000 : ℝ) * D := by
      have hx := fedLADARoundStep_x_sub_eq cfg (Finset.singleton_nonempty 0) st
        (roundLocalGrad cfg st partialHetGrad1D g_est ξ₀)
      have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hx
      have hα : cfg.α = 1 := rfl
      have hprod : cfg.η_g * cfg.η_l * (cfg.K : ℝ) = 1 / 1000 := by
        norm_num [cfg, partialParams]
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hprod, PiLp.add_apply,
        PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hα,
        one_mul, sub_self, zero_mul, add_zero] at hx0
      exact hx0
    let δ := step.x.ofLp 0 - st.x.ofLp 0
    have hδ_abs : 1 / 12000 ≤ |δ| ∧ |δ| ≤ 1 := by
      have hδ_neg : δ = -((1 / 1000 : ℝ) * D) := by
        dsimp only [δ]
        have h1 : step.x.ofLp 0 - st.x.ofLp 0 = -(st.x.ofLp 0 - step.x.ofLp 0) := by ring
        rw [h1, hstep_sub]
      rw [hδ_neg, abs_neg, abs_mul, abs_of_nonneg (by norm_num)]
      constructor <;> linarith only [hdir_abs.1, hdir_abs.2]
    have hsep := abs_sin_add_ge_of_abs_sin_le hsin (by norm_num) (by norm_num) hδ_abs.1 hδ_abs.2
    have hadd_eq : st.x.ofLp 0 + δ = step.x.ofLp 0 := by dsimp only [δ]; ring
    rw [hadd_eq] at hsep
    have hsin_step : (1 / (10 : ℝ) ^ 5) ≤ |Real.sin (step.x.ofLp 0)| := by linarith only [hsep]
    have hsq_step : (1 / (10 : ℝ) ^ 10) ≤ ‖globalGrad partialHetGrad1D step.x‖ ^ 2 := by
      rw [globalGrad_partialHetGrad1D, norm_eq_abs_of_fin_one, trigGrad1D_apply]
      nlinarith only [hsin_step, sq_nonneg |Real.sin (step.x.ofLp 0)|]
    exact hsq_step.trans (le_add_of_nonneg_right (sq_nonneg _))
  · have hsin_gt : (1 / (10 : ℝ) ^ 5) < |Real.sin (st.x.ofLp 0)| := lt_of_not_ge hsin
    have hsq_st : (1 / (10 : ℝ) ^ 10) ≤ ‖globalGrad partialHetGrad1D st.x‖ ^ 2 := by
      rw [globalGrad_partialHetGrad1D, norm_eq_abs_of_fin_one, trigGrad1D_apply]
      nlinarith only [hsin_gt, sq_nonneg |Real.sin (st.x.ofLp 0)|]
    exact hsq_st.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- **Counterexample to Applying `constPsi_repaired` under Partial Participation (`S < m`) and
Heterogeneity (`σ_g > 0`)**:
On `EuclideanSpace ℝ (Fin 1)` with `m = 2, S = 1, K = 2, σ_g = 1/2, σ_l = 0, σ_u = 1, L = 2`,
`G_g = 2, G_ϑ = 2, ϑ_min = 1/2, β₁ = 1/2, β₂ = 0, α = 1, η_l = 10^-10, η_g = 5 * 10^6`
(`η_eff = 10^-3`, `T = 10^16`, `x₀ = 0`):
1. Every standing assumption and step-size bound (including `4 * L * G_ϑ * η_eff ≤ 1` and the
   partial-participation step-size bound `36 * L * G_ϑ * η_eff * partialRatio m S ≤ C`) holds;
2. Yet `rhs_repaired` (which omits the `partialRatio * σ_g^2` residual) is strictly smaller than
   the trajectory expectation average `1 / T ∑ 𝔼‖∇F(z^t)‖^2` (whereas `constPsi_partial` holds). -/
theorem theorem_3_5_repaired_partial_counterexample :
    let cfg := partialParams
    let T := partialT
    let F_loc := partialHetObj1D
    let gradF_loc := partialHetGrad1D
    let g_est : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun i x _ ↦ partialHetGrad1D i x
    let μ := (Measure.dirac () : Measure Unit)
    let L : ℝ := 2
    let G_g : ℝ := 2
    let f_star : ℝ := 0
    let σ_l : ℝ := 0
    let σ_g : ℝ := 1 / 2
    let σ_u : ℝ := 1
    let G_ϑ : ℝ := 2
    let ϑ_min : ℝ := 1 / 2
    let a : ℝ := 1 / (2 * (cfg.K : ℝ) - 1)
    let μ_y : ℝ := 1
    let m : ℕ := 2
    let S : ℕ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let C := constC cfg.β₁ cfg.K
    let rhs_repaired : ℝ :=
      (globalObj F_loc x₀ - f_star) / (cfg.effLR * cfg.η_l * C * ϑ_min * (T : ℝ)) +
        constPsi_repaired cfg 1 S T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ_y
    AssumptionSmoothness F_loc gradF_loc L ∧
      AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l ∧
      AssumptionBoundedStochGrad2 gradF_loc g_est G_g ∧
      AssumptionBoundedHeterogeneity gradF_loc σ_g ∧
      (∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) ∧
      (∀ x, f_star ≤ globalObj F_loc x) ∧
      4 * L * G_ϑ * (cfg.effLR * cfg.η_l) ≤ 1 ∧
      36 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m S ≤ C ∧
      cfg.effLR * cfg.η_l ≤
        min (1 / (4 * L))
          (cfg.β₁ * (S : ℝ) * ((m : ℝ) - 1) * (1 + μ_y) /
            (32 * ((m : ℝ) - (S : ℝ)) * L * G_ϑ)) ∧
      cfg.η_l ≤ 1 / (2 * √(2 * cfg.α * (1 - cfg.β₁) * (cfg.K : ℝ)) * G_ϑ * L) ∧
      16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1 ∧
      rhs_repaired <
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω : TrajSample m cfg.K Unit,
            ‖globalGrad gradF_loc ((trajRollout cfg gradF_loc g_est x₀ ω t).z cfg)‖ ^ 2
            ∂trajMeasure m S cfg.K μ := by
  dsimp only
  have hGrad_meas : ∀ i : Fin 2, Measurable (partialHetGrad1D i) :=
    (measurable_of_assumptionSmoothness partialHet1D_assumptionSmoothness).1
  have hp₀_mass :
      (roundMeasure 2 1 partialParams.K (Measure.dirac () : Measure Unit)
        {(({0} : Finset (Fin 2)), fun _ ↦ ())}).toReal = 1 / 2 := by
    have hmem : ({0} : Finset (Fin 2)) ∈
        Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) := by
      decide
    rw [roundMeasure_singleton_toReal (Measure.dirac ()) hmem (fun _ ↦ ())]
    simp [partialParams]
  have havg_lb :
      ((partialT - 1 : ℕ) : ℝ) / (2 * (partialT : ℝ)) *
          ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 10)) ≤
        (1 / (partialT : ℝ)) * ∑ t ∈ Finset.range partialT,
          ∫ ω : TrajSample 2 partialParams.K Unit,
            ‖globalGrad partialHetGrad1D
              ((trajRollout partialParams partialHetGrad1D
                (fun i x (_ : Unit) ↦ partialHetGrad1D i x) 0 ω t).z partialParams)‖ ^ 2
            ∂trajMeasure 2 1 partialParams.K (Measure.dirac ()) :=
    traj_pair_grad_sq_ge (Measure.dirac ()) partialParams (by decide) (by decide) (by decide)
      (by norm_num [partialParams]) (by norm_num [partialParams]) rfl
      (by norm_num [partialParams]) (by norm_num [partialParams])
      partialHetGrad1D (fun i x (_ : Unit) ↦ partialHetGrad1D i x) hGrad_meas
      partialHet1D_assumptionBoundedStochGrad1.meas partialHet1D_assumptionBoundedStochGrad2
      0 hp₀_mass.symm.le (by positivity) partial_step_pair_lb (by decide : 2 ≤ partialT)
  refine ⟨partialHet1D_assumptionSmoothness, partialHet1D_assumptionBoundedStochGrad1,
    partialHet1D_assumptionBoundedStochGrad2, partialHet1D_assumptionBoundedHeterogeneity,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [globalGrad_partialHetGrad1D]
    have h := norm_trigGrad1D_le_one x
    nlinarith [norm_nonneg (trigGrad1D x)]
  · intro x
    rw [globalObj_partialHetObj1D]
    exact trigObj1D_nonneg x
  · norm_num [partialParams, FedLADAParams.effLR_def]
  · norm_num [partialParams, FedLADAParams.effLR_def, partialRatio_def, constC_def]
  · rw [le_min_iff]
    constructor <;> norm_num [partialParams, FedLADAParams.effLR_def]
  · have hsqrt : √(2 * partialParams.α * (1 - partialParams.β₁) * (partialParams.K : ℝ)) = √2 := by
      have : 2 * partialParams.α * (1 - partialParams.β₁) * (partialParams.K : ℝ) = 2 := by
        norm_num [partialParams]
      rw [this]
    rw [hsqrt]
    have hsq2 : √2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    calc
      partialParams.η_l = 1 / (10 : ℝ) ^ 10 := rfl
      _ ≤ 1 / (2 * 2 * 2 * 2) := by norm_num
      _ ≤ 1 / (2 * √2 * 2 * 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
  · norm_num [partialParams]
  · have hrhs_lt :
        (globalObj partialHetObj1D 0 - 0) /
            (partialParams.effLR * partialParams.η_l *
              constC partialParams.β₁ partialParams.K * (1 / 2) * (partialT : ℝ)) +
          constPsi_repaired partialParams 1 1 partialT 2 2 2 (1 / 2) 0 (1 / 2) 1
            (1 / (2 * (partialParams.K : ℝ) - 1)) 1 <
          ((partialT - 1 : ℕ) : ℝ) / (2 * (partialT : ℝ)) *
            ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 10)) := by
      rw [globalObj_partialHetObj1D]
      have h0 : trigObj1D 0 = 0 := by
        change 1 - Real.cos ((0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) = 0
        simp
      rw [h0]
      norm_num [partialParams, partialT, FedLADAParams.effLR_def, constPsi_repaired_def,
        constC_def, constC1_def, constC2_repaired_def, constC3_def, constGc_repaired_def,
        constSigmaSq_def]
    exact lt_of_lt_of_le hrhs_lt havg_lb

end PartialParticipationCounterexample

end

end Papers.arxiv_2308_00522
