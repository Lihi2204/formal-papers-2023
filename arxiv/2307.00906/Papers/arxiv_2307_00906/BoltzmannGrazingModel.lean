module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00906.BoltzmannGrazingLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Concrete Non-Vacuity Model for the Outer-Integral Boltzmann Grazing Limit

Unconditional joint non-vacuity witness for the outer-integral Boltzmann-to-Fokker–Planck grazing
limit `Papers.arxiv_2307_00906.tendsto_scaledJointBoltzmannWeakRHS_div_eps` in Section 3.2 of
Giacomo Albi, Elisa Calzola, and Giacomo Dimarco, *"A data-driven kinetic model for opinion dynamics
with social network contacts"*, `arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36 (2025), 264–290),
proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2307_00906.tendsto_scaledJointBoltzmannWeakRHS_div_eps_nonvacuous`: unconditional
  joint witness on product indicator density $f = \mathbf{1}_{(0,1)\times(1,2)}$,
  $\varphi(v, c) = \sin v + \cos c$, $P \equiv 1$, $D(v, c) = 1 - v^2$, and i.i.d. symmetric
  uniform fluctuations $(\xi, \xi_*, \eta, \eta_*)$ of amplitude $\sqrt{3\epsilon}$.

## Source correspondence

* Section 3.2 (`arxiv_v2.tex:418-564`): Eqs. (3.36)–(3.39) (`arxiv_v2.tex:512-562`).
-/

public section

namespace Papers.arxiv_2307_00906

open Filter MeasureTheory ProbabilityTheory Set Topology

private lemma iteratedDeriv_three_sin (x : ℝ) : iteratedDeriv 3 Real.sin x = -Real.cos x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  simp [Real.deriv_sin]

private lemma iteratedDeriv_three_cos (x : ℝ) : iteratedDeriv 3 Real.cos x = Real.sin x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  simp [Real.deriv_sin, Real.deriv_cos]

/-- Joint non-vacuity witness for `tendsto_scaledJointBoltzmannWeakRHS_div_eps`: product indicator
density $f = \mathbf{1}_{(0,1)\times(1,2)}$ on $[-1, 1] \times (0, \infty)$, smooth bounded
observable $\varphi(v, c) = \sin v + \cos c$, $P \equiv 1$, $D(v, c) = 1 - v^2$, and i.i.d.
symmetric uniform noise $(\xi, \xi_*, \eta, \eta_*)$ with amplitude $\sqrt{3\epsilon}$. -/
theorem tendsto_scaledJointBoltzmannWeakRHS_div_eps_nonvacuous :
    let P : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 1
    let D : ℝ → ℝ → ℝ := fun v _ ↦ 1 - v ^ 2
    let f : ℝ → ℝ → ℝ := fun v c ↦ (Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2).indicator (fun _ ↦ 1) (v, c)
    let φ : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.1 + Real.cos p.2
    ∃ (Pnoise : ℝ → Measure (ℝ × ℝ × ℝ × ℝ)) (_ : ∀ ε, IsProbabilityMeasure (Pnoise ε)),
      (∀ ε ∈ Ioc (0 : ℝ) 1,
        (Pnoise ε).map (fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)) = Pnoise ε) ∧
      Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2) stateMeasure ∧
      ∫ zStar : ℝ × ℝ, f zStar.1 zStar.2 ∂stateMeasure = 1 ∧
      Tendsto (fun ε ↦ scaledJointBoltzmannWeakRHS ε 1 (1 / 2) 1 1 P D (Pnoise ε) f φ / ε)
        (𝓝[>] 0)
        (𝓝 (jointFokkerPlanckWeakMainRHS 1 (1 / 2) 1 1 1 1 P D f (fun v c ↦ φ (v, c)))) := by
  intro P D f φ
  let B : ℝ → ℝ := fun ε ↦ if 0 < ε then Real.sqrt (3 * ε) else 1
  have hB_pos : ∀ ε : ℝ, 0 < B ε := fun ε ↦ by
    by_cases hε : 0 < ε
    · simp only [B, hε, ↓reduceIte]; exact Real.sqrt_pos.mpr (by positivity)
    · simp only [B, hε, ↓reduceIte]; exact zero_lt_one
  let U : ℝ → Measure ℝ := fun ε ↦ TauCeti.Probability.uniformMeasure (-B ε) (B ε)
  have hU_prob : ∀ ε : ℝ, IsProbabilityMeasure (U ε) := fun ε ↦
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [hB_pos ε])
  let Pnoise : ℝ → Measure (ℝ × ℝ × ℝ × ℝ) := fun ε ↦
    (U ε).prod ((U ε).prod ((U ε).prod (U ε)))
  have hP_prob : ∀ ε : ℝ, IsProbabilityMeasure (Pnoise ε) := fun ε ↦ by
    have := hU_prob ε
    dsimp only [Pnoise]; infer_instance
  have hSymm : ∀ ε ∈ Ioc (0 : ℝ) 1,
      (Pnoise ε).map (fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)) = Pnoise ε := by
    intro ε _
    have := hU_prob ε
    let μ2 := (U ε).prod (U ε)
    let swap3 : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun p ↦ (Prod.swap p.1, Prod.swap p.2)
    have hSwap3 : MeasurePreserving swap3 (μ2.prod μ2) (μ2.prod μ2) :=
      Measure.measurePreserving_swap.prod Measure.measurePreserving_swap
    have hAssoc : (μ2.prod μ2).map MeasurableEquiv.prodAssoc = Pnoise ε :=
      Measure.prodAssoc_prod
    let σSwap : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
    have hComp : σSwap ∘ MeasurableEquiv.prodAssoc = MeasurableEquiv.prodAssoc ∘ swap3 := rfl
    rw [← hAssoc, Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable, hComp,
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop), hSwap3.map_eq]
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hS_vol : stateMeasure S = 1 := by
    have hsub1 : Ioo (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
    have hsub2 : Ioo (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun c hc ↦ zero_lt_one.trans hc.1
    rw [stateMeasure_def, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left hsub1, inter_eq_self_of_subset_left hsub2,
      Real.volume_Ioo, Real.volume_Ioo]
    norm_num
  have hf_int : Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2) stateMeasure := by
    have hS_fin : stateMeasure S < ⊤ := by rw [hS_vol]; exact ENNReal.one_lt_top
    exact (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin.ne)
  have hMass : ∫ zStar : ℝ × ℝ, f zStar.1 zStar.2 ∂stateMeasure = 1 := by
    change ∫ zStar : ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ)) zStar ∂stateMeasure = 1
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, hS_vol, ENNReal.toReal_one]
  refine ⟨Pnoise, hP_prob, hSymm, hf_int, hMass, ?_⟩
  have : SigmaFinite stateMeasure := by rw [stateMeasure_def]; infer_instance
  have hφ : ContDiff ℝ 3 φ :=
    (Real.contDiff_sin.comp contDiff_fst).add (Real.contDiff_cos.comp contDiff_snd)
  have hB3 : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ 2 := by
    intro z
    let L1 := ContinuousLinearMap.fst ℝ ℝ ℝ
    let L2 := ContinuousLinearMap.snd ℝ ℝ ℝ
    have h1 : ContDiff ℝ 3 (Real.sin ∘ L1) :=
      (Real.contDiff_sin (n := 3)).comp L1.contDiff
    have h2 : ContDiff ℝ 3 (Real.cos ∘ L2) :=
      (Real.contDiff_cos (n := 3)).comp L2.contDiff
    have heq : φ = (Real.sin ∘ L1) + (Real.cos ∘ L2) := by ext p; rfl
    rw [heq, iteratedFDeriv_add h1 h2]
    refine (norm_add_le _ _).trans ?_
    have hb1 : ‖iteratedFDeriv ℝ 3 (Real.sin ∘ L1) z‖ ≤ 1 := by
      have hle := L1.norm_iteratedFDeriv_comp_right_le (Real.contDiff_sin (n := ⊤)) z
        (i := 3) (by norm_num)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_three_sin,
        Real.norm_eq_abs, abs_neg] at hle
      have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
        rw [one_mul, Prod.norm_def]
        change ‖p.1‖ ≤ max ‖p.1‖ ‖p.2‖
        exact le_max_left _ _
      calc _ ≤ |Real.cos (L1 z)| * ‖L1‖ ^ 3 := hle
        _ ≤ 1 * 1 ^ 3 := mul_le_mul (Real.abs_cos_le_one _)
            (pow_le_pow_left₀ (norm_nonneg _) hL1 3) (by positivity) zero_le_one
        _ = 1 := by norm_num
    have hb2 : ‖iteratedFDeriv ℝ 3 (Real.cos ∘ L2) z‖ ≤ 1 := by
      have hle := L2.norm_iteratedFDeriv_comp_right_le (Real.contDiff_cos (n := ⊤)) z
        (i := 3) (by norm_num)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_three_cos,
        Real.norm_eq_abs] at hle
      have hL2 : ‖L2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
        rw [one_mul, Prod.norm_def]
        change ‖p.2‖ ≤ max ‖p.1‖ ‖p.2‖
        exact le_max_right _ _
      calc _ ≤ |Real.sin (L2 z)| * ‖L2‖ ^ 3 := hle
        _ ≤ 1 * 1 ^ 3 := mul_le_mul (Real.abs_sin_le_one _)
            (pow_le_pow_left₀ (norm_nonneg _) hL2 3) (by positivity) zero_le_one
        _ = 1 := by norm_num
    linarith
  have mp1 : ∀ ε, MeasurePreserving (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1) (Pnoise ε) (U ε) :=
    fun ε ↦ by have := hU_prob ε; exact measurePreserving_fst
  have mp3 : ∀ ε, MeasurePreserving (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) (Pnoise ε) (U ε) :=
    fun ε ↦ by
      have := hU_prob ε
      exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hcomp1 : ∀ (ε : ℝ) (g : ℝ → ℝ), AEStronglyMeasurable g (U ε) →
      ∫ ω, g ω.1 ∂(Pnoise ε) = ∫ x, g x ∂(U ε) := fun ε g hg ↦ by
    have hmap : (Pnoise ε).map (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1) = U ε := (mp1 ε).map_eq
    have hg' : AEStronglyMeasurable g ((Pnoise ε).map (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1)) := by
      rwa [hmap]
    rw [← integral_map (by fun_prop) hg', hmap]
  have hcomp3 : ∀ (ε : ℝ) (g : ℝ → ℝ), AEStronglyMeasurable g (U ε) →
      ∫ ω, g ω.2.2.1 ∂(Pnoise ε) = ∫ x, g x ∂(U ε) := fun ε g hg ↦ by
    have hmap : (Pnoise ε).map (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) = U ε := (mp3 ε).map_eq
    have hg' : AEStronglyMeasurable g ((Pnoise ε).map (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1)) := by
      rwa [hmap]
    rw [← integral_map (by fun_prop) hg', hmap]
  have hIndep : ∀ ε ∈ Ioc (0 : ℝ) 1,
      IndepFun (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1) (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) (Pnoise ε) := by
    intro ε _; have := hU_prob ε
    exact ProbabilityTheory.indepFun_prod (X := id) (Y := fun p : ℝ × ℝ × ℝ ↦ p.2.1)
      measurable_id (measurable_fst.comp measurable_snd)
  have hU_memLp : ∀ ε : ℝ, MemLp id 3 (U ε) := fun ε ↦ by
    have := hU_prob ε
    refine MemLp.of_bound measurable_id.aestronglyMeasurable (B ε) ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  have hU_m1 : ∀ ε : ℝ, ∫ x, x ∂(U ε) = 0 := fun ε ↦ by
    rw [TauCeti.Probability.integral_id_uniformMeasure (by linarith [hB_pos ε])]; ring
  have hU_m2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ x, x ^ 2 ∂(U ε) = ε := fun ε hε ↦ by
    have := hU_prob ε
    have hv := variance_eq_integral (μ := U ε) aemeasurable_id
    have hv2 := TauCeti.Probability.variance_id_uniformMeasure (a := -B ε) (b := B ε)
      (by linarith [hB_pos ε])
    simp only [id_eq, hU_m1 ε, sub_zero] at hv
    have hε_pos : 0 < ε := hε.1
    have hBsq : B ε ^ 2 = 3 * ε := by
      simp only [B, hε_pos, ↓reduceIte]
      exact Real.sq_sqrt (by linarith)
    linarith [show (B ε - -B ε) ^ 2 / 12 = B ε ^ 2 / 3 by ring]
  have hU_m3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ x, |x| ^ 3 ∂(U ε) ≤ 3 * Real.sqrt 3 * ε ^ (3 / 2 : ℝ) := by
    intro ε hε
    have := hU_prob ε
    have hε_pos : 0 < ε := hε.1
    have hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) (U ε) :=
      ((hU_memLp ε).integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
    have hB3_eq : (B ε) ^ 3 = 3 * Real.sqrt 3 * ε ^ (3 / 2 : ℝ) := by
      simp only [B, hε_pos, ↓reduceIte]
      have hsq : Real.sqrt (3 * ε) ^ 2 = 3 * ε := Real.sq_sqrt (by linarith)
      calc Real.sqrt (3 * ε) ^ 3 = Real.sqrt (3 * ε) ^ 2 * Real.sqrt (3 * ε) := by ring
        _ = (3 * ε) * (Real.sqrt 3 * Real.sqrt ε) := by rw [hsq, Real.sqrt_mul (by norm_num)]
        _ = 3 * Real.sqrt 3 * (ε * Real.sqrt ε) := by ring
        _ = 3 * Real.sqrt 3 * ε ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow ε, ← Real.rpow_one_add' hε_pos.le (by norm_num)]
          norm_num
    refine (integral_mono_ae hint3
        (integrable_const (3 * Real.sqrt 3 * ε ^ (3 / 2 : ℝ))) ?_).trans_eq ?_
    · filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
      have hax : |x| ≤ B ε := abs_le.mpr ⟨hx.1.le, hx.2⟩
      exact (pow_le_pow_left₀ (abs_nonneg _) hax 3).trans_eq hB3_eq
    · rw [integral_const, probReal_univ, one_smul]
  have hξLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1) 3 (Pnoise ε) :=
    fun ε _ ↦ (hU_memLp ε).comp_measurePreserving (mp1 ε)
  have hηLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) 3 (Pnoise ε) :=
    fun ε _ ↦ (hU_memLp ε).comp_measurePreserving (mp3 ε)
  have hξ1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.1 ∂(Pnoise ε) = 0 := fun ε _ ↦
    (hcomp1 ε (fun x ↦ x) measurable_id.aestronglyMeasurable).trans (hU_m1 ε)
  have hξ2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.1 ^ 2 ∂(Pnoise ε) = ε * (1 : ℝ) ^ 2 := fun ε hε ↦ by
    rw [hcomp1 ε (fun x ↦ x ^ 2) (by fun_prop), hU_m2 ε hε, one_pow, mul_one]
  have hξ3 : ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∫ ω, |ω.1| ^ 3 ∂(Pnoise ε) ≤ (3 * Real.sqrt 3) * ε ^ (3 / 2 : ℝ) := fun ε hε ↦ by
    rw [hcomp1 ε (fun x ↦ |x| ^ 3) (by fun_prop)]; exact hU_m3 ε hε
  have hη1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.2.2.1 ∂(Pnoise ε) = 0 := fun ε _ ↦
    (hcomp3 ε (fun x ↦ x) measurable_id.aestronglyMeasurable).trans (hU_m1 ε)
  have hη2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.2.2.1 ^ 2 ∂(Pnoise ε) = ε * (1 : ℝ) ^ 2 := fun ε hε ↦ by
    rw [hcomp3 ε (fun x ↦ x ^ 2) (by fun_prop), hU_m2 ε hε, one_pow, mul_one]
  have hη3 : ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∫ ω, |ω.2.2.1| ^ 3 ∂(Pnoise ε) ≤ (3 * Real.sqrt 3) * ε ^ (3 / 2 : ℝ) := fun ε hε ↦ by
    rw [hcomp3 ε (fun x ↦ |x| ^ 3) (by fun_prop)]; exact hU_m3 ε hε
  have hφ_bd : ∀ z : ℝ × ℝ, |φ z| ≤ 2 := fun z ↦
    (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one z.1, Real.abs_cos_le_one z.2])
  have hφ_meas : Measurable φ := (Real.continuous_sin.comp continuous_fst).add
    (Real.continuous_cos.comp continuous_snd) |>.measurable
  have hdφv : ∀ v c : ℝ, deriv (fun w ↦ φ (w, c)) v = Real.cos v := fun v c ↦
    (((Real.hasDerivAt_sin v).add_const (Real.cos c))).deriv
  have hd2φv : ∀ v c : ℝ, iteratedDeriv 2 (fun w ↦ φ (w, c)) v = -Real.sin v := fun v c ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show (deriv (fun w ↦ φ (w, c))) = Real.cos from funext fun w ↦ hdφv w c, Real.deriv_cos]
  have hdφc : ∀ v c : ℝ, deriv (fun y ↦ φ (v, y)) c = -Real.sin c := fun v c ↦
    (((Real.hasDerivAt_cos c).const_add (Real.sin v))).deriv
  have hd2φc : ∀ v c : ℝ, iteratedDeriv 2 (fun y ↦ φ (v, y)) c = -Real.cos c := fun v c ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show (deriv (fun y ↦ φ (v, y))) = fun y ↦ -Real.sin y from funext fun y ↦ hdφc v y]
    exact (Real.hasDerivAt_sin c).neg.deriv
  have hdvcφ : ∀ v c : ℝ, deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v = 0 := fun v c ↦ by
    rw [show (fun w ↦ deriv (fun y ↦ φ (w, y)) c) = fun _ ↦ -Real.sin c from
      funext fun w ↦ hdφc w c]
    simp
  have hIntφ_pt : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z zStar : ℝ × ℝ,
      Integrable (fun ω ↦ φ (opinionPost (ε * 1) P D z.1 zStar.1 z.2 zStar.2 ω.1,
        rescaledContactPost ε (1 / 2) 1 1 z.2 ω.2.2.1) - φ z) (Pnoise ε) := by
    intro ε _ z zStar
    have := hP_prob ε
    refine Integrable.of_bound ?_ 4 (ae_of_all _ fun ω ↦ ?_)
    · have h1 : Measurable (fun ω : ℝ × ℝ × ℝ × ℝ ↦
          opinionPost (ε * 1) P D z.1 zStar.1 z.2 zStar.2 ω.1) := by
        simp_rw [opinionPost_apply]; fun_prop
      have h2 : Measurable (fun ω : ℝ × ℝ × ℝ × ℝ ↦
          rescaledContactPost ε (1 / 2) 1 1 z.2 ω.2.2.1) := by
        simp_rw [rescaledContactPost_def]; fun_prop
      exact ((hφ_meas.comp (h1.prodMk h2)).sub measurable_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add (hφ_bd _) (hφ_bd _)).trans_eq (by norm_num))
  have hSS_fin : (stateMeasure.prod stateMeasure) (S ×ˢ S) < ⊤ := by
    rw [Measure.prod_prod, hS_vol, one_mul]; exact ENNReal.one_lt_top
  have hf_meas : Measurable (fun z : ℝ × ℝ ↦ f z.1 z.2) :=
    measurable_const.indicator hS_meas
  have hS_int_const : ∀ (C : ℝ) (g : ℝ × ℝ → ℝ),
      AEStronglyMeasurable g stateMeasure →
      (∀ z, z ∈ S → |g z| ≤ C) → (∀ z, z ∉ S → g z = 0) →
      Integrable g stateMeasure := fun C g hg hbd hoff ↦ by
    have hS_fin : stateMeasure S < ⊤ := by rw [hS_vol]; exact ENNReal.one_lt_top
    refine ((integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin.ne) :
        Integrable (S.indicator (fun _ ↦ C)) stateMeasure).mono' hg (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]; exact hbd z hz
    · rw [indicator_of_notMem hz, hoff z hz, abs_zero]
  have hSS_int_const : ∀ (C : ℝ) (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ),
      AEStronglyMeasurable g (stateMeasure.prod stateMeasure) →
      (∀ p, p ∈ S ×ˢ S → |g p| ≤ C) → (∀ p, p ∉ S ×ˢ S → g p = 0) →
      Integrable g (stateMeasure.prod stateMeasure) := fun C g hg hbd hoff ↦ by
    refine ((integrable_indicator_iff (hS_meas.prod hS_meas)).mpr
        (integrableOn_const hSS_fin.ne) :
        Integrable ((S ×ˢ S).indicator (fun _ ↦ C))
          (stateMeasure.prod stateMeasure)).mono' hg (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ S ×ˢ S
    · rw [indicator_of_mem hp]; exact hbd p hp
    · rw [indicator_of_notMem hp, hoff p hp, abs_zero]
  have hEnv_bd : ∀ z ∈ S, contactLossEnvelope 1 1 z.2 ≤ 4 * Real.exp 1 := by
    intro z hz
    have hc1 : 1 < z.2 := hz.2.1
    have hc2 : z.2 < 2 := hz.2.2
    have ha_le : |((z.2 / 1) ^ (-(1 : ℝ)) - 1) / 1| ≤ 1 := by
      rw [div_one, Real.rpow_neg (by linarith : 0 ≤ z.2 / 1), Real.rpow_one, div_one, abs_le]
      have hinv1 : z.2⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1
      have hinv0 : 0 < z.2⁻¹ := inv_pos.mpr (by linarith)
      constructor <;> linarith
    have hexp : Real.exp |((z.2 / 1) ^ (-(1 : ℝ)) - 1) / 1| ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ha_le
    rw [contactLossEnvelope_def, abs_of_pos (by linarith : 0 < z.2)]
    calc z.2 * (2 * |((z.2 / 1) ^ (-(1 : ℝ)) - 1) / 1| *
          Real.exp |((z.2 / 1) ^ (-(1 : ℝ)) - 1) / 1|)
        ≤ 2 * (2 * 1 * Real.exp 1) := by gcongr
      _ = 4 * Real.exp 1 := by ring
  have hL_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z ∈ S,
      |contactLossFun ε (1 / 2) 1 1 z.2 / ε| ≤ 4 * Real.exp 1 := fun ε hε z hz ↦ by
    have hdiv : |contactLossFun ε (1 / 2) 1 1 z.2 / ε| ≤ contactLossEnvelope 1 1 z.2 := by
      rw [abs_div, abs_of_pos hε.1, div_le_iff₀ hε.1, contactLossEnvelope_def]
      exact abs_contactLossFun_le hε.1 hε.2 (by norm_num) (by norm_num)
    exact hdiv.trans (hEnv_bd z hz)
  have hE_bd : ∀ p ∈ S ×ˢ S, |opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| ≤ 1 := by
    intro p hp
    rw [opinionDriftKernel_apply]; simp only [P, one_mul, abs_le]
    have hv1 : p.1.1 ∈ Ioo (0 : ℝ) 1 := hp.1.1
    have hv2 : p.2.1 ∈ Ioo (0 : ℝ) 1 := hp.2.1
    constructor <;> linarith [hv1.1, hv1.2, hv2.1, hv2.2]
  have hD_bd : ∀ z ∈ S, |D z.1 z.2| ≤ 1 := by
    intro z hz
    dsimp only [D]
    have hv1 : 0 < z.1 := hz.1.1
    have hv2 : z.1 < 1 := hz.1.2
    rw [abs_le]; constructor <;> nlinarith
  have hf_off : ∀ z, z ∉ S → f z.1 z.2 = 0 := fun z hz ↦ by
    dsimp only [f]; exact indicator_of_notMem hz _
  have hf_on : ∀ z, z ∈ S → f z.1 z.2 = 1 := fun z hz ↦ by
    dsimp only [f]; exact indicator_of_mem hz _
  have hmeas_val : ∀ ε : ℝ, Measurable (fun c : ℝ ↦ rescaledValueFun ε (1 / 2) 1 (c / 1)) :=
    fun ε ↦ by simp_rw [rescaledValueFun_def]; fun_prop
  have hmeas_loss : ∀ ε : ℝ, Measurable (fun c : ℝ ↦ contactLossFun ε (1 / 2) 1 1 c) :=
    fun ε ↦ by simp_rw [contactLossFun_def]; fun_prop
  have hmeas_env : Measurable (fun c : ℝ ↦ contactLossEnvelope 1 1 c) := by
    simp_rw [contactLossEnvelope_def]; fun_prop
  have hIntZ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ ω : ℝ × ℝ × ℝ × ℝ, Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (φ (opinionPost (ε * 1) P D p.1.1 p.2.1 p.1.2 p.2.2 ω.1,
            rescaledContactPost ε (1 / 2) 1 1 p.1.2 ω.2.2.1) -
        φ p.1) * f p.2.1 p.2.2 * f p.1.1 p.1.2) (stateMeasure.prod stateMeasure) := by
    intro ε _ ω
    refine hSS_int_const 4 _ ?_ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hm1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          opinionPost (ε * 1) P D p.1.1 p.2.1 p.1.2 p.2.2 ω.1) := by
        simp_rw [opinionPost_apply]; fun_prop
      have hm2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          rescaledContactPost ε (1 / 2) 1 1 p.1.2 ω.2.2.1) := by
        simp_rw [rescaledContactPost_def]
        exact ((measurable_snd.comp measurable_fst).sub
          (((hmeas_val ε).comp (measurable_snd.comp measurable_fst)).mul
            (measurable_snd.comp measurable_fst))).add
          (measurable_const.mul (measurable_snd.comp measurable_fst))
      exact (((((hφ_meas.comp (hm1.prodMk hm2)).sub
        (hφ_meas.comp measurable_fst)).mul (hf_meas.comp measurable_snd)).mul
        (hf_meas.comp measurable_fst))).aestronglyMeasurable
    · rw [hf_on p.2 hp.2, hf_on p.1 hp.1, mul_one, mul_one]
      exact (abs_sub _ _).trans ((add_le_add (hφ_bd _) (hφ_bd _)).trans_eq (by norm_num))
    · by_cases h1 : p.1 ∈ S
      · have h2 : p.2 ∉ S := fun h2 ↦ hp ⟨h1, h2⟩
        rw [hf_off p.2 h2, mul_zero, zero_mul]
      · rw [hf_off p.1 h1, mul_zero]
  have hIntProd : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      (φ (opinionPost (ε * 1) P D q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2 q.1.1,
            rescaledContactPost ε (1 / 2) 1 1 q.2.1.2 q.1.2.2.1) -
        φ q.2.1) * f q.2.2.1 q.2.2.2 * f q.2.1.1 q.2.1.2)
      ((Pnoise ε).prod (stateMeasure.prod stateMeasure)) := by
    intro ε _
    have := hP_prob ε
    have hIndSS : Integrable ((S ×ˢ S).indicator fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦ (1 : ℝ))
        (stateMeasure.prod stateMeasure) :=
      (integrable_indicator_iff (hS_meas.prod hS_meas)).mpr (integrableOn_const hSS_fin.ne)
    have hMaj : Integrable (fun q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
        (4 : ℝ) * (S ×ˢ S).indicator (fun _ ↦ (1 : ℝ)) q.2)
        ((Pnoise ε).prod (stateMeasure.prod stateMeasure)) := by
      have hm : AEStronglyMeasurable (fun q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
          (4 : ℝ) * (S ×ˢ S).indicator (fun _ ↦ (1 : ℝ)) q.2)
          ((Pnoise ε).prod (stateMeasure.prod stateMeasure)) :=
        (measurable_const.mul ((measurable_const.indicator (hS_meas.prod hS_meas)).comp
          measurable_snd)).aestronglyMeasurable
      rw [integrable_prod_iff hm]
      refine ⟨ae_of_all _ fun _ ↦ hIndSS.const_mul 4, ?_⟩
      simpa [norm_mul, integral_const_mul] using integrable_const _
    have hm1 : Measurable (fun q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
        opinionPost (ε * 1) P D q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2 q.1.1) := by
      simp_rw [opinionPost_apply]; fun_prop
    have hm2 : Measurable (fun q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
        rescaledContactPost ε (1 / 2) 1 1 q.2.1.2 q.1.2.2.1) := by
      simp_rw [rescaledContactPost_def]
      have hq1 : Measurable (fun q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ q.2.1.2) :=
        measurable_snd.comp (measurable_fst.comp measurable_snd)
      have hq2 : Measurable (fun q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ q.1.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
      exact (hq1.sub (((hmeas_val ε).comp hq1).mul hq1)).add (hq2.mul hq1)
    refine hMaj.mono' (((((hφ_meas.comp (hm1.prodMk hm2)).sub
      (hφ_meas.comp (measurable_fst.comp measurable_snd))).mul
      (hf_meas.comp (measurable_snd.comp measurable_snd))).mul
      (hf_meas.comp (measurable_fst.comp measurable_snd)))).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hq : q.2 ∈ S ×ˢ S
    · rw [indicator_of_mem hq, mul_one, hf_on q.2.2 hq.2, hf_on q.2.1 hq.1, mul_one, mul_one]
      exact (abs_sub _ _).trans ((add_le_add (hφ_bd _) (hφ_bd _)).trans_eq (by norm_num))
    · rw [indicator_of_notMem hq, mul_zero]
      by_cases h1 : q.2.1 ∈ S
      · have h2 : q.2.2 ∉ S := fun h2 ↦ hq ⟨h1, h2⟩
        rw [hf_off q.2.2 h2, mul_zero, zero_mul, abs_zero]
      · rw [hf_off q.2.1 h1, mul_zero, abs_zero]
  have hIntDrift : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (1 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
        deriv (fun w ↦ φ (w, p.1.2)) p.1.1) * f p.2.1 p.2.2 * f p.1.1 p.1.2)
      (stateMeasure.prod stateMeasure) := by
    intro _ _
    refine hSS_int_const 1 _ ?_ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · simp_rw [hdφv, opinionDriftKernel_apply]
      dsimp only [P]
      have hm1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ f p.2.1 p.2.2) :=
        hf_meas.comp measurable_snd
      have hm2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ f p.1.1 p.1.2) :=
        hf_meas.comp measurable_fst
      have hcos : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Real.cos p.1.1) := by fun_prop
      exact (((((measurable_const.mul (measurable_const.mul
        ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst)))).mul
        hcos).mul hm1).mul hm2)).aestronglyMeasurable
    · rw [hdφv, hf_on p.2 hp.2, hf_on p.1 hp.1, one_mul, mul_one, mul_one, abs_mul]
      exact (mul_le_mul (hE_bd p hp) (Real.abs_cos_le_one _) (abs_nonneg _)
        zero_le_one).trans_eq (mul_one 1)
    · by_cases h1 : p.1 ∈ S
      · have h2 : p.2 ∉ S := fun h2 ↦ hp ⟨h1, h2⟩
        rw [hf_off p.2 h2, mul_zero, zero_mul]
      · rw [hf_off p.1 h1, mul_zero]
  have hIntLocal : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun z : ℝ × ℝ ↦
      (-(1 / 2) * (contactLossFun ε (1 / 2) 1 1 z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2 +
        (1 / 2) * (1 : ℝ) ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 +
        (1 / 2) * (1 : ℝ) ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) *
      f z.1 z.2) stateMeasure := by
    intro ε hε
    refine hS_int_const (2 * Real.exp 1 + 5 / 2) _ ?_ (fun z hz ↦ ?_) (fun z hz ↦ by
      rw [hf_off z hz, mul_zero])
    · simp_rw [hdφc, hd2φv, hd2φc]
      have hmc : Measurable (fun z : ℝ × ℝ ↦ contactLossFun ε (1 / 2) 1 1 z.2 / ε) :=
        ((hmeas_loss ε).comp measurable_snd).div_const ε
      have hmd : Measurable (fun z : ℝ × ℝ ↦ D z.1 z.2) := by dsimp only [D]; fun_prop
      exact ((((measurable_const.mul hmc).mul (by fun_prop : Measurable fun z : ℝ × ℝ ↦
        -Real.sin z.2)).add ((measurable_const.mul (hmd.pow_const 2)).mul
        (by fun_prop : Measurable fun z : ℝ × ℝ ↦ -Real.sin z.1))).add
        ((measurable_const.mul (measurable_snd.pow_const 2)).mul
          (by fun_prop : Measurable fun z : ℝ × ℝ ↦ -Real.cos z.2))).mul
        hf_meas |>.aestronglyMeasurable
    · rw [hf_on z hz, mul_one, hdφc, hd2φv, hd2φc]
      have h1 : |-(1 / 2 : ℝ) * (contactLossFun ε (1 / 2) 1 1 z.2 / ε) * (-Real.sin z.2)| ≤
          2 * Real.exp 1 := by
        rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hsin : |Real.sin z.2| ≤ 1 := Real.abs_sin_le_one _
        have hLb := hL_bd ε hε z hz
        calc (1 / 2 : ℝ) * |contactLossFun ε (1 / 2) 1 1 z.2 / ε| * |Real.sin z.2|
            ≤ (1 / 2 : ℝ) * (4 * Real.exp 1) * 1 := by gcongr
          _ = 2 * Real.exp 1 := by ring
      have h2 : |(1 / 2) * (1 : ℝ) ^ 2 * D z.1 z.2 ^ 2 * (-Real.sin z.1)| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_neg, one_pow, mul_one,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
        have hDb : |D z.1 z.2| ≤ 1 := hD_bd z hz
        have hsin : |Real.sin z.1| ≤ 1 := Real.abs_sin_le_one _
        calc (1 / 2 : ℝ) * |D z.1 z.2| ^ 2 * |Real.sin z.1|
            ≤ (1 / 2 : ℝ) * 1 ^ 2 * 1 := by gcongr
          _ = 1 / 2 := by norm_num
      have h3 : |(1 / 2) * (1 : ℝ) ^ 2 * z.2 ^ 2 * (-Real.cos z.2)| ≤ 2 := by
        rw [abs_mul, abs_mul, abs_neg, one_pow, mul_one,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow,
          abs_of_pos (by linarith [hz.2.1] : 0 < z.2)]
        have hz2 : z.2 ^ 2 ≤ 2 ^ 2 := by nlinarith [hz.2.1, hz.2.2]
        have hcos : |Real.cos z.2| ≤ 1 := Real.abs_cos_le_one _
        calc (1 / 2 : ℝ) * z.2 ^ 2 * |Real.cos z.2| ≤ (1 / 2 : ℝ) * 2 ^ 2 * 1 := by gcongr
          _ = 2 := by norm_num
      have htri := abs_add_le
        (-(1 / 2) * (contactLossFun ε (1 / 2) 1 1 z.2 / ε) * (-Real.sin z.2) +
          (1 / 2) * (1 : ℝ) ^ 2 * D z.1 z.2 ^ 2 * (-Real.sin z.1))
        ((1 / 2) * (1 : ℝ) ^ 2 * z.2 ^ 2 * (-Real.cos z.2))
      have htri1 := abs_add_le
        (-(1 / 2) * (contactLossFun ε (1 / 2) 1 1 z.2 / ε) * (-Real.sin z.2))
        ((1 / 2) * (1 : ℝ) ^ 2 * D z.1 z.2 ^ 2 * (-Real.sin z.1))
      linarith
  have hIntOeps : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((1 : ℝ) ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
          iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1 +
        (1 / 2 : ℝ) ^ 2 * (contactLossFun ε (1 / 2) 1 1 p.1.2 / ε) ^ 2 *
          iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2 -
        2 * (1 / 2) * 1 * (contactLossFun ε (1 / 2) 1 1 p.1.2 / ε) *
          opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
          deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1) *
        f p.2.1 p.2.2 * f p.1.1 p.1.2) (stateMeasure.prod stateMeasure) := by
    intro ε hε
    refine hSS_int_const (1 + 4 * Real.exp 1 ^ 2) _ ?_ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · simp_rw [hd2φv, hd2φc, hdvcφ, opinionDriftKernel_apply]
      dsimp only [P]
      have hmc : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          contactLossFun ε (1 / 2) 1 1 p.1.2 / ε) :=
        ((hmeas_loss ε).comp (measurable_snd.comp measurable_fst)).div_const ε
      have hmE : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ 1 * (p.2.1 - p.1.1)) := by fun_prop
      have h1m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          (1 : ℝ) ^ 2 * (1 * (p.2.1 - p.1.1)) ^ 2 * (-Real.sin p.1.1) +
          (1 / 2 : ℝ) ^ 2 * (contactLossFun ε (1 / 2) 1 1 p.1.2 / ε) ^ 2 * (-Real.cos p.1.2) -
          2 * (1 / 2) * 1 * (contactLossFun ε (1 / 2) 1 1 p.1.2 / ε) *
            (1 * (p.2.1 - p.1.1)) * 0) :=
        (((measurable_const.mul (hmE.pow_const 2)).mul
          (by fun_prop : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ -Real.sin p.1.1)).add
          ((measurable_const.mul (hmc.pow_const 2)).mul
            (by fun_prop : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ -Real.cos p.1.2))).sub
          ((((measurable_const.mul hmc).mul hmE).mul measurable_const))
      exact ((h1m.mul (hf_meas.comp measurable_snd)).mul
        (hf_meas.comp measurable_fst)).aestronglyMeasurable
    · rw [hf_on p.2 hp.2, hf_on p.1 hp.1, hd2φv, hd2φc, hdvcφ, mul_one, mul_one, mul_zero,
        sub_zero]
      have h1 : |(1 : ℝ) ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
          (-Real.sin p.1.1)| ≤ 1 := by
        rw [one_pow, one_mul, abs_mul, abs_neg, abs_pow]
        have hE1 : |opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| ^ 2 ≤ 1 := by
          have := hE_bd p hp
          exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans_eq (one_pow 2)
        exact (mul_le_mul hE1 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      have h2 : |(1 / 2 : ℝ) ^ 2 * (contactLossFun ε (1 / 2) 1 1 p.1.2 / ε) ^ 2 *
          (-Real.cos p.1.2)| ≤ 4 * Real.exp 1 ^ 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2) ^ 2), abs_pow]
        have hLb := hL_bd ε hε p.1 hp.1
        have hcos : |Real.cos p.1.2| ≤ 1 := Real.abs_cos_le_one _
        calc (1 / 2 : ℝ) ^ 2 * |contactLossFun ε (1 / 2) 1 1 p.1.2 / ε| ^ 2 * |Real.cos p.1.2|
            ≤ (1 / 2 : ℝ) ^ 2 * (4 * Real.exp 1) ^ 2 * 1 := by gcongr
          _ = 4 * Real.exp 1 ^ 2 := by ring
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    · by_cases h1 : p.1 ∈ S
      · have h2 : p.2 ∉ S := fun h2 ↦ hp ⟨h1, h2⟩
        rw [hf_off p.2 h2, mul_zero, zero_mul]
      · rw [hf_off p.1 h1, mul_zero]
  have hAESM_driftZ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z : ℝ × ℝ, AEStronglyMeasurable (fun zStar : ℝ × ℝ ↦
      opinionDriftKernel P z.1 zStar.1 z.2 zStar.2 * f zStar.1 zStar.2) stateMeasure := by
    intro _ _ z; simp_rw [opinionDriftKernel_apply]
    dsimp only [P]
    exact ((measurable_const.mul (measurable_fst.sub measurable_const)).mul
      hf_meas).aestronglyMeasurable
  have hIntDriftZ : ∀ z : ℝ × ℝ, Integrable (fun zStar : ℝ × ℝ ↦
      |opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| * f zStar.1 zStar.2) stateMeasure := by
    intro z
    refine hS_int_const (1 + |z.1|) _ ?_ (fun zStar hzStar ↦ ?_) (fun zStar hzStar ↦ by
      rw [hf_off zStar hzStar, mul_zero])
    · simp_rw [opinionDriftKernel_apply]
      dsimp only [P]
      have hmabs : Measurable (fun zStar : ℝ × ℝ ↦ |1 * (zStar.1 - z.1)|) :=
        continuous_abs.measurable.comp (by fun_prop)
      exact (hmabs.mul hf_meas).aestronglyMeasurable
    · rw [hf_on zStar hzStar, mul_one, opinionDriftKernel_apply]
      dsimp only [P]
      rw [one_mul, abs_abs]
      exact (abs_sub _ _).trans (by
        have h1 : |zStar.1| ≤ 1 := abs_le.mpr ⟨by linarith [hzStar.1.1], hzStar.1.2.le⟩
        linarith)
  have hIntDriftEnv : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |(1 : ℝ) * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| *
        |deriv (fun w ↦ φ (w, p.1.2)) p.1.1| * f p.2.1 p.2.2 * f p.1.1 p.1.2)
      (stateMeasure.prod stateMeasure) := by
    refine hSS_int_const 1 _ ?_ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · simp_rw [hdφv, opinionDriftKernel_apply]
      dsimp only [P]
      have hmE : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |(1 : ℝ) * (1 * (p.2.1 - p.1.1))|) :=
        continuous_abs.measurable.comp (by fun_prop)
      have hmcos : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |Real.cos p.1.1|) :=
        continuous_abs.measurable.comp (Real.continuous_cos.comp
          (continuous_fst.comp continuous_fst)).measurable
      exact (((hmE.mul hmcos).mul (hf_meas.comp measurable_snd)).mul
        (hf_meas.comp measurable_fst)).aestronglyMeasurable
    · rw [hdφv, one_mul, hf_on p.2 hp.2, hf_on p.1 hp.1, mul_one, mul_one,
        abs_of_nonneg (by positivity)]
      exact (mul_le_mul (hE_bd p hp) (Real.abs_cos_le_one _) (abs_nonneg _)
        zero_le_one).trans_eq (mul_one 1)
    · by_cases h1 : p.1 ∈ S
      · have h2 : p.2 ∉ S := fun h2 ↦ hp ⟨h1, h2⟩
        rw [hf_off p.2 h2, mul_zero, zero_mul]
      · rw [hf_off p.1 h1, mul_zero]
  have hIntLocalEnv : Integrable (fun z : ℝ × ℝ ↦
      ((1 / 2) * contactLossEnvelope 1 1 z.2 * |deriv (fun y ↦ φ (z.1, y)) z.2| +
        (1 / 2) * (1 : ℝ) ^ 2 * D z.1 z.2 ^ 2 * |iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1| +
        (1 / 2) * (1 : ℝ) ^ 2 * z.2 ^ 2 * |iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2|) *
      f z.1 z.2) stateMeasure := by
    refine hS_int_const (2 * Real.exp 1 + 5 / 2) _ ?_ (fun z hz ↦ ?_) (fun z hz ↦ by
      rw [hf_off z hz, mul_zero])
    · simp_rw [hdφc, hd2φv, hd2φc]
      have hmd : Measurable (fun z : ℝ × ℝ ↦ D z.1 z.2) := by dsimp only [D]; fun_prop
      have hs2 : Measurable (fun z : ℝ × ℝ ↦ |-Real.sin z.2|) :=
        continuous_abs.measurable.comp (by fun_prop)
      have hs1 : Measurable (fun z : ℝ × ℝ ↦ |-Real.sin z.1|) :=
        continuous_abs.measurable.comp (by fun_prop)
      have hc2 : Measurable (fun z : ℝ × ℝ ↦ |-Real.cos z.2|) :=
        continuous_abs.measurable.comp (by fun_prop)
      exact ((((measurable_const.mul (hmeas_env.comp measurable_snd)).mul hs2).add
        ((measurable_const.mul (hmd.pow_const 2)).mul hs1)).add
        ((measurable_const.mul (measurable_snd.pow_const 2)).mul hc2)).mul
        hf_meas |>.aestronglyMeasurable
    · rw [hf_on z hz, mul_one, hdφc, hd2φv, hd2φc]
      have hL_nn : 0 ≤ contactLossEnvelope 1 1 z.2 := contactLossEnvelope_nonneg 1 1
      have h1 : (1 / 2 : ℝ) * contactLossEnvelope 1 1 z.2 * |-Real.sin z.2| ≤ 2 * Real.exp 1 := by
        rw [abs_neg]
        have := hEnv_bd z hz
        have := Real.abs_sin_le_one z.2
        calc (1 / 2 : ℝ) * contactLossEnvelope 1 1 z.2 * |Real.sin z.2|
            ≤ (1 / 2 : ℝ) * (4 * Real.exp 1) * 1 := by gcongr
          _ = 2 * Real.exp 1 := by ring
      have h2 : (1 / 2 : ℝ) * (1 : ℝ) ^ 2 * D z.1 z.2 ^ 2 * |-Real.sin z.1| ≤ 1 / 2 := by
        rw [abs_neg, one_pow, mul_one, ← sq_abs]
        have := hD_bd z hz
        have := Real.abs_sin_le_one z.1
        calc (1 / 2 : ℝ) * |D z.1 z.2| ^ 2 * |Real.sin z.1|
            ≤ (1 / 2 : ℝ) * 1 ^ 2 * 1 := by gcongr
          _ = 1 / 2 := by norm_num
      have h3 : (1 / 2 : ℝ) * (1 : ℝ) ^ 2 * z.2 ^ 2 * |-Real.cos z.2| ≤ 2 := by
        rw [abs_neg, one_pow, mul_one]
        have hz2 : z.2 ^ 2 ≤ 2 ^ 2 := by nlinarith [hz.2.1, hz.2.2]
        have := Real.abs_cos_le_one z.2
        calc (1 / 2 : ℝ) * z.2 ^ 2 * |Real.cos z.2| ≤ (1 / 2 : ℝ) * 2 ^ 2 * 1 := by gcongr
          _ = 2 := by norm_num
      rw [abs_of_nonneg (by positivity)]
      linarith
  have hIntOepsEnv : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (1 / 2 : ℝ) * ((1 : ℝ) ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
          |iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1| +
        (1 / 2 : ℝ) ^ 2 * contactLossEnvelope 1 1 p.1.2 ^ 2 *
          |iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2| +
        2 * |(1 / 2 : ℝ) * 1| * contactLossEnvelope 1 1 p.1.2 *
          |opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| *
          |deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1|) *
        f p.2.1 p.2.2 * f p.1.1 p.1.2) (stateMeasure.prod stateMeasure) := by
    refine hSS_int_const ((1 / 2) * (1 + 4 * Real.exp 1 ^ 2)) _ ?_ (fun p hp ↦ ?_)
      (fun p hp ↦ ?_)
    · simp_rw [hd2φv, hd2φc, hdvcφ, opinionDriftKernel_apply]
      dsimp only [P]
      have hmE : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ 1 * (p.2.1 - p.1.1)) := by fun_prop
      have hmEa : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |1 * (p.2.1 - p.1.1)|) :=
        continuous_abs.measurable.comp hmE
      have hs1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |-Real.sin p.1.1|) :=
        continuous_abs.measurable.comp (by fun_prop)
      have hc2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |-Real.cos p.1.2|) :=
        continuous_abs.measurable.comp (by fun_prop)
      have h0 : Measurable (fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦ |(0 : ℝ)|) := measurable_const
      have hterm3 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          2 * |(1 / 2 : ℝ) * 1| * contactLossEnvelope 1 1 p.1.2 *
            |1 * (p.2.1 - p.1.1)| * |(0 : ℝ)|) :=
        (((measurable_const.mul (hmeas_env.comp (measurable_snd.comp measurable_fst))).mul
          hmEa).mul h0)
      have hbr : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          (1 : ℝ) ^ 2 * (1 * (p.2.1 - p.1.1)) ^ 2 * |-Real.sin p.1.1| +
          (1 / 2 : ℝ) ^ 2 * contactLossEnvelope 1 1 p.1.2 ^ 2 * |-Real.cos p.1.2| +
          2 * |(1 / 2 : ℝ) * 1| * contactLossEnvelope 1 1 p.1.2 *
            |1 * (p.2.1 - p.1.1)| * |(0 : ℝ)|) :=
        (((measurable_const.mul (hmE.pow_const 2)).mul hs1).add
          ((measurable_const.mul ((hmeas_env.comp (measurable_snd.comp measurable_fst)).pow_const
            2)).mul hc2)).add hterm3
      exact (((measurable_const.mul hbr).mul (hf_meas.comp measurable_snd)).mul
        (hf_meas.comp measurable_fst)).aestronglyMeasurable
    · rw [hf_on p.2 hp.2, hf_on p.1 hp.1, hd2φv, hd2φc, hdvcφ, abs_zero, mul_zero, add_zero,
        mul_one, mul_one]
      have hL_nn : 0 ≤ contactLossEnvelope 1 1 p.1.2 := contactLossEnvelope_nonneg 1 1
      have h1 : (1 : ℝ) ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
          |-Real.sin p.1.1| ≤ 1 := by
        rw [one_pow, one_mul, abs_neg, ← sq_abs]
        have := hE_bd p hp
        have := Real.abs_sin_le_one p.1.1
        calc |opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| ^ 2 * |Real.sin p.1.1|
            ≤ 1 ^ 2 * 1 := by gcongr
          _ = 1 := by norm_num
      have h2 : (1 / 2 : ℝ) ^ 2 * contactLossEnvelope 1 1 p.1.2 ^ 2 * |-Real.cos p.1.2| ≤
          4 * Real.exp 1 ^ 2 := by
        rw [abs_neg]
        have := hEnv_bd p.1 hp.1
        have := Real.abs_cos_le_one p.1.2
        calc (1 / 2 : ℝ) ^ 2 * contactLossEnvelope 1 1 p.1.2 ^ 2 * |Real.cos p.1.2|
            ≤ (1 / 2 : ℝ) ^ 2 * (4 * Real.exp 1) ^ 2 * 1 := by gcongr
          _ = 4 * Real.exp 1 ^ 2 := by ring
      rw [abs_of_nonneg (by positivity)]
      linarith
    · by_cases h1 : p.1 ∈ S
      · have h2 : p.2 ∉ S := fun h2 ↦ hp ⟨h1, h2⟩
        rw [hf_off p.2 h2, mul_zero, zero_mul]
      · rw [hf_off p.1 h1, mul_zero]
  have hIntRemEnv : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (8 * 2 * ((|1 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
          (1 / 2) * contactLossEnvelope 1 1 p.1.2) ^ 3 +
        |D p.1.1 p.1.2| ^ 3 * (3 * Real.sqrt 3) + |p.1.2| ^ 3 * (3 * Real.sqrt 3))) *
        f p.2.1 p.2.2 * f p.1.1 p.1.2) (stateMeasure.prod stateMeasure) := by
    let C : ℝ := 16 * ((1 + 2 * Real.exp 1) ^ 3 + 3 * Real.sqrt 3 + 8 * (3 * Real.sqrt 3))
    refine hSS_int_const C _ ?_ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · simp_rw [opinionDriftKernel_apply]
      dsimp only [P]
      have hmd : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |D p.1.1 p.1.2|) :=
        continuous_abs.measurable.comp (by dsimp only [D]; fun_prop)
      have hmEa : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |1 * (1 * (p.2.1 - p.1.1))|) :=
        continuous_abs.measurable.comp (by fun_prop)
      have hmca : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |p.1.2|) :=
        continuous_abs.measurable.comp (measurable_snd.comp measurable_fst)
      exact (((measurable_const.mul (((hmEa.add
        (measurable_const.mul (hmeas_env.comp (measurable_snd.comp measurable_fst)))).pow_const
        3 |>.add ((hmd.pow_const 3).mul measurable_const)).add
        ((hmca.pow_const 3).mul measurable_const))).mul
        (hf_meas.comp measurable_snd)).mul (hf_meas.comp measurable_fst)) |>.aestronglyMeasurable
    · rw [hf_on p.2 hp.2, hf_on p.1 hp.1, mul_one, mul_one, one_mul]
      have hL_nn : 0 ≤ contactLossEnvelope 1 1 p.1.2 := contactLossEnvelope_nonneg 1 1
      have h1 : |opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
          (1 / 2) * contactLossEnvelope 1 1 p.1.2 ≤ 1 + 2 * Real.exp 1 := by
        linarith [hE_bd p hp, hEnv_bd p.1 hp.1]
      have h2 : |D p.1.1 p.1.2| ^ 3 ≤ 1 := by
        have := hD_bd p.1 hp.1
        exact (pow_le_pow_left₀ (abs_nonneg _) this 3).trans_eq (one_pow 3)
      have h3 : |p.1.2| ^ 3 ≤ 8 := by
        have hc : |p.1.2| ≤ 2 := by rw [abs_of_pos (by linarith [hp.1.2.1])]; exact hp.1.2.2.le
        exact (pow_le_pow_left₀ (abs_nonneg _) hc 3).trans_eq (by norm_num)
      have hsqrt_nn : 0 ≤ 3 * Real.sqrt 3 := by positivity
      rw [abs_of_nonneg (by positivity)]
      have hcube : (|opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
            (1 / 2) * contactLossEnvelope 1 1 p.1.2) ^ 3 ≤ (1 + 2 * Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      calc 8 * 2 * ((|opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
            (1 / 2) * contactLossEnvelope 1 1 p.1.2) ^ 3 +
            |D p.1.1 p.1.2| ^ 3 * (3 * Real.sqrt 3) + |p.1.2| ^ 3 * (3 * Real.sqrt 3))
          ≤ 16 * ((1 + 2 * Real.exp 1) ^ 3 + 1 * (3 * Real.sqrt 3) + 8 * (3 * Real.sqrt 3)) :=
            (show (8 * 2 : ℝ) = 16 by norm_num) ▸
              mul_le_mul_of_nonneg_left
                (add_le_add (add_le_add hcube (mul_le_mul_of_nonneg_right h2 hsqrt_nn))
                  (mul_le_mul_of_nonneg_right h3 hsqrt_nn)) (by norm_num)
        _ = C := by dsimp only [C]; ring
    · by_cases h1 : p.1 ∈ S
      · have h2 : p.2 ∉ S := fun h2 ↦ hp ⟨h1, h2⟩
        rw [hf_off p.2 h2, mul_zero, zero_mul]
      · rw [hf_off p.1 h1, mul_zero]
  exact tendsto_scaledJointBoltzmannWeakRHS_div_eps (α := 1) (μ := 1 / 2) (δ := 1) (cBar := 1)
    (σ := 1) (ν := 1) (M := 2) (Cξ := 3 * Real.sqrt 3) (Cη := 3 * Real.sqrt 3)
    (P := P) (D := D) (Pnoise := Pnoise) (fε := fun _ ↦ f) (f := f)
    (Fenv := fun z ↦ f z.1 z.2) (φ := φ)
    (by norm_num) (by norm_num) one_ne_zero (by norm_num) hφ hB3 hSymm
    (fun _ _ ↦ hf_int) (fun _ _ ↦ hMass) (fun _ _ z ↦ by rw [abs_of_nonneg (by
      dsimp only [f]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) z)])
    (ae_of_all _ fun _ ↦ tendsto_const_nhds) hIndep hξLp hηLp hξ1 hξ2 hξ3 hη1 hη2 hη3
    hIntφ_pt hIntZ hIntProd hIntDrift hIntLocal hIntOeps hAESM_driftZ hIntDriftZ
    hIntDriftEnv hIntLocalEnv hIntOepsEnv hIntRemEnv

end Papers.arxiv_2307_00906
