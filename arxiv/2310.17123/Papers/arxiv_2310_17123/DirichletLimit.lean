module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro F. Ramírez, Santiago Saglietti,
   Lingyun Shao, "A non-oriented first passage percolation model and statistical invariance by
   time reversal", arXiv:2310.17123, https://arxiv.org/abs/2310.17123, DOI:
   https://doi.org/10.1016/j.spa.2024.104413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17123.BernoulliExp

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Dirichlet.StickBreaking.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Small-Scale Dirichlet Weak Convergence to Generalized Bernoulli--Exponential Laws

Formalization of the small-scale `-ε log` weak convergence of Dirichlet random vectors
$\mathcal{D}_M(\varepsilon \mathbf{a})$ to the generalized Bernoulli--Exponential law
$\mathrm{Be\text{-}Exp}_M(\mathbf{a})$ as $\varepsilon \to 0^+$ (Proposition 3.3), the
Dirichlet stick-breaking block decomposition, and the order-2 Beta `-ε log` limit
(`[BC17, Lemma 5.1]`) of Alejandro F. Ramírez, Santiago Saglietti, and Lingyun Shao,
*A non-oriented first passage percolation model and statistical invariance by time reversal*
(`arXiv:2310.17123`, `nofpp-submitted.tex`).

## Main declarations

- `gammaLogProbMeasure`, `tendsto_gammaLogProbMeasure`: univariate Gamma `-ε log` weak limit to
  `expMeasure a`.
- `dirichletBlockDecomposition`: finite-scale stick-breaking independence and marginal laws for
  normalized Gamma ratios.
- `dirichletLogMap`, `dirichletLogProbMeasure`, `tendsto_dirichletLogProbMeasure`,
  `tendsto_dirichletLogProbMeasure_seq`: small-scale Dirichlet `-ε log` weak convergence to
  `bernoulliExpMeasure a`.
- `betaLogMap`, `betaLogProbMeasure`, `tendsto_betaLogProbMeasure`: small-scale Beta `-ε log` weak
  convergence to `bernoulliExpMeasure ![a, b]`.
- `bernoulliExpStickCombine`, `map_bernoulliExpStickCombine_prod`,
  `hasLaw_bernoulliExpStickCombine`, `hasLaw_bernoulliExpStickCombine_fin`: stick-breaking
  distributional recursion for `bernoulliExpMeasure`.

## Source correspondence

- `\label{prop:conv}`, `\eqref{eq:convd}`, `\eqref{eq:Z}`, `[BC17, Lemma 5.1]` (Section 3,
  lines 396--464): `tendsto_gammaLogProbMeasure`, `dirichletBlockDecomposition`, `dirichletLogMap`,
  `dirichletLogProbMeasure`, `tendsto_dirichletLogProbMeasure`,
  `tendsto_dirichletLogProbMeasure_seq`, `betaLogMap`, `betaLogProbMeasure`,
  `tendsto_betaLogProbMeasure`, `bernoulliExpStickCombine`, `map_bernoulliExpStickCombine_prod`,
  `hasLaw_bernoulliExpStickCombine`, `hasLaw_bernoulliExpStickCombine_fin`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2310_17123

/-! ### Section 5: Gamma, Beta, and Dirichlet `-ε log` Weak Convergence (Proposition 3.3) -/

section DirichletSmallScaleLimit

/-- Totalized family of probability measures on `ℝ` equal to
`(gammaMeasure (ε * a) 1).map (fun w ↦ -ε * Real.log w)` for `0 < a` and `0 < ε` (and `dirac 0`
otherwise). -/
noncomputable def gammaLogProbMeasure (a ε : ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < a ∧ 0 < ε then
    ⟨(gammaMeasure (ε * a) 1).map (fun w ↦ -ε * Real.log w), by
      let instProb := isProbabilityMeasure_gammaMeasure (mul_pos h.2 h.1) one_pos; infer_instance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- Defining equation for `gammaLogProbMeasure`. -/
theorem gammaLogProbMeasure_def (a ε : ℝ) :
    gammaLogProbMeasure a ε =
      if h : 0 < a ∧ 0 < ε then
        ⟨(gammaMeasure (ε * a) 1).map (fun w ↦ -ε * Real.log w), by
          let instP := isProbabilityMeasure_gammaMeasure (mul_pos h.2 h.1) one_pos; infer_instance⟩
      else ⟨Measure.dirac 0, inferInstance⟩ := rfl

/-- Coercion of `gammaLogProbMeasure a ε` to `Measure ℝ` for `0 < a` and `0 < ε`. -/
@[simp, grind =]
theorem coe_gammaLogProbMeasure_of_pos {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    (gammaLogProbMeasure a ε : Measure ℝ) =
      (gammaMeasure (ε * a) 1).map (fun w ↦ -ε * Real.log w) := by
  simp [gammaLogProbMeasure_def, ha, hε]

private lemma cdf_gammaLogProbMeasure_of_pos {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (t : ℝ) :
    cdf (gammaLogProbMeasure a ε : Measure ℝ) t =
      (gammaMeasure (ε * a) 1).real (Ici (Real.exp (-t / ε))) := by
  let instProb : IsProbabilityMeasure (gammaMeasure (ε * a) 1) :=
    isProbabilityMeasure_gammaMeasure (mul_pos hε ha) one_pos
  rw [coe_gammaLogProbMeasure_of_pos ha hε, Measure.cdf_map _ _ (by fun_prop),
    measureReal_def, measureReal_def]
  congr 1; refine measure_congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (ε * a) 1] with w hw
  simp only [mem_preimage, mem_Iic, mem_Ici]
  exact ⟨fun hle ↦ (Real.le_log_iff_exp_le hw).mp ((div_le_iff₀ hε).mpr (by linarith)),
    fun hge ↦ by have hmul := (div_le_iff₀ hε).mp ((Real.le_log_iff_exp_le hw).mpr hge); linarith⟩

private lemma gammaMeasure_real_Ici_one_le {p : ℝ} (hp : 0 < p) :
    (gammaMeasure p 1).real (Ici 1) ≤ p := by
  let instProb : IsProbabilityMeasure (gammaMeasure p 1) :=
    isProbabilityMeasure_gammaMeasure hp one_pos
  have hint_id : Integrable (fun w : ℝ ↦ w) (gammaMeasure p 1) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure hp one_pos 1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gammaMeasure p 1)
    (f := fun w : ℝ ↦ max w 0) (Eventually.of_forall fun _ ↦ le_max_right _ _)
    (hint_id.sup (integrable_const 0)) 1
  have hset : {w : ℝ | 1 ≤ max w 0} = Ici 1 := by
    ext w; simp only [mem_ofPred_eq, mem_Ici, le_max_iff]
    exact ⟨fun h ↦ h.elim id fun h0 ↦ by linarith, Or.inl⟩
  have heq_id : (fun w : ℝ ↦ max w 0) =ᵐ[gammaMeasure p 1] fun w ↦ w := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure p 1] with w hw
    exact max_eq_left hw.le
  rw [one_mul, hset, integral_congr_ae heq_id,
    TauCeti.Probability.integral_id_gammaMeasure hp one_pos, div_one] at hmarkov
  exact hmarkov

private lemma integral_rpow_Ioc_zero {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    ∫ w in Ioc 0 r, (1 / Real.Gamma p) * w ^ (p - 1) = r ^ p / Real.Gamma (p + 1) := by
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel, Real.zero_rpow hp.ne',
    sub_zero, Real.Gamma_add_one hp.ne']
  field_simp [hp.ne', (Real.Gamma_pos_of_pos hp).ne']

private lemma gammaMeasure_real_Iio_bounds {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    Real.exp (-r) * (r ^ p / Real.Gamma (p + 1)) ≤ (gammaMeasure p 1).real (Iio r) ∧
      (gammaMeasure p 1).real (Iio r) ≤ r ^ p / Real.Gamma (p + 1) := by
  let instProb : IsProbabilityMeasure (gammaMeasure p 1) :=
    isProbabilityMeasure_gammaMeasure hp one_pos
  have hset_eq : (gammaMeasure p 1).real (Iio r) =
      ∫ w in Ioc 0 r, (1 / Real.Gamma p) * w ^ (p - 1) * Real.exp (-w) := by
    have hae_set : (Iio r : Set ℝ) =ᵐ[gammaMeasure p 1] Ioc 0 r := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure p 1,
        (gammaMeasure p 1).ae_ne r] with w hwpos hwne
      exact ⟨fun hlt ↦ ⟨hwpos, hlt.le⟩, fun ⟨_, hle⟩ ↦ lt_of_le_of_ne hle hwne⟩
    rw [measureReal_congr hae_set, ← integral_indicator_one measurableSet_Ioc,
      TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hp one_pos]
    simp only [Real.one_rpow, one_mul, smul_eq_mul]
    have hind_eq : (fun x : ℝ ↦ 1 / Real.Gamma p * x ^ (p - 1) * Real.exp (-x) *
          (Ioc 0 r).indicator 1 x) =
        (Ioc 0 r).indicator (fun w ↦ 1 / Real.Gamma p * w ^ (p - 1) * Real.exp (-w)) := by
      funext x; by_cases hx : x ∈ Ioc 0 r <;> simp [hx]
    rw [hind_eq, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Ioc_subset_Ioi_self]
  rw [hset_eq]
  have hint_base : IntegrableOn (fun w : ℝ ↦ (1 / Real.Gamma p) * w ^ (p - 1)) (Ioc 0 r) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul _
  have hpos_on {w : ℝ} (hw : 0 < w) : 0 ≤ (1 / Real.Gamma p) * w ^ (p - 1) :=
    mul_nonneg (one_div_nonneg.mpr (Real.Gamma_pos_of_pos hp).le) (Real.rpow_nonneg hw.le _)
  have hint_mid : IntegrableOn (fun w : ℝ ↦ (1 / Real.Gamma p) * w ^ (p - 1) * Real.exp (-w))
      (Ioc 0 r) := hint_base.mono'
    ((measurable_const.mul (measurable_id.pow_const _)).mul
      (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hpos_on hw.1) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (hpos_on hw.1) (Real.exp_le_one_iff.mpr (by linarith [hw.1])))
  refine ⟨?_, ?_⟩
  · rw [← integral_rpow_Ioc_zero hp hr, ← integral_const_mul]
    exact setIntegral_mono_on (hint_base.const_mul _) hint_mid measurableSet_Ioc fun w hw ↦ by
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hw.2])) (hpos_on hw.1)
  · rw [← integral_rpow_Ioc_zero hp hr]
    exact setIntegral_mono_on hint_mid hint_base measurableSet_Ioc fun w hw ↦
      mul_le_of_le_one_right (hpos_on hw.1) (Real.exp_le_one_iff.mpr (by linarith [hw.1]))

/-- **Small-shape Gamma `-ε log` limit**: for `0 < a`, the law of `-ε * Real.log W` under
`W ~ gammaMeasure (ε * a) 1` converges weakly as `ε → 0⁺` to `expMeasure a`. -/
theorem tendsto_gammaLogProbMeasure {a : ℝ} (ha : 0 < a) :
    Tendsto (gammaLogProbMeasure a) (𝓝[>] 0)
      (𝓝 ⟨expMeasure a, isProbabilityMeasure_expMeasure ha⟩) := by
  let μ_lim : ProbabilityMeasure ℝ := ⟨expMeasure a, isProbabilityMeasure_expMeasure ha⟩
  let instNull : NullSingletonClass (μ_lim : Measure ℝ) :=
    TauCeti.Probability.nullSingletonClass_expMeasure a
  change Tendsto (gammaLogProbMeasure a) (𝓝[>] 0) (𝓝 μ_lim)
  rw [ProbabilityMeasure.tendsto_iff_tendsto_cdf (μ := μ_lim)]
  intro t
  change Tendsto (fun ε ↦ cdf (gammaLogProbMeasure a ε : Measure ℝ) t) (𝓝[>] 0)
    (𝓝 (cdf (expMeasure a) t))
  rw [cdf_expMeasure_eq ha t]
  rcases le_or_gt t 0 with ht | ht
  · have hite : (if 0 ≤ t then 1 - Real.exp (-(a * t)) else 0) = 0 := by
      split_ifs with h0
      · obtain rfl : t = 0 := le_antisymm ht h0; simp
      · rfl
    rw [hite]
    have hlin : Tendsto (fun ε : ℝ ↦ ε * a) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ε * a) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    · rw [cdf_gammaLogProbMeasure_of_pos ha hε]; exact measureReal_nonneg
    · rw [mem_Ioi] at hε; rw [cdf_gammaLogProbMeasure_of_pos ha hε]
      let instProb : IsProbabilityMeasure (gammaMeasure (ε * a) 1) :=
        isProbabilityMeasure_gammaMeasure (mul_pos hε ha) one_pos
      exact (measureReal_mono (Ici_subset_Ici.mpr
        (Real.one_le_exp (div_nonneg (by linarith) hε.le)))).trans
          (gammaMeasure_real_Ici_one_le (mul_pos hε ha))
  · rw [ite_eq_left ht.le]
    suffices htail : Tendsto (fun ε ↦ 1 - cdf (gammaLogProbMeasure a ε : Measure ℝ) t)
        (𝓝[>] 0) (𝓝 (Real.exp (-(a * t)))) by
      simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub htail
    have hGamma_lim : Tendsto (fun ε : ℝ ↦ Real.exp (-(a * t)) * (Real.Gamma (ε * a + 1))⁻¹)
        (𝓝[>] 0) (𝓝 (Real.exp (-(a * t)))) := by
      have hc : Continuous (fun ε : ℝ ↦ Real.exp (-(a * t)) * (Real.Gamma (ε * a + 1))⁻¹) :=
        continuous_const.mul (Real.continuous_inv_Gamma.comp (by fun_prop))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hexp_lim : Tendsto (fun ε : ℝ ↦ Real.exp (-Real.exp (-t / ε))) (𝓝[>] 0) (𝓝 1) := by
      have hdiv : Tendsto (fun ε : ℝ ↦ -t / ε) (𝓝[>] 0) atBot := by
        simpa only [div_eq_mul_inv] using
          Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_inv_nhdsGT_zero
      have hexp_neg : Continuous (fun y : ℝ ↦ Real.exp (-y)) := by fun_prop
      simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
        (hexp_neg.tendsto 0).comp (Real.tendsto_exp_atBot.comp hdiv)
    have htail_compl {ε : ℝ} (hε : 0 < ε) :
        1 - cdf (gammaLogProbMeasure a ε : Measure ℝ) t =
          (gammaMeasure (ε * a) 1).real (Iio (Real.exp (-t / ε))) ∧
        (Real.exp (-t / ε)) ^ (ε * a) = Real.exp (-(a * t)) := by
      let instP := isProbabilityMeasure_gammaMeasure (mul_pos hε ha) one_pos
      refine ⟨by rw [cdf_gammaLogProbMeasure_of_pos ha hε, ← compl_Ici,
        measureReal_compl measurableSet_Ici, probReal_univ], ?_⟩
      rw [← Real.exp_mul]; congr 1; field_simp [hε.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hexp_lim.mul hGamma_lim) hGamma_lim
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    · obtain ⟨hc, hrp⟩ := htail_compl (mem_Ioi.mp hε)
      have hb := (gammaMeasure_real_Iio_bounds (mul_pos (mem_Ioi.mp hε) ha)
        (Real.exp_pos (-t / ε))).1
      rw [hc]; rwa [hrp, div_eq_mul_inv] at hb
    · obtain ⟨hc, hrp⟩ := htail_compl (mem_Ioi.mp hε)
      have hb := (gammaMeasure_real_Iio_bounds (mul_pos (mem_Ioi.mp hε) ha)
        (Real.exp_pos (-t / ε))).2
      rw [hc]; rwa [hrp, div_eq_mul_inv] at hb

/-- **Dirichlet block decomposition** (finite-`ε` stick-breaking split at the last coordinate): for
`M ≥ 1` (`[NeZero M]`) and `0 < a i` on `Fin (M + 1)`, if `U` has law `dirichletMeasure a`, then
`U (Fin.last M)` has law `betaMeasure (a (Fin.last M)) (∑ i : Fin M, a (Fin.castSucc i))`, the
rescaled prefix `V := WithLp.toLp 2 fun i : Fin M ↦ U (Fin.castSucc i) / (1 - U (Fin.last M))` has
law `dirichletMeasure (fun i : Fin M ↦ a (Fin.castSucc i))`, `U (Fin.last M)` and `V` are
independent, and `U (Fin.castSucc i) = (1 - U (Fin.last M)) * V i` almost surely for all `i`. -/
theorem dirichletBlockDecomposition {M : ℕ} [NeZero M] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → EuclideanSpace ℝ (Fin (M + 1))} {a : Fin (M + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hU : HasLaw U (TauCeti.Probability.dirichletMeasure a) P) :
    let V : Ω → EuclideanSpace ℝ (Fin M) :=
      fun ω ↦ WithLp.toLp 2 fun i : Fin M ↦ U ω (Fin.castSucc i) / (1 - U ω (Fin.last M))
    HasLaw (fun ω ↦ U ω (Fin.last M))
        (betaMeasure (a (Fin.last M)) (∑ i : Fin M, a (Fin.castSucc i))) P ∧
      HasLaw V (TauCeti.Probability.dirichletMeasure fun i : Fin M ↦ a (Fin.castSucc i)) P ∧
      IndepFun (fun ω ↦ U ω (Fin.last M)) V P ∧
      (∀ᵐ ω ∂P, ∀ i : Fin M, U ω (Fin.castSucc i) = (1 - U ω (Fin.last M)) * V ω i) := by
  intro V
  let e : Fin (M + 1) ≃ Option (Fin M) := finSuccEquivLast
  let L : EuclideanSpace ℝ (Fin (M + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Option (Fin M)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hreidx : HasLaw (fun ω ↦ L (U ω)) (TauCeti.Probability.dirichletMeasure (a ∘ e.symm)) P :=
    (HasLaw.mk L.continuous.measurable.aemeasurable
      (TauCeti.Probability.map_reindex_dirichletMeasure (e := e))).comp hU
  have hsplit := hreidx.dirichletStickSplit fun k ↦ ha (e.symm k)
  have ha_none : (a ∘ e.symm) none = a (Fin.last M) := by simp [e]
  have ha_some : (fun i : Fin M ↦ (a ∘ e.symm) (some i)) = fun i ↦ a (Fin.castSucc i) := by
    funext i; simp [e, finSuccEquivLast_symm_some]
  rw [ha_none, ha_some] at hsplit
  have hU_pos : ∀ᵐ ω ∂P, ∀ k : Fin (M + 1), 0 < U ω k :=
    ae_of_ae_map hU.aemeasurable
      (hU.map_eq.symm ▸ TauCeti.Probability.ae_pos_dirichletMeasure (a := a))
  have hU_sum : ∀ᵐ ω ∂P, ∑ k : Fin (M + 1), U ω k = 1 :=
    ae_of_ae_map hU.aemeasurable
      (hU.map_eq.symm ▸ TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a))
  have hae_pair : (fun ω ↦ (U ω (Fin.last M), V ω)) =ᵐ[P]
      fun ω ↦ TauCeti.Probability.dirichletStickSplit (L (U ω)) := by
    filter_upwards [hU_sum] with ω hsum
    have hprefix : ∑ i : Fin M, U ω (Fin.castSucc i) = 1 - U ω (Fin.last M) := by
      rw [Fin.sum_univ_castSucc] at hsum; linarith
    refine Prod.ext ?_ (by ext i; simp [V, TauCeti.Probability.dirichletStickSplit_snd,
      TauCeti.Probability.dirichletNormalize_apply, L, LinearIsometryEquiv.piLpCongrLeft_apply,
      e, finSuccEquivLast_symm_some, hprefix])
    simp [TauCeti.Probability.dirichletStickSplit_fst, L, LinearIsometryEquiv.piLpCongrLeft_apply,
      e]
  have hjoint := hsplit.congr hae_pair
  have hB_pos : 0 < ∑ i : Fin M, a (Fin.castSucc i) :=
    Finset.sum_pos (fun i _ ↦ ha (Fin.castSucc i)) Finset.univ_nonempty
  let _ := isProbabilityMeasureBeta (ha (Fin.last M)) hB_pos
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    fun i : Fin M ↦ ha (Fin.castSucc i)
  let _ : IsProbabilityMeasure P := hjoint.isProbabilityMeasure
  have hfst := measurePreserving_fst.hasLaw.comp hjoint
  have hsnd := measurePreserving_snd.hasLaw.comp hjoint
  refine ⟨hfst, hsnd, (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr hjoint, ?_⟩
  filter_upwards [hU_pos, hU_sum] with ω hpos hsum i
  have hsub_ne : 1 - U ω (Fin.last M) ≠ 0 := by
    rw [Fin.sum_univ_castSucc] at hsum
    linarith [Finset.sum_pos (fun j _ ↦ hpos (Fin.castSucc j)) ⟨(0 : Fin M), Finset.mem_univ 0⟩]
  simp [V, mul_div_cancel₀ _ hsub_ne]

/-- Coordinatewise `-ε log` transformation on `EuclideanSpace ℝ ι`. -/
noncomputable def dirichletLogMap {ι : Type*} (ε : ℝ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ -ε * Real.log (u i)

/-- Defining equation for `dirichletLogMap`. -/
theorem dirichletLogMap_def {ι : Type*} (ε : ℝ) :
    dirichletLogMap (ι := ι) ε = fun u ↦ WithLp.toLp 2 fun i ↦ -ε * Real.log (u i) := rfl

/-- Coordinate evaluation of `dirichletLogMap`. -/
@[simp, grind =]
theorem dirichletLogMap_apply {ι : Type*} (ε : ℝ) (u : EuclideanSpace ℝ ι) (i : ι) :
    dirichletLogMap ε u i = -ε * Real.log (u i) := rfl

/-- Measurability of `dirichletLogMap`. -/
@[fun_prop]
theorem measurable_dirichletLogMap {ι : Type*} [Finite ι] (ε : ℝ) :
    Measurable (dirichletLogMap (ι := ι) ε) := by
  let _ := Fintype.ofFinite ι
  rw [dirichletLogMap_def]
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (Real.measurable_log.comp (by fun_prop)))

/-- Totalized family of probability measures on `EuclideanSpace ℝ ι` equal to
`(dirichletMeasure (fun i ↦ ε * a i)).map (dirichletLogMap ε)` when `Nonempty ι`, `∀ i, 0 < a i`,
and `0 < ε` (and `dirac 0` otherwise). -/
noncomputable def dirichletLogProbMeasure {ι : Type*} [Fintype ι] (a : ι → ℝ) (ε : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  if hne : (Finset.univ : Finset ι).Nonempty then
    if hpos : 0 < Finset.univ.inf' hne a ∧ 0 < ε then
      ⟨(TauCeti.Probability.dirichletMeasure fun i ↦ ε * a i).map (dirichletLogMap ε), by
        have instNE : Nonempty ι := Finset.univ_nonempty_iff.mp hne
        let instProb := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (a := fun i ↦
          ε * a i) fun i ↦ mul_pos hpos.2 ((Finset.lt_inf'_iff _).mp hpos.1 i (Finset.mem_univ i))
        infer_instance⟩
    else ⟨Measure.dirac 0, inferInstance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- Defining equation for `dirichletLogProbMeasure`. -/
theorem dirichletLogProbMeasure_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (ε : ℝ) :
    dirichletLogProbMeasure a ε =
      if hne : (Finset.univ : Finset ι).Nonempty then
        if hpos : 0 < Finset.univ.inf' hne a ∧ 0 < ε then
          ⟨(TauCeti.Probability.dirichletMeasure fun i ↦ ε * a i).map (dirichletLogMap ε), by
            have instNE : Nonempty ι := Finset.univ_nonempty_iff.mp hne
            let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (a := fun i ↦
              ε * a i) fun i ↦ mul_pos hpos.2 ((Finset.lt_inf'_iff _).mp hpos.1 i
                (Finset.mem_univ i)); infer_instance⟩
        else ⟨Measure.dirac 0, inferInstance⟩
      else ⟨Measure.dirac 0, inferInstance⟩ := rfl

/-- Coercion of `dirichletLogProbMeasure a ε` to `Measure` in the valid regime. -/
@[simp, grind =]
theorem coe_dirichletLogProbMeasure_of_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {ε : ℝ} (hε : 0 < ε) :
    (dirichletLogProbMeasure a ε : Measure (EuclideanSpace ℝ ι)) =
      (TauCeti.Probability.dirichletMeasure fun i ↦ ε * a i).map (dirichletLogMap ε) := by
  have hinf : 0 < Finset.univ.inf' Finset.univ_nonempty a :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ ha i
  simp [dirichletLogProbMeasure_def, Finset.univ_nonempty, hinf, hε]

private lemma norm_dirichletLogMap_sub_expExcess_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    ‖dirichletLogMap ε (TauCeti.Probability.dirichletNormalize w) -
        expExcess (fun i ↦ -ε * Real.log (w i))‖ ≤
      Real.sqrt (Fintype.card ι) * (ε * Real.log (Fintype.card ι)) := by
  let S : ℝ := ∑ j, w j
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  let m : ℝ := expMin (fun j ↦ -ε * Real.log (w j))
  have hcoord (i : ι) : dirichletLogMap ε (TauCeti.Probability.dirichletNormalize w) i -
      expExcess (fun j ↦ -ε * Real.log (w j)) i = ε * Real.log S + m := by
    simp only [dirichletLogMap_apply, TauCeti.Probability.dirichletNormalize_apply, expExcess_apply]
    rw [Real.log_div (hw i).ne' hS_pos.ne']; ring
  have hlow : 0 ≤ ε * Real.log S + m := by
    suffices -ε * Real.log S ≤ m by linarith
    refine le_expMin_iff.mpr fun j ↦ ?_
    nlinarith [Real.log_le_log (hw j)
      (Finset.single_le_sum (fun k _ ↦ (hw k).le) (Finset.mem_univ j))]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hS_le : S ≤ (Fintype.card ι : ℝ) * w j₀ := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ w (w j₀) fun j hj ↦ hj₀ j hj
  have hcard_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hhigh : ε * Real.log S + m ≤ ε * Real.log (Fintype.card ι) := by
    nlinarith [(Real.log_le_log hS_pos hS_le).trans_eq (Real.log_mul hcard_pos.ne' (hw j₀).ne'),
      expMin_le (fun j ↦ -ε * Real.log (w j)) j₀]
  have hbound_nonneg : 0 ≤ ε * Real.log (Fintype.card ι) :=
    mul_nonneg hε.le (Real.log_nonneg hcard_ge_one)
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i : ι, ‖(dirichletLogMap ε (TauCeti.Probability.dirichletNormalize w) -
          expExcess (fun j ↦ -ε * Real.log (w j))) i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : ι, (ε * Real.log (Fintype.card ι)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, hcoord i, Real.norm_eq_abs, abs_of_nonneg hlow]
          exact pow_le_pow_left₀ hlow hhigh 2)
    _ = Real.sqrt ((Fintype.card ι : ℝ) * (ε * Real.log (Fintype.card ι)) ^ 2) := by simp
    _ = Real.sqrt (Fintype.card ι) * (ε * Real.log (Fintype.card ι)) := by
        rw [Real.sqrt_mul hcard_pos.le, Real.sqrt_sq hbound_nonneg]

/-- **Small-scale Dirichlet `-ε log` weak limit**: for any nonempty finite index type `ι` and
positive weights `a : ι → ℝ` (`0 < a i`), `dirichletLogProbMeasure a ε` converges weakly as
`ε → 0⁺` (`𝓝[>] 0`) to `bernoulliExpMeasure a`. -/
theorem tendsto_dirichletLogProbMeasure {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    Tendsto (dirichletLogProbMeasure a) (𝓝[>] 0)
      (𝓝 ⟨bernoulliExpMeasure a, isProbabilityMeasure_bernoulliExpMeasure ha⟩) := by
  let μ_prod_ε (ε : ℝ) := ProbabilityMeasure.pi fun i ↦ gammaLogProbMeasure (a i) ε
  let μ_prod_0 := ProbabilityMeasure.pi fun i ↦
    (⟨expMeasure (a i), isProbabilityMeasure_expMeasure (ha i)⟩ : ProbabilityMeasure ℝ)
  let μ_lim : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
    ⟨bernoulliExpMeasure a, isProbabilityMeasure_bernoulliExpMeasure ha⟩
  change Tendsto (dirichletLogProbMeasure a) (𝓝[>] 0) (𝓝 μ_lim)
  have hprod_lim : Tendsto μ_prod_ε (𝓝[>] 0) (𝓝 μ_prod_0) :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_gammaLogProbMeasure (ha i))
  have hexcess_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ_prod_ε μ_prod_0
    hprod_lim continuous_expExcess
  have htarget_eq : μ_prod_0.map expExcess = μ_lim := by
    apply ProbabilityMeasure.toMeasure_injective
    let _ (i : ι) := isProbabilityMeasure_expMeasure (ha i)
    let _ := isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)
    let _ := isProbabilityMeasure_bernoulliExpMeasure ha
    simp only [ProbabilityMeasure.toMeasure_map, μ_prod_0, μ_lim]
    calc (Measure.pi fun i ↦ expMeasure (a i)).map expExcess
        = ((Measure.pi fun i ↦ expMeasure (a i)).map (fun e ↦ (expMin e, expExcess e))).map
            Prod.snd := by
          rw [Measure.map_map measurable_snd (measurable_expMin.prodMk measurable_expExcess)]; rfl
      _ = ((expMeasure (∑ i, a i)).prod (bernoulliExpMeasure a)).map Prod.snd := by
          rw [map_expMin_expExcess_pi_expMeasure ha]
      _ = bernoulliExpMeasure a := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [htarget_eq] at hexcess_lim
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hexcess_lim ⊢
  intro f ⟨C, hC⟩ ⟨L, hL⟩
  suffices hdiff : Tendsto (fun ε : ℝ ↦
      ∫ x, f x ∂(dirichletLogProbMeasure a ε : Measure (EuclideanSpace ℝ ι)) -
        ∫ x, f x ∂((μ_prod_ε ε).map expExcess : Measure (EuclideanSpace ℝ ι))) (𝓝[>] 0) (𝓝 0) by
    simpa using hdiff.add (hexcess_lim f ⟨C, hC⟩ ⟨L, hL⟩)
  have hf_cont : Continuous f := hL.continuous
  let M : ℝ := |f 0| + C
  have hM (x : EuclideanSpace ℝ ι) : ‖f x‖ ≤ M := by
    have hd := hC x 0; rw [Real.dist_eq] at hd; rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  have hbound_lim : Tendsto
      (fun ε : ℝ ↦ (L : ℝ) * (Real.sqrt (Fintype.card ι) * (ε * Real.log (Fintype.card ι))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
      (L : ℝ) * (Real.sqrt (Fintype.card ι) * (ε * Real.log (Fintype.card ι)))).tendsto 0).mono_left
        nhdsWithin_le_nhds
  refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_) hbound_lim
  rw [mem_Ioi] at hε
  let γ_ε : Measure (ι → ℝ) := Measure.pi fun i ↦ gammaMeasure (ε * a i) 1
  let instProbGamma (i : ι) : IsProbabilityMeasure (gammaMeasure (ε * a i) 1) :=
    isProbabilityMeasure_gammaMeasure (mul_pos hε (ha i)) one_pos
  let Y_ε : (ι → ℝ) → EuclideanSpace ℝ ι :=
    fun w ↦ dirichletLogMap ε (TauCeti.Probability.dirichletNormalize w)
  let X_ε : (ι → ℝ) → EuclideanSpace ℝ ι := fun w ↦ expExcess (fun i ↦ -ε * Real.log (w i))
  have hmeasY : Measurable Y_ε :=
    (measurable_dirichletLogMap ε).comp TauCeti.Probability.measurable_dirichletNormalize
  have hmeasX : Measurable X_ε := measurable_expExcess.comp (by fun_prop)
  have hmapY : (dirichletLogProbMeasure a ε : Measure (EuclideanSpace ℝ ι)) = γ_ε.map Y_ε := by
    rw [coe_dirichletLogProbMeasure_of_pos ha hε,
      TauCeti.Probability.dirichletMeasure_of_pos (fun i ↦ mul_pos hε (ha i)),
      Measure.map_map (measurable_dirichletLogMap ε)
        TauCeti.Probability.measurable_dirichletNormalize]; rfl
  have hmapX : ((μ_prod_ε ε).map expExcess : Measure (EuclideanSpace ℝ ι)) = γ_ε.map X_ε := by
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi, μ_prod_ε,
      coe_gammaLogProbMeasure_of_pos (ha _) hε]
    rw [← Measure.pi_map_pi (f := fun _ w ↦ -ε * Real.log w)
        (fun _ ↦ (measurable_const.mul Real.measurable_log).aemeasurable),
      Measure.map_map measurable_expExcess (by fun_prop)]; rfl
  rw [hmapY, hmapX, integral_map hmeasY.aemeasurable hf_cont.aestronglyMeasurable,
    integral_map hmeasX.aemeasurable hf_cont.aestronglyMeasurable,
    ← integral_sub
      (Integrable.of_bound (by fun_prop : Measurable fun w ↦ f (Y_ε w)).aestronglyMeasurable M
        (Eventually.of_forall fun w ↦ hM (Y_ε w)))
      (Integrable.of_bound (by fun_prop : Measurable fun w ↦ f (X_ε w)).aestronglyMeasurable M
        (Eventually.of_forall fun w ↦ hM (X_ε w)))]
  let B_ε : ℝ := (L : ℝ) * (Real.sqrt (Fintype.card ι) * (ε * Real.log (Fintype.card ι)))
  have hae_diff : ∀ᵐ w ∂γ_ε, ‖f (Y_ε w) - f (X_ε w)‖ ≤ B_ε := by
    filter_upwards [TauCeti.Probability.ae_pos_pi_gammaMeasure (fun i ↦ ε * a i) (fun _ ↦ 1)]
      with w hw
    calc ‖f (Y_ε w) - f (X_ε w)‖ = dist (f (Y_ε w)) (f (X_ε w)) := (dist_eq_norm _ _).symm
      _ ≤ (L : ℝ) * dist (Y_ε w) (X_ε w) := hL.dist_le_mul (Y_ε w) (X_ε w)
      _ = (L : ℝ) * ‖Y_ε w - X_ε w‖ := by rw [dist_eq_norm]
      _ ≤ B_ε := mul_le_mul_of_nonneg_left (norm_dirichletLogMap_sub_expExcess_le hε hw)
          (NNReal.coe_nonneg L)
  exact (norm_integral_le_of_norm_le_const hae_diff).trans_eq (by simp [B_ε])

/-- Sequential small-scale Dirichlet `-ε log` weak limit: for any positive null sequence
`ε : ℕ → ℝ` (`∀ n, 0 < ε n` and `ε n → 0`), `dirichletLogProbMeasure a (ε n)` converges weakly as
`n → ∞` to `bernoulliExpMeasure a`. -/
theorem tendsto_dirichletLogProbMeasure_seq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ dirichletLogProbMeasure a (ε n)) atTop
      (𝓝 ⟨bernoulliExpMeasure a, isProbabilityMeasure_bernoulliExpMeasure ha⟩) :=
  (tendsto_dirichletLogProbMeasure ha).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩)

/-- Two-component `-ε log` embedding `x ↦ (-ε log x, -ε log (1 - x))` for a Beta variable. -/
noncomputable def betaLogMap (ε x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-ε * Real.log x, -ε * Real.log (1 - x)]

/-- Defining equation for `betaLogMap`. -/
theorem betaLogMap_def (ε : ℝ) :
    betaLogMap ε = fun x ↦ WithLp.toLp 2 ![-ε * Real.log x, -ε * Real.log (1 - x)] := rfl

/-- First coordinate of `betaLogMap`. -/
@[simp, grind =]
theorem betaLogMap_apply_zero (ε x : ℝ) : betaLogMap ε x 0 = -ε * Real.log x := rfl

/-- Second coordinate of `betaLogMap`. -/
@[simp, grind =]
theorem betaLogMap_apply_one (ε x : ℝ) : betaLogMap ε x 1 = -ε * Real.log (1 - x) := rfl

/-- Measurability of `betaLogMap`. -/
@[fun_prop]
theorem measurable_betaLogMap (ε : ℝ) : Measurable (betaLogMap ε) := by
  rw [betaLogMap_def]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact measurable_const.mul Real.measurable_log
  · exact measurable_const.mul (Real.measurable_log.comp (measurable_const.sub measurable_id))

/-- Totalized family of probability measures on `EuclideanSpace ℝ (Fin 2)` equal to
`(betaMeasure (ε * a) (ε * b)).map (betaLogMap ε)` when `0 < a`, `0 < b`, and `0 < ε` (and `dirac 0`
otherwise). -/
noncomputable def betaLogProbMeasure (a b ε : ℝ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  if h : 0 < a ∧ 0 < b ∧ 0 < ε then
    ⟨(betaMeasure (ε * a) (ε * b)).map (betaLogMap ε), by
      let _ := isProbabilityMeasureBeta (mul_pos h.2.2 h.1) (mul_pos h.2.2 h.2.1); infer_instance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- Defining equation for `betaLogProbMeasure`. -/
theorem betaLogProbMeasure_def (a b ε : ℝ) :
    betaLogProbMeasure a b ε =
      if h : 0 < a ∧ 0 < b ∧ 0 < ε then
        ⟨(betaMeasure (ε * a) (ε * b)).map (betaLogMap ε), by
          let _ := isProbabilityMeasureBeta (mul_pos h.2.2 h.1) (mul_pos h.2.2 h.2.1)
          infer_instance⟩
      else ⟨Measure.dirac 0, inferInstance⟩ := rfl

/-- Coercion of `betaLogProbMeasure a b ε` to `Measure` for positive parameters. -/
@[simp, grind =]
theorem coe_betaLogProbMeasure_of_pos {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    (betaLogProbMeasure a b ε : Measure (EuclideanSpace ℝ (Fin 2))) =
      (betaMeasure (ε * a) (ε * b)).map (betaLogMap ε) := by
  simp [betaLogProbMeasure_def, ha, hb, hε]

/-- **Small-scale Beta `-ε log` weak limit** (Barraquand--Corwin): for `0 < a` and `0 < b`, the
pushforward of `betaMeasure (ε * a) (ε * b)` under `x ↦ (-ε * log x, -ε * log (1 - x))` converges
weakly as `ε → 0⁺` to `bernoulliExpMeasure ![a, b]`. -/
theorem tendsto_betaLogProbMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (betaLogProbMeasure a b) (𝓝[>] 0)
      (𝓝 ⟨bernoulliExpMeasure ![a, b],
        isProbabilityMeasure_bernoulliExpMeasure (Fin.forall_fin_two.mpr ⟨ha, hb⟩)⟩) := by
  refine (tendsto_dirichletLogProbMeasure (Fin.forall_fin_two.mpr ⟨ha, hb⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [mem_Ioi] at hε
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_dirichletLogProbMeasure_of_pos (Fin.forall_fin_two.mpr ⟨ha, hb⟩) hε,
    coe_betaLogProbMeasure_of_pos ha hb hε]
  have hvec : (fun i : Fin 2 ↦ ε * (![a, b] : Fin 2 → ℝ) i) = ![ε * a, ε * b] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [hvec]
  obtain ⟨h0, _, hae⟩ := remark_3_2_repaired (mul_pos hε ha) (mul_pos hε hb)
  rw [← h0, Measure.map_map (measurable_betaLogMap ε) (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [hae] with u hu
  ext i; fin_cases i <;> simp [betaLogMap, dirichletLogMap, hu]

/-! ### Stick-Breaking Distributional Recursion for Generalized Bernoulli--Exponential Laws -/

private lemma sfinite_finset_sum_dl {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (μ : α → Measure β) [∀ i, SFinite (μ i)] : SFinite (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a s ha ih => rw [Finset.sum_insert ha]; infer_instance

private lemma prod_finset_sum_dl {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure β) (s : Finset α) (ν : α → Measure γ) [SFinite μ] [∀ i, SFinite (ν i)] :
    μ.prod (∑ i ∈ s, ν i) = ∑ i ∈ s, μ.prod (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let _ : SFinite (∑ i ∈ s, ν i) := sfinite_finset_sum_dl s ν
    rw [Finset.sum_insert ha, Measure.prod_add, ih, Finset.sum_insert ha]

private lemma map_piLpCongrLeft_bernoulliExpMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℝ} (ha : ∀ k, 0 < a k) :
    (bernoulliExpMeasure (a ∘ e)).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      bernoulliExpMeasure a := by
  let L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let _ (k : κ) := isProbabilityMeasure_expMeasure (ha k)
  let _ (i : ι) := isProbabilityMeasure_expMeasure (ha (e i))
  have hsum : ∑ m : ι, a (e m) = ∑ k : κ, a k := Equiv.sum_comp e a
  have hmp := measurePreserving_piCongrLeft (fun k ↦ expMeasure (a k)) e
  rw [bernoulliExpMeasure_eq_sum (a ∘ e), bernoulliExpMeasure_eq_sum a,
    Measure.map_finset_sum' L.continuous.measurable.aemeasurable, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm_zero_ι : Measurable
      (fun d : ι → ℝ ↦ WithLp.toLp 2 fun j : ι ↦ if j = i then (0 : ℝ) else d j) := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji; simpa only [↓reduceIte] using measurable_const
    · simpa only [ite_eq_right hji] using measurable_pi_apply j
  have hm_zero_κ : Measurable
      (fun d : κ → ℝ ↦ WithLp.toLp 2 fun k : κ ↦ if k = e i then (0 : ℝ) else d k) := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k ↦ ?_)
    by_cases hki : k = e i
    · subst hki; simpa only [↓reduceIte] using measurable_const
    · simpa only [ite_eq_right hki] using measurable_pi_apply k
  rw [Measure.map_smul _ L.continuous.measurable.aemeasurable]
  simp only [Function.comp_apply, hsum]
  congr 1
  rw [Measure.map_map L.continuous.measurable hm_zero_ι, ← hmp.map_eq,
    Measure.map_map hm_zero_κ hmp.measurable]
  congr 1; funext d; ext k
  change (L (WithLp.toLp 2 fun j : ι ↦ if j = i then 0 else d j)).ofLp k =
    if k = e i then 0 else (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e d) k
  rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  obtain ⟨m, rfl⟩ := e.surjective k
  by_cases hmi : m = i <;> simp [hmi, MeasurableEquiv.piCongrLeft]

/-- Stick-breaking combination map sending `(y, z)` in
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ {j : ι // j ≠ k}` to the vector in
`EuclideanSpace ℝ ι` with coordinate `y 1` at `k` and `y 0 + z ⟨i, hi⟩` at `i ≠ k`. -/
noncomputable def bernoulliExpStickCombine {ι : Type*} [DecidableEq ι] (k : ι)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ {j : ι // j ≠ k}) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ if hi : i = k then p.1 1 else p.1 0 + p.2 ⟨i, hi⟩

/-- Defining equation for `bernoulliExpStickCombine`. -/
theorem bernoulliExpStickCombine_def {ι : Type*} [DecidableEq ι] (k : ι) :
    bernoulliExpStickCombine (ι := ι) k =
      fun p ↦ WithLp.toLp 2 fun i ↦ if hi : i = k then p.1 1 else p.1 0 + p.2 ⟨i, hi⟩ := rfl

/-- Coordinate evaluation of `bernoulliExpStickCombine` at `k`. -/
@[simp, grind =]
theorem bernoulliExpStickCombine_apply_self {ι : Type*} [DecidableEq ι] (k : ι)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ {j : ι // j ≠ k}) :
    bernoulliExpStickCombine k p k = p.1 1 := by
  simp [bernoulliExpStickCombine_def]

/-- Coordinate evaluation of `bernoulliExpStickCombine` away from `k`. -/
@[simp, grind =]
theorem bernoulliExpStickCombine_apply_ne {ι : Type*} [DecidableEq ι] (k : ι)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ {j : ι // j ≠ k}) {i : ι} (hi : i ≠ k) :
    bernoulliExpStickCombine k p i = p.1 0 + p.2 ⟨i, hi⟩ := by
  simp [bernoulliExpStickCombine_def, hi]

/-- Continuity of `bernoulliExpStickCombine`. -/
@[fun_prop]
theorem continuous_bernoulliExpStickCombine {ι : Type*} [DecidableEq ι] (k : ι) :
    Continuous (bernoulliExpStickCombine (ι := ι) k) := by
  rw [bernoulliExpStickCombine_def]
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i = k
  · subst hi
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ {j : ι // j ≠ i} ↦
        if hi' : i = i then p.1 1 else p.1 0 + p.2 ⟨i, hi'⟩) = fun p ↦ p.1 1 from
      funext fun p ↦ by simp]
    fun_prop
  · rw [show (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ {j : ι // j ≠ k} ↦
        if hi' : i = k then p.1 1 else p.1 0 + p.2 ⟨i, hi'⟩) =
        fun p ↦ p.1 0 + p.2 ⟨i, hi⟩ from funext fun p ↦ by simp [hi]]
    have hc1 : Continuous
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ {j : ι // j ≠ k} ↦ p.1 0) := by
      fun_prop
    exact hc1.add ((PiLp.continuous_apply 2 (fun _ : {j : ι // j ≠ k} ↦ ℝ) ⟨i, hi⟩).comp
      continuous_snd)

/-- Measurability of `bernoulliExpStickCombine`. -/
@[fun_prop]
theorem measurable_bernoulliExpStickCombine {ι : Type*} [DecidableEq ι] (k : ι) :
    Measurable (bernoulliExpStickCombine (ι := ι) k) := by
  rw [bernoulliExpStickCombine_def]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  by_cases hi : i = k
  · subst hi
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ {j : ι // j ≠ i} ↦
        if hi' : i = i then p.1 1 else p.1 0 + p.2 ⟨i, hi'⟩) =
        fun p ↦ (WithLp.ofLp p.1 : Fin 2 → ℝ) 1 from funext fun p ↦ by simp]
    exact (measurable_pi_apply (1 : Fin 2)).comp
      ((WithLp.measurable_ofLp 2 _).comp measurable_fst)
  · rw [show (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ {j : ι // j ≠ k} ↦
        if hi' : i = k then p.1 1 else p.1 0 + p.2 ⟨i, hi'⟩) =
        fun p ↦ (WithLp.ofLp p.1 : Fin 2 → ℝ) 0 +
          (WithLp.ofLp p.2 : {j : ι // j ≠ k} → ℝ) ⟨i, hi⟩ from
      funext fun p ↦ by simp [hi]]
    exact ((measurable_pi_apply (0 : Fin 2)).comp
      ((WithLp.measurable_ofLp 2 _).comp measurable_fst)).add
      ((measurable_pi_apply (⟨i, hi⟩ : {j : ι // j ≠ k})).comp
        ((WithLp.measurable_ofLp 2 _).comp measurable_snd))

/-- **Stick-breaking distributional recursion for generalized Bernoulli--Exponential laws**: for
any nontrivial finite index type `ι`, index `k : ι`, and positive weights `a : ι → ℝ` (`0 < a i`),
if `Y` has law `bernoulliExpMeasure ![∑ j : {j // j ≠ k}, a j.1, a k]` independently of
`Z` with law `bernoulliExpMeasure (fun j : {j // j ≠ k} ↦ a j.1)`, then
`bernoulliExpStickCombine k (Y, Z)` has law `bernoulliExpMeasure a`. -/
theorem map_bernoulliExpStickCombine_prod {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (k : ι) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ((bernoulliExpMeasure ![∑ j : {j : ι // j ≠ k}, a j.1, a k]).prod
        (bernoulliExpMeasure fun j : {j : ι // j ≠ k} ↦ a j.1)).map
      (bernoulliExpStickCombine k) = bernoulliExpMeasure a := by
  let J := {j : ι // j ≠ k}
  have instNE_J : Nonempty J := let ⟨j, hj⟩ := exists_ne k; ⟨⟨j, hj⟩⟩
  let aSub : J → ℝ := fun j ↦ a j.1
  have haSub : ∀ j : J, 0 < aSub j := fun j ↦ ha j.1
  let S : ℝ := ∑ j : J, a j.1
  have hS : 0 < S := Finset.sum_pos (fun j _ ↦ ha j.1) Finset.univ_nonempty
  have hsum_pos : 0 < ∑ i : ι, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hsum_eq : S + a k = ∑ i : ι, a i := by
    dsimp only [S, J]
    rw [add_comm,
      ← Finset.sum_subtype (Finset.univ.erase k) (p := fun j ↦ j ≠ k) (fun _ ↦ by simp) a,
      Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  let w : Fin 2 → ℝ := ![S, a k]
  have hw : ∀ l : Fin 2, 0 < w l := Fin.forall_fin_two.mpr ⟨hS, ha k⟩
  let _ (i : ι) := isProbabilityMeasure_expMeasure (ha i)
  let _ := isProbabilityMeasure_expMeasure hS
  let _ (l : Fin 2) := isProbabilityMeasure_expMeasure (hw l)
  let _ := isProbabilityMeasure_bernoulliExpMeasure haSub
  let emb₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ WithLp.toLp 2 ![0, u]
  let emb₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ WithLp.toLp 2 ![u, 0]
  have hm_emb₀ : Measurable emb₀ :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨measurable_const, measurable_id⟩))
  have hm_emb₁ : Measurable emb₁ :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨measurable_id, measurable_const⟩))
  have hw_decomp : bernoulliExpMeasure w =
      ENNReal.ofReal (S / ∑ i, a i) • (expMeasure (a k)).map emb₀ +
        ENNReal.ofReal (a k / ∑ i, a i) • (expMeasure S).map emb₁ := by
    rw [bernoulliExpMeasure_eq_sum w, Fin.sum_univ_two]
    have hsum_w : ∑ l : Fin 2, w l = ∑ i : ι, a i := by simp [w, Fin.sum_univ_two, hsum_eq]
    have hatom₀ : (Measure.pi fun l : Fin 2 ↦ expMeasure (w l)).map
        (fun d ↦ WithLp.toLp 2 fun l : Fin 2 ↦ if l = 0 then 0 else d l) =
        (expMeasure (a k)).map emb₀ := by
      calc (Measure.pi fun l : Fin 2 ↦ expMeasure (w l)).map
            (fun d ↦ WithLp.toLp 2 fun l : Fin 2 ↦ if l = 0 then 0 else d l)
          = ((Measure.pi fun l : Fin 2 ↦ expMeasure (w l)).map (Function.eval 1)).map emb₀ := by
            rw [Measure.map_map hm_emb₀ (measurable_pi_apply 1)]
            congr 1; funext d; ext l; fin_cases l <;> rfl
        _ = (expMeasure (a k)).map emb₀ := by
            rw [(measurePreserving_eval (fun l : Fin 2 ↦ expMeasure (w l)) 1).map_eq]; rfl
    have hatom₁ : (Measure.pi fun l : Fin 2 ↦ expMeasure (w l)).map
        (fun d ↦ WithLp.toLp 2 fun l : Fin 2 ↦ if l = 1 then 0 else d l) =
        (expMeasure S).map emb₁ := by
      calc (Measure.pi fun l : Fin 2 ↦ expMeasure (w l)).map
            (fun d ↦ WithLp.toLp 2 fun l : Fin 2 ↦ if l = 1 then 0 else d l)
          = ((Measure.pi fun l : Fin 2 ↦ expMeasure (w l)).map (Function.eval 0)).map emb₁ := by
            rw [Measure.map_map hm_emb₁ (measurable_pi_apply 0)]
            congr 1; funext d; ext l; fin_cases l <;> rfl
        _ = (expMeasure S).map emb₁ := by
            rw [(measurePreserving_eval (fun l : Fin 2 ↦ expMeasure (w l)) 0).map_eq]; rfl
    simp only [hsum_w, hatom₀, hatom₁, w, Matrix.cons_val_zero, Matrix.cons_val_one]
  let zeroAt (i : ι) : (ι → ℝ) → EuclideanSpace ℝ ι :=
    fun e ↦ WithLp.toLp 2 fun j ↦ if j = i then 0 else e j
  let atom (i : ι) : Measure (EuclideanSpace ℝ ι) :=
    ENNReal.ofReal (a i / ∑ m, a m) • (Measure.pi fun j ↦ expMeasure (a j)).map (zeroAt i)
  have htarget_split : bernoulliExpMeasure a = (∑ m : J, atom m.1) + atom k := by
    rw [bernoulliExpMeasure_eq_sum a]
    change ∑ i : ι, atom i = (∑ m : {j : ι // j ≠ k}, atom m.1) + atom k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_comm,
      Finset.sum_subtype (Finset.univ.erase k) (p := fun j ↦ j ≠ k) (fun _ ↦ by simp) atom]
  have hmp := TauCeti.measurePreserving_piSplitAt (fun i ↦ expMeasure (a i)) k
  let _ : IsProbabilityMeasure ((expMeasure (a k)).map emb₀) :=
    ⟨by rw [Measure.map_apply hm_emb₀ .univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsFiniteMeasure
      (ENNReal.ofReal (S / ∑ i, a i) • (expMeasure (a k)).map emb₀) := ⟨by simp⟩
  change ((bernoulliExpMeasure w).prod (bernoulliExpMeasure aSub)).map
      (bernoulliExpStickCombine k) = bernoulliExpMeasure a
  rw [hw_decomp, Measure.add_prod,
    Measure.map_add _ _ (measurable_bernoulliExpStickCombine k), htarget_split]
  congr 1
  · let zeroSub (m : J) : (J → ℝ) → EuclideanSpace ℝ J :=
      fun d ↦ WithLp.toLp 2 fun j : J ↦ if j = m then 0 else d j
    have hm_zeroSub (m : J) : Measurable (zeroSub m) := by
      refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ ?_)
      by_cases hjm : j = m
      · subst hjm; simpa only [↓reduceIte] using measurable_const
      · simpa only [ite_eq_right hjm] using measurable_pi_apply j
    let _ (m : J) : IsProbabilityMeasure
        ((Measure.pi fun j : J ↦ expMeasure (a j.1)).map (zeroSub m)) :=
      ⟨by rw [Measure.map_apply (hm_zeroSub m) .univ, Set.preimage_univ, measure_univ]⟩
    let _ (m : J) : IsFiniteMeasure
        (ENNReal.ofReal (a m.1 / S) •
          (Measure.pi fun j : J ↦ expMeasure (a j.1)).map (zeroSub m)) := ⟨by simp⟩
    rw [Measure.prod_smul_left,
      Measure.map_smul _ (measurable_bernoulliExpStickCombine k).aemeasurable]
    have haSub_sum : bernoulliExpMeasure aSub =
        ∑ m : J, ENNReal.ofReal (a m.1 / S) •
          (Measure.pi fun j : J ↦ expMeasure (a j.1)).map (zeroSub m) :=
      bernoulliExpMeasure_eq_sum aSub
    rw [haSub_sum, prod_finset_sum_dl,
      Measure.map_finset_sum' (measurable_bernoulliExpStickCombine k).aemeasurable,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Measure.prod_smul_right,
      Measure.map_smul _ (measurable_bernoulliExpStickCombine k).aemeasurable, smul_smul]
    have hwt : ENNReal.ofReal (S / ∑ i, a i) * ENNReal.ofReal (a m.1 / S) =
        ENNReal.ofReal (a m.1 / ∑ i, a i) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hS.le hsum_pos.le)]
      congr 1; field_simp [hS.ne', hsum_pos.ne']
    rw [hwt]
    dsimp only [atom]
    congr 1
    rw [Measure.map_prod_map _ _ hm_emb₀ (hm_zeroSub m),
      Measure.map_map (measurable_bernoulliExpStickCombine k) (hm_emb₀.prodMap (hm_zeroSub m)),
      ← hmp.map_eq,
      Measure.map_map
        ((measurable_bernoulliExpStickCombine k).comp (hm_emb₀.prodMap (hm_zeroSub m)))
        hmp.measurable]
    congr 1; funext e; ext i
    by_cases hi : i = k
    · subst hi
      have hkm : i ≠ m.1 := m.2.symm
      simp [emb₀, zeroAt, hkm]
    · have hij : (⟨i, hi⟩ : J) = m ↔ i = m.1 := Subtype.ext_iff
      simp [hi, emb₀, zeroSub, zeroAt, hij]
  · rw [Measure.prod_smul_left,
      Measure.map_smul _ (measurable_bernoulliExpStickCombine k).aemeasurable]
    dsimp only [atom]
    congr 1
    let insZero : (J → ℝ) → EuclideanSpace ℝ ι :=
      fun d ↦ WithLp.toLp 2 fun i ↦ if hi : i = k then 0 else d ⟨i, hi⟩
    have hm_ins : Measurable insZero := by
      refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      by_cases hi : i = k
      · subst hi; simpa only [↓reduceDIte] using measurable_const
      · simpa only [dite_eq_right hi] using measurable_pi_apply (⟨i, hi⟩ : J)
    have hm_shift : Measurable (fun p : ℝ × EuclideanSpace ℝ J ↦ fun j : J ↦ p.1 + p.2 j) :=
      measurable_pi_iff.mpr fun j ↦ measurable_fst.add
        ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd))
    have hprod_map : ((expMeasure S).map emb₁).prod (bernoulliExpMeasure aSub) =
        ((expMeasure S).prod (bernoulliExpMeasure aSub)).map (Prod.map emb₁ id) := by
      simpa only [Measure.map_id] using
        Measure.map_prod_map (expMeasure S) (bernoulliExpMeasure aSub) hm_emb₁ measurable_id
    rw [hprod_map,
      Measure.map_map (measurable_bernoulliExpStickCombine k) (hm_emb₁.prodMap measurable_id)]
    have hcomp : bernoulliExpStickCombine k ∘ Prod.map emb₁ id =
        insZero ∘ fun p : ℝ × EuclideanSpace ℝ J ↦ fun j : J ↦ p.1 + p.2 j := by
      funext p; ext i
      by_cases hi : i = k <;> simp [hi, emb₁, insZero]
    rw [hcomp, ← Measure.map_map hm_ins hm_shift]
    have hrec : ((expMeasure S).prod (bernoulliExpMeasure aSub)).map
        (fun p : ℝ × EuclideanSpace ℝ J ↦ fun j : J ↦ p.1 + p.2 j) =
        Measure.pi fun j : J ↦ expMeasure (a j.1) :=
      map_add_prod_expMeasure_bernoulliExpMeasure haSub
    have hsnd : (Measure.pi fun j : J ↦ expMeasure (a j.1)) =
        (Measure.pi fun i ↦ expMeasure (a i)).map (fun e : ι → ℝ ↦ fun j : J ↦ e j.1) := by
      calc (Measure.pi fun j : J ↦ expMeasure (a j.1))
          = ((expMeasure (a k)).prod (Measure.pi fun j : J ↦ expMeasure (a j.1))).map Prod.snd := by
            rw [Measure.map_snd_prod, measure_univ, one_smul]
        _ = ((Measure.pi fun i ↦ expMeasure (a i)).map (Equiv.piSplitAt k fun _ ↦ ℝ)).map
            Prod.snd := by rw [← hmp.map_eq]
        _ = (Measure.pi fun i ↦ expMeasure (a i)).map (fun e : ι → ℝ ↦ fun j : J ↦ e j.1) := by
            rw [Measure.map_map measurable_snd hmp.measurable]; rfl
    rw [hrec, hsnd, Measure.map_map hm_ins (by fun_prop)]
    congr 1

/-- Random-variable stick-breaking distributional recursion for generalized Bernoulli--Exponential
laws: for any nontrivial finite index type `ι`, index `k : ι`, and positive weights `a : ι → ℝ`
(`0 < a i`), if `Y` has law `bernoulliExpMeasure ![∑ j : {j // j ≠ k}, a j.1, a k]`, `Z` has law
`bernoulliExpMeasure (fun j : {j // j ≠ k} ↦ a j.1)`, and `Y` and `Z` are independent, then
`ω ↦ bernoulliExpStickCombine k (Y ω, Z ω)` has law `bernoulliExpMeasure a`. -/
theorem hasLaw_bernoulliExpStickCombine {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [MeasurableSpace Ω] {P : Measure Ω} {k : ι} {Y : Ω → EuclideanSpace ℝ (Fin 2)}
    {Z : Ω → EuclideanSpace ℝ {j : ι // j ≠ k}} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hY : HasLaw Y (bernoulliExpMeasure ![∑ j : {j : ι // j ≠ k}, a j.1, a k]) P)
    (hZ : HasLaw Z (bernoulliExpMeasure fun j : {j : ι // j ≠ k} ↦ a j.1) P)
    (h_indep : IndepFun Y Z P) :
    HasLaw (fun ω ↦ bernoulliExpStickCombine k (Y ω, Z ω)) (bernoulliExpMeasure a) P := by
  have instNE : Nonempty {j : ι // j ≠ k} := let ⟨j, hj⟩ := exists_ne k; ⟨⟨j, hj⟩⟩
  have hS : 0 < ∑ j : {j : ι // j ≠ k}, a j.1 :=
    Finset.sum_pos (fun j _ ↦ ha j.1) Finset.univ_nonempty
  have hw : ∀ l : Fin 2, 0 < (![∑ j : {j : ι // j ≠ k}, a j.1, a k] : Fin 2 → ℝ) l :=
    Fin.forall_fin_two.mpr ⟨hS, ha k⟩
  let _ := isProbabilityMeasure_bernoulliExpMeasure hw
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  exact (HasLaw.mk (measurable_bernoulliExpStickCombine k).aemeasurable
    (map_bernoulliExpStickCombine_prod k ha)).comp (h_indep.hasLaw_prod hY hZ)

/-- Order-`(M + 2)` stick-breaking distributional recursion at the last coordinate
`Fin.last (M + 1)`: for positive weights `a : Fin (M + 2) → ℝ` (`0 < a i`), if `Y` has law
`bernoulliExpMeasure ![∑ i : Fin (M + 1), a (Fin.castSucc i), a (Fin.last (M + 1))]`, `Z` has law
`bernoulliExpMeasure (fun i : Fin (M + 1) ↦ a (Fin.castSucc i))`, and `Y` and `Z` are independent,
then `(Y 0 + Z 0, ..., Y 0 + Z M, Y 1)` has law `bernoulliExpMeasure a`. -/
theorem hasLaw_bernoulliExpStickCombine_fin {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin 2)} {Z : Ω → EuclideanSpace ℝ (Fin (M + 1))}
    {a : Fin (M + 2) → ℝ} (ha : ∀ i, 0 < a i)
    (hY : HasLaw Y
      (bernoulliExpMeasure ![∑ i : Fin (M + 1), a (Fin.castSucc i), a (Fin.last (M + 1))]) P)
    (hZ : HasLaw Z (bernoulliExpMeasure fun i : Fin (M + 1) ↦ a (Fin.castSucc i)) P)
    (h_indep : IndepFun Y Z P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (Fin.snoc (fun i : Fin (M + 1) ↦ Y ω 0 + Z ω i) (Y ω 1)))
      (bernoulliExpMeasure a) P := by
  let k : Fin (M + 2) := Fin.last (M + 1)
  let e : Fin (M + 1) ≃ {j : Fin (M + 2) // j ≠ k} := finSuccAboveEquiv k
  let L : EuclideanSpace ℝ (Fin (M + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ {j : Fin (M + 2) // j ≠ k} :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have he_val (i : Fin (M + 1)) : (e i).1 = Fin.castSucc i := by
    simp [e, k, finSuccAboveEquiv_apply, Fin.succAbove_last]
  have hsum_eq : ∑ i : Fin (M + 1), a (Fin.castSucc i) = ∑ j : {j : Fin (M + 2) // j ≠ k}, a j.1 :=
    (Finset.sum_congr rfl fun i _ ↦ (congrArg a (he_val i)).symm).trans
      (Equiv.sum_comp e fun j : {j : Fin (M + 2) // j ≠ k} ↦ a j.1)
  have hY' : HasLaw Y (bernoulliExpMeasure ![∑ j : {j : Fin (M + 2) // j ≠ k}, a j.1, a k]) P := by
    simpa only [← hsum_eq, k] using hY
  have ha_comp : (fun j : {j : Fin (M + 2) // j ≠ k} ↦ a j.1) ∘ e =
      fun i : Fin (M + 1) ↦ a (Fin.castSucc i) :=
    funext fun i ↦ by simp [Function.comp_apply, he_val]
  have hmapL : (bernoulliExpMeasure fun i : Fin (M + 1) ↦ a (Fin.castSucc i)).map L =
      bernoulliExpMeasure fun j : {j : Fin (M + 2) // j ≠ k} ↦ a j.1 := by
    rw [← ha_comp]
    exact map_piLpCongrLeft_bernoulliExpMeasure e fun j ↦ ha j.1
  have hLZ : HasLaw (fun ω ↦ L (Z ω))
      (bernoulliExpMeasure fun j : {j : Fin (M + 2) // j ≠ k} ↦ a j.1) P :=
    (HasLaw.mk L.continuous.measurable.aemeasurable hmapL).comp hZ
  have hcomb := hasLaw_bernoulliExpStickCombine ha hY' hLZ
    (h_indep.comp measurable_id L.continuous.measurable)
  have hfun_eq : (fun ω ↦ bernoulliExpStickCombine k (Y ω, L (Z ω))) =
      fun ω ↦ WithLp.toLp 2 (Fin.snoc (fun i : Fin (M + 1) ↦ Y ω 0 + Z ω i) (Y ω 1)) := by
    funext ω; ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [k]
    · have hj_ne : j.castSucc ≠ k := Fin.castSucc_ne_last j
      have he_j : (⟨j.castSucc, hj_ne⟩ : {m : Fin (M + 2) // m ≠ k}) = e j :=
        Subtype.ext (he_val j).symm
      have hL_apply : (L (Z ω)).ofLp ⟨j.castSucc, hj_ne⟩ = (Z ω).ofLp j := by
        rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, he_j,
          Equiv.symm_apply_apply]
      simp [hj_ne, hL_apply]
  rwa [hfun_eq] at hcomb

end DirichletSmallScaleLimit

end Papers.arxiv_2310_17123
