module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Helffer, "Stability estimates for
   semigroups in the Banach case", arXiv:2303.09320, https://arxiv.org/abs/2303.09320, DOI:
   https://doi.org/10.1007/s00028-024-00958-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09320.Defs
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Bundled Duhamel Operator, Resolvent Radius, Cutoffs, and Interval Sobolev Functionals

Bundled continuous linear Duhamel convolution operator $\mathcal{K}^+$ on
$L^p_\omega(\mathbb{R}_+; B)$, Hilbert half-plane resolvent radius $r(\omega)$, reflection
$\iota_t$, admissible cutoffs, and interval Sobolev spaces $W^{1,p}(]\sigma, \tau[)$ with
variational functionals for B. Helffer, *Stability estimates for semigroups in the Banach case*
(`main.tex`).

## Main declarations

* `Papers.arxiv_2303_09320.duhamelOperatorLp`: bundled continuous linear operator
  $\mathcal{K}^+ : L^p_\omega(\mathbb{R}_+; B) \toL[\mathbb{R}] L^p_\omega(\mathbb{R}_+; B)$.
* `Papers.arxiv_2303_09320.hilbertResolventESup`,
  `Papers.arxiv_2303_09320.hilbertResolventRadius`: half-plane resolvent supremum
  $\sup_{\mathrm{Re}\,z \ge \omega} \|(z - A)^{-1}\|$ and its reciprocal radius $r(\omega)$.
* `Papers.arxiv_2303_09320.timeReflect`, `Papers.arxiv_2303_09320.IsAdmissibleCutoff`,
  `Papers.arxiv_2303_09320.CutoffSign`: midpoint reflection $(\iota_t f)(s) = f(t - s)$,
  $C^1([0, \infty))$ admissible cutoffs, and positive/negative part selectors $x_\pm$.
* `Papers.arxiv_2303_09320.IntervalW1p`, `Papers.arxiv_2303_09320.w1pRep`,
  `Papers.arxiv_2303_09320.w1pDeriv`, `Papers.arxiv_2303_09320.sobolevWST`,
  `Papers.arxiv_2303_09320.sobolevWMon`, `Papers.arxiv_2303_09320.sobolevH`,
  `Papers.arxiv_2303_09320.sobolevG`: interval Sobolev spaces $W^{1,p}(]\sigma, \tau[)$ and
  boundary/monotonicity constraint subsets.
* `Papers.arxiv_2303_09320.variationalInf`, `Papers.arxiv_2303_09320.variationalSup`,
  `Papers.arxiv_2303_09320.kernelRatio`, `Papers.arxiv_2303_09320.kernelRatioInf`:
  variational quantities $I_{\inf, p}$, $J_{\sup, p}$, $K^p(b, \theta, v)$, and
  $K^p_{\inf}(b, \theta)$.

## Source correspondence

* `main.tex`:
  - Lines 81–85 — `hilbertResolventESup`, `hilbertResolventRadius`.
  - `\eqref{eq:K}`, `\eqref{eq:Ka}` (lines 104–110) — `duhamelOperatorLp`.
  - `\eqref{defpropchi}` (lines 132–153) — `IsAdmissibleCutoff`, `timeReflect`, `CutoffSign`.
  - `\eqref{eq:defIp}`, `\eqref{eq:defJp}` (lines 523–531) — `variationalInf`, `variationalSup`.
  - `\eqref{red.0.5}`, `\eqref{red.2}`, `\eqref{red.3}`, `\eqref{red:3ap}` (lines 588–607) —
    `IntervalW1p`, `sobolevWST`, `sobolevH`, `sobolevWMon`, `sobolevG`.
  - `\eqref{Kbthetav}` (lines 677–685) — `kernelRatio`, `kernelRatioInf`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-! ### Section 1: Bundled Duhamel operator on Banach spaces -/

section DuhamelBanach

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private lemma continuous_uncurry_realOperator (S : StronglyContinuousSemigroup B) :
    Continuous (fun p : ℝ × B ↦ S.realOperator p.1 p.2) :=
  continuousOn_univ.mp (S.continuousOn_realOperator_apply continuousOn_fst continuousOn_snd)

/-- On an arbitrary Banach space $B$ (without separability assumptions), if $u$ is a.e. strongly
measurable on $(0, t)$, then $s \mapsto S(t - s) u(s)$ is a.e. strongly measurable on $(0, t)$. -/
theorem aestronglyMeasurable_realOperator_sub (S : StronglyContinuousSemigroup B) {u : ℝ → B}
    {t : ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 t))) :
    AEStronglyMeasurable (fun s ↦ S.realOperator (t - s) (u s)) (volume.restrict (Ioo 0 t)) :=
  (continuous_uncurry_realOperator S).comp_aestronglyMeasurable
    (((continuous_const.sub continuous_id).aestronglyMeasurable).prodMk hu)

/-- Joint a.e. strong measurability of $(t, s) \mapsto S(t - s) u(s)$ on $J \times I$ for any
arbitrary Banach space $B$ whenever $u$ is a.e. strongly measurable on $I$. -/
theorem aestronglyMeasurable_uncurry_realOperator_sub (S : StronglyContinuousSemigroup B)
    (J : Set ℝ) {I : Set ℝ} {u : ℝ → B} (hu : AEStronglyMeasurable u (volume.restrict I)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ S.realOperator (p.1 - p.2) (u p.2))
      ((volume.restrict J).prod (volume.restrict I)) :=
  (continuous_uncurry_realOperator S).comp_aestronglyMeasurable
    (((continuous_fst.sub continuous_snd).aestronglyMeasurable).prodMk hu.comp_snd)

/-- Local Bochner integrability of the Duhamel integrand $s \mapsto S(t - s) u(s)$ on $(0, t)$
whenever $u$ is integrable on $(0, t)$. -/
theorem integrableOn_duhamelConv_integrand (S : StronglyContinuousSemigroup B) {u : ℝ → B}
    {t : ℝ} (hu : IntegrableOn u (Ioo 0 t) volume) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (u s)) (Ioo 0 t) volume := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioo_eq_empty (not_lt.mpr ht)]
    exact integrableOn_empty
  · obtain ⟨ω₀, M₀, hb⟩ := S.existsGrowthBound
    refine Integrable.mono' (hu.norm.const_mul (M₀ * Real.exp (max ω₀ 0 * t)))
      (aestronglyMeasurable_realOperator_sub S hu.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
    calc ‖S.realOperator (t - s) (u s)‖
        ≤ ‖S.realOperator (t - s)‖ * ‖u s‖ := (S.realOperator (t - s)).le_opNorm _
      _ ≤ (M₀ * Real.exp (max ω₀ 0 * t)) * ‖u s‖ :=
          mul_le_mul_of_nonneg_right
            (hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]))
            (norm_nonneg _)

/-- Additivity of `duhamelConv` for locally integrable inputs on $(0, t)$. -/
theorem duhamelConv_add (S : StronglyContinuousSemigroup B) {u v : ℝ → B} {t : ℝ}
    (hu : IntegrableOn u (Ioo 0 t) volume) (hv : IntegrableOn v (Ioo 0 t) volume) :
    duhamelConv S (u + v) t = duhamelConv S u t + duhamelConv S v t := by
  simp only [duhamelConv_apply, Pi.add_apply, map_add]
  exact integral_add (integrableOn_duhamelConv_integrand S hu)
    (integrableOn_duhamelConv_integrand S hv)

/-- If $u : \mathbb{R} \to B$ is locally Bochner integrable on $(0, T)$ for every $T > 0$ (on an
arbitrary Banach space $B$), then `duhamelConv S u` is continuous on $\mathbb{R}$. -/
theorem continuous_duhamelConv (S : StronglyContinuousSemigroup B) {u : ℝ → B}
    (hu : ∀ T : ℝ, 0 < T → IntegrableOn u (Ioo 0 T) volume) :
    Continuous (duhamelConv S u) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let T : ℝ := max t₀ 0 + 1
  have hT_pos : 0 < T := by positivity
  have ht₀_lt : t₀ < T := lt_of_le_of_lt (le_max_left t₀ 0) (lt_add_one _)
  have huT : Integrable u (volume.restrict (Ioo 0 T)) := hu T hT_pos
  obtain ⟨ω₀, M₀, hb⟩ := S.existsGrowthBound
  let C : ℝ := M₀ * Real.exp (max ω₀ 0 * T)
  let F : ℝ → ℝ → B := fun t s ↦ (Ioo 0 t).indicator (fun r ↦ S.realOperator (t - r) (u r)) s
  have hcont : ContinuousAt (fun t ↦ ∫ s in Ioo 0 T, F t s) t₀ := by
    refine MeasureTheory.continuousAt_of_dominated (bound := fun s ↦ C * ‖u s‖) ?_ ?_
      (huT.norm.const_mul C) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      exact ((continuous_uncurry_realOperator S).comp_aestronglyMeasurable
        (((continuous_const.sub continuous_id).aestronglyMeasurable).prodMk
          huT.aestronglyMeasurable)).indicator measurableSet_Ioo
    · filter_upwards [Iio_mem_nhds ht₀_lt] with t ht
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
      by_cases hst : s ∈ Ioo 0 t
      · simp only [F, indicator_of_mem hst]
        calc ‖S.realOperator (t - s) (u s)‖
            ≤ ‖S.realOperator (t - s)‖ * ‖u s‖ := (S.realOperator (t - s)).le_opNorm _
          _ ≤ C * ‖u s‖ :=
              mul_le_mul_of_nonneg_right
                (hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hst.2.le)
                  (by linarith [mem_Iio.mp ht, hs.1]))
                (norm_nonneg _)
      · simp only [F, indicator_of_notMem hst, norm_zero]
        exact mul_nonneg (by positivity [hb.one_le]) (norm_nonneg _)
    · have hne : ∀ᵐ s ∂volume.restrict (Ioo 0 T), s ≠ t₀ := by
        refine ae_restrict_of_ae ?_; rw [ae_iff]; simp
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioo] with s hs_ne hs_mem
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · have heq : (fun t ↦ F t s) =ᶠ[𝓝 t₀] fun t ↦ S.realOperator (t - s) (u s) := by
          filter_upwards [Ioi_mem_nhds hlt] with t ht
          have hmem : s ∈ Ioo 0 t := ⟨hs_mem.1, ht⟩
          exact indicator_of_mem hmem _
        exact (((S.continuous_realOperator_apply (u s)).comp
          (continuous_id.sub continuous_const)).continuousAt).congr heq.symm
      · have heq : (fun t ↦ F t s) =ᶠ[𝓝 t₀] fun _ ↦ 0 := by
          filter_upwards [Iio_mem_nhds hgt] with t ht
          have hnot : s ∉ Ioo 0 t := fun h ↦ not_lt_of_gt ht h.2
          exact indicator_of_notMem hnot _
        exact continuousAt_const.congr heq.symm
  refine hcont.congr ?_
  filter_upwards [Iio_mem_nhds ht₀_lt] with t ht
  simp only [F, setIntegral_indicator measurableSet_Ioo]
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [Ioo_eq_empty (not_lt.mpr ht0), inter_empty, setIntegral_empty,
      duhamelConv_of_nonpos S u ht0]
  · rw [inter_eq_right.mpr (Ioo_subset_Ioo_right (mem_Iio.mp ht).le), duhamelConv_apply]

/-- For locally integrable $u$, `duhamelConv S u` is a.e. strongly measurable with respect to
`weightedHalfLineMeasure ω p` (without separability assumptions on $B$). -/
theorem aestronglyMeasurable_duhamelConv (S : StronglyContinuousSemigroup B) (ω p : ℝ) {u : ℝ → B}
    (hu : ∀ T : ℝ, 0 < T → IntegrableOn u (Ioo 0 T) volume) :
    AEStronglyMeasurable (duhamelConv S u) (weightedHalfLineMeasure ω p) :=
  (continuous_duhamelConv S hu).aestronglyMeasurable

omit [CompleteSpace B] in
private lemma memLp_duhamelConv_weightedHalfLineLp (S : StronglyContinuousSemigroup B) (ω : ℝ)
    {p : ℝ} (hp : 1 ≤ p) (hK : duhamelENorm S ω p ≠ ⊤) (u : WeightedHalfLineLp B ω p) :
    MemLp (duhamelConv S u) (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) :=
  (eLpNorm_duhamelConv_weightedHalfLineLp_le S ω (by linarith) u).trans_lt
    (ENNReal.mul_lt_top hK.lt_top ENNReal.ofReal_lt_top)

/-- Bundled continuous linear Duhamel convolution operator
$\mathcal{K}^+ : L^p_\omega(\mathbb{R}_+; B) \to L^p_\omega(\mathbb{R}_+; B)$ for $1 \le p$ and
$K_{\omega, p} < \infty$. -/
def duhamelOperatorLp (S : StronglyContinuousSemigroup B) (ω p : ℝ) [Fact (1 ≤ p)]
    (hK : duhamelENorm S ω p ≠ ⊤) :
    WeightedHalfLineLp B ω p →L[ℝ] WeightedHalfLineLp B ω p :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_duhamelConv_weightedHalfLineLp S ω Fact.out hK u).toLp
        (duhamelConv S u)
      map_add' := fun u v ↦ by
        have hp : 1 ≤ p := Fact.out
        have hp0 : 0 < p := by linarith
        apply Lp.ext
        filter_upwards [(memLp_duhamelConv_weightedHalfLineLp S ω hp hK (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_duhamelConv_weightedHalfLineLp S ω hp hK u).toLp _)
            ((memLp_duhamelConv_weightedHalfLineLp S ω hp hK v).toLp _),
          (memLp_duhamelConv_weightedHalfLineLp S ω hp hK u).coeFn_toLp,
          (memLp_duhamelConv_weightedHalfLineLp S ω hp hK v).coeFn_toLp] with t ht1 ht2 ht3 ht4
        rw [ht1, ht2, Pi.add_apply, ht3, ht4]
        have hae : (⇑(u + v : WeightedHalfLineLp B ω p)) =ᵐ[volume.restrict (Ioi 0)]
            ⇑u + ⇑v := ae_eq_weightedHalfLineMeasure_iff.mp (Lp.coeFn_add u v)
        rw [duhamelConv_congr_ae S hae t]
        exact duhamelConv_add S
          (integrableOn_Ioo_of_expWeightedLpENorm_lt_top hp
            (ofReal_norm_weightedHalfLineLp_eq hp0 u ▸ ENNReal.ofReal_lt_top) t)
          (integrableOn_Ioo_of_expWeightedLpENorm_lt_top hp
            (ofReal_norm_weightedHalfLineLp_eq hp0 v ▸ ENNReal.ofReal_lt_top) t)
      map_smul' := fun c u ↦ by
        have hp : 1 ≤ p := Fact.out
        apply Lp.ext
        filter_upwards [(memLp_duhamelConv_weightedHalfLineLp S ω hp hK (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_duhamelConv_weightedHalfLineLp S ω hp hK u).toLp _),
          (memLp_duhamelConv_weightedHalfLineLp S ω hp hK u).coeFn_toLp] with t ht1 ht2 ht3
        rw [ht1, RingHom.id_apply, ht2, Pi.smul_apply, ht3]
        have hae : (⇑(c • u : WeightedHalfLineLp B ω p)) =ᵐ[volume.restrict (Ioi 0)]
            c • ⇑u := ae_eq_weightedHalfLineMeasure_iff.mp (Lp.coeFn_smul c u)
        rw [duhamelConv_congr_ae S hae t, duhamelConv_smul] }
    (duhamelNorm S ω p)
    (fun u ↦ by
      have hp0 : 0 < p := by linarith [(Fact.out : 1 ≤ p)]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, duhamelNorm_def, ← ENNReal.toReal_ofReal (norm_nonneg u),
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top)
        (eLpNorm_duhamelConv_weightedHalfLineLp_le S ω hp0 u))

/-- Almost-everywhere evaluation of `duhamelOperatorLp` on $(0, \infty)$. -/
theorem coeFn_duhamelOperatorLp (S : StronglyContinuousSemigroup B) (ω p : ℝ) [Fact (1 ≤ p)]
    (hK : duhamelENorm S ω p ≠ ⊤) (u : WeightedHalfLineLp B ω p) :
    (duhamelOperatorLp S ω p hK u : ℝ → B) =ᵐ[volume.restrict (Ioi 0)] duhamelConv S u :=
  ae_eq_weightedHalfLineMeasure_iff.mp
    (memLp_duhamelConv_weightedHalfLineLp S ω Fact.out hK u).coeFn_toLp

/-- The operator norm of `duhamelOperatorLp S ω p hK` equals `duhamelNorm S ω p`. -/
@[simp]
theorem norm_duhamelOperatorLp (S : StronglyContinuousSemigroup B) (ω p : ℝ) [Fact (1 ≤ p)]
    (hK : duhamelENorm S ω p ≠ ⊤) :
    ‖duhamelOperatorLp S ω p hK‖ = duhamelNorm S ω p := by
  refine le_antisymm ?_ ?_
  · rw [duhamelOperatorLp]
    exact LinearMap.mkContinuous_norm_le _ (duhamelNorm_nonneg S ω p) _
  · have hen : duhamelENorm S ω p ≤ ENNReal.ofReal ‖duhamelOperatorLp S ω p hK‖ := by
      refine duhamelENorm_le_of_forall_le fun u ↦ ?_
      have hp0 : 0 < p := by linarith [(Fact.out : 1 ≤ p)]
      have hae : (duhamelOperatorLp S ω p hK u : ℝ → B) =ᵐ[weightedHalfLineMeasure ω p]
          duhamelConv S u := (memLp_duhamelConv_weightedHalfLineLp S ω Fact.out hK u).coeFn_toLp
      rw [← eLpNorm_congr_ae hae, eLpNorm_weightedHalfLineMeasure_eq ω hp0,
        ← ofReal_norm_weightedHalfLineLp_eq hp0 (duhamelOperatorLp S ω p hK u),
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((duhamelOperatorLp S ω p hK).le_opNorm u)
    rw [duhamelNorm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hen).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))

/-- On a nontrivial Banach space for $1 \le p$, `duhamelENorm S ω p` is strictly positive. -/
theorem duhamelENorm_pos [Nontrivial B] (S : StronglyContinuousSemigroup B) (ω : ℝ) {p : ℝ}
    (hp : 1 ≤ p) : 0 < duhamelENorm S ω p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, hx⟩ := exists_ne (0 : B)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (S.realOperator_continuousAt_zero x) (‖x‖ / 2) (half_pos hx_pos)
  let u : ℝ → B := (Ioo 0 δ).indicator (fun _ ↦ x)
  have hu_lt : expWeightedLpENorm ω p (Ioi 0) u < ⊤ := by
    rw [expWeightedLpENorm_def]
    have hind : (fun s ↦ Real.exp (-(ω * s)) • u s) =
        (Ioo 0 δ).indicator (fun s ↦ Real.exp (-(ω * s)) • x) := by
      ext s; by_cases hs : s ∈ Ioo 0 δ <;> simp [u, hs]
    rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    have hg_cont : ContinuousOn (fun s ↦ Real.exp (-(ω * s)) • x) (Icc 0 δ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.smul
        continuousOn_const
    exact ContinuousOn.memLp_restrict_of_subset_isCompact hg_cont isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self (ENNReal.ofReal p)
  have hu_lp : MemLp u (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) := by
    rwa [MemLp, eLpNorm_weightedHalfLineMeasure_eq ω hp0 u]
  let U : WeightedHalfLineLp B ω p := hu_lp.toLp u
  let t₁ : ℝ := δ / 2
  have ht₁_pos : 0 < t₁ := half_pos hδ_pos
  have ht₁_lt : t₁ < δ := half_lt_self hδ_pos
  have hconv_ne : duhamelConv S U t₁ ≠ 0 := by
    rw [duhamelConv_congr_ae S (ae_eq_weightedHalfLineMeasure_iff.mp hu_lp.coeFn_toLp) t₁]
    intro hzero
    have heq : duhamelConv S u t₁ = ∫ s in Ioo 0 t₁, S.realOperator (t₁ - s) x := by
      rw [duhamelConv_apply]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsδ : s ∈ Ioo 0 δ := ⟨hs.1, hs.2.trans ht₁_lt⟩
      rw [show u s = x from indicator_of_mem hsδ _]
    rw [heq] at hzero
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ x) (Ioo 0 t₁) volume :=
      integrableOn_const (by simp)
    have hS_int : IntegrableOn (fun s ↦ S.realOperator (t₁ - s) x) (Ioo 0 t₁) volume :=
      integrableOn_duhamelConv_integrand S hconst_int
    have hdiff : -(t₁ • x) = ∫ s in Ioo 0 t₁, (S.realOperator (t₁ - s) x - x) := by
      rw [integral_sub hS_int hconst_int, hzero, zero_sub]; congr 1
      simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal ht₁_pos.le]
    have hnorm_lhs : ‖-(t₁ • x)‖ = t₁ * ‖x‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht₁_pos.le]
    have hnorm_rhs : ‖∫ s in Ioo 0 t₁, (S.realOperator (t₁ - s) x - x)‖ ≤ t₁ * (‖x‖ / 2) := by
      calc ‖∫ s in Ioo 0 t₁, (S.realOperator (t₁ - s) x - x)‖
          ≤ ∫ s in Ioo 0 t₁, ‖S.realOperator (t₁ - s) x - x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo 0 t₁, (‖x‖ / 2) := by
            refine setIntegral_mono_on (hS_int.sub hconst_int).norm
              (integrableOn_const (by simp)) measurableSet_Ioo fun s hs ↦ ?_
            have hdist : dist (t₁ - s) 0 < δ := by
              rw [Real.dist_0_eq_abs, abs_of_pos (sub_pos.mpr hs.2)]; linarith [hs.1]
            have hlt := hδ hdist
            rw [S.realOperator_zero_apply, dist_eq_norm] at hlt; exact hlt.le
        _ = t₁ * (‖x‖ / 2) := by
            simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal ht₁_pos.le]
    rw [hdiff] at hnorm_lhs; linarith [mul_pos ht₁_pos hx_pos]
  have henorm_ne :
      eLpNorm (duhamelConv S U) (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) ≠ 0 := by
    intro h0
    have hcont : Continuous (duhamelConv S U) := continuous_duhamelConv S fun T _ ↦
      integrableOn_Ioo_of_expWeightedLpENorm_lt_top hp
        (ofReal_norm_weightedHalfLineLp_eq hp0 U ▸ ENNReal.ofReal_lt_top) T
    have hae : duhamelConv S U =ᵐ[volume.restrict (Ioi 0)] 0 :=
      ae_eq_weightedHalfLineMeasure_iff.mp
        ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mp h0)
    let V : Set ℝ := Ioi 0 ∩ {t | duhamelConv S U t ≠ 0}
    have hV_pos : 0 < volume V :=
      (isOpen_Ioi.inter (isOpen_ne_fun hcont continuous_const)).measure_pos volume
        ⟨t₁, ht₁_pos, hconv_ne⟩
    have hres : volume.restrict (Ioi 0) {t | duhamelConv S U t ≠ 0} = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply' measurableSet_Ioi, inter_comm] at hres
    exact hV_pos.ne' hres
  rw [duhamelENorm_def]; refine lt_of_lt_of_le ?_ (le_iSup _ U)
  exact ENNReal.div_pos_iff.mpr ⟨henorm_ne, ENNReal.ofReal_ne_top⟩

/-- On a nontrivial Banach space for $1 \le p$, `0 < duhamelRadius S ω p` iff
`duhamelENorm S ω p ≠ ⊤`. -/
theorem duhamelRadius_pos_iff [Nontrivial B] (S : StronglyContinuousSemigroup B) (ω : ℝ) {p : ℝ}
    (hp : 1 ≤ p) : 0 < duhamelRadius S ω p ↔ duhamelENorm S ω p ≠ ⊤ := by
  have hpos := duhamelENorm_pos S ω hp
  rw [duhamelRadius_def, ENNReal.toReal_pos_iff, ENNReal.inv_pos, lt_top_iff_ne_top,
    ENNReal.inv_ne_top]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hpos.ne'⟩⟩

/-- On a nontrivial Banach space for $1 \le p$ and finite `duhamelENorm S ω p`,
`0 < duhamelNorm S ω p`. -/
theorem duhamelNorm_pos [Nontrivial B] {S : StronglyContinuousSemigroup B} {ω p : ℝ} (hp : 1 ≤ p)
    (hK : duhamelENorm S ω p ≠ ⊤) : 0 < duhamelNorm S ω p := by
  rw [duhamelNorm_def]
  exact ENNReal.toReal_pos (duhamelENorm_pos S ω hp).ne' hK

end DuhamelBanach

/-! ### Section 3: Hilbert resolvent supremum and radius -/

section HilbertResolvent

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Extended half-plane resolvent supremum $\sup_{\mathrm{Re}\,z \ge \omega} \|(z - A)^{-1}\|$ in
$\mathbb{R}_{\ge 0}^\infty$ for a complex-linear $C_0$-semigroup $S$, guarded by $\top$ whenever
$z \notin \rho(A)$ so totalized off-resolvent values cannot collapse the supremum. -/
def hilbertResolventESup (S : StronglyContinuousSemigroup B) (hS : S.IsComplexLinear) (ω : ℝ) :
    ℝ≥0∞ := by
  classical
  exact ⨆ z : {z : ℂ // ω ≤ z.re},
    if (z : ℂ) ∈ LinearPMap.resolventSet (S.complexGenerator hS) then
      ENNReal.ofReal ‖LinearPMap.resolvent (S.complexGenerator hS) z‖
    else ⊤

/-- Equational unfolding of `hilbertResolventESup`. -/
theorem hilbertResolventESup_def (S : StronglyContinuousSemigroup B) (hS : S.IsComplexLinear)
    (ω : ℝ) : hilbertResolventESup S hS ω = by
      classical
      exact ⨆ z : {z : ℂ // ω ≤ z.re},
        if (z : ℂ) ∈ LinearPMap.resolventSet (S.complexGenerator hS) then
          ENNReal.ofReal ‖LinearPMap.resolvent (S.complexGenerator hS) z‖
        else ⊤ := by rw [hilbertResolventESup]

/-- Half-plane resolvent stability radius
$r(\omega) = \left(\sup_{\mathrm{Re}\,z \ge \omega} \|(z - A)^{-1}\|\right)^{-1}$. -/
def hilbertResolventRadius (S : StronglyContinuousSemigroup B) (hS : S.IsComplexLinear) (ω : ℝ) :
    ℝ := (hilbertResolventESup S hS ω)⁻¹.toReal

/-- Equational unfolding of `hilbertResolventRadius`. -/
theorem hilbertResolventRadius_def (S : StronglyContinuousSemigroup B) (hS : S.IsComplexLinear)
    (ω : ℝ) : hilbertResolventRadius S hS ω = (hilbertResolventESup S hS ω)⁻¹.toReal := by
  rw [hilbertResolventRadius]

@[simp] theorem hilbertResolventRadius_nonneg (S : StronglyContinuousSemigroup B)
    (hS : S.IsComplexLinear) (ω : ℝ) : 0 ≤ hilbertResolventRadius S hS ω := ENNReal.toReal_nonneg

/-- If `hilbertResolventESup S hS ω ≠ ⊤`, every $z \in \mathbb{C}$ with $\omega \le \mathrm{Re}\,z$
belongs to the complex resolvent set of the generator. -/
theorem mem_resolventSet_of_hilbertResolventESup_ne_top {S : StronglyContinuousSemigroup B}
    {hS : S.IsComplexLinear} {ω : ℝ} (hr : hilbertResolventESup S hS ω ≠ ⊤) {z : ℂ}
    (hz : ω ≤ z.re) : z ∈ LinearPMap.resolventSet (S.complexGenerator hS) := by
  classical
  by_contra hnot; refine hr (top_unique ?_)
  rw [hilbertResolventESup_def]; exact le_iSup_of_le ⟨z, hz⟩ (by simp [hnot])

/-- If `hilbertResolventESup S hS ω ≠ ⊤`, the operator norm of the complex resolvent at any $z$
with $\omega \le \mathrm{Re}\,z$ is bounded by `(hilbertResolventESup S hS ω).toReal`. -/
theorem norm_resolvent_le_of_hilbertResolventESup_ne_top {S : StronglyContinuousSemigroup B}
    {hS : S.IsComplexLinear} {ω : ℝ} (hr : hilbertResolventESup S hS ω ≠ ⊤) {z : ℂ}
    (hz : ω ≤ z.re) :
    ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ (hilbertResolventESup S hS ω).toReal := by
  classical
  have hmem := mem_resolventSet_of_hilbertResolventESup_ne_top hr hz
  have hle : ENNReal.ofReal ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤
      hilbertResolventESup S hS ω := by
    rw [hilbertResolventESup_def]; exact le_iSup_of_le ⟨z, hz⟩ (by simp [hmem])
  calc ‖LinearPMap.resolvent (S.complexGenerator hS) z‖
      = (ENNReal.ofReal ‖LinearPMap.resolvent (S.complexGenerator hS) z‖).toReal :=
        (ENNReal.toReal_ofReal (norm_nonneg _)).symm
    _ ≤ (hilbertResolventESup S hS ω).toReal := ENNReal.toReal_mono hr hle

/-- On a nontrivial complex normed space, `hilbertResolventESup S hS ω` is strictly positive. -/
theorem hilbertResolventESup_pos [Nontrivial B] (S : StronglyContinuousSemigroup B)
    (hS : S.IsComplexLinear) (ω : ℝ) : 0 < hilbertResolventESup S hS ω := by
  classical
  let z₀ : {z : ℂ // ω ≤ z.re} := ⟨(ω : ℂ), (Complex.ofReal_re ω).ge⟩
  by_cases hmem : (z₀ : ℂ) ∈ LinearPMap.resolventSet (S.complexGenerator hS)
  · obtain ⟨x, hx⟩ := exists_ne (0 : B)
    have hRx : LinearPMap.resolvent (S.complexGenerator hS) (z₀ : ℂ) x ≠ 0 := by
      intro hzero
      have hid := (LinearPMap.isResolventAt_resolvent hmem).smul_sub_apply x
      have hdom0 : ⟨LinearPMap.resolvent (S.complexGenerator hS) (z₀ : ℂ) x,
          (LinearPMap.isResolventAt_resolvent hmem).mem_domain x⟩ =
          (0 : (S.complexGenerator hS).domain) := Subtype.ext hzero
      rw [hdom0, hzero, smul_zero, (S.complexGenerator hS).map_zero, sub_self] at hid
      exact hx hid.symm
    have hnorm : 0 < ‖LinearPMap.resolvent (S.complexGenerator hS) (z₀ : ℂ)‖ :=
      norm_pos_iff.mpr fun hR0 ↦ hRx (by simp [hR0])
    rw [hilbertResolventESup_def]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hnorm) (le_iSup_of_le z₀ (by simp [hmem]))
  · rw [hilbertResolventESup_def]
    exact lt_of_lt_of_le ENNReal.zero_lt_top (le_iSup_of_le z₀ (by simp [hmem]))

/-- On a nontrivial complex normed space, `0 < hilbertResolventRadius S hS ω` iff
`hilbertResolventESup S hS ω ≠ ⊤`. -/
theorem hilbertResolventRadius_pos_iff [Nontrivial B] (S : StronglyContinuousSemigroup B)
    (hS : S.IsComplexLinear) (ω : ℝ) :
    0 < hilbertResolventRadius S hS ω ↔ hilbertResolventESup S hS ω ≠ ⊤ := by
  have hpos := hilbertResolventESup_pos S hS ω
  rw [hilbertResolventRadius_def, ENNReal.toReal_pos_iff, ENNReal.inv_pos, lt_top_iff_ne_top,
    ENNReal.inv_ne_top]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hpos.ne'⟩⟩

/-- When `hilbertResolventESup S hS ω ≠ ⊤` on a nontrivial complex normed space,
`0 < hilbertResolventRadius S hS ω`. -/
theorem hilbertResolventRadius_pos [Nontrivial B] {S : StronglyContinuousSemigroup B}
    {hS : S.IsComplexLinear} {ω : ℝ} (hr : hilbertResolventESup S hS ω ≠ ⊤) :
    0 < hilbertResolventRadius S hS ω := (hilbertResolventRadius_pos_iff S hS ω).mpr hr

/-- Reciprocal relation `(hilbertResolventESup S hS ω).toReal = 1 / hilbertResolventRadius`. -/
theorem toReal_hilbertResolventESup_eq_one_div (S : StronglyContinuousSemigroup B)
    (hS : S.IsComplexLinear) (ω : ℝ) :
    (hilbertResolventESup S hS ω).toReal = 1 / hilbertResolventRadius S hS ω := by
  rw [hilbertResolventRadius_def, ENNReal.toReal_inv, one_div, inv_inv]

end HilbertResolvent

/-! ### Section 4: Time reflection, cutoff admissibility, and sign parts -/

/-- Reflection $\iota_t$ across $t / 2$: `timeReflect t f s = f (t - s)`. -/
def timeReflect (t : ℝ) {α : Type*} (f : ℝ → α) (s : ℝ) : α := f (t - s)

/-- Function-level unfolding of `timeReflect`. -/
theorem timeReflect_def (t : ℝ) {α : Type*} (f : ℝ → α) : timeReflect t f = fun s ↦ f (t - s) := by
  ext s; rw [timeReflect]

/-- Pointwise evaluation of `timeReflect`. -/
@[simp, grind =] theorem timeReflect_apply (t : ℝ) {α : Type*} (f : ℝ → α) (s : ℝ) :
    timeReflect t f s = f (t - s) := by rw [timeReflect]

/-- Involution property $\iota_t (\iota_t f) = f$. -/
@[simp] theorem timeReflect_timeReflect (t : ℝ) {α : Type*} (f : ℝ → α) :
    timeReflect t (timeReflect t f) = f := by ext s; simp

/-- Derivative under midpoint reflection: $(\iota_t \Psi)'(s) = -(\iota_t \Psi')(s)$. -/
@[simp] theorem deriv_timeReflect (t s : ℝ) (Ψ : ℝ → ℝ) :
    deriv (timeReflect t Ψ) s = -timeReflect t (deriv Ψ) s := by
  rw [timeReflect_def, deriv_comp_const_sub, timeReflect_apply]

/-- Absolute derivative identity $|(\iota_t \Psi)'(s)| = |(\iota_t \Psi')(s)|$. -/
theorem abs_deriv_timeReflect (t s : ℝ) (Ψ : ℝ → ℝ) :
    |deriv (timeReflect t Ψ) s| = |timeReflect t (deriv Ψ) s| := by rw [deriv_timeReflect, abs_neg]

/-- Admissibility predicate for cutoff weights $\Phi \in C^1([0, \infty))$ satisfying $\Phi(0) = 0$
and $\Phi(t) > 0$ for all $t > 0$. -/
def IsAdmissibleCutoff (Φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 Φ (Ici 0) ∧ Φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < Φ t

/-- Equational unfolding of `IsAdmissibleCutoff`. -/
theorem isAdmissibleCutoff_def (Φ : ℝ → ℝ) :
    IsAdmissibleCutoff Φ = (ContDiffOn ℝ 1 Φ (Ici 0) ∧ Φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < Φ t) := by
  rw [IsAdmissibleCutoff]

/-- Logical characterization of `IsAdmissibleCutoff`. -/
@[simp, grind =] theorem isAdmissibleCutoff_iff {Φ : ℝ → ℝ} :
    IsAdmissibleCutoff Φ ↔ ContDiffOn ℝ 1 Φ (Ici 0) ∧ Φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < Φ t := Iff.rfl

theorem IsAdmissibleCutoff.contDiffOn {Φ : ℝ → ℝ} (hΦ : IsAdmissibleCutoff Φ) :
    ContDiffOn ℝ 1 Φ (Ici 0) := hΦ.1

theorem IsAdmissibleCutoff.continuousOn {Φ : ℝ → ℝ} (hΦ : IsAdmissibleCutoff Φ) :
    ContinuousOn Φ (Ici 0) := hΦ.1.continuousOn

theorem IsAdmissibleCutoff.apply_zero {Φ : ℝ → ℝ} (hΦ : IsAdmissibleCutoff Φ) : Φ 0 = 0 := hΦ.2.1

theorem IsAdmissibleCutoff.pos {Φ : ℝ → ℝ} (hΦ : IsAdmissibleCutoff Φ) {t : ℝ} (ht : 0 < t) :
    0 < Φ t := hΦ.2.2 t ht

/-- Every admissible cutoff is nonnegative on $[0, \infty)$. -/
theorem IsAdmissibleCutoff.nonneg {Φ : ℝ → ℝ} (hΦ : IsAdmissibleCutoff Φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Φ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hΦ.apply_zero.ge
  · exact (hΦ.pos ht_pos).le

/-- Sign selector $\epsilon \in \{+, -\}$ indexing positive and negative parts $x_+$ and $x_-$. -/
inductive CutoffSign : Type
  /-- Positive-part selector $+$, corresponding to $x_+ = \max(x, 0)$. -/
  | pos
  /-- Negative-part selector $-$, corresponding to $x_- = \max(-x, 0)$. -/
  | neg
  deriving DecidableEq

/-- Positive or negative part $x_\epsilon \ge 0$ associated with `ε : CutoffSign`. -/
def CutoffSign.part : CutoffSign → ℝ → ℝ
  | .pos, x => max x 0
  | .neg, x => max (-x) 0

@[simp, grind =] theorem CutoffSign.part_pos (x : ℝ) : CutoffSign.pos.part x = max x 0 := by
  rw [CutoffSign.part]

@[simp, grind =] theorem CutoffSign.part_neg (x : ℝ) : CutoffSign.neg.part x = max (-x) 0 := by
  rw [CutoffSign.part]

/-- Both positive and negative parts `ε.part x` are nonnegative. -/
theorem CutoffSign.part_nonneg (ε : CutoffSign) (x : ℝ) : 0 ≤ ε.part x := by
  cases ε <;> exact le_max_right _ 0

/-- Decomposition $x_+ - x_- = x$ for every $x \in \mathbb{R}$. -/
theorem CutoffSign.pos_part_sub_neg_part (x : ℝ) :
    CutoffSign.pos.part x - CutoffSign.neg.part x = x := by
  simp only [CutoffSign.part_pos, CutoffSign.part_neg, max_zero_sub_max_neg_zero_eq_self]

/-! ### Section 5: Interval Sobolev spaces `IntervalW1p` and variational functionals -/

/-- Typeclass witness `Fact (1 ≤ ENNReal.ofReal (max p 1))` ensuring `IntervalW1p σ τ p` inherits
normed-space and Banach-space instances for all real parameters $p$. -/
instance instFactOneLeOfRealMax (p : ℝ) : Fact (1 ≤ ENNReal.ofReal (max p 1)) :=
  ⟨ENNReal.one_le_ofReal.mpr (le_max_right p 1)⟩

/-- Finite-measure instance for Lebesgue measure on $(\sigma, \tau)$ viewed as `Opens ℝ`, enabling
`TauCeti.W1p.const` directly on `IntervalW1p σ τ p`. -/
instance instIsFiniteMeasureRestrictOpenIoo (σ τ : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo σ τ, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- First-order real Sobolev space $W^{1,p}(]\sigma, \tau[)$ on $(\sigma, \tau)$ for $1 \le p$,
modeled on `TauCeti.W1p` (with exponent clamped to $\max(p, 1)$ below $1$). -/
abbrev IntervalW1p (σ τ p : ℝ) : Type :=
  TauCeti.W1p volume ⟨Ioo σ τ, isOpen_Ioo⟩ (ENNReal.ofReal (max p 1))

/-- Continuous representative on $\mathbb{R}$ of $u \in W^{1,p}(]\sigma, \tau[)$ for
$\sigma < \tau$, extended outside $[\sigma, \tau]$ by endpoint projection `Set.projIcc`. -/
def w1pRep {σ τ p : ℝ} (hστ : σ < τ) (u : IntervalW1p σ τ p) : ℝ → ℝ :=
  fun t ↦ TauCeti.W1p.intervalRepresentativeL hστ u (projIcc σ τ hστ.le t)

/-- Equational unfolding of `w1pRep`. -/
theorem w1pRep_def {σ τ p : ℝ} (hστ : σ < τ) (u : IntervalW1p σ τ p) (t : ℝ) :
    w1pRep hστ u t = TauCeti.W1p.intervalRepresentativeL hστ u (projIcc σ τ hστ.le t) := by
  rw [w1pRep]

/-- Weak derivative of $u \in W^{1,p}(]\sigma, \tau[)$ as a function $\mathbb{R} \to \mathbb{R}$. -/
def w1pDeriv {σ τ p : ℝ} (u : IntervalW1p σ τ p) : ℝ → ℝ := TauCeti.W1p.gradient u

/-- Equational unfolding of `w1pDeriv`. -/
theorem w1pDeriv_def {σ τ p : ℝ} (u : IntervalW1p σ τ p) :
    w1pDeriv u = TauCeti.W1p.gradient u := by rw [w1pDeriv]

@[simp] theorem w1pRep_const {σ τ p : ℝ} (hστ : σ < τ) (c t : ℝ) :
    w1pRep hστ (TauCeti.W1p.const c : IntervalW1p σ τ p) t = c := by simp [w1pRep]

@[simp] theorem w1pRep_zero {σ τ p : ℝ} (hστ : σ < τ) (t : ℝ) :
    w1pRep hστ (0 : IntervalW1p σ τ p) t = 0 := by simp [w1pRep]

@[simp] theorem w1pRep_add {σ τ p : ℝ} (hστ : σ < τ) (u v : IntervalW1p σ τ p) (t : ℝ) :
    w1pRep hστ (u + v) t = w1pRep hστ u t + w1pRep hστ v t := by simp [w1pRep]

@[simp] theorem w1pRep_sub {σ τ p : ℝ} (hστ : σ < τ) (u v : IntervalW1p σ τ p) (t : ℝ) :
    w1pRep hστ (u - v) t = w1pRep hστ u t - w1pRep hστ v t := by simp [w1pRep]

@[simp] theorem w1pRep_smul {σ τ p : ℝ} (hστ : σ < τ) (c : ℝ) (u : IntervalW1p σ τ p) (t : ℝ) :
    w1pRep hστ (c • u) t = c * w1pRep hστ u t := by simp [w1pRep]

/-- Almost-everywhere agreement on $(\sigma, \tau)$ between `value u` and `w1pRep hστ u`. -/
theorem value_ae_eq_w1pRep {σ τ p : ℝ} (hστ : σ < τ) (u : IntervalW1p σ τ p) :
    TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo σ τ)] w1pRep hστ u :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL hστ u

/-- Every `w1pRep hστ u` is continuous on $\mathbb{R}$. -/
theorem continuous_w1pRep {σ τ p : ℝ} (hστ : σ < τ) (u : IntervalW1p σ τ p) :
    Continuous (w1pRep hστ u) :=
  (TauCeti.W1p.intervalRepresentativeL hστ u).continuous.comp continuous_projIcc

/-- Every `w1pRep hστ u` is absolutely continuous on $[\sigma, \tau]$. -/
theorem absolutelyContinuousOnInterval_w1pRep {σ τ p : ℝ} (hστ : σ < τ) (u : IntervalW1p σ τ p) :
    AbsolutelyContinuousOnInterval (w1pRep hστ u) σ τ :=
  TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hστ u

/-- Fundamental theorem of calculus for `w1pRep` and `w1pDeriv` across $s, t \in [\sigma, \tau]$. -/
theorem integral_w1pDeriv_eq_sub {σ τ p : ℝ} (hστ : σ < τ) (u : IntervalW1p σ τ p) {s t : ℝ}
    (hs : s ∈ Icc σ τ) (ht : t ∈ Icc σ τ) :
    ∫ r in s..t, w1pDeriv u r = w1pRep hστ u t - w1pRep hστ u s := by
  simpa only [w1pRep, w1pDeriv, projIcc_of_mem hστ.le hs, projIcc_of_mem hστ.le ht] using
    TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hστ u ⟨s, hs⟩ ⟨t, ht⟩

/-- Almost everywhere on $(\sigma, \tau)$, `w1pRep hστ u` has classical derivative `w1pDeriv u t`.
-/
theorem ae_hasDerivAt_w1pRep {σ τ p : ℝ} (hστ : σ < τ) (u : IntervalW1p σ τ p) :
    ∀ᵐ t ∂volume.restrict (Ioo σ τ), HasDerivAt (w1pRep hστ u) (w1pDeriv u t) t := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hστ u] with t ht hmem
  exact ht (uIoc_of_le hστ.le ▸ Ioo_subset_Ioc_self hmem)

/-- Almost-everywhere agreement of `deriv (w1pRep hστ u)` with `w1pDeriv u` on $(\sigma, \tau)$. -/
theorem deriv_w1pRep_ae_eq {σ τ p : ℝ} (hστ : σ < τ) (u : IntervalW1p σ τ p) :
    deriv (w1pRep hστ u) =ᵐ[volume.restrict (Ioo σ τ)] w1pDeriv u :=
  (ae_hasDerivAt_w1pRep hστ u).mono fun _ ht ↦ ht.deriv

/-- For $1 \le p$, the weak derivative `w1pDeriv u` belongs to $L^p(]\sigma, \tau[)$. -/
theorem memLp_w1pDeriv {σ τ p : ℝ} (hp : 1 ≤ p) (u : IntervalW1p σ τ p) :
    MemLp (w1pDeriv u) (ENNReal.ofReal p) (volume.restrict (Ioo σ τ)) := by
  simpa only [w1pDeriv, Opens.coe_mk, max_eq_left hp] using Lp.memLp (TauCeti.W1p.gradient u)

/-- The weak derivative `w1pDeriv u` is integrable on $(\sigma, \tau)$. -/
theorem integrableOn_w1pDeriv {σ τ p : ℝ} (u : IntervalW1p σ τ p) :
    IntegrableOn (w1pDeriv u) (Ioo σ τ) volume :=
  (Lp.memLp (TauCeti.W1p.gradient u)).integrable (ENNReal.one_le_ofReal.mpr (le_max_right p 1))

/-- Every absolutely continuous function $f$ on $[\sigma, \tau]$ ($\sigma < \tau$) with
$f' \in L^p(]\sigma, \tau[)$ ($1 \le p$) corresponds to a unique $u \in W^{1,p}(]\sigma, \tau[)$. -/
theorem existsUnique_intervalW1p_of_ac {σ τ p : ℝ} (hστ : σ < τ) (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f σ τ)
    (hdf : MemLp (deriv f) (ENNReal.ofReal p) (volume.restrict (Ioo σ τ))) :
    ∃! u : IntervalW1p σ τ p, (∀ t ∈ Icc σ τ, w1pRep hστ u t = f t) ∧
      w1pDeriv u =ᵐ[volume.restrict (Ioo σ τ)] deriv f := by
  have hdf' : MemLp (deriv f) (ENNReal.ofReal (max p 1)) (volume.restrict (Ioo σ τ)) := by
    rwa [max_eq_left hp]
  obtain ⟨u, hu_rep, hu_uniq⟩ := TauCeti.W1p.existsUnique_intervalRepresentativeL_eq hστ hf hdf'
  have hu_eq : ∀ t ∈ Icc σ τ, w1pRep hστ u t = f t := fun t ht ↦ by
    simpa only [w1pRep, projIcc_of_mem hστ.le ht] using hu_rep ⟨t, ht⟩
  have hu_deriv : w1pDeriv u =ᵐ[volume.restrict (Ioo σ τ)] deriv f := by
    refine (deriv_w1pRep_ae_eq hστ u).symm.trans (ae_restrict_of_forall_mem measurableSet_Ioo
      fun t ht ↦ Filter.EventuallyEq.deriv_eq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hu_eq s (Ioo_subset_Icc_self hs)
  refine ⟨u, ⟨hu_eq, hu_deriv⟩, fun v ⟨hv_eq, _⟩ ↦ hu_uniq v fun t ↦ ?_⟩
  simpa only [w1pRep, projIcc_of_mem hστ.le t.property] using hv_eq t.val t.property

/-- Endpoint-prescribed Sobolev subset $W^{1,p}_{S_0, T_0}(]\sigma, \tau[)$. -/
def sobolevWST {σ τ p : ℝ} (hστ : σ < τ) (S₀ T₀ : ℝ) : Set (IntervalW1p σ τ p) :=
  {u | w1pRep hστ u σ = S₀ ∧ w1pRep hστ u τ = T₀}

@[simp, grind =] theorem mem_sobolevWST_iff {σ τ p : ℝ} {hστ : σ < τ} {S₀ T₀ : ℝ}
    {u : IntervalW1p σ τ p} :
    u ∈ sobolevWST hστ S₀ T₀ ↔ w1pRep hστ u σ = S₀ ∧ w1pRep hστ u τ = T₀ := Iff.rfl

/-- Monotone differential Sobolev subset $\mathcal{W}^{S_0, T_0, p}_{\sigma, \tau}$. -/
def sobolevWMon {σ τ p : ℝ} (hστ : σ < τ) (S₀ T₀ : ℝ) : Set (IntervalW1p σ τ p) :=
  {u | u ∈ sobolevWST hστ S₀ T₀ ∧
    ∀ᵐ s ∂volume.restrict (Ioo σ τ), 0 ≤ w1pRep hστ u s ∧ w1pRep hστ u s ≤ w1pDeriv u s}

@[simp, grind =] theorem mem_sobolevWMon_iff {σ τ p : ℝ} {hστ : σ < τ} {S₀ T₀ : ℝ}
    {u : IntervalW1p σ τ p} : u ∈ sobolevWMon hστ S₀ T₀ ↔ u ∈ sobolevWST hστ S₀ T₀ ∧
      ∀ᵐ s ∂volume.restrict (Ioo σ τ), 0 ≤ w1pRep hστ u s ∧ w1pRep hστ u s ≤ w1pDeriv u s :=
  Iff.rfl

/-- Normalized monotone Sobolev subset $\mathcal{H}^{a, p} = \mathcal{W}^{0, 1, p}_{0, a}$. -/
def sobolevH {a p : ℝ} (ha : 0 < a) : Set (IntervalW1p 0 a p) := sobolevWMon ha 0 1

@[simp, grind =] theorem mem_sobolevH_iff {a p : ℝ} {ha : 0 < a} {u : IntervalW1p 0 a p} :
    u ∈ sobolevH ha ↔ u ∈ sobolevWST ha 0 1 ∧
      ∀ᵐ s ∂volume.restrict (Ioo 0 a), 0 ≤ w1pRep ha u s ∧ w1pRep ha u s ≤ w1pDeriv u s := Iff.rfl

/-- Dual test Sobolev subset $\mathcal{G}^{b, p}$ with $\theta(b) = 1$ and $|\theta'| \le \theta$.
-/
def sobolevG {b p : ℝ} (hb : 0 < b) : Set (IntervalW1p 0 b p) :=
  {θ | w1pRep hb θ b = 1 ∧ ∀ᵐ s ∂volume.restrict (Ioo 0 b), |w1pDeriv θ s| ≤ w1pRep hb θ s}

@[simp, grind =] theorem mem_sobolevG_iff {b p : ℝ} {hb : 0 < b} {θ : IntervalW1p 0 b p} :
    θ ∈ sobolevG hb ↔
      w1pRep hb θ b = 1 ∧ ∀ᵐ s ∂volume.restrict (Ioo 0 b), |w1pDeriv θ s| ≤ w1pRep hb θ s := Iff.rfl

/-- Every $\theta \in \mathcal{G}^{b, p}$ has nonnegative continuous representative on $[0, b]$. -/
theorem w1pRep_nonneg_of_mem_sobolevG {b p : ℝ} {hb : 0 < b} {θ : IntervalW1p 0 b p}
    (hθ : θ ∈ sobolevG hb) {s : ℝ} (hs : s ∈ Icc 0 b) : 0 ≤ w1pRep hb θ s := by
  have hae : (fun r ↦ max 0 (w1pRep hb θ r)) =ᵐ[volume.restrict (Icc 0 b)] w1pRep hb θ := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hθ.2.mono fun r hr ↦ max_eq_right ((abs_nonneg _).trans hr)
  have heq := Measure.eqOn_Icc_of_ae_eq volume hb.ne hae
    ((continuous_const.max (continuous_w1pRep hb θ)).continuousOn)
    (continuous_w1pRep hb θ).continuousOn
  exact (heq hs) ▸ le_max_left 0 _

/-- Primal variational infimum
$I_{\inf, p} = \inf_{u \in W^{1,p}_{0,1}(]0, a[)} \int_0^a m(s)^p (|u'(s)|^p - |u(s)|^p)_+\,ds$. -/
def variationalInf {a : ℝ} (ha : 0 < a) (p : ℝ) (m : ℝ → ℝ) : ℝ :=
  ⨅ u : sobolevWST (p := p) ha 0 1,
    ∫ s in Ioo 0 a, m s ^ p * max (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p) 0

/-- Equational unfolding of `variationalInf`. -/
theorem variationalInf_def {a : ℝ} (ha : 0 < a) (p : ℝ) (m : ℝ → ℝ) :
    variationalInf ha p m = ⨅ u : sobolevWST (p := p) ha 0 1,
      ∫ s in Ioo 0 a, m s ^ p * max (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p) 0 := by
  rw [variationalInf]

/-- Dual variational supremum $J_{\sup, p}$ over $\theta \in \mathcal{G}^{b, p}$. -/
def variationalSup {b : ℝ} (hb : 0 < b) (p : ℝ) (m : ℝ → ℝ) : ℝ :=
  ⨆ θ : sobolevG (p := p) hb,
    ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p)

/-- Equational unfolding of `variationalSup`. -/
theorem variationalSup_def {b : ℝ} (hb : 0 < b) (p : ℝ) (m : ℝ → ℝ) :
    variationalSup hb p m = ⨆ θ : sobolevG (p := p) hb,
      ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p) := by
  rw [variationalSup]

/-- Variational kernel ratio $K^p(b, \theta, v)$ pairing $\theta \in W^{1,p}(]0, b[)$ and
$v \in W^{1,q}(]0, b[)$ where $q = \mathrm{conjExponent}(p)$. -/
def kernelRatio {b p : ℝ} (hb : 0 < b) (m : ℝ → ℝ) (θ : IntervalW1p 0 b p)
    (v : IntervalW1p 0 b p.conjExponent) : ℝ :=
  (∫ s in Ioo 0 b,
      max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 *
        m s ^ p.conjExponent) ^ (1 / p.conjExponent) /
    ∫ s in Ioo 0 b,
      max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p) *
        max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 ^
          (1 / p.conjExponent)

/-- Equational unfolding of `kernelRatio`. -/
theorem kernelRatio_def {b p : ℝ} (hb : 0 < b) (m : ℝ → ℝ) (θ : IntervalW1p 0 b p)
    (v : IntervalW1p 0 b p.conjExponent) :
    kernelRatio hb m θ v =
      (∫ s in Ioo 0 b,
          max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 *
            m s ^ p.conjExponent) ^ (1 / p.conjExponent) /
        ∫ s in Ioo 0 b,
          max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p) *
            max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 ^
              (1 / p.conjExponent) := by rw [kernelRatio]

/-- Infimum $K^p_{\inf}(b, \theta) = \inf_{v \in \mathcal{H}^{b, q}} K^p(b, \theta, v)$. -/
def kernelRatioInf {b p : ℝ} (hb : 0 < b) (m : ℝ → ℝ) (θ : IntervalW1p 0 b p) : ℝ :=
  ⨅ v : sobolevH (p := p.conjExponent) hb, kernelRatio hb m θ v.1

/-- Equational unfolding of `kernelRatioInf`. -/
theorem kernelRatioInf_def {b p : ℝ} (hb : 0 < b) (m : ℝ → ℝ) (θ : IntervalW1p 0 b p) :
    kernelRatioInf hb m θ = ⨅ v : sobolevH (p := p.conjExponent) hb, kernelRatio hb m θ v.1 := by
  rw [kernelRatioInf]

end Papers.arxiv_2303_09320

end
