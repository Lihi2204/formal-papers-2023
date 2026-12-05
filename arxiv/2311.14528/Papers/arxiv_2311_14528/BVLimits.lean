module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.EssentialVariation.Basic
public import Papers.arxiv_2311_14528.Defs

import PaperLib.Analysis.BoundedVariation.EssentialVariation.WholeLine
import Mathlib.Analysis.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Asymptotic BV Limits and Right-Tail Clamping (`\eqref{e:limiti}`)

This module establishes the asymptotic total-variation preliminaries needed for the rigorous proof
of Theorem 2.1 (`\S\ref{s:complete}` of `arXiv:2311.14528v1`):

* `approxContSet_mem_Icc_of_ae_bounds` and `exists_bv_limits`: existence of `u_-, u_+ ∈ [0, 1]`
  satisfying `\eqref{e:limiti}` along the approximate-continuity locus of `u₀`, as well as
  `tendsto_atBot_and_atTop_of_continuous_bv` and `exists_left_bv_limit_of_regular`.
* `tailClamp`, `totalVariationOn_tailClamp_le`, `totalVariationOn_tailClamp_sub_le`, and
  `tendsto_totalVariationOn_tailClamp_sub`: monotonicity of total variation under right-tail
  truncation `\widetilde u_{0n}` (`\S\ref{ss:app}`) and convergence of the tail difference in total
  variation norm.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Asymptotic Limits of BV Initial Data (`\eqref{e:limiti}`) -/

section BVAsymptotics

private lemma nonempty_approxContSet_inter {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {s : Set ℝ} (hs : volume s ≠ 0) : (s ∩ approxContSet f univ).Nonempty := by
  have hnull0 : volume (univ \ approxContSet f univ) = 0 :=
    hf.aemeasurable.measure_diff_approxContSet_eq_zero univ
  have hnull : volume (s \ approxContSet f univ) = 0 :=
    measure_mono_null (s := s \ approxContSet f univ) (t := univ \ approxContSet f univ)
      (fun _ hx ↦ ⟨mem_univ _, hx.2⟩) hnull0
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : s ⊆ s \ approxContSet f univ := fun x hx ↦
    ⟨hx, fun hmx ↦ hempty.subset ⟨hx, hmx⟩⟩
  exact hs (measure_mono_null hsub hnull)

private lemma neBot_approxContSet_inf_atTop {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    (𝓟 (approxContSet f univ) ⊓ atTop).NeBot := by
  refine Filter.inf_neBot_iff.mpr fun s hs t ht ↦ ?_
  rw [Filter.mem_principal] at hs
  rw [Filter.mem_atTop_sets] at ht
  obtain ⟨a, ha⟩ := ht
  have hpos : volume (Ici a) ≠ 0 := by simp [Real.volume_Ici]
  obtain ⟨x, hxa, hxS⟩ := nonempty_approxContSet_inter hf hpos
  exact ⟨x, hs hxS, ha x hxa⟩

private lemma neBot_approxContSet_inf_atBot {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    (𝓟 (approxContSet f univ) ⊓ atBot).NeBot := by
  refine Filter.inf_neBot_iff.mpr fun s hs t ht ↦ ?_
  rw [Filter.mem_principal] at hs
  rw [Filter.mem_atBot_sets] at ht
  obtain ⟨a, ha⟩ := ht
  have hpos : volume (Iic a) ≠ 0 := by simp [Real.volume_Iic]
  obtain ⟨x, hxa, hxS⟩ := nonempty_approxContSet_inter hf hpos
  exact ⟨x, hs hxS, ha x hxa⟩

private lemma hasApproxTendstoAt_mem_Icc {f : ℝ → ℝ} (hbd : ∀ᵐ x ∂volume, 0 ≤ f x ∧ f x ≤ 1)
    {x y : ℝ} (hx : HasApproxTendstoAt f x y) : 0 ≤ y ∧ y ≤ 1 := by
  by_contra hnot
  let V : Set ℝ := (Icc (0 : ℝ) 1)ᶜ
  have hV_mem : V ∈ 𝓝 y := isClosed_Icc.isOpen_compl.mem_nhds hnot
  have hlim := (hasApproxTendstoAt_iff.mp hx) V hV_mem
  have hratio : ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume ({z : ℝ | f z ∉ V} ∩ Metric.closedBall x r) /
        volume (Metric.closedBall x r) = 1 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := hr
    have hvol_pos : volume (Metric.closedBall x r) ≠ 0 := by
      rw [Real.volume_closedBall]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hvol_top : volume (Metric.closedBall x r) ≠ ⊤ := by
      rw [Real.volume_closedBall]
      exact ENNReal.ofReal_ne_top
    have hdiff0 : volume (Metric.closedBall x r \ {z : ℝ | f z ∉ V}) = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hbd)
      simpa [V] using hz.2
    have heq_vol : volume ({z : ℝ | f z ∉ V} ∩ Metric.closedBall x r) =
        volume (Metric.closedBall x r) := by
      refine le_antisymm (measure_mono inter_subset_right) ?_
      have hcov : Metric.closedBall x r ⊆ ({z : ℝ | f z ∉ V} ∩ Metric.closedBall x r) ∪
          (Metric.closedBall x r \ {z : ℝ | f z ∉ V}) := fun z hz ↦ by
        by_cases h : f z ∉ V <;> simp [h, hz]
      calc volume (Metric.closedBall x r)
          ≤ volume ({z : ℝ | f z ∉ V} ∩ Metric.closedBall x r) +
              volume (Metric.closedBall x r \ {z : ℝ | f z ∉ V}) :=
            (measure_mono hcov).trans (measure_union_le _ _)
        _ = volume ({z : ℝ | f z ∉ V} ∩ Metric.closedBall x r) := by rw [hdiff0, add_zero]
    rw [heq_vol, ENNReal.div_self hvol_pos hvol_top]
  have hone : Tendsto (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) :=
    hlim.congr' (hratio.mono fun _ h ↦ h)
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hone)

/-- Every point of the approximate-continuity locus of a `[0, 1]`-valued a.e. function takes
values in `[0, 1]`. -/
theorem approxContSet_mem_Icc_of_ae_bounds {u₀ : ℝ → ℝ}
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1)
    {x : ℝ} (hx : x ∈ approxContSet u₀ univ) : 0 ≤ u₀ x ∧ u₀ x ≤ 1 :=
  hasApproxTendstoAt_mem_Icc hu₀_bd (isApproxContinuousAt_iff.mp (mem_approxContSet.mp hx).2)

private lemma mem_Icc_of_tendsto_approxContSet {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {F : Filter ℝ} [F.NeBot] (hF : F ≤ 𝓟 (approxContSet u₀ univ)) {u : ℝ}
    (hlim : Tendsto u₀ F (𝓝 u)) : 0 ≤ u ∧ u ≤ 1 := by
  refine isClosed_Icc.mem_of_tendsto hlim ?_
  have hmem : ∀ᶠ x in F, x ∈ approxContSet u₀ univ := hF (Filter.mem_principal_self _)
  exact hmem.mono fun _ hx ↦ approxContSet_mem_Icc_of_ae_bounds hu₀.ae_bounds hx

/-- Existence of asymptotic limits `u_-, u_+ ∈ [0, 1]` (`\eqref{e:limiti}`) along the
approximate-continuity locus of an admissible BV datum `u₀`. -/
theorem exists_bv_limits {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀) :
    ∃ uMinus uPlus : ℝ, (0 ≤ uMinus ∧ uMinus ≤ 1) ∧ (0 ≤ uPlus ∧ uPlus ≤ 1) ∧
      Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atBot) (𝓝 uMinus) ∧
      Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus) := by
  have hloc : LocallyIntegrable u₀ volume := hu₀.memLp_top.locallyIntegrable le_top
  have hbv : BoundedVariationOn u₀ (approxContSet u₀ univ) := by
    rw [BoundedVariationOn, ← TauCeti.totalVariationOn_top_eq_eVariationOn_approxContSet hloc]
    exact hu₀.totalVariation_lt_top.ne
  obtain ⟨uMinus, huMinus⟩ := hbv.exists_tendsto_atBot
  obtain ⟨uPlus, huPlus⟩ := hbv.exists_tendsto_atTop
  have hbot_ne : (𝓟 (approxContSet u₀ univ) ⊓ atBot).NeBot :=
    neBot_approxContSet_inf_atBot hu₀.aestronglyMeasurable
  have htop_ne : (𝓟 (approxContSet u₀ univ) ⊓ atTop).NeBot :=
    neBot_approxContSet_inf_atTop hu₀.aestronglyMeasurable
  exact ⟨uMinus, uPlus,
    @mem_Icc_of_tendsto_approxContSet u₀ hu₀ _ hbot_ne inf_le_left _ huMinus,
    @mem_Icc_of_tendsto_approxContSet u₀ hu₀ _ htop_ne inf_le_left _ huPlus,
    huMinus, huPlus⟩

/-- For a continuous admissible BV datum `u₀`, the limits `\eqref{e:limiti}` hold unconditionally
as `x → -∞` and `x → +∞`. -/
theorem tendsto_atBot_and_atTop_of_continuous_bv {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    (hcont : Continuous u₀) :
    ∃ uMinus uPlus : ℝ, (0 ≤ uMinus ∧ uMinus ≤ 1) ∧ (0 ≤ uPlus ∧ uPlus ≤ 1) ∧
      Tendsto u₀ atBot (𝓝 uMinus) ∧ Tendsto u₀ atTop (𝓝 uPlus) := by
  obtain ⟨uMinus, uPlus, hm, hp, hbot, htop⟩ := exists_bv_limits hu₀
  have hS : approxContSet u₀ univ = univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦
      mem_approxContSet.mpr ⟨trivial, isApproxContinuousAt_of_continuousAt hcont.continuousAt⟩
  rw [hS, principal_univ, top_inf_eq] at hbot htop
  exact ⟨uMinus, uPlus, hm, hp, hbot, htop⟩

/-- For an admissible datum satisfying the regular-datum assumption `\eqref{e:hpdato}`,
`0 ≤ uPlus ≤ 1` and `u₀ x → uMinus ∈ [0, 1]` as `x → -∞`. -/
theorem exists_left_bv_limit_of_regular {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus R : ℝ} (hreg : IsRegularDatum u₀ uPlus R) :
    ∃ uMinus : ℝ, (0 ≤ uMinus ∧ uMinus ≤ 1) ∧ (0 ≤ uPlus ∧ uPlus ≤ 1) ∧
      Tendsto u₀ atBot (𝓝 uMinus) ∧ Tendsto u₀ atTop (𝓝 uPlus) := by
  obtain ⟨_, hLip⟩ := hreg.exists_lipschitzWith
  obtain ⟨uMinus, _, hm, _, hbot, _⟩ :=
    tendsto_atBot_and_atTop_of_continuous_bv hu₀ hLip.continuous
  have hev : ∀ᶠ x : ℝ in atTop, u₀ x = uPlus :=
    eventually_atTop.mpr ⟨R, fun _ hx ↦ hreg.eq_const_of_le hx⟩
  have htop_u : Tendsto u₀ atTop (𝓝 uPlus) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hp : 0 ≤ uPlus ∧ uPlus ≤ 1 := by
    have hev_mem : ∀ᶠ x : ℝ in atTop, u₀ x ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [eventually_ge_atTop R] with x hx
      rw [hreg.eq_const_of_le hx]
      have hne : (Ici R ∩ {y : ℝ | 0 ≤ u₀ y ∧ u₀ y ≤ 1}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : Ici R ⊆ {y : ℝ | ¬ (0 ≤ u₀ y ∧ u₀ y ≤ 1)} := fun y hy hbd ↦
          hemp.subset ⟨hy, hbd⟩
        have hzero : volume (Ici R) = 0 := measure_mono_null hsub (ae_iff.mp hu₀.ae_bounds)
        simp [Real.volume_Ici] at hzero
      obtain ⟨y, hyR, hybd⟩ := hne
      simp only [mem_ofPred_eq, hreg.eq_const_of_le hyR] at hybd
      exact hybd
    exact isClosed_Icc.mem_of_tendsto htop_u hev_mem
  exact ⟨uMinus, hm, hp, hbot, htop_u⟩

end BVAsymptotics

/-! ### Right-Tail Clamping (`\widetilde u_{0n}` in `\S\ref{ss:app}`) -/

section TailClamp

/-- Right-tail clamping `\widetilde u_{0R}(x) := u₀(x) 1_{x < R} + u_+ 1_{x ≥ R}` from
`\S\ref{ss:app}` (line 688 of `JEDP20.tex`). -/
def tailClamp (u₀ : ℝ → ℝ) (uPlus R x : ℝ) : ℝ :=
  if x < R then u₀ x else uPlus

/-- Definitional unfolding of `tailClamp`. -/
theorem tailClamp_def (u₀ : ℝ → ℝ) (uPlus R : ℝ) :
    tailClamp u₀ uPlus R = fun x ↦ if x < R then u₀ x else uPlus := by rfl

/-- Evaluation formula for `tailClamp`. -/
@[simp]
theorem tailClamp_apply (u₀ : ℝ → ℝ) (uPlus R x : ℝ) :
    tailClamp u₀ uPlus R x = if x < R then u₀ x else uPlus := by rfl

/-- Measurability of `tailClamp u₀ uPlus R`. -/
theorem tailClamp_aestronglyMeasurable {u₀ : ℝ → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (uPlus R : ℝ) :
    AEStronglyMeasurable (tailClamp u₀ uPlus R) volume := by
  have hp : AEStronglyMeasurable ((Iio R).piecewise u₀ (fun _ ↦ uPlus)) volume :=
    MeasureTheory.AEStronglyMeasurable.piecewise measurableSet_Iio.nullMeasurableSet
      hu₀_meas.restrict aestronglyMeasurable_const
  exact hp.congr (Eventually.of_forall fun x ↦ by
    simp only [Set.piecewise, mem_Iio, tailClamp])

/-- Maximum principle `0 ≤ tailClamp u₀ uPlus R ≤ 1` a.e. whenever `u₀` and `uPlus` take values
in `[0, 1]`. -/
theorem tailClamp_ae_bounds {u₀ : ℝ → ℝ}
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1)
    {uPlus : ℝ} (huPlus : 0 ≤ uPlus ∧ uPlus ≤ 1) (R : ℝ) :
    ∀ᵐ x ∂volume, 0 ≤ tailClamp u₀ uPlus R x ∧ tailClamp u₀ uPlus R x ≤ 1 := by
  filter_upwards [hu₀_bd] with x hx
  dsimp [tailClamp]
  split_ifs <;> assumption

private lemma eVariationOn_sum_le_of_strictMonoOn {f : ℝ → ℝ} {s : Set ℝ}
    {n : ℕ} {u : ℕ → ℝ} (hu_mono : StrictMonoOn u (Iic n)) (hu_mem : ∀ i ∈ Iic n, u i ∈ s) :
    ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤ eVariationOn f s := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn f s]
  exact le_iSup (fun p : (m : ℕ) × { u : ℕ → ℝ // StrictMonoOn u (Iic m) ∧ ∀ i ∈ Iic m, u i ∈ s } ↦
    ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i)))
    ⟨n, ⟨u, hu_mono, hu_mem⟩⟩

private lemma hasApproxTendstoAt_tailClamp_lt {u₀ : ℝ → ℝ} {uPlus R x : ℝ} (hx : x < R) :
    IsApproxContinuousAt (tailClamp u₀ uPlus R) x ↔ IsApproxContinuousAt u₀ x := by
  have heq : tailClamp u₀ uPlus R =ᵐ[volume.restrict (Metric.ball x (R - x))] u₀ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
    refine Eventually.of_forall fun z hz ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have hzR : z < R := by linarith [(abs_lt.mp hz).2]
    simp [tailClamp_apply, hzR]
  have hfx : tailClamp u₀ uPlus R x = u₀ x := by rw [tailClamp_apply, ite_eq_left hx]
  rw [isApproxContinuousAt_iff, isApproxContinuousAt_iff, hfx]
  exact ⟨fun h ↦ h.congr_ae_ball (sub_pos.mpr hx) heq,
    fun h ↦ h.congr_ae_ball (sub_pos.mpr hx) heq.symm⟩

private lemma hasApproxTendstoAt_tailClamp_sub_gt {u₀ : ℝ → ℝ} {uPlus R x : ℝ} (hx : R < x) :
    IsApproxContinuousAt (fun z ↦ tailClamp u₀ uPlus R z - u₀ z) x ↔
      IsApproxContinuousAt u₀ x := by
  let g : ℝ → ℝ := fun z ↦ tailClamp u₀ uPlus R z - u₀ z
  let h : ℝ → ℝ := fun z ↦ uPlus - u₀ z
  have heq : g =ᵐ[volume.restrict (Metric.ball x (x - R))] h := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
    refine Eventually.of_forall fun z hz ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have hzR : R ≤ z := by linarith [(abs_lt.mp hz).1]
    simp [g, h, tailClamp_apply, not_lt.mpr hzR]
  have hxnot : ¬ x < R := not_lt.mpr hx.le
  change IsApproxContinuousAt g x ↔ IsApproxContinuousAt u₀ x
  have hgh : g x = h x := by simp [g, h, tailClamp_apply, hxnot]
  rw [isApproxContinuousAt_iff, isApproxContinuousAt_iff, hgh]
  have hsub_cont : ContinuousAt (fun t : ℝ ↦ uPlus - t) (h x) :=
    continuousAt_const.sub continuousAt_id
  constructor
  · intro hg
    have hh : HasApproxTendstoAt h x (h x) := hg.congr_ae_ball (sub_pos.mpr hx) heq
    have hcomp := hsub_cont.comp_hasApproxTendstoAt hh
    simpa [Function.comp_def, h] using hcomp
  · intro hu0
    have hcomp : HasApproxTendstoAt h x (h x) :=
      ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ uPlus) (u₀ x)).sub
        continuousAt_id).comp_hasApproxTendstoAt hu0
    exact hcomp.congr_ae_ball (sub_pos.mpr hx) heq.symm

private lemma eq_zero_of_ae_zero_Iio_mem_approxContSet {g : ℝ → ℝ} {R : ℝ}
    (hg0 : ∀ z < R, g z = 0) (hmem : R ∈ approxContSet g univ) : g R = 0 := by
  by_contra hne
  let V : Set ℝ := ({0} : Set ℝ)ᶜ
  have hV : V ∈ 𝓝 (g R) := isClosed_singleton.isOpen_compl.mem_nhds hne
  have hlim := (hasApproxTendstoAt_iff.mp (isApproxContinuousAt_iff.mp
    (mem_approxContSet.mp hmem).2)) V hV
  have hratio : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (1 / 2 : ℝ≥0∞) ≤
        volume ({z : ℝ | g z ∉ V} ∩ Metric.closedBall R r) / volume (Metric.closedBall R r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := hr
    have hsub : Ioo (R - r) R ⊆ {z : ℝ | g z ∉ V} ∩ Metric.closedBall R r := fun z hz ↦ by
      refine ⟨?_, ?_⟩
      · simp [V, hg0 z hz.2]
      · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hvol_le : ENNReal.ofReal r ≤ volume ({z : ℝ | g z ∉ V} ∩ Metric.closedBall R r) := by
      have hvol_ioo : ENNReal.ofReal r = volume (Ioo (R - r) R) := by
        rw [Real.volume_Ioo]; congr 1; ring
      rw [hvol_ioo]
      exact measure_mono hsub
    have hvol_ball : volume (Metric.closedBall R r) = ENNReal.ofReal (2 * r) := by
      rw [Real.volume_closedBall]
    rw [hvol_ball]
    have hdiv : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal r / ENNReal.ofReal (2 * r) := by
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      have h12 : r / (2 * r) = 1 / 2 := by field_simp
      rw [h12, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hdiv]
    exact ENNReal.div_le_div_right hvol_le _
  have hle : (1 / 2 : ℝ≥0∞) ≤ 0 := ge_of_tendsto hlim hratio
  norm_num at hle

private lemma exists_nat_find_le {n : ℕ} (P : ℕ → Prop) (hex : ∃ i ≤ n, P i) :
    ∃ i₀ ≤ n, P i₀ ∧ ∀ i < i₀, ¬ P i := by
  classical
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun _ hi hP ↦
    Nat.find_min hex hi ⟨hi.le.trans (Nat.find_spec hex).1, hP⟩⟩

private lemma exists_approxContSet_ge_ball {u₀ : ℝ → ℝ}
    (hu₀ : IsAdmissibleDatum u₀) {uPlus : ℝ}
    (huPlus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus))
    (x₀ : ℝ) {δ : ℝ≥0} (hδ : (0 : ℝ≥0) < δ) :
    ∃ y ∈ approxContSet u₀ univ, x₀ < y ∧ edist uPlus (u₀ y) ≤ (δ : ℝ≥0∞) := by
  have hmem_lim := huPlus_lim (Metric.ball_mem_nhds uPlus (NNReal.coe_pos.mpr hδ))
  rw [inf_comm, Filter.mem_map, Filter.mem_inf_principal, Filter.mem_atTop_sets] at hmem_lim
  obtain ⟨M, hM⟩ := hmem_lim
  have hpos : volume (Ici (max M (x₀ + 1))) ≠ 0 := by simp [Real.volume_Ici]
  obtain ⟨y, hy_max, hyS⟩ := nonempty_approxContSet_inter hu₀.aestronglyMeasurable hpos
  have hyM : M ≤ y := (le_max_left _ _).trans (mem_Ici.mp hy_max)
  have hy_gt : x₀ < y := by linarith [le_max_right M (x₀ + 1), mem_Ici.mp hy_max]
  refine ⟨y, hyS, hy_gt, ?_⟩
  have hdist : dist (u₀ y) uPlus < δ := hM y hyM hyS
  rw [edist_comm, edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hdist.le

/-- Monotonicity of whole-line total variation under right-tail clamping `\widetilde u_{0R}`:
`TotVar(tailClamp u₀ uPlus R) ≤ TotVar(u₀)`. -/
theorem totalVariationOn_tailClamp_le {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus : ℝ} (huPlus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus))
    (R : ℝ) :
    TauCeti.totalVariationOn volume ⊤ (tailClamp u₀ uPlus R) ≤
      TauCeti.totalVariationOn volume ⊤ u₀ := by
  classical
  let v := tailClamp u₀ uPlus R
  have hv_meas := tailClamp_aestronglyMeasurable hu₀.aestronglyMeasurable uPlus R
  have htop_ne : (𝓟 (approxContSet u₀ univ) ⊓ atTop).NeBot :=
    neBot_approxContSet_inf_atTop hu₀.aestronglyMeasurable
  have huPlus_mem : 0 ≤ uPlus ∧ uPlus ≤ 1 :=
    @mem_Icc_of_tendsto_approxContSet u₀ hu₀ _ htop_ne inf_le_left _ huPlus_lim
  have hv_bd := tailClamp_ae_bounds hu₀.ae_bounds huPlus_mem R
  have hv_loc : LocallyIntegrable v volume :=
    (memLp_top_of_bound hv_meas 1 (hv_bd.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)).locallyIntegrable le_top
  have hu_loc : LocallyIntegrable u₀ volume := hu₀.memLp_top.locallyIntegrable le_top
  rw [TauCeti.totalVariationOn_top_eq_eVariationOn_approxContSet hv_loc,
    TauCeti.totalVariationOn_top_eq_eVariationOn_approxContSet hu_loc,
    eVariationOn.eVariationOn_eq_strictMonoOn v (approxContSet v univ)]
  refine iSup_le fun ⟨n, ⟨p, hp_mono, hp_mem⟩⟩ ↦ ?_
  by_cases hAll : ∀ i ∈ Iic n, p i < R
  · have hp_S : ∀ i ∈ Iic n, p i ∈ approxContSet u₀ univ := fun i hi ↦
      mem_approxContSet.mpr ⟨mem_univ _, (hasApproxTendstoAt_tailClamp_lt (hAll i hi)).mp
        (mem_approxContSet.mp (hp_mem i hi)).2⟩
    have hsum_eq : ∑ i ∈ Finset.range n, edist (v (p (i + 1))) (v (p i)) =
        ∑ i ∈ Finset.range n, edist (u₀ (p (i + 1))) (u₀ (p i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i ∈ Iic n := (Finset.mem_range.mp hi).le
      have hi2 : i + 1 ∈ Iic n := Finset.mem_range.mp hi
      simp [v, tailClamp_apply, hAll i hi1, hAll (i + 1) hi2]
    rw [hsum_eq]
    exact eVariationOn_sum_le_of_strictMonoOn hp_mono hp_S
  · push Not at hAll
    obtain ⟨i₀, hi₀_le, hi₀_ge, hnot_prev⟩ :=
      exists_nat_find_le (fun i ↦ R ≤ p i) hAll
    have hlt_prev : ∀ i < i₀, p i < R := fun i hi ↦ not_le.mp (hnot_prev i hi)
    have hge_after : ∀ i, i₀ ≤ i → i ≤ n → R ≤ p i := fun i hii hin ↦ by
      rcases eq_or_lt_of_le hii with rfl | hlt
      · exact hi₀_ge
      · exact hi₀_ge.trans (hp_mono (by simp [hi₀_le]) (by simp [hin]) hlt).le
    rcases Nat.eq_zero_or_pos i₀ with rfl | hi_pos
    · have hall_ge : ∀ i ≤ n, v (p i) = uPlus := fun i hin ↦ by
        simp [v, tailClamp_apply, not_lt.mpr (hge_after i (Nat.zero_le _) hin)]
      have hzero : ∑ i ∈ Finset.range n, edist (v (p (i + 1))) (v (p i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt := Finset.mem_range.mp hi
        rw [hall_ge (i + 1) hi_lt, hall_ge i hi_lt.le, edist_self]
      rw [hzero]; simp
    · let j : ℕ := i₀ - 1
      have hj_lt : j < i₀ := by omega
      have hj_lt_n : j < n := hj_lt.trans_le hi₀_le
      have hsum_split : ∑ i ∈ Finset.range n, edist (v (p (i + 1))) (v (p i)) =
          (∑ i ∈ Finset.range j, edist (u₀ (p (i + 1))) (u₀ (p i))) +
            edist uPlus (u₀ (p j)) := by
        rw [show n = (j + 1) + (n - (j + 1)) by omega, Finset.sum_range_add,
          Finset.sum_range_succ]
        have htail0 : ∑ k ∈ Finset.range (n - (j + 1)),
            edist (v (p (j + 1 + k + 1))) (v (p (j + 1 + k))) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk_lt := Finset.mem_range.mp hk
          have h1 : R ≤ p (j + 1 + k + 1) := hge_after _ (by omega) (by omega)
          have h2 : R ≤ p (j + 1 + k) := hge_after _ (by omega) (by omega)
          simp [v, tailClamp_apply, not_lt.mpr h1, not_lt.mpr h2]
        rw [htail0, add_zero]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt := Finset.mem_range.mp hi
          simp [v, tailClamp_apply, hlt_prev i (by omega), hlt_prev (i + 1) (by omega)]
        · have hj1 : ¬ p (j + 1) < R :=
            not_lt.mpr (by rw [show j + 1 = i₀ by omega]; exact hi₀_ge)
          simp [v, tailClamp_apply, hlt_prev j hj_lt, hj1]
      rw [hsum_split]
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      obtain ⟨y, hyS, hypj, hy_dist⟩ :=
        exists_approxContSet_ge_ball hu₀ huPlus_lim (p j) hδ
      let q : ℕ → ℝ := fun k ↦ if k ≤ j then p k else y
      have hq_mono : StrictMonoOn q (Iic (j + 1)) := by
        intro a ha b hb hab
        rw [mem_Iic] at ha hb
        dsimp [q]
        split_ifs with ha_le hb_le hb_le
        · exact hp_mono (by simp; omega) (by simp; omega) hab
        · have hpa : p a ≤ p j := hp_mono.monotoneOn (by simp; omega) (by simp; omega) ha_le
          exact hpa.trans_lt hypj
        · omega
        · omega
      have hq_mem : ∀ k ∈ Iic (j + 1), q k ∈ approxContSet u₀ univ := fun k hk ↦ by
        rw [mem_Iic] at hk
        dsimp [q]; split_ifs with hk_le
        · have hklt : p k < R := hlt_prev k (hk_le.trans_lt hj_lt)
          exact mem_approxContSet.mpr ⟨mem_univ _,
            (hasApproxTendstoAt_tailClamp_lt hklt).mp
              (mem_approxContSet.mp (hp_mem k (by simp; omega))).2⟩
        · exact hyS
      have htri : edist uPlus (u₀ (p j)) ≤ edist (u₀ y) (u₀ (p j)) + (δ : ℝ≥0∞) := by
        calc edist uPlus (u₀ (p j)) ≤ edist uPlus (u₀ y) + edist (u₀ y) (u₀ (p j)) :=
              edist_triangle _ _ _
          _ ≤ (δ : ℝ≥0∞) + edist (u₀ y) (u₀ (p j)) := add_le_add hy_dist le_rfl
          _ = edist (u₀ y) (u₀ (p j)) + (δ : ℝ≥0∞) := add_comm _ _
      have hq_eq : (∑ i ∈ Finset.range j, edist (u₀ (p (i + 1))) (u₀ (p i))) +
            edist (u₀ y) (u₀ (p j)) =
          ∑ i ∈ Finset.range (j + 1), edist (u₀ (q (i + 1))) (u₀ (q i)) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt := Finset.mem_range.mp hi
          have hq1 : q i = p i := by dsimp [q]; rw [ite_eq_left (by omega)]
          have hq2 : q (i + 1) = p (i + 1) := by dsimp [q]; rw [ite_eq_left (by omega)]
          rw [hq1, hq2]
        · have hqj : q j = p j := by dsimp [q]; rw [ite_eq_left le_rfl]
          have hqj1 : q (j + 1) = y := by dsimp [q]; rw [ite_eq_right (by omega)]
          rw [hqj, hqj1]
      calc (∑ i ∈ Finset.range j, edist (u₀ (p (i + 1))) (u₀ (p i))) + edist uPlus (u₀ (p j))
          ≤ (∑ i ∈ Finset.range j, edist (u₀ (p (i + 1))) (u₀ (p i))) +
              (edist (u₀ y) (u₀ (p j)) + (δ : ℝ≥0∞)) := add_le_add le_rfl htri
        _ = (∑ i ∈ Finset.range (j + 1), edist (u₀ (q (i + 1))) (u₀ (q i))) + (δ : ℝ≥0∞) := by
            rw [← add_assoc, hq_eq]
        _ ≤ eVariationOn u₀ (approxContSet u₀ univ) + (δ : ℝ≥0∞) :=
            add_le_add (eVariationOn_sum_le_of_strictMonoOn hq_mono hq_mem) le_rfl

/-- Total-variation bound on the right-tail error `tailClamp u₀ uPlus R - u₀` in terms of the tail
variation of `u₀` on `approxContSet u₀ univ ∩ Ici R`. -/
theorem totalVariationOn_tailClamp_sub_le {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus : ℝ} (huPlus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus))
    (R : ℝ) :
    TauCeti.totalVariationOn volume ⊤ (fun x ↦ tailClamp u₀ uPlus R x - u₀ x) ≤
      2 * eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) := by
  classical
  let g : ℝ → ℝ := fun x ↦ tailClamp u₀ uPlus R x - u₀ x
  have htop_ne : (𝓟 (approxContSet u₀ univ) ⊓ atTop).NeBot :=
    neBot_approxContSet_inf_atTop hu₀.aestronglyMeasurable
  have huPlus_mem : 0 ≤ uPlus ∧ uPlus ≤ 1 :=
    @mem_Icc_of_tendsto_approxContSet u₀ hu₀ _ htop_ne inf_le_left _ huPlus_lim
  have hg_loc : LocallyIntegrable g volume :=
    ((memLp_top_of_bound (tailClamp_aestronglyMeasurable hu₀.aestronglyMeasurable uPlus R) 1
      ((tailClamp_ae_bounds hu₀.ae_bounds huPlus_mem R).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)).sub
      hu₀.memLp_top).locallyIntegrable le_top
  rw [TauCeti.totalVariationOn_top_eq_eVariationOn_approxContSet hg_loc,
    eVariationOn.eVariationOn_eq_strictMonoOn g (approxContSet g univ)]
  refine iSup_le fun ⟨n, ⟨p, hp_mono, hp_mem⟩⟩ ↦ ?_
  have hp_zero : ∀ i ∈ Iic n, p i ≤ R → g (p i) = 0 := fun i hi hle ↦ by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · simp [g, tailClamp_apply, hlt]
    · exact eq_zero_of_ae_zero_Iio_mem_approxContSet
        (fun z hz ↦ by simp [g, tailClamp_apply, hz]) (hp_mem i hi)
  by_cases hAll : ∀ i ∈ Iic n, p i ≤ R
  · have hzero : ∑ i ∈ Finset.range n, edist (g (p (i + 1))) (g (p i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt := Finset.mem_range.mp hi
      rw [hp_zero (i + 1) hi_lt (hAll (i + 1) hi_lt),
        hp_zero i hi_lt.le (hAll i hi_lt.le), edist_self]
    rw [hzero]; simp
  · push Not at hAll
    obtain ⟨i₀, hi₀_le, hi₀_gt, hnot_prev⟩ :=
      exists_nat_find_le (fun i ↦ R < p i) hAll
    have hle_prev : ∀ i < i₀, p i ≤ R := fun i hi ↦ not_lt.mp (hnot_prev i hi)
    have hgt_after : ∀ i, i₀ ≤ i → i ≤ n → R < p i := fun i hii hin ↦ by
      rcases eq_or_lt_of_le hii with rfl | hlt
      · exact hi₀_gt
      · exact hi₀_gt.trans (hp_mono (by simp [hi₀_le]) (by simp [hin]) hlt)
    have hmem_tail : ∀ i, i₀ ≤ i → i ≤ n → p i ∈ approxContSet u₀ univ ∩ Ici R := by
      intro i hii hin
      have hgt := hgt_after i hii hin
      have hp_ac := (mem_approxContSet.mp (hp_mem i (mem_Iic.mpr hin))).2
      exact ⟨mem_approxContSet.mpr ⟨mem_univ _,
        (hasApproxTendstoAt_tailClamp_sub_gt hgt).mp hp_ac⟩, hgt.le⟩
    have hg_tail : ∀ i, i₀ ≤ i → i ≤ n → g (p i) = uPlus - u₀ (p i) := fun i hii hin ↦ by
      have hgt := hgt_after i hii hin
      simp [g, tailClamp_apply, not_lt.mpr hgt.le]
    let tailSum : ℝ≥0∞ :=
      ∑ k ∈ Finset.range (n - i₀), edist (u₀ (p (i₀ + k + 1))) (u₀ (p (i₀ + k)))
    have htail_le : tailSum ≤ eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) := by
      let q : ℕ → ℝ := fun k ↦ if k ≤ n - i₀ then p (i₀ + k) else p n
      have hq_mono : StrictMonoOn q (Iic (n - i₀)) := by
        intro a ha b hb hab
        rw [mem_Iic] at ha hb
        have hqa : q a = p (i₀ + a) := by dsimp [q]; rw [ite_eq_left ha]
        have hqb : q b = p (i₀ + b) := by dsimp [q]; rw [ite_eq_left hb]
        rw [hqa, hqb]
        exact hp_mono (by simp; omega) (by simp; omega) (by omega)
      have hq_mem : ∀ k ∈ Iic (n - i₀), q k ∈ approxContSet u₀ univ ∩ Ici R := fun k hk ↦ by
        rw [mem_Iic] at hk
        have hqk : q k = p (i₀ + k) := by dsimp [q]; rw [ite_eq_left hk]
        rw [hqk]
        exact hmem_tail (i₀ + k) (by omega) (by omega)
      have hsum_eq : tailSum =
          ∑ k ∈ Finset.range (n - i₀), edist (u₀ (q (k + 1))) (u₀ (q k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt := Finset.mem_range.mp hk
        have hqk : q k = p (i₀ + k) := by dsimp [q]; rw [ite_eq_left hk_lt.le]
        have hqk1 : q (k + 1) = p (i₀ + k + 1) := by
          dsimp [q]; rw [ite_eq_left (by omega : k + 1 ≤ n - i₀), add_assoc]
        rw [hqk, hqk1]
      rw [hsum_eq]
      exact eVariationOn_sum_le_of_strictMonoOn hq_mono hq_mem
    have hfront : ∀ i < i₀, edist (g (p (i + 1))) (g (p i)) ≤
        if i + 1 = i₀ then edist uPlus (u₀ (p i₀)) else 0 := fun i hi ↦ by
      have hi_mem : i ∈ Iic n := mem_Iic.mpr (hi.le.trans hi₀_le)
      by_cases heq : i + 1 = i₀
      · have hpi0 : g (p i) = 0 := hp_zero i hi_mem (hle_prev i hi)
        have hg_i1 : g (p (i + 1)) = uPlus - u₀ (p i₀) := by
          rw [heq]; exact hg_tail i₀ le_rfl hi₀_le
        rw [ite_eq_left heq, hpi0, hg_i1,
          eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, sub_zero, eNorm_sub_rev]
      · have hi1_lt : i + 1 < i₀ := by omega
        have hi1_mem : i + 1 ∈ Iic n := mem_Iic.mpr (hi1_lt.le.trans hi₀_le)
        rw [ite_eq_right heq, hp_zero i hi_mem (hle_prev i hi),
          hp_zero (i + 1) hi1_mem (hle_prev (i + 1) hi1_lt), edist_self]
    have hsplit_all : ∑ i ∈ Finset.range n, edist (g (p (i + 1))) (g (p i)) ≤
        edist uPlus (u₀ (p i₀)) + tailSum := by
      rw [show n = i₀ + (n - i₀) by omega, Finset.sum_range_add]
      refine add_le_add ?_ ?_
      · cases hi₀_eq : i₀ with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_succ]
          have hz : ∑ i ∈ Finset.range m, edist (g (p (i + 1))) (g (p i)) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hi_lt := Finset.mem_range.mp hi
            have h1 := hfront i (by omega)
            rw [ite_eq_right (by omega : i + 1 ≠ i₀)] at h1
            exact le_antisymm h1 zero_le
          rw [hz, zero_add]
          have hlast := hfront m (by omega)
          rwa [ite_eq_left (by omega : m + 1 = i₀), hi₀_eq] at hlast
      · refine le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
        have hk_lt := Finset.mem_range.mp hk
        rw [hg_tail (i₀ + k + 1) (by omega) (by omega), hg_tail (i₀ + k) (by omega) (by omega),
          eDist_eq_eNorm_sub, eDist_eq_eNorm_sub,
          show (uPlus - u₀ (p (i₀ + k + 1))) - (uPlus - u₀ (p (i₀ + k))) =
            -(u₀ (p (i₀ + k + 1)) - u₀ (p (i₀ + k))) by ring, eNorm_neg]
    have hjump_le : edist uPlus (u₀ (p i₀)) ≤ eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) := by
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      obtain ⟨y, hyS, hyp, hy_dist⟩ :=
        exists_approxContSet_ge_ball hu₀ huPlus_lim (p i₀) hδ
      have hyR : R ≤ y := hi₀_gt.le.trans hyp.le
      let q2 : ℕ → ℝ := fun k ↦ if k = 0 then p i₀ else y
      have hq2_mono : StrictMonoOn q2 (Iic 1) := by
        intro a ha b hb hab
        rw [mem_Iic] at ha hb
        obtain rfl : a = 0 := by omega
        obtain rfl : b = 1 := by omega
        simpa [q2] using hyp
      have hq2_mem : ∀ k ∈ Iic 1, q2 k ∈ approxContSet u₀ univ ∩ Ici R := fun k _ ↦ by
        dsimp [q2]; split_ifs
        · exact hmem_tail i₀ le_rfl hi₀_le
        · exact ⟨hyS, hyR⟩
      have hpair : edist (u₀ y) (u₀ (p i₀)) ≤ eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) := by
        have hsum1 := eVariationOn_sum_le_of_strictMonoOn (f := u₀) hq2_mono hq2_mem
        simpa [q2] using hsum1
      calc edist uPlus (u₀ (p i₀)) ≤ edist uPlus (u₀ y) + edist (u₀ y) (u₀ (p i₀)) :=
            edist_triangle _ _ _
        _ ≤ (δ : ℝ≥0∞) + eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) :=
            add_le_add hy_dist hpair
        _ = eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) + (δ : ℝ≥0∞) := add_comm _ _
    calc ∑ i ∈ Finset.range n, edist (g (p (i + 1))) (g (p i))
        ≤ edist uPlus (u₀ (p i₀)) + tailSum := hsplit_all
      _ ≤ eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) +
            eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) := add_le_add hjump_le htail_le
      _ = 2 * eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) := (two_mul _).symm

/-- Convergence to `0` of the total variation of `tailClamp u₀ uPlus R - u₀` as `R → ∞`. -/
theorem tendsto_totalVariationOn_tailClamp_sub {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus : ℝ} (huPlus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus)) :
    Tendsto (fun R : ℝ ↦
      TauCeti.totalVariationOn volume ⊤ (fun x ↦ tailClamp u₀ uPlus R x - u₀ x)) atTop (𝓝 0) := by
  have hloc : LocallyIntegrable u₀ volume := hu₀.memLp_top.locallyIntegrable le_top
  have hbv : BoundedVariationOn u₀ (approxContSet u₀ univ) := by
    rw [BoundedVariationOn, ← TauCeti.totalVariationOn_top_eq_eVariationOn_approxContSet hloc]
    exact hu₀.totalVariation_lt_top.ne
  have hlim_S := hbv.tendsto_eVariationOn_Ici_zero
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  have hmem := (ENNReal.tendsto_nhds_zero.mp hlim_S) (ε / 2) hε2
  rw [inf_comm, Filter.eventually_inf_principal, Filter.eventually_atTop] at hmem
  obtain ⟨M, hM⟩ := hmem
  have hpos : volume (Ici M) ≠ 0 := by simp [Real.volume_Ici]
  obtain ⟨r, hrM, hrS⟩ := nonempty_approxContSet_inter hu₀.aestronglyMeasurable hpos
  refine ⟨r, fun R hR ↦ ?_⟩
  have hsub : approxContSet u₀ univ ∩ Ici R ⊆ approxContSet u₀ univ ∩ Ici r :=
    inter_subset_inter_right _ (Ici_subset_Ici.mpr hR)
  have hle : eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) ≤ ε / 2 :=
    (eVariationOn.mono _ hsub).trans (hM r hrM hrS)
  calc TauCeti.totalVariationOn volume ⊤ (fun x ↦ tailClamp u₀ uPlus R x - u₀ x)
      ≤ 2 * eVariationOn u₀ (approxContSet u₀ univ ∩ Ici R) :=
        totalVariationOn_tailClamp_sub_le hu₀ huPlus_lim R
    _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left hle zero_le
    _ ≤ ε := ENNReal.mul_div_le

end TailClamp

end Papers.arxiv_2311_14528
