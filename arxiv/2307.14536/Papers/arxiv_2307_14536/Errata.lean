module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.Defs
public import Papers.arxiv_2307_14536.TrafficMass
import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
/-!
# Counterexamples for Statement Discrepancies on Conservation-Law and Traffic Carriers
Self-contained counterexamples constructed on canonical Kružkov entropy solutions, Filippov
trajectories, Lighthill–Whitham–Richards traffic speeds, and bounded-variation spaces.
## Main declarations
* `Papers.«arxiv-2307.14536».erratum_filippov_concave_interval_empty`
* `Papers.«arxiv-2307.14536».erratum_uniq_trajectory_nonLipschitz_w`
* `Papers.«arxiv-2307.14536».erratum_uniq_trajectory_nonUniformConvex_f`
* `Papers.«arxiv-2307.14536».erratum_l1_inter_positive_lower_bound_empty`
* `Papers.«arxiv-2307.14536».erratum_essInf_zero_of_l1_nonneg_and_sigmoid_not_l1`
* `Papers.«arxiv-2307.14536».erratum_rate_traffic_uncentered_cone`
* `Papers.«arxiv-2307.14536».erratum_perturbed_riemann_before_crossing`
* `Papers.«arxiv-2307.14536».erratum_rate_flux_literal_constant_fails`
* Note: the Eulerian-approximation errata (`erratum_eulerian_approx_without_oleinik` and
  `erratum_eulerian_approx_constant_depends_on_data` for `\label{sec:app_Euler}`) reside in
  `Papers/arxiv-2307.14536/ErrataEulerian.lean`.
## Source correspondence
* Formalizes statement-discrepancy counterexamples for `arXiv:2307.14536v1`
  (`main.tex`): `\label{d:FilS}`, `\label{Filippov_incl}`,
  `\label{thm:uniq_trajectory}`, `\label{thm:rate_traffic}`, `\label{l:pRiem}`,
  `\label{thm:rate_flux}`, and `\label{thm:conv_traffic}` (Eulerian `\label{sec:app_Euler}`
  errata are formalized in `ErrataEulerian.lean`).
## Discrepancy summary
* Documents flipped concave Filippov endpoints in `\label{d:FilS}`, missing Lipschitz `w` and
  uniform-convexity hypotheses in `\label{thm:uniq_trajectory}`, empty `L¹(ℝ) ∩ BV(ℝ; [m_ρ, 1])`
  domains and uncentered cone bounds in `\label{thm:rate_traffic}` and `\label{thm:conv_traffic}`,
  pre-crossing behavior in `\label{l:pRiem}`, and time-horizon constant calibration in
  `\label{thm:rate_flux}`.
-/
public section
namespace Papers.arxiv_2307_14536
open Bornology ENNReal Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace

/-! ### Private Infrastructure for Step Shocks, Rarefactions, and Filippov Trajectories -/

private lemma essTraces_step (c a b x : ℝ) :
    essLeftTrace (fun y ↦ if y < c then a else b) x = (if x ≤ c then a else b) ∧
      essRightTrace (fun y ↦ if y < c then a else b) x = (if x < c then a else b) := by
  let g : ℝ → ℝ := fun y ↦ if y < c then a else b
  constructor
  · by_cases hxc : x ≤ c
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hxc).elim]
      refine essLeftTrace_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ) < h)
      have hint : ∫ y in (x - h)..x, g y = ∫ _ in (x - h)..x, a :=
        intervalIntegral.integral_congr_ae <| by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hyx hy
          rw [uIoc_of_le (by linarith)] at hy
          exact ite_eq_left_iff.mpr fun h ↦ (h ((lt_of_le_of_ne hy.2 hyx).trans_le hxc)).elim
      rw [hint, intervalIntegral.integral_const, smul_eq_mul]; field_simp [hh.ne']; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxc h).elim]; push Not at hxc
      refine essLeftTrace_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hxc)] with h ⟨hh, hlt⟩
      have hint : ∫ y in (x - h)..x, g y = ∫ _ in (x - h)..x, b :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le (by linarith)] at hy
          exact ite_eq_right_iff.mpr fun h' ↦ ((by linarith [hy.1] : ¬ y < c) h').elim
      rw [hint, intervalIntegral.integral_const, smul_eq_mul]; field_simp [hh.ne']; ring
  · by_cases hxc : x < c
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hxc).elim]
      refine essRightTrace_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hxc)] with h ⟨hh, hlt⟩
      have hint : ∫ y in x..(x + h), g y = ∫ _ in x..(x + h), a :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le (by linarith)] at hy
          exact ite_eq_left_iff.mpr fun h' ↦ (h' (by linarith [hy.2])).elim
      rw [hint, intervalIntegral.integral_const, smul_eq_mul]; field_simp [hh.ne']; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxc h).elim]; push Not at hxc
      refine essRightTrace_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ) < h)
      have hint : ∫ y in x..(x + h), g y = ∫ _ in x..(x + h), b :=
        intervalIntegral.integral_congr_ae <| ae_of_all _ fun y hy ↦ by
          rw [uIoc_of_le (by linarith)] at hy
          exact ite_eq_right_iff.mpr fun h' ↦ ((by linarith [hy.1] : ¬ y < c) h').elim
      rw [hint, intervalIntegral.integral_const, smul_eq_mul]; field_simp [hh.ne']; ring

private lemma isKruzkovEntropySolution1D_shiftedStep {f : ℝ → ℝ} (hf : Continuous f)
    (a : ℝ) {σ uL uR : ℝ} (hrh : SatisfiesRankineHugoniot f σ uL uR)
    (hol : SatisfiesOleinikChordCondition f σ uL uR) :
    TauCeti.PDE.IsKruzkovEntropySolution1D f (fun x ↦ if x < a then uL else uR)
      (fun t x ↦ if x < a + σ * t then uL else uR) := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  let u : ℝ → ℝ → ℝ := fun t x ↦ if x < a + σ * t then uL else uR
  have hmeas : Measurable (uncurry u) := Measurable.ite
    (measurableSet_lt measurable_snd (measurable_const.add (measurable_const.mul measurable_fst)))
    measurable_const measurable_const
  have hmem_all : MemLp (uncurry u) ∞ volume :=
    memLp_top_of_bound hmeas.aestronglyMeasurable (max |uL| |uR|) (ae_of_all _ fun p ↦ by
      dsimp [uncurry, u]; split_ifs <;> simp)
  have hfm_all : MemLp (f ∘ uncurry u) ∞ volume :=
    memLp_top_of_bound (hf.comp_aestronglyMeasurable hmeas.aestronglyMeasurable)
      (max |f uL| |f uR|) (ae_of_all _ fun p ↦ by dsimp [uncurry, u]; split_ifs <;> simp)
  have hloc : ∀ t ≥ (0 : ℝ), LocallyIntegrable (u t) volume := fun t _ ↦
    (memLp_top_of_bound (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable (max |uL| |uR|)
      (ae_of_all _ fun x ↦ by dsimp [u]; split_ifs <;> simp)).locallyIntegrable le_top
  have hl1 : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ (0 : ℝ),
      Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
        (𝓝[Ici 0] t₀) (𝓝 0) := fun K _ t₀ _ ↦ by
    have hbd : ∀ t : ℝ, eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) ≤
        ENNReal.ofReal |uL - uR| * ENNReal.ofReal |σ * t - σ * t₀| := fun t ↦ by
      let lo : ℝ := a + min (σ * t₀) (σ * t)
      let hi : ℝ := a + max (σ * t₀) (σ * t)
      let S : Set ℝ := Icc lo hi
      have hsub : ∀ x, ‖u t x - u t₀ x‖ ≤ S.indicator (fun _ ↦ |uL - uR|) x := fun x ↦ by
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, Real.norm_eq_abs]; dsimp [u]; split_ifs <;> simp [abs_sub_comm]
        · rw [indicator_of_notMem hx]
          simp only [S, mem_Icc, not_and_or, not_le] at hx
          rcases hx with hlt | hgt
          · have h1 : x < a + σ * t₀ := hlt.trans_le (add_le_add_right (min_le_left _ _) a)
            have h2 : x < a + σ * t := hlt.trans_le (add_le_add_right (min_le_right _ _) a)
            simp [u, h1, h2]
          · have h1 : ¬ x < a + σ * t₀ :=
              not_lt.mpr ((add_le_add_right (le_max_left _ _) a).trans hgt.le)
            have h2 : ¬ x < a + σ * t :=
              not_lt.mpr ((add_le_add_right (le_max_right _ _) a).trans hgt.le)
            simp [u, h1, h2]
      have hm_diff : AEStronglyMeasurable (fun x ↦ u t x - u t₀ x) volume :=
        ((Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          measurable_const).sub (Measurable.ite (measurableSet_lt measurable_id measurable_const)
            measurable_const measurable_const)).aestronglyMeasurable
      have h1 : eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) ≤
          eLpNorm (S.indicator fun _ ↦ |uL - uR|) 1 volume :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_mono_real hm_diff hsub)
      rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet one_ne_zero top_ne_one.symm,
        ENNReal.toReal_one, div_one, ENNReal.rpow_one, Real.volume_Icc,
        Real.eNorm_eq_ofReal_abs, abs_abs, show hi - lo = |σ * t - σ * t₀| by
          dsimp [hi, lo]
          rcases le_total (σ * t₀) (σ * t) with hle | hge
          · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
          · rw [max_eq_left hge, min_eq_right hge, abs_of_nonpos (sub_nonpos.mpr hge)]; ring] at h1
      exact h1
    have hlim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal |uL - uR| * ENNReal.ofReal |σ * t - σ * t₀|)
        (𝓝[Ici 0] t₀) (𝓝 0) := by
      have h0 : ENNReal.ofReal |uL - uR| * ENNReal.ofReal |σ * t₀ - σ * t₀| = 0 := by simp
      rw [← h0]
      exact ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_ofReal (((continuous_const.mul continuous_id).sub continuous_const).abs
          |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ by simp) hbd
  have hdiss := (oleinikChord_iff_kruzkovShockEntropyDissipation hrh).mp hol
  have hlax : ∀ k : ℝ, SatisfiesLaxEntropyIneqOn D (fun s ↦ |s - k|)
      (TauCeti.PDE.kruzkovFlux f k) (travelingStep σ uL uR) := fun k ↦ by
    have hk := hdiss k
    simp_rw [TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux f k] at hk
    exact (satisfiesLaxEntropyIneqOn_travelingStep_iff
      (continuous_abs.comp (continuous_id.sub continuous_const))
      (TauCeti.PDE.continuous_kruzkovFlux hf k) σ uL uR).mpr hk
  refine ⟨hmem_all.restrict D, hloc, ae_of_all _ fun x ↦ by simp, hl1,
    (hmem_all.locallyIntegrable le_top).locallyIntegrableOn D,
    (hfm_all.locallyIntegrable le_top).locallyIntegrableOn D, fun k φ hφ ↦ ?_⟩
  let τ : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.subRight a)
  have hmp : MeasurePreserving τ volume volume := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    exact (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume a)
  have hpre : τ ⁻¹' D = D := by ext ⟨t, x⟩; simp [τ, D]
  have hmpD : MeasurePreserving τ (volume.restrict D) (volume.restrict D) :=
    hpre ▸ hmp.restrict_preimage (isOpen_Ioi.prod isOpen_univ).measurableSet
  let ψ : ℝ × ℝ → ℝ := fun q ↦ φ (q.1, q.2 + a)
  have heq_ψ : ψ = φ ∘ τ.symm := by ext ⟨t, y⟩; simp [ψ, τ]
  have hψ : IsNonnegSmoothCompactTestOn D ψ := ⟨⟨hφ.1.contDiff.comp (contDiff_fst.prodMk
      (contDiff_snd.add contDiff_const)), heq_ψ ▸ hφ.1.hasCompactSupport.comp_homeomorph τ.symm,
    fun q hq ↦ by
      have hq' : (q.1, q.2 + a) ∈ tsupport φ :=
        tsupport_comp_subset_preimage φ τ.symm.continuous (heq_ψ ▸ hq)
      exact ⟨(hφ.1.tsupport_subset hq').1, trivial⟩⟩, fun q ↦ hφ.2 (q.1, q.2 + a)⟩
  have hent := (hlax k).2.2 ψ hψ
  let G : ℝ × ℝ → ℝ := fun q ↦ |(if q.2 < σ * q.1 then uL else uR) - k| *
      deriv (fun s ↦ ψ (s, q.2)) q.1 +
      TauCeti.PDE.kruzkovFlux f k (if q.2 < σ * q.1 then uL else uR) *
        deriv (fun w ↦ ψ (q.1, w)) q.2
  have hint_eq : ∫ q in D, G q = ∫ p in D, G (τ p) :=
    (hmpD.integral_comp τ.measurableEmbedding G).symm
  refine hent.trans_eq ((setIntegral_congr_fun (isOpen_Ioi.prod isOpen_univ).measurableSet
    fun _ _ ↦ by rfl).trans (hint_eq.trans (setIntegral_congr_fun
      (isOpen_Ioi.prod isOpen_univ).measurableSet fun p _ ↦ ?_)))
  have hdx : deriv (fun w ↦ φ (p.1, w + a)) (p.2 - a) = deriv (fun w ↦ φ (p.1, w)) p.2 := by
    simpa [sub_add_cancel] using deriv_comp_add_const (fun w ↦ φ (p.1, w)) a (p.2 - a)
  dsimp [G, τ, ψ, uncurry]
  simp only [Homeomorph.refl_apply, id_eq, sub_add_cancel, sub_lt_iff_lt_add', hdx]

private lemma greenshields_compressive_shock_entropy (a : ℝ) {uL uR : ℝ}
    (huL : uL ∈ Icc (0 : ℝ) 1) (huR : uR ∈ Icc (0 : ℝ) 1) (hLR : uL < uR) :
    TauCeti.PDE.IsKruzkovEntropySolution1D (fun s ↦ s * (1 - s))
      (fun x ↦ if x < a then uL else uR)
      (fun t x ↦ if x < a + (1 - uL - uR) * t then uL else uR) ∧
    TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux ((fun s ↦ 1 - s) ∘ clampUnit))
      (fun x ↦ if x < a then uL else uR)
      (fun t x ↦ if x < a + (1 - uL - uR) * t then uL else uR) := by
  let f : ℝ → ℝ := fun s ↦ s * (1 - s)
  let fc : ℝ → ℝ := trafficFlux ((fun s ↦ 1 - s) ∘ clampUnit)
  have hfc_eq : ∀ s ∈ Icc (0 : ℝ) 1, fc s = f s := fun s hs ↦ by
    simp [fc, f, trafficFlux_apply, clampUnit_eq_self hs]
  have hrh_f : SatisfiesRankineHugoniot f (1 - uL - uR) uL uR := by
    rw [satisfiesRankineHugoniot_iff, smul_eq_mul]; dsimp [f]; ring
  have hrh_fc : SatisfiesRankineHugoniot fc (1 - uL - uR) uL uR := by
    rw [satisfiesRankineHugoniot_iff, smul_eq_mul, hfc_eq uL huL, hfc_eq uR huR]; dsimp [f]; ring
  have hol_f : SatisfiesOleinikChordCondition f (1 - uL - uR) uL uR := by
    rw [satisfiesOleinikChordCondition_iff]
    intro k hk; rcases hk with ⟨hLk, hkR⟩ | ⟨hRk, hkL⟩
    · have h1 : (f uR - f k) / (uR - k) = 1 - uR - k := by
        have hne : uR - k ≠ 0 := sub_ne_zero.mpr hkR.ne'; dsimp [f]; field_simp; ring
      have h2 : (f uL - f k) / (uL - k) = 1 - uL - k := by
        have hne : uL - k ≠ 0 := sub_ne_zero.mpr hLk.ne; dsimp [f]; field_simp; ring
      rw [h1, h2]; exact ⟨by linarith, by linarith⟩
    · linarith
  have hol_fc : SatisfiesOleinikChordCondition fc (1 - uL - uR) uL uR := by
    rw [satisfiesOleinikChordCondition_iff]
    intro k hk; rcases hk with ⟨hLk, hkR⟩ | ⟨hRk, hkL⟩
    · have hkI : k ∈ Icc (0 : ℝ) 1 := ⟨huL.1.trans hLk.le, hkR.le.trans huR.2⟩
      rw [hfc_eq uL huL, hfc_eq uR huR, hfc_eq k hkI]
      exact hol_f k (Or.inl ⟨hLk, hkR⟩)
    · linarith
  have hfc_cont : Continuous fc :=
    (lipschitzWith_trafficFlux_comp_clampUnit (L := 1)
      (fun _ _ _ _ h ↦ by linarith) (by ring)
      (LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
        simp only [NNReal.coe_one, one_mul, Real.dist_eq]
        exact le_of_eq (by rw [← abs_neg]; ring_nf))).continuous
  exact ⟨isKruzkovEntropySolution1D_shiftedStep (by fun_prop) a hrh_f hol_f,
    isKruzkovEntropySolution1D_shiftedStep hfc_cont a hrh_fc hol_fc⟩

private lemma isTrafficSpeed_greenshields : IsTrafficSpeed (fun ρ ↦ 1 - ρ) := by
  rw [isTrafficSpeed_iff]
  refine ⟨fun x _ y _ hxy ↦ by linarith, by ring, 1,
    LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ ?_⟩
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  exact le_of_eq (by rw [← abs_neg]; ring_nf)

private lemma isFilippovTrajectoryOn_of_hasDerivAt_Ioo {w : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    {t₀ T x₀ : ℝ} (hT : t₀ ≤ T) {z z' : ℝ → ℝ} (hz₀ : z t₀ = x₀)
    (hz_cont : ContinuousOn z (Icc t₀ T)) (hz'_cont : ContinuousOn z' (Icc t₀ T))
    (hderiv : ∀ t ∈ Ioo t₀ T, HasDerivAt z (z' t) t)
    (hmem : ∀ t ∈ Ioo t₀ T, z' t ∈ filippovVelSet w v t (z t)) :
    IsFilippovTrajectoryOn w v t₀ T x₀ z := by
  rw [isFilippovTrajectoryOn_iff, ODE.isNonautDiffInclusionSolOn_iff]
  refine ⟨hz₀, z', hz'_cont.intervalIntegrable_of_Icc hT, fun t ht ↦ ?_, ?_⟩
  · have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hz_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      ((hz'_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t₀)),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton T))] with t ht ht₀ hT'
    exact hmem t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀), lt_of_le_of_ne ht.2 hT'⟩

private lemma isFilippovTrajectoryFrom_of_hasDerivAt_Ioi {w : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    {t₀ x₀ : ℝ} {z z' : ℝ → ℝ} (hz₀ : z t₀ = x₀)
    (hz_cont : ContinuousOn z (Ici t₀)) (hz'_cont : ContinuousOn z' (Ici t₀))
    (hderiv : ∀ t > t₀, HasDerivAt z (z' t) t)
    (hmem : ∀ t > t₀, z' t ∈ filippovVelSet w v t (z t)) :
    IsFilippovTrajectoryFrom w v t₀ x₀ z := by
  rw [isFilippovTrajectoryFrom_iff, ODE.isNonautDiffInclusionSolFrom_iff]
  exact ⟨hz₀, hz_cont, fun T hT ↦ (isFilippovTrajectoryOn_iff.mp
    (isFilippovTrajectoryOn_of_hasDerivAt_Ioo hT.le hz₀
      (hz_cont.mono Icc_subset_Ici_self) (hz'_cont.mono Icc_subset_Ici_self)
      (fun t ht ↦ hderiv t ht.1) (fun t ht ↦ hmem t ht.1))).2⟩

private lemma isKruzkovEntropySolution1D_centeredRarefaction {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : StrictConvexOn ℝ univ f)
    (hf'0 : deriv f 0 = 0) (hf'1 : deriv f 1 = 1)
    (hg0 : ∀ s ≤ 0, g s = 0) (hg1 : ∀ s ≥ 1, g s = 1)
    (hg_mem : ∀ s, g s ∈ Icc 0 1) (hg_inv : ∀ s ∈ Ioo (0 : ℝ) 1, deriv f (g s) = s) :
    let v₀ : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1
    let v : ℝ → ℝ → ℝ := fun t x ↦ if t ≤ 0 then v₀ x else g (x / t)
    TauCeti.PDE.IsKruzkovEntropySolution1D f v₀ v := by
  intro v₀ v
  have hv₀_loc : LocallyIntegrable v₀ volume :=
    (memLp_top_of_bound
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ by dsimp [v₀]; split_ifs <;> norm_num)).locallyIntegrable le_top
  have hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ (1 : ℝ) :=
    ae_of_all _ fun x ↦ by dsimp [v₀]; split_ifs <;> norm_num
  suffices heq : TauCeti.PDE.laxOleinikCanonicalSol f 1 v₀ = v by
    exact heq ▸ TauCeti.PDE.isKruzkovEntropySolution1D_laxOleinik hf hfc zero_le_one hv₀_loc hv₀_bd
  let R : ℝ := max (1 : ℝ) 0 + 1
  have hR_pos : 0 < R := by norm_num [R]
  let ft := TauCeti.PDE.modifiedSuperlinearFlux f R
  have hft1 : ContDiff ℝ 1 ft := (TauCeti.PDE.contDiff_modifiedSuperlinearFlux hf hR_pos).of_le
    (by norm_num)
  have hft_sc := TauCeti.PDE.strictConvexOn_modifiedSuperlinearFlux hf hfc hR_pos
  have hTop := TauCeti.PDE.tendsto_deriv_modifiedSuperlinearFlux_atTop hf hfc hR_pos
  have hBot := TauCeti.PDE.tendsto_deriv_modifiedSuperlinearFlux_atBot hf hfc hR_pos
  let L := TauCeti.PDE.scalarLegendre ft
  have hL1 := TauCeti.PDE.contDiff_scalarLegendre hft1 hft_sc hTop hBot
  let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, v₀ s
  let Mnn : ℝ≥0 := ⟨1, zero_le_one⟩
  have hU₀_lip : LipschitzWith Mnn U₀ :=
    TauCeti.PDE.lipschitzWith_primitive_of_ae_abs_le zero_le_one hv₀_loc hv₀_bd
  obtain ⟨C, hC⟩ := TauCeti.PDE.exists_linear_le_scalarLegendre hft1 hft_sc hTop hBot
    ((Mnn : ℝ) + 1)
  have hU₀_eq : ∀ y : ℝ, U₀ y = max 0 y := fun y ↦ by
    rcases le_or_gt 0 y with hy | hy
    · have hint : ∫ s in (0 : ℝ)..y, v₀ s = ∫ _ in (0 : ℝ)..y, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae <| ae_of_all _ fun s hs ↦ by
          rw [uIoc_of_le hy] at hs; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hs.1.le h).elim
      dsimp only [U₀]; rw [hint, intervalIntegral.integral_const, smul_eq_mul, max_eq_right hy]
      ring
    · have hint : ∫ s in y..(0 : ℝ), v₀ s = ∫ _ in y..(0 : ℝ), (0 : ℝ) :=
        intervalIntegral.integral_congr_ae <| by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs0 hs
          rw [uIoc_of_le hy.le] at hs
          exact ite_eq_left_iff.mpr fun h ↦ (h (lt_of_le_of_ne hs.2 hs0)).elim
      dsimp only [U₀]
      rw [intervalIntegral.integral_symm, hint, intervalIntegral.integral_zero, neg_zero,
        max_eq_left hy.le]
  have hdft : ∀ u ∈ Icc (0 : ℝ) 1, deriv ft u = deriv f u := fun u hu ↦
    TauCeti.PDE.deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hR_pos
      ⟨by dsimp [R]; linarith [hu.1, le_max_left (1 : ℝ) 0],
        by dsimp [R]; linarith [hu.2, le_max_left (1 : ℝ) 0]⟩
  have hdft0 : deriv ft 0 = 0 := (hdft 0 ⟨le_rfl, zero_le_one⟩).trans hf'0
  have hdft1 : deriv ft 1 = 1 := (hdft 1 ⟨zero_le_one, le_rfl⟩).trans hf'1
  ext t x
  by_cases ht : t ≤ 0
  · rw [TauCeti.PDE.laxOleinikCanonicalSol_of_nonpos ht]; simp [v, ht]
  push Not at ht
  rw [TauCeti.PDE.laxOleinikCanonicalSol_of_pos ht,
    show v t x = g (x / t) by simp [v, not_le.mpr ht],
    TauCeti.PDE.laxOleinikSol_apply,
    TauCeti.PDE.deriv_scalarLegendre hft1 hft_sc hTop hBot]
  have huniq : ∀ yStar u : ℝ, u ∈ Icc (0 : ℝ) 1 → deriv ft u = (x - yStar) / t →
      (∀ y : ℝ, u * y ≤ max 0 y) → max 0 yStar = u * yStar →
      TauCeti.PDE.scalarFluxDerivInv ft ((x - TauCeti.PDE.laxOleinikMinArg L U₀ t x) / t) = u := by
    intro yStar u _ hdu hub hyeq
    have hlt_all : ∀ y ≠ yStar, TauCeti.PDE.laxOleinikFunctional L U₀ t x yStar <
        TauCeti.PDE.laxOleinikFunctional L U₀ t x y := fun y hne ↦ by
      rw [TauCeti.PDE.laxOleinikFunctional_apply, TauCeti.PDE.laxOleinikFunctional_apply,
        hU₀_eq, hU₀_eq, hyeq]
      have hne_u : u ≠ TauCeti.PDE.scalarFluxDerivInv ft ((x - y) / t) := fun heq_u ↦ hne <| by
        have h1 := congrArg (deriv ft) heq_u
        rw [hdu, TauCeti.PDE.deriv_scalarFluxDerivInv hft1 hTop hBot] at h1
        have h2 := (div_left_inj₀ ht.ne').mp h1; linarith
      have hL_lt := TauCeti.PDE.mul_sub_lt_scalarLegendre_of_ne hft1 hft_sc hTop hBot hne_u
      have hL_eq : L ((x - yStar) / t) = u * ((x - yStar) / t) - ft u := by
        have hu_inv : TauCeti.PDE.scalarFluxDerivInv ft ((x - yStar) / t) = u := by
          rw [← hdu, TauCeti.PDE.scalarFluxDerivInv_deriv hft1 hft_sc]
        dsimp only [L]; rw [TauCeti.PDE.scalarLegendre_apply, hu_inv]; ring
      have hmul := mul_lt_mul_of_pos_left hL_lt ht
      have h1 : t * (u * ((x - y) / t) - ft u) = u * x - u * y - t * ft u := by
        field_simp [ht.ne']
      have h2 : t * L ((x - yStar) / t) = u * x - u * yStar - t * ft u := by
        rw [hL_eq]; field_simp [ht.ne']
      linarith [hub y]
    have hmem := TauCeti.PDE.mem_laxOleinikArgmin_iff.mp
      (TauCeti.PDE.laxOleinikMinArg_mem hL1.continuous hU₀_lip hC ht x)
    have hle := hmem.trans_le (TauCeti.PDE.laxOleinikValue_le hU₀_lip hC ht x yStar)
    have hy_eq : TauCeti.PDE.laxOleinikMinArg L U₀ t x = yStar :=
      Classical.byContradiction fun hne ↦ (hlt_all _ hne).not_ge hle
    rw [hy_eq, ← hdu, TauCeti.PDE.scalarFluxDerivInv_deriv hft1 hft_sc]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [hg0 _ (div_nonpos_of_nonpos_of_nonneg hx0 ht.le)]
    exact huniq x 0 ⟨le_rfl, zero_le_one⟩ (by simp [hdft0])
      (fun y ↦ by simp) (by simp [max_eq_left hx0])
  · rcases lt_or_ge x t with hxt | hxt
    · have hs : x / t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx0 ht, (div_lt_one ht).mpr hxt⟩
      exact huniq 0 (g (x / t)) (hg_mem _)
        (by rw [sub_zero, hdft _ (hg_mem _), hg_inv _ hs])
        (fun y ↦ by
          rcases le_total y 0 with hy | hy
          · rw [max_eq_left hy]; exact mul_nonpos_of_nonneg_of_nonpos (hg_mem _).1 hy
          · rw [max_eq_right hy]; exact mul_le_of_le_one_left hy (hg_mem _).2)
        (by simp)
    · rw [hg1 _ ((one_le_div ht).mpr hxt)]
      exact huniq (x - t) 1 ⟨zero_le_one, le_rfl⟩
        (by rw [hdft1]; field_simp [ht.ne']; ring)
        (fun y ↦ by simp)
        (by rw [one_mul, max_eq_right (sub_nonneg.mpr hxt)])

/-! ### Section 1: Flipped Concave Filippov Endpoint Discrepancy -/

/-- On the strictly concave Greenshields flux `f(ρ) = ρ * (1 - ρ)` with strictly decreasing speed
`w(ρ) = 1 - ρ` (`IsTrafficSpeed w` and `SatisfiesVelocityConcaveAssump (w ∘ clampUnit)`), the
stationary compressive Kružkov entropy shock jumping from `ρ_l = 1 / 4` to `ρ_r = 3 / 4` at
`x = 0` satisfies `w(ρ(0-, t)) = 3 / 4 > 1 / 4 = w(ρ(0+, t))` for every `t > 0`, making the
flipped-endpoint interval `literalConcaveFilippovSet` empty while `filippovVelSet` equals
`[1 / 4, 3 / 4]`. -/
theorem erratum_filippov_concave_interval_empty :
    let w : ℝ → ℝ := fun ρ ↦ 1 - ρ
    let f : ℝ → ℝ := fun ρ ↦ ρ * (1 - ρ)
    let ρ₀ : ℝ → ℝ := fun x ↦ if x < 0 then 1 / 4 else 3 / 4
    let ρ : ℝ → ℝ → ℝ := fun _ x ↦ if x < 0 then 1 / 4 else 3 / 4
    StrictConcaveOn ℝ univ f ∧
      IsTrafficSpeed w ∧
      SatisfiesVelocityConcaveAssump (w ∘ clampUnit) ∧
      TauCeti.PDE.IsKruzkovEntropySolution1D f ρ₀ ρ ∧
      TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux (w ∘ clampUnit)) ρ₀ ρ ∧
      ∀ t > (0 : ℝ),
        essLeftTrace (ρ t) 0 = 1 / 4 ∧
          essRightTrace (ρ t) 0 = 3 / 4 ∧
          literalConcaveFilippovSet (w ∘ clampUnit) ρ t 0 = ∅ ∧
          literalConcaveFilippovSet w ρ t 0 = ∅ ∧
          filippovVelSet (w ∘ clampUnit) ρ t 0 = Icc (1 / 4) (3 / 4) ∧
          filippovVelSet w ρ t 0 = Icc (1 / 4) (3 / 4) := by
  intro w f ρ₀ ρ
  have hf_conc : StrictConcaveOn ℝ univ f := ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have hsq : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hb' : b = 1 - a := by linarith
    have hid : a * f x + b * f y + a * b * (x - y) ^ 2 = f (a * x + b * y) := by
      dsimp [f]; rw [hb']; ring
    dsimp [smul_eq_mul]; linarith⟩
  have hw_conc : SatisfiesVelocityConcaveAssump (w ∘ clampUnit) := by
    rw [satisfiesVelocityConcaveAssump_iff]
    refine ⟨(continuous_const.sub continuous_id).comp lipschitzWith_clampUnit.continuous,
      isBounded_iff_forall_norm_le.mpr ⟨1, fun y ⟨x, hx⟩ ↦ ?_⟩, fun x y hxy ↦ ?_⟩
    · subst hx
      have hc := clampUnit_mem_Icc x
      simp only [Function.comp_apply, w, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1]⟩
    · have hcl : clampUnit x ≤ clampUnit y := by
        rw [clampUnit_apply, clampUnit_apply]; exact max_le_max_left 0 (min_le_min_left 1 hxy)
      simp only [Function.comp_apply, w]; linarith
  have hsh := greenshields_compressive_shock_entropy 0
    (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 1) (by norm_num : (3 / 4 : ℝ) ∈ Icc 0 1) (by norm_num)
  have hstep : (fun t x : ℝ ↦ if x < 0 + (1 - 1 / 4 - 3 / 4) * t then (1 / 4 : ℝ) else 3 / 4) = ρ :=
    by ext t x; norm_num [ρ]
  rw [hstep] at hsh
  refine ⟨hf_conc, isTrafficSpeed_greenshields, hw_conc, hsh.1, hsh.2, fun t _ ↦ ?_⟩
  have htr := essTraces_step 0 (1 / 4) (3 / 4) 0
  have hL : essLeftTrace (ρ t) 0 = 1 / 4 := by simpa [ρ] using htr.1
  have hR : essRightTrace (ρ t) 0 = 3 / 4 := by simpa [ρ] using htr.2
  have hwL : (w ∘ clampUnit) (1 / 4) = 3 / 4 := by
    rw [Function.comp_apply, clampUnit_eq_self (by norm_num)]; norm_num [w]
  have hwR : (w ∘ clampUnit) (3 / 4) = 1 / 4 := by
    rw [Function.comp_apply, clampUnit_eq_self (by norm_num)]; norm_num [w]
  refine ⟨hL, hR, ?_, ?_, ?_, ?_⟩
  · rw [literalConcaveFilippovSet_apply, hL, hR, hwL, hwR]
    exact Icc_eq_empty_of_lt (by norm_num)
  · rw [literalConcaveFilippovSet_apply, hL, hR]; norm_num [w]
  · rw [filippovVelSet_eq_Icc_of_le (by rw [hL, hR, hwL, hwR]; norm_num), hL, hR, hwL, hwR]
  · rw [filippovVelSet_eq_Icc_of_le (by rw [hL, hR]; norm_num [w]), hL, hR]; norm_num [w]

/-! ### Section 2: Non-Uniqueness of Filippov Trajectories Without Regularity Hypotheses -/

/-- For the uniformly strictly convex Burgers flux `f(v) = v ^ 2 / 2` (`deriv (deriv f) = 1`),
bounded Riemann datum `v₀(x) = 1_{[0, ∞)}(x)`, centered rarefaction Kružkov entropy solution `v`,
and continuous bounded monotone non-Lipschitz velocity `w(s) = √(max 0 (min 1 s))`
(`SatisfiesVelocityConvexAssump w`), both `z₁(t) = 0` and `z₂(t) = (√t - 1) ^ 2` are global
Filippov trajectories starting at `(t₀, x₀) = (1, 0)` on `[1, ∞)` with `z₁ 4 = 0 ≠ 1 = z₂ 4`. -/
theorem erratum_uniq_trajectory_nonLipschitz_w :
    let f : ℝ → ℝ := fun s ↦ s ^ 2 / 2
    let v₀ : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1
    let v : ℝ → ℝ → ℝ := fun t x ↦
      if t ≤ 0 then v₀ x else if x ≤ 0 then 0 else if x < t then x / t else 1
    let w : ℝ → ℝ := fun s ↦ √(max 0 (min 1 s))
    let z₁ : ℝ → ℝ := fun _ ↦ 0
    let z₂ : ℝ → ℝ := fun t ↦ (√t - 1) ^ 2
    StrictConvexOn ℝ univ f ∧
      deriv (deriv f) = (fun _ ↦ 1) ∧
      MemLp v₀ ∞ volume ∧
      TauCeti.PDE.IsKruzkovEntropySolution1D f v₀ v ∧
      SatisfiesVelocityConvexAssump w ∧
      IsFilippovTrajectoryFrom w v 1 0 z₁ ∧
      IsFilippovTrajectoryFrom w v 1 0 z₂ ∧
      z₁ 4 = 0 ∧
      z₂ 4 = 1 ∧
      z₁ 4 ≠ z₂ 4 := by
  intro f v₀ v w z₁ z₂
  have hdf1 : deriv f = id := by
    ext s; exact ((hasDerivAt_pow 2 s).div_const 2).deriv.trans (by ring_nf; rfl)
  have hdf2 : deriv (deriv f) = fun _ ↦ 1 := by rw [hdf1]; ext s; exact deriv_id s
  have hf_sc : StrictConvexOn ℝ univ f := ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have hsq : 0 < a * b * (x - y) ^ 2 / 2 :=
      div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) zero_lt_two
    have hb' : b = 1 - a := by linarith
    have hid : a * f x + b * f y - f (a * x + b * y) = a * b * (x - y) ^ 2 / 2 := by
      dsimp [f]; rw [hb']; ring
    dsimp [smul_eq_mul]; linarith⟩
  have hv₀_mlp : MemLp v₀ ∞ volume := memLp_top_of_bound
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
    1 (ae_of_all _ fun x ↦ by dsimp [v₀]; split_ifs <;> norm_num)
  have hv_eq : v = fun t x ↦ if t ≤ 0 then v₀ x else clampUnit (x / t) := by
    ext t x; dsimp [v]
    split_ifs with ht hx0 hxt
    · rfl
    · have hle : x / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0 (not_le.mp ht).le
      rw [clampUnit_apply, min_eq_right (hle.trans zero_le_one), max_eq_left hle]
    · have ht' : 0 < t := not_le.mp ht
      push Not at hx0
      exact (clampUnit_eq_self ⟨div_nonneg hx0.le ht'.le, (div_lt_one ht').mpr hxt |>.le⟩).symm
    · have ht' : 0 < t := not_le.mp ht
      push Not at hxt
      rw [clampUnit_apply, min_eq_left ((one_le_div ht').mpr hxt), max_eq_right zero_le_one]
  have hkr : TauCeti.PDE.IsKruzkovEntropySolution1D f v₀ v := by
    rw [hv_eq]
    exact isKruzkovEntropySolution1D_centeredRarefaction (by fun_prop) hf_sc
      (by simp [hdf1]) (by simp [hdf1])
      (fun s hs ↦ by rw [clampUnit_apply, min_eq_right (hs.trans zero_le_one), max_eq_left hs])
      (fun s hs ↦ by rw [clampUnit_apply, min_eq_left hs, max_eq_right zero_le_one])
      clampUnit_mem_Icc
      (fun s hs ↦ by rw [hdf1, id_eq, clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩])
  have hw_eq : w = fun s ↦ √(clampUnit s) := by ext s; simp [w, clampUnit_apply]
  have hw_assump : SatisfiesVelocityConvexAssump w := by
    rw [satisfiesVelocityConvexAssump_iff, hw_eq]
    refine ⟨Real.continuous_sqrt.comp lipschitzWith_clampUnit.continuous,
      isBounded_iff_forall_norm_le.mpr ⟨1, fun y ⟨s, hs⟩ ↦ ?_⟩, fun x y hxy ↦ ?_⟩
    · subst hs; rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (clampUnit_mem_Icc s).2
    · refine Real.sqrt_le_sqrt ?_
      rw [clampUnit_apply, clampUnit_apply]; exact max_le_max_left 0 (min_le_min_left 1 hxy)
  have hvel : ∀ t > (0 : ℝ), ∀ x : ℝ, filippovVelSet w v t x = {w (v t x)} := fun t ht x ↦ by
    have hvt_eq : v t = fun y ↦ clampUnit (y / t) := by
      ext y; rw [hv_eq]; simp [not_le.mpr ht]
    have hcont : Continuous (v t) := by
      rw [hvt_eq]; exact lipschitzWith_clampUnit.continuous.comp (continuous_id.div_const t)
    have hloc := hkr.locallyIntegrable ht.le
    rw [filippovVelSet_apply, essRightTrace_of_continuousAt hloc hcont.continuousAt,
      essLeftTrace_of_continuousAt hloc hcont.continuousAt, ODE.filippovInterval_self]
  have hz₁ : IsFilippovTrajectoryFrom w v 1 0 z₁ :=
    isFilippovTrajectoryFrom_of_hasDerivAt_Ioi rfl continuousOn_const continuousOn_const
      (fun t _ ↦ hasDerivAt_const t 0)
      (fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [hvel t ht0, mem_singleton_iff]
        simp [z₁, v, not_le.mpr ht0, w])
  let z₂' : ℝ → ℝ := fun t ↦ (√t - 1) / √t
  have hz₂'_cont : ContinuousOn z₂' (Ici 1) :=
    (Real.continuous_sqrt.sub continuous_const).continuousOn.div
      Real.continuous_sqrt.continuousOn
      fun t (ht : 1 ≤ t) ↦ (Real.sqrt_pos.mpr (zero_lt_one.trans_le ht)).ne'
  have hz₂ : IsFilippovTrajectoryFrom w v 1 0 z₂ :=
    isFilippovTrajectoryFrom_of_hasDerivAt_Ioi (by simp [z₂])
      (((Real.continuous_sqrt.sub continuous_const).pow 2).continuousOn)
      hz₂'_cont
      (fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hsq_ne : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
        have hd := ((Real.hasDerivAt_sqrt ht0.ne').sub_const 1).pow 2
        refine hd.congr_deriv ?_
        dsimp only [z₂']
        rw [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hsq_ne])
      (fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hsq_gt : 1 < √t := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ht
        have hz_pos : 0 < z₂ t := sq_pos_of_pos (sub_pos.mpr hsq_gt)
        have hz_lt : z₂ t < t := by
          have h1 : t - z₂ t = 2 * √t - 1 := by
            dsimp [z₂]; nlinarith [Real.sq_sqrt ht0.le]
          linarith
        rw [hvel t ht0, mem_singleton_iff]
        have hv_val : v t (z₂ t) = ((√t - 1) / √t) ^ 2 := by
          dsimp [v, z₂]
          rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht0 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hz_pos h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hz_lt).elim, div_pow, Real.sq_sqrt ht0.le]
        have hmem_q : ((√t - 1) / √t) ^ 2 ∈ Icc (0 : ℝ) 1 :=
          ⟨sq_nonneg _, (sq_le_one_iff₀ (div_nonneg (by linarith) (by positivity))).mpr <|
            (div_le_one (by positivity)).mpr (by linarith)⟩
        rw [hw_eq, hv_val]
        dsimp only [z₂']
        rw [clampUnit_eq_self hmem_q, Real.sqrt_sq (div_nonneg (by linarith) (by positivity))])
  have hz₂4 : z₂ 4 = 1 := by
    dsimp [z₂]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨hf_sc, hdf2, hv₀_mlp, hkr, hw_assump, hz₁, hz₂, rfl, hz₂4, by rw [hz₂4]; norm_num [z₁]⟩

/-- For the degenerate strictly convex smooth quartic flux `f(v) = v ^ 4 / 4` (`f''(0) = 0`),
bounded Riemann datum `v₀(x) = 1_{[0, ∞)}(x)`, centered rarefaction Kružkov entropy solution
`v(t, x) = (max 0 (min 1 (x / t))) ^ (1 / 3)`, and `1`-Lipschitz bounded monotone velocity
`w(s) = max (-1) (min 1 s)`, both `z₁(t) = 0` and `z₂(t) = (max 0 (t ^ (2 / 3) - 1)) ^ (3 / 2)`
are global Filippov trajectories starting at `(t₀, x₀) = (1, 0)` on `[1, ∞)` with `z₁ 8 ≠ z₂ 8`. -/
theorem erratum_uniq_trajectory_nonUniformConvex_f :
    let f : ℝ → ℝ := fun s ↦ s ^ 4 / 4
    let v₀ : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1
    let v : ℝ → ℝ → ℝ := fun t x ↦
      if t ≤ 0 then v₀ x else if x ≤ 0 then 0 else if x < t then (x / t) ^ ((1 : ℝ) / 3) else 1
    let w : ℝ → ℝ := fun s ↦ max (-1) (min 1 s)
    let z₁ : ℝ → ℝ := fun _ ↦ 0
    let z₂ : ℝ → ℝ := fun t ↦ (max 0 (t ^ ((2 : ℝ) / 3) - 1)) ^ ((3 : ℝ) / 2)
    StrictConvexOn ℝ univ f ∧
      ContDiff ℝ ∞ f ∧
      deriv (deriv f) 0 = 0 ∧
      LipschitzWith 1 w ∧
      SatisfiesVelocityConvexAssump w ∧
      TauCeti.PDE.IsKruzkovEntropySolution1D f v₀ v ∧
      IsFilippovTrajectoryFrom w v 1 0 z₁ ∧
      IsFilippovTrajectoryFrom w v 1 0 z₂ ∧
      z₁ 8 = 0 ∧
      0 < z₂ 8 ∧
      z₁ 8 ≠ z₂ 8 := by
  intro f v₀ v w z₁ z₂
  have hdf1 : deriv f = fun s ↦ s ^ 3 := by
    ext s; exact ((hasDerivAt_pow 4 s).div_const 4).deriv.trans (by ring)
  have hdf2 : deriv (deriv f) 0 = 0 := by
    rw [hdf1]; simp
  have hf_sc : StrictConvexOn ℝ univ f := by
    have hsm : StrictMono (deriv f) := by rw [hdf1]; exact Odd.strictMono_pow (by decide)
    have hdiff : Differentiable ℝ f := by fun_prop
    refine strictConvexOn_of_slope_strict_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
    obtain ⟨c₁, hc₁, heq₁⟩ :=
      exists_deriv_eq_slope f hxy hdiff.continuous.continuousOn hdiff.differentiableOn
    obtain ⟨c₂, hc₂, heq₂⟩ :=
      exists_deriv_eq_slope f hyz hdiff.continuous.continuousOn hdiff.differentiableOn
    rw [← heq₁, ← heq₂]; exact hsm (hc₁.2.trans hc₂.1)
  have hw_lip : LipschitzWith 1 w := by
    simpa [w] using
      (LipschitzWith.const (-1 : ℝ)).max ((LipschitzWith.const (1 : ℝ)).min LipschitzWith.id)
  have hw_assump : SatisfiesVelocityConvexAssump w := by
    rw [satisfiesVelocityConvexAssump_iff]
    refine ⟨hw_lip.continuous, isBounded_iff_forall_norm_le.mpr ⟨1, fun y ⟨s, hs⟩ ↦ ?_⟩,
      fun x y hxy ↦ max_le_max_left (-1) (min_le_min_left 1 hxy)⟩
    subst hs; rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 s)⟩
  let g : ℝ → ℝ := fun s ↦ (clampUnit s) ^ ((1 : ℝ) / 3)
  have hg_mem : ∀ s, g s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    have hc := clampUnit_mem_Icc s
    exact ⟨Real.rpow_nonneg hc.1 _, Real.rpow_le_one hc.1 hc.2 (by norm_num)⟩
  have hv_eq : v = fun t x ↦ if t ≤ 0 then v₀ x else g (x / t) := by
    ext t x; dsimp [v, g]
    split_ifs with ht hx0 hxt
    · rfl
    · have hle : x / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0 (not_le.mp ht).le
      rw [clampUnit_apply, min_eq_right (hle.trans zero_le_one), max_eq_left hle,
        Real.zero_rpow (by norm_num)]
    · have ht' : 0 < t := not_le.mp ht
      push Not at hx0
      rw [clampUnit_eq_self ⟨div_nonneg hx0.le ht'.le, ((div_lt_one ht').mpr hxt).le⟩]
    · have ht' : 0 < t := not_le.mp ht
      push Not at hxt
      rw [clampUnit_apply, min_eq_left ((one_le_div ht').mpr hxt), max_eq_right zero_le_one,
        Real.one_rpow]
  have hkr : TauCeti.PDE.IsKruzkovEntropySolution1D f v₀ v := by
    rw [hv_eq]
    exact isKruzkovEntropySolution1D_centeredRarefaction (by fun_prop) hf_sc
      (by simp [hdf1]) (by simp [hdf1])
      (fun s hs ↦ by
        dsimp [g]
        rw [clampUnit_apply, min_eq_right (hs.trans zero_le_one), max_eq_left hs,
          Real.zero_rpow (by norm_num)])
      (fun s hs ↦ by
        dsimp [g]; rw [clampUnit_apply, min_eq_left hs, max_eq_right zero_le_one, Real.one_rpow])
      hg_mem
      (fun s hs ↦ by
        dsimp [g]
        rw [hdf1, clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩]
        change (s ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = s
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
        norm_num)
  have hvel : ∀ t > (0 : ℝ), ∀ x : ℝ, filippovVelSet w v t x = {w (v t x)} := fun t ht x ↦ by
    have hvt_eq : v t = fun y ↦ g (y / t) := by ext y; rw [hv_eq]; simp [not_le.mpr ht]
    have hg_cont : Continuous g :=
      (lipschitzWith_clampUnit.continuous.rpow_const fun _ ↦ Or.inr (by norm_num))
    have hcont : Continuous (v t) := by rw [hvt_eq]; exact hg_cont.comp (continuous_id.div_const t)
    have hloc := hkr.locallyIntegrable ht.le
    rw [filippovVelSet_apply, essRightTrace_of_continuousAt hloc hcont.continuousAt,
      essLeftTrace_of_continuousAt hloc hcont.continuousAt, ODE.filippovInterval_self]
  have hz₁ : IsFilippovTrajectoryFrom w v 1 0 z₁ :=
    isFilippovTrajectoryFrom_of_hasDerivAt_Ioi rfl continuousOn_const continuousOn_const
      (fun t _ ↦ hasDerivAt_const t 0)
      (fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [hvel t ht0, mem_singleton_iff]; simp [z₁, v, not_le.mpr ht0, w])
  let z₂' : ℝ → ℝ := fun t ↦
    (max 0 (t ^ ((2 : ℝ) / 3) - 1)) ^ ((1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 3)
  have hz₂_cont : ContinuousOn z₂ (Ici 1) :=
    ((continuous_const.max ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).sub
      continuous_const)).rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn
  have hz₂'_cont : ContinuousOn z₂' (Ici 1) :=
    (((continuous_const.max ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).sub
      continuous_const)).rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn).mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (zero_lt_one.trans_le ht).ne')
  have hz₂ : IsFilippovTrajectoryFrom w v 1 0 z₂ :=
    isFilippovTrajectoryFrom_of_hasDerivAt_Ioi
      (by dsimp [z₂]; norm_num) hz₂_cont hz₂'_cont
      (fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hgt : 1 < t ^ ((2 : ℝ) / 3) := Real.one_lt_rpow ht (by norm_num)
        have hev : z₂ =ᶠ[𝓝 t] fun s ↦ (s ^ ((2 : ℝ) / 3) - 1) ^ ((3 : ℝ) / 2) := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          have hs1 : 0 ≤ s ^ ((2 : ℝ) / 3) - 1 :=
            sub_nonneg.mpr (Real.one_le_rpow hs.le (by norm_num))
          dsimp [z₂]; rw [max_eq_right hs1]
        have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3) - 1)
            (((2 : ℝ) / 3) * t ^ (-(1 : ℝ) / 3)) t := by
          simpa [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by ring] using
            (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := (2 : ℝ) / 3)).sub_const 1
        have hd2 := HasDerivAt.rpow_const hd1 (p := (3 : ℝ) / 2) (Or.inl (sub_pos.mpr hgt).ne')
        refine (hd2.congr_of_eventuallyEq hev).congr_deriv ?_
        dsimp [z₂']
        rw [max_eq_right (sub_nonneg.mpr hgt.le), show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by ring]
        ring)
      (fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hgt : 1 < t ^ ((2 : ℝ) / 3) := Real.one_lt_rpow ht (by norm_num)
        have hsub_pos : 0 < t ^ ((2 : ℝ) / 3) - 1 := sub_pos.mpr hgt
        have hz_eq : z₂ t = (t ^ ((2 : ℝ) / 3) - 1) ^ ((3 : ℝ) / 2) := by
          dsimp [z₂]; rw [max_eq_right hsub_pos.le]
        have hz_pos : 0 < z₂ t := by rw [hz_eq]; exact Real.rpow_pos_of_pos hsub_pos _
        have hz_lt : z₂ t < t := by
          rw [hz_eq]
          have h1 : (t ^ ((2 : ℝ) / 3) - 1) ^ ((3 : ℝ) / 2) <
              (t ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_lt_rpow hsub_pos.le (by linarith) (by norm_num)
          rwa [← Real.rpow_mul ht0.le, show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by ring,
            Real.rpow_one] at h1
        rw [hvel t ht0, mem_singleton_iff]
        have hv_val : v t (z₂ t) = (z₂ t / t) ^ ((1 : ℝ) / 3) := by
          dsimp [v]
          rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht0 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hz_pos h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hz_lt).elim]
        have hq_mem : (z₂ t / t) ^ ((1 : ℝ) / 3) ∈ Icc (0 : ℝ) 1 :=
          ⟨Real.rpow_nonneg (div_nonneg hz_pos.le ht0.le) _,
            Real.rpow_le_one (div_nonneg hz_pos.le ht0.le) ((div_lt_one ht0).mpr hz_lt).le
              (by norm_num)⟩
        have hw_val : w (v t (z₂ t)) = (z₂ t / t) ^ ((1 : ℝ) / 3) := by
          rw [hv_val]; dsimp [w]; rw [min_eq_right hq_mem.2, max_eq_right (by linarith [hq_mem.1])]
        rw [hw_val, hz_eq, Real.div_rpow (Real.rpow_nonneg hsub_pos.le _) ht0.le,
          ← Real.rpow_mul hsub_pos.le, show ((3 : ℝ) / 2) * ((1 : ℝ) / 3) = (1 : ℝ) / 2 by ring,
          div_eq_mul_inv, ← Real.rpow_neg ht0.le, show -((1 : ℝ) / 3) = -(1 : ℝ) / 3 by ring]
        dsimp [z₂']; rw [max_eq_right hsub_pos.le])
  have hz₂8_pos : 0 < z₂ 8 := by
    have hgt8 : 1 < (8 : ℝ) ^ ((2 : ℝ) / 3) := Real.one_lt_rpow (by norm_num) (by norm_num)
    dsimp [z₂]; rw [max_eq_right (sub_pos.mpr hgt8).le]
    exact Real.rpow_pos_of_pos (sub_pos.mpr hgt8) _
  exact ⟨hf_sc, by fun_prop, hdf2, hw_lip, hw_assump, hkr, hz₁, hz₂, rfl, hz₂8_pos, hz₂8_pos.ne⟩

/-! ### Section 3: Domain Empty-Intersection and Uncentered Cone Discrepancies -/

/-- No function `ρ₀ : ℝ → ℝ` bounded below almost everywhere by `m_ρ > 0` is Lebesgue integrable on
`ℝ`; in particular, `{u : TauCeti.BV volume ⊤ | ∀ᵐ x ∂volume, u x ∈ Icc m_ρ 1} = ∅`. -/
theorem erratum_l1_inter_positive_lower_bound_empty {m_ρ : ℝ} (hm : 0 < m_ρ) :
    (∀ ρ₀ : ℝ → ℝ, (∀ᵐ x ∂volume, m_ρ ≤ ρ₀ x) → ¬ Integrable ρ₀ volume) ∧
      {u : TauCeti.BV volume (⊤ : TopologicalSpace.Opens ℝ) |
        ∀ᵐ x ∂volume, (u : ℝ → ℝ) x ∈ Icc m_ρ 1} = ∅ := by
  have hno : ∀ ρ₀ : ℝ → ℝ, (∀ᵐ x ∂volume, m_ρ ≤ ρ₀ x) → ¬ Integrable ρ₀ volume := by
    intro ρ₀ hlo hint
    let I : ℝ := ∫ x : ℝ, |ρ₀ x|
    let R : ℝ := max 0 (I / m_ρ) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have h1 : ∫ _ in Icc (0 : ℝ) R, m_ρ ≤ ∫ x in Icc (0 : ℝ) R, |ρ₀ x| :=
      setIntegral_mono_ae_restrict (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        hint.abs.integrableOn (ae_restrict_of_ae (hlo.mono fun x hx ↦ hx.trans (le_abs_self _)))
    have h2 : ∫ x in Icc (0 : ℝ) R, |ρ₀ x| ≤ I :=
      setIntegral_le_integral hint.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    have hconst : ∫ _ in Icc (0 : ℝ) R, m_ρ = m_ρ * R := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hR.le, sub_zero, smul_eq_mul, mul_comm]
    have hgt : I < m_ρ * R := by
      have hle : I / m_ρ ≤ max 0 (I / m_ρ) := le_max_right _ _
      have hm_le : I ≤ m_ρ * max 0 (I / m_ρ) := by
        have := (div_le_iff₀ hm).mp hle; linarith
      dsimp [R]; linarith
    linarith
  refine ⟨hno, eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_⟩
  have hint : Integrable (u : ℝ → ℝ) volume := by
    simpa using u.integrableOn
  exact hno u (hu.mono fun _ hx ↦ hx.1) hint

/-- Every nonnegative `u ∈ L¹(ℝ)` satisfies `essInf u volume = 0`, and the smooth sigmoid
transform `F(s) = (1 / 2) exp(s)` (`s ≤ 0`), `1 - (1 / 2) exp(-s)` (`s > 0`) maps `0 ∈ W^{1, 1}(ℝ)`
to the non-integrable constant function `1 / 2`. -/
theorem erratum_essInf_zero_of_l1_nonneg_and_sigmoid_not_l1 :
    (∀ u : ℝ → ℝ, Integrable u volume → (0 ≤ᵐ[volume] u) → essInf u volume = 0) ∧
      let F : ℝ → ℝ := fun s ↦ if s ≤ 0 then (1 / 2) * Real.exp s else 1 - (1 / 2) * Real.exp (-s)
      Integrable (0 : ℝ → ℝ) volume ∧
        Integrable (deriv (0 : ℝ → ℝ)) volume ∧
        ¬ Integrable (F ∘ (0 : ℝ → ℝ)) volume := by
  refine ⟨fun u hu_int hu_nn ↦ ?_, ?_⟩
  · rw [essInf_eq_sSup]
    let S : Set ℝ := {a : ℝ | volume {x : ℝ | u x < a} = 0}
    have h0S : (0 : ℝ) ∈ S := by
      dsimp [S]
      exact measure_mono_null (fun x (hx : u x < 0) ↦ not_le.mpr hx) (ae_iff.mp hu_nn)
    have hle0 : ∀ a ∈ S, a ≤ 0 := fun a ha ↦ by
      by_contra hgt; push Not at hgt
      have hae : ∀ᵐ x ∂volume, a ≤ u x := by
        rw [ae_iff]
        have ha' : volume {x : ℝ | u x < a} = 0 := ha
        simpa [not_le] using ha'
      exact (erratum_l1_inter_positive_lower_bound_empty hgt).1 u hae hu_int
    exact le_antisymm (csSup_le ⟨0, h0S⟩ hle0) (le_csSup ⟨0, hle0⟩ h0S)
  · intro F
    refine ⟨integrable_zero _ _ _, by simp, ?_⟩
    have heq : F ∘ (0 : ℝ → ℝ) = fun _ : ℝ ↦ (1 / 2 : ℝ) := by ext x; simp [F]
    rw [heq]
    exact (erratum_l1_inter_positive_lower_bound_empty (by norm_num : (0 : ℝ) < 1 / 2)).1
      (fun _ ↦ 1 / 2) (ae_of_all _ fun _ ↦ le_rfl)

/-- For Greenshields traffic speed `w(ρ) = 1 - ρ` (`IsTrafficSpeed w`, Lipschitz constant `1`),
`m_ρ = 1 / 4`, `t₀ = 1 / 2`, `T = 1`, and initial position `x₀ = 10` outside the origin-centered
interval `[-2 L_w T, 3 L_w T] = [-2, 3]`, the initial profiles `ρ₀ ≡ 1 / 2` and
`rhoBar₀ = (1 / 2) 1_{(-∞, 6)} + (3 / 4) 1_{[6, ∞)}` both lie in `BV(ℝ; [m_ρ, 1])` and agree
identically on `[-2, 3]` (error `0 ≤ ε` for all `ε > 0`), yet their Kružkov entropy solutions
and Filippov trajectories `z`, `zBar` from `(t₀, x₀) = (1 / 2, 10)` satisfy
`|z 1 - zBar 1| = 1 / 8`, refuting any bound `|z 1 - zBar 1| ≤ C * √ε` for all `ε > 0`. -/
theorem erratum_rate_traffic_uncentered_cone :
    let w : ℝ → ℝ := fun ρ ↦ 1 - ρ
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1 / 2
    let rhoBar₀ : ℝ → ℝ := fun x ↦ if x < 6 then 1 / 2 else 3 / 4
    let ρ : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let rhoBar : ℝ → ℝ → ℝ := fun t x ↦ if x < 6 - (1 / 4) * t then 1 / 2 else 3 / 4
    let z : ℝ → ℝ := fun t ↦ 10 + (1 / 2) * (t - 1 / 2)
    let zBar : ℝ → ℝ := fun t ↦ 10 + (1 / 4) * (t - 1 / 2)
    IsTrafficSpeed w ∧
      LipschitzWith 1 w ∧
      BoundedVariationOn ρ₀ univ ∧
      BoundedVariationOn rhoBar₀ univ ∧
      (∀ x, ρ₀ x ∈ Icc (1 / 4 : ℝ) 1 ∧ rhoBar₀ x ∈ Icc (1 / 4 : ℝ) 1) ∧
      TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux (w ∘ clampUnit)) ρ₀ ρ ∧
      TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux (w ∘ clampUnit)) rhoBar₀ rhoBar ∧
      (∀ x ∈ Icc (-2 : ℝ) 3, ρ₀ x = rhoBar₀ x) ∧
      (∫ x in Icc (-2 : ℝ) 3, |ρ₀ x - rhoBar₀ x| = 0) ∧
      IsFilippovTrajectoryOn (w ∘ clampUnit) ρ (1 / 2) 1 10 z ∧
      IsFilippovTrajectoryOn (w ∘ clampUnit) rhoBar (1 / 2) 1 10 zBar ∧
      |z 1 - zBar 1| = 1 / 8 ∧
      ¬ ∃ C : ℝ, ∀ ε > (0 : ℝ),
        (∫ x in Icc (-2 : ℝ) 3, |ρ₀ x - rhoBar₀ x|) ≤ ε →
          (∀ x ∈ Icc (-2 : ℝ) 3, |ρ₀ x - rhoBar₀ x| ≤ ε) → |z 1 - zBar 1| ≤ C * √ε := by
  intro w ρ₀ rhoBar₀ ρ rhoBar z zBar
  have hw_lip : LipschitzWith 1 w := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, w]
    exact le_of_eq (by rw [← abs_neg]; ring_nf)
  have hbv₀ : BoundedVariationOn ρ₀ univ :=
    (monotone_const.monotoneOn univ).boundedVariationOn (C := 1) fun _ _ ↦ by norm_num [ρ₀]
  have hmono_bar : Monotone rhoBar₀ := fun x y hxy ↦ by
    dsimp [rhoBar₀]; split_ifs with h1 h2
    · exact le_rfl
    · norm_num
    · linarith
    · exact le_rfl
  have hbv_bar : BoundedVariationOn rhoBar₀ univ :=
    (hmono_bar.monotoneOn univ).boundedVariationOn (C := 1) fun x _ ↦ by
      dsimp [rhoBar₀]; split_ifs <;> norm_num
  have hsh := (greenshields_compressive_shock_entropy 6
    (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) (by norm_num : (3 / 4 : ℝ) ∈ Icc 0 1) (by norm_num)).2
  have hbar_eq : (fun t x : ℝ ↦ if x < 6 + (1 - 1 / 2 - 3 / 4) * t then (1 / 2 : ℝ) else 3 / 4) =
      rhoBar := by ext t x; dsimp [rhoBar]; ring_nf
  rw [hbar_eq] at hsh
  have hagree : ∀ x ∈ Icc (-2 : ℝ) 3, ρ₀ x = rhoBar₀ x := fun x hx ↦ by
    dsimp [ρ₀, rhoBar₀]; rw [ite_eq_left_iff.mpr fun h ↦ (h (by linarith [hx.2])).elim]
  have hint0 : ∫ x in Icc (-2 : ℝ) 3, |ρ₀ x - rhoBar₀ x| = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc
      (fun x hx ↦ show |ρ₀ x - rhoBar₀ x| = (0 : ℝ) by simp [hagree x hx]), integral_zero]
  have hz : IsFilippovTrajectoryOn (w ∘ clampUnit) ρ (1 / 2) 1 10 z :=
    isFilippovTrajectoryOn_of_hasDerivAt_Ioo (by norm_num) (by norm_num [z])
      (by fun_prop) continuousOn_const
      (fun t _ ↦ by
        simpa [z] using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (1 / 2 : ℝ)
          |>.const_add (10 : ℝ))
      (fun t _ ↦ by
        rw [filippovVelSet_apply, essRightTrace_const, essLeftTrace_const,
          ODE.filippovInterval_self, mem_singleton_iff, Function.comp_apply,
          clampUnit_eq_self (by norm_num)]
        norm_num [w])
  have hz_bar : IsFilippovTrajectoryOn (w ∘ clampUnit) rhoBar (1 / 2) 1 10 zBar :=
    isFilippovTrajectoryOn_of_hasDerivAt_Ioo (by norm_num) (by norm_num [zBar])
      (by fun_prop) continuousOn_const
      (fun t _ ↦ by
        simpa [zBar] using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (1 / 4 : ℝ)
          |>.const_add (10 : ℝ))
      (fun t ht ↦ by
        have hgt : 6 - (1 / 4) * t < zBar t := by dsimp [zBar]; linarith [ht.1]
        have htr := essTraces_step (6 - (1 / 4) * t) (1 / 2) (3 / 4) (zBar t)
        have hL : essLeftTrace (rhoBar t) (zBar t) = 3 / 4 := by
          change essLeftTrace (fun y ↦ if y < 6 - (1 / 4) * t then 1 / 2 else 3 / 4) (zBar t) =
            3 / 4
          rw [htr.1, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim]
        have hR : essRightTrace (rhoBar t) (zBar t) = 3 / 4 := by
          change essRightTrace (fun y ↦ if y < 6 - (1 / 4) * t then 1 / 2 else 3 / 4) (zBar t) =
            3 / 4
          rw [htr.2, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim]
        rw [filippovVelSet_apply, hR, hL, ODE.filippovInterval_self, mem_singleton_iff,
          Function.comp_apply, clampUnit_eq_self (by norm_num)]
        norm_num [w])
  have hdiff : |z 1 - zBar 1| = 1 / 8 := by dsimp [z, zBar]; norm_num
  refine ⟨isTrafficSpeed_greenshields, hw_lip, hbv₀, hbv_bar,
    fun x ↦ ⟨by norm_num [ρ₀], by dsimp [rhoBar₀]; split_ifs <;> norm_num⟩,
    TauCeti.PDE.isKruzkovEntropySolution1D_const _ (1 / 2), hsh, hagree, hint0,
    hz, hz_bar, hdiff, ?_⟩
  rintro ⟨C, hC⟩
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let ε : ℝ := (1 / (16 * M)) ^ 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hbd := hC ε hε_pos (by rw [hint0]; exact hε_pos.le)
    (fun x hx ↦ by simp [hagree x hx, hε_pos.le])
  have hsq : √ε = 1 / (16 * M) := Real.sqrt_sq (by positivity)
  have hle : C * √ε ≤ 1 / 16 := by
    rw [hsq]
    have hCM : C ≤ M := le_max_left C 1
    have h1 := mul_le_mul_of_nonneg_right hCM (by positivity : 0 ≤ 1 / (16 * M))
    have h2 : M * (1 / (16 * M)) = 1 / 16 := by field_simp [hM_pos.ne']
    linarith
  rw [hdiff] at hbd
  linarith [hbd, hle]

/-! ### Section 4: Pre-Crossing Riemann and Flux-Rate Constant Discrepancies -/

private lemma totalVariationOn_step_quarter_half :
    TauCeti.totalVariationOn volume (⊤ : TopologicalSpace.Opens ℝ)
        (fun x : ℝ ↦ if x < 0 then (1 / 4 : ℝ) else 1 / 2) =
      ENNReal.ofReal (1 / 4) := by
  let u : ℝ → ℝ := fun x ↦ if x < 0 then 1 / 4 else 1 / 2
  have hpair : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      ∫ x : ℝ, TestFunction.divergenceCLM φ x * u x = -(1 / 4 : ℝ) * φ 0 := by
    intro φ
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let R' : ℝ := max R 0 + 1
    have hR'_pos : 0 < R' := by dsimp [R']; positivity
    have hts : tsupport φ ⊆ Ioo (-R') R' := fun x hx ↦ by
      have hx' := hR hx
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx'
      exact abs_lt.mp (hx'.trans_lt (by dsimp [R']; linarith [le_max_left R 0]))
    have hφ_zero : ∀ x ∉ Ioo (-R') R', φ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hts hm)
    have hdφ_zero : ∀ x ∉ Ioo (-R') R', deriv φ x = 0 := fun x hx ↦ by
      have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hts hm)
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
    have hdφ_cont : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
    have hderiv : ∀ x : ℝ, HasDerivAt (φ : ℝ → ℝ) (deriv φ x) x := fun x ↦
      (hφ1.differentiable one_ne_zero x).hasDerivAt
    have hsupp_eq : ∫ x : ℝ, TestFunction.divergenceCLM φ x * u x =
        ∫ x in (-R')..R', deriv φ x * u x := by
      simp_rw [TestFunction.divergenceCLM_apply_eq_deriv]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-R') R') fun x hx ↦ by
        have hx' : x ∉ Ioo (-R') R' := fun hm ↦ hx ⟨hm.1, hm.2.le⟩
        simp [hdφ_zero x hx'], intervalIntegral.integral_of_le (by linarith)]
    have hi1 : IntervalIntegrable (fun x ↦ deriv φ x * u x) volume (-R') 0 :=
      ((hdφ_cont.mul (continuous_const : Continuous fun _ : ℝ ↦ (1 / 4 : ℝ))).intervalIntegrable
        (-R') 0).congr_ae <| by
        filter_upwards [ae_restrict_mem measurableSet_uIoc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with x hx hx0
        rw [uIoc_of_le (by linarith)] at hx
        simp [u, lt_of_le_of_ne hx.2 hx0]
    have hi2 : IntervalIntegrable (fun x ↦ deriv φ x * u x) volume 0 R' :=
      ((hdφ_cont.mul (continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ))).intervalIntegrable
        0 R').congr_ae <| by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
        rw [uIoc_of_le hR'_pos.le] at hx
        simp [u, not_lt.mpr hx.1.le]
    have hint1 : ∫ x in (-R')..0, deriv φ x * u x = φ 0 * (1 / 4) := by
      have hcongr : ∫ x in (-R')..0, deriv φ x * u x =
          ∫ x in (-R')..0, deriv φ x * (1 / 4) :=
        intervalIntegral.integral_congr_ae <| by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx0 hx
          rw [uIoc_of_le (by linarith)] at hx
          simp [u, lt_of_le_of_ne hx.2 hx0]
      rw [hcongr, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
          (hdφ_cont.intervalIntegrable _ _),
        hφ_zero (-R') (by simp), sub_zero]
    have hint2 : ∫ x in 0..R', deriv φ x * u x = (-φ 0) * (1 / 2) := by
      have hcongr : ∫ x in 0..R', deriv φ x * u x = ∫ x in 0..R', deriv φ x * (1 / 2) :=
        intervalIntegral.integral_congr_ae <| ae_of_all _ fun x hx ↦ by
          rw [uIoc_of_le hR'_pos.le] at hx
          simp [u, not_lt.mpr hx.1.le]
      rw [hcongr, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
          (hdφ_cont.intervalIntegrable _ _),
        hφ_zero R' (by simp), zero_sub]
    rw [hsupp_eq, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2]
    ring
  have hle : TauCeti.totalVariationOn volume ⊤ u ≤ ENNReal.ofReal (1 / 4) := by
    refine TauCeti.totalVariationOn_le_iff.mpr fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [hpair φ]
    have h0 : |φ 0| ≤ 1 := by simpa [Real.norm_eq_abs] using hφ 0
    linarith [(abs_le.mp h0).1]
  have hge : ENNReal.ofReal (1 / 4) ≤ TauCeti.totalVariationOn volume ⊤ u := by
    let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let φ₀ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤ :=
      ⟨-b, b.contDiff.neg, b.hasCompactSupport.neg, fun _ _ ↦ trivial⟩
    have hφ₀_bd : ∀ x : ℝ, ‖φ₀ x‖ ≤ 1 := fun x ↦ by
      change |-(b x : ℝ)| ≤ 1
      rw [abs_neg, abs_of_nonneg b.nonneg]
      exact b.le_one
    have hφ₀_at0 : φ₀ 0 = -1 := by
      change -(b 0 : ℝ) = -1
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
    have h1 := TauCeti.ofReal_integral_le_totalVariationOn (μ := volume) (u := u) φ₀ hφ₀_bd
    rw [hpair φ₀, hφ₀_at0] at h1
    simpa using h1
  exact le_antisymm hle hge

private lemma isKruzkovEntropySolution1D_scaled_greenshields_step {c : ℝ} (hc : 0 < c)
    (a : ℝ) {uL uR : ℝ} (huL : uL ∈ Icc (0 : ℝ) 1) (huR : uR ∈ Icc (0 : ℝ) 1)
    (hLR : uL < uR) :
    let w : ℝ → ℝ := fun s ↦ c * (1 - clampUnit s)
    TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w) (fun x ↦ if x < a then uL else uR)
      (fun t x ↦ if x < a + (c * (1 - uL - uR)) * t then uL else uR) := by
  intro w
  let f : ℝ → ℝ := trafficFlux w
  have hf_eq : ∀ s ∈ Icc (0 : ℝ) 1, f s = c * (s * (1 - s)) := fun s hs ↦ by
    simp [f, w, trafficFlux_apply, clampUnit_eq_self hs]; ring
  have hrh : SatisfiesRankineHugoniot f (c * (1 - uL - uR)) uL uR := by
    rw [satisfiesRankineHugoniot_iff, smul_eq_mul, hf_eq uL huL, hf_eq uR huR]; ring
  have hol : SatisfiesOleinikChordCondition f (c * (1 - uL - uR)) uL uR := by
    rw [satisfiesOleinikChordCondition_iff]
    intro k hk; rcases hk with ⟨hLk, hkR⟩ | ⟨hRk, hkL⟩
    · have hkI : k ∈ Icc (0 : ℝ) 1 := ⟨huL.1.trans hLk.le, hkR.le.trans huR.2⟩
      have h1 : (f uR - f k) / (uR - k) = c * (1 - uR - k) := by
        have hne : uR - k ≠ 0 := sub_ne_zero.mpr hkR.ne'
        rw [hf_eq uR huR, hf_eq k hkI]; field_simp [hne]; ring
      have h2 : (f uL - f k) / (uL - k) = c * (1 - uL - k) := by
        have hne : uL - k ≠ 0 := sub_ne_zero.mpr hLk.ne
        rw [hf_eq uL huL, hf_eq k hkI]; field_simp [hne]; ring
      rw [h1, h2]
      exact ⟨mul_le_mul_of_nonneg_left (by linarith) hc.le,
        mul_le_mul_of_nonneg_left (by linarith) hc.le⟩
    · linarith
  have hf_eq_fn : f = fun s ↦ s * (c * (1 - clampUnit s)) := funext fun s ↦ by
    simp [f, w, trafficFlux_apply]
  have hf_cont : Continuous f := by
    rw [hf_eq_fn]
    exact continuous_id.mul
      (continuous_const.mul (continuous_const.sub lipschitzWith_clampUnit.continuous))
  exact isKruzkovEntropySolution1D_shiftedStep hf_cont a hrh hol

/-- Before both particles cross their respective shocks (`t = 1 / 2 < min τ τBar`), two
stationary compressive Greenshields Riemann shocks at `a = 1` and `aBar = 2` with identical
states `ρL = 1 / 4`, `ρR = 3 / 4`, speed `w(ρ) = 1 - ρ`, and initial positions `z₀ = z₀Bar = 0`
give identical trajectories `z(1 / 2) = zBar(1 / 2) = 3 / 8` (`zBar(1 / 2) - z(1 / 2) = 0`),
refuting the post-crossing Riemann difference formula `RHS = 2 / 3` at `t = 1 / 2 > 0`. -/
theorem erratum_perturbed_riemann_before_crossing :
    let w : ℝ → ℝ := fun ρ ↦ 1 - ρ
    let wBar : ℝ → ℝ := fun ρ ↦ 1 - ρ
    let ρL : ℝ := 1 / 4
    let ρR : ℝ := 3 / 4
    let ρLBar : ℝ := 1 / 4
    let ρRBar : ℝ := 3 / 4
    let a : ℝ := 1
    let aBar : ℝ := 2
    let t₀ : ℝ := 0
    let T : ℝ := 2
    let z₀ : ℝ := 0
    let z₀Bar : ℝ := 0
    let t : ℝ := 1 / 2
    let s : ℝ := rankineHugoniotSpeed (trafficFlux (w ∘ clampUnit)) ρL ρR
    let ρ₀ : ℝ → ℝ := fun x ↦ if x < a then ρL else ρR
    let ρBar₀ : ℝ → ℝ := fun x ↦ if x < aBar then ρLBar else ρRBar
    let ρ : ℝ → ℝ → ℝ := fun t x ↦ if x < a + s * t then ρL else ρR
    let ρBar : ℝ → ℝ → ℝ := fun t x ↦ if x < aBar + s * t then ρLBar else ρRBar
    let z : ℝ → ℝ := riemannShockTrajectory w ρL ρR a t₀ z₀
    let zBar : ℝ → ℝ := riemannShockTrajectory wBar ρLBar ρRBar aBar t₀ z₀Bar
    let rhs : ℝ :=
      (wBar ρRBar - w ρR) * (t - t₀) +
        ((ρRBar - ρLBar) / ρRBar) * (aBar - z₀Bar) -
        ((ρR - ρL) / ρR) * (a - z₀) + (z₀Bar - z₀)
    IsTrafficSpeed w ∧
      IsTrafficSpeed wBar ∧
      StrictConcaveOn ℝ (Icc 0 1) (trafficFlux (w ∘ clampUnit)) ∧
      s = 0 ∧
      z₀ < a ∧
      z₀Bar < aBar ∧
      t₀ < t ∧
      t < T ∧
      TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux (w ∘ clampUnit)) ρ₀ ρ ∧
      TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux (wBar ∘ clampUnit)) ρBar₀ ρBar ∧
      IsFilippovTrajectoryOn (w ∘ clampUnit) ρ t₀ T z₀ z ∧
      IsFilippovTrajectoryOn (wBar ∘ clampUnit) ρBar t₀ T z₀Bar zBar ∧
      zBar t - z t = 0 ∧
      rhs = 2 / 3 ∧
      zBar t - z t ≠ rhs := by
  intro w wBar ρL ρR ρLBar ρRBar a aBar t₀ T z₀ z₀Bar t s ρ₀ ρBar₀ ρ ρBar z zBar rhs
  have hs0 : s = 0 := by
    dsimp only [s]
    rw [rankineHugoniotSpeed_apply, trafficFlux_apply, trafficFlux_apply, Function.comp_apply,
      Function.comp_apply, clampUnit_eq_self (by norm_num [ρL]),
      clampUnit_eq_self (by norm_num [ρR])]
    norm_num [w, ρL, ρR]
  have hf_conc : StrictConcaveOn ℝ (Icc 0 1) (trafficFlux (w ∘ clampUnit)) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy hxy c d hc hd hcd ↦ ?_⟩
    have hmid : c * x + d * y ∈ Icc (0 : ℝ) 1 := by
      simpa only [smul_eq_mul] using (convex_Icc (0 : ℝ) 1) hx hy hc.le hd.le hcd
    have hsq : 0 < c * d * (x - y) ^ 2 :=
      mul_pos (mul_pos hc hd) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hd' : d = 1 - c := by linarith
    simp only [smul_eq_mul, trafficFlux_apply, Function.comp_apply, clampUnit_eq_self hx,
      clampUnit_eq_self hy, clampUnit_eq_self hmid]
    dsimp [w]
    have hid : c * (x * (1 - x)) + d * (y * (1 - y)) + c * d * (x - y) ^ 2 =
        (c * x + d * y) * (1 - (c * x + d * y)) := by rw [hd']; ring
    linarith
  have hsh1 := (greenshields_compressive_shock_entropy a
    (by norm_num [ρL] : ρL ∈ Icc 0 1) (by norm_num [ρR] : ρR ∈ Icc 0 1) (by norm_num)).2
  have hsh2 := (greenshields_compressive_shock_entropy aBar
    (by norm_num [ρLBar] : ρLBar ∈ Icc 0 1) (by norm_num [ρRBar] : ρRBar ∈ Icc 0 1)
    (by norm_num)).2
  have hρ_eq : (fun t x : ℝ ↦ if x < a + (1 - ρL - ρR) * t then ρL else ρR) = ρ := by
    ext u x; dsimp [ρ]; rw [hs0]; norm_num [ρL, ρR]
  have hρBar_eq :
      (fun t x : ℝ ↦ if x < aBar + (1 - ρLBar - ρRBar) * t then ρLBar else ρRBar) = ρBar := by
    ext u x; dsimp [ρBar]; rw [hs0]; norm_num [ρLBar, ρRBar]
  rw [hρ_eq] at hsh1
  rw [hρBar_eq] at hsh2
  have hw_anti : StrictAntiOn (w ∘ clampUnit) (Icc 0 1) := fun x hx y hy hxy ↦ by
    simp only [Function.comp_apply, clampUnit_eq_self hx, clampUnit_eq_self hy, w]; linarith
  have hz_eq : riemannShockTrajectory (w ∘ clampUnit) ρL ρR a t₀ z₀ = z := by
    ext u
    simp only [z, riemannShockTrajectory_apply, rankineHugoniotSpeed_apply, trafficFlux_apply,
      Function.comp_apply, clampUnit_eq_self (by norm_num [ρL] : ρL ∈ Icc (0 : ℝ) 1),
      clampUnit_eq_self (by norm_num [ρR] : ρR ∈ Icc (0 : ℝ) 1)]
  have hzBar_eq : riemannShockTrajectory (wBar ∘ clampUnit) ρLBar ρRBar aBar t₀ z₀Bar = zBar := by
    ext u
    simp only [zBar, riemannShockTrajectory_apply, rankineHugoniotSpeed_apply, trafficFlux_apply,
      Function.comp_apply, clampUnit_eq_self (by norm_num [ρLBar] : ρLBar ∈ Icc (0 : ℝ) 1),
      clampUnit_eq_self (by norm_num [ρRBar] : ρRBar ∈ Icc (0 : ℝ) 1)]
  have hfil1 : IsFilippovTrajectoryOn (w ∘ clampUnit) ρ t₀ T z₀ z := by
    have h := riemannShockTrajectory_isFilippovTrajectoryOn hw_anti
      (by norm_num [ρL] : ρL ∈ Ioc 0 1) (by norm_num [ρR] : ρR ∈ Ioc 0 1)
      (by norm_num [ρL, ρR]) (by norm_num [z₀, a] : z₀ < a) (by norm_num [t₀, T] : t₀ < T)
    rw [hz_eq] at h
    simpa [ρ, s, t₀] using h
  have hfil2 : IsFilippovTrajectoryOn (wBar ∘ clampUnit) ρBar t₀ T z₀Bar zBar := by
    have h := riemannShockTrajectory_isFilippovTrajectoryOn hw_anti
      (by norm_num [ρLBar] : ρLBar ∈ Ioc 0 1) (by norm_num [ρRBar] : ρRBar ∈ Ioc 0 1)
      (by norm_num [ρLBar, ρRBar]) (by norm_num [z₀Bar, aBar] : z₀Bar < aBar)
      (by norm_num [t₀, T] : t₀ < T)
    rw [hzBar_eq] at h
    simpa [ρBar, s, wBar, w, t₀] using h
  have hz_half : z t = 3 / 8 := by
    dsimp only [z]; rw [riemannShockTrajectory_apply, rankineHugoniotSpeed_apply,
      trafficFlux_apply, trafficFlux_apply]
    norm_num [w, ρL, ρR, a, t₀, z₀, t]
  have hzBar_half : zBar t = 3 / 8 := by
    dsimp only [zBar]; rw [riemannShockTrajectory_apply, rankineHugoniotSpeed_apply,
      trafficFlux_apply, trafficFlux_apply]
    norm_num [wBar, ρLBar, ρRBar, aBar, t₀, z₀Bar, t]
  have hdiff0 : zBar t - z t = 0 := by rw [hzBar_half, hz_half]; ring
  have hrhs : rhs = 2 / 3 := by dsimp [rhs]; norm_num [w, wBar, ρL, ρR, ρLBar, ρRBar, a, aBar]
  exact ⟨isTrafficSpeed_greenshields, isTrafficSpeed_greenshields, hf_conc, hs0,
    by norm_num [z₀, a], by norm_num [z₀Bar, aBar], by norm_num [t₀, t], by norm_num [t, T],
    hsh1, hsh2, hfil1, hfil2, hdiff0, hrhs, by rw [hdiff0, hrhs]; norm_num⟩

/-- For Greenshields speed `w(ρ) = 1 - ρ` (`‖w‖ = 1`), perturbed speed `wBar = (1 - ε) • w` with
`ε = 1 / 10000` (`‖w - wBar‖ = ε`), step initial density `ρ₀(x) = 1 / 4` (`x < 0`), `1 / 2`
(`x ≥ 0`) with `m_ρ = 1 / 4` and `TV(ρ₀) = 1 / 4`, and time window `[t₀, T] = [40000, 40001]` from
`x₀ = 9999 + 1 / 2`, the trajectory separation satisfies `|z T - zBar T| > 1 / 4 > 21 / 100`,
refuting the literal horizon-independent constant
`C_w = 1 + 2 * (T - t₀) * (1 + 2 / m_ρ) * ‖w‖ + (2 / m_ρ) * TV(ρ₀) = 21`. -/
theorem erratum_rate_flux_literal_constant_fails :
    let ε : ℝ := 1 / 10000
    let ρ₀ : ℝ → ℝ := fun x ↦ if x < 0 then 1 / 4 else 1 / 2
    let m_ρ : ℝ := 1 / 4
    let t₀ : ℝ := 40000
    let T : ℝ := 40001
    let x₀ : ℝ := 9999 + 1 / 2
    let ρ : ℝ → ℝ → ℝ := fun t x ↦ if x < (1 / 4) * t then 1 / 4 else 1 / 2
    let ρBar : ℝ → ℝ → ℝ := fun t x ↦ if x < ((1 - ε) / 4) * t then 1 / 4 else 1 / 2
    let z : ℝ → ℝ := fun t ↦ x₀ + (3 / 4) * (t - t₀)
    let zBar : ℝ → ℝ := fun t ↦ x₀ + ((1 - ε) / 2) * (t - t₀)
    0 < ε ∧ 0 < m_ρ ∧ m_ρ < 1 ∧ 0 < t₀ ∧ t₀ < T ∧
      BoundedVariationOn ρ₀ univ ∧
      TauCeti.totalVariationOn volume ⊤ ρ₀ = ENNReal.ofReal (1 / 4) ∧
      (∀ x, ρ₀ x ∈ Icc m_ρ 1) ∧
      ∃ w wBar : AnchoredLipUnit,
        (∀ s : Icc (0 : ℝ) 1, w s = 1 - (s : ℝ)) ∧
        wBar = (1 - ε) • w ∧
        w ∈ TrafficLambdaSet ∧
        wBar ∈ TrafficLambdaSet ∧
        ‖w‖ = 1 ∧
        ‖w - wBar‖ = ε ∧
        TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w.extFn) ρ₀ ρ ∧
        TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux wBar.extFn) ρ₀ ρBar ∧
        IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z ∧
        IsFilippovTrajectoryOn wBar.extFn ρBar t₀ T x₀ zBar ∧
        let C_w : ℝ :=
          1 + 2 * (T - t₀) * (1 + 2 / m_ρ) * ‖w‖ +
            (2 / m_ρ) * (TauCeti.totalVariationOn volume ⊤ ρ₀).toReal
        C_w = 21 ∧
          C_w * √ε = 21 / 100 ∧
          1 / 4 < |z T - zBar T| ∧
          C_w * √ε < |z T - zBar T| := by
  intro ε ρ₀ m_ρ t₀ T x₀ ρ ρBar z zBar
  have hmono : Monotone ρ₀ := fun x y hxy ↦ by
    dsimp [ρ₀]; split_ifs with h1 h2
    · exact le_rfl
    · norm_num
    · linarith
    · exact le_rfl
  have hbv : BoundedVariationOn ρ₀ univ :=
    (hmono.monotoneOn univ).boundedVariationOn (C := 1) fun x _ ↦ by
      dsimp [ρ₀]; split_ifs <;> norm_num
  have htv : TauCeti.totalVariationOn volume ⊤ ρ₀ = ENNReal.ofReal (1 / 4) :=
    totalVariationOn_step_quarter_half
  have hmem : ∀ x, ρ₀ x ∈ Icc m_ρ 1 := fun x ↦ by
    dsimp [ρ₀, m_ρ]; split_ifs <;> norm_num
  let w : AnchoredLipUnit := ⟨fun s ↦ 1 - (s : ℝ), by simp, 1,
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq]
      exact le_of_eq (by rw [← abs_neg]; ring_nf)⟩
  let wBar : AnchoredLipUnit := (1 - ε) • w
  have hw_eval : ∀ s : Icc (0 : ℝ) 1, w s = 1 - (s : ℝ) := fun _ ↦ rfl
  have hw_mem : w ∈ TrafficLambdaSet := mem_trafficLambdaSet_iff.mpr fun x y hxy ↦ by
    dsimp [w]; linarith [show (x : ℝ) < (y : ℝ) from hxy]
  have hwBar_mem : wBar ∈ TrafficLambdaSet := mem_trafficLambdaSet_iff.mpr fun x y hxy ↦ by
    dsimp [wBar, w]
    exact mul_lt_mul_of_pos_left (by linarith [show (x : ℝ) < (y : ℝ) from hxy])
      (by norm_num [ε] : (0 : ℝ) < 1 - ε)
  have hw_norm : ‖w‖ = 1 := by
    refine le_antisymm (AnchoredLipUnit.norm_le_iff.mpr fun x y ↦ ?_) ?_
    · dsimp [w]; rw [one_mul]; exact le_of_eq (by rw [← abs_neg]; ring_nf)
    · have h01 := w.abs_sub_le_norm_mul 0 1
      dsimp [w] at h01
      norm_num at h01
      exact h01
  have hw_diff : ‖w - wBar‖ = ε := by
    have hsub : w - wBar = ε • w := by
      ext s; simp only [AnchoredLipUnit.sub_apply, AnchoredLipUnit.smul_apply, wBar]; ring
    rw [hsub, norm_smul, hw_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num [ε])]
  have hw_ext : w.extFn = fun s ↦ 1 * (1 - clampUnit s) := funext fun s ↦ by
    rw [AnchoredLipUnit.extFn_apply]; dsimp [w]; ring
  have hwBar_ext : wBar.extFn = fun s ↦ (1 - ε) * (1 - clampUnit s) := funext fun s ↦ by
    rw [AnchoredLipUnit.extFn_apply]; dsimp [wBar, w]; rfl
  have hkr1 : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w.extFn) ρ₀ ρ := by
    have h := isKruzkovEntropySolution1D_scaled_greenshields_step zero_lt_one 0
      (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) (by norm_num)
    have hρ_eq :
        (fun t x : ℝ ↦
            if x < 0 + (1 * (1 - 1 / 4 - 1 / 2)) * t then (1 / 4 : ℝ) else 1 / 2) =
          ρ := by
      ext t x; dsimp [ρ]; ring_nf
    rw [← hw_ext, hρ_eq] at h
    exact h
  have hkr2 : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux wBar.extFn) ρ₀ ρBar := by
    have h := isKruzkovEntropySolution1D_scaled_greenshields_step
      (by norm_num [ε] : (0 : ℝ) < 1 - ε) 0
      (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) (by norm_num)
    have hρBar_eq :
        (fun t x : ℝ ↦
            if x < 0 + ((1 - ε) * (1 - 1 / 4 - 1 / 2)) * t then (1 / 4 : ℝ) else 1 / 2) =
          ρBar := by
      ext t x; dsimp [ρBar]; ring_nf
    rw [← hwBar_ext, hρBar_eq] at h
    exact h
  have hz : IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z :=
    isFilippovTrajectoryOn_of_hasDerivAt_Ioo (by norm_num [t₀, T]) (by norm_num [z, t₀, x₀])
      (by fun_prop) continuousOn_const
      (fun t _ ↦ by
        simpa [z] using ((hasDerivAt_id t).sub_const t₀).const_mul (3 / 4 : ℝ) |>.const_add x₀)
      (fun t ht ↦ by
        have hlt : z t < (1 / 4) * t := by dsimp [z, t₀, x₀]; linarith [ht.2]
        have htr := essTraces_step ((1 / 4) * t) (1 / 4) (1 / 2) (z t)
        have hL : essLeftTrace (ρ t) (z t) = 1 / 4 := by
          change essLeftTrace (fun y ↦ if y < (1 / 4) * t then 1 / 4 else 1 / 2) (z t) = 1 / 4
          rw [htr.1, ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
        have hR : essRightTrace (ρ t) (z t) = 1 / 4 := by
          change essRightTrace (fun y ↦ if y < (1 / 4) * t then 1 / 4 else 1 / 2) (z t) = 1 / 4
          rw [htr.2, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
        rw [filippovVelSet_apply, hR, hL, ODE.filippovInterval_self, mem_singleton_iff, hw_ext]
        dsimp only
        rw [clampUnit_eq_self (by norm_num)]
        norm_num)
  have hzBar : IsFilippovTrajectoryOn wBar.extFn ρBar t₀ T x₀ zBar :=
    isFilippovTrajectoryOn_of_hasDerivAt_Ioo (by norm_num [t₀, T]) (by norm_num [zBar, t₀, x₀])
      (by fun_prop) continuousOn_const
      (fun t _ ↦ by
        simpa [zBar] using
          ((hasDerivAt_id t).sub_const t₀).const_mul ((1 - ε) / 2) |>.const_add x₀)
      (fun t ht ↦ by
        have hgt : ((1 - ε) / 4) * t < zBar t := by
          dsimp [zBar, t₀, x₀, ε]; linarith [ht.1]
        have htr := essTraces_step (((1 - ε) / 4) * t) (1 / 4) (1 / 2) (zBar t)
        have hL : essLeftTrace (ρBar t) (zBar t) = 1 / 2 := by
          change essLeftTrace
            (fun y ↦ if y < ((1 - ε) / 4) * t then 1 / 4 else 1 / 2) (zBar t) = 1 / 2
          rw [htr.1, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim]
        have hR : essRightTrace (ρBar t) (zBar t) = 1 / 2 := by
          change essRightTrace
            (fun y ↦ if y < ((1 - ε) / 4) * t then 1 / 4 else 1 / 2) (zBar t) = 1 / 2
          rw [htr.2, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim]
        rw [filippovVelSet_apply, hR, hL, ODE.filippovInterval_self, mem_singleton_iff, hwBar_ext]
        dsimp only
        rw [clampUnit_eq_self (by norm_num)]
        ring)
  refine ⟨by norm_num [ε], by norm_num [m_ρ], by norm_num [m_ρ], by norm_num [t₀],
    by norm_num [t₀, T], hbv, htv, hmem, w, wBar, hw_eval, rfl, hw_mem, hwBar_mem, hw_norm,
    hw_diff, hkr1, hkr2, hz, hzBar, ?_⟩
  intro C_w
  have hCw : C_w = 21 := by
    dsimp [C_w]
    rw [htv, ENNReal.toReal_ofReal (by norm_num), hw_norm]
    norm_num [t₀, T, m_ρ]
  have hsq : √ε = 1 / 100 := by
    rw [show ε = (1 / 100 : ℝ) ^ 2 by norm_num [ε], Real.sqrt_sq (by norm_num)]
  have hmul : C_w * √ε = 21 / 100 := by rw [hCw, hsq]; norm_num
  have hsep : 1 / 4 < |z T - zBar T| := by
    dsimp [z, zBar, x₀, t₀, T, ε]
    norm_num
  have hlt_cw : C_w * √ε < |z T - zBar T| := calc
    C_w * √ε = 21 / 100 := hmul
    _ < 1 / 4 := by norm_num
    _ < |z T - zBar T| := hsep
  exact ⟨hCw, hmul, hsep, hlt_cw⟩

end Papers.arxiv_2307_14536
