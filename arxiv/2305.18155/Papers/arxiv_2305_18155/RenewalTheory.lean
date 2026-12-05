module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.SupercriticalPole
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Key Renewal Theorem (`arXiv:2305.18155v1`)

Formalization of the unified continuous key renewal theorem used in Appendix Parts 5–6 of
Henkel and Stoimenov, *Dynamical symmetries in the non-equilibrium dynamics of the directed
spherical model* (`arXiv:2305.18155v1`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Unified key renewal theorem `renewal_limit_of_volterra` for nonnegative continuous solutions of
   `h(t) = a(t) + \int_0^t k(t - \tau) h(\tau)\,d\tau` with `\int_0^\infty k = 1` and finite first
   moment `\int_0^\infty u k(u)\,du < \infty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology ENNReal

section RenewalTheorem

private lemma setIntegral_Ioi_pos_of_pos_on' {a : ℝ} {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Set.Ioi a)) (hpos : ∀ t ∈ Set.Ioi a, 0 < φ t) :
    0 < ∫ t in Set.Ioi a, φ t :=
  (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hpos t ht).le) hφ).mpr <| by
    rw [Set.inter_eq_right.mpr fun t ht => (hpos t ht).ne', Real.volume_Ioi]; simp

private lemma tail_kernel_eq_sub {k : ℝ → ℝ} (hk_int : IntegrableOn k (Set.Ioi 0)) {u : ℝ}
    (hu : 0 ≤ u) :
    ∫ v in Set.Ioi u, k v = (∫ v in Set.Ioi (0 : ℝ), k v) - ∫ v in (0 : ℝ)..u, k v := by
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hk_int.mono_set Ioc_subset_Ioi_self) (hk_int.mono_set (Ioi_subset_Ioi hu))
  rw [Ioc_union_Ioi_eq_Ioi hu, ← intervalIntegral.integral_of_le hu] at hsplit
  exact eq_sub_of_add_eq' hsplit.symm

private lemma continuousOn_tail_kernel {k : ℝ → ℝ} (hk_cont : Continuous k)
    (hk_int : IntegrableOn k (Set.Ioi 0)) :
    ContinuousOn (fun u : ℝ => ∫ v in Set.Ioi u, k v) (Set.Ici 0) :=
  ((continuousOn_const :
      ContinuousOn (fun _ : ℝ => ∫ v in Set.Ioi (0 : ℝ), k v) (Set.Ici 0)).sub
    (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => hk_cont.intervalIntegrable a b) 0).continuousOn).congr
    fun _ hu => by dsimp only [Pi.sub_apply]; exact tail_kernel_eq_sub hk_int hu

private lemma renewal_tail_Fubini {h a k : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Ici 0))
    (ha_cont : Continuous a) (hk_cont : Continuous k) (hk_int : IntegrableOn k (Set.Ioi 0))
    (hk_one : ∫ u in Set.Ioi (0 : ℝ), k u = 1)
    (hvol : ∀ t : ℝ, 0 ≤ t → h t = a t + ∫ τ in (0 : ℝ)..t, k (t - τ) * h τ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, (∫ v in Set.Ioi (t - τ), k v) * h τ = ∫ τ in (0 : ℝ)..t, a τ := by
  let Kbar : ℝ → ℝ := fun u => ∫ v in Set.Ioi u, k v
  have hKbar_eq (u : ℝ) (hu : 0 ≤ u) : Kbar u = 1 - ∫ x in (0 : ℝ)..u, k x := by
    simpa [hk_one] using tail_kernel_eq_sub hk_int hu
  have hKbar_cont := continuousOn_tail_kernel hk_cont hk_int
  have hh_int : IntervalIntegrable h volume 0 t :=
    (hh_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have ha_int : IntervalIntegrable a volume 0 t := ha_cont.intervalIntegrable 0 t
  have hKbar_h_int : IntervalIntegrable (fun τ => Kbar (t - τ) * h τ) volume 0 t :=
    ((hKbar_cont.comp (continuous_const.sub continuous_id).continuousOn fun τ
      (hτ : τ ∈ Set.Icc 0 t) => sub_nonneg.mpr hτ.2).mul
      (hh_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let G : ℝ → ℝ → ℝ := fun s τ => if τ ≤ s then k (s - τ) * h τ else 0
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    have hc : ContinuousOn (fun z : ℝ × ℝ => k (z.1 - z.2) * h z.2)
        (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
      (hk_cont.comp (continuous_fst.sub continuous_snd)).continuousOn.mul
        (hh_cont.comp continuousOn_snd fun _ hz => hz.2.1)
    have hci : IntegrableOn (Set.indicator {z : ℝ × ℝ | z.2 ≤ z.1}
        (fun z => k (z.1 - z.2) * h z.2)) (Set.Ioc 0 t ×ˢ Set.Ioc 0 t) :=
      ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).indicator
        (measurableSet_le measurable_snd measurable_fst)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hci
    exact hci.congr (Eventually.of_forall fun z => by
      dsimp only [Function.uncurry, G]; by_cases hle : z.2 ≤ z.1 <;> simp [hle])
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hLHS : (∫ s : ℝ, ∫ τ : ℝ, G s τ ∂μ ∂μ) =
      (∫ s in (0 : ℝ)..t, h s) - ∫ s in (0 : ℝ)..t, a s := by
    rw [← intervalIntegral.integral_sub hh_int ha_int, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hsub : ∫ τ : ℝ, G s τ ∂μ = ∫ τ in (0 : ℝ)..s, k (s - τ) * h τ := by
      have h_ind : ∀ τ : ℝ, G s τ = (Set.Iic s).indicator (fun τ => k (s - τ) * h τ) τ :=
        fun τ => by simp only [G, Set.indicator_apply, Set.mem_Iic]
      simp_rw [h_ind, μ, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic,
        show Set.Iic s ∩ Set.Ioc 0 t = Set.Ioc 0 s from Set.ext fun τ =>
          ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hs.2⟩⟩,
        ← intervalIntegral.integral_of_le hs.1.le]
    rw [hsub]; linarith [hvol s hs.1.le]
  have hRHS : (∫ τ : ℝ, ∫ s : ℝ, G s τ ∂μ ∂μ) =
      (∫ τ in (0 : ℝ)..t, h τ) - ∫ τ in (0 : ℝ)..t, Kbar (t - τ) * h τ := by
    rw [← intervalIntegral.integral_sub hh_int hKbar_h_int, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    have h_ind : ∀ s : ℝ, G s τ = (Set.Ici τ).indicator (fun s => k (s - τ) * h τ) s :=
      fun s => by simp only [G, Set.indicator_apply, Set.mem_Ici]
    simp_rw [h_ind, μ, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      show Set.Ici τ ∩ Set.Ioc 0 t = Set.Icc τ t from Set.ext fun s =>
        ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hτ.1.trans_le h1, h2⟩⟩,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.2,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_right (fun u => k u) τ, sub_self,
      hKbar_eq (t - τ) (sub_nonneg.mpr hτ.2)]
    ring
  rw [hLHS, hRHS] at hswap
  change ∫ τ in (0 : ℝ)..t, Kbar (t - τ) * h τ = ∫ τ in (0 : ℝ)..t, a τ
  linarith

private lemma renewal_tail_tonelli {k : ℝ → ℝ} (hk_cont : Continuous k)
    (hk_pos : ∀ u : ℝ, 0 ≤ u → 0 < k u) (hk_int : IntegrableOn k (Set.Ioi 0))
    (hk1_int : IntegrableOn (fun u : ℝ => u * k u) (Set.Ioi 0)) :
    IntegrableOn (fun u : ℝ => ∫ v in Set.Ioi u, k v) (Set.Ioi 0) ∧
      (∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi u, k v) =
        ∫ u in Set.Ioi (0 : ℝ), u * k u := by
  let Kbar : ℝ → ℝ := fun u => ∫ v in Set.Ioi u, k v
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let Φ : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (if z.1 < z.2 then k z.2 else 0)
  have hΦ_meas : Measurable Φ := (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (hk_cont.measurable.comp measurable_snd) measurable_const).ennreal_ofReal
  have hswap := lintegral_prod_symm Φ hΦ_meas.aemeasurable (μ := μ) (ν := μ)
  have hLHS : ∫⁻ u : ℝ, (∫⁻ v : ℝ, Φ (u, v) ∂μ) ∂μ =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Kbar u) := by
    refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall
      fun u (hu : 0 < u) => ?_))
    have h_ind : (fun v : ℝ => Φ (u, v)) =
        (Set.Ioi u).indicator (fun v => ENNReal.ofReal (k v)) := by
      ext v; by_cases huv : u < v <;> simp [Φ, huv]
    change (∫⁻ v : ℝ, Φ (u, v) ∂μ) = ENNReal.ofReal (Kbar u)
    rw [h_ind, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi hu.le)]
    exact (ofReal_integral_eq_lintegral_ofReal (hk_int.mono_set (Set.Ioi_subset_Ioi hu.le))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv =>
        (hk_pos v (hu.le.trans hv.le)).le)).symm
  have hRHS : ∫⁻ v : ℝ, (∫⁻ u : ℝ, Φ (u, v) ∂μ) ∂μ =
      ENNReal.ofReal (∫ v in Set.Ioi (0 : ℝ), v * k v) := by
    have hinner : ∀ v ∈ Set.Ioi (0 : ℝ), ∫⁻ u : ℝ, Φ (u, v) ∂μ = ENNReal.ofReal (v * k v) :=
      fun v (hv : 0 < v) => by
        have h_ind : (fun u : ℝ => Φ (u, v)) =
            (Set.Iio v).indicator (fun _ => ENNReal.ofReal (k v)) := by
          ext u; by_cases huv : u < v <;> simp [Φ, huv]
        rw [h_ind, lintegral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio,
          show Set.Iio v ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 v from Set.ext fun _ => and_comm,
          lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, mul_comm,
          ← ENNReal.ofReal_mul hv.le]
    rw [lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hinner))]
    exact (ofReal_integral_eq_lintegral_ofReal hk1_int (ae_restrict_of_forall_mem measurableSet_Ioi
      fun v (hv : 0 < v) => mul_nonneg hv.le (hk_pos v hv.le).le)).symm
  have hswap' : ∫⁻ u, (∫⁻ v, Φ (u, v) ∂μ) ∂μ = ∫⁻ v, (∫⁻ u, Φ (u, v) ∂μ) ∂μ :=
    (lintegral_prod _ hΦ_meas.aemeasurable).symm.trans hswap
  rw [hLHS, hRHS] at hswap'
  have hKbar_cont := continuousOn_tail_kernel hk_cont hk_int
  have hKbar_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ Kbar u := fun u hu =>
    setIntegral_nonneg measurableSet_Ioi fun v hv => (hk_pos v (hu.le.trans hv.le)).le
  have hKbar_fin : HasFiniteIntegral Kbar (volume.restrict (Set.Ioi 0)) := by
    change ∫⁻ u in Set.Ioi (0 : ℝ), ‖Kbar u‖ₑ < ⊤
    rw [lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall
      fun u hu => by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hKbar_nn u hu)])), hswap']
    exact ENNReal.ofReal_lt_top
  have hKbar_int : IntegrableOn Kbar (Set.Ioi 0) :=
    ⟨(hKbar_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi, hKbar_fin⟩
  refine ⟨hKbar_int, (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi hKbar_nn)
    (setIntegral_nonneg measurableSet_Ioi fun v (hv : 0 < v) =>
      mul_nonneg hv.le (hk_pos v hv.le).le)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hKbar_int
    (ae_restrict_of_forall_mem measurableSet_Ioi hKbar_nn)]

private lemma renewal_bdd {h a k : ℝ → ℝ} {M : ℕ → ℝ} (hh_cont : ContinuousOn h (Set.Ici 0))
    (ha_cont : Continuous a) (hk_cont : Continuous k) (hh_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t)
    (ha_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ a t) (hk_pos : ∀ u : ℝ, 0 ≤ u → 0 < k u)
    (hvol : ∀ t : ℝ, 0 ≤ t → h t = a t + ∫ τ in (0 : ℝ)..t, k (t - τ) * h τ)
    (hk_one : ∫ u in Set.Ioi (0 : ℝ), k u = 1) (hk_int : IntegrableOn k (Set.Ioi 0))
    (ha_int : IntegrableOn a (Set.Ioi 0)) (ha_lim : Tendsto a atTop (𝓝 0))
    (hM_bd : ∀ m : ℕ, ∀ u ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), k u ≤ M m) (hM_sum : Summable M) :
    ∃ H_max > 0, ∀ t : ℝ, 0 ≤ t → h t ≤ H_max := by
  let Kbar : ℝ → ℝ := fun u => ∫ v in Set.Ioi u, k v
  have hK1_pos : 0 < Kbar 1 := setIntegral_Ioi_pos_of_pos_on' (hk_int.mono_set (Ioi_subset_Ioi
    zero_le_one)) fun v hv => hk_pos v (zero_le_one.trans hv.le)
  have hKbar_anti : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Kbar v ≤ Kbar u := fun u v hu huv => by
    have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hk_int.mono_set (Ioi_subset_Ioi hu)).mono_set Ioc_subset_Ioi_self)
      (hk_int.mono_set (Ioi_subset_Ioi (hu.trans huv)))
    rw [Ioc_union_Ioi_eq_Ioi huv] at hsplit
    linarith [(setIntegral_nonneg (s := Set.Ioc u v) (μ := volume) measurableSet_Ioc
      fun x hx => (hk_pos x (hu.trans hx.1.le)).le : 0 ≤ ∫ x in Set.Ioc u v, k x)]
  let A_tot : ℝ := ∫ τ in Set.Ioi (0 : ℝ), a τ
  have hA_tot_nn : 0 ≤ A_tot := setIntegral_nonneg measurableSet_Ioi fun τ hτ => ha_nn τ hτ.le
  let J_max : ℝ := A_tot / Kbar 1
  have hKbar_cont := continuousOn_tail_kernel hk_cont hk_int
  have hJ_unit : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d - c ≤ 1 → ∫ τ in c..d, h τ ≤ J_max :=
    fun c d hc hcd hdc => by
      have hh_int : IntervalIntegrable h volume c d := (hh_cont.mono fun τ
        (hτ : τ ∈ Set.Icc c d) => hc.trans hτ.1).intervalIntegrable_of_Icc hcd
      have hKb : ContinuousOn (fun τ => Kbar (d - τ) * h τ) (Set.Icc 0 d) :=
        (hKbar_cont.comp (continuous_const.sub continuous_id).continuousOn fun τ
          (hτ : τ ∈ Set.Icc 0 d) => sub_nonneg.mpr hτ.2).mul
          (hh_cont.mono Set.Icc_subset_Ici_self)
      have hK_le : Kbar 1 * ∫ τ in c..d, h τ ≤ ∫ τ in c..d, Kbar (d - τ) * h τ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hcd (hh_int.const_mul _)
          ((hKb.mono (Set.Icc_subset_Icc_left hc)).intervalIntegrable_of_Icc hcd) fun τ hτ => ?_
        exact mul_le_mul_of_nonneg_right (hKbar_anti (d - τ) 1 (sub_nonneg.mpr hτ.2)
          (by linarith [hτ.1])) (hh_nn τ (hc.trans hτ.1))
      have hsub : ∫ τ in c..d, Kbar (d - τ) * h τ ≤ ∫ τ in (0 : ℝ)..d, Kbar (d - τ) * h τ := by
        have hi0c : IntervalIntegrable (fun τ => Kbar (d - τ) * h τ) volume 0 c :=
          (hKb.mono (Set.Icc_subset_Icc_right hcd)).intervalIntegrable_of_Icc hc
        have hicd : IntervalIntegrable (fun τ => Kbar (d - τ) * h τ) volume c d :=
          (hKb.mono (Set.Icc_subset_Icc_left hc)).intervalIntegrable_of_Icc hcd
        rw [← intervalIntegral.integral_add_adjacent_intervals hi0c hicd]
        have h0c : 0 ≤ ∫ τ in (0 : ℝ)..c, Kbar (d - τ) * h τ :=
          intervalIntegral.integral_nonneg hc fun τ hτ => mul_nonneg (setIntegral_nonneg
            measurableSet_Ioi fun v hv => (hk_pos v ((by linarith [hτ.2] : 0 ≤ d - τ).trans
              hv.le)).le) (hh_nn τ hτ.1)
        linarith
      have htail := renewal_tail_Fubini hh_cont ha_cont hk_cont hk_int hk_one hvol (hc.trans hcd)
      have h_a_le : ∫ τ in (0 : ℝ)..d, a τ ≤ A_tot := by
        rw [intervalIntegral.integral_of_le (hc.trans hcd)]
        exact setIntegral_mono_set ha_int (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ =>
          ha_nn τ hτ.le) (ae_of_all _ fun _ hτ => hτ.1)
      rw [le_div_iff₀ hK1_pos]; linarith
  let h₀ : ℝ → ℝ := (Set.Ici 0).indicator h
  have hh₀_int_le {x y : ℝ} (hxy : x ≤ y) : IntervalIntegrable h₀ volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy,
      integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
    exact ((hh_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc (b := max y 0)).mono_set
      fun τ hτ => ⟨hτ.1, hτ.2.2.trans (le_max_left _ _)⟩
  have hh₀_int (a₁ b₁ : ℝ) : IntervalIntegrable h₀ volume a₁ b₁ :=
    (le_total a₁ b₁).elim hh₀_int_le fun h => (hh₀_int_le h).symm
  obtain ⟨Ra, hRa⟩ := eventually_atTop.mp (ha_lim.eventually (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr (le_max_right Ra 0)⟩
    (ha_cont.continuousOn : ContinuousOn a (Set.Icc 0 (max Ra 0)))
  let A_max : ℝ := max 1 (a s₀)
  have hA_max : ∀ t : ℝ, 0 ≤ t → a t ≤ A_max := fun t ht => by
    by_cases htr : t ≤ max Ra 0
    · exact (hs₀ ⟨ht, htr⟩).trans (le_max_right _ _)
    · have := hRa t ((le_max_left Ra 0).trans (not_le.mp htr).le)
      rw [Real.dist_eq, sub_zero, abs_lt] at this; exact this.2.le.trans (le_max_left _ _)
  let H_max : ℝ := A_max + (∑' m : ℕ, M m) * J_max
  have hM_nn : ∀ m : ℕ, 0 ≤ M m := fun m => (hk_pos m (Nat.cast_nonneg m)).le.trans
    (hM_bd m m (Set.left_mem_Icc.mpr (by linarith)))
  have hH_pos : 0 < H_max := by
    have hsum : 0 ≤ ∑' m : ℕ, M m := tsum_nonneg hM_nn
    have : 0 ≤ J_max := div_nonneg hA_tot_nn hK1_pos.le
    have : 1 ≤ A_max := le_max_left _ _; dsimp [H_max]; positivity
  refine ⟨H_max, hH_pos, fun t ht => ?_⟩
  rw [hvol t ht]
  let N : ℕ := Nat.floor t + 1
  have htN : t ≤ (N : ℝ) := by dsimp only [N]; push_cast; exact (Nat.lt_floor_add_one t).le
  have hk_h₀ (x y : ℝ) : IntervalIntegrable (fun u => k u * h₀ (t - u)) volume x y := by
    have hm (a₁ b₁ : ℝ) : IntervalIntegrable (fun s => k (t - s) * h₀ s) volume a₁ b₁ :=
      ((hh₀_int a₁ b₁).continuousOn_mul ((hk_cont.comp
        ((continuous_const (y := t)).sub continuous_id)).continuousOn)).congr fun _ _ => rfl
    have hsub : IntervalIntegrable (fun u => k u * h₀ (t - u)) volume
        (t - (t - x)) (t - (t - y)) :=
      ((hm (t - x) (t - y)).comp_sub_left t).congr fun u _ => by rw [sub_sub_cancel]
    rwa [sub_sub_cancel, sub_sub_cancel] at hsub
  have h1 : ∫ τ in (0 : ℝ)..t, k (t - τ) * h τ = ∫ u in (0 : ℝ)..t, k u * h₀ (t - u) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u => k u * h₀ (t - u))
      (a := 0) (b := t) t
    rw [sub_self, sub_zero] at hsub; rw [← hsub]
    exact intervalIntegral.integral_congr fun τ hτ => by
      rw [Set.uIcc_of_le ht] at hτ; dsimp only [h₀]; rw [sub_sub_cancel, Set.indicator_of_mem hτ.1]
  have h2 : ∫ u in (0 : ℝ)..t, k u * h₀ (t - u) ≤
      ∑ m ∈ Finset.range N, ∫ u in (m : ℝ)..((m : ℝ) + 1), k u * h₀ (t - u) := by
    have hsplit : ∫ u in (0 : ℝ)..(N : ℝ), k u * h₀ (t - u) =
        ∑ m ∈ Finset.range N, ∫ u in (m : ℝ)..((m : ℝ) + 1), k u * h₀ (t - u) := by
      simpa using (intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u => k u * h₀ (t - u)) (a := fun m : ℕ => (m : ℝ))
        fun m _ => by push_cast; exact hk_h₀ m (m + 1)).symm
    rw [← hsplit]
    refine intervalIntegral.integral_mono_interval le_rfl ht htN ?_ (hk_h₀ 0 N)
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall
      fun u (hu : u ∈ Set.Ioc (0 : ℝ) N) => mul_nonneg (hk_pos u hu.1.le).le
        (Set.indicator_nonneg (fun τ (hτ : 0 ≤ τ) => hh_nn τ hτ) _))
  have hblock (m : ℕ) : ∫ u in (m : ℝ)..((m : ℝ) + 1), k u * h₀ (t - u) ≤ M m * J_max := by
    have hle1 : ∫ u in (m : ℝ)..((m : ℝ) + 1), k u * h₀ (t - u) ≤
        M m * ∫ u in (m : ℝ)..((m : ℝ) + 1), h₀ (t - u) := by
      rw [← intervalIntegral.integral_const_mul]
      have hint := ((hh₀_int (t - (m : ℝ)) (t - ((m : ℝ) + 1))).comp_sub_left t).const_mul (M m)
      rw [sub_sub_cancel, sub_sub_cancel] at hint
      exact intervalIntegral.integral_mono_on (by linarith) (hk_h₀ m (m + 1)) hint fun u hu =>
        mul_le_mul_of_nonneg_right (hM_bd m u hu)
          (Set.indicator_nonneg (fun τ (hτ : 0 ≤ τ) => hh_nn τ hτ) _)
    have hle2 : ∫ u in (m : ℝ)..((m : ℝ) + 1), h₀ (t - u) ≤ J_max := by
      rw [intervalIntegral.integral_comp_sub_left h₀ t]
      let a₁ : ℝ := t - ((m : ℝ) + 1); let b₁ : ℝ := t - (m : ℝ)
      have hab : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
      change ∫ τ in a₁..b₁, h₀ τ ≤ J_max
      rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ici]
      by_cases hb0 : b₁ ≤ 0
      · have hnull : volume (Set.Ioc a₁ b₁ ∩ Set.Ici 0) = 0 := measure_mono_null (fun τ hτ =>
          Set.mem_singleton_iff.mpr (le_antisymm (hτ.1.2.trans hb0) hτ.2)) Real.volume_singleton
        rw [setIntegral_measure_zero h hnull]; exact div_nonneg hA_tot_nn hK1_pos.le
      · push Not at hb0
        have hsub : Set.Ioc a₁ b₁ ∩ Set.Ici 0 ⊆ Set.Icc (max a₁ 0) b₁ := fun τ hτ =>
          ⟨max_le hτ.1.1.le hτ.2, hτ.1.2⟩
        have hint_cc : IntegrableOn h (Set.Icc (max a₁ 0) b₁) :=
          (hh_cont.mono fun τ (hτ : τ ∈ Set.Icc (max a₁ 0) b₁) =>
            (le_max_right a₁ 0).trans hτ.1).integrableOn_Icc
        have hle_cc : ∫ τ in Set.Ioc a₁ b₁ ∩ Set.Ici 0, h τ ≤ ∫ τ in (max a₁ 0)..b₁, h τ := by
          rw [intervalIntegral.integral_of_le (max_le hab hb0.le), ← integral_Icc_eq_integral_Ioc]
          exact setIntegral_mono_set hint_cc (ae_restrict_of_forall_mem measurableSet_Icc
            fun τ (hτ : τ ∈ Set.Icc (max a₁ 0) b₁) =>
              hh_nn τ ((le_max_right a₁ 0).trans hτ.1)) (ae_of_all _ hsub)
        exact hle_cc.trans (hJ_unit (max a₁ 0) b₁ (le_max_right _ _) (max_le hab hb0.le)
          (by have : a₁ ≤ max a₁ 0 := le_max_left _ _; dsimp [a₁, b₁] at *; linarith))
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (hM_nn m))
  have hk_sum : ∫ τ in (0 : ℝ)..t, k (t - τ) * h τ ≤ (∑' m : ℕ, M m) * J_max :=
    h1.symm ▸ h2.trans ((Finset.sum_le_sum fun m _ => hblock m).trans (by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hM_sum.sum_le_tsum _ fun m _ => hM_nn m)
        (div_nonneg hA_tot_nn hK1_pos.le)))
  linarith [hA_max t ht]

private lemma renewal_uniformContinuousOn {h a k : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Ici 0))
    (ha_cont : Continuous a) (hk_cont : Continuous k) (hh_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t)
    (ha_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ a t) (hk_pos : ∀ u : ℝ, 0 ≤ u → 0 < k u)
    (hvol : ∀ t : ℝ, 0 ≤ t → h t = a t + ∫ τ in (0 : ℝ)..t, k (t - τ) * h τ)
    (hk_int : IntegrableOn k (Set.Ioi 0)) (ha_lim : Tendsto a atTop (𝓝 0))
    {H_max : ℝ} (hH_pos : 0 < H_max) (hh_bd : ∀ t : ℝ, 0 ≤ t → h t ≤ H_max) :
    UniformContinuousOn h (Set.Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨Ra, hRa⟩ := eventually_atTop.mp (ha_lim.eventually (Metric.ball_mem_nhds 0
    (by positivity : 0 < ε / 6)))
  let Ra₀ := max Ra 0
  have ha_unif_icc := isCompact_Icc.uniformContinuousOn_of_continuous
    (ha_cont.continuousOn : ContinuousOn a (Set.Icc 0 (Ra₀ + 1)))
  obtain ⟨δa, hδa_pos, hδa⟩ := Metric.uniformContinuousOn_iff.mp ha_unif_icc (ε / 3) (by positivity)
  let δa₀ := min 1 δa
  have hδa₀_pos : 0 < δa₀ := lt_min one_pos hδa_pos
  have ha_diff : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t - s < δa₀ → |a t - a s| < ε / 3 := by
    intro s t hs hst hdist
    by_cases htR : t ≤ Ra₀ + 1
    · exact (hδa t ⟨hs.trans hst, htR⟩ s ⟨hs, hst.trans htR⟩
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
            exact hdist.trans_le (min_le_right _ _)))
    · push Not at htR
      have hsR : Ra ≤ s := by linarith [hdist.trans_le (min_le_left _ _), le_max_left Ra 0]
      have h1 := hRa t (hsR.trans hst); have h2 := hRa s hsR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn t (hs.trans hst))] at h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn s hs)] at h2
      rw [abs_sub_lt_iff]; constructor <;> linarith [ha_nn t (hs.trans hst), ha_nn s hs]
  have hk_tail : Tendsto (fun R : ℝ => ∫ u in Set.Ioi R, k u) atTop (𝓝 0) := by
    have h2 := (tendsto_const_nhds (x := ∫ u in Set.Ioi (0 : ℝ), k u)).sub
      (intervalIntegral_tendsto_integral_Ioi 0 hk_int tendsto_id)
    rw [sub_self] at h2
    exact h2.congr' ((eventually_ge_atTop 0).mono fun R hR => (tail_kernel_eq_sub hk_int hR).symm)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hk_tail.eventually (Metric.ball_mem_nhds 0
    (by positivity : 0 < ε / (8 * H_max))))
  let R₀ := max R 0; let R₁ := max R₀ 1; have hR₁_pos : 0 < R₁ := by positivity
  have hKR : ∫ u in Set.Ioi R₁, k u ≤ ε / (8 * H_max) := by
    have hle : ∫ u in Set.Ioi R₁, k u ≤ ∫ u in Set.Ioi R₀, k u := setIntegral_mono_set
      (hk_int.mono_set (Ioi_subset_Ioi (le_max_right R 0)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
        (hk_pos u ((le_max_right R 0).trans hu.le)).le)
      (ae_of_all _ fun _ hu => (le_max_left R₀ 1).trans_lt hu)
    have h0 := hR R₀ (le_max_left R 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun u hu =>
      (hk_pos u ((le_max_right R 0).trans hu.le)).le)] at h0; linarith
  have hk_unif := isCompact_Icc.uniformContinuousOn_of_continuous
    (hk_cont.continuousOn : ContinuousOn k (Set.Icc 0 (R₁ + 1)))
  obtain ⟨δk, hδk_pos, hδk⟩ := Metric.uniformContinuousOn_iff.mp hk_unif
    (ε / (6 * (R₁ + 1) * H_max)) (by positivity)
  obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    (hk_cont.continuousOn : ContinuousOn k (Set.Icc 0 1))
  let K₁ : ℝ := max 1 (k s₁)
  have hK₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, k u ≤ K₁ := fun u hu => (hs₁ hu).trans (le_max_right _ _)
  let δ : ℝ := min (min δa₀ δk) (min (1 / 2) (ε / (6 * K₁ * H_max)))
  have hδ_pos : 0 < δ := by have : 1 ≤ K₁ := le_max_left _ _; positivity
  refine ⟨δ, hδ_pos, fun x hx y hy hxy => ?_⟩
  have h_ordered (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hdist : t - s < δ) : |h t - h s| < ε := by
    let δ₀ : ℝ := t - s
    have hδ₀_nn : 0 ≤ δ₀ := sub_nonneg.mpr hst
    have hδ₀_1 : δ₀ < 1 := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)
      |>.trans (by norm_num))
    have hi (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable (fun τ => k (T - τ) * h τ) volume 0 T :=
      ((hk_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
        (hh_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT
    have hi_t_s := (hi t (hs.trans hst)).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨hs, hst⟩)))
    have hi_st := (hi t (hs.trans hst)).mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨hs, hst⟩)) Set.right_mem_uIcc)
    have h_split : (∫ τ in (0 : ℝ)..t, k (t - τ) * h τ) - ∫ τ in (0 : ℝ)..s, k (s - τ) * h τ =
        (∫ τ in s..t, k (t - τ) * h τ) + ∫ τ in (0 : ℝ)..s, (k (t - τ) - k (s - τ)) * h τ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_t_s hi_st,
        add_comm (∫ τ in (0 : ℝ)..s, k (t - τ) * h τ), add_sub_assoc,
        ← intervalIntegral.integral_sub hi_t_s (hi s hs)]
      congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
    have h_tail_piece : |∫ τ in s..t, k (t - τ) * h τ| ≤ K₁ * H_max * δ₀ := by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hst fun τ hτ =>
        mul_nonneg (hk_pos _ (sub_nonneg.mpr hτ.2)).le (hh_nn τ (hs.trans hτ.1)))]
      refine (intervalIntegral.integral_mono_on hst hi_st intervalIntegrable_const fun τ hτ =>
        mul_le_mul (hK₁ (t - τ) ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1, hδ₀_1]⟩)
          (hh_bd τ (hs.trans hτ.1)) (hh_nn τ (hs.trans hτ.1)) (by positivity)).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [δ₀]; ring
    have h_diff_piece : |∫ τ in (0 : ℝ)..s, (k (t - τ) - k (s - τ)) * h τ| ≤
        H_max * (∫ u in (0 : ℝ)..s, |k (u + δ₀) - k u|) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hs).trans ?_
      have hsub_var := intervalIntegral.integral_comp_sub_left
        (fun u => H_max * |k (u + δ₀) - k u|) (a := 0) (b := s) s
      rw [sub_zero, sub_self] at hsub_var
      rw [← intervalIntegral.integral_const_mul, ← hsub_var]
      refine intervalIntegral.integral_mono_on hs ((hi_t_s.sub (hi s hs)).congr fun τ _ => by
          ring).abs (((by fun_prop :
          Continuous fun τ => H_max * |k (s - τ + δ₀) - k (s - τ)|)).intervalIntegrable 0 s)
        fun τ hτ => ?_
      rw [abs_mul, abs_of_nonneg (hh_nn τ hτ.1), show s - τ + δ₀ = t - τ by dsimp [δ₀]; ring,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hh_bd τ hτ.1) (abs_nonneg _)
    let m : ℝ := min s R₁; have hm_nn : 0 ≤ m := le_min hs hR₁_pos.le
    have hi_abs (c d : ℝ) : IntervalIntegrable (fun u => |k (u + δ₀) - k u|) volume c d :=
      (by fun_prop : Continuous fun u => |k (u + δ₀) - k u|).intervalIntegrable c d
    have h_small : ∫ u in (0 : ℝ)..m, |k (u + δ₀) - k u| ≤ ε / (6 * H_max) := by
      have hmR : m ≤ R₁ := min_le_right _ _
      have h_le : ∫ u in (0 : ℝ)..m, |k (u + δ₀) - k u| ≤
          ∫ _ in (0 : ℝ)..m, ε / (6 * (R₁ + 1) * H_max) :=
        intervalIntegral.integral_mono_on hm_nn (hi_abs 0 m) intervalIntegrable_const fun u hu => by
          have h1 := hδk (u + δ₀) ⟨by linarith [hu.1], by linarith [hu.2, hmR, hδ₀_1]⟩ u
            ⟨hu.1, by linarith [hu.2, hmR]⟩
            (by rw [Real.dist_eq, show u + δ₀ - u = δ₀ by ring, abs_of_nonneg hδ₀_nn]
                exact hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          rw [Real.dist_eq] at h1; exact h1.le
      refine h_le.trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      exact (mul_le_mul_of_nonneg_right (hmR.trans (by linarith : R₁ ≤ R₁ + 1))
        (by positivity)).trans_eq (by field_simp [(by positivity : R₁ + 1 ≠ 0), hH_pos.ne'])
    have h_large : ∫ u in m..s, |k (u + δ₀) - k u| ≤ ε / (4 * H_max) := by
      by_cases hsR : s ≤ R₁
      · dsimp only [m]; rw [min_eq_left hsR, intervalIntegral.integral_same]; positivity
      · push Not at hsR; dsimp only [m]; rw [min_eq_right hsR.le]
        have hkδ_int : IntervalIntegrable (fun u => k (u + δ₀)) volume R₁ s :=
          (by fun_prop : Continuous fun u => k (u + δ₀)).intervalIntegrable R₁ s
        have htri : ∫ u in R₁..s, |k (u + δ₀) - k u| ≤
            (∫ u in R₁..s, k (u + δ₀)) + ∫ u in R₁..s, k u :=
          (intervalIntegral.integral_mono_on hsR.le (hi_abs R₁ s)
            (hkδ_int.add (hk_cont.intervalIntegrable R₁ s)) fun u hu => (abs_sub _ _).trans (by
              rw [abs_of_pos (hk_pos _ (by linarith [hu.1])),
                abs_of_pos (hk_pos _ (hR₁_pos.le.trans hu.1))])).trans_eq
            (intervalIntegral.integral_add hkδ_int (hk_cont.intervalIntegrable R₁ s))
        have hI1 : ∫ u in R₁..s, k (u + δ₀) ≤ ∫ u in Set.Ioi R₁, k u := by
          rw [intervalIntegral.integral_comp_add_right k δ₀,
            intervalIntegral.integral_of_le (by linarith : R₁ + δ₀ ≤ s + δ₀)]
          exact setIntegral_mono_set (hk_int.mono_set (Ioi_subset_Ioi hR₁_pos.le))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv =>
              (hk_pos v (hR₁_pos.le.trans hv.le)).le)
            (ae_of_all _ fun v hv => lt_of_le_of_lt (le_add_of_nonneg_right hδ₀_nn)
              (Set.mem_Ioc.mp hv).1)
        have hI2 : ∫ u in R₁..s, k u ≤ ∫ u in Set.Ioi R₁, k u := by
          rw [intervalIntegral.integral_of_le hsR.le]
          exact setIntegral_mono_set (hk_int.mono_set (Ioi_subset_Ioi hR₁_pos.le))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv =>
              (hk_pos v (hR₁_pos.le.trans hv.le)).le) (ae_of_all _ fun v hv => hv.1)
        have hsum : ε / (8 * H_max) + ε / (8 * H_max) = ε / (4 * H_max) := by ring
        linarith
    have h_diff_total : |∫ τ in (0 : ℝ)..s, (k (t - τ) - k (s - τ)) * h τ| ≤
        H_max * (ε / (6 * H_max) + ε / (4 * H_max)) := by
      refine h_diff_piece.trans (mul_le_mul_of_nonneg_left ?_ hH_pos.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi_abs 0 m) (hi_abs m s)]; linarith
    have h_a := ha_diff s t hs hst (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h_tail_lt : K₁ * H_max * δ₀ < ε / 6 := by
      have hK1_pos : (0 : ℝ) < K₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hlt := mul_lt_mul_of_pos_left (hdist.trans_le ((min_le_right _ _).trans
        (min_le_right _ _))) (by positivity : 0 < K₁ * H_max)
      exact hlt.trans_eq (by field_simp [hK1_pos.ne', hH_pos.ne'])
    have h_calc : H_max * (ε / (6 * H_max) + ε / (4 * H_max)) = ε / 6 + ε / 4 := by
      field_simp [hH_pos.ne']
    rw [hvol t (hs.trans hst), hvol s hs, show (a t + ∫ τ in (0 : ℝ)..t, k (t - τ) * h τ) -
      (a s + ∫ τ in (0 : ℝ)..s, k (s - τ) * h τ) = (a t - a s) +
      ((∫ τ in (0 : ℝ)..t, k (t - τ) * h τ) - ∫ τ in (0 : ℝ)..s, k (s - τ) * h τ) by ring]
    refine (abs_add_le _ _).trans_lt ?_; rw [h_split]
    linarith [(abs_add_le _ _).trans (add_le_add h_tail_piece h_diff_total)]
  rcases le_total x y with hxy_le | hyx_le
  · rw [Real.dist_eq, abs_sub_comm] at hxy ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr hxy_le)] at hxy; exact h_ordered x y hx hxy_le hxy
  · rw [Real.dist_eq] at hxy ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr hyx_le)] at hxy; exact h_ordered y x hy hyx_le hxy

private lemma renewal_cluster_eq {h a k : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Ici 0))
    (ha_cont : Continuous a) (hk_cont : Continuous k) (hh_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t)
    (hk_pos : ∀ u : ℝ, 0 ≤ u → 0 < k u)
    (hvol : ∀ t : ℝ, 0 ≤ t → h t = a t + ∫ τ in (0 : ℝ)..t, k (t - τ) * h τ)
    (hk_one : ∫ u in Set.Ioi (0 : ℝ), k u = 1) (hk_int : IntegrableOn k (Set.Ioi 0))
    (ha_int : IntegrableOn a (Set.Ioi 0)) (ha_lim : Tendsto a atTop (𝓝 0))
    (hk1_int : IntegrableOn (fun u : ℝ => u * k u) (Set.Ioi 0))
    {H_max : ℝ} (hH_pos : 0 < H_max) (hh_bd : ∀ t : ℝ, 0 ≤ t → h t ≤ H_max)
    (hh_unif : UniformContinuousOn h (Set.Ici 0))
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop) {L : ℝ}
    (ht_lim : Tendsto (fun n => h (t n)) atTop (𝓝 L))
    (hsgn : (∀ ε > 0, ∀ᶠ s in atTop, h s ≤ L + ε) ∨
      (∀ ε > 0, ∀ᶠ s in atTop, L - ε ≤ h s)) :
    L = (∫ τ in Set.Ioi (0 : ℝ), a τ) / (∫ u in Set.Ioi (0 : ℝ), u * k u) := by
  let Kbar : ℝ → ℝ := fun u => ∫ v in Set.Ioi u, k v
  obtain ⟨hKbar_int, hKbar_eq⟩ := renewal_tail_tonelli hk_cont hk_pos hk_int hk1_int
  have hKbar_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), u * k u :=
    setIntegral_Ioi_pos_of_pos_on' hk1_int fun u hu => mul_pos hu (hk_pos u hu.le)
  let φ_seq : ℕ → ℝ → ℝ := fun n u => h (max 0 (t n - u))
  have hφ_seq_mem (n : ℕ) (u : ℝ) : φ_seq n u ∈ Set.Icc 0 H_max :=
    ⟨hh_nn _ (le_max_left _ _), hh_bd _ (le_max_left _ _)⟩
  let q_val : ℕ × ℕ → ℝ := fun q => (q.1 : ℝ) / ((q.2 : ℝ) + 1)
  let F : ℕ → ℕ × ℕ → Set.Icc (0 : ℝ) H_max := fun n q => ⟨φ_seq n (q_val q), hφ_seq_mem n _⟩
  obtain ⟨L_pi, ns, hns_mono, hns_lim⟩ := SeqCompactSpace.tendsto_subseq F
  have hq_lim (q : ℕ × ℕ) : Tendsto (fun k => φ_seq (ns k) (q_val q)) atTop (𝓝 (L_pi q).1) :=
    (continuous_subtype_val.continuousAt.tendsto).comp ((tendsto_pi_nhds.mp hns_lim) q)
  have h_equi : ∀ ε > 0, ∃ δ > 0, ∀ n u v : ℝ, |u - v| < δ →
      ∀ m : ℕ, |φ_seq m u - φ_seq m v| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h_unif⟩ := Metric.uniformContinuousOn_iff.mp hh_unif ε hε
    refine ⟨δ, hδ, fun _ u v huv m => ?_⟩
    have hmax : |max 0 (t m - u) - max 0 (t m - v)| ≤ |u - v| := by
      rcases le_total 0 (t m - u) with hu | hu <;> rcases le_total 0 (t m - v) with hv | hv
      · rw [max_eq_right hu, max_eq_right hv, show t m - u - (t m - v) = -(u - v) by ring, abs_neg]
      · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu]
        linarith [le_abs_self (u - v), neg_abs_le (u - v)]
      · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv]
        linarith [le_abs_self (u - v), neg_abs_le (u - v)]
      · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
    exact h_unif _ (le_max_left _ _) _ (le_max_left _ _) (by
      rw [Real.dist_eq]; exact hmax.trans_lt huv)
  have hcauchy (u : ℝ) (hu : 0 ≤ u) :
      ∃ y : ℝ, Tendsto (fun k => φ_seq (ns k) u) atTop (𝓝 y) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨δ, hδ, h_eq⟩ := h_equi (ε / 3) (by positivity)
    obtain ⟨b, hb⟩ := exists_nat_one_div_lt hδ
    let q : ℕ × ℕ := (Nat.floor (u * ((b : ℝ) + 1)), b)
    have hq_dist : |u - q_val q| < δ := by
      have hb_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      have hle : q_val q ≤ u := (div_le_iff₀ hb_pos).mpr (Nat.floor_le (by positivity))
      have hlt : u - q_val q < 1 / ((b : ℝ) + 1) := by
        rw [sub_lt_iff_lt_add]; dsimp [q_val, q]; rw [← add_div, lt_div_iff₀ hb_pos]
        linarith [Nat.lt_floor_add_one (u * ((b : ℝ) + 1))]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hlt.trans hb
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (hq_lim q).cauchySeq (ε / 3) (by positivity)
    refine ⟨K, fun i hi j hj => ?_⟩
    have h1 := h_eq 0 u (q_val q) hq_dist (ns i); have h2 := hK i hi j hj
    have h3 := h_eq 0 (q_val q) u (by rw [abs_sub_comm]; exact hq_dist) (ns j)
    rw [Real.dist_eq] at h2 ⊢
    linarith [abs_sub_le (φ_seq (ns i) u) (φ_seq (ns i) (q_val q)) (φ_seq (ns j) u),
      abs_sub_le (φ_seq (ns i) (q_val q)) (φ_seq (ns j) (q_val q)) (φ_seq (ns j) u)]
  let φ : ℝ → ℝ := fun u => if hu : 0 ≤ u then Classical.choose (hcauchy u hu) else 0
  have hφ_lim (u : ℝ) (hu : 0 ≤ u) : Tendsto (fun k => φ_seq (ns k) u) atTop (𝓝 (φ u)) := by
    dsimp only [φ]; split_ifs; exact Classical.choose_spec (hcauchy u hu)
  have hφ_mem (u : ℝ) (hu : 0 ≤ u) : 0 ≤ φ u ∧ φ u ≤ H_max :=
    ⟨ge_of_tendsto (hφ_lim u hu) (Eventually.of_forall fun k => (hφ_seq_mem (ns k) u).1),
     le_of_tendsto (hφ_lim u hu) (Eventually.of_forall fun k => (hφ_seq_mem (ns k) u).2)⟩
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
    rw [Metric.continuousOn_iff]; intro u hu ε hε
    obtain ⟨δ, hδ, h_eq⟩ := h_equi (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun v hv hvu => ?_⟩; rw [Real.dist_eq] at hvu ⊢
    have hle : |φ v - φ u| ≤ ε / 2 := le_of_tendsto (Tendsto.abs ((hφ_lim v hv).sub (hφ_lim u hu)))
      (Eventually.of_forall fun k => (h_eq 0 v u hvu (ns k)).le)
    linarith
  have hφ_sgn : (∀ u : ℝ, 0 ≤ u → φ u ≤ L) ∨ (∀ u : ℝ, 0 ≤ u → L ≤ φ u) := by
    have ht_sub (u : ℝ) : Tendsto (fun k => t (ns k) - u) atTop atTop :=
      (ht_top.comp hns_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    rcases hsgn with hsup | hinf
    · left; intro u hu; refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev := ((ht_sub u).eventually (eventually_ge_atTop 0)).and
        ((ht_sub u).eventually (hsup ε hε))
      refine le_of_tendsto (hφ_lim u hu) (hev.mono fun k ⟨hnn, hle⟩ => ?_)
      dsimp only [φ_seq]; rwa [max_eq_right hnn]
    · right; intro u hu; refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev := ((ht_sub u).eventually (eventually_ge_atTop 0)).and
        ((ht_sub u).eventually (hinf ε hε))
      have hge := ge_of_tendsto (hφ_lim u hu) (hev.mono fun k ⟨hnn, hle⟩ => by
        dsimp only [φ_seq]; rwa [max_eq_right hnn])
      linarith
  have hφ_seq_cont (m : ℕ) : Continuous (φ_seq m) :=
    hh_cont.comp_continuous (continuous_const.max (continuous_const.sub continuous_id))
      fun _ => le_max_left _ _
  have hshift (K : ℝ → ℝ) {j : ℕ} (hj : 0 ≤ t (ns j)) :
      ∫ τ in (0 : ℝ)..(t (ns j)), K (t (ns j) - τ) * h τ =
        ∫ u in Set.Ioi (0 : ℝ), if u ≤ t (ns j) then K u * φ_seq (ns j) u else 0 := by
    have hint_sub := intervalIntegral.integral_comp_sub_left
      (fun u => K u * φ_seq (ns j) u) (a := 0) (b := t (ns j)) (t (ns j))
    rw [sub_self, sub_zero] at hint_sub
    have hsub : ∫ τ in (0 : ℝ)..(t (ns j)), K (t (ns j) - τ) * h τ =
        ∫ u in (0 : ℝ)..(t (ns j)), K u * φ_seq (ns j) u := by
      rw [← hint_sub]; exact intervalIntegral.integral_congr fun τ hτ => by
        rw [Set.uIcc_of_le hj] at hτ; dsimp only [φ_seq]; rw [sub_sub_cancel, max_eq_right hτ.1]
    rw [hsub, intervalIntegral.integral_of_le hj, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu0 : 0 < u <;> by_cases hut : u ≤ t (ns j) <;> simp [hu0, hut]
  have hφ_eq_vol : L = ∫ u in Set.Ioi (0 : ℝ), k u * φ u := by
    let G : ℕ → ℝ → ℝ := fun j u => if u ≤ t (ns j) then k u * φ_seq (ns j) u else 0
    have hG_eq : ∀ᶠ j in atTop, h (t (ns j)) - a (t (ns j)) = ∫ u in Set.Ioi (0 : ℝ), G j u :=
      ((ht_top.comp hns_mono.tendsto_atTop).eventually (eventually_ge_atTop 0)).mono fun j hj => by
        dsimp only [Function.comp_def] at hj
        rw [hvol (t (ns j)) hj, add_sub_cancel_left]; exact hshift k hj
    have hG_lim := tendsto_integral_of_dominated_convergence (F := G) (fun u => H_max * k u)
      (fun j => (Measurable.ite (measurableSet_le measurable_id measurable_const)
        (hk_cont.measurable.mul (hφ_seq_cont (ns j)).measurable)
        measurable_const).aestronglyMeasurable) (hk_int.const_mul H_max)
      (fun j => ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        dsimp only [G]; split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk_pos u hu.le).le (hφ_seq_mem _ _).1)]
          exact (mul_le_mul_of_nonneg_left (hφ_seq_mem _ _).2 (hk_pos u hu.le).le).trans_eq
            (mul_comm _ _)
        · rw [norm_zero]; exact mul_nonneg hH_pos.le (hk_pos u hu.le).le)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by
        have hev : ∀ᶠ j in atTop, u ≤ t (ns j) :=
          (ht_top.comp hns_mono.tendsto_atTop).eventually (eventually_ge_atTop u)
        exact ((hφ_lim u hu.le).const_mul (k u)).congr'
          (hev.mono fun j hj => (ite_eq_left_iff.mpr fun h => absurd hj h).symm))
    have hLHS : Tendsto (fun j => h (t (ns j)) - a (t (ns j))) atTop (𝓝 L) := by
      simpa using (ht_lim.comp hns_mono.tendsto_atTop).sub
        (ha_lim.comp (ht_top.comp hns_mono.tendsto_atTop))
    exact tendsto_nhds_unique hLHS (hG_lim.congr' (hG_eq.mono fun _ hj => hj.symm))
  have hkφ_int : IntegrableOn (fun u => k u * φ u) (Set.Ioi 0) :=
    (hk_int.const_mul H_max).mono' ((hk_cont.continuousOn.mul hφ_cont).mono
      Set.Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk_pos u hu.le).le (hφ_mem u hu.le).1)]
        exact (mul_le_mul_of_nonneg_left (hφ_mem u hu.le).2 (hk_pos u hu.le).le).trans_eq
          (mul_comm _ _))
  have hkL_int : IntegrableOn (fun u => k u * L) (Set.Ioi 0) := hk_int.mul_const L
  have hL_eq : L = ∫ u in Set.Ioi (0 : ℝ), k u * L := by rw [integral_mul_const, hk_one, one_mul]
  have hφ_const : ∀ u ∈ Set.Ioi (0 : ℝ), φ u = L := by
    have hint_abs : ∫ u in Set.Ioi (0 : ℝ), k u * |L - φ u| = 0 := by
      rcases hφ_sgn with hle | hge
      · have heq : Set.EqOn (fun u => k u * |L - φ u|) (fun u => k u * L - k u * φ u)
            (Set.Ioi 0) := fun u hu => by
          dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr (hle u hu.le))]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hkL_int hkφ_int, ← hL_eq,
          ← hφ_eq_vol, sub_self]
      · have heq : Set.EqOn (fun u => k u * |L - φ u|) (fun u => k u * φ u - k u * L)
            (Set.Ioi 0) := fun u hu => by
          dsimp only; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hge u hu.le))]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hkφ_int hkL_int, ← hL_eq,
          ← hφ_eq_vol, sub_self]
    have hae : (fun u => k u * |L - φ u|) =ᵐ[volume.restrict (Set.Ioi 0)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
        mul_nonneg (hk_pos u hu.le).le (abs_nonneg _))
        ((hkL_int.sub hkφ_int).abs.mono' ((hk_cont.continuousOn.mul
          ((continuousOn_const : ContinuousOn (fun _ : ℝ => L) (Set.Ici 0)).sub
            hφ_cont).abs).mono Set.Ioi_subset_Ici_self
            |>.aestronglyMeasurable measurableSet_Ioi)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
            simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs, ← mul_sub, abs_mul]; rfl))).mp
        hint_abs
    have heqOn := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
      ((hk_cont.continuousOn.mul (continuousOn_const.sub hφ_cont).abs).mono
        Set.Ioi_subset_Ici_self) continuousOn_const
    intro u hu
    rcases mul_eq_zero.mp (heqOn hu) with hk0 | habs0
    · exact absurd hk0 (hk_pos u hu.le).ne'
    · exact (sub_eq_zero.mp (abs_eq_zero.mp habs0)).symm
  have hKbar_cont := continuousOn_tail_kernel hk_cont hk_int
  let GK : ℕ → ℝ → ℝ := fun j u => if u ≤ t (ns j) then Kbar u * φ_seq (ns j) u else 0
  have hGK_eq : ∀ᶠ j in atTop, ∫ τ in (0 : ℝ)..(t (ns j)), a τ = ∫ u in Set.Ioi (0 : ℝ), GK j u :=
    ((ht_top.comp hns_mono.tendsto_atTop).eventually (eventually_ge_atTop 0)).mono fun j hj => by
      dsimp only [Function.comp_def] at hj
      rw [← renewal_tail_Fubini hh_cont ha_cont hk_cont hk_int hk_one hvol hj]; exact hshift Kbar hj
  have hKbar_nn (u : ℝ) (hu : 0 ≤ u) : 0 ≤ Kbar u :=
    setIntegral_nonneg measurableSet_Ioi fun v hv => (hk_pos v (hu.trans hv.le)).le
  have hGK_lim := tendsto_integral_of_dominated_convergence (F := GK) (fun u => H_max * Kbar u)
    (fun j => (((hKbar_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi).mul ((hφ_seq_cont (ns j)).continuousOn.aestronglyMeasurable
        measurableSet_Ioi) |>.indicator (measurableSet_Iic (a := t (ns j)))).congr
      (Eventually.of_forall fun u => by by_cases hu : u ≤ t (ns j) <;> simp [GK, Kbar, hu]))
    (hKbar_int.const_mul H_max)
    (fun j => ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
      dsimp only [GK]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hKbar_nn u hu.le) (hφ_seq_mem _ _).1)]
        exact (mul_le_mul_of_nonneg_left (hφ_seq_mem _ _).2 (hKbar_nn u hu.le)).trans_eq
          (mul_comm _ _)
      · rw [norm_zero]; exact mul_nonneg hH_pos.le (hKbar_nn u hu.le))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by
      have hev : ∀ᶠ j in atTop, u ≤ t (ns j) :=
        (ht_top.comp hns_mono.tendsto_atTop).eventually (eventually_ge_atTop u)
      exact ((hφ_lim u hu.le).const_mul (Kbar u)).congr'
        (hev.mono fun j hj => (ite_eq_left_iff.mpr fun h => absurd hj h).symm))
  have ha_rhs : Tendsto (fun j => ∫ τ in (0 : ℝ)..(t (ns j)), a τ) atTop
      (𝓝 (∫ τ in Set.Ioi (0 : ℝ), a τ)) :=
    intervalIntegral_tendsto_integral_Ioi 0 ha_int (ht_top.comp hns_mono.tendsto_atTop)
  have heq_int : ∫ τ in Set.Ioi (0 : ℝ), a τ = ∫ u in Set.Ioi (0 : ℝ), Kbar u * φ u :=
    tendsto_nhds_unique ha_rhs (hGK_lim.congr' (hGK_eq.mono fun _ hj => hj.symm))
  have heq_mul : ∫ u in Set.Ioi (0 : ℝ), Kbar u * φ u = (∫ u in Set.Ioi (0 : ℝ), u * k u) * L := by
    rw [← hKbar_eq, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [hφ_const u hu]
  rw [heq_mul] at heq_int; exact eq_div_of_mul_eq hKbar_pos.ne' (by linarith)

/-- Unified continuous key renewal theorem: if $h, a, k$ are continuous on $[0, \infty)$ with
$h, a \ge 0$, $k > 0$, $\int_0^\infty k = 1$, $\int_0^\infty u k(u)\,du < \infty$,
$a \in L^1(0,\infty)$ vanishing at $+\infty$, $k$ satisfies a summable unit-interval block bound,
and $h$ solves $h(t) = a(t) + \int_0^t k(t - \tau) h(\tau)\,d\tau$, then
$h(t) \to \bigl(\int_0^\infty a(\tau)\,d\tau\bigr) / \bigl(\int_0^\infty u k(u)\,du\bigr)$. -/
theorem renewal_limit_of_volterra {h a k : ℝ → ℝ} {M : ℕ → ℝ}
    (hh_cont : ContinuousOn h (Set.Ici 0)) (ha_cont : Continuous a) (hk_cont : Continuous k)
    (hh_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t) (ha_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ a t)
    (hk_pos : ∀ u : ℝ, 0 ≤ u → 0 < k u)
    (hvol : ∀ t : ℝ, 0 ≤ t → h t = a t + ∫ τ in (0 : ℝ)..t, k (t - τ) * h τ)
    (hk_one : ∫ u in Set.Ioi (0 : ℝ), k u = 1) (hk_int : IntegrableOn k (Set.Ioi 0))
    (ha_int : IntegrableOn a (Set.Ioi 0)) (ha_lim : Tendsto a atTop (𝓝 0))
    (hk1_int : IntegrableOn (fun u : ℝ => u * k u) (Set.Ioi 0))
    (hM_bd : ∀ m : ℕ, ∀ u ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), k u ≤ M m) (hM_sum : Summable M) :
    Tendsto h atTop (𝓝 ((∫ τ in Set.Ioi (0 : ℝ), a τ) / (∫ u in Set.Ioi (0 : ℝ), u * k u))) := by
  obtain ⟨H_max, hH_pos, hh_bd⟩ := renewal_bdd hh_cont ha_cont hk_cont hh_nn ha_nn hk_pos hvol
    hk_one hk_int ha_int ha_lim hM_bd hM_sum
  have hh_unif := renewal_uniformContinuousOn hh_cont ha_cont hk_cont hh_nn ha_nn hk_pos hvol
    hk_int ha_lim hH_pos hh_bd
  have hb_above : IsBoundedUnder (· ≤ ·) atTop h :=
    ⟨H_max, eventually_map.mpr ((eventually_ge_atTop 0).mono fun t ht => hh_bd t ht)⟩
  have hb_below : IsBoundedUnder (· ≥ ·) atTop h :=
    ⟨0, eventually_map.mpr ((eventually_ge_atTop 0).mono fun t ht => hh_nn t ht)⟩
  obtain ⟨t_s, ht_s_lim, ht_s_top⟩ :=
    exists_seq_tendsto_limsup hb_below.isCoboundedUnder_le hb_above
  obtain ⟨t_i, ht_i_lim, ht_i_top⟩ :=
    exists_seq_tendsto_liminf hb_above.isCoboundedUnder_ge hb_below
  have hS_eq := renewal_cluster_eq hh_cont ha_cont hk_cont hh_nn hk_pos hvol hk_one hk_int ha_int
    ha_lim hk1_int hH_pos hh_bd hh_unif ht_s_top ht_s_lim (Or.inl fun ε hε =>
      (eventually_lt_of_limsup_lt (by linarith) hb_above).mono fun _ h => h.le)
  have hI_eq := renewal_cluster_eq hh_cont ha_cont hk_cont hh_nn hk_pos hvol hk_one hk_int ha_int
    ha_lim hk1_int hH_pos hh_bd hh_unif ht_i_top ht_i_lim (Or.inr fun ε hε =>
      (eventually_lt_of_lt_liminf (by linarith) hb_below).mono fun _ h => h.le)
  exact tendsto_of_le_liminf_of_limsup_le hI_eq.symm.le hS_eq.le hb_above hb_below

end RenewalTheorem

end Papers.arxiv_2305_18155

end
