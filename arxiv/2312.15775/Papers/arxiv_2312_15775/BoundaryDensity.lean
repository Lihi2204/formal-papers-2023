module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.DomainDensity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Boundary-Coupled Sobolev Domain Density via Dual Bump Sequences

Explicit quadratic vanishing-width boundary bump sequences on `ℝ \ {0}` and `(0, 1)`, yielding
density of arbitrary bounded-functional-coupled boundary domains in `H¹(ℝ \ {0})` and
`H¹(0, 1)`.

## Main declarations

* `Papers.«arxiv-2312.15775».dense_h1SplitSubmodule_ker_two_trace`: density of
  `{ψ ∈ H¹(ℝ \ {0}) | ψ(-0) = f₁ ψ ∧ ψ(+0) = f₂ ψ}` in `L²(ℝ; ℂ)`.
* `Papers.«arxiv-2312.15775».dense_h1UnitSubmodule_ker_two_trace`: density of
  `{ψ ∈ H¹(0, 1) | ψ(0) = f₀ ψ ∧ ψ(1) = f₁ ψ}` in `L²((0, 1); ℂ)`.

## Source correspondence

* Formalizes the bump-sequence density argument in
  `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 3 Lemma
  `thm2.2` `(sys)` and Section 5 Lemma `5.2`).
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set Topology

/-! ### Explicit quadratic bump sequences and boundary-coupled density -/

section BoundaryDensity

private def rightBumpFun (k x : ℝ) : ℂ :=
  (Ici (0 : ℝ)).indicator (fun t ↦ (((max 0 (1 - k * t)) ^ 2 : ℝ) : ℂ)) x

private def rightBumpDerivFun (k x : ℝ) : ℂ :=
  (Ioo (0 : ℝ) (1 / k)).indicator (fun t ↦ (((-2 * k * (1 - k * t) : ℝ) : ℂ))) x

private lemma rightBumpFun_zero_of_lt {k x : ℝ} (hx : x < 0) : rightBumpFun k x = 0 :=
  indicator_of_notMem (not_le.2 hx) _

private lemma rightBumpFun_zero_of_le {k x : ℝ} (hk : 0 < k) (hx : 1 / k ≤ x) :
    rightBumpFun k x = 0 := by
  by_cases h0 : 0 ≤ x
  · rw [rightBumpFun, indicator_of_mem h0]
    have hle : 1 - k * x ≤ 0 := by
      have := (div_le_iff₀ hk).1 hx; linarith
    simp [max_eq_left hle]
  · exact rightBumpFun_zero_of_lt (lt_of_not_ge h0)

private lemma rightBumpFun_eq_on {k x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / k) (hk : 0 < k) :
    rightBumpFun k x = (((1 - k * x) ^ 2 : ℝ) : ℂ) := by
  rw [rightBumpFun, indicator_of_mem hx0]
  have hge : 0 ≤ 1 - k * x := by
    have := (le_div_iff₀' hk).1 hx1; linarith
  simp [max_eq_right hge]

private lemma rightBumpFun_continuousOn {k : ℝ} : ContinuousOn (rightBumpFun k) (Ici 0) :=
  (by fun_prop : Continuous fun t : ℝ ↦ (((max 0 (1 - k * t)) ^ 2 : ℝ) : ℂ)).continuousOn.congr
    fun _ hx ↦ indicator_of_mem hx _

private lemma memLp_rightBump {k : ℝ} (hk : 0 < k) : MemLp (rightBumpFun k) 2 volume := by
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖rightBumpFun k x‖ ^ 2) (Icc 0 (1 / k)) :=
    (rightBumpFun_continuousOn.mono Icc_subset_Ici_self).norm.pow 2
  have hsq : Integrable (fun x : ℝ ↦ ‖rightBumpFun k x‖ ^ 2) volume := by
    refine (hcont.integrableOn_compact isCompact_Icc).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ ?_
    rcases not_and_or.1 hx with hlt | hgt
    · simp [rightBumpFun_zero_of_lt (not_le.1 hlt)]
    · simp [rightBumpFun_zero_of_le hk (not_le.1 hgt).le]
  have hm : AEStronglyMeasurable (rightBumpFun k) volume :=
    (Measurable.indicator (by fun_prop) measurableSet_Ici).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hm).2 hsq

private lemma memLp_rightBumpDeriv {k : ℝ} :
    MemLp (rightBumpDerivFun k) 2 volume := by
  have hct : ContinuousOn (fun x : ℝ ↦ ‖((-2 * k * (1 - k * x) : ℝ) : ℂ)‖ ^ 2)
      (Icc 0 (1 / k)) := by fun_prop
  have hsq_on : IntegrableOn (fun x : ℝ ↦ ‖rightBumpDerivFun k x‖ ^ 2) (Icc 0 (1 / k)) volume := by
    refine (hct.integrableOn_compact isCompact_Icc).congr_fun_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [volume.ae_ne 0, volume.ae_ne (1 / k)] with x hx0 hx1 hIcc
    have hxoo : x ∈ Ioo 0 (1 / k) :=
      ⟨lt_of_le_of_ne hIcc.1 (Ne.symm hx0), lt_of_le_of_ne hIcc.2 hx1⟩
    rw [rightBumpDerivFun, indicator_of_mem hxoo]
  have hsq : Integrable (fun x : ℝ ↦ ‖rightBumpDerivFun k x‖ ^ 2) volume := by
    refine hsq_on.integrable_of_forall_notMem_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ Ioo 0 (1 / k) := fun h ↦ hx (Ioo_subset_Icc_self h)
    rw [rightBumpDerivFun, indicator_of_notMem hnot, norm_zero, sq, mul_zero]
  have hm : AEStronglyMeasurable (rightBumpDerivFun k) volume :=
    (Measurable.indicator (by fun_prop) measurableSet_Ioo).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hm).2 hsq

private lemma rightBumpFun_hasDerivAt {k x : ℝ} (hk : 0 < k) (hx0 : x ≠ 0) (hx1 : x ≠ 1 / k) :
    HasDerivAt (rightBumpFun k) (rightBumpDerivFun k x) x := by
  by_cases hxoo : x ∈ Ioo 0 (1 / k)
  · have hnhds : rightBumpFun k =ᶠ[𝓝 x] fun t ↦ (((1 - k * t) ^ 2 : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhds hxoo.1 hxoo.2] with t ht
      exact rightBumpFun_eq_on ht.1.le ht.2.le hk
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - k * t) ^ 2) (-2 * k * (1 - k * x)) x := by
      have hlin := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul k)).pow 2
      exact hlin.congr_deriv (by simp; ring)
    have hd : HasDerivAt (fun t : ℝ ↦ (((1 - k * t) ^ 2 : ℝ) : ℂ))
        (((-2 * k * (1 - k * x) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1
    rw [rightBumpDerivFun, indicator_of_mem hxoo]
    exact hd.congr_of_eventuallyEq hnhds
  · have hnhds : rightBumpFun k =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt] with t ht
        exact rightBumpFun_zero_of_lt ht
      · have hgt2 : 1 / k < x := lt_of_le_of_ne (le_of_not_gt fun h ↦ hxoo ⟨hgt, h⟩) hx1.symm
        filter_upwards [Ioi_mem_nhds hgt2] with t ht
        exact rightBumpFun_zero_of_le hk (le_of_lt ht)
    rw [rightBumpDerivFun, indicator_of_notMem hxoo]
    exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hnhds

private lemma norm_rightBump_le (n : ℕ) :
    (eLpNorm (rightBumpFun ((n : ℝ) + 3)) 2 volume).toReal ≤ 1 / Real.sqrt ((n : ℝ) + 3) := by
  have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  let s : Set ℝ := Icc 0 (1 / ((n : ℝ) + 3))
  have hconst : eLpNorm (s.indicator fun _ : ℝ ↦ (1 : ℝ)) 2 volume ≤
      ENNReal.ofReal (1 / Real.sqrt ((n : ℝ) + 3)) := by
    rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet (by norm_num)
        ENNReal.ofNat_ne_top,
      Real.eNorm_eq_ofReal zero_le_one, ENNReal.ofReal_one, one_mul, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [one_div, Real.sqrt_eq_rpow, Real.inv_rpow hk.le, ← one_div]
  have hle : eLpNorm (rightBumpFun ((n : ℝ) + 3)) 2 volume ≤
      eLpNorm (s.indicator fun _ : ℝ ↦ (1 : ℝ)) 2 volume := by
    refine eLpNorm_mono (memLp_rightBump hk).aestronglyMeasurable fun x ↦ ?_
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, Real.norm_of_nonneg zero_le_one, rightBumpFun_eq_on hxs.1 hxs.2 hk]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_sq]
      nlinarith [mul_nonneg hk.le hxs.1, (le_div_iff₀' hk).1 hxs.2]
    · rcases not_and_or.1 hxs with hlt | hgt
      · simp [rightBumpFun_zero_of_lt (not_le.1 hlt), indicator_of_notMem hxs]
      · simp [rightBumpFun_zero_of_le hk (not_le.1 hgt).le, indicator_of_notMem hxs]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans hconst)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma tendsto_inv_sqrt_add_three :
    Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 3)) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private noncomputable def splitRightBump (n : ℕ) : h1SplitSubmodule :=
  let k : ℝ := (n : ℝ) + 3
  have hk : 0 < k := by positivity
  ⟨(memLp_rightBump hk).toLp (rightBumpFun k),
    isInH1Split_of_hasDerivAt_off_countable (memLp_rightBump hk) memLp_rightBumpDeriv
      ((continuousOn_const (c := (0 : ℂ))).congr fun _ (hx : _ < 0) ↦ rightBumpFun_zero_of_lt hx)
      (rightBumpFun_continuousOn.mono Ioi_subset_Ici_self)
      (Set.countable_singleton (1 / k)) fun t ⟨ht0, htk⟩ ↦
        rightBumpFun_hasDerivAt hk ht0 (by simpa using htk)⟩

private lemma splitRightBump_coe (n : ℕ) :
    (splitRightBump n : L2Real) =
      (memLp_rightBump (by positivity : (0 : ℝ) < (n : ℝ) + 3)).toLp
        (rightBumpFun ((n : ℝ) + 3)) :=
  rfl

private lemma splitRightBump_traceMinus (n : ℕ) : splitTraceMinus (splitRightBump n) = 0 :=
  splitTraceMinus_eq_of_continuousOn_ae_eq _ (f := fun _ ↦ 0) continuousOn_const <| by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
    have hcoe : (⇑(splitRightBump n : L2Real) : ℝ → ℂ) =ᵐ[volume]
        rightBumpFun ((n : ℝ) + 3) := by
      rw [splitRightBump_coe]
      exact (memLp_rightBump (by positivity : (0 : ℝ) < (n : ℝ) + 3)).coeFn_toLp
    filter_upwards [hcoe] with x hx hxlt
    exact hx.trans (rightBumpFun_zero_of_lt hxlt)

private lemma splitRightBump_tracePlus (n : ℕ) : splitTracePlus (splitRightBump n) = 1 := by
  have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have h0 : rightBumpFun ((n : ℝ) + 3) 0 = 1 := by
    rw [rightBumpFun_eq_on le_rfl (by positivity) hk]; simp
  rw [← h0]
  exact splitTracePlus_eq_of_continuousOn_ae_eq _ rightBumpFun_continuousOn
    (ae_restrict_of_ae (by rw [splitRightBump_coe]; exact (memLp_rightBump hk).coeFn_toLp))

private lemma tendsto_splitRightBump : Tendsto (fun n ↦ (splitRightBump n : L2Real)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun (n : ℕ) ↦ by rw [splitRightBump_coe, Lp.norm_toLp]; exact norm_rightBump_le n)
    tendsto_inv_sqrt_add_three

private noncomputable def splitLeftBump (n : ℕ) : h1SplitSubmodule :=
  let k : ℝ := (n : ℝ) + 3
  have hk : 0 < k := by positivity
  let f : ℝ → ℂ := fun x ↦ rightBumpFun k (-x)
  let df : ℝ → ℂ := fun x ↦ -rightBumpDerivFun k (-x)
  have hmem : MemLp f 2 volume := (memLp_rightBump hk).comp_measurePreserving
    (Measure.measurePreserving_neg volume)
  have hdmem : MemLp df 2 volume := (memLp_rightBumpDeriv.comp_measurePreserving
    (Measure.measurePreserving_neg volume)).neg
  ⟨hmem.toLp f, isInH1Split_of_hasDerivAt_off_countable hmem hdmem
    (rightBumpFun_continuousOn.comp continuous_neg.continuousOn fun _ (hx : _ < 0) ↦ by
      simp [hx.le])
    ((continuousOn_const (c := (0 : ℂ))).congr fun _ (hx : 0 < _) ↦
      rightBumpFun_zero_of_lt (neg_lt_zero.2 hx))
    (Set.countable_singleton (-1 / k)) fun t ⟨ht0, htk⟩ ↦ by
      have ht' := rightBumpFun_hasDerivAt hk (neg_ne_zero.2 ht0)
        (fun h ↦ htk (by rw [mem_singleton_iff, neg_div, ← h, neg_neg]))
      exact (ht'.scomp t (hasDerivAt_neg t)).congr_deriv (by dsimp [df]; simp)⟩

private lemma splitLeftBump_coe (n : ℕ) :
    (splitLeftBump n : L2Real) =
      ((memLp_rightBump (by positivity : (0 : ℝ) < (n : ℝ) + 3)).comp_measurePreserving
        (Measure.measurePreserving_neg volume)).toLp
        (fun x : ℝ ↦ rightBumpFun ((n : ℝ) + 3) (-x)) :=
  rfl

private lemma splitLeftBump_traceMinus (n : ℕ) : splitTraceMinus (splitLeftBump n) = 1 := by
  have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have h0 : rightBumpFun ((n : ℝ) + 3) (-0) = 1 := by
    rw [neg_zero, rightBumpFun_eq_on le_rfl (by positivity) hk]; simp
  rw [← h0]
  exact splitTraceMinus_eq_of_continuousOn_ae_eq _
    (rightBumpFun_continuousOn.comp continuous_neg.continuousOn fun _ (hx : _ ≤ 0) ↦ by simp [hx])
    (ae_restrict_of_ae (by
      rw [splitLeftBump_coe]
      exact ((memLp_rightBump hk).comp_measurePreserving
        (Measure.measurePreserving_neg volume)).coeFn_toLp))

private lemma splitLeftBump_tracePlus (n : ℕ) : splitTracePlus (splitLeftBump n) = 0 :=
  splitTracePlus_eq_of_continuousOn_ae_eq _ (f := fun _ ↦ 0) continuousOn_const <| by
    have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hcoe : (⇑(splitLeftBump n : L2Real) : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦ rightBumpFun ((n : ℝ) + 3) (-x) := by
      rw [splitLeftBump_coe]
      exact ((memLp_rightBump hk).comp_measurePreserving
        (Measure.measurePreserving_neg volume)).coeFn_toLp
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hcoe] with x hx hxgt
    exact hx.trans (rightBumpFun_zero_of_lt (neg_lt_zero.2 hxgt))

private lemma tendsto_splitLeftBump : Tendsto (fun n ↦ (splitLeftBump n : L2Real)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun (n : ℕ) ↦ by
      have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hnorm : ‖(splitLeftBump n : L2Real)‖ =
          (eLpNorm (rightBumpFun ((n : ℝ) + 3)) 2 volume).toReal := by
        rw [splitLeftBump_coe, Lp.norm_toLp]
        congr 1
        exact eLpNorm_comp_measurePreserving (memLp_rightBump hk).aestronglyMeasurable
          (Measure.measurePreserving_neg volume)
      rw [hnorm]; exact norm_rightBump_le n)
    tendsto_inv_sqrt_add_three

/-- Density of general boundary-coupled domains in `H¹(ℝ \ {0})`. -/
theorem dense_h1SplitSubmodule_ker_two_trace (f₁ f₂ : L2Real →L[ℂ] ℂ) :
    Dense {ψ : L2Real | ∃ h : ψ ∈ h1SplitSubmodule,
      splitTraceMinus ⟨ψ, h⟩ = f₁ ψ ∧ splitTracePlus ⟨ψ, h⟩ = f₂ ψ} :=
  dense_ker_two_trace_sub h1SplitSubmodule splitTraceMinus splitTracePlus f₁ f₂
    dense_h1SplitSubmodule_trace_zero
    ⟨splitLeftBump, tendsto_splitLeftBump, fun n ↦
      ⟨splitLeftBump_traceMinus n, splitLeftBump_tracePlus n⟩⟩
    ⟨splitRightBump, tendsto_splitRightBump, fun n ↦
      ⟨splitRightBump_traceMinus n, splitRightBump_tracePlus n⟩⟩

private noncomputable def unitZeroBump (n : ℕ) : h1UnitSubmodule :=
  let k : ℝ := (n : ℝ) + 3
  have hk : 0 < k := by positivity
  have hcont : ContinuousOn (rightBumpFun k) (Icc 0 1) :=
    rightBumpFun_continuousOn.mono Icc_subset_Ici_self
  ⟨(unitMemLp_of_continuousOn hcont).toLp (rightBumpFun k),
    isInH1Unit_of_hasDerivAt_off_countable hcont (Set.countable_singleton (1 / k))
      (fun t ⟨ht0, htk⟩ ↦ rightBumpFun_hasDerivAt hk ht0.1.ne' (by simpa using htk))
      (memLp_rightBumpDeriv.mono_measure Measure.restrict_le_self)⟩

private lemma unitZeroBump_coe (n : ℕ) :
    (unitZeroBump n : L2Unit) =
      (unitMemLp_of_continuousOn
        (rightBumpFun_continuousOn (k := (n : ℝ) + 3) |>.mono Icc_subset_Ici_self)).toLp
        (rightBumpFun ((n : ℝ) + 3)) :=
  rfl

private lemma unitZeroBump_trace0 (n : ℕ) : unitTrace0 (unitZeroBump n) = 1 := by
  have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hcont : ContinuousOn (rightBumpFun ((n : ℝ) + 3)) (Icc 0 1) :=
    rightBumpFun_continuousOn.mono Icc_subset_Ici_self
  have h0 : rightBumpFun ((n : ℝ) + 3) 0 = 1 := by
    rw [rightBumpFun_eq_on le_rfl (by positivity) hk]; simp
  rw [← h0]
  exact unitTrace0_eq_of_continuousOn_ae_eq _ hcont
    (by rw [unitZeroBump_coe]; exact (unitMemLp_of_continuousOn hcont).coeFn_toLp)

private lemma unitZeroBump_trace1 (n : ℕ) : unitTrace1 (unitZeroBump n) = 0 := by
  have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hk1 : 1 / ((n : ℝ) + 3) ≤ 1 := (div_le_one hk).2 (by linarith [n.cast_nonneg (α := ℝ)])
  have hcont : ContinuousOn (rightBumpFun ((n : ℝ) + 3)) (Icc 0 1) :=
    rightBumpFun_continuousOn.mono Icc_subset_Ici_self
  rw [← rightBumpFun_zero_of_le hk hk1]
  exact unitTrace1_eq_of_continuousOn_ae_eq _ hcont
    (by rw [unitZeroBump_coe]; exact (unitMemLp_of_continuousOn hcont).coeFn_toLp)

private lemma tendsto_unitZeroBump : Tendsto (fun n ↦ (unitZeroBump n : L2Unit)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun (n : ℕ) ↦ by
      have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      rw [unitZeroBump_coe, Lp.norm_toLp]
      exact (ENNReal.toReal_mono (memLp_rightBump hk).eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans (norm_rightBump_le n))
    tendsto_inv_sqrt_add_three

private noncomputable def unitOneBump (n : ℕ) : h1UnitSubmodule :=
  let k : ℝ := (n : ℝ) + 3
  have hk : 0 < k := by positivity
  let f : ℝ → ℂ := fun x ↦ rightBumpFun k (1 - x)
  let df : ℝ → ℂ := fun x ↦ -rightBumpDerivFun k (1 - x)
  have hcont : ContinuousOn f (Icc 0 1) :=
    rightBumpFun_continuousOn.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).continuousOn
      fun x hx ↦ show (0 : ℝ) ≤ 1 - x by linarith [hx.2]
  have hdmem : MemLp df 2 unitMeasure :=
    (memLp_rightBumpDeriv.comp_measurePreserving
      (volume.measurePreserving_sub_left 1)).neg.mono_measure Measure.restrict_le_self
  ⟨(unitMemLp_of_continuousOn hcont).toLp f,
    isInH1Unit_of_hasDerivAt_off_countable hcont (Set.countable_singleton (1 - 1 / k))
      (fun t ⟨ht0, htk⟩ ↦ by
        have ht' := rightBumpFun_hasDerivAt hk (x := 1 - t) (by linarith [ht0.2])
          (fun h ↦ htk (by rw [mem_singleton_iff]; linarith))
        exact (ht'.scomp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).congr_deriv
          (by dsimp [df]; simp))
      hdmem⟩

private lemma unitOneBump_coe (n : ℕ) :
    (unitOneBump n : L2Unit) =
      (unitMemLp_of_continuousOn (rightBumpFun_continuousOn.comp
        (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).continuousOn
        fun x hx ↦ show (0 : ℝ) ≤ 1 - x by linarith [hx.2])).toLp
        (fun x : ℝ ↦ rightBumpFun ((n : ℝ) + 3) (1 - x)) :=
  rfl

private lemma unitOneBump_trace0 (n : ℕ) : unitTrace0 (unitOneBump n) = 0 := by
  have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hk1 : 1 / ((n : ℝ) + 3) ≤ 1 := (div_le_one hk).2 (by linarith [n.cast_nonneg (α := ℝ)])
  have hcont : ContinuousOn (fun x : ℝ ↦ rightBumpFun ((n : ℝ) + 3) (1 - x)) (Icc 0 1) :=
    rightBumpFun_continuousOn.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).continuousOn
      fun x hx ↦ show (0 : ℝ) ≤ 1 - x by linarith [hx.2]
  rw [← rightBumpFun_zero_of_le hk hk1, ← sub_zero (1 : ℝ)]
  exact unitTrace0_eq_of_continuousOn_ae_eq _ hcont
    (by rw [unitOneBump_coe]; exact (unitMemLp_of_continuousOn hcont).coeFn_toLp)

private lemma unitOneBump_trace1 (n : ℕ) : unitTrace1 (unitOneBump n) = 1 := by
  have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hcont : ContinuousOn (fun x : ℝ ↦ rightBumpFun ((n : ℝ) + 3) (1 - x)) (Icc 0 1) :=
    rightBumpFun_continuousOn.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).continuousOn
      fun x hx ↦ show (0 : ℝ) ≤ 1 - x by linarith [hx.2]
  have h1 : rightBumpFun ((n : ℝ) + 3) (1 - 1) = 1 := by
    rw [sub_self, rightBumpFun_eq_on le_rfl (by positivity) hk]; simp
  rw [← h1]
  exact unitTrace1_eq_of_continuousOn_ae_eq _ hcont
    (by rw [unitOneBump_coe]; exact (unitMemLp_of_continuousOn hcont).coeFn_toLp)

private lemma tendsto_unitOneBump : Tendsto (fun n ↦ (unitOneBump n : L2Unit)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun (n : ℕ) ↦ by
      have hk : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      rw [unitOneBump_coe, Lp.norm_toLp]
      have h1 : eLpNorm (fun x : ℝ ↦ rightBumpFun ((n : ℝ) + 3) (1 - x)) 2 unitMeasure ≤
          eLpNorm (fun x : ℝ ↦ rightBumpFun ((n : ℝ) + 3) (1 - x)) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      have h2 : eLpNorm (fun x : ℝ ↦ rightBumpFun ((n : ℝ) + 3) (1 - x)) 2 volume =
          eLpNorm (rightBumpFun ((n : ℝ) + 3)) 2 volume :=
        eLpNorm_comp_measurePreserving (memLp_rightBump hk).aestronglyMeasurable
          (volume.measurePreserving_sub_left 1)
      rw [h2] at h1
      exact (ENNReal.toReal_mono (memLp_rightBump hk).eLpNorm_ne_top h1).trans
        (norm_rightBump_le n))
    tendsto_inv_sqrt_add_three

/-- Density of general boundary-coupled domains in `H¹(0, 1)`. -/
theorem dense_h1UnitSubmodule_ker_two_trace (f₀ f₁ : L2Unit →L[ℂ] ℂ) :
    Dense {ψ : L2Unit | ∃ h : ψ ∈ h1UnitSubmodule,
      unitTrace0 ⟨ψ, h⟩ = f₀ ψ ∧ unitTrace1 ⟨ψ, h⟩ = f₁ ψ} :=
  dense_ker_two_trace_sub h1UnitSubmodule unitTrace0 unitTrace1 f₀ f₁
    dense_h1UnitSubmodule_trace_zero
    ⟨unitZeroBump, tendsto_unitZeroBump, fun n ↦ ⟨unitZeroBump_trace0 n, unitZeroBump_trace1 n⟩⟩
    ⟨unitOneBump, tendsto_unitOneBump, fun n ↦ ⟨unitOneBump_trace0 n, unitOneBump_trace1 n⟩⟩

end BoundaryDensity

end

end Papers.arxiv_2312_15775
