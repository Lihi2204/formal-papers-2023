module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, "Integral means of
   solutions of the one-dimensional Poisson equation with Robin boundary conditions",
   arXiv:2312.12535v1, https://arxiv.org/abs/2312.12535, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128706. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.Polarization
public import PaperLib.MeasureTheory.Function.PolarizationInequalities
public import PaperLib.MeasureTheory.Function.PolarizationConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2312_12535.Rearrangement
public import Papers.arxiv_2312_12535.RearrangementGreen
public import Papers.arxiv_2312_12535.RobinProblem
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Integral Inequalities and the $L^\infty$ Maximum Principle for Robin Solutions

This module formalizes equidistribution and non-fixed polarization properties on `[-π, π]`,
two-point polarization and symmetric decreasing rearrangement Hardy–Littlewood integral
inequalities (with equality characterizations and sharpness counterexamples), and the sharp
$L^\infty$ maximum principle `‖u_f‖_{L^∞} ≤ ‖u_{f#}‖_{L^∞} = u_{f#}(0)` (with equality iff
`f = f#` a.e.) for solutions of the one-dimensional Robin Poisson problem, proved from
`arXiv:2312.12535v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.12535».isRearrangementOn_robinPolarize`,
  `Papers.«arxiv-2312.12535».symmRearrOn_robinPolarize`, and
  `Papers.«arxiv-2312.12535».exists_polarize_ne_ae_of_ne_robinSDR`: equidistribution of `f_H`
  with `f` on `[-π, π]` and existence of a nonzero polarization axis moving any non-symmetric
  decreasing integrable function.
* `Papers.«arxiv-2312.12535».lintegral_mul_le_polarizeZero_real`,
  `Papers.«arxiv-2312.12535».polarizeZero_integral_mul_le`,
  `Papers.«arxiv-2312.12535».polarizeZero_integral_mul_eq_iff`,
  `Papers.«arxiv-2312.12535».polarizeZero_integral_mul_le_of_bdd`,
  `Papers.«arxiv-2312.12535».polarizeZero_integral_mul_eq_iff_of_bdd`,
  `Papers.«arxiv-2312.12535».robinPolarize_setIntegral_mul_le`,
  `Papers.«arxiv-2312.12535».robinPolarize_setIntegral_mul_eq_iff`, and
  `Papers.«arxiv-2312.12535».erratum2_polar_integral_eq_infinite_disagreement_pos`: polarization
  integral inequalities on `ℝ` and `[-π, π]`, equality conditions, and product-integrability
  counterexample.
* `Papers.«arxiv-2312.12535».lintegral_mul_le_realSchwarzRearr_real`,
  `Papers.«arxiv-2312.12535».realSchwarzRearr_integral_mul_le`,
  `Papers.«arxiv-2312.12535».realSchwarzRearr_integral_mul_eq_iff`,
  `Papers.«arxiv-2312.12535».realSchwarzRearr_integral_mul_le_of_bdd`,
  `Papers.«arxiv-2312.12535».robinSDR_setIntegral_mul_le`, and
  `Papers.«arxiv-2312.12535».erratum3_sdr_integral_eq_infinite_disagreement_pos`: symmetric
  decreasing rearrangement integral inequalities on `ℝ` and `[-π, π]`, equality conditions, and
  product-integrability counterexample.
* `Papers.«arxiv-2312.12535».robinSolution_le_robinSolution_robinSDR_zero`,
  `Papers.«arxiv-2312.12535».robinSolution_robinSDR_at_zero_eq_sSup`,
  `Papers.«arxiv-2312.12535».eLpNorm_top_robinSolution_eq_ofReal_sSup`,
  `Papers.«arxiv-2312.12535».robinSolution_max_le_robinSDR`, and
  `Papers.«arxiv-2312.12535».eLpNorm_top_robinSolution_le_robinSDR`: comparison of `‖u_f‖_{L^∞}`
  with `u_{f#}(0)` and characterization of equality.

## Source correspondence

* `arXiv:2312.12535v1`, Section 3 (remark after Definition `\label{polar}` and Lemma
  `\label{polar of non-sdr}`) and Section 4 (Propositions `\label{integral of polar}` and
  `\label{integral of sdr}`, remark after `\label{integral of sdr}`, and Theorem
  `\label{max of uf}`).
-/

public noncomputable section

namespace Papers.arxiv_2312_12535

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Real

private lemma volume_Icc_pi : volume (Icc (-π) π) = ENNReal.ofReal (2 * π) := by
  rw [Real.volume_Icc]
  ring_nf

private lemma volume_Icc_pi_pos : 0 < volume (Icc (-π) π) := by
  rw [volume_Icc_pi]
  exact ENNReal.ofReal_pos.mpr (by positivity)

private lemma volume_Icc_pi_lt_top : volume (Icc (-π) π) < ⊤ := by
  rw [volume_Icc_pi]
  exact ENNReal.ofReal_lt_top

private lemma integrableOn_greenRobin_mul (α x : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume) :
    IntegrableOn (fun y ↦ greenRobin α x y * f y) (Icc (-π) π) volume :=
  (hf.mul_continuousOn
    ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
    isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc

/-! ### Equidistribution and non-fixed polarization on `[-π, π]` -/

/-- Almost-everywhere nonnegativity of `polarizeZero b f` on `ℝ` for a.e.-nonnegative `f`. -/
theorem polarizeZero_nonneg_ae (b : ℝ) {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] polarizeZero b f := by
  let f₀ : ℝ → ℝ := fun x ↦ max 0 (f x)
  have hf_eq : f =ᵐ[volume] f₀ := hf_nn.mono fun x hx ↦ (max_eq_right hx).symm
  filter_upwards [polarizeZero_congr_ae b hf_eq] with x hx
  rw [hx]
  exact polarizeZero_nonneg (fun z ↦ le_max_left 0 (f z)) b x

/-- Almost-everywhere nonnegativity of `robinPolarize b f` on `ℝ` for sources `f` that are
a.e.-nonnegative on `[-π, π]`. -/
theorem robinPolarize_nonneg_ae (b : ℝ) {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    0 ≤ᵐ[volume] robinPolarize b f := by
  let f₀ : ℝ → ℝ := fun x ↦ max 0 (f x)
  have hf_eq : f =ᵐ[volume.restrict (Icc (-π) π)] f₀ :=
    hf_nn.mono fun x hx ↦ (max_eq_right hx).symm
  filter_upwards [robinPolarize_congr_ae b hf_eq] with x hx
  rw [hx, robinPolarize_apply]
  exact polarizeZero_nonneg (indicator_nonneg fun z _ ↦ le_max_left 0 (f z)) b x

/-- Origin-directed two-point polarization `robinPolarize b f` with `b ∈ [-π, π]` is a
rearrangement of `f` on `[-π, π]`, so `(f_H)* = f*`. -/
theorem isRearrangementOn_robinPolarize {b : ℝ} (hb : b ∈ Icc (-π) π) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    IsRearrangementOn (Icc (-π) π) (fun x ↦ (robinPolarize b f x : EReal))
      (Icc (-π) π) (fun x ↦ (f x : EReal)) := by
  let S := Icc (-π) π
  let g := robinPolarize b f
  let F : ℝ → EReal := fun x ↦ (f x : EReal)
  let G : ℝ → EReal := fun x ↦ (g x : EReal)
  have hg : IntegrableOn g S volume := IntegrableOn.robinPolarize hf b
  have hg_nn : 0 ≤ᵐ[volume.restrict S] g := ae_restrict_of_ae (robinPolarize_nonneg_ae b hf_nn)
  have hF_meas : AEMeasurable F (volume.restrict S) :=
    (EReal.continuous_coe_iff.mpr continuous_id).measurable.comp_aemeasurable hf.aemeasurable
  have hG_meas : AEMeasurable G (volume.restrict S) :=
    (EReal.continuous_coe_iff.mpr continuous_id).measurable.comp_aemeasurable hg.aemeasurable
  have hsdr_eq : robinSDR g = robinSDR f := robinSDR_robinPolarize hb hf.aemeasurable
  have hopen : ∀ t ∈ Ioo (0 : ℝ) (2 * π), decrRearrOn S G t = decrRearrOn S F t := by
    intro t ht
    let y : ℝ := t / 2
    have hy_pos : 0 < y := half_pos ht.1
    have hy_lt : y < π := by dsimp only [y]; linarith [ht.2]
    have hy_mem : y ∈ Ioo (-π) π := ⟨by linarith [Real.pi_pos], hy_lt⟩
    have habs : 2 * |y| = t := by rw [abs_of_pos hy_pos]; dsimp only [y]; ring
    calc decrRearrOn S G t
      _ = symmRearrOn S G y := by rw [symmRearrOn_apply, habs]
      _ = (robinSDR g y : EReal) := (coe_robinSDR_eq_symmRearrOn hg hg_nn hy_mem hy_pos.ne').symm
      _ = (robinSDR f y : EReal) := by rw [hsdr_eq]
      _ = symmRearrOn S F y := coe_robinSDR_eq_symmRearrOn hf hf_nn hy_mem hy_pos.ne'
      _ = decrRearrOn S F t := by rw [symmRearrOn_apply, habs]
  have hdiv_zero : Tendsto (fun n : ℕ ↦ π / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hzero : decrRearrOn S G 0 = decrRearrOn S F 0 := by
    have h0_lt : ENNReal.ofReal (0 : ℝ) < volume S := by
      rw [ENNReal.ofReal_zero]; exact volume_Icc_pi_pos
    have hcG := continuousWithinAt_decrRearrOn measurableSet_Icc volume_Icc_pi_pos hG_meas
      le_rfl h0_lt
    have hcF := continuousWithinAt_decrRearrOn measurableSet_Icc volume_Icc_pi_pos hF_meas
      le_rfl h0_lt
    let u : ℕ → ℝ := fun n ↦ π / ((n : ℝ) + 1)
    have hu_mem : ∀ n : ℕ, u n ∈ Ioo (0 : ℝ) (2 * π) := fun n ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < π / ((n : ℝ) + 1) := by positivity
      have hle : π / ((n : ℝ) + 1) ≤ π := div_le_self Real.pi_pos.le hn1
      exact ⟨hpos, by linarith [Real.pi_pos]⟩
    have hu_nhds : Tendsto u atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hdiv_zero, Eventually.of_forall fun n ↦ (hu_mem n).1.le⟩
    exact tendsto_nhds_unique (hcG.tendsto.comp hu_nhds)
      ((hcF.tendsto.comp hu_nhds).congr fun n ↦ (hopen (u n) (hu_mem n)).symm)
  have hvol_toReal : (volume S).toReal = 2 * π := by
    rw [volume_Icc_pi, ENNReal.toReal_ofReal (by positivity)]
  have htop_end : decrRearrOn S G (2 * π) = decrRearrOn S F (2 * π) := by
    have htG := tendsto_decrRearrOn_volume measurableSet_Icc volume_Icc_pi_pos
      volume_Icc_pi_lt_top hG_meas
    have htF := tendsto_decrRearrOn_volume measurableSet_Icc volume_Icc_pi_pos
      volume_Icc_pi_lt_top hF_meas
    rw [hvol_toReal] at htG htF
    let v : ℕ → ℝ := fun n ↦ 2 * π - π / ((n : ℝ) + 1)
    have hv_mem : ∀ n : ℕ, v n ∈ Ioo (0 : ℝ) (2 * π) := fun n ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < π / ((n : ℝ) + 1) := by positivity
      have hle : π / ((n : ℝ) + 1) ≤ π := div_le_self Real.pi_pos.le hn1
      exact ⟨by dsimp only [v]; linarith [Real.pi_pos], by dsimp only [v]; linarith⟩
    have hv_nhds : Tendsto v atTop (𝓝[<] (2 * π)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hv_mem n).2⟩
      simpa using (tendsto_const_nhds (x := 2 * π)).sub hdiv_zero
    exact tendsto_nhds_unique (htG.comp hv_nhds)
      ((htF.comp hv_nhds).congr fun n ↦ (hopen (v n) (hv_mem n)).symm)
  refine (isRearrangementOn_iff _ _ _ _).mpr ⟨rfl, fun t ht0 htS ↦ ?_⟩
  have ht_le : t ≤ 2 * π := by
    rw [volume_Icc_pi] at htS
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htS
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · exact hzero
  · rcases eq_or_lt_of_le ht_le with rfl | ht_lt
    · exact htop_end
    · exact hopen t ⟨ht_pos, ht_lt⟩

/-- Symmetric decreasing rearrangement invariance `(f_H)# = f#` on `[-π, π]` in `EReal` for
`b ∈ [-π, π]`. -/
theorem symmRearrOn_robinPolarize {b : ℝ} (hb : b ∈ Icc (-π) π) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {t : ℝ} (ht : t ∈ Icc (-π) π) :
    symmRearrOn (Icc (-π) π) (fun x ↦ (robinPolarize b f x : EReal)) t =
      symmRearrOn (Icc (-π) π) (fun x ↦ (f x : EReal)) t := by
  have hrearr := (isRearrangementOn_iff_symmRearrOn _ _ _ _).mp
    (isRearrangementOn_robinPolarize hb hf hf_nn)
  refine hrearr.2 t ?_
  rw [volume_Icc_pi]
  exact ENNReal.ofReal_le_ofReal (by have := abs_le.mpr ht; linarith)

/-- Any nonnegative integrable function `f` on `[-π, π]` that is not a.e. equal to its
symmetric decreasing rearrangement `robinSDR f` is moved on a set of positive measure by
`robinPolarize b` for some nonzero axis `b ∈ (-π, 0) ∪ (0, π)`. -/
theorem exists_polarize_ne_ae_of_ne_robinSDR {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hne : ¬ f =ᵐ[volume.restrict (Icc (-π) π)] robinSDR f) :
    ∃ b ∈ Ioo (-π) 0 ∪ Ioo 0 π,
      ¬ robinPolarize b f =ᵐ[volume.restrict (Icc (-π) π)] f := by
  let S := Icc (-π) π
  let f₀ : ℝ → ℝ := S.indicator (fun x ↦ max 0 (f x))
  have hf₀_nn : ∀ x, 0 ≤ f₀ x := indicator_nonneg fun x _ ↦ le_max_left 0 (f x)
  have hf₀_ae_S : f₀ =ᵐ[volume.restrict S] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_nn] with x hx hxS
    have hx0 : 0 ≤ f x := hx hxS
    dsimp only [f₀]
    rw [indicator_of_mem hxS, max_eq_right hx0]
  have hf₀_int : Integrable f₀ volume := by
    have hind : S.indicator f₀ = f₀ := by
      ext x; by_cases hx : x ∈ S <;> simp [f₀, hx]
    rw [← hind, integrable_indicator_iff measurableSet_Icc]
    exact hf.congr_fun_ae hf₀_ae_S.symm
  have hf₀_supp : ∀ᵐ x ∂volume, x ∉ S → f₀ x = 0 :=
    Eventually.of_forall fun x hx ↦ indicator_of_notMem hx _
  have hsdr_eq : robinSDR f = realSchwarzRearr f₀ := by
    rw [robinSDR_def]
    refine realSchwarzRearr_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_nn] with x hx
    by_cases hxS : x ∈ Icc (-π) π
    · have hx0 : 0 ≤ f x := hx hxS
      dsimp only [f₀, S]; simp only [indicator_of_mem hxS, max_eq_right hx0]
    · dsimp only [f₀, S]; simp only [indicator_of_notMem hxS]
  have hf₀_ne : ¬ f₀ =ᵐ[volume] realSchwarzRearr f₀ := fun heq ↦ hne <| by
    rw [hsdr_eq]
    exact hf₀_ae_S.symm.trans (ae_restrict_of_ae heq)
  obtain ⟨b, hb, hb_ne⟩ := exists_mem_Ioo_polarizeZero_ne_ae_of_ne_realSchwarzRearr
    (Eventually.of_forall hf₀_nn) hf₀_int hf₀_supp hf₀_ne
  refine ⟨b, hb, fun hae_S ↦ hb_ne ?_⟩
  have hb_Icc : b ∈ S := hb.elim
    (fun h ↦ ⟨h.1.le, h.2.le.trans Real.pi_pos.le⟩)
    (fun h ↦ ⟨by linarith [Real.pi_pos, h.1], h.2.le⟩)
  have hpol_eq : polarizeZero b f₀ =ᵐ[volume] robinPolarize b f := by
    have hind : (Icc (-π) π).indicator f₀ = f₀ := by
      ext x; by_cases hx : x ∈ Icc (-π) π <;> simp [f₀, S, hx]
    have h1 : polarizeZero b f₀ = robinPolarize b f₀ := by
      ext x; simp only [robinPolarize_apply, hind]
    rw [h1]
    exact robinPolarize_congr_ae b hf₀_ae_S
  have hpol_S : polarizeZero b f₀ =ᵐ[volume.restrict S] f₀ :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hpol_eq) (hae_S.trans hf₀_ae_S.symm)
  rw [Filter.EventuallyEq] at hpol_S ⊢
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hpol_S] with x hx
  by_cases hxS : x ∈ S
  · exact hx hxS
  · dsimp only [f₀]
    rw [polarizeZero_indicator_Icc_eq_zero_of_notMem hb_Icc (fun z ↦ le_max_left 0 (f z)) hxS,
      indicator_of_notMem hxS]

/-! ### Polarization integral inequalities on `ℝ` and `[-π, π]` -/

/-- Unconditional extended Lebesgue integral inequality for two-point polarization of
a.e.-nonnegative measurable functions on `ℝ`. -/
theorem lintegral_mul_le_polarizeZero_real (b : ℝ) {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    (∫⁻ y, ENNReal.ofReal (f y * g y)) ≤
      ∫⁻ y, ENNReal.ofReal (polarizeZero b f y * polarizeZero b g y) := by
  have hL : (fun y ↦ ENNReal.ofReal (f y * g y)) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (f y) * ENNReal.ofReal (g y) :=
    hf_nn.mp (hg_nn.mono fun y hyg hyf ↦ by
      dsimp only; rw [mul_comm, ENNReal.ofReal_mul hyg, mul_comm])
  have hR : (fun y ↦ ENNReal.ofReal (polarizeZero b f y * polarizeZero b g y)) =ᵐ[volume]
      fun y ↦ polarizeZero b (fun z ↦ ENNReal.ofReal (f z)) y *
        polarizeZero b (fun z ↦ ENNReal.ofReal (g z)) y := by
    filter_upwards [polarizeZero_nonneg_ae b hf_nn] with y hyf
    rw [ENNReal.ofReal_mul hyf, ENNReal.ofReal_polarizeZero, ENNReal.ofReal_polarizeZero]
  rw [lintegral_congr_ae hL, lintegral_congr_ae hR]
  exact lintegral_mul_le_polarizeZero b hf.ennreal_ofReal hg.ennreal_ofReal

/-- Bochner integral inequality for two-point polarization under product integrability of the
polarized pair. -/
theorem polarizeZero_integral_mul_le (b : ℝ) {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hfg : Integrable (fun y ↦ polarizeZero b f y * polarizeZero b g y) volume) :
    ∫ y, f y * g y ≤ ∫ y, polarizeZero b f y * polarizeZero b g y :=
  integral_mul_le_polarizeZero b hf_nn hg_nn hf hg hfg

/-- Characterization of equality in the Bochner two-point polarization integral inequality under
product integrability of the polarized pair. -/
theorem polarizeZero_integral_mul_eq_iff (b : ℝ) {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hfg : Integrable (fun y ↦ polarizeZero b f y * polarizeZero b g y) volume) :
    (∫ y, f y * g y = ∫ y, polarizeZero b f y * polarizeZero b g y) ↔
      volume (polarizeDisagreementZero b f g) = 0 :=
  integral_mul_eq_polarizeZero_iff b hf_nn hg_nn hf hg hfg

/-- Bochner integral inequality for two-point polarization when `f ∈ L¹(ℝ)` and `g` is
essentially bounded. -/
theorem polarizeZero_integral_mul_le_of_bdd (b : ℝ) {f g : ℝ → ℝ} {M : ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume)
    (hg : AEStronglyMeasurable g volume) (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) :
    ∫ y, f y * g y ≤ ∫ y, polarizeZero b f y * polarizeZero b g y :=
  integral_mul_le_polarizeZero b hf_nn hg_nn hf.aestronglyMeasurable hg
    (hf.polarizeZero_mul_of_bdd b hg (hg_bdd.mono fun _ hy ↦ by rwa [Real.norm_eq_abs]))

/-- Equality characterization for two-point polarization when `f ∈ L¹(ℝ)` and `g` is
essentially bounded. -/
theorem polarizeZero_integral_mul_eq_iff_of_bdd (b : ℝ) {f g : ℝ → ℝ} {M : ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume)
    (hg : AEStronglyMeasurable g volume) (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) :
    (∫ y, f y * g y = ∫ y, polarizeZero b f y * polarizeZero b g y) ↔
      volume (polarizeDisagreementZero b f g) = 0 :=
  integral_mul_eq_polarizeZero_iff b hf_nn hg_nn hf.aestronglyMeasurable hg
    (hf.polarizeZero_mul_of_bdd b hg (hg_bdd.mono fun _ hy ↦ by rwa [Real.norm_eq_abs]))

private lemma indicator_Icc_nonneg_ae {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    0 ≤ᵐ[volume] (Icc (-π) π).indicator f := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_nn] with y hy
  by_cases hyS : y ∈ Icc (-π) π
  · rw [indicator_of_mem hyS]; exact hy hyS
  · simp [hyS]

private lemma indicator_Icc_abs_le_ae {g : ℝ → ℝ} {M : ℝ}
    (hg_bdd : ∀ᵐ y ∂volume.restrict (Icc (-π) π), |g y| ≤ M) :
    ∀ᵐ y ∂volume, |(Icc (-π) π).indicator g y| ≤ max M 0 := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_bdd] with y hy
  by_cases hyS : y ∈ Icc (-π) π
  · rw [indicator_of_mem hyS]; exact (hy hyS).trans (le_max_left M 0)
  · rw [indicator_of_notMem hyS, abs_zero]; exact le_max_right M 0

private lemma integral_indicator_Icc_mul (f g : ℝ → ℝ) :
    ∫ y, (Icc (-π) π).indicator f y * (Icc (-π) π).indicator g y =
      ∫ y in Icc (-π) π, f y * g y := by
  have heq : (fun y ↦ (Icc (-π) π).indicator f y * (Icc (-π) π).indicator g y) =
      (Icc (-π) π).indicator (fun y ↦ f y * g y) := by
    ext y; by_cases hy : y ∈ Icc (-π) π <;> simp [hy]
  rw [heq, integral_indicator measurableSet_Icc]

private lemma integral_robinPolarize_mul {b : ℝ} (hb : b ∈ Icc (-π) π) {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (g : ℝ → ℝ) :
    ∫ y, robinPolarize b f y * robinPolarize b g y =
      ∫ y in Icc (-π) π, robinPolarize b f y * robinPolarize b g y := by
  let S := Icc (-π) π
  let f₀ : ℝ → ℝ := S.indicator (fun y ↦ max 0 (f y))
  have hf_eq : S.indicator f =ᵐ[volume] f₀ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_nn] with y hy
    by_cases hyS : y ∈ S
    · have hy0 : 0 ≤ f y := hy hyS
      dsimp only [f₀]; simp only [indicator_of_mem hyS, max_eq_right hy0]
    · dsimp only [f₀]; simp only [indicator_of_notMem hyS]
  have hpol_ae : robinPolarize b f =ᵐ[volume] polarizeZero b f₀ := by
    rw [robinPolarize_def]; exact polarizeZero_congr_ae b hf_eq
  have hae : (fun y ↦ robinPolarize b f y * robinPolarize b g y) =ᵐ[volume]
      S.indicator (fun y ↦ robinPolarize b f y * robinPolarize b g y) := by
    filter_upwards [hpol_ae] with y hy
    by_cases hyS : y ∈ S
    · rw [indicator_of_mem hyS]
    · rw [indicator_of_notMem hyS, hy,
        polarizeZero_indicator_Icc_eq_zero_of_notMem hb (fun _ ↦ le_max_left 0 _) hyS, zero_mul]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Icc]

/-- Restricted-domain polarization integral inequality on `[-π, π]` for integrable nonnegative
`f` and bounded nonnegative `g`. -/
theorem robinPolarize_setIntegral_mul_le {b : ℝ} (hb : b ∈ Icc (-π) π) {f g : ℝ → ℝ} {M : ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (-π) π)))
    (hg_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] g)
    (hg_bdd : ∀ᵐ y ∂volume.restrict (Icc (-π) π), |g y| ≤ M) :
    ∫ y in Icc (-π) π, f y * g y ≤
      ∫ y in Icc (-π) π, robinPolarize b f y * robinPolarize b g y := by
  rw [← integral_indicator_Icc_mul f g, ← integral_robinPolarize_mul hb hf_nn g]
  simp only [robinPolarize_apply]
  exact polarizeZero_integral_mul_le_of_bdd b (indicator_Icc_nonneg_ae hf_nn)
    (indicator_Icc_nonneg_ae hg_nn) (hf.integrable_indicator measurableSet_Icc)
    ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hg)
    (indicator_Icc_abs_le_ae hg_bdd)

/-- Restricted-domain polarization equality characterization on `[-π, π]` for integrable
nonnegative `f` and bounded nonnegative `g`. -/
theorem robinPolarize_setIntegral_mul_eq_iff {b : ℝ} (hb : b ∈ Icc (-π) π) {f g : ℝ → ℝ} {M : ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (-π) π)))
    (hg_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] g)
    (hg_bdd : ∀ᵐ y ∂volume.restrict (Icc (-π) π), |g y| ≤ M) :
    (∫ y in Icc (-π) π, f y * g y =
      ∫ y in Icc (-π) π, robinPolarize b f y * robinPolarize b g y) ↔
      volume (polarizeDisagreementZero b ((Icc (-π) π).indicator f)
        ((Icc (-π) π).indicator g)) = 0 := by
  rw [← integral_indicator_Icc_mul f g, ← integral_robinPolarize_mul hb hf_nn g]
  simp only [robinPolarize_apply]
  exact polarizeZero_integral_mul_eq_iff_of_bdd b (indicator_Icc_nonneg_ae hf_nn)
    (indicator_Icc_nonneg_ae hg_nn) (hf.integrable_indicator measurableSet_Icc)
    ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hg)
    (indicator_Icc_abs_le_ae hg_bdd)

/-- Restricted-domain polarization integral inequality on `[-π, π]` for continuous nonnegative
`g`. -/
theorem robinPolarize_setIntegral_mul_le_of_continuousOn {b : ℝ} (hb : b ∈ Icc (-π) π)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hg : ContinuousOn g (Icc (-π) π)) (hg_nn : ∀ y ∈ Icc (-π) π, 0 ≤ g y) :
    ∫ y in Icc (-π) π, f y * g y ≤
      ∫ y in Icc (-π) π, robinPolarize b f y * robinPolarize b g y := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact robinPolarize_setIntegral_mul_le hb hf hf_nn
    (hg.aestronglyMeasurable measurableSet_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono hg_nn)
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy)

/-- Restricted-domain polarization equality characterization on `[-π, π]` for continuous
nonnegative `g`. -/
theorem robinPolarize_setIntegral_mul_eq_iff_of_continuousOn {b : ℝ} (hb : b ∈ Icc (-π) π)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hg : ContinuousOn g (Icc (-π) π)) (hg_nn : ∀ y ∈ Icc (-π) π, 0 ≤ g y) :
    (∫ y in Icc (-π) π, f y * g y =
      ∫ y in Icc (-π) π, robinPolarize b f y * robinPolarize b g y) ↔
      volume (polarizeDisagreementZero b ((Icc (-π) π).indicator f)
        ((Icc (-π) π).indicator g)) = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact robinPolarize_setIntegral_mul_eq_iff hb hf hf_nn
    (hg.aestronglyMeasurable measurableSet_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono hg_nn)
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy)

/-- Counterexample witnessing that for `0 ≤ f, g ∈ L¹(ℝ)` without product integrability, both
extended integrals `∫⁻ f g` and `∫⁻ f_H g_H` can equal `⊤` (with `f_H g_H ∉ L¹(ℝ)`) while
`volume (polarizeDisagreementZero b f g) > 0` for `b ∈ (-π, 0) ∪ (0, π)`. -/
theorem erratum2_polar_integral_eq_infinite_disagreement_pos :
    ∃ b ∈ Ioo (-π) 0 ∪ Ioo 0 π, ∃ f g : ℝ → ℝ,
      (∀ y, 0 ≤ f y) ∧ (∀ y, 0 ≤ g y) ∧ Integrable f volume ∧ Integrable g volume ∧
      ¬ Integrable (fun y ↦ polarizeZero b f y * polarizeZero b g y) volume ∧
      (∫⁻ y, ENNReal.ofReal (f y * g y)) = ⊤ ∧
      (∫⁻ y, ENNReal.ofReal (polarizeZero b f y * polarizeZero b g y)) = ⊤ ∧
      0 < volume (polarizeDisagreementZero b f g) := by
  let core : ℝ → ℝ := (Ioo (0 : ℝ) (1 / 2)).indicator fun y ↦ y ^ (-(2 / 3 : ℝ))
  let f : ℝ → ℝ := fun y ↦ core y + (Ioo (2 : ℝ) 3).indicator 1 y
  let g : ℝ → ℝ := fun y ↦ core y + (Ioo (-1 : ℝ) 0).indicator 1 y
  have hcore_nn : ∀ y, 0 ≤ core y :=
    indicator_nonneg fun _ (hz : _ ∈ Ioo (0 : ℝ) (1 / 2)) ↦ Real.rpow_nonneg hz.1.le _
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦
    add_nonneg (hcore_nn y) (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦
    add_nonneg (hcore_nn y) (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  have hcore_int : Integrable core volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).2
      (by norm_num)).integrable_indicator measurableSet_Ioo
  have hIoo_one : ∀ a b : ℝ, Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) volume := fun a b ↦
    (integrableOn_const (hs := by simp [Real.volume_Ioo])).integrable_indicator measurableSet_Ioo
  have hf_int : Integrable f volume := hcore_int.add (hIoo_one 2 3)
  have hg_int : Integrable g volume := hcore_int.add (hIoo_one (-1) 0)
  have hdiv : (∫⁻ y, ENNReal.ofReal (f y * g y)) = ⊤ := by
    by_contra hne
    have hnot : ¬ IntegrableOn (fun y : ℝ ↦ y ^ (-(4 / 3 : ℝ))) (Ioo (0 : ℝ) (1 / 2)) volume := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
    have hsq : ((Ioo (0 : ℝ) (1 / 2)).indicator fun y : ℝ ↦ y ^ (-(4 / 3 : ℝ))) =
        fun y ↦ core y * core y := by
      ext y; by_cases hy : y ∈ Ioo (0 : ℝ) (1 / 2)
      · simp only [core, indicator_of_mem hy, ← Real.rpow_add hy.1]; norm_num
      · dsimp only [core]; rw [indicator_of_notMem hy, indicator_of_notMem hy]; ring
    refine hnot ((integrable_indicator_iff measurableSet_Ioo).1 (hsq ▸
      ⟨hcore_int.1.mul hcore_int.1, hasFiniteIntegral_iff_eNorm.2 ?_⟩))
    refine (lintegral_mono fun y ↦ ?_).trans_lt (lt_top_iff_ne_top.2 hne)
    rw [Real.eNorm_eq_ofReal (mul_nonneg (hcore_nn y) (hcore_nn y))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul
      (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) y))
      (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) y))
      (hcore_nn y) (hf_nn y))
  have hpdiv : (∫⁻ y, ENNReal.ofReal (polarizeZero 1 f y * polarizeZero 1 g y)) = ⊤ :=
    top_unique (hdiv ▸ (lintegral_congr fun y ↦ ENNReal.ofReal_mul (hf_nn y)).trans_le
      ((lintegral_mul_le_polarizeZero 1 hf_int.aemeasurable.ennreal_ofReal
        hg_int.aemeasurable.ennreal_ofReal).trans_eq (lintegral_congr fun y ↦ by
          rw [← ENNReal.ofReal_polarizeZero, ← ENNReal.ofReal_polarizeZero,
            ← ENNReal.ofReal_mul (polarizeZero_nonneg hf_nn 1 y)])))
  have hsub : Ioo (-1 : ℝ) 0 ⊆ polarizeDisagreementZero 1 f g := fun y hy ↦ by
    have href : reflectAt 1 y ∈ Ioo (2 : ℝ) 3 := by
      rw [reflectAt_def]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hf0 : f y = 0 := by
      dsimp only [f, core]
      rw [indicator_of_notMem (fun hm ↦ by linarith [hy.2, hm.1]),
        indicator_of_notMem (fun hm ↦ by linarith [hy.2, hm.1]), zero_add]
    have hg1 : g y = 1 := by
      dsimp only [g, core]
      rw [indicator_of_notMem (fun hm ↦ by linarith [hy.2, hm.1]), indicator_of_mem hy]; norm_num
    have hf1 : f (reflectAt 1 y) = 1 := by
      dsimp only [f, core]
      rw [indicator_of_notMem (fun hm ↦ by linarith [href.1, hm.2]), indicator_of_mem href]
      norm_num
    have hg0 : g (reflectAt 1 y) = 0 := by
      dsimp only [g, core]
      rw [indicator_of_notMem (fun hm ↦ by linarith [href.1, hm.2]),
        indicator_of_notMem (fun hm ↦ by linarith [href.1, hm.2]), zero_add]
    rw [mem_polarizeDisagreementZero_iff, polarHalfLine_of_pos zero_lt_one, mem_Iio]
    exact ⟨by linarith [hy.2], Or.inl ⟨by linarith, by linarith⟩⟩
  exact ⟨1, Or.inr ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩, f, g, hf_nn, hg_nn, hf_int,
    hg_int, fun h ↦ h.lintegral_lt_top.ne hpdiv, hdiv, hpdiv,
    (by norm_num [Real.volume_Ioo] : 0 < volume (Ioo (-1 : ℝ) 0)).trans_le (measure_mono hsub)⟩

/-! ### Symmetric decreasing rearrangement integral inequalities on `ℝ` and `[-π, π]` -/

/-- Unconditional extended Lebesgue integral inequality for symmetric decreasing rearrangement of
a.e.-nonnegative integrable functions on `ℝ`. -/
theorem lintegral_mul_le_realSchwarzRearr_real {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫⁻ y, ENNReal.ofReal (f y * g y)) ≤
      ∫⁻ y, ENNReal.ofReal (realSchwarzRearr f y * realSchwarzRearr g y) := by
  have hL : (fun y ↦ ENNReal.ofReal (f y * g y)) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (f y) * ENNReal.ofReal (g y) :=
    hf_nn.mp (hg_nn.mono fun y hyg hyf ↦ by
      dsimp only; rw [mul_comm, ENNReal.ofReal_mul hyg, mul_comm])
  have hR : (fun y ↦ ENNReal.ofReal (realSchwarzRearr f y * realSchwarzRearr g y)) =ᵐ[volume]
      fun y ↦ TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) y *
        TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) y := by
    filter_upwards [ENNReal.ofReal_realSchwarzRearr_ae hf,
      ENNReal.ofReal_realSchwarzRearr_ae hg] with y hyf hyg
    rw [ENNReal.ofReal_mul (realSchwarzRearr_nonneg f y), hyf, hyg]
  rw [lintegral_congr_ae hL, lintegral_congr_ae hR]
  exact TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul volume
    hf.aemeasurable.ennreal_ofReal hg.aemeasurable.ennreal_ofReal

/-- Bochner Hardy–Littlewood integral inequality for `realSchwarzRearr` under product
integrability of the rearranged pair. -/
theorem realSchwarzRearr_integral_mul_le {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume) (hg : Integrable g volume)
    (hfg : Integrable (fun y ↦ realSchwarzRearr f y * realSchwarzRearr g y) volume) :
    ∫ y, f y * g y ≤ ∫ y, realSchwarzRearr f y * realSchwarzRearr g y :=
  integral_mul_le_realSchwarzRearr hf_nn hg_nn hf hg hfg

/-- Characterization of equality in the Bochner Hardy–Littlewood inequality for
`realSchwarzRearr` under product integrability of the rearranged pair. -/
theorem realSchwarzRearr_integral_mul_eq_iff {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume) (hg : Integrable g volume)
    (hfg : Integrable (fun y ↦ realSchwarzRearr f y * realSchwarzRearr g y) volume) :
    (∫ y, f y * g y = ∫ y, realSchwarzRearr f y * realSchwarzRearr g y) ↔
      (volume.prod volume) (schwarzDisagreementSet f g) = 0 :=
  integral_mul_eq_realSchwarzRearr_iff hf_nn hg_nn hf hg hfg

/-- Bochner Hardy–Littlewood integral inequality for `realSchwarzRearr` when `f, g ∈ L¹(ℝ)` and
`g` is essentially bounded. -/
theorem realSchwarzRearr_integral_mul_le_of_bdd {f g : ℝ → ℝ} {M : ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume) (hg : Integrable g volume)
    (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) :
    ∫ y, f y * g y ≤ ∫ y, realSchwarzRearr f y * realSchwarzRearr g y :=
  integral_mul_le_realSchwarzRearr hf_nn hg_nn hf hg (hf.realSchwarzRearr_mul_of_bdd hg_bdd)

/-- Equality characterization for `realSchwarzRearr` when `f, g ∈ L¹(ℝ)` and `g` is essentially
bounded. -/
theorem realSchwarzRearr_integral_mul_eq_iff_of_bdd {f g : ℝ → ℝ} {M : ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume)
    (hg : Integrable g volume) (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) :
    (∫ y, f y * g y = ∫ y, realSchwarzRearr f y * realSchwarzRearr g y) ↔
      (volume.prod volume) (schwarzDisagreementSet f g) = 0 :=
  integral_mul_eq_realSchwarzRearr_iff hf_nn hg_nn hf hg (hf.realSchwarzRearr_mul_of_bdd hg_bdd)

private lemma integral_robinSDR_mul (f g : ℝ → ℝ) :
    ∫ y, robinSDR f y * robinSDR g y = ∫ y in Icc (-π) π, robinSDR f y * robinSDR g y := by
  have heq : (fun y ↦ robinSDR f y * robinSDR g y) =
      (Icc (-π) π).indicator (fun y ↦ robinSDR f y * robinSDR g y) := by
    ext y
    by_cases hy : y ∈ Icc (-π) π
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy,
        robinSDR_eq_zero_of_notMem_Ioo f fun hm ↦ hy (Ioo_subset_Icc_self hm), zero_mul]
  conv_lhs => rw [heq]
  rw [integral_indicator measurableSet_Icc]

/-- Restricted-domain Hardy–Littlewood inequality on `[-π, π]` for integrable nonnegative `f, g`
with `g` bounded on `[-π, π]`. -/
theorem robinSDR_setIntegral_mul_le {f g : ℝ → ℝ} {M : ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hg : IntegrableOn g (Icc (-π) π) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] g)
    (hg_bdd : ∀ᵐ y ∂volume.restrict (Icc (-π) π), |g y| ≤ M) :
    ∫ y in Icc (-π) π, f y * g y ≤ ∫ y in Icc (-π) π, robinSDR f y * robinSDR g y := by
  rw [← integral_indicator_Icc_mul f g, ← integral_robinSDR_mul f g]
  simp only [robinSDR_apply]
  exact realSchwarzRearr_integral_mul_le_of_bdd (indicator_Icc_nonneg_ae hf_nn)
    (indicator_Icc_nonneg_ae hg_nn) (hf.integrable_indicator measurableSet_Icc)
    (hg.integrable_indicator measurableSet_Icc) (indicator_Icc_abs_le_ae hg_bdd)

/-- Restricted-domain Hardy–Littlewood equality characterization on `[-π, π]` for integrable
nonnegative `f, g` with `g` bounded on `[-π, π]`. -/
theorem robinSDR_setIntegral_mul_eq_iff {f g : ℝ → ℝ} {M : ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hg : IntegrableOn g (Icc (-π) π) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] g)
    (hg_bdd : ∀ᵐ y ∂volume.restrict (Icc (-π) π), |g y| ≤ M) :
    (∫ y in Icc (-π) π, f y * g y = ∫ y in Icc (-π) π, robinSDR f y * robinSDR g y) ↔
      (volume.prod volume) (schwarzDisagreementSet ((Icc (-π) π).indicator f)
        ((Icc (-π) π).indicator g)) = 0 := by
  rw [← integral_indicator_Icc_mul f g, ← integral_robinSDR_mul f g]
  simp only [robinSDR_apply]
  exact realSchwarzRearr_integral_mul_eq_iff_of_bdd (indicator_Icc_nonneg_ae hf_nn)
    (indicator_Icc_nonneg_ae hg_nn) (hf.integrable_indicator measurableSet_Icc)
    (hg.integrable_indicator measurableSet_Icc) (indicator_Icc_abs_le_ae hg_bdd)

/-- Restricted-domain Hardy–Littlewood inequality on `[-π, π]` for continuous nonnegative `g`. -/
theorem robinSDR_setIntegral_mul_le_of_continuousOn {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hg : ContinuousOn g (Icc (-π) π)) (hg_nn : ∀ y ∈ Icc (-π) π, 0 ≤ g y) :
    ∫ y in Icc (-π) π, f y * g y ≤ ∫ y in Icc (-π) π, robinSDR f y * robinSDR g y := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact robinSDR_setIntegral_mul_le hf hf_nn hg.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono hg_nn)
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy)

/-- Counterexample witnessing that for `0 ≤ f, g ∈ L¹(ℝ)` without product integrability, both
extended integrals `∫⁻ f g` and `∫⁻ f# g#` can equal `⊤` (with `f# g# ∉ L¹(ℝ)`) while
`(volume.prod volume) (schwarzDisagreementSet f g) > 0`. -/
theorem erratum3_sdr_integral_eq_infinite_disagreement_pos :
    ∃ f g : ℝ → ℝ,
      (∀ y, 0 ≤ f y) ∧ (∀ y, 0 ≤ g y) ∧ Integrable f volume ∧ Integrable g volume ∧
      ¬ Integrable (fun y ↦ realSchwarzRearr f y * realSchwarzRearr g y) volume ∧
      (∫⁻ y, ENNReal.ofReal (f y * g y)) = ⊤ ∧
      (∫⁻ y, ENNReal.ofReal (realSchwarzRearr f y * realSchwarzRearr g y)) = ⊤ ∧
      0 < (volume.prod volume) (schwarzDisagreementSet f g) :=
  exists_realSchwarzRearr_mul_not_integrable_disagreement_pos

/-! ### Maximum principle for solutions of the Robin Poisson problem -/

private lemma robinSDR_zero : robinSDR 0 = 0 := by
  ext y
  rw [robinSDR_apply, realSchwarzRearr_apply]
  have h0 : (fun z : ℝ ↦ ENNReal.ofReal ((Icc (-π) π).indicator (0 : ℝ → ℝ) z)) = 0 := by
    ext z; simp
  rw [h0]
  have hle : TauCeti.schwarzRearrangement volume (0 : ℝ → ℝ≥0∞) y ≤ 0 :=
    (TauCeti.schwarzRearrangement_le_essSup volume 0 y).trans (by simp)
  rw [nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero, Pi.zero_apply]

private lemma integrableOn_greenRobinSDR_mul_robinSDR {α x₀ : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume) (hx₀ : x₀ ∈ Icc (-π) π) (hα : 0 < α) :
    IntegrableOn (fun y ↦ greenRobinSDR α x₀ y * robinSDR f y) (Icc (-π) π) volume := by
  let S := Icc (-π) π
  have hreal_eq : robinSDR (greenRobin α x₀) = realSchwarzRearr (S.indicator (greenRobin α x₀)) :=
    funext fun y ↦ robinSDR_apply _ y
  have hmeas : AEStronglyMeasurable (greenRobinSDR α x₀) (volume.restrict S) :=
    ((measurable_realSchwarzRearr (S.indicator (greenRobin α x₀))).aestronglyMeasurable.congr
      (hreal_eq ▸ (greenRobinSDR_ae_eq_robinSDR hα hx₀).symm))
  have hbdd : ∀ᵐ y ∂volume.restrict S, ‖greenRobinSDR α x₀ y‖ ≤ greenRobin α 0 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (greenRobinSDR_pos hα hx₀ hy)]
    exact (greenRobinSDR_le_zero hα hx₀ hy).trans
      (greenRobin_le_zero_zero hα ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩ hy)
  have h_bdd_mul := (IntegrableOn.robinSDR hf).bdd_mul hmeas hbdd
  exact ⟨h_bdd_mul.1, h_bdd_mul.2⟩

private lemma greenRobin_zero_indicator_reflectAt_lt {α b y : ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hy : y ∈ polarHalfLine b ∩ Icc (-π) π) :
    (Icc (-π) π).indicator (greenRobin α 0) (reflectAt b y) <
      (Icc (-π) π).indicator (greenRobin α 0) y := by
  let S := Icc (-π) π
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  rw [indicator_of_mem hy.2]
  by_cases href : reflectAt b y ∈ S
  · rw [indicator_of_mem href]
    have habs_lt : |y| < |reflectAt b y| := by
      rcases hb with hb_neg | hb_pos
      · rw [mem_inter_iff, polarHalfLine_of_neg hb_neg.2, mem_Ioi] at hy
        rw [reflectAt_def, abs_of_neg (by linarith [hb_neg.2, hy.1] : 2 * b - y < 0)]
        exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hb_neg.2]⟩
      · rw [mem_inter_iff, polarHalfLine_of_pos hb_pos.1, mem_Iio] at hy
        rw [reflectAt_def, abs_of_pos (by linarith [hb_pos.1, hy.1] : 0 < 2 * b - y)]
        exact abs_lt.mpr ⟨by linarith [hb_pos.1], by linarith [hy.1]⟩
    simp only [greenRobin_apply, zero_sub, abs_neg]
    linarith
  · rw [indicator_of_notMem href]
    exact greenRobin_pos hα h0 hy.2

private lemma robinPolarize_ae_eq_of_disagreement_greenRobin_zero {α b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π)
    (hvol : volume (polarizeDisagreementZero b ((Icc (-π) π).indicator f)
      ((Icc (-π) π).indicator (greenRobin α 0))) = 0) :
    robinPolarize b f =ᵐ[volume.restrict (Icc (-π) π)] f := by
  let S := Icc (-π) π
  let f_ext := S.indicator f
  let g_ext := S.indicator (greenRobin α 0)
  let N := polarizeDisagreementZero b f_ext g_ext
  have hN0 : ∀ᵐ z ∂volume, z ∉ N := compl_mem_ae_iff.mpr hvol
  have hNref : ∀ᵐ z ∂volume, reflectAt b z ∉ N :=
    (measurePreserving_reflectAt b).quasiMeasurePreserving.ae hN0
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hN0, hNref] with z hz hz_ref hzS
  rw [robinPolarize_apply, ← indicator_of_mem (f := f) hzS]
  change polarizeZero b f_ext z = f_ext z
  rcases hb with hb_neg | hb_pos
  · rw [polarizeZero_of_neg hb_neg.2]
    rcases lt_trichotomy z b with hzb | rfl | hbz
    · have href_mem : reflectAt b z ∈ polarHalfLine b ∩ S := by
        rw [polarHalfLine_of_neg hb_neg.2, mem_inter_iff, mem_Ioi, reflectAt_def]
        exact ⟨by linarith [hzS.1], ⟨by linarith [hzS.1], by linarith [hzS.1, hb_neg.2]⟩⟩
      have hnot_lt : ¬ f_ext (reflectAt b z) < f_ext z := by
        intro hlt
        apply hz_ref
        rw [mem_polarizeDisagreementZero_iff]
        refine ⟨href_mem.1, Or.inl ⟨?_, ?_⟩⟩
        · simpa only [reflectAt_involutive] using hlt
        · simpa only [g_ext, reflectAt_involutive] using
            greenRobin_zero_indicator_reflectAt_lt hα (Or.inl hb_neg) href_mem
      rw [polarizeRight_of_lt _ hzb, min_eq_left (not_lt.mp hnot_lt)]
    · exact polarizeRight_self z f_ext
    · have hz_half : z ∈ polarHalfLine b ∩ S := by
        rw [polarHalfLine_of_neg hb_neg.2, mem_inter_iff, mem_Ioi]; exact ⟨hbz, hzS⟩
      have hnot_lt : ¬ f_ext z < f_ext (reflectAt b z) := by
        intro hlt
        apply hz
        rw [mem_polarizeDisagreementZero_iff]
        exact ⟨hz_half.1, Or.inl ⟨hlt,
          greenRobin_zero_indicator_reflectAt_lt hα (Or.inl hb_neg) hz_half⟩⟩
      rw [polarizeRight_of_ge _ hbz.le, max_eq_left (not_lt.mp hnot_lt)]
  · rw [polarizeZero_of_pos hb_pos.1]
    rcases lt_trichotomy z b with hzb | rfl | hbz
    · have hz_half : z ∈ polarHalfLine b ∩ S := by
        rw [polarHalfLine_of_pos hb_pos.1, mem_inter_iff, mem_Iio]; exact ⟨hzb, hzS⟩
      have hnot_lt : ¬ f_ext z < f_ext (reflectAt b z) := by
        intro hlt
        apply hz
        rw [mem_polarizeDisagreementZero_iff]
        exact ⟨hz_half.1, Or.inl ⟨hlt,
          greenRobin_zero_indicator_reflectAt_lt hα (Or.inr hb_pos) hz_half⟩⟩
      rw [polarizeLeft_of_le _ hzb.le, max_eq_left (not_lt.mp hnot_lt)]
    · exact polarizeLeft_self z f_ext
    · have href_mem : reflectAt b z ∈ polarHalfLine b ∩ S := by
        rw [polarHalfLine_of_pos hb_pos.1, mem_inter_iff, mem_Iio, reflectAt_def]
        exact ⟨by linarith [hzS.2], ⟨by linarith [hzS.2, hb_pos.1], by linarith [hzS.2]⟩⟩
      have hnot_lt : ¬ f_ext (reflectAt b z) < f_ext z := by
        intro hlt
        apply hz_ref
        rw [mem_polarizeDisagreementZero_iff]
        refine ⟨href_mem.1, Or.inl ⟨?_, ?_⟩⟩
        · simpa only [reflectAt_involutive] using hlt
        · simpa only [g_ext, reflectAt_involutive] using
            greenRobin_zero_indicator_reflectAt_lt hα (Or.inr hb_pos) href_mem
      rw [polarizeLeft_of_gt _ hbz, min_eq_left (not_lt.mp hnot_lt)]

private lemma robinSolution_three_step_chain {α b x : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Icc (-π) π) (hx : x ∈ Icc (-π) π)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    let S := Icc (-π) π
    let I₁ := ∫ y in S, robinPolarize b f y * robinPolarize b (greenRobin α x) y
    let I₂ := ∫ y in S, greenRobinSDR α x y * robinSDR f y
    robinSolution α f x ≤ I₁ ∧ I₁ ≤ I₂ ∧ I₂ ≤ robinSolution α (robinSDR f) 0 ∧
      (robinSolution α f x = I₁ ↔
        volume (polarizeDisagreementZero b (S.indicator f) (S.indicator (greenRobin α x))) = 0) ∧
      (x ≠ 0 → ¬ f =ᵐ[volume.restrict S] 0 → I₂ < robinSolution α (robinSDR f) 0) := by
  let S := Icc (-π) π
  have hG_cont : ContinuousOn (greenRobin α x) S :=
    ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hG_nn : ∀ y ∈ S, 0 ≤ greenRobin α x y := fun y hy ↦ (greenRobin_pos hα hx hy).le
  have hsol_eq : robinSolution α f x = ∫ y in S, f y * greenRobin α x y := by
    rw [robinSolution_apply]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ mul_comm _ _
  have hstep1 : robinSolution α f x ≤
      ∫ y in S, robinPolarize b f y * robinPolarize b (greenRobin α x) y := by
    rw [hsol_eq]
    exact robinPolarize_setIntegral_mul_le_of_continuousOn hb hf hf_nn hG_cont hG_nn
  have hstep1_iff : robinSolution α f x =
      (∫ y in S, robinPolarize b f y * robinPolarize b (greenRobin α x) y) ↔
        volume (polarizeDisagreementZero b (S.indicator f) (S.indicator (greenRobin α x))) = 0 := by
    rw [hsol_eq]
    exact robinPolarize_setIntegral_mul_eq_iff_of_continuousOn hb hf hf_nn hG_cont hG_nn
  have hstep2 : (∫ y in S, robinPolarize b f y * robinPolarize b (greenRobin α x) y) ≤
      ∫ y in S, greenRobinSDR α x y * robinSDR f y := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
    have hM_nn : 0 ≤ M := (norm_nonneg (greenRobin α x 0)).trans
      (hM 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
    have hGb_bdd : ∀ᵐ y ∂volume.restrict S, |robinPolarize b (greenRobin α x) y| ≤ M := by
      refine ae_restrict_of_ae (Eventually.of_forall fun y ↦ ?_)
      have hind_bdd : ∀ z, |S.indicator (greenRobin α x) z| ≤ M := fun z ↦ by
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz]; simpa [Real.norm_eq_abs] using hM z hz
        · rw [indicator_of_notMem hz, abs_zero]; exact hM_nn
      rw [robinPolarize_apply]
      rcases lt_trichotomy b 0 with hb0 | rfl | hb0
      · rw [polarizeZero_of_neg hb0, polarizeRight_def]
        split_ifs
        · rcases max_choice (S.indicator (greenRobin α x) y)
            (S.indicator (greenRobin α x) (reflectAt b y)) with hm | hm <;>
            rw [hm] <;> exact hind_bdd _
        · rcases min_choice (S.indicator (greenRobin α x) y)
            (S.indicator (greenRobin α x) (reflectAt b y)) with hm | hm <;>
            rw [hm] <;> exact hind_bdd _
      · simpa using hind_bdd y
      · rw [polarizeZero_of_pos hb0, polarizeLeft_def]
        split_ifs
        · rcases max_choice (S.indicator (greenRobin α x) y)
            (S.indicator (greenRobin α x) (reflectAt b y)) with hm | hm <;>
            rw [hm] <;> exact hind_bdd _
        · rcases min_choice (S.indicator (greenRobin α x) y)
            (S.indicator (greenRobin α x) (reflectAt b y)) with hm | hm <;>
            rw [hm] <;> exact hind_bdd _
    have hG_ae : 0 ≤ᵐ[volume.restrict S] greenRobin α x :=
      (ae_restrict_mem measurableSet_Icc).mono hG_nn
    have hraw := robinSDR_setIntegral_mul_le (IntegrableOn.robinPolarize hf b)
      (ae_restrict_of_ae (robinPolarize_nonneg_ae b hf_nn))
      (IntegrableOn.robinPolarize hG_cont.integrableOn_Icc b)
      (ae_restrict_of_ae (robinPolarize_nonneg_ae b hG_ae)) hGb_bdd
    have hrhs_eq : (∫ y in S, robinSDR (robinPolarize b f) y *
        robinSDR (robinPolarize b (greenRobin α x)) y) =
        ∫ y in S, greenRobinSDR α x y * robinSDR f y := by
      rw [robinSDR_robinPolarize hb hf.aemeasurable,
        robinSDR_robinPolarize hb hG_cont.integrableOn_Icc.aemeasurable]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (greenRobinSDR_ae_eq_robinSDR hα hx)] with y hy hyS
      rw [hy hyS, mul_comm]
    exact hraw.trans_eq hrhs_eq
  have hint_lhs : IntegrableOn (fun y ↦ greenRobinSDR α x y * robinSDR f y) S volume :=
    integrableOn_greenRobinSDR_mul_robinSDR hf hx hα
  have hint_rhs : IntegrableOn (fun y ↦ greenRobin α 0 y * robinSDR f y) S volume :=
    integrableOn_greenRobin_mul α 0 (IntegrableOn.robinSDR hf)
  have hle_pt : ∀ y ∈ S, greenRobinSDR α x y * robinSDR f y ≤ greenRobin α 0 y * robinSDR f y :=
    fun y hy ↦ mul_le_mul_of_nonneg_right (greenRobinSDR_le_zero hα hx hy) (robinSDR_nonneg f y)
  have hstep3 :
      (∫ y in S, greenRobinSDR α x y * robinSDR f y) ≤ robinSolution α (robinSDR f) 0 := by
    rw [robinSolution_apply]
    exact setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hle_pt
  refine ⟨hstep1, hstep2, hstep3, hstep1_iff, fun hx_ne hf_ne ↦ ?_⟩
  refine lt_of_le_of_ne hstep3 fun heq ↦ ?_
  rw [robinSolution_apply] at heq
  have hae_eq : (fun y ↦ greenRobinSDR α x y * robinSDR f y) =ᵐ[volume.restrict S]
      fun y ↦ greenRobin α 0 y * robinSDR f y := by
    have hdiff_zero : ∫ y in S, (greenRobin α 0 y * robinSDR f y -
        greenRobinSDR α x y * robinSDR f y) = 0 := by
      rw [integral_sub hint_rhs hint_lhs, heq, sub_self]
    have hdiff_nn : 0 ≤ᵐ[volume.restrict S] fun y ↦
        greenRobin α 0 y * robinSDR f y - greenRobinSDR α x y * robinSDR f y :=
      (ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ sub_nonneg.mpr (hle_pt y hy)
    exact ((setIntegral_eq_zero_iff_of_nonneg_ae hdiff_nn (hint_rhs.sub hint_lhs)).mp
      hdiff_zero).mono fun y hy ↦ (sub_eq_zero.mp hy).symm
  have hlam := supportMeasure_mem_Ioc hf_ne
  let J := Ioo (0 : ℝ) (supportMeasure f / 2)
  have hJ_sub : J ⊆ S := fun y hy ↦ ⟨by linarith [Real.pi_pos, hy.1], by linarith [hy.2, hlam.2]⟩
  have hsub_null : J ⊆ {y | ¬ (y ∈ S → greenRobinSDR α x y * robinSDR f y =
      greenRobin α 0 y * robinSDR f y)} := by
    intro y hy h_imp
    exact (mul_lt_mul_of_pos_right (greenRobinSDR_lt_zero_of_ne hα hx hx_ne
      (hJ_sub hy)) (robinSDR_pos_of_mem_Ioo_supportMeasure hf hf_nn hf_ne
      ⟨by linarith [hy.1, hlam.1], hy.2⟩ hy.1.ne')).ne (h_imp (hJ_sub hy))
  have hJ_pos : 0 < volume J := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith [hlam.1])
  exact hJ_pos.ne' (measure_mono_null hsub_null
    (ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp hae_eq)))

/-- Pointwise dominance `u_f(x) ≤ u_{f#}(0)` for all `x ∈ [-π, π]`. -/
theorem robinSolution_le_robinSolution_robinSDR_zero {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {x : ℝ} (hx : x ∈ Icc (-π) π) :
    robinSolution α f x ≤ robinSolution α (robinSDR f) 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-π) π := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  obtain ⟨h1, h2, h3, _, _⟩ := robinSolution_three_step_chain hα h0 hx hf hf_nn
  exact h1.trans (h2.trans h3)

/-- The Robin solution `u_{f#}` for the symmetric decreasing rearrangement attains its maximum on
`[-π, π]` at the origin `0`. -/
theorem robinSolution_robinSDR_at_zero_eq_sSup {α : ℝ} {f : ℝ → ℝ} (_hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (_hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    sSup (robinSolution α (robinSDR f) '' Icc (-π) π) = robinSolution α (robinSDR f) 0 := by
  let S := Icc (-π) π
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hconc := concaveOn_robinSolution (α := α) (IntegrableOn.robinSDR hf)
    (ae_restrict_of_ae (Eventually.of_forall (robinSDR_nonneg f)))
  have hle_zero : ∀ x ∈ S, robinSolution α (robinSDR f) x ≤ robinSolution α (robinSDR f) 0 := by
    intro x hx
    have hnx : -x ∈ S := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have heven : robinSolution α (robinSDR f) (-x) = robinSolution α (robinSDR f) x := by
      have hfun : (fun y ↦ robinSDR f (-y)) = robinSDR f := funext (robinSDR_even f)
      simpa only [hfun] using robinSolution_neg_symm α (robinSDR f) x
    have hmid := hconc.2 hx hnx (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, heven] at hmid
    have hcomb : (1 / 2 : ℝ) * x + (1 / 2) * (-x) = 0 := by ring
    rw [hcomb] at hmid
    linarith
  exact le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) (by rintro _ ⟨x, hx, rfl⟩; exact hle_zero x hx))
    (le_csSup (isCompact_Icc.bddAbove_image
      (continuousOn_robinSolution (IntegrableOn.robinSDR hf))) ⟨0, h0, rfl⟩)

private lemma exists_Ioo_subset_nhdsWithin_Icc {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-π) π) {V : Set ℝ}
    (hV : V ∈ 𝓝[Icc (-π) π] x₀) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ V ∧ Ioo a b ⊆ Icc (-π) π := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let r := min δ π
  have hr_pos : 0 < r := lt_min hδ_pos Real.pi_pos
  rcases le_or_gt x₀ 0 with hx₀_le | hx₀_pos
  · have hsub_Icc : Ioo x₀ (x₀ + r) ⊆ Icc (-π) π := fun y hy ↦
      ⟨hx₀.1.trans hy.1.le, by linarith [hy.2, min_le_right δ π]⟩
    refine ⟨x₀, x₀ + r, by linarith, fun y hy ↦ hδ_sub ⟨?_, hsub_Icc hy⟩, hsub_Icc⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
    exact (sub_lt_iff_lt_add'.mpr hy.2).trans_le (min_le_left δ π)
  · have hsub_Icc : Ioo (x₀ - r) x₀ ⊆ Icc (-π) π := fun y hy ↦
      ⟨by linarith [hy.1, min_le_right δ π], hy.2.le.trans hx₀.2⟩
    refine ⟨x₀ - r, x₀, by linarith, fun y hy ↦ hδ_sub ⟨?_, hsub_Icc hy⟩, hsub_Icc⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2), neg_sub]
    exact (sub_lt_comm.mp hy.1).trans_le (min_le_left δ π)

/-- Identification of the `L^∞` seminorm `eLpNorm (robinSolution α f) ⊤` on `[-π, π]` with
`ENNReal.ofReal (sSup (robinSolution α f '' [-π, π]))`. -/
theorem eLpNorm_top_robinSolution_eq_ofReal_sSup {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    eLpNorm (robinSolution α f) ⊤ (volume.restrict (Icc (-π) π)) =
      ENNReal.ofReal (sSup (robinSolution α f '' Icc (-π) π)) := by
  let S := Icc (-π) π
  let μ := volume.restrict S
  let u := robinSolution α f
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hu_cont : ContinuousOn u S := continuousOn_robinSolution hf
  have hu_meas : AEStronglyMeasurable u μ := hu_cont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hu_cont
  let M := sSup (u '' S)
  have hM_eq : M = u x₀ := le_antisymm
    (csSup_le (Set.Nonempty.image u ⟨0, h0⟩) (by rintro _ ⟨x, hx, rfl⟩; exact hx₀_max hx))
    (le_csSup (isCompact_Icc.bddAbove_image hu_cont) ⟨x₀, hx₀, rfl⟩)
  have hM_nn : 0 ≤ M := hM_eq ▸ robinSolution_nonneg hα hf_nn hx₀
  have hupper : eLpNormEssSup u μ ≤ ENNReal.ofReal M := by
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (robinSolution_nonneg hα hf_nn hx), hM_eq]
    exact hx₀_max hx
  have hlower : ENNReal.ofReal M ≤ eLpNormEssSup u μ := by
    have hfin : eLpNormEssSup u μ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    by_contra hlt
    push Not at hlt
    let t := max 0 ((eLpNormEssSup u μ).toReal + M) / 2
    have ht_nn : 0 ≤ t := by positivity
    have ht_lt : t < u x₀ := by
      rw [← hM_eq]
      dsimp only [t]
      rcases le_or_gt ((eLpNormEssSup u μ).toReal + M) 0 with hnp | hpos
      · rw [max_eq_left hnp, zero_div]
        exact (ENNReal.toReal_nonneg.trans_lt hlt)
      · rw [max_eq_right hpos.le]
        linarith
    have hV : u ⁻¹' Ioi t ∈ 𝓝[S] x₀ := (hu_cont x₀ hx₀) (Ioi_mem_nhds ht_lt)
    obtain ⟨a, b, hab, hab_sub, hab_Icc⟩ := exists_Ioo_subset_nhdsWithin_Icc hx₀ hV
    have hsub_meas : Ioo a b ⊆ {x | ENNReal.ofReal t < ‖u x‖ₑ} ∩ S := by
      intro y hy
      have hy_gt : t < u y := hab_sub hy
      have hyS : y ∈ S := hab_Icc hy
      refine ⟨?_, hyS⟩
      dsimp only [u]
      rw [mem_ofPred_eq, Real.eNorm_eq_ofReal (robinSolution_nonneg hα hf_nn hyS)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_nn).mpr hy_gt
    have hmeas_pos : 0 < μ {x | ENNReal.ofReal t < ‖u x‖ₑ} := by
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact ((by simp [Real.volume_Ioo, hab] : 0 < volume (Ioo a b)).trans_le
        (measure_mono hsub_meas))
    have ht_le_ess : ENNReal.ofReal t ≤ eLpNormEssSup u μ := by
      rw [eLpNormEssSup_eq_essSup_eNorm]
      by_contra hnot
      push Not at hnot
      exact hmeas_pos.ne' (measure_mono_null
        (fun x (hx : ENNReal.ofReal t < ‖u x‖ₑ) ↦ hnot.trans hx)
        (meas_essSup_lt (μ := μ) (f := fun x ↦ ‖u x‖ₑ)))
    have ht_le_toReal : t ≤ (eLpNormEssSup u μ).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp ht_le_ess
    dsimp only [t] at ht_le_toReal
    have hmax_le :
        ((eLpNormEssSup u μ).toReal + M) / 2 ≤ max 0 ((eLpNormEssSup u μ).toReal + M) / 2 :=
      div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
    linarith
  rw [eLpNorm_exponent_top hu_meas]
  exact le_antisymm hupper hlower

/-- Sharp `sSup` maximum principle `sSup (u_f '' [-π, π]) ≤ sSup (u_{f#} '' [-π, π]) = u_{f#}(0)`
with equality if and only if `f = f#` a.e. on `[-π, π]`. -/
theorem robinSolution_max_le_robinSDR {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    sSup (robinSolution α f '' Icc (-π) π) ≤
      sSup (robinSolution α (robinSDR f) '' Icc (-π) π) ∧
    sSup (robinSolution α (robinSDR f) '' Icc (-π) π) =
      robinSolution α (robinSDR f) 0 ∧
    (sSup (robinSolution α f '' Icc (-π) π) =
      sSup (robinSolution α (robinSDR f) '' Icc (-π) π) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinSDR f) := by
  let S := Icc (-π) π
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hzero_eq := robinSolution_robinSDR_at_zero_eq_sSup hα hf hf_nn
  have hle : sSup (robinSolution α f '' S) ≤ sSup (robinSolution α (robinSDR f) '' S) := by
    rw [hzero_eq]
    refine csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact robinSolution_le_robinSolution_robinSDR_zero hα hf hf_nn hx
  refine ⟨hle, hzero_eq, fun heq ↦ ?_, fun hae ↦ ?_⟩
  · by_contra hne
    have hf_ne : ¬ f =ᵐ[volume.restrict S] 0 := fun hf0 ↦ hne <| by
      rw [robinSDR_congr_ae hf0, robinSDR_zero]; exact hf0
    have hu_cont : ContinuousOn (robinSolution α f) S := continuousOn_robinSolution hf
    obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hu_cont
    have hsup_eq : sSup (robinSolution α f '' S) = robinSolution α f x₀ := le_antisymm
      (csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) (by rintro _ ⟨x, hx, rfl⟩; exact hx₀_max hx))
      (le_csSup (isCompact_Icc.bddAbove_image hu_cont) ⟨x₀, hx₀, rfl⟩)
    have hval_eq : robinSolution α f x₀ = robinSolution α (robinSDR f) 0 := by
      rw [← hsup_eq, heq, hzero_eq]
    rcases eq_or_ne x₀ 0 with rfl | hx₀_ne
    · obtain ⟨b, hb, hb_ne⟩ := exists_polarize_ne_ae_of_ne_robinSDR hf hf_nn hne
      have hb_Icc : b ∈ S := hb.elim
        (fun h ↦ ⟨h.1.le, h.2.le.trans Real.pi_pos.le⟩)
        (fun h ↦ ⟨by linarith [Real.pi_pos, h.1], h.2.le⟩)
      obtain ⟨h1, h2, h3, h1_iff, _⟩ := robinSolution_three_step_chain hα hb_Icc h0 hf hf_nn
      have h1_eq : robinSolution α f 0 =
          ∫ y in S, robinPolarize b f y * robinPolarize b (greenRobin α 0) y :=
        le_antisymm h1 (by linarith [h2, h3, hval_eq])
      exact hb_ne (robinPolarize_ae_eq_of_disagreement_greenRobin_zero hα hb (h1_iff.mp h1_eq))
    · obtain ⟨h1, h2, _, _, h3_lt⟩ := robinSolution_three_step_chain hα h0 hx₀ hf hf_nn
      exact ((h1.trans h2).trans_lt (h3_lt hx₀_ne hf_ne)).ne hval_eq
  · have himg : robinSolution α f '' S = robinSolution α (robinSDR f) '' S := by
      ext z; simp only [mem_image]
      refine ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hxz⟩ ↦ ⟨x, hx, ?_⟩⟩
      · rw [← hxz, robinSolution_congr_ae hae]
      · rw [← hxz, robinSolution_congr_ae hae]
    rw [himg]

/-- Sharp `L^∞` maximum principle `eLpNorm u_f ⊤ ≤ eLpNorm u_{f#} ⊤ = ENNReal.ofReal (u_{f#}(0))`
with equality if and only if `f = f#` a.e. on `[-π, π]`. -/
theorem eLpNorm_top_robinSolution_le_robinSDR {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    eLpNorm (robinSolution α f) ⊤ (volume.restrict (Icc (-π) π)) ≤
      eLpNorm (robinSolution α (robinSDR f)) ⊤ (volume.restrict (Icc (-π) π)) ∧
    eLpNorm (robinSolution α (robinSDR f)) ⊤ (volume.restrict (Icc (-π) π)) =
      ENNReal.ofReal (robinSolution α (robinSDR f) 0) ∧
    (eLpNorm (robinSolution α f) ⊤ (volume.restrict (Icc (-π) π)) =
      eLpNorm (robinSolution α (robinSDR f)) ⊤ (volume.restrict (Icc (-π) π)) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinSDR f) := by
  let S := Icc (-π) π
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have h1_nn : 0 ≤ sSup (robinSolution α f '' S) :=
    (robinSolution_nonneg hα hf_nn h0).trans
      (le_csSup (isCompact_Icc.bddAbove_image (continuousOn_robinSolution hf)) ⟨0, h0, rfl⟩)
  have h2_nn : 0 ≤ sSup (robinSolution α (robinSDR f) '' S) :=
    (robinSolution_nonneg hα
      (ae_restrict_of_ae (Eventually.of_forall (robinSDR_nonneg f))) h0).trans
      (le_csSup (isCompact_Icc.bddAbove_image
        (continuousOn_robinSolution (IntegrableOn.robinSDR hf))) ⟨0, h0, rfl⟩)
  obtain ⟨hle, hzero, heq_iff⟩ := robinSolution_max_le_robinSDR hα hf hf_nn
  rw [eLpNorm_top_robinSolution_eq_ofReal_sSup hα hf hf_nn,
    eLpNorm_top_robinSolution_eq_ofReal_sSup hα (IntegrableOn.robinSDR hf)
      (ae_restrict_of_ae (Eventually.of_forall (robinSDR_nonneg f)))]
  exact ⟨(ENNReal.ofReal_le_ofReal_iff h2_nn).mpr hle, by rw [hzero],
    (ENNReal.ofReal_eq_ofReal_iff h1_nn h2_nn).trans heq_iff⟩

end Papers.arxiv_2312_12535

end
