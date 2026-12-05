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
public import Papers.arxiv_2303_09320.ReflexiveFlux
public import Papers.arxiv_2303_09320.SobolevDefs
public import PaperLib.Analysis.OperatorSemigroup.SunDual

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Dual Duhamel Symmetry, Optimal Weight Minimization, and Reflexive Semigroup $L^p$ Bounds

Dual Duhamel norm symmetry $K_{\omega, q}(S^*) = K_{\omega, p}(S)$ and radius symmetry
$\hat{r}_q^*(\omega) = \hat{r}_p(\omega)$, backward dual weighted $L^q$ cutoff bounds, optimal
weight minimization (Lemma `\ref{LL1p}`), and Theorem `\ref{Th1.2p}` for B. Helffer, *Stability
estimates for semigroups in the Banach case* (`main.tex`,
Sections 3.2–3.3).

## Main declarations

* `Papers.arxiv_2303_09320.duhamelENorm_dualSemigroup_eq`,
  `Papers.arxiv_2303_09320.duhamelNorm_dualSemigroup_eq`,
  `Papers.arxiv_2303_09320.duhamelRadius_dualSemigroup_eq`: dual Duhamel symmetry
  $\hat{r}_q^*(\omega) = \hat{r}_p(\omega)$.
* `Papers.arxiv_2303_09320.weightedLpNorm_backwardDual_w1pCutoff_part_le`,
  `Papers.arxiv_2303_09320.weightedLpNorm_backwardDual_cutoff_part_le`: backward dual weighted
  $L^q$ cutoff bounds.
* `Papers.arxiv_2303_09320.einf_sup_ratio_eq_ofReal_inv_integral`,
  `Papers.arxiv_2303_09320.inf_sup_ratio_eq_inv_integral`: Lemma `\ref{LL1p}` (`\eqref{LL.4p}`).
* `Papers.arxiv_2303_09320.reflexive_semigroup_norm_le_w1p_cutoff`,
  `Papers.arxiv_2303_09320.reflexive_semigroup_norm_le_cutoff`: Theorem `\ref{Th1.2p}`
  (`\eqref{LL.5bis}`) for $W^{1,p}$ and $C^1([0, \infty))$ admissible cutoffs.

## Source correspondence

* `main.tex`:
  - Section 3.2, `\eqref{eq:3.7}`, `\eqref{L2.7p}`, `\eqref{L2.7bisp}` (lines 355–398) —
    `duhamelENorm_dualSemigroup_eq`, `duhamelRadius_dualSemigroup_eq`,
    `weightedLpNorm_backwardDual_w1pCutoff_part_le`, `weightedLpNorm_backwardDual_cutoff_part_le`.
  - Section 3.3, Lemma `\ref{LL1p}` (`\eqref{LL.4p}`, lines 469–487) and Theorem `\ref{Th1.2p}`
    (`\eqref{LL.5bis}`, lines 131–152, 399–505, Footnote 2) — `inf_sup_ratio_eq_inv_integral`,
    `reflexive_semigroup_norm_le_w1p_cutoff`, `reflexive_semigroup_norm_le_cutoff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-! ### Section 4: Dual Duhamel norm symmetry (`\eqref{eq:3.7}`) and backward dual $L^q$ bounds -/

section DualDuhamel

private lemma expWeightedLpENorm_zero_congr_enorm {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {p : ℝ} (hp : 0 < p)
    {f : ℝ → E₁} {g : ℝ → E₂} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) (hnorm : ∀ s, ‖f s‖ₑ = ‖g s‖ₑ) :
    expWeightedLpENorm 0 p (Ioi 0) f = expWeightedLpENorm 0 p (Ioi 0) g := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [expWeightedLpENorm_zero_weight, expWeightedLpENorm_zero_weight,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg]
  congr 1; exact lintegral_congr fun s ↦ by rw [hnorm s]

private lemma dualSemigroup_expShift {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (S : StronglyContinuousSemigroup B)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) (ω : ℝ) :
    (S.dualSemigroup hrefl).expShift ω = (S.expShift ω).dualSemigroup hrefl := by
  ext t φ x; simp [StronglyContinuousSemigroup.expShift_apply]

private lemma dualDuhamelConv_fubini {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (S : StronglyContinuousSemigroup B)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    {wStar : ℝ → StrongDual ℝ B} {uN : ℝ → B} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hwStar_int : ∀ T' : ℝ, 0 < T' → IntegrableOn wStar (Ioo 0 T') volume)
    (huN_aemeas : AEStronglyMeasurable uN volume) (huN_bound : ∀ s, ‖uN s‖ ≤ M) :
    ∫ s in Ioo 0 T, (duhamelConv (S.dualSemigroup hrefl) wStar s) (uN s) =
      ∫ r in Ioo 0 T,
        (wStar r) (duhamelConv S ((Ioo 0 T).indicator (fun τ ↦ uN (T - τ))) (T - r)) := by
  let SStar := S.dualSemigroup hrefl
  let vN : ℝ → B := (Ioo 0 T).indicator (fun τ ↦ uN (T - τ))
  have hvN_aemeas : AEStronglyMeasurable vN (volume.restrict (Ioo 0 T)) :=
    ((huN_aemeas.mono_measure Measure.restrict_le_self).comp_measurePreserving
      (measurePreserving_timeReflect T)).indicator measurableSet_Ioo
  let K : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 < p.1}.indicator
    (fun p ↦ (wStar p.2) (S.realOperator (p.1 - p.2) (uN p.1)))
  obtain ⟨ω₀, M₀, hbS⟩ := S.existsGrowthBound
  let MS : ℝ := M₀ * Real.exp (max ω₀ 0 * T)
  have hMS_nn : 0 ≤ MS := by positivity [hbS.one_le]
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
    refine AEStronglyMeasurable.indicator ?_ (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hS_cont : Continuous (fun q : ℝ × ℝ × B ↦ S.realOperator (q.1 - q.2.1) q.2.2) :=
      continuousOn_univ.mp (S.continuousOn_realOperator_apply
        (continuous_fst.sub (continuous_fst.comp continuous_snd)).continuousOn
        (continuous_snd.comp continuous_snd).continuousOn)
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hwStar_int T hT).aestronglyMeasurable.comp_snd.prodMk
        (hS_cont.comp_aestronglyMeasurable (continuous_fst.aestronglyMeasurable.prodMk
          (continuous_snd.aestronglyMeasurable.prodMk
            (huN_aemeas.mono_measure Measure.restrict_le_self).comp_fst))))
  have hK_int : Integrable K ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
    refine Integrable.mono'
      (Integrable.const_mul ((hwStar_int T hT).norm.comp_snd (volume.restrict (Ioo 0 T))) (MS * M))
      hK_meas ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨s, r⟩ hsr ↦ ?_
    dsimp only [K]; by_cases hrs : r < s
    · rw [indicator_of_mem hrs]
      have hS_le : ‖S.realOperator (s - r)‖ ≤ MS := hbS.norm_le_mul_exp_max_zero_mul_of_le
        (sub_nonneg.mpr hrs.le) (by linarith [hsr.1.2, hsr.2.1])
      calc ‖(wStar r) (S.realOperator (s - r) (uN s))‖
          ≤ ‖wStar r‖ * ‖S.realOperator (s - r) (uN s)‖ := (wStar r).le_opNorm _
        _ ≤ ‖wStar r‖ * (MS * M) := mul_le_mul_of_nonneg_left
            (((S.realOperator (s - r)).le_opNorm (uN s)).trans
              (mul_le_mul hS_le (huN_bound s) (norm_nonneg _) hMS_nn)) (norm_nonneg _)
        _ = (MS * M) * ‖wStar r‖ := by ring
    · rw [indicator_of_notMem hrs, norm_zero]; positivity
  have hlhs_eq : ∫ s in Ioo 0 T, (duhamelConv SStar wStar s) (uN s) =
      ∫ s in Ioo 0 T, ∫ r in Ioo 0 T, K (s, r) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have heval := (ContinuousLinearMap.apply ℝ ℝ (uN s)).integral_comp_comm
      (integrableOn_duhamelConv_integrand SStar (hwStar_int s hs.1)).integrable
    rw [duhamelConv_apply]
    change ContinuousLinearMap.apply ℝ ℝ (uN s)
      (∫ s_1 in Ioo 0 s, SStar.realOperator (s - s_1) (wStar s_1)) = _
    rw [← heval, show (fun r ↦ K (s, r)) =
        (Iio s).indicator (fun r ↦ (wStar r) (S.realOperator (s - r) (uN s))) by
        ext r; by_cases hrs : r < s <;> simp [K, hrs],
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      ← show Ioo 0 s = Iio s ∩ Ioo 0 T from
        Set.ext fun r ↦ ⟨fun h ↦ ⟨h.2, h.1, h.2.trans hs.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
      simp [SStar, StronglyContinuousSemigroup.dualSemigroup_realOperator,
        StronglyContinuousSemigroup.adjointRealOp_apply_apply]
  have hrhs_eq : ∫ r in Ioo 0 T, (wStar r) (duhamelConv S vN (T - r)) =
      ∫ r in Ioo 0 T, ∫ s in Ioo 0 T, K (s, r) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hv_int : IntegrableOn vN (Ioo 0 (T - r)) volume :=
      Integrable.mono' (integrableOn_const (C := M) measure_Ioo_lt_top.ne)
        (hvN_aemeas.mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right (sub_le_self T hr.1.le)) le_rfl))
        (ae_of_all _ fun τ ↦ by
          dsimp [vN]; by_cases hτ : τ ∈ Ioo 0 T <;> simp [hτ, huN_bound (T - τ), hM])
    rw [duhamelConv_apply, ← (wStar r).integral_comp_comm
      (integrableOn_duhamelConv_integrand S hv_int).integrable,
      show (fun s ↦ K (s, r)) =
        (Ioi r).indicator (fun s ↦ (wStar r) (S.realOperator (s - r) (uN s))) by
        ext s; by_cases hrs : r < s <;> simp [K, hrs],
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      ← show Ioo r T = Ioi r ∩ Ioo 0 T from
        Set.ext fun s ↦ ⟨fun h ↦ ⟨h.1, hr.1.trans h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩]
    have hTr_nn : 0 ≤ T - r := sub_nonneg.mpr hr.2.le
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.2.le, ← intervalIntegral.integral_of_le hTr_nn]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s ↦ (wStar r) (S.realOperator (s - r) (uN s))) T (a := 0) (b := T - r)
    rw [sub_zero, sub_sub_cancel] at hcomp
    rw [← hcomp, intervalIntegral.integral_of_le hTr_nn, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hTr_nn, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
      simp [vN, hτ.1, hτ.2.trans (sub_lt_self T hr.1), show T - τ - r = T - r - τ by ring]
  rw [hlhs_eq, hrhs_eq]; exact integral_integral_swap (f := Function.curry K) hK_int

private lemma dualDuhamelConv_pairing_upper {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (S : StronglyContinuousSemigroup B) {p R T : ℝ} (hp : 1 < p)
    (hK : duhamelENorm S 0 p ≠ ⊤)
    (wStar : WeightedHalfLineLp (StrongDual ℝ B) 0 p.conjExponent)
    (vN : ℝ → B) (hT : 0 < T)
    (hvN_lp : expWeightedLpENorm 0 p (Ioi 0) vN < ⊤ ∧
      expWeightedLpNorm 0 p (Ioi 0) vN ≤ R ^ (1 / p)) :
    ∫ r in Ioo 0 T, (wStar r) (duhamelConv S vN (T - r)) ≤
      ‖wStar‖ * duhamelNorm S 0 p * R ^ (1 / p) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have : ENNReal.HolderTriple (ENNReal.ofReal p.conjExponent) (ENNReal.ofReal p) 1 :=
    ennreal_holderTriple_ofReal hpq.symm
  let q := p.conjExponent
  have hp0 := hpq.pos; have hq0 := hpq.symm.pos; have hq1 := hpq.symm.lt.le
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have hwStar_int : ∀ T' : ℝ, 0 < T' →
      IntegrableOn (wStar : ℝ → StrongDual ℝ B) (Ioo 0 T') volume := fun T' _ ↦
    integrableOn_Ioo_of_expWeightedLpENorm_lt_top hq1
      (ofReal_norm_weightedHalfLineLp_eq hq0 wStar ▸ ENNReal.ofReal_lt_top) T'
  have hwStar_mem_ioi : MemLp (wStar : ℝ → StrongDual ℝ B) (ENNReal.ofReal q)
      (volume.restrict (Ioi 0)) := by
    rw [MemLp, ← expWeightedLpENorm_zero_weight q (Ioi 0) wStar,
      ← ofReal_norm_weightedHalfLineLp_eq hq0 wStar]; exact ENNReal.ofReal_lt_top
  have hwStar_mem_ioo : MemLp (fun r ↦ ‖wStar r‖) (ENNReal.ofReal q)
      (volume.restrict (Ioo 0 T)) :=
    hwStar_mem_ioi.norm.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  have hconv_cont : Continuous (duhamelConv S vN) := continuous_duhamelConv S fun T' _ ↦
    integrableOn_Ioo_of_expWeightedLpENorm_lt_top hp.le hvN_lp.1 T'
  have hconv_refl_mem : MemLp (fun r ↦ ‖duhamelConv S vN (T - r)‖) (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 T)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      ((hconv_cont.comp (continuous_const.sub continuous_id)).norm.continuousOn)
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self (ENNReal.ofReal p)
  have hq_norm_le : (∫ r in Ioo 0 T, ‖wStar r‖ ^ q) ^ (1 / q) ≤ ‖wStar‖ := by
    have hw_mem : MemLp (fun s ↦ Real.exp (-(0 * s)) • wStar s) (ENNReal.ofReal q)
        (volume.restrict (Ioo 0 T)) := by
      simpa only [zero_mul, neg_zero, Real.exp_zero, one_smul] using
        hwStar_mem_ioi.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    have hrpow' : expWeightedLpNorm 0 q (Ioo 0 T) wStar ^ q = ∫ r in Ioo 0 T, ‖wStar r‖ ^ q := by
      simpa only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] using
        expWeightedLpNorm_rpow_eq_integral (ω := 0) hq0 hw_mem
    rw [show (∫ r in Ioo 0 T, ‖wStar r‖ ^ q) ^ (1 / q) = expWeightedLpNorm 0 q (Ioo 0 T) wStar by
      rw [← hrpow', ← Real.rpow_mul (expWeightedLpNorm_nonneg _ _ _ _),
        mul_one_div_cancel hq0.ne', Real.rpow_one],
      expWeightedLpNorm_def, norm_weightedHalfLineLp_eq hq0 wStar, expWeightedLpNorm_def]
    refine ENNReal.toReal_mono
      (ofReal_norm_weightedHalfLineLp_eq hq0 wStar ▸ ENNReal.ofReal_ne_top) ?_
    rw [expWeightedLpENorm_def, expWeightedLpENorm_def]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  have hp_norm_le : (∫ r in Ioo 0 T, ‖duhamelConv S vN (T - r)‖ ^ p) ^ (1 / p) ≤
      duhamelNorm S 0 p * R ^ (1 / p) := by
    have hconv_sub : ∫ r in Ioo 0 T, ‖duhamelConv S vN (T - r)‖ ^ p =
        ∫ τ in Ioo 0 T, ‖duhamelConv S vN τ‖ ^ p := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_of_le hT.le]
      simpa using intervalIntegral.integral_comp_sub_left
        (fun τ ↦ ‖duhamelConv S vN τ‖ ^ p) T (a := 0) (b := T)
    have hrpow' : expWeightedLpNorm 0 p (Ioo 0 T) (duhamelConv S vN) ^ p =
        ∫ τ in Ioo 0 T, ‖duhamelConv S vN τ‖ ^ p := by
      simpa only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] using
        expWeightedLpNorm_rpow_eq_integral (ω := 0) hp0
          (memLp_exp_smul_of_continuousOn hconv_cont.continuousOn)
    rw [show (∫ r in Ioo 0 T, ‖duhamelConv S vN (T - r)‖ ^ p) ^ (1 / p) =
        expWeightedLpNorm 0 p (Ioo 0 T) (duhamelConv S vN) by
      rw [hconv_sub, ← hrpow', ← Real.rpow_mul (expWeightedLpNorm_nonneg _ _ _ _),
        mul_one_div_cancel hp0.ne', Real.rpow_one]]
    have h1 : expWeightedLpNorm 0 p (Ioo 0 T) (duhamelConv S vN) ≤
        expWeightedLpNorm 0 p (Ioi 0) (duhamelConv S vN) := by
      rw [expWeightedLpNorm_def, expWeightedLpNorm_def]
      refine ENNReal.toReal_mono ((expWeightedLpENorm_duhamelConv_le S 0 hp0 hvN_lp.1).trans_lt
        (ENNReal.mul_lt_top (Ne.lt_top hK) hvN_lp.1)).ne ?_
      rw [expWeightedLpENorm_def, expWeightedLpENorm_def]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    exact h1.trans ((expWeightedLpNorm_duhamelConv_le hp0 hK hvN_lp.1).trans
      (mul_le_mul_of_nonneg_left hvN_lp.2 (duhamelNorm_nonneg _ _ _)))
  calc ∫ r in Ioo 0 T, (wStar r) (duhamelConv S vN (T - r))
      ≤ ∫ r in Ioo 0 T, ‖wStar r‖ * ‖duhamelConv S vN (T - r)‖ :=
        setIntegral_mono_on (Integrable.mono' (hwStar_mem_ioo.integrable_mul hconv_refl_mem)
          (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
            ((hwStar_int T hT).aestronglyMeasurable.prodMk
              ((hconv_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)))
          (ae_of_all _ fun r ↦ by rw [Real.norm_eq_abs]; exact (wStar r).le_opNorm _))
          (hwStar_mem_ioo.integrable_mul hconv_refl_mem) measurableSet_Ioo
          fun r _ ↦ (Real.le_norm_self _).trans ((wStar r).le_opNorm _)
    _ ≤ (∫ r in Ioo 0 T, ‖wStar r‖ ^ q) ^ (1 / q) *
          (∫ r in Ioo 0 T, ‖duhamelConv S vN (T - r)‖ ^ p) ^ (1 / p) :=
        MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
          (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ ↦ norm_nonneg _)
          hwStar_mem_ioo hconv_refl_mem
    _ ≤ ‖wStar‖ * (duhamelNorm S 0 p * R ^ (1 / p)) :=
        mul_le_mul hq_norm_le hp_norm_le (by positivity) (norm_nonneg wStar)
    _ = ‖wStar‖ * duhamelNorm S 0 p * R ^ (1 / p) := by ring

private lemma duhamelConv_dualSemigroup_Ioo_bound {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (S : StronglyContinuousSemigroup B)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) {p : ℝ} (hp : 1 < p)
    (hK : duhamelENorm S 0 p ≠ ⊤) (wStar : WeightedHalfLineLp (StrongDual ℝ B) 0 p.conjExponent)
    {T : ℝ} (hT : 0 < T) :
    expWeightedLpNorm 0 p.conjExponent (Ioo 0 T) (duhamelConv (S.dualSemigroup hrefl) wStar) ≤
      duhamelNorm S 0 p * ‖wStar‖ := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  let q := p.conjExponent
  have hp0 := hpq.pos; have hq0 := hpq.symm.pos; have hq1 := hpq.symm.lt.le
  have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hpq.symm.lt
  have : Fact (1 ≤ p) := ⟨hp.le⟩; have : Fact (1 ≤ q) := ⟨hq1⟩
  let SStar := S.dualSemigroup hrefl
  let g : ℝ → StrongDual ℝ B := duhamelConv SStar wStar
  have hwStar_int : ∀ T' : ℝ, 0 < T' →
      IntegrableOn (wStar : ℝ → StrongDual ℝ B) (Ioo 0 T') volume := fun T' _ ↦
    integrableOn_Ioo_of_expWeightedLpENorm_lt_top hq1
      (ofReal_norm_weightedHalfLineLp_eq hq0 wStar ▸ ENNReal.ofReal_lt_top) T'
  have hg_cont : Continuous g := continuous_duhamelConv SStar hwStar_int
  let I_T := expWeightedLpNorm 0 q (Ioo 0 T) g
  rcases eq_or_lt_of_le (expWeightedLpNorm_nonneg 0 q (Ioo 0 T) g) with hIT0 | hIT_pos
  · exact hIT0.symm.trans_le (mul_nonneg (duhamelNorm_nonneg _ _ _) (norm_nonneg wStar))
  have hIT_rpow : I_T ^ q = ∫ s in Ioo 0 T, ‖g s‖ ^ q := by
    simpa [I_T] using expWeightedLpNorm_rpow_eq_integral (ω := 0) hq0
      (memLp_exp_smul_of_continuousOn hg_cont.continuousOn)
  obtain ⟨Mg₀, hMg₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  let Mg : ℝ := max Mg₀ 0 + 1
  have hMg_pos : 0 < Mg := by positivity
  have hMg_bound : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ Mg := fun s hs ↦
    (hMg₀ s hs).trans ((le_max_left _ _).trans (lt_add_one _).le)
  have hlip_q : ∀ x y : ℝ, x ∈ Icc 0 Mg → y ∈ Icc 0 Mg →
      |x ^ q - y ^ q| ≤ (q * Mg ^ (q - 1)) * |x - y| := fun x y hx hy ↦ by
    simpa [Real.norm_eq_abs] using (convex_Icc 0 Mg).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hq1)).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hz.1 _))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 hq_sub_pos.le) hq0.le) hy hx
  let C₁ : ℝ := q * Mg ^ (q - 1) * T
  let C₂ : ℝ := (q + 1) * Mg ^ (q - 1) * T
  have hstep : ∀ ε : ℝ, 0 < ε →
      I_T ^ q ≤ ‖wStar‖ * duhamelNorm S 0 p * (I_T ^ q + C₁ * ε) ^ (1 / p) + C₂ * ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn) ε hε
    let N : ℕ := Nat.floor (T / δ) + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    let h : ℝ := T / (N : ℝ)
    have hh_pos : 0 < h := div_pos hT hN_pos
    have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hN_pos.ne'
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * h
    let Ik : ℕ → Set ℝ := fun k ↦ Ioc (a k) (b k)
    have hb_mem : ∀ k ∈ Finset.range N, b k ∈ Icc 0 T := fun k hk ↦
      ⟨by dsimp [b]; positivity, (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)) hh_pos.le).trans_eq hNh⟩
    have hIk_sub : ∀ k ∈ Finset.range N, Ik k ⊆ Icc 0 T := fun k hk s hs ↦
      ⟨le_trans (by dsimp [a]; positivity) hs.1.le, hs.2.trans (hb_mem k hk).2⟩
    have hIk_dist : ∀ k ∈ Finset.range N, ∀ s ∈ Ik k, ‖g s - g (b k)‖ ≤ ε := fun k hk s hs ↦ by
      rw [← dist_eq_norm]
      refine (hδ s (hIk_sub k hk hs) (b k) (hb_mem k hk) ?_).le
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      have hh_lt_δ : h < δ := by
        rw [div_lt_iff₀ hN_pos]
        exact mul_comm (N : ℝ) δ ▸ (div_lt_iff₀ hδ_pos).mp
          (show T / δ < (N : ℝ) by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _)
      linarith [hs.1, show b k - a k = h by dsimp [a, b]; ring]
    have hvec_exists : ∀ k : ℕ, ∃ x : B, ‖x‖ ≤ 1 ∧ g (b k) x = ‖g (b k)‖ := fun k ↦ by
      obtain ⟨Ψ, hΨ_norm, hΨ_val⟩ := exists_dual_vector'' (𝕜 := ℝ) (g (b k))
      obtain ⟨x, hx⟩ := hrefl Ψ
      have hx_norm : ‖x‖ ≤ 1 := by
        rwa [← (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := B)).norm_map x,
          show (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := B) x :
            StrongDual ℝ (StrongDual ℝ B)) = NormedSpace.inclusionInDoubleDual ℝ B x from rfl, hx]
      refine ⟨x, hx_norm, ?_⟩
      have hev := congrArg (fun F : StrongDual ℝ (StrongDual ℝ B) ↦ F (g (b k))) hx
      simpa [NormedSpace.dual_def, hΨ_val] using hev
    choose xk hxk_norm hxk_val using hvec_exists
    let uN : ℝ → B := fun s ↦
      ∑ k ∈ Finset.range N, (Ik k).indicator (fun _ ↦ (‖g (b k)‖ ^ (q - 1)) • xk k) s
    let SN : ℝ := ∑ k ∈ Finset.range N, h * ‖g (b k)‖ ^ q
    have hIk_disj : (Finset.range N : Set ℕ).PairwiseDisjoint Ik := fun i _ j _ hij ↦
      Set.disjoint_left.mpr fun s hsi hsj ↦ by
        have h_le : ∀ {u v : ℕ}, u < v → b u ≤ a v := fun hlt ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hh_pos.le
        rcases lt_or_gt_of_ne hij with h | h <;> linarith [h_le h, hsi.1, hsi.2, hsj.1, hsj.2]
    have hIk_union : (⋃ k ∈ Finset.range N, Ik k) = Ioc 0 T := by
      ext s; simp only [mem_iUnion, Finset.mem_range, mem_Ioc, Ik, a, b]
      refine ⟨fun ⟨k, hk, h1, h2⟩ ↦ ⟨lt_of_le_of_lt (by positivity) h1, h2.trans
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hh_pos.le).trans_eq
          hNh)⟩, fun ⟨hs0, hsT⟩ ↦ ?_⟩
      let k : ℕ := Nat.ceil (s / h) - 1
      have hsh_pos : 0 < s / h := div_pos hs0 hh_pos
      have hceil_pos : 1 ≤ Nat.ceil (s / h) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hsh_pos)
      have hceil_le : Nat.ceil (s / h) ≤ N := Nat.ceil_le.mpr <|
        (div_le_iff₀ hh_pos).mpr (hsT.trans_eq hNh.symm)
      have hk_cast : (k : ℝ) = (Nat.ceil (s / h) : ℝ) - 1 := by
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      refine ⟨k, by omega, ?_, ?_⟩
      · have hlt :=
          (lt_div_iff₀ hh_pos).mp (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hsh_pos.le))
        rwa [← hk_cast] at hlt
      · rw [show ((k : ℝ) + 1) = (Nat.ceil (s / h) : ℝ) by linarith]
        exact (div_le_iff₀ hh_pos).mp (Nat.le_ceil _)
    have hIk_vol : ∀ k : ℕ, volume.real (Ik k) = h := fun k ↦ by
      simp [Ik, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (show 0 ≤ b k - a k by dsimp [a, b]; linarith), a, b]; ring
    have hint_g : ∀ k ∈ Finset.range N, IntegrableOn (fun s ↦ ‖g s‖ ^ q) (Ik k) volume :=
      fun k hk ↦ ((hg_cont.continuousOn.norm.rpow_const
        fun _ _ ↦ Or.inr hq0.le).integrableOn_compact isCompact_Icc).mono_set (hIk_sub k hk)
    have hSN_bounds : |SN - I_T ^ q| ≤ C₁ * ε := by
      have hpart_int : I_T ^ q = ∑ k ∈ Finset.range N, ∫ s in Ik k, ‖g s‖ ^ q := by
        rw [hIT_rpow, ← integral_Ioc_eq_integral_Ioo, ← hIk_union,
          integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc) hIk_disj hint_g]
      have hSN_int : SN = ∑ k ∈ Finset.range N, ∫ _ in Ik k, ‖g (b k)‖ ^ q :=
        Finset.sum_congr rfl fun k _ ↦ by rw [setIntegral_const, smul_eq_mul, hIk_vol k]
      rw [hSN_int, hpart_int, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range N,
          |(∫ _ in Ik k, ‖g (b k)‖ ^ q) - ∫ s in Ik k, ‖g s‖ ^ q| ≤ (q * Mg ^ (q - 1) * ε) * h := by
        intro k hk
        have hint1 : IntegrableOn (fun _ : ℝ ↦ ‖g (b k)‖ ^ q) (Ik k) volume :=
          integrableOn_const measure_Ioc_lt_top.ne
        rw [← integral_sub hint1 (hint_g k hk), ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ s in Ik k, ‖‖g (b k)‖ ^ q - ‖g s‖ ^ q‖
            ≤ ∫ _ in Ik k, (q * Mg ^ (q - 1) * ε) :=
              setIntegral_mono_on (hint1.sub (hint_g k hk)).norm
                (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun s hs ↦ by
                rw [Real.norm_eq_abs]
                exact (hlip_q ‖g (b k)‖ ‖g s‖ ⟨norm_nonneg _, hMg_bound (b k) (hb_mem k hk)⟩
                  ⟨norm_nonneg _, hMg_bound s (hIk_sub k hk hs)⟩).trans
                  (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans
                    (by rw [norm_sub_rev]; exact hIk_dist k hk s hs))
                    (mul_nonneg hq0.le (Real.rpow_nonneg hMg_pos.le _)))
          _ = (q * Mg ^ (q - 1) * ε) * h := by rw [setIntegral_const, smul_eq_mul, hIk_vol k]; ring
      calc ∑ k ∈ Finset.range N, |(∫ _ in Ik k, ‖g (b k)‖ ^ q) - ∫ s in Ik k, ‖g s‖ ^ q|
          ≤ ∑ _ ∈ Finset.range N, (q * Mg ^ (q - 1) * ε) * h := Finset.sum_le_sum hterm
        _ = C₁ * ε := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            calc (N : ℝ) * ((q * Mg ^ (q - 1) * ε) * h) =
                  q * Mg ^ (q - 1) * ((N : ℝ) * h) * ε := by ring
              _ = C₁ * ε := by dsimp only [C₁]; rw [hNh]
    have huN_on_Ik : ∀ k ∈ Finset.range N, ∀ s ∈ Ik k, uN s = (‖g (b k)‖ ^ (q - 1)) • xk k := by
      intro k hk s hs; dsimp [uN]; rw [Finset.sum_eq_single k]
      · exact indicator_of_mem hs _
      · intro j hj hjk; exact indicator_of_notMem (Set.disjoint_left.mp
          (hIk_disj (Finset.mem_coe.mpr hk) (Finset.mem_coe.mpr hj) hjk.symm) hs) _
      · exact fun hnot ↦ absurd hk hnot
    have heq_on : ∀ k ∈ Finset.range N, EqOn (fun s ↦ (g s) (uN s))
        (fun s ↦ ‖g (b k)‖ ^ (q - 1) * (g s (xk k))) (Ik k) := fun k hk s hs ↦ by
      dsimp only; rw [huN_on_Ik k hk s hs, map_smul, smul_eq_mul]
    have hint_rhs : ∀ k ∈ Finset.range N,
        IntegrableOn (fun s ↦ ‖g (b k)‖ ^ (q - 1) * (g s (xk k))) (Ik k) volume := fun k hk ↦
      ((continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℝ (xk k)).continuous.comp_continuousOn
        hg_cont.continuousOn)).integrableOn_compact isCompact_Icc).mono_set (hIk_sub k hk)
    have hpair_lower : I_T ^ q - C₂ * ε ≤ ∫ s in Ioo 0 T, (g s) (uN s) := by
      have hpair_piece : ∀ k ∈ Finset.range N,
          h * ‖g (b k)‖ ^ q - (Mg ^ (q - 1) * ε) * h ≤ ∫ s in Ik k, (g s) (uN s) := by
        intro k hk
        rw [setIntegral_congr_fun measurableSet_Ioc (heq_on k hk),
          show h * ‖g (b k)‖ ^ q - (Mg ^ (q - 1) * ε) * h =
            ∫ _ in Ik k, (‖g (b k)‖ ^ q - Mg ^ (q - 1) * ε) by
            rw [setIntegral_const, smul_eq_mul, hIk_vol k]; ring]
        refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hint_rhs k hk)
          measurableSet_Ioc fun s hs ↦ ?_
        have hdiff_le : |(g s - g (b k)) (xk k)| ≤ ε := ((g s - g (b k)).le_opNorm (xk k)).trans
          ((mul_le_mul (hIk_dist k hk s hs) (hxk_norm k) (norm_nonneg _) hε.le).trans_eq
            (mul_one ε))
        have hpow_q : ‖g (b k)‖ ^ (q - 1) * ‖g (b k)‖ = ‖g (b k)‖ ^ q := by
          rcases eq_or_lt_of_le (norm_nonneg (g (b k))) with h0 | hpos
          · rw [← h0, Real.zero_rpow hq_sub_pos.ne', zero_mul, Real.zero_rpow hq0.ne']
          · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        have hg_decomp : ‖g (b k)‖ ^ (q - 1) * (g s (xk k)) =
            ‖g (b k)‖ ^ q + ‖g (b k)‖ ^ (q - 1) * ((g s - g (b k)) (xk k)) := by
          rw [show g s (xk k) = g (b k) (xk k) + (g s - g (b k)) (xk k) by simp,
            hxk_val k, mul_add, hpow_q]
        have herr : -(Mg ^ (q - 1) * ε) ≤ ‖g (b k)‖ ^ (q - 1) * ((g s - g (b k)) (xk k)) :=
          neg_le_of_abs_le <| by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hMg_bound (b k) (hb_mem k hk))
              hq_sub_pos.le) hdiff_le (abs_nonneg _) (by positivity)
        linarith
      rw [← integral_Ioc_eq_integral_Ioo, ← hIk_union,
        integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc) hIk_disj
          fun k hk ↦ (hint_rhs k hk).congr_fun (heq_on k hk).symm measurableSet_Ioc]
      have hsum_le := Finset.sum_le_sum hpair_piece
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      have hNh' : (N : ℝ) * ((Mg ^ (q - 1) * ε) * h) = (Mg ^ (q - 1) * T) * ε := by
        calc (N : ℝ) * ((Mg ^ (q - 1) * ε) * h) = Mg ^ (q - 1) * ((N : ℝ) * h) * ε := by ring
          _ = Mg ^ (q - 1) * T * ε := by rw [hNh]
      linarith [(abs_sub_le_iff.mp hSN_bounds).2, show C₁ + Mg ^ (q - 1) * T = C₂ by
        dsimp [C₁, C₂]; ring]
    have huN_aemeas : AEStronglyMeasurable uN volume := by
      rw [show uN = ∑ k ∈ Finset.range N,
          (Ik k).indicator (fun _ : ℝ ↦ (‖g (b k)‖ ^ (q - 1)) • xk k) by ext s; simp [uN]]
      exact Finset.aestronglyMeasurable_sum _ fun _ _ ↦
        aestronglyMeasurable_const.indicator measurableSet_Ioc
    have huN_zero : ∀ s, s ∉ Ioc 0 T → uN s = 0 := fun s hs ↦
      Finset.sum_eq_zero fun k hk ↦
        indicator_of_notMem (fun hsk ↦ hs (hIk_union ▸ mem_biUnion hk hsk)) _
    have huN_bound : ∀ s, ‖uN s‖ ≤ Mg ^ (q - 1) := fun s ↦ by
      by_cases hs : s ∈ Ioc 0 T
      · rw [← hIk_union, mem_iUnion] at hs; obtain ⟨k, hk⟩ := hs
        rw [mem_iUnion] at hk; obtain ⟨hk_mem, hs_ik⟩ := hk
        rw [huN_on_Ik k hk_mem s hs_ik, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hMg_bound (b k) (hb_mem k hk_mem))
          hq_sub_pos.le) (hxk_norm k) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      · rw [huN_zero s hs, norm_zero]; positivity
    have hsub_ioi : Ioc (0 : ℝ) T ⊆ Ioi 0 := fun _ hx ↦ hx.1
    have hioc_ae : Ioc (0 : ℝ) T =ᵐ[volume] Ioo 0 T := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton T),
        by rw [Set.sdiff_eq_empty.mpr Ioo_subset_Ioc_self]; exact measure_empty⟩
      simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hx
      rcases hx.2 with h0 | hT; · exfalso; linarith [hx.1.1]
      · exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hT)
    have huN_henorm_eq : expWeightedLpENorm 0 p (Ioi 0) uN =
        expWeightedLpENorm 0 p (Ioo 0 T) uN := by
      rw [expWeightedLpENorm_def, expWeightedLpENorm_def, eLpNorm_congr_ae (ae_of_all _ fun s ↦
          show Real.exp (-(0 * s)) • uN s =
              (Ioc 0 T).indicator (fun s ↦ Real.exp (-(0 * s)) • uN s) s by
            by_cases hs : s ∈ Ioc 0 T <;> simp [hs, huN_zero]),
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_ioi,
        Measure.restrict_congr_set hioc_ae]
    have huN_lp : expWeightedLpENorm 0 p (Ioi 0) uN < ⊤ ∧
        expWeightedLpNorm 0 p (Ioi 0) uN ≤ SN ^ (1 / p) := by
      have hmem_ioi : MemLp (fun s ↦ Real.exp (-(0 * s)) • uN s) (ENNReal.ofReal p)
          (volume.restrict (Ioi 0)) := by
        rw [show (fun s ↦ Real.exp (-(0 * s)) • uN s) = (Ioc 0 T).indicator uN by
            ext s; by_cases hs : s ∈ Ioc 0 T <;> simp [hs, huN_zero],
          MemLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
          Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_ioi]
        have : Fact (volume (Ioc (0 : ℝ) T) < ⊤) := ⟨measure_Ioc_lt_top⟩
        exact (MemLp.of_bound (huN_aemeas.mono_measure Measure.restrict_le_self) (Mg ^ (q - 1))
          (ae_of_all _ huN_bound)).eLpNorm_lt_top
      have hmem_ioo : MemLp (fun s ↦ Real.exp (-(0 * s)) • uN s) (ENNReal.ofReal p)
          (volume.restrict (Ioo 0 T)) := by
        rw [MemLp, ← expWeightedLpENorm_def, ← huN_henorm_eq, expWeightedLpENorm_def]
        exact hmem_ioi.eLpNorm_lt_top
      have hint_lhs : ∀ k ∈ Finset.range N, IntegrableOn (fun s ↦ ‖uN s‖ ^ p) (Ik k) volume :=
        fun k _ ↦ Integrable.mono'
          (integrableOn_const (C := (Mg ^ (q - 1)) ^ p) measure_Ioc_lt_top.ne)
          (((huN_aemeas.mono_measure Measure.restrict_le_self).norm.aemeasurable.pow_const
            p).aestronglyMeasurable)
          (ae_of_all _ fun s ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (huN_bound s) hp0.le)
      have hint_le_SN : ∫ s in Ioo 0 T, ‖uN s‖ ^ p ≤ SN := by
        rw [← integral_Ioc_eq_integral_Ioo, ← hIk_union,
          integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc) hIk_disj hint_lhs]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [show h * ‖g (b k)‖ ^ q = ∫ _ in Ik k, ‖g (b k)‖ ^ q by
          rw [setIntegral_const, smul_eq_mul, hIk_vol k]]
        refine setIntegral_mono_on (hint_lhs k hk) (integrableOn_const measure_Ioc_lt_top.ne)
          measurableSet_Ioc fun s hs ↦ ?_
        rw [huN_on_Ik k hk s hs, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        calc (‖g (b k)‖ ^ (q - 1) * ‖xk k‖) ^ p
            ≤ (‖g (b k)‖ ^ (q - 1)) ^ p := Real.rpow_le_rpow (by positivity)
              (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hxk_norm k)) hp0.le
          _ = ‖g (b k)‖ ^ ((q - 1) * p) := (Real.rpow_mul (norm_nonneg _) _ _).symm
          _ = ‖g (b k)‖ ^ q := by
              congr 1; linarith [hpq.sub_one_mul_conj, hpq.symm.sub_one_mul_conj]
      refine ⟨by rw [expWeightedLpENorm_def]; exact hmem_ioi.eLpNorm_lt_top, ?_⟩
      rw [expWeightedLpNorm_def, huN_henorm_eq, ← expWeightedLpNorm_def]
      have hrpow' : expWeightedLpNorm 0 p (Ioo 0 T) uN ^ p = ∫ s in Ioo 0 T, ‖uN s‖ ^ p := by
        simpa only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] using
          expWeightedLpNorm_rpow_eq_integral (ω := 0) hp0 hmem_ioo
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (expWeightedLpNorm_nonneg _ _ _ _) _)
        (hrpow'.symm ▸ hint_le_SN) (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul (expWeightedLpNorm_nonneg _ _ _ _), mul_one_div_cancel hp0.ne',
        Real.rpow_one] at h1
    let vN : ℝ → B := (Ioo 0 T).indicator (fun r ↦ uN (T - r))
    have hvN_enorm_eq : expWeightedLpENorm 0 p (Ioi 0) vN = expWeightedLpENorm 0 p (Ioi 0) uN := by
      rw [expWeightedLpENorm_indicator_Ioo, expWeightedLpENorm_def,
        show (fun r ↦ Real.exp (-(0 * r)) • uN (T - r)) =
          (fun s ↦ Real.exp (-(0 * s)) • uN s) ∘ (fun r ↦ T - r) by ext r; simp,
        eLpNorm_comp_measurePreserving (by simpa only [zero_mul, neg_zero, Real.exp_zero,
          one_smul] using huN_aemeas.mono_measure Measure.restrict_le_self)
          (measurePreserving_timeReflect T), ← expWeightedLpENorm_def, ← huN_henorm_eq]
    have hvN_lp : expWeightedLpENorm 0 p (Ioi 0) vN < ⊤ ∧
        expWeightedLpNorm 0 p (Ioi 0) vN ≤ (I_T ^ q + C₁ * ε) ^ (1 / p) := by
      refine ⟨hvN_enorm_eq ▸ huN_lp.1, ?_⟩
      rw [expWeightedLpNorm_def, hvN_enorm_eq, ← expWeightedLpNorm_def]
      exact huN_lp.2.trans (Real.rpow_le_rpow
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg hh_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
        (by linarith [(abs_sub_le_iff.mp hSN_bounds).1]) (one_div_nonneg.mpr hp0.le))
    have hfubini :=
      dualDuhamelConv_fubini S hrefl hT (by positivity) hwStar_int huN_aemeas huN_bound
    have hpair_upper' : ∫ s in Ioo 0 T, (g s) (uN s) ≤
        ‖wStar‖ * duhamelNorm S 0 p * (I_T ^ q + C₁ * ε) ^ (1 / p) := by
      simpa only [g, SStar, hfubini] using dualDuhamelConv_pairing_upper S hp hK wStar vN hT hvN_lp
    linarith
  have hcont_rhs : Continuous fun ε : ℝ ↦
      ‖wStar‖ * duhamelNorm S 0 p * (I_T ^ q + C₁ * ε) ^ (1 / p) + C₂ * ε :=
    (continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr (one_div_nonneg.mpr hp0.le))).add (continuous_const.mul continuous_id)
  have hlim := (hcont_rhs.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [Function.comp_def, mul_zero, add_zero] at hlim
  have hIT_q_le : I_T ^ q ≤ ‖wStar‖ * duhamelNorm S 0 p * (I_T ^ q) ^ (1 / p) :=
    ge_of_tendsto hlim (Eventually.of_forall fun n : ℕ ↦
      hstep (1 / ((n : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos n)))
  have hrpow_id : (I_T ^ q) ^ (1 / p) = I_T ^ (q - 1) := by
    rw [← Real.rpow_mul (expWeightedLpNorm_nonneg 0 q (Ioo 0 T) g)]; congr 1
    have hpq_id : q * (1 / p) = q / p := by ring
    rw [hpq_id, eq_sub_iff_add_eq, div_add_one hp0.ne', div_eq_iff hp0.ne']
    nlinarith [hpq.sub_one_mul_conj]
  rw [hrpow_id, show I_T ^ q = I_T ^ (q - 1) * I_T by
    rw [← Real.rpow_add_one hIT_pos.ne', sub_add_cancel]] at hIT_q_le
  exact (le_of_mul_le_mul_left (hIT_q_le.trans_eq (mul_comm (‖wStar‖ * duhamelNorm S 0 p) _))
    (Real.rpow_pos_of_pos hIT_pos _)).trans_eq (mul_comm _ _)

private lemma duhamelENorm_dualSemigroup_zero_le {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (S : StronglyContinuousSemigroup B)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) {p : ℝ} (hp : 1 < p) :
    duhamelENorm (S.dualSemigroup hrefl) 0 p.conjExponent ≤ duhamelENorm S 0 p := by
  by_cases hK : duhamelENorm S 0 p = ⊤
  · rw [hK]; exact le_top
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  let q := p.conjExponent
  have hq0 : 0 < q := hpq.symm.pos
  have hq0_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  let SStar := S.dualSemigroup hrefl
  refine duhamelENorm_le_of_forall_le fun wStar ↦ ?_
  let g : ℝ → StrongDual ℝ B := duhamelConv SStar wStar
  have hg_cont : Continuous g := continuous_duhamelConv SStar fun T _ ↦
    integrableOn_Ioo_of_expWeightedLpENorm_lt_top hpq.symm.lt.le
      (ofReal_norm_weightedHalfLineLp_eq hq0 wStar ▸ ENNReal.ofReal_lt_top) T
  have hg_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-(0 * s)) • g s)
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      hg_cont).aestronglyMeasurable
  rw [eLpNorm_weightedHalfLineMeasure_eq 0 hq0 g, expWeightedLpENorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0_ne ENNReal.ofReal_ne_top hg_meas,
    ENNReal.toReal_ofReal hq0.le]
  let F : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Ioo 0 ((n : ℝ) + 1)).indicator (fun s ↦ ‖Real.exp (-(0 * s)) • g s‖ₑ ^ q)
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      hg_cont).measurable.eNorm.pow_const q).indicator measurableSet_Ioo
  have hF_mono : Monotone F := fun _ _ hmn s ↦ indicator_le_indicator_of_subset
    (Ioo_subset_Ioo_right (by exact_mod_cast Nat.add_le_add_right hmn 1)) zero_le s
  have hF_sup : (⨆ n : ℕ, F n) =
      (Ioi 0).indicator (fun s ↦ ‖Real.exp (-(0 * s)) • g s‖ₑ ^ q) := by
    ext s; rw [iSup_apply]; by_cases hs0 : 0 < s
    · rw [indicator_of_mem hs0]
      exact le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ s)
        (le_iSup_of_le (Nat.floor s) (by simp [F, hs0, Nat.lt_floor_add_one s]))
    · rw [indicator_of_notMem hs0]
      exact le_antisymm (iSup_le fun n ↦ by
        have hnot : s ∉ Ioo 0 ((n : ℝ) + 1) := fun h ↦ hs0 h.1; simp [F, hnot]) bot_le
  have hsup : (∫⁻ s in Ioi 0, ‖Real.exp (-(0 * s)) • g s‖ₑ ^ q) =
      ⨆ n : ℕ, ∫⁻ s in Ioo 0 ((n : ℝ) + 1), ‖Real.exp (-(0 * s)) • g s‖ₑ ^ q := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hF_sup]; simp_rw [iSup_apply]
    rw [MeasureTheory.lintegral_iSup hF_meas hF_mono]; congr 1; ext n
    exact lintegral_indicator measurableSet_Ioo _
  rw [hsup, ENNReal.iSup_rpow_of_nonneg (one_div_nonneg.mpr hq0.le)]
  refine iSup_le fun n ↦ ?_
  let Tn : ℝ := (n : ℝ) + 1
  have hTn : 0 < Tn := Nat.cast_add_one_pos n
  have hmem_Tn : MemLp (fun s ↦ Real.exp (-(0 * s)) • g s) (ENNReal.ofReal q)
      (volume.restrict (Ioo 0 Tn)) := memLp_exp_smul_of_continuousOn hg_cont.continuousOn
  rw [show (∫⁻ s in Ioo 0 Tn, ‖Real.exp (-(0 * s)) • g s‖ₑ ^ q) ^ (1 / q) =
      ENNReal.ofReal (expWeightedLpNorm 0 q (Ioo 0 Tn) g) by
    rw [expWeightedLpNorm_def, expWeightedLpENorm_def,
      ENNReal.ofReal_toReal hmem_Tn.eLpNorm_lt_top.ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0_ne ENNReal.ofReal_ne_top
        hmem_Tn.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]]
  calc ENNReal.ofReal (expWeightedLpNorm 0 q (Ioo 0 Tn) g)
      ≤ ENNReal.ofReal (duhamelNorm S 0 p * ‖wStar‖) :=
        ENNReal.ofReal_le_ofReal (duhamelConv_dualSemigroup_Ioo_bound S hrefl hp hK wStar hTn)
    _ = duhamelENorm S 0 p * ENNReal.ofReal ‖wStar‖ := by
        rw [ENNReal.ofReal_mul (duhamelNorm_nonneg _ _ _), duhamelNorm_def,
          ENNReal.ofReal_toReal hK]

/-- Dual Duhamel extended-norm symmetry (`\eqref{eq:3.7}`): for a reflexive Banach space $B$,
$\omega \in \mathbb{R}$, and $1 < p$ with conjugate exponent $q$,
$K_{\omega, q}(S^*) = K_{\omega, p}(S)$. -/
theorem duhamelENorm_dualSemigroup_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (S : StronglyContinuousSemigroup B)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) (ω : ℝ) {p : ℝ}
    (hp : 1 < p) :
    duhamelENorm (S.dualSemigroup hrefl) ω p.conjExponent = duhamelENorm S ω p := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < p.conjExponent := hpq.symm.pos
  have hzero_eq : ∀ T : StronglyContinuousSemigroup B,
      duhamelENorm (T.dualSemigroup hrefl) 0 p.conjExponent = duhamelENorm T 0 p := by
    intro T
    refine le_antisymm (duhamelENorm_dualSemigroup_zero_le T hrefl hp) ?_
    let e : B ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ B) :=
      LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := B)) hrefl
    have hreflStar :
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ B)) := by
      intro Ξ; refine ⟨Ξ.comp e.toContinuousLinearEquiv.toContinuousLinearMap,
        ContinuousLinearMap.ext fun ψ ↦ ?_⟩; obtain ⟨x, rfl⟩ := hrefl ψ; rfl
    have hstep := duhamelENorm_dualSemigroup_zero_le (T.dualSemigroup hrefl) hreflStar hpq.symm.lt
    rw [hpq.symm.conjExponent_eq] at hstep
    refine le_trans ?_ hstep
    refine duhamelENorm_le_of_forall_le fun u ↦ ?_
    let v : ℝ → StrongDual ℝ (StrongDual ℝ B) := fun s ↦ e (u s)
    have hv_enorm : expWeightedLpENorm 0 p (Ioi 0) v = ENNReal.ofReal ‖u‖ := by
      have hu_aem : AEStronglyMeasurable (u : ℝ → B) (volume.restrict (Ioi 0)) :=
        aestronglyMeasurable_weightedHalfLineMeasure_iff.mp (Lp.aestronglyMeasurable u)
      rw [ofReal_norm_weightedHalfLineLp_eq hp0 u]
      exact expWeightedLpENorm_zero_congr_enorm hp0 (e.continuous.comp_aestronglyMeasurable hu_aem)
        hu_aem fun s ↦ e.eNorm_map (u s)
    have hv_lt : expWeightedLpENorm 0 p (Ioi 0) v < ⊤ := hv_enorm ▸ ENNReal.ofReal_lt_top
    have he_eq : ∀ y : B, (e y : StrongDual ℝ (StrongDual ℝ B)) =
        NormedSpace.inclusionInDoubleDual ℝ B y := fun y ↦
      congr_fun (LinearIsometryEquiv.coe_ofSurjective
        (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := B)) hrefl) y
    have hconv_eq : ∀ t : ℝ,
        duhamelConv ((T.dualSemigroup hrefl).dualSemigroup hreflStar) v t =
          e (duhamelConv T u t) := by
      intro t; rcases le_or_gt t 0 with ht | ht
      · rw [duhamelConv_of_nonpos _ _ ht, duhamelConv_of_nonpos _ _ ht, he_eq, map_zero]
      · have hint_u : IntegrableOn (fun s ↦ T.realOperator (t - s) (u s)) (Ioo 0 t) volume :=
          integrableOn_duhamelConv_integrand T
            (integrableOn_Ioo_of_expWeightedLpENorm_lt_top hp.le
              (ofReal_norm_weightedHalfLineLp_eq hp0 u ▸ ENNReal.ofReal_lt_top) t)
        have heval :=
          (NormedSpace.inclusionInDoubleDual ℝ B).integral_comp_comm hint_u.integrable
        rw [duhamelConv_apply, duhamelConv_apply, he_eq, ← heval]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        ext φ
        rw [StronglyContinuousSemigroup.dualSemigroup_realOperator,
          StronglyContinuousSemigroup.adjointRealOp_apply_apply,
          StronglyContinuousSemigroup.dualSemigroup_realOperator,
          show v s = e (u s) from rfl, he_eq, NormedSpace.dual_def,
          T.adjointRealOp_apply_apply, NormedSpace.dual_def]
    have hc1 : Continuous (duhamelConv T u) := continuous_duhamelConv T fun T' _ ↦
      integrableOn_Ioo_of_expWeightedLpENorm_lt_top hp.le
        (ofReal_norm_weightedHalfLineLp_eq hp0 u ▸ ENNReal.ofReal_lt_top) T'
    have hc2 : Continuous (duhamelConv ((T.dualSemigroup hrefl).dualSemigroup hreflStar) v) :=
      continuous_duhamelConv _ fun T' _ ↦
        integrableOn_Ioo_of_expWeightedLpENorm_lt_top hp.le hv_lt T'
    rw [eLpNorm_weightedHalfLineMeasure_eq 0 hp0 (duhamelConv T u), ← hv_enorm,
      expWeightedLpENorm_zero_congr_enorm hp0 hc1.aestronglyMeasurable hc2.aestronglyMeasurable
        fun s ↦ by rw [hconv_eq s, LinearIsometryEquiv.eNorm_map]]
    exact expWeightedLpENorm_duhamelConv_le _ 0 hp0 hv_lt
  rw [← duhamelENorm_expShift (S.dualSemigroup hrefl) ω hq0, dualSemigroup_expShift S hrefl ω,
    hzero_eq (S.expShift ω), duhamelENorm_expShift S ω hp0]

/-- Dual Duhamel real operator-norm symmetry $K_{\omega, q}(S^*) = K_{\omega, p}(S)$. -/
theorem duhamelNorm_dualSemigroup_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (S : StronglyContinuousSemigroup B)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) (ω : ℝ) {p : ℝ}
    (hp : 1 < p) :
    duhamelNorm (S.dualSemigroup hrefl) ω p.conjExponent = duhamelNorm S ω p := by
  rw [duhamelNorm_def, duhamelNorm_def, duhamelENorm_dualSemigroup_eq S hrefl ω hp]

/-- Dual Duhamel stability radius symmetry (`\eqref{eq:3.7}`):
$\hat{r}_q^*(\omega) = \hat{r}_p(\omega)$ for $1 < p$, $q = \mathrm{conjExponent}(p)$, and
reflexive $B$. -/
theorem duhamelRadius_dualSemigroup_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (S : StronglyContinuousSemigroup B)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) (ω : ℝ) {p : ℝ}
    (hp : 1 < p) :
    duhamelRadius (S.dualSemigroup hrefl) ω p.conjExponent = duhamelRadius S ω p := by
  rw [duhamelRadius_def, duhamelRadius_def, duhamelENorm_dualSemigroup_eq S hrefl ω hp]

/-- Backward dual weighted $L^q$ cutoff bound (`\eqref{L2.7p}` and `\eqref{L2.7bisp}`) for a
Sobolev cutoff `Ψ : IntervalW1p 0 t q` with `w1pRep ht Ψ 0 = 0`, where `q = p.conjExponent`. -/
theorem weightedLpNorm_backwardDual_w1pCutoff_part_le {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (S : StronglyContinuousSemigroup B)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) {ω p t : ℝ}
    (hp : 1 < p) (ht : 0 < t) (hK : duhamelENorm S ω p ≠ ⊤) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 t)) (hm_bound : ∀ s ∈ Icc 0 t, ‖S.realOperator s‖ ≤ m s)
    (Ψ : IntervalW1p 0 t p.conjExponent) (hΨ0 : w1pRep ht Ψ 0 = 0) (ε : CutoffSign)
    (φStar : StrongDual ℝ B) :
    weightedLpNorm (fun s ↦ ω * (t - s)) p.conjExponent (Ioo 0 t)
        (fun s ↦ ε.part (duhamelRadius S ω p ^ p.conjExponent *
          |timeReflect t (w1pRep ht Ψ) s| ^ p.conjExponent -
          |timeReflect t (w1pDeriv Ψ) s| ^ p.conjExponent) ^ (1 / p.conjExponent) •
          (S.dualSemigroup hrefl).realOperator (t - s) φStar) ≤
      expWeightedLpNorm ω p.conjExponent (Ioo 0 t)
        (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p.conjExponent *
          |w1pRep ht Ψ s| ^ p.conjExponent - |w1pDeriv Ψ s| ^ p.conjExponent) ^
          (1 / p.conjExponent) • m s) * ‖φStar‖ := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hmain := expWeightedLpNorm_w1pCutoff_part_le (S.dualSemigroup hrefl) hpq.symm.lt ht
    (by rwa [duhamelENorm_dualSemigroup_eq S hrefl ω hp]) hm_cont
    (fun s hs ↦ by
      rw [S.dualSemigroup_realOperator hrefl, S.norm_adjointRealOp]; exact hm_bound s hs)
    Ψ hΨ0 ε φStar
  rw [duhamelRadius_dualSemigroup_eq S hrefl ω hp,
    ← weightedLpNorm_timeReflect_eq_expWeightedLpNorm] at hmain
  simpa only [timeReflect_apply] using hmain

/-- Backward dual weighted $L^q$ cutoff bound (`\eqref{L2.7p}` and `\eqref{L2.7bisp}`) for an
admissible cutoff `Ψ : ℝ → ℝ` (`IsAdmissibleCutoff Ψ`). -/
theorem weightedLpNorm_backwardDual_cutoff_part_le {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (S : StronglyContinuousSemigroup B)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) {ω p t : ℝ}
    (hp : 1 < p) (ht : 0 < t) (hK : duhamelENorm S ω p ≠ ⊤) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 t)) (hm_bound : ∀ s ∈ Icc 0 t, ‖S.realOperator s‖ ≤ m s)
    {Ψ : ℝ → ℝ} (hΨ : IsAdmissibleCutoff Ψ) (ε : CutoffSign) (φStar : StrongDual ℝ B) :
    weightedLpNorm (fun s ↦ ω * (t - s)) p.conjExponent (Ioo 0 t)
        (fun s ↦ ε.part (duhamelRadius S ω p ^ p.conjExponent *
          timeReflect t Ψ s ^ p.conjExponent - |deriv (timeReflect t Ψ) s| ^ p.conjExponent) ^
          (1 / p.conjExponent) • (S.dualSemigroup hrefl).realOperator (t - s) φStar) ≤
      expWeightedLpNorm ω p.conjExponent (Ioo 0 t)
        (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p.conjExponent *
          Ψ s ^ p.conjExponent - |deriv Ψ s| ^ p.conjExponent) ^
          (1 / p.conjExponent) • m s) * ‖φStar‖ := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hmain := expWeightedLpNorm_admissibleCutoff_part_le (S.dualSemigroup hrefl) hpq.symm.lt ht
    (by rwa [duhamelENorm_dualSemigroup_eq S hrefl ω hp]) hm_cont
    (fun s hs ↦ by
      rw [S.dualSemigroup_realOperator hrefl, S.norm_adjointRealOp]; exact hm_bound s hs)
    hΨ ε φStar
  rw [duhamelRadius_dualSemigroup_eq S hrefl ω hp,
    ← weightedLpNorm_timeReflect_eq_expWeightedLpNorm] at hmain
  convert hmain using 2; ext s; rw [abs_deriv_timeReflect, timeReflect_apply, timeReflect_apply]

end DualDuhamel

/-! ### Section 5: Lemma `\ref{LL1p}` (`\eqref{LL.4p}`) and Theorem `\ref{Th1.2p}`
(`\eqref{LL.5bis}`) -/

section MainTheorem

/-- Lemma `\ref{LL1p}` (`\eqref{LL.4p}`, $\mathbb{R}_{\ge 0}^\infty$ form): for a continuous
nonnegative function $F$ on $[0, t]$ with $0 < \int_0^t F(s)\,ds$,
$\inf_{M \in C([0, t]),\, M \ge 0,\, \int_0^t M = 1} \sup_{s \in [0, t]} \frac{M(s)}{F(s)} =
\mathrm{ofReal}\left(\frac{1}{\int_0^t F(s)\,ds}\right)$. -/
theorem einf_sup_ratio_eq_ofReal_inv_integral {t : ℝ} {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 t)) (hF_nonneg : ∀ s ∈ Icc 0 t, 0 ≤ F s)
    (hF_int_pos : 0 < ∫ s in Ioo 0 t, F s) :
    (⨅ M : {M : ℝ → ℝ // ContinuousOn M (Icc 0 t) ∧ (∀ s ∈ Icc 0 t, 0 ≤ M s) ∧
        ∫ s in Ioo 0 t, M s = 1},
      ⨆ s : Icc 0 t, ENNReal.ofReal (M.1 s) / ENNReal.ofReal (F s)) =
      ENNReal.ofReal (1 / ∫ s in Ioo 0 t, F s) := by
  let IF := ∫ s in Ioo 0 t, F s
  have hF_int : IntegrableOn F (Ioo 0 t) volume :=
    (hF_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  let M₀ : {M : ℝ → ℝ // ContinuousOn M (Icc 0 t) ∧ (∀ s ∈ Icc 0 t, 0 ≤ M s) ∧
      ∫ s in Ioo 0 t, M s = 1} :=
    ⟨fun s ↦ IF⁻¹ * F s, continuousOn_const.mul hF_cont,
      fun s hs ↦ mul_nonneg (inv_nonneg.mpr hF_int_pos.le) (hF_nonneg s hs),
      by rw [integral_const_mul, inv_mul_cancel₀ hF_int_pos.ne']⟩
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le M₀ (iSup_le fun s ↦ ?_)
    rw [one_div]; rcases eq_or_lt_of_le (hF_nonneg s.1 s.2) with hFs0 | hFs_pos
    · simp [M₀, ← hFs0]
    · dsimp only [M₀]; rw [ENNReal.ofReal_mul (inv_nonneg.mpr hF_int_pos.le),
        ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hFs_pos).ne' ENNReal.ofReal_ne_top]
  · refine le_iInf fun M ↦ ?_
    let SM : ℝ≥0∞ := ⨆ s : Icc 0 t, ENNReal.ofReal (M.1 s) / ENNReal.ofReal (F s)
    by_cases hSM : SM = ⊤
    · change ENNReal.ofReal (1 / IF) ≤ SM; rw [hSM]; exact le_top
    · have hpoint : ∀ s ∈ Icc 0 t, M.1 s ≤ SM.toReal * F s := by
        intro s hs
        have hle : ENNReal.ofReal (M.1 s) / ENNReal.ofReal (F s) ≤ SM :=
          le_iSup (fun r : Icc 0 t ↦ ENNReal.ofReal (M.1 r) / ENNReal.ofReal (F r)) ⟨s, hs⟩
        rcases eq_or_lt_of_le (hF_nonneg s hs) with hFs0 | hFs_pos
        · have hMs0 : M.1 s = 0 := by
            by_contra hne
            have hMs_pos : 0 < M.1 s := lt_of_le_of_ne (M.2.2.1 s hs) (Ne.symm hne)
            rw [← hFs0, ENNReal.ofReal_zero,
              ENNReal.div_zero (ENNReal.ofReal_pos.mpr hMs_pos).ne'] at hle
            exact hSM (top_unique hle)
          rw [hMs0, ← hFs0, mul_zero]
        · have hmul : ENNReal.ofReal (M.1 s) ≤ SM * ENNReal.ofReal (F s) :=
            (ENNReal.div_le_iff_le_mul
              (Or.inl (ENNReal.ofReal_pos.mpr hFs_pos).ne') (Or.inl ENNReal.ofReal_ne_top)).mp hle
          rw [← ENNReal.ofReal_toReal hSM, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hmul
          exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hFs_pos.le)).mp hmul
      have hint_le : 1 ≤ SM.toReal * IF := by
        calc 1 = ∫ s in Ioo 0 t, M.1 s := M.2.2.2.symm
          _ ≤ ∫ s in Ioo 0 t, SM.toReal * F s := setIntegral_mono_on
              ((M.2.1.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
              (hF_int.const_mul _) measurableSet_Ioo fun s hs ↦ hpoint s (Ioo_subset_Icc_self hs)
          _ = SM.toReal * IF := integral_const_mul _ _
      calc ENNReal.ofReal (1 / IF)
          ≤ ENNReal.ofReal SM.toReal :=
            ENNReal.ofReal_le_ofReal ((div_le_iff₀ hF_int_pos).mpr hint_le)
        _ = SM := ENNReal.ofReal_toReal hSM

/-- Lemma `\ref{LL1p}` (`\eqref{LL.4p}`, real-valued form): for a continuous nonnegative function
$F$ on $[0, t]$ with $0 < \int_0^t F(s)\,ds$,
$\left(\inf_{M \in C([0, t]),\, M \ge 0,\, \int_0^t M = 1} \sup_{s \in [0, t]} \frac{M(s)}{F(s)}
\right).\mathrm{toReal} = \frac{1}{\int_0^t F(s)\,ds}$. -/
theorem inf_sup_ratio_eq_inv_integral {t : ℝ} {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 t)) (hF_nonneg : ∀ s ∈ Icc 0 t, 0 ≤ F s)
    (hF_int_pos : 0 < ∫ s in Ioo 0 t, F s) :
    (⨅ M : {M : ℝ → ℝ // ContinuousOn M (Icc 0 t) ∧ (∀ s ∈ Icc 0 t, 0 ≤ M s) ∧
        ∫ s in Ioo 0 t, M s = 1},
      ⨆ s : Icc 0 t, ENNReal.ofReal (M.1 s) / ENNReal.ofReal (F s)).toReal =
      1 / ∫ s in Ioo 0 t, F s := by
  rw [einf_sup_ratio_eq_ofReal_inv_integral hF_cont hF_nonneg hF_int_pos,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr hF_int_pos.le)]

private lemma integral_weighted_cutoff_bound {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ω p t c : ℝ} (hp : 1 < p)
    {A₁ A₂ : ℝ → ℝ} (hA₁_nn : ∀ s, 0 ≤ A₁ s) (hA₂_nn : ∀ s, 0 ≤ A₂ s)
    (hA₁_lp : MemLp A₁ (ENNReal.ofReal p) (volume.restrict (Ioo 0 t)))
    (hA₂_lp : MemLp A₂ (ENNReal.ofReal p.conjExponent) (volume.restrict (Ioo 0 t)))
    {u : ℝ → B} {uStar : ℝ → StrongDual ℝ B}
    (hu_cont : ContinuousOn u (Icc 0 t)) (huStar_cont : ContinuousOn uStar (Icc 0 t))
    (hpair_const : ∀ s ∈ Ioo 0 t, uStar s (u s) = c) :
    (∫ s in Ioo 0 t, A₁ s * A₂ s) * c ≤
      Real.exp (ω * t) *
        (expWeightedLpNorm ω p (Ioo 0 t) (fun s ↦ A₁ s • u s) *
          weightedLpNorm (fun s ↦ ω * (t - s)) p.conjExponent (Ioo 0 t)
            (fun s ↦ A₂ s • uStar s)) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal p.conjExponent) 1 :=
    ennreal_holderTriple_ofReal hpq
  let f₁ : ℝ → ℝ := fun s ↦ (Real.exp (-(ω * s)) * ‖u s‖) * A₁ s
  let f₂ : ℝ → ℝ := fun s ↦ (Real.exp (-(ω * (t - s))) * ‖uStar s‖) * A₂ s
  have hf₁_memLp : MemLp f₁ (ENNReal.ofReal p) (volume.restrict (Ioo 0 t)) :=
    memLp_exp_norm_mul (continuousOn_const.mul continuousOn_id) hu_cont hA₁_nn hA₁_lp
  have hf₂_memLp : MemLp f₂ (ENNReal.ofReal p.conjExponent) (volume.restrict (Ioo 0 t)) :=
    memLp_exp_norm_mul (continuousOn_const.mul (continuous_const.sub continuous_id).continuousOn)
      huStar_cont hA₂_nn hA₂_lp
  have hpoint_pair : ∀ s ∈ Ioo 0 t, (A₁ s * A₂ s) * c ≤ Real.exp (ω * t) * (f₁ s * f₂ s) := by
    intro s hs
    have hpair_le : c ≤ ‖uStar s‖ * ‖u s‖ := by
      rw [← hpair_const s hs]; exact (Real.le_norm_self _).trans ((uStar s).le_opNorm _)
    have hexp_id : Real.exp (ω * t) * (Real.exp (-(ω * s)) * Real.exp (-(ω * (t - s)))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add,
        show ω * t + (-(ω * s) + -(ω * (t - s))) = 0 by ring, Real.exp_zero]
    rw [show Real.exp (ω * t) * (f₁ s * f₂ s) = (A₁ s * A₂ s) * (‖uStar s‖ * ‖u s‖) by
      calc Real.exp (ω * t) * (f₁ s * f₂ s) = ((A₁ s * A₂ s) * (‖uStar s‖ * ‖u s‖)) *
              (Real.exp (ω * t) * (Real.exp (-(ω * s)) * Real.exp (-(ω * (t - s))))) := by
            dsimp only [f₁, f₂]; ring
        _ = (A₁ s * A₂ s) * (‖uStar s‖ * ‖u s‖) := by rw [hexp_id, mul_one]]
    exact mul_le_mul_of_nonneg_left hpair_le (mul_nonneg (hA₁_nn s) (hA₂_nn s))
  calc (∫ s in Ioo 0 t, A₁ s * A₂ s) * c
      = ∫ s in Ioo 0 t, (A₁ s * A₂ s) * c := (integral_mul_const _ _).symm
    _ ≤ ∫ s in Ioo 0 t, Real.exp (ω * t) * (f₁ s * f₂ s) := setIntegral_mono_on
        ((hA₁_lp.integrable_mul hA₂_lp).mul_const c)
        ((hf₁_memLp.integrable_mul hf₂_memLp).const_mul (Real.exp (ω * t)))
        measurableSet_Ioo hpoint_pair
    _ = Real.exp (ω * t) * ∫ s in Ioo 0 t, f₁ s * f₂ s := integral_const_mul _ _
    _ ≤ Real.exp (ω * t) * ((∫ s in Ioo 0 t, f₁ s ^ p) ^ (1 / p) *
          (∫ s in Ioo 0 t, f₂ s ^ p.conjExponent) ^ (1 / p.conjExponent)) :=
        mul_le_mul_of_nonneg_left (MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
          (ae_of_all _ fun s ↦ by dsimp [f₁]; positivity [hA₁_nn s])
          (ae_of_all _ fun s ↦ by dsimp [f₂]; positivity [hA₂_nn s]) hf₁_memLp hf₂_memLp)
          (Real.exp_nonneg _)
    _ = Real.exp (ω * t) * (expWeightedLpNorm ω p (Ioo 0 t) (fun s ↦ A₁ s • u s) *
          weightedLpNorm (fun s ↦ ω * (t - s)) p.conjExponent (Ioo 0 t)
            (fun s ↦ A₂ s • uStar s)) := by
        have h1 := weightedLpNorm_weighted_eq_rpow_integral (φ := fun s ↦ ω * s) hpq.pos
          (continuousOn_const.mul continuousOn_id) hA₁_nn hA₁_lp hu_cont
        rw [weightedLpNorm_def, weightedLpENorm_def] at h1
        rw [h1, ← expWeightedLpENorm_def, ← expWeightedLpNorm_def,
          weightedLpNorm_weighted_eq_rpow_integral (φ := fun s ↦ ω * (t - s)) hpq.symm.pos
            (continuousOn_const.mul (continuous_const.sub continuous_id).continuousOn)
            hA₂_nn hA₂_lp huStar_cont]

private lemma opNorm_le_of_cutoff_Lp_bounds {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (hreflR : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    (S : StronglyContinuousSemigroup B) {ω p t num₁ num₂ : ℝ} (hp : 1 < p)
    (hnum₁_nn : 0 ≤ num₁) (hnum₂_nn : 0 ≤ num₂)
    {A₁ A₂ : ℝ → ℝ} (hA₁_nn : ∀ s, 0 ≤ A₁ s) (hA₂_nn : ∀ s, 0 ≤ A₂ s)
    (hA₁_lp : MemLp A₁ (ENNReal.ofReal p) (volume.restrict (Ioo 0 t)))
    (hA₂_lp : MemLp A₂ (ENNReal.ofReal p.conjExponent) (volume.restrict (Ioo 0 t)))
    (hdenom : 0 < ∫ s in Ioo 0 t, A₁ s * A₂ s)
    (hf_bound : ∀ x : B, expWeightedLpNorm ω p (Ioo 0 t)
      (fun s ↦ A₁ s • S.realOperator s x) ≤ num₁ * ‖x‖)
    (hb_bound : ∀ φStar : StrongDual ℝ B,
      weightedLpNorm (fun s ↦ ω * (t - s)) p.conjExponent (Ioo 0 t)
        (fun s ↦ A₂ s • (S.dualSemigroup hreflR).realOperator (t - s) φStar) ≤
        num₂ * ‖φStar‖) :
    ‖S.realOperator t‖ ≤
      Real.exp (ω * t) * ((num₁ * num₂) / ∫ s in Ioo 0 t, A₁ s * A₂ s) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (mul_nonneg hnum₁_nn hnum₂_nn) hdenom.le)) fun x ↦ ?_
  obtain ⟨φStar, hφStar_norm, hφStar_val⟩ := exists_dual_vector'' (𝕜 := ℝ) (S.realOperator t x)
  let SStar := S.dualSemigroup hreflR
  have hmain := integral_weighted_cutoff_bound (ω := ω) (t := t) hp hA₁_nn hA₂_nn hA₁_lp hA₂_lp
    ((S.realOperator_continuousOn_Ici x).mono Icc_subset_Ici_self)
    ((SStar.realOperator_continuousOn_Ici φStar).comp
      (continuous_const.sub continuous_id).continuousOn fun s hs ↦ sub_nonneg.mpr hs.2)
    (fun s hs ↦ (dualSemigroup_pairing_const S hreflR x φStar (Ioo_subset_Icc_self hs)).trans
      hφStar_val)
  have hprod_le := mul_le_mul (hf_bound x)
    ((hb_bound φStar).trans (mul_le_of_le_one_right hnum₂_nn hφStar_norm))
    (weightedLpNorm_nonneg _ _ _ _) (mul_nonneg hnum₁_nn (norm_nonneg x))
  have hbound1 : (∫ s in Ioo 0 t, A₁ s * A₂ s) * ‖S.realOperator t x‖ ≤
      (Real.exp (ω * t) * (num₁ * num₂)) * ‖x‖ :=
    (hmain.trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _))).trans_eq (by ring)
  calc ‖S.realOperator t x‖
      ≤ ((Real.exp (ω * t) * (num₁ * num₂)) * ‖x‖) / ∫ s in Ioo 0 t, A₁ s * A₂ s :=
        (le_div_iff₀' hdenom).mpr hbound1
    _ = (Real.exp (ω * t) * (num₁ * num₂ / ∫ s in Ioo 0 t, A₁ s * A₂ s)) * ‖x‖ := by
        generalize (∫ s in Ioo 0 t, A₁ s * A₂ s) = D; rw [div_eq_mul_inv, div_eq_mul_inv]; ring

private lemma reflexive_semigroup_norm_le_w1p_cutoff_real {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B]
    (hreflR : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    (S : StronglyContinuousSemigroup B) {ω p : ℝ} (hp : 1 < p) (hK : duhamelENorm S ω p ≠ ⊤)
    {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ m s) {t : ℝ} (ht : 0 < t)
    (Φ : IntervalW1p 0 t p) (hΦ0 : w1pRep ht Φ 0 = 0)
    (Ψ : IntervalW1p 0 t p.conjExponent) (hΨ0 : w1pRep ht Ψ 0 = 0) (ε₁ ε₂ : CutoffSign)
    (hdenom : 0 < ∫ s in Ioo 0 t,
      (ε₁.part (duhamelRadius S ω p ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ^ (1 / p)) *
      (ε₂.part (duhamelRadius S ω p ^ p.conjExponent *
        |timeReflect t (w1pRep ht Ψ) s| ^ p.conjExponent -
        |timeReflect t (w1pDeriv Ψ) s| ^ p.conjExponent) ^ (1 / p.conjExponent))) :
    ‖S.realOperator t‖ ≤
      Real.exp (ω * t) *
        ((expWeightedLpNorm ω p (Ioo 0 t)
            (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p * |w1pRep ht Φ s| ^ p -
              |w1pDeriv Φ s| ^ p) ^ (1 / p) • m s) *
          expWeightedLpNorm ω p.conjExponent (Ioo 0 t)
            (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p.conjExponent *
              |w1pRep ht Ψ s| ^ p.conjExponent - |w1pDeriv Ψ s| ^ p.conjExponent) ^
              (1 / p.conjExponent) • m s)) /
          ∫ s in Ioo 0 t,
            (ε₁.part (duhamelRadius S ω p ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ^
              (1 / p)) *
            (ε₂.part (duhamelRadius S ω p ^ p.conjExponent *
              |timeReflect t (w1pRep ht Ψ) s| ^ p.conjExponent -
              |timeReflect t (w1pDeriv Ψ) s| ^ p.conjExponent) ^ (1 / p.conjExponent))) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hm_icc : ContinuousOn m (Icc 0 t) := hm_cont.mono Icc_subset_Ici_self
  have hm_bound_icc : ∀ s ∈ Icc 0 t, ‖S.realOperator s‖ ≤ m s := fun s hs ↦ hm_bound s hs.1
  have hB₂_lp := memLp_cutoffPart_Ioo hpq.symm.pos (duhamelRadius_nonneg S ω p)
    (continuous_w1pRep ht Ψ).continuousOn (memLp_w1pDeriv hpq.symm.lt.le Ψ) ε₂
  have hA₂_lp : MemLp (fun s ↦ ε₂.part (duhamelRadius S ω p ^ p.conjExponent *
      |timeReflect t (w1pRep ht Ψ) s| ^ p.conjExponent -
      |timeReflect t (w1pDeriv Ψ) s| ^ p.conjExponent) ^ (1 / p.conjExponent))
      (ENNReal.ofReal p.conjExponent) (volume.restrict (Ioo 0 t)) :=
    (hB₂_lp.comp_measurePreserving (measurePreserving_timeReflect t)).ae_eq
      (ae_of_all _ fun s ↦ by simp only [Function.comp_apply, timeReflect_apply])
  exact opNorm_le_of_cutoff_Lp_bounds hreflR S hp
    (expWeightedLpNorm_nonneg _ _ _ _) (expWeightedLpNorm_nonneg _ _ _ _)
    (fun _ ↦ Real.rpow_nonneg (ε₁.part_nonneg _) _)
    (fun _ ↦ Real.rpow_nonneg (ε₂.part_nonneg _) _)
    (memLp_cutoffPart_Ioo hpq.pos (duhamelRadius_nonneg S ω p)
      (continuous_w1pRep ht Φ).continuousOn (memLp_w1pDeriv hp.le Φ) ε₁)
    hA₂_lp hdenom
    (expWeightedLpNorm_w1pCutoff_part_le S hp ht hK hm_icc hm_bound_icc Φ hΦ0 ε₁)
    (weightedLpNorm_backwardDual_w1pCutoff_part_le S hreflR hp ht hK hm_icc hm_bound_icc Ψ hΨ0 ε₂)

/-- Theorem `\ref{Th1.2p}` (`\eqref{LL.5bis}`, Footnote 2) for $W^{1,p}$ / $W^{1,q}$ Sobolev
cutoffs: for a $C_0$-semigroup $S$ on a complex reflexive Banach space $B$, $\omega \in \mathbb{R}$,
$1 < p$ with conjugate exponent $q$, $K_{\omega, p} < \infty$, continuous $m$ with
$\|S(s)\| \le m(s)$, $t > 0$, $\Phi \in W^{1,p}(]0, t[)$ with $\Phi(0) = 0$,
$\Psi \in W^{1,q}(]0, t[)$ with $\Psi(0) = 0$, and $\epsilon_1, \epsilon_2 \in \{-, +\}$,
$$\|S(t)\| \le e^{\omega t}
\frac{\|(\hat{r}_p(\omega)^p |\Phi|^p - |\Phi'|^p)_-^{1/p} m\|_{e^{\omega \cdot} L^p(0, t)}
\|(\hat{r}_p(\omega)^q |\Psi|^q - |\Psi'|^q)_-^{1/q} m\|_{e^{\omega \cdot} L^q(0, t)}}
{\int_0^t (\hat{r}_p(\omega)^p |\Phi|^p - |\Phi'|^p)_{\epsilon_1}^{1/p}
(\hat{r}_p(\omega)^q |\iota_t \Psi|^q - |\iota_t \Psi'|^q)_{\epsilon_2}^{1/q}\,ds}.$$ -/
theorem reflexive_semigroup_norm_le_w1p_cutoff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {ω p : ℝ} (hp : 1 < p) (hK : duhamelENorm S ω p ≠ ⊤)
    {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ m s) {t : ℝ} (ht : 0 < t)
    (Φ : IntervalW1p 0 t p) (hΦ0 : w1pRep ht Φ 0 = 0)
    (Ψ : IntervalW1p 0 t p.conjExponent) (hΨ0 : w1pRep ht Ψ 0 = 0) (ε₁ ε₂ : CutoffSign)
    (hdenom : 0 < ∫ s in Ioo 0 t,
      (ε₁.part (duhamelRadius S ω p ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ^ (1 / p)) *
      (ε₂.part (duhamelRadius S ω p ^ p.conjExponent *
        |timeReflect t (w1pRep ht Ψ) s| ^ p.conjExponent -
        |timeReflect t (w1pDeriv Ψ) s| ^ p.conjExponent) ^ (1 / p.conjExponent))) :
    ‖S.realOperator t‖ ≤
      Real.exp (ω * t) *
        ((expWeightedLpNorm ω p (Ioo 0 t)
            (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p * |w1pRep ht Φ s| ^ p -
              |w1pDeriv Φ s| ^ p) ^ (1 / p) • m s) *
          expWeightedLpNorm ω p.conjExponent (Ioo 0 t)
            (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p.conjExponent *
              |w1pRep ht Ψ s| ^ p.conjExponent - |w1pDeriv Ψ s| ^ p.conjExponent) ^
              (1 / p.conjExponent) • m s)) /
          ∫ s in Ioo 0 t,
            (ε₁.part (duhamelRadius S ω p ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ^
              (1 / p)) *
            (ε₂.part (duhamelRadius S ω p ^ p.conjExponent *
              |timeReflect t (w1pRep ht Ψ) s| ^ p.conjExponent -
              |timeReflect t (w1pDeriv Ψ) s| ^ p.conjExponent) ^ (1 / p.conjExponent))) := by
  have hreflR := surjective_inclusionInDoubleDual_real_of_complex hrefl
  have : CompleteSpace B := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hreflR
  exact reflexive_semigroup_norm_le_w1p_cutoff_real hreflR S hp hK hm_cont hm_bound ht Φ hΦ0 Ψ hΨ0
    ε₁ ε₂ hdenom

/-- Theorem `\ref{Th1.2p}` (`\eqref{LL.5bis}`) for $C^1([0, \infty))$ admissible cutoffs
`IsAdmissibleCutoff Φ` and `IsAdmissibleCutoff Ψ`: for a $C_0$-semigroup $S$ on a complex
reflexive Banach space $B$, $\omega \in \mathbb{R}$, $1 < p$ with conjugate exponent $q$,
$K_{\omega, p} < \infty$, continuous $m$ with $\|S(s)\| \le m(s)$, $t > 0$, admissible cutoffs
$\Phi, \Psi$, and $\epsilon_1, \epsilon_2 \in \{-, +\}$,
$$\|S(t)\| \le e^{\omega t}
\frac{\|(\hat{r}_p(\omega)^p \Phi^p - |\Phi'|^p)_-^{1/p} m\|_{e^{\omega \cdot} L^p(0, t)}
\|(\hat{r}_p(\omega)^q \Psi^q - |\Psi'|^q)_-^{1/q} m\|_{e^{\omega \cdot} L^q(0, t)}}
{\int_0^t (\hat{r}_p(\omega)^p \Phi^p - |\Phi'|^p)_{\epsilon_1}^{1/p}
(\hat{r}_p(\omega)^q (\iota_t \Psi)^q - |\iota_t \Psi'|^q)_{\epsilon_2}^{1/q}\,ds}.$$ -/
theorem reflexive_semigroup_norm_le_cutoff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {ω p : ℝ} (hp : 1 < p) (hK : duhamelENorm S ω p ≠ ⊤)
    {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ m s) {t : ℝ} (ht : 0 < t)
    {Φ Ψ : ℝ → ℝ} (hΦ : IsAdmissibleCutoff Φ) (hΨ : IsAdmissibleCutoff Ψ)
    (ε₁ ε₂ : CutoffSign)
    (hdenom : 0 < ∫ s in Ioo 0 t,
      (ε₁.part (duhamelRadius S ω p ^ p * Φ s ^ p - |deriv Φ s| ^ p) ^ (1 / p)) *
      (ε₂.part (duhamelRadius S ω p ^ p.conjExponent *
        timeReflect t Ψ s ^ p.conjExponent - |deriv (timeReflect t Ψ) s| ^ p.conjExponent) ^
        (1 / p.conjExponent))) :
    ‖S.realOperator t‖ ≤
      Real.exp (ω * t) *
        ((expWeightedLpNorm ω p (Ioo 0 t)
            (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p * Φ s ^ p -
              |deriv Φ s| ^ p) ^ (1 / p) • m s) *
          expWeightedLpNorm ω p.conjExponent (Ioo 0 t)
            (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p.conjExponent *
              Ψ s ^ p.conjExponent - |deriv Ψ s| ^ p.conjExponent) ^
              (1 / p.conjExponent) • m s)) /
          ∫ s in Ioo 0 t,
            (ε₁.part (duhamelRadius S ω p ^ p * Φ s ^ p - |deriv Φ s| ^ p) ^ (1 / p)) *
            (ε₂.part (duhamelRadius S ω p ^ p.conjExponent *
              timeReflect t Ψ s ^ p.conjExponent -
              |deriv (timeReflect t Ψ) s| ^ p.conjExponent) ^ (1 / p.conjExponent))) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have h_ac : ∀ {F : ℝ → ℝ} (hF : IsAdmissibleCutoff F) (r : ℝ) (hr : 1 ≤ r),
      ∃ Fw : IntervalW1p 0 t r, (∀ s ∈ Icc 0 t, w1pRep ht Fw s = F s) ∧
        w1pDeriv Fw =ᵐ[volume.restrict (Ioo 0 t)] deriv F := fun hF r hr ↦ by
    obtain ⟨Fw, ⟨h1, h2⟩, _⟩ := existsUnique_intervalW1p_of_ac ht hr
      ((hF.contDiffOn.mono (uIcc_of_le ht.le ▸ Icc_subset_Ici_self)).absolutelyContinuousOnInterval)
      (memLp_deriv_of_contDiffOn hF.contDiffOn)
    exact ⟨Fw, h1, h2⟩
  obtain ⟨Φw, hΦw_rep, hΦw_deriv⟩ := h_ac hΦ p hp.le
  obtain ⟨Ψw, hΨw_rep, hΨw_deriv⟩ := h_ac hΨ p.conjExponent hpq.symm.lt.le
  have hΨw_deriv_refl :
      timeReflect t (w1pDeriv Ψw) =ᵐ[volume.restrict (Ioo 0 t)] timeReflect t (deriv Ψ) :=
    ((measurePreserving_timeReflect t).quasiMeasurePreserving.ae_eq_comp hΨw_deriv).mono
      fun _ hs ↦ by simpa only [timeReflect_apply, Function.comp_apply] using hs
  have hdenom_eq : (∫ s in Ioo 0 t,
      (ε₁.part (duhamelRadius S ω p ^ p * |w1pRep ht Φw s| ^ p - |w1pDeriv Φw s| ^ p) ^ (1 / p)) *
      (ε₂.part (duhamelRadius S ω p ^ p.conjExponent *
        |timeReflect t (w1pRep ht Ψw) s| ^ p.conjExponent -
        |timeReflect t (w1pDeriv Ψw) s| ^ p.conjExponent) ^ (1 / p.conjExponent))) =
      ∫ s in Ioo 0 t,
        (ε₁.part (duhamelRadius S ω p ^ p * Φ s ^ p - |deriv Φ s| ^ p) ^ (1 / p)) *
        (ε₂.part (duhamelRadius S ω p ^ p.conjExponent *
          timeReflect t Ψ s ^ p.conjExponent - |deriv (timeReflect t Ψ) s| ^ p.conjExponent) ^
          (1 / p.conjExponent)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hΦw_deriv, hΨw_deriv_refl] with s hs hd1 hd2
    have hts : t - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2.le, sub_le_self t hs.1.le⟩
    rw [timeReflect_apply, timeReflect_apply] at hd2
    rw [hΦw_rep s (Ioo_subset_Icc_self hs), abs_of_nonneg (hΦ.nonneg hs.1.le), hd1,
      timeReflect_apply, hΨw_rep (t - s) hts, timeReflect_apply, abs_of_nonneg (hΨ.nonneg hts.1),
      hd2, abs_deriv_timeReflect, timeReflect_apply, timeReflect_apply]
  have hnum_ae : ∀ (r : ℝ) {F : ℝ → ℝ} (hF : IsAdmissibleCutoff F) (Fw : IntervalW1p 0 t r),
      (∀ s ∈ Icc 0 t, w1pRep ht Fw s = F s) → w1pDeriv Fw =ᵐ[volume.restrict (Ioo 0 t)] deriv F →
      expWeightedLpNorm ω r (Ioo 0 t)
        (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ r * |w1pRep ht Fw s| ^ r -
          |w1pDeriv Fw s| ^ r) ^ (1 / r) • m s) =
      expWeightedLpNorm ω r (Ioo 0 t)
        (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ r * F s ^ r -
          |deriv F s| ^ r) ^ (1 / r) • m s) := by
    intro r F hF Fw hrep hd
    refine expWeightedLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hd] with s hs hds
    rw [hrep s (Ioo_subset_Icc_self hs), abs_of_nonneg (hF.nonneg hs.1.le), hds]
  have hmain := reflexive_semigroup_norm_le_w1p_cutoff hrefl S hp hK hm_cont hm_bound ht
    Φw ((hΦw_rep 0 ⟨le_rfl, ht.le⟩).trans hΦ.apply_zero)
    Ψw ((hΨw_rep 0 ⟨le_rfl, ht.le⟩).trans hΨ.apply_zero) ε₁ ε₂ (hdenom_eq.symm ▸ hdenom)
  rwa [hnum_ae p hΦ Φw hΦw_rep hΦw_deriv, hnum_ae p.conjExponent hΨ Ψw hΨw_rep hΨw_deriv,
    hdenom_eq] at hmain

end MainTheorem

end Papers.arxiv_2303_09320
