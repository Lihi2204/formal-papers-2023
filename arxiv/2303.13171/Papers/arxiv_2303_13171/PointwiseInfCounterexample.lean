module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.LowerBounds

import PaperLib.Probability.VariationalSPDE.CylindricalAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sharpness of Uniform Step-Window Thresholds in Theorem 2

This module provides concrete, genuine-carrier counterexamples (`not_asympLe_pointwise_inf_noneq`
and `not_asympLe_pointwise_inf_eq`) under standard Lean axioms showing why the pointwise-in-$n$
infimum statements `(20)` and `(21)` in Theorem 2 of
Łukasz Stępień, *Adaptive step-size control for global approximation of SDEs driven by countably
dimensional Wiener process* (`arXiv:2303.13171v1`, lines 462–471) require either an individual
method $\overline{X}$ (`proof_lower_bound_noneq`, `proof_lower_bound_eq`) or uniform step-window
parameters `(Cbar₁, Cbar₂, n₀)` (`th_AC_noneq_uniform_inf`, `th_AC_eq_uniform_inf`):

Because the definition of $\chi_{noneq}$ (`\label{eq:bar_kn}`, `main.tex:343`) allows the threshold
$n_0 = n_0(\overline{X})$ to depend on the algorithm $\overline{X}$, taking an unrestricted
pointwise-in-$n$ infimum over all $\overline{X} \in \chi_{noneq}^{\bar{M}}$ (or
$\chi_{eq}^{\bar{M}}$) permits choosing, at each fixed index $m$, an admissible equidistant method
$\overline{X}^{(m)}$
with $n_0(\overline{X}^{(m)}) = m + 1$, $\bar{k}_m = 1$, and zero output at index $m$, yielding
cost-error product $\sqrt{M_m} \, \|X\|_2 < \frac{8}{9} \sqrt{M_m} \, \mathcal{C}_{noneq} \le
\frac{8}{9} \sqrt{M_m} \, \mathcal{C}_{eq}$ for every $m$ while the infimum remains strictly
positive of order $\Theta(\sqrt{M_m})$.

## Main declarations

* `Papers.arxiv_2303_13171.not_asympLe_pointwise_inf_noneq`
* `Papers.arxiv_2303_13171.not_asympLe_pointwise_inf_eq`

## Source correspondence

* `main.tex` (`arXiv:2303.13171v1`, lines 343, 462–471):
  Theorem 2.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

section PointwiseInfimumCounterexample

private noncomputable def counterEps : ℝ := 1 / (Real.exp 8 - 1)

private lemma counterEps_pos : 0 < counterEps := by
  have hexp : 1 < Real.exp 8 := Real.one_lt_exp_iff.mpr (by norm_num)
  exact div_pos zero_lt_one (sub_pos.mpr hexp)

private lemma counterEps_le_one : counterEps ≤ 1 := by
  dsimp only [counterEps]
  have hexp8 : 2 ≤ Real.exp 8 := by
    have := Real.add_one_le_exp 8
    linarith
  exact div_le_one_of_le₀ (by linarith) (by linarith)

private noncomputable def counterSigma (t : ℝ) : SeqL2 :=
  ((1 + counterEps - max 0 (min t 1))⁻¹) • seqBasis 0

private lemma exists_counterSigma_ne_zero : ∃ t ∈ Icc (0 : ℝ) 1, counterSigma t ≠ 0 := by
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun h0 ↦ ?_⟩
  have h1 : ‖counterSigma 0‖ = 0 := by rw [h0, norm_zero]
  dsimp only [counterSigma] at h1
  rw [norm_smul, seqBasis.orthonormal.1 0, mul_one, min_eq_left zero_le_one,
    max_eq_left le_rfl, sub_zero,
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [counterEps_pos]))] at h1
  exact (inv_ne_zero (by linarith [counterEps_pos])) h1

private lemma projL2_counterSigma_of_pos {k : ℕ} (hk : 0 < k) (t : ℝ) :
    projL2 k (counterSigma t) = counterSigma t := by
  ext i
  dsimp only [counterSigma]
  rw [projL2_apply]
  split_ifs with hik
  · rfl
  · have hi0 : i ≠ 0 := by omega
    simp [seqBasis_apply, lp.single_apply, hi0]

private lemma driftHypotheses_zero_unit : DriftHypotheses 1 1 (fun _ _ : ℝ ↦ (0 : ℝ)) where
  pos_T := zero_lt_one
  pos_C₁ := zero_lt_one
  cont_uncurry := continuousOn_const
  contDiff_x _ _ := contDiff_const
  cont_deriv_x := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) p.2) = fun _ ↦ 0 := by
      ext p; simp
    rw [heq]; exact continuousOn_const
  cont_deriv2_x := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) p.2) = fun _ ↦ 0 := by
      ext p; simp
    rw [heq]; exact continuousOn_const
  a1 _ _ _ _ x := by simp only [sub_self, abs_zero, one_mul]; positivity
  a2 _ _ := by simp
  a3 _ _ _ _ := by simp
  a4 _ _ _ _ := by simp

private lemma isDecaySeq_invSucc : IsDecaySeq (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  rw [isDecaySeq_iff]
  refine ⟨fun k ↦ by positivity, fun i j hij ↦ ?_, ?_⟩
  · have hij' : (i : ℝ) + 1 < (j : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hij 1
    exact one_div_lt_one_div_of_lt (by positivity) hij'
  · simp only [one_div]
    exact (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr fun _ ↦ rfl

private lemma diffusionHypotheses_counterSigma :
    DiffusionHypotheses 1 (max 1 (counterEps ^ 2)⁻¹)
      (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) counterSigma := by
  have hε := counterEps_pos
  have hnorm_e0 : ‖seqBasis 0‖ = 1 := seqBasis.orthonormal.1 0
  refine
    { pos_T := zero_lt_one
      pos_C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      decay := isDecaySeq_invSucc
      s1 := ?_
      s2 := fun t ht s hs ↦ ?_
      s3 := fun k t ht ↦ ?_ }
  · dsimp only [counterSigma]
    rw [norm_smul, hnorm_e0, mul_one, min_eq_left zero_le_one, max_eq_left le_rfl, sub_zero,
      Real.norm_of_nonneg (by positivity)]
    have hlt1 : (1 + counterEps)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact hlt1.trans (le_max_left _ _)
  · dsimp only [counterSigma]
    rw [← sub_smul, norm_smul, hnorm_e0, mul_one, min_eq_left ht.2, max_eq_right ht.1,
      min_eq_left hs.2, max_eq_right hs.1, Real.norm_eq_abs]
    have hd1 : 0 < 1 + counterEps - t := by linarith [ht.2]
    have hd2 : 0 < 1 + counterEps - s := by linarith [hs.2]
    have hprod_ge : counterEps ^ 2 ≤ (1 + counterEps - t) * (1 + counterEps - s) := by
      have h1 : counterEps ≤ 1 + counterEps - t := by linarith [ht.2]
      have h2 : counterEps ≤ 1 + counterEps - s := by linarith [hs.2]
      calc counterEps ^ 2 = counterEps * counterEps := sq counterEps
        _ ≤ (1 + counterEps - t) * (1 + counterEps - s) := mul_le_mul h1 h2 hε.le hd1.le
    have hsub_eq : (1 + counterEps - t)⁻¹ - (1 + counterEps - s)⁻¹ =
        (t - s) / ((1 + counterEps - t) * (1 + counterEps - s)) := by
      field_simp [hd1.ne', hd2.ne']; ring
    rw [hsub_eq, abs_div, abs_of_pos (mul_pos hd1 hd2)]
    calc |t - s| / ((1 + counterEps - t) * (1 + counterEps - s))
        ≤ |t - s| / counterEps ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hε 2) hprod_ge
      _ = (counterEps ^ 2)⁻¹ * |t - s| := by ring
      _ ≤ max 1 (counterEps ^ 2)⁻¹ * |t - s| :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hp0 : projL2 0 (counterSigma t) = 0 := by ext i; simp
      rw [hp0, sub_zero]
      dsimp only [counterSigma]
      rw [norm_smul, hnorm_e0, mul_one, min_eq_left ht.2, max_eq_right ht.1,
        Real.norm_of_nonneg (by positivity [show 0 < 1 + counterEps - t by linarith [ht.2]])]
      have hd : counterEps ≤ 1 + counterEps - t := by linarith [ht.2]
      have h1 : (1 + counterEps - t)⁻¹ ≤ counterEps⁻¹ := inv_anti₀ hε hd
      have h2 : counterEps⁻¹ ≤ (counterEps ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hε 2) (by nlinarith [counterEps_le_one])
      simpa using (h1.trans h2).trans (le_max_right 1 _)
    · rw [projL2_counterSigma_of_pos hk_pos t, sub_self, norm_zero]
      have : (0 : ℝ) < max 1 (counterEps ^ 2)⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity

private lemma integral_norm_counterSigma_eq_eight :
    ∫ s in (0 : ℝ)..1, ‖counterSigma s‖ = 8 := by
  have hε := counterEps_pos
  have hnorm_e0 : ‖seqBasis 0‖ = 1 := seqBasis.orthonormal.1 0
  have hcongr : EqOn (fun s : ℝ ↦ ‖counterSigma s‖)
      (fun s : ℝ ↦ (1 + counterEps - s)⁻¹) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    dsimp only [counterSigma]
    rw [norm_smul, hnorm_e0, mul_one, min_eq_left hs.2, max_eq_right hs.1,
      Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hs.2]))]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -Real.log (1 + counterEps - x))
        ((1 + counterEps - s)⁻¹) s := by
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    have hd_pos : 0 < 1 + counterEps - s := by linarith [hs.2]
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + counterEps - x) (-1) s :=
      (hasDerivAt_id s).const_sub (1 + counterEps)
    have hlog := (hlin.log hd_pos.ne').neg
    convert hlog using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 + counterEps - s)⁻¹) volume 0 1 := by
    refine (ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn ?_
      ).intervalIntegrable_of_Icc zero_le_one
    intro s hs
    simp only [Pi.sub_apply, id_eq]
    exact ne_of_gt (by linarith [hs.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hratio : (1 + counterEps) / counterEps = Real.exp 8 := by
    dsimp only [counterEps]
    have hexp_ne : Real.exp 8 - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))).ne'
    field_simp [hexp_ne]
    ring
  have h1 : -Real.log (1 + counterEps - 1) - -Real.log (1 + counterEps - 0) =
      Real.log ((1 + counterEps) / counterEps) := by
    rw [add_sub_cancel_left, sub_zero, Real.log_div (by linarith) hε.ne']
    ring
  rw [h1, hratio, Real.log_exp]

private lemma l2ProcessNormSq_sol_counterSigma_le_eight {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) :
    l2ProcessNormSq P 1 (sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0) ≤ 8 := by
  have := hW.isProbabilityMeasure
  have ha := driftHypotheses_zero_unit
  have hσ := diffusionHypotheses_counterSigma
  have hε := counterEps_pos
  have hnorm_e0 : ‖seqBasis 0‖ = 1 := seqBasis.orthonormal.1 0
  have hX_mem := memLp_prod_sol hW ha hσ 0
  refine (l2ProcessNormSq_eq_integral_prod zero_le_one hX_mem).trans_le ?_
  rw [integral_prod_symm _ hX_mem.integrable_sq]
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hslice_le : ∀ t ∈ Ioc (0 : ℝ) 1,
      ∫ ω, (sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 t ω) ^ 2 ∂P ≤
        (1 + counterEps - t)⁻¹ := by
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hsol_eq (ω : Ω) :
        sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 t ω =
          wienerIntInf ℱ W P 1 counterSigma t.toNNReal ω := by
      have heq := (solvesTimeDepAdditiveEqOn_sol hW ha hσ 0 ω).2 t ht_icc
      simpa using heq
    simp_rw [hsol_eq]
    have ht_nn : t.toNNReal ≤ ⟨1, zero_le_one⟩ := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have hiso := (isCylindricalHSWienerIntegral_wienerIntInf hW hσ).integral_norm_sub_sq_eq
      hW (by positivity : (0 : ℝ≥0) ≤ t.toNNReal) ht_nn
    simp only [wienerIntInf_zero, sub_zero, Real.norm_eq_abs, sq_abs] at hiso
    rw [hiso, NNReal.coe_zero, Real.coe_toNNReal t ht.1.le]
    have hconst_int : (fun ω : Ω ↦ ∫ r in Icc 0 t,
        (diffOpInf counterSigma r.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        fun _ ↦ ∫ r in (0 : ℝ)..t, (1 + counterEps - r)⁻¹ ^ 2 := by
      ext ω
      rw [intervalIntegral.integral_of_le ht.1.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
      rw [hilbertSchmidtNorm_diffOpInf, Real.coe_toNNReal r hr.1]
      dsimp only [counterSigma]
      rw [norm_smul, hnorm_e0, mul_one, min_eq_left (hr.2.trans ht.2), max_eq_right hr.1,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hr.2, ht.2]))]
    rw [hconst_int, integral_const, probReal_univ, one_smul]
    have hderiv_sq : ∀ r ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ (1 + counterEps - x)⁻¹) ((1 + counterEps - r)⁻¹ ^ 2) r := by
      rw [Set.uIcc_of_le ht.1.le]
      intro r hr
      have hd_pos : 0 < 1 + counterEps - r := by linarith [hr.2, ht.2]
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + counterEps - x) (-1) r :=
        (hasDerivAt_id r).const_sub (1 + counterEps)
      have hinv := hlin.inv hd_pos.ne'
      convert hinv using 1
      rw [inv_pow, ← one_div]
      ring
    have hint_sq : IntervalIntegrable (fun r : ℝ ↦ (1 + counterEps - r)⁻¹ ^ 2) volume 0 t := by
      refine ((ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn ?_).pow 2
        ).intervalIntegrable_of_Icc ht.1.le
      intro r hr
      simp only [Pi.sub_apply, id_eq]
      exact ne_of_gt (by linarith [hr.2, ht.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq hint_sq]
    have : 0 ≤ (1 + counterEps - 0)⁻¹ := inv_nonneg.mpr (by linarith)
    linarith
  have hdom_int : IntegrableOn (fun t : ℝ ↦ (1 + counterEps - t)⁻¹) (Ioc 0 1) volume := by
    refine (ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn ?_
      ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    intro t ht
    simp only [Pi.sub_apply, id_eq]
    exact ne_of_gt (by linarith [ht.2])
  calc ∫ t, (∫ ω, (sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 t ω) ^ 2 ∂P) ∂ν
      ≤ ∫ t, (1 + counterEps - t)⁻¹ ∂ν := by
        refine integral_mono_ae hX_mem.integrable_sq.integral_prod_right hdom_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hslice_le t ht
    _ = ∫ t in (0 : ℝ)..1, ‖counterSigma t‖ := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        dsimp only [counterSigma]
        rw [norm_smul, hnorm_e0, mul_one, min_eq_left ht.2, max_eq_right ht.1,
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [ht.2]))]
    _ = 8 := integral_norm_counterSigma_eq_eight

private lemma l2ProcessNorm_sol_sub_truncSol_counterSigma_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsNormalCylindricalBrownian ℱ W P)
    {M : ℕ} (hM : 0 < M) :
    l2ProcessNorm P 1 (fun t ω ↦ sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 t ω -
      truncSol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 M t ω) = 0 := by
  have := hW.isProbabilityMeasure
  have ha := driftHypotheses_zero_unit
  have hσ := diffusionHypotheses_counterSigma
  have hprod := (memLp_prod_sol hW ha hσ 0).sub (memLp_prod_truncSol hW ha hσ 0 M)
  apply le_antisymm _ (l2ProcessNorm_nonneg _ _ _)
  have hle := l2ProcessNorm_le_of_forall_Ioc (P := P)
    (X := fun t ω ↦ sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 t ω -
      truncSol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 M t ω)
    zero_le_one le_rfl hprod fun t ht ↦ ?_
  · simpa using hle
  · have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hdiff_eq (ω : Ω) :
        (sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 t ω -
          truncSol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 M t ω) ^ 2 =
          ‖wienerIntInf ℱ W P 1 counterSigma t.toNNReal ω -
            wienerInt ℱ W P 1 counterSigma M t.toNNReal ω‖ ^ 2 := by
      have hs1 := (solvesTimeDepAdditiveEqOn_sol hW ha hσ 0 ω).2 t ht_icc
      have hs2 := (solvesTimeDepAdditiveEqOn_truncSol hW ha hσ 0 M ω).2 t ht_icc
      simp only [intervalIntegral.integral_zero, zero_add, Real.toNNReal_zero,
        wienerIntInf_zero, wienerInt_zero, sub_zero] at hs1 hs2
      rw [hs1, hs2, Real.norm_eq_abs, sq_abs]
    simp_rw [hdiff_eq]
    have ht_nn : t.toNNReal ≤ ⟨1, zero_le_one⟩ := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have hiso := ((isCylindricalHSWienerIntegral_wienerIntInf hW hσ).sub hW
      (isCylindricalHSWienerIntegral_wienerInt hW hσ M)).integral_norm_sub_sq_eq
      hW (by positivity : (0 : ℝ≥0) ≤ t.toNNReal) ht_nn
    simp only [wienerIntInf_zero, wienerInt_zero, sub_self, sub_zero] at hiso
    rw [hiso, zero_pow two_ne_zero]
    refine le_of_eq (integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_))
    refine setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦ ?_
    change (diffOpInf counterSigma r.toNNReal ω -
      diffOp M counterSigma r.toNNReal ω).hilbertSchmidtNorm ^ 2 = 0
    rw [hilbertSchmidtNorm_diffOpInf_sub_diffOp, projL2_counterSigma_of_pos hM, sub_self,
      norm_zero, zero_pow two_ne_zero]

private lemma uniform_cost_err_lower_counterSigma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (m : ℕ) (alg : AdmissibleMethod W P 1 (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))),
        alg.M = (fun n : ℕ ↦ n + 1) →
        c₀ * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
          Real.sqrt (methodCost 1 counterSigma alg m) *
            l2ProcessNorm P 1
              (fun t ω ↦ sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 t ω - alg.eval m t ω) := by
  have := hW.isProbabilityMeasure
  have ha := driftHypotheses_zero_unit
  have hσ := diffusionHypotheses_counterSigma
  have hnorm_e0 : ‖seqBasis 0‖ = 1 := seqBasis.orthonormal.1 0
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := l2ProcessNorm_truncSol_sub_eulerProcess_le hW ha hσ 0
  let C_big : ℕ := ⌈192 * K₂ ^ 2⌉₊ + 1
  have hC_pos : 0 < C_big := Nat.succ_pos _
  have hC_ge1 : (1 : ℝ) ≤ (C_big : ℝ) := by exact_mod_cast hC_pos
  have hC_ge_K : 192 * K₂ ^ 2 ≤ (C_big : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp [C_big]; push_cast; linarith)
  let c₀ : ℝ := 1 / (2 * Real.sqrt (48 * (C_big : ℝ)))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨c₀, hc₀_pos, fun m alg hM_eq ↦ ?_⟩
  rw [methodCost_of_exists_ne_zero exists_counterSigma_ne_zero, hM_eq]
  have hMm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [Real.sqrt_mul hMm_pos.le, mul_assoc, mul_comm c₀]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  let k : ℕ := (alg.π m).steps
  have hk_pos : 0 < k := (alg.π m).pos_steps
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  let q : ℕ := C_big * k
  have hq_pos : 0 < q := Nat.mul_pos hC_pos hk_pos
  let π_eq := equidistantPartition zero_lt_one q hq_pos
  let π_tilde := unionPartition (alg.π m) π_eq
  let Ψ_ref : (Fin (alg.M m) × Fin π_tilde.steps → ℝ) × ℝ → ℝ := fun p ↦
    alg.Φ m (refineWienerVec (alg.M m) (alg.π m) π_eq p.1, p.2)
  have hΨ_ref : Measurable Ψ_ref :=
    (alg.measurable_Φ m).comp
      (((measurable_refineWienerVec (alg.M m) (alg.π m) π_eq).comp measurable_fst).prodMk
        measurable_snd)
  have heval_eq : (fun p : Ω × ℝ ↦
      Ψ_ref (gridWienerVec W (alg.M m) π_tilde.steps π_tilde.grid p.1, p.2)) =
      fun p : Ω × ℝ ↦
        alg.Φ m (gridWienerVec W (alg.M m) (alg.π m).steps (alg.π m).grid p.1, p.2) := by
    ext p; dsimp only [Ψ_ref]; rw [refineWienerVec_gridWienerVec]
  have hY_ref : MemLp (fun p : Ω × ℝ ↦
      Ψ_ref (gridWienerVec W (alg.M m) π_tilde.steps π_tilde.grid p.1, p.2)) 2
      (P.prod (volume.restrict (Ioc 0 1))) := by
    rw [heval_eq]; exact alg.memLp_eval m
  have hbridge := l2ProcessNorm_eulerProcess_sub_measurable_ge hW ha hσ 0 (alg.M m) π_tilde
    hΨ_ref hY_ref
  have hnorm_ref : l2ProcessNorm P 1 (fun t ω ↦
      eulerProcess W (fun _ _ ↦ 0) counterSigma 0 (alg.M m) π_tilde t ω -
        Ψ_ref (gridWienerVec W (alg.M m) π_tilde.steps π_tilde.grid ω, t)) =
      l2ProcessNorm P 1 (fun t ω ↦
        eulerProcess W (fun _ _ ↦ 0) counterSigma 0 (alg.M m) π_tilde t ω - alg.eval m t ω) := by
    congr 2; ext t ω
    rw [AdmissibleMethod.eval_apply]
    dsimp only [Ψ_ref]
    rw [refineWienerVec_gridWienerVec]
  rw [hnorm_ref] at hbridge
  have hM_pos : 0 < alg.M m := by rw [hM_eq]; exact Nat.succ_pos m
  have hX_mem := memLp_prod_sol hW ha hσ 0
  have hXM_mem := memLp_prod_truncSol hW ha hσ 0 (alg.M m)
  have hE_mem := memLp_prod_eulerProcess hW ha hσ 0 (alg.M m) π_tilde
  have hY_mem : MemLp (fun p : Ω × ℝ ↦ alg.eval m p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 1))) := by
    simpa only [AdmissibleMethod.eval_apply] using alg.memLp_eval m
  have htri1 := l2ProcessNorm_sub_le zero_le_one
    (X := eulerProcess W (fun _ _ ↦ 0) counterSigma 0 (alg.M m) π_tilde)
    (Y := truncSol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 (alg.M m))
    (Z := alg.eval m) (hE_mem.sub hXM_mem) (hXM_mem.sub hY_mem)
  rw [l2ProcessNorm_sub_comm P 1 (eulerProcess W (fun _ _ ↦ 0) counterSigma 0 (alg.M m) π_tilde)
    (truncSol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 (alg.M m))] at htri1
  have htri2 := l2ProcessNorm_sub_le zero_le_one
    (X := truncSol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 (alg.M m))
    (Y := sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0)
    (Z := alg.eval m) (hXM_mem.sub hX_mem) (hX_mem.sub hY_mem)
  rw [l2ProcessNorm_sub_comm P 1 (truncSol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 (alg.M m))
    (sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0),
    l2ProcessNorm_sol_sub_truncSol_counterSigma_eq_zero hW hM_pos, zero_add] at htri2
  have hdisc := hK₂ (alg.M m) π_tilde
  rw [Real.sqrt_one, one_mul] at hdisc
  have hlow_err : Real.sqrt ((1 / 6 : ℝ) * ∑ j ∈ range π_tilde.steps,
      ‖projL2 (alg.M m) (counterSigma (π_tilde.grid j))‖ ^ 2 *
        (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2) - K₂ * π_tilde.meshSize ≤
      l2ProcessNorm P 1
        (fun t ω ↦ sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 t ω - alg.eval m t ω) := by
    linarith
  have hmul_k := mul_le_mul_of_nonneg_left hlow_err (Real.sqrt_nonneg (k : ℝ))
  have htel : ∑ j ∈ range π_tilde.steps, (π_tilde.grid (j + 1) - π_tilde.grid j) = 1 := by
    have hrec (r : ℕ) :
        ∑ j ∈ range r, (π_tilde.grid (j + 1) - π_tilde.grid j) =
          π_tilde.grid r - π_tilde.grid 0 := by
      induction r with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hrec π_tilde.steps, π_tilde.grid_last, π_tilde.grid_zero, sub_zero]
  have hcs : 1 ≤ (∑ j ∈ range π_tilde.steps, (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2) *
      (π_tilde.steps : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range π_tilde.steps)
      (fun j ↦ π_tilde.grid (j + 1) - π_tilde.grid j) (fun _ ↦ (1 : ℝ))
    simpa [htel] using h
  have hsteps_le : (π_tilde.steps : ℝ) ≤ 2 * (C_big : ℝ) * (k : ℝ) := by
    have h1 : π_tilde.steps ≤ k + C_big * k := by
      have hu := (unionPartition_steps_le (alg.π m) π_eq).trans (Nat.sub_le _ _)
      simpa [k, π_eq, q] using hu
    have h2 : (π_tilde.steps : ℝ) ≤ (k : ℝ) + (C_big : ℝ) * (k : ℝ) := by exact_mod_cast h1
    nlinarith
  have hcoef_ge (j : ℕ) (hj : j ∈ range π_tilde.steps) :
      (1 / 4 : ℝ) ≤ ‖projL2 (alg.M m) (counterSigma (π_tilde.grid j))‖ ^ 2 := by
    have hj_icc := π_tilde.grid_mem_Icc (Finset.mem_range.mp hj).le
    rw [projL2_counterSigma_of_pos hM_pos]
    dsimp only [counterSigma]
    rw [norm_smul, hnorm_e0, mul_one, min_eq_left hj_icc.2, max_eq_right hj_icc.1,
      Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hj_icc.2, counterEps_pos]))]
    have hd_pos : 0 < 1 + counterEps - π_tilde.grid j := by linarith [hj_icc.2, counterEps_pos]
    have hd_le2 : 1 + counterEps - π_tilde.grid j ≤ 2 := by
      linarith [hj_icc.1, counterEps_le_one]
    have hinv_ge : (1 / 2 : ℝ) ≤ (1 + counterEps - π_tilde.grid j)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hd_pos hd_le2
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ ((1 + counterEps - π_tilde.grid j)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hinv_ge 2
  have hsum_ge : (1 / 4 : ℝ) * ∑ j ∈ range π_tilde.steps,
      (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2 ≤
      ∑ j ∈ range π_tilde.steps,
        ‖projL2 (alg.M m) (counterSigma (π_tilde.grid j))‖ ^ 2 *
          (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right (hcoef_ge j hj) (sq_nonneg _)
  have hbridge_ge : 2 * c₀ ≤ Real.sqrt (k : ℝ) * Real.sqrt ((1 / 6 : ℝ) *
      ∑ j ∈ range π_tilde.steps,
        ‖projL2 (alg.M m) (counterSigma (π_tilde.grid j))‖ ^ 2 *
          (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (k : ℝ))]
    have hkt_pos : (0 : ℝ) < 2 * (C_big : ℝ) * (k : ℝ) := by positivity
    have hdt_ge : 1 / (2 * (C_big : ℝ) * (k : ℝ)) ≤
        ∑ j ∈ range π_tilde.steps, (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2 := by
      rw [div_le_iff₀ hkt_pos]
      refine hcs.trans (mul_le_mul_of_nonneg_left hsteps_le ?_)
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hin : 1 / (48 * (C_big : ℝ)) ≤ (k : ℝ) * ((1 / 6 : ℝ) *
        ∑ j ∈ range π_tilde.steps,
          ‖projL2 (alg.M m) (counterSigma (π_tilde.grid j))‖ ^ 2 *
            (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2) := by
      calc 1 / (48 * (C_big : ℝ))
          = (k : ℝ) * ((1 / 6 : ℝ) * ((1 / 4 : ℝ) * (1 / (2 * (C_big : ℝ) * (k : ℝ))))) := by
              field_simp [(show (k : ℝ) ≠ 0 by positivity), (show (C_big : ℝ) ≠ 0 by positivity)]
              ring
        _ ≤ (k : ℝ) * ((1 / 6 : ℝ) * ((1 / 4 : ℝ) *
              ∑ j ∈ range π_tilde.steps, (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2)) := by
              gcongr
        _ ≤ (k : ℝ) * ((1 / 6 : ℝ) * ∑ j ∈ range π_tilde.steps,
              ‖projL2 (alg.M m) (counterSigma (π_tilde.grid j))‖ ^ 2 *
                (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2) := by
              gcongr
    have hlhs : 2 * c₀ = Real.sqrt (1 / (48 * (C_big : ℝ))) := by
      dsimp only [c₀]
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 48 * (C_big : ℝ))).ne']
    rw [hlhs]
    exact Real.sqrt_le_sqrt hin
  have hpen_le : Real.sqrt (k : ℝ) * (K₂ * π_tilde.meshSize) ≤ c₀ := by
    have hmesh : π_tilde.meshSize ≤ 1 / ((C_big : ℝ) * (k : ℝ)) := by
      calc π_tilde.meshSize ≤ π_eq.meshSize := unionPartition_meshSize_le_right (alg.π m) π_eq
        _ = 1 / (q : ℝ) := equidistantPartition_meshSize zero_lt_one q hq_pos
        _ = 1 / ((C_big : ℝ) * (k : ℝ)) := by dsimp [q]; push_cast; rfl
    have hsqk_ge1 : 1 ≤ Real.sqrt (k : ℝ) := by
      simpa using Real.sqrt_le_sqrt hk_ge1
    have hsqk_pos : 0 < Real.sqrt (k : ℝ) := by positivity
    have h1 : Real.sqrt (k : ℝ) * (K₂ * π_tilde.meshSize) ≤ K₂ / (C_big : ℝ) := by
      calc Real.sqrt (k : ℝ) * (K₂ * π_tilde.meshSize)
          ≤ Real.sqrt (k : ℝ) * (K₂ * (1 / ((C_big : ℝ) * (k : ℝ)))) := by gcongr
        _ = (K₂ / (C_big : ℝ)) / Real.sqrt (k : ℝ) := by
            have hsq2 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
            nth_rw 2 [← hsq2]
            field_simp [hsqk_pos.ne', (show (C_big : ℝ) ≠ 0 by positivity)]
        _ ≤ K₂ / (C_big : ℝ) := div_le_self (by positivity) hsqk_ge1
    have h2 : K₂ / (C_big : ℝ) ≤ c₀ := by
      have hsq_le : (K₂ / (C_big : ℝ)) ^ 2 ≤ c₀ ^ 2 := by
        dsimp only [c₀]
        rw [div_pow, div_pow, one_pow, mul_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 48 * (C_big : ℝ))]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hC_ge_K, hC_ge1]
      nlinarith [show 0 ≤ K₂ / (C_big : ℝ) by positivity, hc₀_pos]
    exact h1.trans h2
  change c₀ ≤ Real.sqrt (k : ℝ) * l2ProcessNorm P 1
    (fun t ω ↦ sol ℱ W P 1 (fun _ _ ↦ 0) counterSigma 0 t ω - alg.eval m t ω)
  linarith [hmul_k, hbridge_ge, hpen_le]

private lemma mem_admissibleTruncations_succ :
    (fun n : ℕ ↦ n + 1) ∈ admissibleTruncations (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  rw [mem_admissibleTruncations_iff]
  refine ⟨fun i j hij ↦ Nat.add_le_add_right hij 1,
    tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id, ?_⟩
  refine squeeze_zero (g := fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    (fun n ↦ by positivity) (fun n ↦ ?_) ?_
  · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc Real.sqrt (n : ℝ) * (1 / (((n + 1 : ℕ) : ℝ) + 1))
        ≤ Real.sqrt ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul (Real.sqrt_le_sqrt (by linarith))
            (one_div_le_one_div_of_le hn1 (by push_cast; linarith))
            (by positivity) (by positivity)
      _ = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-1 : ℝ) := by
          rw [Real.sqrt_eq_rpow, one_div ((n : ℝ) + 1), ← Real.rpow_neg_one ((n : ℝ) + 1)]
      _ = ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hn1]; norm_num
      _ = (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := rfl
  · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private noncomputable def zeroOutputEquidistantAlg {Ω : Type*} [MeasurableSpace Ω]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) :
    AdmissibleMethod W P 1 (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) where
  M := fun n ↦ n + 1
  π := fun n ↦ equidistantPartition zero_lt_one (if n ≤ m then 1 else n)
    (by split_ifs with h <;> omega)
  Φ := fun _ _ ↦ 0
  mem_trunc := mem_admissibleTruncations_succ
  steps_bounds := ⟨1, zero_lt_one, 1, zero_lt_one, m + 1, fun n hn ↦ by
    have hnot : ¬ n ≤ m := by omega
    rw [equidistantPartition_steps, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    refine ⟨?_, by ring_nf; exact le_rfl⟩
    rw [one_mul]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩⟩
  measurable_Φ := fun _ ↦ measurable_const
  memLp_eval := fun _ ↦ memLp_const 0

private lemma isEquidistant_zeroOutputEquidistantAlg {Ω : Type*} [MeasurableSpace Ω]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) :
    (zeroOutputEquidistantAlg W P m).IsEquidistant zero_lt_one := by
  rw [AdmissibleMethod.isEquidistant_iff]
  exact ⟨0, fun _ _ _ _ ↦ by simp [zeroOutputEquidistantAlg]⟩

/-- **Counterexample to unrestricted pointwise-in-$n$ infimum in Theorem 2 (`\label{th:AC_noneq}`,
`main.tex:465`)**: under standard Lean axioms, there exist a complete right-continuous filtered
probability space carrying a countably dimensional Wiener process `W`, genuine coefficients
`(a, σ, δ, x₀)` satisfying `(A1)`–`(A4)` and `(S1)`–`(S3)` with `σ ≢ 0`, and an admissible
truncation sequence `M ∈ admissibleTruncations δ` such that the unrestricted pointwise-in-$n$
infimum over all `alg ∈ \chi_{noneq}` with `alg.M = M` **fails** to satisfy `(20)`. -/
theorem not_asympLe_pointwise_inf_noneq :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℕ → ℝ≥0 → Ω → ℝ) (P : @Measure Ω mΩ)
      (T C₁ C₂ : ℝ) (δ : ℕ → ℝ) (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ → ℕ),
      @IsNormalCylindricalBrownian Ω ℕ mΩ ℱ W P ∧
      DriftHypotheses T C₁ a ∧
      DiffusionHypotheses T C₂ δ σ ∧
      (∃ t ∈ Icc 0 T, σ t ≠ 0) ∧
      M ∈ admissibleTruncations δ ∧
      ¬ AsympLe (fun n ↦ Real.sqrt (M n : ℝ) * constNoneq T σ)
        (fun n ↦ sInf ((fun alg : @AdmissibleMethod Ω mΩ W P T δ ↦
          Real.sqrt (@methodCost Ω mΩ W P T σ δ alg n) *
            @l2ProcessNorm Ω mΩ P T
              (fun t ω ↦ @sol Ω mΩ ℱ W P T a σ x₀ t ω - alg.eval n t ω)) ''
          {alg | alg.M = M})) := by
  obtain ⟨Ω, mΩ, _, P, ℱ, W, hW⟩ := exists_isNormalCylindricalBrownian.{0} ℕ
  let _ : MeasurableSpace Ω := mΩ
  have := hW.isProbabilityMeasure
  let a : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let C₂ : ℝ := max 1 (counterEps ^ 2)⁻¹
  let M : ℕ → ℕ := fun n ↦ n + 1
  have ha : DriftHypotheses 1 1 a := driftHypotheses_zero_unit
  have hσ : DiffusionHypotheses 1 C₂ δ counterSigma := diffusionHypotheses_counterSigma
  have hσ_ne := exists_counterSigma_ne_zero
  have hM : M ∈ admissibleTruncations δ := mem_admissibleTruncations_succ
  refine ⟨Ω, mΩ, ℱ, W, P, 1, 1, C₂, δ, a, counterSigma, 0, M, hW, ha, hσ, hσ_ne, hM, ?_⟩
  intro hasymp
  obtain ⟨c₀, hc₀_pos, hunif_low⟩ := uniform_cost_err_lower_counterSigma hW
  let infVal (m : ℕ) : ℝ :=
    sInf ((fun alg : AdmissibleMethod W P 1 δ ↦
      Real.sqrt (methodCost 1 counterSigma alg m) *
        l2ProcessNorm P 1 (fun t ω ↦ sol ℱ W P 1 a counterSigma 0 t ω - alg.eval m t ω)) ''
      {alg | alg.M = M})
  have hinf_ge (m : ℕ) : c₀ * Real.sqrt (M m : ℝ) ≤ infVal m := by
    refine le_csInf ⟨_, ⟨zeroOutputEquidistantAlg W P m, rfl, rfl⟩⟩ ?_
    rintro _ ⟨alg, halg, rfl⟩
    exact hunif_low m alg halg
  have hX_le : l2ProcessNorm P 1 (sol ℱ W P 1 a counterSigma 0) ≤ Real.sqrt 8 := by
    rw [l2ProcessNorm_def]
    exact Real.sqrt_le_sqrt (l2ProcessNormSq_sol_counterSigma_le_eight hW)
  have hinf_le (m : ℕ) : infVal m ≤ Real.sqrt (M m : ℝ) * Real.sqrt 8 := by
    have hbdd : BddBelow ((fun alg : AdmissibleMethod W P 1 δ ↦
        Real.sqrt (methodCost 1 counterSigma alg m) *
          l2ProcessNorm P 1 (fun t ω ↦ sol ℱ W P 1 a counterSigma 0 t ω - alg.eval m t ω)) ''
        {alg | alg.M = M}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨alg, -, rfl⟩
      exact mul_nonneg (Real.sqrt_nonneg _) (l2ProcessNorm_nonneg _ _ _)
    refine (csInf_le hbdd ⟨zeroOutputEquidistantAlg W P m, rfl, rfl⟩).trans ?_
    have hsteps1 : ((zeroOutputEquidistantAlg W P m).π m).steps = 1 := by
      simp [zeroOutputEquidistantAlg]
    have heval0 :
        (fun t ω ↦ sol ℱ W P 1 a counterSigma 0 t ω -
          (zeroOutputEquidistantAlg W P m).eval m t ω) =
        sol ℱ W P 1 a counterSigma 0 := by
      ext t ω; simp [zeroOutputEquidistantAlg]
    dsimp only
    rw [methodCost_of_exists_ne_zero hσ_ne, hsteps1, Nat.cast_one, mul_one, heval0]
    exact mul_le_mul_of_nonneg_left hX_le (Real.sqrt_nonneg _)
  have hc_eq : constNoneq 1 counterSigma = 8 / Real.sqrt 6 := by
    rw [constNoneq_def, integral_norm_counterSigma_eq_eight]; ring
  have hratio_gt : (9 / 8 : ℝ) * Real.sqrt 8 < constNoneq 1 counterSigma := by
    rw [hc_eq]
    have hpos_l : 0 ≤ (9 / 8 : ℝ) * Real.sqrt 8 := by positivity
    have hsq_lt : ((9 / 8 : ℝ) * Real.sqrt 8) ^ 2 < (8 / Real.sqrt 6) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have hpos_r : 0 ≤ 8 / Real.sqrt 6 := by positivity
    nlinarith
  let u (m : ℕ) : ℝ := (Real.sqrt (M m : ℝ) * constNoneq 1 counterSigma) / infVal m
  have hu_gt (m : ℕ) : (9 / 8 : ℝ) < u m := by
    have hMm_pos : 0 < Real.sqrt (M m : ℝ) := Real.sqrt_pos.mpr (by dsimp [M]; positivity)
    have hinf_pos : 0 < infVal m := (mul_pos hc₀_pos hMm_pos).trans_le (hinf_ge m)
    refine (lt_div_iff₀ hinf_pos).mpr ?_
    calc (9 / 8 : ℝ) * infVal m
        ≤ (9 / 8 : ℝ) * (Real.sqrt (M m : ℝ) * Real.sqrt 8) :=
          mul_le_mul_of_nonneg_left (hinf_le m) (by norm_num)
      _ = Real.sqrt (M m : ℝ) * ((9 / 8 : ℝ) * Real.sqrt 8) := by ring
      _ < Real.sqrt (M m : ℝ) * constNoneq 1 counterSigma :=
          mul_lt_mul_of_pos_left hratio_gt hMm_pos
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((asympLe_iff_eventually_lt.mp hasymp).2 (9 / 8) (by norm_num))
  linarith [hu_gt m, hm m le_rfl]

/-- **Counterexample to unrestricted pointwise-in-$n$ infimum in Theorem 2 (`\label{th:AC_eq}`,
`main.tex:469`)**: under standard Lean axioms, there exist a complete right-continuous filtered
probability space carrying a countably dimensional Wiener process `W`, genuine coefficients
`(a, σ, δ, x₀)` satisfying `(A1)`–`(A4)` and `(S1)`–`(S3)` with `σ ≢ 0`, and an admissible
truncation sequence `M ∈ admissibleTruncations δ` such that the unrestricted pointwise-in-$n$
infimum over all equidistant methods `alg ∈ \chi_{eq}` with `alg.M = M` **fails** to satisfy
`(21)`. -/
theorem not_asympLe_pointwise_inf_eq :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℕ → ℝ≥0 → Ω → ℝ) (P : @Measure Ω mΩ)
      (T C₁ C₂ : ℝ) (δ : ℕ → ℝ) (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ)
      (hT : 0 < T) (M : ℕ → ℕ),
      @IsNormalCylindricalBrownian Ω ℕ mΩ ℱ W P ∧
      DriftHypotheses T C₁ a ∧
      DiffusionHypotheses T C₂ δ σ ∧
      (∃ t ∈ Icc 0 T, σ t ≠ 0) ∧
      M ∈ admissibleTruncations δ ∧
      ¬ AsympLe (fun n ↦ Real.sqrt (M n : ℝ) * constEq T σ)
        (fun n ↦ sInf ((fun alg : @AdmissibleMethod Ω mΩ W P T δ ↦
          Real.sqrt (@methodCost Ω mΩ W P T σ δ alg n) *
            @l2ProcessNorm Ω mΩ P T
              (fun t ω ↦ @sol Ω mΩ ℱ W P T a σ x₀ t ω - alg.eval n t ω)) ''
          {alg | alg.M = M ∧ alg.IsEquidistant hT})) := by
  obtain ⟨Ω, mΩ, _, P, ℱ, W, hW⟩ := exists_isNormalCylindricalBrownian.{0} ℕ
  let _ : MeasurableSpace Ω := mΩ
  have := hW.isProbabilityMeasure
  let a : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let C₂ : ℝ := max 1 (counterEps ^ 2)⁻¹
  let M : ℕ → ℕ := fun n ↦ n + 1
  have ha : DriftHypotheses 1 1 a := driftHypotheses_zero_unit
  have hσ : DiffusionHypotheses 1 C₂ δ counterSigma := diffusionHypotheses_counterSigma
  have hσ_ne := exists_counterSigma_ne_zero
  have hM : M ∈ admissibleTruncations δ := mem_admissibleTruncations_succ
  refine ⟨Ω, mΩ, ℱ, W, P, 1, 1, C₂, δ, a, counterSigma, 0, zero_lt_one, M,
    hW, ha, hσ, hσ_ne, hM, ?_⟩
  intro hasymp
  obtain ⟨c₀, hc₀_pos, hunif_low⟩ := uniform_cost_err_lower_counterSigma hW
  let S_eq : Set (AdmissibleMethod W P 1 δ) :=
    {alg | alg.M = M ∧ alg.IsEquidistant zero_lt_one}
  let infVal (m : ℕ) : ℝ :=
    sInf ((fun alg : AdmissibleMethod W P 1 δ ↦
      Real.sqrt (methodCost 1 counterSigma alg m) *
        l2ProcessNorm P 1 (fun t ω ↦ sol ℱ W P 1 a counterSigma 0 t ω - alg.eval m t ω)) '' S_eq)
  have hmem_eq (m : ℕ) : zeroOutputEquidistantAlg W P m ∈ S_eq :=
    ⟨rfl, isEquidistant_zeroOutputEquidistantAlg W P m⟩
  have hinf_ge (m : ℕ) : c₀ * Real.sqrt (M m : ℝ) ≤ infVal m := by
    refine le_csInf ⟨_, ⟨zeroOutputEquidistantAlg W P m, hmem_eq m, rfl⟩⟩ ?_
    rintro _ ⟨alg, halg, rfl⟩
    exact hunif_low m alg halg.1
  have hX_le : l2ProcessNorm P 1 (sol ℱ W P 1 a counterSigma 0) ≤ Real.sqrt 8 := by
    rw [l2ProcessNorm_def]
    exact Real.sqrt_le_sqrt (l2ProcessNormSq_sol_counterSigma_le_eight hW)
  have hinf_le (m : ℕ) : infVal m ≤ Real.sqrt (M m : ℝ) * Real.sqrt 8 := by
    have hbdd : BddBelow ((fun alg : AdmissibleMethod W P 1 δ ↦
        Real.sqrt (methodCost 1 counterSigma alg m) *
          l2ProcessNorm P 1 (fun t ω ↦ sol ℱ W P 1 a counterSigma 0 t ω - alg.eval m t ω)) ''
        S_eq) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨alg, -, rfl⟩
      exact mul_nonneg (Real.sqrt_nonneg _) (l2ProcessNorm_nonneg _ _ _)
    refine (csInf_le hbdd ⟨zeroOutputEquidistantAlg W P m, hmem_eq m, rfl⟩).trans ?_
    have hsteps1 : ((zeroOutputEquidistantAlg W P m).π m).steps = 1 := by
      simp [zeroOutputEquidistantAlg]
    have heval0 :
        (fun t ω ↦ sol ℱ W P 1 a counterSigma 0 t ω -
          (zeroOutputEquidistantAlg W P m).eval m t ω) =
        sol ℱ W P 1 a counterSigma 0 := by
      ext t ω; simp [zeroOutputEquidistantAlg]
    dsimp only
    rw [methodCost_of_exists_ne_zero hσ_ne, hsteps1, Nat.cast_one, mul_one, heval0]
    exact mul_le_mul_of_nonneg_left hX_le (Real.sqrt_nonneg _)
  have hc_eq : constNoneq 1 counterSigma = 8 / Real.sqrt 6 := by
    rw [constNoneq_def, integral_norm_counterSigma_eq_eight]; ring
  have hratio_gt : (9 / 8 : ℝ) * Real.sqrt 8 < constEq 1 counterSigma := by
    refine lt_of_lt_of_le ?_ (constNoneq_le_constEq hσ)
    rw [hc_eq]
    have hpos_l : 0 ≤ (9 / 8 : ℝ) * Real.sqrt 8 := by positivity
    have hsq_lt : ((9 / 8 : ℝ) * Real.sqrt 8) ^ 2 < (8 / Real.sqrt 6) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have hpos_r : 0 ≤ 8 / Real.sqrt 6 := by positivity
    nlinarith
  let u (m : ℕ) : ℝ := (Real.sqrt (M m : ℝ) * constEq 1 counterSigma) / infVal m
  have hu_gt (m : ℕ) : (9 / 8 : ℝ) < u m := by
    have hMm_pos : 0 < Real.sqrt (M m : ℝ) := Real.sqrt_pos.mpr (by dsimp [M]; positivity)
    have hinf_pos : 0 < infVal m := (mul_pos hc₀_pos hMm_pos).trans_le (hinf_ge m)
    refine (lt_div_iff₀ hinf_pos).mpr ?_
    calc (9 / 8 : ℝ) * infVal m
        ≤ (9 / 8 : ℝ) * (Real.sqrt (M m : ℝ) * Real.sqrt 8) :=
          mul_le_mul_of_nonneg_left (hinf_le m) (by norm_num)
      _ = Real.sqrt (M m : ℝ) * ((9 / 8 : ℝ) * Real.sqrt 8) := by ring
      _ < Real.sqrt (M m : ℝ) * constEq 1 counterSigma :=
          mul_lt_mul_of_pos_left hratio_gt hMm_pos
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((asympLe_iff_eventually_lt.mp hasymp).2 (9 / 8) (by norm_num))
  linarith [hu_gt m, hm m le_rfl]

end PointwiseInfimumCounterexample

end Papers.arxiv_2303_13171
