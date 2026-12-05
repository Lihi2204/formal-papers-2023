module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Liflyand, A. Mirotin, "Algebras of
   Hausdorff Operators on the Real Line", arXiv:2306.14000, https://arxiv.org/abs/2306.14000,
   DOI: https://doi.org/10.1007/s10958-023-06275-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14000.BanachAlgebra

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formal Counterexamples for Source Statement Discrepancies

This module proves machine-checked counterexamples in Lean 4 for the first two statement
discrepancies documented in `Papers/arxiv-2306.14000/README.md` (`## Formalization Notes`) (the
third discrepancy—the off-diagonal resolvent sign in Section 3—is already established in
`Papers.«arxiv-2306.14000».MatrixMultiplication` and `Papers.«arxiv-2306.14000».FunctionalCalculus`
via `cauchyIntegral_circulant_offDiag_neg` and
`hausdorffSymbol_witnessInvCubeScaledOp_holoCalc_offDiag_ne_zero`):

1. **Section 1 regularity / strict-monotonicity counterexample (`flatScale`)**:
   The odd, measurable, almost-everywhere nonzero (`flatScale 0 = 0`), continuous-on-`(0, ∞)`
   scaling function
   $a_0(u) = \mathrm{sgn}(u) \min(1, |u|^{-1})$ is monotonically decreasing (antitone) to
   $0$ on $(0, \infty)$, yet omitting strict decrease and blow-up at $0^+$ allows the identity
   operator $I \in \mathcal{A}_{a_0}$ (realized by $K = \mathbf{1}_{(0, 1]}$), falsifying
   Theorem 2.2 ("without unit").
2. **Section 2 Mellin oscillatory phase counterexample (`twoDivTestKernel` at $a(u) = 2/u$)**:
   For the smooth admissible scaling function $a(u) = 2/u$, the paper's literal symbol map
   `paperSmb` (`\eqref{phi+}`--`\eqref{phi-}`, with $|u|^{is}$ instead of $|a(u)|^{-is}$)
   disagrees with the true unitary symbol `trueSymbolBCF` and fails multiplicativity on
   $\mathcal{A}_a$.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14000

open Complex Filter MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal Matrix Matrix.Norms.L2Operator

/-! ### Counterexample 1: Weakly Decreasing Scale with Flat Interval Allows the Identity -/

section FlatScaleCounterexample

/-- Odd, measurable, almost-everywhere nonzero scaling function (`flatScale 0 = 0`) that is
constant (`= 1`) on `(0, 1]`
and equals `u⁻¹` on `(1, ∞)`. It is monotonically decreasing (antitone) to `0` on `(0, ∞)`,
showing why `IsAdmissibleScale` must require strict antitonicity and blow-up at `0⁺`. -/
def flatScale (u : ℝ) : ℝ :=
  if 0 < u then min 1 u⁻¹ else if u < 0 then -min 1 (-u)⁻¹ else 0

/-- Borel measurability of `flatScale`. -/
theorem measurable_flatScale : Measurable flatScale :=
  (measurable_const.min measurable_inv).ite measurableSet_Ioi
    ((measurable_const.min (measurable_inv.comp measurable_neg)).neg.ite
      measurableSet_Iio measurable_const)

/-- `flatScale` is odd on `ℝ`. -/
theorem flatScale_odd (u : ℝ) : flatScale (-u) = -flatScale u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hmu : 0 < -u := neg_pos.mpr hu
    have hnot' : ¬ (0 < u) := not_lt.mpr hu.le
    simp [flatScale, hu, hmu, hnot']
  · simp [flatScale]
  · have hmu : -u < 0 := neg_lt_zero.mpr hu
    have hnot : ¬ (0 < -u) := not_lt.mpr hmu.le
    simp [flatScale, hu, hmu, hnot]

/-- `flatScale` is strictly positive on `(0, ∞)`. -/
theorem flatScale_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < flatScale u := by
  simp only [flatScale, hu, ↓reduceIte, lt_min_iff, zero_lt_one, inv_pos, and_self]

/-- `flatScale` is nonzero away from `0` (hence almost everywhere on `ℝ`). -/
theorem ae_flatScale_ne_zero : ∀ᵐ u : ℝ ∂volume, flatScale u ≠ 0 := by
  have hne0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  filter_upwards [hne0] with u hu
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hpos : 0 < flatScale (-u) := flatScale_pos_of_pos (neg_pos.mpr hlt)
    rw [flatScale_odd] at hpos
    linarith
  · exact (flatScale_pos_of_pos hgt).ne'

/-- `flatScale` is continuous on `(0, ∞)`. -/
theorem continuousOn_flatScale : ContinuousOn flatScale (Set.Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ min (1 : ℝ) u⁻¹) (Set.Ioi (0 : ℝ)) :=
    ContinuousOn.inf continuousOn_const
      (continuousOn_inv₀.mono fun _ hu ↦ (Set.mem_Ioi.mp hu).ne')
  exact hcont.congr fun u hu ↦ by simp [flatScale, Set.mem_Ioi.mp hu]

/-- `flatScale` is antitone (monotonically decreasing) on `(0, ∞)`. -/
theorem flatScale_antitoneOn : AntitoneOn flatScale (Set.Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  simp only [flatScale, Set.mem_Ioi.mp hu, Set.mem_Ioi.mp hv, ↓reduceIte]
  exact min_le_min_left 1 (inv_anti₀ (Set.mem_Ioi.mp hu) huv)

/-- `flatScale u → 0` as `u → +∞`. -/
theorem tendsto_flatScale_atTop : Tendsto flatScale atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hinv_le : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  simp [flatScale, hu_pos, min_eq_right hinv_le]

/-- `flatScale u = 1` for all `u ∈ (0, 1]`. -/
theorem flatScale_eq_one_of_mem_Ioc {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    flatScale u = 1 := by
  have h1 : 1 ≤ u⁻¹ := (one_le_inv₀ hu.1).2 hu.2
  simp [flatScale, hu.1, min_eq_left h1]

/-- Unit-mass box kernel `K₀ = 1_{(0, 1]}`. -/
def unitBoxKernel (u : ℝ) : ℂ :=
  Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) u

/-- Borel measurability of `unitBoxKernel`. -/
theorem measurable_unitBoxKernel : Measurable unitBoxKernel :=
  measurable_const.indicator measurableSet_Ioc

/-- `unitBoxKernel` satisfies the weighted $L^1$ condition for `flatScale`. -/
theorem hasHausdorffWeight_unitBoxKernel : HasHausdorffWeight unitBoxKernel flatScale := by
  rw [hasHausdorffWeight_def]
  have hint : Integrable unitBoxKernel volume :=
    (integrableOn_const (C := (1 : ℂ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine hint.congr (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
  · simp [unitBoxKernel, hu, flatScale_eq_one_of_mem_Ioc hu]
  · simp [unitBoxKernel, hu]

/-- For the weakly decreasing scale `flatScale`, `hausdorffOp unitBoxKernel flatScale` equals the
identity operator `1` on $L^2(\mathbb{R})$. -/
theorem hausdorffOp_unitBoxKernel_flatScale_eq_one :
    hausdorffOp unitBoxKernel flatScale measurable_unitBoxKernel measurable_flatScale
      ae_flatScale_ne_zero hasHausdorffWeight_unitBoxKernel = 1 := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [hausdorffOp_apply_ae unitBoxKernel flatScale measurable_unitBoxKernel
    measurable_flatScale ae_flatScale_ne_zero hasHausdorffWeight_unitBoxKernel f] with x hx
  rw [hx, one_apply_eq_self]
  have hfun : (fun u : ℝ ↦ unitBoxKernel u * (f : ℝ → ℂ) (x * flatScale u)) =
      Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (f : ℝ → ℂ) x) := by
    ext u
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
    · simp [unitBoxKernel, hu, flatScale_eq_one_of_mem_Ioc hu]
    · simp [unitBoxKernel, hu]
  rw [hfun, integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def,
    Real.volume_Ioc]
  simp

/-- **Counterexample to non-unitality without strict monotonicity / blow-up at `0⁺`**:
the identity operator on $L^2(\mathbb{R})$ belongs to `hausdorffAlgebraSet flatScale ...`,
contradicting Theorem 2.2 ("without unit") if `IsAdmissibleScale` is weakened to mere weak
decrease to `0` on `(0, ∞)`. -/
theorem one_mem_hausdorffAlgebraSet_flatScale :
    (1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∈
      hausdorffAlgebraSet flatScale measurable_flatScale ae_flatScale_ne_zero :=
  (mem_hausdorffAlgebraSet_iff _ _ _ _).mpr
    ⟨unitBoxKernel, measurable_unitBoxKernel, hasHausdorffWeight_unitBoxKernel,
      hausdorffOp_unitBoxKernel_flatScale_eq_one.symm⟩

end FlatScaleCounterexample

/-! ### Counterexample 2: Literal Symbol `paperSmb` Fails Multiplicativity at $a(u) = 2/u$ -/

section PaperSymbolCounterexample

/-- Oscillatory kernel $K_1(u) = \mathbf{1}_{[1, 2]}(u) \sqrt{2 / u}\,u^{-i}$ used to test the
paper's literal symbol `paperSmb` on the $C^\infty$ admissible scale $a(u) = 2 / u$ at $s = 1$. -/
def twoDivTestKernel (u : ℝ) : ℂ :=
  Set.indicator (Set.Icc (1 : ℝ) 2)
    (fun v : ℝ ↦ ((Real.sqrt (2 / v) : ℝ) : ℂ) * ((v : ℝ) : ℂ) ^ (-Complex.I)) u

/-- Borel measurability of `twoDivTestKernel`. -/
theorem measurable_twoDivTestKernel : Measurable twoDivTestKernel := by
  have h1 : Measurable (fun v : ℝ ↦ ((Real.sqrt (2 / v) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (measurable_const.div measurable_id'))
  have h2 : Measurable (fun v : ℝ ↦ ((v : ℝ) : ℂ) ^ (-Complex.I)) :=
    Complex.continuous_ofReal.measurable.pow_const (-Complex.I)
  exact (h1.mul h2).indicator measurableSet_Icc

/-- `twoDivTestKernel` satisfies `HasHausdorffWeight` for the admissible scale `u ↦ 2 / u`. -/
theorem hasHausdorffWeight_twoDivTestKernel :
    HasHausdorffWeight twoDivTestKernel (fun u : ℝ ↦ 2 / u) := by
  rw [hasHausdorffWeight_def]
  have hdom : Integrable (Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (1 : ℝ) 2)
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hint : Integrable
      (Set.indicator (Set.Icc (1 : ℝ) 2) (fun v : ℝ ↦ ((v : ℝ) : ℂ) ^ (-Complex.I))) volume := by
    refine hdom.mono'
      ((Complex.continuous_ofReal.measurable.pow_const (-Complex.I)).indicator
        measurableSet_Icc).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Set.Icc (1 : ℝ) 2
    · have hu_pos : 0 < u := by linarith [hu.1]
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      simp
    · simp [hu]
  refine hint.congr (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Set.Icc (1 : ℝ) 2
  · have hu_pos : 0 < u := by linarith [hu.1]
    have hdiv_pos : 0 < 2 / u := div_pos (by norm_num) hu_pos
    have hsq_ne : ((Real.sqrt (2 / u) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdiv_pos).ne'
    dsimp only [twoDivTestKernel]
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, abs_of_pos hdiv_pos,
      mul_div_cancel_left₀ _ hsq_ne]
  · simp [twoDivTestKernel, hu]

private lemma two_cpow_neg_I_ne_one : (2 : ℂ) ^ (-Complex.I) ≠ 1 := by
  intro h1
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have him := congrArg Complex.im hn
  have hlog_eq : Complex.log 2 = (Real.log 2 : ℂ) :=
    (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [hlog_eq] at him
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_neg, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases le_or_gt 0 n with hn0 | hn1
  · have hn0' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    have : 0 ≤ (n : ℝ) * (2 * Real.pi) := mul_nonneg hn0' (by linarith)
    linarith
  · have hn1' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn1
    have : (n : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hn1' (by linarith)
    linarith

private lemma paperPhiPos_twoDivTestKernel_one :
    paperPhiPos twoDivTestKernel (fun u : ℝ ↦ 2 / u) hasHausdorffWeight_twoDivTestKernel 1 = 1 := by
  rw [paperPhiPos_apply]
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ Set.mem_Ioi.mpr (by linarith [hu.1])
  have hind : Set.EqOn
      (fun u : ℝ ↦ (twoDivTestKernel u / ((Real.sqrt |2 / u| : ℝ) : ℂ)) *
        ((|u| : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) * Complex.I))
      (Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ : ℝ ↦ (1 : ℂ)))
      (Set.Ioi 0) := by
    intro u _
    by_cases hu : u ∈ Set.Icc (1 : ℝ) 2
    · have hu_pos : 0 < u := by linarith [hu.1]
      have hdiv_pos : 0 < 2 / u := div_pos (by norm_num) hu_pos
      have hsq_ne : ((Real.sqrt (2 / u) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdiv_pos).ne'
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      dsimp only [twoDivTestKernel]
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, abs_of_pos hdiv_pos,
        abs_of_pos hu_pos, mul_div_cancel_left₀ _ hsq_ne, Complex.ofReal_one, one_mul,
        ← Complex.cpow_add _ _ hu_ne, neg_add_cancel, Complex.cpow_zero]
    · simp [twoDivTestKernel, hu]
  rw [setIntegral_congr_fun measurableSet_Ioi hind,
    setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
    setIntegral_const, measureReal_def, Real.volume_Icc]
  simp
  norm_num

private lemma paperPhiNeg_twoDivTestKernel_one :
    paperPhiNeg twoDivTestKernel (fun u : ℝ ↦ 2 / u) hasHausdorffWeight_twoDivTestKernel 1 = 0 := by
  rw [paperPhiNeg_apply]
  have hind : Set.EqOn
      (fun u : ℝ ↦ (twoDivTestKernel u / ((Real.sqrt |2 / u| : ℝ) : ℂ)) *
        ((|u| : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) * Complex.I))
      0 (Set.Iio 0) := by
    intro u hu
    have hnot : u ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [Set.mem_Iio.mp hu, h.1]
    simp [twoDivTestKernel, hnot]
  rw [setIntegral_congr_fun measurableSet_Iio hind]
  simp

private lemma two_div_cpow_neg_I {u : ℝ} (hu_pos : 0 < u) :
    ((2 / u : ℝ) : ℂ) ^ (-Complex.I) = (2 : ℂ) ^ (-Complex.I) * (u : ℂ) ^ Complex.I := by
  rw [div_eq_mul_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by norm_num) (inv_nonneg.mpr hu_pos.le),
    Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hu_pos.le]; exact Real.pi_ne_zero.symm),
    Complex.cpow_neg (u : ℂ), inv_inv, Complex.ofReal_ofNat]

private lemma truePhiPos_twoDivTestKernel_one :
    truePhiPos twoDivTestKernel (fun u : ℝ ↦ 2 / u) measurable_twoDivTestKernel
      isAdmissibleScale_two_div.measurable isAdmissibleScale_two_div.ae_ne_zero
      hasHausdorffWeight_twoDivTestKernel 1 = (2 : ℂ) ^ (-Complex.I) := by
  rw [truePhiPos_apply]
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ Set.mem_Ioi.mpr (by linarith [hu.1])
  have hind : Set.EqOn
      (fun u : ℝ ↦ (twoDivTestKernel u / ((Real.sqrt |2 / u| : ℝ) : ℂ)) *
        ((|2 / u| : ℝ) : ℂ) ^ (-((1 : ℝ) : ℂ) * Complex.I))
      (Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ : ℝ ↦ (2 : ℂ) ^ (-Complex.I)))
      (Set.Ioi 0) := by
    intro u _
    by_cases hu : u ∈ Set.Icc (1 : ℝ) 2
    · have hu_pos : 0 < u := by linarith [hu.1]
      have hdiv_pos : 0 < 2 / u := div_pos (by norm_num) hu_pos
      have hsq_ne : ((Real.sqrt (2 / u) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdiv_pos).ne'
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      dsimp only [twoDivTestKernel]
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, abs_of_pos hdiv_pos,
        mul_div_cancel_left₀ _ hsq_ne, Complex.ofReal_one, neg_one_mul, two_div_cpow_neg_I hu_pos]
      calc ((u : ℂ) ^ (-Complex.I)) * ((2 : ℂ) ^ (-Complex.I) * (u : ℂ) ^ Complex.I)
          = (2 : ℂ) ^ (-Complex.I) * ((u : ℂ) ^ (-Complex.I) * (u : ℂ) ^ Complex.I) := by ring
        _ = (2 : ℂ) ^ (-Complex.I) * ((u : ℂ) ^ (-Complex.I + Complex.I)) := by
            rw [← Complex.cpow_add _ _ hu_ne]
        _ = (2 : ℂ) ^ (-Complex.I) := by simp
    · simp [twoDivTestKernel, hu]
  rw [setIntegral_congr_fun measurableSet_Ioi hind,
    setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
    setIntegral_const, measureReal_def, Real.volume_Icc]
  simp
  norm_num

private lemma truePhiNeg_twoDivTestKernel_one :
    truePhiNeg twoDivTestKernel (fun u : ℝ ↦ 2 / u) measurable_twoDivTestKernel
      isAdmissibleScale_two_div.measurable isAdmissibleScale_two_div.ae_ne_zero
      hasHausdorffWeight_twoDivTestKernel 1 = 0 := by
  rw [truePhiNeg_apply]
  have hind : Set.EqOn
      (fun u : ℝ ↦ (twoDivTestKernel u / ((Real.sqrt |2 / u| : ℝ) : ℂ)) *
        ((|2 / u| : ℝ) : ℂ) ^ (-((1 : ℝ) : ℂ) * Complex.I))
      0 (Set.Iio 0) := by
    intro u hu
    have hnot : u ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [Set.mem_Iio.mp hu, h.1]
    simp [twoDivTestKernel, hnot]
  rw [setIntegral_congr_fun measurableSet_Iio hind]
  simp

private lemma paperPhiPos_two_div_eq_cpow_mul_truePhiPos
    (Q : ℝ → ℂ) (hQ : Measurable Q) (hQ_int : HasHausdorffWeight Q (fun u : ℝ ↦ 2 / u)) :
    paperPhiPos Q (fun u : ℝ ↦ 2 / u) hQ_int 1 =
      (2 : ℂ) ^ Complex.I *
        truePhiPos Q (fun u : ℝ ↦ 2 / u) hQ isAdmissibleScale_two_div.measurable
          isAdmissibleScale_two_div.ae_ne_zero hQ_int 1 := by
  rw [paperPhiPos_apply, truePhiPos_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  have hdiv_pos : 0 < 2 / u := div_pos (by norm_num) hu_pos
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hcpow : ((|2 / u| : ℝ) : ℂ) ^ (-((1 : ℝ) : ℂ) * Complex.I) =
      (2 : ℂ) ^ (-Complex.I) * (u : ℂ) ^ Complex.I := by
    rw [abs_of_pos hdiv_pos, Complex.ofReal_one, neg_one_mul, two_div_cpow_neg_I hu_pos]
  rw [hcpow, abs_of_pos hu_pos, Complex.ofReal_one, one_mul]
  calc (Q u / ((Real.sqrt |2 / u| : ℝ) : ℂ)) * (u : ℂ) ^ Complex.I
      = (Q u / ((Real.sqrt |2 / u| : ℝ) : ℂ)) *
          (((2 : ℂ) ^ Complex.I * (2 : ℂ) ^ (-Complex.I)) * (u : ℂ) ^ Complex.I) := by
        rw [← Complex.cpow_add _ _ h2_ne, add_neg_cancel, Complex.cpow_zero, one_mul]
    _ = (2 : ℂ) ^ Complex.I * ((Q u / ((Real.sqrt |2 / u| : ℝ) : ℂ)) *
          ((2 : ℂ) ^ (-Complex.I) * (u : ℂ) ^ Complex.I)) := by ring

/-- **Counterexample to Equation `(2.6)` (`\eqref{phi+}`) on non-reciprocal scales**:
for the $C^\infty$ admissible scale $a(u) = 2 / u$, the paper's literal symbol `paperSmb`
disagrees with the true unitary symbol `trueSymbolBCF`. -/
theorem paperSmb_two_div_ne_trueSymbolBCF :
    paperSmb twoDivTestKernel (fun u : ℝ ↦ 2 / u) hasHausdorffWeight_twoDivTestKernel ≠
      trueSymbolBCF twoDivTestKernel (fun u : ℝ ↦ 2 / u) measurable_twoDivTestKernel
        isAdmissibleScale_two_div.measurable isAdmissibleScale_two_div.ae_ne_zero
        hasHausdorffWeight_twoDivTestKernel := by
  intro heq
  have h00 := congrArg (fun Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ ↦ Φ 1 0 0) heq
  rw [paperSmb_apply, trueSymbolBCF_apply, circulantMat_apply, circulantMat_apply] at h00
  simp only [↓reduceIte, paperPhiPos_twoDivTestKernel_one, truePhiPos_twoDivTestKernel_one] at h00
  exact two_cpow_neg_I_ne_one h00.symm

/-- **Counterexample to multiplicativity of `paperSmb` (`\eqref{map}` + `\eqref{phi+}`) on
$a(u) = 2 / u$**: for $T = \mathcal{H}_{K_1, a} \in \mathcal{A}_a$, the square $T^2$ lies in
$\mathcal{A}_a$, and its representing kernel $Q$ satisfies `paperSmb Q a ≠ paperSmb K₁ a ^ 2`. -/
theorem paperSmb_not_multiplicative_two_div :
    ∃ (Q : ℝ → ℂ) (hQ : Measurable Q) (hQ_int : HasHausdorffWeight Q (fun u : ℝ ↦ 2 / u)),
      hausdorffOp Q (fun u : ℝ ↦ 2 / u) hQ isAdmissibleScale_two_div.measurable
          isAdmissibleScale_two_div.ae_ne_zero hQ_int =
        hausdorffOp twoDivTestKernel (fun u : ℝ ↦ 2 / u) measurable_twoDivTestKernel
            isAdmissibleScale_two_div.measurable isAdmissibleScale_two_div.ae_ne_zero
            hasHausdorffWeight_twoDivTestKernel *
          hausdorffOp twoDivTestKernel (fun u : ℝ ↦ 2 / u) measurable_twoDivTestKernel
            isAdmissibleScale_two_div.measurable isAdmissibleScale_two_div.ae_ne_zero
            hasHausdorffWeight_twoDivTestKernel ∧
      paperSmb Q (fun u : ℝ ↦ 2 / u) hQ_int ≠
        paperSmb twoDivTestKernel (fun u : ℝ ↦ 2 / u) hasHausdorffWeight_twoDivTestKernel *
          paperSmb twoDivTestKernel (fun u : ℝ ↦ 2 / u) hasHausdorffWeight_twoDivTestKernel := by
  have hT_mem :
      hausdorffOp twoDivTestKernel (fun u : ℝ ↦ 2 / u) measurable_twoDivTestKernel
        isAdmissibleScale_two_div.measurable isAdmissibleScale_two_div.ae_ne_zero
        hasHausdorffWeight_twoDivTestKernel ∈
      hausdorffAlgebraSet (fun u : ℝ ↦ 2 / u) isAdmissibleScale_two_div.measurable
        isAdmissibleScale_two_div.ae_ne_zero :=
    hausdorffOp_mem_hausdorffAlgebraSet _ _ _ _ _ _
  obtain ⟨Q, hQ, hQ_int, hQ_eq⟩ :=
    (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
      (mul_mem_hausdorffAlgebraSet isAdmissibleScale_two_div hT_mem hT_mem)
  refine ⟨Q, hQ, hQ_int, hQ_eq.symm, ?_⟩
  intro hmul
  have h00 := congrArg (fun Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ ↦ Φ 1 0 0) hmul
  rw [mul_apply, paperSmb_apply, paperSmb_apply, circulantMat_mul, circulantMat_apply,
    circulantMat_apply] at h00
  simp only [↓reduceIte, paperPhiPos_twoDivTestKernel_one, paperPhiNeg_twoDivTestKernel_one,
    mul_one, mul_zero, add_zero] at h00
  have htrueQ : truePhiPos Q (fun u : ℝ ↦ 2 / u) hQ isAdmissibleScale_two_div.measurable
      isAdmissibleScale_two_div.ae_ne_zero hQ_int 1 =
      (2 : ℂ) ^ (-Complex.I) * (2 : ℂ) ^ (-Complex.I) := by
    have hconj := congrArg mellinSplitEquiv.conjStarAlgEquiv hQ_eq.symm
    rw [map_mul, conj_mellinSplitEquiv_hausdorffOp _ _ _ _ isAdmissibleScale_two_div.ae_odd
        isAdmissibleScale_two_div.ae_pos_Ioi,
      conj_mellinSplitEquiv_hausdorffOp _ _ _ _ isAdmissibleScale_two_div.ae_odd
        isAdmissibleScale_two_div.ae_pos_Ioi,
      ← map_mul] at hconj
    have hnorm : ‖trueSymbolBCF Q (fun u : ℝ ↦ 2 / u) hQ isAdmissibleScale_two_div.measurable
          isAdmissibleScale_two_div.ae_ne_zero hQ_int -
        trueSymbolBCF twoDivTestKernel (fun u : ℝ ↦ 2 / u) measurable_twoDivTestKernel
          isAdmissibleScale_two_div.measurable isAdmissibleScale_two_div.ae_ne_zero
          hasHausdorffWeight_twoDivTestKernel *
        trueSymbolBCF twoDivTestKernel (fun u : ℝ ↦ 2 / u) measurable_twoDivTestKernel
          isAdmissibleScale_two_div.measurable isAdmissibleScale_two_div.ae_ne_zero
          hasHausdorffWeight_twoDivTestKernel‖ = 0 := by
      rw [← norm_matrixMulOpBCF, map_sub, hconj, sub_self, norm_zero]
    have hsym := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    have hs00 := congrArg (fun Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ ↦ Φ 1 0 0) hsym
    rw [mul_apply, trueSymbolBCF_apply, trueSymbolBCF_apply, circulantMat_mul, circulantMat_apply,
      circulantMat_apply] at hs00
    simp only [↓reduceIte, truePhiPos_twoDivTestKernel_one, truePhiNeg_twoDivTestKernel_one,
      mul_zero, add_zero] at hs00
    exact hs00
  rw [paperPhiPos_two_div_eq_cpow_mul_truePhiPos Q hQ hQ_int, htrueQ] at h00
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hprod : (2 : ℂ) ^ Complex.I * ((2 : ℂ) ^ (-Complex.I) * (2 : ℂ) ^ (-Complex.I)) =
      (2 : ℂ) ^ (-Complex.I) := by
    calc (2 : ℂ) ^ Complex.I * ((2 : ℂ) ^ (-Complex.I) * (2 : ℂ) ^ (-Complex.I))
        = ((2 : ℂ) ^ Complex.I * (2 : ℂ) ^ (-Complex.I)) * (2 : ℂ) ^ (-Complex.I) := by ring
      _ = (2 : ℂ) ^ (-Complex.I) := by
          rw [← Complex.cpow_add _ _ h2_ne, add_neg_cancel, Complex.cpow_zero, one_mul]
  rw [hprod] at h00
  exact two_cpow_neg_I_ne_one h00

end PaperSymbolCounterexample

end Papers.arxiv_2306_14000

end
