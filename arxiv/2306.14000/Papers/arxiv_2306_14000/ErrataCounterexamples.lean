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

public import Papers.arxiv_2306_14000.SemigroupAlgebra

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formal Counterexamples for Source Statement Discrepancies

This module proves machine-checked counterexamples in Lean 4 for the statement discrepancies
documented in `Papers/arxiv-2306.14000/README.md` (`## Formalization Notes`) (the Section 3
off-diagonal resolvent sign discrepancy is established in `MatrixMultiplication.lean` and
`FunctionalCalculus.lean` via `cauchyIntegral_circulant_offDiag_neg` and
`hausdorffSymbol_witnessInvCubeScaledOp_holoCalc_offDiag_ne_zero`):

1. **Section 1 regularity / strict-monotonicity counterexample (`flatScale`)**:
   The odd, measurable, almost-everywhere nonzero (`flatScale 0 = 0`), continuous-on-`(0, ∞)`
   scaling function $a_0(u) = \mathrm{sgn}(u) \min(1, |u|^{-1})$ is monotonically decreasing
   (antitone) to $0$ on $(0, \infty)$, yet omitting strict decrease and blow-up at $0^+$ allows
   the identity operator $I \in \mathcal{A}_{a_0}$ (realized by $K = \mathbf{1}_{(0, 1]}$),
   falsifying Theorem 2.2 ("without unit").
2. **Section 2 Mellin oscillatory phase counterexample (`twoDivTestKernel` at $a(u) = 2/u$)**:
   For the smooth admissible scaling function $a(u) = 2/u$, the paper's literal symbol map
   `paperSmb` (Eqs. (6)–(7), with $|u|^{is}$ instead of $|a(u)|^{-is}$)
   disagrees with the true unitary symbol `trueSymbolBCF` and fails multiplicativity on
   $\mathcal{A}_a$.
3. **Bounded-at-`0⁺` threshold `a(0⁺) > 1` breaks Theorem 2.2 (`twoExpNegScale`)**:
   For the smooth strictly decreasing odd scaling function `twoExpNegScale` ($a(u) = 2 e^{-u}$ on
   $(0, \infty)$, so $a(0^+) = 2 > 1$), $\mathcal{A}_a$ is not closed under multiplication.
4. **Bounded-at-`0⁺` semigroup case `a(0⁺) = 1` satisfies Theorem 2.2 yet breaks $\star$-closure
   and Theorem 3.4 (`expNegScale`)**:
   For `expNegScale` ($a(u) = e^{-u}$ on $(0, \infty)$, satisfying `IsSemigroupScale` and hence
   Theorem 2.2 and Corollary 2.3 via `hausdorffSemigroupSubalgebra`), $\mathcal{A}_a$ is neither
   closed under operator adjoint (`star`) nor closed under $0$-preserving holomorphic functional
   calculus (`ContinuousLinearMap.holoCalc`), proving that `a(0⁺) = +∞` (`tendsto_zero_right`) is
   strictly necessary for Theorem 3.4.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14000

open Complex Filter MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction Convolution ENNReal Matrix Matrix.Norms.L2Operator

private lemma matrixMulOpBCF_injective :
    Function.Injective (matrixMulOpBCF :
      (ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ) →
        (Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) →L[ℂ]
          Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ))) := by
  intro Φ Ψ h
  have h0 : matrixMulOpBCF (Φ - Ψ) = 0 := by rw [map_sub, h, sub_self]
  have hnorm : ‖Φ - Ψ‖ = 0 := by rw [← norm_matrixMulOpBCF, h0, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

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

/-- **Counterexample to Eq. (6) on non-reciprocal scales**:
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

/-- **Counterexample to multiplicativity of `paperSmb` (Eq. (4) + Eq. (6)) on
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

/-! ### Counterexample 3: Bounded Scale with `a(0⁺) = 2 > 1` Breaks Theorem 2.2 -/

section TwoExpNegScaleCounterexample

/-- Smooth odd strictly decreasing scaling function `a(u) = 2 e^{-u}` on `(0, ∞)` (with
`a(0⁺) = 2 > 1`), showing that `a(0⁺) ≤ 1` (or `a(0⁺) = +∞`) is sharp for multiplicative
closure in Theorem 2.2. -/
def twoExpNegScale (u : ℝ) : ℝ :=
  if 0 < u then 2 * Real.exp (-u) else if u < 0 then -(2 * Real.exp u) else 0

theorem twoExpNegScale_of_pos {u : ℝ} (hu : 0 < u) :
    twoExpNegScale u = 2 * Real.exp (-u) := by
  simp [twoExpNegScale, hu]

theorem twoExpNegScale_of_neg {u : ℝ} (hu : u < 0) :
    twoExpNegScale u = -(2 * Real.exp u) := by
  simp [twoExpNegScale, hu, not_lt.2 hu.le]

theorem measurable_twoExpNegScale : Measurable twoExpNegScale := by
  have h1 : Measurable (fun u : ℝ ↦ 2 * Real.exp (-u)) :=
    measurable_const.mul (Real.continuous_exp.measurable.comp measurable_neg)
  have h2 : Measurable (fun u : ℝ ↦ -(2 * Real.exp u)) :=
    (measurable_const.mul Real.continuous_exp.measurable).neg
  exact Measurable.ite measurableSet_Ioi h1 (Measurable.ite measurableSet_Iio h2 measurable_zero)

theorem twoExpNegScale_odd (u : ℝ) : twoExpNegScale (-u) = -twoExpNegScale u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · rw [twoExpNegScale_of_pos (neg_pos.2 hlt), twoExpNegScale_of_neg hlt, neg_neg, neg_neg]
  · simp [twoExpNegScale]
  · rw [twoExpNegScale_of_neg (neg_lt_zero.2 hgt), twoExpNegScale_of_pos hgt]

theorem ae_twoExpNegScale_odd : ∀ᵐ u ∂volume, twoExpNegScale (-u) = -twoExpNegScale u :=
  Eventually.of_forall twoExpNegScale_odd

theorem ae_twoExpNegScale_pos_Ioi :
    ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < twoExpNegScale u := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [twoExpNegScale_of_pos hu]
  positivity

theorem ae_twoExpNegScale_ne_zero : ∀ᵐ u ∂volume, twoExpNegScale u ≠ 0 :=
  ae_ne_zero_of_odd_ae_pos ae_twoExpNegScale_odd ae_twoExpNegScale_pos_Ioi

/-- Weighted box kernel $K_2(u) = \mathbf{1}_{(0, \log 2)}(u) \sqrt{2 e^{-u}}$ for
`twoExpNegScale`. -/
def twoExpNegBoxKernel (u : ℝ) : ℂ :=
  Set.indicator (Set.Ioo (0 : ℝ) (Real.log 2))
    (fun v : ℝ ↦ ((Real.sqrt (2 * Real.exp (-v)) : ℝ) : ℂ)) u

theorem measurable_twoExpNegBoxKernel : Measurable twoExpNegBoxKernel :=
  (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp measurable_neg)))).indicator
    measurableSet_Ioo

theorem hasHausdorffWeight_twoExpNegBoxKernel :
    HasHausdorffWeight twoExpNegBoxKernel twoExpNegScale := by
  rw [hasHausdorffWeight_def]
  have heq : (fun u : ℝ ↦ twoExpNegBoxKernel u / ((Real.sqrt |twoExpNegScale u| : ℝ) : ℂ)) =
      Set.indicator (Set.Ioo (0 : ℝ) (Real.log 2)) (fun _ ↦ (1 : ℂ)) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) (Real.log 2)
    · have hu_pos : 0 < u := hu.1
      have hpos : 0 < 2 * Real.exp (-u) := by positivity
      have hsq : ((Real.sqrt (2 * Real.exp (-u)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
      rw [twoExpNegBoxKernel, Set.indicator_of_mem hu, Set.indicator_of_mem hu,
        twoExpNegScale_of_pos hu_pos, abs_of_pos hpos, div_self hsq]
    · simp [twoExpNegBoxKernel, hu]
  rw [heq]
  exact integrableOn_const (hs := measure_Ioo_lt_top.ne) |>.integrable_indicator measurableSet_Ioo

private lemma two_mul_exp_neg_eq_exp_sub (u : ℝ) :
    2 * Real.exp (-u) = Real.exp (Real.log 2 - u) := by
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]

private lemma twoExpNegBoxKernel_truePhiPos (s : ℝ) :
    truePhiPos twoExpNegBoxKernel twoExpNegScale measurable_twoExpNegBoxKernel
        measurable_twoExpNegScale ae_twoExpNegScale_ne_zero
        hasHausdorffWeight_twoExpNegBoxKernel s =
      fourierC₀Angle
        (L1ConvStarAlgebra.ofIntegrable
          (Set.indicator (Set.Ioo (0 : ℝ) (Real.log 2)) (fun _ ↦ (1 : ℂ)))
          (integrableOn_const (hs := measure_Ioo_lt_top.ne) |>.integrable_indicator
            measurableSet_Ioo)) s := by
  rw [truePhiPos_apply, fourierC₀Angle_ofIntegrable_apply]
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.subLeft (Real.log 2)
  have hmp : MeasurePreserving e volume volume :=
    Measure.measurePreserving_sub_left volume (Real.log 2)
  have hL : ∫ u in Set.Ioi (0 : ℝ),
        (twoExpNegBoxKernel u / ((Real.sqrt |twoExpNegScale u| : ℝ) : ℂ)) *
          ((|twoExpNegScale u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) =
      ∫ u : ℝ, Set.indicator (Set.Ioo (0 : ℝ) (Real.log 2)) (fun _ ↦ (1 : ℂ)) u *
        Complex.exp (-(s * (Real.log 2 - u) : ℂ) * Complex.I) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) (Real.log 2)
    · have hu_pos : 0 < u := hu.1
      have hpos : 0 < 2 * Real.exp (-u) := by positivity
      have hsq : ((Real.sqrt (2 * Real.exp (-u)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
      rw [Set.indicator_of_mem (Set.Ioo_subset_Ioi_self hu), twoExpNegBoxKernel,
        Set.indicator_of_mem hu, Set.indicator_of_mem hu, twoExpNegScale_of_pos hu_pos,
        abs_of_pos hpos, div_self hsq, one_mul, one_mul, two_mul_exp_neg_eq_exp_sub u,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      congr 1
      push_cast
      ring
    · rw [Set.indicator_of_notMem hu, zero_mul]
      by_cases hu_pos : u ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hu_pos, twoExpNegBoxKernel, Set.indicator_of_notMem hu]
        simp
      · exact Set.indicator_of_notMem hu_pos _
  rw [hL]
  symm
  rw [← hmp.integral_comp' (fun t : ℝ ↦
    Complex.exp (-(s * t : ℂ) * Complex.I) *
      Set.indicator (Set.Ioo (0 : ℝ) (Real.log 2)) (fun _ ↦ (1 : ℂ)) t)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have heu : e u = Real.log 2 - u := rfl
  have hmem : e u ∈ Set.Ioo (0 : ℝ) (Real.log 2) ↔ u ∈ Set.Ioo (0 : ℝ) (Real.log 2) := by
    rw [heu]
    simp only [Set.mem_Ioo, sub_pos, sub_lt_self_iff]
    exact and_comm
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) (Real.log 2)
  · rw [Set.indicator_of_mem (hmem.2 hu), Set.indicator_of_mem hu, heu, one_mul, mul_one]
    push_cast
    ring
  · rw [Set.indicator_of_notMem (mt hmem.1 hu), Set.indicator_of_notMem hu, mul_zero, zero_mul]

private lemma twoExpNegBoxKernel_truePhiNeg (s : ℝ) :
    truePhiNeg twoExpNegBoxKernel twoExpNegScale measurable_twoExpNegBoxKernel
        measurable_twoExpNegScale ae_twoExpNegScale_ne_zero
        hasHausdorffWeight_twoExpNegBoxKernel s = 0 := by
  rw [truePhiNeg_apply]
  have heq : Set.EqOn
      (fun u : ℝ ↦ (twoExpNegBoxKernel u / ((Real.sqrt |twoExpNegScale u| : ℝ) : ℂ)) *
        ((|twoExpNegScale u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I))
      (fun _ : ℝ ↦ (0 : ℂ)) (Set.Iio (0 : ℝ)) := by
    intro u hu
    have hnot : u ∉ Set.Ioo (0 : ℝ) (Real.log 2) := fun h ↦ absurd (h.1.trans hu) (lt_irrefl 0)
    simp [twoExpNegBoxKernel, hnot]
  rw [setIntegral_congr_fun measurableSet_Iio heq, integral_zero]

/-- **Counterexample to Theorem 2.2 when `1 < a(0⁺) < ∞`**: for the smooth strictly decreasing
odd scale `twoExpNegScale` (`a(u) = 2 e^{-u}` on `(0, ∞)`, `a(0⁺) = 2`), the set
`hausdorffAlgebraSet twoExpNegScale ...` is not closed under operator multiplication. -/
theorem not_mul_mem_hausdorffAlgebraSet_twoExpNegScale :
    let T := hausdorffOp twoExpNegBoxKernel twoExpNegScale measurable_twoExpNegBoxKernel
      measurable_twoExpNegScale ae_twoExpNegScale_ne_zero hasHausdorffWeight_twoExpNegBoxKernel
    T ∈ hausdorffAlgebraSet twoExpNegScale measurable_twoExpNegScale ae_twoExpNegScale_ne_zero ∧
      T * T ∉ hausdorffAlgebraSet twoExpNegScale measurable_twoExpNegScale
        ae_twoExpNegScale_ne_zero := by
  intro T
  refine ⟨hausdorffOp_mem_hausdorffAlgebraSet _ _ _ _ _ _, fun hmul ↦ ?_⟩
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hmul with ⟨Q, hQ, hQ_int, hQ_eq⟩
  have hconj := congrArg mellinSplitEquiv.conjStarAlgEquiv hQ_eq
  rw [map_mul, conj_mellinSplitEquiv_hausdorffOp _ _ _ _ ae_twoExpNegScale_odd
      ae_twoExpNegScale_pos_Ioi,
    conj_mellinSplitEquiv_hausdorffOp _ _ _ _ ae_twoExpNegScale_odd
      ae_twoExpNegScale_pos_Ioi,
    ← map_mul] at hconj
  have hsym := matrixMulOpBCF_injective hconj
  have h00 : ∀ s : ℝ, truePhiPos Q twoExpNegScale hQ measurable_twoExpNegScale
        ae_twoExpNegScale_ne_zero hQ_int s =
      (truePhiPos twoExpNegBoxKernel twoExpNegScale measurable_twoExpNegBoxKernel
        measurable_twoExpNegScale ae_twoExpNegScale_ne_zero
        hasHausdorffWeight_twoExpNegBoxKernel s) ^ 2 := by
    intro s
    have hs := congrArg (fun Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ ↦ Φ s 0 0) hsym
    rw [mul_apply, trueSymbolBCF_apply, trueSymbolBCF_apply,
      circulantMat_mul, circulantMat_apply, circulantMat_apply] at hs
    simp only [↓reduceIte, twoExpNegBoxKernel_truePhiNeg, mul_zero, add_zero] at hs
    rw [← hs, sq]
  let k1Fun : ℝ → ℂ := Set.indicator (Set.Ioo (0 : ℝ) (Real.log 2)) (fun _ ↦ (1 : ℂ))
  have hk1_int : Integrable k1Fun volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) |>.integrable_indicator measurableSet_Ioo)
  let k1 : L1ConvStarAlgebra ℝ := L1ConvStarAlgebra.ofIntegrable k1Fun hk1_int
  let kQFun : ℝ → ℂ := Set.indicator (Set.Iio (Real.log 2))
    (fun t : ℝ ↦ Q (Real.log 2 - t) / ((Real.sqrt (Real.exp t) : ℝ) : ℂ))
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.subLeft (Real.log 2)
  have hmp : MeasurePreserving e volume volume :=
    Measure.measurePreserving_sub_left volume (Real.log 2)
  have hkQ_int : Integrable kQFun volume := by
    have hIoi : IntegrableOn (fun u : ℝ ↦ Q u / ((Real.sqrt |twoExpNegScale u| : ℝ) : ℂ))
        (Set.Ioi 0) volume := ((hasHausdorffWeight_def Q _).1 hQ_int).restrict
    have hIoi_ind : Integrable
        (Set.indicator (Set.Ioi (0 : ℝ))
          (fun u : ℝ ↦ Q u / ((Real.sqrt |twoExpNegScale u| : ℝ) : ℂ))) volume :=
      hIoi.integrable_indicator measurableSet_Ioi
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).2 hIoi_ind
    refine hcomp.congr (ae_of_all _ fun t ↦ ?_)
    have het : e t = Real.log 2 - t := rfl
    rw [Function.comp_apply, het]
    dsimp only [kQFun]
    by_cases ht : t ∈ Set.Iio (Real.log 2)
    · have hu : 0 < Real.log 2 - t := sub_pos.2 ht
      rw [Set.indicator_of_mem (Set.mem_Ioi.2 hu), Set.indicator_of_mem ht,
        twoExpNegScale_of_pos hu, two_mul_exp_neg_eq_exp_sub (Real.log 2 - t),
        sub_sub_cancel, abs_of_pos (Real.exp_pos t)]
    · have hu : Real.log 2 - t ∉ Set.Ioi (0 : ℝ) := fun h ↦ ht (sub_pos.1 h)
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem ht]
  let kQ : L1ConvStarAlgebra ℝ := L1ConvStarAlgebra.ofIntegrable kQFun hkQ_int
  have hft_eq : fourierC₀Angle kQ = fourierC₀Angle (k1 * k1) := by
    ext s
    rw [map_mul, mul_apply, ← twoExpNegBoxKernel_truePhiPos s,
      ← sq, ← h00 s, fourierC₀Angle_ofIntegrable_apply, truePhiPos_apply]
    have h1 : ∫ t : ℝ, Complex.exp (-(s * t : ℂ) * Complex.I) * kQFun t =
        ∫ u : ℝ, Complex.exp (-(s * (Real.log 2 - u) : ℂ) * Complex.I) *
          kQFun (Real.log 2 - u) := by
      rw [← hmp.integral_comp' (fun t : ℝ ↦ Complex.exp (-(s * t : ℂ) * Complex.I) * kQFun t)]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have heu : e u = Real.log 2 - u := rfl
      dsimp only
      simp only [heu, Complex.ofReal_sub]
    rw [h1, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    by_cases hu : 0 < u
    · have ht : Real.log 2 - u ∈ Set.Iio (Real.log 2) := sub_lt_self _ hu
      rw [Set.indicator_of_mem hu]
      dsimp only [kQFun]
      rw [Set.indicator_of_mem ht, sub_sub_cancel, twoExpNegScale_of_pos hu,
        abs_of_pos (by positivity), two_mul_exp_neg_eq_exp_sub u,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      rw [mul_comm]
      congr 2
      push_cast
      ring
    · have ht : Real.log 2 - u ∉ Set.Iio (Real.log 2) :=
        fun h ↦ hu ((sub_lt_self_iff (Real.log 2)).1 h)
      rw [Set.indicator_of_notMem hu]
      simp [kQFun, ht]
  have hk_eq : kQ = k1 * k1 := fourierC₀Angle_injective hft_eq
  have hae_conv : (kQFun : ℝ → ℂ) =ᵐ[volume] (k1Fun ⋆[ContinuousLinearMap.mul ℂ ℂ] k1Fun) := by
    have h1 := L1ConvStarAlgebra.coeFn_ofIntegrable kQFun hkQ_int
    have h2 := L1ConvStarAlgebra.coeFn_mul k1 k1
    have h3 : ((k1.ofConv : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (k1.ofConv : ℝ → ℂ)) =
        (k1Fun ⋆[ContinuousLinearMap.mul ℂ ℂ] k1Fun) :=
      convolution_congr (ContinuousLinearMap.mul ℂ ℂ)
        (L1ConvStarAlgebra.coeFn_ofIntegrable k1Fun hk1_int)
        (L1ConvStarAlgebra.coeFn_ofIntegrable k1Fun hk1_int)
    have hkQ_coe : (kQ.ofConv : ℝ → ℂ) = ((k1 * k1).ofConv : ℝ → ℂ) :=
      congrArg (fun x : L1ConvStarAlgebra ℝ ↦ (x.ofConv : ℝ → ℂ)) hk_eq
    exact h1.symm.trans (EventuallyEq.trans (by rw [hkQ_coe]; exact h2) (EventuallyEq.of_eq h3))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hvol_pos : 0 < volume (Set.Ioo (Real.log 2) (2 * Real.log 2)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have : (ae (volume.restrict (Set.Ioo (Real.log 2) (2 * Real.log 2)))).NeBot :=
    ae_neBot.2 (by simpa using hvol_pos.ne')
  have hae_rest : ∀ᵐ t ∂volume.restrict (Set.Ioo (Real.log 2) (2 * Real.log 2)),
      kQFun t = (k1Fun ⋆[ContinuousLinearMap.mul ℂ ℂ] k1Fun) t := ae_restrict_of_ae hae_conv
  obtain ⟨t, ht_mem, ht_eq⟩ := (hae_rest.and (ae_restrict_mem measurableSet_Ioo)).exists
  have ht_eq' : kQFun t = (k1Fun ⋆[ContinuousLinearMap.mul ℂ ℂ] k1Fun) t :=
    ht_mem
  have ht_Ioo : t ∈ Set.Ioo (Real.log 2) (2 * Real.log 2) := ht_eq
  have hkQ_zero : kQFun t = 0 := by
    apply Set.indicator_of_notMem
    intro hmem
    exact absurd ht_Ioo.1 (not_lt.2 (le_of_lt hmem))
  have hconv_val : (k1Fun ⋆[ContinuousLinearMap.mul ℂ ℂ] k1Fun) t =
      ((2 * Real.log 2 - t : ℝ) : ℂ) := by
    change ∫ τ : ℝ, k1Fun τ * k1Fun (t - τ) = _
    have hrewrite : (fun τ : ℝ ↦ k1Fun τ * k1Fun (t - τ)) =
        Set.indicator (Set.Ioo (t - Real.log 2) (Real.log 2)) (fun _ ↦ (1 : ℂ)) := by
      ext τ
      by_cases hτ : τ ∈ Set.Ioo (t - Real.log 2) (Real.log 2)
      · have hτ1 : τ ∈ Set.Ioo (0 : ℝ) (Real.log 2) :=
          ⟨lt_of_le_of_lt (sub_nonneg.2 ht_Ioo.1.le) hτ.1, hτ.2⟩
        have hτ2 : t - τ ∈ Set.Ioo (0 : ℝ) (Real.log 2) :=
          ⟨sub_pos.2 (lt_of_lt_of_le hτ.2 ht_Ioo.1.le), by linarith [hτ.1]⟩
        simp [k1Fun, hτ, hτ1, hτ2]
      · rw [Set.indicator_of_notMem hτ]
        by_cases hτ1 : τ ∈ Set.Ioo (0 : ℝ) (Real.log 2)
        · have hτ2 : t - τ ∉ Set.Ioo (0 : ℝ) (Real.log 2) := by
            intro hmem
            apply hτ
            exact ⟨by linarith [hmem.2], hτ1.2⟩
          simp [k1Fun, hτ1, hτ2]
        · simp [k1Fun, hτ1]
    rw [hrewrite, integral_indicator measurableSet_Ioo, setIntegral_const, Complex.real_smul,
      mul_one, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [ht_Ioo.2])]
    push_cast
    ring
  rw [hkQ_zero, hconv_val] at ht_eq'
  have hsub_ne : (2 * Real.log 2 - t : ℝ) ≠ 0 := by linarith [ht_Ioo.2]
  exact hsub_ne (Complex.ofReal_eq_zero.1 ht_eq'.symm)

end TwoExpNegScaleCounterexample

/-! ### Counterexample 4: `expNegScale` (`a(0⁺) = 1`) Breaks $\star$-Closure and Theorem 3.4 -/

section ExpNegScaleFailures

private lemma logRange_expNegScale_subset_Iio : logRange expNegScale ⊆ Set.Iio (0 : ℝ) := by
  intro t ht
  rcases exp_mem_image_Ioi_of_mem_logRange isSemigroupScale_expNeg ht with ⟨u, hu, heq⟩
  rw [expNegScale_of_pos hu] at heq
  have htu : -u = t := Real.exp_injective heq
  subst t
  exact neg_lt_zero.2 hu

private lemma ae_zero_Ioi_of_isSupportedOn_expNeg {k : L1ConvStarAlgebra ℝ}
    (hk : IsSupportedOn (logRange expNegScale) k) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), (k.ofConv : ℝ → ℂ) t = 0 := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ (logRange expNegScale)ᶜ := fun t ht hmem ↦
    not_lt.2 ht.le (logRange_expNegScale_subset_Iio hmem)
  exact ae_mono (Measure.restrict_mono hsub le_rfl) ((isSupportedOn_def _ _).1 hk)

private lemma integrable_indicator_exp_neg_Ioi (c : ℂ) :
    Integrable
      (Set.indicator (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ c * (Real.exp (-t) : ℂ))) volume := by
  have hreal : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi
  have hc : IntegrableOn (fun u : ℝ ↦ c * (Real.exp (-u) : ℂ)) (Set.Ioi (0 : ℝ)) volume :=
    hreal.ofReal.const_mul c
  exact hc.integrable_indicator measurableSet_Ioi

private lemma fourierC₀Angle_exp_neg_Ioi (c : ℂ) :
    let gFun : ℝ → ℂ := Set.indicator (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ c * (Real.exp (-t) : ℂ))
    have hg : Integrable gFun volume := integrable_indicator_exp_neg_Ioi c
    ∀ s : ℝ, fourierC₀Angle (L1ConvStarAlgebra.ofIntegrable gFun hg) s =
      c * ((1 : ℂ) + (s : ℂ) * Complex.I)⁻¹ := by
  intro gFun hg s
  rw [fourierC₀Angle_ofIntegrable_apply]
  have heq : (fun t : ℝ ↦ Complex.exp (-(s * t : ℂ) * Complex.I) * gFun t) =
      Set.indicator (Set.Ioi (0 : ℝ))
        (fun t : ℝ ↦ c * Complex.exp (-((1 : ℂ) + (s : ℂ) * Complex.I) * (t : ℂ))) := by
    ext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]
      dsimp only [gFun]
      rw [Set.indicator_of_mem ht, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [gFun, ht]
  rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul]
  congr 1
  have hre : (-((1 : ℂ) + (s : ℂ) * Complex.I)).re < 0 := by simp
  have hint := integral_exp_mul_complex_Ioi hre 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div] at hint
  simpa only [neg_mul] using hint

private lemma not_exists_expNeg_truePhiPos_eq (c : ℂ) (hc : c ≠ 0)
    (Q : ℝ → ℂ) (hQ : Measurable Q) (hQ_int : HasHausdorffWeight Q expNegScale)
    (hphi : ∀ s : ℝ,
      truePhiPos Q expNegScale hQ isSemigroupScale_expNeg.measurable
          isSemigroupScale_expNeg.ae_ne_zero hQ_int s =
        c * ((1 : ℂ) + (s : ℂ) * Complex.I)⁻¹) : False := by
  let kQ := pushforwardKernelPosSemigroup expNegScale isSemigroupScale_expNeg Q hQ hQ_int
  have hkQ_supp : IsSupportedOn (logRange expNegScale) kQ :=
    isSupportedOn_pushforwardKernelPosSemigroup expNegScale isSemigroupScale_expNeg Q hQ hQ_int
  let gFun : ℝ → ℂ := Set.indicator (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ c * (Real.exp (-t) : ℂ))
  have hg_int : Integrable gFun volume := integrable_indicator_exp_neg_Ioi c
  let g : L1ConvStarAlgebra ℝ := L1ConvStarAlgebra.ofIntegrable gFun hg_int
  have hft_eq : fourierC₀Angle kQ = fourierC₀Angle g := by
    ext s
    rw [fourierC₀Angle_pushforwardKernelPosSemigroup,
      ← truePhiPos_apply Q expNegScale hQ isSemigroupScale_expNeg.measurable
        isSemigroupScale_expNeg.ae_ne_zero hQ_int s,
      hphi s]
    exact (fourierC₀Angle_exp_neg_Ioi c s).symm
  have hk_eq : kQ = g := fourierC₀Angle_injective hft_eq
  have hae_kQ := ae_zero_Ioi_of_isSupportedOn_expNeg hkQ_supp
  have hae_g := ae_restrict_of_ae (s := Set.Ioi (0 : ℝ))
    (L1ConvStarAlgebra.coeFn_ofIntegrable gFun hg_int)
  have hae_mem := ae_restrict_mem (μ := volume)
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))
  have hae_zero : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), (0 : ℂ) = gFun t := by
    filter_upwards [hae_kQ, hae_g] with t ht1 ht2
    rw [← ht1, hk_eq, ht2]
  have : (ae (volume.restrict (Set.Ioi (0 : ℝ)))).NeBot :=
    ae_neBot.2 fun h0 ↦ by
      have h := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioi (0 : ℝ))) h0
      simp at h
  obtain ⟨t, ht_eq, ht_pos⟩ := (hae_zero.and hae_mem).exists
  have ht_pos' : 0 < t := ht_pos
  have hval : gFun t = c * (Real.exp (-t) : ℂ) := Set.indicator_of_mem ht_pos' _
  rw [hval] at ht_eq
  have hexp_ne : (Real.exp (-t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos (-t)).ne'
  exact mul_ne_zero hc hexp_ne ht_eq.symm

/-- **Counterexample to $\star$-closure for bounded-at-`0⁺` semigroup scales**: although
`expNegTestOp ∈ hausdorffSemigroupSubalgebra expNegScale isSemigroupScale_expNeg`, its adjoint
`star expNegTestOp` does not belong to `hausdorffAlgebraSet expNegScale ...`. -/
theorem not_star_mem_hausdorffAlgebraSet_expNegScale :
    star expNegTestOp ∉
      hausdorffAlgebraSet expNegScale isSemigroupScale_expNeg.measurable
        isSemigroupScale_expNeg.ae_ne_zero := by
  intro hstar
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hstar with ⟨Q, hQ, hQ_int, hQ_eq⟩
  have hconj := congrArg mellinSplitEquiv.conjStarAlgEquiv hQ_eq
  rw [map_star, expNegTestOp_def, conj_mellinSplitEquiv_hausdorffOp _ _ _ _
      isSemigroupScale_expNeg.ae_odd isSemigroupScale_expNeg.ae_pos_Ioi,
    conj_mellinSplitEquiv_hausdorffOp _ _ _ _ isSemigroupScale_expNeg.ae_odd
      isSemigroupScale_expNeg.ae_pos_Ioi,
    ← map_star] at hconj
  have hsym := matrixMulOpBCF_injective hconj
  refine not_exists_expNeg_truePhiPos_eq 1 one_ne_zero Q hQ hQ_int fun s ↦ ?_
  have hs := congrArg (fun Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ ↦ Φ s 0 0) hsym
  change star ((trueSymbolBCF expNegTestKernel expNegScale measurable_expNegTestKernel
      isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
      hasHausdorffWeight_expNegTestKernel s)) 0 0 =
    (trueSymbolBCF Q expNegScale hQ isSemigroupScale_expNeg.measurable
      isSemigroupScale_expNeg.ae_ne_zero hQ_int s) 0 0 at hs
  rw [trueSymbolBCF_apply, trueSymbolBCF_apply, circulantMat_apply, Matrix.star_apply,
    circulantMat_apply] at hs
  simp only [↓reduceIte, truePhiPos_expNegTestKernel s, star_inv₀, star_sub, star_one, star_mul',
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, mul_neg, sub_neg_eq_add]
    at hs
  simpa using hs.symm

/-- **Counterexample to Theorem 3.4 for bounded-at-`0⁺` semigroup scales (`a(0⁺) = 1`)**:
for `expNegTestOp ∈ hausdorffSemigroupSubalgebra expNegScale isSemigroupScale_expNeg`, the
function `F z = (2 * z) / (1 - 2 * z)` is holomorphic on
`N = {(1 / 2 : ℂ)}ᶜ ⊇ σ(expNegTestOp) ∪ {0}` with `F 0 = 0`, yet
`ContinuousLinearMap.holoCalc N F expNegTestOp ∉ hausdorffAlgebraSet expNegScale`.
This proves that the blow-up assumption `a(0⁺) = +∞` (`tendsto_zero_right`) in `IsAdmissibleScale`
is strictly necessary for Theorem 3.4. -/
theorem not_holoCalc_mem_hausdorffAlgebraSet_expNegScale :
    let N : Set ℂ := {(1 / 2 : ℂ)}ᶜ
    let F : ℂ → ℂ := fun z ↦ (2 * z) / (1 - 2 * z)
    IsOpen N ∧
      spectrum ℂ expNegTestOp ∪ {0} ⊆ N ∧
      DifferentiableOn ℂ F N ∧
      F 0 = 0 ∧
      ContinuousLinearMap.holoCalc N F expNegTestOp ∉
        hausdorffAlgebraSet expNegScale isSemigroupScale_expNeg.measurable
          isSemigroupScale_expNeg.ae_ne_zero := by
  intro N F
  have hN_open : IsOpen N := isClosed_singleton.isOpen_compl
  have hspec_sub : spectrum ℂ expNegTestOp ∪ {0} ⊆ N := by
    have hcirc : ∀ s : ℝ, ‖((1 : ℂ) - (s : ℂ) * Complex.I)⁻¹ - (1 / 2 : ℂ)‖ = 1 / 2 := by
      intro s
      have hne : (1 : ℂ) - (s : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
      have heq : ((1 : ℂ) - (s : ℂ) * Complex.I)⁻¹ - (1 / 2 : ℂ) =
          ((1 : ℂ) + (s : ℂ) * Complex.I) / (2 * ((1 : ℂ) - (s : ℂ) * Complex.I)) := by
        field_simp [hne]
        ring
      rw [heq, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hconj_eq : ‖(1 : ℂ) + (s : ℂ) * Complex.I‖ = ‖(1 : ℂ) - (s : ℂ) * Complex.I‖ := by
        have h : (1 : ℂ) + (s : ℂ) * Complex.I = star ((1 : ℂ) - (s : ℂ) * Complex.I) := by
          simp
        rw [h, norm_star]
      rw [hconj_eq, mul_comm (2 : ℝ), div_mul_eq_div_div,
        div_self (norm_ne_zero_iff.2 hne), one_div]
    have hclosed : IsClosed {w : ℂ | ‖w - (1 / 2 : ℂ)‖ = 1 / 2} :=
      isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
    have hhalf_not_spec : (1 / 2 : ℂ) ∉ spectrum ℂ expNegTestOp := by
      intro hmem
      rw [expNegTestOp_def, spectrum_hausdorffOp _ _ _ _ isSemigroupScale_expNeg.ae_odd
        isSemigroupScale_expNeg.ae_pos_Ioi] at hmem
      have hsub : closure (Set.range (fun s : ℝ ↦
            truePhiPos expNegTestKernel expNegScale measurable_expNegTestKernel
              isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
              hasHausdorffWeight_expNegTestKernel s +
            truePhiNeg expNegTestKernel expNegScale measurable_expNegTestKernel
              isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
              hasHausdorffWeight_expNegTestKernel s) ∪
          Set.range (fun s : ℝ ↦
            truePhiPos expNegTestKernel expNegScale measurable_expNegTestKernel
              isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
              hasHausdorffWeight_expNegTestKernel s -
            truePhiNeg expNegTestKernel expNegScale measurable_expNegTestKernel
              isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
              hasHausdorffWeight_expNegTestKernel s)) ⊆
          {w : ℂ | ‖w - (1 / 2 : ℂ)‖ = 1 / 2} := by
        refine hclosed.closure_subset_iff.2 ?_
        rintro w (⟨s, rfl⟩ | ⟨s, rfl⟩)
        · simp only [Set.mem_ofPred_eq, truePhiPos_expNegTestKernel s,
            truePhiNeg_expNegTestKernel s, add_zero, hcirc s]
        · simp only [Set.mem_ofPred_eq, truePhiPos_expNegTestKernel s,
            truePhiNeg_expNegTestKernel s, sub_zero, hcirc s]
      have h0 : ‖(1 / 2 : ℂ) - (1 / 2 : ℂ)‖ = 1 / 2 := hsub hmem
      norm_num at h0
    rintro z (hz | rfl)
    · exact fun hhalf ↦ hhalf_not_spec (hhalf ▸ hz)
    · norm_num [N]
  have hF_diff : DifferentiableOn ℂ F N := by
    intro z hz
    have hden : 1 - 2 * z ≠ 0 := by
      intro h0
      apply hz
      change z = 1 / 2
      linear_combination -h0 / 2
    exact ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).div
      ((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (2 : ℂ)).mul
        differentiableAt_id)) hden |>.differentiableWithinAt
  have hF0 : F 0 = 0 := by simp [F]
  refine ⟨hN_open, hspec_sub, hF_diff, hF0, fun hmem ↦ ?_⟩
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hmem with ⟨Q, hQ, hQ_int, hQ_eq⟩
  have hspec_sub' : spectrum ℂ expNegTestOp ⊆ N := fun _ hz ↦ hspec_sub (Or.inl hz)
  let ψ : ℝ →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun s : ℝ ↦ (-2 : ℂ) * ((1 : ℂ) + (s : ℂ) * Complex.I)⁻¹)
      (by
        refine Continuous.comp (g := fun z : ℂ ↦ (-2 : ℂ) * z) (continuous_const.mul continuous_id)
          (Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
            fun s ↦ ?_)
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre)
      2 fun s ↦ by
        rw [norm_mul, norm_inv, show ‖(-2 : ℂ)‖ = 2 by norm_num]
        have h1 : 1 ≤ ‖(1 : ℂ) + (s : ℂ) * Complex.I‖ := by
          have hre : ((1 : ℂ) + (s : ℂ) * Complex.I).re = 1 := by simp
          simpa [hre] using Complex.abs_re_le_norm ((1 : ℂ) + (s : ℂ) * Complex.I)
        calc 2 * ‖(1 : ℂ) + (s : ℂ) * Complex.I‖⁻¹ ≤ 2 * 1⁻¹ := by gcongr
          _ = 2 := by norm_num
  have hψ_eq : ∀ s : ℝ, ψ s =
      (F (truePhiPos expNegTestKernel expNegScale measurable_expNegTestKernel
            isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
            hasHausdorffWeight_expNegTestKernel s +
          truePhiNeg expNegTestKernel expNegScale measurable_expNegTestKernel
            isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
            hasHausdorffWeight_expNegTestKernel s) +
        F (truePhiPos expNegTestKernel expNegScale measurable_expNegTestKernel
            isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
            hasHausdorffWeight_expNegTestKernel s -
          truePhiNeg expNegTestKernel expNegScale measurable_expNegTestKernel
            isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
            hasHausdorffWeight_expNegTestKernel s)) / 2 := by
    intro s
    have hne : (1 : ℂ) - (s : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hne2 : (1 : ℂ) + (s : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hF_val : F ((1 : ℂ) - (s : ℂ) * Complex.I)⁻¹ =
        (-2 : ℂ) * ((1 : ℂ) + (s : ℂ) * Complex.I)⁻¹ := by
      dsimp only [F]
      have hden : (1 : ℂ) - 2 * ((1 : ℂ) - (s : ℂ) * Complex.I)⁻¹ =
          -((1 : ℂ) + (s : ℂ) * Complex.I) / ((1 : ℂ) - (s : ℂ) * Complex.I) := by
        field_simp [hne]
        ring
      rw [hden, div_div_eq_mul_div, mul_comm (2 * ((1 : ℂ) - (s : ℂ) * Complex.I)⁻¹),
        div_eq_mul_inv]
      field_simp [hne, hne2]
    simp only [truePhiPos_expNegTestKernel s, truePhiNeg_expNegTestKernel s, add_zero, sub_zero,
      hF_val]
    change (-2 : ℂ) * ((1 : ℂ) + (s : ℂ) * Complex.I)⁻¹ = _
    ring
  have hψ2_eq : ∀ s : ℝ, (0 : ℝ →ᵇ ℂ) s =
      (F (truePhiPos expNegTestKernel expNegScale measurable_expNegTestKernel
            isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
            hasHausdorffWeight_expNegTestKernel s +
          truePhiNeg expNegTestKernel expNegScale measurable_expNegTestKernel
            isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
            hasHausdorffWeight_expNegTestKernel s) -
        F (truePhiPos expNegTestKernel expNegScale measurable_expNegTestKernel
            isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
            hasHausdorffWeight_expNegTestKernel s -
          truePhiNeg expNegTestKernel expNegScale measurable_expNegTestKernel
            isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
            hasHausdorffWeight_expNegTestKernel s)) / 2 := by
    intro s
    simp [truePhiNeg_expNegTestKernel s]
  have hholo := holoCalc_hausdorffOp expNegTestKernel expNegScale measurable_expNegTestKernel
    isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_odd
    isSemigroupScale_expNeg.ae_pos_Ioi hasHausdorffWeight_expNegTestKernel hN_open
    (expNegTestOp_def ▸ hspec_sub') hF_diff ψ 0 hψ_eq hψ2_eq
  have hQ_conj := conj_mellinSplitEquiv_hausdorffOp Q expNegScale hQ
    isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_odd
    isSemigroupScale_expNeg.ae_pos_Ioi hQ_int
  have hmat : matrixMulOpBCF (trueSymbolBCF Q expNegScale hQ isSemigroupScale_expNeg.measurable
      isSemigroupScale_expNeg.ae_ne_zero hQ_int) = matrixMulOpBCF (circulantBCF ψ 0) := by
    rw [← hQ_conj, ← hQ_eq, expNegTestOp_def, hholo]
  have hsym := matrixMulOpBCF_injective hmat
  refine not_exists_expNeg_truePhiPos_eq (-2) (by norm_num) Q hQ hQ_int fun s ↦ ?_
  have hs := congrArg (fun Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ ↦ Φ s 0 0) hsym
  rw [trueSymbolBCF_apply, circulantBCF_apply, circulantMat_apply, circulantMat_apply] at hs
  simpa [ψ] using hs

end ExpNegScaleFailures

end Papers.arxiv_2306_14000

end
