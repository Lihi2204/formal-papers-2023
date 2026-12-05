module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.InfinitelyDivisible
public import Papers.arxiv_2305_18634.AlphaStarSelfDecomp
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.MomentsAndSelfDecomp

/-!
# Characteristic Function, Scaling, and Convolution of $L^*_\alpha(\nu, \gamma)$

Formalization of finite-variation infinitely divisible parameterization, the characteristic
function `eq: char func L*`, convolution and scaling closure of $L^*_\alpha(\nu, \gamma)$, and
$L^*_\alpha \subset L_\alpha$ from Section 2 (`\label{sec: alpha times SD}`) of Grabchak and
Zhang (`arXiv:2305.18634`) using standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2305.18634».infDivDist_zero_cov_eq_finVarInfDivDist`,
  `Papers.«arxiv-2305.18634».finVarInfDivDist_eq_infDivDist`:
  equivalence $\mathrm{ID}(0, M, b) = \mathrm{ID}_0(M, b - \int_{\|x\|\le 1} x\,M(\mathrm{d}x))$.
- `Papers.«arxiv-2305.18634».finVarInfDivCgf_bdlmMeasure_eq`,
  `Papers.«arxiv-2305.18634».charFun_alphaStarLaw`:
  CGF `eq: char func L*` and characteristic function of $L^*_\alpha(\nu, \gamma)$.
- `Papers.«arxiv-2305.18634».alphaStarLaw_conv_alphaStarLaw`,
  `Papers.«arxiv-2305.18634».alphaStarLaw_map_smul`:
  convolution additivity and positive-scaling equivariance of $L^*_\alpha(\nu, \gamma)$.
- `Papers.«arxiv-2305.18634».isAlphaStarLaw_isAlphaSelfDecomposable`:
  inclusion $L^*_\alpha \subset L_\alpha$.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 84–96, 144–153 (`eq: levy measure equation finite var`,
  `eq: char func inf div finite variation`, Definition 2, `eq: char func L*`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 1. Equivalence of $\mathrm{ID}(0, M, b)$ and $\mathrm{ID}_0(M, \gamma)$ -/

private lemma norm_exp_sub_one_le_min {d : ℕ} (z x : Vec d) :
    ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 * (1 + ‖z‖) * min ‖x‖ 1 := by
  have h1 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
    calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
          rw [Complex.norm_exp, show ((⟪z, x⟫ : ℂ) * Complex.I).re = 0 by simp,
            Real.exp_zero, norm_one]
          norm_num
  have h2 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 * (‖z‖ * ‖x‖) := by
    rcases le_total ‖(⟪z, x⟫ : ℂ) * Complex.I‖ 1 with hle | hge
    · calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖
          ≤ 2 * ‖(⟪z, x⟫ : ℂ) * Complex.I‖ := Complex.norm_exp_sub_one_le hle
        _ = 2 * |⟪z, x⟫| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * (‖z‖ * ‖x‖) := by gcongr; exact abs_real_inner_le_norm z x
    · have habs : 1 ≤ |⟪z, x⟫| := by simpa [Complex.norm_real, Real.norm_eq_abs] using hge
      calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖
          ≤ 2 := h1
        _ ≤ 2 * |⟪z, x⟫| := by linarith
        _ ≤ 2 * (‖z‖ * ‖x‖) := by gcongr; exact abs_real_inner_le_norm z x
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [min_eq_left hx]; exact h2.trans (by nlinarith [norm_nonneg z, norm_nonneg x])
  · rw [min_eq_right hx]; exact h1.trans (by nlinarith [norm_nonneg z])

/-- Integrability of $x \mapsto e^{i\langle z, x\rangle} - 1$ against a finite-variation
Lévy measure `M`. -/
theorem integrable_exp_sub_one_of_finVar {d : ℕ} {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) (z : Vec d) :
    Integrable (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1) M := by
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  have hmin : ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂M < ∞ := (hasFiniteVarLevyMeasure_iff.mp hM).2
  have hc : ENNReal.ofReal (2 * (1 + ‖z‖)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ x, ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ₑ ∂M
      ≤ ∫⁻ x, ENNReal.ofReal (2 * (1 + ‖z‖)) * ENNReal.ofReal (min ‖x‖ 1) ∂M := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (norm_exp_sub_one_le_min z x)
    _ = ENNReal.ofReal (2 * (1 + ‖z‖)) * ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂M :=
        lintegral_const_mul' _ _ hc
    _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) hmin

/-- Truncated identity $x \mapsto \mathbf{1}_{[\|x\| \le 1]} x$ is integrable with respect to
any finite-variation Lévy measure `M`. -/
theorem integrable_indicator_norm_le_one_smul_of_finVar {d : ℕ} {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) :
    Integrable (fun x : Vec d ↦ ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x) • x) M := by
  have hm : MeasurableSet {y : Vec d | ‖y‖ ≤ 1} :=
    measurableSet_le measurable_norm measurable_const
  have hmeas : Measurable (fun x : Vec d ↦
      ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x) • x) :=
    ((measurable_const : Measurable (fun _ : Vec d ↦ (1 : ℝ))).indicator hm).smul
      measurable_id
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun x ↦ ?_).trans_lt (hasFiniteVarLevyMeasure_iff.mp hM).2
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  by_cases hx : ‖x‖ ≤ 1
  · rw [Set.indicator_of_mem hx, one_smul, min_eq_left hx]
  · rw [Set.indicator_of_notMem hx, zero_smul, norm_zero]
    exact le_min (norm_nonneg x) zero_le_one

/-- For a finite-variation Lévy measure `M`, $\mathrm{ID}(0, M, b)$ coincides with
$\mathrm{ID}_0(M, b - \int_{\|x\|\le 1} x\,M(\mathrm{d}x))$
(`GrabchakZhangArXiv.tex` lines 88–95). -/
theorem infDivDist_zero_cov_eq_finVarInfDivDist {d : ℕ} {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) (b : Vec d) :
    infDivDist 0 Matrix.PosSemidef.zero M (hasFiniteVarLevyMeasure_iff.mp hM).1 b =
      finVarInfDivDist M hM (b - ∫ x in {y : Vec d | ‖y‖ ≤ 1}, x ∂M) := by
  refine (finVarInfDivDist_eq_of_charFun hM (fun z ↦ ?_))
  rw [charFun_infDivDist, infDivCgf_def, finVarInfDivCgf_def]
  have hint_trunc := integrable_indicator_norm_le_one_smul_of_finVar hM
  have hint_exp := integrable_exp_sub_one_of_finVar hM z
  have hint_ind : Integrable (fun x : Vec d ↦
      (({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ ⟪z, x⟫) x : ℝ) : ℂ) * Complex.I) M := by
    have h1 := ((innerSL ℝ (E := Vec d) z).integrable_comp hint_trunc).ofReal.mul_const Complex.I
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : ‖x‖ ≤ 1 <;> simp [innerSL_apply_apply, hx]
  have hind_eq :
      (∫ x in {y : Vec d | ‖y‖ ≤ 1}, x ∂M) =
        ∫ x, ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x) • x ∂M := by
    have hm : MeasurableSet {y : Vec d | ‖y‖ ≤ 1} :=
      measurableSet_le measurable_norm measurable_const
    rw [← integral_indicator hm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : ‖x‖ ≤ 1 <;> simp [hx]
  have hinner :
      ⟪b - ∫ x in {y : Vec d | ‖y‖ ≤ 1}, x ∂M, z⟫ =
        ⟪b, z⟫ - ∫ x, {y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ ⟪z, x⟫) x ∂M := by
    have hL := (innerSL ℝ (E := Vec d) z).integral_comp_comm hint_trunc
    simp only [innerSL_apply_apply] at hL
    rw [← real_inner_comm z] at hL
    rw [hind_eq, inner_sub_left, ← hL]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : ‖x‖ ≤ 1 <;> simp [hx]
  congr 1
  simp only [Matrix.zero_mulVec, dotProduct_zero, Complex.ofReal_zero, neg_zero, zero_add]
  rw [integral_sub hint_exp hint_ind, integral_mul_const, integral_complex_ofReal, hinner,
    Complex.ofReal_sub, sub_mul]
  ring

/-- Every finite-variation infinitely divisible distribution $\mathrm{ID}_0(M, \gamma)$ is
$\mathrm{ID}(0, M, \gamma + \int_{\|x\|\le 1} x\,M(\mathrm{d}x))$. -/
theorem finVarInfDivDist_eq_infDivDist {d : ℕ} {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) (γ : Vec d) :
    finVarInfDivDist M hM γ =
      infDivDist 0 Matrix.PosSemidef.zero M (hasFiniteVarLevyMeasure_iff.mp hM).1
        (γ + ∫ x in {y : Vec d | ‖y‖ ≤ 1}, x ∂M) := by
  rw [infDivDist_zero_cov_eq_finVarInfDivDist hM, add_sub_cancel_right]

/-- Every $L^*_\alpha(\nu, \gamma)$ is infinitely divisible. -/
theorem isInfinitelyDivisible_alphaStarLaw {d : ℕ} (α : ℝ) (ν : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d) :
    ProbabilityTheory.IsInfinitelyDivisible (alphaStarLaw α ν hM γ) := by
  rw [alphaStarLaw_def, finVarInfDivDist_def]
  exact ProbabilityTheory.isInfinitelyDivisible_levyKhintchineSemigroup _ 1

/-! ### 2. CGF, Scaling, Convolution, and $L^*_\alpha \subset L_\alpha$ -/

private noncomputable def bdlmProdMeasure {d : ℕ} (α : ℝ) (ν : Measure (Vec d)) :
    Measure (Vec d × ℝ) :=
  (ν.prod (volume.restrict (Ioo (0 : ℝ) 1))).withDensity
    (fun p : Vec d × ℝ ↦ ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹))

private lemma bdlmMeasure_eq_map_prod {d : ℕ} (α : ℝ) (ν : Measure (Vec d)) :
    bdlmMeasure α ν = (bdlmProdMeasure α ν).map (fun p : Vec d × ℝ ↦ p.2 • p.1) := by
  ext B hB
  have hsmul : Measurable (fun p : Vec d × ℝ ↦ p.2 • p.1) := measurable_snd.smul measurable_fst
  have hw : Measurable (fun p : Vec d × ℝ ↦
      ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (((Real.measurable_log.comp measurable_snd).neg.pow_const (α - 1)).mul measurable_snd.inv)
  rw [bdlmMeasure_apply α ν hB, Measure.map_apply hsmul hB, bdlmProdMeasure,
    withDensity_apply _ (hsmul hB), ← lintegral_indicator (hsmul hB),
    lintegral_prod _ (hw.indicator (hsmul hB)).aemeasurable]
  refine lintegral_congr fun y ↦ setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  by_cases hr : r • y ∈ B <;> simp [hr]

/-- Disintegration formula for Bochner integrals against `bdlmMeasure α ν`
when `f` is continuous and `bdlmMeasure α ν`-integrable. -/
theorem integral_bdlmMeasure_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) {ν : Measure (Vec d)} [IsFiniteMeasure ν]
    {f : Vec d → E} (hf_cont : Continuous f) (hf : Integrable f (bdlmMeasure α ν)) :
    ∫ x, f x ∂(bdlmMeasure α ν) =
      ∫ y, ∫ r in Ioo (0 : ℝ) 1,
        ((-Real.log r) ^ (α - 1) * r⁻¹) • f (r • y) ∂volume ∂ν := by
  have hsmul : Measurable (fun p : Vec d × ℝ ↦ p.2 • p.1) := measurable_snd.smul measurable_fst
  have hf_map : AEStronglyMeasurable f
      ((bdlmProdMeasure α ν).map (fun p : Vec d × ℝ ↦ p.2 • p.1)) :=
    hf_cont.aestronglyMeasurable
  rw [bdlmMeasure_eq_map_prod] at hf ⊢
  rw [integral_map hsmul.aemeasurable hf_map]
  have hint_prod := (integrable_map_measure hf_map hsmul.aemeasurable).mp hf
  have hw_meas : Measurable (fun p : Vec d × ℝ ↦
      ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (((Real.measurable_log.comp measurable_snd).neg.pow_const (α - 1)).mul measurable_snd.inv)
  have hw_lt : ∀ᵐ p ∂(ν.prod (volume.restrict (Ioo (0 : ℝ) 1))),
      ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint_smul : Integrable (fun p : Vec d × ℝ ↦
      (ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹)).toReal • f (p.2 • p.1))
      (ν.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    simpa only [Function.comp_def] using
      (integrable_withDensity_iff_integrable_smul' hw_meas hw_lt).mp hint_prod
  rw [bdlmProdMeasure, integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt,
    integral_prod _ hint_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hnn : 0 ≤ (-Real.log r) ^ (α - 1) * r⁻¹ := mul_nonneg
    (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _)
    (inv_nonneg.mpr hr.1.le)
  rw [ENNReal.toReal_ofReal hnn]

/-- Cumulant generating function of $L^*_\alpha(\nu, \gamma)$
(`GrabchakZhangArXiv.tex` equation `eq: char func L*`). -/
theorem finVarInfDivCgf_bdlmMeasure_eq {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (γ z : Vec d) :
    finVarInfDivCgf (bdlmMeasure α ν) γ z =
      (⟪γ, z⟫ : ℂ) * Complex.I +
        ∫ y, ∫ r in Ioo (0 : ℝ) 1,
          (Complex.exp (((r * ⟪z, y⟫ : ℝ) : ℂ) * Complex.I) - 1) *
            (((-Real.log r) ^ (α - 1) * r⁻¹ : ℝ) : ℂ) ∂volume ∂ν := by
  have _hfin : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
  have hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν) := hasFiniteVarLevyMeasure_bdlmMeasure hα hν
  have hint := integrable_exp_sub_one_of_finVar hM z
  rw [finVarInfDivCgf_def, integral_bdlmMeasure_eq α (by fun_prop) hint]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [Complex.real_smul, real_inner_smul_right, mul_comm]

/-- Characteristic function formula for $L^*_\alpha(\nu, \gamma)$
(`GrabchakZhangArXiv.tex` equation `eq: char func L*`). -/
theorem charFun_alphaStarLaw {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ z : Vec d) :
    charFun (alphaStarLaw α ν hM γ) z =
      Complex.exp ((⟪γ, z⟫ : ℂ) * Complex.I +
        ∫ y, ∫ r in Ioo (0 : ℝ) 1,
          (Complex.exp (((r * ⟪z, y⟫ : ℝ) : ℂ) * Complex.I) - 1) *
            (((-Real.log r) ^ (α - 1) * r⁻¹ : ℝ) : ℂ) ∂volume ∂ν) := by
  rw [charFun_alphaStarLaw_eq_exp, finVarInfDivCgf_bdlmMeasure_eq hα hν γ z]

/-- Additivity of `bdlmMeasure` with respect to the background driving Lévy measure. -/
theorem bdlmMeasure_add {d : ℕ} (α : ℝ) (ν₁ ν₂ : Measure (Vec d)) :
    bdlmMeasure α (ν₁ + ν₂) = bdlmMeasure α ν₁ + bdlmMeasure α ν₂ := by
  ext B hB
  simp only [add_apply, bdlmMeasure_apply α _ hB]
  exact lintegral_add_measure _ ν₁ ν₂

/-- Pushforward equivariance of `bdlmMeasure` under scalar multiplication. -/
theorem bdlmMeasure_map_smul {d : ℕ} (α c : ℝ) (ν : Measure (Vec d)) :
    (bdlmMeasure α ν).map (c • ·) = bdlmMeasure α (ν.map (c • ·)) := by
  ext B hB
  have hsmul : Measurable (fun x : Vec d ↦ c • x) := measurable_const_smul c
  rw [Measure.map_apply hsmul hB, bdlmMeasure_apply α ν (hsmul hB), bdlmMeasure_apply α _ hB]
  have hm_inner : Measurable (fun y : Vec d ↦ ∫⁻ r in Ioo (0 : ℝ) 1,
      B.indicator (fun _ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹)) (r • y) ∂volume) :=
    ((ENNReal.measurable_ofReal.comp
      (((Real.measurable_log.comp measurable_snd).neg.pow_const (α - 1)).mul
        measurable_snd.inv)).indicator
      ((measurable_snd.smul measurable_fst) hB)).lintegral_prod_right'
  rw [lintegral_map hm_inner hsmul]
  refine lintegral_congr fun y ↦ setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [smul_comm r c y]
  by_cases hm : c • (r • y) ∈ B <;> simp [hm]

/-- Additivity of `HasFiniteVarLevyMeasure`. -/
theorem hasFiniteVarLevyMeasure_add {d : ℕ} {M₁ M₂ : Measure (Vec d)}
    (h₁ : HasFiniteVarLevyMeasure M₁) (h₂ : HasFiniteVarLevyMeasure M₂) :
    HasFiniteVarLevyMeasure (M₁ + M₂) := by
  rw [hasFiniteVarLevyMeasure_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1.add h₂.1, ?_⟩
  rw [lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr ⟨h₁.2, h₂.2⟩

/-- Additivity of `HasFiniteVarLevyMeasure` for `bdlmMeasure α (ν₁ + ν₂)`. -/
theorem hasFiniteVarLevyMeasure_bdlmMeasure_add {d : ℕ} {α : ℝ} {ν₁ ν₂ : Measure (Vec d)}
    (h₁ : HasFiniteVarLevyMeasure (bdlmMeasure α ν₁))
    (h₂ : HasFiniteVarLevyMeasure (bdlmMeasure α ν₂)) :
    HasFiniteVarLevyMeasure (bdlmMeasure α (ν₁ + ν₂)) := by
  rw [bdlmMeasure_add]
  exact hasFiniteVarLevyMeasure_add h₁ h₂

/-- Preservation of `HasFiniteVarLevyMeasure` under nonzero scaling. -/
theorem hasFiniteVarLevyMeasure_map_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) : HasFiniteVarLevyMeasure (M.map (c • ·)) := by
  have hsmul : Measurable (fun x : Vec d ↦ c • x) := measurable_const_smul c
  rw [hasFiniteVarLevyMeasure_iff] at hM ⊢
  have h0 : (M.map (c • ·)) {0} = 0 := by
    rw [Measure.map_apply hsmul (measurableSet_singleton 0)]
    have hpre : (fun x : Vec d ↦ c • x) ⁻¹' {0} = {0} := by
      ext x; simp [hc]
    rw [hpre]
    exact hM.1.measure_singleton_zero
  have hm_sq : Measurable (fun x : Vec d ↦ ENNReal.ofReal (min (‖x‖ ^ 2) 1)) :=
    ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const 2).min measurable_const)
  have hm_one : Measurable (fun x : Vec d ↦ ENNReal.ofReal (min ‖x‖ 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_norm.min measurable_const)
  have hfin2 : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(M.map (c • ·)) < ∞ := by
    rw [lintegral_map hm_sq hsmul]
    have hc_ne : ENNReal.ofReal (max (c ^ 2) 1) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ∫⁻ x, ENNReal.ofReal (min (‖c • x‖ ^ 2) 1) ∂M
        ≤ ∫⁻ x, ENNReal.ofReal (max (c ^ 2) 1) * ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂M := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rcases le_total (‖x‖ ^ 2) 1 with hx | hx
          · rw [min_eq_left hx]
            exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (sq_nonneg _))
          · rw [min_eq_right hx, mul_one]
            exact (min_le_right _ _).trans (le_max_right _ _)
      _ = ENNReal.ofReal (max (c ^ 2) 1) * ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂M :=
          lintegral_const_mul' _ _ hc_ne
      _ < ∞ := by
          have hsq : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂M < ∞ := by
            have := (ProbabilityTheory.isLevyMeasure_iff.mp hM.1).2
            simpa only [min_comm] using this
          exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc_ne) hsq
  have hfin1 : ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂(M.map (c • ·)) < ∞ := by
    rw [lintegral_map hm_one hsmul]
    have hc_ne : ENNReal.ofReal (max |c| 1) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ∫⁻ x, ENNReal.ofReal (min ‖c • x‖ 1) ∂M
        ≤ ∫⁻ x, ENNReal.ofReal (max |c| 1) * ENNReal.ofReal (min ‖x‖ 1) ∂M := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [norm_smul, Real.norm_eq_abs]
          rcases le_total ‖x‖ 1 with hx | hx
          · rw [min_eq_left hx]
            exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (norm_nonneg _))
          · rw [min_eq_right hx, mul_one]
            exact (min_le_right _ _).trans (le_max_right _ _)
      _ = ENNReal.ofReal (max |c| 1) * ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂M :=
          lintegral_const_mul' _ _ hc_ne
      _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc_ne) hM.2
  refine ⟨ProbabilityTheory.isLevyMeasure_iff.mpr ⟨h0, ?_⟩, hfin1⟩
  simpa only [min_comm] using hfin2

/-- Preservation of `HasFiniteVarLevyMeasure (bdlmMeasure α (ν.map (c • ·)))` under nonzero
scaling. -/
theorem hasFiniteVarLevyMeasure_bdlmMeasure_map_smul {d : ℕ} {α c : ℝ} (hc : c ≠ 0)
    {ν : Measure (Vec d)} (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) :
    HasFiniteVarLevyMeasure (bdlmMeasure α (ν.map (c • ·))) := by
  rw [← bdlmMeasure_map_smul]
  exact hasFiniteVarLevyMeasure_map_smul hc hM

/-- Additivity of `IsBDLM α`. -/
theorem isBDLM_add {d : ℕ} {α : ℝ} {ν₁ ν₂ : Measure (Vec d)} (h₁ : IsBDLM α ν₁)
    (h₂ : IsBDLM α ν₂) : IsBDLM α (ν₁ + ν₂) := by
  rw [isBDLM_iff] at h₁ h₂ ⊢
  refine ⟨by simp [h₁.1, h₂.1], ?_⟩
  simp only [Measure.restrict_add, lintegral_add_measure]
  have hsmall := ENNReal.add_lt_top.mpr ⟨(ENNReal.add_lt_top.mp h₁.2).1,
    (ENNReal.add_lt_top.mp h₂.2).1⟩
  have hlarge := ENNReal.add_lt_top.mpr ⟨(ENNReal.add_lt_top.mp h₁.2).2,
    (ENNReal.add_lt_top.mp h₂.2).2⟩
  calc _ = _ := by ring
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hsmall, hlarge⟩

/-- Additivity of `IsFiniteBDLM α`. -/
theorem isFiniteBDLM_add {d : ℕ} {α : ℝ} {ν₁ ν₂ : Measure (Vec d)} (h₁ : IsFiniteBDLM α ν₁)
    (h₂ : IsFiniteBDLM α ν₂) : IsFiniteBDLM α (ν₁ + ν₂) := by
  rw [isFiniteBDLM_iff] at h₁ h₂ ⊢
  have _ : IsFiniteMeasure ν₁ := h₁.1
  have _ : IsFiniteMeasure ν₂ := h₂.1
  exact ⟨inferInstance, isBDLM_add h₁.2 h₂.2⟩

/-- Convolution of two $L^*_\alpha$ laws adds their BDLMs and drifts. -/
theorem alphaStarLaw_conv_alphaStarLaw {d : ℕ} {α : ℝ} {ν₁ ν₂ : Measure (Vec d)}
    (h₁ : HasFiniteVarLevyMeasure (bdlmMeasure α ν₁))
    (h₂ : HasFiniteVarLevyMeasure (bdlmMeasure α ν₂)) (γ₁ γ₂ : Vec d) :
    alphaStarLaw α ν₁ h₁ γ₁ ∗ alphaStarLaw α ν₂ h₂ γ₂ =
      alphaStarLaw α (ν₁ + ν₂) (hasFiniteVarLevyMeasure_bdlmMeasure_add h₁ h₂) (γ₁ + γ₂) := by
  conv_rhs => rw [alphaStarLaw_def]
  apply finVarInfDivDist_eq_of_charFun (hasFiniteVarLevyMeasure_bdlmMeasure_add h₁ h₂)
  intro z
  rw [charFun_conv, charFun_alphaStarLaw_eq_exp, charFun_alphaStarLaw_eq_exp, ← Complex.exp_add]
  congr 1
  simp only [finVarInfDivCgf_def, bdlmMeasure_add, inner_add_left, Complex.ofReal_add]
  have hint1 := integrable_exp_sub_one_of_finVar h₁ z
  have hint2 := integrable_exp_sub_one_of_finVar h₂ z
  rw [integral_add_measure hint1 hint2]
  ring

/-- Positive-scalar pushforward equivariance of $L^*_\alpha(\nu, \gamma)$. -/
theorem alphaStarLaw_map_smul {d : ℕ} {α c : ℝ} (hc : 0 < c) {ν : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d) :
    (alphaStarLaw α ν hM γ).map (c • ·) =
      alphaStarLaw α (ν.map (c • ·)) (hasFiniteVarLevyMeasure_bdlmMeasure_map_smul hc.ne' hM)
        (c • γ) := by
  have hsmul : Measurable (fun x : Vec d ↦ c • x) := measurable_const_smul c
  have _ : IsProbabilityMeasure ((alphaStarLaw α ν hM γ).map (c • ·)) := inferInstance
  conv_rhs => rw [alphaStarLaw_def]
  apply finVarInfDivDist_eq_of_charFun (hasFiniteVarLevyMeasure_bdlmMeasure_map_smul hc.ne' hM)
  intro z
  rw [charFun_map_smul, charFun_alphaStarLaw_eq_exp]
  congr 1
  simp only [finVarInfDivCgf_def, ← bdlmMeasure_map_smul]
  have hf_meas : AEStronglyMeasurable (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1)
      ((bdlmMeasure α ν).map (c • ·)) := by fun_prop
  rw [integral_map hsmul.aemeasurable hf_meas]
  simp only [real_inner_smul_left, real_inner_smul_right]

/-- Every $L^*_\alpha$ distribution belongs to $L_\alpha$. -/
theorem isAlphaStarLaw_isAlphaSelfDecomposable {d : ℕ} {α : ℝ} {μ : Measure (Vec d)}
    (hμ : IsAlphaStarLaw α μ) : IsAlphaSelfDecomposable α μ := by
  obtain ⟨hα, ν, hν, hM, γ, rfl⟩ := (isAlphaStarLaw_iff).mp hμ
  refine (isAlphaSelfDecomposable_iff).mpr
    ⟨hα, 0, Matrix.PosSemidef.zero, γ + ∫ x in {y : Vec d | ‖y‖ ≤ 1}, x ∂(bdlmMeasure α ν),
      ν, (isFiniteBDLM_iff.mp hν).2, (hasFiniteVarLevyMeasure_iff.mp hM).1, ?_⟩
  rw [alphaStarLaw_def, finVarInfDivDist_eq_infDivDist hM γ]

end

end Papers.arxiv_2305_18634
