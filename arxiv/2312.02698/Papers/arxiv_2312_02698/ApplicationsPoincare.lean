module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, Yoshiki Otobe, "Power means
   of random variables and characterizations of distributions via fractional calculus",
   arXiv:2312.02698v2, https://arxiv.org/abs/2312.02698v2, DOI:
   https://doi.org/10.37190/0208-4147.00175. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02698.ApplicationsPoincareBasic
public import Papers.arxiv_2312_02698.NegativeOrder
public import Papers.arxiv_2312_02698.PositiveOrder

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Independence.Integration

/-!
# Fractional Moments and Power Means of Poincaré Distributions

Formalization of Theorem 5.4 (`main.tex:932-1048`, `thm:Poincare`) of *Power means of random
variables and characterizations of distributions via fractional calculus* (`arXiv:2312.02698`).

## Main declarations

- `expect_cpow_poincare` (Theorem 5.4 (i), `eq:power-poincare`):
  `E[Z^p] = (-\frac{b}{a} + \frac{D}{a} i)^p` for `p \ne 0`.
- `integrable_exp_norm_cpow_poincare` (Theorem 5.4 (ii)):
  `E[\exp(t |Z|^p)] < \infty` for `t > 0` and `0 < |p| < 1`.
- `expect_powerMean_poincare` (Theorem 5.4 (iii), `eq:poincare-unbiased`):
  `E[(\frac{1}{n} \sum_{j=1}^n Z_j^p)^{1/p}] = -\frac{b}{a} + \frac{D}{a} i` for `n \ge 2` and
  `0 < |p| \le 1`.
-/

public section

namespace Papers.arxiv_2312_02698

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### Theorem 5.4 (i) & (ii): Fractional moments and stretched-exponential integrability -/

private lemma poincareMeasure_eq_withDensity (θ : PoincareParam) :
    (poincareMeasure θ : Measure ℂ) =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (poincareDensity θ z)) := by
  ext s hs
  rw [poincareMeasure_apply θ hs, withDensity_apply _ hs]

private lemma integrable_finset_sum_app {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i : ι, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j).add ih

private lemma measurable_cpow_ofReal_app {p : ℝ} (hp : p ≠ 0) :
    Measurable (fun z : ℂ ↦ z ^ (p : ℂ)) := by
  have heq : (fun z : ℂ ↦ z ^ (p : ℂ)) =
      fun z : ℂ ↦ if z = 0 then 0 else Complex.exp (Complex.log z * (p : ℂ)) := by
    ext z; by_cases hz : z = 0 <;> simp [hz, hp, Complex.cpow_def_of_ne_zero]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Complex.measurable_exp.comp (Complex.measurable_log.mul_const _))

private lemma summable_enorm_integral_of_dom {μ : Measure ℂ} {f : ℕ → ℂ → ℂ} {dom : ℕ → ℂ → ℝ}
    (hf_meas : ∀ k, Measurable (f k)) (hdom_meas : ∀ k, Measurable (dom k))
    (hdom_nn : ∀ k z, 0 ≤ dom k z) (h_bound : ∀ k z, ‖f k z‖ ≤ dom k z)
    (hdom_int : ∀ k, Integrable (dom k) μ)
    (hdom_tsum : (∑' k, ∫⁻ z, ‖dom k z‖ₑ ∂μ) ≠ ⊤) :
    (∑' k, ∫⁻ z, ‖f k z‖ₑ ∂μ) ≠ ⊤ := by
  have h_sum_dom : Summable (fun k ↦ ∫ z, dom k z ∂μ) := by
    have h_eq : (fun k ↦ ∫ z, dom k z ∂μ) = fun k ↦ (∫⁻ z, ‖dom k z‖ₑ ∂μ).toReal := by
      ext k
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦ hdom_nn k z)
        (hdom_meas k).aestronglyMeasurable]
      congr 1; refine lintegral_congr fun z ↦ ?_
      simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hdom_nn k z)]
    rw [h_eq]; exact ENNReal.summable_toReal hdom_tsum
  have hf_int : ∀ k, Integrable (f k) μ := fun k ↦
    (hdom_int k).mono' (hf_meas k).aestronglyMeasurable (Eventually.of_forall fun z ↦ h_bound k z)
  have h_sum_norm : Summable (fun k ↦ ∫ z, ‖f k z‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ integral_mono (hf_int k).norm (hdom_int k) (h_bound k)) h_sum_dom
  have h_eq_ofReal : (fun k ↦ ∫⁻ z, ‖f k z‖ₑ ∂μ) =
      fun k ↦ ENNReal.ofReal (∫ z, ‖f k z‖ ∂μ) := by
    ext k
    simp_rw [← ofReal_norm]
    exact (ofReal_integral_eq_lintegral_ofReal (hf_int k).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
  rw [h_eq_ofReal, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) h_sum_norm]
  exact ENNReal.ofReal_ne_top

private lemma iIndepFun_const_dirac {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (x : α) (y : β) :
    ProbabilityTheory.iIndepFun (fun _ : ι ↦ fun _ : α ↦ y) (Measure.dirac x) := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  classical
  by_cases hall : ∀ i ∈ S, y ∈ sets i
  · have hinter : (⋂ i ∈ S, (fun _ : α ↦ y) ⁻¹' sets i) = Set.univ := by
      ext z; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
    rw [hinter, measure_univ]
    refine (Finset.prod_eq_one fun i hi ↦ ?_).symm
    have hpre : ((fun _ : α ↦ y) ⁻¹' sets i) = Set.univ := by
      ext z; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact hall i hi
    rw [hpre, measure_univ]
  · push Not at hall
    obtain ⟨j, hjS, hjnot⟩ := hall
    have hinter : (⋂ i ∈ S, (fun _ : α ↦ y) ⁻¹' sets i) = ∅ := by
      ext z; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hjnot (h j hjS)
    rw [hinter, measure_empty]
    refine (Finset.prod_eq_zero hjS ?_).symm
    have hpre : ((fun _ : α ↦ y) ⁻¹' sets j) = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]; exact hjnot
    rw [hpre, measure_empty]

private lemma leftFracDerivPos_const_dirac {n : ℕ} (hn_pos : 0 < n)
    {p : ℝ} (hp_pos : 0 < p) (hp1_le : p ≤ 1) {c : ℂ} (hc : c ∈ upperHalfPlane) :
    leftFracDerivPos ((1 / p : ℝ) : ℂ)
        (fun t : ℝ ↦
          (∫ _ : ℂ, Complex.exp (-I * ((t / (n : ℝ) : ℝ) : ℂ) * c ^ (p : ℂ))
            ∂(Measure.dirac c)) ^ n) =
      (-I : ℂ) ^ (1 / (p : ℂ)) *
        ∫ _ : ℂ, complexPowerMean p (fun _ : Fin n ↦ c) ∂(Measure.dirac c) :=
  leftFracDerivPos_powerMean_closedUpperHalfPlane
    (P := Measure.dirac c) (Z := fun _ : Fin n ↦ fun _ : ℂ ↦ c)
    hn_pos hp_pos hp1_le (fun _ ↦ measurable_const)
    (iIndepFun_const_dirac c c)
    (fun _ ↦ ProbabilityTheory.IdentDistrib.refl measurable_const.aemeasurable)
    (fun _ _ ↦ mem_closedUpperHalfPlane_iff.mpr (le_of_lt (mem_upperHalfPlane_iff.mp hc)))
    (integrable_const _)

private lemma integral_finset_sum_app {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i : ι, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      rw [integral_add (hf j) (integrable_finset_sum_app t hf), ih]

private lemma poincareParam_half_det_pos (θ : PoincareParam) :
    0 < (θ.a * θ.c - θ.b ^ 2) / (2 * θ.a) ∧
      0 < θ.a * (θ.c - (θ.a * θ.c - θ.b ^ 2) / (2 * θ.a)) - θ.b ^ 2 := by
  refine ⟨div_pos θ.hdet (by have := θ.ha; positivity), ?_⟩
  have h1 : θ.a * (θ.c - (θ.a * θ.c - θ.b ^ 2) / (2 * θ.a)) - θ.b ^ 2 =
      (θ.a * θ.c - θ.b ^ 2) / 2 := by field_simp [θ.ha.ne']; ring
  rw [h1]; linarith [θ.hdet]

private lemma integrable_im_rpow_neg_poincare (θ : PoincareParam) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun z : ℂ ↦ z.im ^ (-lam)) (poincareMeasure θ : Measure ℂ) := by
  let ε : ℝ := (θ.a * θ.c - θ.b ^ 2) / (2 * θ.a)
  obtain ⟨hε, hdet'⟩ := poincareParam_half_det_pos θ
  obtain ⟨k, hk⟩ := exists_nat_ge lam
  let M : ℝ := max 1 ((Nat.factorial k : ℝ) / ε ^ k)
  let C : ℝ := M * (θ.D * Real.exp (2 * θ.D) / Real.pi)
  rw [poincareMeasure_eq_withDensity θ,
    integrable_withDensity_iff (measurable_poincareDensity θ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ((integrable_poincareKernel θ.ha hdet').const_mul C).mono' (by fun_prop)
    (Eventually.of_forall fun z ↦ ?_)
  rw [ENNReal.toReal_ofReal (poincareDensity_nonneg θ z)]
  by_cases him : 0 < z.im
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg him.le _) (poincareDensity_nonneg θ z))]
    have hy_bound : z.im ^ (-lam) ≤ M * Real.exp (ε / z.im) := by
      rcases le_or_gt 1 z.im with hy1 | hy1
      · have h1 : z.im ^ (-lam) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
        have h2 : 1 ≤ Real.exp (ε / z.im) := Real.one_le_exp (by positivity)
        have hM1 : 1 ≤ M := le_max_left _ _
        nlinarith [Real.exp_pos (ε / z.im)]
      · have h1 : z.im ^ (-lam) ≤ z.im ^ (-(k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge him hy1.le (by linarith)
        have h2 : z.im ^ (-(k : ℝ)) = (1 / z.im) ^ k := by
          rw [Real.rpow_neg him.le, one_div, inv_pow]; norm_cast
        have h3 := Real.pow_div_factorial_le_exp (ε / z.im) (by positivity) k
        rw [div_pow, div_le_iff₀ (by positivity)] at h3
        have h4 : (1 / z.im) ^ k ≤ ((Nat.factorial k : ℝ) / ε ^ k) * Real.exp (ε / z.im) := by
          rw [one_div, inv_pow, div_mul_eq_mul_div, inv_le_comm₀ (pow_pos him k) (by positivity)]
          rw [div_le_iff₀ (pow_pos him k)] at h3
          rw [inv_div, div_le_iff₀ (by positivity)]
          nlinarith [pow_pos him k]
        have hM2 : (Nat.factorial k : ℝ) / ε ^ k ≤ M := le_max_right _ _
        calc
          z.im ^ (-lam) ≤ z.im ^ (-(k : ℝ)) := h1
          _ = (1 / z.im) ^ k := h2
          _ ≤ ((Nat.factorial k : ℝ) / ε ^ k) * Real.exp (ε / z.im) := h4
          _ ≤ M * Real.exp (ε / z.im) :=
                mul_le_mul_of_nonneg_right hM2 (Real.exp_pos _).le
    rw [poincareDensity_def, poincareKernel_def, poincareKernel_def]
    dsimp [C]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h him)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h him))]
    set q := θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c
    set c0 := θ.D * Real.exp (2 * θ.D) / Real.pi
    have hexp_eq : Real.exp (ε / z.im) * Real.exp (-q / z.im) =
        Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im) := by
      rw [← Real.exp_add]; congr 1; dsimp [q]; field_simp [him.ne']; ring
    calc
      z.im ^ (-lam) * (c0 * (Real.exp (-q / z.im) / z.im ^ 2))
          ≤ (M * Real.exp (ε / z.im)) * (c0 * (Real.exp (-q / z.im) / z.im ^ 2)) :=
            mul_le_mul_of_nonneg_right hy_bound (by have := θ.D_pos; positivity)
      _ = (M * c0) *
            (Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im) /
              z.im ^ 2) := by rw [← hexp_eq]; ring
  · simp only [poincareDensity_eq_zero_of_im_nonpos θ (not_lt.mp him), mul_zero]
    rw [poincareKernel_def]; simp [him]

private lemma integrable_norm_pow_poincare (θ : PoincareParam) (k : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k) (poincareMeasure θ : Measure ℂ) := by
  obtain ⟨t₀, ht₀, hexp⟩ := integrable_exp_norm_poincare θ
  refine (hexp.const_mul ((Nat.factorial k : ℝ) / t₀ ^ k)).mono' (by fun_prop)
    (Eventually.of_forall fun z ↦ ?_)
  simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have h1 := Real.pow_div_factorial_le_exp (t₀ * ‖z‖) (by positivity) k
  rw [mul_pow, div_le_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht₀ k)]
  nlinarith [Real.exp_pos (t₀ * ‖z‖)]

/-- Theorem 5.4 (i) (`main.tex:936-939`, `eq:power-poincare`): for `Z` distributed according to
`poincareMeasure θ` and every `p ≠ 0`,
`E[Z^p] = \left(-\frac{b}{a} + \frac{D}{a} i\right)^p`. -/
theorem expect_cpow_poincare (θ : PoincareParam) {p : ℝ} (hp : p ≠ 0) :
    ∫ z : ℂ, z ^ (p : ℂ) ∂(poincareMeasure θ : Measure ℂ) = θ.mean ^ (p : ℂ) := by
  let μ_θ : Measure ℂ := (poincareMeasure θ : Measure ℂ)
  have hμ_prob : IsProbabilityMeasure μ_θ := by dsimp [μ_θ]; infer_instance
  let Z_pos : ℂ → ℂ := fun z ↦ if 0 < z.im then z else I
  have hZ_meas : Measurable Z_pos :=
    Measurable.ite (measurableSet_lt measurable_const Complex.continuous_im.measurable)
      measurable_id measurable_const
  have hZ_mem : ∀ z : ℂ, Z_pos z ∈ upperHalfPlane := fun z ↦ by
    dsimp [Z_pos]; split_ifs with h
    · exact mem_upperHalfPlane_iff.mpr h
    · rw [mem_upperHalfPlane_iff]; simp
  have hZ_ae : Z_pos =ᵐ[μ_θ] id := by
    filter_upwards [ae_mem_upperHalfPlane_poincare θ] with z hz
    simp [Z_pos, mem_upperHalfPlane_iff.mp hz]
  have hdir_char : ∀ s : ℝ,
      (∫ _ : ℂ, Complex.exp (-I * (s : ℂ) * θ.mean) ∂(Measure.dirac θ.mean)) =
        Complex.exp (-I * (s : ℂ) * θ.mean) := fun s ↦ by
    rw [integral_const]; simp
  have hchar_eq : ∀ t : ℝ, t ≤ 0 →
      (∫ z : ℂ, Complex.exp (-I * (t : ℂ) * Z_pos z) ∂μ_θ) =
        ∫ _ : ℂ, Complex.exp (-I * (t : ℂ) * θ.mean) ∂(Measure.dirac θ.mean) := by
    intro t ht
    have hae_int :
        (∫ z : ℂ, Complex.exp (-I * (t : ℂ) * Z_pos z) ∂μ_θ) =
          ∫ z : ℂ, Complex.exp (I * ((-t : ℝ) : ℂ) * z) ∂μ_θ := by
      refine integral_congr_ae ?_
      filter_upwards [hZ_ae] with z hz
      simp only [hz, id_eq]
      congr 1; push_cast; ring
    rw [hae_int, halfCharFun_poincare θ (neg_nonneg.mpr ht), hdir_char t, PoincareParam.mean_def]
    congr 1; push_cast
    calc
      -I * ((θ.b : ℂ) / (θ.a : ℂ)) * -(t : ℂ) - ((θ.D : ℂ) / (θ.a : ℂ)) * -(t : ℂ)
          = I * ((θ.b : ℂ) / (θ.a : ℂ)) * (t : ℂ) -
              (I ^ 2) * ((θ.D : ℂ) / (θ.a : ℂ)) * (t : ℂ) := by rw [Complex.I_sq]; ring
      _ = -I * (t : ℂ) * (-(θ.b : ℂ) / (θ.a : ℂ) + ((θ.D : ℂ) / (θ.a : ℂ)) * I) := by ring
  rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
  · have hlam : (p : ℂ) ∈ leftHalfPlane := by simpa [mem_leftHalfPlane_iff] using hp_neg
    have hZ_int : Integrable (fun z : ℂ ↦ (Z_pos z).im ^ (p : ℂ).re) μ_θ := by
      simp only [Complex.ofReal_re]
      refine (integrable_im_rpow_neg_poincare θ (neg_pos.mpr hp_neg)).congr ?_
      filter_upwards [hZ_ae] with z hz
      simp only [hz, id_eq]
      rw [neg_neg]
    have h1 := leftFracDerivNeg_charFun_upperHalfPlane (P := μ_θ) hlam hZ_meas.aemeasurable
      hZ_mem hZ_int
    have h2 := leftFracDerivNeg_charFun_upperHalfPlane (P := Measure.dirac θ.mean)
      (Z := fun _ : ℂ ↦ θ.mean) hlam aemeasurable_const (fun _ ↦ θ.mean_mem_upperHalfPlane)
      (integrable_const _)
    have hdir_id : (∫ _ : ℂ, θ.mean ^ (p : ℂ) ∂(Measure.dirac θ.mean)) = θ.mean ^ (p : ℂ) := by
      rw [integral_const]; simp
    rw [hdir_id] at h2
    have hderiv_eq :
        leftFracDerivNeg (p : ℂ) (fun t : ℝ ↦ ∫ z : ℂ, Complex.exp (-I * (t : ℂ) * Z_pos z) ∂μ_θ) =
          leftFracDerivNeg (p : ℂ)
            (fun t : ℝ ↦ ∫ _ : ℂ, Complex.exp (-I * (t : ℂ) * θ.mean) ∂(Measure.dirac θ.mean)) := by
      simp only [leftFracDerivNeg_def]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [hchar_eq (-u) (by linarith)]
    rw [hderiv_eq, h2] at h1
    have hI_ne : (I : ℂ) ^ (-(p : ℂ)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl I_ne_zero)
    have h_int_eq : (∫ z : ℂ, z ^ (p : ℂ) ∂μ_θ) = ∫ z : ℂ, Z_pos z ^ (p : ℂ) ∂μ_θ := by
      refine integral_congr_ae ?_
      filter_upwards [hZ_ae] with z hz
      simp only [hz, id_eq]
    rw [h_int_eq]
    exact mul_left_cancel₀ hI_ne h1.symm
  · by_cases hex : ∃ m : ℕ, p = (m : ℝ)
    · obtain ⟨m, rfl⟩ := hex
      have hm_pos : 0 < m := Nat.cast_pos.mp hp_pos
      obtain ⟨t₀, ht₀, hexp_int⟩ := integrable_exp_norm_poincare θ
      let F : ℝ → ℂ := fun t ↦ ∫ z : ℂ, Complex.exp (-I * (t : ℂ) * Z_pos z) ∂μ_θ
      let G : ℝ → ℂ := fun t ↦
        ∫ _ : ℂ, Complex.exp (-I * (t : ℂ) * θ.mean) ∂(Measure.dirac θ.mean)
      let Dk : ℕ → ℝ → ℂ := fun k t ↦
        ∫ z : ℂ, (-I * Z_pos z) ^ k * Complex.exp (-I * (t : ℂ) * Z_pos z) ∂μ_θ
      have h_pow_exp_bound : ∀ (j : ℕ) {s : ℝ}, s ∈ Metric.ball (0 : ℝ) (t₀ / 2) → ∀ z : ℂ,
          ‖(-I * Z_pos z) ^ j * Complex.exp (-I * (s : ℂ) * Z_pos z)‖ ≤
            ((Nat.factorial j : ℝ) / (t₀ / 2) ^ j * Real.exp t₀) * Real.exp (t₀ * ‖z‖) := by
        intro j s hs z
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
        have hre_le : (-I * (s : ℂ) * Z_pos z).re ≤ (t₀ / 2) * ‖Z_pos z‖ := by
          calc
            (-I * (s : ℂ) * Z_pos z).re ≤ ‖-I * (s : ℂ) * Z_pos z‖ := Complex.re_le_norm _
            _ = |s| * ‖Z_pos z‖ := by
                simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs]
            _ ≤ (t₀ / 2) * ‖Z_pos z‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
        have h1 := Real.pow_div_factorial_le_exp ((t₀ / 2) * ‖Z_pos z‖) (by positivity) j
        rw [mul_pow, div_le_iff₀ (by positivity)] at h1
        have hpow_le : ‖Z_pos z‖ ^ j ≤
            ((Nat.factorial j : ℝ) / (t₀ / 2) ^ j) * Real.exp ((t₀ / 2) * ‖Z_pos z‖) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by positivity) j)]
          nlinarith [Real.exp_pos ((t₀ / 2) * ‖Z_pos z‖)]
        have hZ_norm_le : ‖Z_pos z‖ ≤ ‖z‖ + 1 := by
          dsimp [Z_pos]; split_ifs
          · linarith
          · simp
        have hexp_z : Real.exp (t₀ * ‖Z_pos z‖) ≤ Real.exp t₀ * Real.exp (t₀ * ‖z‖) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc
          ‖Z_pos z‖ ^ j * Real.exp ((-I * (s : ℂ) * Z_pos z).re)
              ≤ (((Nat.factorial j : ℝ) / (t₀ / 2) ^ j) * Real.exp ((t₀ / 2) * ‖Z_pos z‖)) *
                  Real.exp ((t₀ / 2) * ‖Z_pos z‖) :=
                mul_le_mul hpow_le (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le (by positivity)
          _ = ((Nat.factorial j : ℝ) / (t₀ / 2) ^ j) * Real.exp (t₀ * ‖Z_pos z‖) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ ((Nat.factorial j : ℝ) / (t₀ / 2) ^ j) * (Real.exp t₀ * Real.exp (t₀ * ‖z‖)) := by
                gcongr
          _ = ((Nat.factorial j : ℝ) / (t₀ / 2) ^ j * Real.exp t₀) * Real.exp (t₀ * ‖z‖) := by ring
      have h_bound_j : ∀ (j : ℕ) {s : ℝ}, s ∈ Metric.ball (0 : ℝ) (t₀ / 2) → ∀ z : ℂ,
          ‖(-I * Z_pos z) ^ j * Complex.exp (-I * (s : ℂ) * Z_pos z)‖ ≤
            ((Nat.factorial j : ℝ) / (t₀ / 2) ^ j * Real.exp t₀) * Real.exp (t₀ * ‖z‖) :=
        fun _ _ hs z ↦ h_pow_exp_bound _ hs z
      have hDk_deriv : ∀ (k : ℕ) (t : ℝ), t ∈ Metric.ball (0 : ℝ) (t₀ / 2) →
          HasDerivAt (Dk k) (Dk (k + 1) t) t := by
        intro k t ht
        have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := μ_θ) (x₀ := t)
          (F := fun s z ↦ (-I * Z_pos z) ^ k * Complex.exp (-I * (s : ℂ) * Z_pos z))
          (F' := fun s z ↦ (-I * Z_pos z) ^ (k + 1) * Complex.exp (-I * (s : ℂ) * Z_pos z))
          (s := Metric.ball (0 : ℝ) (t₀ / 2)) (Metric.isOpen_ball.mem_nhds ht)
          (Eventually.of_forall fun s ↦ by fun_prop)
          ((hexp_int.const_mul _).mono' (by fun_prop)
            (Eventually.of_forall fun z ↦ h_bound_j k ht z))
          (by fun_prop)
          (Eventually.of_forall fun z s hs ↦ h_bound_j (k + 1) hs z)
          (hexp_int.const_mul _)
          (Eventually.of_forall fun z s _ ↦ by
            have hlin : HasDerivAt (fun r : ℝ ↦ -I * (r : ℂ) * Z_pos z) (-I * Z_pos z) s := by
              have h0 : HasDerivAt (fun r : ℝ ↦ (-I * Z_pos z) * (r : ℂ)) (-I * Z_pos z) s := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-I * Z_pos z)
              exact h0.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by ring)
            refine (hlin.cexp.const_mul ((-I * Z_pos z) ^ k)).congr_deriv ?_
            rw [pow_succ]; ring)
        exact h1.2
      have hDk_iter : ∀ (k : ℕ) (t : ℝ), t ∈ Metric.ball (0 : ℝ) (t₀ / 2) →
          iteratedDeriv k F t = Dk k t := by
        intro k
        induction k with
        | zero => intro t _; simp [iteratedDeriv_zero, F, Dk]
        | succ k ih =>
            intro t ht
            rw [iteratedDeriv_succ]
            have hev : iteratedDeriv k F =ᶠ[𝓝 t] Dk k :=
              Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦ ih s hs
            rw [hev.deriv_eq, (hDk_deriv k t ht).deriv]
      have hF_contDiff : ContDiffAt ℝ m F 0 := by
        refine (contDiffOn_of_differentiableOn_deriv (s := Metric.ball (0 : ℝ) (t₀ / 2))
          (fun k _ t ht ↦ ?_)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
        have hev : iteratedDerivWithin k F (Metric.ball (0 : ℝ) (t₀ / 2)) =ᶠ[𝓝 t] Dk k := by
          filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
          rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hs, hDk_iter k s hs]
        exact ((hDk_deriv k t ht).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
      have hG_eq : G = fun t : ℝ ↦ Complex.exp (-I * (t : ℂ) * θ.mean) := by
        ext t; exact hdir_char t
      have hG_iter : iteratedDeriv m G 0 = (-I * θ.mean) ^ m := by
        rw [hG_eq]
        have hlin : (fun t : ℝ ↦ Complex.exp (-I * (t : ℂ) * θ.mean)) =
            fun t : ℝ ↦ Complex.exp (((-I * θ.mean) : ℂ) * (t : ℂ)) := by
          ext t; congr 1; ring
        rw [hlin]
        have hderiv_k : ∀ k : ℕ, iteratedDeriv k
            (fun t : ℝ ↦ Complex.exp (((-I * θ.mean) : ℂ) * (t : ℂ))) =
            fun t : ℝ ↦ (-I * θ.mean) ^ k * Complex.exp (((-I * θ.mean) : ℂ) * (t : ℂ)) := by
          intro k; induction k with
          | zero => ext t; simp
          | succ k ih =>
              ext t; rw [iteratedDeriv_succ, ih]
              have hd : HasDerivAt
                  (fun s : ℝ ↦ (-I * θ.mean) ^ k * Complex.exp (((-I * θ.mean) : ℂ) * (s : ℂ)))
                  ((-I * θ.mean) ^ (k + 1) * Complex.exp (((-I * θ.mean) : ℂ) * (t : ℂ))) t := by
                have h1 : HasDerivAt (fun s : ℝ ↦ ((-I * θ.mean) : ℂ) * (s : ℂ))
                    ((-I * θ.mean) : ℂ) t := by
                  simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I * θ.mean)
                refine (h1.cexp.const_mul ((-I * θ.mean) ^ k)).congr_deriv ?_
                rw [pow_succ]; ring
              exact hd.deriv
        rw [congrFun (hderiv_k m) 0]
        simp
      have hG_contDiff : ContDiffAt ℝ m G 0 := by
        rw [hG_eq]
        have h1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ -I * (t : ℂ) * θ.mean) :=
          (contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const
        exact (h1.of_le le_top).cexp.contDiffAt
      have hFG_within : iteratedDerivWithin m F (Iic 0) 0 = iteratedDerivWithin m G (Iic 0) 0 :=
        iteratedDerivWithin_congr
          (fun t (ht : t ∈ Iic (0 : ℝ)) ↦ hchar_eq t (mem_Iic.mp ht)) (by simp)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hF_contDiff (by simp),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hG_contDiff (by simp),
        hDk_iter m 0 (Metric.mem_ball_self (by positivity)), hG_iter] at hFG_within
      dsimp [Dk] at hFG_within
      simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_pow,
        integral_const_mul] at hFG_within
      have hI_ne : (-I : ℂ) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr I_ne_zero)
      have h_int_eq : (∫ z : ℂ, z ^ ((m : ℕ) : ℂ) ∂μ_θ) = ∫ z : ℂ, Z_pos z ^ m ∂μ_θ := by
        refine integral_congr_ae ?_
        filter_upwards [hZ_ae] with z hz
        simp only [hz, id_eq, Complex.cpow_natCast]
      change (∫ z : ℂ, z ^ ((m : ℕ) : ℂ) ∂μ_θ) = θ.mean ^ ((m : ℕ) : ℂ)
      rw [Complex.cpow_natCast, h_int_eq]
      exact mul_left_cancel₀ hI_ne hFG_within
    · have hlam : (p : ℂ) ∈ rightHalfPlane := by simpa [mem_rightHalfPlane_iff] using hp_pos
      have hlam_nat : ∀ m : ℕ, (p : ℂ).re ≠ (m : ℝ) := fun m hm ↦ hex ⟨m, by simpa using hm⟩
      obtain ⟨k, hk⟩ := exists_nat_ge p
      have hZ_int : Integrable (fun z : ℂ ↦ ‖Z_pos z‖ ^ (p : ℂ).re) μ_θ := by
        simp only [Complex.ofReal_re]
        have h_norm_Z : Integrable (fun z : ℂ ↦ ‖Z_pos z‖ ^ k) μ_θ :=
          (integrable_norm_pow_poincare θ k).congr
            (hZ_ae.mono fun z hz ↦ by simp only [hz, id_eq])
        refine ((integrable_const (1 : ℝ)).add h_norm_Z).mono' (by fun_prop)
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        simp only [Pi.add_apply]
        rcases le_or_gt ‖Z_pos z‖ 1 with h1 | h1
        · linarith [Real.rpow_le_one (norm_nonneg _) h1 hp_pos.le,
            pow_nonneg (norm_nonneg (Z_pos z)) k]
        · calc
            ‖Z_pos z‖ ^ p ≤ ‖Z_pos z‖ ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le hk
            _ = ‖Z_pos z‖ ^ k := Real.rpow_natCast _ _
            _ ≤ 1 + ‖Z_pos z‖ ^ k := le_add_of_nonneg_left zero_le_one
      have hZ_closed : ∀ z : ℂ, Z_pos z ∈ closedUpperHalfPlane := fun z ↦
        mem_closedUpperHalfPlane_iff.mpr (le_of_lt (mem_upperHalfPlane_iff.mp (hZ_mem z)))
      have h1 := marchaudDerivPos_charFun_closedUpperHalfPlane (P := μ_θ) hlam hlam_nat
        hZ_meas hZ_closed hZ_int
      have h2 := marchaudDerivPos_charFun_closedUpperHalfPlane (P := Measure.dirac θ.mean)
        (Z := fun _ : ℂ ↦ θ.mean) hlam hlam_nat measurable_const
        (fun _ ↦ mem_closedUpperHalfPlane_iff.mpr
          (le_of_lt (mem_upperHalfPlane_iff.mp θ.mean_mem_upperHalfPlane)))
        (integrable_const _)
      have hdir_p : (∫ _ : ℂ, θ.mean ^ (p : ℂ) ∂(Measure.dirac θ.mean)) = θ.mean ^ (p : ℂ) := by
        rw [integral_const]; simp
      rw [hdir_p] at h2
      have hderiv_eq :
          marchaudDerivPos (p : ℂ)
            (fun t : ℝ ↦ ∫ z : ℂ, Complex.exp (-I * (t : ℂ) * Z_pos z) ∂μ_θ) =
            marchaudDerivPos (p : ℂ)
              (fun t : ℝ ↦
                ∫ _ : ℂ, Complex.exp (-I * (t : ℂ) * θ.mean) ∂(Measure.dirac θ.mean)) :=
        marchaudDerivPos_congr hchar_eq
      rw [hderiv_eq, h2] at h1
      have hI_ne : (-I : ℂ) ^ (p : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_ne_zero.mpr I_ne_zero))
      have h_int_eq : (∫ z : ℂ, z ^ (p : ℂ) ∂μ_θ) = ∫ z : ℂ, Z_pos z ^ (p : ℂ) ∂μ_θ := by
        refine integral_congr_ae ?_
        filter_upwards [hZ_ae] with z hz
        simp only [hz, id_eq]
      rw [h_int_eq]
      exact mul_left_cancel₀ hI_ne h1.symm

/-- Theorem 5.4 (ii) (`main.tex:940`, `thm:Poincare`): for `Z` distributed according to
`poincareMeasure θ`, `t > 0`, and `0 < |p| < 1`, `E[\exp(t |Z|^p)] < \infty`. -/
theorem integrable_exp_norm_cpow_poincare (θ : PoincareParam)
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp0 : 0 < |p|) (hp1 : |p| < 1) :
    Integrable (fun z : ℂ ↦ Real.exp (t * ‖z‖ ^ p)) (poincareMeasure θ : Measure ℂ) := by
  have hp_ne : p ≠ 0 := abs_pos.mp hp0
  rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
  · have hp_gt : -1 < p := by rw [abs_of_neg hp_neg] at hp1; linarith
    let q : ℝ := -p
    have hq0 : 0 < q := neg_pos.mpr hp_neg
    have hq1 : q < 1 := by dsimp [q]; linarith
    let ε : ℝ := (θ.a * θ.c - θ.b ^ 2) / (2 * θ.a)
    obtain ⟨hε, hdet'⟩ := poincareParam_half_det_pos θ
    let R : ℝ := min 1 ((ε / (2 * t)) ^ (1 / (1 - q)))
    have hR : 0 < R := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
    let C₀ : ℝ := max t (t * R ^ (-q))
    let C : ℝ := Real.exp C₀ * (θ.D * Real.exp (2 * θ.D) / Real.pi)
    rw [poincareMeasure_eq_withDensity θ,
      integrable_withDensity_iff (measurable_poincareDensity θ).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine ((integrable_poincareKernel θ.ha hdet').const_mul C).mono' (by fun_prop)
      (Eventually.of_forall fun z ↦ ?_)
    rw [ENNReal.toReal_ofReal (poincareDensity_nonneg θ z),
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (poincareDensity_nonneg θ z))]
    by_cases him : 0 < z.im
    · have him_le : z.im ≤ ‖z‖ := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
      have hnorm_p : ‖z‖ ^ p ≤ z.im ^ (-q) := by
        rw [show -q = p by dsimp [q]; ring]
        exact Real.rpow_le_rpow_of_nonpos him him_le hp_neg.le
      have hy_lin : t * z.im ^ (-q) ≤ C₀ + ε / z.im := by
        rcases le_or_gt R z.im with hyR | hyR
        · have h1 : z.im ^ (-q) ≤ R ^ (-q) :=
            Real.rpow_le_rpow_of_nonpos hR hyR (by linarith)
          have h2 : t * R ^ (-q) ≤ C₀ := le_max_right _ _
          have h3 : 0 ≤ ε / z.im := by positivity
          nlinarith
        · have hy1 : z.im ≤ 1 := hyR.le.trans (min_le_left _ _)
          have hy_pow : z.im ^ (1 - q) ≤ ε / (2 * t) := by
            have h1 : z.im ≤ (ε / (2 * t)) ^ (1 / (1 - q)) := hyR.le.trans (min_le_right _ _)
            have h2 := Real.rpow_le_rpow him.le h1 (by linarith : 0 ≤ 1 - q)
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 1 - q ≠ 0),
              Real.rpow_one] at h2
            exact h2
          have h_split : z.im ^ (-q) = z.im ^ (1 - q) * z.im⁻¹ := by
            rw [← Real.rpow_neg_one z.im, ← Real.rpow_add him]
            congr 1; ring
          have hC₀_nn : 0 ≤ C₀ := (le_max_left _ _).trans' ht.le
          have h_mul : t * z.im ^ (-q) ≤ ε / z.im := by
            rw [h_split, ← mul_assoc, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr him.le)
            rw [le_div_iff₀ (by positivity)] at hy_pow
            linarith
          linarith
      rw [poincareDensity_def, poincareKernel_def, poincareKernel_def]
      dsimp [C]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h him)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h him))]
      have hexp_bound :
          Real.exp (t * ‖z‖ ^ p) *
              Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im) ≤
            Real.exp C₀ *
              Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h_alg :
            -(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im =
              -(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im + ε / z.im := by
          field_simp [him.ne']; ring
        nlinarith
      calc
        Real.exp (t * ‖z‖ ^ p) *
            ((θ.D * Real.exp (2 * θ.D) / Real.pi) *
              (Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im) / z.im ^ 2))
            = (θ.D * Real.exp (2 * θ.D) / Real.pi) *
                ((Real.exp (t * ‖z‖ ^ p) *
                  Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im)) /
                    z.im ^ 2) := by ring
        _ ≤ (θ.D * Real.exp (2 * θ.D) / Real.pi) *
              ((Real.exp C₀ *
                Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im)) /
                  z.im ^ 2) := by
              gcongr
              have := θ.D_pos; positivity
        _ = Real.exp C₀ * (θ.D * Real.exp (2 * θ.D) / Real.pi) *
              (Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im) /
                z.im ^ 2) := by ring
    · simp only [poincareDensity_eq_zero_of_im_nonpos θ (not_lt.mp him), mul_zero]
      rw [poincareKernel_def]; simp [him]
  · rw [abs_of_pos hp_pos] at hp1
    obtain ⟨t₀, ht₀, hexp⟩ := integrable_exp_norm_poincare θ
    let R : ℝ := max 1 ((t / t₀) ^ (1 / (1 - p)))
    have hR : 1 ≤ R := le_max_left _ _
    refine (hexp.const_mul (Real.exp (t * R ^ p))).mono' (by fun_prop)
      (Eventually.of_forall fun z ↦ ?_)
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rcases le_or_gt ‖z‖ R with hzR | hzR
    · have h1 : ‖z‖ ^ p ≤ R ^ p := Real.rpow_le_rpow (norm_nonneg _) hzR hp_pos.le
      have h2 : 0 ≤ t₀ * ‖z‖ := by positivity
      nlinarith
    · have hz1 : 1 ≤ ‖z‖ := hR.trans hzR.le
      have hz_pow : t / t₀ ≤ ‖z‖ ^ (1 - p) := by
        have h1 : (t / t₀) ^ (1 / (1 - p)) ≤ ‖z‖ := (le_max_right _ _).trans hzR.le
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ 1 - p)
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 1 - p ≠ 0),
          Real.rpow_one] at h2
        exact h2
      have h_split : ‖z‖ ^ p * ‖z‖ ^ (1 - p) = ‖z‖ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hz1)]
        simp
      have h_mul : t * ‖z‖ ^ p ≤ t₀ * ‖z‖ := by
        rw [div_le_iff₀ ht₀] at hz_pow
        calc
          t * ‖z‖ ^ p ≤ (‖z‖ ^ (1 - p) * t₀) * ‖z‖ ^ p :=
            mul_le_mul_of_nonneg_right hz_pow (Real.rpow_nonneg (norm_nonneg _) _)
          _ = t₀ * (‖z‖ ^ p * ‖z‖ ^ (1 - p)) := by ring
          _ = t₀ * ‖z‖ := by rw [h_split]
      have h3 : 0 ≤ t * R ^ p := by positivity
      linarith

private lemma poincare_taylor_exp_cpow (θ : PoincareParam) {p : ℝ} (hp_ne : p ≠ 0)
    {c : ℂ} (hc : ‖c‖ = 1) {r : ℝ} (hr : 0 < r)
    (hexp_r : Integrable (fun z : ℂ ↦ Real.exp ((r + 1) * ‖z‖ ^ p))
      (poincareMeasure θ : Measure ℂ))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) r) :
    (∫ z : ℂ, Complex.exp (c * (u : ℂ) * z ^ (p : ℂ)) ∂(poincareMeasure θ : Measure ℂ)) =
      Complex.exp (c * (u : ℂ) * θ.mean ^ (p : ℂ)) := by
  let μ_θ : Measure ℂ := (poincareMeasure θ : Measure ℂ)
  have hμ_prob : IsProbabilityMeasure μ_θ := by dsimp [μ_θ]; infer_instance
  let f : ℕ → ℂ → ℂ := fun k z ↦
      ((c * (u : ℂ) * z ^ (p : ℂ)) ^ k) / (Nat.factorial k : ℂ)
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦
    (((measurable_cpow_ofReal_app hp_ne).const_mul (c * (u : ℂ))).pow_const k).div_const _
  have h_norm_le : ∀ (k : ℕ) (z : ℂ),
      ‖f k z‖ ≤ ((r + 1) * ‖z‖ ^ p) ^ k / (Nat.factorial k : ℝ) := by
    intro k z
    dsimp [f]
    rw [norm_div, norm_pow, norm_mul, norm_mul, hc, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1, Complex.norm_natCast]
    have hzp : ‖z ^ (p : ℂ)‖ ≤ ‖z‖ ^ p := (norm_cpow_ofReal hp_ne).le
    have hu_le : u ≤ r + 1 := by linarith [hu.2]
    have hmul_le : u * ‖z ^ (p : ℂ)‖ ≤ (r + 1) * ‖z‖ ^ p :=
      mul_le_mul hu_le hzp (norm_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hu.1 (norm_nonneg _)) hmul_le k) (by positivity)
  have hf_int : ∀ k : ℕ, Integrable (f k) μ_θ := fun k ↦
    hexp_r.mono' (hf_meas k).aestronglyMeasurable (Eventually.of_forall fun z ↦
      (h_norm_le k z).trans
        (Real.pow_div_factorial_le_exp ((r + 1) * ‖z‖ ^ p) (by positivity) k))
  have hdom_meas : ∀ k : ℕ,
      Measurable (fun z : ℂ ↦ ((r + 1) * ‖z‖ ^ p) ^ k / (Nat.factorial k : ℝ)) := fun k ↦
    (((continuous_norm.measurable.pow_const p).const_mul (r + 1)).pow_const k).div_const _
  have hdom_int : ∀ k : ℕ,
      Integrable (fun z : ℂ ↦ ((r + 1) * ‖z‖ ^ p) ^ k / (Nat.factorial k : ℝ)) μ_θ := fun k ↦
    hexp_r.mono' (hdom_meas k).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      simp only [Real.norm_of_nonneg (by positivity :
        0 ≤ ((r + 1) * ‖z‖ ^ p) ^ k / (Nat.factorial k : ℝ))]
      exact Real.pow_div_factorial_le_exp ((r + 1) * ‖z‖ ^ p) (by positivity) k)
  have hdom_tsum :
      (∑' k : ℕ, ∫⁻ z : ℂ, ‖((r + 1) * ‖z‖ ^ p) ^ k / (Nat.factorial k : ℝ)‖ₑ ∂μ_θ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun k : ℕ ↦ (hdom_meas k).eNorm.aemeasurable)]
    have h_bound_tsum :
        (∫⁻ z : ℂ, ∑' k : ℕ, ‖((r + 1) * ‖z‖ ^ p) ^ k / (Nat.factorial k : ℝ)‖ₑ ∂μ_θ) ≤
          ∫⁻ z : ℂ, ‖Real.exp ((r + 1) * ‖z‖ ^ p)‖ₑ ∂μ_θ := by
      refine lintegral_mono fun z ↦ ?_
      have h_nn : ∀ k : ℕ, 0 ≤ ((r + 1) * ‖z‖ ^ p) ^ k / (Nat.factorial k : ℝ) :=
        fun _ ↦ by positivity
      simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_nn _),
        abs_of_nonneg (Real.exp_pos _).le]
      rw [← ENNReal.ofReal_tsum_of_nonneg h_nn (Real.summable_pow_div_factorial _)]
      exact ENNReal.ofReal_le_ofReal
        ((Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp
          ((r + 1) * ‖z‖ ^ p)).tsum_eq.le)
    exact ne_of_lt (h_bound_tsum.trans_lt hexp_r.2)
  have h_enorm_ne_top : (∑' k : ℕ, ∫⁻ z : ℂ, ‖f k z‖ₑ ∂μ_θ) ≠ ⊤ :=
    summable_enorm_integral_of_dom hf_meas hdom_meas (fun _ _ ↦ by positivity) h_norm_le
      hdom_int hdom_tsum
  have h_hasSum : ∀ z : ℂ, HasSum (fun k : ℕ ↦ f k z)
      (Complex.exp (c * (u : ℂ) * z ^ (p : ℂ))) := fun z ↦ by
    simpa [f, Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp (c * (u : ℂ) * z ^ (p : ℂ))
  rw [← integral_congr_ae (Eventually.of_forall fun z ↦ (h_hasSum z).tsum_eq),
    integral_tsum (fun k ↦ (hf_int k).aestronglyMeasurable) h_enorm_ne_top]
  have h_term_eq : ∀ k : ℕ,
      (∫ z : ℂ, f k z ∂μ_θ) =
        ((c * (u : ℂ) * θ.mean ^ (p : ℂ)) ^ k) / (Nat.factorial k : ℂ) := by
    intro k
    dsimp [f]
    rw [integral_div]
    congr 1
    simp_rw [mul_pow]
    rw [integral_const_mul]
    congr 1
    rcases k with _ | k
    · simp
    · have hkp : (((k + 1 : ℕ) : ℝ) * p) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hp_ne
      have h_ae_pow :
          (fun z : ℂ ↦ (z ^ (p : ℂ)) ^ (k + 1)) =ᵐ[μ_θ]
            fun z : ℂ ↦ z ^ (((((k + 1 : ℕ) : ℝ) * p : ℝ) : ℂ)) := by
        filter_upwards [ae_mem_upperHalfPlane_poincare θ] with z _
        exact (cpow_ofReal_mul_nat (z := z) p (k + 1)).symm
      rw [integral_congr_ae h_ae_pow, expect_cpow_poincare θ hkp,
        cpow_ofReal_mul_nat (z := θ.mean) p (k + 1)]
  simp_rw [h_term_eq]
  simpa [Complex.exp_eq_exp_ℂ] using
    (NormedSpace.expSeries_div_hasSum_exp (c * (u : ℂ) * θ.mean ^ (p : ℂ))).tsum_eq

private lemma poincare_char_neg_cpow (θ : PoincareParam) {p : ℝ} (hp0 : 0 < |p|)
    (hp1 : |p| ≤ 1) (hp_one : p ≠ 1) {u : ℝ} (hu : 0 ≤ u) :
    (∫ z : ℂ, Complex.exp (-I * (u : ℂ) * z ^ (p : ℂ)) ∂(poincareMeasure θ : Measure ℂ)) =
      Complex.exp (-I * (u : ℂ) * θ.mean ^ (p : ℂ)) := by
  let μ_θ : Measure ℂ := (poincareMeasure θ : Measure ℂ)
  have hμ_prob : IsProbabilityMeasure μ_θ := by dsimp [μ_θ]; infer_instance
  have hp_ne : p ≠ 0 := abs_pos.mp hp0
  rcases lt_or_eq_of_le hp1 with hp1_lt | hp1_eq
  · exact poincare_taylor_exp_cpow θ hp_ne (by simp : ‖-I‖ = 1) (by linarith : 0 < u + 1)
      (integrable_exp_norm_cpow_poincare θ (by positivity) hp0 hp1_lt) ⟨hu, by linarith⟩
  · rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hp1_eq with rfl | rfl
    · exact False.elim (hp_one rfl)
    · -- `p = -1`: step-by-step Taylor continuation along `[0, ∞)`
      let ε : ℝ := (θ.a * θ.c - θ.b ^ 2) / (2 * θ.a)
      obtain ⟨hε, hdet'⟩ := poincareParam_half_det_pos θ
      have h_exp_im_inv : Integrable (fun z : ℂ ↦ Real.exp (ε * ‖z‖ ^ (-1 : ℝ))) μ_θ := by
        dsimp [μ_θ]
        rw [poincareMeasure_eq_withDensity θ,
          integrable_withDensity_iff (measurable_poincareDensity θ).ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        let C : ℝ := θ.D * Real.exp (2 * θ.D) / Real.pi
        refine ((integrable_poincareKernel θ.ha hdet').const_mul C).mono' (by fun_prop)
          (Eventually.of_forall fun z ↦ ?_)
        rw [ENNReal.toReal_ofReal (poincareDensity_nonneg θ z),
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (poincareDensity_nonneg θ z))]
        by_cases him : 0 < z.im
        · have him_le : z.im ≤ ‖z‖ := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
          have hnorm_inv : ‖z‖ ^ (-1 : ℝ) ≤ z.im⁻¹ := by
            rw [Real.rpow_neg_one]; exact inv_anti₀ him him_le
          rw [poincareDensity_def, poincareKernel_def, poincareKernel_def]
          dsimp [C]
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h him)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h him))]
          have hexp_bound :
              Real.exp (ε * ‖z‖ ^ (-1 : ℝ)) *
                  Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im) ≤
                Real.exp
                  (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h_alg :
                -(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im =
                  -(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im + ε / z.im := by
              field_simp [him.ne']; ring
            nlinarith [show ε * z.im⁻¹ = ε / z.im from div_eq_mul_inv ε z.im]
          calc
            Real.exp (ε * ‖z‖ ^ (-1 : ℝ)) *
                ((θ.D * Real.exp (2 * θ.D) / Real.pi) *
                  (Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im) /
                    z.im ^ 2))
                = (θ.D * Real.exp (2 * θ.D) / Real.pi) *
                    ((Real.exp (ε * ‖z‖ ^ (-1 : ℝ)) *
                      Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im)) /
                        z.im ^ 2) := by ring
            _ ≤ (θ.D * Real.exp (2 * θ.D) / Real.pi) *
                  (Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im) /
                    z.im ^ 2) := by
                  gcongr
                  have := θ.D_pos; positivity
        · simp only [poincareDensity_eq_zero_of_im_nonpos θ (not_lt.mp him), mul_zero]
          rw [poincareKernel_def]; simp [him]
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
      let Z_pos : ℂ → ℂ := fun z ↦ if 0 < z.im then z else I
      have hZ_meas : Measurable Z_pos :=
        Measurable.ite (measurableSet_lt measurable_const Complex.continuous_im.measurable)
          measurable_id measurable_const
      have hZ_mem : ∀ z : ℂ, Z_pos z ∈ upperHalfPlane := fun z ↦ by
        dsimp [Z_pos]; split_ifs with h
        · exact mem_upperHalfPlane_iff.mpr h
        · rw [mem_upperHalfPlane_iff]; simp
      have hZ_ae : Z_pos =ᵐ[μ_θ] id := by
        filter_upwards [ae_mem_upperHalfPlane_poincare θ] with z hz
        simp [Z_pos, mem_upperHalfPlane_iff.mp hz]
      let F : ℝ → ℂ := fun t ↦
        ∫ z : ℂ, Complex.exp (-I * (t : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)) ∂μ_θ
      let G : ℝ → ℂ := fun t ↦ Complex.exp (-I * (t : ℂ) * θ.mean ^ ((-1 : ℝ) : ℂ))
      let Dk : ℕ → ℝ → ℂ := fun k t ↦
        ∫ z : ℂ, (-I * Z_pos z ^ ((-1 : ℝ) : ℂ)) ^ k *
          Complex.exp (-I * (t : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)) ∂μ_θ
      have hcpow_meas : Measurable (fun z : ℂ ↦ Z_pos z ^ ((-1 : ℝ) : ℂ)) :=
        (measurable_cpow_ofReal_app (by norm_num : (-1 : ℝ) ≠ 0)).comp hZ_meas
      have h_im_int : ∀ j : ℕ, Integrable (fun z : ℂ ↦ (Z_pos z).im ^ (-(j : ℝ))) μ_θ := by
        intro j
        rcases j with _ | j
        · simp [integrable_const (1 : ℝ)]
        · refine (integrable_im_rpow_neg_poincare θ (Nat.cast_pos.mpr (Nat.succ_pos j))).congr ?_
          filter_upwards [hZ_ae] with z hz
          simp only [hz, id_eq]
      have h_bound_j : ∀ (j : ℕ) {s : ℝ}, 0 < s → ∀ z : ℂ,
          ‖(-I * Z_pos z ^ ((-1 : ℝ) : ℂ)) ^ j *
            Complex.exp (-I * (s : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ))‖ ≤
            (Z_pos z).im ^ (-(j : ℝ)) := by
        intro j s hs z
        rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
        have hexp_le :
            Real.exp ((-I * (s : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)).re) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hre : (-I * (s : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)).re =
              s * (Z_pos z ^ ((-1 : ℝ) : ℂ)).im := by simp [Complex.mul_re]
          rw [hre]
          exact mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_lt (mem_lowerHalfPlane_iff.mp
            (cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane (hZ_mem z) le_rfl (by norm_num))))
        have him_pos : 0 < (Z_pos z).im := mem_upperHalfPlane_iff.mp (hZ_mem z)
        have him_le : (Z_pos z).im ≤ ‖Z_pos z‖ :=
          (le_abs_self _).trans (Complex.abs_im_le_norm _)
        have hpow_le : ‖Z_pos z ^ ((-1 : ℝ) : ℂ)‖ ^ j ≤ (Z_pos z).im ^ (-(j : ℝ)) := by
          rw [norm_cpow_ofReal (by norm_num : (-1 : ℝ) ≠ 0), ← Real.rpow_natCast,
            ← Real.rpow_mul (norm_nonneg _), neg_one_mul]
          exact Real.rpow_le_rpow_of_nonpos him_pos him_le (neg_nonpos.mpr (Nat.cast_nonneg j))
        exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) j) hexp_le).trans hpow_le
      have hDk_deriv : ∀ (k : ℕ) {t : ℝ}, 0 < t → HasDerivAt (Dk k) (Dk (k + 1) t) t := by
        intro k t ht
        have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := μ_θ) (x₀ := t)
          (F := fun s z ↦ (-I * Z_pos z ^ ((-1 : ℝ) : ℂ)) ^ k *
            Complex.exp (-I * (s : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)))
          (F' := fun s z ↦ (-I * Z_pos z ^ ((-1 : ℝ) : ℂ)) ^ (k + 1) *
            Complex.exp (-I * (s : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)))
          (s := Ioi (0 : ℝ)) (isOpen_Ioi.mem_nhds ht)
          (Eventually.of_forall fun s ↦
            ((hcpow_meas.const_mul (-I)).pow_const k |>.mul
              (Complex.measurable_exp.comp
                (hcpow_meas.const_mul (-I * (s : ℂ))))).aestronglyMeasurable)
          ((h_im_int k).mono'
            ((hcpow_meas.const_mul (-I)).pow_const k |>.mul
              (Complex.measurable_exp.comp
                (hcpow_meas.const_mul (-I * (t : ℂ))))).aestronglyMeasurable
            (Eventually.of_forall fun z ↦ h_bound_j k ht z))
          ((hcpow_meas.const_mul (-I)).pow_const (k + 1) |>.mul
            (Complex.measurable_exp.comp
              (hcpow_meas.const_mul (-I * (t : ℂ))))).aestronglyMeasurable
          (Eventually.of_forall fun z s (hs : 0 < s) ↦ h_bound_j (k + 1) hs z)
          (h_im_int (k + 1))
          (Eventually.of_forall fun z s _ ↦ by
            have hlin : HasDerivAt
                (fun r : ℝ ↦ -I * (r : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ))
                (-I * Z_pos z ^ ((-1 : ℝ) : ℂ)) s := by
              have h0 : HasDerivAt (fun r : ℝ ↦ (-I * Z_pos z ^ ((-1 : ℝ) : ℂ)) * (r : ℂ))
                  (-I * Z_pos z ^ ((-1 : ℝ) : ℂ)) s := by
                simpa using
                  (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
                    (-I * Z_pos z ^ ((-1 : ℝ) : ℂ))
              exact h0.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by ring)
            refine (hlin.cexp.const_mul ((-I * Z_pos z ^ ((-1 : ℝ) : ℂ)) ^ k)).congr_deriv ?_
            rw [pow_succ]; ring)
        exact h1.2
      have hDk_iter : ∀ (k : ℕ) {t : ℝ}, 0 < t → iteratedDeriv k F t = Dk k t := by
        intro k
        induction k with
        | zero => intro t _; simp [iteratedDeriv_zero, F, Dk]
        | succ k ih =>
            intro t ht
            rw [iteratedDeriv_succ]
            have hev : iteratedDeriv k F =ᶠ[𝓝 t] Dk k :=
              Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s (hs : 0 < s) ↦ ih hs
            rw [hev.deriv_eq, (hDk_deriv k ht).deriv]
      have hF_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioi (0 : ℝ)) := by
        refine contDiffOn_of_differentiableOn_deriv fun k _ t (ht : 0 < t) ↦ ?_
        have hev : iteratedDerivWithin k F (Ioi (0 : ℝ)) =ᶠ[𝓝 t] Dk k := by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
          rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hs, hDk_iter k hs]
        exact ((hDk_deriv k ht).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
      have hG_iter : ∀ k : ℕ, iteratedDeriv k G =
          fun t : ℝ ↦ (-I * θ.mean ^ ((-1 : ℝ) : ℂ)) ^ k * G t := by
        intro k; induction k with
        | zero => ext t; simp [G]
        | succ k ih =>
            ext t; rw [iteratedDeriv_succ, ih]
            have hd : HasDerivAt
                (fun s : ℝ ↦ (-I * θ.mean ^ ((-1 : ℝ) : ℂ)) ^ k * G s)
                ((-I * θ.mean ^ ((-1 : ℝ) : ℂ)) ^ (k + 1) * G t) t := by
              have h1 : HasDerivAt
                  (fun s : ℝ ↦ -I * (s : ℂ) * θ.mean ^ ((-1 : ℝ) : ℂ))
                  (-I * θ.mean ^ ((-1 : ℝ) : ℂ)) t := by
                have h0 : HasDerivAt (fun s : ℝ ↦ (-I * θ.mean ^ ((-1 : ℝ) : ℂ)) * (s : ℂ))
                    (-I * θ.mean ^ ((-1 : ℝ) : ℂ)) t := by
                  simpa using
                    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
                      (-I * θ.mean ^ ((-1 : ℝ) : ℂ))
                exact h0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)
              refine (h1.cexp.const_mul ((-I * θ.mean ^ ((-1 : ℝ) : ℂ)) ^ k)).congr_deriv ?_
              rw [pow_succ]; ring
            exact hd.deriv
      have h_step_inv : ∀ {u₀ v : ℝ}, 0 ≤ u₀ → u₀ ≤ v → v ≤ u₀ + δ →
          (∀ t ∈ Icc (0 : ℝ) u₀, F t = G t) → F v = G v := by
        intro u₀ v hu₀ huv hv_le h_prev
        rcases eq_or_lt_of_le huv with rfl | huv_lt
        · exact h_prev u₀ ⟨hu₀, le_rfl⟩
        let Δ : ℝ := v - u₀
        have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr huv
        have hΔε : Δ ≤ ε :=
          (sub_le_iff_le_add'.mpr hv_le).trans ((min_le_left _ _).trans (by linarith))
        have hΔ_half : Δ ≤ 1 / 2 :=
          (sub_le_iff_le_add'.mpr hv_le).trans (min_le_right _ _)
        let g : ℕ → ℂ → ℂ := fun k z ↦
          Complex.exp (-I * (u₀ : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)) *
            (((-I * (Δ : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)) ^ k) / (Nat.factorial k : ℂ))
        have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
          (Complex.measurable_exp.comp (hcpow_meas.const_mul (-I * (u₀ : ℂ)))).mul
            (((hcpow_meas.const_mul (-I * (Δ : ℂ))).pow_const k).div_const _)
        let dom_k : ℕ → ℂ → ℝ := fun k z ↦
          if 0 < z.im then (ε * ‖z‖ ^ (-1 : ℝ)) ^ k / (Nat.factorial k : ℝ)
          else (1 / 2 : ℝ) ^ k
        have hdom_k_meas : ∀ k : ℕ, Measurable (dom_k k) := fun k ↦
          Measurable.ite (measurableSet_lt measurable_const Complex.continuous_im.measurable)
            ((((continuous_norm.measurable.pow_const (-1 : ℝ)).const_mul ε).pow_const
              k).div_const _)
            measurable_const
        have h_norm_g_k : ∀ (k : ℕ) (z : ℂ), ‖g k z‖ ≤ dom_k k z := by
          intro k z
          dsimp [g, dom_k]
          have hexp0 : ‖Complex.exp (-I * (u₀ : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ))‖ ≤ 1 := by
            rw [Complex.norm_exp, Real.exp_le_one_iff]
            have hre : (-I * (u₀ : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)).re =
                u₀ * (Z_pos z ^ ((-1 : ℝ) : ℂ)).im := by simp [Complex.mul_re]
            rw [hre]
            exact mul_nonpos_of_nonneg_of_nonpos hu₀ (le_of_lt (mem_lowerHalfPlane_iff.mp
              (cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane (hZ_mem z) le_rfl (by norm_num))))
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) hexp0).trans ?_
          rw [norm_div, norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ0, Complex.norm_natCast,
            norm_cpow_ofReal (by norm_num : (-1 : ℝ) ≠ 0)]
          split_ifs with hz_uhp
          · have hZ_eq : Z_pos z = z := by simp [Z_pos, hz_uhp]
            rw [hZ_eq]; gcongr
          · have hZ_eq : Z_pos z = I := by simp [Z_pos, hz_uhp]
            rw [hZ_eq, Complex.norm_I, Real.one_rpow, mul_one]
            have hk1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) :=
              Nat.one_le_cast.mpr (Nat.factorial_pos k)
            calc
              Δ ^ k / (Nat.factorial k : ℝ) ≤ (1 / 2 : ℝ) ^ k / 1 :=
                div_le_div₀ (by positivity) (pow_le_pow_left₀ hΔ0 hΔ_half k) zero_lt_one hk1
              _ = (1 / 2 : ℝ) ^ k := div_one _
        have hdom_k_nn : ∀ (k : ℕ) (z : ℂ), 0 ≤ dom_k k z :=
          fun k z ↦ by dsimp [dom_k]; split_ifs <;> positivity
        have hdom_k_int : ∀ k : ℕ, Integrable (dom_k k) μ_θ := by
          intro k
          refine ((h_exp_im_inv.add (integrable_const ((1 / 2 : ℝ) ^ k))).mono'
            (hdom_k_meas k).aestronglyMeasurable
            (Eventually.of_forall fun z ↦ ?_))
          rw [Real.norm_of_nonneg (hdom_k_nn k z)]
          dsimp [dom_k]; split_ifs
          · exact le_add_of_le_of_nonneg
              (Real.pow_div_factorial_le_exp (ε * ‖z‖ ^ (-1 : ℝ)) (by positivity) k)
              (by positivity)
          · exact le_add_of_nonneg_of_le (Real.exp_pos _).le le_rfl
        have hg_int : ∀ k : ℕ, Integrable (g k) μ_θ := fun k ↦
          (hdom_k_int k).mono' (hg_meas k).aestronglyMeasurable
            (Eventually.of_forall fun z ↦ h_norm_g_k k z)
        have hdom_k_tsum : (∑' k : ℕ, ∫⁻ z : ℂ, ‖dom_k k z‖ₑ ∂μ_θ) ≠ ⊤ := by
          rw [← lintegral_tsum (fun k ↦ (hdom_k_meas k).eNorm.aemeasurable)]
          have h_bound_tsum :
              (∫⁻ z : ℂ, ∑' k : ℕ, ‖dom_k k z‖ₑ ∂μ_θ) ≤
                ∫⁻ z : ℂ, ‖Real.exp (ε * ‖z‖ ^ (-1 : ℝ)) + 2‖ₑ ∂μ_θ := by
            refine lintegral_mono fun z ↦ ?_
            simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hdom_k_nn _ z)]
            have h_summ_z : Summable (fun k : ℕ ↦ dom_k k z) := by
              dsimp [dom_k]; split_ifs
              · exact Real.summable_pow_div_factorial _
              · exact summable_geometric_two
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hdom_k_nn k z) h_summ_z,
              abs_of_nonneg (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp [dom_k]; split_ifs
            · have h_exp := (Real.exp_eq_exp_ℝ ▸
                NormedSpace.expSeries_div_hasSum_exp (ε * ‖z‖ ^ (-1 : ℝ))).tsum_eq
              linarith
            · rw [tsum_geometric_two]; linarith [Real.exp_pos (ε * ‖z‖ ^ (-1 : ℝ))]
          exact ne_of_lt (h_bound_tsum.trans_lt (h_exp_im_inv.add (integrable_const (2 : ℝ))).2)
        have h_enorm_ne_top : (∑' k : ℕ, ∫⁻ z : ℂ, ‖g k z‖ₑ ∂μ_θ) ≠ ⊤ :=
          summable_enorm_integral_of_dom hg_meas hdom_k_meas hdom_k_nn h_norm_g_k
            hdom_k_int hdom_k_tsum
        have h_hasSum : ∀ z : ℂ, HasSum (fun k : ℕ ↦ g k z)
            (Complex.exp (-I * (v : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ))) := by
          intro z
          have hexp_split :
              Complex.exp (-I * (v : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)) =
                Complex.exp (-I * (u₀ : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)) *
                  Complex.exp (-I * (Δ : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; dsimp [Δ]; push_cast; ring
          rw [hexp_split]
          have h0 := (NormedSpace.expSeries_div_hasSum_exp
            (-I * (Δ : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ))).const_mul
            (Complex.exp (-I * (u₀ : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ)))
          rw [← Complex.exp_eq_exp_ℂ] at h0
          simpa [HasSum, g, Finset.mul_sum] using h0
        have h_term_inv : ∀ k : ℕ,
            (∫ z : ℂ, g k z ∂μ_θ) =
              G u₀ * (((-I * (Δ : ℂ) * θ.mean ^ ((-1 : ℝ) : ℂ)) ^ k) /
                (Nat.factorial k : ℂ)) := by
          intro k
          have h_alg :
              (fun z : ℂ ↦ g k z) = fun z : ℂ ↦
                (((Δ : ℂ) ^ k) / (Nat.factorial k : ℂ)) *
                  ((-I * Z_pos z ^ ((-1 : ℝ) : ℂ)) ^ k *
                    Complex.exp (-I * (u₀ : ℂ) * Z_pos z ^ ((-1 : ℝ) : ℂ))) := by
            ext z; dsimp [g]; push_cast; ring
          rw [h_alg, integral_const_mul]
          change (((Δ : ℂ) ^ k) / (Nat.factorial k : ℂ)) * Dk k u₀ = _
          have hDk_eq : Dk k u₀ = (-I * θ.mean ^ ((-1 : ℝ) : ℂ)) ^ k * G u₀ := by
            rcases eq_or_lt_of_le hu₀ with rfl | hu₀_pos
            · dsimp [Dk, G]
              simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
              rcases k with _ | k
              · simp
              · simp_rw [mul_pow]
                rw [integral_const_mul]
                congr 1
                have h_ae_pow :
                    (fun z : ℂ ↦ (Z_pos z ^ ((-1 : ℝ) : ℂ)) ^ (k + 1)) =ᵐ[μ_θ]
                      fun z : ℂ ↦ z ^ (((((k + 1 : ℕ) : ℝ) * (-1 : ℝ) : ℝ) : ℂ)) := by
                  filter_upwards [hZ_ae] with z hz
                  simp only [hz, id_eq]
                  exact (cpow_ofReal_mul_nat (z := z) (-1) (k + 1)).symm
                have hkp : (((k + 1 : ℕ) : ℝ) * (-1 : ℝ)) ≠ 0 :=
                  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) (by norm_num)
                rw [integral_congr_ae h_ae_pow, expect_cpow_poincare θ hkp,
                  cpow_ofReal_mul_nat (z := θ.mean) (-1) (k + 1)]
            · rw [← hDk_iter k hu₀_pos]
              have h_eq_within :
                  iteratedDerivWithin k F (Ioc 0 u₀) u₀ =
                    iteratedDerivWithin k G (Ioc 0 u₀) u₀ :=
                iteratedDerivWithin_congr
                  (fun t (ht : t ∈ Ioc 0 u₀) ↦ h_prev t ⟨ht.1.le, ht.2⟩)
                  ⟨hu₀_pos, le_rfl⟩
              have hF_at : ContDiffAt ℝ k F u₀ :=
                (hF_contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
                  (isOpen_Ioi.mem_nhds hu₀_pos)
              have hG_at : ContDiffAt ℝ k G u₀ := by
                have hlin : ContDiff ℝ (⊤ : ℕ∞)
                    (fun t : ℝ ↦ (-I * θ.mean ^ ((-1 : ℝ) : ℂ)) * Complex.ofRealCLM t) :=
                  contDiff_const.mul Complex.ofRealCLM.contDiff
                have hexp : ContDiff ℝ (⊤ : ℕ∞) G := by
                  have hG_eq : G = fun t : ℝ ↦
                      Complex.exp ((-I * θ.mean ^ ((-1 : ℝ) : ℂ)) * Complex.ofRealCLM t) := by
                    ext t; dsimp [G, Complex.ofRealCLM]; ring_nf
                  rw [hG_eq]
                  exact hlin.cexp
                exact (hexp.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
              rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc (0 : ℝ) u₀) hF_at
                    ⟨hu₀_pos, le_rfl⟩,
                  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc (0 : ℝ) u₀) hG_at
                    ⟨hu₀_pos, le_rfl⟩] at h_eq_within
              rw [h_eq_within, hG_iter k]
          rw [hDk_eq]; ring
        change F v = G v
        dsimp [F]
        rw [← integral_congr_ae (Eventually.of_forall fun z ↦ (h_hasSum z).tsum_eq),
          integral_tsum (fun k ↦ (hg_meas k).aestronglyMeasurable) h_enorm_ne_top]
        simp_rw [h_term_inv, tsum_mul_left]
        have h_sum_G :
            (∑' k : ℕ, ((-I * (Δ : ℂ) * θ.mean ^ ((-1 : ℝ) : ℂ)) ^ k) /
              (Nat.factorial k : ℂ)) =
              Complex.exp (-I * (Δ : ℂ) * θ.mean ^ ((-1 : ℝ) : ℂ)) := by
          simpa [Complex.exp_eq_exp_ℂ] using
            (NormedSpace.expSeries_div_hasSum_exp
              (-I * (Δ : ℂ) * θ.mean ^ ((-1 : ℝ) : ℂ))).tsum_eq
        rw [h_sum_G]
        dsimp [G]
        rw [← Complex.exp_add]; congr 1; dsimp [Δ]; push_cast; ring
      have h_ind : ∀ (m : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) ((m : ℝ) * δ) → F t = G t := by
        intro m
        induction m with
        | zero =>
            intro t ht
            simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff] at ht
            subst ht
            dsimp [F, G]; simp
        | succ m ih =>
            intro t ht
            rcases le_or_gt t ((m : ℝ) * δ) with hle | hgt
            · exact ih t ⟨ht.1, hle⟩
            · refine h_step_inv (by positivity) hgt.le ?_ ih
              have hsucc : (((m + 1 : ℕ) : ℝ) * δ) = (m : ℝ) * δ + δ := by push_cast; ring
              linarith [ht.2]
      have h_lhs_ae :
          (∫ z : ℂ, Complex.exp (-I * (u : ℂ) * z ^ ((-1 : ℝ) : ℂ)) ∂μ_θ) = F u := by
        refine integral_congr_ae ?_
        filter_upwards [hZ_ae] with z hz
        simp only [hz, id_eq]
      rw [h_lhs_ae]
      let m : ℕ := Nat.floor (u / δ) + 1
      refine h_ind m u ⟨hu, ?_⟩
      have hfloor : u / δ ≤ (m : ℝ) := by
        dsimp [m]; push_cast; exact (Nat.lt_floor_add_one (u / δ)).le
      rwa [div_le_iff₀ hδ] at hfloor

/-- Theorem 5.4 (iii) (`main.tex:941-944`, `eq:poincare-unbiased`): for `n \ge 2`, `0 < |p| \le 1`,
and i.i.d. random variables `Z_1, \dots, Z_n` distributed according to `poincareMeasure θ`,
`E\left[\left(\frac{1}{n} \sum_{j=1}^n Z_j^p\right)^{1/p}\right] = -\frac{b}{a} + \frac{D}{a} i`. -/
theorem expect_powerMean_poincare
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (θ : PoincareParam) {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < |p|) (hp1 : |p| ≤ 1)
    {Z : Fin n → Ω → ℂ} (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_law : ∀ j : Fin n,
      Measure.map (Z j) P = (poincareMeasure θ : Measure ℂ)) :
    ∫ ω, complexPowerMean p (fun j ↦ Z j ω) ∂P = θ.mean := by
  let μ_θ : Measure ℂ := (poincareMeasure θ : Measure ℂ)
  have hμ_prob : IsProbabilityMeasure μ_θ := by dsimp [μ_θ]; infer_instance
  have hp_ne : p ≠ 0 := abs_pos.mp hp0
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h_atom : ∀ z : ℂ, μ_θ {z} = 0 := fun z ↦ by
    rw [poincareMeasure_apply θ (measurableSet_singleton z),
      setLIntegral_measure_zero _ _ (measure_singleton z)]
  have hZ_meas : ∀ j : Fin n, AEMeasurable (Z j) P := fun j ↦ by
    by_contra h
    obtain rfl | hP := eq_or_ne P 0
    · have h0 := hZ_law j
      rw [Measure.map_zero] at h0
      exact IsProbabilityMeasure.ne_zero μ_θ h0.symm
    · have hdir := Measure.map_of_not_aemeasurable_of_ne_zero h hP
      rw [hZ_law j] at hdir
      obtain ⟨x, hx⟩ : ∃ x : ℂ, μ_θ = Measure.dirac x := ⟨_, hdir⟩
      have h1 := congrArg (fun m : Measure ℂ ↦ m {x}) hx
      simp [h_atom x] at h1
  -- Direct linearity when `p = 1`
  by_cases hp_one : p = 1
  · subst hp_one
    have hZ_int : ∀ j : Fin n, Integrable (Z j) P := fun j ↦ by
      change Integrable ((fun z : ℂ ↦ z) ∘ Z j) P
      rw [← integrable_map_measure
        (by fun_prop : Measurable (fun z : ℂ ↦ z)).aestronglyMeasurable
        (hZ_meas j), hZ_law j]
      refine (integrable_norm_pow_poincare θ 1).mono' (by fun_prop)
        (Eventually.of_forall fun z ↦ by simp)
    have hZ_exp : ∀ j : Fin n, (∫ ω, Z j ω ∂P) = θ.mean := fun j ↦ by
      have hid : (fun z : ℂ ↦ z) = fun z : ℂ ↦ z ^ ((1 : ℝ) : ℂ) := by ext z; simp
      change (∫ ω, (fun z : ℂ ↦ z) (Z j ω) ∂P) = θ.mean
      rw [← integral_map (hZ_meas j)
        (by fun_prop : Measurable (fun z : ℂ ↦ z)).aestronglyMeasurable,
        hZ_law j, hid, expect_cpow_poincare θ one_ne_zero]
      simp
    have h_eq :
        (fun ω ↦ complexPowerMean (1 : ℝ) (fun j ↦ Z j ω)) =
          fun ω ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, Z j ω := by
      ext ω
      rw [complexPowerMean_of_ne_zero one_ne_zero]
      simp
    have h_sum_exp : (∫ ω, ∑ j : Fin n, Z j ω ∂P) = ∑ j : Fin n, ∫ ω, Z j ω ∂P :=
      integral_finset_sum_app Finset.univ hZ_int
    rw [h_eq, integral_const_mul, h_sum_exp]
    simp_rw [hZ_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    field_simp [hn_c]
  -- Replace `Z` with `upperHalfPlane`-valued measurable versions `Z'`
  let Z_raw : Fin n → Ω → ℂ := fun j ↦ (hZ_meas j).mk (Z j)
  let Z' : Fin n → Ω → ℂ := fun j ω ↦ if 0 < (Z_raw j ω).im then Z_raw j ω else I
  have hZ'_meas : ∀ j : Fin n, Measurable (Z' j) := fun j ↦
    Measurable.ite
      (measurableSet_lt measurable_const
        (Complex.continuous_im.measurable.comp (hZ_meas j).measurable_mk))
      (hZ_meas j).measurable_mk measurable_const
  have hZ'_mem : ∀ j ω, Z' j ω ∈ upperHalfPlane := fun j ω ↦ by
    dsimp [Z']; split_ifs with h
    · exact mem_upperHalfPlane_iff.mpr h
    · rw [mem_upperHalfPlane_iff]; simp
  have hZ'_ae : ∀ j : Fin n, Z j =ᵐ[P] Z' j := by
    intro j
    have h_ae_uhp : ∀ᵐ ω ∂P, Z j ω ∈ upperHalfPlane :=
      ae_of_ae_map (hZ_meas j)
        (by rw [hZ_law j]; exact ae_mem_upperHalfPlane_poincare θ)
    filter_upwards [(hZ_meas j).ae_eq_mk, h_ae_uhp] with ω hmk huhp
    dsimp [Z', Z_raw]
    rw [ite_eq_left_iff.mpr
      (fun h ↦ False.elim (h (by rw [← hmk]; exact mem_upperHalfPlane_iff.mp huhp))), ← hmk]
  have hZ'_indep : ProbabilityTheory.iIndepFun Z' P :=
    hZ_indep.congr hZ'_ae
  have hZ'_law : ∀ j : Fin n, Measure.map (Z' j) P = μ_θ := fun j ↦
    (Measure.map_congr (hZ'_ae j).symm).trans (hZ_law j)
  have hZ'_ident : ∀ j : Fin n, ProbabilityTheory.IdentDistrib (Z' j) (Z' ⟨0, hn_pos⟩) P P :=
    fun j ↦ ⟨(hZ'_meas j).aemeasurable, (hZ'_meas ⟨0, hn_pos⟩).aemeasurable,
      (hZ'_law j).trans (hZ'_law ⟨0, hn_pos⟩).symm⟩
  have h_pm_eq :
      (∫ ω, complexPowerMean p (fun j ↦ Z j ω) ∂P) =
        ∫ ω, complexPowerMean p (fun j ↦ Z' j ω) ∂P := by
    refine integral_congr_ae ?_
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, Z j ω = Z' j ω := ae_all_iff.mpr hZ'_ae
    filter_upwards [hall] with ω hω
    congr 1 with j; exact hω j
  rw [h_pm_eq]
  have h_char_Z' : ∀ t : ℝ, t ≤ 0 →
      (∫ ω, Complex.exp
        (I * ((t / (n : ℝ) : ℝ) : ℂ) * Z' ⟨0, hn_pos⟩ ω ^ (p : ℂ)) ∂P) ^ n =
        Complex.exp (-I * ((-t : ℝ) : ℂ) * θ.mean ^ (p : ℂ)) := by
    intro t ht
    have hcpow_m : Measurable (fun z : ℂ ↦ Complex.exp
        (-I * (((-t) / (n : ℝ) : ℝ) : ℂ) * z ^ (p : ℂ))) := by
      have hcpow : Measurable (fun z : ℂ ↦ z ^ (p : ℂ)) := by
        have heq : (fun z : ℂ ↦ z ^ (p : ℂ)) =
            fun z : ℂ ↦ if z = 0 then 0 else Complex.exp (Complex.log z * (p : ℂ)) := by
          ext z; by_cases hz : z = 0 <;> simp [hz, hp_ne, Complex.cpow_def_of_ne_zero]
        rw [heq]
        exact Measurable.ite (measurableSet_singleton 0) measurable_const
          (Complex.measurable_exp.comp (Complex.measurable_log.mul_const _))
      exact Complex.measurable_exp.comp (hcpow.const_mul _)
    have h_fn_eq :
        (fun ω ↦ Complex.exp
          (I * ((t / (n : ℝ) : ℝ) : ℂ) * Z' ⟨0, hn_pos⟩ ω ^ (p : ℂ))) =
          fun ω ↦ Complex.exp
            (-I * (((-t) / (n : ℝ) : ℝ) : ℂ) * Z' ⟨0, hn_pos⟩ ω ^ (p : ℂ)) := by
      ext ω; congr 1; push_cast; ring
    rw [h_fn_eq, ← integral_map (hZ'_meas ⟨0, hn_pos⟩).aemeasurable hcpow_m.aestronglyMeasurable,
      hZ'_law ⟨0, hn_pos⟩,
      poincare_char_neg_cpow θ hp0 hp1 hp_one (div_nonneg (neg_nonneg.mpr ht) hn_rpos.le),
      ← Complex.exp_nat_mul]
    congr 1; push_cast
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    calc
      (n : ℂ) * (-I * ((-(t : ℂ)) / (n : ℂ)) * θ.mean ^ (p : ℂ))
          = -I * ((-(t : ℂ)) * ((n : ℂ) / (n : ℂ))) * θ.mean ^ (p : ℂ) := by ring
      _ = -I * (-(t : ℂ)) * θ.mean ^ (p : ℂ) := by rw [div_self hn_c, mul_one]
  rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
  · -- Negative order `-1 ≤ p < 0`
    have hp1_neg : -1 ≤ p := by rw [abs_of_neg hp_neg] at hp1; linarith
    have hZ'_int : Integrable (fun ω ↦
        ((Z' ⟨0, hn_pos⟩ ω).im ^ (1 / p) * ‖Z' ⟨0, hn_pos⟩ ω‖ ^ (1 - 1 / p)) ^
          (1 / (n : ℝ))) P := by
      let g_int : ℂ → ℝ := fun z : ℂ ↦
        (z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ))
      change Integrable (g_int ∘ Z' ⟨0, hn_pos⟩) P
      rw [← integrable_map_measure
        (by dsimp [g_int]; fun_prop : Measurable g_int).aestronglyMeasurable
        (hZ'_meas ⟨0, hn_pos⟩).aemeasurable, hZ'_law ⟨0, hn_pos⟩]
      dsimp [g_int, μ_θ]
      let ε : ℝ := (θ.a * θ.c - θ.b ^ 2) / (2 * (θ.a + θ.c + 1))
      have hε : 0 < ε := by
        have := θ.ha; have := θ.hc; exact div_pos θ.hdet (by positivity)
      have ha' : 0 < θ.a - ε := by
        have h1 : ε ≤ (θ.a * θ.c - θ.b ^ 2) / (2 * θ.c) := by
          dsimp [ε]
          exact div_le_div_of_nonneg_left θ.hdet.le (by have := θ.hc; positivity)
            (by have := θ.ha; linarith)
        have h2 : (θ.a * θ.c - θ.b ^ 2) / (2 * θ.c) < θ.a := by
          rw [div_lt_iff₀ (by have := θ.hc; positivity)]
          nlinarith [sq_nonneg θ.b, θ.ha, θ.hc]
        linarith
      have hdet' : 0 < (θ.a - ε) * (θ.c - ε) - θ.b ^ 2 := by
        have h_prod : ε * (θ.a + θ.c) ≤ (θ.a * θ.c - θ.b ^ 2) / 2 := by
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by have := θ.ha; have := θ.hc; positivity)
            zero_lt_two]
          nlinarith [θ.hdet]
        nlinarith [sq_nonneg ε, θ.hdet]
      let lam₁ : ℝ := -(1 / p)
      have hlam₁ : 0 < lam₁ := neg_pos.mpr (one_div_neg.mpr hp_neg)
      let lam₂ : ℝ := 1 - 1 / p
      have hlam₂ : 0 < lam₂ := by dsimp [lam₂]; linarith [one_div_neg.mpr hp_neg]
      obtain ⟨k₁, hk₁⟩ := exists_nat_ge lam₁
      obtain ⟨k₂, hk₂⟩ := exists_nat_ge lam₂
      let M₁ : ℝ := max 1 ((Nat.factorial k₁ : ℝ) / ε ^ k₁)
      let M₂ : ℝ := max 1 ((Nat.factorial k₂ : ℝ) / ε ^ k₂)
      let C : ℝ := (1 + M₁ * M₂) * (θ.D * Real.exp (2 * θ.D) / Real.pi)
      rw [poincareMeasure_eq_withDensity θ,
        integrable_withDensity_iff (measurable_poincareDensity θ).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine ((integrable_poincareKernel ha' hdet').const_mul C).mono' (by fun_prop)
        (Eventually.of_forall fun z ↦ ?_)
      rw [ENNReal.toReal_ofReal (poincareDensity_nonneg θ z), norm_mul,
        Real.norm_of_nonneg (poincareDensity_nonneg θ z)]
      by_cases him : 0 < z.im
      · have h_base_nn : 0 ≤ z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p) := by positivity
        rw [Real.norm_of_nonneg (Real.rpow_nonneg h_base_nn _)]
        have h_rpow_le :
            (z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ)) ≤
              1 + z.im ^ (-lam₁) * ‖z‖ ^ lam₂ := by
          have hexp_le1 : 1 / (n : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) hn_rpos.le
          have h1 : (z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ)) ≤
              1 + z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p) := by
            rcases le_or_gt (z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p)) 1 with hx1 | hx1
            · linarith [Real.rpow_le_one h_base_nn hx1 (by positivity : 0 ≤ 1 / (n : ℝ))]
            · have hle1 : (z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ)) ≤
                  z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p) := by
                simpa using Real.rpow_le_rpow_of_exponent_le hx1.le hexp_le1
              linarith
          have hlam₁_eq : -lam₁ = 1 / p := neg_neg _
          rw [hlam₁_eq]; exact h1
        have hy_bound : z.im ^ (-lam₁) ≤ M₁ * Real.exp (ε / z.im) := by
          rcases le_or_gt 1 z.im with hy1 | hy1
          · have h1 : z.im ^ (-lam₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
            have h2 : 1 ≤ Real.exp (ε / z.im) := Real.one_le_exp (by positivity)
            nlinarith [show 1 ≤ M₁ from le_max_left _ _, Real.exp_pos (ε / z.im)]
          · have h1 : z.im ^ (-lam₁) ≤ z.im ^ (-(k₁ : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge him hy1.le (by linarith)
            have h2 : z.im ^ (-(k₁ : ℝ)) = (1 / z.im) ^ k₁ := by
              rw [Real.rpow_neg him.le, one_div, inv_pow]; norm_cast
            have h3 := Real.pow_div_factorial_le_exp (ε / z.im) (by positivity) k₁
            rw [div_pow, div_le_iff₀ (by positivity)] at h3
            have h4 :
                (1 / z.im) ^ k₁ ≤ ((Nat.factorial k₁ : ℝ) / ε ^ k₁) * Real.exp (ε / z.im) := by
              rw [one_div, inv_pow, div_mul_eq_mul_div,
                inv_le_comm₀ (pow_pos him k₁) (by positivity)]
              rw [div_le_iff₀ (pow_pos him k₁)] at h3
              rw [inv_div, div_le_iff₀ (by positivity)]
              nlinarith [pow_pos him k₁]
            calc
              z.im ^ (-lam₁) ≤ z.im ^ (-(k₁ : ℝ)) := h1
              _ = (1 / z.im) ^ k₁ := h2
              _ ≤ ((Nat.factorial k₁ : ℝ) / ε ^ k₁) * Real.exp (ε / z.im) := h4
              _ ≤ M₁ * Real.exp (ε / z.im) :=
                    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        have hnorm_bound : ‖z‖ ^ lam₂ ≤ M₂ * Real.exp (ε * (z.re ^ 2 + z.im ^ 2) / z.im) := by
          have him_le : z.im ≤ ‖z‖ := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
          have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have hnorm_le_q : ‖z‖ ≤ (z.re ^ 2 + z.im ^ 2) / z.im := by
            rw [le_div_iff₀ him, hnsq]; nlinarith [norm_nonneg z]
          rcases le_or_gt ‖z‖ 1 with hz1 | hz1
          · have h1 : ‖z‖ ^ lam₂ ≤ 1 := Real.rpow_le_one (norm_nonneg _) hz1 hlam₂.le
            have h2 : 1 ≤ Real.exp (ε * (z.re ^ 2 + z.im ^ 2) / z.im) :=
              Real.one_le_exp (by positivity)
            nlinarith [show 1 ≤ M₂ from le_max_left _ _,
              Real.exp_pos (ε * (z.re ^ 2 + z.im ^ 2) / z.im)]
          · have h1 : ‖z‖ ^ lam₂ ≤ ‖z‖ ^ k₂ := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hz1.le hk₂
            have h3 := Real.pow_div_factorial_le_exp (ε * ‖z‖) (by positivity) k₂
            rw [mul_pow, div_le_iff₀ (by positivity)] at h3
            have h4 : ‖z‖ ^ k₂ ≤ ((Nat.factorial k₂ : ℝ) / ε ^ k₂) * Real.exp (ε * ‖z‖) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε k₂)]
              nlinarith [Real.exp_pos (ε * ‖z‖)]
            calc
              ‖z‖ ^ lam₂ ≤ ‖z‖ ^ k₂ := h1
              _ ≤ ((Nat.factorial k₂ : ℝ) / ε ^ k₂) * Real.exp (ε * ‖z‖) := h4
              _ ≤ M₂ * Real.exp (ε * (z.re ^ 2 + z.im ^ 2) / z.im) :=
                    mul_le_mul (le_max_right _ _)
                      (Real.exp_le_exp.mpr
                        (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnorm_le_q hε.le))
                      (Real.exp_pos _).le (by positivity)
        set e1 := Real.exp (ε * (z.re ^ 2 + z.im ^ 2) / z.im + ε / z.im)
        have h_tot : 1 + z.im ^ (-lam₁) * ‖z‖ ^ lam₂ ≤ (1 + M₁ * M₂) * e1 := by
          have hexp1 : 1 ≤ e1 := Real.one_le_exp (by positivity)
          have hprod : z.im ^ (-lam₁) * ‖z‖ ^ lam₂ ≤ (M₁ * M₂) * e1 := by
            calc
              z.im ^ (-lam₁) * ‖z‖ ^ lam₂
                  ≤ (M₁ * Real.exp (ε / z.im)) *
                      (M₂ * Real.exp (ε * (z.re ^ 2 + z.im ^ 2) / z.im)) :=
                    mul_le_mul hy_bound hnorm_bound (Real.rpow_nonneg (norm_nonneg _) _)
                      (by positivity)
              _ = (M₁ * M₂) * e1 := by dsimp [e1]; rw [Real.exp_add]; ring
          linarith
        rw [poincareDensity_def, poincareKernel_def, poincareKernel_def]
        dsimp [C]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h him)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h him))]
        set q := θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c
        set c0 := θ.D * Real.exp (2 * θ.D) / Real.pi
        have hexp_eq : e1 * Real.exp (-q / z.im) =
            Real.exp
              (-((θ.a - ε) * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im) := by
          dsimp [e1, q]; rw [← Real.exp_add]; congr 1; field_simp [him.ne']; ring
        calc
          (z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ)) *
              (c0 * (Real.exp (-q / z.im) / z.im ^ 2))
              ≤ ((1 + M₁ * M₂) * e1) * (c0 * (Real.exp (-q / z.im) / z.im ^ 2)) :=
                mul_le_mul_of_nonneg_right (h_rpow_le.trans h_tot) (by have := θ.D_pos; positivity)
          _ = ((1 + M₁ * M₂) * c0) *
                (Real.exp
                  (-((θ.a - ε) * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + (θ.c - ε)) / z.im) /
                  z.im ^ 2) := by rw [← hexp_eq]; ring
      · simp only [poincareDensity_eq_zero_of_im_nonpos θ (not_lt.mp him), mul_zero]
        rw [poincareKernel_def]; simp [him]
    have h1 := leftFracDerivNeg_powerMean_upperHalfPlane hn hp1_neg hp_neg
      hZ'_indep hZ'_ident hZ'_mem hZ'_int
    have hmean_p : θ.mean ^ (p : ℂ) ∈ lowerHalfPlane :=
      cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane θ.mean_mem_upperHalfPlane hp1_neg hp_neg
    have hlam : ((1 / p : ℝ) : ℂ) ∈ leftHalfPlane := by
      simpa [mem_leftHalfPlane_iff] using one_div_neg.mpr hp_neg
    have h2 := leftFracDerivNeg_charFun_lowerHalfPlane (P := Measure.dirac (θ.mean ^ (p : ℂ)))
      (Z := fun _ : ℂ ↦ θ.mean ^ (p : ℂ)) hlam aemeasurable_const (fun _ ↦ hmean_p)
      (integrable_const _)
    have hdir_c :
        (fun t : ℝ ↦
          ∫ _ : ℂ, Complex.exp (I * (t : ℂ) * θ.mean ^ (p : ℂ))
            ∂(Measure.dirac (θ.mean ^ (p : ℂ)))) =
        fun t : ℝ ↦ Complex.exp (I * (t : ℂ) * θ.mean ^ (p : ℂ)) := by
      ext t; rw [integral_const]; simp
    have hdir_r :
        (∫ _ : ℂ, (θ.mean ^ (p : ℂ)) ^ ((1 / p : ℝ) : ℂ) ∂(Measure.dirac (θ.mean ^ (p : ℂ)))) =
          (θ.mean ^ (p : ℂ)) ^ ((1 / p : ℝ) : ℂ) := by
      rw [integral_const]; simp
    rw [hdir_c, hdir_r] at h2
    have hderiv_eq :
        leftFracDerivNeg ((1 / p : ℝ) : ℂ)
          (fun t : ℝ ↦
            (∫ ω, Complex.exp
              (I * ((t / (n : ℝ) : ℝ) : ℂ) * Z' ⟨0, hn_pos⟩ ω ^ (p : ℂ)) ∂P) ^ n) =
        leftFracDerivNeg ((1 / p : ℝ) : ℂ)
          (fun t : ℝ ↦ Complex.exp (I * (t : ℂ) * θ.mean ^ (p : ℂ))) := by
      simp only [leftFracDerivNeg_def]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [h_char_Z' (-u) (by linarith)]
      congr 2; push_cast; ring
    rw [hderiv_eq, h2] at h1
    have hI_ne : (-I : ℂ) ^ (-(1 / (p : ℂ))) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_ne_zero.mpr I_ne_zero))
    have hcast : (-(1 / (p : ℂ))) = -((1 / p : ℝ) : ℂ) := by push_cast; rfl
    rw [← hcast] at h1
    have h_res := mul_left_cancel₀ hI_ne h1
    rw [← h_res]
    exact cpow_ofReal_cpow_ofReal_inv_of_mem_upperHalfPlane θ.mean_mem_upperHalfPlane hp1_neg
      (by linarith) hp_ne
  · -- Positive order `0 < p < 1`
    have hp1_le : p ≤ 1 := by rw [abs_of_pos hp_pos] at hp1; exact hp1
    have hZ'_closed : ∀ j ω, Z' j ω ∈ closedUpperHalfPlane := fun j ω ↦
      mem_closedUpperHalfPlane_iff.mpr (le_of_lt (mem_upperHalfPlane_iff.mp (hZ'_mem j ω)))
    have hZ'_int : Integrable (Z' ⟨0, hn_pos⟩) P := by
      change Integrable ((fun z : ℂ ↦ z) ∘ Z' ⟨0, hn_pos⟩) P
      rw [← integrable_map_measure (by fun_prop : Measurable (fun z : ℂ ↦ z)).aestronglyMeasurable
        (hZ'_meas ⟨0, hn_pos⟩).aemeasurable, hZ'_law ⟨0, hn_pos⟩]
      refine (integrable_norm_pow_poincare θ 1).mono' (by fun_prop)
        (Eventually.of_forall fun z ↦ ?_)
      simp
    have h1 := leftFracDerivPos_powerMean_closedUpperHalfPlane hn_pos hp_pos hp1_le
      hZ'_meas hZ'_indep hZ'_ident hZ'_closed hZ'_int
    have h2 := leftFracDerivPos_const_dirac hn_pos hp_pos hp1_le θ.mean_mem_upperHalfPlane
    have h_char_pos : ∀ u : ℝ, 0 ≤ u →
        (∫ z : ℂ, Complex.exp (I * (u : ℂ) * z ^ (p : ℂ)) ∂μ_θ) =
          Complex.exp (I * (u : ℂ) * θ.mean ^ (p : ℂ)) := by
      intro u hu
      have hp_lt : p < 1 := lt_of_le_of_ne hp1_le hp_one
      exact poincare_taylor_exp_cpow θ hp_ne (by simp : ‖(I : ℂ)‖ = 1) (by linarith : 0 < u + 1)
        (integrable_exp_norm_cpow_poincare θ (by positivity) hp0
          (by rw [abs_of_pos hp_pos]; exact hp_lt))
        ⟨hu, by linarith⟩
    have hfun_eq :
        EqOn
          (fun t : ℝ ↦
            (∫ ω, Complex.exp
              (-I * ((t / (n : ℝ) : ℝ) : ℂ) * Z' ⟨0, hn_pos⟩ ω ^ (p : ℂ)) ∂P) ^ n)
          (fun t : ℝ ↦
            (∫ _ : ℂ, Complex.exp
              (-I * ((t / (n : ℝ) : ℝ) : ℂ) * θ.mean ^ (p : ℂ)) ∂(Measure.dirac θ.mean)) ^ n)
          (Iic 0) := by
      intro t (ht : t ≤ 0)
      dsimp only
      have hcpow_m : Measurable (fun z : ℂ ↦ Complex.exp
          (I * (((-t) / (n : ℝ) : ℝ) : ℂ) * z ^ (p : ℂ))) :=
        Complex.measurable_exp.comp ((measurable_cpow_ofReal_app hp_ne).const_mul _)
      have h_fn_eq :
          (fun ω ↦ Complex.exp
            (-I * ((t / (n : ℝ) : ℝ) : ℂ) * Z' ⟨0, hn_pos⟩ ω ^ (p : ℂ))) =
            fun ω ↦ Complex.exp
              (I * (((-t) / (n : ℝ) : ℝ) : ℂ) * Z' ⟨0, hn_pos⟩ ω ^ (p : ℂ)) := by
        ext ω; congr 1; push_cast; ring
      have hdir_lhs :
          (∫ _ : ℂ, Complex.exp
            (-I * ((t / (n : ℝ) : ℝ) : ℂ) * θ.mean ^ (p : ℂ)) ∂(Measure.dirac θ.mean)) =
            Complex.exp (-I * ((t / (n : ℝ) : ℝ) : ℂ) * θ.mean ^ (p : ℂ)) := by
        rw [integral_const]; simp
      rw [h_fn_eq, ← integral_map (hZ'_meas ⟨0, hn_pos⟩).aemeasurable hcpow_m.aestronglyMeasurable,
        hZ'_law ⟨0, hn_pos⟩,
        h_char_pos ((-t) / (n : ℝ)) (div_nonneg (neg_nonneg.mpr ht) hn_rpos.le),
        hdir_lhs, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hdir_rhs :
        (∫ _ : ℂ, complexPowerMean p (fun _ : Fin n ↦ θ.mean) ∂(Measure.dirac θ.mean)) =
          complexPowerMean p (fun _ : Fin n ↦ θ.mean) := by
      rw [integral_const]; simp
    rw [leftFracDerivPos_congr hfun_eq, h2, hdir_rhs] at h1
    have hI_ne : (-I : ℂ) ^ (1 / (p : ℂ)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_ne_zero.mpr I_ne_zero))
    have h_res := mul_left_cancel₀ hI_ne h1
    rw [← h_res, complexPowerMean_of_ne_zero hp_ne]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_one : ((1 / (n : ℝ) : ℝ) : ℂ) * ((n : ℂ) * θ.mean ^ (p : ℂ)) = θ.mean ^ (p : ℂ) := by
      push_cast
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      calc
        (1 / (n : ℂ)) * ((n : ℂ) * θ.mean ^ (p : ℂ))
            = ((1 / (n : ℂ)) * (n : ℂ)) * θ.mean ^ (p : ℂ) := by ring
        _ = θ.mean ^ (p : ℂ) := by rw [one_div_mul_cancel hn_c, one_mul]
    rw [h_one]
    exact cpow_ofReal_cpow_ofReal_inv_of_mem_upperHalfPlane θ.mean_mem_upperHalfPlane
      (by linarith) (by linarith) hp_ne

end Papers.arxiv_2312_02698
