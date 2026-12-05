module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Fahlaoui, Hakim Monaim, "General
   One-dimensional Clifford Fourier Transform and Application to Probability Theory",
   arXiv:2305.02048, https://arxiv.org/abs/2305.02048. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02048.GaussianExample
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Joint Non-Vacuity Witnesses on Non-Commutative `Cℓ_{3,0}` (`p + q = 3 ≥ 3`)

This module verifies that all standing and regularity hypotheses of the main theorems in
`Papers/arxiv-2305.02048` hold simultaneously on the non-commutative Clifford algebra `Cℓ_{3,0}`
(`p + q = 3 ≥ 3`) with unit bivector `μ = e_1 e_2` and non-constant blade parameters:

* `Papers.«arxiv-2305.02048».joint_nonvacuity_cl30_witness`: witnesses `μ * μ = -1`,
  `principalReverse 3 0 μ = -μ`, `cliffModulus 3 0 μ = 1`, non-commutativity `e_1 μ ≠ μ e_1`,
  all hypotheses of `cft1D_inversion`, `cft1D_plancherel`, `szokefalvi_nagy_inequality`,
  `cliffCharFun_inversion`, `iteratedDeriv_cliffCharFun`, and `cliffVariance_eq_charFun_deriv`
  on the non-constant Clifford Gaussian PDF `cliffGaussianDensity 3 0 (fun s ↦ 1 + s.card)`,
  and all regularity hypotheses of Theorem 4.7 (`clifford_fisher_second_moment_uncertainty` and
  `clifford_spectral_uncertainty_repaired`) on the non-constant Student-`t`-type Clifford PDF
  `f_st(x) = ∑ Σ, (2 a_Σ / (π (1 + (a_Σ x)²)²)) e_Σ` with `a_Σ = 1 + #Σ`.
-/

public section

namespace Papers.arxiv_2305_02048

open scoped FourierTransform InnerProductSpace

private noncomputable def cliffCoordCLMN {p q : ℕ} (s : Finset (Fin (p + q))) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ] ℝ :=
  ((bladeBasis p q).coord s).toContinuousLinearMap

private theorem cliffCoordCLMN_apply {p q : ℕ} (s : Finset (Fin (p + q)))
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffCoordCLMN s x = cliffCoord p q x s := rfl

private theorem integrable_finset_sumN {ι M : Type*} [NormedAddCommGroup M]
    (s : Finset ι) (g : ι → ℝ → M) (hg : ∀ i ∈ s, MeasureTheory.Integrable (g i)) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MeasureTheory.integrable_zero ℝ M MeasureTheory.volume
  | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem cliffCoord_blade_sumN {p q : ℕ} (c : Finset (Fin (p + q)) → ℝ)
    (s : Finset (Fin (p + q))) :
    cliffCoord p q (∑ u : Finset (Fin (p + q)), c u • blade p q u) s = c s := by
  rw [← cliffCoordCLMN_apply s, map_sum]
  have hsingle : ∀ u : Finset (Fin (p + q)),
      (cliffCoordCLMN (p := p) (q := q) s) (c u • blade p q u) = if u = s then c u else 0 := by
    intro u
    rw [cliffCoordCLMN_apply, cliffCoord_smul, cliffCoord_blade]
    split_ifs <;> ring
  simp [hsingle]

private theorem cliffCoord30_blade_sum (c : Finset (Fin 3) → ℝ) (s : Finset (Fin 3)) :
    cliffCoord 3 0 (∑ u : Finset (Fin 3), c u • blade 3 0 u) s = c s := by
  have hclm : cliffCoord 3 0 (∑ u : Finset (Fin 3), c u • blade 3 0 u) s =
      cliffCoordCLMN (p := 3) (q := 0) s (∑ u : Finset (Fin 3), c u • blade 3 0 u) := rfl
  rw [hclm, map_sum]
  have hsingle : ∀ u : Finset (Fin 3),
      cliffCoordCLMN (p := 3) (q := 0) s (c u • blade 3 0 u) = if u = s then c u else 0 := by
    intro u
    rw [cliffCoordCLMN_apply, cliffCoord_smul, cliffCoord_blade]
    split_ifs <;> ring
  simp [hsingle]

private theorem blade_pair_of_ltN {p q : ℕ} {a b : Fin (p + q)} (hab : a < b) :
    blade p q ({a, b} : Finset (Fin (p + q))) = eGen p q a * eGen p q b := by
  rw [blade_eq_prod_map_sort]
  have hnotmem : a ∉ ({b} : Finset (Fin (p + q))) := by simp [ne_of_lt hab]
  have hle : ∀ c ∈ ({b} : Finset (Fin (p + q))), a ≤ c := by
    intro c hc
    rw [Finset.mem_singleton] at hc
    subst hc
    exact le_of_lt hab
  have hsort : (insert a ({b} : Finset (Fin (p + q)))).sort (· ≤ ·) = [a, b] := by
    rw [Finset.sort_insert (· ≤ ·) hle hnotmem, Finset.sort_singleton]
  have hprod : (((insert a ({b} : Finset (Fin (p + q)))).sort (· ≤ ·)).map (eGen p q)).prod =
      ([a, b].map (eGen p q)).prod := by
    rw [hsort]
  simpa using hprod

private theorem integrable_inv_one_add_mul_sqN {a : ℝ} (ha : a ≠ 0) :
    MeasureTheory.Integrable (fun x : ℝ ↦ (1 + (a * x) ^ 2)⁻¹) :=
  integrable_inv_one_add_sq.comp_mul_left' ha

private theorem integral_inv_one_add_mul_sqN {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, (1 + (a * x) ^ 2)⁻¹) = Real.pi / a := by
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) a
  rw [hcomp, integral_univ_inv_one_add_sq, smul_eq_mul, abs_inv, abs_of_pos ha,
    div_eq_mul_inv, mul_comm]

private theorem integrable_st2N {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (fun x : ℝ ↦ (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) := by
  refine ((integrable_inv_one_add_mul_sqN (ne_of_gt ha)).const_mul ((2 * a) / Real.pi)).mono'
    ?_ ?_
  · have hc : Continuous (fun x : ℝ ↦ (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) := by
      fun_prop (disch := intro x; positivity [Real.pi_pos])
    exact hc.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity [Real.pi_pos])]
    have h1 : (1 : ℝ) ≤ 1 + (a * x) ^ 2 := by nlinarith [sq_nonneg (a * x)]
    have hpos : 0 < 1 + (a * x) ^ 2 := by linarith
    have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq : 1 + (a * x) ^ 2 ≤ (1 + (a * x) ^ 2) ^ 2 := by nlinarith
    calc
      (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)
        = ((2 * a) / Real.pi) * ((1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2) *
            (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne, hpi_ne]
      _ ≤ ((2 * a) / Real.pi) * 1 * (1 + (a * x) ^ 2)⁻¹ := by
            gcongr
            exact (div_le_one (sq_pos_of_pos hpos)).mpr hsq
      _ = ((2 * a) / Real.pi) * (1 + (a * x) ^ 2)⁻¹ := by ring

private theorem integral_st2N {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) = 1 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ ↦ u / (1 + (a * u) ^ 2))
        (2 / (1 + (a * x) ^ 2) ^ 2 - (1 + (a * x) ^ 2)⁻¹) x := by
    intro x
    have hden : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + (a * u) ^ 2) (2 * a ^ 2 * x) x := by
      have hu : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      convert ((hu.fun_pow 2).const_add 1) using 1
      ring
    have hq := (hasDerivAt_id x).fun_div h1 hden
    convert hq using 1
    · rfl
    · calc
        2 / (1 + (a * x) ^ 2) ^ 2 - (1 + (a * x) ^ 2)⁻¹
          = (2 - (1 + (a * x) ^ 2)) / (1 + (a * x) ^ 2) ^ 2 := by field_simp [hden]
        _ = (1 * (1 + (a * x) ^ 2) - id x * (2 * a ^ 2 * x)) / (1 + (a * x) ^ 2) ^ 2 := by
              simp only [id_eq]; ring
  have hint_two : MeasureTheory.Integrable (fun x : ℝ ↦ 2 / (1 + (a * x) ^ 2) ^ 2) := by
    refine ((integrable_st2N ha).const_mul (Real.pi / a)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have h1pos : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, ha_ne, h1pos]
  have htend_top : Filter.Tendsto (fun u : ℝ ↦ u / (1 + (a * u) ^ 2)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Filter.Tendsto (fun u : ℝ ↦ (a ^ 2 * u)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_id.const_mul_atTop (sq_pos_of_pos ha))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    have hden_pos : 0 < 1 + (a * u) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hu, abs_of_pos hden_pos]
    have hle : a ^ 2 * u ^ 2 ≤ 1 + (a * u) ^ 2 := by nlinarith
    have hpos1 : 0 < a ^ 2 * u ^ 2 := by positivity
    calc
      u / (1 + (a * u) ^ 2) ≤ u / (a ^ 2 * u ^ 2) :=
        div_le_div_of_nonneg_left (le_of_lt hu) hpos1 hle
      _ = (a ^ 2 * u)⁻¹ := by
            have hu_ne : u ≠ 0 := ne_of_gt hu
            have ha_ne : a ≠ 0 := ne_of_gt ha
            field_simp [hu_ne, ha_ne]
  have htend_bot : Filter.Tendsto (fun u : ℝ ↦ u / (1 + (a * u) ^ 2)) Filter.atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Filter.Tendsto (fun u : ℝ ↦ (a ^ 2 * (-u))⁻¹) Filter.atBot (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((Filter.tendsto_neg_atBot_atTop).const_mul_atTop (sq_pos_of_pos ha))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with u hu
    have hneg : 0 < -u := neg_pos.mpr hu
    have hden_pos : 0 < 1 + (a * u) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_neg hu, abs_of_pos hden_pos]
    have hle : a ^ 2 * (-u) ^ 2 ≤ 1 + (a * u) ^ 2 := by nlinarith
    have hpos1 : 0 < a ^ 2 * (-u) ^ 2 := by positivity
    calc
      -u / (1 + (a * u) ^ 2) ≤ -u / (a ^ 2 * (-u) ^ 2) :=
        div_le_div_of_nonneg_left (le_of_lt hneg) hpos1 hle
      _ = (a ^ 2 * (-u))⁻¹ := by
            have hu_ne : -u ≠ 0 := ne_of_gt hneg
            have ha_ne : a ≠ 0 := ne_of_gt ha
            field_simp [hu_ne, ha_ne]
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (hint_two.sub (integrable_inv_one_add_mul_sqN (ne_of_gt ha))) htend_bot htend_top
  rw [sub_self,
    MeasureTheory.integral_sub hint_two (integrable_inv_one_add_mul_sqN (ne_of_gt ha))] at hftc
  have htwo_eq : (∫ x : ℝ, 2 / (1 + (a * x) ^ 2) ^ 2) = Real.pi / a := by
    linarith [integral_inv_one_add_mul_sqN ha]
  have hrel : (∫ x : ℝ, (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) =
      (a / Real.pi) * (∫ x : ℝ, 2 / (1 + (a * x) ^ 2) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1pos : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, h1pos]
  rw [hrel, htwo_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha_ne : a ≠ 0 := ne_of_gt ha
  field_simp [hpi, ha_ne]

private theorem studentTDensity_reg {a : ℝ} (ha : 0 < a) :
    let st : ℝ → ℝ := fun x ↦ (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)
    (∀ x : ℝ, 0 < st x) ∧
    Differentiable ℝ st ∧
    MeasureTheory.MemLp (deriv (fun x : ℝ ↦ Real.sqrt (st x))) 2 ∧
    MeasureTheory.Integrable (deriv st) ∧
    MeasureTheory.MemLp (deriv st) 2 ∧
    MeasureTheory.MemLp (deriv (fun y : ℝ ↦ Real.log (st y))) 2 ∧
    st 0 ≠ 0 := by
  dsimp only
  have ha_ne : a ≠ 0 := ne_of_gt ha
  let st : ℝ → ℝ := fun x ↦ (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)
  have hst_pos : ∀ x : ℝ, 0 < st x := fun x ↦ by dsimp only [st]; positivity [Real.pi_pos]
  have hhasderiv_st : ∀ x : ℝ,
      HasDerivAt st ((-8 * a ^ 3 * x) / (Real.pi * (1 + (a * x) ^ 2) ^ 3)) x := by
    intro x
    have hden : Real.pi * (1 + (a * x) ^ 2) ^ 2 ≠ 0 := by positivity [Real.pi_pos]
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.pi * (1 + (a * u) ^ 2) ^ 2)
        (Real.pi * (2 * (1 + (a * x) ^ 2) * (2 * a ^ 2 * x))) x := by
      have hu : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      convert (((hu.fun_pow 2).const_add 1).fun_pow 2).const_mul Real.pi using 1
      ring
    have hd := (h1.fun_inv hden).const_mul (2 * a)
    convert hd using 1
    · ext u; dsimp only [st]; ring
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1pos : 1 + (a * x) ^ 2 ≠ 0 := by positivity
      field_simp [hpi, h1pos]
      ring
  have hdiff_st : Differentiable ℝ st := fun x ↦ (hhasderiv_st x).differentiableAt
  have hderiv_st : ∀ x : ℝ, deriv st x = (-8 * a ^ 3 * x) / (Real.pi * (1 + (a * x) ^ 2) ^ 3) :=
    fun x ↦ (hhasderiv_st x).deriv
  have hcont_deriv_st : Continuous (deriv st) := by
    have hc : Continuous (fun x : ℝ ↦ (-8 * a ^ 3 * x) / (Real.pi * (1 + (a * x) ^ 2) ^ 3)) := by
      fun_prop (disch := intro x; positivity [Real.pi_pos])
    exact hc.congr fun x ↦ (hderiv_st x).symm
  have hsqrt_mem : MeasureTheory.MemLp (deriv (fun x : ℝ ↦ Real.sqrt (st x))) 2 := by
    have hder_sqrt : deriv (fun x : ℝ ↦ Real.sqrt (st x)) =
        fun x : ℝ ↦ (-4 * a ^ 3 * x) /
          (Real.sqrt (2 * a * Real.pi) * (1 + (a * x) ^ 2) ^ 2) := by
      ext x
      rw [((hhasderiv_st x).sqrt (ne_of_gt (hst_pos x))).deriv]
      dsimp only [st]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1pos : 0 < 1 + (a * x) ^ 2 := by positivity
      have h1ne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt h1pos
      have hsqrt_eq : Real.sqrt ((2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) =
          Real.sqrt (2 * a * Real.pi) / (Real.pi * (1 + (a * x) ^ 2)) := by
        rw [Real.sqrt_div (by positivity),
          Real.sqrt_mul (le_of_lt Real.pi_pos),
          Real.sqrt_sq (le_of_lt h1pos),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a)]
        have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
        have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        field_simp [hpi, h1ne, hsqrt_pi_ne]
        exact hsq_pi.symm
      rw [hsqrt_eq]
      have hsqrt_ap_ne : Real.sqrt (2 * a * Real.pi) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by positivity [Real.pi_pos])
      field_simp [hpi, h1ne, hsqrt_ap_ne]
      ring
    have hcont_sq : Continuous (deriv (fun x : ℝ ↦ Real.sqrt (st x))) := by
      rw [hder_sqrt]
      fun_prop (disch := intro x; positivity [Real.pi_pos])
    rw [MeasureTheory.memLp_two_iff_integrable_sq hcont_sq.aestronglyMeasurable]
    refine ((integrable_inv_one_add_mul_sqN ha_ne).const_mul
      ((16 * a ^ 4) / (2 * a * Real.pi))).mono' (hcont_sq.pow 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hder_sqrt]
    have h1 : (1 : ℝ) ≤ 1 + (a * x) ^ 2 := by nlinarith [sq_nonneg (a * x)]
    have hpos : 0 < 1 + (a * x) ^ 2 := by linarith
    have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hax : (a * x) ^ 2 ≤ 1 + (a * x) ^ 2 := by linarith
    have hsq_ap : Real.sqrt (2 * a * Real.pi) ^ 2 = 2 * a * Real.pi :=
      Real.sq_sqrt (by positivity [Real.pi_pos])
    have hp4 : (1 + (a * x) ^ 2) ^ 2 ≤ (1 + (a * x) ^ 2) ^ 4 := pow_le_pow_right₀ h1 (by omega)
    have hdiv4 :
        (a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 4 ≤ (1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2 :=
      le_trans (by gcongr)
        (div_le_div_of_nonneg_left (le_of_lt hpos) (sq_pos_of_pos hpos) hp4)
    calc
      ((-4 * a ^ 3 * x) / (Real.sqrt (2 * a * Real.pi) * (1 + (a * x) ^ 2) ^ 2)) ^ 2
        = (16 * a ^ 4) / (Real.sqrt (2 * a * Real.pi) ^ 2) *
            ((a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 4) := by field_simp [ha_ne, hpi_ne, hne]; ring
      _ = (16 * a ^ 4) / (2 * a * Real.pi) * ((a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 4) := by
            rw [hsq_ap]
      _ ≤ (16 * a ^ 4) / (2 * a * Real.pi) *
            ((1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv4 (by positivity [Real.pi_pos])
      _ = (16 * a ^ 4) / (2 * a * Real.pi) * (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne]
  have hint_deriv_st : MeasureTheory.Integrable (deriv st) := by
    refine ((integrable_inv_one_add_mul_sqN ha_ne).const_mul (4 * a ^ 2 / Real.pi)).mono'
      hcont_deriv_st.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hden_pos : 0 < Real.pi * (1 + (a * x) ^ 2) ^ 3 := by positivity [Real.pi_pos]
    rw [Real.norm_eq_abs, hderiv_st x, abs_div, abs_of_pos hden_pos]
    have h1 : (1 : ℝ) ≤ 1 + (a * x) ^ 2 := by nlinarith [sq_nonneg (a * x)]
    have hpos : 0 < 1 + (a * x) ^ 2 := by linarith
    have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2ax : 2 * (a * |x|) ≤ 1 + (a * x) ^ 2 := by
      have hsq : 0 ≤ (1 - a * |x|) ^ 2 := sq_nonneg _
      have habs : (a * |x|) ^ 2 = (a * x) ^ 2 := by rw [mul_pow, sq_abs]; ring
      linarith
    have hp3 : (1 + (a * x) ^ 2) ^ 2 ≤ (1 + (a * x) ^ 2) ^ 3 := pow_le_pow_right₀ h1 (by omega)
    have hnum : |-8 * a ^ 3 * x| = 4 * a ^ 2 * (2 * (a * |x|)) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos (pow_pos ha 3)]
      ring
    rw [hnum]
    calc
      4 * a ^ 2 * (2 * (a * |x|)) / (Real.pi * (1 + (a * x) ^ 2) ^ 3)
        ≤ 4 * a ^ 2 * (1 + (a * x) ^ 2) / (Real.pi * (1 + (a * x) ^ 2) ^ 2) :=
          le_trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2ax (by positivity))
              (le_of_lt hden_pos))
            (div_le_div_of_nonneg_left (by positivity [Real.pi_pos])
              (mul_pos Real.pi_pos (sq_pos_of_pos hpos))
              (mul_le_mul_of_nonneg_left hp3 (le_of_lt Real.pi_pos)))
      _ = (4 * a ^ 2 / Real.pi) * (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne, hpi_ne]
  have hmem_deriv_st : MeasureTheory.MemLp (deriv st) 2 := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq hcont_deriv_st.aestronglyMeasurable]
    refine ((integrable_inv_one_add_mul_sqN ha_ne).const_mul (64 * a ^ 4 / Real.pi ^ 2)).mono'
      (hcont_deriv_st.pow 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hderiv_st x]
    have h1 : (1 : ℝ) ≤ 1 + (a * x) ^ 2 := by nlinarith [sq_nonneg (a * x)]
    have hpos : 0 < 1 + (a * x) ^ 2 := by linarith
    have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hax : (a * x) ^ 2 ≤ 1 + (a * x) ^ 2 := by linarith
    have hp6 : (1 + (a * x) ^ 2) ^ 2 ≤ (1 + (a * x) ^ 2) ^ 6 := pow_le_pow_right₀ h1 (by omega)
    have hdiv6 :
        (a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 6 ≤ (1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2 :=
      le_trans (by gcongr)
        (div_le_div_of_nonneg_left (le_of_lt hpos) (sq_pos_of_pos hpos) hp6)
    calc
      ((-8 * a ^ 3 * x) / (Real.pi * (1 + (a * x) ^ 2) ^ 3)) ^ 2
        = (64 * a ^ 4 / Real.pi ^ 2) * ((a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 6) := by
            field_simp [hne, hpi_ne]; ring
      _ ≤ (64 * a ^ 4 / Real.pi ^ 2) * ((1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv6 (by positivity)
      _ = (64 * a ^ 4 / Real.pi ^ 2) * (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne]
  have hderiv_log : ∀ x : ℝ,
      deriv (fun y : ℝ ↦ Real.log (st y)) x = (-4 * a ^ 2 * x) / (1 + (a * x) ^ 2) := by
    intro x
    rw [((hhasderiv_st x).log (ne_of_gt (hst_pos x))).deriv]
    dsimp only [st]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1pos : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, ha_ne, h1pos]
    ring
  have hmem_log : MeasureTheory.MemLp (deriv (fun y : ℝ ↦ Real.log (st y))) 2 := by
    have hc : Continuous (deriv (fun y : ℝ ↦ Real.log (st y))) := by
      have hc0 : Continuous (fun x : ℝ ↦ (-4 * a ^ 2 * x) / (1 + (a * x) ^ 2)) := by
        fun_prop (disch := intro x; positivity)
      exact hc0.congr fun x ↦ (hderiv_log x).symm
    rw [MeasureTheory.memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    refine ((integrable_inv_one_add_mul_sqN ha_ne).const_mul (16 * a ^ 2)).mono'
      (hc.pow 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hderiv_log x]
    have hpos : 0 < 1 + (a * x) ^ 2 := by positivity
    have hax : (a * x) ^ 2 ≤ 1 + (a * x) ^ 2 := by linarith
    have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
    calc
      ((-4 * a ^ 2 * x) / (1 + (a * x) ^ 2)) ^ 2
        = (16 * a ^ 2) * ((a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 2) := by field_simp [hne]; ring
      _ ≤ (16 * a ^ 2) * ((1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2) := by gcongr
      _ = (16 * a ^ 2) * (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne]
  exact ⟨hst_pos, hdiff_st, hsqrt_mem, hint_deriv_st, hmem_deriv_st, hmem_log,
    ne_of_gt (hst_pos 0)⟩

private theorem cl30_bivector_props :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
      blade 3 0 ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3))
    μ * μ = -1 ∧
    principalReverse 3 0 μ = -μ ∧
    cliffModulus 3 0 μ = 1 ∧
    eGen 3 0 (0 : Fin 3) * μ ≠ μ * eGen 3 0 (0 : Fin 3) := by
  dsimp only
  set s01 : Finset (Fin 3) := {(0 : Fin 3), (1 : Fin 3)}
  set μ : CliffordAlgebra (TauCeti.realCliffordForm 3 0) := blade 3 0 s01
  have hmu_eq : μ = eGen 3 0 (0 : Fin 3) * eGen 3 0 (1 : Fin 3) :=
    blade_pair_of_ltN (show (0 : Fin 3) < (1 : Fin 3) by decide)
  have he0_sq : eGen 3 0 (0 : Fin 3) * eGen 3 0 (0 : Fin 3) = 1 := by
    rw [eGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  have he1_sq : eGen 3 0 (1 : Fin 3) * eGen 3 0 (1 : Fin 3) = 1 := by
    rw [eGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  have hanti : eGen 3 0 (0 : Fin 3) * eGen 3 0 (1 : Fin 3) =
      -(eGen 3 0 (1 : Fin 3) * eGen 3 0 (0 : Fin 3)) :=
    eGen_mul_eGen_of_ne (by decide)
  have hμ : μ * μ = -1 := by
    rw [hmu_eq]
    have hswap : eGen 3 0 (1 : Fin 3) * eGen 3 0 (0 : Fin 3) =
        -(eGen 3 0 (0 : Fin 3) * eGen 3 0 (1 : Fin 3)) := by
      rw [hanti, neg_neg]
    calc
      (eGen 3 0 (0 : Fin 3) * eGen 3 0 (1 : Fin 3)) *
          (eGen 3 0 (0 : Fin 3) * eGen 3 0 (1 : Fin 3))
        = eGen 3 0 (0 : Fin 3) *
            (eGen 3 0 (1 : Fin 3) * eGen 3 0 (0 : Fin 3)) *
            eGen 3 0 (1 : Fin 3) := by simp only [mul_assoc]
      _ = eGen 3 0 (0 : Fin 3) *
            (-(eGen 3 0 (0 : Fin 3) * eGen 3 0 (1 : Fin 3))) *
            eGen 3 0 (1 : Fin 3) := by rw [hswap]
      _ = -((eGen 3 0 (0 : Fin 3) * eGen 3 0 (0 : Fin 3)) *
            (eGen 3 0 (1 : Fin 3) * eGen 3 0 (1 : Fin 3))) := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [he0_sq, he1_sq, mul_one]
  have hrev : principalReverse 3 0 μ = -μ :=
    principalReverse_blade_eq_neg_of_sq_eq_neg_one hμ
  have hmod_mu : cliffModulus 3 0 μ = 1 := cliffModulus_blade 3 0 s01
  have hnoncomm : eGen 3 0 (0 : Fin 3) * μ ≠ μ * eGen 3 0 (0 : Fin 3) := by
    rw [hmu_eq]
    have hlhs : eGen 3 0 (0 : Fin 3) * (eGen 3 0 (0 : Fin 3) * eGen 3 0 (1 : Fin 3)) =
        blade 3 0 ({(1 : Fin 3)} : Finset (Fin 3)) := by
      rw [← mul_assoc, he0_sq, one_mul, blade_singleton]
    have hrhs : (eGen 3 0 (0 : Fin 3) * eGen 3 0 (1 : Fin 3)) * eGen 3 0 (0 : Fin 3) =
        -(blade 3 0 ({(1 : Fin 3)} : Finset (Fin 3))) := by
      rw [hanti, neg_mul, mul_assoc, he0_sq, mul_one, blade_singleton]
    rw [hlhs, hrhs]
    intro heq
    have hc := congrArg (fun x ↦ cliffCoord 3 0 x ({(1 : Fin 3)} : Finset (Fin 3))) heq
    rw [cliffCoord_neg, cliffCoord_blade, ite_eq_left rfl] at hc
    linarith
  exact ⟨hμ, hrev, hmod_mu, hnoncomm⟩

private theorem gaussianFourier_integrable {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable
      (𝓕 (fun x : ℝ ↦ ((Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2) : ℝ) : ℂ)) :
        ℝ → ℂ) := by
  have hfg :
      (𝓕 (fun x : ℝ ↦ ((Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2) : ℝ) : ℂ)) :
        ℝ → ℂ) =
      fun ξ : ℝ ↦ ((Real.exp (-Real.pi ^ 2 * ξ ^ 2 / a) : ℝ) : ℂ) := by
    ext ξ
    rw [Real.fourier_eq]
    have hrew :
        (fun x : ℝ ↦ 𝐞 (-⟪x, ξ⟫_ℝ) •
          ((Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2) : ℝ) : ℂ)) =
        fun x : ℝ ↦ ((Real.sqrt (a / Real.pi) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ)) *
            Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
      ext x
      have hang : 2 * Real.pi * -⟪x, ξ⟫_ℝ = x * (-2 * Real.pi * ξ) := by
        rw [RCLike.inner_apply, conj_trivial]
        ring
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
        congrArg (fun r : ℝ ↦ (r : ℂ)) hang]
      push_cast
      rw [mul_left_comm]
      congr 1
      congr 1
      congr 1
      ring
    rw [hrew, MeasureTheory.integral_const_mul,
      fourierIntegral_gaussian (b := (a : ℂ)) (by simp [ha])
        ((-2 * Real.pi * ξ : ℝ) : ℂ)]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hcpow : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (div_nonneg (le_of_lt hpi_pos) (le_of_lt ha))]
      push_cast
      rfl
    rw [hcpow, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (div_nonneg (le_of_lt ha) (le_of_lt hpi_pos))]
    have hprod : a / Real.pi * (Real.pi / a) = 1 := by
      field_simp [Real.pi_ne_zero, ne_of_gt ha]
    rw [hprod, Real.sqrt_one, Complex.ofReal_one, one_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [ne_of_gt ha]
    ring
  rw [hfg]
  have ha_pos : 0 < Real.pi ^ 2 / a := by positivity [Real.pi_pos, ha]
  have h0 := integrable_rpow_mul_exp_neg_mul_sq ha_pos (show (-1 : ℝ) < 0 by norm_num)
  have h1 : MeasureTheory.Integrable (fun ξ : ℝ ↦ Real.exp (-Real.pi ^ 2 * ξ ^ 2 / a)) := by
    refine h0.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [Real.rpow_zero, one_mul]
    congr 1
    ring
  exact h1.ofReal

private theorem hasDerivAt_cliffGaussianTerm {p q : ℕ} (lam : Finset (Fin (p + q)) → ℝ)
    (s : Finset (Fin (p + q))) (x : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ (Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * u ^ 2)) • blade p q s)
      ((Real.sqrt (lam s / Real.pi) * (-2 * lam s * x * Real.exp (-lam s * x ^ 2))) •
        blade p q s) x := by
  have hp : HasDerivAt (fun u : ℝ ↦ -lam s * u ^ 2) (-2 * lam s * x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (-lam s) using 1
    · ext u; simp
    · simp; ring
  convert ((hp.exp).const_mul (Real.sqrt (lam s / Real.pi))).smul_const (blade p q s) using 2
  ring

private theorem differentiable_cliffGaussianDensity {p q : ℕ} (lam : Finset (Fin (p + q)) → ℝ) :
    Differentiable ℝ (cliffGaussianDensity p q lam) := by
  have heq : cliffGaussianDensity p q lam = fun x : ℝ ↦ ∑ s : Finset (Fin (p + q)),
      (Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * x ^ 2)) • blade p q s := by
    ext x
    exact cliffGaussianDensity_def p q lam x
  rw [heq]
  intro x
  exact (HasDerivAt.fun_sum fun s _ ↦ hasDerivAt_cliffGaussianTerm lam s x).differentiableAt

private theorem deriv_cliffGaussianDensity {p q : ℕ} (lam : Finset (Fin (p + q)) → ℝ) (x : ℝ) :
    deriv (cliffGaussianDensity p q lam) x = ∑ s : Finset (Fin (p + q)),
      (Real.sqrt (lam s / Real.pi) * (-2 * lam s * x * Real.exp (-lam s * x ^ 2))) •
        blade p q s := by
  have heq : cliffGaussianDensity p q lam = fun u : ℝ ↦ ∑ s : Finset (Fin (p + q)),
      (Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * u ^ 2)) • blade p q s := by
    ext u
    exact cliffGaussianDensity_def p q lam u
  rw [heq]
  exact (HasDerivAt.fun_sum fun s _ ↦ hasDerivAt_cliffGaussianTerm lam s x).deriv

private theorem integrable_cft1D_cliffGaussianDensity {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    MeasureTheory.Integrable (cft1D μ (cliffGaussianDensity p q lam)) := by
  have hcf_eq : cft1D μ (cliffGaussianDensity p q lam) =
      fun t : ℝ ↦ ∑ s : Finset (Fin (p + q)), Real.exp (-t ^ 2 / (4 * lam s)) • blade p q s := by
    ext t
    exact cliffCharFun_cliffGaussianDensity μ hlam t
  rw [hcf_eq]
  refine integrable_finset_sumN Finset.univ _ fun s _ ↦ ?_
  have ha_pos : 0 < 1 / (4 * lam s) := by positivity [hlam s]
  have h0 := integrable_rpow_mul_exp_neg_mul_sq ha_pos (show (-1 : ℝ) < 0 by norm_num)
  have h1 : MeasureTheory.Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / (4 * lam s))) := by
    refine h0.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.rpow_zero, one_mul]
    congr 1
    ring
  exact h1.smul_const (blade p q s)

private theorem memLp_coord_cliffGaussianDensity {p q : ℕ}
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) (s : Finset (Fin (p + q))) :
    MeasureTheory.MemLp (fun x ↦ cliffCoord p q (cliffGaussianDensity p q lam x) s) 2 := by
  have hcont : Continuous (fun x : ℝ ↦ cliffCoord p q (cliffGaussianDensity p q lam x) s) := by
    simp only [cliffCoord_cliffGaussianDensity]
    fun_prop
  rw [MeasureTheory.memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have h0 := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 2 * lam s by positivity [hlam s])
    (show (-1 : ℝ) < 0 by norm_num)).const_mul (Real.sqrt (lam s / Real.pi) ^ 2)
  refine h0.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [cliffCoord_cliffGaussianDensity, Real.rpow_zero, one_mul]
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

private theorem memLp_coord_deriv_cliffGaussianDensity {p q : ℕ}
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) (s : Finset (Fin (p + q))) :
    MeasureTheory.MemLp
      (fun x ↦ cliffCoord p q (deriv (cliffGaussianDensity p q lam) x) s) 2 := by
  have hcoord_d : (fun x : ℝ ↦ cliffCoord p q (deriv (cliffGaussianDensity p q lam) x) s) =
      fun x : ℝ ↦ Real.sqrt (lam s / Real.pi) *
        (-2 * lam s * x * Real.exp (-lam s * x ^ 2)) := by
    ext x
    rw [deriv_cliffGaussianDensity]
    exact cliffCoord_blade_sumN
      (fun u ↦ Real.sqrt (lam u / Real.pi) * (-2 * lam u * x * Real.exp (-lam u * x ^ 2))) s
  rw [hcoord_d]
  have hcont : Continuous (fun x : ℝ ↦ Real.sqrt (lam s / Real.pi) *
      (-2 * lam s * x * Real.exp (-lam s * x ^ 2))) := by fun_prop
  rw [MeasureTheory.memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have h0 := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 2 * lam s by positivity [hlam s])
    (show (-1 : ℝ) < 2 by norm_num)).const_mul
      ((Real.sqrt (lam s / Real.pi) * (-2 * lam s)) ^ 2)
  refine h0.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpow2 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_two x
  have hexp : Real.exp (-lam s * x ^ 2) ^ 2 = Real.exp (-(2 * lam s) * x ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    (Real.sqrt (lam s / Real.pi) * (-2 * lam s)) ^ 2 *
        (x ^ (2 : ℝ) * Real.exp (-(2 * lam s) * x ^ 2))
      = (Real.sqrt (lam s / Real.pi) * (-2 * lam s)) ^ 2 *
          (x ^ 2 * Real.exp (-lam s * x ^ 2) ^ 2) := by rw [hpow2, hexp]
    _ = (Real.sqrt (lam s / Real.pi) * (-2 * lam s * x * Real.exp (-lam s * x ^ 2))) ^ 2 := by
          ring

private theorem integrable_fourier_coord_cliffGaussianDensity {p q : ℕ}
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) (s : Finset (Fin (p + q))) :
    MeasureTheory.Integrable
      (𝓕 (fun x : ℝ ↦ (cliffCoord p q (cliffGaussianDensity p q lam x) s : ℂ)) : ℝ → ℂ) := by
  have hfun : (fun x : ℝ ↦ (cliffCoord p q (cliffGaussianDensity p q lam x) s : ℂ)) =
      fun x : ℝ ↦ ((Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * x ^ 2) : ℝ) : ℂ) := by
    ext x
    simp [cliffCoord_cliffGaussianDensity]
  rw [hfun]
  exact gaussianFourier_integrable (hlam s)

private theorem cliffGaussianDensity_zero_ne_zero {p q : ℕ}
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    cliffGaussianDensity p q lam 0 ≠ 0 := by
  intro h0
  have hc := congrArg (fun x ↦ cliffCoord p q x ∅) h0
  rw [cliffCoord_cliffGaussianDensity, cliffCoord_zero] at hc
  have hpos : 0 < Real.sqrt (lam ∅ / Real.pi) * Real.exp (-lam ∅ * (0 : ℝ) ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (div_pos (hlam ∅) Real.pi_pos)) (Real.exp_pos _)
  linarith

private theorem cliffGaussianDensity_witness_of {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    IsCliffordPDF p q (cliffGaussianDensity p q lam) ∧
    Differentiable ℝ (cliffGaussianDensity p q lam) ∧
    MeasureTheory.Integrable (cliffGaussianDensity p q lam) ∧
    MeasureTheory.Integrable (cft1D μ (cliffGaussianDensity p q lam)) ∧
    (∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • cliffGaussianDensity p q lam x)) ∧
    (∀ s : Finset (Fin (p + q)),
      MeasureTheory.MemLp (fun x ↦ cliffCoord p q (cliffGaussianDensity p q lam x) s) 2) ∧
    (∀ s : Finset (Fin (p + q)),
      MeasureTheory.MemLp (fun x ↦ cliffCoord p q (deriv (cliffGaussianDensity p q lam) x) s) 2) ∧
    (∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable
        (𝓕 (fun x : ℝ ↦ (cliffCoord p q (cliffGaussianDensity p q lam x) s : ℂ)) : ℝ → ℂ)) ∧
    cliffGaussianDensity p q lam 0 ≠ 0 := by
  have hpdf_g : IsCliffordPDF p q (cliffGaussianDensity p q lam) :=
    isCliffordPDF_cliffGaussianDensity p q hlam
  exact ⟨hpdf_g,
    differentiable_cliffGaussianDensity lam,
    hpdf_g.integrable,
    integrable_cft1D_cliffGaussianDensity μ hlam,
    fun k ↦ integrable_pow_smul_cliffGaussianDensity p q hlam k,
    fun s ↦ memLp_coord_cliffGaussianDensity hlam s,
    fun s ↦ memLp_coord_deriv_cliffGaussianDensity hlam s,
    fun s ↦ integrable_fourier_coord_cliffGaussianDensity hlam s,
    cliffGaussianDensity_zero_ne_zero hlam⟩

private theorem cl30_gaussian_witness :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
      blade 3 0 ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3))
    let lam : Finset (Fin 3) → ℝ := fun s ↦ (1 + s.card : ℝ)
    let f_gauss : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
      cliffGaussianDensity 3 0 lam
    IsCliffordPDF 3 0 f_gauss ∧
    Differentiable ℝ f_gauss ∧
    MeasureTheory.Integrable f_gauss ∧
    MeasureTheory.Integrable (cft1D μ f_gauss) ∧
    (∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f_gauss x)) ∧
    (∀ s : Finset (Fin 3), MeasureTheory.MemLp (fun x ↦ cliffCoord 3 0 (f_gauss x) s) 2) ∧
    (∀ s : Finset (Fin 3),
      MeasureTheory.MemLp (fun x ↦ cliffCoord 3 0 (deriv f_gauss x) s) 2) ∧
    (∀ s : Finset (Fin 3),
      MeasureTheory.Integrable (𝓕 (fun x : ℝ ↦ (cliffCoord 3 0 (f_gauss x) s : ℂ)) : ℝ → ℂ)) ∧
    f_gauss 0 ≠ 0 := by
  exact cliffGaussianDensity_witness_of
    (blade 3 0 ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)))
    (lam := fun s : Finset (Fin 3) ↦ (1 + s.card : ℝ))
    (fun s ↦ by positivity)

private theorem integrable_sq_mul_st2N {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable
      (fun x : ℝ ↦ x ^ 2 * ((2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2))) := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hcont : Continuous
      (fun x : ℝ ↦ x ^ 2 * ((2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2))) := by
    fun_prop (disch := intro x; positivity [Real.pi_pos])
  refine ((integrable_inv_one_add_mul_sqN ha_ne).const_mul (2 / (Real.pi * a))).mono'
    hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hpos : 0 < 1 + (a * x) ^ 2 := by positivity
  have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hax : (a * x) ^ 2 ≤ 1 + (a * x) ^ 2 := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [Real.pi_pos])]
  calc
    x ^ 2 * ((2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2))
      = (2 / (Real.pi * a)) * ((a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 2) := by
          field_simp [ha_ne, hpi_ne, hne]
    _ ≤ (2 / (Real.pi * a)) * ((1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2) := by
          gcongr
    _ = (2 / (Real.pi * a)) * (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne]

private theorem cl30_student_t_witness :
    let lam : Finset (Fin 3) → ℝ := fun s ↦ (1 + s.card : ℝ)
    let f_st : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
      fun x ↦ ∑ s : Finset (Fin 3),
        ((2 * lam s) / (Real.pi * (1 + (lam s * x) ^ 2) ^ 2)) • blade 3 0 s
    IsCliffordPDF 3 0 f_st ∧
    MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ 2) • f_st x) ∧
    ∀ s : Finset (Fin 3),
      (∀ x : ℝ, 0 < cliffCoord 3 0 (f_st x) s) ∧
      Differentiable ℝ (fun x : ℝ ↦ cliffCoord 3 0 (f_st x) s) ∧
      MeasureTheory.MemLp (deriv (fun x : ℝ ↦ Real.sqrt (cliffCoord 3 0 (f_st x) s))) 2 ∧
      MeasureTheory.Integrable (deriv (fun x : ℝ ↦ cliffCoord 3 0 (f_st x) s)) ∧
      MeasureTheory.MemLp (deriv (fun x : ℝ ↦ cliffCoord 3 0 (f_st x) s)) 2 ∧
      MeasureTheory.MemLp (deriv (fun y : ℝ ↦ Real.log (cliffCoord 3 0 (f_st y) s))) 2 ∧
      cliffCoord 3 0 (f_st 0) s ≠ 0 := by
  dsimp only
  let lam : Finset (Fin 3) → ℝ := fun s ↦ (1 + s.card : ℝ)
  have hlam : ∀ s : Finset (Fin 3), 0 < lam s := fun s ↦ by dsimp only [lam]; positivity
  have hst_coord : ∀ (x : ℝ) (s : Finset (Fin 3)),
      cliffCoord 3 0 (∑ u : Finset (Fin 3),
        ((2 * lam u) / (Real.pi * (1 + (lam u * x) ^ 2) ^ 2)) • blade 3 0 u) s =
        (2 * lam s) / (Real.pi * (1 + (lam s * x) ^ 2) ^ 2) :=
    fun x s ↦ cliffCoord30_blade_sum
      (fun u ↦ (2 * lam u) / (Real.pi * (1 + (lam u * x) ^ 2) ^ 2)) s
  have hpdf_st : IsCliffordPDF 3 0 (fun x : ℝ ↦ ∑ s : Finset (Fin 3),
      ((2 * lam s) / (Real.pi * (1 + (lam s * x) ^ 2) ^ 2)) • blade 3 0 s) := by
    rw [isCliffordPDF_iff]
    intro s
    simp_rw [hst_coord]
    exact ⟨integrable_st2N (hlam s), integral_st2N (hlam s),
      fun x ↦ by positivity [hlam s, Real.pi_pos]⟩
  have hmom2_st : MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ 2) • (∑ s : Finset (Fin 3),
      ((2 * lam s) / (Real.pi * (1 + (lam s * x) ^ 2) ^ 2)) • blade 3 0 s)) := by
    have hpt : (fun x : ℝ ↦ (x ^ 2) • (∑ s : Finset (Fin 3),
        ((2 * lam s) / (Real.pi * (1 + (lam s * x) ^ 2) ^ 2)) • blade 3 0 s)) =
        fun x : ℝ ↦ ∑ s : Finset (Fin 3),
          (x ^ 2 * ((2 * lam s) / (Real.pi * (1 + (lam s * x) ^ 2) ^ 2))) • blade 3 0 s := by
      ext x
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_smul]
    rw [hpt]
    refine integrable_finset_sumN Finset.univ _ fun s _ ↦ ?_
    exact (integrable_sq_mul_st2N (hlam s)).smul_const (blade 3 0 s)
  refine ⟨hpdf_st, hmom2_st, fun s ↦ ?_⟩
  have hfun : (fun x : ℝ ↦ cliffCoord 3 0 (∑ u : Finset (Fin 3),
      ((2 * lam u) / (Real.pi * (1 + (lam u * x) ^ 2) ^ 2)) • blade 3 0 u) s) =
      fun x : ℝ ↦ (2 * lam s) / (Real.pi * (1 + (lam s * x) ^ 2) ^ 2) := by
    ext x
    exact hst_coord x s
  have h0 : cliffCoord 3 0 (∑ u : Finset (Fin 3),
      ((2 * lam u) / (Real.pi * (1 + (lam u * (0 : ℝ)) ^ 2) ^ 2)) • blade 3 0 u) s =
      (2 * lam s) / (Real.pi * (1 + (lam s * (0 : ℝ)) ^ 2) ^ 2) := hst_coord 0 s
  have hsqrt : (fun x : ℝ ↦ Real.sqrt (cliffCoord 3 0 (∑ u : Finset (Fin 3),
      ((2 * lam u) / (Real.pi * (1 + (lam u * x) ^ 2) ^ 2)) • blade 3 0 u) s)) =
      fun x : ℝ ↦ Real.sqrt ((2 * lam s) / (Real.pi * (1 + (lam s * x) ^ 2) ^ 2)) := by
    ext x
    rw [hst_coord x s]
  have hlog : (fun y : ℝ ↦ Real.log (cliffCoord 3 0 (∑ u : Finset (Fin 3),
      ((2 * lam u) / (Real.pi * (1 + (lam u * y) ^ 2) ^ 2)) • blade 3 0 u) s)) =
      fun y : ℝ ↦ Real.log ((2 * lam s) / (Real.pi * (1 + (lam s * y) ^ 2) ^ 2)) := by
    ext y
    rw [hst_coord y s]
  have hreg := studentTDensity_reg (hlam s)
  dsimp only at hreg
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst_coord x s]; exact hreg.1 x
  · rw [hfun]; exact hreg.2.1
  · rw [hsqrt]; exact hreg.2.2.1
  · rw [hfun]; exact hreg.2.2.2.1
  · rw [hfun]; exact hreg.2.2.2.2.1
  · rw [hlog]; exact hreg.2.2.2.2.2.1
  · rw [h0]; exact hreg.2.2.2.2.2.2

/-- Comprehensive joint non-vacuity witness on the non-commutative Clifford algebra `Cℓ_{3,0}`
(`p + q = 3 ≥ 3`) with unit bivector `μ = e_1 e_2` and non-constant blade parameters:
1. `μ * μ = -1`, `principalReverse 3 0 μ = -μ`, `cliffModulus 3 0 μ = 1`, and `e_1 μ ≠ μ e_1`.
2. For the non-constant Clifford Gaussian PDF
   `f_gauss = cliffGaussianDensity 3 0 (fun s ↦ 1 + s.card)`, all hypotheses of `cft1D_inversion`,
   `cft1D_plancherel`, `szokefalvi_nagy_inequality`, `cliffCharFun_inversion`,
   `iteratedDeriv_cliffCharFun`, and `cliffVariance_eq_charFun_deriv` hold simultaneously
   (`IsCliffordPDF`, `Differentiable`, `Integrable`, `Integrable (cft1D μ f)`, `MemLp` of
   coordinates and derivative coordinates, `Integrable` of coordinate Fourier transforms, all
   polynomial moments integrable, and `f_gauss 0 ≠ 0`).
3. For the non-constant Student-`t`-type Clifford PDF
   `f_st(x) = ∑ Σ, (2 a_Σ / (π (1 + (a_Σ x)²)²)) e_Σ` with `a_Σ = 1 + #Σ`, all regularity
   hypotheses of Theorem 4.7 (`clifford_fisher_second_moment_uncertainty` and
   `clifford_spectral_uncertainty_repaired`) hold simultaneously on every blade coordinate `s`. -/
theorem joint_nonvacuity_cl30_witness :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
      blade 3 0 ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3))
    let lam : Finset (Fin 3) → ℝ := fun s ↦ (1 + s.card : ℝ)
    let f_gauss : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
      cliffGaussianDensity 3 0 lam
    let f_st : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
      fun x ↦ ∑ s : Finset (Fin 3),
        ((2 * lam s) / (Real.pi * (1 + (lam s * x) ^ 2) ^ 2)) • blade 3 0 s
    (μ * μ = -1 ∧
      principalReverse 3 0 μ = -μ ∧
      cliffModulus 3 0 μ = 1 ∧
      eGen 3 0 (0 : Fin 3) * μ ≠ μ * eGen 3 0 (0 : Fin 3)) ∧
    (IsCliffordPDF 3 0 f_gauss ∧
      Differentiable ℝ f_gauss ∧
      MeasureTheory.Integrable f_gauss ∧
      MeasureTheory.Integrable (cft1D μ f_gauss) ∧
      (∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f_gauss x)) ∧
      (∀ s : Finset (Fin 3), MeasureTheory.MemLp (fun x ↦ cliffCoord 3 0 (f_gauss x) s) 2) ∧
      (∀ s : Finset (Fin 3),
        MeasureTheory.MemLp (fun x ↦ cliffCoord 3 0 (deriv f_gauss x) s) 2) ∧
      (∀ s : Finset (Fin 3),
        MeasureTheory.Integrable (𝓕 (fun x : ℝ ↦ (cliffCoord 3 0 (f_gauss x) s : ℂ)) : ℝ → ℂ)) ∧
      f_gauss 0 ≠ 0) ∧
    (IsCliffordPDF 3 0 f_st ∧
      MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ 2) • f_st x) ∧
      ∀ s : Finset (Fin 3),
        (∀ x : ℝ, 0 < cliffCoord 3 0 (f_st x) s) ∧
        Differentiable ℝ (fun x : ℝ ↦ cliffCoord 3 0 (f_st x) s) ∧
        MeasureTheory.MemLp (deriv (fun x : ℝ ↦ Real.sqrt (cliffCoord 3 0 (f_st x) s))) 2 ∧
        MeasureTheory.Integrable (deriv (fun x : ℝ ↦ cliffCoord 3 0 (f_st x) s)) ∧
        MeasureTheory.MemLp (deriv (fun x : ℝ ↦ cliffCoord 3 0 (f_st x) s)) 2 ∧
        MeasureTheory.MemLp (deriv (fun y : ℝ ↦ Real.log (cliffCoord 3 0 (f_st y) s))) 2 ∧
        cliffCoord 3 0 (f_st 0) s ≠ 0) :=
  ⟨cl30_bivector_props, cl30_gaussian_witness, cl30_student_t_witness⟩

end Papers.arxiv_2305_02048
