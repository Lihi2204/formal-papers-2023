module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "Extended
   Blumberg-Dieckmann Series", arXiv:2306.12565, https://arxiv.org/abs/2306.12565. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12565.ComplexDigamma
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Complex Branch-Cut Bounds for Cube-Root Triplication (`arXiv:2306.12565`)

Establishes the complex exponential evaluation and principal-branch `|Im| < π` bound on
`{a : ℂ | 0 < a.re}` for Example 5 in `Papers/arxiv_2306_12565/LogGammaEvaluations.lean`.

## Main declarations

- `Papers.arxiv_2306_12565.exp_deriv_cube_root_triplication`: exponential evaluation across
  `0 < a.re` for Example 5.
- `Papers.arxiv_2306_12565.abs_im_deriv_cube_root_triplication_lt_pi`: Frullani-integral
  representation and `|Im| < π` bound across `0 < a.re` for Example 5.
-/

public section

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2306_12565

private noncomputable def zetaD5 (u : ℂ) : ℂ :=
  deriv (fun s ↦ Complex.hurwitzZetaCont s u) 0

private noncomputable def ex5Lhs (a : ℂ) : ℂ :=
  (-1 : ℂ) ^ (1 / 3 : ℂ) *
      deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0 -
    (-1 : ℂ) ^ (2 / 3 : ℂ) *
      deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0

private lemma ex5Lhs_eq_zetaD {a : ℂ} (ha : 0 < a.re) :
    ex5Lhs a = zetaD5 (a / 3) - 2 * zetaD5 ((a + 1) / 3) + zetaD5 ((a + 2) / 3) := by
  obtain ⟨hη3, hω_eq, hω3, hω1, hmη3, hmη1, hcyc, _⟩ := eta_cube_props
  set η : ℂ := (-1 : ℂ) ^ (1 / 3 : ℂ)
  set ω : ℂ := (-1 : ℂ) ^ (2 / 3 : ℂ)
  let zc : ℕ → ℂ → ℂ := fun r s ↦ Complex.hurwitzZetaCont s ((a + (r : ℂ)) / 3)
  have har : ∀ r : ℕ, 0 < ((a + (r : ℂ)) / 3).re := fun r ↦ by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have h_eval (z : ℂ) (hz3 : z ^ 3 = 1) (hz1 : z ≠ 1) :
      deriv (fun s ↦ Complex.hurwitzLerchCont z s a) 0 =
        -(Real.log 3 : ℂ) * ∑ r ∈ Finset.range 3, z ^ r * zc r 0 +
          ∑ r ∈ Finset.range 3, z ^ r * deriv (zc r) 0 := by
    have hz_cyc : 1 + z + z ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hz3 : (z - 1) * (1 + z + z ^ 2) = 0)).resolve_left
        (sub_ne_zero.mpr hz1)
    have hsum_z : ∑ r ∈ Finset.range 3, z ^ r = 0 := by
      simp only [Finset.sum_range_succ, pow_zero, pow_one]; linear_combination hz_cyc
    have hev : (fun s : ℂ ↦ Complex.hurwitzLerchCont z s a) =ᶠ[𝓝 (0 : ℂ)]
        fun s : ℂ ↦ (3 : ℂ) ^ (-s) * ∑ r ∈ Finset.range 3, z ^ r * zc r s := by
      filter_upwards [isOpen_re_gt_neg_one_sdiff_one.mem_nhds
        (by norm_num : (0 : ℂ) ∈ {s : ℂ | -1 < s.re ∧ s ≠ 1})] with s hs
      rw [hurwitzLerchCont_cube_root_eq hz3 hz1 ha hs.1]
      congr 1
      simp_rw [Complex.hurwitzZetaReg_eq_sub_inv hs.2, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hsum_z, zero_mul, sub_zero]
      rfl
    have hd3 : HasDerivAt (fun s : ℂ ↦ (3 : ℂ) ^ (-s)) (-(Real.log 3 : ℂ)) 0 := by
      simpa only [Complex.ofReal_ofNat] using
        hasDerivAt_pos_cpow_neg_zero (by norm_num : (0 : ℝ) < 3)
    have hd_sum : HasDerivAt (fun s : ℂ ↦ ∑ r ∈ Finset.range 3, z ^ r * zc r s)
        (∑ r ∈ Finset.range 3, z ^ r * deriv (zc r) 0) 0 :=
      HasDerivAt.fun_sum fun r _ ↦ ((Complex.differentiableOn_hurwitzZetaCont
        (har r)).differentiableAt (isOpen_re_gt_neg_one_sdiff_one.mem_nhds
        (by norm_num))).hasDerivAt.const_mul _
    rw [hev.deriv_eq, (hd3.fun_mul hd_sum).deriv]
    simp only [neg_zero, Complex.cpow_zero, one_mul]
  have hcomb (g : ℕ → ℂ) :
      η * ∑ r ∈ Finset.range 3, ω ^ r * g r - ω * ∑ r ∈ Finset.range 3, (-η) ^ r * g r =
        g 0 - 2 * g 1 + g 2 := by
    simp only [Finset.sum_range_succ, pow_zero, pow_one, mul_add]; rw [hω_eq]
    have c0 : η - η ^ 2 = 1 := by linear_combination -hcyc
    have c1 : η * η ^ 2 - η ^ 2 * (-η) = -2 := by linear_combination 2 * hη3
    have c2 : η * (η ^ 2) ^ 2 - η ^ 2 * (-η) ^ 2 = 1 := by
      linear_combination (η ^ 2 - η) * hη3 - hcyc
    linear_combination g 0 * c0 + g 1 * c1 + g 2 * c2
  dsimp [ex5Lhs]
  rw [h_eval ω hω3 hω1, h_eval (-η) hmη3 hmη1]
  let S0 (z : ℂ) := ∑ r ∈ Finset.range 3, z ^ r * zc r 0
  let S1 (z : ℂ) := ∑ r ∈ Finset.range 3, z ^ r * deriv (zc r) 0
  have hlin : η * (-(Real.log 3 : ℂ) * S0 ω + S1 ω) -
        ω * (-(Real.log 3 : ℂ) * S0 (-η) + S1 (-η)) =
      -(Real.log 3 : ℂ) * (η * S0 ω - ω * S0 (-η)) + (η * S1 ω - ω * S1 (-η)) := by ring
  change η * (-(Real.log 3 : ℂ) * S0 ω + S1 ω) - ω * (-(Real.log 3 : ℂ) * S0 (-η) + S1 (-η)) = _
  rw [hlin, hcomb, hcomb]
  have hz0 : zc 0 0 - 2 * zc 1 0 + zc 2 0 = 0 := by
    dsimp [zc]; simp only [Complex.hurwitzZetaCont_zero]; push_cast; ring
  rw [hz0, mul_zero, zero_add]
  dsimp [zc, zetaD5]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one]

/-- **Example 5 Exponential Form (`main.tex:268-276`)**: holds across `{a : ℂ | 0 < a.re}`. -/
theorem exp_deriv_cube_root_triplication {a : ℂ} (ha : 0 < a.re) :
    Complex.exp ((-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0 -
      (-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0) =
      2 * (Real.pi : ℂ) * (3 : ℂ) ^ (1 / 2 - a) * Complex.Gamma a /
        Complex.Gamma ((a + 1) / 3) ^ 3 := by
  change Complex.exp (ex5Lhs a) = _
  rw [ex5Lhs_eq_zetaD ha, Complex.exp_add, Complex.exp_sub,
    show Complex.exp (2 * zetaD5 ((a + 1) / 3)) = (Complex.exp (zetaD5 ((a + 1) / 3))) ^ 2 by
      rw [← Complex.exp_nat_mul]; congr 1]
  dsimp [zetaD5]
  rw [exp_deriv_hurwitzZetaCont_zero (by simp; linarith),
    exp_deriv_hurwitzZetaCont_zero (by simp; linarith),
    exp_deriv_hurwitzZetaCont_zero (by simp; linarith)]
  have hsq_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hg1_ne : Complex.Gamma ((a + 1) / 3) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [← complex_gamma_triplication ha]
  field_simp [hsq_ne, hg1_ne]

private noncomputable def ex5Ker (t : ℝ) : ℝ :=
  ((1 - Real.exp (-t)) / t) * Real.exp (-t) *
    ((1 + Real.exp (-t)) / (1 + Real.exp (-t) + Real.exp (-2 * t)))

private lemma ex5Ker_pos {t : ℝ} (ht : 0 < t) : 0 < ex5Ker t := by
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have he1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have he2 : 0 < Real.exp (-2 * t) := Real.exp_pos _
  dsimp [ex5Ker]; positivity

private lemma ex5Ker_le_exp_neg {t : ℝ} (ht : 0 < t) : ex5Ker t ≤ Real.exp (-t) := by
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have he2 : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have h1 : (1 - Real.exp (-t)) / t ≤ 1 := by
    rw [div_le_one ht]; linarith [Real.add_one_le_exp (-t)]
  have h2 : (1 + Real.exp (-t)) / (1 + Real.exp (-t) + Real.exp (-2 * t)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  dsimp [ex5Ker]
  have hp1 : 0 ≤ (1 - Real.exp (-t)) / t :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))) ht.le
  calc ((1 - Real.exp (-t)) / t) * Real.exp (-t) *
        ((1 + Real.exp (-t)) / (1 + Real.exp (-t) + Real.exp (-2 * t)))
      ≤ (1 * Real.exp (-t)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 he.le) h2 (by positivity) (by positivity)
    _ = Real.exp (-t) := by ring

private lemma continuousOn_ex5Ker : ContinuousOn ex5Ker (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
  have ht0 : t ≠ 0 := ht.ne'
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have he2 : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hden : 1 + Real.exp (-t) + Real.exp (-2 * t) ≠ 0 := by positivity
  unfold ex5Ker; fun_prop (disch := assumption)

private lemma integrableOn_ex5Ker_exp {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-a * (t : ℂ)) * (ex5Ker t : ℂ)) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.exp (-a * (t : ℂ)) * (ex5Ker t : ℂ))
      (Set.Ioi 0) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (Complex.continuous_ofReal.continuousOn.comp continuousOn_ex5Ker (mapsTo_univ _ _))
  refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) ↦ ?_))
  rw [norm_mul, Complex.norm_exp, show (-a * (t : ℂ)).re = -a.re * t by simp,
    Complex.norm_real, Real.norm_of_nonneg (ex5Ker_pos ht).le, show (-1 : ℝ) * t = -t by ring]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) (ex5Ker_le_exp_neg ht)
    (ex5Ker_pos ht).le zero_le_one).trans_eq (one_mul _)

private lemma differentiableOn_ex5Ker_integral :
    DifferentiableOn ℂ (fun a : ℂ ↦
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-a * (t : ℂ)) * (ex5Ker t : ℂ))
      {a : ℂ | 0 < a.re} := fun a₀ (ha₀ : 0 < a₀.re) ↦ by
  let U : Set ℂ := {a : ℂ | 0 < a.re}
  have hU : U ∈ 𝓝 a₀ := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha₀
  let F : ℂ → ℝ → ℂ := fun a t ↦ Complex.exp (-a * (t : ℂ)) * (ex5Ker t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun a t ↦ -(t : ℂ) * Complex.exp (-a * (t : ℂ)) * (ex5Ker t : ℂ)
  let bound : ℝ → ℝ := fun t ↦ 2 * Real.exp (-(1 / 2 : ℝ) * t)
  have hF_meas : ∀ᶠ a in 𝓝 a₀, AEStronglyMeasurable (F a) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hU] with a ha; exact (integrableOn_ex5Ker_exp ha).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' a₀) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    exact (((Complex.continuous_ofReal.neg.continuousOn.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mul
      (Complex.continuous_ofReal.continuousOn.comp continuousOn_ex5Ker
        (mapsTo_univ _ _))) t ht)
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ a ∈ U, ‖F' a t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) a (ha : 0 < a.re)
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
      Complex.norm_exp, show (-a * (t : ℂ)).re = -a.re * t by simp,
      Complex.norm_real, Real.norm_of_nonneg (ex5Ker_pos ht).le]
    have h1 : Real.exp (-a.re * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : t * Real.exp (-t) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * t) := by
      have ht2 : t ≤ 2 * Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
      calc t * Real.exp (-t) ≤ (2 * Real.exp (t / 2)) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right ht2 (Real.exp_pos _).le
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc t * Real.exp (-a.re * t) * ex5Ker t
        ≤ t * 1 * Real.exp (-t) := mul_le_mul (mul_le_mul_of_nonneg_left h1 ht.le)
          (ex5Ker_le_exp_neg ht) (ex5Ker_pos ht).le (by positivity)
      _ = t * Real.exp (-t) := by ring
      _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * t) := h2
  have bound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    change Integrable (fun t : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * t)) (volume.restrict (Set.Ioi 0))
    exact (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 2
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ a ∈ U,
      HasDerivAt (F · t) (F' a t) a := by
    filter_upwards with t a _
    dsimp [F, F']
    have h1 : HasDerivAt (fun z : ℂ ↦ -z * (t : ℂ)) (-(t : ℂ)) a := by
      simpa using ((hasDerivAt_id' a).neg.mul_const (t : ℂ))
    exact (h1.cexp.mul_const (ex5Ker t : ℂ)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF_meas
    (integrableOn_ex5Ker_exp ha₀) hF'_meas h_bound bound_int
    h_diff).2.differentiableAt.differentiableWithinAt

private lemma integrableOn_exp_sub_div {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-p * t) - Real.exp (-q * t)) / t) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun ht ↦ (le_or_gt t 1).imp (fun h ↦ ⟨ht, h⟩) id,
      fun h ↦ h.elim And.left (fun ht ↦ by linarith)⟩
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (Real.exp (-p * t) - Real.exp (-q * t)) / t) (Set.Ioi 0) := by
    intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'; fun_prop (disch := assumption)
  rw [hsplit]
  have h1 : IntegrableOn (fun t : ℝ ↦ (Real.exp (-p * t) - Real.exp (-q * t)) / t)
      (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := |p - q|) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_))
    have hlip : |Real.exp (-p * t) - Real.exp (-q * t)| ≤ |p - q| * t := by
      rcases eq_or_ne p q with rfl | hpq
      · simp
      · have hcont_e : ContinuousOn Real.exp
            (Set.Icc (min (-p * t) (-q * t)) (max (-p * t) (-q * t))) :=
          Real.continuous_exp.continuousOn
        have hd_e : ∀ u ∈ Set.Ioo (min (-p * t) (-q * t)) (max (-p * t) (-q * t)),
            HasDerivAt Real.exp (Real.exp u) u := fun u _ ↦ Real.hasDerivAt_exp u
        have hlt : min (-p * t) (-q * t) < max (-p * t) (-q * t) :=
          min_lt_max.mpr (fun h ↦ hpq (by nlinarith [ht.1]))
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt hcont_e hd_e
        have hc_le : Real.exp c ≤ 1 := Real.exp_le_one_iff.mpr
          (hc.2.le.trans (max_le (by nlinarith [ht.1]) (by nlinarith [ht.1])))
        have hex : |Real.exp (-p * t) - Real.exp (-q * t)| =
            Real.exp c * |-p * t - -q * t| := by
          rcases lt_or_gt_of_ne hpq with h | h
          · have hmn : min (-p * t) (-q * t) = -q * t := min_eq_right (by nlinarith [ht.1])
            have hmx : max (-p * t) (-q * t) = -p * t := max_eq_left (by nlinarith [ht.1])
            rw [hmn, hmx] at hslope
            have hdn : -p * t - -q * t ≠ 0 := fun e ↦ hpq (by nlinarith [ht.1])
            have hd := (div_eq_iff hdn).mp hslope.symm
            rw [show Real.exp (-p * t) - Real.exp (-q * t) =
              Real.exp c * (-p * t - -q * t) by linarith,
              abs_mul, abs_of_pos (Real.exp_pos c)]
          · have hmn : min (-p * t) (-q * t) = -p * t := min_eq_left (by nlinarith [ht.1])
            have hmx : max (-p * t) (-q * t) = -q * t := max_eq_right (by nlinarith [ht.1])
            rw [hmn, hmx] at hslope
            have hdn : -q * t - -p * t ≠ 0 := fun e ↦ hpq (by nlinarith [ht.1])
            have hd := (div_eq_iff hdn).mp hslope.symm
            rw [show Real.exp (-p * t) - Real.exp (-q * t) =
              Real.exp c * (-p * t - -q * t) by linarith,
              abs_mul, abs_of_pos (Real.exp_pos c)]
        rw [hex, show -p * t - -q * t = -(p - q) * t by ring, abs_mul, abs_neg,
          abs_of_pos ht.1]
        exact (mul_le_mul_of_nonneg_right hc_le
          (mul_nonneg (abs_nonneg (p - q)) ht.1.le)).trans_eq (one_mul _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
    exact (div_le_div_of_nonneg_right hlip ht.1.le).trans_eq
      (mul_div_cancel_right₀ _ ht.1.ne')
  have h2 : IntegrableOn (fun t : ℝ ↦ (Real.exp (-p * t) - Real.exp (-q * t)) / t)
      (Set.Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -p < 0) 1).add
      (integrableOn_exp_mul_Ioi (by linarith : -q < 0) 1)).mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 1 < t) ↦ ?_))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < t), div_eq_inv_mul]
    have htinv : t⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr ht.le
    have habs : |Real.exp (-p * t) - Real.exp (-q * t)| ≤
        Real.exp (-p * t) + Real.exp (-q * t) :=
      (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)])
    exact (mul_le_mul htinv habs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact h1.union h2

private lemma frullani_exp_sub {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-p * t) - Real.exp (-q * t)) / t =
      Real.log (q / p) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (Real.exp (-(p * t)) - Real.exp (-(q * t))))
      (Set.Ioi 0) :=
    (integrableOn_exp_sub_div hp hq).congr_fun
      (fun t _ ↦ by dsimp only; simp_rw [← neg_mul]; rw [div_eq_inv_mul]) measurableSet_Ioi
  have hL : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    have h0 := ((Real.continuous_exp.comp continuous_neg).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using h0
  have hfr := Frullani.integral_Ioi_eq (f := fun t : ℝ ↦ Real.exp (-t)) (L := 1) (R := 0)
    ((Real.continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    hp hq hL (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    (by simpa only [smul_eq_mul] using hint)
  simpa only [smul_eq_mul, sub_zero, mul_one, ← neg_mul, div_eq_inv_mul] using hfr

private lemma ex5Lhs_tendsto_zero_real {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ex5Lhs ((x + 3 * (N : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
  let u : ℕ → ℂ := fun N ↦ (((x / 3 + (N : ℝ) : ℝ) : ℂ))
  have heq : (fun N : ℕ ↦ ex5Lhs ((x + 3 * (N : ℝ) : ℝ) : ℂ)) =ᶠ[atTop]
      fun N : ℕ ↦
        (u N * Complex.log (1 + 1 / (3 * u N + 1)) - 1 / 3) -
          (u N * Complex.log (1 + 1 / (3 * u N)) - 1 / 3) +
          ((1 / 3 : ℂ) * Complex.log (1 + 1 / (3 * u N)) +
            (1 / 6 : ℂ) * Complex.log (1 + 2 / (3 * u N))) +
          (1 / 2 : ℂ) * (emRem (u N) - 2 * emRem (u N + 1 / 3) + emRem (u N + 2 / 3)) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hu_re : 2 < (u N).re := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      simp only [u, Complex.ofReal_re]; linarith
    have hu_ne : u N ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hu_re; linarith
    have h3u1_ne : 3 * u N + 1 ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h
      simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat,
        zero_mul, sub_zero, Complex.one_re, Complex.zero_re] at hr
      linarith
    have hu13_ne : u N + 1 / 3 ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.zero_re] at hr
      linarith
    have hu13_re : 0 < (u N + 1 / 3).re := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith
    have hu23_re : 0 < (u N + 2 / 3).re := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.re_ofNat]; linarith
    rw [ex5Lhs_eq_zetaD (by simp only [Complex.ofReal_re]; positivity)]
    rw [show (((x + 3 * (N : ℝ) : ℝ) : ℂ) / 3) = u N by dsimp [u]; push_cast; ring,
      show (((x + 3 * (N : ℝ) : ℝ) : ℂ) + 1) / 3 = u N + 1 / 3 by dsimp [u]; push_cast; ring,
      show (((x + 3 * (N : ℝ) : ℝ) : ℂ) + 2) / 3 = u N + 2 / 3 by dsimp [u]; push_cast; ring]
    dsimp [zetaD5]
    rw [deriv_hurwitzZetaCont_zero_eq_binet (by linarith),
      deriv_hurwitzZetaCont_zero_eq_binet hu13_re,
      deriv_hurwitzZetaCont_zero_eq_binet hu23_re]
    have hl1 : Complex.log (u N + 1 / 3) - Complex.log (u N) =
        Complex.log (1 + 1 / (3 * u N)) := by
      rw [← log_div_of_re_pos hu13_re (by linarith)]
      congr 1; field_simp [hu_ne]
    have hl2 : Complex.log (u N + 2 / 3) - Complex.log (u N + 1 / 3) =
        Complex.log (1 + 1 / (3 * u N + 1)) := by
      rw [← log_div_of_re_pos hu23_re hu13_re]
      congr 1
      rw [div_eq_iff hu13_ne, one_add_div h3u1_ne, div_mul_eq_mul_div, eq_div_iff h3u1_ne]
      ring
    have hl3 : Complex.log (u N + 2 / 3) - Complex.log (u N) =
        Complex.log (1 + 2 / (3 * u N)) := by
      rw [← log_div_of_re_pos hu23_re (by linarith)]
      congr 1; field_simp [hu_ne]
    linear_combination u N * hl2 - u N * hl1 + (1 / 3 : ℂ) * hl1 + (1 / 6 : ℂ) * hl3
  rw [tendsto_congr' heq]
  have hu_norm_atTop : Tendsto (fun N : ℕ ↦ ‖u N‖) atTop atTop := by
    have h_eq : (fun N : ℕ ↦ ‖u N‖) = fun N : ℕ ↦ x / 3 + (N : ℝ) := funext fun N ↦ by
      have hp : 0 ≤ x / 3 + (N : ℝ) := by positivity
      simp only [u, Complex.norm_real, Real.norm_of_nonneg hp]
    rw [h_eq]; exact tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have ht1 : Tendsto (fun N : ℕ ↦ u N * Complex.log (1 + 1 / (3 * u N + 1)) - 1 / 3)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      ((tendsto_const_nhds (x := (2 : ℝ) / 9)).div_atTop hu_norm_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hu_re : 2 < (u N).re := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      simp only [u, Complex.ofReal_re]; linarith
    have hnorm_u : 2 ≤ ‖u N‖ := hu_re.le.trans (Complex.re_le_norm _)
    have hu_norm_eq : ‖u N‖ = (u N).re := by
      dsimp [u]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3u1_ge : 3 * ‖u N‖ ≤ ‖3 * u N + 1‖ := by
      have hre : 3 * (u N).re ≤ (3 * u N + 1).re := by
        simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat,
          zero_mul, sub_zero, Complex.one_re]
        linarith
      rw [hu_norm_eq]
      exact hre.trans (Complex.re_le_norm _)
    have h12 : ‖1 / (3 * u N + 1)‖ ≤ 1 / (3 * ‖u N‖) := by
      rw [norm_div, norm_one]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) h3u1_ge
    have hz_le : ‖1 / (3 * u N + 1)‖ ≤ 1 / 2 :=
      h12.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have h3u1_ne : 3 * u N + 1 ≠ 0 := fun h ↦ by rw [h, norm_zero] at h3u1_ge; linarith
    have hlog := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz_le (by norm_num))
    have hinv2 : (1 - ‖1 / (3 * u N + 1)‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hid : u N * (1 / (3 * u N + 1)) + 1 / (3 * (3 * u N + 1)) = 1 / 3 := by
      have hne' : u N * 3 + 1 ≠ 0 := fun h ↦ h3u1_ne (by linear_combination h)
      field_simp [h3u1_ne, hne']
    rw [show u N * Complex.log (1 + 1 / (3 * u N + 1)) - 1 / 3 =
        u N * (Complex.log (1 + 1 / (3 * u N + 1)) - 1 / (3 * u N + 1)) -
          1 / (3 * (3 * u N + 1)) by linear_combination hid]
    have hsq : ‖1 / (3 * u N + 1)‖ ^ 2 * (1 - ‖1 / (3 * u N + 1)‖)⁻¹ / 2 ≤
        (1 / (3 * ‖u N‖)) ^ 2 * 2 / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h12 2) hinv2
          (inv_nonneg.mpr (by linarith)) (by positivity))
        zero_le_two
    have hb1 : ‖u N * (Complex.log (1 + 1 / (3 * u N + 1)) - 1 / (3 * u N + 1))‖ ≤
        1 / (9 * ‖u N‖) := by
      rw [norm_mul]
      calc ‖u N‖ * ‖Complex.log (1 + 1 / (3 * u N + 1)) - 1 / (3 * u N + 1)‖
          ≤ ‖u N‖ * (‖1 / (3 * u N + 1)‖ ^ 2 * (1 - ‖1 / (3 * u N + 1)‖)⁻¹ / 2) :=
            mul_le_mul_of_nonneg_left hlog (norm_nonneg _)
        _ ≤ ‖u N‖ * ((1 / (3 * ‖u N‖)) ^ 2 * 2 / 2) :=
            mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
        _ = 1 / (9 * ‖u N‖) := by field_simp [(by linarith : ‖u N‖ ≠ 0)]; ring
    have hb2 : ‖1 / (3 * (3 * u N + 1))‖ ≤ 1 / (9 * ‖u N‖) := by
      rw [norm_div, norm_one, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    refine (norm_sub_le _ _).trans (le_trans (add_le_add hb1 hb2) ?_)
    ring_nf; exact le_rfl
  have ht2 : Tendsto (fun N : ℕ ↦ u N * Complex.log (1 + 1 / (3 * u N)) - 1 / 3)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      ((tendsto_const_nhds (x := (1 : ℝ) / 9)).div_atTop hu_norm_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hu_re : 2 < (u N).re := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      simp only [u, Complex.ofReal_re]; linarith
    have hnorm_u : 2 ≤ ‖u N‖ := hu_re.le.trans (Complex.re_le_norm _)
    have hu_ne : u N ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm_u; linarith
    have h3u_norm : ‖3 * u N‖ = 3 * ‖u N‖ := by rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have h12 : ‖1 / (3 * u N)‖ = 1 / (3 * ‖u N‖) := by rw [norm_div, norm_one, h3u_norm]
    have hz_le : ‖1 / (3 * u N)‖ ≤ 1 / 2 := by
      rw [h12, one_div]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hlog := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz_le (by norm_num))
    have hinv2 : (1 - ‖1 / (3 * u N)‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hinv2' : (1 - 1 / (3 * ‖u N‖))⁻¹ ≤ 2 := h12 ▸ hinv2
    have hid : u N * (1 / (3 * u N)) = 1 / 3 := by field_simp [hu_ne]
    rw [show u N * Complex.log (1 + 1 / (3 * u N)) - 1 / 3 =
        u N * (Complex.log (1 + 1 / (3 * u N)) - 1 / (3 * u N)) by linear_combination hid,
      norm_mul]
    have hsq : ‖1 / (3 * u N)‖ ^ 2 * (1 - ‖1 / (3 * u N)‖)⁻¹ / 2 ≤
        (1 / (3 * ‖u N‖)) ^ 2 * 2 / 2 := by
      rw [h12]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv2' (by positivity)) zero_le_two
    calc ‖u N‖ * ‖Complex.log (1 + 1 / (3 * u N)) - 1 / (3 * u N)‖
        ≤ ‖u N‖ * (‖1 / (3 * u N)‖ ^ 2 * (1 - ‖1 / (3 * u N)‖)⁻¹ / 2) :=
          mul_le_mul_of_nonneg_left hlog (norm_nonneg _)
      _ ≤ ‖u N‖ * ((1 / (3 * ‖u N‖)) ^ 2 * 2 / 2) :=
          mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      _ = (1 / 9 : ℝ) / ‖u N‖ := by field_simp [(by linarith : ‖u N‖ ≠ 0)]; ring
  have hinv_u : Tendsto (fun N : ℕ ↦ 1 / (3 * u N)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      ((tendsto_const_nhds (x := (1 : ℝ) / 3)).div_atTop hu_norm_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun N ↦ ?_)
    rw [norm_div, norm_one, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, div_div]
  have hlog1 : Tendsto (fun N : ℕ ↦ Complex.log (1 + 1 / (3 * u N))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + 1 / (3 * u N)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hinv_u
    simpa only [Function.comp_def, Complex.log_one] using
      (Complex.hasDerivAt_log (by norm_num : (1 : ℂ) ∈ Complex.slitPlane)).continuousAt.tendsto.comp
        h1
  have hlog2 : Tendsto (fun N : ℕ ↦ Complex.log (1 + 2 / (3 * u N))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ ↦ 1 + 2 / (3 * u N)) atTop (𝓝 1) := by
      have hm : Tendsto (fun N : ℕ ↦ (2 : ℂ) * (1 / (3 * u N))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℂ))).mul hinv_u
      have h2_eq : (fun N : ℕ ↦ 1 + 2 / (3 * u N)) =
          fun N : ℕ ↦ 1 + (2 : ℂ) * (1 / (3 * u N)) := funext fun N ↦ by ring
      rw [h2_eq]
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hm
    simpa only [Function.comp_def, Complex.log_one] using
      (Complex.hasDerivAt_log (by norm_num : (1 : ℂ) ∈ Complex.slitPlane)).continuousAt.tendsto.comp
        h2
  have hem_lim : ∀ c : ℝ, 0 ≤ c → Tendsto (fun N : ℕ ↦ emRem (u N + (c : ℂ))) atTop (𝓝 0) :=
    fun c hc ↦ by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (((tendsto_const_nhds (x := x / 3)).add_atTop tendsto_natCast_atTop_atTop).atTop_add
            (tendsto_const_nhds (x := c - 1))))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hre : 1 < (u N + (c : ℂ)).re := by
        simp only [u, Complex.add_re, Complex.ofReal_re]; linarith
      refine (norm_emRem_le hre).trans_eq ?_
      simp only [u, Complex.add_re, Complex.ofReal_re]; ring
  have ht3 : Tendsto (fun N : ℕ ↦ (1 / 3 : ℂ) * Complex.log (1 + 1 / (3 * u N)) +
      (1 / 6 : ℂ) * Complex.log (1 + 2 / (3 * u N))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 / 3 : ℂ))).mul hlog1).add
      ((tendsto_const_nhds (x := (1 / 6 : ℂ))).mul hlog2)
  have ht4 : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℂ) * (emRem (u N) - 2 * emRem (u N + 1 / 3) + emRem (u N + 2 / 3)))
      atTop (𝓝 0) := by
    have ha0 := hem_lim 0 le_rfl
    have ha1 := hem_lim (1 / 3) (by norm_num)
    have ha2 := hem_lim (2 / 3) (by norm_num)
    simp only [Complex.ofReal_zero, add_zero,
      show ((1 / 3 : ℝ) : ℂ) = 1 / 3 by norm_num,
      show ((2 / 3 : ℝ) : ℂ) = 2 / 3 by norm_num] at ha0 ha1 ha2
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul
      ((ha0.sub ((tendsto_const_nhds (x := (2 : ℂ))).mul ha1)).add ha2)
  simpa using ((ht1.sub ht2).add ht3).add ht4

private lemma ex5Lhs_eq_frullani_on_Ioi {x : ℝ} (hx : 0 < x) :
    ex5Lhs (x : ℂ) = Complex.log (((x : ℂ) + 1) / (x : ℂ)) -
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (t : ℂ)) * (ex5Ker t : ℂ) := by
  let g₁ : ℝ → ℂ := fun u ↦ ex5Lhs (u : ℂ)
  let g₂ : ℝ → ℂ := fun u ↦
    Complex.log (((u : ℂ) + 1) / (u : ℂ)) -
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ) * (t : ℂ)) * (ex5Ker t : ℂ)
  have hg₁_real : ∀ {u : ℝ}, 0 < u →
      g₁ u = ((Real.log (Real.Gamma (u / 3) * Real.Gamma ((u + 2) / 3) /
        Real.Gamma ((u + 1) / 3) ^ 2) : ℝ) : ℂ) := fun {u} hu ↦ by
    dsimp [g₁]
    rw [ex5Lhs_eq_zetaD (by simp [hu])]
    dsimp [zetaD5]
    rw [show ((u : ℂ) / 3) = ((u / 3 : ℝ) : ℂ) by push_cast; rfl,
      show (((u : ℂ) + 1) / 3) = (((u + 1) / 3 : ℝ) : ℂ) by push_cast; rfl,
      show (((u : ℂ) + 2) / 3) = (((u + 2) / 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.deriv_hurwitzZetaCont_zero (by positivity),
      Complex.deriv_hurwitzZetaCont_zero (by positivity),
      Complex.deriv_hurwitzZetaCont_zero (by positivity)]
    have gp : ∀ {r : ℝ}, 0 < r → Real.Gamma r ≠ 0 := fun hr ↦ (Real.Gamma_pos_of_pos hr).ne'
    rw [Real.log_div (mul_ne_zero (gp (by positivity)) (gp (by positivity)))
        (pow_ne_zero 2 (gp (by positivity))),
      Real.log_mul (gp (by positivity)) (gp (by positivity)), Real.log_pow]
    push_cast; ring
  have hg₂_real : ∀ {u : ℝ}, 0 < u →
      g₂ u = ((Real.log ((u + 1) / u) -
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * t) * ex5Ker t : ℝ) : ℂ) := fun {u} hu ↦ by
    dsimp [g₂]
    have hint_coe : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ) * (t : ℂ)) * (ex5Ker t : ℂ)) =
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * t) * ex5Ker t : ℝ) : ℂ) := by
      have heq_f : (fun t : ℝ ↦ Complex.exp (-(u : ℂ) * (t : ℂ)) * (ex5Ker t : ℂ)) =
          fun t : ℝ ↦ ((Real.exp (-u * t) * ex5Ker t : ℝ) : ℂ) := funext fun t ↦ by
        rw [show -(u : ℂ) * (t : ℂ) = ((-u * t : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      rw [heq_f]
      exact integral_ofReal
    rw [show (((u : ℂ) + 1) / (u : ℂ)) = (((u + 1) / u : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity), Complex.ofReal_sub, hint_coe]
  have hg₁_step : ∀ {u : ℝ}, 0 < u →
      g₁ u - g₁ (u + 3) = ((Real.log ((u + 1) ^ 2 / (u * (u + 2))) : ℝ) : ℂ) := fun {u} hu ↦ by
    rw [hg₁_real hu, hg₁_real (by linarith), ← Complex.ofReal_sub]; congr 1
    have gp : ∀ {r : ℝ}, 0 < r → Real.Gamma r ≠ 0 := fun hr ↦ (Real.Gamma_pos_of_pos hr).ne'
    rw [← Real.log_div (by positivity) (by positivity),
      show (u + 3) / 3 = u / 3 + 1 by ring, show (u + 3 + 2) / 3 = (u + 2) / 3 + 1 by ring,
      show (u + 3 + 1) / 3 = (u + 1) / 3 + 1 by ring,
      Real.Gamma_add_one (by positivity : u / 3 ≠ 0),
      Real.Gamma_add_one (by positivity : (u + 2) / 3 ≠ 0),
      Real.Gamma_add_one (by positivity : (u + 1) / 3 ≠ 0)]
    congr 1
    field_simp [gp (by positivity : 0 < u / 3), gp (by positivity : 0 < (u + 2) / 3),
      gp (by positivity : 0 < (u + 1) / 3), hu.ne', (by linarith : u + 2 ≠ 0)]
  have hg₂_step : ∀ {u : ℝ}, 0 < u →
      g₂ u - g₂ (u + 3) = ((Real.log ((u + 1) ^ 2 / (u * (u + 2))) : ℝ) : ℂ) := fun {u} hu ↦ by
    rw [hg₂_real hu, hg₂_real (by linarith), ← Complex.ofReal_sub]; congr 1
    have hi_exp : ∀ {v : ℝ}, 0 < v →
        IntegrableOn (fun t : ℝ ↦ Real.exp (-v * t) * ex5Ker t) (Set.Ioi 0) := fun {v} hv ↦
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          continuousOn_ex5Ker).aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (ex5Ker_pos ht).le),
            show (-1 : ℝ) * t = -t by ring]
          exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) (ex5Ker_le_exp_neg ht)
            (ex5Ker_pos ht).le zero_le_one).trans_eq (one_mul _)))
    have hker_eq : Set.EqOn
        (fun t : ℝ ↦ Real.exp (-u * t) * ex5Ker t - Real.exp (-(u + 3) * t) * ex5Ker t)
        (fun t : ℝ ↦
          (Real.exp (-(u + 1) * t) - Real.exp (-(u + 2) * t)) / t -
            (Real.exp (-(u + 3) * t) - Real.exp (-(u + 4) * t)) / t)
        (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
      dsimp [ex5Ker]
      have h2t : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3t : Real.exp (-(u + 3) * t) =
          Real.exp (-u * t) * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h4t : Real.exp (-(u + 4) * t) =
          Real.exp (-u * t) * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h1t : Real.exp (-(u + 1) * t) = Real.exp (-u * t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2ut : Real.exp (-(u + 2) * t) =
          Real.exp (-u * t) * (Real.exp (-t) * Real.exp (-t)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hden : 1 + Real.exp (-t) + Real.exp (-2 * t) ≠ 0 := by positivity
      rw [h1t, h2ut, h3t, h4t, h2t]; field_simp [ht.ne', hden]; ring
    have hfr_sub : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * t) * ex5Ker t) -
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(u + 3) * t) * ex5Ker t) =
        Real.log ((u + 2) / (u + 1)) - Real.log ((u + 4) / (u + 3)) := by
      rw [← MeasureTheory.integral_sub (hi_exp hu) (hi_exp (by linarith)),
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hker_eq,
        MeasureTheory.integral_sub
          (integrableOn_exp_sub_div (by linarith : 0 < u + 1) (by linarith : 0 < u + 2))
          (integrableOn_exp_sub_div (by linarith : 0 < u + 3) (by linarith : 0 < u + 4)),
        frullani_exp_sub (by linarith : 0 < u + 1) (by linarith : 0 < u + 2),
        frullani_exp_sub (by linarith : 0 < u + 3) (by linarith : 0 < u + 4)]
    have hlog_alg : (Real.log ((u + 1) / u) - Real.log ((u + 4) / (u + 3))) -
        (Real.log ((u + 2) / (u + 1)) - Real.log ((u + 4) / (u + 3))) =
        Real.log ((u + 1) / u) - Real.log ((u + 2) / (u + 1)) := by ring
    rw [show u + 3 + 1 = u + 4 by ring,
      show (Real.log ((u + 1) / u) - ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * t) * ex5Ker t) -
        (Real.log ((u + 4) / (u + 3)) -
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(u + 3) * t) * ex5Ker t) =
        Real.log ((u + 1) / u) - Real.log ((u + 4) / (u + 3)) -
          ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * t) * ex5Ker t) -
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(u + 3) * t) * ex5Ker t) by ring,
      hfr_sub, hlog_alg, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp [hu.ne', (by linarith : u + 1 ≠ 0), (by linarith : u + 2 ≠ 0)]
  have hshift : ∀ N : ℕ, g₁ x - g₂ x = g₁ (x + 3 * (N : ℝ)) - g₂ (x + 3 * (N : ℝ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hu : 0 < x + 3 * (N : ℝ) := by positivity
      have harg : x + 3 * ((N + 1 : ℕ) : ℝ) = x + 3 * (N : ℝ) + 3 := by push_cast; ring
      rw [ih, harg]
      linear_combination hg₁_step hu - hg₂_step hu
  have hg₂_lim : Tendsto (fun N : ℕ ↦ g₂ (x + 3 * (N : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ 1 / ((x + 3 * (N : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_const_nhds (x := x)).add_atTop
            (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) tendsto_natCast_atTop_atTop)))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun N ↦ ?_)
      have hp : 0 ≤ x + 3 * (N : ℝ) := by positivity
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hp]
    have hlog_lim : Tendsto (fun N : ℕ ↦
        Complex.log ((((x + 3 * (N : ℝ) : ℝ) : ℂ) + 1) / ((x + 3 * (N : ℝ) : ℝ) : ℂ)))
        atTop (𝓝 0) := by
      have heq : ∀ N : ℕ,
          (((x + 3 * (N : ℝ) : ℝ) : ℂ) + 1) / ((x + 3 * (N : ℝ) : ℝ) : ℂ) =
            1 + 1 / ((x + 3 * (N : ℝ) : ℝ) : ℂ) := fun N ↦ by
        have hne : ((x + 3 * (N : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [hne]
      simp_rw [heq]
      simpa only [Function.comp_def, Complex.log_one] using
        (Complex.hasDerivAt_log
          (by norm_num : (1 : ℂ) ∈ Complex.slitPlane)).continuousAt.tendsto.comp
          (by simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hinv)
    have hint_lim : Tendsto (fun N : ℕ ↦
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((x + 3 * (N : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
          (ex5Ker t : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (((tendsto_const_nhds (x := x)).add_atTop
            (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
              tendsto_natCast_atTop_atTop)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun N ↦ ?_)
      have hbd : ‖∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-((x + 3 * (N : ℝ) : ℝ) : ℂ) * (t : ℂ)) * (ex5Ker t : ℂ)‖ ≤
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x + 3 * (N : ℝ) + 1) * t) := by
        refine (norm_integral_le_integral_norm _).trans (MeasureTheory.setIntegral_mono_on
          ((integrableOn_ex5Ker_exp (by simp only [Complex.ofReal_re]; positivity)).norm)
          (integrableOn_exp_mul_Ioi (by linarith : -(x + 3 * (N : ℝ) + 1) < 0) 0)
          measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
        rw [norm_mul, Complex.norm_exp, show (-((x + 3 * (N : ℝ) : ℝ) : ℂ) * (t : ℂ)).re =
            -(x + 3 * (N : ℝ)) * t by simp,
          Complex.norm_real, Real.norm_of_nonneg (ex5Ker_pos ht).le,
          show -(x + 3 * (N : ℝ) + 1) * t = -(x + 3 * (N : ℝ)) * t + -t by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (ex5Ker_le_exp_neg ht) (Real.exp_pos _).le
      rw [integral_exp_mul_Ioi (by linarith : -(x + 3 * (N : ℝ) + 1) < 0) 0, mul_zero,
        Real.exp_zero, neg_div_neg_eq, one_div, inv_eq_one_div] at hbd
      exact hbd
    simpa only [sub_self] using hlog_lim.sub hint_lim
  have hlim : Tendsto (fun N : ℕ ↦ g₁ (x + 3 * (N : ℝ)) - g₂ (x + 3 * (N : ℝ))) atTop (𝓝 0) := by
    simpa only [sub_self] using (ex5Lhs_tendsto_zero_real hx).sub hg₂_lim
  exact sub_eq_zero.mp (tendsto_const_nhds_iff.mp (hlim.congr fun N ↦ (hshift N).symm))

/-- **Example 5 Principal-Branch Bound (`main.tex:268-276`)**: `|Im(LHS_5 a)| < π` on
`0 < a.re`. -/
theorem abs_im_deriv_cube_root_triplication_lt_pi {a : ℂ} (ha : 0 < a.re) :
    |((-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0 -
      (-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0).im| <
      Real.pi := by
  change |(ex5Lhs a).im| < Real.pi
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h_slit : ∀ z ∈ U, (z + 1) / z ∈ Complex.slitPlane := fun z (hz : 0 < z.re) ↦ by
    have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    have hre : 0 < ((z + 1) / z).re := by
      rw [show (z + 1) / z = 1 + z⁻¹ by field_simp [hz_ne], Complex.add_re, Complex.one_re,
        Complex.inv_re]
      linarith [div_pos hz (Complex.normSq_pos.mpr hz_ne)]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  let f₁ : ℂ → ℂ := fun z ↦ zetaD5 (z / 3) - 2 * zetaD5 ((z + 1) / 3) + zetaD5 ((z + 2) / 3)
  let f₂ : ℂ → ℂ := fun z ↦ Complex.log ((z + 1) / z) -
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (ex5Ker t : ℂ)
  have hf₁_an : AnalyticOnNhd ℂ f₁ U :=
    DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) ↦ by
      have hz0_U : z / 3 ∈ U := by
        change 0 < (z / 3).re
        simp only [Complex.div_ofNat_re]; linarith
      have hz1_U : (z + 1) / 3 ∈ U := by
        change 0 < ((z + 1) / 3).re
        simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith
      have hz2_U : (z + 2) / 3 ∈ U := by
        change 0 < ((z + 2) / 3).re
        simp only [Complex.div_ofNat_re, Complex.add_re, Complex.re_ofNat]; linarith
      have d0 := (differentiableOn_deriv_hurwitzZetaCont_zero.differentiableAt
        (hU_open.mem_nhds hz0_U)).comp z
        ((differentiableAt_id (𝕜 := ℂ)).div_const (3 : ℂ))
      have d1 := (differentiableOn_deriv_hurwitzZetaCont_zero.differentiableAt
        (hU_open.mem_nhds hz1_U)).comp z
        (((differentiableAt_id (𝕜 := ℂ)).add
          (differentiableAt_const (1 : ℂ))).div_const (3 : ℂ))
      have d2 := (differentiableOn_deriv_hurwitzZetaCont_zero.differentiableAt
        (hU_open.mem_nhds hz2_U)).comp z
        (((differentiableAt_id (𝕜 := ℂ)).add
          (differentiableAt_const (2 : ℂ))).div_const (3 : ℂ))
      exact ((d0.sub (d1.const_mul 2)).add d2).differentiableWithinAt) hU_open
  have hf₂_an : AnalyticOnNhd ℂ f₂ U :=
    DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) ↦ by
      have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
      have hd_q : DifferentiableAt ℂ (fun w : ℂ ↦ (w + 1) / w) z :=
        ((differentiableAt_id.add (differentiableAt_const 1)).div differentiableAt_id hz_ne)
      exact ((hd_q.clog (h_slit z hz)).differentiableWithinAt.sub
        (differentiableOn_ex5Ker_integral z hz))) hU_open
  let seq : ℕ → ℂ := fun k ↦ ((1 + 1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun k h ↦ ?_⟩
    · have ht0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht0
    · have hr := congrArg Complex.re h; simp only [seq, Complex.ofReal_re, Complex.one_re] at hr
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hseq_eq : ∀ k : ℕ, f₁ (seq k) = f₂ (seq k) := fun k ↦ by
    set x : ℝ := 1 + 1 / ((k : ℝ) + 2)
    have hx : 0 < x := by dsimp [x]; positivity
    exact (ex5Lhs_eq_zetaD (a := (x : ℂ)) (by simp [hx])).symm.trans (ex5Lhs_eq_frullani_on_Ioi hx)
  have heq_f : f₁ a = f₂ a :=
    hf₁_an.eqOn_of_preconnected_of_frequently_eq hf₂_an hU_pre
      (show (1 : ℂ) ∈ U by dsimp [U]; norm_num)
      (hseq_tend.frequently (Frequently.of_forall hseq_eq)) ha
  rw [(ex5Lhs_eq_zetaD ha).trans heq_f]
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  have hre_q : 0 < ((a + 1) / a).re := by
    rw [show (a + 1) / a = 1 + a⁻¹ by field_simp [ha_ne], Complex.add_re, Complex.one_re,
      Complex.inv_re]
    linarith [div_pos ha (Complex.normSq_pos.mpr ha_ne)]
  have him_log : |(Complex.log ((a + 1) / a)).im| < Real.pi / 2 := by
    rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_q)
  have him_int : |(∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-a * (t : ℂ)) * (ex5Ker t : ℂ)).im| ≤ 1 := by
    refine (Complex.abs_im_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hle : ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-a * (t : ℂ)) * (ex5Ker t : ℂ)‖ ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) := by
      refine MeasureTheory.setIntegral_mono_on (integrableOn_ex5Ker_exp ha).norm
        (by simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0)
        measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [norm_mul, Complex.norm_exp, show (-a * (t : ℂ)).re = -a.re * t by simp,
        Complex.norm_real, Real.norm_of_nonneg (ex5Ker_pos ht).le]
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) (ex5Ker_le_exp_neg ht)
        (ex5Ker_pos ht).le zero_le_one).trans_eq (one_mul _)
    have h1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) = 1 := by
      simpa using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    exact hle.trans_eq h1
  have hpi3 : Real.pi / 2 + 1 < Real.pi := by linarith [Real.pi_gt_three]
  dsimp [f₂]
  exact ((abs_sub _ _).trans_lt (add_lt_add_of_lt_of_le him_log him_int)).trans hpi3

end Papers.arxiv_2306_12565
