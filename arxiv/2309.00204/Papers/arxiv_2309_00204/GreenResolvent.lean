module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Miller, Alexander K. Y. Tam, Robert
   Marangell, Martin Wechselberger, Bronwyn H. Bradshaw-Hajek, "Analytic shock-fronted solutions
   to a reaction-diffusion equation with negative diffusivity", arXiv:2309.00204 (v1),
   https://arxiv.org/abs/2309.00204. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2309_00204.AsymptoticODE
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Green's Function Resolvent in `Ω` and Fredholm Index in `B`

Variation-of-parameters Green's function resolvent construction via Schur's test in the exterior
region `Ω`, identification of the spectrum in `Ω` with the point spectrum, and characterization of
both kernel dimension (`1`) and range (`L²((-∞, 0))`, codimension `0`) in the parabolic region `B`
(Remark 3) from Section 2.4.2 (`subsubsection:TWS_Stability`, `th:stability`) of Miller, Tam,
Marangell, Wechselberger, and Bradshaw-Hajek (`arXiv:2309.00204v1`). All results use standard Lean
axioms.

## Main declarations

* `omegaRegion_resolvent_of_notMem_pointSpectrum`: every `λ ∈ Ω` outside the point spectrum lies
  in the resolvent set of `twLinOp`, witnessed by a bounded integral resolvent operator.
* `omegaRegion_inter_spectrum_eq_pointSpectrum`: `Ω ∩ σ(L(ū)) = Ω ∩ σ_p(L(ū))`.
* `leftRegion_eigenspace_finrank_eq_one`: for every `λ ∈ B`, `dim_ℂ ker(L(ū) - λ) = 1`.
* `leftRegion_surjective`, `leftRegion_fredholm_dims`: for every `λ ∈ B`, `L(ū) - λ` is
  surjective onto `L²((-∞, 0))`, so `dim_ℂ ker = 1` and `codim range = 0` (Fredholm index `1`).

## Formalization Notes

Section 2.4.2 Remark 3 (`arXiv:2309.00204v1`) states that the Fredholm index of `L(ū) - λ` for
`λ ∈ B` is `2`. On the perturbation space `L²₀((-∞, 0))` with Dirichlet condition `p(0) = 0`,
`leftRegion_eigenspace_finrank_eq_one` and `leftRegion_surjective` show `dim ker = 1` and
`range = ⊤`, so the Fredholm index is `1 - 0 = 1` rather than `2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_00204

/-! ### Section 1: Measure, Convolution Kernel, and Integration-by-Parts Helpers -/

private theorem restrict_Ioc_le_Iio {x y : ℝ} (hy : y ≤ 0) :
    volume.restrict (Ioc x y) ≤ volume.restrict (Iio (0 : ℝ)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact Measure.restrict_mono (fun _ ht ↦ (mem_Ioo.mp ht).2.trans_le hy) le_rfl

private theorem intervalIntegrable_of_memLp_Iio {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Iio (0 : ℝ)))) {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    IntervalIntegrable f volume x y :=
  ⟨(hf.mono_measure (restrict_Ioc_le_Iio hy)).integrable one_le_two,
   (hf.mono_measure (restrict_Ioc_le_Iio hx)).integrable one_le_two⟩

private theorem memLp_exp_mul_Iio {β : ℝ} (hβ : 0 < β) :
    MemLp (fun s : ℝ ↦ Real.exp (β * s)) 2 (volume.restrict (Iio (0 : ℝ))) := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (β * s)) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have heq : (fun s : ℝ ↦ ‖Real.exp (β * s)‖ ^ 2) = fun s ↦ Real.exp ((2 * β) * s) := by
    ext s
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
    congr 1; ring
  rw [heq]
  exact (integrableOn_exp_mul_Iic (by positivity : 0 < 2 * β) 0).congr_set_ae Iio_ae_eq_Iic

private theorem lintegral_exp_neg_mul_abs_le {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 < β) (z : ℝ) :
    ∫⁻ s, ENNReal.ofReal (M * Real.exp (-β * |z - s|)) ∂(volume.restrict (Iio (0 : ℝ))) ≤
      ENNReal.ofReal (2 * M / β) := by
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
  have hsplit : (univ : Set ℝ) = Iic z ∪ Ioi z := Iic_union_Ioi.symm
  have h1_eq : ∀ s ∈ Iic z,
      M * Real.exp (-β * |z - s|) = (M * Real.exp (-β * z)) * Real.exp (β * s) := fun s hs ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr hs), mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2_eq : ∀ s ∈ Ioi z,
      M * Real.exp (-β * |z - s|) = (M * Real.exp (β * z)) * Real.exp ((-β) * s) := fun s hs ↦ by
    rw [abs_of_neg (sub_neg.mpr hs), mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint1 : IntegrableOn (fun s ↦ M * Real.exp (-β * |z - s|)) (Iic z) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hβ z).const_mul (M * Real.exp (-β * z)))
      (fun s hs ↦ (h1_eq s hs).symm) measurableSet_Iic
  have hint2 : IntegrableOn (fun s ↦ M * Real.exp (-β * |z - s|)) (Ioi z) volume :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) z).const_mul (M * Real.exp (β * z)))
      (fun s hs ↦ (h2_eq s hs).symm) measurableSet_Ioi
  have hv1 : ∫ s in Iic z, M * Real.exp (-β * |z - s|) = M / β := by
    rw [setIntegral_congr_fun measurableSet_Iic h1_eq, integral_const_mul,
      integral_exp_mul_Iic hβ z]
    have hexp : Real.exp (-β * z) * Real.exp (β * z) = 1 := by
      rw [← Real.exp_add]; simp
    calc M * Real.exp (-β * z) * (Real.exp (β * z) / β)
        = M * (Real.exp (-β * z) * Real.exp (β * z)) / β := by ring
      _ = M / β := by rw [hexp, mul_one]
  have hv2 : ∫ s in Ioi z, M * Real.exp (-β * |z - s|) = M / β := by
    rw [setIntegral_congr_fun measurableSet_Ioi h2_eq, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hβ) z]
    have hexp : Real.exp (β * z) * Real.exp (-β * z) = 1 := by
      rw [← Real.exp_add]; simp
    calc M * Real.exp (β * z) * (-Real.exp (-β * z) / -β)
        = M * (Real.exp (β * z) * Real.exp (-β * z)) / β := by ring
      _ = M / β := by rw [hexp, mul_one]
  have hnn : ∀ s : ℝ, 0 ≤ M * Real.exp (-β * |z - s|) := fun _ ↦
    mul_nonneg hM (Real.exp_pos _).le
  rw [← setLIntegral_univ, hsplit, lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl),
    ← ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall hnn),
    ← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall hnn), hv1, hv2,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private theorem ac_and_ae_hasDerivAt_of_integral {f f' : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y)
    (hf' : IntervalIntegrable f' volume x y)
    (hftc : ∀ t ∈ Icc x y, f t = f x + ∫ s in x..t, f' s) :
    AbsolutelyContinuousOnInterval f x y ∧ ∀ᵐ t, t ∈ uIoc x y → HasDerivAt f (f' t) t := by
  have hac_int := hf'.absolutelyContinuousOnInterval_intervalIntegral' (c := x) left_mem_uIcc
  have hac_c : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f x) x y :=
    (LipschitzWith.const (f x)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨(hac_c.add hac_int).congr fun t ht ↦ ?_, ?_⟩
  · rw [uIcc_of_le hxy] at ht
    exact (hftc t ht).symm
  · filter_upwards [hf'.ae_hasDerivAt_integral, volume.ae_ne x, volume.ae_ne y] with
      t ht htx hty hmem
    have hmem' : t ∈ Icc x y := by rw [← uIcc_of_le hxy]; exact uIoc_subset_uIcc hmem
    have hd := (ht (uIoc_subset_uIcc hmem) x left_mem_uIcc).const_add (f x)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hmem'.1 (Ne.symm htx))
      (lt_of_le_of_ne hmem'.2 hty)] with s hs
    exact hftc s ⟨hs.1.le, hs.2.le⟩

private theorem integral_mul_add_mul_of_ac {f f' g g' : ℝ → ℂ} {x y : ℝ}
    (hf : AbsolutelyContinuousOnInterval f x y) (hg : AbsolutelyContinuousOnInterval g x y)
    (hff' : ∀ᵐ t, t ∈ uIoc x y → HasDerivAt f (f' t) t)
    (hgg' : ∀ᵐ t, t ∈ uIoc x y → HasDerivAt g (g' t) t) :
    IntervalIntegrable (fun t ↦ f t * g' t + f' t * g t) volume x y ∧
      f y * g y - f x * g x = ∫ t in x..y, (f t * g' t + f' t * g t) := by
  have hi1 := (hg.intervalIntegrable_of_ae_hasDerivAt hgg').continuousOn_mul hf.continuousOn
  have hi2 := (hf.intervalIntegrable_of_ae_hasDerivAt hff').mul_continuousOn hg.continuousOn
  have hibp := hf.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg hff' hgg'
  refine ⟨hi1.add hi2, ?_⟩
  rw [intervalIntegral.integral_add hi1 hi2, hibp]; ring

private theorem aestronglyMeasurable_of_shock_split {f : ℝ → ℝ} {z_s : ℝ} (hzs : z_s < 0)
    (h1 : ContinuousOn f (Iio z_s)) (h2 : ContinuousOn f (Ioc z_s 0)) :
    AEStronglyMeasurable f (volume.restrict (Iio (0 : ℝ))) := by
  have hae_set : (Iio z_s ∪ Ioc z_s 0 : Set ℝ) =ᵐ[volume] Iio (0 : ℝ) := by
    rw [ae_eq_set]
    have h1sub : (Iio z_s ∪ Ioc z_s 0) \ Iio (0 : ℝ) ⊆ {(0 : ℝ)} := by
      rintro z ⟨hz_u, hz_n⟩
      rw [mem_singleton_iff]
      rcases hz_u with hlt | ⟨_, hle⟩
      · exact (hz_n (hlt.trans hzs)).elim
      · exact le_antisymm hle (not_lt.mp hz_n)
    have h2sub : Iio (0 : ℝ) \ (Iio z_s ∪ Ioc z_s 0) ⊆ {z_s} := by
      rintro z ⟨hz0, hzn⟩
      rw [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hzn (Or.inl hlt)
      · exact hzn (Or.inr ⟨hgt, hz0.le⟩)
    exact ⟨measure_mono_null h1sub (measure_singleton 0),
      measure_mono_null h2sub (measure_singleton z_s)⟩
  rw [← Measure.restrict_congr_set hae_set]
  exact aestronglyMeasurable_union_iff.mpr
    ⟨h1.aestronglyMeasurable measurableSet_Iio, h2.aestronglyMeasurable measurableSet_Ioc⟩

private theorem continuousOn_twCoeffA1_pieces {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (twCoeffA1 a b k) (Iio (twShockPos a b k)) ∧
      ContinuousOn (twCoeffA1 a b k) (Ioc (twShockPos a b k) 0) := by
  have hfun : twCoeffA1 a b k =
      fun z ↦ 2 * twDiffFirstDeriv a b k (twProfile a b k z) + twSpeed a b k := by
    ext z; exact twCoeffA1_def a b k z
  rw [hfun]
  exact ⟨(continuousOn_const.mul
      (continuousOn_twDiffFirstDeriv_comp_twProfile_Iio hab hul hur hk)).add continuousOn_const,
    (continuousOn_const.mul
      (continuousOn_twDiffFirstDeriv_comp_twProfile_Ioc hab hul hur hk)).add continuousOn_const⟩

private theorem continuousOn_twCoeffA0_pieces {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (twCoeffA0 a b k) (Iio (twShockPos a b k)) ∧
      ContinuousOn (twCoeffA0 a b k) (Ioc (twShockPos a b k) 0) := by
  have hfun : twCoeffA0 a b k = fun z ↦
      twDiffSecondDeriv a b k (twProfile a b k z) + quadRDeriv a b k (twProfile a b k z) := by
    ext z; exact twCoeffA0_def a b k z
  rw [hfun]
  exact ⟨(continuousOn_twDiffSecondDeriv_comp_twProfile_Iio hab hul hur hk).add
      (continuousOn_quadRDeriv_comp_twProfile_Iio hab hul hur hk),
    (continuousOn_twDiffSecondDeriv_comp_twProfile_Ioc hab hul hur hk).add
      (continuousOn_quadRDeriv_comp_twProfile_Ioc hab hul hur hk)⟩

private theorem twCoeffA2_ne_zero {a b k : ℝ} (hab : a < b) (z : ℝ) :
    (twCoeffA2 a b k z : ℂ) ≠ 0 :=
  (twCoeffA2_def a b k z).symm ▸ Complex.ofReal_ne_zero.mpr (quadD_twProfile_pos hab k z).ne'

private theorem odeSol_ac_deriv_piece {a b k : ℝ} {lam : ℂ} {u u₁ : ℝ → ℂ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hu : IsPiecewiseOdeSol a b k lam u u₁) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0)
    (hpiece : y ≤ twShockPos a b k ∨ twShockPos a b k ≤ x) :
    let u₂ : ℝ → ℂ := fun t ↦ (lam * u t - (twCoeffA1 a b k t : ℂ) * u₁ t -
      (twCoeffA0 a b k t : ℂ) * u t) / (twCoeffA2 a b k t : ℂ)
    AbsolutelyContinuousOnInterval u₁ x y ∧
      ∀ᵐ t, t ∈ uIoc x y → HasDerivAt u₁ (u₂ t) t := by
  intro u₂
  obtain ⟨hA1_l, hA1_r⟩ := continuousOn_twCoeffA1_pieces hab hul hur hk
  obtain ⟨hA0_l, hA0_r⟩ := continuousOn_twCoeffA0_pieces hab hul hur hk
  obtain ⟨C1, hC1⟩ := bounded_twCoeffA1_Iic hab hul hur hk
  obtain ⟨C0, hC0⟩ := bounded_twCoeffA0_Iic hab hul hur hk
  obtain ⟨hu_c0, hu₁_c0, _, hu_dl, hu_dr⟩ := (isPiecewiseOdeSol_def _ _ _ _ _ _).mp hu
  have hu_c : ContinuousOn u (Icc x y) := hu_c0.mono fun _ ht ↦ ht.2.trans hy
  have hu₁_c : ContinuousOn u₁ (Icc x y) := hu₁_c0.mono fun _ ht ↦ ht.2.trans hy
  have hu₂_cont_Ioo : ContinuousOn u₂ (Ioo x y) := by
    have hA1_c : ContinuousOn (twCoeffA1 a b k) (Ioo x y) := hpiece.elim
      (fun h ↦ hA1_l.mono fun _ ht ↦ ht.2.trans_le h)
      (fun h ↦ hA1_r.mono fun _ ht ↦ ⟨h.trans_lt ht.1, ht.2.le.trans hy⟩)
    have hA0_c : ContinuousOn (twCoeffA0 a b k) (Ioo x y) := hpiece.elim
      (fun h ↦ hA0_l.mono fun _ ht ↦ ht.2.trans_le h)
      (fun h ↦ hA0_r.mono fun _ ht ↦ ⟨h.trans_lt ht.1, ht.2.le.trans hy⟩)
    have hA2_c : ContinuousOn (fun t ↦ (twCoeffA2 a b k t : ℂ)) (Ioo x y) := by
      have hfun : (fun t ↦ (twCoeffA2 a b k t : ℂ)) =
          fun t ↦ (quadD a b (twProfile a b k t) : ℂ) := by ext t; rw [twCoeffA2_def]
      rw [hfun]
      exact (Complex.continuous_ofReal.comp
        (continuous_quadD_comp_twProfile hab hul hur hk)).continuousOn
    exact (((continuousOn_const.mul (hu_c.mono Ioo_subset_Icc_self)).sub
      ((Complex.continuous_ofReal.comp_continuousOn hA1_c).mul
        (hu₁_c.mono Ioo_subset_Icc_self))).sub
      ((Complex.continuous_ofReal.comp_continuousOn hA0_c).mul
        (hu_c.mono Ioo_subset_Icc_self))).div hA2_c fun t _ ↦ twCoeffA2_ne_zero hab t
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c
  obtain ⟨Mu1, hMu1⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₁_c
  have hm_pos : (0 : ℝ) < (b - a) ^ 2 / 2 := by positivity
  have hu₂_int : IntervalIntegrable u₂ volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    have hmeas : AEStronglyMeasurable u₂ (volume.restrict (Ioc x y)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hu₂_cont_Ioo.aestronglyMeasurable isOpen_Ioo.measurableSet
    refine Integrable.mono' (integrableOn_const (C := ((‖lam‖ + max C0 0) * max Mu 0 +
        max C1 0 * max Mu1 0) / ((b - a) ^ 2 / 2)) (hs := measure_Ioc_lt_top.ne)) hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht_icc : t ∈ Icc x y := Ioc_subset_Icc_self ht
    have ht0 : t ≤ 0 := ht.2.trans hy
    have hA2_ge : (b - a) ^ 2 / 2 ≤ ‖(twCoeffA2 a b k t : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, twCoeffA2_def,
        abs_of_pos (quadD_twProfile_pos hab k t)]
      exact quadD_twProfile_ge hab k t
    have hnum : ‖lam * u t - (twCoeffA1 a b k t : ℂ) * u₁ t - (twCoeffA0 a b k t : ℂ) * u t‖ ≤
        (‖lam‖ + max C0 0) * max Mu 0 + max C1 0 * max Mu1 0 := by
      have h1 : ‖lam * u t - (twCoeffA1 a b k t : ℂ) * u₁ t - (twCoeffA0 a b k t : ℂ) * u t‖ ≤
          ‖lam‖ * ‖u t‖ + |twCoeffA1 a b k t| * ‖u₁ t‖ + |twCoeffA0 a b k t| * ‖u t‖ := by
        calc _ ≤ ‖lam * u t - (twCoeffA1 a b k t : ℂ) * u₁ t‖ + ‖(twCoeffA0 a b k t : ℂ) * u t‖ :=
              norm_sub_le _ _
          _ ≤ ‖lam * u t‖ + ‖(twCoeffA1 a b k t : ℂ) * u₁ t‖ + ‖(twCoeffA0 a b k t : ℂ) * u t‖ := by
              gcongr; exact norm_sub_le _ _
          _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hu_b : ‖u t‖ ≤ max Mu 0 := (hMu t ht_icc).trans (le_max_left _ _)
      have hu1_b : ‖u₁ t‖ ≤ max Mu1 0 := (hMu1 t ht_icc).trans (le_max_left _ _)
      have hc1_b : |twCoeffA1 a b k t| ≤ max C1 0 := (hC1 t ht0).trans (le_max_left _ _)
      have hc0_b : |twCoeffA0 a b k t| ≤ max C0 0 := (hC0 t ht0).trans (le_max_left _ _)
      nlinarith [norm_nonneg lam, norm_nonneg (u t), norm_nonneg (u₁ t),
        abs_nonneg (twCoeffA1 a b k t), abs_nonneg (twCoeffA0 a b k t),
        le_max_right C0 0, le_max_right C1 0, le_max_right Mu 0, le_max_right Mu1 0]
    dsimp only [u₂]; rw [norm_div]
    exact div_le_div₀ (by positivity) hnum hm_pos hA2_ge
  have hderiv_Ioo : ∀ t ∈ Ioo x y, HasDerivAt u₁ (u₂ t) t := fun t ht ↦ hpiece.elim
    (fun h ↦ hu_dl t (ht.2.trans_le h))
    (fun h ↦ hu_dr t ⟨h.trans_lt ht.1, ht.2.trans_le hy⟩)
  exact ac_and_ae_hasDerivAt_of_integral hxy hu₂_int fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hu₁_c.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hderiv_Ioo s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (hu₂_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hxy])))
    linear_combination -hftc

private theorem odeSol_ac_val {a b k : ℝ} {lam : ℂ} {u u₁ : ℝ → ℂ}
    (hu : IsPiecewiseOdeSol a b k lam u u₁) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
    AbsolutelyContinuousOnInterval u x y ∧
      ∀ᵐ t, t ∈ uIoc x y → HasDerivAt u (u₁ t) t := by
  obtain ⟨hu_c, hu₁_c, hu_d, _⟩ := (isPiecewiseOdeSol_def _ _ _ _ _ _).mp hu
  have hint : IntervalIntegrable u₁ volume x y :=
    (hu₁_c.mono fun _ (ht : _ ∈ Icc x y) ↦ ht.2.trans hy).intervalIntegrable_of_Icc hxy
  exact ac_and_ae_hasDerivAt_of_integral hxy hint fun t ht ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hu_c.mono fun _ (hs : _ ∈ Icc x t) ↦ hs.2.trans (ht.2.trans hy))
      (fun s hs ↦ hu_d s (hs.2.trans_le (ht.2.trans hy)))
      (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hxy])))
    linear_combination -h

/-! ### Section 2: Green's Function Construction and Resolvent in `Ω` -/

private def greenF1 (a b k : ℝ) (W₀ : ℂ) (pZero g : ℝ → ℂ) (s : ℝ) : ℂ :=
  (slWeightS3 a b k s : ℂ) / W₀ * pZero s * g s

private def greenF2 (a b k : ℝ) (W₀ : ℂ) (pPlus g : ℝ → ℂ) (s : ℝ) : ℂ :=
  -((slWeightS3 a b k s : ℂ) / W₀ * pPlus s * g s)

private def greenC1 (a b k : ℝ) (W₀ : ℂ) (pZero g : ℝ → ℂ) (z : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..z, greenF1 a b k W₀ pZero g s

private def greenC2 (a b k : ℝ) (W₀ : ℂ) (pPlus g : ℝ → ℂ) (z : ℝ) : ℂ :=
  ∫ s in Iic z, greenF2 a b k W₀ pPlus g s

private def greenVal (a b k : ℝ) (W₀ : ℂ) (pPlus pZero g : ℝ → ℂ) (z : ℝ) : ℂ :=
  greenC1 a b k W₀ pZero g z * pPlus z + greenC2 a b k W₀ pPlus g z * pZero z

private def greenDeriv (a b k : ℝ) (W₀ : ℂ) (pPlus pPlus' pZero pZero' g : ℝ → ℂ) (z : ℝ) : ℂ :=
  greenC1 a b k W₀ pZero g z * pPlus' z + greenC2 a b k W₀ pPlus g z * pZero' z

private def greenSndDeriv (a b k : ℝ) (lam W₀ : ℂ) (pPlus pPlus' pZero pZero' g : ℝ → ℂ)
    (z : ℝ) : ℂ :=
  (lam * greenVal a b k W₀ pPlus pZero g z -
    (twCoeffA1 a b k z : ℂ) * greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g z -
    (twCoeffA0 a b k z : ℂ) * greenVal a b k W₀ pPlus pZero g z - g z) /
    (twCoeffA2 a b k z : ℂ)

private theorem greenF1_intervalIntegrable {a b k : ℝ} {W₀ : ℂ} {pZero g : ℝ → ℂ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hp0 : ContinuousOn pZero (Iic (0 : ℝ)))
    (hg : MemLp g 2 (volume.restrict (Iio (0 : ℝ)))) {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    IntervalIntegrable (greenF1 a b k W₀ pZero g) volume x y := by
  have hw : ContinuousOn (fun s ↦ (slWeightS3 a b k s : ℂ) / W₀ * pZero s) (uIcc x y) :=
    (((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_slWeightS3_Iic hab hul hur hk)).div_const W₀).mul hp0).mono
      fun _ ht ↦ ht.2.trans (max_le hx hy)
  exact (intervalIntegrable_of_memLp_Iio hg hx hy).continuousOn_mul hw

private theorem greenC1_ac {a b k : ℝ} {W₀ : ℂ} {q g : ℝ → ℂ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hq : ContinuousOn q (Iic (0 : ℝ)))
    (hg : MemLp g 2 (volume.restrict (Iio (0 : ℝ)))) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
    AbsolutelyContinuousOnInterval (greenC1 a b k W₀ q g) x y ∧
      ∀ᵐ t, t ∈ uIoc x y → HasDerivAt (greenC1 a b k W₀ q g) (greenF1 a b k W₀ q g t) t := by
  have hf1_xy := greenF1_intervalIntegrable (W₀ := W₀) hab hul hur hk hq hg (hxy.trans hy) hy
  exact ac_and_ae_hasDerivAt_of_integral hxy hf1_xy fun t ht ↦ by
    have h0x := greenF1_intervalIntegrable (W₀ := W₀) hab hul hur hk hq hg le_rfl (hxy.trans hy)
    have hxt := greenF1_intervalIntegrable (W₀ := W₀) hab hul hur hk hq hg (hxy.trans hy)
      (ht.2.trans hy)
    exact (intervalIntegral.integral_add_adjacent_intervals h0x hxt).symm

private theorem greenF2_integrableOn_Iic {a b k β Cp : ℝ} {W₀ : ℂ} {pPlus g : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hβ : 0 < β) (hp_cont : ContinuousOn pPlus (Iic (0 : ℝ)))
    (hp_bd : ∀ s ≤ 0, ‖pPlus s‖ ≤ Cp * Real.exp ((k * quadD a b 0 / quadD a b 1 + β) * s))
    (hg : MemLp g 2 (volume.restrict (Iio (0 : ℝ)))) :
    IntegrableOn (greenF2 a b k W₀ pPlus g) (Iic (0 : ℝ)) volume := by
  obtain ⟨_, cS3, _, hcS3, hS3⟩ := slWeightS3_asymp hab hul hur hk
  let w : ℝ → ℂ := fun s ↦ -((slWeightS3 a b k s : ℂ) / W₀ * pPlus s)
  have hw_cont : ContinuousOn w (Iic (0 : ℝ)) :=
    (((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_slWeightS3_Iic hab hul hur hk)).div_const W₀).mul hp_cont).neg
  have hw_memLp : MemLp w 2 (volume.restrict (Iio (0 : ℝ))) := by
    refine (memLp_exp_mul_Iio hβ).of_le_mul (c := cS3 / ‖W₀‖ * max Cp 0)
      ((hw_cont.mono Iio_subset_Iic_self).aestronglyMeasurable measurableSet_Iio) ?_
    rw [ae_restrict_iff' measurableSet_Iio]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs0 : s ≤ 0 := hs.le
    have hS3s := (hS3 s hs0).2
    have hps := hp_bd s hs0
    have hexp : Real.exp (-(k * quadD a b 0 / quadD a b 1) * s) *
        Real.exp ((k * quadD a b 0 / quadD a b 1 + β) * s) = Real.exp (β * s) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [w]
    rw [norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (slWeightS3_pos hab k s), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hCp : Cp ≤ max Cp 0 := le_max_left _ _
    have hps' : ‖pPlus s‖ ≤ max Cp 0 * Real.exp ((k * quadD a b 0 / quadD a b 1 + β) * s) :=
      hps.trans (mul_le_mul_of_nonneg_right hCp (Real.exp_pos _).le)
    have hdiv : slWeightS3 a b k s / ‖W₀‖ ≤
        cS3 / ‖W₀‖ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * s) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hS3s (norm_nonneg W₀)
    calc slWeightS3 a b k s / ‖W₀‖ * ‖pPlus s‖
        ≤ (cS3 / ‖W₀‖ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * s)) *
            (max Cp 0 * Real.exp ((k * quadD a b 0 / quadD a b 1 + β) * s)) :=
          mul_le_mul hdiv hps' (norm_nonneg _) (by positivity)
      _ = cS3 / ‖W₀‖ * max Cp 0 * Real.exp (β * s) := by rw [← hexp]; ring
  have hmul : IntegrableOn (fun s ↦ w s * g s) (Iio (0 : ℝ)) volume :=
    hw_memLp.integrable_mul hg
  have hfun : greenF2 a b k W₀ pPlus g = fun s ↦ w s * g s := by
    ext s; dsimp only [greenF2, w]; ring
  rw [hfun]
  exact hmul.congr_set_ae Iio_ae_eq_Iic.symm

private theorem greenC2_sub_eq_intervalIntegral {a b k : ℝ} {W₀ : ℂ} {pPlus g : ℝ → ℂ}
    (hint : IntegrableOn (greenF2 a b k W₀ pPlus g) (Iic (0 : ℝ)) volume)
    {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
    greenC2 a b k W₀ pPlus g y - greenC2 a b k W₀ pPlus g x =
      ∫ s in x..y, greenF2 a b k W₀ pPlus g s := by
  have hunion : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic hxy).symm
  have hix : IntegrableOn (greenF2 a b k W₀ pPlus g) (Iic x) volume :=
    hint.mono_set (Iic_subset_Iic.mpr (hxy.trans hy))
  have hioc : IntegrableOn (greenF2 a b k W₀ pPlus g) (Ioc x y) volume :=
    hint.mono_set fun _ hs ↦ hs.2.trans hy
  have hadd : greenC2 a b k W₀ pPlus g y =
      greenC2 a b k W₀ pPlus g x + ∫ s in Ioc x y, greenF2 a b k W₀ pPlus g s := by
    dsimp only [greenC2]
    rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hix hioc]
  rw [intervalIntegral.integral_of_le hxy, hadd]; ring

private theorem continuousOn_of_ftc_Iic {F f' : ℝ → ℂ}
    (hint : ∀ x y : ℝ, x ≤ y → y ≤ 0 → IntervalIntegrable f' volume x y)
    (hftc : ∀ x y : ℝ, x ≤ y → y ≤ 0 → F y - F x = ∫ s in x..y, f' s) :
    ContinuousOn F (Iic (0 : ℝ)) := fun z₀ hz₀ ↦ by
  set c : ℝ := z₀ - 1
  have hc0 : c ≤ 0 := by linarith [mem_Iic.mp hz₀]
  have hac := (hint c 0 hc0 le_rfl).absolutelyContinuousOnInterval_intervalIntegral'
    (c := c) left_mem_uIcc
  have hcont_int : ContinuousOn (fun t ↦ F c + ∫ s in c..t, f' s) (Icc c 0) :=
    continuousOn_const.add (by simpa only [uIcc_of_le hc0] using hac.continuousOn)
  have hcont : ContinuousOn F (Icc c 0) :=
    hcont_int.congr fun t ht ↦ by dsimp only; linear_combination hftc c t ht.1 ht.2
  have hmem : Icc c 0 ∈ 𝓝[Iic (0 : ℝ)] z₀ := by
    rw [mem_nhdsWithin]
    exact ⟨Ioi c, isOpen_Ioi, mem_Ioi.mpr (by dsimp only [c]; linarith),
      fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
  exact (hcont z₀ ⟨by dsimp only [c]; linarith, hz₀⟩).mono_of_mem_nhdsWithin hmem

private theorem continuousOn_greenC1 {a b k : ℝ} {W₀ : ℂ} {q g : ℝ → ℂ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hq : ContinuousOn q (Iic (0 : ℝ)))
    (hg : MemLp g 2 (volume.restrict (Iio (0 : ℝ)))) :
    ContinuousOn (greenC1 a b k W₀ q g) (Iic (0 : ℝ)) :=
  continuousOn_of_ftc_Iic
    (fun x y hxy hy ↦ greenF1_intervalIntegrable (W₀ := W₀) hab hul hur hk hq hg (hxy.trans hy) hy)
    fun x y hxy hy ↦ by
      have h1 := greenF1_intervalIntegrable (W₀ := W₀) hab hul hur hk hq hg le_rfl (hxy.trans hy)
      have h2 := greenF1_intervalIntegrable (W₀ := W₀) hab hul hur hk hq hg (hxy.trans hy) hy
      dsimp only [greenC1]
      linear_combination -(intervalIntegral.integral_add_adjacent_intervals h1 h2)

private theorem continuousOn_greenC1_greenC2 {a b k : ℝ} {W₀ : ℂ} {pPlus pZero g : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hp0 : ContinuousOn pZero (Iic (0 : ℝ)))
    (hg : MemLp g 2 (volume.restrict (Iio (0 : ℝ))))
    (hf2 : IntegrableOn (greenF2 a b k W₀ pPlus g) (Iic (0 : ℝ)) volume) :
    ContinuousOn (greenC1 a b k W₀ pZero g) (Iic (0 : ℝ)) ∧
      ContinuousOn (greenC2 a b k W₀ pPlus g) (Iic (0 : ℝ)) :=
  ⟨continuousOn_greenC1 hab hul hur hk hp0 hg,
    continuousOn_of_ftc_Iic
      (fun _ _ hxy hy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
        (hf2.mono_set fun _ hs ↦ hs.2.trans hy))
      fun _ _ hxy hy ↦ greenC2_sub_eq_intervalIntegral hf2 hxy hy⟩

private theorem green_pair_enorm_le_lintegral {a b k Cp C0 cS3 : ℝ} {lam W₀ : ℂ}
    {pPlus pZero uPlus uZero g : ℝ → ℂ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hlam : lam ∈ omegaRegion a b k)
    (hCp : 0 < Cp) (hC0 : 0 < C0) (hcS3 : 0 < cS3) (hW₀ : W₀ ≠ 0)
    (hS3 : ∀ s ≤ 0, slWeightS3 a b k s ≤ cS3 * Real.exp (-(k * quadD a b 0 / quadD a b 1) * s))
    (hbp : ∀ s ≤ 0, ‖pPlus s‖ ≤ Cp * Real.exp ((charRootPlus a b k lam).re * s))
    (hbu : ∀ s ≤ 0, ‖uPlus s‖ ≤ Cp * Real.exp ((charRootPlus a b k lam).re * s))
    (hb0 : ∀ s ≤ 0, ‖pZero s‖ ≤ C0 * Real.exp ((charRootMinus a b k lam).re * s))
    (hbv : ∀ s ≤ 0, ‖uZero s‖ ≤ C0 * Real.exp ((charRootMinus a b k lam).re * s))
    {z : ℝ} (hz : z ≤ 0) :
    let M : ℝ := cS3 / ‖W₀‖ * C0 * Cp
    let β : ℝ := -(charRootMinus a b k lam).re
    ‖greenC1 a b k W₀ pZero g z * uPlus z + greenC2 a b k W₀ pPlus g z * uZero z‖ₑ ≤
      ∫⁻ s, ENNReal.ofReal (M * Real.exp (-β * |z - s|)) * ‖g s‖ₑ
        ∂(volume.restrict (Iio (0 : ℝ))) := by
  intro M β
  set α : ℝ := k * quadD a b 0 / quadD a b 1
  set rp := charRootPlus a b k lam
  set rm := charRootMinus a b k lam
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hD0_pos : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha0 (ha0.trans hab)
  have hD1_pos : 0 < quadD a b 1 := by
    rw [quadD_one]; exact mul_pos (sub_pos.mpr (hab.trans hb1)) (sub_pos.mpr hb1)
  have hα_pos : 0 < α := div_pos (mul_pos hk hD0_pos) hD1_pos
  obtain ⟨_, hrm_neg, _⟩ := charRoot_re_of_mem_omegaRegion ha0 hab hb1 hk hlam
  have hvieta : rp.re + rm.re = α := by
    simpa only [Complex.add_re, Complex.ofReal_re] using
      congrArg Complex.re (charRootPlus_add_charRootMinus (k := k) hD1_pos.ne' lam)
  have hβ_le_rp : β ≤ rp.re := by dsimp only [β]; linarith
  have hW_pos : 0 < ‖W₀‖ := norm_pos_iff.mpr hW₀
  have hterm1 : ‖greenC1 a b k W₀ pZero g z * uPlus z‖ₑ ≤
      ∫⁻ s in Ioc z 0, ENNReal.ofReal (M * Real.exp (-β * |z - s|)) * ‖g s‖ₑ := by
    dsimp only [greenC1]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz, neg_mul, eNorm_neg,
      ← integral_mul_const]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono_ae' measurableSet_Ioc ?_)
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs0 : s ≤ 0 := hs.2
    have hzs : z ≤ s := hs.1.le
    rw [show ‖greenF1 a b k W₀ pZero g s * uPlus z‖ₑ =
        ENNReal.ofReal ‖(slWeightS3 a b k s : ℂ) / W₀ * pZero s * uPlus z‖ * ‖g s‖ₑ by
      dsimp only [greenF1]
      rw [show (slWeightS3 a b k s : ℂ) / W₀ * pZero s * g s * uPlus z =
          ((slWeightS3 a b k s : ℂ) / W₀ * pZero s * uPlus z) * g s by ring,
        eNorm_mul, ofReal_norm]]
    gcongr
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (slWeightS3_pos hab k s)]
    have hexp_eq : Real.exp (-α * s) * Real.exp (rm.re * s) * Real.exp (rp.re * z) =
        Real.exp (rp.re * (z - s)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linear_combination s * hvieta
    have hexp_le : Real.exp (rp.re * (z - s)) ≤ Real.exp (-β * |z - s|) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hzs)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hdiv : slWeightS3 a b k s / ‖W₀‖ ≤ cS3 / ‖W₀‖ * Real.exp (-α * s) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hS3 s hs0) hW_pos.le
    calc slWeightS3 a b k s / ‖W₀‖ * ‖pZero s‖ * ‖uPlus z‖
        ≤ (cS3 / ‖W₀‖ * Real.exp (-α * s)) * (C0 * Real.exp (rm.re * s)) *
            (Cp * Real.exp (rp.re * z)) :=
          mul_le_mul (mul_le_mul hdiv (hb0 s hs0) (norm_nonneg _) (by positivity))
            (hbu z hz) (norm_nonneg _) (by positivity)
      _ = M * (Real.exp (-α * s) * Real.exp (rm.re * s) * Real.exp (rp.re * z)) := by
          dsimp only [M]; ring
      _ ≤ M * Real.exp (-β * |z - s|) := by
          rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hterm2 : ‖greenC2 a b k W₀ pPlus g z * uZero z‖ₑ ≤
      ∫⁻ s in Iic z, ENNReal.ofReal (M * Real.exp (-β * |z - s|)) * ‖g s‖ₑ := by
    dsimp only [greenC2]
    rw [← integral_mul_const]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono_ae' measurableSet_Iic ?_)
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs0 : s ≤ 0 := hs.trans hz
    rw [show ‖greenF2 a b k W₀ pPlus g s * uZero z‖ₑ =
        ENNReal.ofReal ‖(slWeightS3 a b k s : ℂ) / W₀ * pPlus s * uZero z‖ * ‖g s‖ₑ by
      dsimp only [greenF2]
      rw [neg_mul, eNorm_neg, show (slWeightS3 a b k s : ℂ) / W₀ * pPlus s * g s * uZero z =
          ((slWeightS3 a b k s : ℂ) / W₀ * pPlus s * uZero z) * g s by ring,
        eNorm_mul, ofReal_norm]]
    gcongr
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (slWeightS3_pos hab k s)]
    have hexp_eq : Real.exp (-α * s) * Real.exp (rp.re * s) * Real.exp (rm.re * z) =
        Real.exp (-β * |z - s|) := by
      rw [← Real.exp_add, ← Real.exp_add, abs_of_nonneg (sub_nonneg.mpr hs)]
      congr 1; dsimp only [β]; linear_combination s * hvieta
    have hdiv : slWeightS3 a b k s / ‖W₀‖ ≤ cS3 / ‖W₀‖ * Real.exp (-α * s) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hS3 s hs0) hW_pos.le
    calc slWeightS3 a b k s / ‖W₀‖ * ‖pPlus s‖ * ‖uZero z‖
        ≤ (cS3 / ‖W₀‖ * Real.exp (-α * s)) * (Cp * Real.exp (rp.re * s)) *
            (C0 * Real.exp (rm.re * z)) :=
          mul_le_mul (mul_le_mul hdiv (hbp s hs0) (norm_nonneg _) (by positivity))
            (hbv z hz) (norm_nonneg _) (by positivity)
      _ = M * (Real.exp (-α * s) * Real.exp (rp.re * s) * Real.exp (rm.re * z)) := by
          dsimp only [M]; ring
      _ = M * Real.exp (-β * |z - s|) := by rw [hexp_eq]
  calc ‖greenC1 a b k W₀ pZero g z * uPlus z + greenC2 a b k W₀ pPlus g z * uZero z‖ₑ
      ≤ ‖greenC1 a b k W₀ pZero g z * uPlus z‖ₑ + ‖greenC2 a b k W₀ pPlus g z * uZero z‖ₑ :=
        eNorm_add_le _ _
    _ ≤ (∫⁻ s in Ioc z 0, ENNReal.ofReal (M * Real.exp (-β * |z - s|)) * ‖g s‖ₑ) +
        (∫⁻ s in Iic z, ENNReal.ofReal (M * Real.exp (-β * |z - s|)) * ‖g s‖ₑ) :=
        add_le_add hterm1 hterm2
    _ = ∫⁻ s in Iic (0 : ℝ), ENNReal.ofReal (M * Real.exp (-β * |z - s|)) * ‖g s‖ₑ := by
        rw [add_comm, ← lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
          Iic_union_Ioc_eq_Iic hz]
    _ = ∫⁻ s, ENNReal.ofReal (M * Real.exp (-β * |z - s|)) * ‖g s‖ₑ
          ∂(volume.restrict (Iio (0 : ℝ))) := by
        rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]

private theorem schur_eLpNorm_bound {M β : ℝ} {f g : ℝ → ℂ} (hM : 0 ≤ M) (hβ : 0 < β)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Iio (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Iio (0 : ℝ))))
    (hpt : ∀ z ≤ 0, ‖f z‖ₑ ≤
      ∫⁻ s, ENNReal.ofReal (M * Real.exp (-β * |z - s|)) * ‖g s‖ₑ
        ∂(volume.restrict (Iio (0 : ℝ)))) :
    MemLp f 2 (volume.restrict (Iio (0 : ℝ))) ∧
      eLpNorm f 2 (volume.restrict (Iio (0 : ℝ))) ≤
        ENNReal.ofReal (2 * M / β) * eLpNorm g 2 (volume.restrict (Iio (0 : ℝ))) := by
  set μ : Measure ℝ := volume.restrict (Iio (0 : ℝ))
  let K : ℝ → ℝ → ℝ≥0∞ := fun z s ↦ ENNReal.ofReal (M * Real.exp (-β * |z - s|))
  have hK_meas : AEMeasurable (Function.uncurry K) (μ.prod μ) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_snd)))))
      ).measurable.aemeasurable
  have hA : ∀ᵐ z ∂μ, ∫⁻ s, K z s ∂μ ≤ ENNReal.ofReal (2 * M / β) :=
    Eventually.of_forall fun z ↦ lintegral_exp_neg_mul_abs_le hM hβ z
  have hB : ∀ᵐ s ∂μ, ∫⁻ z, K z s ∂μ ≤ ENNReal.ofReal (2 * M / β) :=
    Eventually.of_forall fun s ↦ by
      have hsym : (fun z ↦ K z s) = fun z ↦ K s z := by
        ext z; dsimp only [K]; rw [abs_sub_comm]
      rw [hsym]; exact lintegral_exp_neg_mul_abs_le hM hβ s
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := μ) (ν := μ) hK_meas
    hg.aestronglyMeasurable.eNorm one_le_two hA hB
  have hpow : ENNReal.ofReal (2 * M / β) ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) *
      ENNReal.ofReal (2 * M / β) ^ (2 : ℝ≥0∞).toReal⁻¹ = ENNReal.ofReal (2 * M / β) := by
    rw [ENNReal.toReal_ofNat,
      ← ENNReal.rpow_add_of_nonneg (1 - (2 : ℝ)⁻¹) (2 : ℝ)⁻¹ (by norm_num) (by norm_num)]
    norm_num
  rw [hpow, eLpNorm_eNorm g hg.aestronglyMeasurable] at hschur
  have hmono : eLpNorm f 2 μ ≤ eLpNorm (fun z ↦ ∫⁻ s, K z s * ‖g s‖ₑ ∂μ) 2 μ := by
    refine eLpNorm_mono_eNorm_ae hf_meas ?_
    rw [ae_restrict_iff' measurableSet_Iio]
    refine Eventually.of_forall fun z hz ↦ ?_
    simpa only [eNorm_eq_self] using hpt z hz.le
  have hle := hmono.trans hschur
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top), hle⟩

private theorem memLp_ode_sndDeriv {a b k : ℝ} {lam : ℂ} {v v' g : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hp : MemLp v 2 (volume.restrict (Iio (0 : ℝ))))
    (hp1 : MemLp v' 2 (volume.restrict (Iio (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Iio (0 : ℝ)))) :
    MemLp (fun z ↦ (lam * v z - (twCoeffA1 a b k z : ℂ) * v' z -
        (twCoeffA0 a b k z : ℂ) * v z - g z) / (twCoeffA2 a b k z : ℂ)) 2
      (volume.restrict (Iio (0 : ℝ))) := by
  have hzs := twShockPos_neg hab hul hur hk
  obtain ⟨C1, hC1⟩ := bounded_twCoeffA1_Iic hab hul hur hk
  obtain ⟨C0, hC0⟩ := bounded_twCoeffA0_Iic hab hul hur hk
  obtain ⟨hA1_l, hA1_r⟩ := continuousOn_twCoeffA1_pieces hab hul hur hk
  obtain ⟨hA0_l, hA0_r⟩ := continuousOn_twCoeffA0_pieces hab hul hur hk
  have hmul : ∀ {c : ℝ → ℝ} {u : ℝ → ℂ} {C : ℝ},
      AEStronglyMeasurable c (volume.restrict (Iio (0 : ℝ))) →
      (∀ z ≤ 0, |c z| ≤ C) → MemLp u 2 (volume.restrict (Iio (0 : ℝ))) →
      MemLp (fun z ↦ (c z : ℂ) * u z) 2 (volume.restrict (Iio (0 : ℝ))) := by
    intro c u C hmc hC hu
    refine hu.of_le_mul (c := C)
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hmc).mul hu.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Iio]
    refine Eventually.of_forall fun z hz ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC z hz.le) (norm_nonneg _)
  have hm1 := aestronglyMeasurable_of_shock_split hzs hA1_l hA1_r
  have hm0 := aestronglyMeasurable_of_shock_split hzs hA0_l hA0_r
  have hnum : MemLp (fun z ↦ lam * v z - (twCoeffA1 a b k z : ℂ) * v' z -
      (twCoeffA0 a b k z : ℂ) * v z - g z) 2 (volume.restrict (Iio (0 : ℝ))) :=
    (((hp.const_mul lam).sub (hmul hm1 hC1 hp1)).sub (hmul hm0 hC0 hp)).sub hg
  have hinv_cont : Continuous (fun z ↦ (twCoeffA2 a b k z)⁻¹) := by
    have hfun : (fun z ↦ (twCoeffA2 a b k z)⁻¹) = fun z ↦ (quadD a b (twProfile a b k z))⁻¹ := by
      ext z; rw [twCoeffA2_def]
    rw [hfun]
    exact (continuous_quadD_comp_twProfile hab hul hur hk).inv₀
      fun z ↦ (quadD_twProfile_pos hab k z).ne'
  have hinv_bd : ∀ z ≤ 0, |(twCoeffA2 a b k z)⁻¹| ≤ ((b - a) ^ 2 / 2)⁻¹ := fun z _ ↦ by
    rw [abs_inv, twCoeffA2_def, abs_of_pos (quadD_twProfile_pos hab k z)]
    exact inv_anti₀ (by positivity) (quadD_twProfile_ge hab k z)
  have hres := hmul hinv_cont.aestronglyMeasurable hinv_bd hnum
  refine hres.ae_eq (Eventually.of_forall fun z ↦ ?_)
  dsimp only; push_cast; ring

private theorem green_isH2ZeroRep {a b k : ℝ} {lam W₀ : ℂ} {pPlus pPlus' pZero pZero' g : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hpPlus : IsPiecewiseOdeSol a b k lam pPlus pPlus')
    (hpZero : IsPiecewiseOdeSol a b k lam pZero pZero')
    (hpZero0 : pZero 0 = 0) (hW₀ : W₀ ≠ 0)
    (hW : ∀ z ≤ 0, weightedWronskian a b k pPlus pPlus' pZero pZero' z = W₀)
    (hg : MemLp g 2 (volume.restrict (Iio (0 : ℝ))))
    (hf2 : IntegrableOn (greenF2 a b k W₀ pPlus g) (Iic (0 : ℝ)) volume)
    (hmp : MemLp (greenVal a b k W₀ pPlus pZero g) 2 (volume.restrict (Iio (0 : ℝ))))
    (hmp1 : MemLp (greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g) 2
      (volume.restrict (Iio (0 : ℝ))))
    (hmp2 : MemLp (greenSndDeriv a b k lam W₀ pPlus pPlus' pZero pZero' g) 2
      (volume.restrict (Iio (0 : ℝ)))) :
    IsH2ZeroRep (greenVal a b k W₀ pPlus pZero g)
      (greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g)
      (greenSndDeriv a b k lam W₀ pPlus pPlus' pZero pZero' g) := by
  have hpZero_c : ContinuousOn pZero (Iic (0 : ℝ)) :=
    ((isPiecewiseOdeSol_def _ _ _ _ _ _).mp hpZero).1
  have hc2_ac : ∀ {x y : ℝ}, x ≤ y → y ≤ 0 →
      AbsolutelyContinuousOnInterval (greenC2 a b k W₀ pPlus g) x y ∧
      ∀ᵐ t, t ∈ uIoc x y → HasDerivAt (greenC2 a b k W₀ pPlus g)
        (greenF2 a b k W₀ pPlus g t) t := fun {x y} hxy hy ↦ by
    have hf2_xy : IntervalIntegrable (greenF2 a b k W₀ pPlus g) volume x y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
        (hf2.mono_set fun _ hs ↦ hs.2.trans hy)
    exact ac_and_ae_hasDerivAt_of_integral hxy hf2_xy fun t ht ↦ by
      linear_combination greenC2_sub_eq_intervalIntegral hf2 ht.1 (ht.2.trans hy)
  have hftc1 : ∀ x y : ℝ, x ≤ y → y ≤ 0 →
      greenVal a b k W₀ pPlus pZero g y - greenVal a b k W₀ pPlus pZero g x =
        ∫ t in x..y, greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g t := by
    intro x y hxy hy
    obtain ⟨hc1, hdc1⟩ := greenC1_ac (W₀ := W₀) hab hul hur hk hpZero_c hg hxy hy
    obtain ⟨hc2, hdc2⟩ := hc2_ac hxy hy
    obtain ⟨hpp, hdpp⟩ := odeSol_ac_val hpPlus hxy hy
    obtain ⟨hp0, hdp0⟩ := odeSol_ac_val hpZero hxy hy
    obtain ⟨hi1, heq1⟩ := integral_mul_add_mul_of_ac hc1 hpp hdc1 hdpp
    obtain ⟨hi2, heq2⟩ := integral_mul_add_mul_of_ac hc2 hp0 hdc2 hdp0
    have hsum : greenVal a b k W₀ pPlus pZero g y - greenVal a b k W₀ pPlus pZero g x =
        ∫ t in x..y, ((greenC1 a b k W₀ pZero g t * pPlus' t +
          greenF1 a b k W₀ pZero g t * pPlus t) +
          (greenC2 a b k W₀ pPlus g t * pZero' t +
          greenF2 a b k W₀ pPlus g t * pZero t)) := by
      rw [intervalIntegral.integral_add hi1 hi2, ← heq1, ← heq2]
      dsimp only [greenVal]; ring
    rw [hsum]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [greenDeriv, greenF1, greenF2]; ring
  have hftc2_piece : ∀ {u v : ℝ}, u ≤ v → v ≤ 0 →
      (v ≤ twShockPos a b k ∨ twShockPos a b k ≤ u) →
      greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g v -
          greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g u =
        ∫ t in u..v, greenSndDeriv a b k lam W₀ pPlus pPlus' pZero pZero' g t := by
    intro u v huv hv hpiece
    obtain ⟨hc1, hdc1⟩ := greenC1_ac (W₀ := W₀) hab hul hur hk hpZero_c hg huv hv
    obtain ⟨hc2, hdc2⟩ := hc2_ac huv hv
    obtain ⟨hpp', hdpp'⟩ := odeSol_ac_deriv_piece hab hul hur hk hpPlus huv hv hpiece
    obtain ⟨hp0', hdp0'⟩ := odeSol_ac_deriv_piece hab hul hur hk hpZero huv hv hpiece
    obtain ⟨hi1, heq1⟩ := integral_mul_add_mul_of_ac hc1 hpp' hdc1 hdpp'
    obtain ⟨hi2, heq2⟩ := integral_mul_add_mul_of_ac hc2 hp0' hdc2 hdp0'
    have hsum : greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g v -
        greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g u =
        ∫ t in u..v,
          ((greenC1 a b k W₀ pZero g t * ((lam * pPlus t - (twCoeffA1 a b k t : ℂ) * pPlus' t -
              (twCoeffA0 a b k t : ℂ) * pPlus t) / (twCoeffA2 a b k t : ℂ)) +
            greenF1 a b k W₀ pZero g t * pPlus' t) +
          (greenC2 a b k W₀ pPlus g t * ((lam * pZero t - (twCoeffA1 a b k t : ℂ) * pZero' t -
              (twCoeffA0 a b k t : ℂ) * pZero t) / (twCoeffA2 a b k t : ℂ)) +
            greenF2 a b k W₀ pPlus g t * pZero' t)) := by
      rw [intervalIntegral.integral_add hi1 hi2, ← heq1, ← heq2]
      dsimp only [greenDeriv]; ring
    rw [hsum]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le huv] at ht
    have ht0 : t ≤ 0 := ht.2.trans hv
    have hWt : (slWeightS1 a b k t : ℂ) * (pPlus t * pZero' t - pPlus' t * pZero t) = W₀ := by
      simpa only [weightedWronskian_def] using hW t ht0
    have hS1_eq : (slWeightS1 a b k t : ℂ) =
        (twCoeffA2 a b k t : ℂ) * (slWeightS3 a b k t : ℂ) := by
      rw [slWeightS1_def, slWeightS3_def, twCoeffA2_def]; push_cast; ring
    have hW3 : (slWeightS3 a b k t : ℂ) * (pPlus t * pZero' t - pPlus' t * pZero t) *
        (twCoeffA2 a b k t : ℂ) = W₀ := by
      linear_combination hWt - (pPlus t * pZero' t - pPlus' t * pZero t) * hS1_eq
    have ha2 : (twCoeffA2 a b k t : ℂ) ≠ 0 := twCoeffA2_ne_zero hab t
    dsimp only [greenSndDeriv, greenVal, greenDeriv, greenF1, greenF2]
    field_simp [ha2, hW₀]
    linear_combination -g t * hW3
  have hftc2 : ∀ x y : ℝ, x ≤ y → y ≤ 0 →
      greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g y -
          greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g x =
        ∫ t in x..y, greenSndDeriv a b k lam W₀ pPlus pPlus' pZero pZero' g t := by
    intro x y hxy hy
    set z_s := twShockPos a b k
    have hzs := twShockPos_neg hab hul hur hk
    by_cases hyz : y ≤ z_s
    · exact hftc2_piece hxy hy (Or.inl hyz)
    · push Not at hyz
      by_cases hzx : z_s ≤ x
      · exact hftc2_piece hxy hy (Or.inr hzx)
      · push Not at hzx
        have h1 := hftc2_piece hzx.le hzs.le (Or.inl le_rfl)
        have h2 := hftc2_piece hyz.le hy (Or.inr le_rfl)
        have hi1 := intervalIntegrable_of_memLp_Iio hmp2 (hxy.trans hy) hzs.le
        have hi2 := intervalIntegrable_of_memLp_Iio hmp2 hzs.le hy
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ← h1, ← h2]; ring
  rw [isH2ZeroRep_def]
  refine ⟨hmp, hmp1, hmp2, ?_, hftc1, hftc2⟩
  simp [greenVal, greenC1, hpZero0]

private theorem greenVal_congr_ae {a b k : ℝ} {W₀ : ℂ} {pPlus pZero g₁ g₂ : ℝ → ℂ}
    (hae : g₁ =ᵐ[volume.restrict (Iio (0 : ℝ))] g₂) {z : ℝ} (hz : z ≤ 0) :
    greenVal a b k W₀ pPlus pZero g₁ z = greenVal a b k W₀ pPlus pZero g₂ z := by
  have hc1 : greenC1 a b k W₀ pZero g₁ z = greenC1 a b k W₀ pZero g₂ z := by
    dsimp only [greenC1]
    rw [intervalIntegral.integral_of_ge hz, intervalIntegral.integral_of_ge hz]
    congr 1
    refine integral_congr_ae ?_
    have hsub := Measure.ae_le_iff_absolutelyContinuous.mpr
      (Measure.absolutelyContinuous_of_le (restrict_Ioc_le_Iio (x := z) le_rfl)) hae
    filter_upwards [hsub] with s hs
    dsimp only [greenF1]; rw [hs]
  have hc2 : greenC2 a b k W₀ pPlus g₁ z = greenC2 a b k W₀ pPlus g₂ z := by
    dsimp only [greenC2]
    have hle : volume.restrict (Iic z) ≤ volume.restrict (Iio (0 : ℝ)) := by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic]
      exact Measure.restrict_mono (Iic_subset_Iic.mpr hz) le_rfl
    have hsub := Measure.ae_le_iff_absolutelyContinuous.mpr
      (Measure.absolutelyContinuous_of_le hle) hae
    refine integral_congr_ae ?_
    filter_upwards [hsub] with s hs
    dsimp only [greenF2]; rw [hs]
  dsimp only [greenVal]; rw [hc1, hc2]

private theorem greenVal_add {a b k : ℝ} {W₀ : ℂ} {pPlus pZero g₁ g₂ : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hp0 : ContinuousOn pZero (Iic (0 : ℝ)))
    (hg₁ : MemLp g₁ 2 (volume.restrict (Iio (0 : ℝ))))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Iio (0 : ℝ))))
    (hf2₁ : IntegrableOn (greenF2 a b k W₀ pPlus g₁) (Iic (0 : ℝ)) volume)
    (hf2₂ : IntegrableOn (greenF2 a b k W₀ pPlus g₂) (Iic (0 : ℝ)) volume)
    {z : ℝ} (hz : z ≤ 0) :
    greenVal a b k W₀ pPlus pZero (g₁ + g₂) z =
      greenVal a b k W₀ pPlus pZero g₁ z + greenVal a b k W₀ pPlus pZero g₂ z := by
  have hc1 : greenC1 a b k W₀ pZero (g₁ + g₂) z =
      greenC1 a b k W₀ pZero g₁ z + greenC1 a b k W₀ pZero g₂ z := by
    have hfun : greenF1 a b k W₀ pZero (g₁ + g₂) =
        fun s ↦ greenF1 a b k W₀ pZero g₁ s + greenF1 a b k W₀ pZero g₂ s := by
      ext s; dsimp only [greenF1, Pi.add_apply]; ring
    dsimp only [greenC1]
    rw [hfun, intervalIntegral.integral_add
      (greenF1_intervalIntegrable hab hul hur hk hp0 hg₁ le_rfl hz)
      (greenF1_intervalIntegrable hab hul hur hk hp0 hg₂ le_rfl hz)]
  have hc2 : greenC2 a b k W₀ pPlus (g₁ + g₂) z =
      greenC2 a b k W₀ pPlus g₁ z + greenC2 a b k W₀ pPlus g₂ z := by
    have hfun : greenF2 a b k W₀ pPlus (g₁ + g₂) =
        fun s ↦ greenF2 a b k W₀ pPlus g₁ s + greenF2 a b k W₀ pPlus g₂ s := by
      ext s; dsimp only [greenF2, Pi.add_apply]; ring
    dsimp only [greenC2]
    rw [hfun, integral_add (hf2₁.mono_set (Iic_subset_Iic.mpr hz))
      (hf2₂.mono_set (Iic_subset_Iic.mpr hz))]
  dsimp only [greenVal]; rw [hc1, hc2]; ring

private theorem greenVal_smul {a b k : ℝ} {W₀ c : ℂ} {pPlus pZero g : ℝ → ℂ} (z : ℝ) :
    greenVal a b k W₀ pPlus pZero (c • g) z = c * greenVal a b k W₀ pPlus pZero g z := by
  have hc1 : greenC1 a b k W₀ pZero (c • g) z = c * greenC1 a b k W₀ pZero g z := by
    have hfun : greenF1 a b k W₀ pZero (c • g) = fun s ↦ c * greenF1 a b k W₀ pZero g s := by
      ext s; dsimp only [greenF1, Pi.smul_apply, smul_eq_mul]; ring
    dsimp only [greenC1]; rw [hfun, intervalIntegral.integral_const_mul]
  have hc2 : greenC2 a b k W₀ pPlus (c • g) z = c * greenC2 a b k W₀ pPlus g z := by
    have hfun : greenF2 a b k W₀ pPlus (c • g) = fun s ↦ c * greenF2 a b k W₀ pPlus g s := by
      ext s; dsimp only [greenF2, Pi.smul_apply, smul_eq_mul]; ring
    dsimp only [greenC2]; rw [hfun, integral_const_mul]
  dsimp only [greenVal]; rw [hc1, hc2]; ring

/-- Every spectral parameter `λ ∈ Ω` that is not an eigenvalue of `twLinOp` lies in the resolvent
set of `twLinOp`, witnessed by the bounded Green's function integral operator. -/
theorem omegaRegion_resolvent_of_notMem_pointSpectrum {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    {lam : ℂ} (hlam : lam ∈ omegaRegion a b k)
    (hnp : lam ∉ (twLinOp a b k hab hul hur hk).pointSpectrum) :
    lam ∈ (twLinOp a b k hab hul hur hk).resolventSet := by
  set μ : Measure ℝ := volume.restrict (Iio (0 : ℝ))
  set T := twLinOp a b k hab hul hur hk
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hD1_pos : 0 < quadD a b 1 := by
    rw [quadD_one]; exact mul_pos (sub_pos.mpr (hab.trans hb1)) (sub_pos.mpr hb1)
  obtain ⟨_, hrm_neg, _⟩ := charRoot_re_of_mem_omegaRegion ha0 hab hb1 hk hlam
  set β : ℝ := -(charRootMinus a b k lam).re
  have hβ_pos : 0 < β := neg_pos.mpr hrm_neg
  have hrp_eq : (charRootPlus a b k lam).re = k * quadD a b 0 / quadD a b 1 + β := by
    have hv : (charRootPlus a b k lam).re + (charRootMinus a b k lam).re =
        k * quadD a b 0 / quadD a b 1 := by
      simpa only [Complex.add_re, Complex.ofReal_re] using
        congrArg Complex.re (charRootPlus_add_charRootMinus (k := k) hD1_pos.ne' lam)
    dsimp only [β]; linarith
  obtain ⟨pPlus, pPlus', Cp, hCp, hpPlus, hlim, hbp⟩ :=
    exists_decayingOdeSol_omegaRegion hab hul hur hk hlam
  set pZero := (dirichletOdeSol a b k lam).1
  set pZero' := (dirichletOdeSol a b k lam).2
  have hpZero : IsPiecewiseOdeSol a b k lam pZero pZero' :=
    dirichletOdeSol_isPiecewiseOdeSol hab hul hur hk lam
  have hpZero0 : pZero 0 = 0 := dirichletOdeSol_zero_val hab hul hur hk lam
  have hpZero'0 : pZero' 0 = 1 := dirichletOdeSol_zero_deriv hab hul hur hk lam
  obtain ⟨C0, hC0, hb0⟩ := omegaRegion_ode_growth_bound hab hul hur hk hlam hpZero
  have hpPlus0 : pPlus 0 ≠ 0 := decayingOdeSol_zero_ne_zero_of_not_eigenvalue
    hab hul hur hk hlam hnp hpPlus hlim ⟨Cp, hCp, hbp⟩
  set W₀ : ℂ := weightedWronskian a b k pPlus pPlus' pZero pZero' 0
  have hW₀_eq : W₀ = (slWeightS1 a b k 0 : ℂ) * pPlus 0 := by
    dsimp only [W₀]; rw [weightedWronskian_def, hpZero0, hpZero'0]; ring
  have hW₀ : W₀ ≠ 0 :=
    hW₀_eq ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr (slWeightS1_pos hab k 0).ne') hpPlus0
  have hW_const : ∀ z ≤ 0, weightedWronskian a b k pPlus pPlus' pZero pZero' z = W₀ :=
    fun z hz ↦ weightedWronskian_const hab hul hur hk hpPlus hpZero hz le_rfl
  obtain ⟨_, cS3, _, hcS3, hS3⟩ := slWeightS3_asymp hab hul hur hk
  set M : ℝ := cS3 / ‖W₀‖ * C0 * Cp
  have hM_nn : 0 ≤ M := by positivity
  obtain ⟨hpPlus_c, hpPlus'_c, _⟩ := (isPiecewiseOdeSol_def _ _ _ _ _ _).mp hpPlus
  obtain ⟨hpZero_c, hpZero'_c, _⟩ := (isPiecewiseOdeSol_def _ _ _ _ _ _).mp hpZero
  have hf2_int : ∀ {g : ℝ → ℂ}, MemLp g 2 μ →
      IntegrableOn (greenF2 a b k W₀ pPlus g) (Iic (0 : ℝ)) volume := fun {g} hg ↦
    greenF2_integrableOn_Iic hab hul hur hk hβ_pos hpPlus_c
      (fun s hs ↦ by rw [← hrp_eq]; exact (hbp s hs).1) hg
  have hgreen_props : ∀ g : Lp ℂ 2 μ,
      MemLp (greenVal a b k W₀ pPlus pZero g) 2 μ ∧
      eLpNorm (greenVal a b k W₀ pPlus pZero g) 2 μ ≤
        ENNReal.ofReal (2 * M / β) * eLpNorm (g : ℝ → ℂ) 2 μ ∧
      IsH2ZeroRep (greenVal a b k W₀ pPlus pZero g)
        (greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g)
        (greenSndDeriv a b k lam W₀ pPlus pPlus' pZero pZero' g) := by
    intro g
    have hg : MemLp (g : ℝ → ℂ) 2 μ := Lp.memLp g
    have hf2g := hf2_int hg
    obtain ⟨hc1_c, hc2_c⟩ := continuousOn_greenC1_greenC2 hab hul hur hk hpZero_c hg hf2g
    have hval_c : ContinuousOn (greenVal a b k W₀ pPlus pZero g) (Iic (0 : ℝ)) :=
      (hc1_c.mul hpPlus_c).add (hc2_c.mul hpZero_c)
    have hder_c : ContinuousOn (greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g) (Iic (0 : ℝ)) :=
      (hc1_c.mul hpPlus'_c).add (hc2_c.mul hpZero'_c)
    obtain ⟨hmp, hbd⟩ := schur_eLpNorm_bound hM_nn hβ_pos
      ((hval_c.mono Iio_subset_Iic_self).aestronglyMeasurable measurableSet_Iio) hg
      fun z hz ↦ green_pair_enorm_le_lintegral hab hul hur hk hlam hCp hC0 hcS3 hW₀
        (fun s hs ↦ (hS3 s hs).2) (fun s hs ↦ (hbp s hs).1) (fun s hs ↦ (hbp s hs).1)
        (fun s hs ↦ (hb0 s hs).1) (fun s hs ↦ (hb0 s hs).1) hz
    obtain ⟨hmp1, _⟩ := schur_eLpNorm_bound hM_nn hβ_pos
      ((hder_c.mono Iio_subset_Iic_self).aestronglyMeasurable measurableSet_Iio) hg
      fun z hz ↦ green_pair_enorm_le_lintegral hab hul hur hk hlam hCp hC0 hcS3 hW₀
        (fun s hs ↦ (hS3 s hs).2) (fun s hs ↦ (hbp s hs).1) (fun s hs ↦ (hbp s hs).2)
        (fun s hs ↦ (hb0 s hs).1) (fun s hs ↦ (hb0 s hs).2) hz
    have hmp2 : MemLp (greenSndDeriv a b k lam W₀ pPlus pPlus' pZero pZero' g) 2 μ :=
      memLp_ode_sndDeriv (lam := lam) hab hul hur hk hmp hmp1 hg
    exact ⟨hmp, hbd, green_isH2ZeroRep hab hul hur hk hpPlus hpZero hpZero0 hW₀ hW_const
      hg hf2g hmp hmp1 hmp2⟩
  let Rlin : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun g ↦ (hgreen_props g).1.toLp (greenVal a b k W₀ pPlus pZero g)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        refine ((hgreen_props (g₁ + g₂)).1.coeFn_toLp).trans
          (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        filter_upwards [(hgreen_props g₁).1.coeFn_toLp, (hgreen_props g₂).1.coeFn_toLp,
          ae_restrict_mem measurableSet_Iio] with z hz1 hz2 hzlt
        simp only [Pi.add_apply, hz1, hz2]
        rw [greenVal_congr_ae (Lp.coeFn_add g₁ g₂) hzlt.le,
          greenVal_add hab hul hur hk hpZero_c (Lp.memLp g₁) (Lp.memLp g₂)
            (hf2_int (Lp.memLp g₁)) (hf2_int (Lp.memLp g₂)) hzlt.le]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        refine ((hgreen_props (c • g)).1.coeFn_toLp).trans
          (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
        filter_upwards [(hgreen_props g).1.coeFn_toLp,
          ae_restrict_mem measurableSet_Iio] with z hz hzlt
        simp only [Pi.smul_apply, smul_eq_mul, hz]
        rw [greenVal_congr_ae (Lp.coeFn_smul c g) hzlt.le, greenVal_smul] }
  let R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Rlin.mkContinuous (2 * M / β) fun g ↦ by
    rw [Lp.norm_def, Lp.norm_def,
      show eLpNorm (Rlin g) 2 μ = eLpNorm (greenVal a b k W₀ pPlus pZero g) 2 μ from
        eLpNorm_congr_ae (hgreen_props g).1.coeFn_toLp]
    calc (eLpNorm (greenVal a b k W₀ pPlus pZero g) 2 μ).toReal
        ≤ (ENNReal.ofReal (2 * M / β) * eLpNorm (g : ℝ → ℂ) 2 μ).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top)
            (hgreen_props g).2.1
      _ = 2 * M / β * (eLpNorm (g : ℝ → ℂ) 2 μ).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hR_coe : ∀ g : Lp ℂ 2 μ, (R g : ℝ → ℂ) =ᵐ[μ] greenVal a b k W₀ pPlus pZero g :=
    fun g ↦ (hgreen_props g).1.coeFn_toLp
  have hmem : ∀ g : Lp ℂ 2 μ, R g ∈ T.domain := fun g ↦
    (mem_twLinOp_domain_iff hab hul hur hk (R g)).mpr
      ⟨greenVal a b k W₀ pPlus pZero g,
       greenDeriv a b k W₀ pPlus pPlus' pZero pZero' g,
       greenSndDeriv a b k lam W₀ pPlus pPlus' pZero pZero' g,
       hR_coe g, (hgreen_props g).2.2⟩
  have hright : ∀ g : Lp ℂ 2 μ, lam • R g - T ⟨R g, hmem g⟩ = g := fun g ↦ by
    apply Lp.ext
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [Lp.coeFn_smul lam (R g), hR_coe g,
      coeFn_twLinOp_apply hab hul hur hk (hmem g) (hR_coe g)
        (hgreen_props g).2.2] with z hsmul hR hT
    change (lam • R g : Lp ℂ 2 μ) z - (twLinOp a b k hab hul hur hk ⟨R g, hmem g⟩ : Lp ℂ 2 μ) z =
      (g : ℝ → ℂ) z
    simp only [hsmul, Pi.smul_apply, smul_eq_mul, hR, hT, twLinExpr_def, greenSndDeriv]
    field_simp [twCoeffA2_ne_zero hab z]; ring
  have hres : LinearPMap.IsResolventAt T lam R :=
    { mem_domain := hmem
      smul_sub_apply := hright
      apply_smul_sub := fun x ↦ by
        set y : Lp ℂ 2 μ := lam • (x : Lp ℂ 2 μ) - T x
        let d : T.domain := ⟨R y, hmem y⟩ - x
        have hd_eig : T d = lam • (d : Lp ℂ 2 μ) := by
          have hRy : T ⟨R y, hmem y⟩ = lam • R y - y := calc
            T ⟨R y, hmem y⟩ = lam • R y - (lam • R y - T ⟨R y, hmem y⟩) := by abel
            _ = lam • R y - y := by rw [hright y]
          have hmap : T d = T ⟨R y, hmem y⟩ - T x := map_sub T.toFun ⟨R y, hmem y⟩ x
          rw [hmap, hRy, show (d : Lp ℂ 2 μ) = R y - (x : Lp ℂ 2 μ) from rfl, smul_sub]
          dsimp only [y]; abel
        have hd0 : (d : Lp ℂ 2 μ) = 0 := by
          by_contra hne
          exact hnp ((LinearPMap.mem_pointSpectrum_iff (T := T)).mpr ⟨d, hne, hd_eig⟩)
        exact sub_eq_zero.mp hd0 }
  exact hres.mem_resolventSet

/-- On the exterior region `Ω`, the spectrum of `twLinOp` coincides with its point spectrum. -/
theorem omegaRegion_inter_spectrum_eq_pointSpectrum {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    omegaRegion a b k ∩ (twLinOp a b k hab hul hur hk).spectrum =
      omegaRegion a b k ∩ (twLinOp a b k hab hul hur hk).pointSpectrum := by
  ext lam
  constructor
  · rintro ⟨hlam, hspec⟩
    refine ⟨hlam, ?_⟩
    by_contra hnp
    exact ((LinearPMap.mem_spectrum_iff _ _).mp hspec)
      (omegaRegion_resolvent_of_notMem_pointSpectrum hab hul hur hk hlam hnp)
  · rintro ⟨hlam, hp⟩
    exact ⟨hlam, (twLinOp a b k hab hul hur hk).pointSpectrum_subset_spectrum hp⟩

/-! ### Section 3: One-Dimensional Eigenspaces in `B` (Remark 3) -/

/-- For every `λ ∈ B` (`leftRegion`), the eigenspace `ker(L(ū) - λ)` on `H²((-∞, 0)) ∩ H¹₀((-∞, 0))`
is one-dimensional over `ℂ`. -/
theorem leftRegion_eigenspace_finrank_eq_one {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    {lam : ℂ} (hlam : lam ∈ leftRegion a b k) :
    Module.finrank ℂ
      (LinearMap.ker ((twLinOp a b k hab hul hur hk).toFun -
        lam • (twLinOp a b k hab hul hur hk).domain.subtype)) = 1 := by
  set T := twLinOp a b k hab hul hur hk
  obtain ⟨x₀, hx₀_ne, hx₀_eig⟩ := (LinearPMap.mem_pointSpectrum_iff (T := T)).mp
    (leftRegion_subset_pointSpectrum hab hul hur hk hlam)
  have hx₀_ne' : x₀ ≠ 0 := fun h ↦ hx₀_ne (congrArg Subtype.val h)
  obtain ⟨q, q₁, q₂, hq_ae, hq_rep⟩ := (mem_twLinOp_domain_iff hab hul hur hk x₀.1).mp x₀.2
  have hq_ode := isPiecewiseOdeSol_of_eigenfunction hab hul hur hk x₀.2 hq_ae hq_rep hx₀_eig
  have hq0 : q 0 = 0 := ((isH2ZeroRep_def q q₁ q₂).mp hq_rep).2.2.2.1
  have hq₁0 : q₁ 0 ≠ 0 := by
    intro h0
    have hzero := isPiecewiseOdeSol_unique hab hul hur hk hq_ode
      (IsPiecewiseOdeSol.zero a b k lam) le_rfl hq0 h0
    apply hx₀_ne
    apply Lp.ext
    refine hq_ae.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    filter_upwards [ae_restrict_mem measurableSet_Iio] with z hz
    exact (hzero z hz.le).1
  have hker : LinearMap.ker (T.toFun - lam • T.domain.subtype) = Submodule.span ℂ {x₀} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have hx_eig : T x = lam • (x : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))) :=
        sub_eq_zero.mp hx
      obtain ⟨p, p₁, p₂, hp_ae, hp_rep⟩ := (mem_twLinOp_domain_iff hab hul hur hk x.1).mp x.2
      have hp_ode := isPiecewiseOdeSol_of_eigenfunction hab hul hur hk x.2 hp_ae hp_rep hx_eig
      have hp0 : p 0 = 0 := ((isH2ZeroRep_def p p₁ p₂).mp hp_rep).2.2.2.1
      set c : ℂ := p₁ 0 / q₁ 0
      have huniq := isPiecewiseOdeSol_unique hab hul hur hk hp_ode (hq_ode.smul c) le_rfl
        (by simp [hp0, hq0])
        (by simp only [Pi.smul_apply, smul_eq_mul, c]; exact (div_mul_cancel₀ _ hq₁0).symm)
      refine ⟨c, Subtype.ext (Lp.ext ?_)⟩
      refine (Lp.coeFn_smul c x₀.1).trans (Filter.EventuallyEq.trans ?_ hp_ae.symm)
      filter_upwards [hq_ae, ae_restrict_mem measurableSet_Iio] with z hqz hz
      simp only [Pi.smul_apply, smul_eq_mul, hqz]
      exact (huniq z hz.le).1.symm
    · rintro ⟨c, rfl⟩
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype, map_smul]
      change c • (T x₀ - lam • (x₀ : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ))))) = 0
      rw [hx₀_eig, sub_self, smul_zero]
  rw [hker, finrank_span_singleton hx₀_ne']

/-! ### Section 4: Surjectivity and Fredholm Index in `B` (Remark 3) -/

private def causalVal (a b k : ℝ) (W₀ : ℂ) (pOne pZero g : ℝ → ℂ) (z : ℝ) : ℂ :=
  greenC1 a b k W₀ pZero g z * pOne z - greenC1 a b k W₀ pOne g z * pZero z

private def causalDeriv (a b k : ℝ) (W₀ : ℂ) (pOne pOne' pZero pZero' g : ℝ → ℂ)
    (z : ℝ) : ℂ :=
  greenC1 a b k W₀ pZero g z * pOne' z - greenC1 a b k W₀ pOne g z * pZero' z

private def causalSndDeriv (a b k : ℝ) (lam W₀ : ℂ) (pOne pOne' pZero pZero' g : ℝ → ℂ)
    (z : ℝ) : ℂ :=
  (lam * causalVal a b k W₀ pOne pZero g z -
    (twCoeffA1 a b k z : ℂ) * causalDeriv a b k W₀ pOne pOne' pZero pZero' g z -
    (twCoeffA0 a b k z : ℂ) * causalVal a b k W₀ pOne pZero g z - g z) /
    (twCoeffA2 a b k z : ℂ)

private def causalKer (a b k : ℝ) (W₀ : ℂ) (pOne pZero : ℝ → ℂ) (s z : ℝ) : ℂ :=
  (-pZero s * pOne z + pOne s * pZero z) * (slWeightS3 a b k s : ℂ) / W₀

private def causalKerDeriv (a b k : ℝ) (W₀ : ℂ) (pOne pOne' pZero pZero' : ℝ → ℂ)
    (s z : ℝ) : ℂ :=
  (-pZero s * pOne' z + pOne s * pZero' z) * (slWeightS3 a b k s : ℂ) / W₀

private theorem causal_isH2ZeroRep {a b k : ℝ} {lam W₀ : ℂ}
    {pOne pOne' pZero pZero' g : ℝ → ℂ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hpOne : IsPiecewiseOdeSol a b k lam pOne pOne')
    (hpZero : IsPiecewiseOdeSol a b k lam pZero pZero') (hW₀ : W₀ ≠ 0)
    (hW : ∀ z ≤ 0, weightedWronskian a b k pOne pOne' pZero pZero' z = W₀)
    (hg : MemLp g 2 (volume.restrict (Iio (0 : ℝ))))
    (hmp : MemLp (causalVal a b k W₀ pOne pZero g) 2 (volume.restrict (Iio (0 : ℝ))))
    (hmp1 : MemLp (causalDeriv a b k W₀ pOne pOne' pZero pZero' g) 2
      (volume.restrict (Iio (0 : ℝ))))
    (hmp2 : MemLp (causalSndDeriv a b k lam W₀ pOne pOne' pZero pZero' g) 2
      (volume.restrict (Iio (0 : ℝ)))) :
    IsH2ZeroRep (causalVal a b k W₀ pOne pZero g)
      (causalDeriv a b k W₀ pOne pOne' pZero pZero' g)
      (causalSndDeriv a b k lam W₀ pOne pOne' pZero pZero' g) := by
  have hpOne_c : ContinuousOn pOne (Iic (0 : ℝ)) :=
    ((isPiecewiseOdeSol_def _ _ _ _ _ _).mp hpOne).1
  have hpZero_c : ContinuousOn pZero (Iic (0 : ℝ)) :=
    ((isPiecewiseOdeSol_def _ _ _ _ _ _).mp hpZero).1
  have hftc1 : ∀ x y : ℝ, x ≤ y → y ≤ 0 →
      causalVal a b k W₀ pOne pZero g y - causalVal a b k W₀ pOne pZero g x =
        ∫ t in x..y, causalDeriv a b k W₀ pOne pOne' pZero pZero' g t := by
    intro x y hxy hy
    obtain ⟨hc0, hdc0⟩ := greenC1_ac (W₀ := W₀) hab hul hur hk hpZero_c hg hxy hy
    obtain ⟨hc1, hdc1⟩ := greenC1_ac (W₀ := W₀) hab hul hur hk hpOne_c hg hxy hy
    obtain ⟨hpo, hdpo⟩ := odeSol_ac_val hpOne hxy hy
    obtain ⟨hpz, hdpz⟩ := odeSol_ac_val hpZero hxy hy
    obtain ⟨hi0, heq0⟩ := integral_mul_add_mul_of_ac hc0 hpo hdc0 hdpo
    obtain ⟨hi1, heq1⟩ := integral_mul_add_mul_of_ac hc1 hpz hdc1 hdpz
    have hdiff : causalVal a b k W₀ pOne pZero g y - causalVal a b k W₀ pOne pZero g x =
        ∫ t in x..y, ((greenC1 a b k W₀ pZero g t * pOne' t +
          greenF1 a b k W₀ pZero g t * pOne t) -
          (greenC1 a b k W₀ pOne g t * pZero' t +
          greenF1 a b k W₀ pOne g t * pZero t)) := by
      rw [intervalIntegral.integral_sub hi0 hi1, ← heq0, ← heq1]
      dsimp only [causalVal]; ring
    rw [hdiff]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [causalDeriv, greenF1]; ring
  have hftc2_piece : ∀ {u v : ℝ}, u ≤ v → v ≤ 0 →
      (v ≤ twShockPos a b k ∨ twShockPos a b k ≤ u) →
      causalDeriv a b k W₀ pOne pOne' pZero pZero' g v -
          causalDeriv a b k W₀ pOne pOne' pZero pZero' g u =
        ∫ t in u..v, causalSndDeriv a b k lam W₀ pOne pOne' pZero pZero' g t := by
    intro u v huv hv hpiece
    obtain ⟨hc0, hdc0⟩ := greenC1_ac (W₀ := W₀) hab hul hur hk hpZero_c hg huv hv
    obtain ⟨hc1, hdc1⟩ := greenC1_ac (W₀ := W₀) hab hul hur hk hpOne_c hg huv hv
    obtain ⟨hpo', hdpo'⟩ := odeSol_ac_deriv_piece hab hul hur hk hpOne huv hv hpiece
    obtain ⟨hpz', hdpz'⟩ := odeSol_ac_deriv_piece hab hul hur hk hpZero huv hv hpiece
    obtain ⟨hi0, heq0⟩ := integral_mul_add_mul_of_ac hc0 hpo' hdc0 hdpo'
    obtain ⟨hi1, heq1⟩ := integral_mul_add_mul_of_ac hc1 hpz' hdc1 hdpz'
    have hdiff : causalDeriv a b k W₀ pOne pOne' pZero pZero' g v -
        causalDeriv a b k W₀ pOne pOne' pZero pZero' g u =
        ∫ t in u..v,
          ((greenC1 a b k W₀ pZero g t * ((lam * pOne t - (twCoeffA1 a b k t : ℂ) * pOne' t -
              (twCoeffA0 a b k t : ℂ) * pOne t) / (twCoeffA2 a b k t : ℂ)) +
            greenF1 a b k W₀ pZero g t * pOne' t) -
          (greenC1 a b k W₀ pOne g t * ((lam * pZero t - (twCoeffA1 a b k t : ℂ) * pZero' t -
              (twCoeffA0 a b k t : ℂ) * pZero t) / (twCoeffA2 a b k t : ℂ)) +
            greenF1 a b k W₀ pOne g t * pZero' t)) := by
      rw [intervalIntegral.integral_sub hi0 hi1, ← heq0, ← heq1]
      dsimp only [causalDeriv]; ring
    rw [hdiff]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le huv] at ht
    have ht0 : t ≤ 0 := ht.2.trans hv
    have hWt : (slWeightS1 a b k t : ℂ) * (pOne t * pZero' t - pOne' t * pZero t) = W₀ := by
      simpa only [weightedWronskian_def] using hW t ht0
    have hS1_eq : (slWeightS1 a b k t : ℂ) =
        (twCoeffA2 a b k t : ℂ) * (slWeightS3 a b k t : ℂ) := by
      rw [slWeightS1_def, slWeightS3_def, twCoeffA2_def]; push_cast; ring
    have hW3 : (slWeightS3 a b k t : ℂ) * (pOne t * pZero' t - pOne' t * pZero t) *
        (twCoeffA2 a b k t : ℂ) = W₀ := by
      linear_combination hWt - (pOne t * pZero' t - pOne' t * pZero t) * hS1_eq
    have ha2 : (twCoeffA2 a b k t : ℂ) ≠ 0 := twCoeffA2_ne_zero hab t
    dsimp only [causalSndDeriv, causalVal, causalDeriv, greenF1]
    field_simp [ha2, hW₀]
    linear_combination -g t * hW3
  have hftc2 : ∀ x y : ℝ, x ≤ y → y ≤ 0 →
      causalDeriv a b k W₀ pOne pOne' pZero pZero' g y -
          causalDeriv a b k W₀ pOne pOne' pZero pZero' g x =
        ∫ t in x..y, causalSndDeriv a b k lam W₀ pOne pOne' pZero pZero' g t := by
    intro x y hxy hy
    set z_s := twShockPos a b k
    have hzs := twShockPos_neg hab hul hur hk
    by_cases hyz : y ≤ z_s
    · exact hftc2_piece hxy hy (Or.inl hyz)
    · push Not at hyz
      by_cases hzx : z_s ≤ x
      · exact hftc2_piece hxy hy (Or.inr hzx)
      · push Not at hzx
        have h1 := hftc2_piece hzx.le hzs.le (Or.inl le_rfl)
        have h2 := hftc2_piece hyz.le hy (Or.inr le_rfl)
        have hi1 := intervalIntegrable_of_memLp_Iio hmp2 (hxy.trans hy) hzs.le
        have hi2 := intervalIntegrable_of_memLp_Iio hmp2 hzs.le hy
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ← h1, ← h2]; ring
  rw [isH2ZeroRep_def]
  refine ⟨hmp, hmp1, hmp2, ?_, hftc1, hftc2⟩
  simp [causalVal, greenC1]

private theorem causal_combo_eq_integral {a b k : ℝ} {W₀ : ℂ} {pOne pZero g : ℝ → ℂ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hpOne_c : ContinuousOn pOne (Iic (0 : ℝ))) (hpZero_c : ContinuousOn pZero (Iic (0 : ℝ)))
    (hg : MemLp g 2 (volume.restrict (Iio (0 : ℝ)))) {z : ℝ} (hz : z ≤ 0) (u₁ u₀ : ℂ) :
    greenC1 a b k W₀ pZero g z * u₁ - greenC1 a b k W₀ pOne g z * u₀ =
      ∫ s in z..(0 : ℝ), ((-pZero s * u₁ + pOne s * u₀) * (slWeightS3 a b k s : ℂ) / W₀) *
        g s := by
  have hi0 := (greenF1_intervalIntegrable (W₀ := W₀) hab hul hur hk hpZero_c hg hz le_rfl).mul_const
    u₁
  have hi1 := (greenF1_intervalIntegrable (W₀ := W₀) hab hul hur hk hpOne_c hg hz le_rfl).mul_const
    u₀
  dsimp only [greenC1]
  rw [intervalIntegral.integral_symm (f := greenF1 a b k W₀ pZero g) z 0,
    intervalIntegral.integral_symm (f := greenF1 a b k W₀ pOne g) z 0,
    neg_mul, neg_mul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub hi1 hi0]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [greenF1]; ring

private theorem causal_enorm_le_of_ker_bound {M γ : ℝ} {K : ℝ → ℝ → ℂ} {F g : ℝ → ℂ}
    (hF : ∀ z ≤ 0, F z = ∫ s in z..(0 : ℝ), K s z * g s)
    (hbd : ∀ s ≤ 0, ∀ z ≤ s, ‖K s z‖ ≤ M * Real.exp (γ * (z - s)))
    {z : ℝ} (hz : z ≤ 0) :
    ‖F z‖ₑ ≤ ∫⁻ s, ENNReal.ofReal (M * Real.exp (-γ * |z - s|)) * ‖g s‖ₑ
      ∂(volume.restrict (Iio (0 : ℝ))) := by
  rw [hF z hz, intervalIntegral.integral_of_le hz]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ s in Ioc z 0, ‖K s z * g s‖ₑ
      ≤ ∫⁻ s in Ioc z 0, ENNReal.ofReal (M * Real.exp (-γ * |z - s|)) * ‖g s‖ₑ := by
        refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun s hs ↦ ?_)
        rw [eNorm_mul, ← ofReal_norm]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        have hle := hbd s hs.2 z hs.1.le
        rwa [abs_of_nonpos (sub_nonpos.mpr hs.1.le), mul_neg, neg_mul, neg_neg]
    _ ≤ ∫⁻ s in Iic (0 : ℝ), ENNReal.ofReal (M * Real.exp (-γ * |z - s|)) * ‖g s‖ₑ :=
        lintegral_mono_set Ioc_subset_Iic_self
    _ = ∫⁻ s, ENNReal.ofReal (M * Real.exp (-γ * |z - s|)) * ‖g s‖ₑ
          ∂(volume.restrict (Iio (0 : ℝ))) := by
        rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]

/-- For every `λ ∈ B` (`leftRegion`), the operator `L(ū) - λ : H²((-∞, 0)) ∩ H¹₀((-∞, 0)) → L²`
is surjective onto `L²((-∞, 0))`. -/
theorem leftRegion_surjective {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) {lam : ℂ} (hlam : lam ∈ leftRegion a b k) :
    Function.Surjective ((twLinOp a b k hab hul hur hk).toFun -
      lam • (twLinOp a b k hab hul hur hk).domain.subtype) := by
  let μ : Measure ℝ := volume.restrict (Iio (0 : ℝ))
  intro g
  set T := twLinOp a b k hab hul hur hk
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  obtain ⟨hrp, hrm⟩ := charRoot_re_pos_of_mem_leftRegion ha0 hab hb1 hk hlam
  set γ : ℝ := min (charRootPlus a b k lam).re (charRootMinus a b k lam).re / 2
  have hγ_pos : 0 < γ := by positivity
  set pZero := (dirichletOdeSol a b k lam).1
  set pZero' := (dirichletOdeSol a b k lam).2
  have hpZero := dirichletOdeSol_isPiecewiseOdeSol hab hul hur hk lam
  have hpZero0 := dirichletOdeSol_zero_val hab hul hur hk lam
  have hpZero'0 := dirichletOdeSol_zero_deriv hab hul hur hk lam
  obtain ⟨pOne, pOne', hpOne, hpOne0, hpOne'0⟩ :=
    exists_isPiecewiseOdeSol_at_zero hab hul hur hk lam 1 0
  set W₀ : ℂ := weightedWronskian a b k pOne pOne' pZero pZero' 0
  have hW₀_eq : W₀ = (slWeightS1 a b k 0 : ℂ) := by
    dsimp only [W₀, pZero, pZero']
    rw [weightedWronskian_def, hpOne0, hpOne'0, hpZero0, hpZero'0]; ring
  have hW₀ : W₀ ≠ 0 := hW₀_eq ▸ Complex.ofReal_ne_zero.mpr (slWeightS1_pos hab k 0).ne'
  have hW_const : ∀ z ≤ 0, weightedWronskian a b k pOne pOne' pZero pZero' z = W₀ :=
    fun z hz ↦ weightedWronskian_const hab hul hur hk hpOne hpZero hz le_rfl
  obtain ⟨hpOne_c, hpOne'_c, _⟩ := (isPiecewiseOdeSol_def _ _ _ _ _ _).mp hpOne
  obtain ⟨hpZero_c, hpZero'_c, _⟩ := (isPiecewiseOdeSol_def _ _ _ _ _ _).mp hpZero
  obtain ⟨z₀, hz₀_zs, K, hK, hback⟩ := leftRegion_ode_backward_bound hab hul hur hk hlam
  have hz₀_neg : z₀ ≤ 0 := hz₀_zs.trans (twShockPos_neg hab hul hur hk).le
  have hS3_c : ContinuousOn (fun s ↦ (slWeightS3 a b k s : ℂ)) (Iic (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_slWeightS3_Iic hab hul hur hk)
  have hm1 : MapsTo Prod.fst (Icc z₀ 0 ×ˢ Icc z₀ 0) (Iic (0 : ℝ)) := fun _ h ↦ h.1.2
  have hm2 : MapsTo Prod.snd (Icc z₀ 0 ×ˢ Icc z₀ 0) (Iic (0 : ℝ)) := fun _ h ↦ h.2.2
  have hker_c : ∀ {u₁ u₀ : ℝ → ℂ},
      ContinuousOn u₁ (Iic (0 : ℝ)) → ContinuousOn u₀ (Iic (0 : ℝ)) →
      ContinuousOn (fun q : ℝ × ℝ ↦
        (-pZero q.1 * u₁ q.2 + pOne q.1 * u₀ q.2) * (slWeightS3 a b k q.1 : ℂ) / W₀)
        (Icc z₀ 0 ×ˢ Icc z₀ 0) := fun hu₁ hu₀ ↦
    ((((hpZero_c.comp continuousOn_fst hm1).neg.mul (hu₁.comp continuousOn_snd hm2)).add
      ((hpOne_c.comp continuousOn_fst hm1).mul (hu₀.comp continuousOn_snd hm2))).mul
      (hS3_c.comp continuousOn_fst hm1)).div_const W₀
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hker_c hpOne_c hpZero_c)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hker_c hpOne'_c hpZero'_c)
  set M₀₁ : ℝ := max (max M₀ M₁) 0
  set Dinv : ℝ := ((b - a) ^ 2 / 2)⁻¹
  set M : ℝ := max (K * Dinv) (max K 1 * (2 * M₀₁) * Real.exp (-γ * z₀))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hker_bd : ∀ s ≤ 0, ∀ z ≤ s,
      ‖causalKer a b k W₀ pOne pZero s z‖ ≤ M * Real.exp (γ * (z - s)) ∧
      ‖causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s z‖ ≤ M * Real.exp (γ * (z - s)) := by
    intro s hs z hz
    let α : ℂ := -pZero s * ((slWeightS3 a b k s : ℂ) / W₀)
    let β : ℂ := pOne s * ((slWeightS3 a b k s : ℂ) / W₀)
    have hker_ode : IsPiecewiseOdeSol a b k lam
        (causalKer a b k W₀ pOne pZero s)
        (causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s) := by
      have heqK : causalKer a b k W₀ pOne pZero s = α • pOne + β • pZero := by
        ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, causalKer, α, β]; ring
      have heqK' : causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s = α • pOne' + β • pZero' := by
        ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, causalKerDeriv, α, β]; ring
      rw [heqK, heqK']
      exact (hpOne.smul α).add (hpZero.smul β)
    have hinit : ‖causalKer a b k W₀ pOne pZero s s‖ +
        ‖causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s s‖ ≤ Dinv := by
      have hk0 : causalKer a b k W₀ pOne pZero s s = 0 := by dsimp only [causalKer]; ring
      have hk1 : causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s s =
          (twCoeffA2 a b k s : ℂ)⁻¹ := by
        have hWs : (slWeightS1 a b k s : ℂ) * (pOne s * pZero' s - pOne' s * pZero s) = W₀ := by
          simpa only [weightedWronskian_def] using hW_const s hs
        have hS1_eq : (slWeightS1 a b k s : ℂ) =
            (twCoeffA2 a b k s : ℂ) * (slWeightS3 a b k s : ℂ) := by
          rw [slWeightS1_def, slWeightS3_def, twCoeffA2_def]; push_cast; ring
        have ha2 : (twCoeffA2 a b k s : ℂ) ≠ 0 := twCoeffA2_ne_zero hab s
        dsimp only [causalKerDeriv]
        field_simp [W₀, ha2]
        linear_combination hWs - (pOne s * pZero' s - pOne' s * pZero s) * hS1_eq
      rw [hk0, hk1, norm_zero, zero_add, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        twCoeffA2_def, abs_of_pos (quadD_twProfile_pos hab k s)]
      exact inv_anti₀ (by positivity) (quadD_twProfile_ge hab k s)
    by_cases hs_le : s ≤ z₀
    · obtain ⟨h1, h2⟩ := hback hker_ode hs_le hz
      have hM1 : K * (‖causalKer a b k W₀ pOne pZero s s‖ +
          ‖causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s s‖) ≤ M :=
        (mul_le_mul_of_nonneg_left hinit hK.le).trans (le_max_left _ _)
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right hM1 (Real.exp_pos _).le),
        h2.trans (mul_le_mul_of_nonneg_right hM1 (Real.exp_pos _).le)⟩
    · push Not at hs_le
      have hs_icc : s ∈ Icc z₀ 0 := ⟨hs_le.le, hs⟩
      by_cases hz_ge : z₀ ≤ z
      · have hz_icc : z ∈ Icc z₀ 0 := ⟨hz_ge, hz.trans hs⟩
        have hb0 : ‖causalKer a b k W₀ pOne pZero s z‖ ≤ M₀₁ :=
          (hM₀ (s, z) ⟨hs_icc, hz_icc⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
        have hb1 : ‖causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s z‖ ≤ M₀₁ :=
          (hM₁ (s, z) ⟨hs_icc, hz_icc⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
        have hexp_ge : 1 ≤ Real.exp (-γ * z₀) * Real.exp (γ * (z - s)) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
        have hM01_le : M₀₁ ≤ M * Real.exp (γ * (z - s)) := by
          have h1 : M₀₁ ≤ max K 1 * (2 * M₀₁) := by
            nlinarith [le_max_right K 1, show (0 : ℝ) ≤ M₀₁ by positivity]
          have h2 : M₀₁ ≤ (max K 1 * (2 * M₀₁) * Real.exp (-γ * z₀)) * Real.exp (γ * (z - s)) := by
            calc M₀₁ ≤ M₀₁ * (Real.exp (-γ * z₀) * Real.exp (γ * (z - s))) :=
                  le_mul_of_one_le_right (by positivity) hexp_ge
              _ ≤ (max K 1 * (2 * M₀₁)) * (Real.exp (-γ * z₀) * Real.exp (γ * (z - s))) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (max K 1 * (2 * M₀₁) * Real.exp (-γ * z₀)) * Real.exp (γ * (z - s)) := by ring
          exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
        exact ⟨hb0.trans hM01_le, hb1.trans hM01_le⟩
      · push Not at hz_ge
        obtain ⟨h1, h2⟩ := hback hker_ode le_rfl hz_ge.le
        have hz₀_icc : z₀ ∈ Icc z₀ 0 := ⟨le_rfl, hz₀_neg⟩
        have hb0 : ‖causalKer a b k W₀ pOne pZero s z₀‖ ≤ M₀₁ :=
          (hM₀ (s, z₀) ⟨hs_icc, hz₀_icc⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
        have hb1 : ‖causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s z₀‖ ≤ M₀₁ :=
          (hM₁ (s, z₀) ⟨hs_icc, hz₀_icc⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
        have hexp_le : Real.exp (γ * (z - z₀)) ≤ Real.exp (-γ * z₀) * Real.exp (γ * (z - s)) := by
          rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
        have hK_le : K * (‖causalKer a b k W₀ pOne pZero s z₀‖ +
            ‖causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s z₀‖) * Real.exp (-γ * z₀) ≤ M := by
          have h1' : K * (‖causalKer a b k W₀ pOne pZero s z₀‖ +
              ‖causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s z₀‖) ≤ max K 1 * (2 * M₀₁) :=
            mul_le_mul (le_max_left K 1) (by linarith) (by positivity) (by positivity)
          exact (mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le).trans (le_max_right _ _)
        have hfac : K * (‖causalKer a b k W₀ pOne pZero s z₀‖ +
            ‖causalKerDeriv a b k W₀ pOne pOne' pZero pZero' s z₀‖) *
            Real.exp (γ * (z - z₀)) ≤ M * Real.exp (γ * (z - s)) := by
          calc K * _ * Real.exp (γ * (z - z₀))
              ≤ K * _ * (Real.exp (-γ * z₀) * Real.exp (γ * (z - s))) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = (K * _ * Real.exp (-γ * z₀)) * Real.exp (γ * (z - s)) := by ring
            _ ≤ M * Real.exp (γ * (z - s)) :=
                mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le
        exact ⟨h1.trans hfac, h2.trans hfac⟩
  have hg_lp : MemLp (g : ℝ → ℂ) 2 μ := Lp.memLp g
  have hc0_c := continuousOn_greenC1 (W₀ := W₀) hab hul hur hk hpZero_c hg_lp
  have hc1_c := continuousOn_greenC1 (W₀ := W₀) hab hul hur hk hpOne_c hg_lp
  have hval_c : ContinuousOn (causalVal a b k W₀ pOne pZero g) (Iic (0 : ℝ)) :=
    (hc0_c.mul hpOne_c).sub (hc1_c.mul hpZero_c)
  have hder_c : ContinuousOn (causalDeriv a b k W₀ pOne pOne' pZero pZero' g) (Iic (0 : ℝ)) :=
    (hc0_c.mul hpOne'_c).sub (hc1_c.mul hpZero'_c)
  obtain ⟨hmp, _⟩ := schur_eLpNorm_bound hM_nn hγ_pos
    ((hval_c.mono Iio_subset_Iic_self).aestronglyMeasurable measurableSet_Iio) hg_lp
    fun z hz ↦ causal_enorm_le_of_ker_bound
      (fun w hw ↦ causal_combo_eq_integral hab hul hur hk hpOne_c hpZero_c hg_lp hw _ _)
      (fun s hs w hw ↦ (hker_bd s hs w hw).1) hz
  obtain ⟨hmp1, _⟩ := schur_eLpNorm_bound hM_nn hγ_pos
    ((hder_c.mono Iio_subset_Iic_self).aestronglyMeasurable measurableSet_Iio) hg_lp
    fun z hz ↦ causal_enorm_le_of_ker_bound
      (fun w hw ↦ causal_combo_eq_integral hab hul hur hk hpOne_c hpZero_c hg_lp hw _ _)
      (fun s hs w hw ↦ (hker_bd s hs w hw).2) hz
  have hmp2 : MemLp (causalSndDeriv a b k lam W₀ pOne pOne' pZero pZero' g) 2 μ :=
    memLp_ode_sndDeriv (lam := lam) hab hul hur hk hmp hmp1 hg_lp
  have hrep := causal_isH2ZeroRep hab hul hur hk hpOne hpZero hW₀ hW_const hg_lp hmp hmp1 hmp2
  set f : Lp ℂ 2 μ := hmp.toLp (causalVal a b k W₀ pOne pZero g)
  have hf_mem : f ∈ T.domain :=
    (mem_twLinOp_domain_iff hab hul hur hk f).mpr
      ⟨causalVal a b k W₀ pOne pZero g,
       causalDeriv a b k W₀ pOne pOne' pZero pZero' g,
       causalSndDeriv a b k lam W₀ pOne pOne' pZero pZero' g,
       hmp.coeFn_toLp, hrep⟩
  have hneg_mem : -f ∈ T.domain := T.domain.neg_mem hf_mem
  refine ⟨⟨-f, hneg_mem⟩, ?_⟩
  have hright : lam • f - T ⟨f, hf_mem⟩ = g := by
    apply Lp.ext
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [Lp.coeFn_smul lam f, hmp.coeFn_toLp,
      coeFn_twLinOp_apply hab hul hur hk hf_mem hmp.coeFn_toLp hrep] with z hsmul hfc hT
    change (lam • f : Lp ℂ 2 μ) z - (twLinOp a b k hab hul hur hk ⟨f, hf_mem⟩ : Lp ℂ 2 μ) z =
      (g : ℝ → ℂ) z
    have hfc' : (f : ℝ → ℂ) z = causalVal a b k W₀ pOne pZero g z := hfc
    simp only [hsmul, Pi.smul_apply, smul_eq_mul, hfc', hT, twLinExpr_def, causalSndDeriv]
    field_simp [twCoeffA2_ne_zero hab z]; ring
  have hmap : T (-⟨f, hf_mem⟩) = -T ⟨f, hf_mem⟩ := map_neg T.toFun ⟨f, hf_mem⟩
  calc (T.toFun - lam • T.domain.subtype) ⟨-f, hneg_mem⟩
      = T ⟨-f, hneg_mem⟩ - lam • (-f) := rfl
    _ = -T ⟨f, hf_mem⟩ + lam • f := by
        rw [show (⟨-f, hneg_mem⟩ : T.domain) = -⟨f, hf_mem⟩ from rfl, hmap, smul_neg,
          sub_neg_eq_add]
    _ = lam • f - T ⟨f, hf_mem⟩ := by abel
    _ = g := hright

/-- For every `λ ∈ B` (`leftRegion`), the operator `L(ū) - λ` on `H²((-∞, 0)) ∩ H¹₀((-∞, 0))`
has a 1-dimensional kernel and full range `L²((-∞, 0))` (so its Fredholm index is `1 - 0 = 1`,
not `2` as stated in Remark 3). -/
theorem leftRegion_fredholm_dims {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) {lam : ℂ} (hlam : lam ∈ leftRegion a b k) :
    Module.finrank ℂ
        (LinearMap.ker ((twLinOp a b k hab hul hur hk).toFun -
          lam • (twLinOp a b k hab hul hur hk).domain.subtype)) = 1 ∧
      LinearMap.range ((twLinOp a b k hab hul hur hk).toFun -
        lam • (twLinOp a b k hab hul hur hk).domain.subtype) = ⊤ :=
  ⟨leftRegion_eigenspace_finrank_eq_one hab hul hur hk hlam,
    LinearMap.range_eq_top.mpr (leftRegion_surjective hab hul hur hk hlam)⟩

end Papers.arxiv_2309_00204
