module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11388.Defs
public import Papers.arxiv_2301_11388.KreinResolvent
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Half-Line Jost and Regular Solutions for `L^1` Potentials

Constructs the half-line Jost solution `\theta(x, \zeta)` and regular solution `\phi(x, \zeta)` of
`-y'' + V(x) y = \zeta^2 y` on `[0, \infty)` for `IsL1Potential V` and `\mathrm{Im}\,\zeta > 0`
via Volterra/Neumann series, analyticity, truncation limits, square-integral & Wronskian identities.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Topology

namespace Papers.arxiv_2301_11388

variable {V : ℝ → ℝ} {ζ : ℂ}

/-! ### Elementary Kernel Estimates and Carathéodory/Simplex Integral Helpers -/

private lemma norm_zeta_pos (hζ : 0 < ζ.im) : 0 < ‖ζ‖ :=
  lt_of_lt_of_le hζ ((le_abs_self _).trans (Complex.abs_im_le_norm ζ))
private lemma zeta_ne_zero (hζ : 0 < ζ.im) : ζ ≠ 0 := norm_pos_iff.mp (norm_zeta_pos hζ)
private lemma integrableOn_abs_of_isL1 (hV : IsL1Potential V) :
    IntegrableOn (fun t : ℝ ↦ |V t|) (Ioi (0 : ℝ)) volume := by
  change Integrable _ _; simpa only [Real.norm_eq_abs] using (isL1Potential_iff.mp hV).norm
private lemma norm_exp_I_mul_ofReal (ζ : ℂ) (x : ℝ) :
    ‖exp (I * ζ * (x : ℂ))‖ = Real.exp (-ζ.im * x) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
private lemma norm_exp_two_I_mul_le_one (hζ : 0 < ζ.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (2 * I * ζ * (s : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, show (2 * I * ζ * (s : ℂ)).re = -2 * ζ.im * s by
    simp [Complex.mul_re, Complex.mul_im]]; exact Real.exp_le_one_iff.mpr (by nlinarith)
private lemma norm_exp_two_I_mul_sub_le_one (hζ : 0 < ζ.im) {x t : ℝ} (hxt : x ≤ t) :
    ‖exp (2 * I * ζ * ((t : ℂ) - x))‖ ≤ 1 := by
  rw [show ((t : ℂ) - (x : ℂ)) = ((t - x : ℝ) : ℂ) by push_cast; ring]
  exact norm_exp_two_I_mul_le_one hζ (sub_nonneg.mpr hxt)
private lemma norm_jostKernel_le (hζ : 0 < ζ.im) {x t : ℝ} (hxt : x ≤ t) :
    ‖(exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)‖ ≤ 1 / ‖ζ‖ := by
  have hζpos := norm_zeta_pos hζ
  have hnum : ‖exp (2 * I * ζ * ((t : ℂ) - x)) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [norm_exp_two_I_mul_sub_le_one hζ hxt, norm_one (α := ℂ)])
  rw [norm_div, show ‖(2 : ℂ) * I * ζ‖ = 2 * ‖ζ‖ by simp,
    div_le_div_iff₀ (by positivity) hζpos]; nlinarith
private lemma norm_freeRegular_le (hζ : 0 < ζ.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖freeRegular ζ s‖ ≤ Real.exp (ζ.im * s) / ‖ζ‖ := by
  rw [freeRegular_def, Complex.sin, norm_div, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
  refine div_le_div_of_nonneg_right ?_ (norm_zeta_pos hζ).le
  have h1 : ‖exp (-(ζ * (s : ℂ)) * I)‖ = Real.exp (ζ.im * s) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  have h2 : ‖exp (ζ * (s : ℂ) * I)‖ = Real.exp (-ζ.im * s) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  rw [norm_mul, Complex.norm_I, mul_one]
  linarith [norm_sub_le (exp (-(ζ * (s : ℂ)) * I)) (exp (ζ * (s : ℂ) * I)),
    Real.exp_le_exp.mpr (show -ζ.im * s ≤ ζ.im * s by nlinarith)]
private lemma hasSum_pow_div_factorial (r : ℝ) :
    HasSum (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r
private lemma integral_Ioi_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : IntegrableOn g (Ioi (0 : ℝ)) volume) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫ t in Ioi x, g t) = (∫ t in x..y, g t) + ∫ t in Ioi y, g t := by
  rw [← Ioc_union_Ioi_eq_Ioi hxy, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hg.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx)))
    (hg.mono_set (Ioi_subset_Ioi (le_trans hx hxy))), intervalIntegral.integral_of_le hxy]
private lemma continuousOn_setIntegral_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : IntegrableOn g (Ioi (0 : ℝ)) volume) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in Ioi x, g t) (Ici (0 : ℝ)) := by
  have hg' := (integrable_indicator_iff measurableSet_Ioi).mpr hg
  exact ((continuousOn_const (c := ∫ t in Ioi (0 : ℝ), g t)).sub
    ((intervalIntegral.continuous_primitive (fun _ _ ↦ hg'.intervalIntegrable) 0).continuousOn.congr
      fun _ hx ↦ by
        dsimp only; rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦ by simp [ht.1])).congr fun _ hx ↦
    eq_sub_of_add_eq' (integral_Ioi_split hg le_rfl hx).symm
private lemma hasDerivWithinAt_of_eq_add_integral {F f : ℝ → ℂ} (hf : ContinuousOn f (Ici (0 : ℝ)))
    (hF : ∀ y : ℝ, 0 ≤ y → F y - F 0 = ∫ t in (0 : ℝ)..y, f t) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt F (f x) (Ici (0 : ℝ)) x := by
  set f' : ℝ → ℂ := fun t ↦ f (max t 0)
  have hf' : Continuous f' :=
    hf.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have heq : EqOn F (fun y : ℝ ↦ F 0 + ∫ t in (0 : ℝ)..y, f' t) (Ici (0 : ℝ)) := fun y hy ↦ by
    dsimp only; rw [intervalIntegral.integral_congr (f := f') (g := f) fun t ht ↦ by
      rw [uIcc_of_le hy] at ht; simp [f', max_eq_left ht.1], ← hF y hy]; ring
  exact (show HasDerivAt (fun y : ℝ ↦ F 0 + ∫ t in (0 : ℝ)..y, f' t) (f x) x by
    simpa [f', max_eq_left hx] using (intervalIntegral.integral_hasDerivAt_right
      (hf'.intervalIntegrable 0 x) (hf'.stronglyMeasurableAtFilter volume (𝓝 x))
      hf'.continuousAt).const_add (F 0)).hasDerivWithinAt.congr heq (heq hx)
private lemma integrableOn_mul_of_bdd {𝕜 : Type*} [RCLike 𝕜] {s : Set ℝ} (hs : MeasurableSet s)
    {f₁ f₂ : ℝ → 𝕜} {M : ℝ} (hf₂ : IntegrableOn f₂ s volume)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict s)) (hM : ∀ t ∈ s, ‖f₁ t‖ ≤ M) :
    IntegrableOn (fun t ↦ f₁ t * f₂ t) s volume :=
  (hf₂.norm.const_mul M).mono' (hf₁.mul hf₂.aestronglyMeasurable) (by
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
private lemma intervalIntegrable_cont_mul_integrableOn {𝕜 : Type*} [RCLike 𝕜] {x y : ℝ}
    (hxy : x ≤ y) {f₁ f₂ : ℝ → 𝕜} (hf₁ : ContinuousOn f₁ (Icc x y))
    (hf₂ : IntegrableOn f₂ (Ioc x y) volume) :
    IntervalIntegrable (fun t : ℝ ↦ f₁ t * f₂ t) volume x y := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₁
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  exact integrableOn_mul_of_bdd measurableSet_Ioc hf₂
    ((hf₁.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    fun t ht ↦ hC t (Ioc_subset_Icc_self ht)
private lemma continuousOn_of_eq_integral {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} {w w' : ℝ → 𝕜}
    (hw' : IntegrableOn w' (Ioc a b) volume) (hw : ∀ y ∈ Icc a b, w y - w a = ∫ t in a..y, w' t) :
    ContinuousOn w (Icc a b) :=
  ((continuousOn_const (c := w a)).add (intervalIntegral.continuousOn_primitive (μ := volume)
    (f := w') (a := a) (b := b) (by rwa [integrableOn_Icc_iff_integrableOn_Ioc]))).congr
    fun y hy ↦ by have h := hw y hy; rw [intervalIntegral.integral_of_le hy.1] at h
                  dsimp only [Pi.add_apply]; linear_combination h
private lemma caratheodory_ibp {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} (hab : a ≤ b) {u u' v' g : ℝ → 𝕜}
    (hu'_int : IntegrableOn u' (Ioc a b) volume) (hg_int : IntegrableOn g (Ioc a b) volume)
    (hu_eq : ∀ y ∈ Icc a b, u y - u a = ∫ t in a..y, u' t)
    (hv'_eq : ∀ y ∈ Icc a b, v' y - v' a = ∫ s in a..y, g s) :
    u b * v' b - u a * v' a = ∫ t in a..b, (u' t * v' t + u t * g t) := by
  have hu'_v'_int : IntegrableOn (fun t : ℝ ↦ u' t * v' t) (Ioc a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_cont_mul_integrableOn hab (continuousOn_of_eq_integral hg_int hv'_eq)
        hu'_int)).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc
  have hu_g_int : IntegrableOn (fun t : ℝ ↦ u t * g t) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (intervalIntegrable_cont_mul_integrableOn
      hab (continuousOn_of_eq_integral hu'_int hu_eq) hg_int)
  have hswap := MeasureTheory.integral_integral_swap (f := fun t s : ℝ ↦
      if s ≤ t then u' t * g s else 0) (μ := volume.restrict (Ioc a b))
      (ν := volume.restrict (Ioc a b)) <| (hu'_int.norm.mul_prod hg_int.norm).mono'
    (((hu'_int.aestronglyMeasurable.comp_fst.mul hg_int.aestronglyMeasurable.comp_snd).indicator
      (measurableSet_le measurable_snd measurable_fst)).congr (ae_of_all _ fun p ↦ by
        by_cases h : p.2 ≤ p.1 <;> simp [Function.uncurry, Set.indicator, h]))
    (ae_of_all _ fun p ↦ by by_cases h : p.2 ≤ p.1 <;> simp [Function.uncurry, h, mul_nonneg])
  have hub : ∫ t in Ioc a b, u' t = u b - u a := by
    rw [← intervalIntegral.integral_of_le hab, ← hu_eq b ⟨hab, le_rfl⟩]
  have hvb : ∫ s in Ioc a b, g s = v' b - v' a := by
    rw [← intervalIntegral.integral_of_le hab, ← hv'_eq b ⟨hab, le_rfl⟩]
  rw [show (∫ t in Ioc a b, ∫ s in Ioc a b, if s ≤ t then u' t * g s else 0) =
      (∫ t in Ioc a b, u' t * v' t) - (u b - u a) * v' a by
    rw [show (∫ t in Ioc a b, ∫ s in Ioc a b, if s ≤ t then u' t * g s else 0) =
        ∫ t in Ioc a b, (u' t * v' t - u' t * v' a) from
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [show (∫ s in Ioc a b, if s ≤ t then u' t * g s else 0) = u' t * ∫ s in Ioc a t, g s by
          rw [← integral_const_mul, show Ioc a t = Ioc a b ∩ Iic t by
            ext s; exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩,
            ← setIntegral_indicator measurableSet_Iic]
          exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
            by_cases h : s ≤ t <;> simp [h],
          ← intervalIntegral.integral_of_le ht.1.le, ← hv'_eq t (Ioc_subset_Icc_self ht)]; ring,
      integral_sub hu'_v'_int (hu'_int.mul_const (v' a)), integral_mul_const, hub],
    show (∫ s in Ioc a b, ∫ t in Ioc a b, if s ≤ t then u' t * g s else 0) =
      u b * (v' b - v' a) - ∫ s in Ioc a b, u s * g s by
    rw [show (∫ s in Ioc a b, ∫ t in Ioc a b, if s ≤ t then u' t * g s else 0) =
        ∫ s in Ioc a b, (u b * g s - u s * g s) from
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hsum : (∫ t in Ioc a b, u' t) = (∫ t in Ioc a s, u' t) + ∫ t in Ioc s b, u' t := by
          rw [← Ioc_union_Ioc_eq_Ioc hs.1.le hs.2, setIntegral_union
            (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc a s) (h2 : _ ∈ Ioc s b) ↦ not_lt_of_ge h1.2 h2.1)
            measurableSet_Ioc (hu'_int.mono_set (Ioc_subset_Ioc_right hs.2))
            (hu'_int.mono_set (Ioc_subset_Ioc_left hs.1.le))]
        rw [hub, ← intervalIntegral.integral_of_le hs.1.le,
          ← hu_eq s (Ioc_subset_Icc_self hs)] at hsum
        rw [show (∫ t in Ioc a b, if s ≤ t then u' t * g s else 0) = (∫ t in Ioc s b, u' t) * g s by
          rw [← integral_mul_const, show Ioc s b = Ioc a b ∩ Ioi s by
            ext t; exact ⟨fun h ↦ ⟨⟨lt_trans hs.1 h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩,
            ← setIntegral_indicator measurableSet_Ioi]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          filter_upwards [show ∀ᵐ t ∂volume, t ≠ s by simp [ae_iff]] with t htne _
          by_cases hst : s < t
          · simp [hst, hst.le]
          · simp [hst, show ¬ s ≤ t from fun hle ↦ hst (lt_of_le_of_ne hle htne.symm)],
          show ∫ t in Ioc s b, u' t = u b - u s by linear_combination -hsum]; ring,
      integral_sub (hg_int.const_mul (u b)) hu_g_int, integral_const_mul, hvb]] at hswap
  rw [intervalIntegral.integral_of_le hab, integral_add hu'_v'_int hu_g_int]
  linear_combination -hswap
private lemma caratheodory_pow_eq {a b : ℝ} {F f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioc a b) volume)
    (hF_eq : ∀ y ∈ Icc a b, F y - F a = ∫ t in a..y, f t) : ∀ n : ℕ, ∀ y ∈ Icc a b,
      F y ^ (n + 1) - F a ^ (n + 1) = ((n + 1 : ℕ) : ℝ) * ∫ t in a..y, f t * F t ^ n := by
  have hF_cont := continuousOn_of_eq_integral hf_int hF_eq; intro n; induction n with
  | zero => intro y hy; simp [hF_eq y hy]
  | succ n ih =>
    intro y hy
    have hibp := caratheodory_ibp (𝕜 := ℝ) hy.1 (u := F) (u' := f) (v' := fun t ↦ F t ^ (n + 1))
      (g := fun t ↦ ((n + 1 : ℕ) : ℝ) * (f t * F t ^ n))
      (hf_int.mono_set (Ioc_subset_Ioc_right hy.2))
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1).mp
        (intervalIntegrable_cont_mul_integrableOn hy.1
          (((hF_cont.mono (Icc_subset_Icc_right hy.2)).pow n).const_mul ((n + 1 : ℕ) : ℝ))
          (hf_int.mono_set (Ioc_subset_Ioc_right hy.2)))).congr_fun
        (fun _ _ ↦ by simp only [Pi.pow_apply]; ring) measurableSet_Ioc)
      (fun z hz ↦ hF_eq z ⟨hz.1, hz.2.trans hy.2⟩)
      (fun z hz ↦ by rw [ih z ⟨hz.1, hz.2.trans hy.2⟩, ← intervalIntegral.integral_const_mul])
    rw [show (∫ t in a..y, (f t * F t ^ (n + 1) + F t * (((n + 1 : ℕ) : ℝ) * (f t * F t ^ n)))) =
        ((n + 2 : ℕ) : ℝ) * ∫ t in a..y, f t * F t ^ (n + 1) by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ ↦ by
        push_cast; ring] at hibp
    rw [pow_succ' (F y) (n + 1), pow_succ' (F a) (n + 1)]; exact hibp
private lemma simplex_integral_Ioc {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : ∫ t in Ioc (0 : ℝ) x, f t * (∫ s in Ioc (0 : ℝ) t, f s) ^ n =
      (∫ t in Ioc (0 : ℝ) x, f t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hpow := caratheodory_pow_eq (F := fun u ↦ ∫ s in Ioc (0 : ℝ) u, f s)
    (hf_int.mono_set Ioc_subset_Ioi_self)
    (fun _ hy ↦ by simp [intervalIntegral.integral_of_le hy.1]) n x ⟨hx, le_rfl⟩
  simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure,
    zero_pow (Nat.succ_ne_zero n), sub_zero, intervalIntegral.integral_of_le hx] at hpow
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]; linarith
private lemma ibp_exp_tail {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) (c : ℂ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    exp (c * (y : ℂ)) * (∫ t in Ioi y, f t) - exp (c * (x : ℂ)) * (∫ t in Ioi x, f t) =
      ∫ t in x..y, (c * exp (c * (t : ℂ)) * (∫ s in Ioi t, f s) - exp (c * (t : ℂ)) * f t) := by
  simpa only [mul_neg, sub_eq_add_neg] using caratheodory_ibp hxy
    (u := fun t : ℝ ↦ exp (c * (t : ℂ))) (u' := fun t : ℝ ↦ c * exp (c * (t : ℂ)))
    (v' := fun t : ℝ ↦ ∫ s in Ioi t, f s) (g := fun s : ℝ ↦ -f s)
    ((by fun_prop : Continuous fun t : ℝ ↦ c * exp (c * (t : ℂ))).integrableOn_Ioc)
    ((hf.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx))).neg)
    (fun _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
      ((Complex.hasDerivAt_exp _).comp s ((Complex.ofRealCLM.hasDerivAt).const_mul c)).congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; ring))
      ((by fun_prop : Continuous fun s : ℝ ↦ c * exp (c * (s : ℂ))).intervalIntegrable _ _)).symm)
    (fun _ ht ↦ by rw [intervalIntegral.integral_neg]
                   linear_combination -(integral_Ioi_split hf hx ht.1))
private lemma intervalIntegrable_ibp_exp_tail {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume)
    (c : ℂ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : IntervalIntegrable (fun t : ℝ ↦
      c * exp (c * (t : ℂ)) * (∫ s in Ioi t, f s) - exp (c * (t : ℂ)) * f t) volume x y :=
  (((by fun_prop : ContinuousOn (fun t : ℝ ↦ c * exp (c * (t : ℂ))) (Icc x y)).mul
    ((continuousOn_setIntegral_Ioi hf).mono fun _ h ↦ le_trans hx h.1)).intervalIntegrable_of_Icc
      hxy).sub (intervalIntegrable_cont_mul_integrableOn hxy (by fun_prop)
        (hf.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx))))
private lemma Icc_zero_subset_Ici {R : ℝ} : Icc (0 : ℝ) R ⊆ Ici 0 := fun _ h ↦ h.1

/-! ### Tail `L^1` Norm and Volterra/Neumann Jost Series -/

/-- The tail `L^1` norm `\int_x^\infty |V(t)| \, dt` of a real potential `V`. -/
noncomputable def tailL1 (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi x, |V t|
theorem tailL1_def (V : ℝ → ℝ) (x : ℝ) : tailL1 V x = ∫ t in Ioi x, |V t| := by rw [tailL1]
theorem tailL1_nonneg (V : ℝ → ℝ) (x : ℝ) : 0 ≤ tailL1 V x := by
  rw [tailL1_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
theorem tailL1_antitone (hV : IsL1Potential V) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    tailL1 V y ≤ tailL1 V x := by
  rw [tailL1_def, tailL1_def]; exact setIntegral_mono_set
    ((integrableOn_abs_of_isL1 hV).mono_set (Ioi_subset_Ioi hx)) (ae_of_all _ fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall fun _ h ↦ Ioi_subset_Ioi hxy h)
theorem tendsto_tailL1_atTop (hV : IsL1Potential V) : Tendsto (tailL1 V) atTop (𝓝 0) := by
  have hint := integrableOn_abs_of_isL1 hV
  have hsub := (tendsto_const_nhds (x := ∫ t in Ioi (0 : ℝ), |V t|)).sub
    (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
  rw [sub_self] at hsub
  exact hsub.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hx ↦ by
    dsimp only [id_eq]; rw [tailL1_def]; linarith [integral_Ioi_split hint le_rfl hx])
private lemma tailL1_div_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {δ : ℝ} (hδ : 0 < δ)
    (hδn : δ ≤ ‖ζ‖) {x : ℝ} (hx : 0 ≤ x) : tailL1 V x / ‖ζ‖ ≤ tailL1 V 0 / δ :=
  (div_le_div_of_nonneg_right (tailL1_antitone hV le_rfl hx) (norm_zeta_pos hζ).le).trans
    (div_le_div_of_nonneg_left (tailL1_nonneg V 0) hδ hδn)
private lemma tailL1_term_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {δ : ℝ} (hδ : 0 < δ)
    (hδn : δ ≤ ‖ζ‖) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (tailL1 V x / ‖ζ‖) ^ n / (n.factorial : ℝ) ≤ (tailL1 V 0 / δ) ^ n / (n.factorial : ℝ) :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity [tailL1_nonneg V x])
    (tailL1_div_le hV hζ hδ hδn hx) n) (Nat.cast_nonneg _)
private lemma integrableOn_abs_mul_tailL1_pow (hV : IsL1Potential V) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ |V t| * tailL1 V t ^ k) (Ioi x) volume := by
  have hV_abs := integrableOn_abs_of_isL1 hV
  refine ((hV_abs.mono_set (Ioi_subset_Ioi hx)).mul_const (tailL1 V 0 ^ k)).mono'
    ((hV_abs.mono_set (Ioi_subset_Ioi hx)).aestronglyMeasurable.mul
      ((((continuousOn_setIntegral_Ioi hV_abs).mono (Ioi_subset_Ici hx)).pow k).congr
        (fun t _ ↦ by simp [tailL1_def]) |>.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (tailL1_nonneg V t) k))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tailL1_nonneg V t)
    (tailL1_antitone hV le_rfl (le_trans hx ht.le)) k) (abs_nonneg _)
private lemma simplex_tailL1_div (hV : IsL1Potential V) (hζ : 0 < ζ.im) (k : ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    ∫ t in Ioi x, (1 / ‖ζ‖) * |V t| * ((tailL1 V t / ‖ζ‖) ^ k / (k.factorial : ℝ)) =
      (tailL1 V x / ‖ζ‖) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hζpos := norm_zeta_pos hζ
  have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hsimp : ∫ t in Ioi x, |V t| * tailL1 V t ^ k =
      tailL1 V x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi x
      (integrableOn_abs_mul_tailL1_pow hV k hx) tendsto_id)
      ((by simpa [zero_pow (Nat.succ_ne_zero k)] using ((tendsto_const_nhds.sub
        ((tendsto_tailL1_atTop hV).pow (k + 1))).div_const ((k + 1 : ℕ) : ℝ)) :
        Tendsto (fun R ↦ (tailL1 V x ^ (k + 1) - tailL1 V R ^ (k + 1)) / ((k + 1 : ℕ) : ℝ))
          atTop (𝓝 (tailL1 V x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))).congr' ?_)
    filter_upwards [eventually_ge_atTop x] with R hR
    have hpow := caratheodory_pow_eq (F := tailL1 V) (f := fun t ↦ -|V t|)
      (((integrableOn_abs_of_isL1 hV).mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx))).neg)
      (fun _ hy ↦ by
        rw [intervalIntegral.integral_neg, tailL1_def, tailL1_def]
        linear_combination -(integral_Ioi_split (integrableOn_abs_of_isL1 hV) hx hy.1))
      k R ⟨hR, le_rfl⟩
    simp only [neg_mul, intervalIntegral.integral_neg] at hpow; dsimp only [id_eq]
    exact (eq_div_of_mul_eq h2 (by linarith)).symm
  rw [show (fun t : ℝ ↦ (1 / ‖ζ‖) * |V t| * ((tailL1 V t / ‖ζ‖) ^ k / (k.factorial : ℝ))) =
    fun t : ℝ ↦ ((1 / ‖ζ‖) ^ (k + 1) / (k.factorial : ℝ)) * (|V t| * tailL1 V t ^ k) from
    funext fun t ↦ by rw [div_pow, div_pow, one_pow, pow_succ]; field_simp [hζpos.ne'],
    integral_const_mul, hsimp, Nat.factorial_succ, Nat.cast_mul, div_pow, div_pow, one_pow]
  field_simp [hζpos.ne', h1, h2]
/-- The `n`-th Volterra/Neumann iterate `m_n(x, \zeta)` of the reduced half-line Jost solution. -/
noncomputable def jostReducedTerm (V : ℝ → ℝ) (ζ : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ ↦ 1
  | n + 1 => fun x ↦ ∫ t in Ioi x,
      ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)) * (V t : ℂ) * jostReducedTerm V ζ n t
@[simp] theorem jostReducedTerm_zero (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    jostReducedTerm V ζ 0 x = 1 := by rw [jostReducedTerm]
theorem jostReducedTerm_succ (V : ℝ → ℝ) (ζ : ℂ) (n : ℕ) (x : ℝ) :
    jostReducedTerm V ζ (n + 1) x = ∫ t in Ioi x,
      ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)) *
        (V t : ℂ) * jostReducedTerm V ζ n t := by rw [jostReducedTerm]
private lemma jostReducedTerm_eq_zero_of_support_le {R : ℝ} (hV : ∀ t, R < t → V t = 0)
    (ζ : ℂ) (n : ℕ) {x : ℝ} (hRx : R ≤ x) : jostReducedTerm V ζ (n + 1) x = 0 := by
  rw [jostReducedTerm_succ]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hV t (lt_of_le_of_lt hRx ht)]
private lemma integrableOn_jost_weight (hV : IsL1Potential V) (hζ : 0 < ζ.im) {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Ici (0 : ℝ))) {C : ℝ} (hg_le : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C) :
    IntegrableOn (fun t : ℝ ↦ (V t : ℂ) * g t) (Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun t : ℝ ↦ exp (2 * I * ζ * (t : ℂ)) * ((V t : ℂ) * g t))
        (Ioi (0 : ℝ)) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ (V t : ℂ) * g t) (Ioi (0 : ℝ)) volume :=
    ((integrableOn_abs_of_isL1 hV).mul_const C).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (isL1Potential_iff.mp hV).aestronglyMeasurable).mul
        ((hg_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hg_le t ht.le) (abs_nonneg _))
  exact ⟨h1, integrableOn_mul_of_bdd measurableSet_Ioi h1
    (by fun_prop : Continuous fun t : ℝ ↦ exp (2 * I * ζ * (t : ℂ))).aestronglyMeasurable
    fun _ ht ↦ norm_exp_two_I_mul_le_one hζ ht.le⟩
private lemma integral_jostKernel_split {g : ℝ → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hg1 : IntegrableOn g (Ioi (0 : ℝ)) volume)
    (hg2 : IntegrableOn (fun t : ℝ ↦ exp (2 * I * ζ * (t : ℂ)) * g t) (Ioi (0 : ℝ)) volume) :
    (∫ t in Ioi x, ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)) * g t) =
      (exp (-2 * I * ζ * (x : ℂ)) / (2 * I * ζ)) *
          (∫ t in Ioi x, exp (2 * I * ζ * (t : ℂ)) * g t) -
        (1 / (2 * I * ζ)) * (∫ t in Ioi x, g t) := by
  simp_rw [show ∀ t : ℝ, ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)) * g t =
      (exp (-2 * I * ζ * (x : ℂ)) / (2 * I * ζ)) * (exp (2 * I * ζ * (t : ℂ)) * g t) -
        (1 / (2 * I * ζ)) * g t from fun t ↦ by
    rw [show exp (2 * I * ζ * ((t : ℂ) - x)) = exp (-2 * I * ζ * (x : ℂ)) *
      exp (2 * I * ζ * (t : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]; ring]
  rw [integral_sub ((hg2.mono_set (Ioi_subset_Ioi hx)).const_mul _)
      ((hg1.mono_set (Ioi_subset_Ioi hx)).const_mul _), integral_const_mul, integral_const_mul]
private lemma continuousOn_jostReducedTerm_and_bound (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    ∀ n : ℕ, ContinuousOn (jostReducedTerm V ζ n) (Ici (0 : ℝ)) ∧
      ∀ x : ℝ, 0 ≤ x →
        ‖jostReducedTerm V ζ n x‖ ≤ (tailL1 V x / ‖ζ‖) ^ n / (n.factorial : ℝ) := by
  intro n; induction n with
  | zero => exact ⟨continuousOn_const, fun _ _ ↦ by simp⟩
  | succ n ih =>
    rcases ih with ⟨hcont_n, hbd_n⟩; have hζpos := norm_zeta_pos hζ
    have ⟨hg1, hg2⟩ := integrableOn_jost_weight hV hζ hcont_n fun t ht ↦
      (hbd_n t ht).trans (tailL1_term_le hV hζ hζpos le_rfl n ht)
    refine ⟨(((by fun_prop : ContinuousOn (fun x : ℝ ↦ exp (-2 * I * ζ * (x : ℂ)) / (2 * I * ζ))
          (Ici (0 : ℝ))).mul (continuousOn_setIntegral_Ioi hg2)).sub
          ((continuousOn_const (c := (1 : ℂ) / (2 * I * ζ))).mul
            (continuousOn_setIntegral_Ioi hg1))).congr fun x hx ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply, jostReducedTerm_succ]
      rw [show (fun t : ℝ ↦ ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)) *
          (V t : ℂ) * jostReducedTerm V ζ n t) =
          fun t : ℝ ↦ ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)) *
            ((V t : ℂ) * jostReducedTerm V ζ n t) from funext fun _ ↦ by ring,
        integral_jostKernel_split hx hg1 hg2], fun x hx ↦ ?_⟩
    rw [jostReducedTerm_succ, ← simplex_tailL1_div hV hζ n hx]
    have hdom : IntegrableOn (fun t : ℝ ↦
        (1 / ‖ζ‖) * |V t| * ((tailL1 V t / ‖ζ‖) ^ n / (n.factorial : ℝ))) (Ioi x) volume := by
      rw [show (fun t : ℝ ↦ (1 / ‖ζ‖) * |V t| * ((tailL1 V t / ‖ζ‖) ^ n / (n.factorial : ℝ))) =
        fun t : ℝ ↦ ((1 / ‖ζ‖) ^ (n + 1) / (n.factorial : ℝ)) * (|V t| * tailL1 V t ^ n) from
        funext fun t ↦ by rw [div_pow, div_pow, one_pow, pow_succ]; field_simp [hζpos.ne']]
      exact (integrableOn_abs_mul_tailL1_pow hV n hx).const_mul _
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (norm_jostKernel_le hζ ht.le) (abs_nonneg _))
      (hbd_n t (le_trans hx ht.le)) (norm_nonneg _) (by positivity)
theorem norm_jostReducedTerm_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) : ‖jostReducedTerm V ζ n x‖ ≤ (tailL1 V x / ‖ζ‖) ^ n / (n.factorial : ℝ) :=
  (continuousOn_jostReducedTerm_and_bound hV hζ n).2 x hx
private lemma integrableOn_jostKernel_mul_term (hV : IsL1Potential V) (hζ : 0 < ζ.im) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)) *
      (V t : ℂ) * jostReducedTerm V ζ n t) (Ioi x) volume := by
  have ⟨hcont, hbd⟩ := continuousOn_jostReducedTerm_and_bound hV hζ n
  have ⟨hg1, _⟩ := integrableOn_jost_weight hV hζ hcont fun t ht ↦
    (hbd t ht).trans (tailL1_term_le hV hζ (norm_zeta_pos hζ) le_rfl n ht)
  exact (integrableOn_mul_of_bdd measurableSet_Ioi (hg1.mono_set (Ioi_subset_Ioi hx))
    (by fun_prop : Continuous fun t : ℝ ↦
      (exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)).aestronglyMeasurable
    fun _ ht ↦ norm_jostKernel_le hζ ht.le).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi
/-- The reduced half-line Jost solution `m(x, \zeta) = \sum_{n=0}^\infty m_n(x, \zeta)`. -/
noncomputable def jostReduced (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) : ℂ := ∑' n, jostReducedTerm V ζ n x
theorem jostReduced_def (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    jostReduced V ζ x = ∑' n, jostReducedTerm V ζ n x := by rw [jostReduced]
/-- The half-line Jost solution `\theta(x, \zeta) = e^{i\zeta x} m(x, \zeta)`. -/
noncomputable def halfLineJost (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  exp (I * ζ * (x : ℂ)) * jostReduced V ζ x
theorem halfLineJost_def (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    halfLineJost V ζ x = exp (I * ζ * (x : ℂ)) * jostReduced V ζ x := by rw [halfLineJost]
/-- Spatial derivative `\theta'(x, \zeta)` of the half-line Jost solution. -/
noncomputable def halfLineJostDeriv (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  I * ζ * halfLineJost V ζ x - exp (I * ζ * (x : ℂ)) *
    ∫ t in Ioi x, exp (2 * I * ζ * ((t : ℂ) - x)) * (V t : ℂ) * jostReduced V ζ t
theorem halfLineJostDeriv_def (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    halfLineJostDeriv V ζ x = I * ζ * halfLineJost V ζ x - exp (I * ζ * (x : ℂ)) *
      ∫ t in Ioi x, exp (2 * I * ζ * ((t : ℂ) - x)) * (V t : ℂ) * jostReduced V ζ t := by
  rw [halfLineJostDeriv]
private lemma halfLineJostDeriv_eq_split (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    halfLineJostDeriv V ζ x = I * ζ * halfLineJost V ζ x - exp (-I * ζ * (x : ℂ)) *
      ∫ t in Ioi x, exp (2 * I * ζ * (t : ℂ)) * ((V t : ℂ) * jostReduced V ζ t) := by
  rw [halfLineJostDeriv_def]; congr 1; rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp : exp (I * ζ * (x : ℂ)) * exp (2 * I * ζ * ((t : ℂ) - x)) =
      exp (-I * ζ * (x : ℂ)) * exp (2 * I * ζ * (t : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [← mul_assoc, ← mul_assoc, hexp]; ring
private lemma summable_jostReducedTerm (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ}
    (hx : 0 ≤ x) : Summable (fun n ↦ jostReducedTerm V ζ n x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial _)
    fun n ↦ norm_jostReducedTerm_le hV hζ n hx
theorem norm_jostReduced_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    ‖jostReduced V ζ x‖ ≤ Real.exp (tailL1 V x / ‖ζ‖) := by
  rw [jostReduced_def]; exact tsum_of_norm_bounded (hasSum_pow_div_factorial _)
    fun n ↦ norm_jostReducedTerm_le hV hζ n hx
theorem norm_jostReduced_sub_one_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    ‖jostReduced V ζ x - 1‖ ≤ (tailL1 V x / ‖ζ‖) * Real.exp (tailL1 V x / ‖ζ‖) := by
  rw [show jostReduced V ζ x - 1 = ∑' n, jostReducedTerm V ζ (n + 1) x by
    rw [jostReduced_def, (summable_jostReducedTerm hV hζ hx).tsum_eq_zero_add, jostReducedTerm_zero]
    ring]
  set r := tailL1 V x / ‖ζ‖; have hr : 0 ≤ r := div_nonneg (tailL1_nonneg V x) (norm_zeta_pos hζ).le
  refine tsum_of_norm_bounded ((hasSum_pow_div_factorial r).mul_left r) fun n ↦
    (norm_jostReducedTerm_le hV hζ (n + 1) hx).trans ?_
  rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg hr n) (by positivity)
    (by nlinarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n,
      show (0 : ℝ) ≤ (n.factorial : ℝ) by positivity])) hr
theorem norm_halfLineJost_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    ‖halfLineJost V ζ x‖ ≤ Real.exp (-ζ.im * x) * Real.exp (tailL1 V x / ‖ζ‖) := by
  rw [halfLineJost_def, norm_mul, norm_exp_I_mul_ofReal]
  exact mul_le_mul_of_nonneg_left (norm_jostReduced_le hV hζ hx) (Real.exp_nonneg _)
private lemma norm_halfLineJost_le_exp (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    ‖halfLineJost V ζ x‖ ≤ Real.exp (-ζ.im * x) * Real.exp (tailL1 V 0 / ‖ζ‖) :=
  (norm_halfLineJost_le hV hζ hx).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (tailL1_div_le hV hζ (norm_zeta_pos hζ) le_rfl hx)) (Real.exp_nonneg _))
theorem norm_halfLineJost_sub_free_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    ‖halfLineJost V ζ x - freeJost ζ x‖ ≤
      (tailL1 V x / ‖ζ‖) * Real.exp (tailL1 V x / ‖ζ‖) * Real.exp (-ζ.im * x) := by
  rw [halfLineJost_def, freeJost_def, show exp (I * ζ * (x : ℂ)) * jostReduced V ζ x -
      exp (I * ζ * (x : ℂ)) = exp (I * ζ * (x : ℂ)) * (jostReduced V ζ x - 1) by ring,
    norm_mul, norm_exp_I_mul_ofReal, mul_comm (Real.exp (-ζ.im * x))]
  exact mul_le_mul_of_nonneg_right (norm_jostReduced_sub_one_le hV hζ hx) (Real.exp_nonneg _)
theorem continuousOn_jostReduced (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    ContinuousOn (jostReduced V ζ) (Ici (0 : ℝ)) :=
  (continuousOn_tsum (fun n ↦ (continuousOn_jostReducedTerm_and_bound hV hζ n).1)
    (Real.summable_pow_div_factorial _) fun n _ hx ↦
      (norm_jostReducedTerm_le hV hζ n hx).trans
        (tailL1_term_le hV hζ (norm_zeta_pos hζ) le_rfl n hx)).congr
    fun x _ ↦ jostReduced_def V ζ x
private lemma integrableOn_jost_weight_reduced (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    IntegrableOn (fun t : ℝ ↦ (V t : ℂ) * jostReduced V ζ t) (Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun t : ℝ ↦ exp (2 * I * ζ * (t : ℂ)) * ((V t : ℂ) * jostReduced V ζ t))
        (Ioi (0 : ℝ)) volume :=
  integrableOn_jost_weight hV hζ (continuousOn_jostReduced hV hζ) fun _ ht ↦
    (norm_jostReduced_le hV hζ ht).trans
      (Real.exp_le_exp.mpr (tailL1_div_le hV hζ (norm_zeta_pos hζ) le_rfl ht))
theorem norm_halfLineJostDeriv_sub_free_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ}
    (hx : 0 ≤ x) : ‖halfLineJostDeriv V ζ x - I * ζ * halfLineJost V ζ x‖ ≤
      tailL1 V x * Real.exp (tailL1 V x / ‖ζ‖) * Real.exp (-ζ.im * x) := by
  rw [halfLineJostDeriv_def, sub_sub_cancel_left, norm_neg, norm_mul, norm_exp_I_mul_ofReal,
    mul_comm (Real.exp (-ζ.im * x))]
  refine mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (((integrableOn_abs_of_isL1 hV).mono_set (Ioi_subset_Ioi hx)).mul_const
        (Real.exp (tailL1 V x / ‖ζ‖))) ?_).trans
      (by rw [integral_mul_const, tailL1_def]))) (Real.exp_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (norm_exp_two_I_mul_sub_le_one hζ ht.le)
    (abs_nonneg _)) ((norm_jostReduced_le hV hζ (le_trans hx ht.le)).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (tailL1_antitone hV hx ht.le) (norm_zeta_pos hζ).le)))
    (norm_nonneg _) (by positivity)).trans (by rw [one_mul])
theorem halfLineJost_eq_free_of_support_le {R : ℝ} (hV : ∀ t, R < t → V t = 0) (ζ : ℂ) {x : ℝ}
    (hRx : R ≤ x) : halfLineJost V ζ x = freeJost ζ x := by
  rw [halfLineJost_def, freeJost_def, jostReduced_def, tsum_eq_single 0 (fun n hn ↦ by
    cases n with
    | zero => exact absurd rfl hn
    | succ m => exact jostReducedTerm_eq_zero_of_support_le hV ζ m hRx)]; simp
theorem halfLineJostDeriv_eq_free_of_support_le {R : ℝ} (hV : ∀ t, R < t → V t = 0) (ζ : ℂ)
    {x : ℝ} (hRx : R ≤ x) : halfLineJostDeriv V ζ x = freeJostDeriv ζ x := by
  rw [halfLineJostDeriv_def, halfLineJost_eq_free_of_support_le hV ζ hRx, freeJost_def,
    freeJostDeriv_def, setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      simp [hV t (lt_of_le_of_lt hRx ht)], mul_zero, sub_zero]
theorem halfLineJost_zero_pot (ζ : ℂ) (x : ℝ) : halfLineJost 0 ζ x = freeJost ζ x :=
  halfLineJost_eq_free_of_support_le (R := x) (fun _ _ ↦ rfl) ζ le_rfl
theorem halfLineJostDeriv_zero_pot (ζ : ℂ) (x : ℝ) :
    halfLineJostDeriv 0 ζ x = freeJostDeriv ζ x :=
  halfLineJostDeriv_eq_free_of_support_le (R := x) (fun _ _ ↦ rfl) ζ le_rfl
theorem continuousOn_halfLineJost (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    ContinuousOn (halfLineJost V ζ) (Ici (0 : ℝ)) :=
  ((by fun_prop : ContinuousOn (fun x : ℝ ↦ exp (I * ζ * (x : ℂ))) (Ici (0 : ℝ))).mul
    (continuousOn_jostReduced hV hζ)).congr fun x _ ↦ halfLineJost_def V ζ x
theorem continuousOn_halfLineJostDeriv (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    ContinuousOn (halfLineJostDeriv V ζ) (Ici (0 : ℝ)) :=
  ((continuousOn_const.mul (continuousOn_halfLineJost hV hζ)).sub
    ((by fun_prop : ContinuousOn (fun x : ℝ ↦ exp (-I * ζ * (x : ℂ))) (Ici (0 : ℝ))).mul
      (continuousOn_setIntegral_Ioi (integrableOn_jost_weight_reduced hV hζ).2))).congr
    fun x _ ↦ halfLineJostDeriv_eq_split V ζ x
theorem memLp_halfLineJost (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    MemLp (halfLineJost V ζ) 2 halfLineMeasure := by
  have hmeas : AEStronglyMeasurable (halfLineJost V ζ) halfLineMeasure :=
    ((continuousOn_halfLineJost hV hζ).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((integrableOn_exp_mul_Ioi (a := -(2 * ζ.im)) (by linarith) 0).mul_const
    (Real.exp (tailL1 V 0 / ‖ζ‖) ^ 2)).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_halfLineJost_le_exp hV hζ hx.le) 2).trans
    (le_of_eq (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring))
theorem integrableOn_halfLineJost_sq (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    IntegrableOn (fun x ↦ halfLineJost V ζ x ^ 2) (Ioi (0 : ℝ)) volume := by
  have hmem := memLp_halfLineJost hV hζ
  exact ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).mono'
    (hmem.aestronglyMeasurable.pow 2) (ae_of_all _ fun _ ↦ by simp [norm_pow])
private lemma jostReducedTerm_neg_conj (V : ℝ → ℝ) (ζ : ℂ) : ∀ n : ℕ, ∀ x : ℝ,
    jostReducedTerm V (-starRingEnd ℂ ζ) n x = starRingEnd ℂ (jostReducedTerm V ζ n x) := by
  intro n; induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x; rw [jostReducedTerm_succ, jostReducedTerm_succ, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [ih t]; simp only [map_mul, map_div₀, map_sub, map_one, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_conj]
    rw [show (2 : ℂ) * I * -(starRingEnd ℂ) ζ * ((t : ℂ) - x) =
        (2 : ℂ) * -I * (starRingEnd ℂ) ζ * ((t : ℂ) - x) by ring,
      show (2 : ℂ) * I * -(starRingEnd ℂ) ζ = (2 : ℂ) * -I * (starRingEnd ℂ) ζ by ring]
private lemma jostReduced_neg_conj (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    jostReduced V (-starRingEnd ℂ ζ) x = starRingEnd ℂ (jostReduced V ζ x) := by
  rw [jostReduced_def, jostReduced_def]; simp_rw [jostReducedTerm_neg_conj]
  exact (Complex.conjCLE.map_tsum (f := fun n ↦ jostReducedTerm V ζ n x)).symm
theorem halfLineJost_neg_conj (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    halfLineJost V (-starRingEnd ℂ ζ) x = starRingEnd ℂ (halfLineJost V ζ x) := by
  rw [halfLineJost_def, halfLineJost_def, map_mul, jostReduced_neg_conj]
  congr 1; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
theorem halfLineJostDeriv_neg_conj (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    halfLineJostDeriv V (-starRingEnd ℂ ζ) x = starRingEnd ℂ (halfLineJostDeriv V ζ x) := by
  rw [halfLineJostDeriv_def, halfLineJostDeriv_def, halfLineJost_neg_conj, map_sub, map_mul,
    map_mul, map_mul, Complex.conj_I, show I * (-starRingEnd ℂ ζ) * starRingEnd ℂ
      (halfLineJost V ζ x) = -I * starRingEnd ℂ ζ * starRingEnd ℂ (halfLineJost V ζ x) by ring,
    show exp (I * (-starRingEnd ℂ ζ) * (x : ℂ)) = starRingEnd ℂ (exp (I * ζ * (x : ℂ))) by
      rw [← Complex.exp_conj]; congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring, ← integral_conj]
  congr 2; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [jostReduced_neg_conj, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 3; simp only [map_mul, map_sub, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring

/-! ### Volterra Integral Equation and Carathéodory Schrödinger ODE for `halfLineJost` -/

/-- The reduced Jost solution `m(x, \zeta)` satisfies the Volterra integral equation. -/
theorem jostReduced_eq_volterra (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    jostReduced V ζ x = 1 + ∫ t in Ioi x,
      ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)) * (V t : ℂ) * jostReduced V ζ t := by
  rw [jostReduced_def, (summable_jostReducedTerm hV hζ hx).tsum_eq_zero_add, jostReducedTerm_zero]
  congr 1; simp_rw [jostReducedTerm_succ]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun n ↦ integrableOn_jostKernel_mul_term hV hζ n hx)
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        ((((integrableOn_abs_of_isL1 hV).mono_set (Ioi_subset_Ioi hx)).const_mul (1 / ‖ζ‖))
          |>.mul_const ((tailL1 V 0 / ‖ζ‖) ^ n / (n.factorial : ℝ))) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (norm_jostKernel_le hζ ht.le) (abs_nonneg _))
            ((norm_jostReducedTerm_le hV hζ n (le_trans hx ht.le)).trans
              (tailL1_term_le hV hζ (norm_zeta_pos hζ) le_rfl n (le_trans hx ht.le)))
            (norm_nonneg _) (by positivity))).trans
        (le_of_eq (by rw [integral_mul_const, integral_const_mul, ← tailL1_def])))
      ((Real.summable_pow_div_factorial (tailL1 V 0 / ‖ζ‖)).mul_left ((1 / ‖ζ‖) * tailL1 V x)))]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [jostReduced_def, ← tsum_mul_left]
private lemma halfLineJost_sub_eq_integral (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    halfLineJost V ζ y - halfLineJost V ζ x = ∫ t in x..y, halfLineJostDeriv V ζ t := by
  set g : ℝ → ℂ := fun t ↦ (V t : ℂ) * jostReduced V ζ t
  have ⟨hg1, hg2⟩ := integrableOn_jost_weight_reduced hV hζ
  set A : ℝ → ℂ := fun u ↦ ∫ t in Ioi u, exp (2 * I * ζ * (t : ℂ)) * g t
  set B : ℝ → ℂ := fun u ↦ ∫ t in Ioi u, g t
  have hθ_eq : ∀ u : ℝ, 0 ≤ u → halfLineJost V ζ u = exp (I * ζ * (u : ℂ)) + (1 / (2 * I * ζ)) *
      (exp (-I * ζ * (u : ℂ)) * A u - exp (I * ζ * (u : ℂ)) * B u) := fun u hu ↦ by
    rw [halfLineJost_def, jostReduced_eq_volterra hV hζ hu,
      show (fun t : ℝ ↦ ((exp (2 * I * ζ * ((t : ℂ) - u)) - 1) / (2 * I * ζ)) *
        (V t : ℂ) * jostReduced V ζ t) = fun t : ℝ ↦ ((exp (2 * I * ζ * ((t : ℂ) - u)) - 1) /
          (2 * I * ζ)) * g t from funext fun _ ↦ by ring,
      integral_jostKernel_split (ζ := ζ) hu hg1 hg2]
    have hexp : exp (I * ζ * (u : ℂ)) * exp (-2 * I * ζ * (u : ℂ)) = exp (-I * ζ * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination (A u / (2 * I * ζ)) * hexp
  have hintA := intervalIntegrable_ibp_exp_tail hg2 (-I * ζ) hx hxy
  have hintB := intervalIntegrable_ibp_exp_tail hg1 (I * ζ) hx hxy
  have hintE : IntervalIntegrable (fun t : ℝ ↦ (I * ζ) * exp (I * ζ * (t : ℂ))) volume x y :=
    (by fun_prop : Continuous fun t : ℝ ↦ (I * ζ) * exp (I * ζ * (t : ℂ))).intervalIntegrable _ _
  rw [hθ_eq y (le_trans hx hxy), hθ_eq x hx,
    show ∀ e₁ e₂ a₁ a₂ b₁ b₂ c : ℂ, (e₂ + c * (a₂ - b₂)) - (e₁ + c * (a₁ - b₁)) =
      (e₂ - e₁) + c * ((a₂ - a₁) - (b₂ - b₁)) from fun _ _ _ _ _ _ _ ↦ by ring,
    show exp (I * ζ * (y : ℂ)) - exp (I * ζ * (x : ℂ)) =
      ∫ t in x..y, (I * ζ) * exp (I * ζ * (t : ℂ)) from
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ ((Complex.hasDerivAt_exp _).comp s
        ((Complex.ofRealCLM.hasDerivAt).const_mul (I * ζ))).congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; ring)) hintE).symm,
    ibp_exp_tail hg2 (-I * ζ) hx hxy, ibp_exp_tail hg1 (I * ζ) hx hxy,
    ← intervalIntegral.integral_sub hintA hintB, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hintE ((hintA.sub hintB).const_mul _)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hxy] at ht; rw [halfLineJostDeriv_eq_split, hθ_eq t (le_trans hx ht.1)]
  have hc : exp (-I * ζ * (t : ℂ)) * (exp (2 * I * ζ * (t : ℂ)) * g t) =
      exp (I * ζ * (t : ℂ)) * g t := by rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp only [A, B, g] at hc ⊢; rw [hc]; field_simp [zeta_ne_zero hζ, I_ne_zero]; ring
theorem hasDerivWithinAt_halfLineJost (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (halfLineJost V ζ) (halfLineJostDeriv V ζ x) (Ici (0 : ℝ)) x :=
  hasDerivWithinAt_of_eq_add_integral (continuousOn_halfLineJostDeriv hV hζ)
    (fun _ hy ↦ halfLineJost_sub_eq_integral hV hζ le_rfl hy) hx
theorem hasDerivAt_halfLineJost (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (halfLineJost V ζ) (halfLineJostDeriv V ζ x) x :=
  (hasDerivWithinAt_halfLineJost hV hζ hx.le).hasDerivAt (Ici_mem_nhds hx)
/-- Carathéodory second-order Schrödinger ODE for `halfLineJost V ζ` on `[0, \infty)`. -/
theorem halfLineJostDeriv_sub_eq_integral (hV : IsL1Potential V) (hζ : 0 < ζ.im) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : halfLineJostDeriv V ζ b - halfLineJostDeriv V ζ a =
      ∫ t in a..b, ((V t : ℂ) - ζ ^ 2) * halfLineJost V ζ t := by
  suffices hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → halfLineJostDeriv V ζ y - halfLineJostDeriv V ζ x =
      ∫ t in x..y, ((V t : ℂ) - ζ ^ 2) * halfLineJost V ζ t by
    rcases le_total a b with hab | hba
    · exact hle ha hab
    · rw [intervalIntegral.integral_symm, ← hle hb hba]; ring
  intro x y hx hxy; have hg2 := (integrableOn_jost_weight_reduced hV hζ).2
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ I * ζ * halfLineJostDeriv V ζ t) volume x y :=
    (((continuousOn_halfLineJostDeriv hV hζ).mono fun _ (ht : _ ∈ Icc x y) ↦
      le_trans hx ht.1).const_mul (I * ζ)).intervalIntegrable_of_Icc hxy
  rw [halfLineJostDeriv_eq_split V ζ y, halfLineJostDeriv_eq_split V ζ x,
    show ∀ a₁ a₂ b₁ b₂ c : ℂ, (c * a₂ - b₂) - (c * a₁ - b₁) = c * (a₂ - a₁) - (b₂ - b₁) from
      fun _ _ _ _ _ ↦ by ring,
    halfLineJost_sub_eq_integral hV hζ hx hxy, ibp_exp_tail hg2 (-I * ζ) hx hxy,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hint1 (intervalIntegrable_ibp_exp_tail hg2 (-I * ζ) hx hxy)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [halfLineJostDeriv_eq_split, halfLineJost_def]
  have hmul : exp (-I * ζ * (t : ℂ)) * (exp (2 * I * ζ * (t : ℂ)) * ((V t : ℂ) *
      jostReduced V ζ t)) = (V t : ℂ) * (exp (I * ζ * (t : ℂ)) * jostReduced V ζ t) := by
    rw [← mul_assoc, ← Complex.exp_add,
      show -I * ζ * (t : ℂ) + 2 * I * ζ * (t : ℂ) = I * ζ * (t : ℂ) by ring]; ring
  rw [hmul]; linear_combination (ζ ^ 2 * exp (I * ζ * (t : ℂ)) * jostReduced V ζ t) * Complex.I_sq
theorem tendsto_halfLineJost_mul_exp_atTop (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    Tendsto (fun x : ℝ ↦ halfLineJost V ζ x * exp (-I * ζ * (x : ℂ))) atTop (𝓝 1) := by
  rw [show (fun x : ℝ ↦ halfLineJost V ζ x * exp (-I * ζ * (x : ℂ))) = jostReduced V ζ from
    funext fun x ↦ by rw [halfLineJost_def, mul_right_comm, ← Complex.exp_add]; simp,
    tendsto_iff_norm_sub_tendsto_zero]
  have hdiv : Tendsto (fun x : ℝ ↦ tailL1 V x / ‖ζ‖) atTop (𝓝 0) := by
    simpa using (tendsto_tailL1_atTop hV).div_const ‖ζ‖
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hx ↦ norm_jostReduced_sub_one_le hV hζ hx)
    (by simpa using hdiv.mul (Real.continuous_exp.tendsto 0 |>.comp hdiv))

/-! ### Upper-Half-Plane Analyticity and Compact-Support Truncation Limits -/

private lemma isOpen_upperHalfPlane : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im
private lemma uhp_ball_bounds (hζ : 0 < ζ.im) :
    (Metric.ball ζ (2 * (ζ.im / 4)) ⊆ {w : ℂ | 0 < w.im}) ∧
    (∀ w ∈ Metric.ball ζ (2 * (ζ.im / 4)), ζ.im / 2 ≤ w.im) ∧
    (∀ w ∈ Metric.ball ζ (2 * (ζ.im / 4)), ζ.im / 2 ≤ ‖w‖) := by
  have him : ∀ w ∈ Metric.ball ζ (2 * (ζ.im / 4)), ζ.im / 2 ≤ w.im := fun w hw ↦ by
    have h1 : |w.im - ζ.im| ≤ ‖w - ζ‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - ζ)
    linarith [(abs_le.mp (h1.trans (show ‖w - ζ‖ < 2 * (ζ.im / 4) by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hw).le)).1]
  exact ⟨fun w hw ↦ lt_of_lt_of_le (by positivity) (him w hw), him,
    fun w hw ↦ (him w hw).trans ((le_abs_self w.im).trans (Complex.abs_im_le_norm w))⟩
private lemma compact_uhp_bounds {K : Set ℂ} (hK_sub : K ⊆ {z : ℂ | 0 < z.im})
    (hK_comp : IsCompact K) (hKne : K.Nonempty) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ ζ ∈ K, δ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ B := by
  obtain ⟨ζ₀, hζ₀K, hmin⟩ := hK_comp.exists_isMinOn hKne Complex.continuous_im.continuousOn
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn continuousOn_id
  exact ⟨ζ₀.im, B, hK_sub hζ₀K, le_trans (norm_nonneg ζ₀) (hB ζ₀ hζ₀K), fun ζ hζK ↦
    ⟨(hmin hζK).trans ((le_abs_self ζ.im).trans (Complex.abs_im_le_norm ζ)), hB ζ hζK⟩⟩
private lemma hasDerivAt_integral_holo {F : ℂ → ℝ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {μ : Measure ℝ}
    {bound : ℝ → ℝ} (hbound : Integrable bound μ)
    (hF_meas : ∀ w ∈ Metric.ball ζ (2 * ρ), AEStronglyMeasurable (F w) μ)
    (hF_int : Integrable (F ζ) μ)
    (hF_diff : ∀ᵐ t ∂μ, DifferentiableOn ℂ (fun w ↦ F w t) (Metric.ball ζ (2 * ρ)))
    (hF_le : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball ζ (2 * ρ), ‖F w t‖ ≤ bound t) :
    HasDerivAt (fun w ↦ ∫ t, F w t ∂μ) (∫ t, deriv (fun w ↦ F w t) ζ ∂μ) ζ := by
  have hsub : ∀ z ∈ Metric.ball ζ ρ, Metric.closedBall z (ρ / 2) ⊆ Metric.ball ζ (2 * ρ) :=
    fun z hz w hw ↦ by
      rw [Metric.mem_ball] at hz ⊢; rw [Metric.mem_closedBall] at hw; linarith [dist_triangle w z ζ]
  have hh_pos : ∀ n : ℕ, 0 < ρ / ((n : ℝ) + 1) := fun _ ↦ by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ hρ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds ζ (by positivity)) hF_meas) hF_int
    (aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (fun n : ℕ ↦ ((hF_meas _ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (hh_pos n).le]
      linarith [div_le_self hρ.le
        (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])])).sub
        (hF_meas _ (Metric.mem_ball_self (by positivity)))).const_mul
          (((ρ / ((n : ℝ) + 1) : ℝ) : ℂ))⁻¹)
      (hF_diff.mono fun t hd ↦ by
        simpa only [Function.comp_def, smul_eq_mul, Pi.sub_apply] using ((hd.differentiableAt
          (Metric.ball_mem_nhds ζ (by positivity))).hasDerivAt.tendsto_slope_zero).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
            simpa only [Function.comp_def, Complex.ofReal_zero] using
              Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
                Tendsto (fun n : ℕ ↦ ρ / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ))))
            (Filter.Eventually.of_forall fun n ↦ by
              simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
              exact (hh_pos n).ne'))))
    (by filter_upwards [hF_diff, hF_le] with t hd hle z hz
        exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
          ((hd.mono (by rw [closure_ball z (by positivity)]; exact hsub z hz)).diffContOnCl)
          fun w hw ↦ hle w (hsub z hz (Metric.sphere_subset_closedBall hw)))
    (hbound.div_const _) (hF_diff.mono fun _ hd z hz ↦ (hd.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz))).hasDerivAt)).2
private lemma differentiableOn_jostReducedTerm (hV : IsL1Potential V) : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
    DifferentiableOn ℂ (fun ζ ↦ jostReducedTerm V ζ n x) {ζ : ℂ | 0 < ζ.im} := by
  intro n; induction n with
  | zero => intro _ _; exact differentiableOn_const 1
  | succ n ih =>
    intro x hx ζ hζ; change 0 < ζ.im at hζ; have ⟨hsub, _, hnge⟩ := uhp_ball_bounds hζ
    set C : ℝ := (2 / ζ.im) * ((tailL1 V 0 / (ζ.im / 2)) ^ n / (n.factorial : ℝ))
    rw [show (fun w ↦ jostReducedTerm V w (n + 1) x) = fun w ↦ ∫ t in Ioi x,
      ((exp (2 * I * w * ((t : ℂ) - x)) - 1) / (2 * I * w)) * (V t : ℂ) *
        jostReducedTerm V w n t from funext fun w ↦ jostReducedTerm_succ V w n x]
    refine (hasDerivAt_integral_holo (μ := volume.restrict (Ioi x)) (ρ := ζ.im / 4)
      (by positivity) (bound := fun t : ℝ ↦ C * |V t|)
      (((integrableOn_abs_of_isL1 hV).mono_set (Ioi_subset_Ioi hx)).const_mul C)
      (fun w hw ↦ (integrableOn_jostKernel_mul_term hV (hsub hw) n hx).aestronglyMeasurable)
      (integrableOn_jostKernel_mul_term hV hζ n hx)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact ((DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw ↦
            mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (zeta_ne_zero (hsub hw))).mul_const
            (V t : ℂ)).mul ((ih t (le_trans hx ht.le)).mono hsub))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
          have hw' : 0 < w.im := hsub hw
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right ((norm_jostKernel_le hw' ht.le).trans
            (show 1 / ‖w‖ ≤ 2 / ζ.im by
              rw [show 2 / ζ.im = 1 / (ζ.im / 2) by ring]
              exact one_div_le_one_div_of_le (by positivity) (hnge w hw))) (abs_nonneg _))
            ((norm_jostReducedTerm_le hV hw' n (le_trans hx ht.le)).trans
              (tailL1_term_le hV hw' (by positivity) (hnge w hw) n (le_trans hx ht.le)))
            (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))))
      |>.differentiableAt.differentiableWithinAt
private lemma differentiableOn_jostReduced (hV : IsL1Potential V) {x : ℝ} (hx : 0 ≤ x) :
    DifferentiableOn ℂ (fun ζ ↦ jostReduced V ζ x) {ζ : ℂ | 0 < ζ.im} := by
  have hloc : TendstoLocallyUniformlyOn (fun N ζ ↦ ∑ k ∈ Finset.range N, jostReducedTerm V ζ k x)
      (fun ζ ↦ jostReduced V ζ x) atTop {ζ : ℂ | 0 < ζ.im} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlane]
    intro K hK_sub hK_comp; rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [tendstoUniformlyOn_empty]
    · obtain ⟨δ, _, hδ, _, hKbd⟩ := compact_uhp_bounds hK_sub hK_comp hKne
      exact (tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial (tailL1 V 0 / δ))
        fun k ζ hK ↦ (norm_jostReducedTerm_le hV (hK_sub hK) k hx).trans
          (tailL1_term_le hV (hK_sub hK) hδ (hKbd ζ hK).1 k hx)).congr_right
        fun ζ _ ↦ (jostReduced_def V ζ x).symm
  exact hloc.differentiableOn (Filter.Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum
    fun k _ ↦ differentiableOn_jostReducedTerm hV k x hx) isOpen_upperHalfPlane
/-- Holomorphicity of `\zeta \mapsto \theta(x, \zeta)` on the open upper half-plane. -/
theorem differentiableOn_halfLineJost (hV : IsL1Potential V) {x : ℝ} (hx : 0 ≤ x) :
    DifferentiableOn ℂ (fun ζ ↦ halfLineJost V ζ x) {ζ : ℂ | 0 < ζ.im} := by
  rw [show (fun ζ ↦ halfLineJost V ζ x) = fun ζ ↦ exp (I * ζ * (x : ℂ)) * jostReduced V ζ x from
    funext fun ζ ↦ halfLineJost_def V ζ x]
  exact (by fun_prop : DifferentiableOn ℂ (fun ζ ↦ exp (I * ζ * (x : ℂ))) _).mul
    (differentiableOn_jostReduced hV hx)
private lemma integrableOn_exp_V_jostReduced (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ}
    (hx : 0 ≤ x) : IntegrableOn (fun t : ℝ ↦ exp (2 * I * ζ * ((t : ℂ) - x)) * (V t : ℂ) *
      jostReduced V ζ t) (Ioi x) volume :=
  (integrableOn_mul_of_bdd measurableSet_Ioi
    ((integrableOn_jost_weight_reduced hV hζ).1.mono_set (Ioi_subset_Ioi hx))
    (by fun_prop : Continuous fun t : ℝ ↦ exp (2 * I * ζ * ((t : ℂ) - x))).aestronglyMeasurable
    fun _ ht ↦ norm_exp_two_I_mul_sub_le_one hζ ht.le).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Ioi
theorem differentiableOn_halfLineJostDeriv (hV : IsL1Potential V) {x : ℝ} (hx : 0 ≤ x) :
    DifferentiableOn ℂ (fun ζ ↦ halfLineJostDeriv V ζ x) {ζ : ℂ | 0 < ζ.im} := by
  have hint_diff : DifferentiableOn ℂ (fun ζ ↦ ∫ t in Ioi x,
      exp (2 * I * ζ * ((t : ℂ) - x)) * (V t : ℂ) * jostReduced V ζ t) {ζ : ℂ | 0 < ζ.im} := by
    intro ζ hζ; change 0 < ζ.im at hζ; have ⟨hsub, _, hnge⟩ := uhp_ball_bounds hζ
    set C : ℝ := Real.exp (tailL1 V 0 / (ζ.im / 2))
    refine (hasDerivAt_integral_holo (μ := volume.restrict (Ioi x)) (ρ := ζ.im / 4) (by positivity)
      (bound := fun t : ℝ ↦ C * |V t|)
      (((integrableOn_abs_of_isL1 hV).mono_set (Ioi_subset_Ioi hx)).const_mul C)
      (fun w hw ↦ (integrableOn_exp_V_jostReduced hV (hsub hw) hx).aestronglyMeasurable)
      (integrableOn_exp_V_jostReduced hV hζ hx)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact ((by fun_prop : DifferentiableOn ℂ (fun w ↦ exp (2 * I * w * ((t : ℂ) - x))) _)
            |>.mul_const (V t : ℂ)).mul ((differentiableOn_jostReduced hV (le_trans hx ht.le)).mono
              hsub))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
          have hw' : 0 < w.im := hsub hw
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right (norm_exp_two_I_mul_sub_le_one hw' ht.le)
            (abs_nonneg _)) ((norm_jostReduced_le hV hw' (le_trans hx ht.le)).trans
              (Real.exp_le_exp.mpr (tailL1_div_le hV hw' (by positivity) (hnge w hw)
                (le_trans hx ht.le)))) (norm_nonneg _) (by positivity)).trans
            (le_of_eq (by ring)))).differentiableAt.differentiableWithinAt
  rw [show (fun ζ ↦ halfLineJostDeriv V ζ x) = fun ζ ↦ I * ζ * halfLineJost V ζ x -
    exp (I * ζ * (x : ℂ)) * ∫ t in Ioi x, exp (2 * I * ζ * ((t : ℂ) - x)) * (V t : ℂ) *
      jostReduced V ζ t from funext fun ζ ↦ halfLineJostDeriv_def V ζ x]
  exact ((by fun_prop : DifferentiableOn ℂ (fun ζ ↦ I * ζ) _).mul
    (differentiableOn_halfLineJost hV hx)).sub
    ((by fun_prop : DifferentiableOn ℂ (fun ζ ↦ exp (I * ζ * (x : ℂ))) _).mul hint_diff)
/-- Truncated potential `V_R = \mathbf{1}_{(0, R]} V` supported on `(0, R]`. -/
noncomputable def truncPot (V : ℝ → ℝ) (R : ℝ) : ℝ → ℝ := (Ioc (0 : ℝ) R).indicator V
theorem truncPot_def (V : ℝ → ℝ) (R : ℝ) :
    truncPot V R = (Ioc (0 : ℝ) R).indicator V := by rw [truncPot]
theorem IsL1Potential.truncPot (hV : IsL1Potential V) (R : ℝ) : IsL1Potential (truncPot V R) := by
  rw [isL1Potential_iff, truncPot_def]; exact (isL1Potential_iff.mp hV).indicator measurableSet_Ioc
private lemma truncPot_of_gt {R t : ℝ} (h : R < t) : truncPot V R t = 0 := by
  rw [truncPot_def, Set.indicator_of_notMem (fun ht : t ∈ Ioc 0 R ↦ not_lt_of_ge ht.2 h)]
private lemma truncPot_of_mem {R t : ℝ} (h0 : 0 < t) (hR : ¬ R < t) : truncPot V R t = V t := by
  rw [truncPot_def, Set.indicator_of_mem (show t ∈ Ioc 0 R from ⟨h0, not_lt.mp hR⟩)]
private lemma integrableOn_indicator_gt (hV : IsL1Potential V) {R x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ if R < t then |V t| else 0) (Ioi x) volume :=
  IntegrableOn.congr_fun (((integrableOn_abs_of_isL1 hV).mono_set (Ioi_subset_Ioi hx)).indicator
    (measurableSet_Ioi (a := R))) (fun t _ ↦ by by_cases h : R < t <;> simp [Set.indicator, h])
    measurableSet_Ioi
private lemma integral_indicator_Ioi_abs_le (hV : IsL1Potential V) {R x : ℝ} (hR : 0 ≤ R) :
    (∫ t in Ioi x, if R < t then |V t| else 0) ≤ tailL1 V R := by
  rw [show (∫ t in Ioi x, if R < t then |V t| else 0) = tailL1 V (max x R) by
    rw [tailL1_def, show Ioi (max x R) = Ioi x ∩ Ioi R by
      ext t; simp only [mem_Ioi, mem_inter_iff, max_lt_iff],
      ← setIntegral_indicator measurableSet_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      by_cases hRt : R < t <;> simp [Set.indicator, hRt]]
  exact tailL1_antitone hV hR (le_max_right x R)
private lemma norm_jostReducedTerm_trunc_sub_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {R : ℝ}
    (hR : 0 ≤ R) : ∀ k : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      ‖jostReducedTerm (truncPot V R) ζ (k + 1) x - jostReducedTerm V ζ (k + 1) x‖ ≤
        (tailL1 V R / ‖ζ‖) * ((tailL1 V x / ‖ζ‖) ^ k / (k.factorial : ℝ)) := by
  have hζpos := norm_zeta_pos hζ; have hVR := hV.truncPot R
  intro k; induction k with
  | zero =>
    intro x hx
    simp only [Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [jostReducedTerm_succ, jostReducedTerm_succ, ← integral_sub
      (integrableOn_jostKernel_mul_term hVR hζ 0 hx) (integrableOn_jostKernel_mul_term hV hζ 0 hx)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) ((integrableOn_indicator_gt hV (R := R) hx).div_const ‖ζ‖)
      ?_).trans (by
        rw [integral_div]
        exact div_le_div_of_nonneg_right (integral_indicator_Ioi_abs_le hV hR) hζpos.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [jostReducedTerm_zero, mul_one, ← mul_sub, norm_mul]
    rw [show ‖(truncPot V R t : ℂ) - (V t : ℂ)‖ = if R < t then |V t| else 0 by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_cases hRt : R < t
      · simp [truncPot_of_gt hRt, hRt]
      · simp [truncPot_of_mem (lt_of_le_of_lt hx ht) hRt, hRt]]
    exact (mul_le_mul_of_nonneg_right (norm_jostKernel_le hζ ht.le)
      (by split_ifs <;> positivity)).trans (le_of_eq (by ring))
  | succ k ih =>
    intro x hx
    rw [jostReducedTerm_succ, jostReducedTerm_succ,
      ← integral_sub (integrableOn_jostKernel_mul_term hVR hζ (k + 1) hx)
        (integrableOn_jostKernel_mul_term hV hζ (k + 1) hx)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _)
      (show IntegrableOn (fun t : ℝ ↦ (tailL1 V R / ‖ζ‖) * ((1 / ‖ζ‖) * |V t| *
          ((tailL1 V t / ‖ζ‖) ^ k / (k.factorial : ℝ)))) (Ioi x) volume by
        rw [show (fun t : ℝ ↦ (tailL1 V R / ‖ζ‖) * ((1 / ‖ζ‖) * |V t| *
          ((tailL1 V t / ‖ζ‖) ^ k / (k.factorial : ℝ)))) = fun t : ℝ ↦ ((tailL1 V R / ‖ζ‖) /
            (‖ζ‖ ^ (k + 1) * (k.factorial : ℝ))) * (|V t| * tailL1 V t ^ k) from
          funext fun t ↦ by rw [div_pow]; ring]
        exact (integrableOn_abs_mul_tailL1_pow hV k hx).const_mul _) ?_).trans (by
          rw [integral_const_mul, simplex_tailL1_div hV hζ k hx]))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [show ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)) * (truncPot V R t : ℂ) *
          jostReducedTerm (truncPot V R) ζ (k + 1) t - ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) /
          (2 * I * ζ)) * (V t : ℂ) * jostReducedTerm V ζ (k + 1) t =
        ((exp (2 * I * ζ * ((t : ℂ) - x)) - 1) / (2 * I * ζ)) * (V t : ℂ) *
          (jostReducedTerm (truncPot V R) ζ (k + 1) t - jostReducedTerm V ζ (k + 1) t) by
      by_cases hRt : R < t
      · rw [jostReducedTerm_eq_zero_of_support_le (fun _ hs ↦ truncPot_of_gt hs) ζ k hRt.le,
          truncPot_of_gt hRt]; simp
      · rw [truncPot_of_mem (lt_of_le_of_lt hx ht) hRt]; ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (norm_jostKernel_le hζ ht.le) (abs_nonneg _))
      (ih (le_trans hx ht.le)) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
private lemma norm_jostReduced_trunc_sub_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {R : ℝ}
    (hR : 0 ≤ R) {x : ℝ} (hx : 0 ≤ x) :
    ‖jostReduced (truncPot V R) ζ x - jostReduced V ζ x‖ ≤
      (tailL1 V R / ‖ζ‖) * Real.exp (tailL1 V x / ‖ζ‖) := by
  have hs1 := summable_jostReducedTerm (hV.truncPot R) hζ hx
  have hs2 := summable_jostReducedTerm hV hζ hx
  rw [jostReduced_def, jostReduced_def, ← hs1.tsum_sub hs2,
    (hs1.sub hs2).tsum_eq_zero_add, jostReducedTerm_zero, jostReducedTerm_zero, sub_self, zero_add]
  exact tsum_of_norm_bounded ((hasSum_pow_div_factorial _).mul_left _)
    fun k ↦ norm_jostReducedTerm_trunc_sub_le hV hζ hR k hx
private lemma tendstoLocallyUniformlyOn_of_tailL1_bound (hV : IsL1Potential V)
    {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : ∀ K ⊆ {z : ℂ | 0 < z.im}, IsCompact K → K.Nonempty →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ ζ ∈ K, ‖F R ζ - f ζ‖ ≤ C * tailL1 V R) :
    TendstoLocallyUniformlyOn F f atTop {ζ : ℂ | 0 < ζ.im} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlane]
  intro K hK_sub hK_comp; rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [tendstoUniformlyOn_empty]
  · obtain ⟨C, hC, hbd⟩ := h K hK_sub hK_comp hKne
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have htend : Tendsto (fun R ↦ C * tailL1 V R) atTop (𝓝 0) := by
      simpa using (tendsto_tailL1_atTop hV).const_mul C
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      htend.eventually (Metric.ball_mem_nhds 0 hε)] with R hR hRε ζ hK
    rw [dist_comm, dist_eq_norm]
    exact (hbd R hR ζ hK).trans_lt (by
      rw [← abs_of_nonneg (mul_nonneg hC (tailL1_nonneg V R))]
      simpa [Real.dist_eq] using Metric.mem_ball.mp hRε)
private lemma norm_jostReduced_trunc_sub_le_compact (hV : IsL1Potential V) (hζ : 0 < ζ.im)
    {δ : ℝ} (hδ : 0 < δ) (hδn : δ ≤ ‖ζ‖) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    ‖jostReduced (truncPot V R) ζ t - jostReduced V ζ t‖ ≤
      ((1 / δ) * Real.exp (tailL1 V 0 / δ)) * tailL1 V R :=
  (norm_jostReduced_trunc_sub_le hV hζ hR ht).trans ((mul_le_mul
    (div_le_div_of_nonneg_left (tailL1_nonneg V R) hδ hδn)
    (Real.exp_le_exp.mpr (tailL1_div_le hV hζ hδ hδn ht)) (Real.exp_nonneg _)
    (by positivity [tailL1_nonneg V R])).trans (le_of_eq (by ring)))
theorem tendstoLocallyUniformlyOn_halfLineJost_trunc (hV : IsL1Potential V) {x : ℝ} (hx : 0 ≤ x) :
    TendstoLocallyUniformlyOn (fun R ζ ↦ halfLineJost (truncPot V R) ζ x)
      (fun ζ ↦ halfLineJost V ζ x) atTop {ζ : ℂ | 0 < ζ.im} :=
  tendstoLocallyUniformlyOn_of_tailL1_bound hV fun K hK_sub hK_comp hKne ↦ by
    obtain ⟨δ, _, hδ, _, hKbd⟩ := compact_uhp_bounds hK_sub hK_comp hKne
    refine ⟨(1 / δ) * Real.exp (tailL1 V 0 / δ), by positivity, fun R hR ζ hK ↦ ?_⟩
    rw [halfLineJost_def, halfLineJost_def, ← mul_sub, norm_mul, norm_exp_I_mul_ofReal]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [show 0 < ζ.im from hK_sub hK]))
      (norm_jostReduced_trunc_sub_le_compact hV (hK_sub hK) hδ (hKbd ζ hK).1 hR hx)
      (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
theorem tendstoLocallyUniformlyOn_halfLineJostDeriv_trunc (hV : IsL1Potential V) {x : ℝ}
    (hx : 0 ≤ x) : TendstoLocallyUniformlyOn (fun R ζ ↦ halfLineJostDeriv (truncPot V R) ζ x)
      (fun ζ ↦ halfLineJostDeriv V ζ x) atTop {ζ : ℂ | 0 < ζ.im} :=
  tendstoLocallyUniformlyOn_of_tailL1_bound hV fun K hK_sub hK_comp hKne ↦ by
    obtain ⟨δ, B, hδ, hB0, hKbd⟩ := compact_uhp_bounds hK_sub hK_comp hKne
    set E := Real.exp (tailL1 V 0 / δ); set C₁ : ℝ := (1 / δ) * E
    refine ⟨B * C₁ + E + tailL1 V 0 * C₁, by positivity [tailL1_nonneg V 0], fun R hR ζ hK ↦ ?_⟩
    have hζ : 0 < ζ.im := hK_sub hK; have hVR := hV.truncPot R
    have hexp : Real.exp (-ζ.im * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hdom1 := (integrableOn_indicator_gt hV (R := R) hx).mul_const E
    have hdom2 := ((integrableOn_abs_of_isL1 hV).mono_set (Ioi_subset_Ioi hx)).mul_const
      (C₁ * tailL1 V R)
    have hpart1 : ‖I * ζ * halfLineJost (truncPot V R) ζ x - I * ζ * halfLineJost V ζ x‖ ≤
        B * C₁ * tailL1 V R := by
      rw [← mul_sub, halfLineJost_def, halfLineJost_def, ← mul_sub, norm_mul, norm_mul, norm_mul,
        Complex.norm_I, one_mul, norm_exp_I_mul_ofReal]
      exact (mul_le_mul (hKbd ζ hK).2 (mul_le_mul hexp
        (norm_jostReduced_trunc_sub_le_compact hV hζ hδ (hKbd ζ hK).1 hR hx)
        (norm_nonneg _) zero_le_one) (by positivity) hB0).trans (le_of_eq (by ring))
    have hint_diff : ‖(∫ t in Ioi x, exp (2 * I * ζ * ((t : ℂ) - x)) * (truncPot V R t : ℂ) *
          jostReduced (truncPot V R) ζ t) -
        (∫ t in Ioi x, exp (2 * I * ζ * ((t : ℂ) - x)) * (V t : ℂ) * jostReduced V ζ t)‖ ≤
        (E + tailL1 V 0 * C₁) * tailL1 V R := by
      rw [← integral_sub (integrableOn_exp_V_jostReduced hVR hζ hx)
        (integrableOn_exp_V_jostReduced hV hζ hx)]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) (hdom1.add hdom2) ?_).trans ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 := le_trans hx ht.le
        rw [show exp (2 * I * ζ * ((t : ℂ) - x)) * (truncPot V R t : ℂ) *
            jostReduced (truncPot V R) ζ t - exp (2 * I * ζ * ((t : ℂ) - x)) * (V t : ℂ) *
            jostReduced V ζ t = exp (2 * I * ζ * ((t : ℂ) - x)) * ((truncPot V R t : ℂ) *
            jostReduced (truncPot V R) ζ t - (V t : ℂ) * jostReduced V ζ t) by ring, norm_mul]
        refine (mul_le_mul (norm_exp_two_I_mul_sub_le_one hζ ht.le) ?_ (norm_nonneg _) zero_le_one)
          |>.trans (by rw [one_mul])
        simp only [Pi.add_apply]; by_cases hRt : R < t
        · simp only [truncPot_of_gt hRt, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, hRt, ↓reduceIte]
          linarith [mul_le_mul_of_nonneg_left ((norm_jostReduced_le hV hζ ht0).trans
              (Real.exp_le_exp.mpr (tailL1_div_le hV hζ hδ (hKbd ζ hK).1 ht0))) (abs_nonneg (V t)),
            show 0 ≤ |V t| * (C₁ * tailL1 V R) by positivity [tailL1_nonneg V R]]
        · rw [truncPot_of_mem (lt_of_le_of_lt hx ht) hRt, ← mul_sub, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, ite_eq_right_iff.mpr fun h ↦ absurd h hRt, zero_mul, zero_add]
          exact mul_le_mul_of_nonneg_left
            (norm_jostReduced_trunc_sub_le_compact hV hζ hδ (hKbd ζ hK).1 hR ht0) (abs_nonneg _)
      · change (∫ t in Ioi x, ((if R < t then |V t| else 0) * E + |V t| * (C₁ * tailL1 V R))) ≤ _
        rw [integral_add hdom1 hdom2, integral_mul_const, integral_mul_const, ← tailL1_def]
        linarith [mul_le_mul_of_nonneg_right (integral_indicator_Ioi_abs_le hV (x := x) hR)
            (Real.exp_nonneg (tailL1 V 0 / δ)),
          mul_le_mul_of_nonneg_right (tailL1_antitone hV le_rfl hx)
            (show 0 ≤ C₁ * tailL1 V R by positivity [tailL1_nonneg V R])]
    rw [halfLineJostDeriv_def, halfLineJostDeriv_def,
      show ∀ a₁ a₂ b₁ b₂ c : ℂ, (a₁ - c * b₁) - (a₂ - c * b₂) = (a₁ - a₂) - c * (b₁ - b₂) from
        fun _ _ _ _ _ ↦ by ring]
    have hpart2 := (mul_le_mul hexp hint_diff (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    rw [← norm_exp_I_mul_ofReal ζ x, ← norm_mul] at hpart2
    exact (norm_sub_le _ _).trans (by linarith)
theorem tendsto_deriv_halfLineJost_trunc (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    Tendsto (fun R ↦ deriv (fun z ↦ halfLineJost (truncPot V R) z 0) ζ) atTop
      (𝓝 (deriv (fun z ↦ halfLineJost V z 0) ζ)) :=
  ((tendstoLocallyUniformlyOn_halfLineJost_trunc hV le_rfl).deriv
    (Filter.Eventually.of_forall fun R ↦ differentiableOn_halfLineJost (hV.truncPot R) le_rfl)
    isOpen_upperHalfPlane).tendsto_at hζ
theorem tendsto_deriv_halfLineJostDeriv_trunc (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    Tendsto (fun R ↦ deriv (fun z ↦ halfLineJostDeriv (truncPot V R) z 0) ζ) atTop
      (𝓝 (deriv (fun z ↦ halfLineJostDeriv V z 0) ζ)) :=
  ((tendstoLocallyUniformlyOn_halfLineJostDeriv_trunc hV le_rfl).deriv
    (Filter.Eventually.of_forall fun R ↦ differentiableOn_halfLineJostDeriv (hV.truncPot R) le_rfl)
    isOpen_upperHalfPlane).tendsto_at hζ
private lemma integrableOn_V_mul_cont (hV : IsL1Potential V) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Ici (0 : ℝ))) {R : ℝ} (_hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ ↦ (V t : ℂ) * g t) (Ioc (0 : ℝ) R) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono Icc_zero_subset_Ici)
  exact (integrableOn_mul_of_bdd measurableSet_Ioc
    (Complex.ofRealCLM.integrable_comp ((isL1Potential_iff.mp hV).mono_set Ioc_subset_Ioi_self))
    ((hg.mono (Ioc_subset_Icc_self.trans Icc_zero_subset_Ici)).aestronglyMeasurable
      measurableSet_Ioc) fun t ht ↦ hC t (Ioc_subset_Icc_self ht)).congr_fun
    (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc
private lemma integrableOn_schrodinger (hV : IsL1Potential V) (c : ℂ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Ici (0 : ℝ))) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ ↦ ((V t : ℂ) - c) * g t) (Ioc (0 : ℝ) R) volume :=
  ((integrableOn_V_mul_cont hV hg hR).sub
    (((hg.mono Icc_zero_subset_Ici).const_mul c).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)).congr_fun
    (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
private lemma wronskian_schrodinger_sub (hV : IsL1Potential V) {z ζ : ℂ} {u u' v v' : ℝ → ℂ}
    {R : ℝ} (hR : 0 ≤ R) (huC : ContinuousOn u (Ici 0)) (hu'C : ContinuousOn u' (Ici 0))
    (hvC : ContinuousOn v (Ici 0)) (hv'C : ContinuousOn v' (Ici 0))
    (hu : ∀ y, 0 ≤ y → u y - u 0 = ∫ t in (0 : ℝ)..y, u' t)
    (hu' : ∀ y, 0 ≤ y → u' y - u' 0 = ∫ t in (0 : ℝ)..y, ((V t : ℂ) - z ^ 2) * u t)
    (hv : ∀ y, 0 ≤ y → v y - v 0 = ∫ t in (0 : ℝ)..y, v' t)
    (hv' : ∀ y, 0 ≤ y → v' y - v' 0 = ∫ t in (0 : ℝ)..y, ((V t : ℂ) - ζ ^ 2) * v t) :
    wronskian u u' v v' R - wronskian u u' v v' 0 =
      (z ^ 2 - ζ ^ 2) * ∫ t in (0 : ℝ)..R, u t * v t := by
  have hInt : ∀ {a a' b b' : ℝ → ℂ} {c : ℂ}, ContinuousOn a (Ici 0) → ContinuousOn a' (Ici 0) →
      ContinuousOn b (Ici 0) → ContinuousOn b' (Ici 0) →
      IntervalIntegrable (fun t ↦ a' t * b' t + a t * (((V t : ℂ) - c) * b t)) volume 0 R :=
    fun ha ha' hb hb' ↦ (((ha'.mono Icc_zero_subset_Ici).mul
      (hb'.mono Icc_zero_subset_Ici)).intervalIntegrable_of_Icc hR).add
      (intervalIntegrable_cont_mul_integrableOn hR (ha.mono Icc_zero_subset_Ici)
        (integrableOn_schrodinger hV _ hb hR))
  rw [wronskian_apply, wronskian_apply, show (u R * v' R - u' R * v R) - (u 0 * v' 0 - u' 0 * v 0) =
      (u R * v' R - u 0 * v' 0) - (v R * u' R - v 0 * u' 0) by ring,
    caratheodory_ibp hR ((hu'C.mono Icc_zero_subset_Ici).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) (integrableOn_schrodinger hV (ζ ^ 2) hvC hR)
      (fun _ hy ↦ hu _ hy.1) (fun _ hy ↦ hv' _ hy.1),
    caratheodory_ibp hR ((hv'C.mono Icc_zero_subset_Ici).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) (integrableOn_schrodinger hV (z ^ 2) huC hR)
      (fun _ hy ↦ hv _ hy.1) (fun _ hy ↦ hu' _ hy.1),
    ← intervalIntegral.integral_sub (hInt huC hu'C hvC hv'C) (hInt hvC hv'C huC hu'C),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
private lemma tendsto_halfLineJost_and_deriv_atTop (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    Tendsto (halfLineJost V ζ) atTop (𝓝 0) ∧ Tendsto (halfLineJostDeriv V ζ) atTop (𝓝 0) := by
  set E := Real.exp (tailL1 V 0 / ‖ζ‖)
  have hexp : ∀ C : ℝ, Tendsto (fun x : ℝ ↦ Real.exp (-ζ.im * x) * C) atTop (𝓝 0) := fun C ↦ by
    simpa [neg_mul] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -ζ.im < 0))).mul_const C
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hx ↦ norm_halfLineJost_le_exp hV hζ hx) (hexp E)),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hexp ((‖ζ‖ + tailL1 V 0) * E)))⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have h1 : ‖I * ζ * halfLineJost V ζ x‖ ≤ Real.exp (-ζ.im * x) * (‖ζ‖ * E) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    linarith [mul_le_mul_of_nonneg_left (norm_halfLineJost_le_exp hV hζ hx) (norm_nonneg ζ)]
  have h2 : ‖halfLineJostDeriv V ζ x - I * ζ * halfLineJost V ζ x‖ ≤
      Real.exp (-ζ.im * x) * (tailL1 V 0 * E) :=
    (norm_halfLineJostDeriv_sub_free_le hV hζ hx).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul (tailL1_antitone hV le_rfl hx)
        (Real.exp_le_exp.mpr (tailL1_div_le hV hζ (norm_zeta_pos hζ) le_rfl hx))
        (Real.exp_nonneg _) (tailL1_nonneg V 0)) (Real.exp_nonneg _)).trans (le_of_eq (by ring)))
  linarith [norm_le_insert' (halfLineJostDeriv V ζ x) (I * ζ * halfLineJost V ζ x)]
/-- Wronskian square-integral identity for the half-line Jost solution of any `L^1` potential. -/
theorem integral_Ioi_halfLineJost_sq (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    ∫ x in Ioi (0 : ℝ), halfLineJost V ζ x ^ 2 =
      (halfLineJost V ζ 0 * deriv (fun z ↦ halfLineJostDeriv V z 0) ζ -
        halfLineJostDeriv V ζ 0 * deriv (fun z ↦ halfLineJost V z 0) ζ) / (2 * ζ) := by
  have hpair : ∀ z : ℂ, 0 < z.im →
      (z ^ 2 - ζ ^ 2) * (∫ t in Ioi (0 : ℝ), halfLineJost V z t * halfLineJost V ζ t) =
        halfLineJostDeriv V z 0 * halfLineJost V ζ 0 -
          halfLineJost V z 0 * halfLineJostDeriv V ζ 0 := fun z hz ↦ by
    have ⟨htz, htz'⟩ := tendsto_halfLineJost_and_deriv_atTop hV hz
    have ⟨htζ, htζ'⟩ := tendsto_halfLineJost_and_deriv_atTop hV hζ
    have hlim := tendsto_nhds_unique (((intervalIntegral_tendsto_integral_Ioi 0
      (show IntegrableOn (fun t : ℝ ↦ halfLineJost V z t * halfLineJost V ζ t) (Ioi 0) volume from
        ((integrableOn_exp_mul_Ioi (a := -(z.im + ζ.im)) (by linarith) 0).mul_const
          (Real.exp (tailL1 V 0 / ‖z‖) * Real.exp (tailL1 V 0 / ‖ζ‖))).mono'
          (((continuousOn_halfLineJost hV hz).mono Ioi_subset_Ici_self).mul
            ((continuousOn_halfLineJost hV hζ).mono Ioi_subset_Ici_self)
            |>.aestronglyMeasurable measurableSet_Ioi) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [norm_mul]; exact (mul_le_mul (norm_halfLineJost_le_exp hV hz ht.le)
              (norm_halfLineJost_le_exp hV hζ ht.le) (norm_nonneg _) (by positivity)).trans
              (le_of_eq (by
                rw [show -(z.im + ζ.im) * t = (-z.im * t) + (-ζ.im * t) by ring, Real.exp_add]
                ring))))
      tendsto_id).const_mul _).congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦
        (wronskian_schrodinger_sub hV hR (continuousOn_halfLineJost hV hz)
          (continuousOn_halfLineJostDeriv hV hz) (continuousOn_halfLineJost hV hζ)
          (continuousOn_halfLineJostDeriv hV hζ)
          (fun _ hy ↦ halfLineJost_sub_eq_integral hV hz le_rfl hy)
          (fun _ hy ↦ halfLineJostDeriv_sub_eq_integral hV hz le_rfl hy)
          (fun _ hy ↦ halfLineJost_sub_eq_integral hV hζ le_rfl hy)
          (fun _ hy ↦ halfLineJostDeriv_sub_eq_integral hV hζ le_rfl hy)).symm))
      ((show Tendsto (wronskian (halfLineJost V z) (halfLineJostDeriv V z)
          (halfLineJost V ζ) (halfLineJostDeriv V ζ)) atTop (𝓝 0) by
        simpa only [mul_zero, sub_self] using ((htz.mul htζ').sub (htz'.mul htζ)).congr
          fun R ↦ (wronskian_apply _ _ _ _ R).symm).sub_const _)
    rw [zero_sub, wronskian_apply] at hlim; linear_combination hlim
  have ⟨hsub, him, hnge⟩ := uhp_ball_bounds hζ; set E := Real.exp (tailL1 V 0 / (ζ.im / 2))
  have hball : Metric.ball ζ (2 * (ζ.im / 4)) ∈ 𝓝[≠] ζ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds ζ (by positivity))
  have hbd_ball : ∀ w ∈ Metric.ball ζ (2 * (ζ.im / 4)), ∀ t : ℝ, 0 ≤ t →
      ‖halfLineJost V w t‖ ≤ Real.exp (-(ζ.im / 2) * t) * E := fun w hw t ht ↦
    (norm_halfLineJost_le hV (hsub hw) ht).trans (mul_le_mul
      (Real.exp_le_exp.mpr (by nlinarith [him w hw]))
      (Real.exp_le_exp.mpr (tailL1_div_le hV (hsub hw) (by positivity) (hnge w hw) ht))
      (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hlhs : Tendsto (fun z : ℂ ↦ (z + ζ) * ∫ t in Ioi (0 : ℝ),
      halfLineJost V z t * halfLineJost V ζ t) (𝓝[≠] ζ)
      (𝓝 ((2 * ζ) * ∫ t in Ioi (0 : ℝ), halfLineJost V ζ t ^ 2)) := by
    simpa [two_mul] using ((continuousAt_id.add continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds).mul (tendsto_integral_filter_of_dominated_convergence _
        (Filter.eventually_of_mem hball fun z hz ↦
          (((continuousOn_halfLineJost hV (hsub hz)).mono Ioi_subset_Ici_self).mul
            ((continuousOn_halfLineJost hV hζ).mono Ioi_subset_Ici_self))
            |>.aestronglyMeasurable measurableSet_Ioi)
        (Filter.eventually_of_mem hball fun z hz ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          simp only [Pi.mul_apply, norm_mul]; exact (mul_le_mul (hbd_ball z hz t ht.le)
            (hbd_ball ζ (Metric.mem_ball_self (by positivity)) t ht.le)
            (norm_nonneg _) (by positivity)).trans (le_of_eq (by
              rw [show -ζ.im * t = -(ζ.im / 2) * t + -(ζ.im / 2) * t by ring, Real.exp_add]; ring)))
        ((integrableOn_exp_mul_Ioi (a := -ζ.im) (by linarith) 0).mul_const (E * E))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [sq]; exact ((((differentiableOn_halfLineJost hV ht.le).differentiableAt
              (isOpen_upperHalfPlane.mem_nhds hζ)).continuousAt.tendsto).mono_left
                nhdsWithin_le_nhds).mul_const (halfLineJost V ζ t)))
  refine eq_div_of_mul_eq (mul_ne_zero two_ne_zero (zeta_ne_zero hζ)) ?_
  rw [mul_comm]; refine tendsto_nhds_unique (hlhs.congr' ?_) (by
    simpa only [slope_def_field, smul_eq_mul, div_eq_inv_mul, mul_comm (halfLineJost V ζ 0),
      mul_comm (halfLineJostDeriv V ζ 0)] using
      ((((differentiableOn_halfLineJostDeriv hV le_rfl).differentiableAt
        (isOpen_upperHalfPlane.mem_nhds hζ)).hasDerivAt.tendsto_slope).mul_const _).sub
      ((((differentiableOn_halfLineJost hV le_rfl).differentiableAt
        (isOpen_upperHalfPlane.mem_nhds hζ)).hasDerivAt.tendsto_slope).mul_const _))
  filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlane.mem_nhds hζ),
    self_mem_nhdsWithin] with z hz hne
  have hp := hpair z hz; rw [show z ^ 2 - ζ ^ 2 = (z - ζ) * (z + ζ) by ring, mul_assoc] at hp
  have hdiv := congrArg ((z - ζ)⁻¹ * ·) hp
  rw [inv_mul_cancel_left₀ (sub_ne_zero.mpr hne)] at hdiv; rw [hdiv]; ring

/-! ### Regular Half-Line Solution `halfLineReg` and Wronskian Identity -/

/-- The `n`-th Volterra/Neumann iterate of the regular half-line solution `\phi(x, \zeta)`. -/
noncomputable def regTerm (V : ℝ → ℝ) (ζ : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun x ↦ freeRegular ζ x
  | n + 1 => fun x ↦ ∫ t in (0 : ℝ)..x, freeRegular ζ (x - t) * (V t : ℂ) * regTerm V ζ n t
@[simp] theorem regTerm_zero (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    regTerm V ζ 0 x = freeRegular ζ x := by rw [regTerm]
theorem regTerm_succ (V : ℝ → ℝ) (ζ : ℂ) (n : ℕ) (x : ℝ) : regTerm V ζ (n + 1) x =
    ∫ t in (0 : ℝ)..x, freeRegular ζ (x - t) * (V t : ℂ) * regTerm V ζ n t := by rw [regTerm]
private lemma continuousOn_intervalIntegral_Ici {f : ℝ → ℂ}
    (hf : ∀ R : ℝ, 0 ≤ R → IntegrableOn f (Ioc (0 : ℝ) R) volume) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) (Ici (0 : ℝ)) := fun x hx ↦
  ((intervalIntegral.continuousOn_primitive (μ := volume) (f := f) (a := (0 : ℝ)) (b := x + 1)
    (by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hf (x + 1) (by linarith [mem_Ici.mp hx])))
    |>.congr (fun _ hy ↦ intervalIntegral.integral_of_le hy.1) x ⟨hx, by linarith⟩)
    |>.mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (by linarith))) fun _ h ↦ ⟨h.1, h.2.le⟩)
private lemma integrableOn_trig_mul {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : IntegrableOn g (Ioc (0 : ℝ) R) volume) (f : ℝ → ℂ) (hf : Continuous f) :
    IntegrableOn (fun t : ℝ ↦ f t * g t) (Ioc (0 : ℝ) R) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
    (intervalIntegrable_cont_mul_integrableOn hR hf.continuousOn hg)
private lemma integral_freeRegular_split {g : ℝ → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hg : IntegrableOn g (Ioc (0 : ℝ) x) volume) :
    (∫ t in (0 : ℝ)..x, freeRegular ζ (x - t) * g t) =
      (Complex.sin (ζ * (x : ℂ)) / ζ) * (∫ t in (0 : ℝ)..x, Complex.cos (ζ * (t : ℂ)) * g t) -
      (Complex.cos (ζ * (x : ℂ)) / ζ) * (∫ t in (0 : ℝ)..x, Complex.sin (ζ * (t : ℂ)) * g t) := by
  simp_rw [show ∀ t : ℝ, freeRegular ζ (x - t) * g t =
    (Complex.sin (ζ * (x : ℂ)) / ζ) * (Complex.cos (ζ * (t : ℂ)) * g t) -
    (Complex.cos (ζ * (x : ℂ)) / ζ) * (Complex.sin (ζ * (t : ℂ)) * g t) from fun t ↦ by
      rw [freeRegular_def, show ζ * ((x - t : ℝ) : ℂ) = ζ * (x : ℂ) - ζ * (t : ℂ) by
        push_cast; ring, Complex.sin_sub]; ring]
  rw [intervalIntegral.integral_sub
      ((intervalIntegrable_cont_mul_integrableOn hx (by fun_prop) hg).const_mul _)
      ((intervalIntegrable_cont_mul_integrableOn hx (by fun_prop) hg).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
private lemma integral_Ioc_abs_le_tailL1 (hV : IsL1Potential V) (x : ℝ) :
    (∫ t in Ioc (0 : ℝ) x, |V t|) ≤ tailL1 V 0 := by
  rw [tailL1_def]; exact setIntegral_mono_set (integrableOn_abs_of_isL1 hV)
    (ae_of_all _ fun _ ↦ abs_nonneg _) (Filter.Eventually.of_forall fun _ h ↦ Ioc_subset_Ioi_self h)
private lemma continuousOn_regTerm_and_bound (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    ∀ n : ℕ, ContinuousOn (regTerm V ζ n) (Ici (0 : ℝ)) ∧
      ∀ x : ℝ, 0 ≤ x → ‖regTerm V ζ n x‖ ≤ (Real.exp (ζ.im * x) / ‖ζ‖) *
        ((∫ t in Ioc (0 : ℝ) x, |V t|) / ‖ζ‖) ^ n / (n.factorial : ℝ) := by
  have hζpos := norm_zeta_pos hζ; have hV_abs := integrableOn_abs_of_isL1 hV
  intro n; induction n with
  | zero => exact ⟨((by fun_prop : Continuous fun x : ℝ ↦ Complex.sin (ζ * (x : ℂ)) / ζ)
      |>.continuousOn).congr fun x _ ↦ by rw [regTerm_zero, freeRegular_def],
      fun x hx ↦ by simpa [regTerm_zero] using norm_freeRegular_le hζ hx⟩
  | succ n ih =>
    rcases ih with ⟨hcont_n, hbd_n⟩
    have hg_int := fun R hR ↦ integrableOn_V_mul_cont hV hcont_n (R := R) hR
    refine ⟨(((by fun_prop : ContinuousOn (fun x : ℝ ↦ Complex.sin (ζ * (x : ℂ)) / ζ) _).mul
          (continuousOn_intervalIntegral_Ici fun R hR ↦ integrableOn_trig_mul hR (hg_int R hR)
            (fun t : ℝ ↦ Complex.cos (ζ * (t : ℂ))) (by fun_prop))).sub
        ((by fun_prop : ContinuousOn (fun x : ℝ ↦ Complex.cos (ζ * (x : ℂ)) / ζ) _).mul
          (continuousOn_intervalIntegral_Ici fun R hR ↦ integrableOn_trig_mul hR (hg_int R hR)
            (fun t : ℝ ↦ Complex.sin (ζ * (t : ℂ))) (by fun_prop)))).congr fun x hx ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply, regTerm_succ]
      rw [show (fun t : ℝ ↦ freeRegular ζ (x - t) * (V t : ℂ) * regTerm V ζ n t) =
          fun t : ℝ ↦ freeRegular ζ (x - t) * ((V t : ℂ) * regTerm V ζ n t) from
            funext fun _ ↦ by ring, integral_freeRegular_split hx (hg_int x hx)], fun x hx ↦ ?_⟩
    rw [regTerm_succ, intervalIntegral.integral_of_le hx]
    set C := (Real.exp (ζ.im * x) / ‖ζ‖) / (‖ζ‖ ^ (n + 1) * (n.factorial : ℝ))
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _)
      (show IntegrableOn (fun t : ℝ ↦ C * (|V t| * (∫ s in Ioc (0 : ℝ) t, |V s|) ^ n))
          (Ioc 0 x) volume from
        (((hV_abs.mono_set Ioc_subset_Ioi_self).mul_const (tailL1 V 0 ^ n)).const_mul C).mono'
          (((hV_abs.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable.mul
            ((((intervalIntegral.continuousOn_primitive (μ := volume) (f := fun s ↦ |V s|)
              (a := 0) (b := x) (by rw [integrableOn_Icc_iff_integrableOn_Ioc]
                                    exact hV_abs.mono_set Ioc_subset_Ioi_self)).mono
                Ioc_subset_Icc_self).pow n).aestronglyMeasurable measurableSet_Ioc)).const_mul C)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
              have hnn : 0 ≤ ∫ s in Ioc (0 : ℝ) t, |V s| := integral_nonneg fun _ ↦ abs_nonneg _
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hnn (integral_Ioc_abs_le_tailL1 hV t) n) (abs_nonneg _))
                (by positivity))) ?_).trans ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (norm_freeRegular_le hζ (sub_nonneg.mpr ht.2))
        (abs_nonneg (V t))) (hbd_n t ht.1.le) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      simp only [C]; rw [div_pow, pow_succ]; field_simp [hζpos.ne', hnf]
      rw [show ζ.im * x = ζ.im * (x - t) + ζ.im * t by ring, Real.exp_add]; ring
    · rw [integral_const_mul, simplex_integral_Ioc hV_abs n hx, Nat.factorial_succ, Nat.cast_mul,
        div_pow]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      exact le_of_eq (by simp only [C]; field_simp [hζpos.ne', hnf, hn1])
theorem norm_regTerm_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖regTerm V ζ n x‖ ≤ (Real.exp (ζ.im * x) / ‖ζ‖) *
      ((∫ t in Ioc (0 : ℝ) x, |V t|) / ‖ζ‖) ^ n / (n.factorial : ℝ) :=
  (continuousOn_regTerm_and_bound hV hζ n).2 x hx
/-- The regular half-line solution `\phi(x, \zeta) = \sum_{n=0}^\infty \phi_n(x, \zeta)`. -/
noncomputable def halfLineReg (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) : ℂ := ∑' n, regTerm V ζ n x
theorem halfLineReg_def (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    halfLineReg V ζ x = ∑' n, regTerm V ζ n x := by rw [halfLineReg]
/-- Spatial derivative `\phi'(x, \zeta)` of the regular half-line solution. -/
noncomputable def halfLineRegDeriv (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  Complex.cos (ζ * (x : ℂ)) +
    ∫ t in (0 : ℝ)..x, Complex.cos (ζ * ((x : ℂ) - t)) * (V t : ℂ) * halfLineReg V ζ t
theorem halfLineRegDeriv_def (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) :
    halfLineRegDeriv V ζ x = Complex.cos (ζ * (x : ℂ)) +
      ∫ t in (0 : ℝ)..x, Complex.cos (ζ * ((x : ℂ) - t)) * (V t : ℂ) * halfLineReg V ζ t := by
  rw [halfLineRegDeriv]
theorem halfLineReg_zero (V : ℝ → ℝ) (ζ : ℂ) : halfLineReg V ζ 0 = 0 := by
  rw [halfLineReg_def, show (fun n ↦ regTerm V ζ n 0) = fun _ ↦ 0 from
    funext fun n ↦ by cases n <;> simp [regTerm_zero, regTerm_succ, freeRegular_def], tsum_zero]
theorem halfLineRegDeriv_zero (V : ℝ → ℝ) (ζ : ℂ) :
    halfLineRegDeriv V ζ 0 = 1 := by simp [halfLineRegDeriv_def]
theorem halfLineReg_zero_pot (ζ : ℂ) (x : ℝ) : halfLineReg 0 ζ x = freeRegular ζ x := by
  rw [halfLineReg_def, tsum_eq_single 0 (fun n hn ↦ by cases n with
    | zero => exact absurd rfl hn | succ n => simp [regTerm_succ]), regTerm_zero]
private lemma norm_regTerm_le_tail (hV : IsL1Potential V) (hζ : 0 < ζ.im) (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) : ‖regTerm V ζ n x‖ ≤
      (Real.exp (ζ.im * x) / ‖ζ‖) * ((tailL1 V 0 / ‖ζ‖) ^ n / (n.factorial : ℝ)) := by
  have hζpos := norm_zeta_pos hζ; rw [← mul_div_assoc]
  exact (norm_regTerm_le hV hζ n hx).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hζpos.le)
      (div_le_div_of_nonneg_right (integral_Ioc_abs_le_tailL1 hV x) hζpos.le) n)
    (by positivity)) (Nat.cast_nonneg _))
theorem norm_halfLineReg_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    ‖halfLineReg V ζ x‖ ≤ (Real.exp (ζ.im * x) / ‖ζ‖) * Real.exp (tailL1 V 0 / ‖ζ‖) := by
  rw [halfLineReg_def]; exact tsum_of_norm_bounded ((hasSum_pow_div_factorial _).mul_left _)
    fun n ↦ norm_regTerm_le_tail hV hζ n hx
theorem continuousOn_halfLineReg (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    ContinuousOn (halfLineReg V ζ) (Ici (0 : ℝ)) := fun x hx ↦
  ((continuousOn_tsum (fun n ↦ (continuousOn_regTerm_and_bound hV hζ n).1.mono
      (Icc_zero_subset_Ici (R := x + 1)))
    ((Real.summable_pow_div_factorial (tailL1 V 0 / ‖ζ‖)).mul_left
      (Real.exp (ζ.im * (x + 1)) / ‖ζ‖))
    fun n _ ht ↦ (norm_regTerm_le_tail hV hζ n ht.1).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
        (norm_zeta_pos hζ).le) (by positivity [tailL1_nonneg V 0]))).congr
    (fun t _ ↦ halfLineReg_def V ζ t) x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (by linarith)))
      fun _ h ↦ ⟨h.1, h.2.le⟩)
private lemma halfLineRegDeriv_eq_split (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ}
    (hx : 0 ≤ x) : halfLineRegDeriv V ζ x = Complex.cos (ζ * (x : ℂ)) +
      (Complex.cos (ζ * (x : ℂ)) *
        (∫ t in (0 : ℝ)..x, Complex.cos (ζ * (t : ℂ)) * ((V t : ℂ) * halfLineReg V ζ t)) +
      Complex.sin (ζ * (x : ℂ)) *
        (∫ t in (0 : ℝ)..x, Complex.sin (ζ * (t : ℂ)) * ((V t : ℂ) * halfLineReg V ζ t))) := by
  have hg := integrableOn_V_mul_cont hV (continuousOn_halfLineReg hV hζ) hx
  rw [halfLineRegDeriv_def]; congr 1
  simp_rw [show ∀ t : ℝ, Complex.cos (ζ * ((x : ℂ) - t)) * (V t : ℂ) * halfLineReg V ζ t =
    Complex.cos (ζ * (x : ℂ)) * (Complex.cos (ζ * (t : ℂ)) * ((V t : ℂ) * halfLineReg V ζ t)) +
    Complex.sin (ζ * (x : ℂ)) * (Complex.sin (ζ * (t : ℂ)) * ((V t : ℂ) * halfLineReg V ζ t)) from
    fun t ↦ by
      rw [show ζ * ((x : ℂ) - t) = ζ * (x : ℂ) - ζ * (t : ℂ) by ring, Complex.cos_sub]; ring]
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_cont_mul_integrableOn hx (by fun_prop) hg).const_mul _)
      ((intervalIntegrable_cont_mul_integrableOn hx (by fun_prop) hg).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
theorem continuousOn_halfLineRegDeriv (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    ContinuousOn (halfLineRegDeriv V ζ) (Ici (0 : ℝ)) := by
  have hg := fun R hR ↦ integrableOn_V_mul_cont hV (continuousOn_halfLineReg hV hζ) (R := R) hR
  exact ((by fun_prop : ContinuousOn (fun x : ℝ ↦ Complex.cos (ζ * (x : ℂ))) _).add
    (((by fun_prop : ContinuousOn (fun x : ℝ ↦ Complex.cos (ζ * (x : ℂ))) _).mul
      (continuousOn_intervalIntegral_Ici fun R hR ↦ integrableOn_trig_mul hR (hg R hR)
        (fun t : ℝ ↦ Complex.cos (ζ * (t : ℂ))) (by fun_prop))).add
    ((by fun_prop : ContinuousOn (fun x : ℝ ↦ Complex.sin (ζ * (x : ℂ))) _).mul
      (continuousOn_intervalIntegral_Ici fun R hR ↦ integrableOn_trig_mul hR (hg R hR)
        (fun t : ℝ ↦ Complex.sin (ζ * (t : ℂ))) (by fun_prop))))).congr
    fun _ hx ↦ halfLineRegDeriv_eq_split hV hζ hx
private lemma halfLineReg_eq_split (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    halfLineReg V ζ x = Complex.sin (ζ * (x : ℂ)) / ζ +
      ((Complex.sin (ζ * (x : ℂ)) / ζ) *
        (∫ t in (0 : ℝ)..x, Complex.cos (ζ * (t : ℂ)) * ((V t : ℂ) * halfLineReg V ζ t)) +
       (-(Complex.cos (ζ * (x : ℂ)) / ζ)) *
        ∫ t in (0 : ℝ)..x, Complex.sin (ζ * (t : ℂ)) * ((V t : ℂ) * halfLineReg V ζ t)) := by
  have hvolt : halfLineReg V ζ x = freeRegular ζ x +
      ∫ t in (0 : ℝ)..x, freeRegular ζ (x - t) * (V t : ℂ) * halfLineReg V ζ t := by
    rw [halfLineReg_def, (Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _)
      fun n ↦ norm_regTerm_le_tail hV hζ n hx).tsum_eq_zero_add, regTerm_zero]; congr 1
    simp_rw [regTerm_succ, intervalIntegral.integral_of_le hx]
    have hfc : ContinuousOn (fun t : ℝ ↦ freeRegular ζ (x - t)) (Icc 0 x) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.sin (ζ * ((x - t : ℝ) : ℂ)) / ζ).continuousOn)
        |>.congr fun t _ ↦ freeRegular_def ζ (x - t)
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm (fun n ↦
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
        (intervalIntegrable_cont_mul_integrableOn hx hfc (integrableOn_V_mul_cont hV
          (continuousOn_regTerm_and_bound hV hζ n).1 hx))).congr_fun
        (fun _ _ ↦ by ring) measurableSet_Ioc)
      (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (((integrableOn_abs_of_isL1 hV).mono_set Ioc_subset_Ioi_self).mul_const
            ((Real.exp (ζ.im * x) / ‖ζ‖ ^ 2) * ((tailL1 V 0 / ‖ζ‖) ^ n / (n.factorial : ℝ)))) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right
            (norm_freeRegular_le hζ (sub_nonneg.mpr ht.2)) (abs_nonneg (V t)))
            (norm_regTerm_le_tail hV hζ n ht.1.le) (norm_nonneg _) (by positivity)).trans
            (le_of_eq (by
              rw [show ζ.im * x = ζ.im * (x - t) + ζ.im * t by ring, Real.exp_add]; ring)))).trans
          (by rw [integral_mul_const]; exact (mul_le_mul_of_nonneg_right
                (integral_Ioc_abs_le_tailL1 hV x) (by positivity [tailL1_nonneg V 0])).trans
                (le_of_eq (by ring))))
        ((Real.summable_pow_div_factorial (tailL1 V 0 / ‖ζ‖)).mul_left
          ((Real.exp (ζ.im * x) / ‖ζ‖ ^ 2) * tailL1 V 0)))]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [halfLineReg_def, ← tsum_mul_left]
  rw [hvolt, freeRegular_def, show (fun t : ℝ ↦ freeRegular ζ (x - t) * (V t : ℂ) *
      halfLineReg V ζ t) = fun t : ℝ ↦ freeRegular ζ (x - t) * ((V t : ℂ) * halfLineReg V ζ t) from
      funext fun _ ↦ by ring, integral_freeRegular_split hx
        (integrableOn_V_mul_cont hV (continuousOn_halfLineReg hV hζ) hx)]; ring
private lemma ibp_prefix_triple {f₀ f₀' f₁ f₁' f₂ f₂' g₁ g₂ : ℝ → ℂ}
    (hf₀ : ∀ t, HasDerivAt f₀ (f₀' t) t) (hf₀' : Continuous f₀')
    (hf₁ : ∀ t, HasDerivAt f₁ (f₁' t) t) (hf₁c : Continuous f₁) (hf₁' : Continuous f₁')
    (hf₂ : ∀ t, HasDerivAt f₂ (f₂' t) t) (hf₂c : Continuous f₂) (hf₂' : Continuous f₂')
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hg₁ : IntegrableOn g₁ (Ioc (0 : ℝ) y) volume) (hg₂ : IntegrableOn g₂ (Ioc (0 : ℝ) y) volume) :
    (f₀ y + (f₁ y * (∫ t in (0 : ℝ)..y, g₁ t) + f₂ y * ∫ t in (0 : ℝ)..y, g₂ t)) -
    (f₀ x + (f₁ x * (∫ t in (0 : ℝ)..x, g₁ t) + f₂ x * ∫ t in (0 : ℝ)..x, g₂ t)) =
    ∫ t in x..y, (f₀' t + ((f₁' t * (∫ u in (0 : ℝ)..t, g₁ u) + f₁ t * g₁ t) +
      (f₂' t * (∫ u in (0 : ℝ)..t, g₂ u) + f₂ t * g₂ t))) := by
  have hibp : ∀ {h h' g : ℝ → ℂ}, (∀ t, HasDerivAt h (h' t) t) → Continuous h' →
      IntegrableOn g (Ioc 0 y) volume →
      h y * (∫ t in (0 : ℝ)..y, g t) - h x * (∫ t in (0 : ℝ)..x, g t) =
        ∫ t in x..y, (h' t * (∫ u in (0 : ℝ)..t, g u) + h t * g t) := fun {h h' g} hh hh' hg ↦
    caratheodory_ibp hxy (u := h) (u' := h') (v' := fun t ↦ ∫ u in (0 : ℝ)..t, g u) (g := g)
      hh'.integrableOn_Ioc (hg.mono_set (Ioc_subset_Ioc_left hx))
      (fun _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hh u)
        (hh'.intervalIntegrable _ _)).symm) fun t ht ↦ by
      rw [intervalIntegral.integral_of_le (le_trans hx ht.1), intervalIntegral.integral_of_le hx,
        intervalIntegral.integral_of_le ht.1, ← Ioc_union_Ioc_eq_Ioc hx ht.1, setIntegral_union
        (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 x) (h2 : _ ∈ Ioc x t) ↦ not_lt_of_ge h1.2 h2.1)
        measurableSet_Ioc (hg.mono_set (Ioc_subset_Ioc_right hxy))
        (hg.mono_set (Ioc_subset_Ioc hx ht.2))]; ring
  have hint : ∀ {h h' g : ℝ → ℂ}, Continuous h → Continuous h' → IntegrableOn g (Ioc 0 y) volume →
      IntervalIntegrable (fun t ↦ h' t * (∫ u in (0 : ℝ)..t, g u) + h t * g t) volume x y :=
    fun {h h' g} hh hh' hg ↦ ((hh'.continuousOn.mul (((intervalIntegral.continuousOn_primitive
      (μ := volume) (f := g) (a := 0) (b := y) (by rwa [integrableOn_Icc_iff_integrableOn_Ioc]))
      |>.mono (Icc_subset_Icc_left hx)).congr fun _ ht ↦
        intervalIntegral.integral_of_le (le_trans hx ht.1))).intervalIntegrable_of_Icc hxy).add
      (intervalIntegrable_cont_mul_integrableOn hxy hh.continuousOn
        (hg.mono_set (Ioc_subset_Ioc_left hx)))
  rw [show ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℂ, (a₀ + (a₁ + a₂)) - (b₀ + (b₁ + b₂)) =
      (a₀ - b₀) + ((a₁ - b₁) + (a₂ - b₂)) from fun _ _ _ _ _ _ ↦ by ring,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf₀ s)
      (hf₀'.intervalIntegrable _ _), hibp hf₁ hf₁' hg₁, hibp hf₂ hf₂' hg₂,
    ← intervalIntegral.integral_add (hint hf₁c hf₁' hg₁) (hint hf₂c hf₂' hg₂),
    ← intervalIntegral.integral_add (hf₀'.intervalIntegrable _ _)
      ((hint hf₁c hf₁' hg₁).add (hint hf₂c hf₂' hg₂))]
private lemma hasDerivAt_trig_mul (ζ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (ζ * (s : ℂ))) (ζ * Complex.cos (ζ * (t : ℂ))) t ∧
    HasDerivAt (fun s : ℝ ↦ Complex.cos (ζ * (s : ℂ))) (-ζ * Complex.sin (ζ * (t : ℂ))) t :=
  ⟨((Complex.hasDerivAt_sin _).comp t ((Complex.ofRealCLM.hasDerivAt).const_mul ζ)).congr_deriv
      (by simp [Complex.ofRealCLM_apply]; ring),
   ((Complex.hasDerivAt_cos _).comp t ((Complex.ofRealCLM.hasDerivAt).const_mul ζ)).congr_deriv
      (by simp [Complex.ofRealCLM_apply]; ring)⟩
private lemma halfLineReg_sub_eq_integral (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    halfLineReg V ζ y - halfLineReg V ζ x = ∫ t in x..y, halfLineRegDeriv V ζ t := by
  have hy := le_trans hx hxy
  have hg := integrableOn_V_mul_cont hV (continuousOn_halfLineReg hV hζ) hy
  have hdsin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.sin (ζ * (s : ℂ)) / ζ)
      (Complex.cos (ζ * (t : ℂ))) t := fun t ↦
    ((hasDerivAt_trig_mul ζ t).1.div_const ζ).congr_deriv (by field_simp [zeta_ne_zero hζ])
  have hdcos : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(Complex.cos (ζ * (s : ℂ)) / ζ))
      (Complex.sin (ζ * (t : ℂ))) t := fun t ↦
    ((hasDerivAt_trig_mul ζ t).2.div_const ζ).neg.congr_deriv (by field_simp [zeta_ne_zero hζ])
  rw [halfLineReg_eq_split hV hζ hy, halfLineReg_eq_split hV hζ hx,
    ibp_prefix_triple hdsin (by fun_prop) hdsin (by fun_prop) (by fun_prop) hdcos (by fun_prop)
      (by fun_prop) hx hxy (integrableOn_trig_mul hy hg _ (by fun_prop))
      (integrableOn_trig_mul hy hg _ (by fun_prop))]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hxy] at ht; rw [halfLineRegDeriv_eq_split hV hζ (le_trans hx ht.1)]; ring
theorem hasDerivWithinAt_halfLineReg (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (halfLineReg V ζ) (halfLineRegDeriv V ζ x) (Ici (0 : ℝ)) x :=
  hasDerivWithinAt_of_eq_add_integral (continuousOn_halfLineRegDeriv hV hζ)
    (fun _ hy ↦ halfLineReg_sub_eq_integral hV hζ le_rfl hy) hx
/-- Carathéodory second-order Schrödinger ODE for `halfLineReg V ζ` on `[0, \infty)`. -/
theorem halfLineRegDeriv_sub_eq_integral (hV : IsL1Potential V) (hζ : 0 < ζ.im) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : halfLineRegDeriv V ζ b - halfLineRegDeriv V ζ a =
      ∫ t in a..b, ((V t : ℂ) - ζ ^ 2) * halfLineReg V ζ t := by
  suffices hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → halfLineRegDeriv V ζ y - halfLineRegDeriv V ζ x =
      ∫ t in x..y, ((V t : ℂ) - ζ ^ 2) * halfLineReg V ζ t by
    rcases le_total a b with hab | hba
    · exact hle ha hab
    · rw [intervalIntegral.integral_symm, ← hle hb hba]; ring
  intro x y hx hxy; have hy := le_trans hx hxy
  have hg := integrableOn_V_mul_cont hV (continuousOn_halfLineReg hV hζ) hy
  rw [halfLineRegDeriv_eq_split hV hζ hy, halfLineRegDeriv_eq_split hV hζ hx,
    ibp_prefix_triple (fun t ↦ (hasDerivAt_trig_mul ζ t).2) (by fun_prop)
      (fun t ↦ (hasDerivAt_trig_mul ζ t).2) (by fun_prop) (by fun_prop)
      (fun t ↦ (hasDerivAt_trig_mul ζ t).1) (by fun_prop) (by fun_prop) hx hxy
      (integrableOn_trig_mul hy hg _ (by fun_prop)) (integrableOn_trig_mul hy hg _ (by fun_prop))]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hxy] at ht
  have hmul : ζ ^ 2 * halfLineReg V ζ t = ζ * Complex.sin (ζ * (t : ℂ)) +
      ζ * Complex.sin (ζ * (t : ℂ)) *
        (∫ s in (0 : ℝ)..t, Complex.cos (ζ * (s : ℂ)) * ((V s : ℂ) * halfLineReg V ζ s)) -
      ζ * Complex.cos (ζ * (t : ℂ)) *
        (∫ s in (0 : ℝ)..t, Complex.sin (ζ * (s : ℂ)) * ((V s : ℂ) * halfLineReg V ζ s)) := by
    rw [halfLineReg_eq_split hV hζ (le_trans hx ht.1)]; field_simp [zeta_ne_zero hζ]; ring
  linear_combination ((V t : ℂ) * halfLineReg V ζ t) * Complex.cos_sq_add_sin_sq (ζ * (t : ℂ)) +
    hmul
/-- Constant Wronskian `W(\theta, \phi)(x) = \theta(0, \zeta)` on `[0, \infty)`. -/
theorem wronskian_halfLineJost_halfLineReg_eq (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x : ℝ}
    (hx : 0 ≤ x) : wronskian (halfLineJost V ζ) (halfLineJostDeriv V ζ)
      (halfLineReg V ζ) (halfLineRegDeriv V ζ) x = halfLineJost V ζ 0 := by
  have hw := wronskian_schrodinger_sub hV hx (continuousOn_halfLineJost hV hζ)
    (continuousOn_halfLineJostDeriv hV hζ) (continuousOn_halfLineReg hV hζ)
    (continuousOn_halfLineRegDeriv hV hζ) (fun _ hy ↦ halfLineJost_sub_eq_integral hV hζ le_rfl hy)
    (fun _ hy ↦ halfLineJostDeriv_sub_eq_integral hV hζ le_rfl hy)
    (fun _ hy ↦ halfLineReg_sub_eq_integral hV hζ le_rfl hy)
    (fun _ hy ↦ halfLineRegDeriv_sub_eq_integral hV hζ le_rfl hy)
  simp only [sub_self, zero_mul, wronskian_apply, halfLineReg_zero, halfLineRegDeriv_zero,
    mul_one, mul_zero, sub_zero] at hw
  rw [wronskian_apply]; linear_combination hw
/-- Off-diagonal Green-kernel bound on `\|\phi(x,\zeta)\theta(y,\zeta)\|` for `0 \le x \le y`. -/
theorem norm_halfLineReg_mul_halfLineJost_le (hV : IsL1Potential V) (hζ : 0 < ζ.im) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : ‖halfLineReg V ζ x * halfLineJost V ζ y‖ ≤
      (Real.exp (2 * tailL1 V 0 / ‖ζ‖) / ‖ζ‖) * Real.exp (-ζ.im * (y - x)) := by
  rw [norm_mul]; refine (mul_le_mul (norm_halfLineReg_le hV hζ hx)
    (norm_halfLineJost_le_exp hV hζ (le_trans hx hxy)) (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by rw [show -ζ.im * (y - x) = ζ.im * x + (-ζ.im * y) by ring, Real.exp_add,
      show 2 * tailL1 V 0 / ‖ζ‖ = tailL1 V 0 / ‖ζ‖ + tailL1 V 0 / ‖ζ‖ by ring, Real.exp_add]; ring))

end Papers.arxiv_2301_11388
