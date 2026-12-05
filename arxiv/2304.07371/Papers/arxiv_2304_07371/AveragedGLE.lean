module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Nonergodic Brownian
   oscillator: High-frequency response", arXiv:2304.07371 (v1),
   https://arxiv.org/abs/2304.07371, DOI: https://doi.org/10.1103/PhysRevE.107.044107. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07371.GreenHomogGLE
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier

import Papers.arxiv_2304_07371.GreenRegularity
import Papers.arxiv_2304_07371.LaplaceAndSpectral
import PaperLib.Analysis.LaplaceTransform.DampedTrigonometric
import PaperLib.Analysis.LaplaceTransform.RealUniqueness
import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaged Generalized Langevin Equation: Existence, Laplace Solution, and Uniqueness

This module proves that the convolution response (Eq. (7))
$$q(t) = \frac{F_0}{m}\int_0^t G(t - \tau)\sin(\Omega \tau)\,d\tau$$
is twice continuously differentiable, solves the deterministic averaged generalized Langevin
equation (Eq. (4)) with $q(0) = \dot{q}(0) = 0$, and satisfies exponential growth bounds
for $q$, $\dot{q}$, and $\ddot{q}$ on $[0, \infty)$. Conversely, any exponentially bounded $C^2$
solution of `SatisfiesAveragedGLE` agrees in the Laplace domain with Eq. (5) and
coincides with `avgDisplacement` on $[0, \infty)$.

## Main declarations

- `Papers.arxiv_2304_07371.avgDisplacement_satisfiesAveragedGLE`: verification that
  `avgDisplacement m ω₀ ω F₀ Ω` satisfies `SatisfiesAveragedGLE m ω₀ ω F₀ Ω` (Eq. (4)).
- `Papers.arxiv_2304_07371.avgDisplacement_exp_bounds`,
  `Papers.arxiv_2304_07371.exists_avgDisplacement_abs_le_exp`: exponential growth bounds on
  `avgDisplacement` and its first two derivatives on $[0, \infty)$.
- `Papers.arxiv_2304_07371.realLaplaceTransform_eq_responseLaplace_of_satisfiesAveragedGLE`:
  Laplace-domain solution formula Eq. (5) for any exponentially bounded solution of
  `SatisfiesAveragedGLE`.
- `Papers.arxiv_2304_07371.eqOn_Ici_avgDisplacement_of_satisfiesAveragedGLE`: uniqueness of
  exponentially bounded solutions of `SatisfiesAveragedGLE` on $[0, \infty)$.
- `Papers.arxiv_2304_07371.exists_satisfiesAveragedGLE_exp_growth`: joint non-vacuity witness
  inhabiting all hypotheses of `eqOn_Ici_avgDisplacement_of_satisfiesAveragedGLE`.

## Source correspondence

From `paper.tex` (`arXiv:2304.07371v1`, Section 2, lines 206–262):
- Eqs. (4)–(7), (9):
  `avgDisplacement_satisfiesAveragedGLE`,
  `realLaplaceTransform_eq_responseLaplace_of_satisfiesAveragedGLE`,
  `eqOn_Ici_avgDisplacement_of_satisfiesAveragedGLE`.

## Formalization Notes

None in Section 2 (`paper.tex:206-262`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_07371

/-! ### Derivatives of the average displacement and Fubini swap -/

private lemma avgDisplacement_hasDerivAt (m ω₀ ω F₀ Ω : ℝ) (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    (∀ t : ℝ, HasDerivAt (avgDisplacement m ω₀ ω F₀ Ω)
      (F₀ / m * ∫ τ in (0 : ℝ)..t, deriv (greenFn ω₀ ω) (t - τ) * Real.sin (Ω * τ)) t) ∧
    (∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦
        F₀ / m * ∫ τ in (0 : ℝ)..u, deriv (greenFn ω₀ ω) (u - τ) * Real.sin (Ω * τ))
      (F₀ / m * (Real.sin (Ω * t) +
        ∫ τ in (0 : ℝ)..t, deriv (deriv (greenFn ω₀ ω)) (t - τ) * Real.sin (Ω * τ))) t) ∧
    ContDiff ℝ 2 (avgDisplacement m ω₀ ω F₀ Ω) := by
  obtain ⟨hcd, _, _, _, _⟩ := greenFn_contDiff_and_bounds hω₀ hω
  let G := greenFn ω₀ ω
  let G' := deriv G
  let G'' := deriv G'
  have hcd1 : ContDiff ℝ 1 G' := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hcd
    exact hcd.2.2
  have hdG : ∀ u, HasDerivAt G (G' u) u := fun u ↦ (hcd.differentiable (by norm_num) u).hasDerivAt
  have hdG' : ∀ u, HasDerivAt G' (G'' u) u :=
    fun u ↦ (hcd1.differentiable (by norm_num) u).hasDerivAt
  have hG''_cont : Continuous G'' := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hcd1
    exact hcd1.2.2.continuous
  let q := avgDisplacement m ω₀ ω F₀ Ω
  let q' : ℝ → ℝ := fun t ↦ F₀ / m * ∫ τ in (0 : ℝ)..t, G' (t - τ) * Real.sin (Ω * τ)
  let q'' : ℝ → ℝ := fun t ↦
    F₀ / m * (Real.sin (Ω * t) + ∫ τ in (0 : ℝ)..t, G'' (t - τ) * Real.sin (Ω * τ))
  have hd_q : ∀ t : ℝ, HasDerivAt q (q' t) t := by
    intro t
    have h := (hasDerivAt_integral_conv hdG hcd1.continuous
      (by fun_prop : Continuous fun τ : ℝ ↦ Real.sin (Ω * τ)) t).const_mul (F₀ / m)
    have hG0 : G 0 = 0 := greenFn_zero ω₀ ω
    rw [hG0, zero_mul, zero_add] at h
    exact h
  have hd_q' : ∀ t : ℝ, HasDerivAt q' (q'' t) t := by
    intro t
    have h := (hasDerivAt_integral_conv hdG' hG''_cont
      (by fun_prop : Continuous fun τ : ℝ ↦ Real.sin (Ω * τ)) t).const_mul (F₀ / m)
    have hG'0 : G' 0 = 1 := greenFn_deriv_zero hω₀ hω
    rw [hG'0, one_mul] at h
    exact h
  have hq'_eq : deriv q = q' := funext fun t ↦ (hd_q t).deriv
  have hq''_eq' : deriv q' = q'' := funext fun t ↦ (hd_q' t).deriv
  have hq''_cont : Continuous q'' := by
    have hint_cont : Continuous fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, G'' (t - τ) * Real.sin (Ω * τ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun t τ ↦ G'' (t - τ) * Real.sin (Ω * τ))
        ((hG''_cont.comp (continuous_fst.sub continuous_snd)).mul (by fun_prop))
        continuous_id
    exact continuous_const.mul ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (Ω * t)).add
      hint_cont)
  have hcd_q : ContDiff ℝ 2 q := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd_q t).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
    rw [hq'_eq, show ((1 : ℕ∞) : WithTop ℕ∞) = (0 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd_q' t).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
    rw [hq''_eq']
    exact contDiff_zero.mpr hq''_cont
  exact ⟨hd_q, hd_q', hcd_q⟩

private lemma integral_conv_swap_dissipationKernel {ω₀ ω Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : 0 < ω) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t,
        (∫ r in (0 : ℝ)..(t - τ), dissipationKernel ω₀ (t - τ - r) * deriv (greenFn ω₀ ω) r) *
          Real.sin (Ω * τ)) =
      ∫ s in (0 : ℝ)..t, dissipationKernel ω₀ (t - s) *
        ∫ τ in (0 : ℝ)..s, deriv (greenFn ω₀ ω) (s - τ) * Real.sin (Ω * τ) := by
  obtain ⟨hcd, _, _, _, _⟩ := greenFn_contDiff_and_bounds hω₀ hω
  let G' := deriv (greenFn ω₀ ω)
  have hcd1 : ContDiff ℝ 1 G' := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hcd
    exact hcd.2.2
  have hK_cont : Continuous (dissipationKernel ω₀) := by
    rw [show dissipationKernel ω₀ = fun u ↦
        ω₀ ^ 2 / 4 * (Real.besselJ 0 (ω₀ * u) + Real.besselJ 2 (ω₀ * u)) from
      funext (dissipationKernel_def ω₀)]
    have hb0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
    have hb2 : Continuous (Real.besselJ 2) := by simpa using Real.continuous_besselJ_int 2
    fun_prop
  have hswap_nonneg : ∀ u : ℝ, 0 ≤ u →
      (∫ τ in (0 : ℝ)..u, (∫ r in (0 : ℝ)..(u - τ), dissipationKernel ω₀ (u - τ - r) * G' r) *
        Real.sin (Ω * τ)) =
      ∫ s in (0 : ℝ)..u, dissipationKernel ω₀ (u - s) *
        ∫ τ in (0 : ℝ)..s, G' (s - τ) * Real.sin (Ω * τ) := by
    intro u hu
    let Ψ : ℝ × ℝ → ℝ := fun p ↦
      indicator (Ioo 0 p.2)
        (fun τ ↦ dissipationKernel ω₀ (u - p.2) * G' (p.2 - τ) * Real.sin (Ω * τ)) p.1
    have hcont_Ψ_base : Continuous
        (fun p : ℝ × ℝ ↦ dissipationKernel ω₀ (u - p.2) * G' (p.2 - p.1) * Real.sin (Ω * p.1)) :=
      ((hK_cont.comp (by fun_prop)).mul
        (hcd1.continuous.comp (continuous_snd.sub continuous_fst))).mul (by fun_prop)
    have hΨ_meas : AEStronglyMeasurable Ψ
        ((volume.prod volume).restrict (Ioo (0 : ℝ) u ×ˢ Ioo (0 : ℝ) u)) := by
      have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_snd) |>.measurableSet
      have heq : Ψ = indicator {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}
          (fun p : ℝ × ℝ ↦
            dissipationKernel ω₀ (u - p.2) * G' (p.2 - p.1) * Real.sin (Ω * p.1)) := by
        ext p; dsimp [Ψ, indicator]; split_ifs <;> simp_all
      rw [heq]
      exact hcont_Ψ_base.aestronglyMeasurable.indicator hm
    have hΨ_int : IntegrableOn Ψ (Ioo (0 : ℝ) u ×ˢ Ioo (0 : ℝ) u) (volume.prod volume) := by
      have hint_icc : IntegrableOn
          (fun p : ℝ × ℝ ↦ dissipationKernel ω₀ (u - p.2) * G' (p.2 - p.1) * Real.sin (Ω * p.1))
          (Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) u) (volume.prod volume) :=
        hcont_Ψ_base.continuousOn.integrableOn_compact
          ((isCompact_Icc (a := (0 : ℝ)) (b := u)).prod (isCompact_Icc (a := (0 : ℝ)) (b := u)))
      have hint_ioo := hint_icc.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      refine hint_ioo.norm.mono' hΨ_meas ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p _
      dsimp [Ψ, indicator]; split_ifs with hp
      · exact le_rfl
      · simp only [abs_zero, abs_mul]; positivity
    have hΨ_int' : Integrable (Function.uncurry fun τ s ↦ Ψ (τ, s))
        ((volume.restrict (Ioo (0 : ℝ) u)).prod (volume.restrict (Ioo (0 : ℝ) u))) := by
      rw [Measure.prod_restrict]; exact hΨ_int
    have hswap := MeasureTheory.integral_integral_swap hΨ_int'
    have hlhs : (∫ τ in Ioo (0 : ℝ) u, ∫ s in Ioo (0 : ℝ) u, Ψ (τ, s)) =
        ∫ τ in (0 : ℝ)..u, (∫ r in (0 : ℝ)..(u - τ), dissipationKernel ω₀ (u - τ - r) * G' r) *
          Real.sin (Ω * τ) := by
      rw [intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have himg : (fun r : ℝ ↦ τ + r) '' Ioo (0 : ℝ) (u - τ) = Ioo τ u := by
        ext s; simp only [mem_image, mem_Ioo]
        refine ⟨fun ⟨r, hr, hrs⟩ ↦ ⟨by linarith, by linarith⟩,
          fun hs ↦ ⟨s - τ, ⟨by linarith, by linarith⟩, by ring⟩⟩
      have h_s : (∫ s in Ioo (0 : ℝ) u, Ψ (τ, s)) =
          ∫ s in Ioo τ u, dissipationKernel ω₀ (u - s) * G' (s - τ) * Real.sin (Ω * τ) := by
        have heq_s : ∀ s ∈ Ioo (0 : ℝ) u, Ψ (τ, s) =
            indicator (Ioo τ u)
              (fun s ↦ dissipationKernel ω₀ (u - s) * G' (s - τ) * Real.sin (Ω * τ)) s := by
          intro s hs; dsimp [Ψ, indicator]; split_ifs <;> simp_all [mem_Ioo]
          linarith [hτ.1, hτ.2, hs.1, hs.2]
        rw [setIntegral_congr_fun measurableSet_Ioo heq_s,
          integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo hτ.1.le le_rfl)]
      rw [h_s, ← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioo (fun r _ ↦ ((hasDerivAt_id' r).const_add τ).hasDerivWithinAt)
        (add_right_injective τ).injOn,
        intervalIntegral.integral_of_le (by linarith [hτ.2]), integral_Ioc_eq_integral_Ioo,
        ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      simp only [smul_eq_mul, abs_one, one_mul, add_sub_cancel_left]
      rw [show u - (τ + r) = u - τ - r by ring]
    have hrhs : (∫ s in Ioo (0 : ℝ) u, ∫ τ in Ioo (0 : ℝ) u, Ψ (τ, s)) =
        ∫ s in (0 : ℝ)..u, dissipationKernel ω₀ (u - s) *
          ∫ τ in (0 : ℝ)..s, G' (s - τ) * Real.sin (Ω * τ) := by
      rw [intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      dsimp [Ψ]; rw [integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hs.2.le)]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ mul_assoc _ _ _
    rw [← hlhs, hswap, hrhs]
  have hneg_zero : ∀ (f : ℝ → ℝ) (b : ℝ),
      (∫ x in (0 : ℝ)..b, f x) = -∫ x in (0 : ℝ)..(-b), f (-x) := by
    intro f b
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := b) (fun x ↦ f (-x))
    simp only [neg_zero, neg_neg, intervalIntegral.integral_symm 0 (-b)] at h
    exact h
  rcases le_total 0 t with ht | ht
  · exact hswap_nonneg t ht
  · have hu : 0 ≤ -t := neg_nonneg.mpr ht
    have hneg := hswap_nonneg (-t) hu
    have hlhs_neg :
        (∫ τ in (0 : ℝ)..t, (∫ r in (0 : ℝ)..(t - τ), dissipationKernel ω₀ (t - τ - r) * G' r) *
          Real.sin (Ω * τ)) =
        -∫ τ in (0 : ℝ)..(-t),
          (∫ r in (0 : ℝ)..(-t - τ), dissipationKernel ω₀ (-t - τ - r) * G' r) *
            Real.sin (Ω * τ) := by
      rw [hneg_zero _ t]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [hneg_zero _ (t - -τ), show -(t - -τ) = -t - τ by ring,
        show Ω * -τ = -(Ω * τ) by ring, Real.sin_neg]
      have hcongr_in : (∫ x in (0 : ℝ)..(-t - τ), dissipationKernel ω₀ (t - -τ - -x) * G' (-x)) =
          ∫ r in (0 : ℝ)..(-t - τ), dissipationKernel ω₀ (-t - τ - r) * G' r := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [show t - -τ - -r = -(-t - τ - r) by ring, dissipationKernel_neg,
          show G' (-r) = G' r from deriv_greenFn_neg hω₀ hω r]
      rw [hcongr_in]; ring
    have hrhs_neg :
        (∫ s in (0 : ℝ)..t, dissipationKernel ω₀ (t - s) *
          ∫ τ in (0 : ℝ)..s, G' (s - τ) * Real.sin (Ω * τ)) =
        -∫ s in (0 : ℝ)..(-t), dissipationKernel ω₀ (-t - s) *
          ∫ τ in (0 : ℝ)..s, G' (s - τ) * Real.sin (Ω * τ) := by
      rw [hneg_zero _ t]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hneg_zero _ (-s), neg_neg, show t - -s = -(-t - s) by ring, dissipationKernel_neg]
      have hcongr_in : (∫ x in (0 : ℝ)..s, G' (-s - -x) * Real.sin (Ω * -x)) =
          -∫ τ in (0 : ℝ)..s, G' (s - τ) * Real.sin (Ω * τ) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [show -s - -τ = -(s - τ) by ring,
          show G' (-(s - τ)) = G' (s - τ) from deriv_greenFn_neg hω₀ hω (s - τ),
          show Ω * -τ = -(Ω * τ) by ring, Real.sin_neg]; ring
      rw [hcongr_in]; ring
    rw [hlhs_neg, hrhs_neg, hneg]

/-! ### Verification that `avgDisplacement` solves the averaged GLE -/

/-- Verification that `avgDisplacement m ω₀ ω F₀ Ω` is twice continuously differentiable and
satisfies the deterministic averaged generalized Langevin integro-differential equation
(Eqs. (4), (7)) with $q(0) = \dot{q}(0) = 0$. -/
theorem avgDisplacement_satisfiesAveragedGLE {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    SatisfiesAveragedGLE m ω₀ ω F₀ Ω (avgDisplacement m ω₀ ω F₀ Ω) := by
  obtain ⟨hcd, _, _, _, _⟩ := greenFn_contDiff_and_bounds hω₀ hω
  let G := greenFn ω₀ ω
  let G' := deriv G
  let G'' := deriv G'
  have hcd1 : ContDiff ℝ 1 G' := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hcd
    exact hcd.2.2
  have hK_cont : Continuous (dissipationKernel ω₀) := by
    rw [show dissipationKernel ω₀ = fun t ↦
        ω₀ ^ 2 / 4 * (Real.besselJ 0 (ω₀ * t) + Real.besselJ 2 (ω₀ * t)) from
      funext (dissipationKernel_def ω₀)]
    have hb0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
    have hb2 : Continuous (Real.besselJ 2) := by simpa using Real.continuous_besselJ_int 2
    fun_prop
  obtain ⟨hd_q, hd_q', hcd_q⟩ := avgDisplacement_hasDerivAt m ω₀ ω F₀ Ω hω₀ hω
  let q := avgDisplacement m ω₀ ω F₀ Ω
  let q' : ℝ → ℝ := fun t ↦ F₀ / m * ∫ τ in (0 : ℝ)..t, G' (t - τ) * Real.sin (Ω * τ)
  let q'' : ℝ → ℝ := fun t ↦
    F₀ / m * (Real.sin (Ω * t) + ∫ τ in (0 : ℝ)..t, G'' (t - τ) * Real.sin (Ω * τ))
  have hq'_eq : deriv q = q' := funext fun t ↦ (hd_q t).deriv
  have hq''_eq : deriv (deriv q) = q'' := by rw [hq'_eq]; exact funext fun t ↦ (hd_q' t).deriv
  rw [satisfiesAveragedGLE_iff]
  refine ⟨hcd_q, avgDisplacement_zero m ω₀ ω F₀ Ω, ?_, fun t ↦ ?_⟩
  · rw [hq'_eq]; dsimp [q']; simp
  · rw [hq''_eq, hq'_eq]; dsimp [q'', q', q]; rw [avgDisplacement_def]
    have hode : ∀ τ : ℝ, G'' (t - τ) * Real.sin (Ω * τ) =
        (-ω ^ 2 * G (t - τ) -
          ∫ r in (0 : ℝ)..(t - τ), dissipationKernel ω₀ (t - τ - r) * G' r) * Real.sin (Ω * τ) := by
      intro τ
      have h := greenFn_satisfies_homog_gle hω₀ hω (t - τ)
      dsimp [G, G', G''] at h ⊢
      have h1 : deriv (deriv (greenFn ω₀ ω)) (t - τ) =
          -ω ^ 2 * greenFn ω₀ ω (t - τ) -
            ∫ r in (0 : ℝ)..(t - τ), dissipationKernel ω₀ (t - τ - r) * deriv (greenFn ω₀ ω) r := by
        linarith
      rw [h1]
    simp_rw [hode, sub_mul]
    have hi1 :
        IntervalIntegrable (fun τ ↦ -ω ^ 2 * G (t - τ) * Real.sin (Ω * τ)) volume 0 t :=
      (by fun_prop : Continuous fun τ ↦ -ω ^ 2 * G (t - τ) * Real.sin (Ω * τ)).intervalIntegrable
        0 t
    have hi2 : IntervalIntegrable
        (fun τ ↦ (∫ r in (0 : ℝ)..(t - τ), dissipationKernel ω₀ (t - τ - r) * G' r) *
          Real.sin (Ω * τ)) volume 0 t := by
      have hcont_in : Continuous fun u : ℝ ↦
          ∫ r in (0 : ℝ)..u, dissipationKernel ω₀ (u - r) * G' r :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun u r ↦ dissipationKernel ω₀ (u - r) * G' r)
          ((hK_cont.comp (continuous_fst.sub continuous_snd)).mul
            (hcd1.continuous.comp continuous_snd))
          continuous_id
      exact ((hcont_in.comp (continuous_const.sub continuous_id)).mul
        (by fun_prop : Continuous fun τ : ℝ ↦ Real.sin (Ω * τ))).intervalIntegrable 0 t
    rw [intervalIntegral.integral_sub hi1 hi2, integral_conv_swap_dissipationKernel hω₀ hω t]
    have hpull1 : (∫ τ in (0 : ℝ)..t, -ω ^ 2 * G (t - τ) * Real.sin (Ω * τ)) =
        -ω ^ 2 * ∫ τ in (0 : ℝ)..t, G (t - τ) * Real.sin (Ω * τ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ by ring
    have hpull2 :
        (∫ s in (0 : ℝ)..t, dissipationKernel ω₀ (t - s) *
          (F₀ / m * ∫ τ in (0 : ℝ)..s, G' (s - τ) * Real.sin (Ω * τ))) =
        F₀ / m * ∫ s in (0 : ℝ)..t, dissipationKernel ω₀ (t - s) *
          ∫ τ in (0 : ℝ)..s, G' (s - τ) * Real.sin (Ω * τ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hpull1, hpull2]; ring

/-! ### Exponential growth bounds, Laplace-domain solution, and uniqueness -/

/-- Joint exponential growth bounds on the average displacement $q(t)$ and its first two
derivatives $\dot{q}(t)$, $\ddot{q}(t)$ on $[0, \infty)$ for $\omega_0 > 0$ and $\omega > 0$. -/
theorem avgDisplacement_exp_bounds (m ω₀ ω F₀ Ω : ℝ) (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    ∃ M : ℝ, 0 < M ∧
      (∀ t : ℝ, 0 ≤ t → |avgDisplacement m ω₀ ω F₀ Ω t| ≤ M * Real.exp t) ∧
      (∀ t : ℝ, 0 ≤ t → |deriv (avgDisplacement m ω₀ ω F₀ Ω) t| ≤ M * Real.exp t) ∧
      (∀ t : ℝ, 0 ≤ t → |deriv (deriv (avgDisplacement m ω₀ ω F₀ Ω)) t| ≤ M * Real.exp t) := by
  obtain ⟨_, M₂, hM₂_nn, hG''_bdd, hG'_bdd, hG_bdd⟩ := greenFn_contDiff_and_bounds hω₀ hω
  obtain ⟨hd_q, hd_q', _⟩ := avgDisplacement_hasDerivAt m ω₀ ω F₀ Ω hω₀ hω
  have hG'0 : deriv (greenFn ω₀ ω) 0 = 1 := greenFn_deriv_zero hω₀ hω
  have hq'_eq : deriv (avgDisplacement m ω₀ ω F₀ Ω) = fun t : ℝ ↦
      F₀ / m * ∫ τ in (0 : ℝ)..t, deriv (greenFn ω₀ ω) (t - τ) * Real.sin (Ω * τ) :=
    funext fun t ↦ (hd_q t).deriv
  have hq''_eq : deriv (deriv (avgDisplacement m ω₀ ω F₀ Ω)) = fun t : ℝ ↦
      F₀ / m * (Real.sin (Ω * t) +
        ∫ τ in (0 : ℝ)..t, deriv (deriv (greenFn ω₀ ω)) (t - τ) * Real.sin (Ω * τ)) := by
    rw [hq'_eq]; exact funext fun t ↦ (hd_q' t).deriv
  let c : ℝ := |F₀ / m|
  let M : ℝ := c * (2 + 6 * M₂) + 1
  have hc_nn : 0 ≤ c := abs_nonneg _
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hpow1 : ∀ t : ℝ, 0 ≤ t → t ≤ Real.exp t := fun t ht ↦ by
    have := Real.sum_le_exp_of_nonneg ht 2
    simp [Finset.sum_range_succ] at this; linarith
  have hpow2 : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ 2 * Real.exp t := fun t ht ↦ by
    have := Real.sum_le_exp_of_nonneg ht 3
    simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
  have hpow3 : ∀ t : ℝ, 0 ≤ t → t ^ 3 ≤ 6 * Real.exp t := fun t ht ↦ by
    have := Real.sum_le_exp_of_nonneg ht 4
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith [sq_nonneg t]
  refine ⟨M, hM_pos, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [avgDisplacement_def, abs_mul, ← Real.norm_eq_abs
      (∫ τ in (0 : ℝ)..t, greenFn ω₀ ω (t - τ) * Real.sin (Ω * τ))]
    have hint : ‖∫ τ in (0 : ℝ)..t, greenFn ω₀ ω (t - τ) * Real.sin (Ω * τ)‖ ≤
        (t + M₂ * t ^ 2) * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have hsub_nn : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
      have hsub_le : t - τ ≤ t := by linarith [hτ.1]
      have hGb := hG_bdd (t - τ)
      rw [hG'0, abs_one, one_mul, abs_of_nonneg hsub_nn] at hGb
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
      calc |greenFn ω₀ ω (t - τ)| ≤ (t - τ) + M₂ * (t - τ) ^ 2 := hGb
        _ ≤ t + M₂ * t ^ 2 := by gcongr
    have hlen : |t - 0| = t := by rw [sub_zero, abs_of_nonneg ht]
    rw [hlen] at hint
    calc c * ‖∫ τ in (0 : ℝ)..t, greenFn ω₀ ω (t - τ) * Real.sin (Ω * τ)‖
        ≤ c * ((t + M₂ * t ^ 2) * t) := mul_le_mul_of_nonneg_left hint hc_nn
      _ = c * (t ^ 2 + M₂ * t ^ 3) := by ring
      _ ≤ c * (2 * Real.exp t + M₂ * (6 * Real.exp t)) := by
          gcongr
          · exact hpow2 t ht
          · exact hpow3 t ht
      _ = c * (2 + 6 * M₂) * Real.exp t := by ring
      _ ≤ M * Real.exp t := by
          gcongr; dsimp [M]; linarith
  · rw [hq'_eq, abs_mul, ← Real.norm_eq_abs
      (∫ τ in (0 : ℝ)..t, deriv (greenFn ω₀ ω) (t - τ) * Real.sin (Ω * τ))]
    have hint : ‖∫ τ in (0 : ℝ)..t, deriv (greenFn ω₀ ω) (t - τ) * Real.sin (Ω * τ)‖ ≤
        (1 + M₂ * t) * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have hsub_nn : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
      have hsub_le : t - τ ≤ t := by linarith [hτ.1]
      have hGb := hG'_bdd (t - τ)
      rw [hG'0, abs_one, abs_of_nonneg hsub_nn] at hGb
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
      calc |deriv (greenFn ω₀ ω) (t - τ)| ≤ 1 + M₂ * (t - τ) := hGb
        _ ≤ 1 + M₂ * t := by gcongr
    have hlen : |t - 0| = t := by rw [sub_zero, abs_of_nonneg ht]
    rw [hlen] at hint
    calc c * ‖∫ τ in (0 : ℝ)..t, deriv (greenFn ω₀ ω) (t - τ) * Real.sin (Ω * τ)‖
        ≤ c * ((1 + M₂ * t) * t) := mul_le_mul_of_nonneg_left hint hc_nn
      _ = c * (t + M₂ * t ^ 2) := by ring
      _ ≤ c * (Real.exp t + M₂ * (2 * Real.exp t)) := by
          gcongr
          · exact hpow1 t ht
          · exact hpow2 t ht
      _ = c * (1 + 2 * M₂) * Real.exp t := by ring
      _ ≤ M * Real.exp t := by
          gcongr; dsimp [M]; nlinarith
  · rw [hq''_eq, abs_mul]
    have hint : ‖∫ τ in (0 : ℝ)..t, deriv (deriv (greenFn ω₀ ω)) (t - τ) * Real.sin (Ω * τ)‖ ≤
        M₂ * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hG''_bdd _)
    have hlen : |t - 0| = t := by rw [sub_zero, abs_of_nonneg ht]
    rw [hlen, Real.norm_eq_abs] at hint
    have hsum : |Real.sin (Ω * t) +
        ∫ τ in (0 : ℝ)..t, deriv (deriv (greenFn ω₀ ω)) (t - τ) * Real.sin (Ω * τ)| ≤
        1 + M₂ * t :=
      (abs_add_le _ _).trans (add_le_add (Real.abs_sin_le_one _) hint)
    calc c * |Real.sin (Ω * t) +
          ∫ τ in (0 : ℝ)..t, deriv (deriv (greenFn ω₀ ω)) (t - τ) * Real.sin (Ω * τ)|
        ≤ c * (1 + M₂ * t) := mul_le_mul_of_nonneg_left hsum hc_nn
      _ ≤ c * (Real.exp t + M₂ * Real.exp t) := by
          gcongr
          · exact Real.one_le_exp ht
          · exact hpow1 t ht
      _ = c * (1 + M₂) * Real.exp t := by ring
      _ ≤ M * Real.exp t := by
          gcongr; dsimp [M]; nlinarith

/-- Exponential growth bound $|q(t)| \le C e^t$ for `avgDisplacement` on $[0, \infty)$. -/
theorem exists_avgDisplacement_abs_le_exp (m ω₀ ω F₀ Ω : ℝ) (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → |avgDisplacement m ω₀ ω F₀ Ω t| ≤ C * Real.exp t := by
  obtain ⟨C, hC, hq, _, _⟩ := avgDisplacement_exp_bounds m ω₀ ω F₀ Ω hω₀ hω
  exact ⟨C, hC, hq⟩

/-- Laplace-domain solution formula (Eq. (5)) for any $C^2$ solution of
`SatisfiesAveragedGLE` whose displacement, velocity, and acceleration satisfy exponential growth
bounds $|q(t)|, |\dot{q}(t)|, |\ddot{q}(t)| \le M e^{a t}$ on $[0, \infty)$ ($a \ge 0$, $s > a$).
-/
theorem realLaplaceTransform_eq_responseLaplace_of_satisfiesAveragedGLE
    {m ω₀ ω F₀ Ω : ℝ} {q : ℝ → ℝ} (hm : m ≠ 0) (hω₀ : 0 < ω₀) (hω : 0 < ω)
    (hq : SatisfiesAveragedGLE m ω₀ ω F₀ Ω q) {M a : ℝ} (ha : 0 ≤ a)
    (hq_bd : ∀ t : ℝ, 0 ≤ t → |q t| ≤ M * Real.exp (a * t))
    (hq'_bd : ∀ t : ℝ, 0 ≤ t → |deriv q t| ≤ M * Real.exp (a * t))
    (hq''_bd : ∀ t : ℝ, 0 ≤ t → |deriv (deriv q) t| ≤ M * Real.exp (a * t))
    {s : ℝ} (hs : a < s) :
    LaplaceTransform.realLaplaceTransform q s = responseLaplace m ω₀ ω F₀ Ω s := by
  have hs_pos : 0 < s := lt_of_le_of_lt ha hs
  rw [satisfiesAveragedGLE_iff] at hq
  rcases hq with ⟨hcd, hq0, hq'0, hode⟩
  let q' := deriv q
  let q'' := deriv q'
  have hcd1 : ContDiff ℝ 1 q' := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hcd
    exact hcd.2.2
  have hq''_cont : Continuous q'' := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hcd1
    exact hcd1.2.2.continuous
  have hdq : ∀ t : ℝ, HasDerivAt q (q' t) t :=
    fun t ↦ (hcd.differentiable (by norm_num) t).hasDerivAt
  have hdq' : ∀ t : ℝ, HasDerivAt q' (q'' t) t :=
    fun t ↦ (hcd1.differentiable (by norm_num) t).hasDerivAt
  have hq_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * q t) (Ioi 0) :=
    LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi (C := M) (σ := a)
      hcd.continuous.aestronglyMeasurable (fun t ht ↦ hq_bd t ht.out.le) hs
  have hq'_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * q' t) (Ioi 0) :=
    LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi (C := M) (σ := a)
      hcd1.continuous.aestronglyMeasurable (fun t ht ↦ hq'_bd t ht.out.le) hs
  have hq''_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * q'' t) (Ioi 0) :=
    LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi (C := M) (σ := a)
      hq''_cont.aestronglyMeasurable (fun t ht ↦ hq''_bd t ht.out.le) hs
  have hq'_lap : LaplaceTransform.realLaplaceTransform q' s =
      s * LaplaceTransform.realLaplaceTransform q s := by
    have hq_ftc : ∀ t > (0 : ℝ), q t = 0 + ∫ τ in (0 : ℝ)..t, q' τ := fun t _ ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hdq τ)
        (hcd1.continuous.intervalIntegrable 0 t)
      linarith [hq0]
    have hrel := (LaplaceTransform.realLaplaceTransform_add_intervalIntegral
      hcd1.continuous.aestronglyMeasurable (fun t _ ↦ hcd1.continuous.intervalIntegrable 0 t)
      hq'_int hs_pos hq_ftc).2
    rw [add_zero] at hrel
    field_simp [hs_pos.ne'] at hrel
    linarith
  have hq''_lap : LaplaceTransform.realLaplaceTransform q'' s =
      s ^ 2 * LaplaceTransform.realLaplaceTransform q s := by
    have hq'_ftc : ∀ t > (0 : ℝ), q' t = 0 + ∫ τ in (0 : ℝ)..t, q'' τ := fun t _ ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hdq' τ)
        (hq''_cont.intervalIntegrable 0 t)
      linarith [hq'0]
    have hrel := (LaplaceTransform.realLaplaceTransform_add_intervalIntegral
      hq''_cont.aestronglyMeasurable (fun t _ ↦ hq''_cont.intervalIntegrable 0 t)
      hq''_int hs_pos hq'_ftc).2
    rw [add_zero, hq'_lap] at hrel
    field_simp [hs_pos.ne'] at hrel
    linarith
  have hK_cont : Continuous (dissipationKernel ω₀) := by
    rw [show dissipationKernel ω₀ = fun t ↦
        ω₀ ^ 2 / 4 * (Real.besselJ 0 (ω₀ * t) + Real.besselJ 2 (ω₀ * t)) from
      funext (dissipationKernel_def ω₀)]
    have hb0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
    have hb2 : Continuous (Real.besselJ 2) := by simpa using Real.continuous_besselJ_int 2
    fun_prop
  have hK_int :
      IntegrableOn (fun v : ℝ ↦ Real.exp (-s * v) * dissipationKernel ω₀ v) (Ioi 0) := by
    refine LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi
      (C := dissipationKernel ω₀ 0) (σ := 0) hK_cont.aestronglyMeasurable
      (fun v _ ↦ ?_) hs_pos
    simpa using abs_dissipationKernel_le_zero ω₀ v
  let Cq : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, dissipationKernel ω₀ (t - τ) * q' τ
  obtain ⟨hconv_int, hconv_lap⟩ := LaplaceTransform.realLaplaceTransform_posConvolution
    hK_cont.aestronglyMeasurable hcd1.continuous.aestronglyMeasurable hK_int hq'_int
  have hCq_eqOn : EqOn Cq
      (MeasureTheory.posConvolution (dissipationKernel ω₀) q'
        (ContinuousLinearMap.mul ℝ ℝ) volume) (Ioi 0) := fun t ht ↦ by
    dsimp [Cq]
    rw [MeasureTheory.posConvolution_mul_eq_intervalIntegral_swap_of_nonneg
      (dissipationKernel ω₀) q' (le_of_lt ht)]
  have hCq_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * Cq t) (Ioi 0) :=
    hconv_int.congr_fun (fun t ht ↦ by simp [hCq_eqOn ht]) measurableSet_Ioi
  have hCq_lap : LaplaceTransform.realLaplaceTransform Cq s =
      kernelLaplace ω₀ s * (s * LaplaceTransform.realLaplaceTransform q s) := by
    rw [LaplaceTransform.realLaplaceTransform_congr hCq_eqOn s, hconv_lap,
      LaplaceTransform.realLaplaceTransform_def (dissipationKernel ω₀) s,
      kernelLaplace_eq_integral hω₀ hs_pos, hq'_lap]
  have hode_fn : q'' = ((fun t : ℝ ↦ -(ω ^ 2) * q t) - Cq) +
      fun t : ℝ ↦ F₀ / m * Real.sin (Ω * t) := by
    ext t; dsimp [q'', q', Cq]; linarith [hode t]
  have h1_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (-(ω ^ 2) * q t)) (Ioi 0) :=
    IntegrableOn.congr_fun (hq_int.const_mul (-(ω ^ 2))) (fun t _ ↦ by ring) measurableSet_Ioi
  have h2_int :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (((fun t ↦ -(ω ^ 2) * q t) - Cq) t))
        (Ioi 0) :=
    IntegrableOn.congr_fun (h1_int.sub hCq_int) (fun t _ ↦ by dsimp; ring) measurableSet_Ioi
  have h3_int :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (F₀ / m * Real.sin (Ω * t))) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((Real.integrableOn_Ioi_exp_neg_mul_sin hs_pos Ω).const_mul (F₀ / m))
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hlap_eq :
      s ^ 2 * LaplaceTransform.realLaplaceTransform q s =
        -(ω ^ 2) * LaplaceTransform.realLaplaceTransform q s -
          kernelLaplace ω₀ s * (s * LaplaceTransform.realLaplaceTransform q s) +
          F₀ / m * (Ω / (s ^ 2 + Ω ^ 2)) := by
    have h := congrArg (fun f : ℝ → ℝ ↦ LaplaceTransform.realLaplaceTransform f s) hode_fn
    rw [hq''_lap, LaplaceTransform.realLaplaceTransform_add h2_int h3_int,
      LaplaceTransform.realLaplaceTransform_sub h1_int hCq_int,
      LaplaceTransform.realLaplaceTransform_const_mul (-(ω ^ 2)) q s, hCq_lap,
      LaplaceTransform.realLaplaceTransform_const_mul (F₀ / m) (fun t ↦ Real.sin (Ω * t)) s,
      LaplaceTransform.realLaplaceTransform_sin hs_pos Ω] at h
    exact h
  have hden_pos : 0 < s ^ 2 + s * kernelLaplace ω₀ s + ω ^ 2 := by
    have hkl : 0 ≤ kernelLaplace ω₀ s := by
      rw [kernelLaplace_def]; have : s ≤ Real.sqrt (s ^ 2 + ω₀ ^ 2) := by
        rw [Real.le_sqrt hs_pos.le (by positivity)]; nlinarith
      linarith
    nlinarith [sq_pos_of_pos hs_pos, sq_pos_of_pos hω]
  have hmul_eq : LaplaceTransform.realLaplaceTransform q s *
      (s ^ 2 + s * kernelLaplace ω₀ s + ω ^ 2) = F₀ / m * (Ω / (s ^ 2 + Ω ^ 2)) := by
    linarith
  have hOmega_pos : 0 < s ^ 2 + Ω ^ 2 := by positivity
  rw [responseLaplace_def, greenLaplace_def, driveLaplace_def]
  have hdiv : LaplaceTransform.realLaplaceTransform q s =
      (F₀ / m * (Ω / (s ^ 2 + Ω ^ 2))) / (s ^ 2 + s * kernelLaplace ω₀ s + ω ^ 2) :=
    eq_div_of_mul_eq hden_pos.ne' hmul_eq
  rw [hdiv]
  field_simp [hden_pos.ne', hOmega_pos.ne', hm]

/-- Uniqueness of solutions to the averaged generalized Langevin equation (Eq. (4)):
any $C^2$ solution of `SatisfiesAveragedGLE` with exponential growth bounds on $q$, $\dot{q}$, and
$\ddot{q}$ coincides with `avgDisplacement m ω₀ ω F₀ Ω` (Eq. (7)) on $[0, \infty)$.
-/
theorem eqOn_Ici_avgDisplacement_of_satisfiesAveragedGLE
    {m ω₀ ω F₀ Ω : ℝ} {q : ℝ → ℝ} (hm : m ≠ 0) (hω₀ : 0 < ω₀) (hω : 0 < ω)
    (hq : SatisfiesAveragedGLE m ω₀ ω F₀ Ω q) {M a : ℝ} (ha : 0 ≤ a)
    (hq_bd : ∀ t : ℝ, 0 ≤ t → |q t| ≤ M * Real.exp (a * t))
    (hq'_bd : ∀ t : ℝ, 0 ≤ t → |deriv q t| ≤ M * Real.exp (a * t))
    (hq''_bd : ∀ t : ℝ, 0 ≤ t → |deriv (deriv q) t| ≤ M * Real.exp (a * t)) :
    ∀ t : ℝ, 0 ≤ t → q t = avgDisplacement m ω₀ ω F₀ Ω t := by
  obtain ⟨C, hC_pos, havg_bd⟩ := exists_avgDisplacement_abs_le_exp m ω₀ ω F₀ Ω hω₀ hω
  let a' := max a 1
  let M' := max M C
  have hM'_nn : 0 ≤ M' := hC_pos.le.trans (le_max_right M C)
  have hq_bd' : ∀ u : ℝ, 0 ≤ u → |q u| ≤ M' * Real.exp (a' * u) := fun u hu ↦
    (hq_bd u hu).trans (mul_le_mul (le_max_left M C)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a 1) hu))
      (Real.exp_pos _).le hM'_nn)
  have havg_bd' : ∀ u : ℝ, 0 ≤ u → |avgDisplacement m ω₀ ω F₀ Ω u| ≤ M' * Real.exp (a' * u) :=
    fun u hu ↦ (havg_bd u hu).trans (mul_le_mul (le_max_right M C)
      (Real.exp_le_exp.mpr (by
        calc u = 1 * u := (one_mul u).symm
          _ ≤ a' * u := mul_le_mul_of_nonneg_right (le_max_right a 1) hu))
      (Real.exp_pos _).le hM'_nn)
  have hq_cont : Continuous q := hq.1.continuous
  have havg_cont : Continuous (avgDisplacement m ω₀ ω F₀ Ω) :=
    (avgDisplacement_satisfiesAveragedGLE hω₀ hω).1.continuous
  refine LaplaceTransform.realLaplaceTransform_eq_of_exp_le hq_cont havg_cont hq_bd' havg_bd'
    (s₀ := a' + 1) (c := 1) (by linarith) zero_lt_one fun k ↦ ?_
  have hs_gt : a < a' + 1 + 1 * (k : ℝ) := by
    have ha_le : a ≤ a' := le_max_left a 1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs_pos : 0 < a' + 1 + 1 * (k : ℝ) := by
    have ha'_le : 1 ≤ a' := le_max_right a 1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [realLaplaceTransform_eq_responseLaplace_of_satisfiesAveragedGLE hm hω₀ hω hq ha
      hq_bd hq'_bd hq''_bd (s := a' + 1 + 1 * (k : ℝ)) hs_gt,
    realLaplaceTransform_avgDisplacement m ω₀ ω F₀ Ω hω₀ hω hs_pos]

/-- Unconditional non-vacuity witness jointly satisfying `SatisfiesAveragedGLE` and the
exponential growth hypotheses on $q$, $\dot{q}$, and $\ddot{q}$ for non-degenerate parameters. -/
theorem exists_satisfiesAveragedGLE_exp_growth :
    ∃ (m ω₀ ω F₀ Ω : ℝ) (q : ℝ → ℝ) (M a : ℝ),
      m ≠ 0 ∧ 0 < ω₀ ∧ 0 < ω ∧ 0 ≤ a ∧ SatisfiesAveragedGLE m ω₀ ω F₀ Ω q ∧
        (∀ t : ℝ, 0 ≤ t → |q t| ≤ M * Real.exp (a * t)) ∧
        (∀ t : ℝ, 0 ≤ t → |deriv q t| ≤ M * Real.exp (a * t)) ∧
        (∀ t : ℝ, 0 ≤ t → |deriv (deriv q) t| ≤ M * Real.exp (a * t)) := by
  obtain ⟨M, _, hq, hq', hq''⟩ := avgDisplacement_exp_bounds 1 1 1 1 1 zero_lt_one zero_lt_one
  exact ⟨1, 1, 1, 1, 1, avgDisplacement 1 1 1 1 1, M, 1, one_ne_zero, zero_lt_one,
    zero_lt_one, zero_le_one, avgDisplacement_satisfiesAveragedGLE zero_lt_one zero_lt_one,
    by simpa using hq, by simpa using hq', by simpa using hq''⟩

end Papers.arxiv_2304_07371

end
end
