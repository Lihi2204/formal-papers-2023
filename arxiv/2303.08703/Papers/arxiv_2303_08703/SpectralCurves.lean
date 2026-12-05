module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. A. Veliev, "On the differential
   operators of odd order with PT-symmetric periodic matrix coefficients", arXiv:2303.08703,
   https://arxiv.org/abs/2303.08703. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2303_08703.AnalyticDet
public import Papers.arxiv_2303_08703.QuasiperiodicSpectrum

import PaperLib.Analysis.Complex.ContinuousRoots
import PaperLib.Analysis.Contour.WeightedArgument
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.RingTheory.Polynomial.PrescribedPowerSums
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Continuous Floquet Dispersion Curves of the Quasiperiodic Operator Family

Constructs genuine local continuous Floquet dispersion branches `r : Fin d → ℝ → ℂ` around every
eigenvalue `(t₀, lam₀)` of the quasiperiodic differential operator family `quasiperiodicDiffOp`
under standard Lean axioms. Combining entire holomorphicity and high-energy non-vanishing of the
characteristic determinant `charDet` with the weighted argument principle, Newton's power-sum
polynomial reconstruction, and Kato's one-dimensional continuous root selection yields continuous
quasimomentum-parametrized curves `[0, 1] → ℂ` inside the Floquet spectra.

## Main declarations

* `Papers.«arxiv-2303.08703».mem_spectrum_quasiperiodicDiffOp_iff_charDet_eq_zero`: equivalence
  between `lam ∈ (quasiperiodicDiffOp P hP_cont t).spectrum` and `charDet P t lam = 0`.
* `Papers.«arxiv-2303.08703».analyticOrderAt_charDet_ne_top`,
  `Papers.«arxiv-2303.08703».analyticOrderNatAt_charDet_pos`,
  `Papers.«arxiv-2303.08703».finite_zeros_charDet_of_isCompact`,
  `Papers.«arxiv-2303.08703».exists_isolating_radius_charDet`: finite vanishing order, compact
  zero-set finiteness, and isolating disks around roots of `charDet P (t₀ : ℂ)`.
* `Papers.«arxiv-2303.08703».continuous_deriv_charDet`,
  `Papers.«arxiv-2303.08703».continuous_deriv_charDet_ofReal`,
  `Papers.«arxiv-2303.08703».exists_sphere_nonvanishing_interval_charDet`,
  `Papers.«arxiv-2303.08703».charDetPowerSum`,
  `Papers.«arxiv-2303.08703».continuousOn_charDetPowerSum`: joint continuity of the spectral
  derivative and continuity of contour power-sum integrals over quasimomentum intervals.
* `Papers.«arxiv-2303.08703».exists_local_root_branches_charDet`,
  `Papers.«arxiv-2303.08703».exists_local_spectral_branches`: local continuous root branches
  exhausting all Floquet eigenvalues in an isolating open disk over `[t₀ - δ, t₀ + δ]`.
* `Papers.«arxiv-2303.08703».exists_continuousOn_Icc_spectral_curve`,
  `Papers.«arxiv-2303.08703».exists_continuousOn_Icc_nonreal_spectral_curve`: continuous
  `[0, 1]`-parametrized Floquet dispersion curves passing through `lam₀` and preserving `Im ≠ 0`.

## Source correspondence

* `main.tex` (`arXiv:2303.08703`, lines 281–305): Floquet
  multiplier characterization `Eq. (12)` and the continuous spectral curve structure of `σ(T)` in
  `Theorem 2(a)` (`exists_local_spectral_branches`, `exists_continuousOn_Icc_spectral_curve`,
  `exists_continuousOn_Icc_nonreal_spectral_curve`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08703

open Filter MeasureTheory Metric Polynomial Set TopologicalSpace
open scoped Interval Real Topology

/-! ### 1. Isolated Zeros and Finite Zero Sets of `charDet` -/

section IsolatedZeros

/-- Equivalence between membership in `(quasiperiodicDiffOp P hP_cont t).spectrum` and vanishing
of the Floquet characteristic determinant `charDet P t lam`. -/
theorem mem_spectrum_quasiperiodicDiffOp_iff_charDet_eq_zero {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) :
    lam ∈ (quasiperiodicDiffOp P hP_cont t).spectrum ↔ charDet P t lam = 0 := by
  rw [mem_spectrum_quasiperiodicDiffOp_iff P hn hP_cont t lam, charDet_def]

/-- For every real Floquet parameter `t : ℝ` and every spectral point `z : ℂ`, the analytic order
of vanishing `analyticOrderAt (charDet P (t : ℂ)) z` is finite. -/
theorem analyticOrderAt_charDet_ne_top {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) (t : ℝ) (z : ℂ) :
    analyticOrderAt (charDet P (t : ℂ)) z ≠ ⊤ := by
  intro htop
  have heq : EqOn (charDet P (t : ℂ)) 0 Set.univ :=
    (analyticOnNhd_charDet P hP_cont (t : ℂ)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) (analyticOrderAt_eq_top.mp htop)
  obtain ⟨lam, hlam⟩ := exists_charDet_ne_zero P hn hP_cont hP_per t
  exact hlam (heq (Set.mem_univ lam))

/-- At any zero `lam` of `charDet P (t : ℂ)` with `t : ℝ`, the natural-number order of vanishing
`analyticOrderNatAt (charDet P (t : ℂ)) lam` is strictly positive. -/
theorem analyticOrderNatAt_charDet_pos {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (t : ℝ) {lam : ℂ} (h0 : charDet P (t : ℂ) lam = 0) :
    0 < analyticOrderNatAt (charDet P (t : ℂ)) lam := by
  have hf := analyticOnNhd_charDet P hP_cont (t : ℂ) lam (Set.mem_univ lam)
  have htop := analyticOrderAt_charDet_ne_top P hn hP_cont hP_per t lam
  refine Nat.pos_of_ne_zero fun hnat ↦ hf.analyticOrderAt_ne_zero.mpr h0 ?_
  rw [← Nat.cast_analyticOrderNatAt htop, hnat, Nat.cast_zero]

/-- For every real Floquet parameter `t : ℝ` and every compact subset `K : Set ℂ`, the zero set
`{z ∈ K | charDet P (t : ℂ) z = 0}` is finite. -/
theorem finite_zeros_charDet_of_isCompact {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (t : ℝ) {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | charDet P (t : ℂ) z = 0}.Finite := by
  obtain ⟨w, hw⟩ := exists_charDet_ne_zero P hn hP_cont hP_per t
  exact (analyticOnNhd_charDet P hP_cont (t : ℂ)).finite_setOf_mem_and_eq_zero_of_isCompact
    isPreconnected_univ (Set.mem_univ w) hw hK (Set.subset_univ K)

/-- Around any zero `lam₀` of `charDet P (t₀ : ℂ)` (`t₀ : ℝ`) and below any positive radius bound
`r_max > 0`, there exists an isolating radius `R ∈ (0, r_max)` such that `lam₀` is the unique zero
of `charDet P (t₀ : ℂ)` in `closedBall lam₀ R` and `charDet P (t₀ : ℂ)` vanishes nowhere on
`sphere lam₀ R`. -/
theorem exists_isolating_radius_charDet {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (t₀ : ℝ) {lam₀ : ℂ} (h0 : charDet P (t₀ : ℂ) lam₀ = 0) {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ R ∈ Set.Ioo (0 : ℝ) r_max,
      (∀ z ∈ Metric.closedBall lam₀ R, charDet P (t₀ : ℂ) z = 0 ↔ z = lam₀) ∧
      (∀ z ∈ Metric.sphere lam₀ R, charDet P (t₀ : ℂ) z ≠ 0) := by
  have hf := analyticOnNhd_charDet P hP_cont (t₀ : ℂ) lam₀ (Set.mem_univ lam₀)
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hev0 | hev_ne
  · exact absurd (analyticOrderAt_eq_top.mpr hev0)
      (analyticOrderAt_charDet_ne_top P hn hP_cont hP_per t₀ lam₀)
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
    obtain ⟨ε, hε, hball⟩ := hev_ne
    let R : ℝ := min ε r_max / 2
    have hR_pos : 0 < R := half_pos (lt_min hε hr_max)
    have hR_lt_eps : R < ε := (half_lt_self (lt_min hε hr_max)).trans_le (min_le_left _ _)
    have hR_lt_max : R < r_max := (half_lt_self (lt_min hε hr_max)).trans_le (min_le_right _ _)
    have hclosed : ∀ z ∈ Metric.closedBall lam₀ R, charDet P (t₀ : ℂ) z = 0 ↔ z = lam₀ := by
      intro z hz
      refine ⟨fun hz0 ↦ ?_, fun hzeq ↦ hzeq ▸ h0⟩
      by_contra hzne
      exact hball ((Metric.mem_closedBall.mp hz).trans_lt hR_lt_eps) hzne hz0
    refine ⟨R, ⟨hR_pos, hR_lt_max⟩, hclosed, fun z hz hz0 ↦ ?_⟩
    have hdist : dist z lam₀ = R := Metric.mem_sphere.mp hz
    rw [(hclosed z (Metric.sphere_subset_closedBall hz)).mp hz0, dist_self] at hdist
    linarith

end IsolatedZeros

/-! ### 2. Joint Continuity of `deriv (charDet P t)` and Contour Power-Sum Integrals -/

section ContourPowerSums

private lemma deriv_eq_circleIntegral_unit {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : ℂ) :
    deriv g z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
        (circleMap 0 1 θ * Complex.I) *
          (((circleMap 0 1 θ) ^ 2)⁻¹ * g (z + circleMap 0 1 θ)) := by
  have hcauchy := hg.differentiableOn.circleIntegral_one_div_sub_pow_smul
    (c := z) (R := 1) 1 (Metric.mem_ball_self zero_lt_one)
  simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, smul_eq_mul,
    one_div] at hcauchy
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcircle : (∮ ζ in C(z, 1), ((ζ - z) ^ 2)⁻¹ * g ζ) =
      ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
        (circleMap 0 1 θ * Complex.I) *
          (((circleMap 0 1 θ) ^ 2)⁻¹ * g (z + circleMap 0 1 θ)) := by
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hmap : circleMap z 1 θ = z + circleMap 0 1 θ := by
      linear_combination circleMap_sub_center z 1 θ
    rw [deriv_circleMap, smul_eq_mul, circleMap_sub_center, hmap]
  rw [← hcircle, hcauchy, inv_mul_cancel_left₀ h2pi]

/-- Joint continuity of `(t, lam) ↦ deriv (charDet P t) lam` on `ℂ × ℂ`. -/
theorem continuous_deriv_charDet {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) :
    Continuous (fun q : ℂ × ℂ ↦ deriv (charDet P q.1) q.2) := by
  have h2 : (fun q : ℂ × ℂ ↦ deriv (charDet P q.1) q.2) = fun q : ℂ × ℂ ↦
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
          (circleMap 0 1 θ * Complex.I) *
            (((circleMap 0 1 θ) ^ 2)⁻¹ * charDet P q.1 (q.2 + circleMap 0 1 θ)) :=
    funext fun q ↦ deriv_eq_circleIntegral_unit (differentiable_charDet P hP_cont q.1) q.2
  rw [h2]
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi))
  have hc0 : Continuous (fun p : (ℂ × ℂ) × ℝ ↦ circleMap 0 1 p.2) :=
    (continuous_circleMap 0 1).comp continuous_snd
  have hne : ∀ p : (ℂ × ℂ) × ℝ, (circleMap 0 1 p.2) ^ 2 ≠ 0 := fun p ↦ by
    refine pow_ne_zero 2 fun h0 ↦ ?_
    have hn := norm_circleMap_zero 1 p.2
    rw [h0, norm_zero, abs_one] at hn
    exact zero_ne_one hn
  have hval : Continuous (fun p : (ℂ × ℂ) × ℝ ↦ charDet P p.1.1 (p.1.2 + circleMap 0 1 p.2)) :=
    (continuous_charDet P hP_cont).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).add hc0))
  exact (hc0.mul continuous_const).mul (((hc0.pow 2).inv₀ hne).mul hval)

/-- Joint continuity of `(t, lam) ↦ deriv (charDet P (t : ℂ)) lam` on `ℝ × ℂ`. -/
theorem continuous_deriv_charDet_ofReal {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) :
    Continuous (fun q : ℝ × ℂ ↦ deriv (charDet P (q.1 : ℂ)) q.2) :=
  (continuous_deriv_charDet P hP_cont).comp (Complex.continuous_ofReal.prodMap continuous_id)

/-- Persistence of non-vanishing on `sphere lam₀ R` across a quasimomentum interval
`[t₀ - δ, t₀ + δ]` (`δ > 0`). -/
theorem exists_sphere_nonvanishing_interval_charDet {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k))
    (t₀ : ℝ) (lam₀ : ℂ) (R : ℝ)
    (hsphere : ∀ z ∈ Metric.sphere lam₀ R, charDet P (t₀ : ℂ) z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), ∀ z ∈ Metric.sphere lam₀ R,
        charDet P (t : ℂ) z ≠ 0 := by
  let Ω : Set (ℝ × ℂ) := {q | charDet P (q.1 : ℂ) q.2 ≠ 0}
  have hΩ_open : IsOpen Ω := isOpen_compl_singleton.preimage
    ((continuous_charDet P hP_cont).comp (Complex.continuous_ofReal.prodMap continuous_id))
  have hsub : ({t₀} : Set ℝ) ×ˢ Metric.sphere lam₀ R ⊆ Ω := by
    rintro q ⟨ht, hz⟩
    change charDet P (q.1 : ℂ) q.2 ≠ 0
    rw [Set.mem_singleton_iff.mp ht]
    exact hsphere q.2 hz
  obtain ⟨u, v, hu_open, _, htu, hzv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere lam₀ R) hΩ_open hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu_open t₀ (htu (Set.mem_singleton t₀))
  refine ⟨ε / 2, half_pos hε, fun t ht z hz ↦ show (t, z) ∈ Ω from huv ⟨hball ?_, hzv hz⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1, half_lt_self hε], by linarith [ht.2, half_lt_self hε]⟩

/-- Normalized `k`-th logarithmic-derivative contour moment
`(2πi)⁻¹ ∮_{C(lam₀, R)} logDeriv (charDet P (t : ℂ)) z * z^k dz` of `charDet`. -/
def charDetPowerSum {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam₀ : ℂ) (R : ℝ) (t : ℝ) (k : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∮ z in C(lam₀, R), logDeriv (charDet P (t : ℂ)) z * z ^ k

/-- Definitional expansion of `charDetPowerSum`. -/
theorem charDetPowerSum_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam₀ : ℂ) (R : ℝ) :
    charDetPowerSum P lam₀ R = fun (t : ℝ) (k : ℕ) ↦
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(lam₀, R), logDeriv (charDet P (t : ℂ)) z * z ^ k := by
  rfl

/-- Pointwise evaluation of `charDetPowerSum`. -/
@[simp, grind =]
theorem charDetPowerSum_apply {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam₀ : ℂ) (R : ℝ) (t : ℝ) (k : ℕ) :
    charDetPowerSum P lam₀ R t k =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(lam₀, R), logDeriv (charDet P (t : ℂ)) z * z ^ k := by
  rfl

private lemma continuousOn_circleIntegral_of_continuousOn {S : Set ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) {F : ℝ → ℂ → ℂ}
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ Metric.sphere c R)) :
    ContinuousOn (fun t ↦ ∮ z in C(c, R), F t z) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (S.domRestrict fun t ↦ ∮ z in C(c, R), F t z) = fun x : S ↦
      ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
        (circleMap 0 R θ * Complex.I) * F x.1 (circleMap c R θ) := by
    ext x
    simp only [Set.domRestrict_apply, circleIntegral, deriv_circleMap, smul_eq_mul]
  rw [heq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
  have hc0 : Continuous (fun p : S × ℝ ↦ circleMap 0 R p.2 * Complex.I) :=
    ((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const
  have hmap : Continuous (fun p : S × ℝ ↦ (p.1.1, circleMap c R p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_circleMap c R).comp continuous_snd)
  exact hc0.mul (hF.comp_continuous hmap fun p ↦ ⟨p.1.2, circleMap_mem_sphere c hR p.2⟩)

/-- Continuity of `t ↦ charDetPowerSum P lam₀ R t k` on `[a, b]` whenever `charDet P (t : ℂ)`
has no zeros on `sphere lam₀ R` for `t ∈ [a, b]`. -/
theorem continuousOn_charDetPowerSum {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ r, Continuous (P r))
    {a b R : ℝ} {lam₀ : ℂ} (hR : 0 ≤ R)
    (hsphere : ∀ t ∈ Set.Icc a b, ∀ z ∈ Metric.sphere lam₀ R, charDet P (t : ℂ) z ≠ 0)
    (k : ℕ) :
    ContinuousOn (fun t ↦ charDetPowerSum P lam₀ R t k) (Set.Icc a b) := by
  simp only [charDetPowerSum_apply]
  refine continuousOn_const.mul (continuousOn_circleIntegral_of_continuousOn hR ?_)
  have hnum : ContinuousOn (fun q : ℝ × ℂ ↦ deriv (charDet P (q.1 : ℂ)) q.2)
      (Set.Icc a b ×ˢ Metric.sphere lam₀ R) :=
    (continuous_deriv_charDet_ofReal P hP_cont).continuousOn
  have hden : ContinuousOn (fun q : ℝ × ℂ ↦ charDet P (q.1 : ℂ) q.2)
      (Set.Icc a b ×ˢ Metric.sphere lam₀ R) :=
    ((continuous_charDet P hP_cont).comp
      (Complex.continuous_ofReal.prodMap continuous_id)).continuousOn
  have hpow : ContinuousOn (fun q : ℝ × ℂ ↦ q.2 ^ k)
      (Set.Icc a b ×ˢ Metric.sphere lam₀ R) :=
    (continuous_snd.pow k).continuousOn
  have hdiv : ContinuousOn
      (fun q : ℝ × ℂ ↦ (deriv (charDet P (q.1 : ℂ)) q.2 / charDet P (q.1 : ℂ) q.2) * q.2 ^ k)
      (Set.Icc a b ×ˢ Metric.sphere lam₀ R) :=
    (hnum.div hden fun q hq ↦ hsphere q.1 hq.1 q.2 hq.2).mul hpow
  refine hdiv.congr fun q _ ↦ ?_
  simp [Function.uncurry, logDeriv_apply]

end ContourPowerSums

/-! ### 3. Weighted Argument Principle, Newton Polynomials, and Local Root Branches -/

section LocalRootBranches

private lemma eq_of_continuousOn_natCast {a b : ℝ} {g : ℝ → ℝ} {N : ℝ → ℕ}
    (hg : ContinuousOn g (Set.Icc a b)) (hN : ∀ t ∈ Set.Icc a b, g t = (N t : ℝ))
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    N x = N y := by
  have hlt_absurd : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → ¬ N u < N v := by
    intro u v hu hv hlt
    have hsub : uIcc u v ⊆ Set.Icc a b := Set.uIcc_subset_Icc hu hv
    have hmem_val : (N u : ℝ) + 1 / 2 ∈ uIcc (g u) (g v) := by
      refine Icc_subset_uIcc ⟨?_, ?_⟩
      · rw [hN u hu]; linarith
      · rw [hN v hv]
        have hle : (N u + 1 : ℝ) ≤ (N v : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
    obtain ⟨s, hs_u, hs_eq⟩ := intermediate_value_uIcc (hg.mono hsub) hmem_val
    have hs_ab : s ∈ Set.Icc a b := hsub hs_u
    rw [hN s hs_ab] at hs_eq
    have htwo : ((2 * N s : ℕ) : ℝ) = ((2 * N u + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hnat : 2 * N s = 2 * N u + 1 := Nat.cast_inj.mp htwo
    omega
  rcases lt_trichotomy (N x) (N y) with hlt | heq | hgt
  · exact absurd hlt (hlt_absurd hx hy)
  · exact heq
  · exact absurd hgt (hlt_absurd hy hx)

private lemma finite_diskZeros {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (lam₀ : ℂ) (R : ℝ) (t : ℝ) :
    {z ∈ Metric.ball lam₀ R | charDet P (t : ℂ) z = 0}.Finite :=
  (finite_zeros_charDet_of_isCompact P hn hP_cont hP_per t (isCompact_closedBall lam₀ R)).subset
    fun _ hz ↦ ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩

private def diskZeroFinset {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (lam₀ : ℂ) (R : ℝ) (t : ℝ) : Finset ℂ :=
  (finite_diskZeros P hn hP_cont hP_per lam₀ R t).toFinset

private lemma mem_diskZeroFinset_iff {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (lam₀ : ℂ) (R : ℝ) (t : ℝ) (z : ℂ) :
    z ∈ diskZeroFinset P hn hP_cont hP_per lam₀ R t ↔
      z ∈ Metric.ball lam₀ R ∧ charDet P (t : ℂ) z = 0 := by
  rw [diskZeroFinset, Set.Finite.mem_toFinset, Set.mem_sep_iff]

private def diskZeroMultiset {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (lam₀ : ℂ) (R : ℝ) (t : ℝ) : Multiset ℂ :=
  (diskZeroFinset P hn hP_cont hP_per lam₀ R t).val.bind fun s ↦
    Multiset.replicate (analyticOrderNatAt (charDet P (t : ℂ)) s) s

private lemma mem_diskZeroMultiset_iff {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (lam₀ : ℂ) (R : ℝ) (t : ℝ) (z : ℂ) :
    z ∈ diskZeroMultiset P hn hP_cont hP_per lam₀ R t ↔
      z ∈ Metric.ball lam₀ R ∧ charDet P (t : ℂ) z = 0 := by
  rw [diskZeroMultiset, Multiset.mem_bind]
  simp only [Finset.mem_val, mem_diskZeroFinset_iff, Multiset.mem_replicate]
  refine ⟨?_, fun hz ↦ ⟨z, hz,
    (analyticOrderNatAt_charDet_pos P hn hP_cont hP_per t hz.2).ne', rfl⟩⟩
  rintro ⟨s, hs, _, rfl⟩
  exact hs

private lemma charDetPowerSum_eq_sum_diskZeroMultiset {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    {lam₀ : ℂ} {R : ℝ} (hR : 0 < R) {t : ℝ}
    (hsphere : ∀ z ∈ Metric.sphere lam₀ R, charDet P (t : ℂ) z ≠ 0) (k : ℕ) :
    charDetPowerSum P lam₀ R t k =
      ((diskZeroMultiset P hn hP_cont hP_per lam₀ R t).map (· ^ k)).sum := by
  classical
  let hfin_big := finite_zeros_charDet_of_isCompact P hn hP_cont hP_per t
    (isCompact_closedBall lam₀ (R + 1))
  let S : Finset ℂ := hfin_big.toFinset
  have hzeros_U : ∀ z ∈ Metric.ball lam₀ (R + 1), charDet P (t : ℂ) z = 0 → z ∈ S := fun z hz h0 ↦
    hfin_big.mem_toFinset.mpr ⟨Metric.ball_subset_closedBall hz, h0⟩
  have hwap := TauCeti.Contour.weightedArgumentPrinciple_circle_of_analyticOnNhd
    (f := charDet P (t : ℂ)) (g := fun z : ℂ ↦ z ^ k) (S := S)
    (U := Metric.ball lam₀ (R + 1)) (c := lam₀) (R := R)
    hR Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith))
    ((analyticOnNhd_charDet P hP_cont (t : ℂ)).mono (Set.subset_univ _))
    hzeros_U hsphere (differentiable_id.pow k).differentiableOn
  simp only [smul_eq_mul] at hwap
  have hfilter_eq : S.filter (· ∈ Metric.ball lam₀ R) =
      diskZeroFinset P hn hP_cont hP_per lam₀ R t := by
    ext z
    simp only [Finset.mem_filter, S, Set.Finite.mem_toFinset, Set.mem_sep_iff,
      mem_diskZeroFinset_iff]
    refine ⟨fun hz ↦ ⟨hz.2, hz.1.2⟩, fun hz ↦ ⟨⟨?_, hz.2⟩, hz.1⟩⟩
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz.1).le.trans (by linarith))
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsum_cancel : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∑ x ∈ diskZeroFinset P hn hP_cont hP_per lam₀ R t,
        2 * (Real.pi : ℂ) * Complex.I * (analyticOrderNatAt (charDet P (t : ℂ)) x : ℂ) * x ^ k =
      ∑ x ∈ diskZeroFinset P hn hP_cont hP_per lam₀ R t,
        (analyticOrderNatAt (charDet P (t : ℂ)) x : ℂ) * x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show 2 * (Real.pi : ℂ) * Complex.I *
          (analyticOrderNatAt (charDet P (t : ℂ)) x : ℂ) * x ^ k =
        (2 * (Real.pi : ℂ) * Complex.I) *
          ((analyticOrderNatAt (charDet P (t : ℂ)) x : ℂ) * x ^ k) by ring,
      inv_mul_cancel_left₀ h2pi]
  rw [charDetPowerSum_apply, hwap, hfilter_eq, hsum_cancel]
  rw [diskZeroMultiset, Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun s _ ↦ ?_
  rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

private lemma card_diskZeroMultiset_cast {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    {lam₀ : ℂ} {R : ℝ} (hR : 0 < R) {t : ℝ}
    (hsphere : ∀ z ∈ Metric.sphere lam₀ R, charDet P (t : ℂ) z ≠ 0) :
    ((diskZeroMultiset P hn hP_cont hP_per lam₀ R t).card : ℂ) =
      charDetPowerSum P lam₀ R t 0 := by
  rw [charDetPowerSum_eq_sum_diskZeroMultiset P hn hP_cont hP_per hR hsphere 0]
  simp

private lemma diskZeroMultiset_isolating_eq_replicate {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    {lam₀ : ℂ} {R : ℝ} (hR : 0 < R) {t₀ : ℝ}
    (hiso : ∀ z ∈ Metric.closedBall lam₀ R, charDet P (t₀ : ℂ) z = 0 ↔ z = lam₀) :
    diskZeroMultiset P hn hP_cont hP_per lam₀ R t₀ =
      Multiset.replicate (analyticOrderNatAt (charDet P (t₀ : ℂ)) lam₀) lam₀ := by
  have hfin_eq : diskZeroFinset P hn hP_cont hP_per lam₀ R t₀ = {lam₀} := by
    ext z
    rw [mem_diskZeroFinset_iff, Finset.mem_singleton]
    refine ⟨fun hz ↦ (hiso z (Metric.ball_subset_closedBall hz.1)).mp hz.2, fun hzeq ↦ ?_⟩
    subst hzeq
    exact ⟨Metric.mem_ball_self hR, (hiso z (Metric.mem_closedBall_self hR.le)).mpr rfl⟩
  simp [diskZeroMultiset, hfin_eq]

/-- Local continuous root branches of `charDet P (t : ℂ)` around any zero `(t₀, lam₀)` (`t₀ : ℝ`):
below any `r_max > 0`, there exist a positive multiplicity `d`, an isolating radius
`R ∈ (0, r_max)`, a quasimomentum half-width `δ > 0`, and `d` continuous curves
`r : Fin d → ℝ → ℂ` on `[t₀ - δ, t₀ + δ]` exhausting all zeros of `charDet P (t : ℂ)` inside
`ball lam₀ R` and coalescing at `lam₀` at `t₀`. -/
theorem exists_local_root_branches_charDet {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (t₀ : ℝ) {lam₀ : ℂ} (h0 : charDet P (t₀ : ℂ) lam₀ = 0)
    {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ (d : ℕ) (R : ℝ) (δ : ℝ) (r : Fin d → ℝ → ℂ),
      0 < d ∧ R ∈ Set.Ioo (0 : ℝ) r_max ∧ 0 < δ ∧
      (∀ j : Fin d, ContinuousOn (r j) (Set.Icc (t₀ - δ) (t₀ + δ))) ∧
      (∀ j : Fin d, r j t₀ = lam₀) ∧
      (∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), ∀ j : Fin d,
        r j t ∈ Metric.ball lam₀ R ∧ charDet P (t : ℂ) (r j t) = 0) ∧
      (∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), ∀ z ∈ Metric.ball lam₀ R,
        charDet P (t : ℂ) z = 0 ↔ ∃ j : Fin d, r j t = z) := by
  let d : ℕ := analyticOrderNatAt (charDet P (t₀ : ℂ)) lam₀
  have hd_pos : 0 < d := analyticOrderNatAt_charDet_pos P hn hP_cont hP_per t₀ h0
  obtain ⟨R, hR_mem, hiso, hsphere₀⟩ :=
    exists_isolating_radius_charDet P hn hP_cont hP_per t₀ h0 hr_max
  have hR_pos : 0 < R := hR_mem.1
  obtain ⟨δ, hδ_pos, hsphere⟩ :=
    exists_sphere_nonvanishing_interval_charDet P hP_cont t₀ lam₀ R hsphere₀
  let I : Set ℝ := Set.Icc (t₀ - δ) (t₀ + δ)
  have ht₀_mem : t₀ ∈ I := ⟨by linarith, by linarith⟩
  let Z : ℝ → Multiset ℂ := diskZeroMultiset P hn hP_cont hP_per lam₀ R
  have hZ_t₀ : Z t₀ = Multiset.replicate d lam₀ :=
    diskZeroMultiset_isolating_eq_replicate P hn hP_cont hP_per hR_pos hiso
  have hcard_t₀ : (Z t₀).card = d := by rw [hZ_t₀, Multiset.card_replicate]
  have hre_cont : ContinuousOn (fun t ↦ (charDetPowerSum P lam₀ R t 0).re) I :=
    Complex.continuous_re.comp_continuousOn
      (continuousOn_charDetPowerSum P hP_cont hR_pos.le hsphere 0)
  have hre_nat : ∀ t ∈ I, (charDetPowerSum P lam₀ R t 0).re = ((Z t).card : ℝ) := fun t ht ↦ by
    rw [← card_diskZeroMultiset_cast P hn hP_cont hP_per hR_pos (hsphere t ht),
      Complex.natCast_re]
  have hcard_eq : ∀ t ∈ I, (Z t).card = d := fun t ht ↦
    (eq_of_continuousOn_natCast hre_cont hre_nat ht ht₀_mem).trans hcard_t₀
  let p : ℝ → ℂ[X] := fun t ↦ TauCeti.newtonPolynomial (charDetPowerSum P lam₀ R t) d
  have hp_monic : ∀ t ∈ I, (p t).Monic ∧ (p t).natDegree = d := fun t _ ↦
    ⟨TauCeti.monic_newtonPolynomial _ d, TauCeti.natDegree_newtonPolynomial _ d⟩
  have hM_cont : ContinuousOn (fun t ↦ charDetPowerSum P lam₀ R t) I :=
    continuousOn_pi.mpr fun k ↦ continuousOn_charDetPowerSum P hP_cont hR_pos.le hsphere k
  have hp_coeff : ∀ i < d, ContinuousOn (fun t ↦ (p t).coeff i) I := fun i hi ↦ by
    have heq : (fun t ↦ (p t).coeff i) = fun t ↦
        (-1 : ℂ) ^ (d - i) * TauCeti.newtonCoeff (charDetPowerSum P lam₀ R t) (d - i) := by
      ext t
      have hsub := TauCeti.coeff_newtonPolynomial_sub (charDetPowerSum P lam₀ R t)
        (Nat.sub_le d i)
      rwa [Nat.sub_sub_self hi.le] at hsub
    rw [heq]
    exact continuousOn_const.mul
      ((TauCeti.continuous_newtonCoeff (d - i)).comp_continuousOn hM_cont)
  obtain ⟨r, hr_cont, hr_prod⟩ :=
    Polynomial.exists_continuousOn_roots_of_monic p hp_monic hp_coeff
  have hroots_eq : ∀ t ∈ I, (Finset.univ : Finset (Fin d)).val.map (fun j ↦ r j t) = Z t := by
    intro t ht
    have hpow_eq : charDetPowerSum P lam₀ R t = fun k ↦ ((Z t).map (· ^ k)).sum :=
      funext fun k ↦ charDetPowerSum_eq_sum_diskZeroMultiset P hn hP_cont hP_per hR_pos
        (hsphere t ht) k
    have hp_roots : (p t).roots = Z t := by
      dsimp only [p]
      rw [hpow_eq, ← hcard_eq t ht, TauCeti.roots_newtonPolynomial_sum_map_pow]
    have hprod_roots : (p t).roots = (Finset.univ : Finset (Fin d)).val.map (fun j ↦ r j t) := by
      rw [hr_prod t ht, Polynomial.roots_prod_X_sub_C_map]
    exact hprod_roots.symm.trans hp_roots
  have hmem_equiv : ∀ t ∈ I, ∀ w : ℂ,
      (∃ j : Fin d, r j t = w) ↔ w ∈ Metric.ball lam₀ R ∧ charDet P (t : ℂ) w = 0 := by
    intro t ht w
    rw [← mem_diskZeroMultiset_iff P hn hP_cont hP_per lam₀ R t w]
    change (∃ j : Fin d, r j t = w) ↔ w ∈ Z t
    rw [← hroots_eq t ht, Multiset.mem_map]; simp
  have hr_in_ball : ∀ t ∈ I, ∀ j : Fin d,
      r j t ∈ Metric.ball lam₀ R ∧ charDet P (t : ℂ) (r j t) = 0 :=
    fun t ht j ↦ (hmem_equiv t ht (r j t)).mp ⟨j, rfl⟩
  have hr_t₀ : ∀ j : Fin d, r j t₀ = lam₀ := fun j ↦
    (hiso (r j t₀) (Metric.ball_subset_closedBall (hr_in_ball t₀ ht₀_mem j).1)).mp
      (hr_in_ball t₀ ht₀_mem j).2
  refine ⟨d, R, δ, r, hd_pos, hR_mem, hδ_pos, hr_cont, hr_t₀, hr_in_ball,
    fun t ht z hz ↦ ⟨fun hz0 ↦ (hmem_equiv t ht z).mpr ⟨hz, hz0⟩,
      fun h ↦ ((hmem_equiv t ht z).mp h).2⟩⟩

/-- Local continuous spectral branches around any eigenvalue
`lam₀ ∈ (quasiperiodicDiffOp P hP_cont (t₀ : ℂ)).spectrum` (`t₀ : ℝ`): below any `r_max > 0`,
there exist a positive branch count `d`, an isolating radius `R ∈ (0, r_max)`, a quasimomentum
half-width `δ > 0`, and `d` continuous curves `r : Fin d → ℝ → ℂ` on `[t₀ - δ, t₀ + δ]`
exhausting `ball lam₀ R ∩ (quasiperiodicDiffOp P hP_cont (t : ℂ)).spectrum` and coalescing at
`lam₀` at `t₀`. -/
theorem exists_local_spectral_branches {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (t₀ : ℝ) {lam₀ : ℂ} (hlam₀ : lam₀ ∈ (quasiperiodicDiffOp P hP_cont (t₀ : ℂ)).spectrum)
    {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ (d : ℕ) (R : ℝ) (δ : ℝ) (r : Fin d → ℝ → ℂ),
      0 < d ∧ R ∈ Set.Ioo (0 : ℝ) r_max ∧ 0 < δ ∧
      (∀ j : Fin d, ContinuousOn (r j) (Set.Icc (t₀ - δ) (t₀ + δ))) ∧
      (∀ j : Fin d, r j t₀ = lam₀) ∧
      (∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), ∀ j : Fin d,
        r j t ∈ Metric.ball lam₀ R ∧
          r j t ∈ (quasiperiodicDiffOp P hP_cont (t : ℂ)).spectrum) ∧
      (∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), ∀ z ∈ Metric.ball lam₀ R,
        z ∈ (quasiperiodicDiffOp P hP_cont (t : ℂ)).spectrum ↔ ∃ j : Fin d, r j t = z) := by
  have h0 : charDet P (t₀ : ℂ) lam₀ = 0 :=
    (mem_spectrum_quasiperiodicDiffOp_iff_charDet_eq_zero P hn hP_cont (t₀ : ℂ) lam₀).mp hlam₀
  obtain ⟨d, R, δ, r, hd, hR, hδ, hr_cont, hr_t₀, hr_mem, hr_iff⟩ :=
    exists_local_root_branches_charDet P hn hP_cont hP_per t₀ h0 hr_max
  refine ⟨d, R, δ, r, hd, hR, hδ, hr_cont, hr_t₀, fun t ht j ↦ ?_, fun t ht z hz ↦ ?_⟩
  · exact ⟨(hr_mem t ht j).1,
      (mem_spectrum_quasiperiodicDiffOp_iff_charDet_eq_zero P hn hP_cont (t : ℂ) _).mpr
        (hr_mem t ht j).2⟩
  · rw [mem_spectrum_quasiperiodicDiffOp_iff_charDet_eq_zero P hn hP_cont (t : ℂ) z]
    exact hr_iff t ht z hz

end LocalRootBranches

/-! ### 4. Continuous `[0, 1]`-Parametrized Floquet Dispersion Curves -/

section SpectralCurvesIcc

/-- Reparametrized continuous `[0, 1]` Floquet dispersion curve passing through any eigenvalue
`lam₀ ∈ (quasiperiodicDiffOp P hP_cont (t₀ : ℂ)).spectrum` at `s = 1 / 2` over a nondegenerate
quasimomentum interval `[t₀ - δ, t₀ + δ]` (`δ > 0`), remaining strictly off the real axis whenever
`lam₀.im ≠ 0`. -/
theorem exists_continuousOn_Icc_spectral_curve {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (t₀ : ℝ) {lam₀ : ℂ} (hlam₀ : lam₀ ∈ (quasiperiodicDiffOp P hP_cont (t₀ : ℂ)).spectrum) :
    ∃ (δ : ℝ) (γ : ℝ → ℂ),
      0 < δ ∧ ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ (1 / 2) = lam₀ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        γ s ∈ (quasiperiodicDiffOp P hP_cont
          (((1 - s) * (t₀ - δ) + s * (t₀ + δ) : ℝ) : ℂ)).spectrum) ∧
      (lam₀.im ≠ 0 → ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).im ≠ 0) := by
  let r_max : ℝ := if lam₀.im = 0 then 1 else |lam₀.im|
  have hr_max : 0 < r_max := by
    dsimp only [r_max]; split_ifs with him0; exacts [zero_lt_one, abs_pos.mpr him0]
  obtain ⟨d, R, δ, r, hd, hR, hδ, hr_cont, hr_t₀, hr_mem, _⟩ :=
    exists_local_spectral_branches P hn hP_cont hP_per t₀ hlam₀ hr_max
  let τ : ℝ → ℝ := fun s ↦ (1 - s) * (t₀ - δ) + s * (t₀ + δ)
  let γ : ℝ → ℂ := fun s ↦ r ⟨0, hd⟩ (τ s)
  have hτ_cont : Continuous τ :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hτ_maps : Set.MapsTo τ (Set.Icc (0 : ℝ) 1) (Set.Icc (t₀ - δ) (t₀ + δ)) := fun s hs ↦
    ⟨by dsimp [τ]; nlinarith [hs.1, hs.2, hδ], by dsimp [τ]; nlinarith [hs.1, hs.2, hδ]⟩
  have hγ_half : γ (1 / 2) = lam₀ := by
    dsimp only [γ, τ]
    rw [show (1 - (1 / 2 : ℝ)) * (t₀ - δ) + (1 / 2 : ℝ) * (t₀ + δ) = t₀ by ring]
    exact hr_t₀ ⟨0, hd⟩
  refine ⟨δ, γ, hδ, (hr_cont ⟨0, hd⟩).comp hτ_cont.continuousOn hτ_maps, hγ_half,
    fun s hs ↦ (hr_mem (τ s) (hτ_maps hs) ⟨0, hd⟩).2, fun him s hs him_zero ↦ ?_⟩
  have hdist : dist (γ s) lam₀ < R := Metric.mem_ball.mp (hr_mem (τ s) (hτ_maps hs) ⟨0, hd⟩).1
  have hR_lt : R < |lam₀.im| := by
    have hlt := hR.2; dsimp only [r_max] at hlt
    rwa [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 him] at hlt
  have him_diff : |(γ s - lam₀).im| ≤ ‖γ s - lam₀‖ := Complex.abs_im_le_norm (γ s - lam₀)
  rw [dist_eq_norm] at hdist
  rw [Complex.sub_im, him_zero, zero_sub, abs_neg] at him_diff
  exact lt_irrefl |lam₀.im| (him_diff.trans_lt (hdist.trans hR_lt))

/-- Specialization of `exists_continuousOn_Icc_spectral_curve` to nonreal Floquet eigenvalues
(`lam₀.im ≠ 0`), producing a continuous `[0, 1]` dispersion curve strictly inside the nonreal
part of the Floquet spectra. -/
theorem exists_continuousOn_Icc_nonreal_spectral_curve {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (t₀ : ℝ) {lam₀ : ℂ} (hlam₀ : lam₀ ∈ (quasiperiodicDiffOp P hP_cont (t₀ : ℂ)).spectrum)
    (him : lam₀.im ≠ 0) :
    ∃ (δ : ℝ) (γ : ℝ → ℂ),
      0 < δ ∧ ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ (1 / 2) = lam₀ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        γ s ∈ (quasiperiodicDiffOp P hP_cont
          (((1 - s) * (t₀ - δ) + s * (t₀ + δ) : ℝ) : ℂ)).spectrum ∧ (γ s).im ≠ 0) := by
  obtain ⟨δ, γ, hδ, hcont, hhalf, hspec, hnonreal⟩ :=
    exists_continuousOn_Icc_spectral_curve P hn hP_cont hP_per t₀ hlam₀
  exact ⟨δ, γ, hδ, hcont, hhalf, fun s hs ↦ ⟨hspec s hs, hnonreal him s hs⟩⟩

end SpectralCurvesIcc

end Papers.arxiv_2303_08703

end
