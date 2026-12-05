module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05042.Defs
public import Papers.arxiv_2302_05042.Thms1To3

import PaperLib.NumberTheory.ModularForms.JacobiTheta.LatticeThetaMinimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Laplace-Superposed Potentials and Applications (Theorem 4 and Corollary 1)

This module formalizes Theorem 4 and the two parts of Corollary 1 of `arXiv:2302.05042` under
standard Lean axioms:

- `thm4_diffGauss`, `thm4_diffGauss_strict`, `thm4_diffGauss_nonvacuous`: hexagonal
  crystallization and strict uniqueness for Laplace-superposed difference-of-Gaussians potentials
  `laplaceDiffGaussPotential a b α P` ($\alpha \ge 1$, $a > 1$, $b \le \sqrt{a}$, $P \ge 0$),
  together with a non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
- `thm4_polyGauss`, `thm4_polyGauss_strict`, `thm4_polyGauss_nonvacuous`: hexagonal
  crystallization and strict uniqueness for Laplace-superposed polynomial-Gaussian potentials
  `laplacePolyGaussPotential b α P` ($\alpha \ge 1$, $b \le 1 / (2\pi)$, $P \ge 0$), together
  with a non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
- `coro1_yukawa`, `coro1_yukawa_strict`: hexagonal crystallization and strict uniqueness for
  difference-of-Yukawa potentials `diffYukawaPotential a b α` ($\alpha \ge 1$, $a > 1$,
  $b \le 1 / \sqrt{a}$).
- `coro1_rationalGauss`, `coro1_rationalGauss_strict`: hexagonal crystallization and strict
  uniqueness for rational-Gaussian potentials `rationalGaussPotential b α` ($\alpha \ge 1$,
  $b \ge 0$).

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042v1`):
  - `\label{Th4}` (`thm4_diffGauss`, `thm4_diffGauss_strict`, `thm4_polyGauss`,
    `thm4_polyGauss_strict`)
  - `\label{Coro1}` (`coro1_yukawa`, `coro1_yukawa_strict`, `coro1_rationalGauss`,
    `coro1_rationalGauss_strict`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Complex Filter MeasureTheory Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Lattice Summands, Uniform Positive Lower Bounds, and Measurability -/

private def qLat (z : ℍ) (p : {p : ℤ × ℤ // p ≠ 0}) : ℝ :=
  ‖(p.1.1 : ℂ) * (z : ℂ) + p.1.2‖ ^ 2 / z.im

private lemma min_im_le_qLat (z : ℍ) (p : {p : ℤ × ℤ // p ≠ 0}) :
    min z.im (1 / z.im) ≤ qLat z p := by
  dsimp only [qLat]
  have hz : 0 < z.im := z.im_pos
  have hnormSq : ‖(p.1.1 : ℂ) * (z : ℂ) + p.1.2‖ ^ 2 =
      ((p.1.1 : ℝ) * z.re + p.1.2) ^ 2 + ((p.1.1 : ℝ) * z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    simp only [add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, add_im, mul_im,
      add_zero]
    rfl
  rw [hnormSq]
  by_cases hm : p.1.1 = 0
  · have hn : p.1.2 ≠ 0 := fun h ↦ p.2 (Prod.ext hm h)
    have hnsq : (1 : ℝ) ≤ (p.1.2 : ℝ) ^ 2 := by
      have habs : (1 : ℝ) ≤ |(p.1.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      nlinarith [sq_abs (p.1.2 : ℝ)]
    have hle :
        1 / z.im ≤ (((p.1.1 : ℝ) * z.re + p.1.2) ^ 2 + ((p.1.1 : ℝ) * z.im) ^ 2) / z.im := by
      rw [hm]
      simp only [Int.cast_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      exact div_le_div_of_nonneg_right hnsq hz.le
    exact (min_le_right _ _).trans hle
  · have hmsq : (1 : ℝ) ≤ (p.1.1 : ℝ) ^ 2 := by
      have habs : (1 : ℝ) ≤ |(p.1.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      nlinarith [sq_abs (p.1.1 : ℝ)]
    have hle :
        z.im ≤ (((p.1.1 : ℝ) * z.re + p.1.2) ^ 2 + ((p.1.1 : ℝ) * z.im) ^ 2) / z.im := by
      have hnum : z.im ^ 2 ≤ ((p.1.1 : ℝ) * z.re + p.1.2) ^ 2 + ((p.1.1 : ℝ) * z.im) ^ 2 := by
        have h1 : z.im ^ 2 ≤ (p.1.1 : ℝ) ^ 2 * z.im ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg z.im) hmsq
        linarith [sq_nonneg ((p.1.1 : ℝ) * z.re + p.1.2),
          show ((p.1.1 : ℝ) * z.im) ^ 2 = (p.1.1 : ℝ) ^ 2 * z.im ^ 2 by ring]
      rw [le_div_iff₀ hz]
      simpa [sq] using hnum
    exact (min_le_left _ _).trans hle

private lemma qLat_pos (z : ℍ) (p : {p : ℤ × ℤ // p ≠ 0}) : 0 < qLat z p :=
  lt_of_lt_of_le (lt_min z.im_pos (one_div_pos.mpr z.im_pos)) (min_im_le_qLat z p)

private def sLat (z : ℍ) : ℝ := min z.im (1 / z.im) / 2

private lemma sLat_pos (z : ℍ) : 0 < sLat z :=
  half_pos (lt_min z.im_pos (one_div_pos.mpr z.im_pos))

private lemma sLat_le_qLat (z : ℍ) (p : {p : ℤ × ℤ // p ≠ 0}) : sLat z ≤ qLat z p :=
  (half_le_self (lt_min z.im_pos (one_div_pos.mpr z.im_pos)).le).trans (min_im_le_qLat z p)

private lemma latticeEnergy_toUnitLattice_eq_tsum (f : ℝ → ℝ) (z : ℍ) :
    latticeEnergy f z.toUnitLattice = ∑' p : {p : ℤ × ℤ // p ≠ 0}, f (qLat z p) := by
  let ψ : {p : ℤ × ℤ // p ≠ 0} ≃ {x : z.toUnitLattice // x ≠ 0} :=
    { toFun := fun p ↦ ⟨z.toUnitLatticeEquiv p.1,
        fun h ↦ p.2 (z.toUnitLatticeEquiv.injective (by simpa only [map_zero] using h))⟩
      invFun := fun x ↦ ⟨z.toUnitLatticeEquiv.symm x.1,
        fun h ↦ x.2 (z.toUnitLatticeEquiv.symm.injective (by simpa only [map_zero] using h))⟩
      left_inv := fun p ↦ Subtype.ext (z.toUnitLatticeEquiv.symm_apply_apply p.1)
      right_inv := fun x ↦ Subtype.ext (z.toUnitLatticeEquiv.apply_symm_apply x.1) }
  rw [latticeEnergy_def, ← ψ.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  change f (‖((z.toUnitLatticeEquiv p.1 : z.toUnitLattice) : ℂ)‖ ^ 2) = f (qLat z p)
  congr 1
  dsimp only [qLat]
  rw [UpperHalfPlane.coe_toUnitLatticeEquiv_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg z.im)), mul_pow, inv_pow,
    Real.sq_sqrt z.im_pos.le, inv_mul_eq_div]

private lemma summable_exp_qLat {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦ Real.exp (-Real.pi * α * qLat z p) :=
  (Real.summable_latticeTheta_term hα z).subtype (fun p : ℤ × ℤ ↦ p ≠ 0)

private lemma summable_qLat_mul_exp_qLat {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦ qLat z p * Real.exp (-Real.pi * α * qLat z p) := by
  have hs : Summable fun p : ℤ × ℤ ↦
      (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) *
        Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
    simpa only [pow_one] using Real.summable_latticeTheta_norm_sq_div_im_pow_mul_exp 1 hα z
  exact hs.subtype (fun p : ℤ × ℤ ↦ p ≠ 0)

private lemma exp_neg_mul_qLat_le {α s x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) {z : ℍ}
    {p : {p : ℤ × ℤ // p ≠ 0}} (hs : s ≤ qLat z p) :
    Real.exp (-Real.pi * α * x * qLat z p) ≤
      Real.exp (Real.pi * α * s) * Real.exp (-Real.pi * α * qLat z p) *
        Real.exp (-Real.pi * α * x * s) := by
  have hle : (qLat z p - s) + x * s ≤ x * qLat z p := by nlinarith [sub_nonneg.mpr hs]
  have hpiα : 0 ≤ Real.pi * α := mul_nonneg Real.pi_pos.le hα.le
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

private lemma aestronglyMeasurable_of_integrableOn_mul {φ P : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_sub : ({x : ℝ | φ x = 0}).Subsingleton)
    (hInt : IntegrableOn (fun x ↦ φ x * P x) (Set.Ioi 1)) :
    AEStronglyMeasurable P (volume.restrict (Set.Ioi 1)) := by
  have hnull : volume {x : ℝ | φ x = 0} = 0 := by
    rcases hφ_sub.eq_empty_or_singleton with h | ⟨x₀, hx₀⟩
    · rw [h, measure_empty]
    · rw [hx₀, measure_singleton]
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioi 1)), φ x ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa using hnull))
  have hmeas : AEMeasurable (fun x ↦ (φ x * P x) / φ x) (volume.restrict (Set.Ioi 1)) :=
    hInt.aestronglyMeasurable.aemeasurable.div hφ_cont.measurable.aemeasurable
  refine hmeas.aestronglyMeasurable.congr ?_
  filter_upwards [hae] with x hx
  exact mul_div_cancel_left₀ (P x) hx

private lemma integral_Ioi_one_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi (1 : ℝ), Real.exp (-c * x) = Real.exp (-c) / c := by
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 / c) * Real.exp (-c * t)) (Real.exp (-c * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    refine ((Real.hasDerivAt_exp (-c * x)).comp x hlin |>.const_mul (-(1 / c))).congr_deriv ?_
    field_simp [hc.ne']
  have htend : Tendsto (fun t : ℝ ↦ -(1 / c) * Real.exp (-c * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-(1 / c))
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Set.Ioi 1) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 1
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [mul_one, zero_sub, div_eq_mul_inv]
  ring

/-! ### 2. Theorem 4, Part 1: Laplace-Superposed Difference of Gaussians -/

private lemma integrableOn_exp_mul_P_of_diffGauss {α a b : ℝ} {P : ℝ → ℝ} (hα : 0 < α)
    (ha : 1 < a) (hP_meas : AEStronglyMeasurable P (volume.restrict (Set.Ioi 1)))
    (hP_nn : ∀ x : ℝ, 0 ≤ P x)
    (hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (Real.exp (-Real.pi * α * x * r) - b * Real.exp (-Real.pi * a * α * x * r)) * P x)
      (Set.Ioi 1))
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.pi * α * x * r) * P x) (Set.Ioi 1) := by
  let φ : ℝ → ℝ → ℝ := fun s x ↦
    Real.exp (-Real.pi * α * x * s) - b * Real.exp (-Real.pi * a * α * x * s)
  have hc : 0 < Real.pi * (a - 1) * α * r :=
    mul_pos (mul_pos (mul_pos Real.pi_pos (by linarith)) hα) hr
  have hev : ∀ᶠ x in atTop, |b| * Real.exp (-(Real.pi * (a - 1) * α * r) * x) ≤ 1 / 2 := by
    have ht : Tendsto (fun x : ℝ ↦ |b| * Real.exp (-(Real.pi * (a - 1) * α * r) * x))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ ↦ -(Real.pi * (a - 1) * α * r) * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul |b|
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨X₀, hX₀⟩ := hev.exists_forall_of_atTop
  let X : ℝ := max 2 X₀
  have hX1 : (1 : ℝ) ≤ X := by linarith [le_max_left (2 : ℝ) X₀]
  let ψ : ℝ → ℝ := fun x ↦ |φ r x| + |φ (r / 2) x|
  have hψ_cont : Continuous ψ := by dsimp only [ψ, φ]; fun_prop
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, ⟨le_rfl, hX1⟩⟩ hψ_cont.continuousOn
  have hδ_pos : 0 < ψ x₀ := by
    by_contra hle
    have hzero : ψ x₀ = 0 := le_antisymm (not_lt.mp hle) (by dsimp only [ψ]; positivity)
    have h1 : φ r x₀ = 0 := abs_eq_zero.mp (by
      have := abs_nonneg (φ r x₀); have := abs_nonneg (φ (r / 2) x₀)
      dsimp [ψ] at hzero; linarith)
    have h2 : φ (r / 2) x₀ = 0 := abs_eq_zero.mp (by
      have := abs_nonneg (φ r x₀); have := abs_nonneg (φ (r / 2) x₀)
      dsimp [ψ] at hzero; linarith)
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_mem.1
    have solve_eq : ∀ s : ℝ, φ s x₀ = 0 → Real.exp (Real.pi * (a - 1) * α * x₀ * s) = b := by
      intro s hs
      dsimp only [φ] at hs
      have hexp : Real.exp (-Real.pi * α * x₀ * s) =
          Real.exp (-Real.pi * a * α * x₀ * s) * Real.exp (Real.pi * (a - 1) * α * x₀ * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul : Real.exp (-Real.pi * a * α * x₀ * s) *
          (Real.exp (Real.pi * (a - 1) * α * x₀ * s) - b) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | he
      · exact absurd h0 (Real.exp_pos _).ne'
      · linarith
    have heq1 := solve_eq r h1
    have heq2 := solve_eq (r / 2) h2
    have hpos : 0 < Real.pi * (a - 1) * α * x₀ :=
      mul_pos (mul_pos (mul_pos Real.pi_pos (by linarith)) hα) hx₀_pos
    have hlt_exp : Real.exp (Real.pi * (a - 1) * α * x₀ * (r / 2)) <
        Real.exp (Real.pi * (a - 1) * α * x₀ * r) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  let C : ℝ := max 2 (1 / ψ x₀)
  have hint_dom : IntegrableOn (fun x : ℝ ↦
      C * (‖φ r x * P x‖ + ‖φ (r / 2) x * P x‖)) (Set.Ioi 1) :=
    ((hInt r hr).norm.add (hInt (r / 2) (half_pos hr)).norm).const_mul C
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-Real.pi * α * x * r) * P x)
      (volume.restrict (Set.Ioi 1)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hP_meas
  refine Integrable.mono hint_dom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  have hPx : 0 ≤ P x := hP_nn x
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hPx),
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_nonneg hPx,
    show C * (|φ r x| * P x + |φ (r / 2) x| * P x) = (C * (|φ r x| + |φ (r / 2) x|)) * P x by
      ring]
  refine mul_le_mul_of_nonneg_right ?_ hPx
  by_cases hxX : x ≤ X
  · have hexp_le : Real.exp (-Real.pi * α * x * r) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
    have h1_le : 1 ≤ (1 / ψ x₀) * (|φ r x| + |φ (r / 2) x|) := by
      rw [one_div_mul_eq_div, one_le_div hδ_pos]
      exact hx₀_min ⟨hx1.le, hxX⟩
    exact hexp_le.trans (h1_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)))
  · have hsmall : |b| * Real.exp (-(Real.pi * (a - 1) * α * r) * x) ≤ 1 / 2 :=
      hX₀ x ((le_max_right (2 : ℝ) X₀).trans (le_of_not_ge hxX))
    have hexp : Real.exp (-Real.pi * a * α * x * r) =
        Real.exp (-Real.pi * α * x * r) * Real.exp (-(Real.pi * (a - 1) * α * r) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod : |b| * Real.exp (-Real.pi * a * α * x * r) ≤
        (1 / 2) * Real.exp (-Real.pi * α * x * r) := by
      rw [hexp, mul_left_comm]
      nlinarith [Real.exp_pos (-Real.pi * α * x * r)]
    have habs : (1 / 2) * Real.exp (-Real.pi * α * x * r) ≤ |φ r x| := by
      dsimp only [φ]
      have htri := abs_sub_abs_le_abs_sub (Real.exp (-Real.pi * α * x * r))
        (b * Real.exp (-Real.pi * a * α * x * r))
      rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)] at htri
      linarith
    have h2 : Real.exp (-Real.pi * α * x * r) ≤ 2 * (|φ r x| + |φ (r / 2) x|) := by
      linarith [abs_nonneg (φ (r / 2) x)]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma latticeEnergy_laplaceDiffGauss_eq_integral {α a b : ℝ} {P : ℝ → ℝ} (hα : 1 ≤ α)
    (ha : 1 < a) (hP_meas : AEStronglyMeasurable P (volume.restrict (Set.Ioi 1)))
    (hP_nn : ∀ x : ℝ, 0 ≤ P x)
    (hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (Real.exp (-Real.pi * α * x * r) - b * Real.exp (-Real.pi * a * α * x * r)) * P x)
      (Set.Ioi 1))
    (z : ℍ) :
    latticeEnergy (laplaceDiffGaussPotential a b α P) z.toUnitLattice =
      ∫ x in Set.Ioi (1 : ℝ),
        latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice * P x := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  let F : {p : ℤ × ℤ // p ≠ 0} → ℝ → ℝ := fun p x ↦
    (Real.exp (-Real.pi * α * x * qLat z p) -
      b * Real.exp (-Real.pi * a * α * x * qLat z p)) * P x
  have hF_int : ∀ p, Integrable (F p) (volume.restrict (Set.Ioi 1)) := fun p ↦
    hInt (qLat z p) (qLat_pos z p)
  have h_exp_int :
      IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.pi * α * x * sLat z) * P x) (Set.Ioi 1) :=
    integrableOn_exp_mul_P_of_diffGauss hα_pos ha hP_meas hP_nn hInt (sLat_pos z)
  let C₀ : ℝ := (1 + |b|) * Real.exp (Real.pi * α * sLat z) *
    ∫ x in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * α * x * sLat z) * P x
  have hF_bound : ∀ p, ∫ x in Set.Ioi (1 : ℝ), ‖F p x‖ ≤
      C₀ * Real.exp (-Real.pi * α * qLat z p) := by
    intro p
    have h_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioi 1)),
        ‖F p x‖ ≤ ((1 + |b|) * Real.exp (Real.pi * α * sLat z) *
            Real.exp (-Real.pi * α * qLat z p)) *
          (Real.exp (-Real.pi * α * x * sLat z) * P x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 ≤ x := le_of_lt hx
      have hPx : 0 ≤ P x := hP_nn x
      have hq_pos : 0 < qLat z p := qLat_pos z p
      have h_abs : |Real.exp (-Real.pi * α * x * qLat z p) -
          b * Real.exp (-Real.pi * a * α * x * qLat z p)| ≤
          (1 + |b|) * Real.exp (-Real.pi * α * x * qLat z p) := by
        have hpi : 0 < Real.pi * α * x * qLat z p :=
          mul_pos (mul_pos (mul_pos Real.pi_pos hα_pos) (zero_lt_one.trans hx)) hq_pos
        have hle_exp : Real.exp (-Real.pi * a * α * x * qLat z p) ≤
            Real.exp (-Real.pi * α * x * qLat z p) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc
          |Real.exp (-Real.pi * α * x * qLat z p) -
              b * Real.exp (-Real.pi * a * α * x * qLat z p)|
              ≤ |Real.exp (-Real.pi * α * x * qLat z p)| +
                  |b * Real.exp (-Real.pi * a * α * x * qLat z p)| := abs_sub _ _
          _ = Real.exp (-Real.pi * α * x * qLat z p) +
                |b| * Real.exp (-Real.pi * a * α * x * qLat z p) := by
              rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ Real.exp (-Real.pi * α * x * qLat z p) +
                |b| * Real.exp (-Real.pi * α * x * qLat z p) := by gcongr
          _ = (1 + |b|) * Real.exp (-Real.pi * α * x * qLat z p) := by ring
      have hexp_le := exp_neg_mul_qLat_le hα_pos hx1 (sLat_le_qLat z p)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hPx]
      calc
        |Real.exp (-Real.pi * α * x * qLat z p) -
            b * Real.exp (-Real.pi * a * α * x * qLat z p)| * P x
            ≤ ((1 + |b|) * Real.exp (-Real.pi * α * x * qLat z p)) * P x :=
          mul_le_mul_of_nonneg_right h_abs hPx
        _ ≤ ((1 + |b|) * (Real.exp (Real.pi * α * sLat z) * Real.exp (-Real.pi * α * qLat z p) *
            Real.exp (-Real.pi * α * x * sLat z))) * P x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hPx
        _ = ((1 + |b|) * Real.exp (Real.pi * α * sLat z) * Real.exp (-Real.pi * α * qLat z p)) *
            (Real.exp (-Real.pi * α * x * sLat z) * P x) := by ring
    have hint_rhs := h_exp_int.const_mul
      ((1 + |b|) * Real.exp (Real.pi * α * sLat z) * Real.exp (-Real.pi * α * qLat z p))
    calc
      ∫ x in Set.Ioi (1 : ℝ), ‖F p x‖
          ≤ ∫ x in Set.Ioi (1 : ℝ),
              ((1 + |b|) * Real.exp (Real.pi * α * sLat z) * Real.exp (-Real.pi * α * qLat z p)) *
                (Real.exp (-Real.pi * α * x * sLat z) * P x) :=
        integral_mono_ae (hF_int p).norm hint_rhs h_ae
      _ = C₀ * Real.exp (-Real.pi * α * qLat z p) := by
        rw [integral_const_mul]; dsimp only [C₀]; ring
  have hF_sum : Summable fun p ↦ ∫ x in Set.Ioi (1 : ℝ), ‖F p x‖ :=
    Summable.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bound
      ((summable_exp_qLat hα_pos z).mul_left C₀)
  have htsum_int := integral_tsum_of_summable_integral_norm hF_int hF_sum
  rw [latticeEnergy_toUnitLattice_eq_tsum]
  calc
    ∑' p : {p : ℤ × ℤ // p ≠ 0}, laplaceDiffGaussPotential a b α P (qLat z p)
        = ∑' p : {p : ℤ × ℤ // p ≠ 0}, ∫ x in Set.Ioi (1 : ℝ), F p x :=
      tsum_congr fun p ↦ laplaceDiffGaussPotential_apply a b α P (qLat z p)
    _ = ∫ x in Set.Ioi (1 : ℝ), ∑' p : {p : ℤ × ℤ // p ≠ 0}, F p x := htsum_int
    _ = ∫ x in Set.Ioi (1 : ℝ),
          latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice * P x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [latticeEnergy_toUnitLattice_eq_tsum, ← tsum_mul_right]
      refine tsum_congr fun p ↦ ?_
      dsimp only [F]
      rw [diffGaussPotential_apply]
      ring_nf

private lemma integrableOn_latticeEnergy_diffGauss_mul_P {α a b : ℝ} {P : ℝ → ℝ} (hα : 1 ≤ α)
    (ha : 1 < a) (hP_meas : AEStronglyMeasurable P (volume.restrict (Set.Ioi 1)))
    (hP_nn : ∀ x : ℝ, 0 ≤ P x)
    (hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (Real.exp (-Real.pi * α * x * r) - b * Real.exp (-Real.pi * a * α * x * r)) * P x)
      (Set.Ioi 1))
    (z : ℍ) :
    IntegrableOn
      (fun x : ℝ ↦ latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice * P x)
      (Set.Ioi 1) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have h_exp_int :
      IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.pi * α * x * sLat z) * P x) (Set.Ioi 1) :=
    integrableOn_exp_mul_P_of_diffGauss hα_pos ha hP_meas hP_nn hInt (sLat_pos z)
  let S : ℝ := (1 + |b|) * Real.exp (Real.pi * α * sLat z) *
    ∑' p : {p : ℤ × ℤ // p ≠ 0}, Real.exp (-Real.pi * α * qLat z p)
  have hcont_θ : ContinuousOn (fun t : ℝ ↦ Real.latticeTheta t z) (Set.Ioi 0) :=
    fun t ht ↦ (Real.hasDerivAt_latticeTheta_fst ht z).continuousAt.continuousWithinAt
  have hcont_L : ContinuousOn
      (fun x : ℝ ↦ latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice)
      (Set.Ioi 1) := by
    have h_eq : Set.EqOn
        (fun x : ℝ ↦ latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice)
        (fun x : ℝ ↦
          Real.latticeTheta (x * α) z - b * Real.latticeTheta (a * (x * α)) z - (1 - b))
        (Set.Ioi 1) := fun x hx ↦
      latticeEnergy_diffGaussPotential_toUnitLattice
        ha_pos (mul_pos (zero_lt_one.trans hx) hα_pos) b z
    refine ContinuousOn.congr ?_ h_eq
    have h1 : ContinuousOn (fun x : ℝ ↦ Real.latticeTheta (x * α) z) (Set.Ioi 1) :=
      hcont_θ.comp (continuous_id.mul continuous_const).continuousOn
        fun x hx ↦ mul_pos (zero_lt_one.trans hx) hα_pos
    have h2 : ContinuousOn (fun x : ℝ ↦ Real.latticeTheta (a * (x * α)) z) (Set.Ioi 1) :=
      hcont_θ.comp (continuous_const.mul (continuous_id.mul continuous_const)).continuousOn
        fun x hx ↦ mul_pos ha_pos (mul_pos (zero_lt_one.trans hx) hα_pos)
    exact (h1.sub (continuousOn_const.mul h2)).sub continuousOn_const
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice * P x)
      (volume.restrict (Set.Ioi 1)) :=
    (hcont_L.aestronglyMeasurable measurableSet_Ioi).mul hP_meas
  refine Integrable.mono (h_exp_int.const_mul S) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := le_of_lt hx
  have hPx : 0 ≤ P x := hP_nn x
  have hS_nonneg : 0 ≤ S := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  have h_term_le : ∀ p : {p : ℤ × ℤ // p ≠ 0},
      |diffGaussPotential a b (x * α) (qLat z p)| ≤
        ((1 + |b|) * Real.exp (Real.pi * α * sLat z) * Real.exp (-Real.pi * α * x * sLat z)) *
          Real.exp (-Real.pi * α * qLat z p) := by
    intro p
    rw [diffGaussPotential_apply]
    have hpi : 0 < Real.pi * (x * α) * qLat z p :=
      mul_pos (mul_pos Real.pi_pos (mul_pos (zero_lt_one.trans hx) hα_pos)) (qLat_pos z p)
    have hle_exp : Real.exp (-Real.pi * a * (x * α) * qLat z p) ≤
        Real.exp (-Real.pi * (x * α) * qLat z p) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h_abs : |Real.exp (-Real.pi * (x * α) * qLat z p) -
        b * Real.exp (-Real.pi * a * (x * α) * qLat z p)| ≤
        (1 + |b|) * Real.exp (-Real.pi * α * x * qLat z p) := by
      calc
        |Real.exp (-Real.pi * (x * α) * qLat z p) -
            b * Real.exp (-Real.pi * a * (x * α) * qLat z p)|
            ≤ |Real.exp (-Real.pi * (x * α) * qLat z p)| +
                |b * Real.exp (-Real.pi * a * (x * α) * qLat z p)| := abs_sub _ _
        _ = Real.exp (-Real.pi * (x * α) * qLat z p) +
              |b| * Real.exp (-Real.pi * a * (x * α) * qLat z p) := by
            rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (-Real.pi * (x * α) * qLat z p) +
              |b| * Real.exp (-Real.pi * (x * α) * qLat z p) := by gcongr
        _ = (1 + |b|) * Real.exp (-Real.pi * α * x * qLat z p) := by ring_nf
    have hexp_le := exp_neg_mul_qLat_le hα_pos hx1 (sLat_le_qLat z p)
    calc
      |Real.exp (-Real.pi * (x * α) * qLat z p) -
          b * Real.exp (-Real.pi * a * (x * α) * qLat z p)|
          ≤ (1 + |b|) * Real.exp (-Real.pi * α * x * qLat z p) := h_abs
      _ ≤ (1 + |b|) * (Real.exp (Real.pi * α * sLat z) * Real.exp (-Real.pi * α * qLat z p) *
          Real.exp (-Real.pi * α * x * sLat z)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((1 + |b|) * Real.exp (Real.pi * α * sLat z) * Real.exp (-Real.pi * α * x * sLat z)) *
          Real.exp (-Real.pi * α * qLat z p) := by ring
  have hsum_abs : Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      |diffGaussPotential a b (x * α) (qLat z p)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) h_term_le
      ((summable_exp_qLat hα_pos z).mul_left _)
  have hle_L : |latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice| ≤
      S * Real.exp (-Real.pi * α * x * sLat z) := by
    rw [latticeEnergy_toUnitLattice_eq_tsum]
    have hnorm_sum : Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
        ‖diffGaussPotential a b (x * α) (qLat z p)‖ := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    calc
      |∑' p : {p : ℤ × ℤ // p ≠ 0}, diffGaussPotential a b (x * α) (qLat z p)|
          ≤ ∑' p : {p : ℤ × ℤ // p ≠ 0}, |diffGaussPotential a b (x * α) (qLat z p)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' p : {p : ℤ × ℤ // p ≠ 0},
          ((1 + |b|) * Real.exp (Real.pi * α * sLat z) * Real.exp (-Real.pi * α * x * sLat z)) *
            Real.exp (-Real.pi * α * qLat z p) :=
        hsum_abs.tsum_le_tsum h_term_le ((summable_exp_qLat hα_pos z).mul_left _)
      _ = S * Real.exp (-Real.pi * α * x * sLat z) := by
        rw [tsum_mul_left]; dsimp only [S]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hPx, Real.norm_of_nonneg (by positivity)]
  calc
    |latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice| * P x
        ≤ (S * Real.exp (-Real.pi * α * x * sLat z)) * P x := mul_le_mul_of_nonneg_right hle_L hPx
    _ = S * (Real.exp (-Real.pi * α * x * sLat z) * P x) := by ring

private lemma aestronglyMeasurable_of_diffGauss_int {α a b : ℝ} {P : ℝ → ℝ}
    (hα_pos : 0 < α) (ha : 1 < a)
    (hInt1 : IntegrableOn (fun x : ℝ ↦
      (Real.exp (-Real.pi * α * x * 1) - b * Real.exp (-Real.pi * a * α * x * 1)) * P x)
      (Set.Ioi 1)) :
    AEStronglyMeasurable P (volume.restrict (Set.Ioi 1)) := by
  let φ₁ : ℝ → ℝ := fun x ↦
    Real.exp (-Real.pi * α * x * 1) - b * Real.exp (-Real.pi * a * α * x * 1)
  have hsub : ({x : ℝ | φ₁ x = 0}).Subsingleton := fun x₁ hx₁ x₂ hx₂ ↦ by
    have hc : 0 < Real.pi * (a - 1) * α := mul_pos (mul_pos Real.pi_pos (by linarith)) hα_pos
    have h_eq : ∀ x : ℝ, φ₁ x = 0 → Real.exp (Real.pi * (a - 1) * α * x) = b := fun x hx ↦ by
      dsimp only [φ₁] at hx
      have hexp : Real.exp (-Real.pi * α * x * 1) =
          Real.exp (-Real.pi * a * α * x * 1) * Real.exp (Real.pi * (a - 1) * α * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul : Real.exp (-Real.pi * a * α * x * 1) *
          (Real.exp (Real.pi * (a - 1) * α * x) - b) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).elim (fun h0 ↦ absurd h0 (Real.exp_pos _).ne') fun h1 ↦ by
        linarith
    exact (Real.exp_strictMono.injective.comp (mul_right_injective₀ hc.ne'))
      ((h_eq x₁ hx₁).trans (h_eq x₂ hx₂).symm)
  exact aestronglyMeasurable_of_integrableOn_mul (by fun_prop) hsub hInt1

/-- Theorem 4 (`\label{Th4}`, Part 1, repaired with `1 < a`): for $\alpha \ge 1$, $a > 1$,
$b \le \sqrt{a}$, and any nonnegative function $P \ge 0$ satisfying the integrability condition
for $f_{\alpha, P}(r) = \int_1^\infty (e^{-\pi \alpha x r} - b e^{-\pi a \alpha x r}) P(x)\,dx$,
any unit-covolume hexagonal lattice minimizes `latticeEnergy (laplaceDiffGaussPotential a b α P)`
among all unit-covolume $2$-dimensional lattices. -/
theorem thm4_diffGauss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α a b : ℝ} {P : ℝ → ℝ} (hα : 1 ≤ α) (ha : 1 < a) (hb : b ≤ Real.sqrt a)
    (hP_nn : ∀ x : ℝ, 0 ≤ P x)
    (hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (Real.exp (-Real.pi * α * x * r) - b * Real.exp (-Real.pi * a * α * x * r)) * P x)
      (Set.Ioi 1))
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1) :
    latticeEnergy (laplaceDiffGaussPotential a b α P) L₀ ≤
      latticeEnergy (laplaceDiffGaussPotential a b α P) L := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hP_meas := aestronglyMeasurable_of_diffGauss_int hα_pos ha (hInt 1 zero_lt_one)
  obtain ⟨z, e, _, he⟩ := exists_closure_fdG_comap_toUnitLattice hdim L hcov
  rw [hL₀.latticeEnergy_eq, ← he, latticeEnergy_comap_linearIsometryEquiv,
    latticeEnergy_laplaceDiffGauss_eq_integral hα ha hP_meas hP_nn hInt
      UpperHalfPlane.hexagonalPoint,
    latticeEnergy_laplaceDiffGauss_eq_integral hα ha hP_meas hP_nn hInt z]
  refine integral_mono_ae
    (integrableOn_latticeEnergy_diffGauss_mul_P hα ha hP_meas hP_nn hInt
      UpperHalfPlane.hexagonalPoint)
    (integrableOn_latticeEnergy_diffGauss_mul_P hα ha hP_meas hP_nn hInt z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := le_of_lt hx
  have hxα_pos : 0 < x * α := mul_pos (zero_lt_one.trans hx) hα_pos
  rw [latticeEnergy_diffGaussPotential_toUnitLattice ha_pos hxα_pos b,
    latticeEnergy_diffGaussPotential_toUnitLattice ha_pos hxα_pos b]
  refine mul_le_mul_of_nonneg_right ?_ (hP_nn x)
  linarith [thm3_upper (by nlinarith : 1 ≤ x * α) ha hb z]

/-- Theorem 4 (`\label{Th4}`, Part 1, strict uniqueness): under the hypotheses of `thm4_diffGauss`,
if $P$ is not almost-everywhere zero on $(1, \infty)$, every non-hexagonal unit-covolume
$2$-dimensional lattice has strictly greater `laplaceDiffGaussPotential a b α P` energy than $L_0$.
-/
theorem thm4_diffGauss_strict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α a b : ℝ} {P : ℝ → ℝ} (hα : 1 ≤ α) (ha : 1 < a) (hb : b ≤ Real.sqrt a)
    (hP_nn : ∀ x : ℝ, 0 ≤ P x) (hP_ne : ¬ (P =ᵐ[volume.restrict (Set.Ioi 1)] 0))
    (hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (Real.exp (-Real.pi * α * x * r) - b * Real.exp (-Real.pi * a * α * x * r)) * P x)
      (Set.Ioi 1))
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1)
    (hne : ¬ IsUnitHexagonalLattice L) :
    latticeEnergy (laplaceDiffGaussPotential a b α P) L₀ <
      latticeEnergy (laplaceDiffGaussPotential a b α P) L := by
  refine lt_of_le_of_ne (thm4_diffGauss hdim hα ha hb hP_nn hInt hL₀ hcov) fun heq ↦ hP_ne ?_
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hP_meas := aestronglyMeasurable_of_diffGauss_int hα_pos ha (hInt 1 zero_lt_one)
  obtain ⟨z, e, he, hnot⟩ := exists_comap_toUnitLattice_not_orbit hdim L hcov hne
  rw [hL₀.latticeEnergy_eq, ← he, latticeEnergy_comap_linearIsometryEquiv,
    latticeEnergy_laplaceDiffGauss_eq_integral hα ha hP_meas hP_nn hInt
      UpperHalfPlane.hexagonalPoint,
    latticeEnergy_laplaceDiffGauss_eq_integral hα ha hP_meas hP_nn hInt z] at heq
  have hint_hex := integrableOn_latticeEnergy_diffGauss_mul_P hα ha hP_meas hP_nn hInt
    UpperHalfPlane.hexagonalPoint
  have hint_z := integrableOn_latticeEnergy_diffGauss_mul_P hα ha hP_meas hP_nn hInt z
  let Δ : ℝ → ℝ := fun x ↦
    (latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice -
      latticeEnergy (diffGaussPotential a b (x * α))
        UpperHalfPlane.hexagonalPoint.toUnitLattice) * P x
  have hint_Δ : IntegrableOn Δ (Set.Ioi 1) := by
    refine IntegrableOn.congr_fun (hint_z.sub hint_hex) (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [Δ, Pi.sub_apply]; ring
  have hΔ_int : ∫ x in Set.Ioi (1 : ℝ), Δ x = 0 := by
    have hsub_eq : ∫ x in Set.Ioi (1 : ℝ), Δ x =
        (∫ x in Set.Ioi (1 : ℝ),
          latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice * P x) -
        ∫ x in Set.Ioi (1 : ℝ),
          latticeEnergy (diffGaussPotential a b (x * α))
            UpperHalfPlane.hexagonalPoint.toUnitLattice * P x := by
      rw [← integral_sub hint_z hint_hex]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [Δ]; ring
    linarith
  have hΔ_pos : ∀ x ∈ Set.Ioi (1 : ℝ),
      0 < latticeEnergy (diffGaussPotential a b (x * α)) z.toUnitLattice -
        latticeEnergy (diffGaussPotential a b (x * α))
          UpperHalfPlane.hexagonalPoint.toUnitLattice := fun x hx ↦ by
    have hx1 : 1 < x := hx
    have hxα_pos : 0 < x * α := mul_pos (zero_lt_one.trans hx1) hα_pos
    rw [latticeEnergy_diffGaussPotential_toUnitLattice ha_pos hxα_pos b,
      latticeEnergy_diffGaussPotential_toUnitLattice ha_pos hxα_pos b]
    linarith [thm3_upper_strict (by nlinarith : 1 ≤ x * α) ha hb hnot]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (hΔ_pos x hx).le (hP_nn x)) hint_Δ).mp hΔ_int
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with x hx hx0
  exact (mul_eq_zero.mp hx0).resolve_left (hΔ_pos x hx).ne'

/-- Joint-satisfiability non-vacuity witness for `thm4_diffGauss` on `EuclideanSpace ℝ (Fin 2)`
with parameters `α = 1`, `a = 2`, `b = 1`, and `P = fun _ ↦ 1`. -/
theorem thm4_diffGauss_nonvacuous :
    ∃ (L₀ L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
        (1 : ℝ) ≤ 1 ∧ (1 : ℝ) < 2 ∧ (1 : ℝ) ≤ Real.sqrt 2 ∧
        (∀ x : ℝ, (0 : ℝ) ≤ (fun _ : ℝ ↦ (1 : ℝ)) x) ∧
        (∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
          (Real.exp (-Real.pi * 1 * x * r) - 1 * Real.exp (-Real.pi * 2 * 1 * x * r)) * 1)
          (Set.Ioi 1)) ∧
        IsUnitHexagonalLattice L₀ ∧ ZLattice.covolume L = 1 ∧
        latticeEnergy (laplaceDiffGaussPotential 2 1 1 (fun _ ↦ 1)) L₀ ≤
          latticeEnergy (laplaceDiffGaussPotential 2 1 1 (fun _ ↦ 1)) L := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨L₀, hdisc₀, hlat₀, hcov₀, hhex₀⟩ := exists_unitHexagonalLattice hdim
  have hb : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (Real.exp (-Real.pi * 1 * x * r) - 1 * Real.exp (-Real.pi * 2 * 1 * x * r)) * 1)
      (Set.Ioi 1) := by
    intro r hr
    have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.pi * 1 * x * r)) (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (a := -(Real.pi * r))
        (neg_lt_zero.mpr (mul_pos Real.pi_pos hr)) 1).congr
        (Filter.Eventually.of_forall fun x ↦ congrArg Real.exp (by ring))
    have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.pi * 2 * 1 * x * r)) (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi * r))
        (neg_lt_zero.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hr)) 1).congr
        (Filter.Eventually.of_forall fun x ↦ congrArg Real.exp (by ring))
    exact (h1.sub (h2.const_mul 1)).mul_const 1
  refine ⟨L₀, L₀, hdisc₀, hlat₀, hdim, le_rfl, by norm_num, hb, fun _ ↦ zero_le_one, hInt,
    hhex₀, hcov₀,
    thm4_diffGauss hdim le_rfl (by norm_num) hb (fun _ ↦ zero_le_one) hInt hhex₀ hcov₀⟩

/-! ### 3. Theorem 4, Part 2: Laplace-Superposed Polynomial-Gaussians -/

private lemma integrableOn_one_add_mul_exp_mul_P_of_polyGauss {α b : ℝ} {P : ℝ → ℝ} (hα : 0 < α)
    (hP_meas : AEStronglyMeasurable P (volume.restrict (Set.Ioi 1)))
    (hP_nn : ∀ x : ℝ, 0 ≤ P x)
    (hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (r * x - b / α) * Real.exp (-Real.pi * α * x * r) * P x) (Set.Ioi 1))
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) * Real.exp (-Real.pi * α * x * r) * P x) (Set.Ioi 1) := by
  let φ : ℝ → ℝ → ℝ := fun s x ↦ (s * x - b / α) * Real.exp (-Real.pi * α * x * s)
  let X : ℝ := max 2 ((2 * |b| / α + 2) / r)
  have hX1 : (1 : ℝ) ≤ X := by linarith [le_max_left (2 : ℝ) ((2 * |b| / α + 2) / r)]
  let ψ : ℝ → ℝ := fun x ↦ |φ r x| + |φ (2 * r) x|
  have hψ_cont : Continuous ψ := by dsimp only [ψ, φ]; fun_prop
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, ⟨le_rfl, hX1⟩⟩ hψ_cont.continuousOn
  have hδ_pos : 0 < ψ x₀ := by
    by_contra hle
    have hzero : ψ x₀ = 0 := le_antisymm (not_lt.mp hle) (by dsimp only [ψ]; positivity)
    have h1 : φ r x₀ = 0 := abs_eq_zero.mp (by
      have := abs_nonneg (φ r x₀); have := abs_nonneg (φ (2 * r) x₀)
      dsimp [ψ] at hzero; linarith)
    have h2 : φ (2 * r) x₀ = 0 := abs_eq_zero.mp (by
      have := abs_nonneg (φ r x₀); have := abs_nonneg (φ (2 * r) x₀)
      dsimp [ψ] at hzero; linarith)
    dsimp only [φ] at h1 h2
    rcases mul_eq_zero.mp h1 with hlin1 | hexp1
    · rcases mul_eq_zero.mp h2 with hlin2 | hexp2
      · have : r * x₀ = 0 := by linarith
        nlinarith [hx₀_mem.1]
      · exact absurd hexp2 (Real.exp_pos _).ne'
    · exact absurd hexp1 (Real.exp_pos _).ne'
  let C : ℝ := max (4 / r) ((1 + X) / ψ x₀)
  have hint_dom : IntegrableOn (fun x : ℝ ↦
      C * (‖φ r x * P x‖ + ‖φ (2 * r) x * P x‖)) (Set.Ioi 1) :=
    ((hInt r hr).norm.add (hInt (2 * r) (by positivity)).norm).const_mul C
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (1 + x) * Real.exp (-Real.pi * α * x * r) * P x)
      (volume.restrict (Set.Ioi 1)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hP_meas
  refine Integrable.mono hint_dom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  have hPx : 0 ≤ P x := hP_nn x
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos (by norm_num) hr) (le_max_left _ _)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hPx),
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul (φ r x), abs_mul (φ (2 * r) x), abs_of_nonneg hPx,
    show C * (|φ r x| * P x + |φ (2 * r) x| * P x) = (C * (|φ r x| + |φ (2 * r) x|)) * P x by
      ring]
  refine mul_le_mul_of_nonneg_right ?_ hPx
  by_cases hxX : x ≤ X
  · have hbound : (1 + x) * Real.exp (-Real.pi * α * x * r) ≤ 1 + X := by
      have hexp : Real.exp (-Real.pi * α * x * r) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpos : 0 ≤ Real.pi * α * x * r := by positivity
        linarith
      nlinarith
    have hle : 1 + X ≤ ((1 + X) / ψ x₀) * (|φ r x| + |φ (2 * r) x|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      exact mul_le_mul_of_nonneg_left (hx₀_min ⟨hx1.le, hxX⟩) (by linarith)
    exact hbound.trans (hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · have hx_gt : X < x := lt_of_not_ge hxX
    have hx2 : 2 ≤ x := (le_max_left (2 : ℝ) _).trans hx_gt.le
    have hrx : (2 * |b| / α + 2) ≤ r * x := by
      rw [mul_comm r x]
      exact (div_le_iff₀ hr).mp ((le_max_right (2 : ℝ) _).trans hx_gt.le)
    have h_abs_lin : (r / 4) * (1 + x) ≤ |r * x - b / α| := by
      have htri : r * x - |b| / α ≤ |r * x - b / α| := by
        have h := abs_sub_abs_le_abs_sub (r * x) (b / α)
        rw [abs_of_pos (mul_pos hr (zero_lt_one.trans hx1)), abs_div, abs_of_pos hα] at h
        linarith
      have hb_le : |b| / α ≤ r * x / 2 := by
        rw [mul_div_assoc] at hrx
        linarith
      nlinarith
    have h_phi : (r / 4) * ((1 + x) * Real.exp (-Real.pi * α * x * r)) ≤ |φ r x| := by
      dsimp only [φ]
      rw [abs_mul, abs_of_pos (Real.exp_pos _),
        show (r / 4) * ((1 + x) * Real.exp (-Real.pi * α * x * r)) =
          ((r / 4) * (1 + x)) * Real.exp (-Real.pi * α * x * r) by ring]
      exact mul_le_mul_of_nonneg_right h_abs_lin (Real.exp_pos _).le
    have h_4r : (1 + x) * Real.exp (-Real.pi * α * x * r) ≤
        (4 / r) * (|φ r x| + |φ (2 * r) x|) := by
      have h1 : (1 + x) * Real.exp (-Real.pi * α * x * r) ≤ (4 / r) * |φ r x| := by
        rw [show (4 / r) * |φ r x| = |φ r x| / (r / 4) by field_simp [hr.ne'],
          le_div_iff₀ (by positivity)]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
        (by positivity))
    exact h_4r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma latticeEnergy_laplacePolyGauss_eq_integral {α b : ℝ} {P : ℝ → ℝ} (hα : 1 ≤ α)
    (hP_meas : AEStronglyMeasurable P (volume.restrict (Set.Ioi 1)))
    (hP_nn : ∀ x : ℝ, 0 ≤ P x)
    (hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (r * x - b / α) * Real.exp (-Real.pi * α * x * r) * P x) (Set.Ioi 1))
    (z : ℍ) :
    latticeEnergy (laplacePolyGaussPotential b α P) z.toUnitLattice =
      ∫ x in Set.Ioi (1 : ℝ),
        x * latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice * P x := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  let F : {p : ℤ × ℤ // p ≠ 0} → ℝ → ℝ := fun p x ↦
    (qLat z p * x - b / α) * Real.exp (-Real.pi * α * x * qLat z p) * P x
  have hF_int : ∀ p, Integrable (F p) (volume.restrict (Set.Ioi 1)) := fun p ↦
    hInt (qLat z p) (qLat_pos z p)
  have h_poly_int :
      IntegrableOn (fun x : ℝ ↦ (1 + x) * Real.exp (-Real.pi * α * x * sLat z) * P x)
        (Set.Ioi 1) :=
    integrableOn_one_add_mul_exp_mul_P_of_polyGauss hα_pos hP_meas hP_nn hInt (sLat_pos z)
  let C₀ : ℝ := Real.exp (Real.pi * α * sLat z) *
    ∫ x in Set.Ioi (1 : ℝ), (1 + x) * Real.exp (-Real.pi * α * x * sLat z) * P x
  have hF_bound : ∀ p, ∫ x in Set.Ioi (1 : ℝ), ‖F p x‖ ≤
      C₀ * ((qLat z p + |b| / α) * Real.exp (-Real.pi * α * qLat z p)) := by
    intro p
    have h_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioi 1)),
        ‖F p x‖ ≤ ((qLat z p + |b| / α) * Real.exp (Real.pi * α * sLat z) *
          Real.exp (-Real.pi * α * qLat z p)) *
          ((1 + x) * Real.exp (-Real.pi * α * x * sLat z) * P x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 ≤ x := le_of_lt hx
      have hPx : 0 ≤ P x := hP_nn x
      have hq_pos : 0 < qLat z p := qLat_pos z p
      have h_lin : |qLat z p * x - b / α| ≤ (qLat z p + |b| / α) * (1 + x) := by
        calc
          |qLat z p * x - b / α| ≤ |qLat z p * x| + |b / α| := abs_sub _ _
          _ = qLat z p * x + |b| / α := by
              rw [abs_of_pos (mul_pos hq_pos (zero_lt_one.trans hx)), abs_div, abs_of_pos hα_pos]
          _ ≤ (qLat z p + |b| / α) * (1 + x) := by nlinarith [div_nonneg (abs_nonneg b) hα_pos.le]
      have hexp_le := exp_neg_mul_qLat_le hα_pos hx1 (sLat_le_qLat z p)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hPx]
      calc
        |qLat z p * x - b / α| * Real.exp (-Real.pi * α * x * qLat z p) * P x
            ≤ ((qLat z p + |b| / α) * (1 + x)) *
                (Real.exp (Real.pi * α * sLat z) * Real.exp (-Real.pi * α * qLat z p) *
                  Real.exp (-Real.pi * α * x * sLat z)) * P x :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h_lin hexp_le (Real.exp_pos _).le (by positivity)) hPx
        _ = ((qLat z p + |b| / α) * Real.exp (Real.pi * α * sLat z) *
              Real.exp (-Real.pi * α * qLat z p)) *
              ((1 + x) * Real.exp (-Real.pi * α * x * sLat z) * P x) := by ring
    have hint_rhs := h_poly_int.const_mul
      ((qLat z p + |b| / α) * Real.exp (Real.pi * α * sLat z) *
        Real.exp (-Real.pi * α * qLat z p))
    calc
      ∫ x in Set.Ioi (1 : ℝ), ‖F p x‖
          ≤ ∫ x in Set.Ioi (1 : ℝ),
              ((qLat z p + |b| / α) * Real.exp (Real.pi * α * sLat z) *
                Real.exp (-Real.pi * α * qLat z p)) *
                ((1 + x) * Real.exp (-Real.pi * α * x * sLat z) * P x) :=
        integral_mono_ae (hF_int p).norm hint_rhs h_ae
      _ = C₀ * ((qLat z p + |b| / α) * Real.exp (-Real.pi * α * qLat z p)) := by
        rw [integral_const_mul]; dsimp only [C₀]; ring
  have hsum_q : Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      C₀ * ((qLat z p + |b| / α) * Real.exp (-Real.pi * α * qLat z p)) :=
    (((summable_qLat_mul_exp_qLat hα_pos z).add
      ((summable_exp_qLat hα_pos z).mul_left (|b| / α))).congr fun p ↦ by ring).mul_left C₀
  have hF_sum : Summable fun p ↦ ∫ x in Set.Ioi (1 : ℝ), ‖F p x‖ :=
    Summable.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bound hsum_q
  have htsum_int := integral_tsum_of_summable_integral_norm hF_int hF_sum
  rw [latticeEnergy_toUnitLattice_eq_tsum]
  calc
    ∑' p : {p : ℤ × ℤ // p ≠ 0}, laplacePolyGaussPotential b α P (qLat z p)
        = ∑' p : {p : ℤ × ℤ // p ≠ 0}, ∫ x in Set.Ioi (1 : ℝ), F p x :=
      tsum_congr fun p ↦ laplacePolyGaussPotential_apply b α P (qLat z p)
    _ = ∫ x in Set.Ioi (1 : ℝ), ∑' p : {p : ℤ × ℤ // p ≠ 0}, F p x := htsum_int
    _ = ∫ x in Set.Ioi (1 : ℝ),
          x * latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice * P x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx_pos : 0 < x := zero_lt_one.trans hx
      rw [latticeEnergy_toUnitLattice_eq_tsum, ← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun p ↦ ?_
      dsimp only [F]
      rw [polyGaussPotential_apply]
      field_simp [hx_pos.ne', hα_pos.ne']

private lemma integrableOn_x_mul_latticeEnergy_polyGauss_mul_P {α b : ℝ} {P : ℝ → ℝ} (hα : 1 ≤ α)
    (hP_meas : AEStronglyMeasurable P (volume.restrict (Set.Ioi 1)))
    (hP_nn : ∀ x : ℝ, 0 ≤ P x)
    (hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (r * x - b / α) * Real.exp (-Real.pi * α * x * r) * P x) (Set.Ioi 1))
    (z : ℍ) :
    IntegrableOn (fun x : ℝ ↦
      x * latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice * P x) (Set.Ioi 1) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have h_poly_int :
      IntegrableOn (fun x : ℝ ↦ (1 + x) * Real.exp (-Real.pi * α * x * sLat z) * P x)
        (Set.Ioi 1) :=
    integrableOn_one_add_mul_exp_mul_P_of_polyGauss hα_pos hP_meas hP_nn hInt (sLat_pos z)
  let S : ℝ := Real.exp (Real.pi * α * sLat z) *
    ∑' p : {p : ℤ × ℤ // p ≠ 0}, (qLat z p + |b| / α) * Real.exp (-Real.pi * α * qLat z p)
  have hcont_W : ContinuousOn (fun t : ℝ ↦ W b t z) (Set.Ioi 0) :=
    (contDiffOn_W_fst b z).continuousOn
  have hcont_L : ContinuousOn
      (fun x : ℝ ↦ x * latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice)
      (Set.Ioi 1) := by
    have h_eq : Set.EqOn
        (fun x : ℝ ↦ x * latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice)
        (fun x : ℝ ↦ x * (W b (x * α) z + b / (x * α))) (Set.Ioi 1) := by
      intro x hx
      dsimp only
      rw [latticeEnergy_polyGaussPotential_toUnitLattice
        (mul_pos (zero_lt_one.trans hx) hα_pos) b z]
    refine ContinuousOn.congr ?_ h_eq
    have hW : ContinuousOn (fun x : ℝ ↦ W b (x * α) z) (Set.Ioi 1) :=
      hcont_W.comp (continuous_id.mul continuous_const).continuousOn
        fun x hx ↦ mul_pos (zero_lt_one.trans hx) hα_pos
    have hdiv : ContinuousOn (fun x : ℝ ↦ b / (x * α)) (Set.Ioi 1) :=
      continuousOn_const.div (continuous_id.mul continuous_const).continuousOn
        fun x hx ↦ (mul_pos (zero_lt_one.trans hx) hα_pos).ne'
    exact continuousOn_id.mul (hW.add hdiv)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ x * latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice * P x)
      (volume.restrict (Set.Ioi 1)) :=
    (hcont_L.aestronglyMeasurable measurableSet_Ioi).mul hP_meas
  refine Integrable.mono (h_poly_int.const_mul S) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := le_of_lt hx
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hPx : 0 ≤ P x := hP_nn x
  have hsum_q : Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      (qLat z p + |b| / α) * Real.exp (-Real.pi * α * qLat z p) :=
    ((summable_qLat_mul_exp_qLat hα_pos z).add
      ((summable_exp_qLat hα_pos z).mul_left (|b| / α))).congr fun p ↦ by ring
  have hS_nonneg : 0 ≤ S := mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun p ↦
    mul_nonneg (add_nonneg (qLat_pos z p).le (div_nonneg (abs_nonneg b) hα_pos.le))
      (Real.exp_pos _).le)
  have h_term_le : ∀ p : {p : ℤ × ℤ // p ≠ 0},
      |x * polyGaussPotential b (x * α) (qLat z p)| ≤
        (Real.exp (Real.pi * α * sLat z) * ((1 + x) * Real.exp (-Real.pi * α * x * sLat z))) *
          ((qLat z p + |b| / α) * Real.exp (-Real.pi * α * qLat z p)) := by
    intro p
    rw [polyGaussPotential_apply]
    have hx_eq : x * ((qLat z p - b / (x * α)) * Real.exp (-Real.pi * (x * α) * qLat z p)) =
        (qLat z p * x - b / α) * Real.exp (-Real.pi * α * x * qLat z p) := by
      field_simp [hx_pos.ne', hα_pos.ne']
    rw [hx_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hq_pos : 0 < qLat z p := qLat_pos z p
    have h_lin : |qLat z p * x - b / α| ≤ (qLat z p + |b| / α) * (1 + x) := by
      calc
        |qLat z p * x - b / α| ≤ |qLat z p * x| + |b / α| := abs_sub _ _
        _ = qLat z p * x + |b| / α := by
            rw [abs_of_pos (mul_pos hq_pos hx_pos), abs_div, abs_of_pos hα_pos]
        _ ≤ (qLat z p + |b| / α) * (1 + x) := by nlinarith [div_nonneg (abs_nonneg b) hα_pos.le]
    have hexp_le := exp_neg_mul_qLat_le hα_pos hx1 (sLat_le_qLat z p)
    calc
      |qLat z p * x - b / α| * Real.exp (-Real.pi * α * x * qLat z p)
          ≤ ((qLat z p + |b| / α) * (1 + x)) *
              (Real.exp (Real.pi * α * sLat z) * Real.exp (-Real.pi * α * qLat z p) *
                Real.exp (-Real.pi * α * x * sLat z)) :=
        mul_le_mul h_lin hexp_le (Real.exp_pos _).le (by positivity)
      _ = (Real.exp (Real.pi * α * sLat z) * ((1 + x) * Real.exp (-Real.pi * α * x * sLat z))) *
            ((qLat z p + |b| / α) * Real.exp (-Real.pi * α * qLat z p)) := by ring
  have hsum_abs : Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      |x * polyGaussPotential b (x * α) (qLat z p)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) h_term_le (hsum_q.mul_left _)
  have hle_L : |x * latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice| ≤
      S * ((1 + x) * Real.exp (-Real.pi * α * x * sLat z)) := by
    rw [latticeEnergy_toUnitLattice_eq_tsum, ← tsum_mul_left]
    have hnorm_sum : Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
        ‖x * polyGaussPotential b (x * α) (qLat z p)‖ := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    calc
      |∑' p : {p : ℤ × ℤ // p ≠ 0}, x * polyGaussPotential b (x * α) (qLat z p)|
          ≤ ∑' p : {p : ℤ × ℤ // p ≠ 0}, |x * polyGaussPotential b (x * α) (qLat z p)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' p : {p : ℤ × ℤ // p ≠ 0},
          (Real.exp (Real.pi * α * sLat z) * ((1 + x) * Real.exp (-Real.pi * α * x * sLat z))) *
            ((qLat z p + |b| / α) * Real.exp (-Real.pi * α * qLat z p)) :=
        hsum_abs.tsum_le_tsum h_term_le (hsum_q.mul_left _)
      _ = S * ((1 + x) * Real.exp (-Real.pi * α * x * sLat z)) := by
        rw [tsum_mul_left]; dsimp only [S]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hPx, Real.norm_of_nonneg (by positivity)]
  calc
    |x * latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice| * P x
        ≤ (S * ((1 + x) * Real.exp (-Real.pi * α * x * sLat z))) * P x :=
      mul_le_mul_of_nonneg_right hle_L hPx
    _ = S * ((1 + x) * Real.exp (-Real.pi * α * x * sLat z) * P x) := by ring

private lemma aestronglyMeasurable_of_polyGauss_int {α b : ℝ} {P : ℝ → ℝ}
    (hInt1 : IntegrableOn (fun x : ℝ ↦
      (1 * x - b / α) * Real.exp (-Real.pi * α * x * 1) * P x) (Set.Ioi 1)) :
    AEStronglyMeasurable P (volume.restrict (Set.Ioi 1)) := by
  let φ₁ : ℝ → ℝ := fun x ↦ (1 * x - b / α) * Real.exp (-Real.pi * α * x * 1)
  have hsub : ({x : ℝ | φ₁ x = 0}).Subsingleton := fun x₁ hx₁ x₂ hx₂ ↦ by
    have h_eq : ∀ x : ℝ, φ₁ x = 0 → x = b / α := fun x hx ↦
      (mul_eq_zero.mp hx).elim (fun h0 ↦ by linarith) fun h1 ↦ absurd h1 (Real.exp_pos _).ne'
    exact (h_eq x₁ hx₁).trans (h_eq x₂ hx₂).symm
  have hInt1' : IntegrableOn (fun x : ℝ ↦ φ₁ x * P x) (Set.Ioi 1) := by
    simpa only [φ₁, mul_assoc] using hInt1
  exact aestronglyMeasurable_of_integrableOn_mul (by fun_prop) hsub hInt1'

/-- Theorem 4 (`\label{Th4}`, Part 2): for $\alpha \ge 1$, $b \le 1 / (2\pi)$, and any nonnegative
function $P \ge 0$ satisfying the integrability condition for
$g_{\alpha, P}(r) = \int_1^\infty (r x - b / \alpha) e^{-\pi \alpha x r} P(x)\,dx$, any
unit-covolume hexagonal lattice minimizes `latticeEnergy (laplacePolyGaussPotential b α P)` among
all unit-covolume $2$-dimensional lattices. -/
theorem thm4_polyGauss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α b : ℝ} {P : ℝ → ℝ} (hα : 1 ≤ α) (hb : b ≤ 1 / (2 * Real.pi))
    (hP_nn : ∀ x : ℝ, 0 ≤ P x)
    (hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (r * x - b / α) * Real.exp (-Real.pi * α * x * r) * P x) (Set.Ioi 1))
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1) :
    latticeEnergy (laplacePolyGaussPotential b α P) L₀ ≤
      latticeEnergy (laplacePolyGaussPotential b α P) L := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hP_meas := aestronglyMeasurable_of_polyGauss_int (hInt 1 zero_lt_one)
  obtain ⟨z, e, _, he⟩ := exists_closure_fdG_comap_toUnitLattice hdim L hcov
  rw [hL₀.latticeEnergy_eq, ← he, latticeEnergy_comap_linearIsometryEquiv,
    latticeEnergy_laplacePolyGauss_eq_integral hα hP_meas hP_nn hInt
      UpperHalfPlane.hexagonalPoint,
    latticeEnergy_laplacePolyGauss_eq_integral hα hP_meas hP_nn hInt z]
  refine integral_mono_ae
    (integrableOn_x_mul_latticeEnergy_polyGauss_mul_P hα hP_meas hP_nn hInt
      UpperHalfPlane.hexagonalPoint)
    (integrableOn_x_mul_latticeEnergy_polyGauss_mul_P hα hP_meas hP_nn hInt z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := le_of_lt hx
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hxα_pos : 0 < x * α := mul_pos hx_pos hα_pos
  rw [latticeEnergy_polyGaussPotential_toUnitLattice hxα_pos b,
    latticeEnergy_polyGaussPotential_toUnitLattice hxα_pos b]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hx_pos.le) (hP_nn x)
  linarith [thm30_le (by nlinarith : 1 ≤ x * α) hb z]

/-- Theorem 4 (`\label{Th4}`, Part 2, strict uniqueness): under the hypotheses of `thm4_polyGauss`,
if $P$ is not almost-everywhere zero on $(1, \infty)$, every non-hexagonal unit-covolume
$2$-dimensional lattice has strictly greater `laplacePolyGaussPotential b α P` energy than $L_0$. -/
theorem thm4_polyGauss_strict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α b : ℝ} {P : ℝ → ℝ} (hα : 1 ≤ α) (hb : b ≤ 1 / (2 * Real.pi))
    (hP_nn : ∀ x : ℝ, 0 ≤ P x) (hP_ne : ¬ (P =ᵐ[volume.restrict (Set.Ioi 1)] 0))
    (hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (r * x - b / α) * Real.exp (-Real.pi * α * x * r) * P x) (Set.Ioi 1))
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1)
    (hne : ¬ IsUnitHexagonalLattice L) :
    latticeEnergy (laplacePolyGaussPotential b α P) L₀ <
      latticeEnergy (laplacePolyGaussPotential b α P) L := by
  refine lt_of_le_of_ne (thm4_polyGauss hdim hα hb hP_nn hInt hL₀ hcov) fun heq ↦ hP_ne ?_
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hP_meas := aestronglyMeasurable_of_polyGauss_int (hInt 1 zero_lt_one)
  obtain ⟨z, e, he, hnot⟩ := exists_comap_toUnitLattice_not_orbit hdim L hcov hne
  rw [hL₀.latticeEnergy_eq, ← he, latticeEnergy_comap_linearIsometryEquiv,
    latticeEnergy_laplacePolyGauss_eq_integral hα hP_meas hP_nn hInt
      UpperHalfPlane.hexagonalPoint,
    latticeEnergy_laplacePolyGauss_eq_integral hα hP_meas hP_nn hInt z] at heq
  have hint_hex := integrableOn_x_mul_latticeEnergy_polyGauss_mul_P hα hP_meas hP_nn hInt
    UpperHalfPlane.hexagonalPoint
  have hint_z := integrableOn_x_mul_latticeEnergy_polyGauss_mul_P hα hP_meas hP_nn hInt z
  let Δ : ℝ → ℝ := fun x ↦
    x * (latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice -
      latticeEnergy (polyGaussPotential b (x * α))
        UpperHalfPlane.hexagonalPoint.toUnitLattice) * P x
  have hint_Δ : IntegrableOn Δ (Set.Ioi 1) := by
    refine IntegrableOn.congr_fun (hint_z.sub hint_hex) (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [Δ, Pi.sub_apply]; ring
  have hΔ_int : ∫ x in Set.Ioi (1 : ℝ), Δ x = 0 := by
    have hsub_eq : ∫ x in Set.Ioi (1 : ℝ), Δ x =
        (∫ x in Set.Ioi (1 : ℝ),
          x * latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice * P x) -
        ∫ x in Set.Ioi (1 : ℝ),
          x * latticeEnergy (polyGaussPotential b (x * α))
            UpperHalfPlane.hexagonalPoint.toUnitLattice * P x := by
      rw [← integral_sub hint_z hint_hex]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [Δ]; ring
    linarith
  have hΔ_pos : ∀ x ∈ Set.Ioi (1 : ℝ),
      0 < x * (latticeEnergy (polyGaussPotential b (x * α)) z.toUnitLattice -
        latticeEnergy (polyGaussPotential b (x * α))
          UpperHalfPlane.hexagonalPoint.toUnitLattice) := fun x hx ↦ by
    have hx1 : 1 < x := hx
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hxα_pos : 0 < x * α := mul_pos hx_pos hα_pos
    rw [latticeEnergy_polyGaussPotential_toUnitLattice hxα_pos b,
      latticeEnergy_polyGaussPotential_toUnitLattice hxα_pos b]
    refine mul_pos hx_pos ?_
    have hstrict := thm30_strict (by nlinarith : 1 ≤ x * α) hb
      (Or.inl (by nlinarith : 1 < x * α)) hnot
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (hΔ_pos x hx).le (hP_nn x)) hint_Δ).mp hΔ_int
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with x hx hx0
  exact (mul_eq_zero.mp hx0).resolve_left (hΔ_pos x hx).ne'

/-- Joint-satisfiability non-vacuity witness for `thm4_polyGauss` on `EuclideanSpace ℝ (Fin 2)`
with parameters `α = 1`, `b = 0`, and `P = fun _ ↦ 1`. -/
theorem thm4_polyGauss_nonvacuous :
    ∃ (L₀ L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
        (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / (2 * Real.pi) ∧
        (∀ x : ℝ, (0 : ℝ) ≤ (fun _ : ℝ ↦ (1 : ℝ)) x) ∧
        (∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
          (r * x - 0 / 1) * Real.exp (-Real.pi * 1 * x * r) * 1) (Set.Ioi 1)) ∧
        IsUnitHexagonalLattice L₀ ∧ ZLattice.covolume L = 1 ∧
        latticeEnergy (laplacePolyGaussPotential 0 1 (fun _ ↦ 1)) L₀ ≤
          latticeEnergy (laplacePolyGaussPotential 0 1 (fun _ ↦ 1)) L := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨L₀, hdisc₀, hlat₀, hcov₀, hhex₀⟩ := exists_unitHexagonalLattice hdim
  have hb : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (r * x - 0 / 1) * Real.exp (-Real.pi * 1 * x * r) * 1) (Set.Ioi 1) := by
    intro r hr
    let c : ℝ := Real.pi * r
    have hc : 0 < c := mul_pos Real.pi_pos hr
    have hdom : IntegrableOn (fun x : ℝ ↦ (2 * r / c) * Real.exp (-(c / 2) * x)) (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc)) 1).const_mul (2 * r / c)
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ (r * x - 0 / 1) * Real.exp (-Real.pi * 1 * x * r) * 1)
        (volume.restrict (Set.Ioi 1)) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    refine Integrable.mono hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hexp_ge : (c / 2) * x + 1 ≤ Real.exp ((c / 2) * x) := Real.add_one_le_exp _
    have hx_le : x ≤ (2 / c) * Real.exp ((c / 2) * x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have h_le :
        r * x * Real.exp (-Real.pi * 1 * x * r) ≤ (2 * r / c) * Real.exp (-(c / 2) * x) := by
      have hexp_eq : Real.exp ((c / 2) * x) * Real.exp (-Real.pi * 1 * x * r) =
          Real.exp (-(c / 2) * x) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
      calc
        r * x * Real.exp (-Real.pi * 1 * x * r)
            ≤ r * ((2 / c) * Real.exp ((c / 2) * x)) * Real.exp (-Real.pi * 1 * x * r) := by
          gcongr
        _ = (2 * r / c) * (Real.exp ((c / 2) * x) * Real.exp (-Real.pi * 1 * x * r)) := by ring
        _ = (2 * r / c) * Real.exp (-(c / 2) * x) := by rw [hexp_eq]
    simp only [zero_div, sub_zero, mul_one]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    simpa only [mul_one] using h_le
  refine ⟨L₀, L₀, hdisc₀, hlat₀, hdim, le_rfl, hb, fun _ ↦ zero_le_one, hInt, hhex₀, hcov₀,
    thm4_polyGauss hdim le_rfl hb (fun _ ↦ zero_le_one) hInt hhex₀ hcov₀⟩

/-! ### 4. Corollary 1: Difference-of-Yukawa and Rational-Gaussian Potentials -/

private lemma not_ae_zero_of_forall_Ioi_ne_zero {P : ℝ → ℝ} (hP : ∀ x > 1, P x ≠ 0) :
    ¬ (P =ᵐ[volume.restrict (Set.Ioi 1)] 0) := fun h0 ↦ by
  have hsub : Measure.restrict volume (Set.Ioi (1 : ℝ)) (Set.Ioo 1 2) = 0 :=
    measure_mono_null (fun x hx ↦ hP x hx.1) (ae_iff.mp h0)
  rw [Measure.restrict_apply measurableSet_Ioo, Set.Ioo_inter_Ioi, max_eq_left le_rfl,
    Real.volume_Ioo] at hsub
  norm_num at hsub

/-- Corollary 1 (`\label{Coro1}`, Yukawa difference, strict uniqueness): for $\alpha \ge 1$,
$a > 1$, and $b \le 1 / \sqrt{a}$, every non-hexagonal unit-covolume $2$-dimensional lattice has
strictly greater `diffYukawaPotential a b α` energy than $L_0$. -/
theorem coro1_yukawa_strict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α a b : ℝ} (hα : 1 ≤ α) (ha : 1 < a) (hb : b ≤ 1 / Real.sqrt a)
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1)
    (hne : ¬ IsUnitHexagonalLattice L) :
    latticeEnergy (diffYukawaPotential a b α) L₀ <
      latticeEnergy (diffYukawaPotential a b α) L := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hb' : a * b ≤ Real.sqrt a := by
    have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    calc a * b ≤ a * (1 / Real.sqrt a) := mul_le_mul_of_nonneg_left hb ha_pos.le
      _ = Real.sqrt a := by
        rw [mul_one_div, div_eq_iff hsqrt_pos.ne']
        exact (Real.mul_self_sqrt ha_pos.le).symm
  have hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
      (Real.exp (-Real.pi * α * x * r) - (a * b) * Real.exp (-Real.pi * a * α * x * r)) * 1)
      (Set.Ioi 1) := fun r hr ↦ by
    have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.pi * α * x * r)) (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (a := -(Real.pi * α * r))
        (neg_lt_zero.mpr (mul_pos (mul_pos Real.pi_pos hα_pos) hr)) 1).congr
        (Filter.Eventually.of_forall fun x ↦ congrArg Real.exp (by ring))
    have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.pi * a * α * x * r)) (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (a := -(Real.pi * a * α * r))
        (neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos Real.pi_pos ha_pos) hα_pos) hr)) 1).congr
        (Filter.Eventually.of_forall fun x ↦ congrArg Real.exp (by ring))
    exact (h1.sub (h2.const_mul (a * b))).mul_const 1
  have h_laplace_eq : ∀ {r : ℝ}, 0 < r →
      laplaceDiffGaussPotential a (a * b) α (fun _ ↦ 1) r =
        (1 / (Real.pi * α)) * diffYukawaPotential a b α r := fun {r} hr ↦ by
    have hc1 : 0 < Real.pi * α * r := mul_pos (mul_pos Real.pi_pos hα_pos) hr
    have hc2 : 0 < Real.pi * a * α * r := mul_pos (mul_pos (mul_pos Real.pi_pos ha_pos) hα_pos) hr
    have hint1 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc1) 1
    have hint2 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc2) 1
    rw [laplaceDiffGaussPotential_apply, setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦ Real.exp (-(Real.pi * α * r) * x) -
        (a * b) * Real.exp (-(Real.pi * a * α * r) * x)) (fun _ _ ↦ by ring_nf),
      integral_sub hint1 (hint2.const_mul (a * b)), integral_const_mul,
      integral_Ioi_one_exp_neg_mul hc1, integral_Ioi_one_exp_neg_mul hc2,
      diffYukawaPotential_apply]
    field_simp [Real.pi_ne_zero, hα_pos.ne', ha_pos.ne', hr.ne']
  have h_energy_eq : ∀ {L' : Submodule ℤ E},
      latticeEnergy (laplaceDiffGaussPotential a (a * b) α (fun _ ↦ 1)) L' =
        (1 / (Real.pi * α)) * latticeEnergy (diffYukawaPotential a b α) L' := fun {L'} ↦ by
    rw [latticeEnergy_def, latticeEnergy_def, ← tsum_mul_left]
    refine tsum_congr fun v ↦
      h_laplace_eq (pow_pos (norm_pos_iff.mpr fun h ↦ v.2 (Subtype.ext h)) 2)
  have hthm4 := thm4_diffGauss_strict hdim hα ha hb' (fun _ ↦ zero_le_one)
    (not_ae_zero_of_forall_Ioi_ne_zero fun _ _ ↦ one_ne_zero) hInt hL₀ hcov hne
  rw [h_energy_eq, h_energy_eq] at hthm4
  exact lt_of_mul_lt_mul_left hthm4 (one_div_pos.mpr (mul_pos Real.pi_pos hα_pos)).le

/-- Corollary 1 (`\label{Coro1}`, Yukawa difference): for $\alpha \ge 1$, $a > 1$, and
$b \le 1 / \sqrt{a}$, any unit-covolume hexagonal lattice minimizes
`latticeEnergy (diffYukawaPotential a b α)` among all unit-covolume $2$-dimensional lattices. -/
theorem coro1_yukawa {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α a b : ℝ} (hα : 1 ≤ α) (ha : 1 < a) (hb : b ≤ 1 / Real.sqrt a)
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1) :
    latticeEnergy (diffYukawaPotential a b α) L₀ ≤
      latticeEnergy (diffYukawaPotential a b α) L := by
  by_cases hhex : IsUnitHexagonalLattice L
  · rw [hL₀.latticeEnergy_eq, hhex.latticeEnergy_eq]
  · exact (coro1_yukawa_strict hdim hα ha hb hL₀ hcov hhex).le

/-- Corollary 1 (`\label{Coro1}`, rational-Gaussian potential, strict uniqueness): for
$\alpha \ge 1$ and $b \ge 0$, every non-hexagonal unit-covolume $2$-dimensional lattice has
strictly greater `rationalGaussPotential b α` energy than $L_0$. -/
theorem coro1_rationalGauss_strict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α b : ℝ} (hα : 1 ≤ α) (hb : 0 ≤ b)
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1)
    (hne : ¬ IsUnitHexagonalLattice L) :
    latticeEnergy (rationalGaussPotential b α) L₀ <
      latticeEnergy (rationalGaussPotential b α) L := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have h_eq : ∀ {L' : Submodule ℤ E},
        latticeEnergy (rationalGaussPotential 0 α) L' =
          latticeEnergy (diffGaussPotential 2 0 α) L' := fun {L'} ↦ by
      rw [latticeEnergy_def, latticeEnergy_def]
      refine tsum_congr fun v ↦ ?_
      have hr : 0 < ‖((v : L') : E)‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr fun h ↦ v.2 (Subtype.ext h)) 2
      rw [rationalGaussPotential_apply, diffGaussPotential_apply, add_zero, div_self hr.ne',
        mul_one, zero_mul, sub_zero]
    rw [h_eq, h_eq]
    exact thm3_lattice_strict hdim hα (by norm_num : (1 : ℝ) < 2) (Real.sqrt_nonneg 2) hL₀ hcov hne
  · let P : ℝ → ℝ := fun x ↦ if 0 < x then x⁻¹ * Real.exp (-Real.pi * α * b * x) else 0
    have hP_nn : ∀ x : ℝ, 0 ≤ P x := fun x ↦ by
      dsimp only [P]; split_ifs with hx <;> [positivity; exact le_rfl]
    have hP_ne : ¬ (P =ᵐ[volume.restrict (Set.Ioi 1)] 0) :=
      not_ae_zero_of_forall_Ioi_ne_zero fun x hx ↦ by
        have hx0 : 0 < x := zero_lt_one.trans hx
        simp only [P, hx0, ↓reduceIte]
        exact mul_ne_zero (inv_ne_zero hx0.ne') (Real.exp_ne_zero _)
    have hInt : ∀ r : ℝ, 0 < r → IntegrableOn (fun x : ℝ ↦
        (r * x - 0 / α) * Real.exp (-Real.pi * α * x * r) * P x) (Set.Ioi 1) := fun r hr ↦ by
      have hc : 0 < Real.pi * α * (r + b) :=
        mul_pos (mul_pos Real.pi_pos hα_pos) (add_pos hr hb_pos)
      refine IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 1).const_mul r)
        (fun x hx ↦ ?_) measurableSet_Ioi
      have hx0 : 0 < x := zero_lt_one.trans hx
      simp only [P, hx0, ↓reduceIte, zero_div, sub_zero]
      have hexp : Real.exp (-Real.pi * α * x * r) * Real.exp (-Real.pi * α * b * x) =
          Real.exp (-(Real.pi * α * (r + b)) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      symm
      calc r * x * Real.exp (-Real.pi * α * x * r) * (x⁻¹ * Real.exp (-Real.pi * α * b * x))
        _ = r * (x * x⁻¹) *
              (Real.exp (-Real.pi * α * x * r) * Real.exp (-Real.pi * α * b * x)) := by ring
        _ = r * Real.exp (-(Real.pi * α * (r + b)) * x) := by
              rw [mul_inv_cancel₀ hx0.ne', mul_one, hexp]
    have h_laplace_eq : ∀ {r : ℝ}, 0 < r →
        laplacePolyGaussPotential 0 α P r =
          (1 / (Real.pi * α * Real.exp (Real.pi * α * b))) * rationalGaussPotential b α r :=
      fun {r} hr ↦ by
        have hc : 0 < Real.pi * α * (r + b) :=
          mul_pos (mul_pos Real.pi_pos hα_pos) (add_pos hr hb_pos)
        rw [laplacePolyGaussPotential_apply, setIntegral_congr_fun measurableSet_Ioi
          (g := fun x : ℝ ↦ r * Real.exp (-(Real.pi * α * (r + b)) * x)) (fun x hx ↦ by
            have hx0 : 0 < x := zero_lt_one.trans hx
            simp only [P, hx0, ↓reduceIte, zero_div, sub_zero]
            have hexp : Real.exp (-Real.pi * α * x * r) * Real.exp (-Real.pi * α * b * x) =
                Real.exp (-(Real.pi * α * (r + b)) * x) := by rw [← Real.exp_add]; congr 1; ring
            calc r * x * Real.exp (-Real.pi * α * x * r) * (x⁻¹ * Real.exp (-Real.pi * α * b * x))
              _ = r * (x * x⁻¹) *
                    (Real.exp (-Real.pi * α * x * r) * Real.exp (-Real.pi * α * b * x)) := by ring
              _ = r * Real.exp (-(Real.pi * α * (r + b)) * x) := by
                    rw [mul_inv_cancel₀ hx0.ne', mul_one, hexp]),
          integral_const_mul, integral_Ioi_one_exp_neg_mul hc, rationalGaussPotential_apply]
        have hexp_eq : Real.exp (-(Real.pi * α * (r + b))) =
            Real.exp (-Real.pi * α * r) / Real.exp (Real.pi * α * b) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        rw [hexp_eq]
        field_simp [Real.pi_ne_zero, hα_pos.ne', (add_pos hr hb_pos).ne',
          (Real.exp_pos (Real.pi * α * b)).ne']
    have h_energy_eq : ∀ {L' : Submodule ℤ E},
        latticeEnergy (laplacePolyGaussPotential 0 α P) L' =
          (1 / (Real.pi * α * Real.exp (Real.pi * α * b))) *
            latticeEnergy (rationalGaussPotential b α) L' := fun {L'} ↦ by
      rw [latticeEnergy_def, latticeEnergy_def, ← tsum_mul_left]
      exact tsum_congr fun v ↦
        h_laplace_eq (pow_pos (norm_pos_iff.mpr fun h ↦ v.2 (Subtype.ext h)) 2)
    have hthm4 := thm4_polyGauss_strict hdim hα (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      hP_nn hP_ne hInt hL₀ hcov hne
    rw [h_energy_eq, h_energy_eq] at hthm4
    exact lt_of_mul_lt_mul_left hthm4 (by positivity)

/-- Corollary 1 (`\label{Coro1}`, rational-Gaussian potential): for $\alpha \ge 1$ and $b \ge 0$,
any unit-covolume hexagonal lattice minimizes `latticeEnergy (rationalGaussPotential b α)` among
all unit-covolume $2$-dimensional lattices. -/
theorem coro1_rationalGauss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α b : ℝ} (hα : 1 ≤ α) (hb : 0 ≤ b)
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1) :
    latticeEnergy (rationalGaussPotential b α) L₀ ≤
      latticeEnergy (rationalGaussPotential b α) L := by
  by_cases hhex : IsUnitHexagonalLattice L
  · rw [hL₀.latticeEnergy_eq, hhex.latticeEnergy_eq]
  · exact (coro1_rationalGauss_strict hdim hα hb hL₀ hcov hhex).le

end Papers.arxiv_2302_05042
