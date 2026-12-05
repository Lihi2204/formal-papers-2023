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
public import Papers.arxiv_2302_05042.HorizontalExpansions
public import Papers.arxiv_2302_05042.HorizontalMonotonicity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Errata Counterexamples for Theorem 4, Theorem 3.2, and Section 3.1 Estimates

This module formalizes five explicit counterexamples demonstrating missing hypotheses or unscaled
inequalities in literal compiled statements of `arXiv:2302.05042v1`, under standard Lean axioms:

1. `thm32_alpha_one_counterexample`: at $\alpha = 1$, $\mathcal{W}_{1/(2\pi)}(1; z) \equiv 0$, so
   its horizontal derivative vanishes on $\mathcal{D}_{\mathcal{G}}$ rather than being strictly
   negative.
2. `thm4_missing_a_ge_one_counterexample`: when $0 < a < 1$ (specifically $a = 1/4$, $b = 1/2$,
   $\alpha = 4$, $P = \mathbf{1}_{[1, 2]}$), a tall lattice at $z_{\mathrm{rect}} = 3i$ has
   strictly lower energy than the hexagonal lattice, showing that Theorem 4 requires $a > 1$
   (or $a \ge 1$).
3. `lemma310_counterexample` and `lemma311_counterexample`: at $\alpha = 11/10$, $y = 1$,
   $x = 1/8$, and $m = n = 2$, the diagonal factor $\sin(2 m^2 \pi x) = \sin \pi = 0$ vanishes
   while the off-diagonal tail series is strictly positive, refuting the literal bound with
   $|\sin(2 m^2 \pi x)|$.
4. `lemma39_exp_counterexample`: at $\alpha = 11/10$ and
   $z = 1/4 + i \in \mathcal{D}_{\mathcal{G}}$, the double sine series is bounded above by
   $221 / 2500 < 21 / 200$, showing that the literal lower bound $(1/2)(\alpha^2 - 1)\sin(2\pi x)$
   omits the exponential damping factor $e^{-\pi y (\alpha + \alpha^{-1})}$.
5. `lemma37_counterexample`: at $\alpha = 3$, $y = 1$, $x = 1/4$ (with $z = 1/4 + i \in
   \mathcal{D}_{\mathcal{G}}$), replacing the prefactor $e^{-\alpha \pi y}$ by the literal
   $e^{-2\pi y}$ in Lemma 3.7 yields a strictly larger right-hand side than
   $-\partial_x \mathcal{W}_{1/(2\pi)}(3; 1/4 + i)$.

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042`):
  - Section 1: `\label{Th4}` (`thm4_missing_a_ge_one_counterexample`).
  - Section 3: `\label{Th32}` (`thm32_alpha_one_counterexample`).
  - Section 3.1: `\label{Lemma37}` (`lemma37_counterexample`), `\label{Lemma39}`
    (`lemma39_exp_counterexample`), `\label{Lemma310}` (`lemma310_counterexample`), and
    `\label{Lemma311}` (`lemma311_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Complex Filter Set Topology
open MeasureTheory hiding IsFundamentalDomain
open scoped Real UpperHalfPlane

/-! ### 1. Counterexample to Literal Theorem 3.2 at $\alpha = 1$ -/

private lemma one_fourth_add_I_coe :
    (UpperHalfPlane.ofComplex ((1 / 4 : ℝ) + Complex.I) : ℂ) = (1 / 4 : ℝ) + Complex.I :=
  congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simp))

private lemma one_fourth_add_I_re :
    (UpperHalfPlane.ofComplex ((1 / 4 : ℝ) + Complex.I)).re = 1 / 4 := by
  rw [← UpperHalfPlane.coe_re, one_fourth_add_I_coe]; simp

private lemma one_fourth_add_I_im :
    (UpperHalfPlane.ofComplex ((1 / 4 : ℝ) + Complex.I)).im = 1 := by
  rw [← UpperHalfPlane.coe_im, one_fourth_add_I_coe]; simp

private lemma one_fourth_add_I_mem_fdG :
    UpperHalfPlane.ofComplex ((1 / 4 : ℝ) + Complex.I) ∈ fdG := by
  rw [mem_fdG_iff, one_fourth_add_I_coe, one_fourth_add_I_re]
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [Complex.normSq_apply]; simp

/-- Counterexample to the literal inequality $\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; z) < 0$
for $\alpha \ge 1$ in Theorem 3.2: at $\alpha = 1$, $\mathcal{W}_{1/(2\pi)}(1; z)$ vanishes
identically on $\mathbb{H}$, so its horizontal derivative is $0$. -/
theorem thm32_alpha_one_counterexample :
    ∃ (α : ℝ) (z : ℍ), 1 ≤ α ∧ z ∈ fdG ∧
      0 ≤ deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I)))
        z.re := by
  let z : ℍ := UpperHalfPlane.ofComplex ((1 / 4 : ℝ) + Complex.I)
  refine ⟨1, z, le_rfl, one_fourth_add_I_mem_fdG, ?_⟩
  have hzero : (fun t : ℝ ↦
      W (1 / (2 * Real.pi)) 1 (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I))) =
      fun _ ↦ 0 := by ext t; exact W_one_div_two_pi_one _
  rw [hzero, deriv_const']

/-! ### 2. Counterexample to Literal Theorem 4 Without $a \ge 1$ -/

private def thm4P : ℝ → ℝ := Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ (1 : ℝ))

private lemma thm4_integrableOn (r : ℝ) :
    IntegrableOn (fun x : ℝ ↦
      (Real.exp (-Real.pi * 4 * x * r) -
        (1 / 2 : ℝ) * Real.exp (-Real.pi * (1 / 4) * 4 * x * r)) * thm4P x) (Set.Ioi 1) := by
  let h : ℝ → ℝ := fun x ↦
    Real.exp (-Real.pi * 4 * x * r) - (1 / 2 : ℝ) * Real.exp (-Real.pi * (1 / 4) * 4 * x * r)
  have heq : (fun x : ℝ ↦ h x * thm4P x) = Set.indicator (Set.Icc (1 : ℝ) 2) h := by
    ext x; by_cases hx : x ∈ Set.Icc (1 : ℝ) 2 <;> simp [thm4P, hx]
  rw [heq]
  have hcont : Continuous h := by dsimp only [h]; fun_prop
  exact ((integrable_indicator_iff measurableSet_Icc).mpr hcont.integrableOn_Icc).integrableOn

private lemma intervalIntegral_exp_mul (c : ℝ) (hc : c ≠ 0) :
    (∫ x in (1 : ℝ)..2, Real.exp (c * x)) = (Real.exp (2 * c) - Real.exp c) / c := by
  have hd : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun t : ℝ ↦ Real.exp (c * t) / c) (Real.exp (c * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    simpa [mul_div_cancel_right₀ _ hc] using hlin.exp.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 1 2)]
  ring_nf

private lemma thm4_potential_eq_intervalIntegral (r : ℝ) :
    laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P r =
      ∫ x in (1 : ℝ)..2, (Real.exp (-4 * Real.pi * r * x) -
        (1 / 2 : ℝ) * Real.exp (-Real.pi * r * x)) := by
  rw [laplaceDiffGaussPotential_apply]
  have heq : (fun x : ℝ ↦
        (Real.exp (-Real.pi * 4 * x * r) -
          (1 / 2 : ℝ) * Real.exp (-Real.pi * (1 / 4) * 4 * x * r)) * thm4P x) =
      Set.indicator (Set.Icc (1 : ℝ) 2)
        (fun x ↦
          Real.exp (-4 * Real.pi * r * x) - (1 / 2 : ℝ) * Real.exp (-Real.pi * r * x)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
    · simp only [thm4P, Set.indicator_of_mem hx, mul_one]
      rw [show -Real.pi * 4 * x * r = -4 * Real.pi * r * x by ring,
        show -Real.pi * (1 / 4) * 4 * x * r = -Real.pi * r * x by ring]
    · simp [thm4P, hx]
  have hinter : Set.Ioi (1 : ℝ) ∩ Set.Icc (1 : ℝ) 2 = Set.Ioc (1 : ℝ) 2 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.le, h2⟩⟩
  rw [heq, MeasureTheory.setIntegral_indicator measurableSet_Icc, hinter,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]

private lemma thm4_potential_eq {r : ℝ} (hr : 0 < r) :
    laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P r =
      (Real.exp (-4 * Real.pi * r) - Real.exp (-8 * Real.pi * r)) / (4 * Real.pi * r) -
        (1 / 2 : ℝ) *
          ((Real.exp (-Real.pi * r) - Real.exp (-2 * Real.pi * r)) / (Real.pi * r)) := by
  rw [thm4_potential_eq_intervalIntegral, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 1 2)
      (Continuous.intervalIntegrable (by fun_prop) 1 2),
    intervalIntegral.integral_const_mul,
    intervalIntegral_exp_mul (-4 * Real.pi * r)
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hr.ne'),
    intervalIntegral_exp_mul (-Real.pi * r)
      (mul_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) hr.ne'),
    show 2 * (-4 * Real.pi * r) = -8 * Real.pi * r by ring,
    show 2 * (-Real.pi * r) = -2 * Real.pi * r by ring]
  field_simp [Real.pi_ne_zero, hr.ne']; ring

private lemma thm4_potential_nonpos {r : ℝ} (hr : (1 / 3 : ℝ) ≤ r) :
    laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P r ≤ 0 := by
  rw [thm4_potential_eq_intervalIntegral,
    ← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := 2) (μ := volume)]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) 1 2) intervalIntegrable_const fun x hx ↦ ?_
  have hrx : (1 / 3 : ℝ) ≤ r * x := by nlinarith [hx.1]
  have h3x : (1 : ℝ) ≤ 3 * Real.pi * (r * x) := by nlinarith [Real.pi_gt_three]
  have hexp3 : Real.exp (-3 * Real.pi * r * x) < 1 / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt Real.exp_neg_one_lt_half
  have hexp_add : Real.exp (-Real.pi * r * x) * Real.exp (-3 * Real.pi * r * x) =
      Real.exp (-4 * Real.pi * r * x) := by rw [← Real.exp_add]; congr 1; ring
  rw [← hexp_add, mul_comm (1 / 2 : ℝ), ← mul_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)

private lemma thm4_potential_abs_le {r : ℝ} (hr : 0 < r) :
    |laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P r| ≤
      (3 / 2 : ℝ) * Real.exp (-Real.pi * r) := by
  rw [thm4_potential_eq_intervalIntegral]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := (2 : ℝ))
    (C := (3 / 2 : ℝ) * Real.exp (-Real.pi * r))
    (f := fun x : ℝ ↦
      Real.exp (-4 * Real.pi * r * x) - (1 / 2 : ℝ) * Real.exp (-Real.pi * r * x))
    fun x hx ↦ ?_
  · rw [Real.norm_eq_abs] at hle
    simpa only [show |(2 : ℝ) - 1| = 1 by norm_num, mul_one] using hle
  · have hx1 : 1 ≤ x := (Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ hx).1.le
    have hrx : r ≤ r * x := by nlinarith
    have h1 : Real.exp (-4 * Real.pi * r * x) ≤ Real.exp (-Real.pi * r) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have h2 : Real.exp (-Real.pi * r * x) ≤ Real.exp (-Real.pi * r) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    linarith

private lemma thm4_potential_ge_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    -(1 / (2 * Real.pi)) * Real.exp (-Real.pi * r) ≤
      laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P r := by
  rw [thm4_potential_eq (zero_lt_one.trans_le hr)]
  have h1 : 0 ≤ (Real.exp (-4 * Real.pi * r) - Real.exp (-8 * Real.pi * r)) / (4 * Real.pi * r) :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))) (by positivity)
  have h2 : (Real.exp (-Real.pi * r) - Real.exp (-2 * Real.pi * r)) / (Real.pi * r) ≤
      Real.exp (-Real.pi * r) / Real.pi :=
    div_le_div₀ (Real.exp_pos _).le (by linarith [Real.exp_pos (-2 * Real.pi * r)])
      Real.pi_pos (by nlinarith [Real.pi_pos])
  have h3 : (1 / 2 : ℝ) * (Real.exp (-Real.pi * r) / Real.pi) =
      (1 / (2 * Real.pi)) * Real.exp (-Real.pi * r) := by ring
  linarith

private lemma thm4_potential_one_third_lt :
    2 * laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P (1 / 3) < -(1 / 5 : ℝ) := by
  let u : ℝ := Real.exp (-Real.pi / 3)
  have hu_lo : (35 / 100 : ℝ) < u := by
    have h2 : (0.9528 : ℝ) < Real.exp (1 - Real.pi / 3) := by
      linarith [Real.pi_lt_d4, Real.add_one_le_exp (1 - Real.pi / 3)]
    have hmul := mul_lt_mul'' Real.exp_neg_one_gt_d9 h2 (by norm_num) (by norm_num)
    rw [← Real.exp_add, show (-1 : ℝ) + (1 - Real.pi / 3) = -Real.pi / 3 by ring] at hmul
    linarith
  have hu_hi : u < (352 / 1000 : ℝ) := by
    have hle : Real.pi / 3 ≤ Real.exp (Real.pi / 3 - 1) := by
      linarith [Real.add_one_le_exp (Real.pi / 3 - 1)]
    have hinv : Real.exp (1 - Real.pi / 3) ≤ 3 / Real.pi := by
      rw [show (1 : ℝ) - Real.pi / 3 = -(Real.pi / 3 - 1) by ring, Real.exp_neg,
        show (3 : ℝ) / Real.pi = (Real.pi / 3)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by positivity) hle
    have h2 := hinv.trans_lt (div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d4)
    have hmul := mul_lt_mul'' Real.exp_neg_one_lt_d9 h2 (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add, show (-1 : ℝ) + (1 - Real.pi / 3) = -Real.pi / 3 by ring] at hmul
    linarith
  have hsub_gt : (2275 / 10000 : ℝ) < u - u ^ 2 := by nlinarith
  have hu4_lt : u ^ 4 - u ^ 8 < (16 / 1000 : ℝ) := by
    have h4 := pow_lt_pow_left₀ hu_hi (Real.exp_pos _).le (by norm_num : 4 ≠ 0)
    linarith [show (352 / 1000 : ℝ) ^ 4 < 16 / 1000 by norm_num, show 0 ≤ u ^ 8 by positivity]
  have hnum : (u ^ 4 - u ^ 8) / 4 - (u - u ^ 2) / 2 < -(109 / 1000 : ℝ) := by linarith
  have hval : laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P (1 / 3) =
      ((u ^ 4 - u ^ 8) / 4 - (u - u ^ 2) / 2) / (Real.pi / 3) := by
    rw [thm4_potential_eq (by norm_num : (0 : ℝ) < 1 / 3)]
    have he2 : Real.exp (-2 * Real.pi * (1 / 3)) = u ^ 2 := by
      dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have he4 : Real.exp (-4 * Real.pi * (1 / 3)) = u ^ 4 := by
      dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have he8 : Real.exp (-8 * Real.pi * (1 / 3)) = u ^ 8 := by
      dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have he1 : Real.exp (-Real.pi * (1 / 3)) = u := by dsimp only [u]; ring_nf
    rw [he1, he2, he4, he8]; field_simp [Real.pi_ne_zero]
  have hlt_pi : ((u ^ 4 - u ^ 8) / 4 - (u - u ^ 2) / 2) / (Real.pi / 3) < -(1 / 10 : ℝ) := by
    rw [div_lt_iff₀ (by positivity : 0 < Real.pi / 3)]; nlinarith [Real.pi_lt_d4]
  linarith

private lemma norm_toUnitLatticeEquiv_sq (z : ℍ) (p : ℤ × ℤ) :
    ‖((z.toUnitLatticeEquiv p : z.toUnitLattice) : ℂ)‖ ^ 2 =
      ‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im := by
  rw [UpperHalfPlane.coe_toUnitLatticeEquiv_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg z.im)), mul_pow, inv_pow,
    Real.sq_sqrt z.im_pos.le, inv_mul_eq_div]

private lemma latticeEnergy_toUnitLattice_eq (f : ℝ → ℝ) (z : ℍ) :
    latticeEnergy f z.toUnitLattice =
      ∑' p : {p : ℤ × ℤ // p ≠ 0}, f (‖(p.1.1 : ℂ) * (z : ℂ) + p.1.2‖ ^ 2 / z.im) := by
  let φ := z.toUnitLatticeEquiv
  let ψ : {p : ℤ × ℤ // p ≠ 0} ≃ {v : z.toUnitLattice // v ≠ 0} :=
    { toFun := fun p ↦ ⟨φ p.1, fun h ↦ p.2 (φ.injective (by simpa using h))⟩
      invFun := fun v ↦ ⟨φ.symm v.1, fun h ↦ v.2 (φ.symm.injective (by simpa using h))⟩
      left_inv := fun p ↦ Subtype.ext (φ.symm_apply_apply p.1)
      right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1) }
  rw [latticeEnergy_def, ← ψ.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  change f (‖((φ p.1 : z.toUnitLattice) : ℂ)‖ ^ 2) = _
  rw [norm_toUnitLatticeEquiv_sq]

private lemma summable_thm4_toUnitLattice (z : ℍ) :
    Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P
        (‖(p.1.1 : ℂ) * (z : ℂ) + p.1.2‖ ^ 2 / z.im) := by
  have hsum_sub : Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      (3 / 2 : ℝ) * Real.exp (-Real.pi * 1 * (‖(p.1.1 : ℂ) * (z : ℂ) + p.1.2‖ ^ 2 / z.im)) :=
    ((Real.summable_latticeTheta_term zero_lt_one z).mul_left (3 / 2 : ℝ)).subtype _
  refine hsum_sub.of_norm_bounded fun p ↦ ?_
  have hpos : 0 < ‖(p.1.1 : ℂ) * (z : ℂ) + p.1.2‖ ^ 2 / z.im := by
    have hne : (p.1.1 : ℂ) * (z : ℂ) + p.1.2 ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        UpperHalfPlane.coe_im, zero_mul, add_zero, Complex.zero_im] at him
      have hp1 : p.1.1 = 0 :=
        Int.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right z.im_ne_zero)
      rw [hp1, Int.cast_zero, zero_mul, zero_add] at h
      exact p.2 (Prod.ext hp1 (Int.cast_eq_zero.mp h))
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) z.im_pos
  rw [Real.norm_eq_abs]
  simpa only [mul_one] using thm4_potential_abs_le hpos

private lemma int_sq_ge_one_of_ne_zero {m : ℤ} (hm : m ≠ 0) : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ m ^ 2 := by rcases (by omega : m ≤ -1 ∨ 1 ≤ m) with h | h <;> nlinarith
  exact_mod_cast this

private lemma thm4_rect_energy_lt :
    latticeEnergy (laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P)
        (UpperHalfPlane.ofComplex ((3 : ℝ) * Complex.I)).toUnitLattice < -(1 / 5 : ℝ) := by
  let z_rect : ℍ := UpperHalfPlane.ofComplex ((3 : ℝ) * Complex.I)
  have hcoe : (z_rect : ℂ) = ((3 : ℝ) : ℂ) * Complex.I :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simp))
  have zim : z_rect.im = 3 := by rw [← UpperHalfPlane.coe_im, hcoe]; simp
  have hnorm_formula : ∀ p : ℤ × ℤ,
      ‖(p.1 : ℂ) * (z_rect : ℂ) + p.2‖ ^ 2 / z_rect.im =
        3 * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 / 3 := by
    intro p
    have hre : ((p.1 : ℂ) * (z_rect : ℂ) + p.2).re = (p.2 : ℝ) := by rw [hcoe]; simp
    have him' : ((p.1 : ℂ) * (z_rect : ℂ) + p.2).im = 3 * (p.1 : ℝ) := by
      rw [hcoe]; simp [mul_comm]
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him', zim]; ring
  have hge_third : ∀ p : {p : ℤ × ℤ // p ≠ 0},
      (1 / 3 : ℝ) ≤ ‖(p.1.1 : ℂ) * (z_rect : ℂ) + p.1.2‖ ^ 2 / z_rect.im := by
    rintro ⟨⟨m, n⟩, hmn⟩; rw [hnorm_formula]
    by_cases hm : m = 0
    · have hn1 := int_sq_ge_one_of_ne_zero fun h ↦ hmn (Prod.ext hm h)
      nlinarith [sq_nonneg (m : ℝ)]
    · have hm1 := int_sq_ge_one_of_ne_zero hm
      nlinarith [sq_nonneg (n : ℝ)]
  let g : {p : ℤ × ℤ // p ≠ 0} → ℝ := fun p ↦
    laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P
      (‖(p.1.1 : ℂ) * (z_rect : ℂ) + p.1.2‖ ^ 2 / z_rect.im)
  let p₁ : {p : ℤ × ℤ // p ≠ 0} := ⟨(0, 1), by decide⟩
  let p₂ : {p : ℤ × ℤ // p ≠ 0} := ⟨(0, -1), by decide⟩
  have hle_sum : (∑' p, g p) ≤ g p₁ + g p₂ := by
    have h := (summable_thm4_toUnitLattice z_rect).neg.sum_le_tsum
      ({p₁, p₂} : Finset {p : ℤ × ℤ // p ≠ 0})
      fun p _ ↦ neg_nonneg.mpr (thm4_potential_nonpos (hge_third p))
    rw [Finset.sum_pair (by decide : p₁ ≠ p₂), tsum_neg] at h
    change -g p₁ + -g p₂ ≤ -(∑' p, g p) at h
    linarith
  have hp1_val : g p₁ = laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P (1 / 3) := by
    dsimp only [g, p₁]; rw [hnorm_formula (0, 1)]; norm_num
  have hp2_val : g p₂ = laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P (1 / 3) := by
    dsimp only [g, p₂]; rw [hnorm_formula (0, -1)]; norm_num
  rw [latticeEnergy_toUnitLattice_eq]
  change (∑' p, g p) < -(1 / 5 : ℝ)
  linarith [thm4_potential_one_third_lt]

private lemma jacobiThetaThree_inv_sqrt_three_lt :
    Real.jacobiTheta₃ (1 / Real.sqrt 3) < (67 / 50 : ℝ) := by
  have hsqrt_lt : Real.sqrt 3 < (17321 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hq : Real.exp (-Real.pi / Real.sqrt 3) < (41 / 250 : ℝ) := by
    have hinv : (10000 / 17321 : ℝ) < 1 / Real.sqrt 3 := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have hle : Real.exp (-Real.pi / Real.sqrt 3) ≤ Real.exp (-Real.pi * (10000 / 17321 : ℝ)) := by
      rw [Real.exp_le_exp, show -Real.pi / Real.sqrt 3 = -Real.pi * (1 / Real.sqrt 3) by ring]
      exact mul_le_mul_of_nonpos_left hinv.le (by linarith [Real.pi_pos])
    exact hle.trans_lt (Real.exp_neg_pi_mul_lt_of_bound (10000 / 17321) (41 / 250) 3
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
  let a : ℕ → ℝ := fun k ↦ Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / Real.sqrt 3))
  have hstep : ∀ k : ℕ, a (k + 1) ≤ (1 / 200 : ℝ) * a k := fun k ↦ by
    have hdiff : a (k + 1) ≤ (Real.exp (-Real.pi / Real.sqrt 3)) ^ 3 * a k := by
      dsimp only [a]; rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have h3 : (3 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Real.pi / Real.sqrt 3)
      linarith [show -Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * (1 / Real.sqrt 3) -
          (3 * (-Real.pi / Real.sqrt 3) + -Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / Real.sqrt 3)) =
          3 * (Real.pi / Real.sqrt 3) -
            (Real.pi / Real.sqrt 3) * (((k + 2 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) by ring]
    have hq3 : (Real.exp (-Real.pi / Real.sqrt 3)) ^ 3 ≤ (1 / 200 : ℝ) := by
      linarith [pow_le_pow_left₀ (Real.exp_pos _).le hq.le 3,
        show (41 / 250 : ℝ) ^ 3 ≤ 1 / 200 by norm_num]
    exact hdiff.trans (mul_le_mul_of_nonneg_right hq3 (Real.exp_pos _).le)
  have hgeom := (Real.summable_and_tsum_le_geom (a := a) (r := (1 / 200 : ℝ))
    (fun _ ↦ (Real.exp_pos _).le) (by norm_num) (by norm_num) hstep).2
  have ha0 : a 0 = Real.exp (-Real.pi / Real.sqrt 3) := by
    dsimp only [a]; congr 1; push_cast; ring
  have hpsi : Real.riemannPsi (1 / Real.sqrt 3) < (17 / 100 : ℝ) := by
    rw [Real.riemannPsi_def]
    calc ∑' k : ℕ, a k ≤ a 0 / (1 - 1 / 200 : ℝ) := hgeom
      _ < (41 / 250 : ℝ) / (1 - 1 / 200 : ℝ) := div_lt_div_of_pos_right (ha0 ▸ hq) (by norm_num)
      _ < (17 / 100 : ℝ) := by norm_num
  rw [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (by positivity)]; linarith

private lemma thm4_hex_energy_gt :
    -(13 / 100 : ℝ) <
      latticeEnergy (laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P)
        UpperHalfPlane.hexagonalPoint.toUnitLattice := by
  let z₀ : ℍ := UpperHalfPlane.hexagonalPoint
  let c : ℝ := 1 / Real.sqrt 3
  have hc : 0 < c := by positivity
  have hnorm_formula : ∀ p : ℤ × ℤ,
      ‖(p.1 : ℂ) * (z₀ : ℂ) + p.2‖ ^ 2 / z₀.im =
        (2 / Real.sqrt 3) * ((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) := by
    intro p
    have hre : ((p.1 : ℂ) * (z₀ : ℂ) + p.2).re = (p.1 : ℝ) / 2 + (p.2 : ℝ) := by
      rw [UpperHalfPlane.coe_hexagonalPoint]; simp; ring
    have him : ((p.1 : ℂ) * (z₀ : ℂ) + p.2).im = (p.1 : ℝ) * (Real.sqrt 3 / 2) := by
      rw [UpperHalfPlane.coe_hexagonalPoint]; simp
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him,
      UpperHalfPlane.hexagonalPoint_im]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; nlinarith
  have hge_one : ∀ p : {p : ℤ × ℤ // p ≠ 0},
      1 ≤ ‖(p.1.1 : ℂ) * (z₀ : ℂ) + p.1.2‖ ^ 2 / z₀.im := by
    rintro ⟨⟨m, n⟩, hmn⟩; rw [hnorm_formula]
    have hquad_int : 1 ≤ m ^ 2 + m * n + n ^ 2 := by
      have : 0 < 2 * (m ^ 2 + m * n + n ^ 2) := by
        rw [show 2 * (m ^ 2 + m * n + n ^ 2) = m ^ 2 + n ^ 2 + (m + n) ^ 2 by ring]
        rcases eq_or_ne m 0 with rfl | hm
        · have := sq_pos_of_ne_zero fun h ↦ hmn (Prod.ext rfl h); positivity
        · have := sq_pos_of_ne_zero hm; positivity
      omega
    have hquad : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 := by
      exact_mod_cast hquad_int
    have hsqrt_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have htwo : 1 ≤ 2 / Real.sqrt 3 :=
      (one_le_div (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt_lt.le
    nlinarith
  have hge_diag : ∀ p : ℤ × ℤ,
      c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ ‖(p.1 : ℂ) * (z₀ : ℂ) + p.2‖ ^ 2 / z₀.im := by
    intro ⟨m, n⟩
    rw [hnorm_formula, show (2 : ℝ) / Real.sqrt 3 = 2 * c by dsimp [c]; ring]
    have hsq :
        (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≤ 2 * ((m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((m : ℝ) + (n : ℝ))]
    nlinarith [hc]
  let g : {p : ℤ × ℤ // p ≠ 0} → ℝ := fun p ↦
    laplaceDiffGaussPotential (1 / 4) (1 / 2) 4 thm4P
      (‖(p.1.1 : ℂ) * (z₀ : ℂ) + p.1.2‖ ^ 2 / z₀.im)
  let maj : {p : ℤ × ℤ // p ≠ 0} → ℝ := fun p ↦
    -(1 / (2 * Real.pi)) * Real.exp (-Real.pi * c * ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2))
  have hsum1 := Real.summable_exp_neg_pi_mul_sq_int hc
  have hexp_mul : ∀ p : ℤ × ℤ,
      Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * c) * Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * c) =
        Real.exp (-Real.pi * c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := fun p ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hfull_sum : Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) :=
    (hsum1.mul_of_nonneg hsum1 (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le)).congr hexp_mul
  have hle_pt : ∀ p : {p : ℤ × ℤ // p ≠ 0}, maj p ≤ g p := fun p ↦ by
    have h2 := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hge_diag p.1] :
      -Real.pi * (‖(p.1.1 : ℂ) * (z₀ : ℂ) + p.1.2‖ ^ 2 / z₀.im) ≤
        -Real.pi * c * ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2))
    exact (mul_le_mul_of_nonpos_left h2
      (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)))).trans
      (thm4_potential_ge_of_one_le (hge_one p))
  have htsum_ge : (∑' p, maj p) ≤ ∑' p, g p :=
    ((hfull_sum.subtype _).mul_left (-(1 / (2 * Real.pi)))).tsum_le_tsum hle_pt
      (summable_thm4_toUnitLattice z₀)
  have htheta_prod :
      (∑' p : ℤ × ℤ, Real.exp (-Real.pi * c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) =
        Real.jacobiTheta₃ c ^ 2 := by
    rw [sq, Real.jacobiTheta₃_def,
      hsum1.tsum_mul_tsum hsum1 (hfull_sum.congr fun p ↦ (hexp_mul p).symm)]
    exact tsum_congr fun p ↦ (hexp_mul p).symm
  have hsplit : (∑' p : ℤ × ℤ, Real.exp (-Real.pi * c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) =
      1 + ∑' p : {p : ℤ × ℤ // p ≠ 0},
        Real.exp (-Real.pi * c * ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2)) := by
    rw [hfull_sum.tsum_eq_add_tsum_ite (0 : ℤ × ℤ)]
    simp only [Prod.fst_zero, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Prod.snd_zero, add_zero, mul_zero, Real.exp_zero]
    congr 1
    have hs := tsum_subtype {p : ℤ × ℤ | p ≠ 0}
      (fun p : ℤ × ℤ ↦ Real.exp (-Real.pi * c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))
    exact (hs.trans
      (tsum_congr fun p ↦ by by_cases hp : p = 0 <;> simp [Set.indicator, hp])).symm
  have hmaj_eq : (∑' p, maj p) = -((Real.jacobiTheta₃ c ^ 2 - 1) / (2 * Real.pi)) := by
    dsimp only [maj]
    rw [tsum_mul_left, show ∑' p : {p : ℤ × ℤ // p ≠ 0},
        Real.exp (-Real.pi * c * ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2)) =
        Real.jacobiTheta₃ c ^ 2 - 1 by linarith]; ring
  have hsq_lt : Real.jacobiTheta₃ c ^ 2 - 1 < (67 / 50 : ℝ) ^ 2 - 1 := by
    nlinarith [jacobiThetaThree_inv_sqrt_three_lt, Real.jacobiTheta₃_nonneg c]
  have hdiv : (Real.jacobiTheta₃ c ^ 2 - 1) / (2 * Real.pi) < (13 / 100 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_gt_d4]
  rw [latticeEnergy_toUnitLattice_eq]
  change -(13 / 100 : ℝ) < ∑' p, g p
  linarith

/-- Counterexample to literal Theorem 4 when the hypothesis $a > 1$ (or $a \ge 1$) is omitted:
for $a = 1/4$, $b = 1/2 \le \sqrt{a}$, $\alpha = 4$, and $P = \mathbf{1}_{[1, 2]}$, a tall
rectangular lattice at $z_{\mathrm{rect}} = 3i$ has strictly smaller lattice energy than the
hexagonal lattice. -/
theorem thm4_missing_a_ge_one_counterexample :
    ∃ (a b α : ℝ) (P : ℝ → ℝ) (z_rect : ℍ),
      0 < a ∧ 1 ≤ α ∧ b ≤ Real.sqrt a ∧ (∀ x : ℝ, 0 ≤ P x) ∧
        IntegrableOn (fun x : ℝ ↦ (Real.exp (-Real.pi * α * x * 1) -
            b * Real.exp (-Real.pi * a * α * x * 1)) * P x) (Set.Ioi 1) ∧
        ZLattice.covolume z_rect.toUnitLattice = 1 ∧
        latticeEnergy (laplaceDiffGaussPotential a b α P) z_rect.toUnitLattice <
          latticeEnergy (laplaceDiffGaussPotential a b α P)
            UpperHalfPlane.hexagonalPoint.toUnitLattice := by
  let z_rect : ℍ := UpperHalfPlane.ofComplex ((3 : ℝ) * Complex.I)
  refine ⟨1 / 4, 1 / 2, 4, thm4P, z_rect, by norm_num, by norm_num, ?_, ?_,
    thm4_integrableOn 1, UpperHalfPlane.covolume_toUnitLattice z_rect, ?_⟩
  · rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · exact fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · exact thm4_rect_energy_lt.trans (by linarith [thm4_hex_energy_gt])

/-! ### 3. Counterexamples to Literal Lemmas 3.10 and 3.11 -/

private lemma sqrt_three_div_two_le_one : Real.sqrt 3 / 2 ≤ 1 := by
  have h : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  linarith

private lemma exp_neg_pi_mul_ge_lt_of_pos {c B : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : (n : ℝ) ≤ Real.pi * c) (hB : (1 / 2 : ℝ) ^ n ≤ B) :
    Real.exp (-Real.pi * c) < B := by
  have h1 : Real.exp (-Real.pi * c) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 := pow_lt_pow_left₀ Real.exp_neg_one_lt_half (Real.exp_pos _).le hn.ne'
  linarith [h1, h2 ▸ h3]

private lemma abs_sq_mul_sub_le {a b M : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ M)
    (hb0 : 0 ≤ b) (hb : b ≤ M) :
    |(11 / 10 : ℝ) ^ 2 * a - b| ≤ (221 / 100 : ℝ) * M := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg ha0, abs_of_nonneg hb0]
  nlinarith

private lemma pos_of_tail_pow_bound {g : ℕ → ℝ} {c : ℝ} {p : ℕ} (hc : 0 ≤ c) (hp : p ≤ 3)
    (hle : ∀ j, |g (j + 1)| ≤ c * ((j + 4 : ℕ) : ℝ) ^ p *
      Real.exp (-Real.pi * (44 / 10 + (10 / 11 : ℝ) * ((j + 4 : ℕ) : ℝ) ^ 2)))
    (h0 : 2 * (c * (4 : ℝ) ^ p * Real.exp (-Real.pi * (2084 / 110 : ℝ))) < |g 0|) :
    0 < |∑' k : ℕ, g k| := by
  let a : ℕ → ℝ := fun j ↦ c * ((j + 4 : ℕ) : ℝ) ^ p *
    Real.exp (-Real.pi * (44 / 10 + (10 / 11 : ℝ) * ((j + 4 : ℕ) : ℝ) ^ 2))
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by dsimp only [a]; positivity
  have ha_step : ∀ j, a (j + 1) ≤ (1 / 2 : ℝ) * a j := fun j ↦ by
    have hdiv : ((j + 1 + 4 : ℕ) : ℝ) / ((j + 4 : ℕ) : ℝ) ≤ 5 / 4 := by
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hp_bd : ((j + 1 + 4 : ℕ) : ℝ) ^ p ≤ 2 * ((j + 4 : ℕ) : ℝ) ^ p := by
      have hp3 : ((j + 1 + 4 : ℕ) : ℝ) ^ p / ((j + 4 : ℕ) : ℝ) ^ p ≤ 2 := by
        rw [← div_pow]
        exact (pow_le_pow_left₀ (by positivity) hdiv p).trans
          ((pow_le_pow_right₀ (by norm_num) hp).trans (by norm_num))
      rwa [div_le_iff₀ (by positivity)] at hp3
    have hexp_d : Real.exp (-Real.pi * (44 / 10 + (10 / 11 : ℝ) * ((j + 1 + 4 : ℕ) : ℝ) ^ 2)) =
        Real.exp (-Real.pi * ((10 / 11 : ℝ) * (2 * (j : ℝ) + 9))) *
          Real.exp (-Real.pi * (44 / 10 + (10 / 11 : ℝ) * ((j + 4 : ℕ) : ℝ) ^ 2)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp_lt := exp_neg_pi_mul_ge_lt_of_pos (c := (10 / 11 : ℝ) * (2 * (j : ℝ) + 9))
      (B := 1 / 4) (n := 24) (by norm_num)
      (by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) j]) (by norm_num)
    dsimp only [a]; rw [hexp_d]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hp_bd hc)
      (mul_le_mul_of_nonneg_right hexp_lt.le (Real.exp_pos _).le)
      (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨ha_sum, ha_tsum⟩ :=
    Real.summable_and_tsum_le_geom ha_nn (by norm_num) (by norm_num) ha_step
  have htail_sum : Summable fun j : ℕ ↦ g (j + 1) :=
    Summable.of_norm_bounded ha_sum fun j ↦ by simpa only [Real.norm_eq_abs] using hle j
  have hg_sum : Summable g := (summable_nat_add_iff 1).mp htail_sum
  have htail_abs : |∑' j : ℕ, g (j + 1)| ≤ 2 * a 0 := by
    simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm htail_sum.norm).trans
      ((htail_sum.norm.tsum_le_tsum
        (fun j ↦ by simpa only [Real.norm_eq_abs] using hle j) ha_sum).trans
        (ha_tsum.trans_eq (by ring)))
  have ha0_eq : a 0 = c * (4 : ℝ) ^ p * Real.exp (-Real.pi * (2084 / 110 : ℝ)) := by
    dsimp only [a]; push_cast; congr 2; ring
  rw [hg_sum.tsum_eq_zero_add]
  have htri := abs_sub_abs_le_abs_add (g 0) (∑' j : ℕ, g (j + 1))
  linarith [ha0_eq ▸ htail_abs]

private lemma exp_11_10_le (j : ℕ) :
    Real.exp (-Real.pi * 1 * ((11 / 10 : ℝ) * ((j + 4 : ℕ) : ℝ) ^ 2 +
        ((2 : ℕ) : ℝ) ^ 2 / (11 / 10))) ≤
      Real.exp (-Real.pi * (44 / 10 + (10 / 11 : ℝ) * ((j + 4 : ℕ) : ℝ) ^ 2)) := by
  refine Real.exp_le_exp.mpr ?_
  have hu2 : (16 : ℝ) ≤ ((j : ℝ) + 4) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  push_cast; nlinarith [Real.pi_pos]

private lemma exp_11_10_eq (j : ℕ) :
    Real.exp (-Real.pi * 1 * ((11 / 10 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 +
        ((j + 4 : ℕ) : ℝ) ^ 2 / (11 / 10))) =
      Real.exp (-Real.pi * (44 / 10 + (10 / 11 : ℝ) * ((j + 4 : ℕ) : ℝ) ^ 2)) := by
  congr 1; push_cast; ring

private lemma exp_2084_mul_lt {C : ℝ} (hC0 : 0 ≤ C) (hC : C < 250000) :
    2 * (C * Real.exp (-Real.pi * (2084 / 110 : ℝ))) <
      Real.exp (-Real.pi * (1384 / 110 : ℝ)) := by
  have hexp70 := exp_neg_pi_mul_ge_lt_of_pos (c := 70 / 11) (B := 1 / 500000) (n := 19)
    (by norm_num) (by nlinarith [Real.pi_gt_three]) (by norm_num)
  have hsplit : Real.exp (-Real.pi * (2084 / 110 : ℝ)) =
      Real.exp (-Real.pi * (70 / 11 : ℝ)) * Real.exp (-Real.pi * (1384 / 110 : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : C * Real.exp (-Real.pi * (70 / 11 : ℝ)) < 1 / 2 := by
    nlinarith [Real.exp_pos (-Real.pi * (70 / 11 : ℝ))]
  rw [hsplit]
  nlinarith [Real.exp_pos (-Real.pi * (1384 / 110 : ℝ))]

private lemma sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring,
    Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]; ring

private lemma exp_3_2_eq :
    Real.exp (-Real.pi * 1 * ((11 / 10 : ℝ) * 3 ^ 2 + 2 ^ 2 / (11 / 10))) =
      Real.exp (-Real.pi * (21 / 22 : ℝ)) * Real.exp (-Real.pi * (1384 / 110 : ℝ)) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_2_3_eq :
    Real.exp (-Real.pi * 1 * ((11 / 10 : ℝ) * 2 ^ 2 + 3 ^ 2 / (11 / 10))) =
      Real.exp (-Real.pi * (1384 / 110 : ℝ)) := by
  congr 1; ring

/-- Counterexample to the literal inequality in Lemma 3.10: for $\alpha = 11/10$, $y = 1$,
$x = 1/8$, and $m = 2$, $\sin(2 m^2 \pi x) = \sin \pi = 0$ makes the right-hand side vanish for
every $B$, whereas the off-diagonal series is strictly positive. -/
theorem lemma310_counterexample :
    ∃ (α y x : ℝ) (m : ℕ), 1 < α ∧ α ≤ 6 / 5 ∧ Real.sqrt 3 / 2 ≤ y ∧
      0 < x ∧ x < 1 / 2 ∧ 1 ≤ m ∧
      ∀ B : ℝ, B * horizCoeffA m m α y * |Real.sin (2 * (m : ℝ) ^ 2 * Real.pi * x)| <
        |∑' k : ℕ, horizCoeffA (m + k + 1) m α y *
          Real.sin (2 * (m : ℝ) * ((m + k + 1 : ℕ) : ℝ) * Real.pi * x)| := by
  refine ⟨11 / 10, 1, 1 / 8, 2, by norm_num, by norm_num, sqrt_three_div_two_le_one,
    by norm_num, by norm_num, by norm_num, fun B ↦ ?_⟩
  rw [show 2 * ((2 : ℕ) : ℝ) ^ 2 * Real.pi * (1 / 8) = Real.pi by push_cast; ring, Real.sin_pi,
    abs_zero, mul_zero]
  let E₁ : ℝ := Real.exp (-Real.pi * (1384 / 110 : ℝ))
  let g : ℕ → ℝ := fun k ↦
    horizCoeffA (2 + k + 1) 2 (11 / 10) 1 *
      Real.sin (2 * ((2 : ℕ) : ℝ) * ((2 + k + 1 : ℕ) : ℝ) * Real.pi * (1 / 8))
  change 0 < |∑' k : ℕ, g k|
  have hg0 : 27 * E₁ < |g 0| := by
    have hsin0 :
        Real.sin (2 * ((2 : ℕ) : ℝ) * ((2 + 0 + 1 : ℕ) : ℝ) * Real.pi * (1 / 8)) = -1 := by
      rw [show 2 * ((2 : ℕ) : ℝ) * ((2 + 0 + 1 : ℕ) : ℝ) * Real.pi * (1 / 8) =
          3 * Real.pi / 2 by push_cast; ring, sin_three_pi_div_two]
    have hexp21 := exp_neg_pi_mul_ge_lt_of_pos (c := 21 / 22) (B := 1 / 4) (n := 2)
      (by norm_num) (by nlinarith [Real.pi_gt_three]) (by norm_num)
    have hcoeff : horizCoeffA (2 + 0 + 1) 2 (11 / 10) 1 =
        54 * ((121 / 100 : ℝ) * (Real.exp (-Real.pi * (21 / 22 : ℝ)) * E₁) - E₁) := by
      rw [horizCoeffA_apply, show ((2 + 0 + 1 : ℕ) : ℝ) = 3 by norm_num,
        show ((2 : ℕ) : ℝ) = 2 by norm_num, exp_3_2_eq, exp_2_3_eq]
      dsimp only [E₁]; ring
    have hE : 0 < E₁ := Real.exp_pos _
    dsimp only [g]; rw [hsin0, hcoeff, mul_neg_one, abs_neg, abs_of_neg (by nlinarith)]; nlinarith
  have hle : ∀ j, |g (j + 1)| ≤ (221 / 50 : ℝ) * ((j + 4 : ℕ) : ℝ) ^ 3 *
      Real.exp (-Real.pi * (44 / 10 + (10 / 11 : ℝ) * ((j + 4 : ℕ) : ℝ) ^ 2)) := fun j ↦ by
    dsimp only [g]; rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    have hidx : ((2 + (j + 1) + 1 : ℕ) : ℝ) = ((j + 4 : ℕ) : ℝ) := by push_cast; ring
    rw [horizCoeffA_apply, hidx, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((j + 4 : ℕ) : ℝ) ^ 3 * ((2 : ℕ) : ℝ))]
    have habs := abs_sq_mul_sub_le (Real.exp_pos _).le (exp_11_10_le j)
      (Real.exp_pos _).le (exp_11_10_eq j).le
    exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by push_cast; ring)
  have hE1 : E₁ < |g 0| := by have hE : 0 < E₁ := Real.exp_pos _; linarith
  exact pos_of_tail_pow_bound (by norm_num) le_rfl hle
    ((exp_2084_mul_lt (by norm_num) (by norm_num)).trans hE1)

/-- Counterexample to the literal inequality in Lemma 3.11: for $\alpha = 11/10$, $y = 1$,
$x = 1/8$, and $n = 2$, $\sin(2 n^2 \pi x) = \sin \pi = 0$ makes the right-hand side vanish for
every $B$, whereas the off-diagonal series is strictly positive. -/
theorem lemma311_counterexample :
    ∃ (α y x : ℝ) (n : ℕ), 1 < α ∧ α ≤ 6 / 5 ∧ Real.sqrt 3 / 2 ≤ y ∧
      0 < x ∧ x < 1 / 2 ∧ 1 ≤ n ∧
      ∀ B : ℝ, B * horizCoeffA n n α y * |Real.sin (2 * (n : ℝ) ^ 2 * Real.pi * x)| <
        |∑' k : ℕ, horizCoeffA n (n + k + 1) α y *
          Real.sin (2 * ((n + k + 1 : ℕ) : ℝ) * (n : ℝ) * Real.pi * x)| := by
  refine ⟨11 / 10, 1, 1 / 8, 2, by norm_num, by norm_num, sqrt_three_div_two_le_one,
    by norm_num, by norm_num, by norm_num, fun B ↦ ?_⟩
  rw [show 2 * ((2 : ℕ) : ℝ) ^ 2 * Real.pi * (1 / 8) = Real.pi by push_cast; ring, Real.sin_pi,
    abs_zero, mul_zero]
  let E₁ : ℝ := Real.exp (-Real.pi * (1384 / 110 : ℝ))
  let g : ℕ → ℝ := fun k ↦
    horizCoeffA 2 (2 + k + 1) (11 / 10) 1 *
      Real.sin (2 * ((2 + k + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * Real.pi * (1 / 8))
  change 0 < |∑' k : ℕ, g k|
  have hg0 : 5 * E₁ < |g 0| := by
    have hsin0 :
        Real.sin (2 * ((2 + 0 + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * Real.pi * (1 / 8)) = -1 := by
      rw [show 2 * ((2 + 0 + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * Real.pi * (1 / 8) =
          3 * Real.pi / 2 by push_cast; ring, sin_three_pi_div_two]
    have hcoeff : horizCoeffA 2 (2 + 0 + 1) (11 / 10) 1 =
        24 * ((121 / 100 : ℝ) * E₁ - Real.exp (-Real.pi * (21 / 22 : ℝ)) * E₁) := by
      rw [horizCoeffA_apply, show ((2 + 0 + 1 : ℕ) : ℝ) = 3 by norm_num,
        show ((2 : ℕ) : ℝ) = 2 by norm_num, exp_2_3_eq, exp_3_2_eq]
      dsimp only [E₁]; ring
    have hexp_lt1 : Real.exp (-Real.pi * (21 / 22 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hE : 0 < E₁ := Real.exp_pos _
    dsimp only [g]; rw [hsin0, hcoeff, mul_neg_one, abs_neg, abs_of_pos (by nlinarith)]; nlinarith
  have hle : ∀ j, |g (j + 1)| ≤ (884 / 50 : ℝ) * ((j + 4 : ℕ) : ℝ) ^ 1 *
      Real.exp (-Real.pi * (44 / 10 + (10 / 11 : ℝ) * ((j + 4 : ℕ) : ℝ) ^ 2)) := fun j ↦ by
    dsimp only [g]; rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    have hidx : ((2 + (j + 1) + 1 : ℕ) : ℝ) = ((j + 4 : ℕ) : ℝ) := by push_cast; ring
    rw [horizCoeffA_apply, hidx, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((2 : ℕ) : ℝ) ^ 3 * ((j + 4 : ℕ) : ℝ))]
    have habs := abs_sq_mul_sub_le (Real.exp_pos _).le (exp_11_10_eq j).le
      (Real.exp_pos _).le (exp_11_10_le j)
    exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by push_cast; ring)
  have hE1 : E₁ < |g 0| := by have hE : 0 < E₁ := Real.exp_pos _; linarith
  exact pos_of_tail_pow_bound (by norm_num) (by norm_num) hle
    ((exp_2084_mul_lt (by norm_num) (by norm_num)).trans hE1)

/-! ### 4. Counterexample to Literal Lemma 3.9 Without Exponential Factor -/

/-- Counterexample to the literal second inequality of Lemma 3.9: at $\alpha = 11/10$ and
$z = 1/4 + i \in \mathcal{D}_{\mathcal{G}}$, the double sine series is strictly smaller than
$\frac{1}{2}(\alpha^2 - 1)\sin(2\pi x) = \frac{21}{200}$. -/
theorem lemma39_exp_counterexample :
    ∃ (α : ℝ) (z : ℍ), 1 < α ∧ α ≤ 11 / 10 ∧ z ∈ fdG ∧
      ∑' n : ℕ, ∑' m : ℕ, horizCoeffA (n + 1) (m + 1) α z.im *
          Real.sin (2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.pi * z.re) <
        (1 / 2) * (α ^ 2 - 1) * Real.sin (2 * Real.pi * z.re) := by
  let z : ℍ := UpperHalfPlane.ofComplex ((1 / 4 : ℝ) + Complex.I)
  refine ⟨11 / 10, z, by norm_num, by norm_num, one_fourth_add_I_mem_fdG, ?_⟩
  rw [one_fourth_add_I_re, one_fourth_add_I_im,
    show (1 / 2 : ℝ) * ((11 / 10 : ℝ) ^ 2 - 1) * Real.sin (2 * Real.pi * (1 / 4)) = 21 / 200 by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num]
  let w : ℕ → ℝ := fun k ↦
    ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-Real.pi * (10 / 11 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by dsimp only [w]; positivity
  have hw_step : ∀ k, w (k + 1) ≤ (1 / 2 : ℝ) * w k := fun k ↦ by
    have hpow : ((k + 1 + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
      have h1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (pow_le_pow_left₀ (by positivity) h1 3).trans_eq (by ring)
    have hexp_d : Real.exp (-Real.pi * (10 / 11 : ℝ) * ((k + 1 + 1 : ℕ) : ℝ) ^ 2) =
        Real.exp (-Real.pi * ((10 / 11 : ℝ) * (2 * (k : ℝ) + 3))) *
          Real.exp (-Real.pi * (10 / 11 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp_lt := exp_neg_pi_mul_ge_lt_of_pos (c := (10 / 11 : ℝ) * (2 * (k : ℝ) + 3))
      (B := 1 / 16) (n := 8) (by norm_num)
      (by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    dsimp only [w]; rw [hexp_d]
    exact (mul_le_mul hpow (mul_le_mul_of_nonneg_right hexp_lt.le (Real.exp_pos _).le)
      (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨hw_sum, hw_tsum⟩ :=
    Real.summable_and_tsum_le_geom (a := w) hw_nn (by norm_num) (by norm_num) hw_step
  have hw0_lt : w 0 < 1 / 10 := by
    dsimp only [w]; simp only [zero_add, Nat.cast_one, one_pow, one_mul, mul_one]
    exact Real.exp_neg_pi_mul_lt_of_bound (10 / 11) (1 / 10) 2 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hw_ub : (∑' k : ℕ, w k) ≤ 1 / 5 := by
    linarith [show w 0 / (1 - 1 / 2 : ℝ) = 2 * w 0 by ring]
  let F : ℕ → ℕ → ℝ := fun n m ↦
    horizCoeffA (n + 1) (m + 1) (11 / 10) 1 *
      Real.sin (2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.pi * (1 / 4))
  have hF_bd : ∀ n m : ℕ, |F n m| ≤ (221 / 100 : ℝ) * w n * w m := fun n m ↦ by
    dsimp only [F, w]; rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    rw [horizCoeffA_apply, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * ((m + 1 : ℕ) : ℝ))]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by
      have hge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hsq : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith
    have he_sym (a b : ℕ) :
        Real.exp (-Real.pi * 1 * ((11 / 10 : ℝ) * ((a + 1 : ℕ) : ℝ) ^ 2 +
            ((b + 1 : ℕ) : ℝ) ^ 2 / (11 / 10))) ≤
          Real.exp (-Real.pi * (10 / 11 : ℝ) *
            (((a + 1 : ℕ) : ℝ) ^ 2 + ((b + 1 : ℕ) : ℝ) ^ 2)) :=
      Real.exp_le_exp.mpr
        (by nlinarith [Real.pi_pos, sq_nonneg ((a + 1 : ℕ) : ℝ), sq_nonneg ((b + 1 : ℕ) : ℝ)])
    have he2 := he_sym m n; rw [add_comm (((m + 1 : ℕ) : ℝ) ^ 2)] at he2
    have habs := abs_sq_mul_sub_le (Real.exp_pos _).le (he_sym n m) (Real.exp_pos _).le he2
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 3))
      habs (abs_nonneg _) (by positivity)
    have hexp_split : Real.exp (-Real.pi * (10 / 11 : ℝ) *
          (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2)) =
        Real.exp (-Real.pi * (10 / 11 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-Real.pi * (10 / 11 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    refine hmul.trans_eq ?_; rw [hexp_split]; ring
  have hrow_sum : ∀ n : ℕ, Summable (F n) := fun n ↦
    Summable.of_norm_bounded (hw_sum.mul_left ((221 / 100 : ℝ) * w n)) fun m ↦ by
      simpa only [Real.norm_eq_abs] using hF_bd n m
  have hrow_norm_le : ∀ n : ℕ, ‖∑' m : ℕ, F n m‖ ≤ ((221 / 100 : ℝ) * ∑' m : ℕ, w m) * w n :=
    fun n ↦ by
      have h2 := (hrow_sum n).norm.tsum_le_tsum
        (fun m ↦ by simpa only [Real.norm_eq_abs] using hF_bd n m)
        (hw_sum.mul_left ((221 / 100 : ℝ) * w n))
      rw [tsum_mul_left] at h2
      exact (norm_tsum_le_tsum_norm (hrow_sum n).norm).trans (h2.trans_eq (by ring))
  have houter_sum : Summable (fun n : ℕ ↦ ∑' m : ℕ, F n m) :=
    Summable.of_norm_bounded (hw_sum.mul_left ((221 / 100 : ℝ) * ∑' m : ℕ, w m)) hrow_norm_le
  have hdouble_le : (∑' n : ℕ, ∑' m : ℕ, F n m) ≤
      (221 / 100 : ℝ) * (∑' m : ℕ, w m) * (∑' n : ℕ, w n) := by
    have hle_n := houter_sum.tsum_le_tsum
      (fun n ↦ (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hrow_norm_le n))
      (hw_sum.mul_left ((221 / 100 : ℝ) * ∑' m : ℕ, w m))
    rwa [tsum_mul_left] at hle_n
  have hprod_le : (∑' m : ℕ, w m) * (∑' n : ℕ, w n) ≤ (1 / 5 : ℝ) * (1 / 5 : ℝ) :=
    mul_le_mul hw_ub hw_ub (tsum_nonneg hw_nn) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 221 / 100)]

/-! ### 5. Counterexample to Literal Lemma 3.7 (`e^{-2πy}` vs `e^{-απy}`) -/

/-- Counterexample to the literal prefactor $e^{-2\pi y}$ in `\label{Lemma37}` (`arXiv:2302.05042`,
Section 3.1): at $\alpha = 3$, $y = 1$, $x = 1/4$, $-\partial_x \mathcal{W}_{1/(2\pi)}(3; 1/4 + i)
> 0$, so replacing $e^{-\alpha\pi y} = e^{-3\pi}$ by $e^{-2\pi}$ scales the RHS by
$e^\pi > 1$. -/
theorem lemma37_counterexample :
    ∃ (α y x : ℝ), 11 / 10 ≤ α ∧ 0 < y ∧ 0 < x ∧ x < 1 / 2 ∧
      UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I) ∈ fdG ∧
      -deriv (fun t : ℝ ↦
          W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * Complex.I))) x <
        (2 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * y ^ (3 / 2 : ℝ) *
          (-deriv (Real.jacobiTheta₂Cos (y / α)) x) * Real.exp (-2 * Real.pi * y) *
          (Real.pi * α ^ 2 *
              (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
                Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
                (deriv (Real.jacobiTheta₂Cos (y / α)) (((n + 2 : ℕ) : ℝ) * x) /
                  deriv (Real.jacobiTheta₂Cos (y / α)) x)) +
            deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) (y / α) /
              deriv (Real.jacobiTheta₂Cos (y / α)) x +
            ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
              Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
              (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) (y / α) /
                deriv (Real.jacobiTheta₂Cos (y / α)) x)) := by
  refine ⟨3, 1, 1 / 4, by norm_num, one_pos, by norm_num, by norm_num,
    by simpa using one_fourth_add_I_mem_fdG, ?_⟩
  have hpos : 0 < -deriv (fun t : ℝ ↦
      W (1 / (2 * Real.pi)) 3 (UpperHalfPlane.ofComplex ((t : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)))
      (1 / 4) := by
    have hlt := prop32a (by norm_num : (11 / 10 : ℝ) ≤ 3) one_fourth_add_I_mem_fdG
    rw [one_fourth_add_I_re, one_fourth_add_I_im] at hlt
    simpa using neg_pos.mpr hlt
  have hrep := (lemma37_repaired (α := 3) (y := 1) (x := 1 / 4)
    (by norm_num) one_pos (by norm_num) (by norm_num)).2
  have hexp_eq : Real.exp (-2 * Real.pi * 1) = Real.exp Real.pi * Real.exp (-3 * Real.pi * 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hgt_one : 1 < Real.exp Real.pi := Real.one_lt_exp_iff.mpr Real.pi_pos
  have hmul : -deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) 3 (UpperHalfPlane.ofComplex ((t : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)))
        (1 / 4) <
      Real.exp Real.pi * -deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) 3 (UpperHalfPlane.ofComplex ((t : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)))
        (1 / 4) := by
    nlinarith
  refine hmul.trans_eq ?_
  rw [hrep, hexp_eq]
  ring

end Papers.arxiv_2302_05042

end
