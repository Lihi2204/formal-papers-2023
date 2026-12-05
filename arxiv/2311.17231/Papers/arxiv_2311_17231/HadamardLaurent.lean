module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Elijah Lippmann, Kevin J. McGown,
   "The counting function for Elkies primes", arXiv:2311.17231,
   https://arxiv.org/abs/2311.17231, DOI: https://doi.org/10.1016/j.jnt.2024.12.009. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Papers.arxiv_2311_17231.Defs
public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic

import PaperLib.NumberTheory.AutomorphicForm.TripleDirichletCard
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.Hadamard
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaPartialFraction
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
import PaperLib.NumberTheory.LSeries.Uncompleted
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import TauCeti.NumberTheory.LSeries.MellinGrowth

/-!
# Hadamard Partial Fractions, Laurent Constant Formulas, and Zero-Sum Bounds

Proves growth order `≤ 1` and zero-order identification for nonprincipal primitive Dirichlet
completions, digamma special values and pole cancellation, Hadamard formulas for `laurentConstL`
and companion log-derivatives of `L(s, χ)` and `ζ(s)`, numerical bounds on `-Re (ζ'/ζ)` at
`s = 2` and `s = 3 / 2`, Bach's GRH zero-sum bound, and the RH zeta zero-sum bound.

## Main declarations

* `orderLE_dirichletData_entireCompletion`: growth order `≤ 1` of the completed Dirichlet
  `L`-function for nonprincipal primitive `χ`.
* `laurentConstL_eq_of_odd`, `laurentConstL_eq_of_even`: Hadamard partial-fraction formulas for
  the Laurent constant `b_χ` of odd and even nonprincipal primitive Dirichlet characters.
* `not_paper_lemma2_odd_mod_four`: counterexample modulo `4` refuting the reversed sign
  `+ log 2 - 1` for odd characters.
* `logDeriv_LFunction_zero_of_odd`, `logDeriv_LFunction_neg_one_of_even`,
  `logDeriv_riemannZeta_zero`, `logDeriv_riemannZeta_neg_one`: companion log-derivative formulas.
* `norm_logDeriv_LFunction_le_neg_logDeriv_riemannZeta`, `tsum_inv_norm_nontrivialZero_le`,
  `tsum_inv_norm_zetaNontrivialZero_le`: comparison estimates and Bach / Davenport zero-sum bounds.

## Source correspondence

* `arXiv:2311.17231`, `elkies_primes_paper_to_submit_AMS.tex`: Section 2 (`\label{E:temp1}`,
  `\label{E:temp2}`, lines 300--389) and Appendix (Lemma 2, lines 823--844).

## Formalization notes

* Lemma 2 (line 828): for odd primitive `χ`, the source writes `+ log 2 - 1`; the exact constant
  is `+ 1 - log 2` (`laurentConstL_eq_of_odd`, `not_paper_lemma2_odd_mod_four`).
* Equation `(\ref{E:temp1})` (line 317): for odd primitive `χ`, the source writes `- 1` inside
  `|L'(0, χ) / L(0, χ)|`; the exact identity has `+ 1` (`logDeriv_LFunction_zero_of_odd`).
-/

public section

namespace Papers.arxiv_2311_17231

open Complex Real Filter Finset Topology Set MeasureTheory TauCeti.LFunctions
open scoped ArithmeticFunction LSeries.notation

/-! ### 1. Order at Most One, Zero Order Identification, and Laurent Limit -/

private lemma exists_exp_bound_on_Ioi_one_zero {g : ℝ → ℝ} {p : ℝ}
    (hcont : ContinuousOn g (Set.Ioi 0)) (hbigO : g =O[atTop] fun u ↦ Real.exp (-p * u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Ioi (1 : ℝ),
      ‖(g u : ℂ) - 0‖ ≤ C * Real.exp (-p * u ^ (1 : ℝ)) := by
  obtain ⟨C₀, hR⟩ := Asymptotics.isBigO_iff.mp hbigO
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hR
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn <| (hcont.mono
    (show Set.Icc 1 (max 1 R₀) ⊆ Set.Ioi 0 from fun _ hu ↦ zero_lt_one.trans_le hu.1)).abs.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine ⟨max 0 (max C₀ M), le_max_left _ _, fun u hu ↦ ?_⟩
  rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one]
  by_cases huR : u ≤ max 1 R₀
  · have hleM : |g u| * Real.exp (p * u) ≤ max 0 (max C₀ M) :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM u ⟨hu.out.le, huR⟩)).trans
        ((le_max_right C₀ M).trans (le_max_right 0 _))
    calc |g u| = (|g u| * Real.exp (p * u)) * Real.exp (-p * u) := by
          rw [mul_assoc, ← Real.exp_add, show p * u + -p * u = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ max 0 (max C₀ M) * Real.exp (-p * u) :=
          mul_le_mul_of_nonneg_right hleM (Real.exp_pos _).le
  · have h1 := hR₀ u ((le_max_right 1 R₀).trans (le_of_not_ge huR))
    simp only [Real.norm_eq_abs, Real.abs_exp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ M).trans (le_max_right 0 _)) (Real.exp_pos _).le)

private lemma orderLE_hurwitzOddFEPair_Λ₀ (a : UnitAddCircle) :
    TauCeti.OrderLE (HurwitzZeta.hurwitzOddFEPair a).Λ₀ 1 := by
  obtain ⟨p₁, hp₁, hb₁⟩ := HurwitzZeta.isBigO_atTop_oddKernel a
  obtain ⟨p₂, hp₂, hb₂⟩ := HurwitzZeta.isBigO_atTop_sinKernel a
  obtain ⟨C₁, hC₁, hf⟩ :=
    exists_exp_bound_on_Ioi_one_zero (HurwitzZeta.continuousOn_oddKernel a) hb₁
  obtain ⟨C₂, hC₂, hg⟩ :=
    exists_exp_bound_on_Ioi_one_zero (HurwitzZeta.continuousOn_sinKernel a) hb₂
  exact (HurwitzZeta.hurwitzOddFEPair a).orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow
    hC₁ hp₁ zero_lt_one hC₂ hp₂ zero_lt_one
    (fun u hu ↦ by simpa only [HurwitzZeta.hurwitzOddFEPair, Function.comp_apply] using hf u hu)
    (fun u hu ↦ by simpa only [HurwitzZeta.hurwitzOddFEPair, Function.comp_apply] using hg u hu)

private lemma orderLE_natCast_cpow_mul {m : ℕ} [NeZero m] (c : ℂ) :
    TauCeti.OrderLE (fun s : ℂ ↦ (m : ℂ) ^ (c * s)) 1 := by
  rw [show (fun s : ℂ ↦ (m : ℂ) ^ (c * s)) = fun s : ℂ ↦ Complex.exp ((Complex.log m * c) * s)
    from funext fun s ↦ by rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)),
      mul_assoc]]
  exact TauCeti.orderLE_cexp_mul (Complex.log (m : ℂ) * c)

/-- The entire completion of any nonprincipal primitive Dirichlet character (even or odd) has
growth order at most `1`. -/
theorem orderLE_dirichletData_entireCompletion {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    TauCeti.OrderLE (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion 1 := by
  rcases χ.even_or_odd with he | ho
  · exact AutomorphicForm.orderLE_dirichletData_entireCompletion_of_even χ hχ hne he
  · have hcomp : (dirichletData χ hχ).entireCompletion =
        fun s : ℂ ↦ (m : ℂ) ^ ((1 / 2 : ℂ) * s) * ((m : ℂ) ^ ((-1 : ℂ) * s) *
          ∑ j : ZMod m, (χ j / 2) *
            (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).Λ₀
              ((1 / 2 : ℂ) * s + (1 / 2 : ℂ))) := by
      rw [dirichletData_entireCompletion_eq χ hχ hne]; funext s
      rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_odd ho.to_fun,
        show (s / 2 : ℂ) = (1 / 2 : ℂ) * s by ring, show (-s : ℂ) = (-1 : ℂ) * s by ring]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [HurwitzZeta.completedHurwitzZetaOdd, WeakFEPair.Λ, HurwitzZeta.hurwitzOddFEPair_f₀,
        HurwitzZeta.hurwitzOddFEPair_g₀, smul_zero, smul_zero, sub_zero, sub_zero,
        show (s + 1) / 2 = (1 / 2 : ℂ) * s + (1 / 2 : ℂ) by ring]; ring
    rw [hcomp]
    exact (orderLE_natCast_cpow_mul (1 / 2)).mul ((orderLE_natCast_cpow_mul (-1)).mul
      (TauCeti.OrderLE.sum fun j _ ↦
        ((orderLE_hurwitzOddFEPair_Λ₀ (ZMod.toAddCircle j)).comp_mul_add (1 / 2) (1 / 2)).const_mul
          (χ j / 2)))

/-- For a nonprincipal primitive Dirichlet character `χ`, `nontrivialZeroOrder χ ρ` agrees with
the analytic vanishing order of `(dirichletData χ hχ).entireCompletion` at every `ρ : ℂ`. -/
theorem nontrivialZeroOrder_eq_analyticOrderNatAt {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ρ : ℂ) :
    nontrivialZeroOrder χ ρ =
      analyticOrderNatAt (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion ρ := by
  rw [nontrivialZeroOrder_def, DirichletCharacter.dirichletZeroOrder_def]; split_ifs with hstrip
  · rw [analyticOrderNatAt, analyticOrderNatAt,
      analyticOrderAt_dirichletData_entireCompletion_eq_LFunction χ hχ hne hstrip.1]
  · symm
    have hne0 : (dirichletData χ hχ).entireCompletion ρ ≠ 0 := fun h0 ↦
      hstrip (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ h0)
    rw [analyticOrderNatAt,
      ((dirichletData_hasMeromorphicContinuation χ hχ).analyticAt_entireCompletion ρ)
        |>.analyticOrderAt_eq_zero.mpr hne0]; rfl

/-! ### 2. Digamma Special Values and Pole-Cancellation Limit -/

private lemma complex_log_two : Complex.log 2 = (Real.log 2 : ℂ) := by
  rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_log (by norm_num)]

private lemma ne_neg_natCast_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h; have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Special value `ψ(3 / 2) = 2 - 2 log 2 - γ`. -/
theorem digamma_three_halves :
    Complex.digamma (3 / 2 : ℂ) = 2 - 2 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ) := by
  have h := Complex.digamma_apply_add_one (1 / 2 : ℂ) (ne_neg_natCast_of_re_pos (by norm_num))
  rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by ring, Complex.digamma_one_half] at h; rw [h]; norm_num; ring

/-- Special value `ψ(-1 / 2) = 2 - 2 log 2 - γ`. -/
theorem digamma_neg_one_half :
    Complex.digamma (-1 / 2 : ℂ) = 2 - 2 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ) := by
  have h := Complex.digamma_apply_add_one (-1 / 2 : ℂ) fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [neg_div, neg_re, one_div, inv_re, re_ofNat, normSq_ofNat, natCast_re] at hre
    have : (2 * m : ℕ) = 1 := by exact_mod_cast (show (2 * (m : ℝ)) = 1 by linarith)
    omega
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, Complex.digamma_one_half,
    show (-1 / 2 : ℂ)⁻¹ = -2 by norm_num] at h
  linear_combination -h

private lemma digamma_one_fourth_and_three_fourths :
    Complex.digamma (1 / 4 : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) - 3 * Complex.log 2 - (Real.pi : ℂ) / 2 ∧
    Complex.digamma (3 / 4 : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) - 3 * Complex.log 2 + (Real.pi : ℂ) / 2 := by
  have hdup := Complex.digamma_two_mul (s := (1 / 4 : ℂ)) (ne_neg_natCast_of_re_pos (by norm_num))
  rw [show (2 : ℂ) * (1 / 4 : ℂ) = 1 / 2 by ring,
    show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by ring, Complex.digamma_one_half] at hdup
  have hrefl := Complex.digamma_one_sub (s := (1 / 4 : ℂ)) fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [one_div, inv_re, re_ofNat, normSq_ofNat, intCast_re] at hre
    have : (4 : ℤ) * n = 1 := by exact_mod_cast (show (4 : ℝ) * (n : ℝ) = 1 by linarith)
    omega
  have hcot : Complex.cot ((Real.pi : ℂ) * (1 / 4 : ℂ)) = 1 := by
    rw [Complex.cot, show (Real.pi : ℂ) * (1 / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [show (1 : ℂ) - 1 / 4 = 3 / 4 by ring, hcot, mul_one] at hrefl
  exact ⟨by linear_combination -hdup - (1 / 2 : ℂ) * hrefl,
    by linear_combination -hdup + (1 / 2 : ℂ) * hrefl⟩

/-- Special value `ψ(3 / 4) = -γ - 3 log 2 + π / 2`. -/
theorem digamma_three_fourths :
    Complex.digamma (3 / 4 : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) - 3 * Complex.log 2 + (Real.pi : ℂ) / 2 :=
  digamma_one_fourth_and_three_fourths.2

/-- Special value `ψ(5 / 4) = -γ - 3 log 2 - π / 2 + 4`. -/
theorem digamma_five_fourths :
    Complex.digamma (5 / 4 : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) - 3 * Complex.log 2 - (Real.pi : ℂ) / 2 + 4 := by
  have h := Complex.digamma_apply_add_one (1 / 4 : ℂ) (ne_neg_natCast_of_re_pos (by norm_num))
  rw [show (1 / 4 : ℂ) + 1 = 5 / 4 by ring, digamma_one_fourth_and_three_fourths.1] at h
  rw [h]; norm_num

/-- Pole-cancellation limit `lim_{z → 0, z ≠ 0} (ψ(z) + z⁻¹) = -γ`. -/
theorem tendsto_digamma_add_inv_zero :
    Tendsto (fun z : ℂ ↦ Complex.digamma z + z⁻¹) (𝓝[≠] 0)
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
  have hev : (fun z : ℂ ↦ Complex.digamma z + z⁻¹) =ᶠ[𝓝[≠] 0]
      fun z : ℂ ↦ Complex.digamma (z + 1) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
      self_mem_nhdsWithin] with z hz hne0
    refine (Complex.digamma_apply_add_one z fun m hm ↦ ?_).symm
    rcases m with _ | m
    · exact hne0 (by simpa using hm)
    · have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      rw [hm, norm_neg, Complex.norm_natCast] at hnorm
      have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      linarith
  have hana : AnalyticAt ℂ Complex.Gamma 1 := DifferentiableOn.analyticAt
    (fun z hz ↦ (Complex.differentiableAt_Gamma z
      (ne_neg_natCast_of_re_pos hz.out)).differentiableWithinAt)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (0 : ℝ) < (1 : ℂ).re))
  have hcont1 : ContinuousAt Complex.digamma (1 : ℂ) := by
    rw [Complex.digamma_def]
    exact hana.deriv.continuousAt.div hana.continuousAt
      (by rw [Complex.Gamma_one]; exact one_ne_zero)
  have htend : Tendsto (fun z : ℂ ↦ Complex.digamma (z + 1)) (𝓝 0)
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    simpa only [Function.comp_def, Complex.digamma_one] using hcont1.tendsto.comp
      (by simpa only [id_eq, zero_add] using
        (tendsto_id (x := 𝓝 (0 : ℂ))).add (tendsto_const_nhds (x := (1 : ℂ))))
  exact (htend.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-! ### 3. Punctured-Neighborhood Log-Derivative Identity and Lemma 2 -/

private lemma gammaR_neg_one_ne_zero : Complex.Gammaℝ (-1) ≠ 0 := by
  intro h0; obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
  have hre := congrArg Complex.re hn
  simp only [neg_re, one_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
    sub_zero] at hre
  have : (2 * n : ℕ) = 1 := by exact_mod_cast (show (2 * (n : ℝ)) = 1 by linarith)
  omega

private lemma differentiableAt_Gammaℝ_of_ne_zero {s : ℂ} (hΓ : Complex.Gammaℝ s ≠ 0) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hΓ2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma _ fun n hn ↦ hΓ <|
      Complex.Gammaℝ_eq_zero_iff.mpr ⟨n, by linear_combination 2 * hn⟩).comp s (by fun_prop)
  have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s := by
    fun_prop (disch := exact Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  rw [show Complex.Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)
    from funext Complex.Gammaℝ_def]; exact hpow.fun_mul hΓ2

private lemma differentiableAt_gammaFactor_of_ne_zero {m : ℕ} (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hγ : χ.gammaFactor s ≠ 0) : DifferentiableAt ℂ χ.gammaFactor s := by
  rcases χ.even_or_odd with he | ho
  · rw [show χ.gammaFactor = Complex.Gammaℝ from funext he.gammaFactor_def] at hγ ⊢
    exact differentiableAt_Gammaℝ_of_ne_zero hγ
  · rw [show χ.gammaFactor = fun z : ℂ ↦ Complex.Gammaℝ (z + 1) from funext ho.gammaFactor_def]
      at hγ ⊢
    exact (differentiableAt_Gammaℝ_of_ne_zero hγ).comp s (differentiableAt_id.add_const (1 : ℂ))

private lemma logDeriv_dirichletData_entireCompletion_eq_near {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ}
    (hγ : χ.gammaFactor s ≠ 0) (hΛ : (dirichletData χ hχ).entireCompletion s ≠ 0) :
    logDeriv (dirichletData χ hχ).entireCompletion s =
      (Real.log m : ℂ) / 2 + logDeriv χ.gammaFactor s + logDeriv χ.LFunction s := by
  have hm1 : m ≠ 1 := fun h ↦ hne (by
    subst h; exact MulChar.ext fun x ↦ by have : x = 1 := Subsingleton.elim _ _; simp [this])
  have hcomp_ne : χ.completedLFunction s ≠ 0 := by
    rw [dirichletData_entireCompletion_eq χ hχ hne] at hΛ; exact right_ne_zero_of_mul hΛ
  have hL_ne : χ.LFunction s ≠ 0 := by
    rw [χ.LFunction_eq_completed_div_gammaFactor s (.inr hm1)]; exact div_ne_zero hcomp_ne hγ
  have hγ_diff := differentiableAt_gammaFactor_of_ne_zero χ hγ
  have hev : χ.completedLFunction =ᶠ[𝓝 s] χ.gammaFactor * χ.LFunction := by
    filter_upwards [hγ_diff.continuousAt.eventually_ne hγ] with z hγz
    rw [Pi.mul_apply, χ.LFunction_eq_completed_div_gammaFactor z (.inr hm1), mul_div_cancel₀ _ hγz]
  rw [logDeriv_dirichletData_entireCompletion_eq_completed χ hχ hne hcomp_ne,
    (logDeriv_congr_nhds hev).eq_of_nhds,
    logDeriv_mul s hγ hL_ne hγ_diff (DirichletCharacter.differentiable_LFunction hne s), add_assoc]

private lemma tendsto_logDeriv_LFunction_sub_inv {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Tendsto
      (fun s : ℂ ↦ logDeriv χ.LFunction s - (s - DirichletCharacter.trivialZeroPole χ)⁻¹)
      (𝓝[≠] DirichletCharacter.trivialZeroPole χ)
      (𝓝 (logDeriv (dirichletData χ hχ).entireCompletion (DirichletCharacter.trivialZeroPole χ) -
        (Real.log m : ℂ) / 2 + (Real.log Real.pi : ℂ) / 2 - Complex.digamma 1 / 2)) := by
  set p := DirichletCharacter.trivialZeroPole χ
  have hp_re : p.re ≤ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [show p = 0 from DirichletCharacter.trivialZeroPole_of_even he]; norm_num
    · rw [show p = -1 from DirichletCharacter.trivialZeroPole_of_odd ho]; norm_num
  have hγ_eq : ∀ z : ℂ, χ.gammaFactor z = Complex.Gammaℝ (z - p) := fun z ↦ by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def, show p = 0 from DirichletCharacter.trivialZeroPole_of_even he,
        sub_zero]
    · rw [ho.gammaFactor_def, show p = -1 from DirichletCharacter.trivialZeroPole_of_odd ho,
        sub_neg_eq_add]
  have hdig_eq : ∀ {z : ℂ}, χ.gammaFactor z ≠ 0 →
      logDeriv χ.gammaFactor z =
        Complex.digamma ((z - p) / 2) / 2 - (Real.log Real.pi : ℂ) / 2 := fun {z} hγz ↦ by
    have h := χ.logDeriv_gammaFactor_eq_digamma hγz; classical
    rcases χ.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, add_zero] at h
      rwa [show p = 0 from DirichletCharacter.trivialZeroPole_of_even he, sub_zero]
    · simp only [ho.not_even, ↓reduceIte] at h
      rwa [show p = -1 from DirichletCharacter.trivialZeroPole_of_odd ho, sub_neg_eq_add]
  have hΛp := dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ hp_re
  have ha := (dirichletData_hasMeromorphicContinuation χ hχ).analyticAt_entireCompletion p
  have hΛ_cont : ContinuousAt (logDeriv (dirichletData χ hχ).entireCompletion) p :=
    ha.deriv.continuousAt.div ha.continuousAt hΛp
  have hev : (fun s : ℂ ↦ logDeriv χ.LFunction s - (s - p)⁻¹) =ᶠ[𝓝[≠] p]
      fun s : ℂ ↦ logDeriv (dirichletData χ hχ).entireCompletion s -
        (Real.log m : ℂ) / 2 + (Real.log Real.pi : ℂ) / 2 -
        (Complex.digamma ((s - p) / 2) + ((s - p) / 2)⁻¹) / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 2)),
      nhdsWithin_le_nhds (ha.continuousAt.eventually_ne hΛp), self_mem_nhdsWithin]
      with s hsb hΛs hsp
    have hγs : χ.gammaFactor s ≠ 0 := by
      rw [hγ_eq]; intro h0; obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      rcases n with _ | n
      · exact sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hsp) (by simpa using hn)
      · have hnorm : ‖s - p‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hsb
        rw [hn, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at hnorm
        have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        linarith
    have hld := logDeriv_dirichletData_entireCompletion_eq_near hχ hne hγs hΛs
    rw [hdig_eq hγs] at hld
    rw [add_div, show ((s - p) / 2)⁻¹ / 2 = (s - p)⁻¹ by rw [inv_div]; ring]
    linear_combination -hld
  have hdiv : Tendsto (fun s : ℂ ↦ (s - p) / 2) (𝓝[≠] p) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [id_eq, sub_self, zero_div] using
          (((tendsto_id (x := 𝓝 p)).sub (tendsto_const_nhds (x := p))).div_const
            (2 : ℂ)).mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with s hs
          exact div_ne_zero (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs)) two_ne_zero⟩
  rw [Complex.digamma_one]
  exact ((((hΛ_cont.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).add
    tendsto_const_nhds).sub ((tendsto_digamma_add_inv_zero.comp hdiv).div_const 2)).congr' hev.symm

/-- The Laurent limit defining `laurentConstL χ` exists for every nonprincipal primitive Dirichlet
character `χ`. -/
theorem tendsto_logDeriv_LFunction_sub_inv_laurentConstL {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Tendsto
      (fun s : ℂ ↦ logDeriv χ.LFunction s - (s - DirichletCharacter.trivialZeroPole χ)⁻¹)
      (𝓝[≠] DirichletCharacter.trivialZeroPole χ) (𝓝 (laurentConstL χ)) := by
  rw [laurentConstL_def]; have h := tendsto_logDeriv_LFunction_sub_inv hχ hne; rwa [h.limUnder_eq]

private lemma logDeriv_entireCompletion_sub {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {a b : ℂ}
    (ha : (dirichletData χ hχ).entireCompletion a ≠ 0)
    (hb : (dirichletData χ hχ).entireCompletion b ≠ 0) :
    Summable (fun ρ : ℂ ↦ (nontrivialZeroOrder χ ρ : ℂ) * ((a - ρ)⁻¹ - (b - ρ)⁻¹)) ∧
      logDeriv (dirichletData χ hχ).entireCompletion a -
        logDeriv (dirichletData χ hχ).entireCompletion b =
        ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * ((a - ρ)⁻¹ - (b - ρ)⁻¹) := by
  have hf := (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion
  obtain ⟨hsum, heq⟩ := logDeriv_sub_logDeriv_hadamard_orderOne hf
    (fun h ↦ ha (congrFun h a)) (orderLE_dirichletData_entireCompletion hχ hne) ha hb
  have hcongr : ∀ ρ : ℂ,
      (analyticOrderNatAt (dirichletData χ hχ).entireCompletion ρ : ℂ) * ((a - ρ)⁻¹ - (b - ρ)⁻¹) =
      (nontrivialZeroOrder χ ρ : ℂ) * ((a - ρ)⁻¹ - (b - ρ)⁻¹) := fun ρ ↦ by
    rw [nontrivialZeroOrder_eq_analyticOrderNatAt hχ hne ρ]
  exact ⟨hsum.congr hcongr, by rw [logDeriv_apply, logDeriv_apply, heq]; exact tsum_congr hcongr⟩

private lemma re_mem_Ioo_of_nontrivialZeroOrder_ne_zero {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {ρ : ℂ}
    (hm : nontrivialZeroOrder χ ρ ≠ 0) : ρ.re ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [nontrivialZeroOrder_eq_analyticOrderNatAt hχ hne ρ] at hm
  have hfz : (dirichletData χ hχ).entireCompletion ρ = 0 := by
    by_contra hnz
    have ha := (dirichletData_hasMeromorphicContinuation χ hχ).analyticAt_entireCompletion ρ
    exact hm (by rw [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr hnz]; rfl)
  exact re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hfz

private lemma logDeriv_entireCompletion_neg_one_sub_zero {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Summable (fun ρ : ℂ ↦ (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1))) ∧
      logDeriv (dirichletData χ hχ).entireCompletion (-1) -
        logDeriv (dirichletData χ hχ).entireCompletion 0 =
        ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1)) := by
  obtain ⟨hsum, heq⟩ := logDeriv_entireCompletion_sub hχ hne
    (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ (s := -1) (by norm_num))
    (dirichletData_entireCompletion_zero_ne_zero χ hχ)
  have hterm : ∀ ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * ((-1 - ρ)⁻¹ - (0 - ρ)⁻¹) =
      (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1)) := fun ρ ↦ by
    by_cases hm0 : nontrivialZeroOrder χ ρ = 0
    · simp [hm0]
    · have hstrip := re_mem_Ioo_of_nontrivialZeroOrder_ne_zero hχ hne hm0
      have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hstrip; linarith [hstrip.1]
      have hρ1 : ρ + 1 ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [hstrip.1]
      rw [zero_sub, inv_neg, sub_neg_eq_add, show (-1 - ρ : ℂ) = -(ρ + 1) by ring, inv_neg]
      field_simp [hρ0, hρ1]; ring
  exact ⟨hsum.congr hterm, heq.trans (tsum_congr hterm)⟩

private lemma logDeriv_entireCompletion_zero_sub_two {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Summable (fun ρ : ℂ ↦ (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))) ∧
      logDeriv (dirichletData χ hχ).entireCompletion 0 -
        logDeriv (dirichletData χ hχ).entireCompletion 2 =
        -∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ))) := by
  obtain ⟨hsum, heq⟩ := logDeriv_entireCompletion_sub hχ hne
    (dirichletData_entireCompletion_zero_ne_zero χ hχ)
    (dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ (s := 2) (by norm_num))
  have hterm : ∀ ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * ((0 - ρ)⁻¹ - (2 - ρ)⁻¹) =
      -((nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))) := fun ρ ↦ by
    by_cases hm0 : nontrivialZeroOrder χ ρ = 0
    · simp [hm0]
    · have hstrip := re_mem_Ioo_of_nontrivialZeroOrder_ne_zero hχ hne hm0
      have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hstrip; linarith [hstrip.1]
      have h2ρ : 2 - ρ ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [hstrip.2]
      rw [zero_sub, inv_neg]; field_simp [hρ0, h2ρ]; ring
  exact ⟨by simpa only [neg_neg] using (hsum.congr hterm).neg,
    heq.trans (by rw [← tsum_neg]; exact tsum_congr hterm)⟩

/-- Summability of `m_ρ / (ρ * (ρ + 1))` over nontrivial zeros of `L(s, χ)`. -/
theorem summable_nontrivialZero_inv_mul_add_one {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Summable fun ρ : ℂ ↦ (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1)) :=
  (logDeriv_entireCompletion_neg_one_sub_zero hχ hne).1

/-- Summability of `m_ρ * (2 / (ρ * (2 - ρ)))` over nontrivial zeros of `L(s, χ)`. -/
theorem summable_nontrivialZero_two_div_mul_two_sub {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Summable fun ρ : ℂ ↦ (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ))) :=
  (logDeriv_entireCompletion_zero_sub_two hχ hne).1

/-- Hadamard formula for the Laurent constant `b_χ` of an odd nonprincipal primitive Dirichlet
character `χ` (with the corrected constant `+ 1 - log 2`). -/
theorem laurentConstL_eq_of_odd {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) :
    laurentConstL χ =
      logDeriv χ.LFunction 2 +
        (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1))) -
        (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))) +
        1 - (Real.log 2 : ℂ) := by
  have hld2 := logDeriv_dirichletData_entireCompletion_eq_digamma χ hχ hne (s := 2) (by norm_num)
    (χ.LFunction_ne_zero_of_one_le_re (.inl hne) (by norm_num))
  classical
  simp only [ho.not_even, ↓reduceIte] at hld2; rw [show ((2 : ℂ) + 1) / 2 = 3 / 2 by ring] at hld2
  have hb := (tendsto_logDeriv_LFunction_sub_inv hχ hne).limUnder_eq
  rw [← laurentConstL_def, DirichletCharacter.trivialZeroPole_of_odd ho] at hb
  have hdig : (Complex.digamma (3 / 2 : ℂ) - Complex.digamma 1) / 2 = 1 - (Real.log 2 : ℂ) := by
    rw [digamma_three_halves, Complex.digamma_one, complex_log_two]; ring
  linear_combination hb + hld2 + (logDeriv_entireCompletion_neg_one_sub_zero hχ hne).2 +
    (logDeriv_entireCompletion_zero_sub_two hχ hne).2 + hdig

/-- Hadamard formula for the Laurent constant `b_χ` of an even nonprincipal primitive Dirichlet
character `χ`. -/
theorem laurentConstL_eq_of_even {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) :
    laurentConstL χ =
      logDeriv χ.LFunction 2 -
        ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ))) := by
  have hld2 := logDeriv_dirichletData_entireCompletion_eq_digamma χ hχ hne (s := 2) (by norm_num)
    (χ.LFunction_ne_zero_of_one_le_re (.inl hne) (by norm_num))
  classical
  simp only [he, ↓reduceIte, add_zero] at hld2; rw [show (2 : ℂ) / 2 = 1 by norm_num] at hld2
  have hb := (tendsto_logDeriv_LFunction_sub_inv hχ hne).limUnder_eq
  rw [← laurentConstL_def, DirichletCharacter.trivialZeroPole_of_even he] at hb
  linear_combination hb + hld2 + (logDeriv_entireCompletion_zero_sub_two hχ hne).2

/-- Counterexample modulo `4` showing that the paper's odd-case constant `+ log 2 - 1` disagrees
with the true value `+ 1 - log 2`. -/
theorem not_paper_lemma2_odd_mod_four :
    ∃ χ : DirichletCharacter ℂ 4,
      χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.Odd ∧
        laurentConstL χ ≠
          logDeriv χ.LFunction 2 +
            (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1))) -
            (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))) +
            (Real.log 2 : ℂ) - 1 := by
  obtain ⟨χ, hχ, hne, ho, _, _⟩ :=
    PaperLib.DirichletCharacter.exists_primitive_mod_four_LFunction_zero_ne_zero
  refine ⟨χ, hχ, hne, ho, fun hpaper ↦ ?_⟩
  have hEq : (1 : ℂ) - (Real.log 2 : ℂ) = (Real.log 2 : ℂ) - 1 := by
    linear_combination hpaper - laurentConstL_eq_of_odd hχ hne ho
  have hre := congrArg Complex.re hEq; simp only [sub_re, one_re, ofReal_re] at hre
  linarith [Real.log_two_lt_d9]

/-! ### 4. Companion Log-Derivative Formulas -/

/-- Hadamard formula for `L'(0, χ) / L(0, χ)` when `χ` is odd, primitive, and nonprincipal. -/
theorem logDeriv_LFunction_zero_of_odd {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) :
    logDeriv χ.LFunction 0 =
      logDeriv χ.LFunction 2 -
        (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))) + 1 := by
  have hγ0 : χ.gammaFactor 0 ≠ 0 := by
    rw [ho.gammaFactor_def, zero_add]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hld0 := logDeriv_dirichletData_entireCompletion_eq_near hχ hne hγ0
    (dirichletData_entireCompletion_zero_ne_zero χ hχ)
  rw [χ.logDeriv_gammaFactor_eq_digamma hγ0] at hld0
  have hld2 := logDeriv_dirichletData_entireCompletion_eq_digamma χ hχ hne (s := 2) (by norm_num)
    (χ.LFunction_ne_zero_of_one_le_re (.inl hne) (by norm_num))
  classical
  simp only [ho.not_even, ↓reduceIte, zero_add] at hld0 hld2
  rw [show ((2 : ℂ) + 1) / 2 = 3 / 2 by ring] at hld2
  have hdig : (Complex.digamma (3 / 2 : ℂ) - Complex.digamma (1 / 2 : ℂ)) / 2 = 1 := by
    rw [digamma_three_halves, Complex.digamma_one_half]; ring
  linear_combination -hld0 + hld2 + (logDeriv_entireCompletion_zero_sub_two hχ hne).2 + hdig

/-- Hadamard formula for `L'(-1, χ) / L(-1, χ)` when `χ` is even, primitive, and nonprincipal. -/
theorem logDeriv_LFunction_neg_one_of_even {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) :
    logDeriv χ.LFunction (-1) =
      logDeriv χ.LFunction 2 +
        (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1))) -
        (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))) +
        (1 / 2 : ℂ) * (Complex.digamma 1 - Complex.digamma (-1 / 2)) := by
  have hγm1 : χ.gammaFactor (-1) ≠ 0 := by rw [he.gammaFactor_def]; exact gammaR_neg_one_ne_zero
  have hldm1 := logDeriv_dirichletData_entireCompletion_eq_near hχ hne hγm1
    (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ (by norm_num))
  rw [χ.logDeriv_gammaFactor_eq_digamma hγm1] at hldm1
  have hld2 := logDeriv_dirichletData_entireCompletion_eq_digamma χ hχ hne (s := 2) (by norm_num)
    (χ.LFunction_ne_zero_of_one_le_re (.inl hne) (by norm_num))
  classical
  simp only [he, ↓reduceIte, add_zero] at hldm1 hld2
  rw [show (2 : ℂ) / 2 = 1 by norm_num] at hld2
  linear_combination -hldm1 + hld2 + (logDeriv_entireCompletion_neg_one_sub_zero hχ hne).2 +
    (logDeriv_entireCompletion_zero_sub_two hχ hne).2

/-- Exact value `ζ'(0) / ζ(0) = log (2 π)`. -/
theorem logDeriv_riemannZeta_zero :
    logDeriv riemannZeta 0 = (Real.log (2 * Real.pi) : ℂ) := by
  rw [logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero, Complex.ofReal_log (by positivity)]
  push_cast; ring

private lemma logDeriv_zetaEntireCompletion_eq_at {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hΓ : Complex.Gammaℝ s ≠ 0) (hζ : riemannZeta s ≠ 0) :
    logDeriv zetaEntireCompletion s =
      s⁻¹ + (s - 1)⁻¹ + Complex.digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2 +
        logDeriv riemannZeta s := by
  have hΓ_diff := differentiableAt_Gammaℝ_of_ne_zero hΓ
  have hev : zetaEntireCompletion =ᶠ[𝓝 s]
      fun z : ℂ ↦ (z * (z - 1)) * (Complex.Gammaℝ z * riemannZeta z) := by
    filter_upwards [isOpen_ne.mem_nhds hs0, isOpen_ne.mem_nhds hs1,
      hΓ_diff.continuousAt.eventually_ne hΓ] with z hz0 hz1 hΓz
    rw [zetaEntireCompletion_eq_mul hz0 hz1, riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hΓz]
  have hζ_diff := differentiableAt_riemannZeta hs1
  rw [(logDeriv_congr_nhds hev).eq_of_nhds,
    logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1))
      (g := fun z : ℂ ↦ Complex.Gammaℝ z * riemannZeta z) s
      (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hΓ hζ) (by fun_prop)
      (hΓ_diff.fun_mul hζ_diff),
    logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) s
      hs0 (sub_ne_zero.mpr hs1) (by fun_prop) (by fun_prop),
    logDeriv_fun_mul (f := Complex.Gammaℝ) (g := riemannZeta) s hΓ hζ hΓ_diff hζ_diff,
    show logDeriv (fun z : ℂ ↦ z) s = s⁻¹ by simp [logDeriv_apply],
    show logDeriv (fun z : ℂ ↦ z - 1) s = (s - 1)⁻¹ by
      rw [logDeriv_apply, ((hasDerivAt_id' s).sub_const 1).deriv, one_div],
    Complex.logDeriv_Gammaℝ fun n hn ↦ hΓ (Complex.Gammaℝ_eq_zero_iff.mpr ⟨n, hn⟩)]; ring

/-- Functional-equation evaluation `ζ'(-1) / ζ(-1) = log (2 π) - (1 - γ) - ζ'(2) / ζ(2)`. -/
theorem logDeriv_riemannZeta_neg_one :
    logDeriv riemannZeta (-1) =
      (Real.log (2 * Real.pi) : ℂ) - (1 - (Real.eulerMascheroniConstant : ℂ)) -
        logDeriv riemannZeta 2 := by
  have hsym : logDeriv zetaEntireCompletion (-1) + logDeriv zetaEntireCompletion 2 = 0 := by
    have hcomp : logDeriv (fun z : ℂ ↦ zetaEntireCompletion (1 - z)) 2 =
        -logDeriv zetaEntireCompletion (-1) := by
      rw [logDeriv_apply, logDeriv_apply, deriv_comp_const_sub, show (1 : ℂ) - 2 = -1 by ring,
        neg_div]
    rw [show (fun z : ℂ ↦ zetaEntireCompletion (1 - z)) = zetaEntireCompletion
      from funext zetaEntireCompletion_one_sub] at hcomp; linear_combination hcomp
  have hζm1 : riemannZeta (-1) ≠ 0 := by
    have hξ := Nat.ExplicitPrimeAbundancy.zetaEntireCompletion_ne_zero_of_re_le_zero (s := -1)
      (by norm_num)
    rw [zetaEntireCompletion_eq_mul (by norm_num) (by norm_num)] at hξ
    rw [riemannZeta_def_of_ne_zero (by norm_num)]
    exact div_ne_zero (right_ne_zero_of_mul hξ) gammaR_neg_one_ne_zero
  have hlm1 := logDeriv_zetaEntireCompletion_eq_at (s := -1) (by norm_num) (by norm_num)
    gammaR_neg_one_ne_zero hζm1
  have hl2 := logDeriv_zetaEntireCompletion_eq_at (s := 2) (by norm_num) (by norm_num)
    (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
    (riemannZeta_ne_zero_of_one_le_re (by norm_num))
  rw [show (2 : ℂ) / 2 = 1 by norm_num, Complex.digamma_one] at hl2
  rw [digamma_neg_one_half, complex_log_two] at hlm1
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne', Complex.ofReal_add]
  linear_combination hsym - hlm1 - hl2

/-! ### 5. Comparison and Numerical Bounds for `-Re (ζ'/ζ)` -/

/-- For real `σ > 1` and any Dirichlet character `χ`, `‖L'(σ, χ) / L(σ, χ)‖ ≤ -Re (ζ'(σ) / ζ(σ))`.
-/
theorem norm_logDeriv_LFunction_le_neg_logDeriv_riemannZeta {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {σ : ℝ} (hσ : 1 < σ) :
    ‖logDeriv χ.LFunction (σ : ℂ)‖ ≤ (-logDeriv riemannZeta (σ : ℂ)).re := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  have hLζ : -logDeriv riemannZeta (σ : ℂ) = LSeries (↗Λ) (σ : ℂ) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσc, logDeriv_apply,
      neg_div]
  have hsum_χ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hσc
  have hsum_ζ := ArithmeticFunction.LSeriesSummable_vonMangoldt hσc
  rw [χ.logDeriv_LFunction_eq_neg_LSeries hσc, norm_neg, hLζ, LSeries, LSeries,
    ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_ζ]
  refine (norm_tsum_le_tsum_norm hsum_χ.norm).trans
    (hsum_χ.norm.tsum_le_tsum (fun n ↦ ?_) (Complex.reCLM.summable hsum_ζ))
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply, Complex.reCLM_apply, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
    rw [show (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)],
      ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _))
      (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

private lemma hasSum_rpow_neg_riemannZeta_re {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-σ)) (riemannZeta (σ : ℂ)).re := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  have h1 := (LSeriesSummable_one_iff.mpr hσc).LSeriesHasSum
  rw [LSeries_one_eq_riemannZeta hσc] at h1
  have hshift := (hasSum_nat_add_iff' 1).mpr (Complex.reCLM.hasSum h1)
  simp only [Finset.sum_range_one, LSeries.term_zero, Complex.reCLM_apply, Complex.zero_re,
    sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Pi.one_apply,
    show ((n + 1 : ℕ) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hn.le, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re,
    one_div, Real.rpow_neg hn.le]

private lemma hasSum_log_mul_rpow_neg_deriv_riemannZeta_re {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-σ))
      (-(deriv riemannZeta (σ : ℂ)).re) := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  have hlt : LSeries.abscissaOfAbsConv 1 < (σ : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hσ
  have hs_c := (LSeriesSummable_logMul_of_lt_re hlt).LSeriesHasSum
  rw [show LSeries (LSeries.logMul 1) (σ : ℂ) = -deriv riemannZeta (σ : ℂ) by
    rw [← Filter.EventuallyEq.deriv_eq (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσc]
        with s hs using LSeries_one_eq_riemannZeta hs), LSeries_deriv hlt, neg_neg]] at hs_c
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (by simpa [Complex.neg_re] using Complex.reCLM.hasSum hs_c)
  simp only [Finset.sum_range_one, LSeries.term_zero, Complex.zero_re, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.logMul, Pi.one_apply, mul_one,
    show ((n + 1 : ℕ) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hn.le, ← Complex.ofReal_cpow hn.le, ← Complex.ofReal_div,
    Complex.ofReal_re, div_eq_mul_inv, Real.rpow_neg hn.le]

private lemma neg_re_logDeriv_riemannZeta_eq_div (σ : ℝ) :
    (-logDeriv riemannZeta (σ : ℂ)).re =
      (-(deriv riemannZeta (σ : ℂ)).re) / (riemannZeta (σ : ℂ)).re := by
  have him : (riemannZeta (σ : ℂ)).im = 0 := by
    have h := riemannZeta_conj (σ : ℂ); rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  rw [logDeriv_apply, neg_div, Complex.neg_re]
  conv_lhs => rw [show riemannZeta (σ : ℂ) = ((riemannZeta (σ : ℂ)).re : ℂ)
    from Complex.ext rfl (by simp [him])]
  rw [Complex.div_ofReal_re]

private lemma intervalIntegrable_of_continuousOn_Ioi {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi (0 : ℝ))) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (hf.mono fun _ hx ↦ by
    rw [Set.uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1).intervalIntegrable

private lemma sum_integral_adjacent {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi (0 : ℝ)))
    {a : ℝ} (ha : 0 < a) (M : ℕ) :
    ∑ j ∈ Finset.range M, ∫ t in (a + j)..(a + j + 1), f t = ∫ t in a..(a + M), f t := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_continuousOn_Ioi hf a (a + M) ha
          (by linarith [Nat.cast_nonneg (α := ℝ) M]))
        (intervalIntegrable_of_continuousOn_Ioi hf (a + M) (a + M + 1) (by positivity)
          (by linarith))]
    congr 1; push_cast; ring

private lemma integral_affine_unit (a u v : ℝ) :
    ∫ t in a..(a + 1), (u + v * (t - a)) = u + v / 2 := by
  have hP : ∀ t ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun x : ℝ ↦ u * x + v * ((x - a) ^ 2 / 2)) (u + v * (t - a)) t := fun t _ ↦
    (((hasDerivAt_id' t).const_mul u).add
      (((((hasDerivAt_id' t).sub_const a).pow 2).div_const 2).const_mul v)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring

private lemma sum_range_four (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 4, f i = f 0 + f 1 + f 2 + f 3 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma real_log_nine_div_two : Real.log (9 / 2 : ℝ) = 2 * Real.log 3 - Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num),
    show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]

private lemma tsum_log_mul_rpow_tail_le {σ : ℝ} (hσ : 1 < σ)
    (hconv : (2 * σ + 1) / (σ * (σ + 1)) ≤ Real.log (9 / 2 : ℝ)) :
    ∑' j : ℕ, Real.log (((j + 4 : ℕ) : ℝ) + 1) * (((j + 4 : ℕ) : ℝ) + 1) ^ (-σ) ≤
      ((σ - 1) * Real.log (9 / 2 : ℝ) + 1) / (σ - 1) ^ 2 * (9 / 2 : ℝ) ^ (1 - σ) := by
  set f : ℝ → ℝ := fun t ↦ Real.log t * t ^ (-σ)
  set f' : ℝ → ℝ := fun t ↦ (1 - σ * Real.log t) * t ^ (-(σ + 1))
  set f'' : ℝ → ℝ := fun t ↦ (σ * (σ + 1) * Real.log t - (2 * σ + 1)) * t ^ (-(σ + 2))
  set F : ℝ → ℝ := fun t ↦ -(((σ - 1) * Real.log t + 1) / (σ - 1) ^ 2 * t ^ (1 - σ))
  have hrp : ∀ t > (0 : ℝ), ∀ p : ℝ, t⁻¹ * t ^ p = t ^ (p - 1) := fun t ht p ↦ by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; ring
  have hf_deriv : ∀ t > (0 : ℝ), HasDerivAt f (f' t) t := fun t ht ↦
    ((Real.hasDerivAt_log ht.ne').mul
      (Real.hasDerivAt_rpow_const (p := -σ) (Or.inl ht.ne'))).congr_deriv <| by
      dsimp only [f']; rw [hrp t ht (-σ), show -σ - 1 = -(σ + 1) by ring]; ring
  have hf'_deriv : ∀ t > (0 : ℝ), HasDerivAt f' (f'' t) t := fun t ht ↦
    (((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_log ht.ne').const_mul σ)).mul
      (Real.hasDerivAt_rpow_const (p := -(σ + 1)) (Or.inl ht.ne'))).congr_deriv <| by
      dsimp only [f'']; simp only [Pi.sub_apply, zero_sub, neg_mul]
      rw [mul_assoc, hrp t ht (-(σ + 1)), show -(σ + 1) - 1 = -(σ + 2) by ring]; ring
  have hF_deriv : ∀ t > (0 : ℝ), HasDerivAt F (f t) t := fun t ht ↦
    (((((Real.hasDerivAt_log ht.ne').const_mul (σ - 1)).add_const 1).div_const
      ((σ - 1) ^ 2)).mul (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl ht.ne'))).neg.congr_deriv
      <| by
      dsimp only [f]; have hσ1 : σ - 1 ≠ 0 := by linarith
      rw [show (σ - 1) * t⁻¹ / (σ - 1) ^ 2 * t ^ (1 - σ) =
        (σ - 1) / (σ - 1) ^ 2 * (t⁻¹ * t ^ (1 - σ)) by ring,
        hrp t ht (1 - σ), show 1 - σ - 1 = -σ by ring]
      field_simp [hσ1]; ring
  have hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)) := fun t ht ↦
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf'_mono : MonotoneOn f' (Set.Ici (9 / 2 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx ↦ (hf'_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf'_deriv x (by
        rw [interior_Ici] at hx; linarith [Set.mem_Ioi.mp hx])).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have := (div_le_iff₀ (by positivity : 0 < σ * (σ + 1))).mp
      (hconv.trans (Real.log_le_log (by norm_num) (Set.mem_Ioi.mp hx).le))
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _)
  have hstep : ∀ j : ℕ, f (((j + 4 : ℕ) : ℝ) + 1) ≤
      ∫ t in ((9 / 2 : ℝ) + j)..((9 / 2 : ℝ) + j + 1), f t := fun j ↦ by
    set c : ℝ := ((j + 4 : ℕ) : ℝ) + 1
    have hc_eq : (9 / 2 : ℝ) + (j : ℝ) = c - 1 / 2 := by dsimp [c]; push_cast; ring
    have hc_ge : (9 / 2 : ℝ) ≤ c := by dsimp [c]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    have htan : ∀ t ∈ Set.Icc ((9 / 2 : ℝ) + j) ((9 / 2 : ℝ) + j + 1),
        (f c - f' c / 2) + f' c * (t - ((9 / 2 : ℝ) + j)) ≤ f t := fun t ht ↦ by
      have ht_ge : (9 / 2 : ℝ) ≤ t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) j]
      rw [show (f c - f' c / 2) + f' c * (t - ((9 / 2 : ℝ) + j)) = f c + f' c * (t - c) by
        rw [hc_eq]; ring]
      rcases lt_trichotomy c t with hct | rfl | htc
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hct
          (hf_cont.mono fun x hx ↦ show (0 : ℝ) < x by linarith [hx.1])
          (fun x hx ↦ hf_deriv x (by linarith [hx.1]))
        have hle := hf'_mono hc_ge (show (9 / 2 : ℝ) ≤ ξ by linarith [hξ.1]) hξ.1.le
        rw [hslope, le_div_iff₀ (sub_pos.mpr hct)] at hle; linarith
      · linarith
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' htc
          (hf_cont.mono fun x hx ↦ show (0 : ℝ) < x by linarith [hx.1])
          (fun x hx ↦ hf_deriv x (by linarith [hx.1]))
        have hle := hf'_mono (show (9 / 2 : ℝ) ≤ ξ by linarith [hξ.1]) hc_ge hξ.2.le
        rw [hslope, div_le_iff₀ (sub_pos.mpr htc)] at hle; linarith
    calc f c = (f c - f' c / 2) + f' c / 2 := by ring
      _ = ∫ t in ((9 / 2 : ℝ) + j)..((9 / 2 : ℝ) + j + 1),
            ((f c - f' c / 2) + f' c * (t - ((9 / 2 : ℝ) + j))) :=
          (integral_affine_unit ((9 / 2 : ℝ) + j) (f c - f' c / 2) (f' c)).symm
      _ ≤ ∫ t in ((9 / 2 : ℝ) + j)..((9 / 2 : ℝ) + j + 1), f t :=
          intervalIntegral.integral_mono_on (by linarith)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (intervalIntegrable_of_continuousOn_Ioi hf_cont _ _ (by positivity) (by linarith)) htan
  have hpartial : ∀ M : ℕ, ∑ j ∈ Finset.range M, f (((j + 4 : ℕ) : ℝ) + 1) ≤ -F (9 / 2 : ℝ) :=
    fun M ↦ by
      have hsum_le := (Finset.sum_le_sum fun j _ ↦ hstep j).trans
        (sum_integral_adjacent hf_cont (by norm_num) M).le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hF_deriv x (by
          rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) M])] at hx; linarith [hx.1]))
        (intervalIntegrable_of_continuousOn_Ioi hf_cont (9 / 2 : ℝ) ((9 / 2 : ℝ) + M)
          (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) M]))
      have hFM_nonpos : F ((9 / 2 : ℝ) + M) ≤ 0 := by
        have : 0 ≤ Real.log ((9 / 2 : ℝ) + M) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
        have : 0 < σ - 1 := by linarith
        exact neg_nonpos.mpr (by positivity)
      linarith
  have htend := (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦
    mul_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (j + 4)]))
      (Real.rpow_nonneg (by positivity) _)) _).mp
    ((hasSum_log_mul_rpow_neg_deriv_riemannZeta_re hσ).summable.comp_injective
      (add_left_injective 4)).hasSum
  simpa only [f, F, neg_neg, Function.comp_apply] using
    le_of_tendsto htend (Eventually.of_forall hpartial)

/-- Numerical upper bound `(-logDeriv riemannZeta 2).re < 575 / 1000`. -/
theorem neg_re_logDeriv_riemannZeta_two_lt :
    (-logDeriv riemannZeta (2 : ℂ)).re < 575 / 1000 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hld := neg_re_logDeriv_riemannZeta_eq_div 2; rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at hld
  rw [hld]
  have hz2 : (riemannZeta (2 : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two, show ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) by
      push_cast; rfl, Complex.ofReal_re]
  rw [div_lt_iff₀ (by rw [hz2]; positivity)]
  have hhs := hasSum_log_mul_rpow_neg_deriv_riemannZeta_re h2
  rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at hhs
  have hsplit := hhs.summable.sum_add_tsum_nat_add 4; rw [hhs.tsum_eq] at hsplit
  have htail := tsum_log_mul_rpow_tail_le h2 (by
    rw [real_log_nine_div_two]; linarith [Real.log_three_gt_d9, Real.log_two_lt_d9])
  rw [show (((2 : ℝ) - 1) * Real.log (9 / 2 : ℝ) + 1) / ((2 : ℝ) - 1) ^ 2 *
      (9 / 2 : ℝ) ^ (1 - (2 : ℝ)) = (2 / 9 : ℝ) * (2 * Real.log 3 - Real.log 2 + 1) by
    rw [real_log_nine_div_two, show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]; ring]
    at htail
  have hfin : ∑ i ∈ Finset.range 4, Real.log ((i : ℝ) + 1) * ((i : ℝ) + 1) ^ (-(2 : ℝ)) =
      (3 / 8 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * Real.log 3 := by
    rw [sum_range_four]; norm_num only
    rw [Real.log_one, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    ring
  have hden_gt : (16449 / 10000 : ℝ) < (riemannZeta (2 : ℂ)).re := by
    rw [hz2]; nlinarith [Real.pi_gt_d6, Real.pi_pos]
  linarith [hsplit, hfin, htail, Real.log_two_lt_d9, Real.log_three_lt_d9]

private lemma tsum_rpow_neg_three_halves_tail_ge :
    2 / Real.sqrt 5 + 1 / (10 * Real.sqrt 5) ≤
      ∑' j : ℕ, (((j + 4 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  set g : ℝ → ℝ := fun t ↦ t ^ (-(3 / 2 : ℝ))
  set G : ℝ → ℝ := fun t ↦ -2 * t ^ (-(1 / 2 : ℝ))
  have hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)) := fun t ht ↦
    (Real.continuousAt_rpow_const t (-(3 / 2 : ℝ)) (Or.inl ht.ne')).continuousWithinAt
  have hG_deriv : ∀ t > (0 : ℝ), HasDerivAt G (g t) t := fun t ht ↦
    ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')).const_mul (-2)).congr_deriv
      <| by dsimp only [g]; rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
  have hg_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) g :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) hg_cont
      (f' := fun x ↦ -(3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)))
      (f'' := fun x ↦ (15 / 4 : ℝ) * x ^ (-(7 / 2 : ℝ)))
      (fun x hx ↦ ((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ))
        (Or.inl (Set.mem_Ioi.mp (by rwa [interior_Ioi] at hx)).ne')).congr_deriv
          (by norm_num)).hasDerivWithinAt)
      (fun x hx ↦ (((Real.hasDerivAt_rpow_const (p := -(5 / 2 : ℝ))
        (Or.inl (Set.mem_Ioi.mp (by rwa [interior_Ioi] at hx)).ne')).const_mul
          (-(3 / 2 : ℝ))).congr_deriv (by norm_num; ring)).hasDerivWithinAt)
      (fun x hx ↦ mul_nonneg (by norm_num)
        (Real.rpow_nonneg (Set.mem_Ioi.mp (by rwa [interior_Ioi] at hx)).le _))
  have htrap : ∀ j : ℕ,
      ∫ t in ((5 : ℝ) + j)..((5 : ℝ) + j + 1), g t ≤ (g ((5 : ℝ) + j) + g ((5 : ℝ) + j + 1)) / 2 :=
    fun j ↦ by
      set a : ℝ := (5 : ℝ) + j
      have hle : ∀ t ∈ Set.Icc a (a + 1), g t ≤ g a + (g (a + 1) - g a) * (t - a) := fun t ht ↦ by
        simpa only [smul_eq_mul, show (1 - (t - a)) * a + (t - a) * (a + 1) = t by ring,
          show (1 - (t - a)) * g a + (t - a) * g (a + 1) = g a + (g (a + 1) - g a) * (t - a)
            by ring] using hg_conv.2 (by positivity : (0 : ℝ) < a) (by positivity : (0 : ℝ) < a + 1)
          (show 0 ≤ 1 - (t - a) by linarith [ht.2]) (show 0 ≤ t - a by linarith [ht.1]) (by ring)
      calc ∫ t in a..(a + 1), g t
          ≤ ∫ t in a..(a + 1), (g a + (g (a + 1) - g a) * (t - a)) :=
            intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_of_continuousOn_Ioi hg_cont a (a + 1) (by positivity)
                (by linarith))
              (Continuous.intervalIntegrable (by fun_prop) _ _) hle
        _ = (g a + g (a + 1)) / 2 := by rw [integral_affine_unit]; ring
  have hsumm := (hasSum_rpow_neg_riemannZeta_re (by norm_num : (1 : ℝ) < 3 / 2)).summable
    |>.comp_injective (add_left_injective 4)
  set S : ℝ := ∑' j : ℕ, g (((j + 4 : ℕ) : ℝ) + 1)
  have hbound : ∀ M : ℕ, 2 / Real.sqrt 5 - 2 / Real.sqrt ((5 : ℝ) + M) ≤
      S - g 5 / 2 + g ((5 : ℝ) + M) / 2 := fun M ↦ by
    have htele : ∑ j ∈ Finset.range M, (g ((5 : ℝ) + j) + g ((5 : ℝ) + j + 1)) / 2 =
        (∑ j ∈ Finset.range M, g (((j + 4 : ℕ) : ℝ) + 1)) - g 5 / 2 + g ((5 : ℝ) + M) / 2 := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
          show (((M + 4 : ℕ) : ℝ) + 1) = (5 : ℝ) + M by push_cast; ring,
          show (5 : ℝ) + ((M + 1 : ℕ) : ℝ) = (5 : ℝ) + M + 1 by push_cast; ring]; ring
    have hint_le : ∫ t in (5 : ℝ)..((5 : ℝ) + M), g t ≤
        (∑ j ∈ Finset.range M, g (((j + 4 : ℕ) : ℝ) + 1)) - g 5 / 2 + g ((5 : ℝ) + M) / 2 := by
      rw [← sum_integral_adjacent hg_cont (by norm_num) M, ← htele]
      exact Finset.sum_le_sum fun j _ ↦ htrap j
    have hftc : ∫ t in (5 : ℝ)..((5 : ℝ) + M), g t =
        2 / Real.sqrt 5 - 2 / Real.sqrt ((5 : ℝ) + M) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hG_deriv x (by
          rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) M])] at hx; linarith [hx.1]))
        (intervalIntegrable_of_continuousOn_Ioi hg_cont (5 : ℝ) ((5 : ℝ) + M) (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) M]))]
      dsimp only [G]
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; ring
    have hsum_le_S : ∑ j ∈ Finset.range M, g (((j + 4 : ℕ) : ℝ) + 1) ≤ S :=
      hsumm.sum_le_tsum (Finset.range M) fun j _ ↦ Real.rpow_nonneg (by positivity) _
    linarith
  have hlim := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop))))
    (tendsto_const_nhds.add (Tendsto.div_const
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)) 2))
    (Eventually.of_forall hbound)
  have hg5 : g 5 / 2 = 1 / (10 * Real.sqrt 5) := by
    dsimp only [g]
    rw [Real.rpow_neg (by norm_num), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 5), Real.rpow_one, ← Real.sqrt_eq_rpow]; ring
  rw [sub_zero, zero_div, add_zero, hg5] at hlim; linarith

private lemma neg_re_logDeriv_riemannZeta_three_halves_lt_1508 :
    (-logDeriv riemannZeta (3 / 2 : ℂ)).re < 1508 / 1000 := by
  have h32 : (1 : ℝ) < 3 / 2 := by norm_num
  have hld := neg_re_logDeriv_riemannZeta_eq_div (3 / 2)
  rw [show (((3 / 2 : ℝ) : ℂ)) = 3 / 2 by norm_num] at hld; rw [hld]
  have hrpow32 : ∀ x : ℝ, 0 < x → x ^ (-(3 / 2 : ℝ)) = 1 / (x * Real.sqrt x) := fun x hx ↦ by
    rw [Real.rpow_neg hx.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have hsqrt2 : (14142 / 10000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 :=
    ⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2],
     by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]⟩
  have hsqrt3 : (17320 / 10000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 17321 / 10000 :=
    ⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3],
     by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]⟩
  have hsqrt5 : Real.sqrt 5 < 22361 / 10000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hhs_den := hasSum_rpow_neg_riemannZeta_re h32
  rw [show (((3 / 2 : ℝ) : ℂ)) = 3 / 2 by norm_num] at hhs_den
  have hsplit_den := hhs_den.summable.sum_add_tsum_nat_add 4; rw [hhs_den.tsum_eq] at hsplit_den
  have hfin_den : ∑ i ∈ Finset.range 4, ((i : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
      9 / 8 + 1 / (2 * Real.sqrt 2) + 1 / (3 * Real.sqrt 3) := by
    rw [sum_range_four]; norm_num only
    rw [hrpow32 2 (by norm_num), hrpow32 3 (by norm_num)]; ring
  have h1_s2 : (10000 / 28286 : ℝ) < 1 / (2 * Real.sqrt 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith [hsqrt2.2]
  have h1_s3 : (10000 / 51963 : ℝ) < 1 / (3 * Real.sqrt 3) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith [hsqrt3.2]
  have h1_s5 : (21000 / 22361 : ℝ) < 2 / Real.sqrt 5 + 1 / (10 * Real.sqrt 5) := by
    rw [show 2 / Real.sqrt 5 + 1 / (10 * Real.sqrt 5) = 21 / (10 * Real.sqrt 5) by ring,
      div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith [hsqrt5]
  have hden_gt : (2610 / 1000 : ℝ) < (riemannZeta (3 / 2 : ℂ)).re := by
    linarith [hsplit_den, hfin_den, tsum_rpow_neg_three_halves_tail_ge]
  rw [div_lt_iff₀ (by linarith : 0 < (riemannZeta (3 / 2 : ℂ)).re)]
  have hhs_num := hasSum_log_mul_rpow_neg_deriv_riemannZeta_re h32
  rw [show (((3 / 2 : ℝ) : ℂ)) = 3 / 2 by norm_num] at hhs_num
  have hsplit_num := hhs_num.summable.sum_add_tsum_nat_add 4; rw [hhs_num.tsum_eq] at hsplit_num
  have htail_num := tsum_log_mul_rpow_tail_le h32 (by
    rw [real_log_nine_div_two]; linarith [Real.log_three_gt_d9, Real.log_two_lt_d9])
  rw [show (((3 / 2 : ℝ) - 1) * Real.log (9 / 2 : ℝ) + 1) / ((3 / 2 : ℝ) - 1) ^ 2 *
      (9 / 2 : ℝ) ^ (1 - (3 / 2 : ℝ)) =
      (4 * Real.log 3 - 2 * Real.log 2 + 4) * Real.sqrt 2 / 3 by
    rw [real_log_nine_div_two, show (1 - (3 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]; ring] at htail_num
  have hfin_num : ∑ i ∈ Finset.range 4, Real.log ((i : ℝ) + 1) * ((i : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
      Real.log 2 / (2 * Real.sqrt 2) + Real.log 3 / (3 * Real.sqrt 3) + Real.log 2 / 4 := by
    rw [sum_range_four]; norm_num only
    rw [hrpow32 2 (by norm_num), hrpow32 3 (by norm_num), Real.log_one,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; ring
  have hterm2 : Real.log 2 / (2 * Real.sqrt 2) < (2451 / 10000 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.log_two_lt_d9, hsqrt2.1]
  have hterm3 : Real.log 3 / (3 * Real.sqrt 3) < (2115 / 10000 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.log_three_lt_d9, hsqrt3.1]
  have htail_lt : (4 * Real.log 3 - 2 * Real.log 2 + 4) * Real.sqrt 2 / 3 < 33045 / 10000 := by
    nlinarith [Real.log_three_lt_d9, Real.log_three_gt_d9, Real.log_two_lt_d9, Real.log_two_gt_d9,
      Real.sqrt_nonneg 2, hsqrt2.2]
  linarith [hsplit_num, hfin_num, htail_num, Real.log_two_lt_d9]

/-- Numerical upper bound `(-logDeriv riemannZeta (3 / 2)).re < 1515 / 1000`. -/
theorem neg_re_logDeriv_riemannZeta_three_halves_lt :
    (-logDeriv riemannZeta (3 / 2 : ℂ)).re < 1515 / 1000 :=
  neg_re_logDeriv_riemannZeta_three_halves_lt_1508.trans (by norm_num)

/-! ### 6. Bach's Bound (GRH) and Zeta Zero-Sum Bound (RH) -/

private lemma eulerMascheroniConstant_gt_561 :
    (561 / 1000 : ℝ) < Real.eulerMascheroniConstant := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31
  rw [Real.eulerMascheroniSeq, show ((31 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
    Real.log_pow, show harmonic 31 = 290774257297357 / 72201776446800 by
      norm_num [harmonic_succ, harmonic_zero]] at hseq
  push_cast at hseq; linarith [Real.log_two_lt_d9]

private lemma log_pi_gt_11445 : (11445 / 10000 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos,
    show Real.exp (11445 / 10000 : ℝ) = Real.exp (11445 / 20000 : ℝ) ^ 2 by
      rw [sq, ← Real.exp_add]; norm_num]
  have hexp_half : Real.exp (11445 / 20000 : ℝ) < 17723 / 10000 :=
    (Real.exp_bound' (x := (11445 / 20000 : ℝ)) (by norm_num) (by norm_num) (n := 7)
      (by norm_num)).trans_lt (by norm_num [Finset.sum_range_succ, Nat.factorial])
  nlinarith [Real.exp_pos (11445 / 20000 : ℝ), Real.pi_gt_d6]

/-- Unconditional summability of `m_ρ / ‖ρ (ρ + 1)‖` over nontrivial zeros of `L(s, χ)`. -/
theorem summable_inv_norm_nontrivialZero_mul_add_one {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Summable fun ρ : ℂ ↦ (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ :=
  (summable_norm_iff.mpr (summable_nontrivialZero_inv_mul_add_one hχ hne)).congr fun ρ ↦ by
    rw [norm_div, Complex.norm_natCast]

/-- Bach's bound under GRH for a nonprincipal primitive Dirichlet character `χ` modulo `m`:
`∑' ρ, m_ρ / ‖ρ (ρ + 1)‖ ≤ (2 / 3) (log m + 5 / 3)`. -/
theorem tsum_inv_norm_nontrivialZero_le {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hGRH : χ.RiemannHypothesis) :
    ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      (2 / 3 : ℝ) * (Real.log (m : ℝ) + 5 / 3) := by
  have hmc := dirichletData_hasMeromorphicContinuation χ hχ
  obtain ⟨hsum_re, htsum_re⟩ := re_logDeriv_entireCompletion_eq_tsum hmc
    (dirichletData_hasFunctionalEquation χ hχ) (orderLE_dirichletData_entireCompletion hχ hne)
    (dirichletData_entireCompletion_zero_ne_zero χ hχ)
    (fun ρ hρ ↦ let h := re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hρ
      ⟨h.1.le, h.2.le⟩)
    (dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ (s := 3 / 2) (by norm_num))
  have hpt : ∀ ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      (4 / 3 : ℝ) * ((analyticOrderNatAt (dirichletData χ hχ).entireCompletion ρ : ℝ) *
        (((3 / 2 : ℂ) - ρ)⁻¹).re) := fun ρ ↦ by
    by_cases hm0 : nontrivialZeroOrder χ ρ = 0
    · rw [hm0, ← nontrivialZeroOrder_eq_analyticOrderNatAt hχ hne ρ, hm0]; simp
    · have hioo := re_mem_Ioo_of_nontrivialZeroOrder_ne_zero hχ hne hm0
      have hfz : (dirichletData χ hχ).entireCompletion ρ = 0 := by
        by_contra hnz; rw [nontrivialZeroOrder_eq_analyticOrderNatAt hχ hne ρ] at hm0
        exact hm0 (by rw [analyticOrderNatAt,
          (hmc.analyticAt_entireCompletion ρ).analyticOrderAt_eq_zero.mpr hnz]; rfl)
      have hre : ρ.re = 1 / 2 := hGRH ρ hioo.1 hioo.2
        ((dirichletData_entireCompletion_eq_zero_iff χ hχ hne hioo.1).mp hfz)
      set t : ℝ := ρ.im
      have hinv_re : (((3 / 2 : ℂ) - ρ)⁻¹).re = 1 / (1 + t ^ 2) := by
        rw [Complex.inv_re, Complex.normSq_apply,
          show ((3 / 2 : ℂ) - ρ).re = 1 by simp [hre]; norm_num,
          show ((3 / 2 : ℂ) - ρ).im = -t by simp [t]]; ring
      have hnorm_ge : (3 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖ρ * (ρ + 1)‖ := by
        have hsq : ((3 / 4 : ℝ) * (1 + t ^ 2)) ^ 2 ≤ ‖ρ * (ρ + 1)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, map_mul, Complex.normSq_apply, Complex.normSq_apply,
            show (ρ + 1).re = 3 / 2 by simp [hre]; norm_num,
            show (ρ + 1).im = t by simp [t], hre]; nlinarith [sq_nonneg t]
        nlinarith [norm_nonneg (ρ * (ρ + 1)), sq_nonneg t]
      have hdiv_le : 1 / ‖ρ * (ρ + 1)‖ ≤ (4 / 3 : ℝ) * (((3 / 2 : ℂ) - ρ)⁻¹).re := by
        rw [hinv_re, div_le_iff₀ (lt_of_lt_of_le (by positivity) hnorm_ge),
          show (4 / 3 : ℝ) * (1 / (1 + t ^ 2)) * ‖ρ * (ρ + 1)‖ =
            (4 / 3 : ℝ) * ‖ρ * (ρ + 1)‖ / (1 + t ^ 2) by ring, le_div_iff₀ (by positivity)]
        linarith
      rw [nontrivialZeroOrder_eq_analyticOrderNatAt hχ hne ρ, div_eq_mul_inv, ← one_div,
        mul_left_comm (4 / 3 : ℝ)]
      exact mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
  have hsum_le : ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      (4 / 3 : ℝ) * (logDeriv (dirichletData χ hχ).entireCompletion (3 / 2 : ℂ)).re := by
    have hle := (summable_inv_norm_nontrivialZero_mul_add_one hχ hne).tsum_le_tsum hpt
      (hsum_re.mul_left (4 / 3 : ℝ))
    rwa [tsum_mul_left, ← htsum_re, ← logDeriv_apply] at hle
  have hld := logDeriv_dirichletData_entireCompletion_eq_digamma χ hχ hne (s := 3 / 2)
    (by norm_num) (χ.LFunction_ne_zero_of_one_le_re (.inl hne) (by norm_num))
  classical
  have hre_ld : (logDeriv (dirichletData χ hχ).entireCompletion (3 / 2 : ℂ)).re =
      Real.log (m : ℝ) / 2 +
        ((Complex.digamma (((3 / 2 : ℂ) + if χ.Even then 0 else 1) / 2)).re / 2 -
          Real.log Real.pi / 2) + (logDeriv χ.LFunction (3 / 2 : ℂ)).re := by
    simpa only [add_re, sub_re, div_ofNat_re, Complex.ofReal_re] using congrArg Complex.re hld
  have hL_bound : (logDeriv χ.LFunction (3 / 2 : ℂ)).re < 1508 / 1000 := by
    have hL := norm_logDeriv_LFunction_le_neg_logDeriv_riemannZeta χ (σ := 3 / 2) (by norm_num)
    rw [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num] at hL
    exact (Complex.re_le_norm _).trans_lt
      (hL.trans_lt neg_re_logDeriv_riemannZeta_three_halves_lt_1508)
  have hlog2 : (Complex.log 2).re = Real.log 2 := by rw [complex_log_two, Complex.ofReal_re]
  have hdig_le : (Complex.digamma (((3 / 2 : ℂ) + if χ.Even then 0 else 1) / 2)).re ≤
      -Real.eulerMascheroniConstant - 3 * Real.log 2 - Real.pi / 2 + 4 := by
    rcases χ.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, add_zero, show (3 / 2 : ℂ) / 2 = 3 / 4 by ring,
        digamma_three_fourths, add_re, sub_re, neg_re, mul_re, re_ofNat, im_ofNat, div_ofNat_re,
        ofReal_re, zero_mul, sub_zero, hlog2]; linarith [Real.pi_lt_four]
    · simp only [ho.not_even, ↓reduceIte, show ((3 / 2 : ℂ) + 1) / 2 = 5 / 4 by ring,
        digamma_five_fourths, add_re, sub_re, neg_re, mul_re, re_ofNat, im_ofNat, div_ofNat_re,
        ofReal_re, zero_mul, sub_zero, hlog2]; linarith
  linarith [hsum_le, hre_ld, hL_bound, hdig_le, eulerMascheroniConstant_gt_561, Real.log_two_gt_d9,
    Real.pi_gt_d6, log_pi_gt_11445]

private lemma zetaNontrivialZeroOrder_eq_analyticOrderNatAt_xi (ρ : ℂ) :
    zetaNontrivialZeroOrder ρ = analyticOrderNatAt zetaEntireCompletion ρ := by
  rw [zetaNontrivialZeroOrder_def]; split_ifs with hstrip
  · have hord1 : RiemannZeta.zetaZeroOrder ρ = analyticOrderNatAt riemannZeta₁ ρ := by
      have hm := RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq ρ
      rw [(RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicOrderAt_eq,
        ← ENat.natCast_toNat (RiemannZeta.analyticOrderAt_riemannZeta₁_ne_top ρ)] at hm
      rw [analyticOrderNatAt]; exact_mod_cast (by simpa using hm.symm :
        (RiemannZeta.zetaZeroOrder ρ : ℤ) = ((analyticOrderAt riemannZeta₁ ρ).toNat : ℤ))
    have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hstrip; linarith [hstrip.1]
    have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hstrip; linarith [hstrip.2]
    have hΓ_an : AnalyticAt ℂ (fun z : ℂ ↦ z * Complex.Gammaℝ z) ρ :=
      analyticAt_id.mul (DifferentiableOn.analyticAt
        (fun z hz ↦ (differentiableAt_Gammaℝ_of_ne_zero
          (Complex.Gammaℝ_ne_zero_of_re_pos hz.out)).differentiableWithinAt)
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hstrip.1))
    have hev : zetaEntireCompletion =ᶠ[𝓝 ρ] (fun z : ℂ ↦ z * Complex.Gammaℝ z) * riemannZeta₁ := by
      filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds
        ⟨hstrip.1, hρ1⟩] with z ⟨hzre, hz1⟩
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzre
      have hζ := riemannZeta_def_of_ne_zero hz0; rw [riemannZeta_eq_inv_sub_mul hz1] at hζ
      rw [Pi.mul_apply, zetaEntireCompletion_eq_mul hz0 hz1,
        ((eq_div_iff (Complex.Gammaℝ_ne_zero_of_re_pos hzre)).mp hζ).symm]
      field_simp [sub_ne_zero.mpr hz1]
    rw [hord1, analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev,
      analyticOrderAt_mul hΓ_an (RiemannZeta.analyticAt_riemannZeta₁ ρ),
      hΓ_an.analyticOrderAt_eq_zero.mpr (mul_ne_zero hρ0 (Complex.Gammaℝ_ne_zero_of_re_pos
        hstrip.1)), zero_add]
  · symm; rw [analyticOrderNatAt,
      (differentiable_zetaEntireCompletion.analyticAt ρ).analyticOrderAt_eq_zero.mpr fun h0 ↦
        hstrip (Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero h0)]
    rfl

private lemma divisor_zetaEntireCompletion_eq (ρ : ℂ) :
    MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ =
      (analyticOrderNatAt zetaEntireCompletion ρ : ℤ) :=
  MeromorphicOn.divisor_eq_analyticOrderNatAt
    (fun z _ ↦ (differentiable_zetaEntireCompletion.analyticAt z).meromorphicAt)
    (differentiable_zetaEntireCompletion.analyticAt ρ) (Set.mem_univ _)

private lemma tsum_zetaNontrivialZeroOrder_eq_zetaZeroIdx {g : ℂ → ℝ}
    (hg_nn : ∀ ρ : ℂ, 0 ≤ g ρ)
    (hsum_idx : Summable fun i : Complex.ZetaZeroIdx ↦ g (Complex.zetaZeroVal i)) :
    Summable (fun ρ : ℂ ↦ (zetaNontrivialZeroOrder ρ : ℝ) * g ρ) ∧
      ∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℝ) * g ρ =
        ∑' i : Complex.ZetaZeroIdx, g (Complex.zetaZeroVal i) := by
  have hsig := (summable_sigma_of_nonneg (fun i : Complex.ZetaZeroIdx ↦
    hg_nn (Complex.zetaZeroVal i))).mp hsum_idx
  have hfib : ∀ ρ : Complex.ZetaZeroSupport,
      (∑' j : Fin (Complex.zetaZeroMult ρ), g (Complex.zetaZeroVal ⟨ρ, j⟩)) =
        (zetaNontrivialZeroOrder (ρ : ℂ) : ℝ) * g (ρ : ℂ) := fun ρ ↦ by
    rw [tsum_fintype, zetaNontrivialZeroOrder_eq_analyticOrderNatAt_xi,
      show analyticOrderNatAt zetaEntireCompletion (ρ : ℂ) = Complex.zetaZeroMult ρ by
        rw [Complex.zetaZeroMult_def, divisor_zetaEntireCompletion_eq]
        exact (Int.toNat_natCast _).symm]
    simp [Complex.zetaZeroVal_def, Finset.sum_const, nsmul_eq_mul]
  have hvanish : ∀ ρ : ℂ, ρ ∉ Set.range ((↑) : Complex.ZetaZeroSupport → ℂ) →
      (zetaNontrivialZeroOrder ρ : ℝ) * g ρ = 0 := fun ρ hρ ↦ by
    have hdiv0 : MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ = 0 := by
      by_contra hne; exact hρ ⟨⟨ρ, hne⟩, rfl⟩
    rw [divisor_zetaEntireCompletion_eq] at hdiv0
    have hm0 : analyticOrderNatAt zetaEntireCompletion ρ = 0 := by exact_mod_cast hdiv0
    rw [zetaNontrivialZeroOrder_eq_analyticOrderNatAt_xi, hm0, Nat.cast_zero, zero_mul]
  have hhas : HasSum (fun ρ : ℂ ↦ (zetaNontrivialZeroOrder ρ : ℝ) * g ρ)
      (∑' ρ : Complex.ZetaZeroSupport, (zetaNontrivialZeroOrder (ρ : ℂ) : ℝ) * g (ρ : ℂ)) :=
    (Function.Injective.hasSum_iff Subtype.coe_injective hvanish).mp (hsig.2.congr hfib).hasSum
  exact ⟨hhas.summable, hhas.tsum_eq.trans
    ((hsum_idx.tsum_sigma' hsig.1).symm ▸ tsum_congr fun ρ ↦ (hfib ρ).symm)⟩

private lemma norm_mul_add_one_ge_sq_of_re_pos {ρ : ℂ} (hre : 0 < ρ.re) :
    ‖ρ‖ ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
  rw [norm_mul, sq]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ρ)
  have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]; nlinarith
  nlinarith [norm_nonneg ρ, norm_nonneg (ρ + 1)]

private lemma summable_inv_norm_zetaZeroVal_mul_add_one :
    Summable fun i : Complex.ZetaZeroIdx ↦
      (1 : ℝ) / ‖Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)‖ :=
  Complex.summable_zetaZeroVal_inv_norm_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
    rw [one_div]
    exact inv_anti₀ (sq_pos_of_pos (norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)))
      (norm_mul_add_one_ge_sq_of_re_pos (Complex.zetaZeroVal_mem_criticalStrip i).1)

/-- Unconditional summability of `m_ρ / ‖ρ (ρ + 1)‖` over nontrivial zeros of `ζ`. -/
theorem summable_inv_norm_zetaNontrivialZero_mul_add_one :
    Summable fun ρ : ℂ ↦ (zetaNontrivialZeroOrder ρ : ℝ) / ‖ρ * (ρ + 1)‖ :=
  ((tsum_zetaNontrivialZeroOrder_eq_zetaZeroIdx
    (g := fun ρ : ℂ ↦ (1 : ℝ) / ‖ρ * (ρ + 1)‖) (fun _ ↦ by positivity)
    summable_inv_norm_zetaZeroVal_mul_add_one).1).congr fun _ ↦ by ring

/-- Under the Riemann Hypothesis, `∑' ρ, m_ρ / ‖ρ (ρ + 1)‖ ≤ γ + 2 - log (4 π)`. -/
theorem tsum_inv_norm_zetaNontrivialZero_le (hRH : RiemannHypothesis) :
    ∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) := by
  have htrans := tsum_zetaNontrivialZeroOrder_eq_zetaZeroIdx
    (g := fun ρ : ℂ ↦ (1 : ℝ) / ‖ρ * (ρ + 1)‖) (fun _ ↦ by positivity)
    summable_inv_norm_zetaZeroVal_mul_add_one
  rw [(tsum_congr fun _ ↦ by ring).trans htrans.2]
  have hpt : ∀ i : Complex.ZetaZeroIdx,
      (1 : ℝ) / ‖Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)‖ ≤
        2 * ((Complex.zetaZeroVal i)⁻¹).re := fun i ↦ by
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have hne1 : Complex.zetaZeroVal i ≠ 1 := fun h ↦ by
      rw [h, one_re] at hstrip; linarith [hstrip.2.1]
    have hre : (Complex.zetaZeroVal i).re = 1 / 2 :=
      (riemannHypothesis_iff_strip.mp hRH) (Complex.zetaZeroVal i) hstrip.1 hstrip.2.1
        ((Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hne1).mp
          (Complex.zetaEntireCompletion_zetaZeroVal i))
    rw [show 2 * ((Complex.zetaZeroVal i)⁻¹).re = (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hre]; ring, one_div]
    exact inv_anti₀ (sq_pos_of_pos (norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)))
      (norm_mul_add_one_ge_sq_of_re_pos hstrip.1)
  have hle := summable_inv_norm_zetaZeroVal_mul_add_one.tsum_le_tsum hpt
    (Complex.summable_re_inv_zetaZeroVal.mul_left 2)
  rw [tsum_mul_left, Complex.tsum_re_inv_zetaZeroVal] at hle; linarith

/-- Conditional GRH companion alias for `tsum_inv_norm_nontrivialZero_le`. -/
theorem tsum_inv_norm_nontrivialZero_le_of_grh {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hGRH : χ.RiemannHypothesis) :
    ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      (2 / 3 : ℝ) * (Real.log (m : ℝ) + 5 / 3) :=
  tsum_inv_norm_nontrivialZero_le hχ hne hGRH

/-- Conditional RH companion alias for `tsum_inv_norm_zetaNontrivialZero_le`. -/
theorem tsum_inv_norm_zetaNontrivialZero_le_of_rh (hRH : RiemannHypothesis) :
    ∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) :=
  tsum_inv_norm_zetaNontrivialZero_le hRH

end Papers.arxiv_2311_17231
