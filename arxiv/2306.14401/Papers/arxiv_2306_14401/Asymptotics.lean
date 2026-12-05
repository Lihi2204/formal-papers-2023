module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon T. Butler, Tsutomu Sasao, Shinobu
   Nagayama, "On the distribution of sensitivities of symmetric Boolean functions",
   arXiv:2306.14401, https://arxiv.org/abs/2306.14401. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.BenderSingularity
public import Papers.arxiv_2306_14401.GeneratingFunction

import Mathlib.Analysis.Analytic.Constructions

/-!
# Section 5: Asymptotic Approximation for Maximum-Sensitivity Symmetric Boolean Functions

This module formalizes Section 5 of Butler, Sasao, and Nagayama (`arXiv:2306.14401`,
`TOC_Submitted.tex:303-348`):

* **Definition 5.1 (`\label{d3}`, `TOC_Submitted.tex:306-311`)**: asymptotic approximation
  `AsymptoticallyApprox f g` ($\lim_{n \to \infty} f_n / g_n = 1$) and equivalence with
  `Asymptotics.IsEquivalent` (`asymptoticallyApprox_iff_isEquivalent`).
* **Theorem 5.1 (`\label{e8}`, `\cite{ben74}`, `TOC_Submitted.tex:315-324`)**: Bender's algebraic
  singularity theorem (`theorem_5_1_bender`), recalled 1-to-1 from
  `PaperLib.Combinatorics.Analytic.BenderSingularity` under standard Lean axioms.
* **Equation (7) (`\label{e91}`, `TOC_Submitted.tex:329-332`)**: verification of
  `HasAlgebraicCircleSingularities` for $A(z) = \frac{4z}{1 - 2z} - \frac{2z}{1 - z - z^2}$ on its
  circle of convergence $|z| = 1 / 2$ with $\alpha_1 = 1 / 2$, $\omega_1 = 1$, $g_1(z) = 4z$,
  $g_1(1 / 2) = 2$ (`hasAlgebraicCircleSingularities_A_gf`).
* **Equation (8) (`\label{e19}`, `TOC_Submitted.tex:335-337`)**: direct deduction from Theorem 5.1
  that $a_n - \frac{1}{n} \frac{2 \cdot n^1}{\Gamma(1) (1 / 2)^n} = o((1 / 2)^{-n} n^{1 - 1})$
  (`eq_8_bender_instantiation`).
* **Equation (9) (`TOC_Submitted.tex:338-343`)**: $a_n \sim 2^{n + 1}$
  (`eq_9_asymptoticallyApprox`, `eq_9_isEquivalent`) and $\lim_{n \to \infty} a_n / 2^{n + 1} = 1$
  (`ratio_maxSensitivity_tendsto_one`).
-/

public section

namespace Papers.arxiv_2306_14401

open Asymptotics Filter PaperLib PaperLib.BenderSingularity
open scoped Topology

/-! ### 1. Definition 5.1 (`\label{d3}`) and Theorem 5.1 (`\label{e8}`, Bender 1974) -/

/-- **Definition 5.1 (`\label{d3}`, `TOC_Submitted.tex:306-311`)**: $f_n \sim g_n$ holds when
$\lim_{n \to \infty} \frac{f_n}{g_n} = 1$. -/
def AsymptoticallyApprox (f g : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ f n / g n) atTop (𝓝 1)

/-- For eventually nonvanishing $g_n$, Definition 5.1 (`AsymptoticallyApprox f g`) is equivalent to
Mathlib's `f ~[atTop] g` (`Asymptotics.IsEquivalent`). -/
theorem asymptoticallyApprox_iff_isEquivalent {f g : ℕ → ℝ} (hg : ∀ᶠ n in atTop, g n ≠ 0) :
    AsymptoticallyApprox f g ↔ f ~[atTop] g :=
  (Asymptotics.isEquivalent_iff_tendsto_one hg).symm

/-- **Theorem 5.1 (`\label{e8}`, `\cite{ben74}`, `TOC_Submitted.tex:315-324`)**: Bender's theorem
for power series $A(z) = \sum_{n \ge 0} a_n z^n$ with algebraic singularities on the circle of
convergence $|z| = r$, proved under standard Lean axioms in
`PaperLib.Combinatorics.Analytic.BenderSingularity`. -/
theorem theorem_5_1_bender
    {A : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} {ι : Type*} {I I_max : Finset ι}
    {t : ι → AlgebraicSingularTerm r}
    (hA : HasAlgebraicCircleSingularities A a r I t) (hI : I.Nonempty)
    (hI_max : ∀ i, i ∈ I_max ↔ i ∈ I ∧ (t i).weight = I.sup' hI (fun j ↦ (t j).weight)) :
    (fun n : ℕ ↦ a n - (1 / (n : ℂ)) * ∑ i ∈ I_max,
        (t i).factor (t i).loc * (n : ℂ) ^ ((t i).weight : ℂ) /
          (Complex.Gamma ((t i).weight : ℂ) * (t i).loc ^ n))
      =o[atTop]
      (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (I.sup' hI (fun j ↦ (t j).weight) - 1)) :=
  hA.coeff_sub_dominant_sum_isLittleO hI hI_max

/-! ### 2. Equations (7), (8), and (9) for $A(z)$ (`TOC_Submitted.tex:328-343`) -/

/-- Dominant algebraic singular term of $A(z) = \frac{4z}{1 - 2z} - \frac{2z}{1 - z - z^2}$ on its
circle of convergence $|z| = 1 / 2$: $\alpha_1 = 1 / 2$, weight $\omega_1 = 1$, and analytic factor
$g_1(z) = 4z$ with $g_1(1 / 2) = 2$ (`TOC_Submitted.tex:331-336`). -/
noncomputable def singularTermA : AlgebraicSingularTerm (1 / 2) where
  loc := 1 / 2
  norm_loc := by norm_num
  weight := 1
  weight_ne_neg_nat := fun m ↦ by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  factor := fun z ↦ 4 * z
  analyticAt_factor := analyticAt_const.mul analyticAt_id

/-- Value of the singular factor $g_1(\alpha_1) = 4 \cdot (1 / 2) = 2$ substituted into Equation (8)
(`TOC_Submitted.tex:331-336`). -/
@[simp]
theorem singularTermA_factor_loc : singularTermA.factor singularTermA.loc = 2 := by
  simp [singularTermA]
  norm_num

/-- **Equation (7) (`\label{e91}`, `TOC_Submitted.tex:329-332`)**: $A(z) = \frac{4z}{1 - 2z} -
\frac{2z}{1 - z - z^2}$ satisfies `HasAlgebraicCircleSingularities` on $|z| = 1 / 2$ with sole
circle singularity `singularTermA` at $\alpha_1 = 1 / 2$ (since $1 - z - z^2 \ne 0$ throughout
$|z| \le 1 / 2$). -/
theorem hasAlgebraicCircleSingularities_A_gf :
    HasAlgebraicCircleSingularities A_gf ogfCoeffA (1 / 2) {()} (fun _ ↦ singularTermA) where
  radius_pos := by norm_num
  hasFPowerSeriesOnBall := hasFPowerSeriesOnBall_A_gf
  analyticAt_closedBall := by
    intro z hz hne
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact analyticAt_A_gf_of_ne_half hz (hne () (Finset.mem_singleton_self ()))
  local_expansion := by
    intro _ _
    refine ⟨{()}, fun w ↦ -NNoOne_gf w, by simp, analyticAt_neg_NNoOne_gf_half, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z _
    simp only [Finset.sum_singleton, singularTermA, Complex.ofReal_one]
    exact A_gf_eq_neg_NNoOne_add_pole z

/-- **Equation (8) (`\label{e19}`, `TOC_Submitted.tex:335-337`)**: applying Theorem 5.1 to $A(z)$
yields
$$
  a_n - \frac{1}{n} \frac{2 \cdot n^1}{\Gamma(1) \, (1 / 2)^n}
  = o\!\left((1 / 2)^{-n} n^{1 - 1}\right) \qquad (n \to \infty).
$$ -/
theorem eq_8_bender_instantiation :
    (fun n : ℕ ↦ (numMaxSensitivitySymmetric n : ℂ) -
        (1 / (n : ℂ)) * (2 * (n : ℂ) ^ (1 : ℂ) / (Complex.Gamma 1 * (1 / 2 : ℂ) ^ n)))
      =o[atTop]
      (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ) ^ ((1 : ℝ) - 1)) := by
  have hI : ({()} : Finset Unit).Nonempty := Finset.singleton_nonempty ()
  have ho := theorem_5_1_bender hasAlgebraicCircleSingularities_A_gf hI (I_max := {()})
    (by simp)
  simp only [Finset.sum_singleton, Finset.sup'_singleton, singularTermA_factor_loc] at ho
  have hlhs : (fun n : ℕ ↦ ogfCoeffA n -
      (1 / (n : ℂ)) * (2 * (n : ℂ) ^ ((singularTermA.weight : ℝ) : ℂ) /
        (Complex.Gamma ((singularTermA.weight : ℝ) : ℂ) * singularTermA.loc ^ n)))
      =ᶠ[atTop]
      (fun n : ℕ ↦ (numMaxSensitivitySymmetric n : ℂ) -
        (1 / (n : ℂ)) * (2 * (n : ℂ) ^ (1 : ℂ) / (Complex.Gamma 1 * (1 / 2 : ℂ) ^ n))) := by
    filter_upwards [eventually_ne_atTop 0] with n hn0
    rw [ogfCoeffA_of_ne_zero hn0]
    simp [singularTermA]
  have hrhs : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ) ^ (singularTermA.weight - 1)) =
      (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ) ^ ((1 : ℝ) - 1)) := rfl
  exact ho.congr' hlhs hrhs.eventuallyEq

/-- **Equation (9) (`TOC_Submitted.tex:338-340`, `IsEquivalent` form)**: the number $a_n$ of
$n$-variable symmetric Boolean functions with sensitivity $n$ satisfies $a_n \sim 2^{n + 1}$ as
$n \to \infty$. -/
theorem eq_9_isEquivalent :
    (fun n : ℕ ↦ (numMaxSensitivitySymmetric n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) := by
  have ho := eq_8_bender_instantiation
  rw [Asymptotics.IsEquivalent]
  rw [Asymptotics.isLittleO_iff] at ho ⊢
  intro c hc
  filter_upwards [eventually_ne_atTop 0, ho hc] with n hn0 hno
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hmain_eq : (1 / (n : ℂ)) * (2 * (n : ℂ) ^ (1 : ℂ) / (Complex.Gamma 1 * (1 / 2 : ℂ) ^ n)) =
      ((2 : ℝ) ^ (n + 1) : ℂ) := by
    rw [Complex.cpow_one, Complex.Gamma_one, one_mul, one_div (2 : ℂ), inv_pow, div_inv_eq_mul]
    push_cast
    rw [pow_succ']
    field_simp
  have hrhs_eq : (1 / 2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ) ^ ((1 : ℝ) - 1) = (2 : ℝ) ^ n := by
    rw [sub_self, Real.rpow_zero, mul_one, one_div, inv_zpow, zpow_neg, inv_inv, zpow_natCast]
  rw [hmain_eq, hrhs_eq] at hno
  have hnorm_lhs : ‖(numMaxSensitivitySymmetric n : ℂ) - ((2 : ℝ) ^ (n + 1) : ℂ)‖ =
      ‖(numMaxSensitivitySymmetric n : ℝ) - (2 : ℝ) ^ (n + 1)‖ := by
    norm_cast
  rw [hnorm_lhs] at hno
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have h2pos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
  rw [Real.norm_of_nonneg h2pos] at hno
  rw [Real.norm_of_nonneg h2pos1]
  have hle : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    linarith
  exact hno.trans (mul_le_mul_of_nonneg_left hle hc.le)

/-- **Equation (9) (`TOC_Submitted.tex:338-340`, Definition 5.1 form)**:
$a_n \sim 2^{n + 1}$ in the sense of Definition 5.1 ($\lim_{n \to \infty} \frac{a_n}{2^{n + 1}} =
1$). -/
theorem eq_9_asymptoticallyApprox :
    AsymptoticallyApprox (fun n : ℕ ↦ (numMaxSensitivitySymmetric n : ℝ))
      (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) := by
  refine (asymptoticallyApprox_iff_isEquivalent ?_).mpr eq_9_isEquivalent
  exact Eventually.of_forall fun n ↦ pow_ne_zero (n + 1) two_ne_zero

/-- **Concluding proportion limit (`TOC_Submitted.tex:342-343`)**: the fraction of $n$-variable
symmetric Boolean functions having maximum sensitivity $s(f) = n$ converges to $1$ as
$n \to \infty$. -/
theorem ratio_maxSensitivity_tendsto_one :
    Tendsto (fun n : ℕ ↦ (numMaxSensitivitySymmetric n : ℝ) / (numSymmetric n : ℝ))
      atTop (𝓝 1) := by
  simpa [AsymptoticallyApprox, numSymmetric_eq] using eq_9_asymptoticallyApprox

end Papers.arxiv_2306_14401
