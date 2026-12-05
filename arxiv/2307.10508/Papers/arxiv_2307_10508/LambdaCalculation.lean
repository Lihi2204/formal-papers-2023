module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Ines Aniceto, Daniel
   J. VandenHeuvel, Scott W. McCue, "Locating complex singularities of Burgers' equation using
   exponential asymptotics and transseries", arXiv:2307.10508, https://arxiv.org/abs/2307.10508,
   DOI: https://doi.org/10.1098/rspa.2023.0516. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ParabolicCylinder.Asymptotics
public import Papers.arxiv_2307_10508.ExactSolution
public import Papers.arxiv_2307_10508.StokesAnalysis

import PaperLib.Analysis.SpecialFunctions.GammaRatio

/-!
# Inner-Outer Rescaling and Calculation of $\Lambda$ (`arXiv:2307.10508`, Appendix B)

Formalizes Appendix B (, lines 823–857) of Lustri, Aniceto, VandenHeuvel, and
McCue, *Locating complex singularities of Burgers' equation using exponential asymptotics and
transseries* (`arXiv:2307.10508`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_10508.innerHatV`, `Papers.arxiv_2307_10508.rescaledHatODEResidual`,
  `Papers.arxiv_2307_10508.rescaledInnerODEResidual_innerHatV_eq`: inner-outer pole rescaling
  $z / (2\sqrt{\mu}) = \epsilon \hat{z}$, $V(z) = \hat{V}(\hat{z}) / \epsilon$, and the exact
  transformed ODE `\eqref{eq.Vinn}`.
* `Papers.arxiv_2307_10508.vHatGenCoeff`, `Papers.arxiv_2307_10508.vHatGenTerm`,
  `Papers.arxiv_2307_10508.vHatGenTerm_recur`, `Papers.arxiv_2307_10508.vHatCoeff`:
  power-series expansion `\eqref{eq.Vinsum}` satisfying the Appendix B recurrence for arbitrary
  leading coefficient $\hat{V}_0$, unique determination $\hat{V}_0 = -\mathrm{i}/(4\sqrt{\mu})$
  from factorial growth matching (`vHat0_factorial_growth_iff`), and exact scaling
  $c_n(\mu) = (2\sqrt{\mu})^{2n+1} \hat{V}_n(\mu)$ (`vSeriesCoeff_eq_mul_vHatCoeff`).
* `Papers.arxiv_2307_10508.parabolicDenomCoeff`, `Papers.arxiv_2307_10508.parabolicNumCoeff`,
  `Papers.arxiv_2307_10508.vQuotientCoeff`,
  `Papers.arxiv_2307_10508.vSeriesCoeff_eq_mul_vQuotientCoeff`: formal parabolic-cylinder
  quotient identity $c_n(\mu) = (-\mathrm{i}/2)\,q_n(\mu)$ and asymptotic dominance
  $q_n(\mu) / A_n(\mu) \to 1$ (`tendsto_vQuotientCoeff_div_parabolicNumCoeff`).
* `Papers.arxiv_2307_10508.tendsto_vHatCoeff_mul_div_Gamma`,
  `Papers.arxiv_2307_10508.tendsto_vHatCoeff_mul_div_Gamma_eq_exactLambda`,
  `Papers.arxiv_2307_10508.tendsto_vHatCoeff_ratio`: unconditional proof of the Appendix B
  matching limit `\eqref{eq.Vcomp}`, identification with `exactLambda μ`, and the consecutive
  factorial ratio asymptotic.

## Source correspondence

- , , and unlabelled recurrence (Appendix B, lines 826–837):
  `Papers.arxiv_2307_10508.innerHatV`,
  `Papers.arxiv_2307_10508.rescaledHatODEResidual`,
  `Papers.arxiv_2307_10508.rescaledInnerODEResidual_innerHatV_eq`,
  `Papers.arxiv_2307_10508.vHatGenCoeff`,
  `Papers.arxiv_2307_10508.vHatGenTerm_zero_ode`,
  `Papers.arxiv_2307_10508.vHatGenTerm_recur`,
  `Papers.arxiv_2307_10508.vHatCoeff`,
  `Papers.arxiv_2307_10508.vHatCoeff_succ`,
  `Papers.arxiv_2307_10508.vSeriesCoeff_eq_mul_vHatCoeff`.
-  and factorial growth matching (Appendix B, lines 838–846):
  `Papers.arxiv_2307_10508.vHat0_factorial_growth_iff`,
  `Papers.arxiv_2307_10508.tendsto_vHatCoeff_mul_div_Gamma`,
  `Papers.arxiv_2307_10508.tendsto_vHatCoeff_mul_div_Gamma_eq_exactLambda`,
  `Papers.arxiv_2307_10508.tendsto_vHatCoeff_ratio`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10508

open Asymptotics Filter Set Topology
open scoped Real

section LambdaCalculation

private lemma sum_range_two_mul_add_one_mul_aux (f : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 * (j : ℂ) + 1) * f j * f (n - j) =
      ((n + 1 : ℕ) : ℂ) * ∑ j ∈ Finset.range (n + 1), f j * f (n - j) := by
  have href : ∑ j ∈ Finset.range (n + 1), (2 * (j : ℂ) + 1) * f j * f (n - j) =
      ∑ j ∈ Finset.range (n + 1), (2 * ((n - j : ℕ) : ℂ) + 1) * f (n - j) * f j := by
    conv_lhs =>
      rw [← Finset.sum_range_reflect (fun j ↦ (2 * (j : ℂ) + 1) * f j * f (n - j)) (n + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hadd : 2 * ∑ j ∈ Finset.range (n + 1), (2 * (j : ℂ) + 1) * f j * f (n - j) =
      ((n + 1 : ℕ) : ℂ) * 2 * ∑ j ∈ Finset.range (n + 1), f j * f (n - j) := by
    rw [two_mul, Finset.mul_sum]; nth_rw 2 [href]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; push_cast; ring
  linear_combination hadd / 2

/-- Outer function $V(z) = \epsilon^{-1} \hat{V}(z / (2\sqrt{\mu}\epsilon))$ induced by the
inner-outer rescaling $z / (2\sqrt{\mu}) = \epsilon \hat{z}$ and
$V(z) = \hat{V}(\hat{z}) / \epsilon$. -/
def innerHatV (Vhat : ℂ → ℂ) (μ : ℝ) (ε z : ℂ) : ℂ :=
  ε⁻¹ * Vhat (z / (2 * (Real.sqrt μ : ℂ) * ε))

/-- Explicit defining formula for `Papers.arxiv_2307_10508.innerHatV`. -/
theorem innerHatV_def (Vhat : ℂ → ℂ) (μ : ℝ) (ε : ℂ) :
    innerHatV Vhat μ ε = fun z ↦ ε⁻¹ * Vhat (z / (2 * (Real.sqrt μ : ℂ) * ε)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.innerHatV`. -/
@[simp, grind =]
theorem innerHatV_apply (Vhat : ℂ → ℂ) (μ : ℝ) (ε z : ℂ) :
    innerHatV Vhat μ ε z = ε⁻¹ * Vhat (z / (2 * (Real.sqrt μ : ℂ) * ε)) := by rfl

/-- Residual
$\frac{1}{2}\hat{V}''(\hat{z}) - \frac{1}{\sqrt{\mu}}\hat{V}(\hat{z})\hat{V}'(\hat{z}) +
\hat{z}\hat{V}'(\hat{z}) + \hat{V}(\hat{z})$ of the inner-outer rescaled ODE. -/
def rescaledHatODEResidual (μ : ℝ) (Vhat : ℂ → ℂ) (zHat : ℂ) : ℂ :=
  (1 / 2 : ℂ) * deriv (deriv Vhat) zHat -
    (Real.sqrt μ : ℂ)⁻¹ * Vhat zHat * deriv Vhat zHat +
    zHat * deriv Vhat zHat + Vhat zHat

/-- Explicit defining formula for `Papers.arxiv_2307_10508.rescaledHatODEResidual`. -/
theorem rescaledHatODEResidual_def (μ : ℝ) (Vhat : ℂ → ℂ) :
    rescaledHatODEResidual μ Vhat = fun zHat ↦
      (1 / 2 : ℂ) * deriv (deriv Vhat) zHat -
        (Real.sqrt μ : ℂ)⁻¹ * Vhat zHat * deriv Vhat zHat +
        zHat * deriv Vhat zHat + Vhat zHat := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.rescaledHatODEResidual`. -/
@[simp, grind =]
theorem rescaledHatODEResidual_apply (μ : ℝ) (Vhat : ℂ → ℂ) (zHat : ℂ) :
    rescaledHatODEResidual μ Vhat zHat =
      (1 / 2 : ℂ) * deriv (deriv Vhat) zHat -
        (Real.sqrt μ : ℂ)⁻¹ * Vhat zHat * deriv Vhat zHat +
        zHat * deriv Vhat zHat + Vhat zHat := by rfl

private lemma hasDerivAt_innerHatV {Vhat : ℂ → ℂ} {μ : ℝ} {ε z : ℂ}
    (hV : DifferentiableAt ℂ Vhat (z / (2 * (Real.sqrt μ : ℂ) * ε))) :
    HasDerivAt (innerHatV Vhat μ ε)
      ((2 * (Real.sqrt μ : ℂ) * ε ^ 2)⁻¹ * deriv Vhat (z / (2 * (Real.sqrt μ : ℂ) * ε))) z := by
  rw [innerHatV_def]
  refine ((hV.hasDerivAt.comp z ((hasDerivAt_id z).div_const
    (2 * (Real.sqrt μ : ℂ) * ε))).const_mul ε⁻¹).congr_deriv (by ring)

private lemma hasDerivAt_deriv_innerHatV {Vhat : ℂ → ℂ} {μ : ℝ} {ε z : ℂ}
    (hV : ∀ᶠ w in 𝓝 (z / (2 * (Real.sqrt μ : ℂ) * ε)), DifferentiableAt ℂ Vhat w)
    (hdV : DifferentiableAt ℂ (deriv Vhat) (z / (2 * (Real.sqrt μ : ℂ) * ε))) :
    HasDerivAt (deriv (innerHatV Vhat μ ε))
      ((4 * (Real.sqrt μ : ℂ) ^ 2 * ε ^ 3)⁻¹ *
        deriv (deriv Vhat) (z / (2 * (Real.sqrt μ : ℂ) * ε))) z := by
  have heq : deriv (innerHatV Vhat μ ε) =ᶠ[𝓝 z] fun w : ℂ ↦
      (2 * (Real.sqrt μ : ℂ) * ε ^ 2)⁻¹ * deriv Vhat (w / (2 * (Real.sqrt μ : ℂ) * ε)) := by
    filter_upwards [(continuous_id.div_const _).continuousAt.preimage_mem_nhds hV] with w hw
    exact (hasDerivAt_innerHatV hw).deriv
  exact (((hdV.hasDerivAt.comp z ((hasDerivAt_id z).div_const
    (2 * (Real.sqrt μ : ℂ) * ε))).const_mul
      (2 * (Real.sqrt μ : ℂ) * ε ^ 2)⁻¹).congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- **Exact inner-outer ODE rescaling identity**: for $\mu > 0$ and $\epsilon \neq 0$,
evaluating `rescaledInnerODEResidual` on $V(z) = \epsilon^{-1} \hat{V}(\hat{z})$ at
$z = 2\sqrt{\mu}\epsilon \hat{z}$ yields $\epsilon^{-1}$ times `rescaledHatODEResidual`. -/
theorem rescaledInnerODEResidual_innerHatV_eq {μ : ℝ} (hμ : 0 < μ) {ε : ℂ} (hε : ε ≠ 0)
    {Vhat : ℂ → ℂ} {zHat : ℂ}
    (hV : ∀ᶠ w in 𝓝 zHat, DifferentiableAt ℂ Vhat w)
    (hdV : DifferentiableAt ℂ (deriv Vhat) zHat) :
    rescaledInnerODEResidual (μ : ℂ) ε (innerHatV Vhat μ ε)
        (2 * (Real.sqrt μ : ℂ) * ε * zHat) =
      ε⁻¹ * rescaledHatODEResidual μ Vhat zHat := by
  set s := (Real.sqrt μ : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne'
  have hs_sq : s ^ 2 = (μ : ℂ) := by dsimp [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
  have harg : (2 * s * ε * zHat) / (2 * s * ε) = zHat :=
    mul_div_cancel_left₀ zHat (mul_ne_zero (mul_ne_zero two_ne_zero hs_ne) hε)
  have hV' : ∀ᶠ w in 𝓝 ((2 * s * ε * zHat) / (2 * s * ε)), DifferentiableAt ℂ Vhat w := by
    rwa [harg]
  have hdV' : DifferentiableAt ℂ (deriv Vhat) ((2 * s * ε * zHat) / (2 * s * ε)) := by rwa [harg]
  rw [rescaledInnerODEResidual_apply, (hasDerivAt_innerHatV hV'.self_of_nhds).deriv,
    (hasDerivAt_deriv_innerHatV hV' hdV').deriv, innerHatV_apply, harg,
    rescaledHatODEResidual_apply]
  change 2 * ε ^ 2 * ((μ : ℂ) * ((4 * s ^ 2 * ε ^ 3)⁻¹ * deriv (deriv Vhat) zHat) -
      ε⁻¹ * Vhat zHat * ((2 * s * ε ^ 2)⁻¹ * deriv Vhat zHat)) +
    2 * s * ε * zHat * ((2 * s * ε ^ 2)⁻¹ * deriv Vhat zHat) + ε⁻¹ * Vhat zHat =
    ε⁻¹ * (1 / 2 * deriv (deriv Vhat) zHat - s⁻¹ * Vhat zHat * deriv Vhat zHat +
      zHat * deriv Vhat zHat + Vhat zHat)
  rw [← hs_sq]
  field_simp [hs_ne, hε]; ring

/-- General inner-outer series coefficients $\hat{V}_n$ parameterized by an arbitrary leading
coefficient $\hat{V}_0 = c_0$. -/
def vHatGenCoeff (μ : ℝ) (c₀ : ℂ) : ℕ → ℂ
  | 0 => c₀
  | n + 1 => (((n + 1 : ℕ) : ℂ) - 1 / 2) * vHatGenCoeff μ c₀ n + (Real.sqrt μ : ℂ)⁻¹ *
      ∑ j ∈ (Finset.range (n + 1)).attach,
        ((((j.1 : ℕ) : ℂ) + 1 / 2) / ((n + 1 : ℕ) : ℂ)) *
          vHatGenCoeff μ c₀ j.1 * vHatGenCoeff μ c₀ (n - j.1)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Finset.mem_range.mp j.2
  · have hj := Finset.mem_range.mp j.2; omega

/-- Zero-index evaluation `vHatGenCoeff μ c₀ 0 = c₀`. -/
@[simp, grind =]
theorem vHatGenCoeff_zero (μ : ℝ) (c₀ : ℂ) : vHatGenCoeff μ c₀ 0 = c₀ := by
  rw [vHatGenCoeff.eq_1]

/-- Step recurrence for `Papers.arxiv_2307_10508.vHatGenCoeff`. -/
theorem vHatGenCoeff_succ (μ : ℝ) (c₀ : ℂ) (n : ℕ) :
    vHatGenCoeff μ c₀ (n + 1) =
      (((n + 1 : ℕ) : ℂ) - 1 / 2) * vHatGenCoeff μ c₀ n + (Real.sqrt μ : ℂ)⁻¹ *
        ∑ j ∈ Finset.range (n + 1),
          ((((j : ℕ) : ℂ) + 1 / 2) / ((n + 1 : ℕ) : ℂ)) *
            vHatGenCoeff μ c₀ j * vHatGenCoeff μ c₀ (n - j) := by
  rw [vHatGenCoeff.eq_2, Finset.sum_attach (Finset.range (n + 1)) (fun j ↦
    ((((j : ℕ) : ℂ) + 1 / 2) / ((n + 1 : ℕ) : ℂ)) *
      vHatGenCoeff μ c₀ j * vHatGenCoeff μ c₀ (n - j))]

/-- Individual inner power-series term $\hat{V}_n / \hat{z}^{2n+1}$. -/
def vHatGenTerm (μ : ℝ) (c₀ : ℂ) (n : ℕ) (zHat : ℂ) : ℂ :=
  vHatGenCoeff μ c₀ n / zHat ^ (2 * n + 1)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.vHatGenTerm`. -/
theorem vHatGenTerm_def (μ : ℝ) (c₀ : ℂ) (n : ℕ) :
    vHatGenTerm μ c₀ n = fun zHat ↦ vHatGenCoeff μ c₀ n / zHat ^ (2 * n + 1) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.vHatGenTerm`. -/
@[simp, grind =]
theorem vHatGenTerm_apply (μ : ℝ) (c₀ : ℂ) (n : ℕ) (zHat : ℂ) :
    vHatGenTerm μ c₀ n zHat = vHatGenCoeff μ c₀ n / zHat ^ (2 * n + 1) := by rfl

private lemma hasDerivAt_vHatGenTerm (μ : ℝ) (c₀ : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (vHatGenTerm μ c₀ n)
      (-((2 * (n : ℂ) + 1) * vHatGenCoeff μ c₀ n) / z ^ (2 * n + 2)) z := by
  rw [(show vHatGenTerm μ c₀ n = fun w : ℂ ↦ vHatGenCoeff μ c₀ n * w ^ (-((2 * n + 1 : ℕ) : ℤ)) by
    ext w; rw [vHatGenTerm_apply, zpow_neg, zpow_natCast, div_eq_mul_inv])]
  refine ((hasDerivAt_zpow (-((2 * n + 1 : ℕ) : ℤ)) z (Or.inl hz)).const_mul _).congr_deriv ?_
  rw [show -((2 * n + 1 : ℕ) : ℤ) - 1 = -((2 * n + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  push_cast; ring

private lemma hasDerivAt_deriv_vHatGenTerm (μ : ℝ) (c₀ : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (deriv (vHatGenTerm μ c₀ n))
      ((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2) * vHatGenCoeff μ c₀ n / z ^ (2 * n + 3)) z := by
  have heq : deriv (vHatGenTerm μ c₀ n) =ᶠ[𝓝 z]
      fun w : ℂ ↦ -((2 * (n : ℂ) + 1) * vHatGenCoeff μ c₀ n) * w ^ (-((2 * n + 2 : ℕ) : ℤ)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [(hasDerivAt_vHatGenTerm μ c₀ n hw).deriv, zpow_neg, zpow_natCast, div_eq_mul_inv]
  refine (((hasDerivAt_zpow (-((2 * n + 2 : ℕ) : ℤ)) z (Or.inl hz)).const_mul
    _).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [show -((2 * n + 2 : ℕ) : ℤ) - 1 = -((2 * n + 3 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  push_cast; ring

/-- At leading order ($\hat{z}^{-1}$, $n = 0$),
$\hat{z} (\hat{V}_0 / \hat{z})' + \hat{V}_0 / \hat{z} = 0$ for **every** $c_0 \in \mathbb{C}$,
confirming that $\hat{V}_0$ is left arbitrary by the rescaled inner ODE alone. -/
theorem vHatGenTerm_zero_ode (μ : ℝ) (c₀ : ℂ) {zHat : ℂ} (hz : zHat ≠ 0) :
    zHat * deriv (vHatGenTerm μ c₀ 0) zHat + vHatGenTerm μ c₀ 0 zHat = 0 := by
  rw [(hasDerivAt_vHatGenTerm μ c₀ 0 hz).deriv, vHatGenTerm_apply]
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, pow_one]
  field_simp [hz]; ring

/-- Every `vHatGenTerm μ c₀ n` ($n \ge 1$) satisfies the inner-outer ODE recurrence obtained from
the inverse-odd-power expansion for arbitrary $c_0 \in \mathbb{C}$. -/
theorem vHatGenTerm_recur (μ : ℝ) (c₀ : ℂ) {n : ℕ} (hn : 1 ≤ n) {zHat : ℂ} (hz : zHat ≠ 0) :
    (1 / 2 : ℂ) * deriv (deriv (vHatGenTerm μ c₀ (n - 1))) zHat -
        (Real.sqrt μ : ℂ)⁻¹ *
          ∑ j ∈ Finset.range n,
            vHatGenTerm μ c₀ (n - 1 - j) zHat * deriv (vHatGenTerm μ c₀ j) zHat +
        zHat * deriv (vHatGenTerm μ c₀ n) zHat + vHatGenTerm μ c₀ n zHat = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.add_sub_cancel, (hasDerivAt_deriv_vHatGenTerm μ c₀ m hz).deriv,
    (hasDerivAt_vHatGenTerm μ c₀ (m + 1) hz).deriv, vHatGenTerm_apply]
  have hsum : ∑ j ∈ Finset.range (m + 1),
        vHatGenTerm μ c₀ (m - j) zHat * deriv (vHatGenTerm μ c₀ j) zHat =
      -(2 * ((m + 1 : ℕ) : ℂ)) *
        (∑ j ∈ Finset.range (m + 1),
          ((((j : ℕ) : ℂ) + 1 / 2) / ((m + 1 : ℕ) : ℂ)) *
            vHatGenCoeff μ c₀ j * vHatGenCoeff μ c₀ (m - j)) / zHat ^ (2 * m + 3) := by
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [vHatGenTerm_apply, (hasDerivAt_vHatGenTerm μ c₀ j hz).deriv, div_mul_div_comm,
      show zHat ^ (2 * (m - j) + 1) * zHat ^ (2 * j + 2) = zHat ^ (2 * m + 3) by
        rw [← pow_add]; congr 1; omega]
    field_simp [hm1, pow_ne_zero (2 * m + 3) hz]
  rw [hsum, show 2 * (m + 1) + 2 = (2 * m + 3) + 1 by omega,
    show 2 * (m + 1) + 1 = 2 * m + 3 by omega, pow_succ zHat (2 * m + 3), vHatGenCoeff_succ]
  field_simp [hz, pow_ne_zero (2 * m + 3) hz]; push_cast; ring

/-- **Determination of $\hat{V}_0$ from factorial growth matching**: for $\mu > 0$, the
large-$n$ recurrence factor $n - \frac{1}{2} + \frac{c_0}{\sqrt{\mu}}$ equals the Gamma ratio
factor $(n - 1) + \gamma(\mu) = n - \frac{1}{2} - \frac{\mathrm{i}}{4\mu}$ if and only if
$c_0 = -\frac{\mathrm{i}}{4\sqrt{\mu}}$. -/
theorem vHat0_factorial_growth_iff {μ : ℝ} (hμ : 0 < μ) (c₀ : ℂ) (n : ℕ) :
    (n : ℂ) - 1 / 2 + c₀ / (Real.sqrt μ : ℂ) =
      ((n : ℂ) - 1) + lateOrderGammaExp (μ : ℂ) ↔
        c₀ = -Complex.I / (4 * (Real.sqrt μ : ℂ)) := by
  have hs_ne : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne'
  have hs_sq : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
  rw [lateOrderGammaExp_apply]; constructor <;> intro h
  · have h1 : c₀ / (Real.sqrt μ : ℂ) = -Complex.I / (4 * (μ : ℂ)) := by linear_combination h
    rw [div_eq_iff hs_ne] at h1; rw [h1, ← hs_sq]; field_simp [hs_ne]
  · rw [h, ← hs_sq]; field_simp [hs_ne]; ring

/-- Rescaled inner power-series coefficients $\hat{V}_n(\mu)$ satisfying the inner-outer ODE
recurrence with matched $\hat{V}_0 = -\mathrm{i}/(4\sqrt{\mu})$. -/
def vHatCoeff (μ : ℝ) : ℕ → ℂ
  | 0 => -Complex.I / (4 * (Real.sqrt μ : ℂ))
  | n + 1 => (((n + 1 : ℕ) : ℂ) - 1 / 2) * vHatCoeff μ n + (Real.sqrt μ : ℂ)⁻¹ *
      ∑ j ∈ (Finset.range (n + 1)).attach,
        ((((j.1 : ℕ) : ℂ) + 1 / 2) / ((n + 1 : ℕ) : ℂ)) * vHatCoeff μ j.1 * vHatCoeff μ (n - j.1)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Finset.mem_range.mp j.2
  · have hj := Finset.mem_range.mp j.2; omega

/-- Zero-index value `vHatCoeff μ 0 = -I / (4 √μ)`. -/
@[simp, grind =]
theorem vHatCoeff_zero (μ : ℝ) : vHatCoeff μ 0 = -Complex.I / (4 * (Real.sqrt μ : ℂ)) := by
  rw [vHatCoeff.eq_1]

/-- Step recurrence for `Papers.arxiv_2307_10508.vHatCoeff`. -/
theorem vHatCoeff_succ (μ : ℝ) (n : ℕ) :
    vHatCoeff μ (n + 1) = (((n + 1 : ℕ) : ℂ) - 1 / 2) * vHatCoeff μ n + (Real.sqrt μ : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (n + 1),
        ((((j : ℕ) : ℂ) + 1 / 2) / ((n + 1 : ℕ) : ℂ)) * vHatCoeff μ j * vHatCoeff μ (n - j) := by
  rw [vHatCoeff.eq_2, Finset.sum_attach (Finset.range (n + 1)) (fun j ↦
    ((((j : ℕ) : ℂ) + 1 / 2) / ((n + 1 : ℕ) : ℂ)) * vHatCoeff μ j * vHatCoeff μ (n - j))]

/-- Identification of `vHatCoeff μ` with `vHatGenCoeff μ (-I / (4 √μ))`. -/
theorem vHatCoeff_eq_vHatGenCoeff (μ : ℝ) (n : ℕ) :
    vHatCoeff μ n = vHatGenCoeff μ (-Complex.I / (4 * (Real.sqrt μ : ℂ))) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [vHatCoeff_succ, vHatGenCoeff_succ, ih m (Nat.lt_succ_self m)]
      congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt := Finset.mem_range.mp hj
      rw [ih j hjlt, ih (m - j) (by omega)]

/-- Symmetrized recurrence for `vHatCoeff μ n` ($n \ge 1$). -/
theorem vHatCoeff_symmetrized (μ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    vHatCoeff μ n = ((n : ℂ) - 1 / 2) * vHatCoeff μ (n - 1) + (2 * (Real.sqrt μ : ℂ))⁻¹ *
      ∑ j ∈ Finset.range n, vHatCoeff μ j * vHatCoeff μ (n - 1 - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hpull : ∑ j ∈ Finset.range (m + 1),
      ((((j : ℕ) : ℂ) + 1 / 2) / ((m + 1 : ℕ) : ℂ)) * vHatCoeff μ j * vHatCoeff μ (m - j) =
      (2 * ((m + 1 : ℕ) : ℂ))⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (2 * (j : ℂ) + 1) * vHatCoeff μ j * vHatCoeff μ (m - j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hm_ne]
  rw [Nat.add_sub_cancel, vHatCoeff_succ, hpull, sum_range_two_mul_add_one_mul_aux]
  field_simp [hm_ne]

/-- Inner-outer coefficient identity $c_n(\mu) = (2\sqrt{\mu})^{2n+1} \hat{V}_n(\mu)$ for
$\mu > 0$. -/
theorem vSeriesCoeff_eq_mul_vHatCoeff {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    vSeriesCoeff (μ : ℂ) n = (2 * (Real.sqrt μ : ℂ)) ^ (2 * n + 1) * vHatCoeff μ n := by
  have hs_sq : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
  have hs_ne : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne'
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [vSeriesCoeff_zero, vHatCoeff_zero, mul_zero, zero_add, pow_one]
      field_simp [hs_ne]; norm_num
    | succ m =>
      rw [vSeriesCoeff_succ, ih m (Nat.lt_succ_self m), vHatCoeff_symmetrized μ (Nat.succ_pos m),
        Nat.succ_sub_one]
      have hconv : ∑ j ∈ Finset.range (m + 1),
            vSeriesCoeff (μ : ℂ) j * vSeriesCoeff (μ : ℂ) (m - j) =
          (2 * (Real.sqrt μ : ℂ)) ^ (2 * m + 2) *
            ∑ j ∈ Finset.range (m + 1), vHatCoeff μ j * vHatCoeff μ (m - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt := Finset.mem_range.mp hj; rw [ih j hjlt, ih (m - j) (by omega)]
        have hp : (2 * (Real.sqrt μ : ℂ)) ^ (2 * j + 1) *
            (2 * (Real.sqrt μ : ℂ)) ^ (2 * (m - j) + 1) =
            (2 * (Real.sqrt μ : ℂ)) ^ (2 * m + 2) := by rw [← pow_add]; congr 1; omega
        linear_combination (vHatCoeff μ j * vHatCoeff μ (m - j)) * hp
      rw [hconv, show (2 * (Real.sqrt μ : ℂ)) ^ (2 * (m + 1) + 1) =
          (2 * (Real.sqrt μ : ℂ)) ^ (2 * m + 1) * (4 * (Real.sqrt μ : ℂ) ^ 2) by
            rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, mul_pow]; ring,
        show (2 * (Real.sqrt μ : ℂ)) ^ (2 * m + 2) =
          (2 * (Real.sqrt μ : ℂ)) ^ (2 * m + 1) * (2 * (Real.sqrt μ : ℂ)) by
            rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ], hs_sq]
      push_cast; field_simp [hs_ne]
      calc 2 ^ 2 * (Real.sqrt μ : ℂ) * ((μ : ℂ) * (2 * ((m : ℂ) + 1) - 1) * vHatCoeff μ m +
              (Real.sqrt μ : ℂ) * ∑ x ∈ Finset.range (m + 1), vHatCoeff μ x * vHatCoeff μ (m - x))
          = 4 * (Real.sqrt μ : ℂ) * (μ : ℂ) * (2 * ((m : ℂ) + 1) - 1) * vHatCoeff μ m +
              4 * (Real.sqrt μ : ℂ) ^ 2 *
                ∑ x ∈ Finset.range (m + 1), vHatCoeff μ x * vHatCoeff μ (m - x) := by ring
        _ = _ := by rw [hs_sq]; ring

/-- Parabolic cylinder denominator asymptotic coefficient $B_s(\mu) = P_s(b)\,(-2\mu)^s$ with
$b = -1/2 - \mathrm{i}/(4\mu)$. -/
def parabolicDenomCoeff (μ : ℂ) (s : ℕ) : ℂ :=
  Complex.parabolicCylinderUAsympCoeff (-1 / 2 - Complex.I / (4 * μ)) s * (-2 * μ) ^ s

/-- Explicit defining formula for `Papers.arxiv_2307_10508.parabolicDenomCoeff`. -/
theorem parabolicDenomCoeff_def (μ : ℂ) (s : ℕ) :
    parabolicDenomCoeff μ s =
      Complex.parabolicCylinderUAsympCoeff (-1 / 2 - Complex.I / (4 * μ)) s * (-2 * μ) ^ s := by
  rfl

/-- Zero-index value `parabolicDenomCoeff μ 0 = 1`. -/
@[simp, grind =]
theorem parabolicDenomCoeff_zero (μ : ℂ) : parabolicDenomCoeff μ 0 = 1 := by
  simp [parabolicDenomCoeff_def]

/-- Step recurrence for `Papers.arxiv_2307_10508.parabolicDenomCoeff`. -/
theorem parabolicDenomCoeff_succ (μ : ℂ) (s : ℕ) :
    parabolicDenomCoeff μ (s + 1) = μ * (2 * (s : ℂ) - Complex.I / (4 * μ)) *
      (2 * (s : ℂ) + 1 - Complex.I / (4 * μ)) / ((s : ℂ) + 1) * parabolicDenomCoeff μ s := by
  rw [parabolicDenomCoeff_def, parabolicDenomCoeff_def,
    Complex.parabolicCylinderUAsympCoeff_succ, pow_succ]
  field_simp [(by exact_mod_cast Nat.succ_ne_zero s : (s : ℂ) + 1 ≠ 0)]; ring

/-- Parabolic cylinder numerator asymptotic coefficient $A_s(\mu) = P_s(b + 1)\,(-2\mu)^s$ with
$b + 1 = 1/2 - \mathrm{i}/(4\mu)$. -/
def parabolicNumCoeff (μ : ℂ) (s : ℕ) : ℂ :=
  Complex.parabolicCylinderUAsympCoeff (1 / 2 - Complex.I / (4 * μ)) s * (-2 * μ) ^ s

/-- Explicit defining formula for `Papers.arxiv_2307_10508.parabolicNumCoeff`. -/
theorem parabolicNumCoeff_def (μ : ℂ) (s : ℕ) :
    parabolicNumCoeff μ s =
      Complex.parabolicCylinderUAsympCoeff (1 / 2 - Complex.I / (4 * μ)) s * (-2 * μ) ^ s := by
  rfl

/-- Zero-index value `parabolicNumCoeff μ 0 = 1`. -/
@[simp, grind =]
theorem parabolicNumCoeff_zero (μ : ℂ) : parabolicNumCoeff μ 0 = 1 := by
  simp [parabolicNumCoeff_def]

/-- Step recurrence for `Papers.arxiv_2307_10508.parabolicNumCoeff`. -/
theorem parabolicNumCoeff_succ (μ : ℂ) (s : ℕ) :
    parabolicNumCoeff μ (s + 1) = μ * (2 * (s : ℂ) + 1 - Complex.I / (4 * μ)) *
      (2 * (s : ℂ) + 2 - Complex.I / (4 * μ)) / ((s : ℂ) + 1) * parabolicNumCoeff μ s := by
  rw [parabolicNumCoeff_def, parabolicNumCoeff_def,
    Complex.parabolicCylinderUAsympCoeff_succ, pow_succ]
  field_simp [(by exact_mod_cast Nat.succ_ne_zero s : (s : ℂ) + 1 ≠ 0)]; ring

/-- Formal quotient coefficients $q_n(\mu)$ defined recursively by $q_0 = 1$ and
$q_n = A_n - \sum_{j=1}^n B_j q_{n-j}$. -/
def vQuotientCoeff (μ : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => parabolicNumCoeff μ (n + 1) - ∑ j ∈ (Finset.range (n + 1)).attach,
      parabolicDenomCoeff μ (j.1 + 1) * vQuotientCoeff μ (n - j.1)
termination_by n => n
decreasing_by
  have hj := Finset.mem_range.mp j.2; omega

/-- Zero-index value `vQuotientCoeff μ 0 = 1`. -/
@[simp, grind =]
theorem vQuotientCoeff_zero (μ : ℂ) : vQuotientCoeff μ 0 = 1 := by rw [vQuotientCoeff.eq_1]

/-- Step recurrence for `Papers.arxiv_2307_10508.vQuotientCoeff`. -/
theorem vQuotientCoeff_succ (μ : ℂ) (n : ℕ) :
    vQuotientCoeff μ (n + 1) = parabolicNumCoeff μ (n + 1) -
      ∑ j ∈ Finset.range (n + 1), parabolicDenomCoeff μ (j + 1) * vQuotientCoeff μ (n - j) := by
  rw [vQuotientCoeff.eq_2, Finset.sum_attach (Finset.range (n + 1))
    (fun j ↦ parabolicDenomCoeff μ (j + 1) * vQuotientCoeff μ (n - j))]

/-- Cauchy product relation $\sum_{j=0}^n B_j(\mu) q_{n-j}(\mu) = A_n(\mu)$. -/
theorem sum_parabolicDenomCoeff_mul_vQuotientCoeff (μ : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), parabolicDenomCoeff μ j * vQuotientCoeff μ (n - j) =
      parabolicNumCoeff μ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Nat.sub_zero, parabolicDenomCoeff_zero, one_mul,
      vQuotientCoeff_succ]
    simp only [Nat.succ_sub_succ_eq_sub]; ring

private lemma parabolicDenomCoeff_mul_eq (μ : ℂ) (s : ℕ) :
    (2 * (s : ℂ) - Complex.I / (4 * μ)) * parabolicDenomCoeff μ s =
      (-Complex.I / (4 * μ)) * parabolicNumCoeff μ s := by
  induction s with
  | zero => simp; ring
  | succ s ih =>
    rw [parabolicDenomCoeff_succ, parabolicNumCoeff_succ]; push_cast
    have hs1 : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
    calc (2 * ((s : ℂ) + 1) - Complex.I / (4 * μ)) * (μ * (2 * (s : ℂ) - Complex.I / (4 * μ)) *
          (2 * (s : ℂ) + 1 - Complex.I / (4 * μ)) / ((s : ℂ) + 1) * parabolicDenomCoeff μ s)
        = μ * (2 * (s : ℂ) + 1 - Complex.I / (4 * μ)) * (2 * (s : ℂ) + 2 - Complex.I / (4 * μ)) /
            ((s : ℂ) + 1) * ((2 * (s : ℂ) - Complex.I / (4 * μ)) * parabolicDenomCoeff μ s) := by
          field_simp [hs1]
      _ = _ := by rw [ih]; ring

private lemma parabolicDenomCoeff_sub_parabolicNumCoeff_succ {μ : ℂ} (hμ : μ ≠ 0) (s : ℕ) :
    parabolicDenomCoeff μ (s + 1) - parabolicNumCoeff μ (s + 1) =
      (-2 * μ) * (2 * (s : ℂ) + 1 - Complex.I / (4 * μ)) * parabolicNumCoeff μ s := by
  have hs1 : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  rw [parabolicDenomCoeff_succ, parabolicNumCoeff_succ,
    show μ * (2 * (s : ℂ) - Complex.I / (4 * μ)) *
      (2 * (s : ℂ) + 1 - Complex.I / (4 * μ)) / ((s : ℂ) + 1) * parabolicDenomCoeff μ s =
      μ * (2 * (s : ℂ) + 1 - Complex.I / (4 * μ)) / ((s : ℂ) + 1) *
        ((2 * (s : ℂ) - Complex.I / (4 * μ)) * parabolicDenomCoeff μ s) by field_simp [hs1],
    parabolicDenomCoeff_mul_eq μ s]
  field_simp [hs1, hμ]; ring

private lemma sum_conv_assoc (B r : ℕ → ℂ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), B s * ∑ a ∈ Finset.range (n - s + 1), r a * r (n - s - a) =
      ∑ m ∈ Finset.range (n + 1), (∑ s ∈ Finset.range (m + 1), B s * r (m - s)) * r (n - m) := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sigma _ _ (fun p : (Σ _ : ℕ, ℕ) ↦ B p.1 * (r p.2 * r (n - p.1 - p.2))),
    ← Finset.sum_sigma _ _ (fun p : (Σ _ : ℕ, ℕ) ↦ B p.2 * r (p.1 - p.2) * r (n - p.1))]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
    (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
    (fun p _ q _ hpq ↦ by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hpq; exact Sigma.ext hpq.2 (heq_of_eq (by omega)))
    (fun ⟨m, s⟩ hms ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hms
      exact ⟨⟨s, m - s⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
        by simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩⟩)
    fun ⟨s, a⟩ _ ↦ by dsimp only; rw [Nat.add_sub_cancel_left, Nat.sub_add_eq]; ring

/-- Formal quotient identity $c_n(\mu) = (-\mathrm{i}/2)\,q_n(\mu)$ for every $\mu \neq 0$ and
$n \in \mathbb{N}$. -/
theorem vSeriesCoeff_eq_mul_vQuotientCoeff {μ : ℂ} (hμ : μ ≠ 0) (n : ℕ) :
    vSeriesCoeff μ n = (-Complex.I / 2) * vQuotientCoeff μ n := by
  let B := parabolicDenomCoeff μ; let A := parabolicNumCoeff μ; let q := vQuotientCoeff μ
  let r : ℕ → ℂ := fun k ↦ 2 * Complex.I * vSeriesCoeff μ k
  have hr0 : r 0 = 1 := by dsimp [r]; rw [vSeriesCoeff_zero]; linear_combination -Complex.I_mul_I
  have hr_succ : ∀ k : ℕ, r (k + 1) = 2 * μ * ((2 * (k : ℂ) + 1) * r k +
      (-Complex.I / (4 * μ)) * ∑ a ∈ Finset.range (k + 1), r a * r (k - a)) := by
    intro k; dsimp only [r]; rw [vSeriesCoeff_succ]
    have hsum : ∑ a ∈ Finset.range (k + 1), (2 * Complex.I * vSeriesCoeff μ a) *
        (2 * Complex.I * vSeriesCoeff μ (k - a)) =
        -4 * ∑ a ∈ Finset.range (k + 1), vSeriesCoeff μ a * vSeriesCoeff μ (k - a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      calc (2 * Complex.I * vSeriesCoeff μ a) * (2 * Complex.I * vSeriesCoeff μ (k - a))
          = 4 * (Complex.I * Complex.I) * (vSeriesCoeff μ a * vSeriesCoeff μ (k - a)) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [hsum]; push_cast; field_simp [hμ]; ring
  have hprod : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), B j * r (m - j) = A m := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp [B, A, hr0]
      | succ k =>
        rw [Finset.sum_range_succ, Nat.sub_self, hr0, mul_one]
        have hstep : ∑ j ∈ Finset.range (k + 1), B j * r (k + 1 - j) =
            2 * μ * ∑ j ∈ Finset.range (k + 1), B j * ((2 * ((k - j : ℕ) : ℂ) + 1) * r (k - j) +
              (-Complex.I / (4 * μ)) * ∑ a ∈ Finset.range (k - j + 1), r a * r (k - j - a)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show k + 1 - j = (k - j) + 1 by omega, hr_succ (k - j)]; ring
        have hquad : ∑ j ∈ Finset.range (k + 1), B j *
              ((-Complex.I / (4 * μ)) * ∑ a ∈ Finset.range (k - j + 1), r a * r (k - j - a)) =
            ∑ m ∈ Finset.range (k + 1), (2 * (m : ℂ) - Complex.I / (4 * μ)) * B m * r (k - m) := by
          rw [show ∑ j ∈ Finset.range (k + 1), B j * ((-Complex.I / (4 * μ)) *
                ∑ a ∈ Finset.range (k - j + 1), r a * r (k - j - a)) =
              (-Complex.I / (4 * μ)) * ∑ j ∈ Finset.range (k + 1), B j *
                ∑ a ∈ Finset.range (k - j + 1), r a * r (k - j - a) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
            sum_conv_assoc B r k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [ih m (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))), ← mul_assoc]
          exact congrArg (· * r (k - m)) (parabolicDenomCoeff_mul_eq μ m).symm
        rw [hstep]; simp_rw [mul_add, Finset.sum_add_distrib]; rw [hquad, ← Finset.sum_add_distrib]
        rw [show ∑ j ∈ Finset.range (k + 1), (B j * ((2 * ((k - j : ℕ) : ℂ) + 1) * r (k - j)) +
              (2 * (j : ℂ) - Complex.I / (4 * μ)) * B j * r (k - j)) =
            (2 * (k : ℂ) + 1 - Complex.I / (4 * μ)) * ∑ j ∈ Finset.range (k + 1), B j * r (k - j)
          by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
             rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring,
          ih k (Nat.lt_succ_self k)]
        linear_combination parabolicDenomCoeff_sub_parabolicNumCoeff_succ hμ k
  have hrq : ∀ m : ℕ, r m = q m := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      have h1 := hprod m; have h2 := sum_parabolicDenomCoeff_mul_vQuotientCoeff μ m
      dsimp only [B, A, q] at h1
      cases m with
      | zero => simp [q, hr0]
      | succ k =>
        rw [Finset.sum_range_succ', Nat.sub_zero, parabolicDenomCoeff_zero, one_mul] at h1 h2
        rw [show ∑ j ∈ Finset.range (k + 1), parabolicDenomCoeff μ (j + 1) * r (k + 1 - (j + 1)) =
            ∑ j ∈ Finset.range (k + 1), parabolicDenomCoeff μ (j + 1) *
              vQuotientCoeff μ (k + 1 - (j + 1)) from
          Finset.sum_congr rfl fun j _ ↦ by rw [ih (k + 1 - (j + 1)) (by omega)]] at h1
        linear_combination h1 - h2
  calc vSeriesCoeff μ n = -(Complex.I * Complex.I) * vSeriesCoeff μ n := by
        rw [Complex.I_mul_I, neg_neg, one_mul]
    _ = (-Complex.I / 2) * r n := by dsimp [r]; ring
    _ = (-Complex.I / 2) * vQuotientCoeff μ n := by rw [hrq n]

private noncomputable def oddDoubleProd : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 * (n : ℝ) + 1) * oddDoubleProd n

private lemma oddDoubleProd_pos (n : ℕ) : 0 < oddDoubleProd n := by
  induction n with
  | zero => simp [oddDoubleProd]
  | succ n ih => rw [oddDoubleProd]; positivity

private noncomputable def oddScale (μ : ℝ) (n : ℕ) : ℝ := (2 * μ) ^ n * oddDoubleProd n

private lemma oddScale_pos {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : 0 < oddScale μ n :=
  mul_pos (pow_pos (by linarith) n) (oddDoubleProd_pos n)

private lemma norm_sub_I_mul_ofReal (x y : ℝ) :
    ‖(x : ℂ) - Complex.I * (y : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  simp [Complex.norm_def, Complex.normSq_apply, sq]

private lemma norm_parabolicNumCoeff_succ {μ : ℝ} (hμ : 0 < μ) (s : ℕ) :
    let α : ℝ := 1 / (4 * μ)
    ‖parabolicNumCoeff (μ : ℂ) (s + 1)‖ / oddScale μ (s + 1) =
      (‖parabolicNumCoeff (μ : ℂ) s‖ / oddScale μ s) *
        Real.sqrt (1 + α ^ 2 / (2 * (s : ℝ) + 1) ^ 2) *
        Real.sqrt (1 + α ^ 2 / (2 * (s : ℝ) + 2) ^ 2) := by
  intro α
  rw [parabolicNumCoeff_succ, show oddScale μ (s + 1) = 2 * μ * (2 * (s : ℝ) + 1) * oddScale μ s
    by simp [oddScale, oddDoubleProd, pow_succ]; ring]
  have hs1 : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  have hs1p : (0 : ℝ) < 2 * (s : ℝ) + 1 := by positivity
  have hs2p : (0 : ℝ) < 2 * (s : ℝ) + 2 := by positivity
  have hs2 : ((2 * (s : ℝ) + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2p.ne'
  rw [show μ * (2 * (s : ℂ) + 1 - Complex.I / (4 * (μ : ℂ))) *
      (2 * (s : ℂ) + 2 - Complex.I / (4 * (μ : ℂ))) / ((s : ℂ) + 1) =
      ((2 * μ : ℝ) : ℂ) * ((2 * (s : ℝ) + 1 : ℝ) - Complex.I * (α : ℂ)) *
        ((((2 * (s : ℝ) + 2 : ℝ) : ℂ) - Complex.I * (α : ℂ)) / ((2 * (s : ℝ) + 2 : ℝ) : ℂ)) by
      dsimp only [α]; push_cast; field_simp [hs1, hs2, hμ.ne'],
    norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * μ), Real.norm_of_nonneg hs2p.le,
    norm_sub_I_mul_ofReal, norm_sub_I_mul_ofReal,
    show Real.sqrt ((2 * (s : ℝ) + 1) ^ 2 + α ^ 2) =
        (2 * (s : ℝ) + 1) * Real.sqrt (1 + α ^ 2 / (2 * (s : ℝ) + 1) ^ 2) by
      rw [show (2 * (s : ℝ) + 1) ^ 2 + α ^ 2 = (2 * (s : ℝ) + 1) ^ 2 *
        (1 + α ^ 2 / (2 * (s : ℝ) + 1) ^ 2) by field_simp [hs1p.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs1p.le],
    show Real.sqrt ((2 * (s : ℝ) + 2) ^ 2 + α ^ 2) / (2 * (s : ℝ) + 2) =
        Real.sqrt (1 + α ^ 2 / (2 * (s : ℝ) + 2) ^ 2) by
      rw [show (2 * (s : ℝ) + 2) ^ 2 + α ^ 2 = (2 * (s : ℝ) + 2) ^ 2 *
        (1 + α ^ 2 / (2 * (s : ℝ) + 2) ^ 2) by field_simp [hs2p.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs2p.le]; field_simp [hs2p.ne']]
  field_simp [hμ.ne', hs1p.ne', (oddScale_pos hμ s).ne']

private lemma norm_parabolicNumCoeff_div_oddScale_mono {μ : ℝ} (hμ : 0 < μ) {k n : ℕ}
    (hkn : k ≤ n) :
    ‖parabolicNumCoeff (μ : ℂ) k‖ / oddScale μ k ≤
      ‖parabolicNumCoeff (μ : ℂ) n‖ / oddScale μ n := by
  induction hkn with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [norm_parabolicNumCoeff_succ hμ m, mul_assoc]
    exact ih.trans (le_mul_of_one_le_right (div_nonneg (norm_nonneg _) (oddScale_pos hμ m).le)
      (one_le_mul_of_one_le_of_one_le
        (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
        (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))))

private lemma oddScale_le_norm_parabolicNumCoeff {μ : ℝ} (hμ : 0 < μ) (s : ℕ) :
    oddScale μ s ≤ ‖parabolicNumCoeff (μ : ℂ) s‖ :=
  (one_le_div (oddScale_pos hμ s)).mp <|
    (by simp [oddScale, oddDoubleProd] :
      (1 : ℝ) ≤ ‖parabolicNumCoeff (μ : ℂ) 0‖ / oddScale μ 0).trans
        (norm_parabolicNumCoeff_div_oddScale_mono hμ (Nat.zero_le s))

private lemma sqrt_one_add_le_exp {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (1 + x) ≤ Real.exp x :=
  (Real.sqrt_le_left (Real.exp_pos x).le).mpr
    ((by nlinarith : 1 + x ≤ (x + 1) ^ 2).trans (pow_le_pow_left₀ (by linarith)
      (Real.add_one_le_exp x) 2))

private lemma norm_parabolicNumCoeff_div_oddScale_le {μ : ℝ} (hμ : 0 < μ) (s : ℕ) :
    ‖parabolicNumCoeff (μ : ℂ) s‖ / oddScale μ s ≤ Real.exp (3 * (1 / (4 * μ)) ^ 2) := by
  let α : ℝ := 1 / (4 * μ)
  let R : ℕ → ℝ := fun m ↦ ‖parabolicNumCoeff (μ : ℂ) m‖ / oddScale μ m
  have hsucc : ∀ m : ℕ, 1 ≤ m → R m ≤ Real.exp (α ^ 2 * (3 - 1 / (2 * (m : ℝ)))) := by
    intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction k with
    | zero =>
      rw [show R (0 + 1) = Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + α ^ 2 / 4) by
        dsimp only [R]; rw [zero_add, norm_parabolicNumCoeff_succ hμ 0]
        simp [oddScale, oddDoubleProd, α]; norm_num]
      calc Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + α ^ 2 / 4)
          ≤ Real.exp (α ^ 2) * Real.exp (α ^ 2 / 4) := mul_le_mul
            (sqrt_one_add_le_exp (sq_nonneg α)) (sqrt_one_add_le_exp (by positivity))
            (by positivity) (by positivity)
        _ = Real.exp (α ^ 2 * (1 + 1 / 4)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (α ^ 2 * (3 - 1 / (2 * ((0 + 1 : ℕ) : ℝ)))) := by gcongr; norm_num
    | succ k ih =>
      have ihk := ih (Nat.le_add_left 1 k); set m : ℕ := k + 1
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_add_left 1 k
      have htel : (3 - 1 / (2 * (m : ℝ))) + 1 / (2 * (m : ℝ) + 1) ^ 2 +
          1 / (2 * (m : ℝ) + 2) ^ 2 ≤ 3 - 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
        have ht1 : 1 / (2 * (m : ℝ) + 1) ^ 2 ≤ 1 / (2 * (m : ℝ)) - 1 / (2 * (m : ℝ) + 1) := by
          rw [show 1 / (2 * (m : ℝ)) - 1 / (2 * (m : ℝ) + 1) =
            1 / (2 * (m : ℝ) * (2 * (m : ℝ) + 1)) by field_simp; ring]; gcongr; linarith
        have ht2 : 1 / (2 * (m : ℝ) + 2) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 2) := by
          rw [show 1 / (2 * (m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 2) =
            1 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) by field_simp; ring]; gcongr; linarith
        rw [show 2 * ((m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 by push_cast; ring]; linarith
      dsimp only [R] at ihk ⊢
      rw [show k + 1 + 1 = m + 1 by rfl, norm_parabolicNumCoeff_succ hμ m]
      calc (‖parabolicNumCoeff (μ : ℂ) m‖ / oddScale μ m) *
            Real.sqrt (1 + α ^ 2 / (2 * (m : ℝ) + 1) ^ 2) *
            Real.sqrt (1 + α ^ 2 / (2 * (m : ℝ) + 2) ^ 2)
          ≤ Real.exp (α ^ 2 * (3 - 1 / (2 * (m : ℝ)))) * Real.exp (α ^ 2 / (2 * (m : ℝ) + 1) ^ 2) *
              Real.exp (α ^ 2 / (2 * (m : ℝ) + 2) ^ 2) :=
            mul_le_mul (mul_le_mul ihk (sqrt_one_add_le_exp (by positivity))
              (by positivity) (by positivity)) (sqrt_one_add_le_exp (by positivity))
              (by positivity) (by positivity)
        _ = Real.exp (α ^ 2 * ((3 - 1 / (2 * (m : ℝ))) + 1 / (2 * (m : ℝ) + 1) ^ 2 +
              1 / (2 * (m : ℝ) + 2) ^ 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (α ^ 2 * (3 - 1 / (2 * ((m + 1 : ℕ) : ℝ)))) := by gcongr
  cases s with
  | zero =>
    rw [parabolicNumCoeff_zero, oddScale, pow_zero, one_mul, oddDoubleProd, norm_one, div_one]
    exact Real.one_le_exp (by positivity)
  | succ s =>
    refine (hsucc (s + 1) (Nat.succ_pos s)).trans (Real.exp_le_exp.mpr ?_)
    calc α ^ 2 * (3 - 1 / (2 * ((s + 1 : ℕ) : ℝ))) ≤ α ^ 2 * 3 := by
          gcongr; linarith [show (0 : ℝ) ≤ 1 / (2 * ((s + 1 : ℕ) : ℝ)) by positivity]
      _ = 3 * α ^ 2 := by ring

private lemma norm_parabolicDenomCoeff_le {μ : ℝ} (hμ : 0 < μ) {s : ℕ} (hs : 1 ≤ s) :
    ‖parabolicDenomCoeff (μ : ℂ) s‖ ≤
      (1 / (4 * μ)) / (2 * (s : ℝ)) * ‖parabolicNumCoeff (μ : ℂ) s‖ := by
  have h2 := congrArg norm (parabolicDenomCoeff_mul_eq (μ : ℂ) s); rw [norm_mul, norm_mul] at h2
  have hre : 2 * (s : ℝ) ≤ ‖2 * (s : ℂ) - Complex.I / (4 * (μ : ℂ))‖ := by
    rw [show 2 * (s : ℂ) - Complex.I / (4 * (μ : ℂ)) =
        ((2 * (s : ℝ) : ℝ) : ℂ) - Complex.I * ((1 / (4 * μ) : ℝ) : ℂ) by push_cast; ring,
      norm_sub_I_mul_ofReal]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (1 / (4 * μ))])
  rw [show ‖-Complex.I / (4 * (μ : ℂ))‖ = 1 / (4 * μ) by
    rw [norm_div, norm_neg, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hμ.le]] at h2
  have hs_pos : 0 < 2 * (s : ℝ) := by exact_mod_cast (by omega : 0 < 2 * s)
  calc ‖parabolicDenomCoeff (μ : ℂ) s‖
      = (2 * (s : ℝ)) * ‖parabolicDenomCoeff (μ : ℂ) s‖ / (2 * (s : ℝ)) := by
          field_simp [hs_pos.ne']
    _ ≤ ‖2 * (s : ℂ) - Complex.I / (4 * (μ : ℂ))‖ * ‖parabolicDenomCoeff (μ : ℂ) s‖ /
          (2 * (s : ℝ)) := by gcongr
    _ = (1 / (4 * μ)) / (2 * (s : ℝ)) * ‖parabolicNumCoeff (μ : ℂ) s‖ := by rw [h2]; ring

private noncomputable def oddKernel (n j : ℕ) : ℝ :=
  oddDoubleProd j * oddDoubleProd (n - j) / oddDoubleProd n

private lemma oddKernel_le_one {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n - 1) :
    oddKernel n s ≤ 1 / (2 * (n : ℝ) - 1) := by
  have hstep : ∀ i : ℕ, 1 ≤ i → 2 * (i + 1) ≤ n → oddKernel n (i + 1) ≤ oddKernel n i := by
    intro i hi1 hi2n; obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : i + 1 ≤ n)
    rw [oddKernel, oddKernel, show n - (i + 1) = m by omega, show n - i = m + 1 by omega,
      oddDoubleProd, oddDoubleProd]
    have hmul := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 2 * i + 1 ≤ 2 * m + 1) : (2 * (i : ℝ) + 1) ≤ 2 * (m : ℝ) + 1)
      (mul_pos (oddDoubleProd_pos i) (oddDoubleProd_pos m)).le
    exact div_le_div_of_nonneg_right (by linarith) (oddDoubleProd_pos n).le
  have hmono : ∀ d : ℕ, 2 * (1 + d) ≤ n → oddKernel n (1 + d) ≤ oddKernel n 1 := by
    intro d hd; induction d with
    | zero => simp
    | succ d ih =>
      rw [show 1 + (d + 1) = (1 + d) + 1 by omega]
      exact (hstep (1 + d) (by omega) (by omega)).trans (ih (by omega))
  have hle1 : oddKernel n s ≤ oddKernel n 1 := by
    by_cases h2s : 2 * s ≤ n
    · rw [show s = 1 + (s - 1) by omega]; exact hmono (s - 1) (by omega)
    · rw [← show oddKernel n (n - s) = oddKernel n s by
        simp only [oddKernel, Nat.sub_sub_self (by omega : s ≤ n), mul_comm],
        show n - s = 1 + (n - s - 1) by omega]
      exact hmono (n - s - 1) (by omega)
  refine hle1.trans_eq ?_; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [oddKernel, Nat.add_sub_cancel, oddDoubleProd, oddDoubleProd, oddDoubleProd,
    show 2 * ((m + 1 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) + 1 by push_cast; ring]
  field_simp [(oddDoubleProd_pos m).ne']; ring

private lemma sum_inv_nat_le_two_sqrt (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiff : (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) *
        (Real.sqrt ((m : ℝ) + 1) + Real.sqrt m) = 1 := by
      nlinarith [Real.sq_sqrt hm1.le, Real.sq_sqrt (Nat.cast_nonneg m)]
    have hle1 : Real.sqrt ((m : ℝ) + 1) + Real.sqrt m ≤ 2 * ((m : ℝ) + 1) := by
      have h1 : Real.sqrt ((m : ℝ) + 1) ≤ (m : ℝ) + 1 :=
        (Real.sqrt_le_left hm1.le).mpr (by nlinarith : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2)
      have h2 : Real.sqrt m ≤ (m : ℝ) + 1 :=
        (Real.sqrt_le_left hm1.le).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < m + 1))]; push_cast
      have hmul := mul_le_mul_of_nonneg_left hle1
        (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)))
      rw [hdiff] at hmul; linarith
    push_cast at ih hstep ⊢; linarith

private lemma sum_oddKernel_div_two_mul_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range n, (1 / (2 * ((j + 1 : ℕ) : ℝ))) * oddKernel n (j + 1) ≤
      2 / Real.sqrt n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = (m + 1) + 1 by omega, Finset.sum_range_succ, show (m + 1) + 1 = m + 2 by omega]
  have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((m + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hden : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hfirst : ∑ j ∈ Finset.range (m + 1),
        (1 / (2 * ((j + 1 : ℕ) : ℝ))) * oddKernel (m + 2) (j + 1) ≤
      1 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (1 / (2 * ((j + 1 : ℕ) : ℝ))) * oddKernel (m + 2) (j + 1) ≤
          (1 / (2 * ((m + 2 : ℕ) : ℝ))) * (1 / ((j + 1 : ℕ) : ℝ)) := by
      intro j hj; have hjlt := Finset.mem_range.mp hj
      have hk := (oddKernel_le_one (n := m + 2) (s := j + 1) (by omega) (by omega)).trans
        (one_div_le_one_div_of_le hn_pos hden)
      calc (1 / (2 * ((j + 1 : ℕ) : ℝ))) * oddKernel (m + 2) (j + 1)
          ≤ (1 / (2 * ((j + 1 : ℕ) : ℝ))) * (1 / ((m + 2 : ℕ) : ℝ)) := by gcongr
        _ = (1 / (2 * ((m + 2 : ℕ) : ℝ))) * (1 / ((j + 1 : ℕ) : ℝ)) := by ring
    have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ m + 2)
    calc ∑ j ∈ Finset.range (m + 1), (1 / (2 * ((j + 1 : ℕ) : ℝ))) * oddKernel (m + 2) (j + 1)
        ≤ (1 / (2 * ((m + 2 : ℕ) : ℝ))) * ∑ j ∈ Finset.range (m + 1), (1 / ((j + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (1 / (2 * ((m + 2 : ℕ) : ℝ))) * (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          gcongr; exact sum_inv_nat_le_two_sqrt (m + 1)
      _ ≤ (1 / (2 * ((m + 2 : ℕ) : ℝ))) * (2 * Real.sqrt ((m + 2 : ℕ) : ℝ)) := by gcongr
      _ = 1 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
          nth_rw 1 [← Real.mul_self_sqrt hn_pos.le]; field_simp [hsqrt_pos.ne']
  have hlast : (1 / (2 * ((m + 2 : ℕ) : ℝ))) * oddKernel (m + 2) (m + 2) ≤
      1 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
    rw [oddKernel, Nat.sub_self, oddDoubleProd, mul_one,
      div_self (oddDoubleProd_pos _).ne', mul_one]
    exact one_div_le_one_div_of_le hsqrt_pos
      (by linarith [(Real.sqrt_le_left hn_pos.le).mpr (by nlinarith : ((m + 2 : ℕ) : ℝ) ≤ _)])
  exact (add_le_add hfirst hlast).trans_eq (by ring)

/-- Asymptotic convergence $q_n(\mu) / A_n(\mu) \to 1$ as $n \to \infty$ for $\mu > 0$. -/
theorem tendsto_vQuotientCoeff_div_parabolicNumCoeff {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun n : ℕ ↦ vQuotientCoeff (μ : ℂ) n / parabolicNumCoeff (μ : ℂ) n)
      atTop (𝓝 1) := by
  let A := parabolicNumCoeff (μ : ℂ); let B := parabolicDenomCoeff (μ : ℂ)
  let q := vQuotientCoeff (μ : ℂ)
  have hA_pos : ∀ s : ℕ, 0 < ‖A s‖ := fun s ↦
    lt_of_lt_of_le (oddScale_pos hμ s) (oddScale_le_norm_parabolicNumCoeff hμ s)
  have hA_ne : ∀ s : ℕ, A s ≠ 0 := fun s ↦ norm_pos_iff.mp (hA_pos s)
  let α : ℝ := 1 / (4 * μ); let C₁ : ℝ := 2 * α * Real.exp (3 * α ^ 2)
  have hsum_bound : ∀ {m : ℕ}, 2 ≤ m →
      ∑ j ∈ Finset.range m, ‖B (j + 1) * A (m - (j + 1)) / A m‖ ≤ C₁ / Real.sqrt m := by
    intro m hm
    have hterm : ∀ j ∈ Finset.range m, ‖B (j + 1) * A (m - (j + 1)) / A m‖ ≤
        (α * Real.exp (3 * α ^ 2)) * ((1 / (2 * ((j + 1 : ℕ) : ℝ))) * oddKernel m (j + 1)) := by
      intro j hj; have hjlt := Finset.mem_range.mp hj; rw [norm_div, norm_mul]
      have hB := norm_parabolicDenomCoeff_le hμ (by omega : 1 ≤ j + 1)
      have hscale : oddScale μ (j + 1) * oddScale μ (m - (j + 1)) / oddScale μ m =
          oddKernel m (j + 1) := by
        simp only [oddScale]
        have hpow : (2 * μ) ^ (j + 1) * (2 * μ) ^ (m - (j + 1)) = (2 * μ) ^ m := by
          rw [← pow_add, Nat.add_sub_of_le hjlt]
        calc (2 * μ) ^ (j + 1) * oddDoubleProd (j + 1) * ((2 * μ) ^ (m - (j + 1)) *
              oddDoubleProd (m - (j + 1))) / ((2 * μ) ^ m * oddDoubleProd m)
            = ((2 * μ) ^ (j + 1) * (2 * μ) ^ (m - (j + 1)) / (2 * μ) ^ m) *
                (oddDoubleProd (j + 1) * oddDoubleProd (m - (j + 1)) / oddDoubleProd m) := by ring
          _ = oddKernel m (j + 1) := by
                rw [hpow, div_self (pow_ne_zero m (by linarith)), one_mul, oddKernel]
      have h1 : ‖A (j + 1)‖ * ‖A (m - (j + 1))‖ / ‖A m‖ ≤
          Real.exp (3 * α ^ 2) * oddKernel m (j + 1) := by
        calc ‖A (j + 1)‖ * ‖A (m - (j + 1))‖ / ‖A m‖
            = (‖A (j + 1)‖ / oddScale μ (j + 1)) *
                ((‖A (m - (j + 1))‖ / oddScale μ (m - (j + 1))) / (‖A m‖ / oddScale μ m)) *
                (oddScale μ (j + 1) * oddScale μ (m - (j + 1)) / oddScale μ m) := by
              field_simp [(oddScale_pos hμ (j + 1)).ne', (oddScale_pos hμ (m - (j + 1))).ne',
                (oddScale_pos hμ m).ne', (hA_pos m).ne']
          _ ≤ Real.exp (3 * α ^ 2) * 1 * oddKernel m (j + 1) := by
              rw [hscale]
              exact mul_le_mul_of_nonneg_right (mul_le_mul
                (norm_parabolicNumCoeff_div_oddScale_le hμ (j + 1))
                ((div_le_one (div_pos (hA_pos m) (oddScale_pos hμ m))).mpr
                  (norm_parabolicNumCoeff_div_oddScale_mono hμ (Nat.sub_le _ _)))
                (div_nonneg (div_nonneg (norm_nonneg _) (oddScale_pos hμ _).le)
                  (div_nonneg (norm_nonneg _) (oddScale_pos hμ _).le))
                (by positivity)) (div_nonneg (mul_nonneg (oddDoubleProd_pos _).le
                (oddDoubleProd_pos _).le) (oddDoubleProd_pos _).le)
          _ = Real.exp (3 * α ^ 2) * oddKernel m (j + 1) := by ring
      calc ‖B (j + 1)‖ * ‖A (m - (j + 1))‖ / ‖A m‖
          ≤ (α / (2 * ((j + 1 : ℕ) : ℝ)) * ‖A (j + 1)‖) * ‖A (m - (j + 1))‖ / ‖A m‖ := by gcongr
        _ = (α / (2 * ((j + 1 : ℕ) : ℝ))) * (‖A (j + 1)‖ * ‖A (m - (j + 1))‖ / ‖A m‖) := by ring
        _ ≤ (α / (2 * ((j + 1 : ℕ) : ℝ))) *
              (Real.exp (3 * α ^ 2) * oddKernel m (j + 1)) := by gcongr
        _ = (α * Real.exp (3 * α ^ 2)) *
              ((1 / (2 * ((j + 1 : ℕ) : ℝ))) * oddKernel m (j + 1)) := by ring
    calc ∑ j ∈ Finset.range m, ‖B (j + 1) * A (m - (j + 1)) / A m‖
        ≤ (α * Real.exp (3 * α ^ 2)) * ∑ j ∈ Finset.range m,
            (1 / (2 * ((j + 1 : ℕ) : ℝ))) * oddKernel m (j + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (α * Real.exp (3 * α ^ 2)) * (2 / Real.sqrt m) := by
          gcongr; exact sum_oddKernel_div_two_mul_le hm
      _ = C₁ / Real.sqrt m := by dsimp only [C₁]; ring
  let N₀ : ℕ := max 2 (Nat.ceil (4 * C₁ ^ 2) + 1)
  let M₀ : ℝ := max 1 ((Finset.range N₀).sup' (Finset.nonempty_range_iff.mpr (by omega))
    fun k ↦ ‖q k / A k‖)
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  have hbound_step : ∀ {m : ℕ}, 2 ≤ m → ∀ K : ℝ, 0 ≤ K → (∀ k < m, ‖q k / A k‖ ≤ K) →
      ‖q m / A m - 1‖ ≤ (C₁ / Real.sqrt m) * K := by
    intro m hm K hK ih
    have hrec : q m / A m - 1 = -∑ j ∈ Finset.range m, (B (j + 1) * A (m - (j + 1)) / A m) *
        (q (m - (j + 1)) / A (m - (j + 1))) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
      rw [show q (k + 1) = A (k + 1) - ∑ j ∈ Finset.range (k + 1), B (j + 1) * q (k - j) from
          vQuotientCoeff_succ (μ : ℂ) k,
        sub_div, div_self (hA_ne (k + 1)), sub_sub_cancel_left, Finset.sum_div, neg_inj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k + 1 - (j + 1) = k - j by omega]; field_simp [hA_ne (k + 1), hA_ne (k - j)]
    rw [hrec, norm_neg]
    calc ‖∑ j ∈ Finset.range m, _‖ ≤ ∑ j ∈ Finset.range m, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, ‖B (j + 1) * A (m - (j + 1)) / A m‖ * K := by
          refine Finset.sum_le_sum fun j hj ↦ ?_; have := Finset.mem_range.mp hj
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (norm_nonneg _)
      _ = (∑ j ∈ Finset.range m, ‖B (j + 1) * A (m - (j + 1)) / A m‖) * K := by
          rw [← Finset.sum_mul]
      _ ≤ (C₁ / Real.sqrt m) * K := mul_le_mul_of_nonneg_right (hsum_bound hm) hK
  have hbound_all : ∀ m : ℕ, ‖q m / A m‖ ≤ 2 * M₀ := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < N₀
      · have hsup := (Finset.le_sup' (fun k ↦ ‖q k / A k‖) (Finset.mem_range.mpr hm)).trans
          (le_max_right 1 _)
        linarith
      · have hm_ge : N₀ ≤ m := not_lt.mp hm
        have hC_half : C₁ / Real.sqrt m ≤ 1 / 2 := by
          have h2 : (Nat.ceil (4 * C₁ ^ 2) : ℝ) + 1 ≤ (m : ℝ) := by
            exact_mod_cast le_trans (le_max_right 2 _) hm_ge
          have hsq : 2 * C₁ < Real.sqrt m :=
            Real.lt_sqrt_of_sq_lt (by linarith [Nat.le_ceil (4 * C₁ ^ 2)])
          have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
          rw [div_le_div_iff₀ hsm two_pos]; linarith
        have hdiff : ‖q m / A m - 1‖ ≤ M₀ :=
          (hbound_step (le_trans (le_max_left _ _) hm_ge) (2 * M₀)
            (by linarith) ih).trans (by nlinarith)
        have htri := norm_add_le (q m / A m - 1) 1; rw [sub_add_cancel, norm_one] at htri; linarith
  have hsqrt_atTop : Tendsto (fun m : ℕ ↦ Real.sqrt m) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨Nat.ceil (max b 0 ^ 2), fun m hm ↦
      (le_max_left b 0).trans (Real.le_sqrt_of_sq_le
        ((Nat.le_ceil (max b 0 ^ 2)).trans (by exact_mod_cast hm)))⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := 2 * M₀ * C₁)).div_atTop hsqrt_atTop)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop 2] with m hm2
  exact (hbound_step hm2 (2 * M₀) (by positivity) fun k _ ↦ hbound_all k).trans_eq (by ring)

private lemma natCast_arg_le_half_pi_aux (n : ℕ) : |(n : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
  rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n), abs_zero]
  linarith [Real.pi_pos]

private lemma tendsto_Gamma_add_div_Gamma_add_cpow_aux (a b : ℂ) :
    Tendsto (fun n : ℕ ↦
        Complex.Gamma ((n : ℂ) + a) / (Complex.Gamma ((n : ℂ) + b) * (n : ℂ) ^ (a - b)))
      atTop (𝓝 1) := by
  obtain ⟨R, _, C, _, hGR⟩ := Complex.exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le
    (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos]) a b
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_))
  filter_upwards [eventually_ge_atTop (Nat.ceil R + 1)] with n hn
  have hRn : R ≤ ‖(n : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact (Nat.le_ceil R).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn)
  simpa [Complex.norm_natCast] using hGR (n : ℂ) (natCast_arg_le_half_pi_aux n) hRn

private lemma neg_I_div_four_mul_im_ne_zero {μ : ℝ} (hμ : 0 < μ) (c : ℝ) :
    ((c : ℂ) + (-Complex.I / (4 * (μ : ℂ)))).im ≠ 0 := by
  rw [show -Complex.I / (4 * (μ : ℂ)) = ((-(1 / (4 * μ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  exact neg_ne_zero.mpr (one_div_ne_zero (by linarith))

private lemma gamma_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ hz (by have := congrArg Complex.im hm; simpa using this)

private lemma parabolicNumCoeff_eq_gamma {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    let κ : ℂ := -Complex.I / (4 * (μ : ℂ))
    parabolicNumCoeff (μ : ℂ) n =
      (μ : ℂ) ^ n * Complex.Gamma (2 * (n : ℂ) + 1 + κ) /
        ((n.factorial : ℂ) * Complex.Gamma (1 + κ)) := by
  intro κ
  have hκ_ne_im : ∀ m : ℕ, ((m : ℂ) + 1 + κ).im ≠ 0 := fun m ↦ by
    simpa [κ, add_assoc] using neg_I_div_four_mul_im_ne_zero hμ ((m : ℝ) + 1)
  have hG1 : Complex.Gamma (1 + κ) ≠ 0 := gamma_ne_zero_of_im_ne_zero (by simpa using hκ_ne_im 0)
  induction n with
  | zero => simp [hG1]
  | succ n ih =>
    rw [parabolicNumCoeff_succ, ih, Nat.factorial_succ]
    have hz1 : 2 * (n : ℂ) + 1 + κ ≠ 0 :=
      fun h ↦ hκ_ne_im (2 * n) (by have := congrArg Complex.im h; simpa using this)
    have hz2 : 2 * (n : ℂ) + 2 + κ ≠ 0 :=
      fun h ↦ hκ_ne_im (2 * n + 1) (by have := congrArg Complex.im h; simpa using this)
    rw [show Complex.Gamma (2 * ((n + 1 : ℕ) : ℂ) + 1 + κ) =
        (2 * (n : ℂ) + 2 + κ) * (2 * (n : ℂ) + 1 + κ) * Complex.Gamma (2 * (n : ℂ) + 1 + κ) by
      rw [show 2 * ((n + 1 : ℕ) : ℂ) + 1 + κ = (2 * (n : ℂ) + 2 + κ) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hz2, show 2 * (n : ℂ) + 2 + κ = (2 * (n : ℂ) + 1 + κ) + 1 by ring,
        Complex.Gamma_add_one _ hz1]; ring, pow_succ]
    push_cast; field_simp [(by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0),
      (by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial : ℂ) ≠ 0), hG1]; ring

/-- Unconditional matched-asymptotic limit for $\Lambda(\mu)$: for every $\mu > 0$,
$\lim_{n \to \infty} \frac{\hat{V}_n(\mu)\,(4\mu)^{\mathrm{i}/(4\mu)}}{\Gamma(n + \gamma)} =
\frac{\sqrt{\mu}\,(2\mu)^{\mathrm{i}/(4\mu)}}{\sqrt{\pi}\,\Gamma(-\mathrm{i}/(4\mu))}$. -/
theorem tendsto_vHatCoeff_mul_div_Gamma {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun n : ℕ ↦
        vHatCoeff μ n * ((4 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ))) /
          Complex.Gamma ((n : ℂ) + lateOrderGammaExp (μ : ℂ)))
      atTop
      (𝓝 (((Real.sqrt μ : ℂ) * ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ)))) /
        ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (-Complex.I / (4 * (μ : ℂ)))))) := by
  let κ : ℂ := -Complex.I / (4 * (μ : ℂ))
  have hκ_ne : κ ≠ 0 := fun h ↦ by simpa [κ, h] using neg_I_div_four_mul_im_ne_zero hμ 0
  have hGκ_ne : Complex.Gamma κ ≠ 0 :=
    gamma_ne_zero_of_im_ne_zero (by simpa [κ] using neg_I_div_four_mul_im_ne_zero hμ 0)
  have hG1κ_ne : Complex.Gamma (1 + κ) ≠ 0 :=
    gamma_ne_zero_of_im_ne_zero (by simpa [κ] using neg_I_div_four_mul_im_ne_zero hμ 1)
  have hr1 : Tendsto (fun n : ℕ ↦ Complex.Gamma ((n : ℂ) + (1 / 2 + κ / 2)) /
      (Complex.Gamma ((n : ℂ) + (1 / 2 + κ)) * (n : ℂ) ^ (-(κ / 2)))) atTop (𝓝 1) := by
    have h := tendsto_Gamma_add_div_Gamma_add_cpow_aux (1 / 2 + κ / 2) (1 / 2 + κ)
    rwa [show (1 / 2 + κ / 2) - (1 / 2 + κ) = -(κ / 2) by ring] at h
  have hr2 : Tendsto (fun n : ℕ ↦ Complex.Gamma ((n : ℂ) + (1 + κ / 2)) /
      (Complex.Gamma ((n : ℂ) + 1) * (n : ℂ) ^ (κ / 2))) atTop (𝓝 1) := by
    have h := tendsto_Gamma_add_div_Gamma_add_cpow_aux (1 + κ / 2) 1
    rwa [show (1 + κ / 2) - 1 = κ / 2 by ring] at h
  have hG_prod : Tendsto (fun n : ℕ ↦
      (Complex.Gamma ((n : ℂ) + (1 / 2 + κ / 2)) * Complex.Gamma ((n : ℂ) + (1 + κ / 2))) /
        ((n.factorial : ℂ) * Complex.Gamma ((n : ℂ) + lateOrderGammaExp (μ : ℂ)))) atTop (𝓝 1) := by
    have hprod := hr1.mul hr2; simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpow : (n : ℂ) ^ (-(κ / 2)) * (n : ℂ) ^ (κ / 2) = 1 := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)),
        neg_add_cancel, Complex.cpow_zero]
    rw [show lateOrderGammaExp (μ : ℂ) = 1 / 2 + κ by rw [lateOrderGammaExp_apply]; dsimp [κ]; ring,
      Complex.Gamma_nat_eq_factorial n, div_mul_div_comm]
    rw [show (Complex.Gamma ((n : ℂ) + (1 / 2 + κ)) * (n : ℂ) ^ (-(κ / 2))) *
          ((n.factorial : ℂ) * (n : ℂ) ^ (κ / 2)) =
        (n.factorial : ℂ) * Complex.Gamma ((n : ℂ) + (1 / 2 + κ)) by
      calc _ = ((n.factorial : ℂ) * Complex.Gamma ((n : ℂ) + (1 / 2 + κ))) *
              ((n : ℂ) ^ (-(κ / 2)) * (n : ℂ) ^ (κ / 2)) := by ring
        _ = _ := by rw [hpow, mul_one]]
  have hfull := (tendsto_vQuotientCoeff_div_parabolicNumCoeff hμ).mul hG_prod
  rw [← show (1 : ℂ) * 1 * (((Real.sqrt μ : ℂ) * ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ)))) /
      ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (-Complex.I / (4 * (μ : ℂ))))) =
      ((Real.sqrt μ : ℂ) * ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ)))) /
      ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (-Complex.I / (4 * (μ : ℂ)))) by ring]
  refine (hfull.mul_const _).congr' (Eventually.of_forall fun n ↦ ?_)
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hsqrt_μ : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne'
  have hsqrt_π : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt_sq : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
  have h2s_ne : (2 * (Real.sqrt μ : ℂ)) ^ (2 * n + 1) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero hsqrt_μ)
  have hvHat_eq : vHatCoeff μ n = (-Complex.I / 2) * vQuotientCoeff (μ : ℂ) n /
      (2 * (Real.sqrt μ : ℂ)) ^ (2 * n + 1) := by
    have h2 := vSeriesCoeff_eq_mul_vQuotientCoeff hμc n
    rw [vSeriesCoeff_eq_mul_vHatCoeff hμ n] at h2; rw [eq_div_iff_mul_eq h2s_ne, mul_comm]; exact h2
  have h2pow : (2 * (Real.sqrt μ : ℂ)) ^ (2 * n + 1) =
      2 * (Real.sqrt μ : ℂ) * (4 : ℂ) ^ n * (μ : ℂ) ^ n := by
    rw [pow_succ, mul_pow, show (2 : ℂ) ^ (2 * n) = ((2 : ℂ) ^ 2) ^ n by rw [← pow_mul],
      show (Real.sqrt μ : ℂ) ^ (2 * n) = ((Real.sqrt μ : ℂ) ^ 2) ^ n by rw [← pow_mul], hsqrt_sq]
    norm_num; ring
  have hdup := Complex.Gamma_mul_Gamma_add_half ((n : ℂ) + (1 / 2 + κ / 2))
  rw [show (n : ℂ) + (1 / 2 + κ / 2) + 1 / 2 = (n : ℂ) + (1 + κ / 2) by ring,
    show (2 : ℂ) ^ (1 - 2 * ((n : ℂ) + (1 / 2 + κ / 2))) = ((4 : ℂ) ^ n)⁻¹ * (2 : ℂ) ^ (-κ) by
      rw [show 1 - 2 * ((n : ℂ) + (1 / 2 + κ / 2)) = -((2 * n : ℕ) : ℂ) + (-κ) by push_cast; ring,
        Complex.cpow_add _ _ two_ne_zero, Complex.cpow_neg, Complex.cpow_natCast,
        show (2 : ℂ) ^ (2 * n) = (4 : ℂ) ^ n by rw [pow_mul]; norm_num],
    show 2 * ((n : ℂ) + (1 / 2 + κ / 2)) = 2 * (n : ℂ) + 1 + κ by ring] at hdup
  have h2κ_ne : (2 : ℂ) ^ (-κ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have h2κ_inv : (2 : ℂ) ^ κ = ((2 : ℂ) ^ (-κ))⁻¹ := by rw [Complex.cpow_neg, inv_inv]
  have h4n_ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hG2n : Complex.Gamma (2 * (n : ℂ) + 1 + κ) = (4 : ℂ) ^ n * (2 : ℂ) ^ κ /
      (Real.sqrt Real.pi : ℂ) * (Complex.Gamma ((n : ℂ) + (1 / 2 + κ / 2)) *
        Complex.Gamma ((n : ℂ) + (1 + κ / 2))) := by
    rw [h2κ_inv]; field_simp [h4n_ne, h2κ_ne, hsqrt_π] at hdup ⊢; exact hdup.symm
  have hA_eq := parabolicNumCoeff_eq_gamma hμ n; dsimp only at hA_eq
  have hA_ne : parabolicNumCoeff (μ : ℂ) n ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (oddScale_pos hμ n) (oddScale_le_norm_parabolicNumCoeff hμ n))
  have h4μ_split : ((4 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ))) =
      (2 : ℂ) ^ (-κ) * ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ))) := by
    rw [show (4 * μ : ℝ) = 2 * (2 * μ) by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      show Complex.I / (4 * (μ : ℂ)) = -κ by dsimp [κ]; ring]; simp
  have hGγ_ne : Complex.Gamma ((n : ℂ) + lateOrderGammaExp (μ : ℂ)) ≠ 0 :=
    gamma_ne_zero_of_im_ne_zero (by
      rw [lateOrderGammaExp_apply, show (n : ℂ) + (1 / 2 - Complex.I / (4 * (μ : ℂ))) =
        (((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (-Complex.I / (4 * (μ : ℂ))) by push_cast; ring]
      exact neg_I_div_four_mul_im_ne_zero hμ ((n : ℝ) + 1 / 2))
  dsimp only
  rw [hvHat_eq, h2pow, h4μ_split, show vQuotientCoeff (μ : ℂ) n =
      (vQuotientCoeff (μ : ℂ) n / parabolicNumCoeff (μ : ℂ) n) * parabolicNumCoeff (μ : ℂ) n by
        field_simp [hA_ne],
    hA_eq, hG2n, show Complex.Gamma (1 + κ) = κ * Complex.Gamma κ by
      rw [add_comm, Complex.Gamma_add_one κ hκ_ne],
    show -Complex.I / (4 * (μ : ℂ)) = κ from rfl, h2κ_inv]
  field_simp [hA_ne, hG1κ_ne, hGκ_ne, hGγ_ne,
    (by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial : ℂ) ≠ 0),
    h4n_ne, pow_ne_zero n hμc, h2κ_ne, hsqrt_μ, hsqrt_π, hκ_ne]
  rw [show κ = -Complex.I / (4 * (μ : ℂ)) from rfl]
  field_simp [hμc, Complex.I_ne_zero, hsqrt_μ]; rw [hsqrt_sq]; ring

/-- **Identification of the inner-outer matched-asymptotic limit with `exactLambda μ`**:
the Stokes constant obtained from the nonlinear inner recurrence equals the exact
parabolic-cylinder Stokes constant `exactLambda μ` for every $\mu > 0$. -/
theorem tendsto_vHatCoeff_mul_div_Gamma_eq_exactLambda {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun n : ℕ ↦
        vHatCoeff μ n * ((4 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ))) /
          Complex.Gamma ((n : ℂ) + lateOrderGammaExp (μ : ℂ)))
      atTop (𝓝 (exactLambda μ)) := by
  rw [exactLambda_apply]; exact tendsto_vHatCoeff_mul_div_Gamma hμ

/-- Ratio asymptotic $\frac{\hat{V}_{n+1}(\mu)/\hat{V}_n(\mu)}{n + \gamma(\mu)} \to 1$ as
$n \to \infty$ for every $\mu > 0$. -/
theorem tendsto_vHatCoeff_ratio {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun n : ℕ ↦
        (vHatCoeff μ (n + 1) / vHatCoeff μ n) / ((n : ℂ) + lateOrderGammaExp (μ : ℂ)))
      atTop (𝓝 1) := by
  let L : ℕ → ℂ := fun n ↦ vHatCoeff μ n * ((4 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ))) /
    Complex.Gamma ((n : ℂ) + lateOrderGammaExp (μ : ℂ))
  let Λ₀ : ℂ := ((Real.sqrt μ : ℂ) * ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ)))) /
    ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (-Complex.I / (4 * (μ : ℂ))))
  have hL : Tendsto L atTop (𝓝 Λ₀) := tendsto_vHatCoeff_mul_div_Gamma hμ
  have hΛ₀ : Λ₀ ≠ 0 := div_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
      (gamma_ne_zero_of_im_ne_zero (by simpa using neg_I_div_four_mul_im_ne_zero hμ 0)))
  have hdiv : Tendsto (fun n : ℕ ↦ L (n + 1) / L n) atTop (𝓝 1) := by
    have h1 := (hL.comp (tendsto_add_atTop_nat 1)).div hL hΛ₀; rwa [div_self hΛ₀] at h1
  refine hdiv.congr' ?_
  filter_upwards [hL.eventually_ne hΛ₀] with n hnL
  have hv_ne : vHatCoeff μ n ≠ 0 := fun h0 ↦ hnL (by simp [L, h0])
  have h4μ_ne : ((4 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ))) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
  have hγ_im : ((n : ℂ) + lateOrderGammaExp (μ : ℂ)).im ≠ 0 := by
    rw [lateOrderGammaExp_apply, show (n : ℂ) + (1 / 2 - Complex.I / (4 * (μ : ℂ))) =
      (((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (-Complex.I / (4 * (μ : ℂ))) by push_cast; ring]
    exact neg_I_div_four_mul_im_ne_zero hμ ((n : ℝ) + 1 / 2)
  have hγ_ne : (n : ℂ) + lateOrderGammaExp (μ : ℂ) ≠ 0 := fun h ↦ hγ_im (by rw [h]; simp)
  have hG_ne : Complex.Gamma ((n : ℂ) + lateOrderGammaExp (μ : ℂ)) ≠ 0 :=
    gamma_ne_zero_of_im_ne_zero hγ_im
  dsimp only [L]
  rw [show ((n + 1 : ℕ) : ℂ) + lateOrderGammaExp (μ : ℂ) =
      ((n : ℂ) + lateOrderGammaExp (μ : ℂ)) + 1 by push_cast; ring, Complex.Gamma_add_one _ hγ_ne]
  field_simp [hv_ne, h4μ_ne, hG_ne, hγ_ne]

end LambdaCalculation

end Papers.arxiv_2307_10508

end
