module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06044.RealSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Scarf II Errata 2–3 and Left ($\tilde{\beta} < -1$) Mirror Hierarchy

Formalization of the two Section 2.1 source discrepancies (`\label{psin}` swapped Jacobi
parameters and
`\label{e1}` odd-integer $\beta$ bound-state index threshold) together with the reflected left
($\tilde{\beta} < -1$) ground and excited states, lowering generation, and $(\alpha,\beta) \mapsto
(-\alpha,-\beta)$ mirror symmetry (Acar, Acevedo, and Kuru, `arXiv:2309.06044v2`).

## Main declarations

* **Swapped Jacobi parameter erratum (Erratum 2)**: `scarfEigenfunPrinted`,
  `scarfEigenfunPrinted_def`, `val_scarfEigenfunPrinted_apply`,
  `scarfHamiltonian_scarfEigenfunPrinted_eq_iff`, `scarfHamiltonian_scarfEigenfunPrinted_ne`,
  `scarfEigenfunPrinted_counterexample`.
* **Bound-state index threshold erratum (Erratum 3)**:
  `not_memLp_scarfEigenfun_three_one`, `boundState_index_iff_le_ceil_sub_one`,
  `ceil_sub_one_eq_floor_of_not_int`, `ceil_sub_one_eq_floor_iff`.
* **Left ($\tilde{\beta} < -1$) hierarchy & reflection symmetry**: `scarfLeftGroundState`,
  `scarfLeftGroundState_def`, `val_scarfLeftGroundState_apply`,
  `scarfLeftGroundState_eq_scarfGroundState_neg`, `realShiftPlus_add_two_scarfLeftGroundState`,
  `memLp_scarfLeftGroundState_iff`, `scarfLeftEigenvalue`, `scarfLeftEigenvalue_def`,
  `scarfLeftEigenvalue_zero_eq`, `scarfLeftEigenvalue_eq_ground`,
  `scarfEigenvalue_eq_scarfLeftEigenvalue_neg`, `scarfLeftEigenfun`, `scarfLeftEigenfun_def`,
  `scarfLeftEigenfun_zero`, `scarfLeftEigenfun_neg_neg`, `scarfHamiltonian_scarfLeftEigenfun`,
  `scarfLeftEigenfun_ne_zero`, `memLp_scarfLeftEigenfun`, `iteratedRealShiftMinus`,
  `iteratedRealShiftMinus_zero`, `iteratedRealShiftMinus_succ`,
  `iteratedRealShiftMinus_scarfLeftGroundState`, `iteratedRealShiftMinus_coeff_ne_zero`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, `\label{psin}` and `\label{e1}` (lines
  151–161) and `\label{psi0b}`–`\label{psi0nc}` (lines 182–212).

## Formalization Notes

1. **Erratum 2 (Eq. `\label{psin}`, line 152)**: the printed Jacobi parameters
   $(i\lambda - s - \tfrac{1}{2}, -i\lambda - s - \tfrac{1}{2})$ swap the signs of $\pm i\lambda$
   relative to the $+2\alpha\beta\sinh(2x)$ convention of `\label{hv}`; at $n = 1$ the printed
   expression satisfies the eigenvalue equation iff $\alpha = 0 \vee \beta = 2$
   (`scarfHamiltonian_scarfEigenfunPrinted_eq_iff`, `scarfHamiltonian_scarfEigenfunPrinted_ne`,
   `scarfEigenfunPrinted_counterexample`).
2. **Erratum 3 (Eq. `\label{e1}`, line 158 and line 282)**: when $(\beta - 1)/2$ is a positive
   integer (e.g. $\beta = 3$), $n_{\max} = \lfloor (\beta - 1)/2 \rfloor$ violates
   $\beta - 2 n_{\max} - 1 > 0$ and $\psi_{\alpha,3}^1 \notin L^2(\mathbb{R})$; the sharp upper
   index is $\lceil (\beta - 1)/2 \rceil - 1$, which equals $\lfloor (\beta - 1)/2 \rfloor$ iff
   $(\beta - 1)/2 \notin \mathbb{Z}$ (`not_memLp_scarfEigenfun_three_one`,
   `boundState_index_iff_le_ceil_sub_one`, `ceil_sub_one_eq_floor_of_not_int`,
   `ceil_sub_one_eq_floor_iff`).
-/

public section

open MeasureTheory Set Filter Finset Polynomial
open scoped ContDiff Topology

namespace Papers.arxiv_2309_06044

private lemma not_integrableOn_Ioi_of_pos_le {f : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hle : ∀ x ∈ Ioi a, c ≤ f x) : ¬ IntegrableOn f (Ioi a) volume := fun hint ↦ by
  have hconst : IntegrableOn (fun _ : ℝ ↦ c) (Ioi a) volume := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg hc.le]
    exact hle x hx
  rw [IntegrableOn, integrable_const_iff] at hconst
  rcases hconst with rfl | hfin
  · exact lt_irrefl 0 hc
  · have hlt := hfin.measure_univ_lt_top
    rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hlt
    exact lt_irrefl ⊤ hlt

private lemma norm_exp_arctan_bounds (α : ℂ) (y : ℝ) :
    Real.exp (-|α.re| * Real.pi) ≤ ‖Complex.exp (-(α / 2) * (Real.arctan y : ℂ))‖ ∧
      ‖Complex.exp (-(α / 2) * (Real.arctan y : ℂ))‖ ≤ Real.exp (|α.re| * Real.pi) := by
  rw [Complex.norm_exp]
  have hre : (-(α / 2) * (Real.arctan y : ℂ)).re = -(α.re / 2) * Real.arctan y := by
    simp [div_eq_mul_inv]
  rw [hre]
  have harc : |Real.arctan y| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan y, Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two y, Real.pi_pos]⟩
  have habs : |-(α.re / 2) * Real.arctan y| ≤ |α.re| * Real.pi := by
    rw [abs_mul, abs_neg, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
    calc |α.re| / 2 * |Real.arctan y| ≤ |α.re| * |Real.arctan y| :=
          mul_le_mul_of_nonneg_right (half_le_self (abs_nonneg _)) (abs_nonneg _)
      _ ≤ |α.re| * Real.pi := mul_le_mul_of_nonneg_left harc (abs_nonneg _)
  exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).1]),
    Real.exp_le_exp.mpr (abs_le.mp habs).2⟩

/-! ### 1. Erratum 2: Swapped Jacobi Parameters -/

private lemma contDiff_ofReal_log_one_add_sinh_sq :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.log (1 + Real.sinh (2 * x) ^ 2) / 2 : ℂ)) := by
  have hfn : (fun x : ℝ ↦ (Real.log (1 + Real.sinh (2 * x) ^ 2) / 2 : ℂ)) =
      fun x : ℝ ↦ (Real.log (Real.cosh (2 * x)) : ℂ) := by
    ext x
    rw [show 1 + Real.sinh (2 * x) ^ 2 = Real.cosh (2 * x) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * x)], Real.log_pow]
    push_cast; ring
  rw [hfn]
  exact contDiff_ofReal_log_cosh_two_mul

/-- Literal printed excited-state expression with swapped Jacobi parameters
$(i\alpha/2 - (\beta-1)/2 - 1/2,\; -i\alpha/2 - (\beta-1)/2 - 1/2)$ and prefactor
$(1 + \sinh^2(2x))^{-(\beta-1)/4}$. -/
noncomputable def scarfEigenfunPrinted (α β : ℂ) (n : ℕ) (N : ℂ) : SmoothFun :=
  mkSmoothFun
    (fun x : ℝ ↦ N * Complex.I ^ n *
      Complex.exp (-((β - 1) / 2) * (Real.log (1 + Real.sinh (2 * x) ^ 2) / 2 : ℂ)) *
      Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
      (Polynomial.jacobiPoly ℂ (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
        (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2) n).eval
          (Complex.I * (Real.sinh (2 * x) : ℂ)))
    (((contDiff_const.mul (contDiff_const.mul contDiff_ofReal_log_one_add_sinh_sq).cexp).mul
      (contDiff_const.mul contDiff_ofReal_arctan_sinh_two_mul).cexp).mul
      (contDiff_eval_sinh_mul _))

/-- Definitional unfolding of `scarfEigenfunPrinted` on $\mathbb{R}$. -/
theorem scarfEigenfunPrinted_def (α β : ℂ) (n : ℕ) (N : ℂ) :
    (scarfEigenfunPrinted α β n N).val = fun x : ℝ ↦
      N * Complex.I ^ n *
        Complex.exp (-((β - 1) / 2) * (Real.log (1 + Real.sinh (2 * x) ^ 2) / 2 : ℂ)) *
        Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
        (Polynomial.jacobiPoly ℂ (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
          (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2) n).eval
            (Complex.I * (Real.sinh (2 * x) : ℂ)) := by
  dsimp only [scarfEigenfunPrinted]; rw [val_mkSmoothFun]

/-- Pointwise evaluation formula for `scarfEigenfunPrinted`. -/
@[simp, grind =]
theorem val_scarfEigenfunPrinted_apply (α β : ℂ) (n : ℕ) (N : ℂ) (x : ℝ) :
    (scarfEigenfunPrinted α β n N).val x =
      N * Complex.I ^ n *
        Complex.exp (-((β - 1) / 2) * (Real.log (1 + Real.sinh (2 * x) ^ 2) / 2 : ℂ)) *
        Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
        (Polynomial.jacobiPoly ℂ (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
          (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2) n).eval
            (Complex.I * (Real.sinh (2 * x) : ℂ)) := by
  rw [scarfEigenfunPrinted_def]

/-- **Erratum 2 sharp characterization**: the printed $n = 1$ wavefunction
`scarfEigenfunPrinted α β 1 1` satisfies $H_{\alpha,\beta} \psi = E_{\alpha,\beta}^1 \psi$
if and only if $\alpha = 0$ or $\beta = 2$. -/
theorem scarfHamiltonian_scarfEigenfunPrinted_eq_iff (α β : ℂ) :
    scarfHamiltonian α β (scarfEigenfunPrinted α β 1 1) =
      scarfEigenvalue β 1 • scarfEigenfunPrinted α β 1 1 ↔ α = 0 ∨ β = 2 := by
  have hlog : ∀ y : ℝ, (Real.log (1 + Real.sinh (2 * y) ^ 2) / 2 : ℂ) =
      (Real.log (Real.cosh (2 * y)) : ℂ) := fun y ↦ by
    rw [show 1 + Real.sinh (2 * y) ^ 2 = Real.cosh (2 * y) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * y)], Real.log_pow]
    push_cast; ring
  have hfn : (scarfEigenfunPrinted α β 1 1).val = fun y : ℝ ↦
      (scarfGroundState α β Complex.I).val y *
        (((2 - β) / 2) * (Complex.I * (Real.sinh (2 * y) : ℂ)) + Complex.I * (α / 2)) := by
    ext y
    rw [val_scarfEigenfunPrinted_apply, val_scarfGroundState_eq_gudermannian,
      gudermannian_two_mul_eq_arctan_sinh, hlog y, pow_one, Polynomial.jacobiPoly_one]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [show -((β - 1) / 2) = (-β + 1) / 2 by ring]; ring
  constructor
  · intro heq
    let P : ℂ[X] := C ((2 - β) / 2) * X + C (Complex.I * (α / 2))
    have hP_eq : (scarfEigenfunPrinted α β 1 1).val = fun y : ℝ ↦
        (scarfGroundState α β Complex.I).val y * P.eval (Complex.I * Real.sinh (2 * y)) := by
      ext y; rw [hfn]; simp [P]
    have hA : realShiftMinus α β (scarfEigenfunPrinted α β 1 1) =
        (Complex.I * (2 - β)) • scarfGroundState α (β - 2) Complex.I := by
      refine smoothFun_ext fun x ↦ ?_
      rw [val_realShiftMinus_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
        hP_eq, (hasDerivAt_ground_mul_poly α β Complex.I P x).deriv,
        show P.derivative = C ((2 - β) / 2) by simp [P], eval_C]
      have hcosh : (scarfGroundState α β Complex.I).val x * (Real.cosh (2 * x) : ℂ) =
          (scarfGroundState α (β - 2) Complex.I).val x := by
        rw [val_scarfGroundState_eq_gudermannian, val_scarfGroundState_eq_gudermannian]
        have hlogc : (Real.cosh (2 * x) : ℂ) = Complex.exp (Real.log (Real.cosh (2 * x)) : ℂ) := by
          rw [← Complex.ofReal_exp, Real.exp_log (Real.cosh_pos (2 * x))]
        have hexp : Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
            (Real.cosh (2 * x) : ℂ) =
            Complex.exp (((-(β - 2) + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) := by
          nth_rw 1 [hlogc]; rw [← Complex.exp_add]; congr 1; ring
        rw [mul_assoc, hexp]
      rw [← hcosh]; ring
    have hH : scarfHamiltonian α β (scarfEigenfunPrinted α β 1 1) =
        (Complex.I * (2 - β)) •
          realShiftPlus α β (scarfGroundState α (β - 2) Complex.I) +
          realFactorEnergy β • scarfEigenfunPrinted α β 1 1 := by
      rw [scarfHamiltonian_eq_realShift, LinearMap.add_apply, mul_apply_eq_comp, hA, map_smul,
        Module.algebraMap_end_apply]
    have hR : realShiftPlus α β (scarfGroundState α (β - 2) Complex.I) =
        (4 : ℂ) • scarfEigenfun α β 1 Complex.I := by
      simpa only [show β - 2 + 2 = β by ring, scarfEigenfun_zero, Nat.cast_zero, zero_add,
        mul_one] using realShiftPlus_scarfEigenfun α (β - 2) 0 Complex.I
    have hdiff : scarfHamiltonian α β (scarfEigenfunPrinted α β 1 1) -
        scarfEigenvalue β 1 • scarfEigenfunPrinted α β 1 1 = 0 := sub_eq_zero.mpr heq
    rw [hH, hR, smul_smul] at hdiff
    have hval0 := congr_fun (congr_arg Subtype.val hdiff) 0
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hval0
    have heig : realFactorEnergy β - scarfEigenvalue β 1 = -4 * (β - 2) := by
      rw [realFactorEnergy_def, scarfEigenvalue_def, Nat.cast_one]; ring
    have hsf0 : (scarfEigenfun α β 1 Complex.I).val 0 = Complex.I * (α / 2) := by
      rw [val_scarfEigenfun_apply, pow_one]
      have hs0 : Real.sinh (2 * (0 : ℝ)) = 0 := by simp
      have hc0 : Real.cosh (2 * (0 : ℝ)) = 1 := by simp
      rw [hs0, hc0, Real.arctan_zero, Real.log_one, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_zero, Complex.exp_zero, Polynomial.jacobiPoly_one]
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, mul_one]
      calc Complex.I * Complex.I *
            ((-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2 -
              (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)) / 2)
          = -((Complex.I ^ 2) * Complex.I) * (α / 2) := by ring
        _ = Complex.I * (α / 2) := by rw [Complex.I_sq]; ring
    have hsp0 : (scarfEigenfunPrinted α β 1 1).val 0 = -(α / 2) := by
      have hv := congr_fun hfn 0
      have hs0 : Real.sinh (2 * (0 : ℝ)) = 0 := by simp
      rw [val_scarfGroundState_zero, hs0, Complex.ofReal_zero, mul_zero, mul_zero, zero_add] at hv
      rw [hv]
      calc Complex.I * (Complex.I * (α / 2)) = Complex.I ^ 2 * (α / 2) := by ring
        _ = -(α / 2) := by rw [Complex.I_sq]; ring
    rw [hsf0, hsp0] at hval0
    have hpoly : Complex.I * (2 - β) * 4 * (Complex.I * (α / 2)) +
        realFactorEnergy β * -(α / 2) - scarfEigenvalue β 1 * -(α / 2) =
        -4 * (2 - β) * α := by
      calc Complex.I * (2 - β) * 4 * (Complex.I * (α / 2)) +
            realFactorEnergy β * -(α / 2) - scarfEigenvalue β 1 * -(α / 2)
          = Complex.I ^ 2 * (2 - β) * 2 * α +
              (realFactorEnergy β - scarfEigenvalue β 1) * -(α / 2) := by ring
        _ = -(2 - β) * 2 * α + (-4 * (β - 2)) * -(α / 2) := by rw [Complex.I_sq, heig]; ring
        _ = _ := by ring
    rw [hpoly] at hval0
    rcases mul_eq_zero.mp hval0 with h2β | hα
    · rcases mul_eq_zero.mp h2β with h4 | hβ2
      · exact absurd h4 (by norm_num)
      · exact Or.inr (eq_of_sub_eq_zero hβ2).symm
    · exact Or.inl hα
  · rintro (rfl | rfl)
    · have heq : scarfEigenfunPrinted 0 β 1 1 = scarfEigenfun 0 β 1 1 := by
        refine smoothFun_ext fun x ↦ ?_
        rw [val_scarfEigenfunPrinted_apply, val_scarfEigenfun_apply, hlog x,
          show -((β - 1) / 2) = (-β + 1) / 2 by ring, pow_one, Polynomial.jacobiPoly_one,
          Polynomial.jacobiPoly_one]
        simp only [eval_add, eval_mul, eval_C, eval_X]; ring
      rw [heq, scarfHamiltonian_scarfEigenfun]
    · have heq : scarfEigenfunPrinted α 2 1 1 =
          (Complex.I * (α / 2)) • scarfGroundState α 2 Complex.I := by
        refine smoothFun_ext fun x ↦ ?_
        have hx := congr_fun hfn x
        simp only [sub_self, zero_div, zero_mul, zero_add] at hx
        rw [hx, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
      have heig : scarfEigenvalue 2 1 = scarfEigenvalue 2 0 := by
        rw [scarfEigenvalue_def, scarfEigenvalue_def]; norm_num
      rw [heq, map_smul, scarfHamiltonian_scarfGroundState, smul_comm, heig]

/-- **Erratum 2 disproof**: for every $\alpha, \beta \in \mathbb{C}$ with $\alpha \neq 0$ and
$\beta \neq 2$, `scarfEigenfunPrinted α β 1 1` fails the Scarf II eigenvalue equation. -/
theorem scarfHamiltonian_scarfEigenfunPrinted_ne {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 2) :
    scarfHamiltonian α β (scarfEigenfunPrinted α β 1 1) ≠
      scarfEigenvalue β 1 • scarfEigenfunPrinted α β 1 1 :=
  fun h ↦ ((scarfHamiltonian_scarfEigenfunPrinted_eq_iff α β).mp h).elim hα hβ

/-- Concrete bound-state counterexample for `scarfEigenfunPrinted`: at
$(\alpha, \beta, n, N) = (2, 4, 1, 1)$, the bound-state conditions $1 < \beta$ and
$0 < \beta - 2n - 1$ hold, yet `scarfEigenfunPrinted` fails $H_{2,4} \psi = E_{2,4}^1 \psi$. -/
theorem scarfEigenfunPrinted_counterexample :
    (1 : ℝ) < 4 ∧ (0 : ℝ) < 4 - 2 * 1 - 1 ∧
      scarfHamiltonian 2 4 (scarfEigenfunPrinted 2 4 1 1) ≠
        scarfEigenvalue 4 1 • scarfEigenfunPrinted 2 4 1 1 :=
  ⟨by norm_num, by norm_num, scarfHamiltonian_scarfEigenfunPrinted_ne (by norm_num) (by norm_num)⟩

/-! ### 2. Erratum 3: Odd-Integer $\beta$ Bound-State Index -/

/-- **Erratum 3 disproof**: at $\beta = 3$ and $n = 1$, $1 < 3$ and $\lfloor (3 - 1)/2 \rfloor = 1$,
yet $3 - 2 \cdot 1 - 1 = 0$ and $\psi_{\alpha,3}^1 \notin L^2(\mathbb{R})$ for every
$\alpha \in \mathbb{R}$ and $N \neq 0$. -/
theorem not_memLp_scarfEigenfun_three_one {α : ℝ} {N : ℂ} (hN : N ≠ 0) :
    (1 : ℝ) < 3 ∧ Int.floor (((3 : ℝ) - 1) / 2) = 1 ∧ (3 : ℝ) - 2 * (1 : ℝ) - 1 = 0 ∧
      ¬ MemLp (scarfEigenfun (α : ℂ) 3 1 N).val 2 volume := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun hmem ↦ ?_⟩
  rw [memLp_two_iff_integrable_sq_norm (continuous_val _).aestronglyMeasurable] at hmem
  have hval : ∀ x : ℝ, (scarfEigenfun (α : ℂ) 3 1 N).val x =
      (scarfGroundState (α : ℂ) 3 (N * Complex.I)).val x *
        (-Complex.I * (((Real.sinh (2 * x) : ℂ) + (α : ℂ)) / 2)) := fun x ↦ by
    rw [val_scarfEigenfun_eq_ground_mul_poly, pow_one, Polynomial.jacobiPoly_one]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    congr 1; ring
  let a : ℝ := 1 + 2 * |α|
  have hlower : ∀ x ∈ Ioi a,
      ‖N‖ ^ 2 * Real.exp (-|(α : ℂ).re| * Real.pi) ^ 2 * (1 / 64 : ℝ) ≤
        ‖(scarfEigenfun (α : ℂ) 3 1 N).val x‖ ^ 2 := fun x hx ↦ by
    have hxa : 1 + 2 * |α| < x := hx
    have hx1 : (1 : ℝ) < x := lt_of_le_of_lt (by linarith [abs_nonneg α]) hxa
    have hexp_pos : 2 * x + 1 < Real.exp (2 * x) :=
      Real.add_one_lt_exp (show (2 * x : ℝ) ≠ 0 by linarith)
    have hsinh_gt_a : 2 * |α| + 1 < Real.sinh (2 * x) := by
      have hexp_neg : Real.exp (-(2 * x)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      rw [Real.sinh_eq]; linarith
    have hcosh_le : Real.cosh (2 * x) ≤ 2 * Real.sinh (2 * x) := by
      have hexp_neg : Real.exp (-(2 * x)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      rw [Real.cosh_eq, Real.sinh_eq]; linarith [abs_nonneg α]
    have hlin : (1 / 64 : ℝ) * Real.cosh (2 * x) ^ 2 ≤
        ‖-Complex.I * (((Real.sinh (2 * x) : ℂ) + (α : ℂ)) / 2)‖ ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_ofNat,
        show (Real.sinh (2 * x) : ℂ) + (α : ℂ) = ((Real.sinh (2 * x) + α : ℝ) : ℂ) by
          push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, div_pow]
      have h_sa : Real.sinh (2 * x) / 2 ≤ |Real.sinh (2 * x) + α| :=
        (by linarith [neg_abs_le α, abs_nonneg α] : Real.sinh (2 * x) / 2 ≤ Real.sinh (2 * x) + α)
          |>.trans (le_abs_self _)
      have h_cosh_sa : Real.cosh (2 * x) / 8 ≤ |Real.sinh (2 * x) + α| / 2 := by linarith
      calc (1 / 64 : ℝ) * Real.cosh (2 * x) ^ 2
          = (Real.cosh (2 * x) / 8) ^ 2 := by ring
        _ ≤ (|Real.sinh (2 * x) + α| / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h_cosh_sa 2
        _ = |Real.sinh (2 * x) + α| ^ 2 / 2 ^ 2 := by ring
    have hgd := (norm_exp_arctan_bounds (α : ℂ) (Real.sinh (2 * x))).1
    have hg0 : ‖N‖ * Real.exp (-|(α : ℂ).re| * Real.pi) / Real.cosh (2 * x) ≤
        ‖(scarfGroundState (α : ℂ) 3 (N * Complex.I)).val x‖ := by
      rw [val_scarfGroundState_eq_gudermannian, gudermannian_two_mul_eq_arctan_sinh, norm_mul,
        norm_mul, norm_mul, Complex.norm_I, mul_one]
      have hexp2 : Complex.exp (((-(3 : ℂ) + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) =
          ((Real.cosh (2 * x))⁻¹ : ℝ) := by
        rw [show (-(3 : ℂ) + 1) / 2 = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
          neg_one_mul, ← Complex.ofReal_exp, Real.exp_neg,
          Real.exp_log (Real.cosh_pos (2 * x))]
      rw [hexp2, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos (2 * x)).le),
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgd (norm_nonneg _))
        (inv_nonneg.mpr (Real.cosh_pos (2 * x)).le)
    have hg0_sq : (‖N‖ * Real.exp (-|(α : ℂ).re| * Real.pi)) ^ 2 / Real.cosh (2 * x) ^ 2 ≤
        ‖(scarfGroundState (α : ℂ) 3 (N * Complex.I)).val x‖ ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hg0 2
    rw [hval x, norm_mul, mul_pow]
    calc ‖N‖ ^ 2 * Real.exp (-|(α : ℂ).re| * Real.pi) ^ 2 * (1 / 64 : ℝ)
        = ((‖N‖ * Real.exp (-|(α : ℂ).re| * Real.pi)) ^ 2 / Real.cosh (2 * x) ^ 2) *
            ((1 / 64 : ℝ) * Real.cosh (2 * x) ^ 2) := by
          have hc : Real.cosh (2 * x) ^ 2 ≠ 0 := (sq_pos_of_pos (Real.cosh_pos (2 * x))).ne'
          field_simp [hc]
      _ ≤ ‖(scarfGroundState (α : ℂ) 3 (N * Complex.I)).val x‖ ^ 2 *
            ‖-Complex.I * (((Real.sinh (2 * x) : ℂ) + (α : ℂ)) / 2)‖ ^ 2 :=
          mul_le_mul hg0_sq hlin (by positivity) (by positivity)
  exact not_integrableOn_Ioi_of_pos_le (a := a)
    (mul_pos (mul_pos (pow_pos (norm_pos_iff.mpr hN) 2) (pow_pos (Real.exp_pos _) 2))
      (by norm_num)) hlower hmem.integrableOn

/-- **Erratum 3 repair**: for $\beta \in \mathbb{R}$ and $n \in \mathbb{N}$,
the square-integrability threshold $0 < \beta - 2n - 1$ holds if and only if
$n \le \lceil (\beta - 1) / 2 \rceil - 1$. -/
theorem boundState_index_iff_le_ceil_sub_one (β : ℝ) (n : ℕ) :
    0 < β - 2 * (n : ℝ) - 1 ↔ (n : ℤ) ≤ Int.ceil ((β - 1) / 2) - 1 := by
  rw [show (0 < β - 2 * (n : ℝ) - 1) ↔ ((n : ℝ) < (β - 1) / 2) by
    constructor <;> intro h <;> linarith]
  have hceil : (n : ℤ) < Int.ceil ((β - 1) / 2) ↔ ((n : ℤ) : ℝ) < (β - 1) / 2 := Int.lt_ceil
  rw [Int.cast_natCast] at hceil
  rw [← hceil]; omega

/-- When $x \in \mathbb{R}$ is not an integer, $\lceil x \rceil - 1 = \lfloor x \rfloor$. -/
theorem ceil_sub_one_eq_floor_of_not_int {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    Int.ceil x - 1 = Int.floor x := by
  have hlt : ((Int.floor x : ℤ) : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (fun h ↦ hx (Int.floor x) h.symm)
  have h1 : Int.floor x < Int.ceil x := Int.lt_ceil.mpr hlt
  have h2 : Int.ceil x ≤ Int.floor x + 1 :=
    Int.ceil_le.mpr (by push_cast; linarith [Int.lt_floor_add_one x])
  omega

/-- Sharp characterization of $\lceil x \rceil - 1 = \lfloor x \rfloor$ for $x \in \mathbb{R}$:
equality holds if and only if $x$ is not an integer. -/
theorem ceil_sub_one_eq_floor_iff {x : ℝ} :
    ⌈x⌉ - 1 = ⌊x⌋ ↔ ∀ k : ℤ, x ≠ (k : ℝ) :=
  ⟨fun h k hk ↦ by subst hk; simp at h, ceil_sub_one_eq_floor_of_not_int⟩

/-! ### 3. Left ($\tilde{\beta} < -1$) Hierarchy & Reflection Symmetry -/

private lemma contDiff_ofReal_gudermannian_two_mul :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.gudermannian (2 * x) : ℂ)) := by
  simpa only [Real.gudermannian_def] using contDiff_ofReal_arctan_sinh_two_mul

/-- Left-branch ground state $\tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^0(x) =
N_0 e^{(\tilde{\alpha}/2)\,\mathrm{gd}(2x)} (\cosh 2x)^{(\tilde{\beta}+1)/2}$
for $\tilde{\alpha}, \tilde{\beta}, N_0 \in \mathbb{C}$. -/
noncomputable def scarfLeftGroundState (αtilde βtilde N₀ : ℂ) : SmoothFun :=
  mkSmoothFun
    (fun x : ℝ ↦ N₀ * Complex.exp ((αtilde / 2) * (Real.gudermannian (2 * x) : ℂ)) *
      Complex.exp (((βtilde + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)))
    ((contDiff_const.mul (contDiff_const.mul contDiff_ofReal_gudermannian_two_mul).cexp).mul
      (contDiff_const.mul contDiff_ofReal_log_cosh_two_mul).cexp)

/-- Definitional unfolding of `scarfLeftGroundState` on $\mathbb{R}$. -/
theorem scarfLeftGroundState_def (αtilde βtilde N₀ : ℂ) :
    (scarfLeftGroundState αtilde βtilde N₀).val = fun x : ℝ ↦
      N₀ * Complex.exp ((αtilde / 2) * (Real.gudermannian (2 * x) : ℂ)) *
        Complex.exp (((βtilde + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) := by
  dsimp only [scarfLeftGroundState]; rw [val_mkSmoothFun]

/-- Pointwise evaluation formula for `scarfLeftGroundState`. -/
@[simp, grind =]
theorem val_scarfLeftGroundState_apply (αtilde βtilde N₀ : ℂ) (x : ℝ) :
    (scarfLeftGroundState αtilde βtilde N₀).val x =
      N₀ * Complex.exp ((αtilde / 2) * (Real.gudermannian (2 * x) : ℂ)) *
        Complex.exp (((βtilde + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) := by
  rw [scarfLeftGroundState_def]

/-- Reflection identity $\tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^0 =
\psi_{-\tilde{\alpha},-\tilde{\beta}}^0$. -/
theorem scarfLeftGroundState_eq_scarfGroundState_neg (αtilde βtilde N₀ : ℂ) :
    scarfLeftGroundState αtilde βtilde N₀ = scarfGroundState (-αtilde) (-βtilde) N₀ :=
  smoothFun_ext fun x ↦ by
    rw [val_scarfLeftGroundState_apply, val_scarfGroundState_eq_gudermannian,
      show αtilde / 2 = -(-αtilde / 2) by ring,
      show (βtilde + 1) / 2 = (-(-βtilde) + 1) / 2 by ring]

/-- Left ground-state annihilation equation
$A_{\tilde{\alpha},\tilde{\beta}+2}^+ \tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^0 = 0$
for all $\tilde{\alpha}, \tilde{\beta}, N_0 \in \mathbb{C}$. -/
theorem realShiftPlus_add_two_scarfLeftGroundState (αtilde βtilde N₀ : ℂ) :
    realShiftPlus αtilde (βtilde + 2) (scarfLeftGroundState αtilde βtilde N₀) = 0 := by
  rw [scarfLeftGroundState_eq_scarfGroundState_neg]
  refine smoothFun_ext fun x ↦ ?_
  have h := congr_fun (congr_arg Subtype.val
    (realShiftMinus_scarfGroundState (-αtilde) (-βtilde) N₀)) x
  rw [val_realShiftMinus_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at h
  rw [val_realShiftPlus_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  linear_combination -h

/-- Sharp square-integrability threshold for the left ground state: for real
$\tilde{\alpha}, \tilde{\beta} \in \mathbb{R}$ and $N_0 \neq 0$,
$\tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^0 \in L^2(\mathbb{R})$ iff $\tilde{\beta} < -1$. -/
theorem memLp_scarfLeftGroundState_iff {αtilde βtilde : ℝ} {N₀ : ℂ} (hN : N₀ ≠ 0) :
    MemLp (scarfLeftGroundState αtilde βtilde N₀).val 2 volume ↔ βtilde < -1 := by
  rw [scarfLeftGroundState_eq_scarfGroundState_neg]
  have h := memLp_scarfGroundState_iff (α := -αtilde) (β := -βtilde) hN
  push_cast at h ⊢
  rw [h]
  constructor <;> intro hb <;> linarith

/-- Left-hierarchy eigenvalue formula
$\tilde{E}_{\tilde{\alpha},\tilde{\beta}}^n = -(\tilde{\beta} + 2n + 1)^2$. -/
def scarfLeftEigenvalue (βtilde : ℂ) (n : ℕ) : ℂ := -(βtilde + 2 * (n : ℂ) + 1) ^ 2

/-- Definitional unfolding of `scarfLeftEigenvalue`. -/
theorem scarfLeftEigenvalue_def (βtilde : ℂ) (n : ℕ) :
    scarfLeftEigenvalue βtilde n = -(βtilde + 2 * (n : ℂ) + 1) ^ 2 := by
  rfl

/-- Left ground-state eigenvalue $\tilde{E}_{\tilde{\alpha},\tilde{\beta}}^0 =
\mu_{\tilde{\beta}+2}$. -/
theorem scarfLeftEigenvalue_zero_eq (βtilde : ℂ) :
    scarfLeftEigenvalue βtilde 0 = realFactorEnergy (βtilde + 2) := by
  rw [scarfLeftEigenvalue_def, realFactorEnergy_def, Nat.cast_zero, mul_zero, add_zero]
  ring

/-- Left-hierarchy ground-state energy shift $\tilde{E}_{\tilde{\alpha},\tilde{\beta}}^n =
\tilde{E}_{\tilde{\alpha},\tilde{\beta}+2n}^0$. -/
theorem scarfLeftEigenvalue_eq_ground (βtilde : ℂ) (n : ℕ) :
    scarfLeftEigenvalue βtilde n = scarfLeftEigenvalue (βtilde + 2 * (n : ℂ)) 0 := by
  rw [scarfLeftEigenvalue_def, scarfLeftEigenvalue_def, Nat.cast_zero, mul_zero, add_zero]

/-- Reflection symmetry of eigenvalues: $E_{\alpha,\beta}^n = \tilde{E}_{-\alpha,-\beta}^n$. -/
theorem scarfEigenvalue_eq_scarfLeftEigenvalue_neg (β : ℂ) (n : ℕ) :
    scarfEigenvalue β n = scarfLeftEigenvalue (-β) n := by
  rw [scarfEigenvalue_def, scarfLeftEigenvalue_def]; ring

/-- Left-branch excited state $\tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^n =
\psi_{-\tilde{\alpha},-\tilde{\beta}}^n$. -/
noncomputable def scarfLeftEigenfun (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) : SmoothFun :=
  scarfEigenfun (-αtilde) (-βtilde) n N

/-- Definitional unfolding of `scarfLeftEigenfun`. -/
theorem scarfLeftEigenfun_def (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) :
    scarfLeftEigenfun αtilde βtilde n N = scarfEigenfun (-αtilde) (-βtilde) n N := by
  rfl

/-- At excitation level $n = 0$, `scarfLeftEigenfun` coincides with `scarfLeftGroundState`. -/
@[simp, grind =]
theorem scarfLeftEigenfun_zero (αtilde βtilde N : ℂ) :
    scarfLeftEigenfun αtilde βtilde 0 N = scarfLeftGroundState αtilde βtilde N := by
  rw [scarfLeftEigenfun_def, scarfEigenfun_zero, scarfLeftGroundState_eq_scarfGroundState_neg]

/-- Reflection symmetry of eigenstates:
$\tilde{\psi}_{-\alpha,-\beta}^n = \psi_{\alpha,\beta}^n$. -/
theorem scarfLeftEigenfun_neg_neg (α β : ℂ) (n : ℕ) (N : ℂ) :
    scarfLeftEigenfun (-α) (-β) n N = scarfEigenfun α β n N := by
  rw [scarfLeftEigenfun_def, neg_neg, neg_neg]

/-- Left-branch eigenvalue equation $H_{\tilde{\alpha},\tilde{\beta}}
\tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^n =
\tilde{E}_{\tilde{\alpha},\tilde{\beta}}^n \tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^n$. -/
theorem scarfHamiltonian_scarfLeftEigenfun (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) :
    scarfHamiltonian αtilde βtilde (scarfLeftEigenfun αtilde βtilde n N) =
      scarfLeftEigenvalue βtilde n • scarfLeftEigenfun αtilde βtilde n N := by
  have hH : scarfHamiltonian αtilde βtilde = scarfHamiltonian (-αtilde) (-βtilde) := by
    refine LinearMap.ext fun f ↦ smoothFun_ext fun x ↦ ?_
    rw [val_scarfHamiltonian_apply, val_scarfHamiltonian_apply, scarfPotential_neg_neg]
  rw [hH, scarfLeftEigenfun_def, scarfHamiltonian_scarfEigenfun,
    scarfEigenvalue_eq_scarfLeftEigenvalue_neg, neg_neg]

/-- Nonvanishing of `scarfLeftEigenfun` in the left bound-state regime
$\tilde{\beta} + 2n + 1 < 0$ whenever $N \neq 0$. -/
theorem scarfLeftEigenfun_ne_zero (αtilde : ℂ) {βtilde : ℝ} {n : ℕ} {N : ℂ} (hN : N ≠ 0)
    (hβ : βtilde + 2 * (n : ℝ) + 1 < 0) :
    scarfLeftEigenfun αtilde βtilde n N ≠ 0 := by
  rw [scarfLeftEigenfun_def, ← Complex.ofReal_neg]
  exact scarfEigenfun_ne_zero (-αtilde) hN (by linarith)

/-- Every left bound-state eigenfunction $\tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^n$
($\tilde{\beta} + 2n + 1 < 0$) belongs to $L^2(\mathbb{R})$ for all
$\tilde{\alpha} \in \mathbb{C}$, $\tilde{\beta} \in \mathbb{R}$, $n \in \mathbb{N}$, and
$N \in \mathbb{C}$. -/
theorem memLp_scarfLeftEigenfun (αtilde : ℂ) {βtilde : ℝ} {n : ℕ} (N : ℂ)
    (hβ : βtilde + 2 * (n : ℝ) + 1 < 0) :
    MemLp (scarfLeftEigenfun αtilde βtilde n N).val 2 volume := by
  rw [scarfLeftEigenfun_def, ← Complex.ofReal_neg]
  exact memLp_scarfEigenfun (-αtilde) N (by linarith)

/-- Iterated real lowering operator $A_{\tilde{\alpha},\tilde{\beta}+2}^- \cdots
A_{\tilde{\alpha},\tilde{\beta}+2n}^-$ generating $\tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^n$
from $\tilde{\psi}_{\tilde{\alpha},\tilde{\beta}+2n}^0$. -/
noncomputable def iteratedRealShiftMinus (αtilde βtilde : ℂ) : ℕ → Module.End ℂ SmoothFun
  | 0 => 1
  | n + 1 => realShiftMinus αtilde (βtilde + 2) * iteratedRealShiftMinus αtilde (βtilde + 2) n

/-- Base case $n = 0$ of `iteratedRealShiftMinus`: the identity operator on `SmoothFun`. -/
@[simp, grind =]
theorem iteratedRealShiftMinus_zero (αtilde βtilde : ℂ) :
    iteratedRealShiftMinus αtilde βtilde 0 = 1 := by
  unfold iteratedRealShiftMinus; rfl

/-- Step recurrence for `iteratedRealShiftMinus`. -/
@[simp, grind =]
theorem iteratedRealShiftMinus_succ (αtilde βtilde : ℂ) (n : ℕ) :
    iteratedRealShiftMinus αtilde βtilde (n + 1) =
      realShiftMinus αtilde (βtilde + 2) * iteratedRealShiftMinus αtilde (βtilde + 2) n := by
  rw [iteratedRealShiftMinus.eq_2]

/-- Left-branch lowering generation:
$A_{\tilde{\alpha},\tilde{\beta}+2}^- \cdots A_{\tilde{\alpha},\tilde{\beta}+2n}^-
\tilde{\psi}_{\tilde{\alpha},\tilde{\beta}+2n}^0 =
(-4)^n n!\, \tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^n$ for all
$\tilde{\alpha}, \tilde{\beta}, N_0 \in \mathbb{C}$ and $n \in \mathbb{N}$. -/
theorem iteratedRealShiftMinus_scarfLeftGroundState (αtilde βtilde : ℂ) (n : ℕ) (N₀ : ℂ) :
    iteratedRealShiftMinus αtilde βtilde n
        (scarfLeftGroundState αtilde (βtilde + 2 * (n : ℂ)) N₀) =
      ((-4 : ℂ) ^ n * (n.factorial : ℂ)) • scarfLeftEigenfun αtilde βtilde n N₀ := by
  induction n generalizing βtilde with
  | zero => simp
  | succ m ih =>
    rw [iteratedRealShiftMinus_succ, mul_apply_eq_comp]
    have harg : βtilde + 2 * ((m + 1 : ℕ) : ℂ) = (βtilde + 2) + 2 * (m : ℂ) := by
      push_cast; ring
    rw [harg, ih (βtilde + 2), map_smul, scarfLeftEigenfun_def]
    have hneg_op : realShiftMinus αtilde (βtilde + 2) = -realShiftPlus (-αtilde) (-βtilde) := by
      refine LinearMap.ext fun f ↦ smoothFun_ext fun x ↦ ?_
      rw [val_realShiftMinus_apply, LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply,
        val_realShiftPlus_apply]
      ring
    rw [hneg_op, LinearMap.neg_apply, show -βtilde = -(βtilde + 2) + 2 by ring]
    rw [realShiftPlus_scarfEigenfun (-αtilde) (-(βtilde + 2)) m N₀,
      show -(βtilde + 2) + 2 = -βtilde by ring, smul_neg, smul_smul, ← neg_smul]
    congr 1; rw [pow_succ, Nat.factorial_succ]; push_cast; ring

/-- Nonvanishing of the iterated lowering proportionality constant $(-4)^n n! \neq 0$ for all
$n \in \mathbb{N}$. -/
theorem iteratedRealShiftMinus_coeff_ne_zero (n : ℕ) :
    (-4 : ℂ) ^ n * (n.factorial : ℂ) ≠ 0 :=
  mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

end Papers.arxiv_2309_06044
