module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Rosenberg, "A Note on Reproducing
   Kernels for Sobolev Spaces", arXiv:2307.08696, https://arxiv.org/abs/2307.08696. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08696.ExplicitKernels

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Formal Counterexamples to Discrepancies in `arXiv:2307.08696v1`

Formal Lean 4 counterexamples on genuine `EuclideanSpace ℝ (Fin n)`, `SobolevRKHS`, and Lebesgue
integral carriers demonstrating the exact numerical and sign discrepancies in `dxi.tex`
(`arXiv:2307.08696v1`, Section 2), paired with the repaired values proved in
`Papers/arxiv_2307_08696/ExplicitKernels.lean`.

## Main declarations

* `Papers.arxiv_2307_08696.erratum1_radial_odd_counterexample`: counterexample at
  `(n, s) = (5, 4)` to the Case I radial integral formula (`dxi.tex` line 453), where the true
  integral is `1 / 12` and the paper's formula evaluates to `3 / 4`.
* `Papers.arxiv_2307_08696.erratum2_offdiag_counterexample` and
  `Papers.arxiv_2307_08696.erratum2_diag_counterexample`: counterexamples on
  `EuclideanSpace ℝ (Fin 3)` (`s = 2` off-diagonal and `s = 3` diagonal) to the Case I kernel
  formulas (`dxi.tex` Eq. (3), lines 470–474, and line 480).
* `Papers.arxiv_2307_08696.erratum3_radial_even_counterexample`: counterexample at
  `(n, s) = (2, 3)` to the Case II radial Beta formula (`dxi.tex` line 520), where the true
  integral is `1` and the paper's formula evaluates to `π / 4`.
* `Papers.arxiv_2307_08696.erratum4_half_order_even_counterexample`: counterexample on
  `EuclideanSpace ℝ (Fin 4)` at `s = 7` (`H_{7/2}(ℝ^4)`) to the Case II half-order kernel formula
  (`dxi.tex` Eq. (4), lines 563–570).
* `Papers.arxiv_2307_08696.erratum5_caseI_add_three_counterexample` and
  `Papers.arxiv_2307_08696.erratum5_caseII_add_three_counterexamples`: counterexamples to the
  `s = n + 3` specializations (`dxi.tex` Eq. (5), lines 588–605, and Eq. (6), lines 609–616),
  including the negative kernel value at `n = 6`.

## Source correspondence

* `dxi.tex` (`arXiv:2307.08696v1`, Section 2, lines 418–616).
* See `README.md#formalization-notes` for detailed mathematical explanations of each item.
-/

public section

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace Nat Real

namespace Papers.arxiv_2307_08696

private lemma pi_ne_zero' : π ≠ 0 := pi_ne_zero

private lemma pi_gt_three : (3 : ℝ) < π := Real.pi_gt_three

/-- Paper's stated Case I radial integral (`dxi.tex` line 453) for odd `n` and integer `s`. -/
def paperCaseIRadialIntegral (n s : ℕ) : ℝ :=
  (1 / ((2 * s - n + 1 : ℕ) : ℝ)) *
    ((((2 * s - 2)‼ : ℕ) : ℝ) * (((n - 3)‼ : ℕ) : ℝ)) /
    ((2 : ℝ) ^ (n - 3) * (((2 * s - n + 1)‼ : ℕ) : ℝ))

/-- **Erratum 1 counterexample (`dxi.tex` line 453)**: for `n = 5` (odd) and `s = 4`, the true
radial integral `∫_0^∞ (1 + r²)^(-4) r^3 dr` equals `1 / 12`, whereas `paperCaseIRadialIntegral 5 4`
evaluates to `3 / 4`. -/
theorem erratum1_radial_odd_counterexample :
    (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-(4 : ℝ)) * r ^ (5 - 2)) = 1 / 12 ∧
      paperCaseIRadialIntegral 5 4 = 3 / 4 ∧
      (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-(4 : ℝ)) * r ^ (5 - 2)) ≠
        paperCaseIRadialIntegral 5 4 := by
  have htrue : (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-(4 : ℝ)) * r ^ (5 - 2)) = 1 / 12 := by
    have hint := radial_integral_odd_dim_nat (by decide : Odd 5) (by decide : 3 ≤ 5)
      (by decide : (5 + 1) / 2 ≤ 4)
    rw [show -((4 : ℕ) : ℝ) = -(4 : ℝ) by norm_num] at hint
    rw [hint]
    norm_num [Nat.factorial]
  have hpaper : paperCaseIRadialIntegral 5 4 = 3 / 4 := by
    norm_num [paperCaseIRadialIntegral, Nat.doubleFactorial]
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  norm_num

/-- Paper's stated Case I off-diagonal kernel (`dxi.tex` Eq. (3), lines 470–474) for odd `n`,
integer `s`, and distance `r > 0`. -/
def paperCaseIKernelOffDiag (n s : ℕ) (r : ℝ) : ℝ :=
  let A := s - (n - 1) / 2
  (1 / π ^ (((n + 1 : ℕ) : ℝ) / 2)) *
    (Real.exp (-r) * r ^ (A - 1) / (2 ^ A * ((A - 1)! : ℝ)) *
      halfIntegerBesselPoly (A - 1) r) *
    (1 / ((2 * s - n + 1 : ℕ) : ℝ)) *
    ((((2 * s - 2)‼ : ℕ) : ℝ) * (((n - 3)‼ : ℕ) : ℝ)) /
    ((2 : ℝ) ^ (2 * n - 4) * (((2 * s - n + 1)‼ : ℕ) : ℝ)) *
    (1 / ((((n - 3) / 2)! : ℝ)))

/-- Paper's stated Case I diagonal kernel (`dxi.tex` line 480) for odd `n` and integer `s`. -/
def paperCaseIKernelDiag (n s : ℕ) : ℝ :=
  (1 / π ^ (((n + 1 : ℕ) : ℝ) / 2)) *
    (Nat.choose (2 * s - n - 1) ((2 * s - n - 1) / 2) : ℝ) *
    (2 : ℝ) ^ (-(2 * (s : ℝ) - (n : ℝ))) *
    (1 / ((2 * s - n + 1 : ℕ) : ℝ)) *
    ((((2 * s - 2)‼ : ℕ) : ℝ) * (((n - 3)‼ : ℕ) : ℝ)) /
    ((2 : ℝ) ^ (2 * n - 4) * (((2 * s - n + 1)‼ : ℕ) : ℝ)) *
    (1 / ((((n - 3) / 2)! : ℝ)))

/-- **Erratum 2a counterexample (`dxi.tex` Eq. (3), lines 470–474)**: on
`EuclideanSpace ℝ (Fin 3)` (`n = 3` odd, `s = 2`) at `x = 0` and `y = EuclideanSpace.single 0 1`
(`‖x - y‖ = 1`), the true reproducing kernel equals `exp (-1) / (8 * π)`, whereas
`paperCaseIKernelOffDiag 3 2 1` evaluates to `exp (-1) / (16 * π^2)`. -/
theorem erratum2_offdiag_counterexample :
    let E := EuclideanSpace ℝ (Fin 3)
    let hs : (Module.finrank ℝ E : ℝ) / 2 < ((2 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_num
    let x : E := 0
    let y : E := EuclideanSpace.single 0 (1 : ℝ)
    reproducingKernel E hs x y = Real.exp (-1) / (8 * π) ∧
      paperCaseIKernelOffDiag 3 2 ‖x - y‖ = Real.exp (-1) / (16 * π ^ 2) ∧
      reproducingKernel E hs x y ≠ paperCaseIKernelOffDiag 3 2 ‖x - y‖ := by
  intro E hs x y
  have hxy : x ≠ y := by
    intro h
    have h0 := congrArg (fun z : E ↦ z 0) h
    simp [x, y] at h0
  have hnorm : ‖x - y‖ = 1 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_eq]
    simp [y]
  have htrue : reproducingKernel E hs x y = Real.exp (-1) / (8 * π) := by
    rw [reproducingKernel_odd_dim_nat_of_ne (by decide : Odd 3) (by decide : 3 ≤ 3)
      (by decide : (3 + 1) / 2 ≤ 2) hxy, hnorm]
    norm_num [Nat.factorial]
  have hpaper : paperCaseIKernelOffDiag 3 2 ‖x - y‖ = Real.exp (-1) / (16 * π ^ 2) := by
    rw [hnorm]
    dsimp [paperCaseIKernelOffDiag]
    norm_num [Nat.factorial, Nat.doubleFactorial]
    ring
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  intro heq
  have hexp : Real.exp (-1) ≠ 0 := (Real.exp_pos (-1)).ne'
  have hpi : π ≠ 0 := pi_ne_zero'
  have hpi2 : π = 1 / 2 := by
    field_simp [hexp, hpi] at heq
    linarith [heq]
  linarith [pi_gt_three]

/-- **Erratum 2b counterexample (`dxi.tex` line 480)**: on `EuclideanSpace ℝ (Fin 3)` (`n = 3` odd,
`s = 3`), the true diagonal kernel equals `1 / (32 * π)`, whereas `paperCaseIKernelDiag 3 3`
evaluates to `1 / (64 * π^2)`. -/
theorem erratum2_diag_counterexample :
    let E := EuclideanSpace ℝ (Fin 3)
    let hs : (Module.finrank ℝ E : ℝ) / 2 < ((3 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_num
    let x : E := 0
    reproducingKernel E hs x x = 1 / (32 * π) ∧
      paperCaseIKernelDiag 3 3 = 1 / (64 * π ^ 2) ∧
      reproducingKernel E hs x x ≠ paperCaseIKernelDiag 3 3 := by
  intro E hs x
  have htrue : reproducingKernel E hs x x = 1 / (32 * π) := by
    rw [reproducingKernel_odd_dim_nat_self (by decide : Odd 3) (by decide : 3 ≤ 3)
      (by decide : (3 + 1) / 2 ≤ 3) x]
    norm_num [Nat.choose, Nat.factorial]
    ring
  have hpaper : paperCaseIKernelDiag 3 3 = 1 / (64 * π ^ 2) := by
    dsimp [paperCaseIKernelDiag]
    norm_num [Nat.choose, Nat.factorial, Nat.doubleFactorial,
      show -(2 * (3 : ℝ) - 3) = -((3 : ℕ) : ℝ) by norm_num]
    ring
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  intro heq
  have hpi : π ≠ 0 := pi_ne_zero'
  have hpi2 : π = 1 / 2 := by
    field_simp [hpi] at heq
    linarith [heq]
  linarith [pi_gt_three]

/-- Paper's stated Case II radial Beta integral (`dxi.tex` line 520) for even `n ≥ 2` and `s`. -/
def paperCaseIIRadialIntegral (n s : ℕ) : ℝ :=
  (√π * Real.Gamma ((s : ℝ) - ((n + 1 : ℕ) : ℝ) / 2) /
      Real.Gamma ((s : ℝ) - (n : ℝ) / 2 + 1)) *
    ((∏ j ∈ Finset.range (n / 2 - 1), ((s : ℝ) - (2 * (j : ℝ) + 1))) *
      (((n - 3)‼ : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2 - 1))

/-- **Erratum 3 counterexample (`dxi.tex` line 520)**: for `n = 2` (even) and `s = 3`, the true
radial integral `∫_0^∞ (1 + r²)^(-3/2) dr` equals `1`, whereas `paperCaseIIRadialIntegral 2 3`
evaluates to `π / 4`. -/
theorem erratum3_radial_even_counterexample :
    (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-(3 : ℝ) / 2) * r ^ (2 - 2)) = 1 ∧
      paperCaseIIRadialIntegral 2 3 = π / 4 ∧
      (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-(3 : ℝ) / 2) * r ^ (2 - 2)) ≠
        paperCaseIIRadialIntegral 2 3 := by
  have htrue : (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-(3 : ℝ) / 2) * r ^ (2 - 2)) = 1 := by
    have hint := radial_integral_even_dim_half_order (by decide : Even 2) (by decide : 2 ≤ 2)
      (by decide : Odd 3) (by decide : 2 + 1 ≤ 3)
    rw [show -((3 : ℕ) : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num] at hint
    rw [hint]
    norm_num [Nat.factorial]
  have hpaper : paperCaseIIRadialIntegral 2 3 = π / 4 := by
    dsimp [paperCaseIIRadialIntegral]
    norm_num [Nat.doubleFactorial]
    rw [show (3 / 2 : ℝ) = ((1 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.Gamma_nat_add_half 1]
    norm_num
    ring_nf
    rw [Real.sq_sqrt pi_pos.le]
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  linarith [Real.pi_lt_four]

/-- Paper's stated Case II half-order constant `C_{s, n}` (`dxi.tex` Eq. (4), line 563) for even
`n ≥ 4` and odd `s ≥ n + 3`. -/
def paperCaseIIHalfOrderConst (n s : ℕ) : ℝ :=
  ((2 : ℝ) ^ (((s + 5 : ℕ) : ℝ) / 2) *
      ((((((s - n + 3) / 2)! : ℕ) : ℝ)) ^ 2) *
      (∏ j ∈ Finset.range (n / 2 - 1), ((s : ℝ) / 2 - (2 * (j : ℝ) + 1))) *
      (((n - 1)! : ℝ))) /
    (π ^ ((n : ℝ) / 2 + 1) * (((s - n + 3)! : ℝ)) *
      ((((s - n - 1) / 2)! : ℝ)) * (((2 * n - 2)! : ℝ)))

/-- **Erratum 4 counterexample (`dxi.tex` Eq. (4), lines 563–570)**: on
`EuclideanSpace ℝ (Fin 4)` (`n = 4` even) at `s = 7` (`H_{7/2}(ℝ^4)`), the true diagonal value
`d_x(x)` equals `1 / (60 * π^2)`, whereas `paperCaseIIHalfOrderConst 4 7` evaluates to
`1 / (15 * π^3)`. -/
theorem erratum4_half_order_even_counterexample :
    let E := EuclideanSpace ℝ (Fin 4)
    let hs : (Module.finrank ℝ E : ℝ) < ((7 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_num
    let x : E := 0
    halfOrderReproducingKernel E hs x x = 1 / (60 * π ^ 2) ∧
      paperCaseIIHalfOrderConst 4 7 = 1 / (15 * π ^ 3) ∧
      halfOrderReproducingKernel E hs x x ≠ paperCaseIIHalfOrderConst 4 7 := by
  intro E hs x
  have htrue : halfOrderReproducingKernel E hs x x = 1 / (60 * π ^ 2) := by
    rw [halfOrderReproducingKernel_even_dim (by decide : Even 4) (by decide : 2 ≤ 4)
      (by decide : Odd 7) (by decide : 4 + 1 ≤ 7) x x]
    norm_num [Nat.factorial]
    ring
  have hpaper : paperCaseIIHalfOrderConst 4 7 = 1 / (15 * π ^ 3) := by
    dsimp [paperCaseIIHalfOrderConst]
    norm_num [Nat.factorial]
    ring
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  intro heq
  have hpi : π ≠ 0 := pi_ne_zero'
  have hpi4 : π = 4 := by
    field_simp [hpi] at heq
    linarith [heq]
  linarith [Real.pi_lt_four]

/-- Paper's stated Case I constant `C_n` for `s = n + 3` (`dxi.tex` Eq. (5), line 603). -/
def paperCaseIConstAddThree (n : ℕ) : ℝ :=
  (1 / π ^ (((n + 1 : ℕ) : ℝ) / 2)) * ((((n - 1)! : ℝ)) / (2 : ℝ) ^ (n + 4))

/-- **Erratum 5a counterexample (`dxi.tex` Eq. (5), lines 588–605)**: for `n = 3` (odd),
`paperCaseIConstAddThree 3` equals `1 / (64 * π^2)`, which disagrees both with
`H_{3 + 3}(ℝ^3) = H_6(ℝ^3)` (where `d_x(x) = 7 / (1024 * π)`) and with `H_3(ℝ^3)` (the `A = 2`
space, where `d_x(x) = 1 / (32 * π)`). -/
theorem erratum5_caseI_add_three_counterexample :
    let E := EuclideanSpace ℝ (Fin 3)
    let hs6 : (Module.finrank ℝ E : ℝ) / 2 < ((6 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_num
    let hs3 : (Module.finrank ℝ E : ℝ) / 2 < ((3 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_num
    let x : E := 0
    reproducingKernel E hs6 x x = 7 / (1024 * π) ∧
      reproducingKernel E hs3 x x = 1 / (32 * π) ∧
      paperCaseIConstAddThree 3 = 1 / (64 * π ^ 2) ∧
      reproducingKernel E hs6 x x ≠ paperCaseIConstAddThree 3 ∧
      reproducingKernel E hs3 x x ≠ paperCaseIConstAddThree 3 := by
  intro E hs6 hs3 x
  have h6 : reproducingKernel E hs6 x x = 7 / (1024 * π) := by
    rw [reproducingKernel_odd_dim_add_three (by decide : Odd 3) (by decide : 3 ≤ 3) x x]
    norm_num [Nat.factorial]
    ring
  have h3 : reproducingKernel E hs3 x x = 1 / (32 * π) := by
    rw [reproducingKernel_odd_dim_half_add_three (by decide : Odd 3) (by decide : 3 ≤ 3) x x]
    norm_num [Nat.factorial]
    ring
  have hp : paperCaseIConstAddThree 3 = 1 / (64 * π ^ 2) := by
    dsimp [paperCaseIConstAddThree]
    norm_num [Nat.factorial]
  refine ⟨h6, h3, hp, ?_, ?_⟩
  · rw [h6, hp]
    intro heq
    have hpi : π ≠ 0 := pi_ne_zero'
    have hpi_val : π = 16 / 7 := by
      field_simp [hpi] at heq
      linarith [heq]
    linarith [pi_gt_three]
  · rw [h3, hp]
    intro heq
    have hpi : π ≠ 0 := pi_ne_zero'
    have hpi_val : π = 1 / 2 := by
      field_simp [hpi] at heq
      linarith [heq]
    linarith [pi_gt_three]

/-- Paper's stated Case II constant for `s = n + 3` (`dxi.tex` Eq. (6), line 613) at `n = 4`
(`H_{7/2}(ℝ^4)`). -/
def paperCaseIIConstAddThreeDim4 : ℝ :=
  (2 ^ (4 / 2 + 5) * ((3! : ℝ) ^ 2) * ((4 + 1 : ℝ) / 2) * ((4 - 1)! : ℝ)) /
    (π ^ (4 / 2 + 1) * (6! : ℝ) * ((2 * 4 - 2)! : ℝ))

/-- Paper's stated Case II constant for `s = n + 3` (`dxi.tex` Eq. (6), line 613) at `n = 6`
(`H_{9/2}(ℝ^6)`), including the printed factor `(n - 7) / 2 = -1 / 2`. -/
def paperCaseIIConstAddThreeDim6Printed : ℝ :=
  (2 ^ (6 / 2 + 5) * ((3! : ℝ) ^ 2) *
      (((6 + 1 : ℝ) / 2) * ((6 - 3 : ℝ) / 2) * ((6 - 7 : ℝ) / 2)) * ((6 - 1)! : ℝ)) /
    (π ^ (6 / 2 + 1) * (6! : ℝ) * ((2 * 6 - 2)! : ℝ))

/-- **Erratum 5b counterexamples (`dxi.tex` Eq. (6), lines 609–616)**:
1. For `n = 4` (`H_{7/2}(ℝ^4)`), the true diagonal kernel equals `1 / (60 * π^2)` whereas
   `paperCaseIIConstAddThreeDim4` evaluates to `2 / (15 * π^3)`.
2. For `n = 6` (`H_{9/2}(ℝ^6)`), the true diagonal kernel equals `1 / (840 * π^3) > 0` whereas
   the printed factor `(n - 7) / 2 = -1 / 2` in Eq. (6) makes
   `paperCaseIIConstAddThreeDim6Printed = -1 / (900 * π^4) < 0`. -/
theorem erratum5_caseII_add_three_counterexamples :
    let E4 := EuclideanSpace ℝ (Fin 4)
    let hs4 : (Module.finrank ℝ E4 : ℝ) < ((7 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_num
    let E6 := EuclideanSpace ℝ (Fin 6)
    let hs6 : (Module.finrank ℝ E6 : ℝ) < ((9 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_num
    halfOrderReproducingKernel E4 hs4 (0 : E4) (0 : E4) = 1 / (60 * π ^ 2) ∧
      paperCaseIIConstAddThreeDim4 = 2 / (15 * π ^ 3) ∧
      halfOrderReproducingKernel E4 hs4 (0 : E4) (0 : E4) ≠ paperCaseIIConstAddThreeDim4 ∧
      halfOrderReproducingKernel E6 hs6 (0 : E6) (0 : E6) = 1 / (840 * π ^ 3) ∧
      paperCaseIIConstAddThreeDim6Printed = -1 / (900 * π ^ 4) ∧
      paperCaseIIConstAddThreeDim6Printed < 0 ∧
      0 < halfOrderReproducingKernel E6 hs6 (0 : E6) (0 : E6) := by
  intro E4 hs4 E6 hs6
  have h4 : halfOrderReproducingKernel E4 hs4 (0 : E4) (0 : E4) = 1 / (60 * π ^ 2) := by
    rw [halfOrderReproducingKernel_even_dim_add_three (by decide : Even 4) (by decide : 2 ≤ 4)
      (0 : E4) (0 : E4)]
    norm_num [Nat.factorial]
    ring
  have hp4 : paperCaseIIConstAddThreeDim4 = 2 / (15 * π ^ 3) := by
    dsimp [paperCaseIIConstAddThreeDim4]
    norm_num [Nat.factorial]
    field_simp
    norm_num
  have hne4 : halfOrderReproducingKernel E4 hs4 (0 : E4) (0 : E4) ≠
      paperCaseIIConstAddThreeDim4 := by
    rw [h4, hp4]
    intro heq
    have hpi : π ≠ 0 := pi_ne_zero'
    have hpi8 : π = 8 := by
      field_simp [hpi] at heq
      linarith [heq]
    linarith [Real.pi_lt_four]
  have h6 : halfOrderReproducingKernel E6 hs6 (0 : E6) (0 : E6) = 1 / (840 * π ^ 3) := by
    rw [halfOrderReproducingKernel_even_dim_add_three (by decide : Even 6) (by decide : 2 ≤ 6)
      (0 : E6) (0 : E6)]
    norm_num [Nat.factorial]
    ring
  have hp6 : paperCaseIIConstAddThreeDim6Printed = -1 / (900 * π ^ 4) := by
    dsimp [paperCaseIIConstAddThreeDim6Printed]
    norm_num [Nat.factorial]
    field_simp
    norm_num
  have hp6_neg : paperCaseIIConstAddThreeDim6Printed < 0 := by
    rw [hp6]
    have hpi4 : 0 < π ^ 4 := pow_pos pi_pos 4
    linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0)
      (by positivity : 0 < 900 * π ^ 4)]
  have h6_pos : 0 < halfOrderReproducingKernel E6 hs6 (0 : E6) (0 : E6) := by
    rw [h6]
    positivity
  exact ⟨h4, hp4, hne4, h6, hp6, hp6_neg, h6_pos⟩

end Papers.arxiv_2307_08696

end
