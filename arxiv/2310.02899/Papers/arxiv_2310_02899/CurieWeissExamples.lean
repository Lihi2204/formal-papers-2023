module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v1),
   https://arxiv.org/abs/2310.02899v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.LorentzianEntropy
public import Papers.arxiv_2310_02899.TiltingTaylor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Curie–Weiss Tilting Function Examples

Analytic derivative identities, literal source counterexamples, and global-maximizer
classifications for the Curie–Weiss tilting function `ψ^g` with non-vanishing external field
(`ex:CW non-vanishing`) and vanishing external field (`ex:CW vanishing`) in `arXiv:2310.02899v1`,
proved under standard Lean axioms.

## Main declarations

- Interaction potentials: `cwExternalField`, `cwZeroField`, and their regularity lemmas.
- Non-vanishing field (`ex:CW non-vanishing`): `deriv_tiltingFn_cwExternalField`,
  `iteratedDeriv_three_tiltingFn_cwExternalField`,
  `iteratedDeriv_three_tiltingFn_cwExternalField_neg`,
  `cwExternalField_literal_476_counterexample`,
  `cwExternalField_literal_482_counterexample`,
  `existsUnique_globalMaxima_cwExternalField`,
  `exists_eq_singleton_globalMaxima_cwExternalField`.
- Vanishing field (`ex:CW vanishing`): `deriv_tiltingFn_cwZeroField`,
  `deriv_tiltingFn_cwZeroField_zero`, `iteratedDeriv_two_tiltingFn_cwZeroField`,
  `iteratedDeriv_two_tiltingFn_cwZeroField_zero`, `globalMaxima_cwZeroField_of_le`,
  `globalMaxima_cwZeroField_of_gt`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v1`):

- `ex:CW non-vanishing` (`main.tex:470-483`): `cwExternalField`,
  `deriv_tiltingFn_cwExternalField`, `iteratedDeriv_three_tiltingFn_cwExternalField`,
  `iteratedDeriv_three_tiltingFn_cwExternalField_neg`,
  `existsUnique_globalMaxima_cwExternalField`.
- `ex:CW vanishing` (`main.tex:505-518`): `cwZeroField`, `deriv_tiltingFn_cwZeroField`,
  `iteratedDeriv_two_tiltingFn_cwZeroField`, `globalMaxima_cwZeroField_of_le`,
  `globalMaxima_cwZeroField_of_gt`.

## Formalization Notes

- At `main.tex:476`, the denominator of `∂^3[ψ^g](m)` prints `(1 - m^2)^{5/3}` instead of
  `(1 - m^2)^{5/2}` (`cwExternalField_literal_476_counterexample`, repaired in
  `iteratedDeriv_three_tiltingFn_cwExternalField`).
- At `main.tex:482`, the conclusion from the third-derivative sign prints `∂[ψ^g](m) < 0` on
  `(0, 1]` instead of `∂^3[ψ^g](m) < 0` on `(0, 1)`
  (`cwExternalField_literal_482_counterexample`, repaired in
  `iteratedDeriv_three_tiltingFn_cwExternalField_neg`).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2310_02899

/-! ### Curie–Weiss Interaction Potentials and Regularity -/

section PotentialDefs

/-- Curie–Weiss interaction potential with external field `g(m) = (β J / 2) m² + β h m`
(`main.tex:470`). -/
noncomputable def cwExternalField (β J h m : ℝ) : ℝ :=
  (β * J / 2) * m ^ 2 + β * h * m

/-- Definitional expansion of `cwExternalField`. -/
theorem cwExternalField_def (β J h : ℝ) :
    cwExternalField β J h = fun m : ℝ ↦ (β * J / 2) * m ^ 2 + β * h * m := by rfl

/-- Pointwise evaluation of `cwExternalField`. -/
@[simp]
theorem cwExternalField_apply (β J h m : ℝ) :
    cwExternalField β J h m = (β * J / 2) * m ^ 2 + β * h * m := by rfl

/-- Smoothness of `cwExternalField β J h`. -/
theorem contDiff_cwExternalField (β J h : ℝ) : ContDiff ℝ ∞ (cwExternalField β J h) := by
  rw [cwExternalField_def]
  exact (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)

/-- Continuity of `cwExternalField β J h` on `[-1, 1]`. -/
theorem continuousOn_cwExternalField (β J h : ℝ) :
    ContinuousOn (cwExternalField β J h) (Icc (-1 : ℝ) 1) :=
  (contDiff_cwExternalField β J h).continuous.continuousOn

/-- Curie–Weiss interaction potential without external field `g(m) = (β J / 2) m²`
(`main.tex:505`). -/
noncomputable def cwZeroField (β J m : ℝ) : ℝ :=
  (β * J / 2) * m ^ 2

/-- Definitional expansion of `cwZeroField`. -/
theorem cwZeroField_def (β J : ℝ) :
    cwZeroField β J = fun m : ℝ ↦ (β * J / 2) * m ^ 2 := by rfl

/-- Pointwise evaluation of `cwZeroField`. -/
@[simp]
theorem cwZeroField_apply (β J m : ℝ) :
    cwZeroField β J m = (β * J / 2) * m ^ 2 := by rfl

/-- Evenness of `cwZeroField`. -/
theorem cwZeroField_neg (β J m : ℝ) : cwZeroField β J (-m) = cwZeroField β J m := by
  simp [cwZeroField_apply]

/-- Smoothness of `cwZeroField β J`. -/
theorem contDiff_cwZeroField (β J : ℝ) : ContDiff ℝ ∞ (cwZeroField β J) := by
  rw [cwZeroField_def]
  exact contDiff_const.mul (contDiff_id.pow 2)

/-- Continuity of `cwZeroField β J` on `[-1, 1]`. -/
theorem continuousOn_cwZeroField (β J : ℝ) :
    ContinuousOn (cwZeroField β J) (Icc (-1 : ℝ) 1) :=
  (contDiff_cwZeroField β J).continuous.continuousOn

private lemma cwExternalField_zero (β J : ℝ) : cwExternalField β J 0 = cwZeroField β J := by
  funext m
  simp [cwExternalField_apply, cwZeroField_apply]

end PotentialDefs

/-! ### Entropy Simplifications and Analytic Derivatives on `(-1, 1)` -/

section EntropyDerivatives

private lemma one_sub_sq_pos {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - m ^ 2 := by
  nlinarith [hm.1, hm.2]

private lemma sqrt_one_sub_sq_pos {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.sqrt (1 - m ^ 2) :=
  Real.sqrt_pos.mpr (one_sub_sq_pos hm)

private lemma mem_domainAClosureNZ_one_of_mem_Icc {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    (m, (1 : ℝ)) ∈ domainAClosureNZ :=
  mem_domainAClosureNZ_iff.mpr ⟨zero_lt_one, abs_le.mpr hm⟩

private lemma tiltingFn_eq_add_limitEntropy (g : ℝ → ℝ) (m : ℝ) :
    tiltingFn g m = g m + limitEntropy m 1 := by
  rw [tiltingFn_def, limitEntropy_apply, add_assoc]

private lemma tiltingFn_eq_log_one_add_sqrt (g : ℝ → ℝ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    tiltingFn g m = g m + 1 + Real.log (1 + Real.sqrt (1 - m ^ 2)) := by
  rw [tiltingFn_eq_add_limitEntropy,
    limitEntropy_eq_add_sqrt_sub_sq (mem_domainAClosureNZ_one_of_mem_Icc hm)]
  norm_num [add_assoc]

private lemma continuousOn_tiltingFn_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    ContinuousOn (tiltingFn g) (Icc (-1 : ℝ) 1) := by
  have heq : EqOn (tiltingFn g) (fun m : ℝ ↦ g m + limitEntropy m 1) (Icc (-1 : ℝ) 1) :=
    fun m _ ↦ tiltingFn_eq_add_limitEntropy g m
  refine ContinuousOn.congr ?_ heq
  have hcomp : ContinuousOn (fun m : ℝ ↦ limitEntropy m 1) (Icc (-1 : ℝ) 1) :=
    continuousOn_limitEntropy.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hm ↦ mem_domainAClosureNZ_one_of_mem_Icc hm
  exact hg.add hcomp

private lemma sqrt_pow_eq_rpow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    Real.sqrt a ^ k = a ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  ring_nf

private lemma hasDerivAt_sqrt_one_sub_sq {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (-m / Real.sqrt (1 - m ^ 2)) m := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - 2 * m ^ (2 - 1)) m :=
    (hasDerivAt_const m (1 : ℝ)).sub (hasDerivAt_pow 2 m)
  convert hsub.sqrt (one_sub_sq_pos hm).ne' using 1
  field_simp [(sqrt_one_sub_sq_pos hm).ne']
  ring

private lemma hasDerivAt_log_one_add_sqrt {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.sqrt (1 - x ^ 2)))
      (-(m / (Real.sqrt (1 - m ^ 2) * (1 + Real.sqrt (1 - m ^ 2))))) m := by
  have hr := sqrt_one_sub_sq_pos hm
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.sqrt (1 - x ^ 2))
      (-m / Real.sqrt (1 - m ^ 2)) m :=
    (hasDerivAt_sqrt_one_sub_sq hm).const_add 1
  convert h1.log (by positivity) using 1
  field_simp [hr.ne', (by positivity : (1 : ℝ) + Real.sqrt (1 - m ^ 2) ≠ 0)]

private lemma hasDerivAt_inv_sqrt_mul_one_add {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ 1 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2))))
      (m * (2 * Real.sqrt (1 - m ^ 2) + 1) /
        ((Real.sqrt (1 - m ^ 2) + 1) ^ 2 * Real.sqrt (1 - m ^ 2) ^ 3)) m := by
  have hr := sqrt_one_sub_sq_pos hm
  have hr1 : 0 < 1 + Real.sqrt (1 - m ^ 2) := by positivity
  have hr1' : 0 < Real.sqrt (1 - m ^ 2) + 1 := by positivity
  have hden : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))
      ((-m / Real.sqrt (1 - m ^ 2)) * (1 + Real.sqrt (1 - m ^ 2)) +
        Real.sqrt (1 - m ^ 2) * (-m / Real.sqrt (1 - m ^ 2))) m :=
    (hasDerivAt_sqrt_one_sub_sq hm).mul ((hasDerivAt_sqrt_one_sub_sq hm).const_add 1)
  convert (hasDerivAt_const m (1 : ℝ)).div hden (mul_pos hr hr1).ne' using 1
  field_simp [hr.ne', hr1.ne', hr1'.ne']
  ring

private lemma hasDerivAt_cwExternalField (β J h m : ℝ) :
    HasDerivAt (cwExternalField β J h) (β * J * m + β * h) m := by
  rw [cwExternalField_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ (β * J / 2) * x ^ 2) ((β * J / 2) * (2 * m ^ (2 - 1))) m :=
    (hasDerivAt_pow 2 m).const_mul (β * J / 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ β * h * x) (β * h * 1) m :=
    (hasDerivAt_id m).const_mul (β * h)
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_tiltingFn_cwExternalField (β J h : ℝ) {m : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (tiltingFn (cwExternalField β J h))
      (β * J * m + β * h - m / (Real.sqrt (1 - m ^ 2) * (1 + Real.sqrt (1 - m ^ 2)))) m := by
  have hev : tiltingFn (cwExternalField β J h) =ᶠ[𝓝 m]
      fun x : ℝ ↦ cwExternalField β J h x + 1 + Real.log (1 + Real.sqrt (1 - x ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx
    exact tiltingFn_eq_log_one_add_sqrt (cwExternalField β J h) (Ioo_subset_Icc_self hx)
  have hd : HasDerivAt
      (fun x : ℝ ↦ cwExternalField β J h x + 1 + Real.log (1 + Real.sqrt (1 - x ^ 2)))
      (β * J * m + β * h +
        -(m / (Real.sqrt (1 - m ^ 2) * (1 + Real.sqrt (1 - m ^ 2))))) m :=
    ((hasDerivAt_cwExternalField β J h m).add_const 1).add (hasDerivAt_log_one_add_sqrt hm)
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- First derivative of `ψ^g` for the Curie–Weiss external-field potential (`main.tex:472`). -/
theorem deriv_tiltingFn_cwExternalField (β J h : ℝ) {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    deriv (tiltingFn (cwExternalField β J h)) m =
      β * J * m + β * h - m / (Real.sqrt (1 - m ^ 2) * (1 + Real.sqrt (1 - m ^ 2))) :=
  (hasDerivAt_tiltingFn_cwExternalField β J h hm).deriv

private lemma hasDerivAt_deriv_cwExternalField (β J h : ℝ) {m : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (tiltingFn (cwExternalField β J h)))
      (β * J - 1 / (Real.sqrt (1 - m ^ 2) * (1 + Real.sqrt (1 - m ^ 2))) -
        m ^ 2 * (2 * Real.sqrt (1 - m ^ 2) + 1) /
          ((Real.sqrt (1 - m ^ 2) + 1) ^ 2 * Real.sqrt (1 - m ^ 2) ^ 3)) m := by
  have hev : deriv (tiltingFn (cwExternalField β J h)) =ᶠ[𝓝 m]
      fun x : ℝ ↦ β * J * x + β * h -
        x * (1 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx
    rw [deriv_tiltingFn_cwExternalField β J h hx]
    ring
  have hlin : HasDerivAt (fun x : ℝ ↦ β * J * x + β * h) (β * J * 1) m :=
    ((hasDerivAt_id m).const_mul (β * J)).add_const (β * h)
  have hprod : HasDerivAt
      (fun x : ℝ ↦ x * (1 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))))
      (1 * (1 / (Real.sqrt (1 - m ^ 2) * (1 + Real.sqrt (1 - m ^ 2)))) +
        m * (m * (2 * Real.sqrt (1 - m ^ 2) + 1) /
          ((Real.sqrt (1 - m ^ 2) + 1) ^ 2 * Real.sqrt (1 - m ^ 2) ^ 3))) m :=
    (hasDerivAt_id m).mul (hasDerivAt_inv_sqrt_mul_one_add hm)
  exact ((hlin.sub hprod).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma iteratedDeriv_two_tiltingFn_cwExternalField_aux (β J h : ℝ) {m : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv 2 (tiltingFn (cwExternalField β J h)) m =
      β * J - (1 + Real.sqrt (1 - m ^ 2) + m ^ 2 * Real.sqrt (1 - m ^ 2)) /
        (Real.sqrt (1 - m ^ 2) ^ 3 * (1 + Real.sqrt (1 - m ^ 2)) ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_cwExternalField β J h hm).deriv]
  have hr := sqrt_one_sub_sq_pos hm
  have hr1 : 0 < 1 + Real.sqrt (1 - m ^ 2) := by positivity
  have hr1' : 0 < Real.sqrt (1 - m ^ 2) + 1 := by positivity
  have hsq : Real.sqrt (1 - m ^ 2) ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (one_sub_sq_pos hm).le
  set r := Real.sqrt (1 - m ^ 2)
  have hm2 : m ^ 2 = 1 - r ^ 2 := by linarith
  field_simp [hr.ne', hr1.ne', hr1'.ne']
  rw [hm2]
  ring

private lemma hasDerivAt_iteratedDeriv_two_cwExternalField (β J h : ℝ) {m : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (iteratedDeriv 2 (tiltingFn (cwExternalField β J h)))
      ((2 * m ^ 5 + 4 * m ^ 3 - 9 * m * (Real.sqrt (1 - m ^ 2) + 1)) /
        ((Real.sqrt (1 - m ^ 2) + 1) ^ 3 * (1 - m ^ 2) ^ ((5 : ℝ) / 2))) m := by
  have hev : iteratedDeriv 2 (tiltingFn (cwExternalField β J h)) =ᶠ[𝓝 m]
      fun x : ℝ ↦ β * J - (1 + Real.sqrt (1 - x ^ 2) + x ^ 2 * Real.sqrt (1 - x ^ 2)) /
        (Real.sqrt (1 - x ^ 2) ^ 3 * (1 + Real.sqrt (1 - x ^ 2)) ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx
    exact iteratedDeriv_two_tiltingFn_cwExternalField_aux β J h hx
  have hr := sqrt_one_sub_sq_pos hm
  have hr1 : 0 < 1 + Real.sqrt (1 - m ^ 2) := by positivity
  have hr1' : 0 < Real.sqrt (1 - m ^ 2) + 1 := by positivity
  have hsq : Real.sqrt (1 - m ^ 2) ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (one_sub_sq_pos hm).le
  have hnum : HasDerivAt
      (fun x : ℝ ↦ 1 + Real.sqrt (1 - x ^ 2) + x ^ 2 * Real.sqrt (1 - x ^ 2))
      ((-m / Real.sqrt (1 - m ^ 2)) +
        ((2 * m ^ (2 - 1)) * Real.sqrt (1 - m ^ 2) +
          m ^ 2 * (-m / Real.sqrt (1 - m ^ 2)))) m :=
    ((hasDerivAt_sqrt_one_sub_sq hm).const_add 1).add
      ((hasDerivAt_pow 2 m).mul (hasDerivAt_sqrt_one_sub_sq hm))
  have hden : HasDerivAt
      (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) ^ 3 * (1 + Real.sqrt (1 - x ^ 2)) ^ 2)
      ((3 * Real.sqrt (1 - m ^ 2) ^ (3 - 1) * (-m / Real.sqrt (1 - m ^ 2))) *
          (1 + Real.sqrt (1 - m ^ 2)) ^ 2 +
        Real.sqrt (1 - m ^ 2) ^ 3 *
          (2 * (1 + Real.sqrt (1 - m ^ 2)) ^ (2 - 1) * (-m / Real.sqrt (1 - m ^ 2)))) m :=
    ((hasDerivAt_sqrt_one_sub_sq hm).pow 3).mul
      (((hasDerivAt_sqrt_one_sub_sq hm).const_add 1).pow 2)
  have hden_ne : Real.sqrt (1 - m ^ 2) ^ 3 * (1 + Real.sqrt (1 - m ^ 2)) ^ 2 ≠ 0 :=
    (mul_pos (pow_pos hr 3) (pow_pos hr1 2)).ne'
  have hd := ((hasDerivAt_const m (β * J)).sub (hnum.div hden hden_ne)).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  have hr5 : (1 - m ^ 2) ^ ((5 : ℝ) / 2) = Real.sqrt (1 - m ^ 2) ^ 5 := by
    simpa using (sqrt_pow_eq_rpow (one_sub_sq_pos hm).le 5).symm
  rw [hr5]
  set r := Real.sqrt (1 - m ^ 2)
  have hm2 : m ^ 2 = 1 - r ^ 2 := by linarith
  field_simp [hr.ne', hr1.ne', hr1'.ne']
  simp only [Nat.reduceSub, pow_one]
  rw [show m ^ 3 = m * m ^ 2 by ring, hm2]
  ring

/-- Repaired third derivative of `ψ^g` for the Curie–Weiss external-field potential
(exponent `5 / 2` in place of the literal `5 / 3` at `main.tex:476`). -/
theorem iteratedDeriv_three_tiltingFn_cwExternalField (β J h : ℝ) {m : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv 3 (tiltingFn (cwExternalField β J h)) m =
      (2 * m ^ 5 + 4 * m ^ 3 - 9 * m * (Real.sqrt (1 - m ^ 2) + 1)) /
        ((Real.sqrt (1 - m ^ 2) + 1) ^ 3 * (1 - m ^ 2) ^ ((5 : ℝ) / 2)) := by
  rw [iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_cwExternalField β J h hm).deriv

/-- Strict negativity of the third derivative of `ψ^g` on `(0, 1)` (repaired `main.tex:482`). -/
theorem iteratedDeriv_three_tiltingFn_cwExternalField_neg (β J h : ℝ) {m : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 3 (tiltingFn (cwExternalField β J h)) m < 0 := by
  have hm' : m ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hm.1], hm.2⟩
  rw [iteratedDeriv_three_tiltingFn_cwExternalField β J h hm']
  have hden : 0 < (Real.sqrt (1 - m ^ 2) + 1) ^ 3 * (1 - m ^ 2) ^ ((5 : ℝ) / 2) :=
    mul_pos (pow_pos (by positivity) 3) (Real.rpow_pos_of_pos (one_sub_sq_pos hm') _)
  refine div_neg_of_neg_of_pos ?_ hden
  have hm0 : 0 < m := hm.1
  have hm1 : m < 1 := hm.2
  have hm2 : m ^ 2 < 1 := by nlinarith
  have hm4 : m ^ 4 < 1 := by nlinarith
  have hsr : 0 ≤ Real.sqrt (1 - m ^ 2) := Real.sqrt_nonneg _
  nlinarith

end EntropyDerivatives

/-! ### Non-Vanishing External Field: Counterexamples and Unique Global Maximizer -/

section NonVanishingField

/-- Literal counterexample to the misprinted exponent `5 / 3` at `main.tex:476`: at
`β = J = h = 1`, `m = 1 / 2`, the true third derivative disagrees with the literal RHS. -/
theorem cwExternalField_literal_476_counterexample :
    iteratedDeriv 3 (tiltingFn (cwExternalField 1 1 1)) (1 / 2) ≠
      (2 * (1 / 2 : ℝ) ^ 5 + 4 * (1 / 2 : ℝ) ^ 3 -
          9 * (1 / 2 : ℝ) * (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) + 1)) /
        ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) + 1) ^ 3 *
          (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 : ℝ) / 3)) := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  rw [iteratedDeriv_three_tiltingFn_cwExternalField 1 1 1 hm]
  intro heq
  set num : ℝ := 2 * (1 / 2 : ℝ) ^ 5 + 4 * (1 / 2 : ℝ) ^ 3 -
    9 * (1 / 2 : ℝ) * (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) + 1)
  have hnum_neg : num < 0 := by
    have hsr : 0 ≤ Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_nonneg _
    dsimp only [num]
    linarith
  have hc3 : 0 < (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) + 1) ^ 3 := by positivity
  have hbase_pos : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
  have hbase_lt : 1 - (1 / 2 : ℝ) ^ 2 < (1 : ℝ) := by norm_num
  have hp52 : 0 < (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hp53 : 0 < (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hpow_lt :
      (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 : ℝ) / 2) < (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 : ℝ) / 3) :=
    Real.rpow_lt_rpow_of_exponent_gt hbase_pos hbase_lt (by norm_num)
  have hden_eq :
      (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) + 1) ^ 3 * (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 : ℝ) / 2) =
      (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) + 1) ^ 3 * (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 : ℝ) / 3) := by
    have h1 := (div_eq_div_iff (mul_pos hc3 hp52).ne' (mul_pos hc3 hp53).ne').mp heq
    exact mul_left_cancel₀ hnum_neg.ne h1.symm
  have hpow_eq :
      (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 : ℝ) / 2) = (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 : ℝ) / 3) :=
    mul_left_cancel₀ hc3.ne' hden_eq
  exact hpow_lt.ne hpow_eq

/-- Literal counterexample to the misprinted statement `∂[ψ^g](m) < 0` on `(0, 1]` at
`main.tex:482`: for `β = J = h = 1`, `∂[ψ^g](1 / 2) > 0`. -/
theorem cwExternalField_literal_482_counterexample :
    ∃ m ∈ Ioo (0 : ℝ) 1, 0 < deriv (tiltingFn (cwExternalField 1 1 1)) m := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  rw [deriv_tiltingFn_cwExternalField 1 1 1 (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1)]
  have hr : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hprod : (1 / 2 : ℝ) <
      Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * (1 + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) := by
    nlinarith
  have hdiv : (1 / 2 : ℝ) /
      (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * (1 + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))) < 1 :=
    (div_lt_one (by linarith)).mpr hprod
  linarith

private lemma exists_mem_Ioo_deriv_cwExternalField_neg {β J h : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (hh : 0 < h) :
    ∃ m₁ ∈ Ioo (0 : ℝ) 1, deriv (tiltingFn (cwExternalField β J h)) m₁ < 0 := by
  set S : ℝ := β * J + β * h
  have hS : 0 < S := add_pos (mul_pos hβ hJ) (mul_pos hβ hh)
  set c : ℝ := min (1 / 2) (1 / (5 * S))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_le_S : c ≤ 1 / (5 * S) := min_le_right _ _
  have h1c_ge : (3 / 4 : ℝ) ≤ 1 - c ^ 2 := by nlinarith
  have h1c_lt : 1 - c ^ 2 < 1 := by nlinarith
  set m₁ : ℝ := Real.sqrt (1 - c ^ 2)
  have hm₁_gt_half : (1 / 2 : ℝ) < m₁ := by
    have : (1 / 2 : ℝ) ^ 2 < 1 - c ^ 2 := by linarith
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (1 - c ^ 2) := Real.sqrt_lt_sqrt (by norm_num) this
  have hm₁_lt_one : m₁ < 1 := by
    calc Real.sqrt (1 - c ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) h1c_lt
      _ = 1 := Real.sqrt_one
  have hm₁_Ioo : m₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hm₁_lt_one⟩
  refine ⟨m₁, hm₁_Ioo, ?_⟩
  rw [deriv_tiltingFn_cwExternalField β J h ⟨by linarith [hm₁_Ioo.1], hm₁_Ioo.2⟩]
  have hsq_m₁ : 1 - m₁ ^ 2 = c ^ 2 := by
    have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - c ^ 2)
    linarith
  have hr₁ : Real.sqrt (1 - m₁ ^ 2) = c := by rw [hsq_m₁, Real.sqrt_sq hc_pos.le]
  rw [hr₁]
  have hden_pos : 0 < c * (1 + c) := mul_pos hc_pos (by linarith)
  have hden_lt : c * (1 + c) < 2 * c := by nlinarith
  have h5cS : 5 * c * S ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hc_le_S (by positivity : (0 : ℝ) ≤ 5 * S)
    have hsimp : 5 * S * (1 / (5 * S)) = 1 := by field_simp [hS.ne']
    linarith
  have hlin_lt : β * J * m₁ + β * h < S := by
    have : β * J * m₁ < β * J * 1 := mul_lt_mul_of_pos_left hm₁_lt_one (mul_pos hβ hJ)
    dsimp only [S]
    linarith
  have hfrac_gt : S < m₁ / (c * (1 + c)) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  linarith

private lemma deriv_cwExternalField_zero (β J h : ℝ) :
    deriv (tiltingFn (cwExternalField β J h)) 0 = β * h := by
  rw [deriv_tiltingFn_cwExternalField β J h (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)]
  simp

private lemma differentiableOn_deriv_cwExternalField (β J h : ℝ) :
    DifferentiableOn ℝ (deriv (tiltingFn (cwExternalField β J h))) (Ioo (-1 : ℝ) 1) :=
  fun _ hx ↦ (hasDerivAt_deriv_cwExternalField β J h hx).differentiableAt.differentiableWithinAt

private lemma continuousOn_deriv_cwExternalField (β J h : ℝ) :
    ContinuousOn (deriv (tiltingFn (cwExternalField β J h))) (Ioo (-1 : ℝ) 1) :=
  (differentiableOn_deriv_cwExternalField β J h).continuousOn

private lemma strictAntiOn_iteratedDeriv_two_cwExternalField (β J h : ℝ) :
    StrictAntiOn (iteratedDeriv 2 (tiltingFn (cwExternalField β J h))) (Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun x hx ↦ (hasDerivAt_iteratedDeriv_two_cwExternalField β J h
      ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioo] at hx
  simpa [iteratedDeriv_succ] using iteratedDeriv_three_tiltingFn_cwExternalField_neg β J h hx

private lemma existsUnique_globalMaxima_cwExternalField_pos {β J h : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (hh : 0 < h) :
    ∃ mStar ∈ Ioo (0 : ℝ) 1,
      globalMaxima (cwExternalField β J h) = {mStar} := by
  set ψ := tiltingFn (cwExternalField β J h)
  set f := deriv ψ
  have hf0 : 0 < f 0 := by
    dsimp only [f, ψ]
    rw [deriv_cwExternalField_zero]
    exact mul_pos hβ hh
  obtain ⟨m₁, hm₁_Ioo, hfm₁⟩ := exists_mem_Ioo_deriv_cwExternalField_neg hβ hJ hh
  have hf_cont_m₁ : ContinuousOn f (Icc 0 m₁) :=
    (continuousOn_deriv_cwExternalField β J h).mono
      fun x hx ↦ ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hm₁_Ioo.2⟩
  have h0_mem : (0 : ℝ) ∈ Icc (f m₁) (f 0) := ⟨hfm₁.le, hf0.le⟩
  obtain ⟨mStar, hmStar_Icc, hfmStar⟩ :=
    intermediate_value_Icc' hm₁_Ioo.1.le hf_cont_m₁ h0_mem
  have hmStar_pos : 0 < mStar := by
    rcases eq_or_lt_of_le hmStar_Icc.1 with rfl | hpos
    · exact absurd hfmStar hf0.ne'
    · exact hpos
  have hmStar_lt_one : mStar < 1 := lt_of_le_of_lt hmStar_Icc.2 hm₁_Ioo.2
  have hmStar_Ioo : mStar ∈ Ioo (0 : ℝ) 1 := ⟨hmStar_pos, hmStar_lt_one⟩
  have hanti := strictAntiOn_iteratedDeriv_two_cwExternalField β J h
  have hf_mvt : ∀ a b : ℝ, 0 < a → a < b → b < 1 → f a ≤ 0 → f b < f a := by
    intro a b ha hab hb hfa
    have hfa_cont : ContinuousOn f (Icc 0 a) :=
      (continuousOn_deriv_cwExternalField β J h).mono
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfa_diff : DifferentiableOn ℝ f (Ioo 0 a) :=
      (differentiableOn_deriv_cwExternalField β J h).mono
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope f ha hfa_cont hfa_diff
    have hfb_cont : ContinuousOn f (Icc a b) :=
      (continuousOn_deriv_cwExternalField β J h).mono
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfb_diff : DifferentiableOn ℝ f (Ioo a b) :=
      (differentiableOn_deriv_cwExternalField β J h).mono
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope f hab hfb_cont hfb_diff
    have hc₁_Ioo : c₁ ∈ Ioo (0 : ℝ) 1 := ⟨hc₁.1, by linarith [hc₁.2]⟩
    have hc₂_Ioo : c₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc₂.1], by linarith [hc₂.2]⟩
    have hder_lt : deriv f c₂ < deriv f c₁ := by
      have hlt := hanti hc₁_Ioo hc₂_Ioo (by linarith [hc₁.2, hc₂.1])
      simpa [f, ψ, iteratedDeriv_succ, iteratedDeriv_one] using hlt
    have hder₁_neg : deriv f c₁ < 0 := by
      rw [hslope₁]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hder₂_neg : deriv f c₂ < 0 := lt_trans hder_lt hder₁_neg
    rw [hslope₂] at hder₂_neg
    have hba : 0 < b - a := by linarith
    have hnum_neg := (div_neg_iff.mp hder₂_neg).resolve_left (fun hc ↦ by linarith)
    linarith [hnum_neg.1]
  have hf_pos_left : ∀ x ∈ Ioo 0 mStar, 0 < f x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hlt := hf_mvt x mStar hx.1 hx.2 hmStar_lt_one hle
    linarith
  have hf_neg_right : ∀ y ∈ Ioo mStar 1, f y < 0 := by
    intro y hy
    have hlt := hf_mvt mStar y hmStar_pos hy.1 hy.2 hfmStar.le
    linarith
  have hψ_cont : ContinuousOn ψ (Icc (-1 : ℝ) 1) :=
    continuousOn_tiltingFn_of_continuousOn (continuousOn_cwExternalField β J h)
  have hmono_left : StrictMonoOn ψ (Icc 0 mStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 mStar)
      (hψ_cont.mono fun x hx ↦ ⟨by linarith [hx.1], le_trans hx.2 hmStar_lt_one.le⟩) ?_
    intro x hx
    rw [interior_Icc] at hx
    exact hf_pos_left x hx
  have hanti_right : StrictAntiOn ψ (Icc mStar 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc mStar 1)
      (hψ_cont.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) ?_
    intro x hx
    rw [interior_Icc] at hx
    exact hf_neg_right x hx
  have hstrict_max : ∀ x ∈ Icc (-1 : ℝ) 1, x ≠ mStar → ψ x < ψ mStar := by
    intro x hx hne
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hnx_Icc : -x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
      have hflip : ψ x < ψ (-x) := by
        dsimp only [ψ]
        rw [tiltingFn_eq_add_limitEntropy, tiltingFn_eq_add_limitEntropy, limitEntropy_neg,
          cwExternalField_apply, cwExternalField_apply]
        have hβh : 0 < β * h := mul_pos hβ hh
        nlinarith
      have hle_max : ψ (-x) ≤ ψ mStar := by
        rcases le_total (-x) mStar with hle | hge
        · rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq]
          · exact (hmono_left ⟨hnx_Icc.1, hle⟩ ⟨hmStar_pos.le, le_rfl⟩ hlt).le
        · rcases eq_or_lt_of_le hge with heq | hlt
          · rw [← heq]
          · exact (hanti_right ⟨le_rfl, hmStar_lt_one.le⟩ ⟨hge, hnx_Icc.2⟩ hlt).le
      exact lt_of_lt_of_le hflip hle_max
    · exact hmono_left ⟨le_rfl, hmStar_pos.le⟩ ⟨hmStar_pos.le, le_rfl⟩ hmStar_pos
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmono_left ⟨hx_pos.le, hlt.le⟩ ⟨hmStar_pos.le, le_rfl⟩ hlt
      · exact hanti_right ⟨le_rfl, hmStar_lt_one.le⟩ ⟨hgt.le, hx.2⟩ hgt
  refine ⟨mStar, hmStar_Ioo, ?_⟩
  ext x
  simp only [mem_globalMaxima_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx_Icc, hmax⟩
    by_contra hne
    have hlt := hstrict_max x hx_Icc hne
    have hge := hmax mStar ⟨by linarith, hmStar_lt_one.le⟩
    linarith
  · rintro hx_eq
    rw [hx_eq]
    refine ⟨⟨by linarith, hmStar_lt_one.le⟩, fun y hy ↦ ?_⟩
    by_cases hy_eq : y = mStar
    · rw [hy_eq]
    · exact (hstrict_max y hy hy_eq).le

private lemma mem_globalMaxima_cwExternalField_neg_iff (β J h m : ℝ) :
    m ∈ globalMaxima (cwExternalField β J (-h)) ↔
      -m ∈ globalMaxima (cwExternalField β J h) := by
  have hsymm : ∀ x : ℝ,
      tiltingFn (cwExternalField β J (-h)) x = tiltingFn (cwExternalField β J h) (-x) := by
    intro x
    rw [tiltingFn_eq_add_limitEntropy, tiltingFn_eq_add_limitEntropy, limitEntropy_neg,
      cwExternalField_apply, cwExternalField_apply]
    ring
  simp only [mem_globalMaxima_iff]
  constructor
  · rintro ⟨⟨hm1, hm2⟩, hmax⟩
    refine ⟨⟨by linarith, by linarith⟩, fun x hx ↦ ?_⟩
    have h1 := hmax (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [hsymm] using h1
  · rintro ⟨⟨hm1, hm2⟩, hmax⟩
    refine ⟨⟨by linarith, by linarith⟩, fun x hx ↦ ?_⟩
    have h1 := hmax (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [hsymm] using h1

/-- Unique global maximizer of `ψ^g` for the Curie–Weiss external-field potential when `β > 0`,
`J > 0`, and `h ≠ 0`, lying in `(0, 1)` for `h > 0` and in `(-1, 0)` for `h < 0`
(`ex:CW non-vanishing`, `main.tex:470-483`). -/
theorem existsUnique_globalMaxima_cwExternalField {β J h : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    (hh : h ≠ 0) :
    (∃! mStar : ℝ, mStar ∈ globalMaxima (cwExternalField β J h)) ∧
      ∀ mStar ∈ globalMaxima (cwExternalField β J h),
        mStar ∈ Ioo (-1 : ℝ) 1 ∧
          (0 < h → mStar ∈ Ioo (0 : ℝ) 1) ∧
          (h < 0 → mStar ∈ Ioo (-1 : ℝ) 0) := by
  rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
  · obtain ⟨mPos, hmPos_Ioo, hEq⟩ :=
      existsUnique_globalMaxima_cwExternalField_pos hβ hJ (neg_pos.mpr hh_neg)
    have hEq_neg : globalMaxima (cwExternalField β J h) = {-mPos} := by
      ext m
      have hiff := mem_globalMaxima_cwExternalField_neg_iff β J (-h) m
      rw [neg_neg] at hiff
      rw [hiff, hEq, mem_singleton_iff, mem_singleton_iff, neg_eq_iff_eq_neg]
    refine ⟨⟨-mPos, by simp [hEq_neg], fun y hy ↦ by simpa [hEq_neg] using hy⟩, ?_⟩
    intro mStar hmStar
    rw [hEq_neg, mem_singleton_iff] at hmStar
    subst hmStar
    exact ⟨⟨by linarith [hmPos_Ioo.2], by linarith [hmPos_Ioo.1]⟩,
      fun hpos ↦ absurd hpos (not_lt_of_gt hh_neg),
      fun _ ↦ ⟨by linarith [hmPos_Ioo.2], by linarith [hmPos_Ioo.1]⟩⟩
  · obtain ⟨mStar, hmStar_Ioo, hEq⟩ :=
      existsUnique_globalMaxima_cwExternalField_pos hβ hJ hh_pos
    refine ⟨⟨mStar, by simp [hEq], fun y hy ↦ by simpa [hEq] using hy⟩, ?_⟩
    intro m hm
    rw [hEq, mem_singleton_iff] at hm
    subst hm
    exact ⟨⟨by linarith [hmStar_Ioo.1], hmStar_Ioo.2⟩,
      fun _ ↦ hmStar_Ioo,
      fun hneg ↦ absurd hneg (not_lt_of_gt hh_pos)⟩

/-- Singleton-set formulation of `existsUnique_globalMaxima_cwExternalField`. -/
theorem exists_eq_singleton_globalMaxima_cwExternalField {β J h : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    (hh : h ≠ 0) :
    ∃ mStar ∈ Ioo (-1 : ℝ) 1,
      globalMaxima (cwExternalField β J h) = {mStar} ∧
        (0 < h → mStar ∈ Ioo (0 : ℝ) 1) ∧
        (h < 0 → mStar ∈ Ioo (-1 : ℝ) 0) := by
  obtain ⟨⟨mStar, hmStar, huniq⟩, hloc⟩ :=
    existsUnique_globalMaxima_cwExternalField hβ hJ hh
  obtain ⟨hIoo, hpos, hneg⟩ := hloc mStar hmStar
  refine ⟨mStar, hIoo, ?_, hpos, hneg⟩
  ext y
  exact ⟨fun hy ↦ mem_singleton_iff.mpr (huniq y hy), fun hy ↦ (mem_singleton_iff.mp hy) ▸ hmStar⟩

end NonVanishingField

/-! ### Vanishing External Field: Derivatives and Phase-Transition Maximizers -/

section VanishingField

/-- First derivative of `ψ^g` for the zero-field Curie–Weiss potential (`main.tex:507`). -/
theorem deriv_tiltingFn_cwZeroField (β J : ℝ) {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    deriv (tiltingFn (cwZeroField β J)) m =
      m * (β * J - 1 / (Real.sqrt (1 - m ^ 2) * (1 + Real.sqrt (1 - m ^ 2)))) := by
  rw [← cwExternalField_zero, deriv_tiltingFn_cwExternalField β J 0 hm]
  ring

/-- Vanishing first derivative of `ψ^g` at `m = 0` (`main.tex:511`). -/
theorem deriv_tiltingFn_cwZeroField_zero (β J : ℝ) :
    deriv (tiltingFn (cwZeroField β J)) 0 = 0 := by
  rw [deriv_tiltingFn_cwZeroField β J (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1), zero_mul]

/-- Second derivative of `ψ^g` for the zero-field Curie–Weiss potential (`main.tex:507`). -/
theorem iteratedDeriv_two_tiltingFn_cwZeroField (β J : ℝ) {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv 2 (tiltingFn (cwZeroField β J)) m =
      β * J - 1 / (Real.sqrt (1 - m ^ 2) * (1 + Real.sqrt (1 - m ^ 2))) -
        m ^ 2 * (2 * Real.sqrt (1 - m ^ 2) + 1) /
          ((Real.sqrt (1 - m ^ 2) + 1) ^ 2 * (1 - m ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [← cwExternalField_zero, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_cwExternalField β J 0 hm).deriv]
  have hr3 : (1 - m ^ 2) ^ ((3 : ℝ) / 2) = Real.sqrt (1 - m ^ 2) ^ 3 := by
    simpa using (sqrt_pow_eq_rpow (one_sub_sq_pos hm).le 3).symm
  rw [hr3]

/-- Second derivative of `ψ^g` at `m = 0` equals `β J - 1 / 2` (`main.tex:511`). -/
theorem iteratedDeriv_two_tiltingFn_cwZeroField_zero (β J : ℝ) :
    iteratedDeriv 2 (tiltingFn (cwZeroField β J)) 0 = β * J - 1 / 2 := by
  rw [iteratedDeriv_two_tiltingFn_cwZeroField β J (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)]
  norm_num

private lemma tiltingFn_cwZeroField_neg (β J m : ℝ) :
    tiltingFn (cwZeroField β J) (-m) = tiltingFn (cwZeroField β J) m := by
  rw [tiltingFn_eq_add_limitEntropy, tiltingFn_eq_add_limitEntropy,
    cwZeroField_neg, limitEntropy_neg]

/-- Unique global maximizer `{0}` for the zero-field Curie–Weiss potential when `β J ≤ 1 / 2`
(`ex:CW vanishing`, `main.tex:505-518`). -/
theorem globalMaxima_cwZeroField_of_le {β J : ℝ} (hβJ : β * J ≤ 1 / 2) :
    globalMaxima (cwZeroField β J) = {0} := by
  set ψ := tiltingFn (cwZeroField β J)
  have hψ_cont : ContinuousOn ψ (Icc (-1 : ℝ) 1) :=
    continuousOn_tiltingFn_of_continuousOn (continuousOn_cwZeroField β J)
  have hanti : StrictAntiOn ψ (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (hψ_cont.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    dsimp only [ψ]
    rw [deriv_tiltingFn_cwZeroField β J hx']
    have hr_pos : 0 < Real.sqrt (1 - x ^ 2) := sqrt_one_sub_sq_pos hx'
    have hr_lt : Real.sqrt (1 - x ^ 2) < 1 := by
      have h1 : 1 - x ^ 2 < 1 := by nlinarith [hx.1]
      calc Real.sqrt (1 - x ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (one_sub_sq_pos hx').le h1
        _ = 1 := Real.sqrt_one
    have hprod_lt : Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)) < 2 := by nlinarith
    have hinv_gt : (1 / 2 : ℝ) <
        1 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2))) := by
      rw [div_lt_div_iff₀ (by norm_num) (mul_pos hr_pos (by linarith))]
      linarith
    exact mul_neg_of_pos_of_neg hx.1 (by linarith)
  have hstrict : ∀ x ∈ Icc (-1 : ℝ) 1, x ≠ 0 → ψ x < ψ 0 := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hx_neg | hx_pos
    · have hnx : -x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
      have hlt := hanti ⟨le_rfl, zero_le_one⟩ hnx (by linarith : (0 : ℝ) < -x)
      simpa [ψ, tiltingFn_cwZeroField_neg] using hlt
    · exact hanti ⟨le_rfl, zero_le_one⟩ ⟨hx_pos.le, hx.2⟩ hx_pos
  ext x
  simp only [mem_globalMaxima_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx_Icc, hmax⟩
    by_contra hne
    have hlt := hstrict x hx_Icc hne
    have hge := hmax 0 (by norm_num)
    linarith
  · rintro rfl
    refine ⟨by norm_num, fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · rw [hy0]
    · exact (hstrict y hy hy0).le

/-- Pair of symmetric non-degenerate global maximizers `{mPlus, -mPlus}` for the zero-field
Curie–Weiss potential when `β J > 1 / 2` (`ex:CW vanishing`, `main.tex:505-518`). -/
theorem globalMaxima_cwZeroField_of_gt {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    (hβJ : 1 / 2 < β * J) :
    let mPlus := Real.sqrt (1 - ((Real.sqrt (4 / (β * J) + 1) - 1) / 2) ^ 2)
    mPlus ∈ Ioo (0 : ℝ) 1 ∧
      globalMaxima (cwZeroField β J) = {mPlus, -mPlus} ∧
      iteratedDeriv 2 (tiltingFn (cwZeroField β J)) mPlus < 0 ∧
      iteratedDeriv 2 (tiltingFn (cwZeroField β J)) (-mPlus) < 0 := by
  intro mPlus
  have hc_pos : 0 < β * J := mul_pos hβ hJ
  set rPlus : ℝ := (Real.sqrt (4 / (β * J) + 1) - 1) / 2
  have h4c_pos : 0 < 4 / (β * J) := div_pos (by norm_num) hc_pos
  have h4c_lt : 4 / (β * J) < 8 := by
    rw [div_lt_iff₀ hc_pos]
    linarith
  have hsq_gt_one : 1 < Real.sqrt (4 / (β * J) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (4 / (β * J) + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hsq_lt_three : Real.sqrt (4 / (β * J) + 1) < 3 := by
    calc Real.sqrt (4 / (β * J) + 1) < Real.sqrt (3 ^ 2) :=
          Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hrPlus_pos : 0 < rPlus := by dsimp only [rPlus]; linarith
  have hrPlus_lt_one : rPlus < 1 := by dsimp only [rPlus]; linarith
  have h1r_pos : 0 < 1 - rPlus ^ 2 := by nlinarith
  have h1r_lt_one : 1 - rPlus ^ 2 < 1 := by nlinarith
  have hmPlus_pos : 0 < mPlus := Real.sqrt_pos.mpr h1r_pos
  have hmPlus_lt_one : mPlus < 1 := by
    calc mPlus = Real.sqrt (1 - rPlus ^ 2) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt h1r_pos.le h1r_lt_one
      _ = 1 := Real.sqrt_one
  have hmPlus_Ioo : mPlus ∈ Ioo (0 : ℝ) 1 := ⟨hmPlus_pos, hmPlus_lt_one⟩
  have hmPlus_Ioo' : mPlus ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hmPlus_lt_one⟩
  have hrPlus_prod : rPlus * (1 + rPlus) = 1 / (β * J) := by
    have hsq : Real.sqrt (4 / (β * J) + 1) ^ 2 = 4 / (β * J) + 1 :=
      Real.sq_sqrt (by linarith)
    dsimp only [rPlus]
    calc (Real.sqrt (4 / (β * J) + 1) - 1) / 2 * (1 + (Real.sqrt (4 / (β * J) + 1) - 1) / 2)
        = (Real.sqrt (4 / (β * J) + 1) ^ 2 - 1) / 4 := by ring
      _ = ((4 / (β * J) + 1) - 1) / 4 := by rw [hsq]
      _ = 1 / (β * J) := by field_simp [hc_pos.ne']; ring
  have hsqrt_mPlus : Real.sqrt (1 - mPlus ^ 2) = rPlus := by
    have hsq : mPlus ^ 2 = 1 - rPlus ^ 2 := Real.sq_sqrt h1r_pos.le
    rw [hsq, sub_sub_cancel, Real.sqrt_sq hrPlus_pos.le]
  have hψ_cont : ContinuousOn (tiltingFn (cwZeroField β J)) (Icc (-1 : ℝ) 1) :=
    continuousOn_tiltingFn_of_continuousOn (continuousOn_cwZeroField β J)
  have hmono_left : StrictMonoOn (tiltingFn (cwZeroField β J)) (Icc 0 mPlus) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 mPlus)
      (hψ_cont.mono fun x hx ↦ ⟨by linarith [hx.1], le_trans hx.2 hmPlus_lt_one.le⟩) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], lt_trans hx.2 hmPlus_lt_one⟩
    rw [deriv_tiltingFn_cwZeroField β J hx']
    have hr_gt : rPlus < Real.sqrt (1 - x ^ 2) := by
      rw [← hsqrt_mPlus]
      exact Real.sqrt_lt_sqrt (one_sub_sq_pos hmPlus_Ioo').le (by nlinarith [hx.1, hx.2])
    have hprod_gt : 1 / (β * J) <
        Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)) := by
      rw [← hrPlus_prod]
      nlinarith
    have hinv_lt : 1 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2))) < β * J := by
      rw [div_lt_iff₀ (mul_pos (sqrt_one_sub_sq_pos hx') (by positivity))]
      have h1 := (div_lt_iff₀ hc_pos).mp hprod_gt
      linarith
    exact mul_pos hx.1 (by linarith)
  have hanti_right : StrictAntiOn (tiltingFn (cwZeroField β J)) (Icc mPlus 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc mPlus 1)
      (hψ_cont.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    rw [deriv_tiltingFn_cwZeroField β J hx']
    have hr_pos : 0 < Real.sqrt (1 - x ^ 2) := sqrt_one_sub_sq_pos hx'
    have hr_lt : Real.sqrt (1 - x ^ 2) < rPlus := by
      rw [← hsqrt_mPlus]
      exact Real.sqrt_lt_sqrt (one_sub_sq_pos hx').le (by nlinarith [hx.1, hmPlus_pos])
    have hprod_lt : Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)) < 1 / (β * J) := by
      rw [← hrPlus_prod]
      nlinarith
    have hinv_gt : β * J < 1 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2))) := by
      rw [lt_div_iff₀ (mul_pos hr_pos (by positivity))]
      have h1 := (lt_div_iff₀ hc_pos).mp hprod_lt
      linarith
    exact mul_neg_of_pos_of_neg (lt_trans hmPlus_pos hx.1) (by linarith)
  have hstrict_nonneg : ∀ y ∈ Icc (0 : ℝ) 1, y ≠ mPlus →
      tiltingFn (cwZeroField β J) y < tiltingFn (cwZeroField β J) mPlus := by
    intro y hy hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono_left ⟨hy.1, hlt.le⟩ ⟨hmPlus_pos.le, le_rfl⟩ hlt
    · exact hanti_right ⟨le_rfl, hmPlus_lt_one.le⟩ ⟨hgt.le, hy.2⟩ hgt
  have hstrict : ∀ x ∈ Icc (-1 : ℝ) 1, x ≠ mPlus → x ≠ -mPlus →
      tiltingFn (cwZeroField β J) x < tiltingFn (cwZeroField β J) mPlus := by
    intro x hx hne1 hne2
    rcases le_total 0 x with hx0 | hx0
    · exact hstrict_nonneg x ⟨hx0, hx.2⟩ hne1
    · have hnx_ne : -x ≠ mPlus := fun heq ↦ hne2 (by linarith)
      have hlt := hstrict_nonneg (-x) ⟨by linarith, by linarith [hx.1]⟩ hnx_ne
      simpa [tiltingFn_cwZeroField_neg] using hlt
  have hmax_eq : globalMaxima (cwZeroField β J) = {mPlus, -mPlus} := by
    ext x
    simp only [mem_globalMaxima_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx_Icc, hmax⟩
      by_contra hnot
      push Not at hnot
      have hlt := hstrict x hx_Icc hnot.1 hnot.2
      have hge := hmax mPlus ⟨by linarith, hmPlus_lt_one.le⟩
      linarith
    · rintro (rfl | rfl)
      · refine ⟨⟨by linarith, hmPlus_lt_one.le⟩, fun y hy ↦ ?_⟩
        by_cases hy1 : y = mPlus
        · rw [hy1]
        · by_cases hy2 : y = -mPlus
          · rw [hy2, tiltingFn_cwZeroField_neg]
          · exact (hstrict y hy hy1 hy2).le
      · refine ⟨⟨by linarith, by linarith⟩, fun y hy ↦ ?_⟩
        rw [tiltingFn_cwZeroField_neg]
        by_cases hy1 : y = mPlus
        · rw [hy1]
        · by_cases hy2 : y = -mPlus
          · rw [hy2, tiltingFn_cwZeroField_neg]
          · exact (hstrict y hy hy1 hy2).le
  have hd2_pos : iteratedDeriv 2 (tiltingFn (cwZeroField β J)) mPlus < 0 := by
    rw [iteratedDeriv_two_tiltingFn_cwZeroField β J hmPlus_Ioo', hsqrt_mPlus, hrPlus_prod,
      one_div_one_div, sub_self, zero_sub, neg_lt_zero]
    exact div_pos (mul_pos (pow_pos hmPlus_pos 2) (by positivity))
      (mul_pos (pow_pos (by positivity) 2) (Real.rpow_pos_of_pos (one_sub_sq_pos hmPlus_Ioo') _))
  have hd2_neg : iteratedDeriv 2 (tiltingFn (cwZeroField β J)) (-mPlus) < 0 := by
    have hnm_Ioo' : -mPlus ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [iteratedDeriv_two_tiltingFn_cwZeroField β J hnm_Ioo']
    simpa [iteratedDeriv_two_tiltingFn_cwZeroField β J hmPlus_Ioo'] using hd2_pos
  exact ⟨hmPlus_Ioo, hmax_eq, hd2_pos, hd2_neg⟩

end VanishingField

end Papers.arxiv_2310_02899
