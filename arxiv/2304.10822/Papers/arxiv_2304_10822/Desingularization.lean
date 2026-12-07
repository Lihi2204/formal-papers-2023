module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto and Hildeberto Jardón-Kojakhmetov, "A topological perspective on singular canards
for critical sets with transverse intersections", arXiv:2304.10822 (v1),
https://arxiv.org/abs/2304.10822v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Odd-Power Desingularization and Cylindrical Blow-Up

This module formalizes the odd-power desingularization procedure and weighted cylindrical blow-up
for degenerate critical varieties from Bonetto and Jardón-Kojakhmetov (`arXiv:2304.10822v1`,
Subsection 2.1).

## Main declarations

* `zero_iff_odd_pow_mul`, `pos_iff_odd_pow_mul`, `neg_iff_odd_pow_mul`,
  `pderiv_odd_pow_mul_eq_zero_of_ge_one`, `pderiv_rescaled_eq_mul`: algebraic side of odd-power
  rescaling `F ↦ F / F_i ^ (2 * k)` showing preservation of the zero set and sign (fast-foliation
  orientation) together with restoration of full rank along `V(F_i)`.
* `blowupCircleDenom`, `blowupCircleVF`, `blowupRadialVF`, `blowupCircleDenom_eq`,
  `blowupCircleDenom_lt_zero`, `blowupCircleDenom_ne_zero`, `blowup_simple_system_pullback`:
  weighted cylindrical blow-up of the local normal form `\dot x = x ^ (2k + 1) + ε`, `\dot ε = 0`
  and exact derivation of the desingularized angular vector field on the blown-up circle.
* `blowupCircleVF_zero`, `blowupCircleVF_pi`, `blowupCircleVF_eq_zero_iff_on_Icc`,
  `periodic_cos_even_pow_add_tan`, `existsUnique_interior_eq`, `interiorEq`, `interiorEq_zero`:
  characterization and uniqueness of the equilibria on `[0, π]`.
* `hasDerivAt_blowupCircleVF_zero`, `hasDerivAt_blowupCircleVF_pi`,
  `hasDerivAt_blowupCircleVF_interiorEq_pos`: hyperbolicity of the boundary sinks `0, π` and the
  unique interior source `interiorEq k`.
* `blowupCircleVF_neg_of_Ioo_left`, `blowupCircleVF_pos_of_Ioo_right`, `circleConjugacy`,
  `circleConjugacy_sign_eq`: sign structure and explicit orientation-preserving homeomorphism
  conjugating the orbit directions of `blowupCircleVF k` to the regular case `k = 0` on `[0, π]`.
* `blowupCircleVFMinus`, `blowupRadialVFMinus`, `blowup_minus_system_pullback`,
  `hasDerivAt_blowupCircleVFMinus_zero`, `hasDerivAt_blowupCircleVFMinus_pi`,
  `pi_sub_interiorEq_mem_Ioo_pi_div_two`, `existsUnique_interior_eq_minus`,
  `hasDerivAt_blowupCircleVFMinus_interior_pos`, `circleConjugacyMinus`,
  `circleConjugacyMinus_sign_eq`, `oddPowHomeomorph`, `oddPowHomeomorph_sign_eq`: completeness
  analysis for the companion local normal forms `\dot x = x ^ (2 * k + 1) - ε` and
  `\dot x = x ^ (2 * k + 1)`.
* `even_pow_add_const_roots_pos`, `even_pow_add_const_roots_zero`,
  `even_pow_add_const_roots_neg`: root-count trichotomy for `x ^ (2 * k) + a = 0` illustrating why
  even powers do not persist under constant perturbation.

## Source correspondence

* Section 2.1: Lemma 2.13 (odd-power rescaling), Equations (2) and (3),
  Figure 3, and the concluding remark on even powers.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_10822.Desingularization

open MvPolynomial

/-! ### Algebraic Odd-Power Rescaling -/

section AlgebraicRescaling

/-- Removing an even power `F_i ^ (2 * k)` from an odd-power factor `F_i ^ (2 * k + 1) * G`
preserves the zero set in `ℝ²`. -/
theorem zero_iff_odd_pow_mul (F_i G : MvPolynomial (Fin 2) ℝ) (k : ℕ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (F_i ^ (2 * k + 1) * G) = 0 ↔ MvPolynomial.eval v (F_i * G) = 0 := by
  simp only [map_mul, map_pow, mul_eq_zero, pow_eq_zero_iff (Nat.succ_ne_zero (2 * k))]

/-- Removing an even power `F_i ^ (2 * k)` from `F_i ^ (2 * k + 1) * G` preserves positivity,
keeping the fast-foliation orientation unchanged. -/
theorem pos_iff_odd_pow_mul (F_i G : MvPolynomial (Fin 2) ℝ) (k : ℕ) (v : Fin 2 → ℝ) :
    0 < MvPolynomial.eval v (F_i ^ (2 * k + 1) * G) ↔ 0 < MvPolynomial.eval v (F_i * G) := by
  simp only [map_mul, map_pow]
  have hrew :
      MvPolynomial.eval v F_i ^ (2 * k + 1) * MvPolynomial.eval v G =
        (MvPolynomial.eval v F_i ^ k) ^ 2 * (MvPolynomial.eval v F_i * MvPolynomial.eval v G) := by
    ring
  rw [hrew]
  by_cases hF : MvPolynomial.eval v F_i = 0
  · simp [hF]
  · have hpos : 0 < (MvPolynomial.eval v F_i ^ k) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero k hF)
    exact mul_pos_iff_of_pos_left hpos

/-- Removing an even power `F_i ^ (2 * k)` from `F_i ^ (2 * k + 1) * G` preserves negativity,
keeping the attracting and repelling stability types unchanged. -/
theorem neg_iff_odd_pow_mul (F_i G : MvPolynomial (Fin 2) ℝ) (k : ℕ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (F_i ^ (2 * k + 1) * G) < 0 ↔ MvPolynomial.eval v (F_i * G) < 0 := by
  simp only [map_mul, map_pow]
  have hrew :
      MvPolynomial.eval v F_i ^ (2 * k + 1) * MvPolynomial.eval v G =
        (MvPolynomial.eval v F_i ^ k) ^ 2 * (MvPolynomial.eval v F_i * MvPolynomial.eval v G) := by
    ring
  rw [hrew]
  by_cases hF : MvPolynomial.eval v F_i = 0
  · simp [hF]
  · have hpos : 0 < (MvPolynomial.eval v F_i ^ k) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero k hF)
    exact ⟨fun hm ↦ neg_of_mul_neg_right hm hpos.le, fun hx ↦ mul_neg_of_pos_of_neg hpos hx⟩

/-- For `k ≥ 1`, every partial derivative of `F_i ^ (2 * k + 1) * G` vanishes along `V(F_i)`,
showing that the linearization loses rank along the degenerate component. -/
theorem pderiv_odd_pow_mul_eq_zero_of_ge_one (F_i G : MvPolynomial (Fin 2) ℝ) {k : ℕ}
    (hk : 1 ≤ k) (j : Fin 2) (v : Fin 2 → ℝ) (hv : MvPolynomial.eval v F_i = 0) :
    MvPolynomial.eval v (MvPolynomial.pderiv j (F_i ^ (2 * k + 1) * G)) = 0 := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  have hk_ne : k ≠ 0 := by omega
  simp [hv, hk_ne]

/-- Along `V(F_i)`, each partial derivative of the rescaled polynomial `F_i * G` equals
`G(v) * ∂_j F_i(v)`, restoring full rank whenever `G(v) ≠ 0` and `∇ F_i(v) ≠ 0`. -/
theorem pderiv_rescaled_eq_mul (F_i G : MvPolynomial (Fin 2) ℝ) (j : Fin 2) (v : Fin 2 → ℝ)
    (hv : MvPolynomial.eval v F_i = 0) :
    MvPolynomial.eval v (MvPolynomial.pderiv j (F_i * G)) =
      MvPolynomial.eval v G * MvPolynomial.eval v (MvPolynomial.pderiv j F_i) := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul, hv, zero_mul, zero_add]

end AlgebraicRescaling

/-! ### Weighted Cylindrical Blow-Up of the Local Odd-Power System -/

section CylindricalBlowup

/-- Denominator `k * cos(2ψ) - k - 1` of the desingularized angular vector field on the blown-up
circle. -/
@[expose] noncomputable def blowupCircleDenom (k : ℕ) (ψ : ℝ) : ℝ :=
  (k : ℝ) * Real.cos (2 * ψ) - k - 1

/-- Unfolding lemma for `blowupCircleDenom`. -/
theorem blowupCircleDenom_def (k : ℕ) (ψ : ℝ) :
    blowupCircleDenom k ψ = (k : ℝ) * Real.cos (2 * ψ) - k - 1 := rfl

/-- Desingularized angular vector field
`((2k + 1) sin ψ (cos^(2k + 1) ψ + sin ψ)) / (k cos(2ψ) - k - 1)` on the blown-up circle. -/
@[expose] noncomputable def blowupCircleVF (k : ℕ) (ψ : ℝ) : ℝ :=
  ((2 * k + 1 : ℝ) * Real.sin ψ * (Real.cos ψ ^ (2 * k + 1) + Real.sin ψ)) /
    blowupCircleDenom k ψ

/-- Unfolding lemma for `blowupCircleVF`. -/
theorem blowupCircleVF_def (k : ℕ) (ψ : ℝ) :
    blowupCircleVF k ψ =
      ((2 * k + 1 : ℝ) * Real.sin ψ * (Real.cos ψ ^ (2 * k + 1) + Real.sin ψ)) /
        blowupCircleDenom k ψ := rfl

/-- Radial coefficient `(cos ψ (cos^(2k + 1) ψ + sin ψ)) / (cos^2 ψ + (2k + 1) sin^2 ψ)` in the
weighted cylindrical blow-up of `\dot x = x ^ (2k + 1) + ε`, `\dot ε = 0`. -/
@[expose] noncomputable def blowupRadialVF (k : ℕ) (ψ : ℝ) : ℝ :=
  Real.cos ψ * (Real.cos ψ ^ (2 * k + 1) + Real.sin ψ) /
    (Real.cos ψ ^ 2 + (2 * k + 1 : ℝ) * Real.sin ψ ^ 2)

/-- Unfolding lemma for `blowupRadialVF`. -/
theorem blowupRadialVF_def (k : ℕ) (ψ : ℝ) :
    blowupRadialVF k ψ =
      Real.cos ψ * (Real.cos ψ ^ (2 * k + 1) + Real.sin ψ) /
        (Real.cos ψ ^ 2 + (2 * k + 1 : ℝ) * Real.sin ψ ^ 2) := rfl

/-- Trigonometric rewrite showing that `blowupCircleDenom k ψ` equals
`-(cos^2 ψ + (2k + 1) sin^2 ψ)`. -/
theorem blowupCircleDenom_eq (k : ℕ) (ψ : ℝ) :
    blowupCircleDenom k ψ = -(Real.cos ψ ^ 2 + (2 * k + 1 : ℝ) * Real.sin ψ ^ 2) := by
  rw [blowupCircleDenom_def, Real.cos_two_mul_eq_one_sub]
  have hsc : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ψ]
  rw [hsc]
  ring

/-- The blow-up circle denominator is strictly negative for all `k` and `ψ`. -/
theorem blowupCircleDenom_lt_zero (k : ℕ) (ψ : ℝ) : blowupCircleDenom k ψ < 0 := by
  rw [blowupCircleDenom_eq]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 1 ≤ Real.cos ψ ^ 2 + (2 * k + 1 : ℝ) * Real.sin ψ ^ 2 := by
    have hsin : 0 ≤ (2 * (k : ℝ)) * Real.sin ψ ^ 2 := by positivity
    linarith [Real.sin_sq_add_cos_sq ψ]
  linarith

/-- The blow-up circle denominator is everywhere nonzero. -/
theorem blowupCircleDenom_ne_zero (k : ℕ) (ψ : ℝ) : blowupCircleDenom k ψ ≠ 0 :=
  ne_of_lt (blowupCircleDenom_lt_zero k ψ)

/-- Exact pullback of the weighted cylindrical blow-up `x = r cos ψ`, `ε = r ^ (2k + 1) sin ψ`,
together with the slow coordinate `y`: if `(r, ψ)` evolves by
`\dot r = r ^ (2k + 1) * blowupRadialVF k ψ`, `\dot ψ = r ^ (2k) * blowupCircleVF k ψ`, and
`\dot y = α * r ^ (2k + 1) * sin ψ`, then `(x, y, ε)` satisfies the local normal form
`\dot x = x ^ (2k + 1) + ε`, `\dot y = α * ε`, and `\dot ε = 0`. -/
theorem blowup_simple_system_pullback (k : ℕ) (α : ℝ) {r ψ y : ℝ → ℝ} {t : ℝ}
    (hr : HasDerivAt r (r t ^ (2 * k + 1) * blowupRadialVF k (ψ t)) t)
    (hψ : HasDerivAt ψ (r t ^ (2 * k) * blowupCircleVF k (ψ t)) t)
    (hy : HasDerivAt y (α * (r t ^ (2 * k + 1) * Real.sin (ψ t))) t) :
    HasDerivAt (fun s ↦ r s * Real.cos (ψ s))
      ((r t * Real.cos (ψ t)) ^ (2 * k + 1) + r t ^ (2 * k + 1) * Real.sin (ψ t)) t ∧
    HasDerivAt y (α * (r t ^ (2 * k + 1) * Real.sin (ψ t))) t ∧
    HasDerivAt (fun s ↦ r s ^ (2 * k + 1) * Real.sin (ψ s)) 0 t := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (ψ s))
      (-Real.sin (ψ t) * (r t ^ (2 * k) * blowupCircleVF k (ψ t))) t :=
    (Real.hasDerivAt_cos (ψ t)).comp t hψ
  have hsin : HasDerivAt (fun s ↦ Real.sin (ψ s))
      (Real.cos (ψ t) * (r t ^ (2 * k) * blowupCircleVF k (ψ t))) t :=
    (Real.hasDerivAt_sin (ψ t)).comp t hψ
  have hx0 : HasDerivAt (fun s ↦ r s * Real.cos (ψ s))
      (r t ^ (2 * k + 1) * blowupRadialVF k (ψ t) * Real.cos (ψ t) +
        r t * (-Real.sin (ψ t) * (r t ^ (2 * k) * blowupCircleVF k (ψ t)))) t :=
    hr.fun_mul hcos
  have hrpow : HasDerivAt (fun s ↦ r s ^ (2 * k + 1))
      ((2 * k + 1 : ℝ) * r t ^ (2 * k) * (r t ^ (2 * k + 1) * blowupRadialVF k (ψ t))) t := by
    have h := hr.fun_pow (2 * k + 1)
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  have hε0 : HasDerivAt (fun s ↦ r s ^ (2 * k + 1) * Real.sin (ψ s))
      ((2 * k + 1 : ℝ) * r t ^ (2 * k) * (r t ^ (2 * k + 1) * blowupRadialVF k (ψ t)) *
          Real.sin (ψ t) +
        r t ^ (2 * k + 1) * (Real.cos (ψ t) * (r t ^ (2 * k) * blowupCircleVF k (ψ t)))) t :=
    hrpow.fun_mul hsin
  set D : ℝ := Real.cos (ψ t) ^ 2 + (2 * k + 1 : ℝ) * Real.sin (ψ t) ^ 2
  have hD_ne : D ≠ 0 := by
    have hlt := blowupCircleDenom_lt_zero k (ψ t)
    rw [blowupCircleDenom_eq] at hlt
    linarith
  have hrad : blowupRadialVF k (ψ t) =
      Real.cos (ψ t) * (Real.cos (ψ t) ^ (2 * k + 1) + Real.sin (ψ t)) / D := rfl
  have hcirc : blowupCircleVF k (ψ t) =
      -((2 * k + 1 : ℝ) * Real.sin (ψ t) *
        (Real.cos (ψ t) ^ (2 * k + 1) + Real.sin (ψ t))) / D := by
    rw [blowupCircleVF_def, blowupCircleDenom_eq, div_neg, neg_div]
  refine ⟨?_, hy, ?_⟩
  · convert hx0 using 1
    rw [hrad, hcirc]
    field_simp [hD_ne]
    simp only [D]
    ring
  · convert hε0 using 1
    rw [hrad, hcirc]
    field_simp [hD_ne]
    ring

end CylindricalBlowup

/-! ### Equilibria, Periodicity, and Hyperbolicity on `[0, π]` -/

section EquilibriaAndHyperbolicity

/-- `ψ = 0` is an equilibrium of the desingularized angular vector field. -/
@[simp]
theorem blowupCircleVF_zero (k : ℕ) : blowupCircleVF k 0 = 0 := by
  simp [blowupCircleVF_def]

/-- `ψ = π` is an equilibrium of the desingularized angular vector field. -/
@[simp]
theorem blowupCircleVF_pi (k : ℕ) : blowupCircleVF k Real.pi = 0 := by
  simp [blowupCircleVF_def]

/-- On `[0, π]`, the equilibria of `blowupCircleVF k` are `ψ = 0`, `ψ = π`, and the solutions of
`cos^(2k + 1) ψ + sin ψ = 0`. -/
theorem blowupCircleVF_eq_zero_iff_on_Icc (k : ℕ) {ψ : ℝ} (hψ : ψ ∈ Set.Icc 0 Real.pi) :
    blowupCircleVF k ψ = 0 ↔
      ψ = 0 ∨ ψ = Real.pi ∨ Real.cos ψ ^ (2 * k + 1) + Real.sin ψ = 0 := by
  rw [blowupCircleVF_def, div_eq_zero_iff]
  have hden : blowupCircleDenom k ψ ≠ 0 := blowupCircleDenom_ne_zero k ψ
  have h2k : (2 * k + 1 : ℝ) ≠ 0 := by positivity
  simp only [hden, or_false, mul_eq_zero, h2k, false_or]
  constructor
  · rintro (hsin | hfac)
    · rcases eq_or_lt_of_le hψ.1 with rfl | h0
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hψ.2 with rfl | hpi
        · exact Or.inr (Or.inl rfl)
        · exact absurd hsin (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h0 hpi))
    · exact Or.inr (Or.inr hfac)
  · rintro (rfl | rfl | hfac)
    · left; simp
    · left; simp
    · right; exact hfac

/-- The auxiliary function `ψ ↦ cos^(2k) ψ + tan ψ` is `π`-periodic. -/
theorem periodic_cos_even_pow_add_tan (k : ℕ) :
    Function.Periodic (fun ψ ↦ Real.cos ψ ^ (2 * k) + Real.tan ψ) Real.pi := by
  intro ψ
  dsimp only
  rw [Real.cos_add_pi, Real.tan_add_pi]
  have heven : (-Real.cos ψ) ^ (2 * k) = Real.cos ψ ^ (2 * k) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [heven]

/-- Auxiliary function `g_k(ψ) = cos^(2k + 1) ψ + sin ψ` is strictly decreasing on `(π / 2, π)`. -/
private theorem strictAntiOn_cos_odd_pow_add_sin (k : ℕ) :
    StrictAntiOn (fun ψ ↦ Real.cos ψ ^ (2 * k + 1) + Real.sin ψ)
      (Set.Icc (Real.pi / 2) Real.pi) := by
  have hcos_anti : StrictAntiOn Real.cos (Set.Icc (Real.pi / 2) Real.pi) :=
    Real.strictAntiOn_cos.mono (Set.Icc_subset_Icc_left (by positivity))
  have hsin_anti : StrictAntiOn Real.sin (Set.Icc (Real.pi / 2) Real.pi) := by
    intro a ha b hb hab
    rw [← Real.sin_pi_sub a, ← Real.sin_pi_sub b]
    exact Real.strictMonoOn_sin
      ⟨by linarith [hb.2, Real.pi_pos], by linarith [hb.1]⟩
      ⟨by linarith [ha.2, Real.pi_pos], by linarith [ha.1]⟩
      (by linarith)
  have hpow : StrictAntiOn (fun ψ ↦ Real.cos ψ ^ (2 * k + 1)) (Set.Icc (Real.pi / 2) Real.pi) := by
    intro a ha b hb hab
    exact (Odd.strictMono_pow (⟨k, rfl⟩ : Odd (2 * k + 1))) (hcos_anti ha hb hab)
  exact hpow.add hsin_anti

/-- Helper: `cos^(2k + 1) ψ + sin ψ > 0` for `ψ ∈ (0, π / 2]`. -/
private theorem cos_odd_pow_add_sin_pos_of_Ioc (k : ℕ) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioc 0 (Real.pi / 2)) :
    0 < Real.cos ψ ^ (2 * k + 1) + Real.sin ψ := by
  have hcos : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
  have hsin : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
  have hpow : 0 ≤ Real.cos ψ ^ (2 * k + 1) := pow_nonneg hcos _
  linarith

/-- Helper: there exists a unique root of `cos^(2k + 1) ψ + sin ψ = 0` in `(π / 2, π)`. -/
private theorem existsUnique_cos_odd_pow_add_sin_eq_zero (k : ℕ) :
    ∃! ψ ∈ Set.Ioo (Real.pi / 2) Real.pi, Real.cos ψ ^ (2 * k + 1) + Real.sin ψ = 0 := by
  set g : ℝ → ℝ := fun ψ ↦ Real.cos ψ ^ (2 * k + 1) + Real.sin ψ
  have hcont : ContinuousOn g (Set.Icc (Real.pi / 2) Real.pi) :=
    ((Real.continuous_cos.pow _).add Real.continuous_sin).continuousOn
  have hle : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hleft : g (Real.pi / 2) = 1 := by
    simp [g, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hright : g Real.pi = -1 := by
    simp [g, Real.cos_pi, Real.sin_pi, Odd.neg_one_pow (⟨k, rfl⟩ : Odd (2 * k + 1))]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g Real.pi) (g (Real.pi / 2)) := by
    rw [hleft, hright]; norm_num
  obtain ⟨ψ, hψ_mem, hψ_eq⟩ := intermediate_value_Icc' hle hcont h0_mem
  have hψ_gt : Real.pi / 2 < ψ := by
    rcases eq_or_lt_of_le hψ_mem.1 with rfl | h
    · linarith [hleft, hψ_eq]
    · exact h
  have hψ_lt : ψ < Real.pi := by
    rcases eq_or_lt_of_le hψ_mem.2 with rfl | h
    · linarith [hright, hψ_eq]
    · exact h
  refine ⟨ψ, ⟨⟨hψ_gt, hψ_lt⟩, hψ_eq⟩, ?_⟩
  intro y ⟨hy_mem, hy_eq⟩
  have hanti := strictAntiOn_cos_odd_pow_add_sin k
  exact hanti.injOn (Set.Ioo_subset_Icc_self hy_mem) hψ_mem (hy_eq.trans hψ_eq.symm)

/-- There is a unique interior equilibrium of `blowupCircleVF k` in `(0, π)`. -/
theorem existsUnique_interior_eq (k : ℕ) :
    ∃! ψ ∈ Set.Ioo 0 Real.pi, blowupCircleVF k ψ = 0 := by
  obtain ⟨ψ, ⟨hψ_mem, hψ_eq⟩, huniq⟩ := existsUnique_cos_odd_pow_add_sin_eq_zero k
  have hψ_Ioo : ψ ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hψ_mem.1, Real.pi_pos], hψ_mem.2⟩
  refine ⟨ψ, ⟨hψ_Ioo, ?_⟩, ?_⟩
  · rw [blowupCircleVF_eq_zero_iff_on_Icc k (Set.Ioo_subset_Icc_self hψ_Ioo)]
    exact Or.inr (Or.inr hψ_eq)
  · intro y ⟨hy_Ioo, hy_vf⟩
    rw [blowupCircleVF_eq_zero_iff_on_Icc k (Set.Ioo_subset_Icc_self hy_Ioo)] at hy_vf
    rcases hy_vf with rfl | rfl | hy_g
    · exact absurd hy_Ioo.1 (lt_irrefl _)
    · exact absurd hy_Ioo.2 (lt_irrefl _)
    · have hy_gt : Real.pi / 2 < y := by
        by_contra hle
        push Not at hle
        exact absurd hy_g (ne_of_gt (cos_odd_pow_add_sin_pos_of_Ioc k ⟨hy_Ioo.1, hle⟩))
      exact huniq y ⟨⟨hy_gt, hy_Ioo.2⟩, hy_g⟩

/-- The unique interior equilibrium `ψ* ∈ (0, π)` of `blowupCircleVF k`. -/
noncomputable def interiorEq (k : ℕ) : ℝ :=
  Classical.choose (existsUnique_interior_eq k)

/-- The interior equilibrium `interiorEq k` lies in `(0, π)`. -/
theorem interiorEq_mem_Ioo (k : ℕ) : interiorEq k ∈ Set.Ioo 0 Real.pi :=
  (Classical.choose_spec (existsUnique_interior_eq k)).1.1

/-- `interiorEq k` is an equilibrium of `blowupCircleVF k`. -/
@[simp]
theorem blowupCircleVF_interiorEq (k : ℕ) : blowupCircleVF k (interiorEq k) = 0 :=
  (Classical.choose_spec (existsUnique_interior_eq k)).1.2

/-- Uniqueness characterization of `interiorEq k` on `(0, π)`. -/
theorem eq_interiorEq_of_mem_Ioo (k : ℕ) {ψ : ℝ} (hψ : ψ ∈ Set.Ioo 0 Real.pi)
    (hvf : blowupCircleVF k ψ = 0) : ψ = interiorEq k :=
  (Classical.choose_spec (existsUnique_interior_eq k)).2 ψ ⟨hψ, hvf⟩

/-- `interiorEq k` satisfies the defining factor equation `cos^(2k + 1) ψ + sin ψ = 0`. -/
theorem cos_odd_pow_add_sin_interiorEq (k : ℕ) :
    Real.cos (interiorEq k) ^ (2 * k + 1) + Real.sin (interiorEq k) = 0 := by
  have hmem := interiorEq_mem_Ioo k
  have hvf := blowupCircleVF_interiorEq k
  rw [blowupCircleVF_eq_zero_iff_on_Icc k (Set.Ioo_subset_Icc_self hmem)] at hvf
  rcases hvf with h0 | hpi | hg
  · exact absurd h0 (ne_of_gt hmem.1)
  · exact absurd hpi (ne_of_lt hmem.2)
  · exact hg

/-- The unique interior equilibrium lies strictly in `(π / 2, π)`. -/
theorem interiorEq_mem_Ioo_pi_div_two (k : ℕ) :
    interiorEq k ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  have hmem := interiorEq_mem_Ioo k
  refine ⟨?_, hmem.2⟩
  by_contra hle
  push Not at hle
  have hpos := cos_odd_pow_add_sin_pos_of_Ioc k ⟨hmem.1, hle⟩
  linarith [cos_odd_pow_add_sin_interiorEq k]

/-- The interior equilibrium satisfies the `π`-periodic tangent equation
`cos^(2k) ψ + tan ψ = 0`. -/
theorem cos_even_pow_add_tan_interiorEq (k : ℕ) :
    Real.cos (interiorEq k) ^ (2 * k) + Real.tan (interiorEq k) = 0 := by
  have hmem := interiorEq_mem_Ioo_pi_div_two k
  have hcos_neg : Real.cos (interiorEq k) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hmem.1 (by linarith [hmem.2, Real.pi_pos])
  have hcos_ne : Real.cos (interiorEq k) ≠ 0 := ne_of_lt hcos_neg
  have hg := cos_odd_pow_add_sin_interiorEq k
  rw [Real.tan_eq_sin_div_cos]
  have hpow : Real.cos (interiorEq k) ^ (2 * k + 1) =
      Real.cos (interiorEq k) ^ (2 * k) * Real.cos (interiorEq k) := pow_succ _ _
  field_simp [hcos_ne]
  linarith [hpow, hg]

/-- In the regular case `k = 0`, the unique interior equilibrium is `3π / 4`. -/
@[simp]
theorem interiorEq_zero : interiorEq 0 = 3 * Real.pi / 4 := by
  symm
  apply eq_interiorEq_of_mem_Ioo 0
  · constructor <;> linarith [Real.pi_pos]
  · rw [blowupCircleVF_def]
    have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have hrew : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [hrew, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      have hrew : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [hrew, Real.sin_pi_sub, Real.sin_pi_div_four]
    simp [hcos, hsin]

/-- Derivative of `blowupCircleDenom k` at any angle `ψ`. -/
private theorem hasDerivAt_blowupCircleDenom (k : ℕ) (ψ : ℝ) :
    HasDerivAt (blowupCircleDenom k) (-2 * (k : ℝ) * Real.sin (2 * ψ)) ψ := by
  unfold blowupCircleDenom
  have h2 : HasDerivAt (fun x ↦ 2 * x) 2 ψ := by
    simpa using (hasDerivAt_id ψ).const_mul (2 : ℝ)
  have hcos : HasDerivAt (fun x ↦ Real.cos (2 * x)) (-Real.sin (2 * ψ) * 2) ψ :=
    (Real.hasDerivAt_cos (2 * ψ)).comp ψ h2
  have hmul : HasDerivAt (fun x ↦ (k : ℝ) * Real.cos (2 * x))
      ((k : ℝ) * (-Real.sin (2 * ψ) * 2)) ψ := hcos.const_mul (k : ℝ)
  have hsub : HasDerivAt (fun x ↦ (k : ℝ) * Real.cos (2 * x) - (k : ℝ) - 1)
      ((k : ℝ) * (-Real.sin (2 * ψ) * 2)) ψ :=
    (hmul.sub_const (k : ℝ)).sub_const 1
  convert hsub using 1
  ring

/-- Derivative of `blowupCircleVF k` at any equilibrium `ψ` where
`sin ψ * (cos^(2k + 1) ψ + sin ψ) = 0`. -/
private theorem hasDerivAt_blowupCircleVF_of_mul_eq_zero (k : ℕ) {ψ : ℝ}
    (h0 : Real.sin ψ * (Real.cos ψ ^ (2 * k + 1) + Real.sin ψ) = 0) :
    HasDerivAt (blowupCircleVF k)
      (((2 * k + 1 : ℝ) * Real.cos ψ * (Real.cos ψ ^ (2 * k + 1) + Real.sin ψ) +
          (2 * k + 1 : ℝ) * Real.sin ψ *
            ((2 * k + 1 : ℝ) * Real.cos ψ ^ (2 * k) * (-Real.sin ψ) + Real.cos ψ)) /
        blowupCircleDenom k ψ) ψ := by
  have h1 := (Real.hasDerivAt_sin ψ).const_mul (2 * k + 1 : ℝ)
  have h2 : HasDerivAt (fun x ↦ Real.cos x ^ (2 * k + 1) + Real.sin x)
      ((2 * k + 1 : ℝ) * Real.cos ψ ^ (2 * k) * (-Real.sin ψ) + Real.cos ψ) ψ := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      ((Real.hasDerivAt_cos ψ).fun_pow (2 * k + 1)).fun_add (Real.hasDerivAt_sin ψ)
  have hq := (h1.fun_mul h2).fun_div (hasDerivAt_blowupCircleDenom k ψ)
    (blowupCircleDenom_ne_zero k ψ)
  have hfn : blowupCircleVF k =
      (fun x ↦ (2 * k + 1 : ℝ) * Real.sin x * (Real.cos x ^ (2 * k + 1) + Real.sin x)) /
        blowupCircleDenom k := rfl
  rw [hfn]
  refine hq.congr_deriv ?_
  have hnum0 : (2 * k + 1 : ℝ) * Real.sin ψ * (Real.cos ψ ^ (2 * k + 1) + Real.sin ψ) = 0 := by
    rw [mul_assoc, h0, mul_zero]
  have hne := blowupCircleDenom_ne_zero k ψ
  rw [hnum0]
  field_simp [hne]
  ring

/-- Derivative of `blowupCircleVF k` at `ψ = 0` equals `-(2k + 1) < 0` (hyperbolic sink). -/
theorem hasDerivAt_blowupCircleVF_zero (k : ℕ) :
    HasDerivAt (blowupCircleVF k) (-(2 * k + 1 : ℝ)) 0 := by
  refine (hasDerivAt_blowupCircleVF_of_mul_eq_zero k (by simp)).congr_deriv ?_
  simp [blowupCircleDenom_def]; ring

/-- Derivative of `blowupCircleVF k` at `ψ = π` equals `-(2k + 1) < 0` (hyperbolic sink). -/
theorem hasDerivAt_blowupCircleVF_pi (k : ℕ) :
    HasDerivAt (blowupCircleVF k) (-(2 * k + 1 : ℝ)) Real.pi := by
  refine (hasDerivAt_blowupCircleVF_of_mul_eq_zero k (by simp)).congr_deriv ?_
  simp [blowupCircleDenom_def, Odd.neg_one_pow (⟨k, rfl⟩ : Odd (2 * k + 1))]; ring

/-- The unique interior equilibrium `interiorEq k` is a hyperbolic source: `blowupCircleVF k` has a
strictly positive derivative there. -/
theorem hasDerivAt_blowupCircleVF_interiorEq_pos (k : ℕ) :
    ∃ d > 0, HasDerivAt (blowupCircleVF k) d (interiorEq k) := by
  set ψ := interiorEq k
  have hmem := interiorEq_mem_Ioo_pi_div_two k
  have hg0 : Real.cos ψ ^ (2 * k + 1) + Real.sin ψ = 0 := cos_odd_pow_add_sin_interiorEq k
  have hsin_pos : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hmem.1, Real.pi_pos]) hmem.2
  have hcos_neg : Real.cos ψ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hmem.1 (by linarith [hmem.2, Real.pi_pos])
  set g' : ℝ := (2 * k + 1 : ℝ) * Real.cos ψ ^ (2 * k) * (-Real.sin ψ) + Real.cos ψ
  have hderiv : HasDerivAt (blowupCircleVF k)
      ((2 * k + 1 : ℝ) * Real.sin ψ * g' / blowupCircleDenom k ψ) ψ := by
    refine (hasDerivAt_blowupCircleVF_of_mul_eq_zero k (by rw [hg0, mul_zero])).congr_deriv ?_
    rw [hg0, mul_zero, zero_add]
  refine ⟨(2 * k + 1 : ℝ) * Real.sin ψ * g' / blowupCircleDenom k ψ, ?_, hderiv⟩
  have hg'_neg : g' < 0 := by
    have hpow : 0 ≤ Real.cos ψ ^ (2 * k) := pow_mul (Real.cos ψ) 2 k ▸ pow_nonneg (sq_nonneg _) _
    have h1 : 0 ≤ (2 * k + 1 : ℝ) * Real.cos ψ ^ (2 * k) * Real.sin ψ := by positivity
    simp only [g']; linarith
  have hc : 0 < (2 * k + 1 : ℝ) * Real.sin ψ := by positivity
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc hg'_neg) (blowupCircleDenom_lt_zero k ψ)

end EquilibriaAndHyperbolicity

/-! ### Sign Structure and Explicit Topological Conjugacy on `[0, π]` -/

section TopologicalEquivalence

/-- On `(0, interiorEq k)`, the angular vector field `blowupCircleVF k` is strictly negative. -/
theorem blowupCircleVF_neg_of_Ioo_left (k : ℕ) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo 0 (interiorEq k)) : blowupCircleVF k ψ < 0 := by
  have hmem := interiorEq_mem_Ioo_pi_div_two k
  have hsin : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 (lt_trans hψ.2 hmem.2)
  have hg_pos : 0 < Real.cos ψ ^ (2 * k + 1) + Real.sin ψ := by
    by_cases hhalf : ψ ≤ Real.pi / 2
    · exact cos_odd_pow_add_sin_pos_of_Ioc k ⟨hψ.1, hhalf⟩
    · push Not at hhalf
      have hanti := strictAntiOn_cos_odd_pow_add_sin k
      have hgt := hanti ⟨le_of_lt hhalf, le_of_lt (lt_trans hψ.2 hmem.2)⟩
        (Set.Ioo_subset_Icc_self hmem) hψ.2
      simpa [cos_odd_pow_add_sin_interiorEq k] using hgt
  rw [blowupCircleVF_def]
  have hnum_pos : 0 < (2 * k + 1 : ℝ) * Real.sin ψ * (Real.cos ψ ^ (2 * k + 1) + Real.sin ψ) := by
    positivity
  exact div_neg_of_pos_of_neg hnum_pos (blowupCircleDenom_lt_zero k ψ)

/-- On `(interiorEq k, π)`, the angular vector field `blowupCircleVF k` is strictly positive. -/
theorem blowupCircleVF_pos_of_Ioo_right (k : ℕ) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo (interiorEq k) Real.pi) : 0 < blowupCircleVF k ψ := by
  have hmem := interiorEq_mem_Ioo_pi_div_two k
  have hsin : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi (lt_trans (interiorEq_mem_Ioo k).1 hψ.1) hψ.2
  have hg_neg : Real.cos ψ ^ (2 * k + 1) + Real.sin ψ < 0 := by
    have hanti := strictAntiOn_cos_odd_pow_add_sin k
    have hlt := hanti (Set.Ioo_subset_Icc_self hmem)
      ⟨le_of_lt (lt_trans hmem.1 hψ.1), le_of_lt hψ.2⟩ hψ.1
    simpa [cos_odd_pow_add_sin_interiorEq k] using hlt
  rw [blowupCircleVF_def]
  have hnum_neg : (2 * k + 1 : ℝ) * Real.sin ψ * (Real.cos ψ ^ (2 * k + 1) + Real.sin ψ) < 0 := by
    have hc : 0 < (2 * k + 1 : ℝ) * Real.sin ψ := by positivity
    exact mul_neg_of_pos_of_neg hc hg_neg
  exact div_pos_of_neg_of_neg hnum_neg (blowupCircleDenom_lt_zero k ψ)

/-- Piecewise linear map on `ℝ` sending `0 ↦ 0`, `a ↦ b`, and `π ↦ π`. -/
noncomputable def pwLinear (a b x : ℝ) : ℝ :=
  if x ≤ a then (b / a) * x else b + ((Real.pi - b) / (Real.pi - a)) * (x - a)

/-- Continuity of the piecewise linear homeomorphism helper `pwLinear`. -/
theorem continuous_pwLinear {a b : ℝ} (ha : a ∈ Set.Ioo 0 Real.pi) :
    Continuous (pwLinear a b) := by
  unfold pwLinear
  refine continuous_if_le (continuous_id : Continuous (fun x : ℝ ↦ x)) continuous_const ?_ ?_ ?_
  · exact (continuous_const.mul continuous_id).continuousOn
  · exact (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  · intro x hx
    have hxa : x = a := hx
    have ha0 : a ≠ 0 := ne_of_gt ha.1
    simp [hxa, div_mul_cancel₀ _ ha0]

/-- `pwLinear a b` is strictly increasing whenever `a, b ∈ (0, π)`. -/
theorem strictMono_pwLinear {a b : ℝ} (ha : a ∈ Set.Ioo 0 Real.pi)
    (hb : b ∈ Set.Ioo 0 Real.pi) : StrictMono (pwLinear a b) := by
  intro x y hxy
  have h1 : 0 < b / a := div_pos hb.1 ha.1
  have h2 : 0 < (Real.pi - b) / (Real.pi - a) := div_pos (sub_pos.mpr hb.2) (sub_pos.mpr ha.2)
  unfold pwLinear
  split_ifs with hxa hya hya
  · exact mul_lt_mul_of_pos_left hxy h1
  · push Not at hya
    have hm := mul_le_mul_of_nonneg_left hxa (le_of_lt h1)
    rw [div_mul_cancel₀ _ (ne_of_gt ha.1)] at hm
    linarith [mul_pos h2 (sub_pos.mpr hya)]
  · exact absurd (le_of_lt (lt_of_lt_of_le hxy hya)) hxa
  · push Not at hxa hya
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a) h2]

/-- Range invariance of `pwLinear` on `[0, π]`. -/
theorem pwLinear_mem_Icc {a b x : ℝ} (ha : a ∈ Set.Ioo 0 Real.pi)
    (hb : b ∈ Set.Ioo 0 Real.pi) (hx : x ∈ Set.Icc 0 Real.pi) :
    pwLinear a b x ∈ Set.Icc 0 Real.pi := by
  have hm := (strictMono_pwLinear ha hb).monotone
  have h0 : pwLinear a b 0 = 0 := by simp [pwLinear, le_of_lt ha.1]
  have hpi : pwLinear a b Real.pi = Real.pi := by
    rw [pwLinear, ite_eq_right (not_le.mpr ha.2),
      div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt ha.2))]
    ring
  exact ⟨h0 ▸ hm hx.1, hpi ▸ hm hx.2⟩

/-- Inverse cancellation for `pwLinear`. -/
theorem pwLinear_comp_cancel {a b x : ℝ} (ha : a ∈ Set.Ioo 0 Real.pi)
    (hb : b ∈ Set.Ioo 0 Real.pi) : pwLinear b a (pwLinear a b x) = x := by
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have hb0 : b ≠ 0 := ne_of_gt hb.1
  have hap : Real.pi - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt ha.2)
  have hbp : Real.pi - b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb.2)
  unfold pwLinear
  by_cases hxa : x ≤ a
  · have hle : (b / a) * x ≤ b := by
      have h1 := mul_le_mul_of_nonneg_left hxa (div_nonneg (le_of_lt hb.1) (le_of_lt ha.1))
      rwa [div_mul_cancel₀ _ ha0] at h1
    simp only [hxa, ↓reduceIte, hle]; field_simp [ha0, hb0]
  · push Not at hxa
    have hgt : b < b + (Real.pi - b) / (Real.pi - a) * (x - a) := by
      linarith [mul_pos (div_pos (sub_pos.mpr hb.2) (sub_pos.mpr ha.2)) (sub_pos.mpr hxa)]
    simp only [not_le.mpr hxa, ↓reduceIte, not_le.mpr hgt]; field_simp [hap, hbp]; ring

/-- Explicit orientation-preserving homeomorphism of `[0, π]` mapping `0 ↦ 0`,
`interiorEq k ↦ interiorEq 0 (= 3π / 4)`, and `π ↦ π`, realizing the topological equivalence
between `blowupCircleVF k` and the regular system `blowupCircleVF 0`. -/
@[expose] noncomputable def circleConjugacy (k : ℕ) :
    Set.Icc (0 : ℝ) Real.pi ≃ₜ Set.Icc (0 : ℝ) Real.pi where
  toFun x := ⟨pwLinear (interiorEq k) (interiorEq 0) x.1,
    pwLinear_mem_Icc (interiorEq_mem_Ioo k) (interiorEq_mem_Ioo 0) x.2⟩
  invFun y := ⟨pwLinear (interiorEq 0) (interiorEq k) y.1,
    pwLinear_mem_Icc (interiorEq_mem_Ioo 0) (interiorEq_mem_Ioo k) y.2⟩
  left_inv _ := Subtype.ext (pwLinear_comp_cancel (interiorEq_mem_Ioo k) (interiorEq_mem_Ioo 0))
  right_inv _ := Subtype.ext (pwLinear_comp_cancel (interiorEq_mem_Ioo 0) (interiorEq_mem_Ioo k))
  continuous_toFun :=
    ((continuous_pwLinear (interiorEq_mem_Ioo k)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_pwLinear (interiorEq_mem_Ioo 0)).comp continuous_subtype_val).subtype_mk _

/-- Unfolding lemma for `circleConjugacy`. -/
theorem circleConjugacy_coe_apply (k : ℕ) (x : Set.Icc (0 : ℝ) Real.pi) :
    (circleConjugacy k x : ℝ) = pwLinear (interiorEq k) (interiorEq 0) x.1 := rfl

/-- `circleConjugacy k` fixes the lower boundary equilibrium `0`. -/
@[simp]
theorem circleConjugacy_zero (k : ℕ) :
    (circleConjugacy k ⟨0, ⟨le_refl 0, le_of_lt Real.pi_pos⟩⟩ : ℝ) = 0 := by
  have hle : (0 : ℝ) ≤ interiorEq k := le_of_lt (interiorEq_mem_Ioo k).1
  simp [circleConjugacy_coe_apply, pwLinear, hle]

/-- `circleConjugacy k` maps `interiorEq k` to `interiorEq 0 = 3π / 4`. -/
@[simp]
theorem circleConjugacy_interiorEq (k : ℕ) :
    (circleConjugacy k ⟨interiorEq k, Set.Ioo_subset_Icc_self (interiorEq_mem_Ioo k)⟩ : ℝ) =
      interiorEq 0 := by
  have hne : interiorEq k ≠ 0 := ne_of_gt (interiorEq_mem_Ioo k).1
  simp [circleConjugacy_coe_apply, pwLinear, div_mul_cancel₀ _ hne]

/-- `circleConjugacy k` fixes the upper boundary equilibrium `π`. -/
@[simp]
theorem circleConjugacy_pi (k : ℕ) :
    (circleConjugacy k ⟨Real.pi, ⟨le_of_lt Real.pi_pos, le_refl Real.pi⟩⟩ : ℝ) = Real.pi := by
  have hlt : interiorEq k < Real.pi := (interiorEq_mem_Ioo k).2
  have hne : Real.pi - interiorEq k ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  rw [circleConjugacy_coe_apply, pwLinear, ite_eq_right (not_le.mpr hlt), div_mul_cancel₀ _ hne]
  ring

/-- `circleConjugacy k` preserves the sign (hence equilibrium set and orbit orientation) of the
desingularized vector field everywhere on `[0, π]`. -/
theorem circleConjugacy_sign_eq (k : ℕ) (ψ : Set.Icc (0 : ℝ) Real.pi) :
    SignType.sign (blowupCircleVF 0 (circleConjugacy k ψ : ℝ)) =
      SignType.sign (blowupCircleVF k ψ.1) := by
  have ha := interiorEq_mem_Ioo k
  have hm := strictMono_pwLinear ha (interiorEq_mem_Ioo 0)
  rcases lt_trichotomy ψ.1 (interiorEq k) with hlt | heq | hgt
  · rcases eq_or_lt_of_le ψ.2.1 with h0 | hpos
    · have hsub : ψ = ⟨0, ⟨le_refl 0, le_of_lt Real.pi_pos⟩⟩ := Subtype.ext h0.symm
      subst hsub
      rw [circleConjugacy_zero, blowupCircleVF_zero, blowupCircleVF_zero]
    · have hy_pos : 0 < (circleConjugacy k ψ : ℝ) := by
        simpa [circleConjugacy_coe_apply, pwLinear, le_of_lt ha.1] using hm hpos
      have hy_lt : (circleConjugacy k ψ : ℝ) < interiorEq 0 := by
        have hi := circleConjugacy_interiorEq k
        rw [circleConjugacy_coe_apply] at hi ⊢; exact (hm hlt).trans_eq hi
      rw [sign_neg (blowupCircleVF_neg_of_Ioo_left 0 ⟨hy_pos, hy_lt⟩),
        sign_neg (blowupCircleVF_neg_of_Ioo_left k ⟨hpos, hlt⟩)]
  · have hsub : ψ = ⟨interiorEq k, Set.Ioo_subset_Icc_self ha⟩ := Subtype.ext heq
    subst hsub
    rw [circleConjugacy_interiorEq, blowupCircleVF_interiorEq, blowupCircleVF_interiorEq]
  · rcases eq_or_lt_of_le ψ.2.2 with hpi | hltpi
    · have hsub : ψ = ⟨Real.pi, ⟨le_of_lt Real.pi_pos, le_refl Real.pi⟩⟩ := Subtype.ext hpi
      subst hsub
      rw [circleConjugacy_pi, blowupCircleVF_pi, blowupCircleVF_pi]
    · have hy_gt : interiorEq 0 < (circleConjugacy k ψ : ℝ) := by
        have hi := circleConjugacy_interiorEq k
        rw [circleConjugacy_coe_apply] at hi ⊢; exact hi.symm.trans_lt (hm hgt)
      have hy_lt : (circleConjugacy k ψ : ℝ) < Real.pi := by
        have hp := circleConjugacy_pi k
        rw [circleConjugacy_coe_apply] at hp ⊢; exact (hm hltpi).trans_eq hp
      rw [sign_pos (blowupCircleVF_pos_of_Ioo_right 0 ⟨hy_gt, hy_lt⟩),
        sign_pos (blowupCircleVF_pos_of_Ioo_right k ⟨hgt, hltpi⟩)]

/-- `circleConjugacy k` conjugates the equilibrium set of `blowupCircleVF k` to that of
`blowupCircleVF 0` on `[0, π]`. -/
theorem circleConjugacy_eq_zero_iff (k : ℕ) (ψ : Set.Icc (0 : ℝ) Real.pi) :
    blowupCircleVF 0 (circleConjugacy k ψ : ℝ) = 0 ↔ blowupCircleVF k ψ.1 = 0 := by
  have h := circleConjugacy_sign_eq k ψ
  exact ⟨fun h0 ↦ sign_eq_zero_iff.mp ((h0 ▸ h).symm.trans sign_zero),
    fun h0 ↦ sign_eq_zero_iff.mp ((h0 ▸ h).trans sign_zero)⟩

end TopologicalEquivalence

/-! ### Companion Normal Forms `\dot x = x ^ (2k + 1) - ε` and `\dot x = x ^ (2k + 1)` -/

section CompanionNormalForms

/-- Desingularized angular vector field on `[0, π]` for `\dot x = x ^ (2k + 1) - ε`, `\dot ε = 0`,
related to `blowupCircleVF k` via `ψ ↦ π - ψ`. -/
@[expose] noncomputable def blowupCircleVFMinus (k : ℕ) (ψ : ℝ) : ℝ :=
  -blowupCircleVF k (Real.pi - ψ)

theorem blowupCircleVFMinus_def (k : ℕ) (ψ : ℝ) :
    blowupCircleVFMinus k ψ = -blowupCircleVF k (Real.pi - ψ) := rfl

/-- Radial coefficient in the weighted cylindrical blow-up of `\dot x = x ^ (2k + 1) - ε`,
`\dot ε = 0`. -/
@[expose] noncomputable def blowupRadialVFMinus (k : ℕ) (ψ : ℝ) : ℝ :=
  blowupRadialVF k (Real.pi - ψ)

theorem blowupRadialVFMinus_def (k : ℕ) (ψ : ℝ) :
    blowupRadialVFMinus k ψ = blowupRadialVF k (Real.pi - ψ) := rfl

/-- Weighted cylindrical blow-up pullback for `\dot x = x ^ (2k + 1) - ε`, `\dot y = α * ε`,
`\dot ε = 0` under `x = r cos ψ` and `ε = r ^ (2k + 1) sin ψ`. -/
theorem blowup_minus_system_pullback (k : ℕ) (α : ℝ) {r ψ y : ℝ → ℝ} {t : ℝ}
    (hr : HasDerivAt r (r t ^ (2 * k + 1) * blowupRadialVFMinus k (ψ t)) t)
    (hψ : HasDerivAt ψ (r t ^ (2 * k) * blowupCircleVFMinus k (ψ t)) t)
    (hy : HasDerivAt y (α * (r t ^ (2 * k + 1) * Real.sin (ψ t))) t) :
    HasDerivAt (fun s ↦ r s * Real.cos (ψ s))
      ((r t * Real.cos (ψ t)) ^ (2 * k + 1) - r t ^ (2 * k + 1) * Real.sin (ψ t)) t ∧
    HasDerivAt y (α * (r t ^ (2 * k + 1) * Real.sin (ψ t))) t ∧
    HasDerivAt (fun s ↦ r s ^ (2 * k + 1) * Real.sin (ψ s)) 0 t := by
  let ψ' : ℝ → ℝ := fun s ↦ Real.pi - ψ s
  rw [blowupRadialVFMinus_def] at hr
  have hr' : HasDerivAt r (r t ^ (2 * k + 1) * blowupRadialVF k (ψ' t)) t := hr
  have hψ' : HasDerivAt ψ' (r t ^ (2 * k) * blowupCircleVF k (ψ' t)) t :=
    (hψ.const_sub Real.pi).congr_deriv (by rw [blowupCircleVFMinus_def]; ring)
  have hy' : HasDerivAt y (α * (r t ^ (2 * k + 1) * Real.sin (ψ' t))) t := by
    dsimp only [ψ']; rwa [Real.sin_pi_sub]
  obtain ⟨hx', _, hε'⟩ := blowup_simple_system_pullback k α (ψ := ψ') hr' hψ' hy'
  refine ⟨?_, hy, ?_⟩
  · have hx_neg := hx'.fun_neg
    dsimp only [ψ'] at hx_neg
    have hfun : (fun s ↦ -(r s * Real.cos (Real.pi - ψ s))) = fun s ↦ r s * Real.cos (ψ s) := by
      ext s; rw [Real.cos_pi_sub]; ring
    rw [hfun] at hx_neg
    refine hx_neg.congr_deriv ?_
    have hodd := Odd.neg_pow (⟨k, rfl⟩ : Odd (2 * k + 1)) (r t * Real.cos (ψ t))
    rw [Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, hodd]; ring
  · dsimp only [ψ'] at hε'
    have hfun : (fun s ↦ r s ^ (2 * k + 1) * Real.sin (Real.pi - ψ s)) =
        fun s ↦ r s ^ (2 * k + 1) * Real.sin (ψ s) := by ext s; rw [Real.sin_pi_sub]
    rwa [hfun] at hε'

@[simp]
theorem blowupCircleVFMinus_zero (k : ℕ) : blowupCircleVFMinus k 0 = 0 := by
  simp [blowupCircleVFMinus_def]

@[simp]
theorem blowupCircleVFMinus_pi (k : ℕ) : blowupCircleVFMinus k Real.pi = 0 := by
  simp [blowupCircleVFMinus_def]

private theorem hasDerivAt_blowupCircleVFMinus_of {k : ℕ} {ψ d : ℝ}
    (h : HasDerivAt (blowupCircleVF k) d (Real.pi - ψ)) :
    HasDerivAt (blowupCircleVFMinus k) d ψ := by
  have hsub : HasDerivAt (fun x ↦ Real.pi - x) (-1) ψ := by
    simpa using (hasDerivAt_id ψ).const_sub Real.pi
  exact (show blowupCircleVFMinus k = fun x ↦ -blowupCircleVF k (Real.pi - x) from rfl) ▸
    ((h.comp ψ hsub).neg.congr_deriv (by ring))

/-- Derivative of `blowupCircleVFMinus k` at `ψ = 0` equals `-(2k + 1) < 0` (hyperbolic sink). -/
theorem hasDerivAt_blowupCircleVFMinus_zero (k : ℕ) :
    HasDerivAt (blowupCircleVFMinus k) (-(2 * k + 1 : ℝ)) 0 :=
  hasDerivAt_blowupCircleVFMinus_of ((sub_zero Real.pi).symm ▸ hasDerivAt_blowupCircleVF_pi k)

/-- Derivative of `blowupCircleVFMinus k` at `ψ = π` equals `-(2k + 1) < 0` (hyperbolic sink). -/
theorem hasDerivAt_blowupCircleVFMinus_pi (k : ℕ) :
    HasDerivAt (blowupCircleVFMinus k) (-(2 * k + 1 : ℝ)) Real.pi :=
  hasDerivAt_blowupCircleVFMinus_of ((sub_self Real.pi).symm ▸ hasDerivAt_blowupCircleVF_zero k)

/-- For `blowupCircleVFMinus k`, `π - interiorEq k` lies strictly in `(0, π / 2)`. -/
theorem pi_sub_interiorEq_mem_Ioo_pi_div_two (k : ℕ) :
    Real.pi - interiorEq k ∈ Set.Ioo 0 (Real.pi / 2) := by
  have h := interiorEq_mem_Ioo_pi_div_two k
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- `π - interiorEq k` lies strictly in `(0, π)`. -/
theorem pi_sub_interiorEq_mem_Ioo (k : ℕ) : Real.pi - interiorEq k ∈ Set.Ioo 0 Real.pi :=
  ⟨(pi_sub_interiorEq_mem_Ioo_pi_div_two k).1,
    by linarith [(pi_sub_interiorEq_mem_Ioo_pi_div_two k).2, Real.pi_pos]⟩

@[simp]
theorem blowupCircleVFMinus_pi_sub_interiorEq (k : ℕ) :
    blowupCircleVFMinus k (Real.pi - interiorEq k) = 0 := by
  simp [blowupCircleVFMinus_def]

/-- `π - interiorEq k` is the unique interior equilibrium of `blowupCircleVFMinus k` in `(0, π)`. -/
theorem existsUnique_interior_eq_minus (k : ℕ) :
    ∃! ψ ∈ Set.Ioo 0 Real.pi, blowupCircleVFMinus k ψ = 0 := by
  refine ⟨Real.pi - interiorEq k,
    ⟨pi_sub_interiorEq_mem_Ioo k, blowupCircleVFMinus_pi_sub_interiorEq k⟩, ?_⟩
  intro y ⟨hy, hvf⟩
  rw [blowupCircleVFMinus_def, neg_eq_zero] at hvf
  have hsub := eq_interiorEq_of_mem_Ioo k ⟨by linarith [hy.2], by linarith [hy.1]⟩ hvf
  linarith

/-- The unique interior equilibrium `π - interiorEq k` of `blowupCircleVFMinus k` is a hyperbolic
source. -/
theorem hasDerivAt_blowupCircleVFMinus_interior_pos (k : ℕ) :
    ∃ d > 0, HasDerivAt (blowupCircleVFMinus k) d (Real.pi - interiorEq k) := by
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_blowupCircleVF_interiorEq_pos k
  exact ⟨d, hd_pos,
    hasDerivAt_blowupCircleVFMinus_of ((sub_sub_cancel Real.pi (interiorEq k)).symm ▸ hd)⟩

/-- Orientation-reversing involution `ψ ↦ π - ψ` on `[0, π]`. -/
@[expose] noncomputable def reflectIcc : Set.Icc (0 : ℝ) Real.pi ≃ₜ Set.Icc (0 : ℝ) Real.pi where
  toFun x := ⟨Real.pi - x.1, ⟨sub_nonneg.mpr x.2.2, sub_le_self _ x.2.1⟩⟩
  invFun x := ⟨Real.pi - x.1, ⟨sub_nonneg.mpr x.2.2, sub_le_self _ x.2.1⟩⟩
  left_inv x := Subtype.ext (sub_sub_cancel Real.pi x.1)
  right_inv x := Subtype.ext (sub_sub_cancel Real.pi x.1)
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- Explicit orientation-preserving homeomorphism of `[0, π]` conjugating `blowupCircleVFMinus k`
to `blowupCircleVFMinus 0`. -/
@[expose] noncomputable def circleConjugacyMinus (k : ℕ) :
    Set.Icc (0 : ℝ) Real.pi ≃ₜ Set.Icc (0 : ℝ) Real.pi :=
  (reflectIcc.trans (circleConjugacy k)).trans reflectIcc

theorem circleConjugacyMinus_coe_apply (k : ℕ) (x : Set.Icc (0 : ℝ) Real.pi) :
    (circleConjugacyMinus k x : ℝ) = Real.pi - (circleConjugacy k (reflectIcc x) : ℝ) := rfl

/-- `circleConjugacyMinus k` is strictly increasing (orientation-preserving) on `[0, π]`. -/
theorem strictMono_circleConjugacyMinus (k : ℕ) : StrictMono (circleConjugacyMinus k) :=
  fun _ _ hxy ↦ sub_lt_sub_left
    (strictMono_pwLinear (interiorEq_mem_Ioo k) (interiorEq_mem_Ioo 0)
      (sub_lt_sub_left (show (_ : ℝ) < _ from hxy) Real.pi)) Real.pi

@[simp]
theorem circleConjugacyMinus_zero (k : ℕ) :
    (circleConjugacyMinus k ⟨0, ⟨le_refl 0, le_of_lt Real.pi_pos⟩⟩ : ℝ) = 0 := by
  have hr : reflectIcc ⟨0, ⟨le_refl 0, le_of_lt Real.pi_pos⟩⟩ =
      ⟨Real.pi, ⟨le_of_lt Real.pi_pos, le_refl Real.pi⟩⟩ := Subtype.ext (sub_zero Real.pi)
  rw [circleConjugacyMinus_coe_apply, hr, circleConjugacy_pi, sub_self]

@[simp]
theorem circleConjugacyMinus_pi_sub_interiorEq (k : ℕ) :
    (circleConjugacyMinus k ⟨Real.pi - interiorEq k,
      Set.Ioo_subset_Icc_self (pi_sub_interiorEq_mem_Ioo k)⟩ : ℝ) = Real.pi / 4 := by
  have hr : reflectIcc ⟨Real.pi - interiorEq k,
      Set.Ioo_subset_Icc_self (pi_sub_interiorEq_mem_Ioo k)⟩ =
      ⟨interiorEq k, Set.Ioo_subset_Icc_self (interiorEq_mem_Ioo k)⟩ :=
    Subtype.ext (sub_sub_cancel Real.pi (interiorEq k))
  rw [circleConjugacyMinus_coe_apply, hr, circleConjugacy_interiorEq, interiorEq_zero]; ring

@[simp]
theorem circleConjugacyMinus_pi (k : ℕ) :
    (circleConjugacyMinus k ⟨Real.pi, ⟨le_of_lt Real.pi_pos, le_refl Real.pi⟩⟩ : ℝ) = Real.pi := by
  have hr : reflectIcc ⟨Real.pi, ⟨le_of_lt Real.pi_pos, le_refl Real.pi⟩⟩ =
      ⟨0, ⟨le_refl 0, le_of_lt Real.pi_pos⟩⟩ := Subtype.ext (sub_self Real.pi)
  rw [circleConjugacyMinus_coe_apply, hr, circleConjugacy_zero, sub_zero]

/-- `circleConjugacyMinus k` preserves the sign (hence equilibria and orbit orientation) of
`blowupCircleVFMinus` everywhere on `[0, π]`. -/
theorem circleConjugacyMinus_sign_eq (k : ℕ) (ψ : Set.Icc (0 : ℝ) Real.pi) :
    SignType.sign (blowupCircleVFMinus 0 (circleConjugacyMinus k ψ : ℝ)) =
      SignType.sign (blowupCircleVFMinus k ψ.1) := by
  have hrefl : Real.pi - ψ.1 = (reflectIcc ψ : ℝ) := rfl
  rw [blowupCircleVFMinus_def, blowupCircleVFMinus_def, circleConjugacyMinus_coe_apply,
    sub_sub_cancel, hrefl, Left.sign_neg, Left.sign_neg, circleConjugacy_sign_eq k (reflectIcc ψ)]

/-- Every odd power `x ↦ x ^ (2k + 1)` is surjective on `ℝ`. -/
theorem surjective_odd_pow (k : ℕ) : Function.Surjective (fun x : ℝ ↦ x ^ (2 * k + 1)) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → ∃ x : ℝ, x ^ (2 * k + 1) = y := fun y hy ↦ by
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (2 * k + 1)) (Set.Icc 0 (y + 1)) :=
      (continuous_pow (2 * k + 1)).continuousOn
    have htop : y ≤ (y + 1) ^ (2 * k + 1) :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _))
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith) hcont ⟨by simp [hy], htop⟩
    exact ⟨x, hx⟩
  intro y
  rcases le_or_gt 0 y with hy | hy
  · exact hnonneg y hy
  · obtain ⟨x, hx⟩ := hnonneg (-y) (by linarith)
    exact ⟨-x, by dsimp only; rw [Odd.neg_pow (⟨k, rfl⟩ : Odd (2 * k + 1)) x, hx, neg_neg]⟩

/-- Explicit orientation-preserving homeomorphism `x ↦ x ^ (2k + 1)` on `ℝ` realizing the
topological equivalence between `\dot x = x ^ (2k + 1)` and `\dot x = x`. -/
@[expose] noncomputable def oddPowHomeomorph (k : ℕ) : ℝ ≃ₜ ℝ :=
  ((Odd.strictMono_pow (⟨k, rfl⟩ : Odd (2 * k + 1))).orderIsoOfSurjective
    (fun x : ℝ ↦ x ^ (2 * k + 1)) (surjective_odd_pow k)).toHomeomorph

@[simp]
theorem oddPowHomeomorph_apply (k : ℕ) (x : ℝ) : oddPowHomeomorph k x = x ^ (2 * k + 1) := rfl

/-- `oddPowHomeomorph k` is strictly increasing (orientation-preserving) on `ℝ`. -/
theorem strictMono_oddPowHomeomorph (k : ℕ) : StrictMono (oddPowHomeomorph k) :=
  Odd.strictMono_pow (⟨k, rfl⟩ : Odd (2 * k + 1))

/-- `oddPowHomeomorph k` fixes the unique equilibrium `0`. -/
theorem oddPowHomeomorph_zero (k : ℕ) : oddPowHomeomorph k 0 = 0 := by simp

/-- Any odd power `x ^ (2k + 1)` has the same `SignType.sign` as `x` everywhere on `ℝ`. -/
theorem sign_odd_pow (k : ℕ) (x : ℝ) : SignType.sign (x ^ (2 * k + 1)) = SignType.sign x := by
  have hm : StrictMono (fun y : ℝ ↦ y ^ (2 * k + 1)) :=
    Odd.strictMono_pow (⟨k, rfl⟩ : Odd (2 * k + 1))
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hp : x ^ (2 * k + 1) < 0 := by simpa using hm hlt
    rw [sign_neg hp, sign_neg hlt]
  · simp
  · have hp : 0 < x ^ (2 * k + 1) := by simpa using hm hgt
    rw [sign_pos hp, sign_pos hgt]

/-- `oddPowHomeomorph k` preserves `SignType.sign` everywhere on `ℝ`, establishing exact
topological equivalence of `\dot x = x ^ (2k + 1)` and `\dot x = x` on `ℝ`. -/
theorem oddPowHomeomorph_sign_eq (k : ℕ) (x : ℝ) :
    SignType.sign (oddPowHomeomorph k x) = SignType.sign x := by
  rw [oddPowHomeomorph_apply, sign_odd_pow]

end CompanionNormalForms

/-! ### Even-Power Persistence Contrast -/

section EvenPowerContrast

/-- For `k ≥ 1` and `a > 0`, the perturbed even-power equation `x ^ (2k) + a = 0` has no real
solutions (the critical variety disappears). -/
theorem even_pow_add_const_roots_pos {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    {x : ℝ | x ^ (2 * k) + a = 0} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  have hnn : 0 ≤ x ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) k
  have hk_pos : 0 < k := hk
  linarith

/-- For `k ≥ 1` and `a = 0`, the equation `x ^ (2k) + 0 = 0` has the unique real solution `0`. -/
theorem even_pow_add_const_roots_zero {k : ℕ} (hk : 1 ≤ k) :
    {x : ℝ | x ^ (2 * k) + 0 = 0} = {0} := by
  ext x
  have h2k : 2 * k ≠ 0 := by omega
  simp [pow_eq_zero_iff h2k]

/-- For `k ≥ 1` and `a < 0`, the perturbed even-power equation `x ^ (2k) + a = 0` has exactly two
opposite nonzero real solutions `{-r, r}` (the critical variety doubles). -/
theorem even_pow_add_const_roots_neg {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : a < 0) :
    ∃ r > 0, {x : ℝ | x ^ (2 * k) + a = 0} = {-r, r} := by
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := by
    exact_mod_cast (by omega : 0 < 2 * k)
  have h2k_ne : (2 * k : ℝ) ≠ 0 := by positivity
  set r : ℝ := (-a) ^ (1 / (2 * k : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (neg_pos.mpr ha) _
  have hr_pow : r ^ (2 * k) = -a := by
    calc
      r ^ (2 * k) = r ^ ((2 * k : ℕ) : ℝ) := (Real.rpow_natCast r (2 * k)).symm
      _ = ((-a) ^ (1 / (2 * k : ℝ))) ^ (2 * k : ℝ) := by
          change ((-a) ^ (1 / (2 * k : ℝ))) ^ ((2 * k : ℕ) : ℝ) = _
          rw [Nat.cast_mul, Nat.cast_ofNat]
      _ = (-a) ^ ((1 / (2 * k : ℝ)) * (2 * k : ℝ)) :=
          (Real.rpow_mul (le_of_lt (neg_pos.mpr ha)) _ _).symm
      _ = (-a) ^ (1 : ℝ) := by rw [one_div_mul_cancel h2k_ne]
      _ = -a := Real.rpow_one (-a)
  refine ⟨r, hr_pos, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hpow_eq : |x| ^ (2 * k) = r ^ (2 * k) := by
      rw [hr_pow, pow_mul, sq_abs, ← pow_mul]; linarith
    have habs : |x| = r := (pow_left_strictMonoOn₀ (M₀ := ℝ) (by omega : 2 * k ≠ 0)).injOn
      (abs_nonneg x) (le_of_lt hr_pos) hpow_eq
    exact (eq_or_eq_neg_of_abs_eq habs).symm
  · rintro (rfl | rfl)
    · rw [pow_mul, neg_sq, ← pow_mul, hr_pow]; ring
    · rw [hr_pow]; ring

end EvenPowerContrast

end Papers.arxiv_2304_10822.Desingularization

end
