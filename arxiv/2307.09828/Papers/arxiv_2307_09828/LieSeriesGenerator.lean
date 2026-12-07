module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Meljanac, S. Mignemi, "Realizations of
   the Yang-Poisson model on canonical phase space", arXiv:2307.09828 (v2),
   https://arxiv.org/abs/2307.09828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09828.PhaseSpaceRealizations
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Lie-Series Generator and Directional Lie Derivative Action

Formalization of the canonical Lie-series generator `G(x, p)` from Section 3 of Meljanac and
Mignemi, *Realizations of the Yang-Poisson model on canonical phase space* (`arXiv:2307.09828v2`),
its closed-form logarithmic-arctangent expression, uniqueness of its radial profile, its convergent
power series expansion for `|z| < 1`, and the exact action of `L_G = {G, ·}` and its iterates on
phase-space functions.

## Main declarations

- `lieGenRadial`, `hasDerivAt_lieGenRadial`, `contDiff_lieGenRadial`,
  `exp_neg_two_mul_eq_one_add_sq_iff`, `eq_lieGenRadial_of_hasDerivAt`, `lieGenerator`,
  `eq_lieGenerator_of_hasDerivAt`, `contDiff_lieGenerator`: radial profile
  `z (1 - (1 / 2) ln(1 + z²)) - arctan z`, uniqueness under `γ(0) = 0` and
  `γ'(z) = -(1 / 2) ln(1 + z²)`, and canonical generator `G(x, p) = (α β)⁻¹ lieGenRadial z`.
- `lieGenCoeff`, `lieGenMode`, `hasSum_neg_half_log_one_add_sq`, `hasSum_lieGenRadial`,
  `hasSum_lieGenerator`: series coefficients `Q_k = (-1)^k / (2 k)`, homogeneous modes
  `g_{2k} = Q_k (x · p)^{2k + 1} / (2 k + 1)`, and convergent `HasSum` identities for `|z| < 1`.
- `lieDerivAt`, `lieDerivAt_lieGenerator_eq`, `lieDerivAt_lieGenerator_posCoord`,
  `lieDerivAt_lieGenerator_momCoord`, `lieDerivAt_lieGenerator_posSq`,
  `lieDerivAt_lieGenerator_momSq`, `lieDerivAt_lieGenerator_ypZ`,
  `lieDerivAt_lieGenerator_phaseLorentzGen`: exact Lie derivative `L_G(F) = {G, F}` for all
  real couplings `α, β`.
- `lieDerivAt_lieGenerator_xHatAnsatz`, `neg_lieDerivAt_lieGenerator_pHatAnsatz`,
  `xMonomial`, `pMonomial`, `iterated_lieDerivAt_xMonomial`,
  `iterated_neg_lieDerivAt_pMonomial`: closed-form action of `L_G` on general radial ansätze and
  exact iterated Lie derivative formulas on `(p²)^m x_μ` and `(x²)^m p_μ`.

## Source correspondence

From `main.tex` (Section 3, eqs. (22), (24)-(27)):
- Lie derivative operator `L_G(F) = {G, F}` (eq. (24)): `lieDerivAt` and
  `lieDerivAt_lieGenerator_eq`.
- Unique radial generator determined by `{O(xHat^(0)_μ), pHat^(0)_ν} = η_{μν} h` (`φ₂ = 0`,
  `φ₁(z) = e^{-2 γ'(z)} - 1`, `γ(0) = 0`, eq. (22) & line 176):
  `exp_neg_two_mul_eq_one_add_sq_iff`, `eq_lieGenRadial_of_hasDerivAt`,
  `eq_lieGenerator_of_hasDerivAt`.
- Perturbative series `G = ∑_{n=1}^∞ α^{2n} β^{2n} g_{2n}` and `Q_n = (-1)^n / (2n)`
  (eqs. (25)-(26)): `lieGenCoeff`, `lieGenMode`, `hasSum_lieGenerator`.
- Exact closed form `G = (α β)⁻¹ [z (1 - (1/2) ln(1 + z²)) - arctan z]` (eq. (27)):
  `lieGenRadial`, `lieGenerator`, `hasDerivAt_lieGenRadial`.
-/

@[expose] public section

open scoped BigOperators Manifold ContDiff Topology

namespace Papers.arxiv_2307_09828

/-! ### 1. Closed-Form Lie Generator and Smoothness -/

section GeneratorClosedForm

/-- Radial profile `z (1 - (1 / 2) ln(1 + z²)) - arctan z` of the Lie generator `G`. -/
noncomputable def lieGenRadial (z : ℝ) : ℝ :=
  z * (1 - (1 / 2) * Real.log (1 + z ^ 2)) - Real.arctan z

/-- Definitional unfolding of `lieGenRadial`. -/
@[simp, grind =] theorem lieGenRadial_def (z : ℝ) :
    lieGenRadial z = z * (1 - (1 / 2) * Real.log (1 + z ^ 2)) - Real.arctan z := rfl

/-- Value `lieGenRadial 0 = 0`. -/
theorem lieGenRadial_zero : lieGenRadial 0 = 0 := by simp [lieGenRadial_def]

/-- Odd parity `lieGenRadial (-z) = -lieGenRadial z`. -/
theorem lieGenRadial_neg (z : ℝ) : lieGenRadial (-z) = -lieGenRadial z := by
  simp [lieGenRadial_def]
  ring

/-- Derivative `d/dz lieGenRadial z = -(1 / 2) ln(1 + z²)` for every `z : ℝ`. -/
theorem hasDerivAt_lieGenRadial (z : ℝ) :
    HasDerivAt lieGenRadial (-(1 / 2) * Real.log (1 + z ^ 2)) z := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add 1
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y ^ 2)) (2 * z / (1 + z ^ 2)) z :=
    h1.log (by positivity)
  have hinner : HasDerivAt (fun y : ℝ ↦ 1 - (1 / 2) * Real.log (1 + y ^ 2))
      (-(1 / 2) * (2 * z / (1 + z ^ 2))) z :=
    ((hasDerivAt_const z 1).sub (hlog.const_mul (1 / 2))).congr_deriv (by ring)
  have hprod : HasDerivAt (fun y : ℝ ↦ y * (1 - (1 / 2) * Real.log (1 + y ^ 2)))
      (1 * (1 - (1 / 2) * Real.log (1 + z ^ 2)) + z * (-(1 / 2) * (2 * z / (1 + z ^ 2)))) z :=
    (hasDerivAt_id z).mul hinner
  refine (hprod.sub (Real.hasDerivAt_arctan z)).congr_deriv ?_
  have hpos : (1 : ℝ) + z ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Smoothness of `lieGenRadial` on all of `ℝ`. -/
theorem contDiff_lieGenRadial : ContDiff ℝ ∞ lieGenRadial := by
  have hlog : ContDiff ℝ ∞ (fun z : ℝ ↦ Real.log (1 + z ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).log fun z ↦ by positivity
  exact (contDiff_id.mul (contDiff_const.sub (contDiff_const.mul hlog))).sub
    Real.contDiff_arctan

/-- Characterization of the radial derivative `γ'(z) = d`: with `φ₂ = 0` and
`φ₁(z) = e^{-2 d} - 1`, the Yang-Poisson mixed-bracket relation `φ₁ φ₂ + φ₁ + φ₂ = z²` holds if
and only if `d = -(1 / 2) ln(1 + z²)`. -/
theorem exp_neg_two_mul_eq_one_add_sq_iff (d z : ℝ) :
    (Real.exp (-2 * d) - 1) * 0 + (Real.exp (-2 * d) - 1) + 0 = z ^ 2 ↔
      d = -(1 / 2) * Real.log (1 + z ^ 2) := by
  constructor
  · intro h
    have hexp : Real.exp (-2 * d) = 1 + z ^ 2 := by linarith
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp] at hlog
    linarith
  · rintro rfl
    have harg : -2 * (-(1 / 2) * Real.log (1 + z ^ 2)) = Real.log (1 + z ^ 2) := by ring
    rw [harg, Real.exp_log (by positivity : 0 < 1 + z ^ 2)]
    ring

/-- **Uniqueness of the radial Lie-series generator profile**: `lieGenRadial` is the unique
function `γ : ℝ → ℝ` satisfying `γ 0 = 0` and `dγ/dz = -(1 / 2) ln(1 + z²)` on `ℝ`. -/
theorem eq_lieGenRadial_of_hasDerivAt {γ : ℝ → ℝ} (h0 : γ 0 = 0)
    (hd : ∀ z : ℝ, HasDerivAt γ (-(1 / 2) * Real.log (1 + z ^ 2)) z) :
    γ = lieGenRadial := by
  ext z
  let F : ℝ → ℝ := fun y ↦ γ y - lieGenRadial y
  have hF : ∀ y : ℝ, HasDerivAt F 0 y := fun y ↦
    ((hd y).sub (hasDerivAt_lieGenRadial y)).congr_deriv (sub_self _)
  have hdiff : Differentiable ℝ F := fun y ↦ (hF y).differentiableAt
  have hconst : F z = F 0 :=
    is_const_of_deriv_eq_zero hdiff (fun y ↦ (hF y).deriv) z 0
  have hF0 : F 0 = 0 := by simp [F, h0]
  linarith [show F z = γ z - lieGenRadial z from rfl]

/-- Canonical phase-space Lie generator `G(x, p) = (α β)⁻¹ lieGenRadial z`. -/
noncomputable def lieGenerator (n : ℕ) (α β : ℝ) (w : PhaseSpace n) : ℝ :=
  (α * β)⁻¹ * lieGenRadial (ypZ n α β w)

/-- Definitional unfolding of `lieGenerator`. -/
@[simp, grind =] theorem lieGenerator_def (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    lieGenerator n α β w = (α * β)⁻¹ * lieGenRadial (ypZ n α β w) := rfl

/-- Uniqueness of `lieGenerator` among radial generators `w ↦ (α β)⁻¹ γ(z(w))` normalized by
`γ 0 = 0` with `γ'(z) = -(1 / 2) ln(1 + z²)`. -/
theorem eq_lieGenerator_of_hasDerivAt (n : ℕ) (α β : ℝ) {γ : ℝ → ℝ} (h0 : γ 0 = 0)
    (hd : ∀ z : ℝ, HasDerivAt γ (-(1 / 2) * Real.log (1 + z ^ 2)) z) :
    (fun w ↦ (α * β)⁻¹ * γ (ypZ n α β w)) = lieGenerator n α β := by
  rw [eq_lieGenRadial_of_hasDerivAt h0 hd]
  rfl

/-- Vanishing of `lieGenerator` when `α = 0`. -/
theorem lieGenerator_zero_left (n : ℕ) (β : ℝ) (w : PhaseSpace n) :
    lieGenerator n 0 β w = 0 := by simp [lieGenerator_def]

/-- Vanishing of `lieGenerator` when `β = 0`. -/
theorem lieGenerator_zero_right (n : ℕ) (α : ℝ) (w : PhaseSpace n) :
    lieGenerator n α 0 w = 0 := by simp [lieGenerator_def]

/-- Smoothness of `lieGenerator n α β` on all of `PhaseSpace n`. -/
theorem contDiff_lieGenerator (n : ℕ) (α β : ℝ) : ContDiff ℝ ∞ (lieGenerator n α β) :=
  contDiff_const.mul (contDiff_lieGenRadial.comp (contDiff_ypZ n α β))

end GeneratorClosedForm

/-! ### 2. Convergent Power Series Expansion of the Generator -/

section GeneratorSeries

/-- Series coefficient `Q_k = (-1)^k / (2 k)` for `k ≥ 1` (with `lieGenCoeff 0 = 0`). -/
noncomputable def lieGenCoeff (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (2 * k)

/-- Definitional unfolding of `lieGenCoeff`. -/
@[simp, grind =] theorem lieGenCoeff_def (k : ℕ) :
    lieGenCoeff k = (-1 : ℝ) ^ k / (2 * k) := rfl

/-- Value `lieGenCoeff 0 = 0`. -/
theorem lieGenCoeff_zero : lieGenCoeff 0 = 0 := by simp [lieGenCoeff_def]

/-- Homogeneous mode `g_{2k}(x, p) = Q_k (x · p)^{2k + 1} / (2 k + 1)` of degree `2 k + 1`. -/
noncomputable def lieGenMode (n k : ℕ) (w : PhaseSpace n) : ℝ :=
  lieGenCoeff k * posMomInner n w ^ (2 * k + 1) / (2 * k + 1)

/-- Definitional unfolding of `lieGenMode`. -/
@[simp, grind =] theorem lieGenMode_def (n k : ℕ) (w : PhaseSpace n) :
    lieGenMode n k w = lieGenCoeff k * posMomInner n w ^ (2 * k + 1) / (2 * k + 1) := rfl

/-- Logarithmic power series `∑_{k=1}^∞ Q_k z^{2k} = -(1 / 2) ln(1 + z²)` for `|z| < 1`. -/
theorem hasSum_neg_half_log_one_add_sq {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ lieGenCoeff (k + 1) * z ^ (2 * (k + 1)))
      (-(1 / 2) * Real.log (1 + z ^ 2)) := by
  have hnorm : ‖(z ^ 2 : ℂ)‖ < 1 := by
    have hsq : |z| ^ 2 < 1 := by nlinarith [abs_nonneg z]
    simpa [Real.norm_eq_abs] using hsq
  have hcsum := Complex.hasSum_taylorSeries_log hnorm
  have hrsum : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * z ^ (2 * n) / (n : ℝ))
      (Real.log (1 + z ^ 2)) := by
    have hre := Complex.reCLM.hasSum hcsum
    have hlog_eq : Complex.reCLM (Complex.log (1 + (z ^ 2 : ℂ))) = Real.log (1 + z ^ 2) := by
      have hcast : (1 + (z ^ 2 : ℂ)) = ((1 + z ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_log (by positivity : 0 ≤ 1 + z ^ 2)]
      simp
    rw [hlog_eq] at hre
    refine hre.congr_fun fun n ↦ ?_
    have hcast : ((-1 : ℂ) ^ (n + 1) * ((z : ℂ) ^ 2) ^ n / (n : ℂ)) =
        (((-1 : ℝ) ^ (n + 1) * z ^ (2 * n) / (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      rw [← pow_mul]
    rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]
  have hshift : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 2) * z ^ (2 * (k + 1)) / ((k + 1 : ℕ) : ℝ))
      (Real.log (1 + z ^ 2)) := by
    have h := (hasSum_nat_add_iff' 1).mpr hrsum
    simpa using h
  refine (hshift.mul_left (-(1 / 2) : ℝ)).congr_fun fun k ↦ ?_
  rw [lieGenCoeff_def]
  push_cast
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ (-1 : ℝ) (k + 1)]
  field_simp [hk1]

/-- Radial generator series `∑_{k=1}^∞ Q_k z^{2k+1} / (2k+1) = lieGenRadial z` for `|z| < 1`. -/
theorem hasSum_lieGenRadial {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ lieGenCoeff (k + 1) * z ^ (2 * (k + 1) + 1) / (2 * (k + 1) + 1))
      (lieGenRadial z) := by
  have hlog := (hasSum_neg_half_log_one_add_sq hz).mul_left z
  have harctan_raw := Real.hasSum_arctan (x := z) (by simpa [Real.norm_eq_abs] using hz)
  have harctan : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * z ^ (2 * (k + 1) + 1) /
      ((2 * (k + 1) + 1 : ℕ) : ℝ)) (Real.arctan z - z) := by
    have h := (hasSum_nat_add_iff' 1).mpr harctan_raw
    simpa using h
  have hdiff := hlog.sub harctan
  have hval : z * (-(1 / 2) * Real.log (1 + z ^ 2)) - (Real.arctan z - z) = lieGenRadial z := by
    rw [lieGenRadial_def]
    ring
  rw [hval] at hdiff
  refine hdiff.congr_fun fun k ↦ ?_
  rw [lieGenCoeff_def]
  push_cast
  have h2k : (2 : ℝ) * (k + 1) ≠ 0 := by positivity
  have h2k1 : (2 : ℝ) * (k + 1) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Full generator series `∑_{k=1}^∞ α^{2k} β^{2k} g_{2k}(x, p) = G(x, p)` for `|z| < 1`. -/
theorem hasSum_lieGenerator {n : ℕ} {α β : ℝ} (hab : α * β ≠ 0) {w : PhaseSpace n}
    (hz : |ypZ n α β w| < 1) :
    HasSum (fun k : ℕ ↦ α ^ (2 * (k + 1)) * β ^ (2 * (k + 1)) * lieGenMode n (k + 1) w)
      (lieGenerator n α β w) := by
  have hrad := (hasSum_lieGenRadial hz).mul_left (α * β)⁻¹
  rw [← lieGenerator_def] at hrad
  refine hrad.congr_fun fun k ↦ ?_
  rw [lieGenMode_def, ypZ_def]
  have hα : α ≠ 0 := left_ne_zero_of_mul hab
  have hβ : β ≠ 0 := right_ne_zero_of_mul hab
  have h2k1 : (2 : ℝ) * (k + 1) + 1 ≠ 0 := by positivity
  field_simp [hα, hβ, h2k1]
  push_cast
  ring

end GeneratorSeries

/-! ### 3. Action of the Lie Derivative Operator `L_G = {G, ·}` -/

section LieDerivativeAction

/-- First-order Lie derivative `L_G(F)(w) = {G, F}(w)` on canonical phase space. -/
noncomputable def lieDerivAt (n : ℕ) (G F : PhaseSpace n → ℝ) (w : PhaseSpace n) : ℝ :=
  canonicalBracketAt n G F w

/-- Definitional unfolding of `lieDerivAt`. -/
@[simp, grind =] theorem lieDerivAt_def (n : ℕ) (G F : PhaseSpace n → ℝ) (w : PhaseSpace n) :
    lieDerivAt n G F w = canonicalBracketAt n G F w := rfl

private lemma fderiv_lieGenerator_basisX (n : ℕ) (α β : ℝ) (k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (lieGenerator n α β) w (Pi.single k 1, 0) =
      -(1 / 2) * Real.log (1 + ypZ n α β w ^ 2) * minkowskiSign n k * w.2 k := by
  by_cases hab : α * β = 0
  · have hzero : lieGenerator n α β = 0 := by
      ext w'
      simp [lieGenerator_def, hab]
    have hz : ypZ n α β w = 0 := by simp [ypZ_def, hab]
    rw [hzero, hz]
    simp
  · have hd : HasFDerivAt (lieGenerator n α β)
        (((α * β)⁻¹ * (-(1 / 2) * Real.log (1 + ypZ n α β w ^ 2))) •
          fderiv ℝ (ypZ n α β) w) w := by
      have hcomp := (hasDerivAt_lieGenRadial (ypZ n α β w)).comp_hasFDerivAt w
        ((contDiff_ypZ n α β).contDiffAt.differentiableAt (by simp)).hasFDerivAt
      exact (hcomp.const_smul (α * β)⁻¹).congr_fderiv (smul_smul _ _ _)
    rw [hd.fderiv, smul_apply, smul_eq_mul, fderiv_ypZ_basisX]
    have hα : α ≠ 0 := left_ne_zero_of_mul hab
    have hβ : β ≠ 0 := right_ne_zero_of_mul hab
    field_simp [hα, hβ]

private lemma fderiv_lieGenerator_basisP (n : ℕ) (α β : ℝ) (k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (lieGenerator n α β) w (0, Pi.single k 1) =
      -(1 / 2) * Real.log (1 + ypZ n α β w ^ 2) * minkowskiSign n k * w.1 k := by
  by_cases hab : α * β = 0
  · have hzero : lieGenerator n α β = 0 := by
      ext w'
      simp [lieGenerator_def, hab]
    have hz : ypZ n α β w = 0 := by simp [ypZ_def, hab]
    rw [hzero, hz]
    simp
  · have hd : HasFDerivAt (lieGenerator n α β)
        (((α * β)⁻¹ * (-(1 / 2) * Real.log (1 + ypZ n α β w ^ 2))) •
          fderiv ℝ (ypZ n α β) w) w := by
      have hcomp := (hasDerivAt_lieGenRadial (ypZ n α β w)).comp_hasFDerivAt w
        ((contDiff_ypZ n α β).contDiffAt.differentiableAt (by simp)).hasFDerivAt
      exact (hcomp.const_smul (α * β)⁻¹).congr_fderiv (smul_smul _ _ _)
    rw [hd.fderiv, smul_apply, smul_eq_mul, fderiv_ypZ_basisP]
    have hα : α ≠ 0 := left_ne_zero_of_mul hab
    have hβ : β ≠ 0 := right_ne_zero_of_mul hab
    field_simp [hα, hβ]

/-- Explicit phase-space differential operator formula for `L_G(F) = {G, F}`:
`L_G(F)(w) = -(1 / 2) ln(1 + z²) ∑_k (p_k ∂F/∂p_k - x_k ∂F/∂x_k)`, valid for all `α, β : ℝ`. -/
theorem lieDerivAt_lieGenerator_eq (n : ℕ) (α β : ℝ) (F : PhaseSpace n → ℝ) (w : PhaseSpace n) :
    lieDerivAt n (lieGenerator n α β) F w =
      -(1 / 2) * Real.log (1 + ypZ n α β w ^ 2) *
        ∑ k : Fin n, (w.2 k * fderiv ℝ F w (0, Pi.single k 1) -
          w.1 k * fderiv ℝ F w (Pi.single k 1, 0)) := by
  rw [lieDerivAt_def, canonicalBracketAt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_lieGenerator_basisX, fderiv_lieGenerator_basisP]
  have hs : minkowskiSign n k * minkowskiSign n k = 1 := minkowskiSign_mul_self n k
  linear_combination
    (-(1 / 2) * Real.log (1 + ypZ n α β w ^ 2) *
      (w.2 k * fderiv ℝ F w (0, Pi.single k 1) - w.1 k * fderiv ℝ F w (Pi.single k 1, 0))) * hs

/-- Action of `L_G` on position coordinates: `L_G(x_μ) = (1 / 2) ln(1 + z²) x_μ`. -/
theorem lieDerivAt_lieGenerator_posCoord (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    lieDerivAt n (lieGenerator n α β) (posCoord n μ) w =
      (1 / 2) * Real.log (1 + ypZ n α β w ^ 2) * posCoord n μ w := by
  rw [lieDerivAt_def, canonicalBracketAt_posCoord_right, fderiv_lieGenerator_basisP]
  have hs : minkowskiSign n μ * minkowskiSign n μ = 1 := minkowskiSign_mul_self n μ
  rw [posCoord_def]
  linear_combination ((1 / 2) * Real.log (1 + ypZ n α β w ^ 2) * w.1 μ) * hs

/-- Action of `L_G` on momentum coordinates: `L_G(p_μ) = -(1 / 2) ln(1 + z²) p_μ`. -/
theorem lieDerivAt_lieGenerator_momCoord (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    lieDerivAt n (lieGenerator n α β) (momCoord n μ) w =
      -(1 / 2) * Real.log (1 + ypZ n α β w ^ 2) * momCoord n μ w := by
  rw [lieDerivAt_def, canonicalBracketAt_momCoord_right, fderiv_lieGenerator_basisX]
  have hs : minkowskiSign n μ * minkowskiSign n μ = 1 := minkowskiSign_mul_self n μ
  rw [momCoord_def]
  linear_combination (-(1 / 2) * Real.log (1 + ypZ n α β w ^ 2) * w.2 μ) * hs

/-- Action of `L_G` on `x²`: `L_G(x²) = ln(1 + z²) x²`. -/
theorem lieDerivAt_lieGenerator_posSq (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    lieDerivAt n (lieGenerator n α β) (posSq n) w =
      Real.log (1 + ypZ n α β w ^ 2) * posSq n w := by
  rw [lieDerivAt_lieGenerator_eq]
  have hsum : (∑ k : Fin n, (w.2 k * fderiv ℝ (posSq n) w (0, Pi.single k 1) -
      w.1 k * fderiv ℝ (posSq n) w (Pi.single k 1, 0))) = -2 * posSq n w := by
    rw [posSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_posSq_basisP, fderiv_posSq_basisX]
    ring
  rw [hsum]
  ring

/-- Action of `L_G` on `p²`: `L_G(p²) = -ln(1 + z²) p²`. -/
theorem lieDerivAt_lieGenerator_momSq (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    lieDerivAt n (lieGenerator n α β) (momSq n) w =
      -Real.log (1 + ypZ n α β w ^ 2) * momSq n w := by
  rw [lieDerivAt_lieGenerator_eq]
  have hsum : (∑ k : Fin n, (w.2 k * fderiv ℝ (momSq n) w (0, Pi.single k 1) -
      w.1 k * fderiv ℝ (momSq n) w (Pi.single k 1, 0))) = 2 * momSq n w := by
    rw [momSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_momSq_basisP, fderiv_momSq_basisX]
    ring
  rw [hsum]
  ring

/-- Invariance of `z = α β (x · p)` under `L_G`: `L_G(z) = 0`. -/
theorem lieDerivAt_lieGenerator_ypZ (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    lieDerivAt n (lieGenerator n α β) (ypZ n α β) w = 0 := by
  rw [lieDerivAt_lieGenerator_eq]
  have hsum : (∑ k : Fin n, (w.2 k * fderiv ℝ (ypZ n α β) w (0, Pi.single k 1) -
      w.1 k * fderiv ℝ (ypZ n α β) w (Pi.single k 1, 0))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [fderiv_ypZ_basisP, fderiv_ypZ_basisX]
    ring
  rw [hsum, mul_zero]

/-- Invariance of the canonical Lorentz generators under `L_G`: `L_G(M_{μν}) = 0`. -/
theorem lieDerivAt_lieGenerator_phaseLorentzGen (n : ℕ) (α β : ℝ) (μ ν : Fin n)
    (w : PhaseSpace n) :
    lieDerivAt n (lieGenerator n α β) (phaseLorentzGen n μ ν) w = 0 := by
  have hM : phaseLorentzGen n μ ν = posCoord n μ * momCoord n ν - posCoord n ν * momCoord n μ := by
    ext w'
    simp [phaseLorentzGen_def, posCoord_def, momCoord_def]
  have hd1 : DifferentiableAt ℝ (posCoord n μ * momCoord n ν) w :=
    ((contDiff_posCoord n μ).contDiffAt.differentiableAt (by simp)).mul
      ((contDiff_momCoord n ν).contDiffAt.differentiableAt (by simp))
  have hd2 : DifferentiableAt ℝ (posCoord n ν * momCoord n μ) w :=
    ((contDiff_posCoord n ν).contDiffAt.differentiableAt (by simp)).mul
      ((contDiff_momCoord n μ).contDiffAt.differentiableAt (by simp))
  rw [lieDerivAt_def, hM, canonicalBracketAt_antisymm]
  have hsub : canonicalBracketAt n (posCoord n μ * momCoord n ν - posCoord n ν * momCoord n μ)
      (lieGenerator n α β) w =
      canonicalBracketAt n (posCoord n μ * momCoord n ν) (lieGenerator n α β) w -
      canonicalBracketAt n (posCoord n ν * momCoord n μ) (lieGenerator n α β) w := by
    simp only [canonicalBracketAt_def, fderiv_sub hd1 hd2, sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsub, canonicalBracketAt_leibniz_left
      ((contDiff_posCoord n μ).contDiffAt.differentiableAt (by simp))
      ((contDiff_momCoord n ν).contDiffAt.differentiableAt (by simp)),
    canonicalBracketAt_leibniz_left
      ((contDiff_posCoord n ν).contDiffAt.differentiableAt (by simp))
      ((contDiff_momCoord n μ).contDiffAt.differentiableAt (by simp)),
    canonicalBracketAt_antisymm n (posCoord n μ), canonicalBracketAt_antisymm n (momCoord n ν),
    canonicalBracketAt_antisymm n (posCoord n ν), canonicalBracketAt_antisymm n (momCoord n μ)]
  change -((posCoord n μ w * -lieDerivAt n (lieGenerator n α β) (momCoord n ν) w +
      -lieDerivAt n (lieGenerator n α β) (posCoord n μ) w * momCoord n ν w) -
    (posCoord n ν w * -lieDerivAt n (lieGenerator n α β) (momCoord n μ) w +
      -lieDerivAt n (lieGenerator n α β) (posCoord n ν) w * momCoord n μ w)) = 0
  rw [lieDerivAt_lieGenerator_posCoord, lieDerivAt_lieGenerator_momCoord,
    lieDerivAt_lieGenerator_posCoord, lieDerivAt_lieGenerator_momCoord]
  ring

private lemma lieDerivAt_chain_radial {n : ℕ} (G : PhaseSpace n → ℝ)
    {f : ℝ → ℝ → ℝ} {df : ℝ × ℝ →L[ℝ] ℝ} {u v : PhaseSpace n → ℝ} {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (u w, v w))
    (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w) :
    lieDerivAt n G (fun w' ↦ f (u w') (v w')) w =
      df (1, 0) * lieDerivAt n G u w + df (0, 1) * lieDerivAt n G v w := by
  have hab : ∀ a b : ℝ, df (a, b) = a * df (1, 0) + b * df (0, 1) := fun a b ↦ by
    have h : (a, b) = a • (1, (0 : ℝ)) + b • ((0 : ℝ), 1) := by ext <;> simp
    rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcomp : ∀ z : PhaseSpace n, fderiv ℝ (fun w' ↦ f (u w') (v w')) w z =
      fderiv ℝ u w z * df (1, 0) + fderiv ℝ v w z * df (0, 1) := fun z ↦ by
    change fderiv ℝ (Function.uncurry f ∘ fun x ↦ (u x, v x)) w z = _
    rw [(hf.comp w (hu.hasFDerivAt.prodMk hv.hasFDerivAt)).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hab]
  simp only [lieDerivAt_def, canonicalBracketAt_def, hcomp, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Action of `L_G` on any differentiable radial position ansatz `f(p², z) x_μ`:
`L_G(f(p², z) x_μ) = (1 / 2) ln(1 + z²) (f(p², z) - 2 p² ∂_v f(p², z)) x_μ`. -/
theorem lieDerivAt_lieGenerator_xHatAnsatz {n : ℕ} (α β : ℝ) {f : ℝ → ℝ → ℝ}
    {df : ℝ × ℝ →L[ℝ] ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (momSq n w, ypZ n α β w)) :
    lieDerivAt n (lieGenerator n α β) (xHatAnsatz n α β f μ) w =
      (1 / 2) * Real.log (1 + ypZ n α β w ^ 2) *
        (f (momSq n w) (ypZ n α β w) - 2 * momSq n w * df (1, 0)) * w.1 μ := by
  have hcomp : DifferentiableAt ℝ (fun w' ↦ f (momSq n w') (ypZ n α β w')) w := by
    change DifferentiableAt ℝ (Function.uncurry f ∘ fun x ↦ (momSq n x, ypZ n α β x)) w
    exact hf.differentiableAt.comp w ((diff_momSq n w).prodMk (diff_ypZ n α β w))
  have hpos : DifferentiableAt ℝ (posCoord n μ) w :=
    (contDiff_posCoord n μ).contDiffAt.differentiableAt (by simp)
  rw [lieDerivAt_def, show xHatAnsatz n α β f μ =
      (fun w' ↦ f (momSq n w') (ypZ n α β w')) * posCoord n μ from rfl,
    canonicalBracketAt_antisymm, canonicalBracketAt_leibniz_left hcomp hpos,
    canonicalBracketAt_antisymm n (posCoord n μ),
    canonicalBracketAt_antisymm n (fun w' ↦ f (momSq n w') (ypZ n α β w'))]
  change -((f (momSq n w) (ypZ n α β w) *
      -lieDerivAt n (lieGenerator n α β) (posCoord n μ) w +
      -lieDerivAt n (lieGenerator n α β) (fun w' ↦ f (momSq n w') (ypZ n α β w')) w *
        posCoord n μ w)) = _
  rw [lieDerivAt_chain_radial (lieGenerator n α β) hf (diff_momSq n w) (diff_ypZ n α β w),
    lieDerivAt_lieGenerator_momSq, lieDerivAt_lieGenerator_ypZ, lieDerivAt_lieGenerator_posCoord,
    posCoord_def]
  ring

/-- Action of `-L_G` on any differentiable radial momentum ansatz `g(x², z) p_μ`:
`-L_G(g(x², z) p_μ) = (1 / 2) ln(1 + z²) (g(x², z) - 2 x² ∂_u g(x², z)) p_μ`. -/
theorem neg_lieDerivAt_lieGenerator_pHatAnsatz {n : ℕ} (α β : ℝ) {g : ℝ → ℝ → ℝ}
    {dg : ℝ × ℝ →L[ℝ] ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hg : HasFDerivAt (Function.uncurry g) dg (posSq n w, ypZ n α β w)) :
    -lieDerivAt n (lieGenerator n α β) (pHatAnsatz n α β g μ) w =
      (1 / 2) * Real.log (1 + ypZ n α β w ^ 2) *
        (g (posSq n w) (ypZ n α β w) - 2 * posSq n w * dg (1, 0)) * w.2 μ := by
  have hcomp : DifferentiableAt ℝ (fun w' ↦ g (posSq n w') (ypZ n α β w')) w := by
    change DifferentiableAt ℝ (Function.uncurry g ∘ fun x ↦ (posSq n x, ypZ n α β x)) w
    exact hg.differentiableAt.comp w ((diff_posSq n w).prodMk (diff_ypZ n α β w))
  have hmom : DifferentiableAt ℝ (momCoord n μ) w :=
    (contDiff_momCoord n μ).contDiffAt.differentiableAt (by simp)
  rw [lieDerivAt_def, show pHatAnsatz n α β g μ =
      (fun w' ↦ g (posSq n w') (ypZ n α β w')) * momCoord n μ from rfl,
    canonicalBracketAt_antisymm, canonicalBracketAt_leibniz_left hcomp hmom,
    canonicalBracketAt_antisymm n (momCoord n μ),
    canonicalBracketAt_antisymm n (fun w' ↦ g (posSq n w') (ypZ n α β w'))]
  change -(-(g (posSq n w) (ypZ n α β w) *
      -lieDerivAt n (lieGenerator n α β) (momCoord n μ) w +
      -lieDerivAt n (lieGenerator n α β) (fun w' ↦ g (posSq n w') (ypZ n α β w')) w *
        momCoord n μ w)) = _
  rw [lieDerivAt_chain_radial (lieGenerator n α β) hg (diff_posSq n w) (diff_ypZ n α β w),
    lieDerivAt_lieGenerator_posSq, lieDerivAt_lieGenerator_ypZ, lieDerivAt_lieGenerator_momCoord,
    momCoord_def]
  ring

/-- Radial-position monomial `(p²)^m x_μ` appearing in the Lie-series expansion. -/
def xMonomial (n m : ℕ) (μ : Fin n) (w : PhaseSpace n) : ℝ := momSq n w ^ m * w.1 μ

/-- Definitional unfolding of `xMonomial`. -/
@[simp, grind =] theorem xMonomial_def (n m : ℕ) (μ : Fin n) (w : PhaseSpace n) :
    xMonomial n m μ w = momSq n w ^ m * w.1 μ := rfl

/-- Radial-momentum monomial `(x²)^m p_μ` appearing in the Lie-series expansion. -/
def pMonomial (n m : ℕ) (μ : Fin n) (w : PhaseSpace n) : ℝ := posSq n w ^ m * w.2 μ

/-- Definitional unfolding of `pMonomial`. -/
@[simp, grind =] theorem pMonomial_def (n m : ℕ) (μ : Fin n) (w : PhaseSpace n) :
    pMonomial n m μ w = posSq n w ^ m * w.2 μ := rfl

/-- Iterated Lie derivative `L_G^r((p²)^m x_μ) = ((1 - 2 m) / 2 · ln(1 + z²))^r (p²)^m x_μ`. -/
theorem iterated_lieDerivAt_xMonomial (n m r : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    (lieDerivAt n (lieGenerator n α β))^[r] (xMonomial n m μ) w =
      (((1 - 2 * (m : ℝ)) / 2) * Real.log (1 + ypZ n α β w ^ 2)) ^ r *
        xMonomial n m μ w := by
  let eig : PhaseSpace n → ℝ := fun w' ↦
    ((1 - 2 * (m : ℝ)) / 2) * Real.log (1 + ypZ n α β w' ^ 2)
  have hstep : ∀ k : ℕ, (lieDerivAt n (lieGenerator n α β))^[k] (xMonomial n m μ) =
      fun w' ↦ eig w' ^ k * xMonomial n m μ w' := by
    intro k
    induction k with
    | zero =>
      ext w'
      simp
    | succ k ih =>
      ext w'
      rw [Function.iterate_succ_apply', ih]
      have heig : HasFDerivAt eig
          ((((1 - 2 * (m : ℝ)) / 2) * (2 * ypZ n α β w' / (1 + ypZ n α β w' ^ 2))) •
            fderiv ℝ (ypZ n α β) w') w' := by
        have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * ypZ n α β w') (ypZ n α β w') := by
          simpa using (hasDerivAt_pow 2 (ypZ n α β w')).const_add 1
        have h2 := (h1.log (by positivity)).const_mul ((1 - 2 * (m : ℝ)) / 2)
        exact h2.comp_hasFDerivAt w' (diff_ypZ n α β w').hasFDerivAt
      have heig_lie : lieDerivAt n (lieGenerator n α β) (fun x ↦ eig x ^ k) w' = 0 := by
        have hpow : HasFDerivAt (fun x ↦ eig x ^ k)
            ((k * eig w' ^ (k - 1)) • fderiv ℝ eig w') w' :=
          ((hasDerivAt_pow k (eig w')).comp_hasFDerivAt w' heig).congr_fderiv
            (by rw [heig.fderiv, smul_smul])
        have hypZ_lie : lieDerivAt n (lieGenerator n α β) eig w' = 0 := by
          simp only [lieDerivAt_def, canonicalBracketAt_def, heig.fderiv, smul_apply, smul_eq_mul]
          have hsum : (∑ j : Fin n, minkowskiSign n j *
              (fderiv ℝ (lieGenerator n α β) w' (Pi.single j 1, 0) *
                (((1 - 2 * (m : ℝ)) / 2) * (2 * ypZ n α β w' / (1 + ypZ n α β w' ^ 2)) *
                  fderiv ℝ (ypZ n α β) w' (0, Pi.single j 1)) -
               fderiv ℝ (lieGenerator n α β) w' (0, Pi.single j 1) *
                (((1 - 2 * (m : ℝ)) / 2) * (2 * ypZ n α β w' / (1 + ypZ n α β w' ^ 2)) *
                  fderiv ℝ (ypZ n α β) w' (Pi.single j 1, 0)))) =
              ((1 - 2 * (m : ℝ)) / 2) * (2 * ypZ n α β w' / (1 + ypZ n α β w' ^ 2)) *
                lieDerivAt n (lieGenerator n α β) (ypZ n α β) w' := by
            rw [lieDerivAt_def, canonicalBracketAt_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hsum, lieDerivAt_lieGenerator_ypZ, mul_zero]
        simp only [lieDerivAt_def, canonicalBracketAt_def, hpow.fderiv, smul_apply, smul_eq_mul]
        have hsum : (∑ j : Fin n, minkowskiSign n j *
            (fderiv ℝ (lieGenerator n α β) w' (Pi.single j 1, 0) *
              (k * eig w' ^ (k - 1) * fderiv ℝ eig w' (0, Pi.single j 1)) -
             fderiv ℝ (lieGenerator n α β) w' (0, Pi.single j 1) *
              (k * eig w' ^ (k - 1) * fderiv ℝ eig w' (Pi.single j 1, 0)))) =
            (k : ℝ) * eig w' ^ (k - 1) * lieDerivAt n (lieGenerator n α β) eig w' := by
          rw [lieDerivAt_def, canonicalBracketAt_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum, hypZ_lie, mul_zero]
      have hxm_diff : DifferentiableAt ℝ (xMonomial n m μ) w' :=
        ((diff_momSq n w').pow m).mul
          ((contDiff_posCoord n μ).contDiffAt.differentiableAt (by simp))
      have hpow_diff : DifferentiableAt ℝ (fun x ↦ eig x ^ k) w' := heig.differentiableAt.pow k
      rw [lieDerivAt_def, canonicalBracketAt_antisymm]
      change -canonicalBracketAt n ((fun x ↦ eig x ^ k) * xMonomial n m μ)
        (lieGenerator n α β) w' = _
      rw [canonicalBracketAt_leibniz_left hpow_diff hxm_diff,
        canonicalBracketAt_antisymm n (xMonomial n m μ),
        canonicalBracketAt_antisymm n (fun x ↦ eig x ^ k)]
      change -(eig w' ^ k * -lieDerivAt n (lieGenerator n α β) (xMonomial n m μ) w' +
        -lieDerivAt n (lieGenerator n α β) (fun x ↦ eig x ^ k) w' * xMonomial n m μ w') = _
      rw [heig_lie, neg_zero, zero_mul, add_zero, mul_neg, neg_neg]
      have hf : HasFDerivAt (Function.uncurry fun v _ : ℝ ↦ v ^ m)
          ((m * momSq n w' ^ (m - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
          (momSq n w', ypZ n α β w') :=
        (hasDerivAt_pow m (momSq n w')).comp_hasFDerivAt
          (momSq n w', ypZ n α β w') (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hxm_lie := lieDerivAt_lieGenerator_xHatAnsatz α β μ hf
      have hxm_eq : xHatAnsatz n α β (fun v _ : ℝ ↦ v ^ m) μ = xMonomial n m μ := rfl
      rw [hxm_eq] at hxm_lie
      rw [hxm_lie, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one]
      cases m with
      | zero =>
        simp [eig, xMonomial_def]
        ring
      | succ m' =>
        simp only [Nat.add_sub_cancel, eig, xMonomial_def]
        ring
  exact congrFun (hstep r) w

/-- Iterated negative Lie derivative
`(-L_G)^r((x²)^m p_μ) = ((1 - 2 m) / 2 · ln(1 + z²))^r (x²)^m p_μ`. -/
theorem iterated_neg_lieDerivAt_pMonomial (n m r : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    (fun F w' ↦ -lieDerivAt n (lieGenerator n α β) F w')^[r] (pMonomial n m μ) w =
      (((1 - 2 * (m : ℝ)) / 2) * Real.log (1 + ypZ n α β w ^ 2)) ^ r *
        pMonomial n m μ w := by
  let eig : PhaseSpace n → ℝ := fun w' ↦
    ((1 - 2 * (m : ℝ)) / 2) * Real.log (1 + ypZ n α β w' ^ 2)
  have hstep : ∀ k : ℕ,
      (fun F w' ↦ -lieDerivAt n (lieGenerator n α β) F w')^[k] (pMonomial n m μ) =
        fun w' ↦ eig w' ^ k * pMonomial n m μ w' := by
    intro k
    induction k with
    | zero =>
      ext w'
      simp
    | succ k ih =>
      ext w'
      rw [Function.iterate_succ_apply', ih]
      have heig : HasFDerivAt eig
          ((((1 - 2 * (m : ℝ)) / 2) * (2 * ypZ n α β w' / (1 + ypZ n α β w' ^ 2))) •
            fderiv ℝ (ypZ n α β) w') w' := by
        have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * ypZ n α β w') (ypZ n α β w') := by
          simpa using (hasDerivAt_pow 2 (ypZ n α β w')).const_add 1
        have h2 := (h1.log (by positivity)).const_mul ((1 - 2 * (m : ℝ)) / 2)
        exact h2.comp_hasFDerivAt w' (diff_ypZ n α β w').hasFDerivAt
      have heig_lie : lieDerivAt n (lieGenerator n α β) (fun x ↦ eig x ^ k) w' = 0 := by
        have hpow : HasFDerivAt (fun x ↦ eig x ^ k)
            ((k * eig w' ^ (k - 1)) • fderiv ℝ eig w') w' :=
          ((hasDerivAt_pow k (eig w')).comp_hasFDerivAt w' heig).congr_fderiv
            (by rw [heig.fderiv, smul_smul])
        have hypZ_lie : lieDerivAt n (lieGenerator n α β) eig w' = 0 := by
          simp only [lieDerivAt_def, canonicalBracketAt_def, heig.fderiv, smul_apply, smul_eq_mul]
          have hsum : (∑ j : Fin n, minkowskiSign n j *
              (fderiv ℝ (lieGenerator n α β) w' (Pi.single j 1, 0) *
                (((1 - 2 * (m : ℝ)) / 2) * (2 * ypZ n α β w' / (1 + ypZ n α β w' ^ 2)) *
                  fderiv ℝ (ypZ n α β) w' (0, Pi.single j 1)) -
               fderiv ℝ (lieGenerator n α β) w' (0, Pi.single j 1) *
                (((1 - 2 * (m : ℝ)) / 2) * (2 * ypZ n α β w' / (1 + ypZ n α β w' ^ 2)) *
                  fderiv ℝ (ypZ n α β) w' (Pi.single j 1, 0)))) =
              ((1 - 2 * (m : ℝ)) / 2) * (2 * ypZ n α β w' / (1 + ypZ n α β w' ^ 2)) *
                lieDerivAt n (lieGenerator n α β) (ypZ n α β) w' := by
            rw [lieDerivAt_def, canonicalBracketAt_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hsum, lieDerivAt_lieGenerator_ypZ, mul_zero]
        simp only [lieDerivAt_def, canonicalBracketAt_def, hpow.fderiv, smul_apply, smul_eq_mul]
        have hsum : (∑ j : Fin n, minkowskiSign n j *
            (fderiv ℝ (lieGenerator n α β) w' (Pi.single j 1, 0) *
              (k * eig w' ^ (k - 1) * fderiv ℝ eig w' (0, Pi.single j 1)) -
             fderiv ℝ (lieGenerator n α β) w' (0, Pi.single j 1) *
              (k * eig w' ^ (k - 1) * fderiv ℝ eig w' (Pi.single j 1, 0)))) =
            (k : ℝ) * eig w' ^ (k - 1) * lieDerivAt n (lieGenerator n α β) eig w' := by
          rw [lieDerivAt_def, canonicalBracketAt_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum, hypZ_lie, mul_zero]
      have hpm_diff : DifferentiableAt ℝ (pMonomial n m μ) w' :=
        ((diff_posSq n w').pow m).mul
          ((contDiff_momCoord n μ).contDiffAt.differentiableAt (by simp))
      have hpow_diff : DifferentiableAt ℝ (fun x ↦ eig x ^ k) w' := heig.differentiableAt.pow k
      rw [lieDerivAt_def, canonicalBracketAt_antisymm]
      change -(-canonicalBracketAt n ((fun x ↦ eig x ^ k) * pMonomial n m μ)
        (lieGenerator n α β) w') = _
      rw [canonicalBracketAt_leibniz_left hpow_diff hpm_diff,
        canonicalBracketAt_antisymm n (pMonomial n m μ),
        canonicalBracketAt_antisymm n (fun x ↦ eig x ^ k)]
      change -(-(eig w' ^ k * -lieDerivAt n (lieGenerator n α β) (pMonomial n m μ) w' +
        -lieDerivAt n (lieGenerator n α β) (fun x ↦ eig x ^ k) w' * pMonomial n m μ w')) = _
      rw [heig_lie, neg_zero, zero_mul, add_zero, neg_neg]
      have hg : HasFDerivAt (Function.uncurry fun u _ : ℝ ↦ u ^ m)
          ((m * posSq n w' ^ (m - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
          (posSq n w', ypZ n α β w') :=
        (hasDerivAt_pow m (posSq n w')).comp_hasFDerivAt
          (posSq n w', ypZ n α β w') (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hpm_lie := neg_lieDerivAt_lieGenerator_pHatAnsatz α β μ hg
      have hpm_eq : pHatAnsatz n α β (fun u _ : ℝ ↦ u ^ m) μ = pMonomial n m μ := rfl
      rw [hpm_eq] at hpm_lie
      rw [hpm_lie, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one]
      cases m with
      | zero =>
        simp [eig, pMonomial_def]
        ring
      | succ m' =>
        simp only [Nat.add_sub_cancel, eig, pMonomial_def]
        ring
  exact congrFun (hstep r) w

end LieDerivativeAction

end Papers.arxiv_2307_09828
