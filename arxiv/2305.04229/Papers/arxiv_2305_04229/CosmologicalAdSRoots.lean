module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2305_04229/README.md. -/

public import Papers.arxiv_2305_04229.GeneralAnsatz
public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Anti-de Sitter Cosmological Potential: Discriminants, Minimum, and Turning Points

Formalization of the first half of Section 4.4.1 (`Marek_main5.tex:845-1023`) of Batic,
Nowakowski, and Abdelhaq, *"New vistas on the Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`),
using standard Lean axioms: the anti-de Sitter potential `V(r) = -k/r + |λ| r²`, effective
potential `V_eff` (`K1`), quartic discriminants (`deltaA`, `bound1`), Bronshtein/Ferrari
derivation of the global minimum `r_min = r_{+,1}` (`quartic_c`, `ocap`, `1cap`), turning points
`0 < r_A < r_min < r_B` (`omegacap`, `dt`), real/complex quartic factorizations, and source
errata for `(868)`/`(872)` (`bound2`), `(954)` (`Icap`), `(973)`/`(1222)`, and `(1020)`. -/

public section

namespace Papers.arxiv_2305_04229

open TauCeti

/-! ### Section 1: Anti-de Sitter Potential, Effective Potential, and Derivatives -/

/-- Anti-de Sitter central potential `V(r) = -k / r + |λ| * r ^ 2` with `lamAbs = |λ|`. -/
noncomputable def V_ads (k lamAbs r : ℝ) : ℝ := -k / r + lamAbs * r ^ 2
theorem V_ads_def : V_ads = fun k lamAbs r ↦ -k / r + lamAbs * r ^ 2 := by rfl
@[simp, grind =] theorem V_ads_apply (k lamAbs r : ℝ) :
    V_ads k lamAbs r = -k / r + lamAbs * r ^ 2 := by rfl

/-- Anti-de Sitter effective potential `V_eff(r) = ℓ² / (2 r²) - k / r + |λ| r²` `(K1)`. -/
noncomputable def V_eff_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  ℓ ^ 2 / (2 * r ^ 2) - k / r + lamAbs * r ^ 2
theorem V_eff_ads_def :
    V_eff_ads = fun ℓ k lamAbs r ↦ ℓ ^ 2 / (2 * r ^ 2) - k / r + lamAbs * r ^ 2 := by rfl
@[simp, grind =] theorem V_eff_ads_apply (ℓ k lamAbs r : ℝ) :
    V_eff_ads ℓ k lamAbs r = ℓ ^ 2 / (2 * r ^ 2) - k / r + lamAbs * r ^ 2 := by rfl

theorem V_eff_ads_eq_effectivePotential (ℓ k lamAbs r : ℝ) :
    V_eff_ads ℓ k lamAbs r = TauCeti.effectivePotential 1 ℓ (V_ads k lamAbs) r := by
  rw [V_eff_ads_apply, TauCeti.effectivePotential_apply, V_ads_apply]; ring

/-- Quartic rational form `(K1)` of `V_eff_ads`. -/
theorem V_eff_ads_eq_div (ℓ k lamAbs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    V_eff_ads ℓ k lamAbs r = (2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) / (2 * r ^ 2) := by
  rw [V_eff_ads_apply]; field_simp [hr]; ring

/-- First and second radial derivatives of `V_eff_ads`. -/
noncomputable def V_eff_ads' (ℓ k lamAbs r : ℝ) : ℝ :=
  (2 * lamAbs * r ^ 4 + k * r - ℓ ^ 2) / r ^ 3
theorem V_eff_ads'_def :
    V_eff_ads' = fun ℓ k lamAbs r ↦ (2 * lamAbs * r ^ 4 + k * r - ℓ ^ 2) / r ^ 3 := by rfl
@[simp, grind =] theorem V_eff_ads'_apply (ℓ k lamAbs r : ℝ) :
    V_eff_ads' ℓ k lamAbs r = (2 * lamAbs * r ^ 4 + k * r - ℓ ^ 2) / r ^ 3 := by rfl

/-- Second radial derivative of `V_eff_ads`. -/
noncomputable def V_eff_ads'' (ℓ k lamAbs r : ℝ) : ℝ :=
  (2 * lamAbs * r ^ 4 - 2 * k * r + 3 * ℓ ^ 2) / r ^ 4
theorem V_eff_ads''_def :
    V_eff_ads'' = fun ℓ k lamAbs r ↦ (2 * lamAbs * r ^ 4 - 2 * k * r + 3 * ℓ ^ 2) / r ^ 4 := by
  rfl
@[simp, grind =] theorem V_eff_ads''_apply (ℓ k lamAbs r : ℝ) :
    V_eff_ads'' ℓ k lamAbs r = (2 * lamAbs * r ^ 4 - 2 * k * r + 3 * ℓ ^ 2) / r ^ 4 := by rfl

theorem hasDerivAt_V_ads (k lamAbs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_ads k lamAbs) (k / r ^ 2 + 2 * lamAbs * r) r :=
  ((((hasDerivAt_inv hr).const_mul (-k)).add
      ((hasDerivAt_pow 2 r).const_mul lamAbs)).congr_of_eventuallyEq (.of_forall fun _ ↦ by
    simp only [Pi.add_apply, V_ads_apply]; ring)).congr_deriv (by field_simp [hr]; ring)

theorem hasDerivAt_V_eff_ads (ℓ k lamAbs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_eff_ads ℓ k lamAbs) (V_eff_ads' ℓ k lamAbs r) r := by
  have h1 := (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (ℓ ^ 2 / 2)).add
    ((hasDerivAt_inv hr).const_mul (-k))
  refine ((h1.add ((hasDerivAt_pow 2 r).const_mul lamAbs)).congr_of_eventuallyEq (.of_forall
    fun _ ↦ by simp only [Pi.add_apply, Pi.inv_apply, V_eff_ads_apply]; ring)).congr_deriv ?_
  rw [V_eff_ads'_apply]; field_simp [hr]; ring

theorem hasDerivAt_V_eff_ads' (ℓ k lamAbs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_eff_ads' ℓ k lamAbs) (V_eff_ads'' ℓ k lamAbs r) r := by
  have h1 := (((hasDerivAt_id r).const_mul (2 * lamAbs)).add
    (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul k)).sub
    (((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul (ℓ ^ 2))
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_ne.mem_nhds hr) fun ρ hρ ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.inv_apply, id_eq, V_eff_ads'_apply]
    field_simp [hρ])).congr_deriv ?_
  rw [V_eff_ads''_apply]; norm_num; field_simp [hr]; ring

/-- Descartes-sign observation: `2 |λ| r⁴ - 2 k r + ℓ² > 0` for every `r ≤ 0`. -/
theorem ads_quartic_pos_of_nonpos {ℓ k lamAbs r : ℝ} (hℓ : ℓ ≠ 0) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hr : r ≤ 0) : 0 < 2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2 := by
  have h1 : 0 ≤ 2 * lamAbs * r ^ 4 := by positivity
  have h2 : 0 ≤ -(2 * k * r) := by nlinarith
  have h3 : 0 < ℓ ^ 2 := sq_pos_of_ne_zero hℓ
  linarith

/-! ### Section 2: Quartic Discriminants (`deltaA`, `bound1`) and Erratum `(868)`/`(872)` -/

/-- Depressed quartic discriminant `(deltaA)` for `2 |λ| r⁴ - 2 k r + ℓ²` and `(bound1)`. -/
theorem ads_turning_quarticDisc {ℓ k lamAbs : ℝ} (hlam : lamAbs ≠ 0) :
    Polynomial.quarticDisc 1 0 0 (-k / lamAbs) (ℓ ^ 2 / (2 * lamAbs)) =
      (32 * lamAbs * ℓ ^ 6 - 27 * k ^ 4) / lamAbs ^ 4 := by
  rw [Polynomial.quarticDisc_depressed]; field_simp [hlam]; ring

theorem ads_turning_quarticDisc_neg_iff {ℓ k lamAbs : ℝ} (hℓ : ℓ ≠ 0) (hlam : 0 < lamAbs) :
    Polynomial.quarticDisc 1 0 0 (-k / lamAbs) (ℓ ^ 2 / (2 * lamAbs)) < 0 ↔
      lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6) := by
  rw [ads_turning_quarticDisc hlam.ne', div_lt_iff₀ (by positivity : 0 < lamAbs ^ 4), zero_mul,
    lt_div_iff₀ (by positivity : 0 < 32 * ℓ ^ 6)]
  constructor <;> intro h <;> linarith

/-- Erratum `(868)` & `(872)` (`bound2`): for `dV_eff/dr = 0` (`2 |λ| r⁴ + k r - ℓ² = 0`), the
true depressed quartic discriminant is `-(512 |λ| ℓ⁶ + 27 k⁴) / (16 |λ|⁴) < 0` unconditionally
for all `0 < |λ|, k, ℓ`, refuting `(868)`'s `(512 |λ| ℓ⁶ - 27 k⁴) / (16 |λ|⁴)` and showing
`(bound2)` (`|λ| < 27 k⁴ / (512 ℓ⁶)`) is unnecessary. -/
theorem erratum_ads_868_and_bound2 {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    Polynomial.quarticDisc 1 0 0 (k / (2 * lamAbs)) (-(ℓ ^ 2 / (2 * lamAbs))) =
        -(512 * lamAbs * ℓ ^ 6 + 27 * k ^ 4) / (16 * lamAbs ^ 4) ∧
      Polynomial.quarticDisc 1 0 0 (k / (2 * lamAbs)) (-(ℓ ^ 2 / (2 * lamAbs))) < 0 ∧
      Polynomial.quarticDisc 1 0 0 (k / (2 * lamAbs)) (-(ℓ ^ 2 / (2 * lamAbs))) ≠
        (512 * lamAbs * ℓ ^ 6 - 27 * k ^ 4) / (16 * lamAbs ^ 4) ∧
      ¬ (∀ lam' : ℝ, 0 < lam' →
        (Polynomial.quarticDisc 1 0 0 (k / (2 * lam')) (-(ℓ ^ 2 / (2 * lam'))) < 0 ↔
          lam' < 27 * k ^ 4 / (512 * ℓ ^ 6))) := by
  have hdisc : ∀ lam' : ℝ, lam' ≠ 0 →
      Polynomial.quarticDisc 1 0 0 (k / (2 * lam')) (-(ℓ ^ 2 / (2 * lam'))) =
        -(512 * lam' * ℓ ^ 6 + 27 * k ^ 4) / (16 * lam' ^ 4) := fun lam' hl' ↦ by
    rw [Polynomial.quarticDisc_depressed]; field_simp [hl']; ring
  have hneg : ∀ lam' : ℝ, 0 < lam' →
      Polynomial.quarticDisc 1 0 0 (k / (2 * lam')) (-(ℓ ^ 2 / (2 * lam'))) < 0 := fun lam' hl' ↦ by
    rw [hdisc lam' hl'.ne']
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  refine ⟨hdisc lamAbs hlam.ne', hneg lamAbs hlam, ?_, ?_⟩
  · rw [hdisc lamAbs hlam.ne']; intro heq
    have h1 : 1024 * lamAbs * ℓ ^ 6 = 0 := by field_simp [hlam.ne'] at heq; linarith
    exact (by positivity : (0 : ℝ) < 1024 * lamAbs * ℓ ^ 6).ne' h1
  · intro hall
    let lam' := 27 * k ^ 4 / (512 * ℓ ^ 6) + 1
    have hlt := (hall lam' (by positivity)).mp (hneg lam' (by positivity))
    dsimp only [lam'] at hlt; linarith

/-! ### Section 3: Effective Potential Minimum `r_min_ads = r_{+,1}` -/

private theorem sinh_three_mul (θ : ℝ) :
    Real.sinh (3 * θ) = 4 * Real.sinh θ ^ 3 + 3 * Real.sinh θ := by
  rw [Real.sinh_eq, Real.sinh_eq,
    show Real.exp (3 * θ) = Real.exp θ ^ 3 by rw [← Real.exp_nat_mul]; norm_num,
    show Real.exp (-(3 * θ)) = Real.exp (-θ) ^ 3 by rw [← Real.exp_nat_mul]; congr 1; ring]
  have h : Real.exp θ * Real.exp (-θ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (3 / 2 : ℝ) * (Real.exp θ - Real.exp (-θ)) * h

private theorem cosh_three_mul (θ : ℝ) :
    Real.cosh (3 * θ) = 4 * Real.cosh θ ^ 3 - 3 * Real.cosh θ := by
  rw [Real.cosh_eq, Real.cosh_eq,
    show Real.exp (3 * θ) = Real.exp θ ^ 3 by rw [← Real.exp_nat_mul]; norm_num,
    show Real.exp (-(3 * θ)) = Real.exp (-θ) ^ 3 by rw [← Real.exp_nat_mul]; congr 1; ring]
  have h : Real.exp θ * Real.exp (-θ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -(3 / 2 : ℝ) * (Real.exp θ + Real.exp (-θ)) * h

private theorem cbrt_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private theorem rpow_two_thirds_eq_sq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((2 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private theorem rpow_four_thirds_eq_pow_four {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((4 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3)) ^ 4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Shift `(876)` transforms `quartic_c` `(864)` into `(ocap)` `(880)`. -/
theorem ads_min_shift_eq {ℓ k lamAbs u : ℝ} (hk : 0 ≤ k) (hlam : 0 < lamAbs) :
    let c := (k / lamAbs) ^ ((1 : ℝ) / 3)
    let r := u - (1 / 2) * c
    (2 * lamAbs * r ^ 4 + k * r - ℓ ^ 2) / (2 * lamAbs) =
      u ^ 4 - 2 * c * u ^ 3 + (3 / 2) * (k / lamAbs) ^ ((2 : ℝ) / 3) * u ^ 2 -
        ℓ ^ 2 / (2 * lamAbs) - (3 / 16) * (k / lamAbs) ^ ((4 : ℝ) / 3) := by
  intro c r
  have hc3 : c ^ 3 = k / lamAbs := cbrt_pow_three (div_nonneg hk hlam.le)
  have h23 : (k / lamAbs) ^ ((2 : ℝ) / 3) = c ^ 2 := rpow_two_thirds_eq_sq (div_nonneg hk hlam.le)
  have h43 : (k / lamAbs) ^ ((4 : ℝ) / 3) = c ^ 4 :=
    rpow_four_thirds_eq_pow_four (div_nonneg hk hlam.le)
  rw [h23, h43]
  have hk_eq : k = lamAbs * c ^ 3 := by rw [hc3]; field_simp [hlam.ne']
  dsimp only [r]; rw [hk_eq]; field_simp [hlam.ne']; ring

/-- Shift `(888)` transforms `(1cap)` `(884)` into the reduced cubic `(892)-(894)`. -/
theorem ads_min_cubic_shift_eq {ℓ k lamAbs v : ℝ} (hk : 0 ≤ k) (hlam : 0 < lamAbs) :
    let y := v + (1 / 4) * (k / lamAbs) ^ ((2 : ℝ) / 3)
    let p := ℓ ^ 2 / (6 * lamAbs)
    let q := -(k ^ 2 / (64 * lamAbs ^ 2))
    8 * y ^ 3 - 6 * (k / lamAbs) ^ ((2 : ℝ) / 3) * y ^ 2 +
        (4 * ℓ ^ 2 / lamAbs + (3 / 2) * (k / lamAbs) ^ ((4 : ℝ) / 3)) * y -
        (1 / 8) * (k / lamAbs) ^ ((2 : ℝ) / 3) *
          (8 * ℓ ^ 2 / lamAbs + 3 * (k / lamAbs) ^ ((4 : ℝ) / 3)) =
      8 * (v ^ 3 + 3 * p * v + 2 * q) := by
  intro y p q; set c := (k / lamAbs) ^ ((1 : ℝ) / 3)
  have hc3 : c ^ 3 = k / lamAbs := cbrt_pow_three (div_nonneg hk hlam.le)
  dsimp only [y, p, q]
  rw [rpow_two_thirds_eq_sq (div_nonneg hk hlam.le),
    rpow_four_thirds_eq_pow_four (div_nonneg hk hlam.le)]
  have hk2 : k ^ 2 = lamAbs ^ 2 * c ^ 6 := by
    have : (k / lamAbs) ^ 2 = c ^ 6 := by rw [← hc3]; ring
    field_simp [hlam.ne'] at this; linarith
  field_simp [hlam.ne']; rw [hk2]; ring

/-- Hyperbolic angle `φ` for the minimum-point cubic. -/
noncomputable def phi_min_ads (ℓ k lamAbs : ℝ) : ℝ :=
  Real.arsinh (3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lamAbs))
theorem phi_min_ads_def :
    phi_min_ads = fun ℓ k lamAbs ↦ Real.arsinh (3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lamAbs)) := by rfl
@[simp, grind =] theorem phi_min_ads_apply (ℓ k lamAbs : ℝ) :
    phi_min_ads ℓ k lamAbs = Real.arsinh (3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lamAbs)) := by rfl

/-- Real root `v₁` of the reduced minimum-point cubic. -/
noncomputable def v1_min_ads (ℓ k lamAbs : ℝ) : ℝ :=
  2 * ℓ / √(6 * lamAbs) * Real.sinh (phi_min_ads ℓ k lamAbs / 3)
theorem v1_min_ads_def :
    v1_min_ads = fun ℓ k lamAbs ↦
      2 * ℓ / √(6 * lamAbs) * Real.sinh (phi_min_ads ℓ k lamAbs / 3) := by rfl
@[simp, grind =] theorem v1_min_ads_apply (ℓ k lamAbs : ℝ) :
    v1_min_ads ℓ k lamAbs = 2 * ℓ / √(6 * lamAbs) * Real.sinh (phi_min_ads ℓ k lamAbs / 3) := by
  rfl

/-- Real root `y₁` of the Bronshtein minimum-point cubic. -/
noncomputable def y1_min_ads (ℓ k lamAbs : ℝ) : ℝ :=
  (1 / 4) * (k / lamAbs) ^ ((2 : ℝ) / 3) + v1_min_ads ℓ k lamAbs
theorem y1_min_ads_def :
    y1_min_ads = fun ℓ k lamAbs ↦
      (1 / 4) * (k / lamAbs) ^ ((2 : ℝ) / 3) + v1_min_ads ℓ k lamAbs := by rfl
@[simp, grind =] theorem y1_min_ads_apply (ℓ k lamAbs : ℝ) :
    y1_min_ads ℓ k lamAbs = (1 / 4) * (k / lamAbs) ^ ((2 : ℝ) / 3) + v1_min_ads ℓ k lamAbs := by
  rfl

/-- Auxiliary Ferrari parameter `A` for the minimum-point quartic. -/
noncomputable def A_min_ads (ℓ k lamAbs : ℝ) : ℝ :=
  4 * √(ℓ / √(6 * lamAbs) * Real.sinh (phi_min_ads ℓ k lamAbs / 3))
theorem A_min_ads_def :
    A_min_ads = fun ℓ k lamAbs ↦
      4 * √(ℓ / √(6 * lamAbs) * Real.sinh (phi_min_ads ℓ k lamAbs / 3)) := by rfl
@[simp, grind =] theorem A_min_ads_apply (ℓ k lamAbs : ℝ) :
    A_min_ads ℓ k lamAbs = 4 * √(ℓ / √(6 * lamAbs) * Real.sinh (phi_min_ads ℓ k lamAbs / 3)) := by
  rfl

/-- Signed quadratic discriminant `Δ_±` for the minimum-point quartic. -/
noncomputable def Delta_min_ads (σ ℓ k lamAbs : ℝ) : ℝ :=
  (σ * A_min_ads ℓ k lamAbs) ^ 4 -
    4 * (σ * A_min_ads ℓ k lamAbs) ^ 3 * (k / lamAbs) ^ ((1 : ℝ) / 3) +
    4 * (σ * A_min_ads ℓ k lamAbs) ^ 2 * ((k / lamAbs) ^ ((1 : ℝ) / 3)) ^ 2 -
    16 * (σ * A_min_ads ℓ k lamAbs) ^ 2 * y1_min_ads ℓ k lamAbs +
    32 * (σ * A_min_ads ℓ k lamAbs) * y1_min_ads ℓ k lamAbs * (k / lamAbs) ^ ((1 : ℝ) / 3)
theorem Delta_min_ads_def :
    Delta_min_ads = fun σ ℓ k lamAbs ↦
      (σ * A_min_ads ℓ k lamAbs) ^ 4 -
        4 * (σ * A_min_ads ℓ k lamAbs) ^ 3 * (k / lamAbs) ^ ((1 : ℝ) / 3) +
        4 * (σ * A_min_ads ℓ k lamAbs) ^ 2 * ((k / lamAbs) ^ ((1 : ℝ) / 3)) ^ 2 -
        16 * (σ * A_min_ads ℓ k lamAbs) ^ 2 * y1_min_ads ℓ k lamAbs +
        32 * (σ * A_min_ads ℓ k lamAbs) * y1_min_ads ℓ k lamAbs *
          (k / lamAbs) ^ ((1 : ℝ) / 3) := by rfl
@[simp, grind =] theorem Delta_min_ads_apply (σ ℓ k lamAbs : ℝ) :
    Delta_min_ads σ ℓ k lamAbs =
      (σ * A_min_ads ℓ k lamAbs) ^ 4 -
        4 * (σ * A_min_ads ℓ k lamAbs) ^ 3 * (k / lamAbs) ^ ((1 : ℝ) / 3) +
        4 * (σ * A_min_ads ℓ k lamAbs) ^ 2 * ((k / lamAbs) ^ ((1 : ℝ) / 3)) ^ 2 -
        16 * (σ * A_min_ads ℓ k lamAbs) ^ 2 * y1_min_ads ℓ k lamAbs +
        32 * (σ * A_min_ads ℓ k lamAbs) * y1_min_ads ℓ k lamAbs *
          (k / lamAbs) ^ ((1 : ℝ) / 3) := by rfl

/-- Unique positive critical point `r_{+,1}` of `V_eff_ads`. -/
noncomputable def r_min_ads (ℓ k lamAbs : ℝ) : ℝ :=
  -(A_min_ads ℓ k lamAbs / 4) +
    √(-(A_min_ads ℓ k lamAbs ^ 4) + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
      (4 * A_min_ads ℓ k lamAbs)
theorem r_min_ads_def :
    r_min_ads = fun ℓ k lamAbs ↦
      -(A_min_ads ℓ k lamAbs / 4) +
        √(-(A_min_ads ℓ k lamAbs ^ 4) + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
          (4 * A_min_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem r_min_ads_apply (ℓ k lamAbs : ℝ) :
    r_min_ads ℓ k lamAbs =
      -(A_min_ads ℓ k lamAbs / 4) +
        √(-(A_min_ads ℓ k lamAbs ^ 4) + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
          (4 * A_min_ads ℓ k lamAbs) := by rfl

/-- Negative real root `r_{+,2}` of the critical-point quartic. -/
noncomputable def r_min_neg_ads (ℓ k lamAbs : ℝ) : ℝ :=
  -(A_min_ads ℓ k lamAbs / 4) -
    √(-(A_min_ads ℓ k lamAbs ^ 4) + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
      (4 * A_min_ads ℓ k lamAbs)
theorem r_min_neg_ads_def :
    r_min_neg_ads = fun ℓ k lamAbs ↦
      -(A_min_ads ℓ k lamAbs / 4) -
        √(-(A_min_ads ℓ k lamAbs ^ 4) + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
          (4 * A_min_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem r_min_neg_ads_apply (ℓ k lamAbs : ℝ) :
    r_min_neg_ads ℓ k lamAbs =
      -(A_min_ads ℓ k lamAbs / 4) -
        √(-(A_min_ads ℓ k lamAbs ^ 4) + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
          (4 * A_min_ads ℓ k lamAbs) := by rfl

/-- Complex conjugate roots `r_{-,1}` and `r_{-,2}` of the critical-point quartic. -/
noncomputable def r_min_complex_ads (σ ℓ k lamAbs : ℝ) : ℂ :=
  ((A_min_ads ℓ k lamAbs / 4 : ℝ) : ℂ) + (σ : ℂ) * Complex.I *
    ((√(A_min_ads ℓ k lamAbs ^ 4 + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
      (4 * A_min_ads ℓ k lamAbs) : ℝ) : ℂ)
theorem r_min_complex_ads_def :
    r_min_complex_ads = fun (σ ℓ k lamAbs : ℝ) ↦
      ((A_min_ads ℓ k lamAbs / 4 : ℝ) : ℂ) + (σ : ℂ) * Complex.I *
        ((√(A_min_ads ℓ k lamAbs ^ 4 + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
          (4 * A_min_ads ℓ k lamAbs) : ℝ) : ℂ) := by rfl
@[simp, grind =] theorem r_min_complex_ads_apply (σ ℓ k lamAbs : ℝ) :
    r_min_complex_ads σ ℓ k lamAbs =
      ((A_min_ads ℓ k lamAbs / 4 : ℝ) : ℂ) + (σ : ℂ) * Complex.I *
        ((√(A_min_ads ℓ k lamAbs ^ 4 + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
          (4 * A_min_ads ℓ k lamAbs) : ℝ) : ℂ) := by rfl

theorem phi_min_ads_pos {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    0 < phi_min_ads ℓ k lamAbs := by
  rw [phi_min_ads_apply, ← Real.sinh_lt_sinh, Real.sinh_zero, Real.sinh_arsinh]; positivity

theorem v1_min_ads_pos {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    0 < v1_min_ads ℓ k lamAbs := by
  rw [v1_min_ads_apply]
  exact mul_pos (by positivity) (Real.sinh_pos_iff.mpr (by linarith [phi_min_ads_pos hℓ hk hlam]))

/-- `v₁` `(898)` solves the reduced cubic `(892)-(894)` and `y₁` `(903)` solves `(1cap)`. -/
theorem v1_min_ads_root {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lamAbs) :
    v1_min_ads ℓ k lamAbs ^ 3 + 3 * (ℓ ^ 2 / (6 * lamAbs)) * v1_min_ads ℓ k lamAbs +
      2 * (-(k ^ 2 / (64 * lamAbs ^ 2))) = 0 := by
  rw [v1_min_ads_apply]; set θ := phi_min_ads ℓ k lamAbs / 3
  have hsh : 4 * Real.sinh θ ^ 3 + 3 * Real.sinh θ = 3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lamAbs) := by
    rw [← sinh_three_mul, show 3 * θ = phi_min_ads ℓ k lamAbs by ring, phi_min_ads_apply,
      Real.sinh_arsinh]
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hl : √lamAbs ^ 2 = lamAbs := Real.sq_sqrt hlam.le
  have hs60 : √6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsl0 : √lamAbs ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [Real.sqrt_mul (by norm_num) lamAbs]
  have hpoly : (2 * ℓ / (√6 * √lamAbs) * Real.sinh θ) ^ 3 +
      3 * (ℓ ^ 2 / (6 * lamAbs)) * (2 * ℓ / (√6 * √lamAbs) * Real.sinh θ) =
      2 * ℓ ^ 3 / (6 * √6 * lamAbs * √lamAbs) * (4 * Real.sinh θ ^ 3 + 3 * Real.sinh θ) := by
    field_simp [hs60, hsl0, hlam.ne']; rw [h6, hl]; ring
  rw [hpoly, hsh]; field_simp [hs60, hsl0, hlam.ne', hℓ.ne']; rw [hl]; ring

theorem y1_min_ads_root {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    let y := y1_min_ads ℓ k lamAbs
    8 * y ^ 3 - 6 * (k / lamAbs) ^ ((2 : ℝ) / 3) * y ^ 2 +
      (4 * ℓ ^ 2 / lamAbs + (3 / 2) * (k / lamAbs) ^ ((4 : ℝ) / 3)) * y -
      (1 / 8) * (k / lamAbs) ^ ((2 : ℝ) / 3) *
        (8 * ℓ ^ 2 / lamAbs + 3 * (k / lamAbs) ^ ((4 : ℝ) / 3)) = 0 := by
  intro y
  have hy : y = v1_min_ads ℓ k lamAbs + (1 / 4) * (k / lamAbs) ^ ((2 : ℝ) / 3) := by
    dsimp only [y]; rw [y1_min_ads_apply]; ring
  rw [hy, ads_min_cubic_shift_eq hk.le hlam, v1_min_ads_root hℓ hlam, mul_zero]

theorem A_min_ads_pos {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    0 < A_min_ads ℓ k lamAbs := by
  rw [A_min_ads_apply]
  have hsh : 0 < Real.sinh (phi_min_ads ℓ k lamAbs / 3) :=
    Real.sinh_pos_iff.mpr (by linarith [phi_min_ads_pos hℓ hk hlam])
  positivity

theorem A_min_ads_sq_eq {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    A_min_ads ℓ k lamAbs ^ 2 = 8 * v1_min_ads ℓ k lamAbs := by
  rw [A_min_ads_apply, v1_min_ads_apply, mul_pow]
  have hsh : 0 ≤ Real.sinh (phi_min_ads ℓ k lamAbs / 3) :=
    (Real.sinh_pos_iff.mpr (by linarith [phi_min_ads_pos hℓ hk hlam])).le
  rw [Real.sq_sqrt (by positivity)]; ring

/-- Formula `(908)`: `A = √(8 y₁ - 2 (k/|λ|)^{2/3})`. -/
theorem A_min_ads_eq_sqrt {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    A_min_ads ℓ k lamAbs = √(8 * y1_min_ads ℓ k lamAbs - 2 * (k / lamAbs) ^ ((2 : ℝ) / 3)) := by
  have h : 8 * y1_min_ads ℓ k lamAbs - 2 * (k / lamAbs) ^ ((2 : ℝ) / 3) =
      A_min_ads ℓ k lamAbs ^ 2 := by rw [y1_min_ads_apply, A_min_ads_sq_eq hℓ hk hlam]; ring
  rw [h, Real.sqrt_sq (A_min_ads_pos hℓ hk hlam).le]

/-- Fundamental sextic identity `A⁶ + 32 (ℓ²/|λ|) A² = 16 k² / |λ|²`. -/
theorem A_min_ads_pow_six_eq {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    A_min_ads ℓ k lamAbs ^ 6 + 32 * (ℓ ^ 2 / lamAbs) * A_min_ads ℓ k lamAbs ^ 2 =
      16 * k ^ 2 / lamAbs ^ 2 := by
  have hv : v1_min_ads ℓ k lamAbs = A_min_ads ℓ k lamAbs ^ 2 / 8 := by
    linarith [A_min_ads_sq_eq hℓ hk hlam]
  have hr := v1_min_ads_root hℓ hlam (k := k)
  rw [hv] at hr; field_simp [hlam.ne'] at hr ⊢; linarith

/-- Identities `(930)-(931)` and simplified `Δ_± = -A⁴ ± (8 k / |λ|) A`. -/
theorem ads_min_identities_930_931 {σ ℓ k lamAbs : ℝ} (hσ : σ ^ 2 = 1) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) :
    let As := σ * A_min_ads ℓ k lamAbs
    let c := (k / lamAbs) ^ ((1 : ℝ) / 3)
    let y1 := y1_min_ads ℓ k lamAbs
    (As ^ 4 + 4 * As ^ 2 * (k / lamAbs) ^ ((2 : ℝ) / 3) - 16 * As ^ 2 * y1 = -(As ^ 4)) ∧
      (-4 * As ^ 3 * c + 32 * As * y1 * c = σ * (8 * k / lamAbs) * A_min_ads ℓ k lamAbs) ∧
      Delta_min_ads σ ℓ k lamAbs =
        -(A_min_ads ℓ k lamAbs ^ 4) + σ * (8 * k * A_min_ads ℓ k lamAbs / lamAbs) := by
  intro As c y1
  have hc3 : c ^ 3 = k / lamAbs := cbrt_pow_three (div_nonneg hk.le hlam.le)
  have h23 : (k / lamAbs) ^ ((2 : ℝ) / 3) = c ^ 2 :=
    rpow_two_thirds_eq_sq (div_nonneg hk.le hlam.le)
  have h8y : 8 * y1 = A_min_ads ℓ k lamAbs ^ 2 + 2 * c ^ 2 := by
    dsimp only [y1]; rw [y1_min_ads_apply, h23, A_min_ads_sq_eq hℓ hk hlam]; ring
  have hAs2 : As ^ 2 = A_min_ads ℓ k lamAbs ^ 2 := by dsimp only [As]; rw [mul_pow, hσ, one_mul]
  have hAs4 : As ^ 4 = A_min_ads ℓ k lamAbs ^ 4 := by
    calc As ^ 4 = (As ^ 2) ^ 2 := by ring
      _ = A_min_ads ℓ k lamAbs ^ 4 := by rw [hAs2]; ring
  have h1 : As ^ 4 + 4 * As ^ 2 * (k / lamAbs) ^ ((2 : ℝ) / 3) - 16 * As ^ 2 * y1 = -(As ^ 4) := by
    rw [h23]; linear_combination -2 * As ^ 2 * h8y + 2 * As ^ 2 * hAs2
  have h2 : -4 * As ^ 3 * c + 32 * As * y1 * c = σ * (8 * k / lamAbs) * A_min_ads ℓ k lamAbs := by
    calc -4 * As ^ 3 * c + 32 * As * y1 * c
        = -4 * As * As ^ 2 * c + 4 * As * (8 * y1) * c := by ring
      _ = 8 * As * c ^ 3 := by rw [hAs2, h8y]; ring
      _ = σ * (8 * k / lamAbs) * A_min_ads ℓ k lamAbs := by rw [hc3]; dsimp only [As]; ring
  refine ⟨h1, h2, ?_⟩
  rw [Delta_min_ads_apply]
  have h1' : As ^ 4 + 4 * As ^ 2 * c ^ 2 - 16 * As ^ 2 * y1 = -(As ^ 4) := by rw [← h23]; exact h1
  calc As ^ 4 - 4 * As ^ 3 * c + 4 * As ^ 2 * c ^ 2 - 16 * As ^ 2 * y1 + 32 * As * y1 * c
      = (As ^ 4 + 4 * As ^ 2 * c ^ 2 - 16 * As ^ 2 * y1) + (-4 * As ^ 3 * c + 32 * As * y1 * c) :=
          by ring
    _ = -(A_min_ads ℓ k lamAbs ^ 4) + σ * (8 * k * A_min_ads ℓ k lamAbs / lamAbs) := by
          rw [h1', h2, hAs4]; ring

/-- Unconditional upper bound `A³ < 4 k / |λ|` and strict positivity
`0 < -A⁴ + 8 k A / |λ|` for ALL `0 < |λ|, k, ℓ` (no `bound2` required). -/
theorem A_min_ads_cube_lt {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    A_min_ads ℓ k lamAbs ^ 3 < 4 * k / lamAbs := by
  have hA := A_min_ads_pos hℓ hk hlam
  have h6 : (A_min_ads ℓ k lamAbs ^ 3) ^ 2 < (4 * k / lamAbs) ^ 2 := by
    have heq := A_min_ads_pow_six_eq hℓ hk hlam
    have hterm : 0 < 32 * (ℓ ^ 2 / lamAbs) * A_min_ads ℓ k lamAbs ^ 2 := by positivity
    linarith [show (4 * k / lamAbs) ^ 2 = 16 * k ^ 2 / lamAbs ^ 2 by ring,
      show (A_min_ads ℓ k lamAbs ^ 3) ^ 2 = A_min_ads ℓ k lamAbs ^ 6 by ring]
  nlinarith [show (0 : ℝ) < 4 * k / lamAbs by positivity, pow_pos hA 3]

theorem Delta_min_plus_pos {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    0 < -(A_min_ads ℓ k lamAbs ^ 4) + 8 * k * A_min_ads ℓ k lamAbs / lamAbs := by
  have hA := A_min_ads_pos hℓ hk hlam
  have h4 : A_min_ads ℓ k lamAbs ^ 4 < 4 * k * A_min_ads ℓ k lamAbs / lamAbs := by
    have := mul_lt_mul_of_pos_right (A_min_ads_cube_lt hℓ hk hlam) hA
    calc A_min_ads ℓ k lamAbs ^ 4 = A_min_ads ℓ k lamAbs ^ 3 * A_min_ads ℓ k lamAbs := by ring
      _ < 4 * k / lamAbs * A_min_ads ℓ k lamAbs := this
      _ = 4 * k * A_min_ads ℓ k lamAbs / lamAbs := by ring
  have h2 : 8 * k * A_min_ads ℓ k lamAbs / lamAbs = 2 * (4 * k * A_min_ads ℓ k lamAbs / lamAbs) :=
    by ring
  have hpos : 0 < 4 * k * A_min_ads ℓ k lamAbs / lamAbs := by positivity
  linarith

/-- Unconditional sign separation `r_{+,2} < 0 < r_{+,1}` for ALL `0 < |λ|, k, ℓ`. -/
theorem r_min_neg_lt_zero_lt_r_min {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    r_min_neg_ads ℓ k lamAbs < 0 ∧ 0 < r_min_ads ℓ k lamAbs := by
  have hA := A_min_ads_pos hℓ hk hlam
  have hD := Delta_min_plus_pos hℓ hk hlam
  refine ⟨?_, ?_⟩
  · rw [r_min_neg_ads_apply]
    have h1 : 0 < A_min_ads ℓ k lamAbs / 4 := by positivity
    have h2 : 0 < √(-(A_min_ads ℓ k lamAbs ^ 4) + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
        (4 * A_min_ads ℓ k lamAbs) := by positivity
    linarith
  · rw [r_min_ads_apply]
    have hgt : A_min_ads ℓ k lamAbs ^ 2 <
        √(-(A_min_ads ℓ k lamAbs ^ 4) + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) := by
      rw [← Real.sqrt_sq (sq_nonneg (A_min_ads ℓ k lamAbs))]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have := mul_lt_mul_of_pos_right (A_min_ads_cube_lt hℓ hk hlam) hA
      have h4 : A_min_ads ℓ k lamAbs ^ 4 < 4 * k * A_min_ads ℓ k lamAbs / lamAbs := by
        calc A_min_ads ℓ k lamAbs ^ 4 = A_min_ads ℓ k lamAbs ^ 3 * A_min_ads ℓ k lamAbs := by ring
          _ < 4 * k / lamAbs * A_min_ads ℓ k lamAbs := this
          _ = 4 * k * A_min_ads ℓ k lamAbs / lamAbs := by ring
      have h2 : 8 * k * A_min_ads ℓ k lamAbs / lamAbs =
          2 * (4 * k * A_min_ads ℓ k lamAbs / lamAbs) := by ring
      linarith [show (A_min_ads ℓ k lamAbs ^ 2) ^ 2 = A_min_ads ℓ k lamAbs ^ 4 by ring]
    have hdiv : A_min_ads ℓ k lamAbs / 4 <
        √(-(A_min_ads ℓ k lamAbs ^ 4) + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
          (4 * A_min_ads ℓ k lamAbs) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [show A_min_ads ℓ k lamAbs / 4 *
        (4 * A_min_ads ℓ k lamAbs) = A_min_ads ℓ k lamAbs ^ 2 by ring]
    linarith

/-- Exact real factorization of `quartic_c`. -/
theorem ads_crit_quartic_factor {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (r : ℝ) :
    let A := A_min_ads ℓ k lamAbs
    2 * lamAbs * r ^ 4 + k * r - ℓ ^ 2 =
      2 * lamAbs * (r - r_min_ads ℓ k lamAbs) * (r - r_min_neg_ads ℓ k lamAbs) *
        ((r - A / 4) ^ 2 + (A ^ 4 + 8 * k * A / lamAbs) / (16 * A ^ 2)) := by
  intro A
  have hA : 0 < A := A_min_ads_pos hℓ hk hlam
  have hD : 0 < -(A ^ 4) + 8 * k * A / lamAbs := Delta_min_plus_pos hℓ hk hlam
  have hsq : √(-(A ^ 4) + 8 * k * A / lamAbs) ^ 2 = -(A ^ 4) + 8 * k * A / lamAbs :=
    Real.sq_sqrt hD.le
  have h6 : A ^ 6 + 32 * (ℓ ^ 2 / lamAbs) * A ^ 2 = 16 * k ^ 2 / lamAbs ^ 2 :=
    A_min_ads_pow_six_eq hℓ hk hlam
  rw [r_min_ads_apply, r_min_neg_ads_apply]
  have hprod : (r - (-(A / 4) + √(-(A ^ 4) + 8 * k * A / lamAbs) / (4 * A))) *
      (r - (-(A / 4) - √(-(A ^ 4) + 8 * k * A / lamAbs) / (4 * A))) =
      r ^ 2 + (A / 2) * r + (A ^ 2 / 8 - k / (2 * lamAbs * A)) := by
    have hdiff : (r + A / 4) ^ 2 - (√(-(A ^ 4) + 8 * k * A / lamAbs) / (4 * A)) ^ 2 =
        r ^ 2 + (A / 2) * r + (A ^ 2 / 8 - k / (2 * lamAbs * A)) := by
      rw [div_pow, hsq]; field_simp [hA.ne', hlam.ne']; ring
    linarith [show (r - (-(A / 4) + √(-(A ^ 4) + 8 * k * A / lamAbs) / (4 * A))) *
        (r - (-(A / 4) - √(-(A ^ 4) + 8 * k * A / lamAbs) / (4 * A))) =
        (r + A / 4) ^ 2 - (√(-(A ^ 4) + 8 * k * A / lamAbs) / (4 * A)) ^ 2 by ring]
  have hquad : (r - A / 4) ^ 2 + (A ^ 4 + 8 * k * A / lamAbs) / (16 * A ^ 2) =
      r ^ 2 - (A / 2) * r + (A ^ 2 / 8 + k / (2 * lamAbs * A)) := by
    field_simp [hA.ne', hlam.ne']; ring
  change 2 * lamAbs * r ^ 4 + k * r - ℓ ^ 2 =
    2 * lamAbs * (r - (-(A / 4) + √(-(A ^ 4) + 8 * k * A / lamAbs) / (4 * A))) *
      (r - (-(A / 4) - √(-(A ^ 4) + 8 * k * A / lamAbs) / (4 * A))) *
      ((r - A / 4) ^ 2 + (A ^ 4 + 8 * k * A / lamAbs) / (16 * A ^ 2))
  rw [mul_assoc (2 * lamAbs), hprod, hquad]
  have h6' : A ^ 6 * lamAbs ^ 2 + 32 * ℓ ^ 2 * lamAbs * A ^ 2 = 16 * k ^ 2 := by
    field_simp [hlam.ne'] at h6; linarith
  field_simp [hA.ne', hlam.ne']; linear_combination -4 * h6'

/-- All four roots `(939)-(942)` solve `2 |λ| r⁴ + k r - ℓ² = 0` (real over `ℝ`, complex over
`ℂ`). -/
theorem ads_crit_quartic_roots {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    2 * lamAbs * r_min_ads ℓ k lamAbs ^ 4 + k * r_min_ads ℓ k lamAbs - ℓ ^ 2 = 0 ∧
      2 * lamAbs * r_min_neg_ads ℓ k lamAbs ^ 4 + k * r_min_neg_ads ℓ k lamAbs - ℓ ^ 2 = 0 ∧
      ∀ σ : ℝ, σ ^ 2 = 1 →
        (2 * (lamAbs : ℂ)) * r_min_complex_ads σ ℓ k lamAbs ^ 4 +
          (k : ℂ) * r_min_complex_ads σ ℓ k lamAbs - (ℓ : ℂ) ^ 2 = 0 := by
  refine ⟨by rw [ads_crit_quartic_factor hℓ hk hlam]; ring,
    by rw [ads_crit_quartic_factor hℓ hk hlam]; ring, fun σ hσ ↦ ?_⟩
  set A := A_min_ads ℓ k lamAbs
  have hA : 0 < A := A_min_ads_pos hℓ hk hlam
  have hsq : √(A ^ 4 + 8 * k * A / lamAbs) ^ 2 = A ^ 4 + 8 * k * A / lamAbs :=
    Real.sq_sqrt (by positivity)
  have h6 : A ^ 6 + 32 * (ℓ ^ 2 / lamAbs) * A ^ 2 = 16 * k ^ 2 / lamAbs ^ 2 :=
    A_min_ads_pow_six_eq hℓ hk hlam
  have hquadC : (r_min_complex_ads σ ℓ k lamAbs - ((A / 4 : ℝ) : ℂ)) ^ 2 +
      (((A ^ 4 + 8 * k * A / lamAbs) / (16 * A ^ 2) : ℝ) : ℂ) = 0 := by
    rw [r_min_complex_ads_apply]
    have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have hsqC : ((√(A ^ 4 + 8 * k * A / lamAbs) : ℝ) : ℂ) ^ 2 =
        ((A ^ 4 + 8 * k * A / lamAbs : ℝ) : ℂ) := by exact_mod_cast hsq
    calc (((A / 4 : ℝ) : ℂ) + (σ : ℂ) * Complex.I *
            ((√(A ^ 4 + 8 * k * A / lamAbs) / (4 * A) : ℝ) : ℂ) - ((A / 4 : ℝ) : ℂ)) ^ 2 +
            (((A ^ 4 + 8 * k * A / lamAbs) / (16 * A ^ 2) : ℝ) : ℂ)
        = (σ : ℂ) ^ 2 * Complex.I ^ 2 *
            ((√(A ^ 4 + 8 * k * A / lamAbs) : ℝ) : ℂ) ^ 2 / (16 * (A : ℂ) ^ 2) +
            ((A ^ 4 + 8 * k * A / lamAbs : ℝ) : ℂ) / (16 * (A : ℂ) ^ 2) := by push_cast; ring
      _ = 0 := by rw [hσC, Complex.I_sq, hsqC]; ring
  have hfactorC : ∀ z : ℂ,
      (2 * (lamAbs : ℂ)) * z ^ 4 + (k : ℂ) * z - (ℓ : ℂ) ^ 2 =
        (2 * (lamAbs : ℂ)) * (z ^ 2 + ((A / 2 : ℝ) : ℂ) * z +
            ((A ^ 2 / 8 - k / (2 * lamAbs * A) : ℝ) : ℂ)) *
          ((z - ((A / 4 : ℝ) : ℂ)) ^ 2 +
            (((A ^ 4 + 8 * k * A / lamAbs) / (16 * A ^ 2) : ℝ) : ℂ)) := fun z ↦ by
    have h6C : (A : ℂ) ^ 6 * (lamAbs : ℂ) ^ 2 + 32 * (ℓ : ℂ) ^ 2 * (lamAbs : ℂ) * (A : ℂ) ^ 2 =
        16 * (k : ℂ) ^ 2 := by
      exact_mod_cast (show A ^ 6 * lamAbs ^ 2 + 32 * ℓ ^ 2 * lamAbs * A ^ 2 = 16 * k ^ 2 by
        field_simp [hlam.ne'] at h6; linarith)
    have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    have hlC : (lamAbs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    push_cast; field_simp [hAC, hlC]; linear_combination -64 * h6C
  rw [hfactorC, hquadC, mul_zero]

/-- `V_eff_ads'` has the exact sign of `r - r_min_ads` on `(0, ∞)`, making `r_min_ads` the unique
strict global minimizer of `V_eff_ads` on `(0, ∞)`. -/
theorem V_eff_ads'_sign_on_pos {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hr : 0 < r) :
    (r < r_min_ads ℓ k lamAbs → V_eff_ads' ℓ k lamAbs r < 0) ∧
      (r = r_min_ads ℓ k lamAbs → V_eff_ads' ℓ k lamAbs r = 0) ∧
      (r_min_ads ℓ k lamAbs < r → 0 < V_eff_ads' ℓ k lamAbs r) := by
  have hA := A_min_ads_pos hℓ hk hlam
  have hneg := (r_min_neg_lt_zero_lt_r_min hℓ hk hlam).1
  have hq : 0 < (r - A_min_ads ℓ k lamAbs / 4) ^ 2 +
      (A_min_ads ℓ k lamAbs ^ 4 + 8 * k * A_min_ads ℓ k lamAbs / lamAbs) /
        (16 * A_min_ads ℓ k lamAbs ^ 2) := by positivity
  have hrm : 0 < r - r_min_neg_ads ℓ k lamAbs := by linarith
  have hfac := ads_crit_quartic_factor hℓ hk hlam r
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · rw [V_eff_ads'_apply, hfac]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (by linarith)) hrm) hq) (by positivity)
  · rw [V_eff_ads'_apply, hfac, heq]; simp
  · rw [V_eff_ads'_apply, hfac]
    exact div_pos (mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) hrm) hq) (by positivity)

theorem V_eff_ads_strictAntiOn {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    StrictAntiOn (V_eff_ads ℓ k lamAbs) (Set.Ioc 0 (r_min_ads ℓ k lamAbs)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (r_min_ads ℓ k lamAbs)) ?_ ?_
  · exact fun r hr ↦ (hasDerivAt_V_eff_ads ℓ k lamAbs hr.1.ne').continuousAt.continuousWithinAt
  · intro r hr; rw [interior_Ioc] at hr
    rw [(hasDerivAt_V_eff_ads ℓ k lamAbs hr.1.ne').deriv]
    exact (V_eff_ads'_sign_on_pos hℓ hk hlam hr.1).1 hr.2

theorem V_eff_ads_strictMonoOn {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    StrictMonoOn (V_eff_ads ℓ k lamAbs) (Set.Ici (r_min_ads ℓ k lamAbs)) := by
  have hrmin := (r_min_neg_lt_zero_lt_r_min hℓ hk hlam).2
  refine strictMonoOn_of_deriv_pos (convex_Ici (r_min_ads ℓ k lamAbs)) ?_ ?_
  · exact fun r hr ↦ (hasDerivAt_V_eff_ads ℓ k lamAbs
      (lt_of_lt_of_le hrmin hr).ne').continuousAt.continuousWithinAt
  · intro r hr; rw [interior_Ici] at hr
    have hr0 : 0 < r := hrmin.trans hr
    rw [(hasDerivAt_V_eff_ads ℓ k lamAbs hr0.ne').deriv]
    exact (V_eff_ads'_sign_on_pos hℓ hk hlam hr0).2.2 hr

/-- Global minimality of `r_min_ads` on `(0, ∞)` for ALL `0 < |λ|, k, ℓ`. -/
theorem V_eff_ads_min_le {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hr : 0 < r) : V_eff_ads ℓ k lamAbs (r_min_ads ℓ k lamAbs) ≤ V_eff_ads ℓ k lamAbs r := by
  have hrmin := (r_min_neg_lt_zero_lt_r_min hℓ hk hlam).2
  rcases lt_trichotomy r (r_min_ads ℓ k lamAbs) with hlt | rfl | hgt
  · exact (V_eff_ads_strictAntiOn hℓ hk hlam ⟨hr, hlt.le⟩ ⟨hrmin, le_rfl⟩ hlt).le
  · exact le_rfl
  · exact (V_eff_ads_strictMonoOn hℓ hk hlam le_rfl hgt.le hgt).le

theorem V_eff_ads_min_lt {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hr : 0 < r) (hne : r ≠ r_min_ads ℓ k lamAbs) :
    V_eff_ads ℓ k lamAbs (r_min_ads ℓ k lamAbs) < V_eff_ads ℓ k lamAbs r := by
  have hrmin := (r_min_neg_lt_zero_lt_r_min hℓ hk hlam).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact V_eff_ads_strictAntiOn hℓ hk hlam ⟨hr, hlt.le⟩ ⟨hrmin, le_rfl⟩ hlt
  · exact V_eff_ads_strictMonoOn hℓ hk hlam le_rfl hgt.le hgt

/-! ### Section 4: Turning Points `0 < r_A < r_min < r_B` (`L945-1023`) and Source Discrepancies -/

/-- Shift `(946)` transforms the turning-point quartic `(K1)` into `(omegacap)` `(950)`. -/
theorem ads_turn_shift_eq {ℓ k lamAbs u : ℝ} (hk : 0 ≤ k) (hlam : 0 < lamAbs) :
    let r := u + (k / (4 * lamAbs)) ^ ((1 : ℝ) / 3)
    (2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) / (2 * lamAbs) =
      u ^ 4 + (16 * k / lamAbs) ^ ((1 : ℝ) / 3) * u ^ 3 +
        (3 / 2) * (2 * k / lamAbs) ^ ((2 : ℝ) / 3) * u ^ 2 +
        ℓ ^ 2 / (2 * lamAbs) - (3 / 16) * (2 * k / lamAbs) ^ ((4 : ℝ) / 3) := by
  intro r; set c := (2 * k / lamAbs) ^ ((1 : ℝ) / 3)
  have hc3 : c ^ 3 = 2 * k / lamAbs := cbrt_pow_three (by positivity)
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h16 : (16 * k / lamAbs) ^ ((1 : ℝ) / 3) = 2 * c := by
    rw [show 16 * k / lamAbs = 8 * (2 * k / lamAbs) by ring, Real.mul_rpow (by norm_num)
      (by positivity), h8]
  have hshift : (k / (4 * lamAbs)) ^ ((1 : ℝ) / 3) = c / 2 := by
    rw [show k / (4 * lamAbs) = (2 * k / lamAbs) / 8 by ring, Real.div_rpow (by positivity)
      (by norm_num), h8]
  dsimp only [r]
  rw [hshift, h16, rpow_two_thirds_eq_sq (by positivity),
    rpow_four_thirds_eq_pow_four (by positivity)]
  have hk_eq : 2 * k = lamAbs * c ^ 3 := by rw [hc3]; field_simp [hlam.ne']
  calc (2 * lamAbs * (u + c / 2) ^ 4 - 2 * k * (u + c / 2) + ℓ ^ 2) / (2 * lamAbs)
      = (2 * lamAbs * (u + c / 2) ^ 4 - lamAbs * c ^ 3 * (u + c / 2) + ℓ ^ 2) /
          (2 * lamAbs) := by rw [hk_eq]
    _ = u ^ 4 + 2 * c * u ^ 3 + (3 / 2) * c ^ 2 * u ^ 2 + ℓ ^ 2 / (2 * lamAbs) -
          (3 / 16) * c ^ 4 := by field_simp [hlam.ne']; ring

/-- Erratum `(954)`: the printed Bronshtein cubic has `-(8 k/|λ|)^{2/3} ỹ²`
and `-[4 ℓ²/|λ| - 2 (2k/|λ|)^{4/3}] ỹ`, failing to reduce to `(962)` under `(958)`; the repaired
cubic with `-6 (2 k/|λ|)^{2/3} ỹ²` and `-[4 ℓ²/|λ| - (3/2)(2k/|λ|)^{4/3}] ỹ` reduces identically
to `8 (ṽ³ + 3 p̃ ṽ + 2 q̃)`. -/
theorem erratum_ads_954_and_repaired {ℓ k lamAbs : ℝ} (hk : 0 < k) (hlam : 0 < lamAbs) :
    let p_t := -(ℓ ^ 2 / (6 * lamAbs))
    let q_t := -(k ^ 2 / (16 * lamAbs ^ 2))
    let cubicRep : ℝ → ℝ := fun y ↦
      8 * y ^ 3 - 6 * (2 * k / lamAbs) ^ ((2 : ℝ) / 3) * y ^ 2 -
        (4 * ℓ ^ 2 / lamAbs - (3 / 2) * (2 * k / lamAbs) ^ ((4 : ℝ) / 3)) * y +
        (2 * k / lamAbs) ^ ((2 : ℝ) / 3) *
          (ℓ ^ 2 / lamAbs - (3 / (2 : ℝ) ^ ((5 : ℝ) / 3)) * (k / lamAbs) ^ ((4 : ℝ) / 3))
    let cubicPap : ℝ → ℝ := fun y ↦
      8 * y ^ 3 - (8 * k / lamAbs) ^ ((2 : ℝ) / 3) * y ^ 2 -
        (4 * ℓ ^ 2 / lamAbs - 2 * (2 * k / lamAbs) ^ ((4 : ℝ) / 3)) * y +
        (2 * k / lamAbs) ^ ((2 : ℝ) / 3) *
          (ℓ ^ 2 / lamAbs - (3 / (2 : ℝ) ^ ((5 : ℝ) / 3)) * (k / lamAbs) ^ ((4 : ℝ) / 3))
    (∀ v : ℝ, cubicRep (v + (k / (4 * lamAbs)) ^ ((2 : ℝ) / 3)) =
        8 * (v ^ 3 + 3 * p_t * v + 2 * q_t)) ∧
      (¬ ∀ v : ℝ, cubicPap (v + (k / (4 * lamAbs)) ^ ((2 : ℝ) / 3)) =
        8 * (v ^ 3 + 3 * p_t * v + 2 * q_t)) := by
  intro p_t q_t cubicRep cubicPap
  set c := (2 * k / lamAbs) ^ ((1 : ℝ) / 3)
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hc3 : c ^ 3 = 2 * k / lamAbs := cbrt_pow_three (by positivity)
  have h23 : (2 * k / lamAbs) ^ ((2 : ℝ) / 3) = c ^ 2 := rpow_two_thirds_eq_sq (by positivity)
  have h43 : (2 * k / lamAbs) ^ ((4 : ℝ) / 3) = c ^ 4 :=
    rpow_four_thirds_eq_pow_four (by positivity)
  have hsh : (k / (4 * lamAbs)) ^ ((2 : ℝ) / 3) = c ^ 2 / 4 := by
    have h8 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [show k / (4 * lamAbs) = (2 * k / lamAbs) / 8 by ring,
      Real.div_rpow (by positivity) (by norm_num), h23, h8]
  have hconst : (3 / (2 : ℝ) ^ ((5 : ℝ) / 3)) * (k / lamAbs) ^ ((4 : ℝ) / 3) =
      (3 / 8) * c ^ 4 := by
    have h2pow : (2 : ℝ) ^ ((5 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) = 8 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have h25ne : (2 : ℝ) ^ ((5 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    rw [← h43, show 2 * k / lamAbs = 2 * (k / lamAbs) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
    field_simp [h25ne]; rw [← h2pow]
  have hrep : ∀ v : ℝ, cubicRep (v + (k / (4 * lamAbs)) ^ ((2 : ℝ) / 3)) =
      8 * (v ^ 3 + 3 * p_t * v + 2 * q_t) := fun v ↦ by
    dsimp only [cubicRep, p_t, q_t]; rw [hsh, h23, h43, hconst]
    have hc6 : c ^ 6 = 4 * k ^ 2 / lamAbs ^ 2 := by
      calc c ^ 6 = (c ^ 3) ^ 2 := by ring
        _ = (2 * k / lamAbs) ^ 2 := by rw [hc3]
        _ = 4 * k ^ 2 / lamAbs ^ 2 := by ring
    calc 8 * (v + c ^ 2 / 4) ^ 3 - 6 * c ^ 2 * (v + c ^ 2 / 4) ^ 2 -
          (4 * ℓ ^ 2 / lamAbs - 3 / 2 * c ^ 4) * (v + c ^ 2 / 4) +
          c ^ 2 * (ℓ ^ 2 / lamAbs - 3 / 8 * c ^ 4)
        = 8 * v ^ 3 - 4 * ℓ ^ 2 / lamAbs * v - (1 / 4) * c ^ 6 := by ring
      _ = 8 * v ^ 3 - 4 * ℓ ^ 2 / lamAbs * v - (1 / 4) * (4 * k ^ 2 / lamAbs ^ 2) := by rw [hc6]
      _ = 8 * (v ^ 3 + 3 * -(ℓ ^ 2 / (6 * lamAbs)) * v + 2 * -(k ^ 2 / (16 * lamAbs ^ 2))) := by
            field_simp [hlam.ne']; ring
  refine ⟨hrep, fun hpap ↦ ?_⟩
  have h0 := hpap 0; rw [← hrep 0] at h0
  dsimp only [cubicPap, cubicRep] at h0
  rw [zero_add, hsh, h23, h43, hconst] at h0
  have h823 : (8 * k / lamAbs) ^ ((2 : ℝ) / 3) = (4 : ℝ) ^ ((2 : ℝ) / 3) * c ^ 2 := by
    rw [show 8 * k / lamAbs = 4 * (2 * k / lamAbs) by ring,
      Real.mul_rpow (by norm_num) (by positivity), h23]
  rw [h823] at h0
  have h4eq : (4 : ℝ) ^ ((2 : ℝ) / 3) = 8 := by
    have h1 : (8 - (4 : ℝ) ^ ((2 : ℝ) / 3)) * (c ^ 6 / 16) = 0 := by linarith
    linarith [(mul_eq_zero.mp h1).resolve_right (by positivity : c ^ 6 / 16 ≠ 0)]
  have hcube : ((4 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h4eq] at hcube; norm_num at hcube

/-- Turning-point cubic discriminant `(dt)` `(968)` and equivalence with `(bound1)`. -/
theorem ads_turn_disc_eq {ℓ k lamAbs : ℝ} (hlam : lamAbs ≠ 0) :
    (-(k ^ 2 / (16 * lamAbs ^ 2))) ^ 2 + (-(ℓ ^ 2 / (6 * lamAbs))) ^ 3 =
      -(32 * lamAbs * ℓ ^ 6 - 27 * k ^ 4) / (6912 * lamAbs ^ 4) := by
  field_simp [hlam]; ring

theorem ads_turn_disc_pos_iff {ℓ k lamAbs : ℝ} (hℓ : ℓ ≠ 0) (hlam : 0 < lamAbs) :
    (-(k ^ 2 / (16 * lamAbs ^ 2))) ^ 2 + (-(ℓ ^ 2 / (6 * lamAbs))) ^ 3 > 0 ↔
      lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6) := by
  rw [gt_iff_lt, ads_turn_disc_eq hlam.ne', div_pos_iff_of_pos_right (by positivity),
    lt_div_iff₀ (by positivity : 0 < 32 * ℓ ^ 6)]
  constructor <;> intro h <;> linarith

/-- Repaired hyperbolic angle `φ̃` for the turning-point cubic. -/
noncomputable def phi_turn_ads (ℓ k lamAbs : ℝ) : ℝ :=
  Real.arcosh (3 * √6 * k ^ 2 / (8 * ℓ ^ 3 * √lamAbs))
theorem phi_turn_ads_def :
    phi_turn_ads = fun ℓ k lamAbs ↦ Real.arcosh (3 * √6 * k ^ 2 / (8 * ℓ ^ 3 * √lamAbs)) := by rfl
@[simp, grind =] theorem phi_turn_ads_apply (ℓ k lamAbs : ℝ) :
    phi_turn_ads ℓ k lamAbs = Real.arcosh (3 * √6 * k ^ 2 / (8 * ℓ ^ 3 * √lamAbs)) := by rfl

/-- Real root `ṽ₁` of the reduced turning-point cubic. -/
noncomputable def v1_turn_ads (ℓ k lamAbs : ℝ) : ℝ :=
  2 * ℓ / √(6 * lamAbs) * Real.cosh (phi_turn_ads ℓ k lamAbs / 3)
theorem v1_turn_ads_def :
    v1_turn_ads = fun ℓ k lamAbs ↦
      2 * ℓ / √(6 * lamAbs) * Real.cosh (phi_turn_ads ℓ k lamAbs / 3) := by rfl
@[simp, grind =] theorem v1_turn_ads_apply (ℓ k lamAbs : ℝ) :
    v1_turn_ads ℓ k lamAbs = 2 * ℓ / √(6 * lamAbs) * Real.cosh (phi_turn_ads ℓ k lamAbs / 3) := by
  rfl

/-- Real root `ỹ₁` of the repaired Bronshtein turning-point cubic. -/
noncomputable def y1_turn_ads (ℓ k lamAbs : ℝ) : ℝ :=
  (k / (4 * lamAbs)) ^ ((2 : ℝ) / 3) + v1_turn_ads ℓ k lamAbs
theorem y1_turn_ads_def :
    y1_turn_ads = fun ℓ k lamAbs ↦
      (k / (4 * lamAbs)) ^ ((2 : ℝ) / 3) + v1_turn_ads ℓ k lamAbs := by rfl
@[simp, grind =] theorem y1_turn_ads_apply (ℓ k lamAbs : ℝ) :
    y1_turn_ads ℓ k lamAbs = (k / (4 * lamAbs)) ^ ((2 : ℝ) / 3) + v1_turn_ads ℓ k lamAbs := by rfl

/-- Auxiliary Ferrari parameter `Ã` for the turning-point quartic. -/
noncomputable def A_turn_ads (ℓ k lamAbs : ℝ) : ℝ :=
  4 * √(ℓ / √(6 * lamAbs) * Real.cosh (phi_turn_ads ℓ k lamAbs / 3))
theorem A_turn_ads_def :
    A_turn_ads = fun ℓ k lamAbs ↦
      4 * √(ℓ / √(6 * lamAbs) * Real.cosh (phi_turn_ads ℓ k lamAbs / 3)) := by rfl
@[simp, grind =] theorem A_turn_ads_apply (ℓ k lamAbs : ℝ) :
    A_turn_ads ℓ k lamAbs = 4 * √(ℓ / √(6 * lamAbs) * Real.cosh (phi_turn_ads ℓ k lamAbs / 3)) :=
  by rfl

/-- Signed quadratic discriminant `Δ̃_±` for the turning-point quartic. -/
noncomputable def Delta_turn_ads (σ ℓ k lamAbs : ℝ) : ℝ :=
  (σ * A_turn_ads ℓ k lamAbs) ^ 4 +
    4 * (σ * A_turn_ads ℓ k lamAbs) ^ 3 * (2 * k / lamAbs) ^ ((1 : ℝ) / 3) +
    4 * (σ * A_turn_ads ℓ k lamAbs) ^ 2 * ((2 * k / lamAbs) ^ ((1 : ℝ) / 3)) ^ 2 -
    16 * (σ * A_turn_ads ℓ k lamAbs) ^ 2 * y1_turn_ads ℓ k lamAbs -
    32 * (σ * A_turn_ads ℓ k lamAbs) * y1_turn_ads ℓ k lamAbs * (2 * k / lamAbs) ^ ((1 : ℝ) / 3)
theorem Delta_turn_ads_def :
    Delta_turn_ads = fun σ ℓ k lamAbs ↦
      (σ * A_turn_ads ℓ k lamAbs) ^ 4 +
        4 * (σ * A_turn_ads ℓ k lamAbs) ^ 3 * (2 * k / lamAbs) ^ ((1 : ℝ) / 3) +
        4 * (σ * A_turn_ads ℓ k lamAbs) ^ 2 * ((2 * k / lamAbs) ^ ((1 : ℝ) / 3)) ^ 2 -
        16 * (σ * A_turn_ads ℓ k lamAbs) ^ 2 * y1_turn_ads ℓ k lamAbs -
        32 * (σ * A_turn_ads ℓ k lamAbs) * y1_turn_ads ℓ k lamAbs *
          (2 * k / lamAbs) ^ ((1 : ℝ) / 3) := by rfl
@[simp, grind =] theorem Delta_turn_ads_apply (σ ℓ k lamAbs : ℝ) :
    Delta_turn_ads σ ℓ k lamAbs =
      (σ * A_turn_ads ℓ k lamAbs) ^ 4 +
        4 * (σ * A_turn_ads ℓ k lamAbs) ^ 3 * (2 * k / lamAbs) ^ ((1 : ℝ) / 3) +
        4 * (σ * A_turn_ads ℓ k lamAbs) ^ 2 * ((2 * k / lamAbs) ^ ((1 : ℝ) / 3)) ^ 2 -
        16 * (σ * A_turn_ads ℓ k lamAbs) ^ 2 * y1_turn_ads ℓ k lamAbs -
        32 * (σ * A_turn_ads ℓ k lamAbs) * y1_turn_ads ℓ k lamAbs *
          (2 * k / lamAbs) ^ ((1 : ℝ) / 3) := by rfl

/-- Inner turning point `r_A = r̃_{-,1}` of the zero-energy AdS orbit. -/
noncomputable def r_A_ads (ℓ k lamAbs : ℝ) : ℝ :=
  A_turn_ads ℓ k lamAbs / 4 -
    √(-(A_turn_ads ℓ k lamAbs ^ 4) + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs) /
      (4 * A_turn_ads ℓ k lamAbs)
theorem r_A_ads_def :
    r_A_ads = fun ℓ k lamAbs ↦
      A_turn_ads ℓ k lamAbs / 4 -
        √(-(A_turn_ads ℓ k lamAbs ^ 4) + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs) /
          (4 * A_turn_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem r_A_ads_apply (ℓ k lamAbs : ℝ) :
    r_A_ads ℓ k lamAbs =
      A_turn_ads ℓ k lamAbs / 4 -
        √(-(A_turn_ads ℓ k lamAbs ^ 4) + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs) /
          (4 * A_turn_ads ℓ k lamAbs) := by rfl

/-- Outer turning point `r_B = r̃_{-,2}` of the zero-energy AdS orbit. -/
noncomputable def r_B_ads (ℓ k lamAbs : ℝ) : ℝ :=
  A_turn_ads ℓ k lamAbs / 4 +
    √(-(A_turn_ads ℓ k lamAbs ^ 4) + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs) /
      (4 * A_turn_ads ℓ k lamAbs)
theorem r_B_ads_def :
    r_B_ads = fun ℓ k lamAbs ↦
      A_turn_ads ℓ k lamAbs / 4 +
        √(-(A_turn_ads ℓ k lamAbs ^ 4) + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs) /
          (4 * A_turn_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem r_B_ads_apply (ℓ k lamAbs : ℝ) :
    r_B_ads ℓ k lamAbs =
      A_turn_ads ℓ k lamAbs / 4 +
        √(-(A_turn_ads ℓ k lamAbs ^ 4) + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs) /
          (4 * A_turn_ads ℓ k lamAbs) := by rfl

/-- Real part `a = -Ã / 4` of the complex turning-point roots. -/
noncomputable def a_ads (ℓ k lamAbs : ℝ) : ℝ := -(A_turn_ads ℓ k lamAbs / 4)
theorem a_ads_def : a_ads = fun ℓ k lamAbs ↦ -(A_turn_ads ℓ k lamAbs / 4) := by rfl
@[simp, grind =] theorem a_ads_apply (ℓ k lamAbs : ℝ) :
    a_ads ℓ k lamAbs = -(A_turn_ads ℓ k lamAbs / 4) := by rfl

/-- Imaginary part `b` of the complex turning-point roots. -/
noncomputable def b_ads (ℓ k lamAbs : ℝ) : ℝ :=
  √(A_turn_ads ℓ k lamAbs ^ 4 + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs) /
    (4 * A_turn_ads ℓ k lamAbs)
theorem b_ads_def :
    b_ads = fun ℓ k lamAbs ↦
      √(A_turn_ads ℓ k lamAbs ^ 4 + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs) /
        (4 * A_turn_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem b_ads_apply (ℓ k lamAbs : ℝ) :
    b_ads ℓ k lamAbs =
      √(A_turn_ads ℓ k lamAbs ^ 4 + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs) /
        (4 * A_turn_ads ℓ k lamAbs) := by rfl

/-- Complex conjugate roots `r̃_{+,1}` and `r̃_{+,2}` of the turning-point quartic. -/
noncomputable def r_turn_complex_ads (σ ℓ k lamAbs : ℝ) : ℂ :=
  (a_ads ℓ k lamAbs : ℂ) + (σ : ℂ) * Complex.I * (b_ads ℓ k lamAbs : ℂ)
theorem r_turn_complex_ads_def :
    r_turn_complex_ads = fun (σ ℓ k lamAbs : ℝ) ↦
      (a_ads ℓ k lamAbs : ℂ) + (σ : ℂ) * Complex.I * (b_ads ℓ k lamAbs : ℂ) := by rfl
@[simp, grind =] theorem r_turn_complex_ads_apply (σ ℓ k lamAbs : ℝ) :
    r_turn_complex_ads σ ℓ k lamAbs =
      (a_ads ℓ k lamAbs : ℂ) + (σ : ℂ) * Complex.I * (b_ads ℓ k lamAbs : ℂ) := by rfl

theorem one_lt_cosh_arg_turn_iff {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs) :
    1 < 3 * √6 * k ^ 2 / (8 * ℓ ^ 3 * √lamAbs) ↔ lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6) := by
  rw [one_lt_div (by positivity : 0 < 8 * ℓ ^ 3 * √lamAbs),
    lt_div_iff₀ (by positivity : 0 < 32 * ℓ ^ 6)]
  have hsq : (8 * ℓ ^ 3 * √lamAbs) ^ 2 < (3 * √6 * k ^ 2) ^ 2 ↔
      8 * ℓ ^ 3 * √lamAbs < 3 * √6 * k ^ 2 :=
    ⟨fun h ↦ by nlinarith [show (0 : ℝ) < 8 * ℓ ^ 3 * √lamAbs by positivity,
      show (0 : ℝ) < 3 * √6 * k ^ 2 by positivity],
     fun h ↦ by nlinarith [show (0 : ℝ) < 8 * ℓ ^ 3 * √lamAbs by positivity]⟩
  rw [← hsq]
  have hL : (8 * ℓ ^ 3 * √lamAbs) ^ 2 = 64 * ℓ ^ 6 * lamAbs := by
    calc (8 * ℓ ^ 3 * √lamAbs) ^ 2 = 64 * ℓ ^ 6 * √lamAbs ^ 2 := by ring
      _ = 64 * ℓ ^ 6 * lamAbs := by rw [Real.sq_sqrt hlam.le]
  have hR : (3 * √6 * k ^ 2) ^ 2 = 54 * k ^ 4 := by
    calc (3 * √6 * k ^ 2) ^ 2 = 9 * √6 ^ 2 * k ^ 4 := by ring
      _ = 54 * k ^ 4 := by rw [Real.sq_sqrt (by norm_num)]; ring
  rw [hL, hR]; constructor <;> intro h <;> linarith

/-- `ṽ₁` with repaired `φ̃ = arcosh (3 √6 k² / (8 ℓ³ √|λ|))` solves `(962)-(964)`. -/
theorem v1_turn_ads_root {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    v1_turn_ads ℓ k lamAbs ^ 3 + 3 * (-(ℓ ^ 2 / (6 * lamAbs))) * v1_turn_ads ℓ k lamAbs +
      2 * (-(k ^ 2 / (16 * lamAbs ^ 2))) = 0 := by
  rw [v1_turn_ads_apply]; set θ := phi_turn_ads ℓ k lamAbs / 3
  have harg := (one_lt_cosh_arg_turn_iff hℓ hk hlam).mpr hb1
  have hch : 4 * Real.cosh θ ^ 3 - 3 * Real.cosh θ = 3 * √6 * k ^ 2 / (8 * ℓ ^ 3 * √lamAbs) := by
    rw [← cosh_three_mul, show 3 * θ = phi_turn_ads ℓ k lamAbs by ring, phi_turn_ads_apply,
      Real.cosh_arcosh harg.le]
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hl : √lamAbs ^ 2 = lamAbs := Real.sq_sqrt hlam.le
  have hs60 : √6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsl0 : √lamAbs ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [Real.sqrt_mul (by norm_num) lamAbs]
  have hpoly : (2 * ℓ / (√6 * √lamAbs) * Real.cosh θ) ^ 3 +
      3 * (-(ℓ ^ 2 / (6 * lamAbs))) * (2 * ℓ / (√6 * √lamAbs) * Real.cosh θ) =
      2 * ℓ ^ 3 / (6 * √6 * lamAbs * √lamAbs) * (4 * Real.cosh θ ^ 3 - 3 * Real.cosh θ) := by
    field_simp [hs60, hsl0, hlam.ne']; rw [h6, hl]; ring
  rw [hpoly, hch]; field_simp [hs60, hsl0, hlam.ne', hℓ.ne']; rw [hl]; ring

/-- Erratum `(973)` & `(1222)`: printed `cosh φ̃ = 3 √6 k² / (32 ℓ³ √|λ|)` has denominator `32`
instead of `8`, giving residual `-3 k² / (32 |λ|²) ≠ 0` in `(962)` even under `(bound2)`. -/
theorem erratum_ads_973_and_repaired {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb2 : lamAbs < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    let vPap := 2 * ℓ / √(6 * lamAbs) *
      Real.cosh (Real.arcosh (3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lamAbs)) / 3)
    vPap ^ 3 + 3 * (-(ℓ ^ 2 / (6 * lamAbs))) * vPap + 2 * (-(k ^ 2 / (16 * lamAbs ^ 2))) =
        -(3 * k ^ 2 / (32 * lamAbs ^ 2)) ∧
      vPap ^ 3 + 3 * (-(ℓ ^ 2 / (6 * lamAbs))) * vPap + 2 * (-(k ^ 2 / (16 * lamAbs ^ 2))) ≠ 0 ∧
      v1_turn_ads ℓ k lamAbs ^ 3 + 3 * (-(ℓ ^ 2 / (6 * lamAbs))) * v1_turn_ads ℓ k lamAbs +
        2 * (-(k ^ 2 / (16 * lamAbs ^ 2))) = 0 := by
  intro vPap
  have hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6) := by
    have : 0 < 27 * k ^ 4 / (512 * ℓ ^ 6) := by positivity
    linarith [show 27 * k ^ 4 / (32 * ℓ ^ 6) = 16 * (27 * k ^ 4 / (512 * ℓ ^ 6)) by ring]
  have harg : 1 ≤ 3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lamAbs) := by
    rw [one_le_div (by positivity : 0 < 32 * ℓ ^ 3 * √lamAbs)]
    have hlt := (lt_div_iff₀ (by positivity : 0 < 512 * ℓ ^ 6)).mp hb2
    have hsq : (32 * ℓ ^ 3 * √lamAbs) ^ 2 ≤ (3 * √6 * k ^ 2) ^ 2 := by
      calc (32 * ℓ ^ 3 * √lamAbs) ^ 2 = 1024 * ℓ ^ 6 * √lamAbs ^ 2 := by ring
        _ = 1024 * ℓ ^ 6 * lamAbs := by rw [Real.sq_sqrt hlam.le]
        _ ≤ 54 * k ^ 4 := by linarith
        _ = 9 * √6 ^ 2 * k ^ 4 := by rw [Real.sq_sqrt (by norm_num)]; ring
        _ = (3 * √6 * k ^ 2) ^ 2 := by ring
    nlinarith [show (0 : ℝ) < 3 * √6 * k ^ 2 by positivity]
  set θ := Real.arcosh (3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lamAbs)) / 3
  have hch : 4 * Real.cosh θ ^ 3 - 3 * Real.cosh θ = 3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lamAbs) := by
    rw [← cosh_three_mul, show 3 * θ = Real.arcosh (3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lamAbs))
      by ring, Real.cosh_arcosh harg]
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hl : √lamAbs ^ 2 = lamAbs := Real.sq_sqrt hlam.le
  have hs60 : √6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsl0 : √lamAbs ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hres : vPap ^ 3 + 3 * (-(ℓ ^ 2 / (6 * lamAbs))) * vPap +
      2 * (-(k ^ 2 / (16 * lamAbs ^ 2))) = -(3 * k ^ 2 / (32 * lamAbs ^ 2)) := by
    dsimp only [vPap]; rw [Real.sqrt_mul (by norm_num) lamAbs]
    have hpoly : (2 * ℓ / (√6 * √lamAbs) * Real.cosh θ) ^ 3 +
        3 * (-(ℓ ^ 2 / (6 * lamAbs))) * (2 * ℓ / (√6 * √lamAbs) * Real.cosh θ) =
        2 * ℓ ^ 3 / (6 * √6 * lamAbs * √lamAbs) * (4 * Real.cosh θ ^ 3 - 3 * Real.cosh θ) := by
      field_simp [hs60, hsl0, hlam.ne']; rw [h6, hl]; ring
    rw [hpoly, hch]; field_simp [hs60, hsl0, hlam.ne', hℓ.ne']; rw [hl]; ring
  exact ⟨hres, by rw [hres]; exact neg_ne_zero.mpr (by positivity), v1_turn_ads_root hℓ hk hlam hb1⟩

theorem A_turn_ads_pos {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lamAbs) :
    0 < A_turn_ads ℓ k lamAbs := by
  rw [A_turn_ads_apply]; have hch := Real.cosh_pos (phi_turn_ads ℓ k lamAbs / 3); positivity

theorem A_turn_ads_sq_eq {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lamAbs) :
    A_turn_ads ℓ k lamAbs ^ 2 = 8 * v1_turn_ads ℓ k lamAbs := by
  rw [A_turn_ads_apply, v1_turn_ads_apply, mul_pow]
  have hch := (Real.cosh_pos (phi_turn_ads ℓ k lamAbs / 3)).le
  rw [Real.sq_sqrt (by positivity)]; ring

/-- Fundamental sextic identity `Ã⁶ - 32 (ℓ²/|λ|) Ã² = 64 k² / |λ|²`. -/
theorem A_turn_ads_pow_six_eq {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    A_turn_ads ℓ k lamAbs ^ 6 - 32 * (ℓ ^ 2 / lamAbs) * A_turn_ads ℓ k lamAbs ^ 2 =
      64 * k ^ 2 / lamAbs ^ 2 := by
  have hv : v1_turn_ads ℓ k lamAbs = A_turn_ads ℓ k lamAbs ^ 2 / 8 := by
    linarith [A_turn_ads_sq_eq hℓ hlam (k := k)]
  have hr := v1_turn_ads_root hℓ hk hlam hb1
  rw [hv] at hr; field_simp [hlam.ne'] at hr ⊢; linarith

/-- Key two-sided bound `8 k < |λ| Ã³ < 16 k` under `(bound1)`. -/
theorem A_turn_ads_bounds {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    8 * k < lamAbs * A_turn_ads ℓ k lamAbs ^ 3 ∧ lamAbs * A_turn_ads ℓ k lamAbs ^ 3 < 16 * k := by
  set A := A_turn_ads ℓ k lamAbs
  have hA : 0 < A := A_turn_ads_pos hℓ hlam
  have h6 : A ^ 6 - 32 * (ℓ ^ 2 / lamAbs) * A ^ 2 = 64 * k ^ 2 / lamAbs ^ 2 :=
    A_turn_ads_pow_six_eq hℓ hk hlam hb1
  have hlow : 8 * k < lamAbs * A ^ 3 := by
    have hsq : (8 * k) ^ 2 < (lamAbs * A ^ 3) ^ 2 := by
      have hterm : 0 < 32 * lamAbs * ℓ ^ 2 * A ^ 2 := by positivity
      have h6' : lamAbs ^ 2 * A ^ 6 - 32 * lamAbs * ℓ ^ 2 * A ^ 2 = 64 * k ^ 2 := by
        field_simp [hlam.ne'] at h6; linarith
      nlinarith [show (lamAbs * A ^ 3) ^ 2 = lamAbs ^ 2 * A ^ 6 by ring,
        show (8 * k) ^ 2 = 64 * k ^ 2 by ring]
    nlinarith [show (0 : ℝ) < lamAbs * A ^ 3 by positivity]
  refine ⟨hlow, ?_⟩
  by_contra! hge
  set x := lamAbs * A ^ 3 / k
  have hx16 : 16 ≤ x := (le_div_iff₀ hk).mpr hge
  have hxsq : x ^ 2 = lamAbs ^ 2 * A ^ 6 / k ^ 2 := by dsimp only [x]; ring
  have h32 : 32 * (ℓ ^ 2 / lamAbs) * A ^ 2 = (x ^ 2 - 64) * (k ^ 2 / lamAbs ^ 2) := by
    rw [hxsq]; field_simp [hk.ne', hlam.ne'] at h6 ⊢; linarith
  have hcube : (x ^ 2 - 64) ^ 3 * k ^ 4 = 1024 * (32 * lamAbs * ℓ ^ 6) * x ^ 2 := by
    have heq : 32768 * ℓ ^ 6 * A ^ 6 / lamAbs ^ 3 = (x ^ 2 - 64) ^ 3 * k ^ 6 / lamAbs ^ 6 := by
      calc 32768 * ℓ ^ 6 * A ^ 6 / lamAbs ^ 3 = (32 * (ℓ ^ 2 / lamAbs) * A ^ 2) ^ 3 := by ring
        _ = ((x ^ 2 - 64) * (k ^ 2 / lamAbs ^ 2)) ^ 3 := by rw [h32]
        _ = (x ^ 2 - 64) ^ 3 * k ^ 6 / lamAbs ^ 6 := by ring
    have hA6 : lamAbs ^ 2 * A ^ 6 = x ^ 2 * k ^ 2 := by rw [hxsq]; field_simp [hk.ne']
    field_simp [hlam.ne'] at heq
    have heq2 : (x ^ 2 - 64) ^ 3 * k ^ 6 = 32768 * lamAbs * ℓ ^ 6 * (lamAbs ^ 2 * A ^ 6) := by
      linarith
    rw [hA6] at heq2
    apply mul_right_cancel₀ (by positivity : k ^ 2 ≠ 0)
    linarith [show (x ^ 2 - 64) ^ 3 * k ^ 4 * k ^ 2 = (x ^ 2 - 64) ^ 3 * k ^ 6 by ring,
      show 1024 * (32 * lamAbs * ℓ ^ 6) * x ^ 2 * k ^ 2 =
        32768 * lamAbs * ℓ ^ 6 * (x ^ 2 * k ^ 2) by ring]
  have hb1' : 32 * lamAbs * ℓ ^ 6 < 27 * k ^ 4 := by
    have := (lt_div_iff₀ (by positivity : 0 < 32 * ℓ ^ 6)).mp hb1; linarith
  have hlt : (x ^ 2 - 64) ^ 3 < 27648 * x ^ 2 := by
    have h1 : (x ^ 2 - 64) ^ 3 * k ^ 4 < 27648 * x ^ 2 * k ^ 4 := by
      rw [hcube]; nlinarith [show (0 : ℝ) < x ^ 2 by positivity]
    nlinarith [show (0 : ℝ) < k ^ 4 by positivity]
  set u := x ^ 2 - 256
  have hu : 0 ≤ u := by dsimp only [u]; nlinarith
  have hfac : (x ^ 2 - 64) ^ 3 - 27648 * x ^ 2 = u * (u ^ 2 + 576 * u + 82944) := by
    dsimp only [u]; ring
  have hnonneg : 0 ≤ u * (u ^ 2 + 576 * u + 82944) := mul_nonneg hu (by nlinarith)
  linarith

/-- Identities `(1004)-(1005)` and simplified `Δ̃_± = -Ã⁴ ∓ (16 k / |λ|) Ã`. -/
theorem ads_turn_identities_1004_1005 {σ ℓ k lamAbs : ℝ} (hσ : σ ^ 2 = 1) (hℓ : 0 < ℓ)
    (hk : 0 < k) (hlam : 0 < lamAbs) :
    let As := σ * A_turn_ads ℓ k lamAbs
    let c := (2 * k / lamAbs) ^ ((1 : ℝ) / 3)
    let y1 := y1_turn_ads ℓ k lamAbs
    (As ^ 4 + 4 * As ^ 2 * (2 * k / lamAbs) ^ ((2 : ℝ) / 3) - 16 * As ^ 2 * y1 = -(As ^ 4)) ∧
      (4 * As ^ 3 * c - 32 * As * y1 * c = -(σ * (16 * k / lamAbs) * A_turn_ads ℓ k lamAbs)) ∧
      Delta_turn_ads σ ℓ k lamAbs =
        -(A_turn_ads ℓ k lamAbs ^ 4) - σ * (16 * k * A_turn_ads ℓ k lamAbs / lamAbs) := by
  intro As c y1
  have hc3 : c ^ 3 = 2 * k / lamAbs := cbrt_pow_three (by positivity)
  have h23 : (2 * k / lamAbs) ^ ((2 : ℝ) / 3) = c ^ 2 := rpow_two_thirds_eq_sq (by positivity)
  have hsh : (k / (4 * lamAbs)) ^ ((2 : ℝ) / 3) = c ^ 2 / 4 := by
    have h8 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [show k / (4 * lamAbs) = (2 * k / lamAbs) / 8 by ring,
      Real.div_rpow (by positivity) (by norm_num), h23, h8]
  have h8y : 8 * y1 = A_turn_ads ℓ k lamAbs ^ 2 + 2 * c ^ 2 := by
    dsimp only [y1]; rw [y1_turn_ads_apply, hsh, A_turn_ads_sq_eq hℓ hlam]; ring
  have hAs2 : As ^ 2 = A_turn_ads ℓ k lamAbs ^ 2 := by dsimp only [As]; rw [mul_pow, hσ, one_mul]
  have hAs4 : As ^ 4 = A_turn_ads ℓ k lamAbs ^ 4 := by
    calc As ^ 4 = (As ^ 2) ^ 2 := by ring
      _ = A_turn_ads ℓ k lamAbs ^ 4 := by rw [hAs2]; ring
  have h1 : As ^ 4 + 4 * As ^ 2 * (2 * k / lamAbs) ^ ((2 : ℝ) / 3) - 16 * As ^ 2 * y1 =
      -(As ^ 4) := by rw [h23]; linear_combination -2 * As ^ 2 * h8y + 2 * As ^ 2 * hAs2
  have h2 : 4 * As ^ 3 * c - 32 * As * y1 * c =
      -(σ * (16 * k / lamAbs) * A_turn_ads ℓ k lamAbs) := by
    calc 4 * As ^ 3 * c - 32 * As * y1 * c
        = 4 * As * As ^ 2 * c - 4 * As * (8 * y1) * c := by ring
      _ = -(8 * As * c ^ 3) := by rw [hAs2, h8y]; ring
      _ = -(σ * (16 * k / lamAbs) * A_turn_ads ℓ k lamAbs) := by rw [hc3]; dsimp only [As]; ring
  refine ⟨h1, h2, ?_⟩
  rw [Delta_turn_ads_apply]
  have h1' : As ^ 4 + 4 * As ^ 2 * c ^ 2 - 16 * As ^ 2 * y1 = -(As ^ 4) := by rw [← h23]; exact h1
  calc As ^ 4 + 4 * As ^ 3 * c + 4 * As ^ 2 * c ^ 2 - 16 * As ^ 2 * y1 - 32 * As * y1 * c
      = (As ^ 4 + 4 * As ^ 2 * c ^ 2 - 16 * As ^ 2 * y1) + (4 * As ^ 3 * c - 32 * As * y1 * c) :=
          by ring
    _ = -(A_turn_ads ℓ k lamAbs ^ 4) - σ * (16 * k * A_turn_ads ℓ k lamAbs / lamAbs) := by
          rw [h1', h2, hAs4]; ring

/-- Turning points `r_A, r_B` agree with the `(999)-(1000)` / `(1216)-(1217)` `Δ̃_-` form. -/
theorem r_A_r_B_eq_Delta_turn_minus {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) :
    let Am := -A_turn_ads ℓ k lamAbs
    r_A_ads ℓ k lamAbs = -(Am / 4) + √(Delta_turn_ads (-1) ℓ k lamAbs) / (4 * Am) ∧
      r_B_ads ℓ k lamAbs = -(Am / 4) - √(Delta_turn_ads (-1) ℓ k lamAbs) / (4 * Am) := by
  intro Am
  have hD := (ads_turn_identities_1004_1005 (σ := -1) (by norm_num) hℓ hk hlam).2.2
  rw [r_A_ads_apply, r_B_ads_apply, hD]; dsimp only [Am]
  rw [show -(A_turn_ads ℓ k lamAbs ^ 4) - -1 * (16 * k * A_turn_ads ℓ k lamAbs / lamAbs) =
    -(A_turn_ads ℓ k lamAbs ^ 4) + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs by ring]
  constructor <;> ring

theorem Delta_turn_minus_pos {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    0 < -(A_turn_ads ℓ k lamAbs ^ 4) + 16 * k * A_turn_ads ℓ k lamAbs / lamAbs := by
  have hA := A_turn_ads_pos hℓ hlam (k := k)
  have hup := (A_turn_ads_bounds hℓ hk hlam hb1).2
  have h1 : A_turn_ads ℓ k lamAbs ^ 4 < 16 * k * A_turn_ads ℓ k lamAbs / lamAbs := by
    rw [lt_div_iff₀ hlam]
    nlinarith [show A_turn_ads ℓ k lamAbs ^ 4 * lamAbs =
      (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) * A_turn_ads ℓ k lamAbs by ring]
  linarith

/-- Exact factorization `2 |λ| r⁴ - 2 k r + ℓ² = 2 |λ| (r - r_A)(r - r_B)((r - a)² + b²)`. -/
theorem ads_turning_quartic_factor {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) (r : ℝ) :
    2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2 =
      2 * lamAbs * (r - r_A_ads ℓ k lamAbs) * (r - r_B_ads ℓ k lamAbs) *
        ((r - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2) := by
  set A := A_turn_ads ℓ k lamAbs
  have hA : 0 < A := A_turn_ads_pos hℓ hlam
  have hD : 0 < -(A ^ 4) + 16 * k * A / lamAbs := Delta_turn_minus_pos hℓ hk hlam hb1
  have hsq1 : √(-(A ^ 4) + 16 * k * A / lamAbs) ^ 2 = -(A ^ 4) + 16 * k * A / lamAbs :=
    Real.sq_sqrt hD.le
  have hsq2 : √(A ^ 4 + 16 * k * A / lamAbs) ^ 2 = A ^ 4 + 16 * k * A / lamAbs :=
    Real.sq_sqrt (by positivity)
  have h6 : A ^ 6 - 32 * (ℓ ^ 2 / lamAbs) * A ^ 2 = 64 * k ^ 2 / lamAbs ^ 2 :=
    A_turn_ads_pow_six_eq hℓ hk hlam hb1
  rw [r_A_ads_apply, r_B_ads_apply, a_ads_apply, b_ads_apply]
  have hprod : (r - (A / 4 - √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A))) *
      (r - (A / 4 + √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A))) =
      r ^ 2 - (A / 2) * r + (A ^ 2 / 8 - k / (lamAbs * A)) := by
    have hdiff : (r - A / 4) ^ 2 - (√(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A)) ^ 2 =
        r ^ 2 - (A / 2) * r + (A ^ 2 / 8 - k / (lamAbs * A)) := by
      rw [div_pow, hsq1]; field_simp [hA.ne', hlam.ne']; ring
    linarith [show (r - (A / 4 - √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A))) *
        (r - (A / 4 + √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A))) =
        (r - A / 4) ^ 2 - (√(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A)) ^ 2 by ring]
  have hquad : (r - -(A / 4)) ^ 2 + (√(A ^ 4 + 16 * k * A / lamAbs) / (4 * A)) ^ 2 =
      r ^ 2 + (A / 2) * r + (A ^ 2 / 8 + k / (lamAbs * A)) := by
    rw [div_pow, hsq2]; field_simp [hA.ne', hlam.ne']; ring
  change 2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2 =
    2 * lamAbs * (r - (A / 4 - √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A))) *
      (r - (A / 4 + √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A))) *
      ((r - -(A / 4)) ^ 2 + (√(A ^ 4 + 16 * k * A / lamAbs) / (4 * A)) ^ 2)
  rw [mul_assoc (2 * lamAbs), hprod, hquad]
  have h6' : A ^ 6 * lamAbs ^ 2 - 32 * ℓ ^ 2 * lamAbs * A ^ 2 = 64 * k ^ 2 := by
    field_simp [hlam.ne'] at h6; linarith
  field_simp [hA.ne', hlam.ne']; linear_combination -4 * h6'

/-- Vieta sum and product identities for `r_A, r_B, a, b`. -/
theorem ads_turning_vieta {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    let A := A_turn_ads ℓ k lamAbs
    r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs = A / 2 ∧
      r_A_ads ℓ k lamAbs * r_B_ads ℓ k lamAbs = A ^ 2 / 8 - k / (lamAbs * A) ∧
      a_ads ℓ k lamAbs ^ 2 + b_ads ℓ k lamAbs ^ 2 = A ^ 2 / 8 + k / (lamAbs * A) := by
  intro A
  have hA : 0 < A := A_turn_ads_pos hℓ hlam
  have hD : 0 < -(A ^ 4) + 16 * k * A / lamAbs := Delta_turn_minus_pos hℓ hk hlam hb1
  have hsq1 : √(-(A ^ 4) + 16 * k * A / lamAbs) ^ 2 = -(A ^ 4) + 16 * k * A / lamAbs :=
    Real.sq_sqrt hD.le
  have hsq2 : √(A ^ 4 + 16 * k * A / lamAbs) ^ 2 = A ^ 4 + 16 * k * A / lamAbs :=
    Real.sq_sqrt (by positivity)
  rw [r_A_ads_apply, r_B_ads_apply, a_ads_apply, b_ads_apply]
  refine ⟨by ring, ?_, ?_⟩
  · change (A / 4 - √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A)) *
        (A / 4 + √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A)) = A ^ 2 / 8 - k / (lamAbs * A)
    have h1 : (A / 4 - √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A)) *
        (A / 4 + √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A)) =
        (A / 4) ^ 2 - (√(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A)) ^ 2 := by ring
    rw [h1, div_pow, div_pow, hsq1]; field_simp [hA.ne', hlam.ne']; ring
  · change (-(A / 4)) ^ 2 + (√(A ^ 4 + 16 * k * A / lamAbs) / (4 * A)) ^ 2 =
        A ^ 2 / 8 + k / (lamAbs * A)
    rw [div_pow, hsq2]; field_simp [hA.ne', hlam.ne']; ring

/-- All four roots `(1013)-(1016)` solve `2 |λ| r⁴ - 2 k r + ℓ² = 0`. -/
theorem ads_turning_quartic_roots {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    2 * lamAbs * r_A_ads ℓ k lamAbs ^ 4 - 2 * k * r_A_ads ℓ k lamAbs + ℓ ^ 2 = 0 ∧
      2 * lamAbs * r_B_ads ℓ k lamAbs ^ 4 - 2 * k * r_B_ads ℓ k lamAbs + ℓ ^ 2 = 0 ∧
      ∀ σ : ℝ, σ ^ 2 = 1 →
        (2 * (lamAbs : ℂ)) * r_turn_complex_ads σ ℓ k lamAbs ^ 4 -
          (2 * (k : ℂ)) * r_turn_complex_ads σ ℓ k lamAbs + (ℓ : ℂ) ^ 2 = 0 := by
  refine ⟨by rw [ads_turning_quartic_factor hℓ hk hlam hb1]; ring,
    by rw [ads_turning_quartic_factor hℓ hk hlam hb1]; ring, fun σ hσ ↦ ?_⟩
  set A := A_turn_ads ℓ k lamAbs
  have hA : 0 < A := A_turn_ads_pos hℓ hlam
  have h6 : A ^ 6 - 32 * (ℓ ^ 2 / lamAbs) * A ^ 2 = 64 * k ^ 2 / lamAbs ^ 2 :=
    A_turn_ads_pow_six_eq hℓ hk hlam hb1
  have hsq2 : √(A ^ 4 + 16 * k * A / lamAbs) ^ 2 = A ^ 4 + 16 * k * A / lamAbs :=
    Real.sq_sqrt (by positivity)
  have hquadC : (r_turn_complex_ads σ ℓ k lamAbs - (a_ads ℓ k lamAbs : ℂ)) ^ 2 +
      (b_ads ℓ k lamAbs : ℂ) ^ 2 = 0 := by
    rw [r_turn_complex_ads_apply]
    have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    calc ((a_ads ℓ k lamAbs : ℂ) + (σ : ℂ) * Complex.I * (b_ads ℓ k lamAbs : ℂ) -
            (a_ads ℓ k lamAbs : ℂ)) ^ 2 + (b_ads ℓ k lamAbs : ℂ) ^ 2
        = ((σ : ℂ) ^ 2 * Complex.I ^ 2 + 1) * (b_ads ℓ k lamAbs : ℂ) ^ 2 := by ring
      _ = 0 := by rw [hσC, Complex.I_sq]; ring
  have hfactorC : ∀ z : ℂ,
      (2 * (lamAbs : ℂ)) * z ^ 4 - (2 * (k : ℂ)) * z + (ℓ : ℂ) ^ 2 =
        (2 * (lamAbs : ℂ)) * (z ^ 2 - ((A / 2 : ℝ) : ℂ) * z +
            ((A ^ 2 / 8 - k / (lamAbs * A) : ℝ) : ℂ)) *
          ((z - (a_ads ℓ k lamAbs : ℂ)) ^ 2 + (b_ads ℓ k lamAbs : ℂ) ^ 2) := fun z ↦ by
    have hb2 : (b_ads ℓ k lamAbs : ℂ) ^ 2 =
        (((A ^ 4 + 16 * k * A / lamAbs) / (16 * A ^ 2) : ℝ) : ℂ) := by
      rw [b_ads_apply]; push_cast
      have hsqC : ((√(A ^ 4 + 16 * k * A / lamAbs) : ℝ) : ℂ) ^ 2 =
          ((A ^ 4 + 16 * k * A / lamAbs : ℝ) : ℂ) := by exact_mod_cast hsq2
      rw [div_pow, hsqC]; push_cast; ring
    have h6C : (A : ℂ) ^ 6 * (lamAbs : ℂ) ^ 2 - 32 * (ℓ : ℂ) ^ 2 * (lamAbs : ℂ) * (A : ℂ) ^ 2 =
        64 * (k : ℂ) ^ 2 := by
      exact_mod_cast (show A ^ 6 * lamAbs ^ 2 - 32 * ℓ ^ 2 * lamAbs * A ^ 2 = 64 * k ^ 2 by
        field_simp [hlam.ne'] at h6; linarith)
    rw [hb2, a_ads_apply]
    have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    have hlC : (lamAbs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    push_cast; field_simp [hAC, hlC]; linear_combination -64 * h6C
  rw [hfactorC, hquadC, mul_zero]

/-- Reality condition `(1020)` (repaired with `1 / r²`) and `0 < -V_eff ↔ r ∈ (r_A, r_B)`. -/
theorem neg_V_eff_ads_eq_factored {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) (hr : r ≠ 0) :
    -V_eff_ads ℓ k lamAbs r =
      lamAbs * (r - r_A_ads ℓ k lamAbs) * (r_B_ads ℓ k lamAbs - r) *
        ((r - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2) / r ^ 2 := by
  rw [V_eff_ads_eq_div ℓ k lamAbs hr, ads_turning_quartic_factor hℓ hk hlam hb1 r]
  field_simp [hr]; ring

theorem neg_V_eff_ads_pos_iff {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) (hr : 0 < r) :
    0 < -V_eff_ads ℓ k lamAbs r ↔ r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs) := by
  rw [neg_V_eff_ads_eq_factored hℓ hk hlam hb1 hr.ne', div_pos_iff_of_pos_right (by positivity)]
  have hA := A_turn_ads_pos hℓ hlam (k := k)
  have hb0 : 0 < b_ads ℓ k lamAbs := by rw [b_ads_apply]; positivity
  have hq : 0 < (r - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2 := by positivity
  constructor
  · intro hpos
    have hprod : 0 < (r - r_A_ads ℓ k lamAbs) * (r_B_ads ℓ k lamAbs - r) := by
      have h1 : 0 < lamAbs * ((r - r_A_ads ℓ k lamAbs) * (r_B_ads ℓ k lamAbs - r)) *
          ((r - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2) := by linarith
      nlinarith [mul_pos hlam hq]
    have hlt : r_A_ads ℓ k lamAbs < r_B_ads ℓ k lamAbs := by
      rw [r_A_ads_apply, r_B_ads_apply]
      have hD := Delta_turn_minus_pos hℓ hk hlam hb1
      have : 0 < √(-(A_turn_ads ℓ k lamAbs ^ 4) +
          16 * k * A_turn_ads ℓ k lamAbs / lamAbs) / (4 * A_turn_ads ℓ k lamAbs) := by positivity
      linarith
    rcases mul_pos_iff.mp hprod with ⟨_, _⟩ | ⟨_, _⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨_, _⟩; exact mul_pos (mul_pos (mul_pos hlam (by linarith)) (by linarith)) hq

/-- Erratum `(1020)`: printed `2 |λ| (r - r_A)(r_B - r)((r - a)² + b²)` equals `-2 r² V_eff(r)`,
not `-V_eff(r)`, disagreeing whenever `2 r² ≠ 1` on `(r_A, r_B)`. -/
theorem erratum_ads_1020_missing_div {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) (hr0 : 0 < r)
    (h2r2 : 2 * r ^ 2 ≠ 1) :
    -2 * r ^ 2 * V_eff_ads ℓ k lamAbs r =
        2 * lamAbs * (r - r_A_ads ℓ k lamAbs) * (r_B_ads ℓ k lamAbs - r) *
          ((r - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2) ∧
      -V_eff_ads ℓ k lamAbs r ≠
        2 * lamAbs * (r - r_A_ads ℓ k lamAbs) * (r_B_ads ℓ k lamAbs - r) *
          ((r - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2) := by
  have hrep := neg_V_eff_ads_eq_factored hℓ hk hlam hb1 hr0.ne'
  have h2 : -2 * r ^ 2 * V_eff_ads ℓ k lamAbs r =
      2 * lamAbs * (r - r_A_ads ℓ k lamAbs) * (r_B_ads ℓ k lamAbs - r) *
        ((r - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2) := by
    have := congrArg (fun x ↦ 2 * r ^ 2 * x) hrep; field_simp [hr0.ne'] at this; linarith
  refine ⟨h2, fun heq ↦ ?_⟩
  have hpos := (neg_V_eff_ads_pos_iff hℓ hk hlam hb1 hr0).mpr hr
  exact mul_ne_zero (sub_ne_zero.mpr h2r2) hpos.ne' (by linarith)

/-- Strict ordering `0 < r_A < r_min_ads < r_B` under `(bound1)`. -/
theorem r_A_pos_lt_r_min_lt_r_B {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    0 < r_A_ads ℓ k lamAbs ∧ r_A_ads ℓ k lamAbs < r_min_ads ℓ k lamAbs ∧
      r_min_ads ℓ k lamAbs < r_B_ads ℓ k lamAbs := by
  set A := A_turn_ads ℓ k lamAbs
  have hA : 0 < A := A_turn_ads_pos hℓ hlam
  obtain ⟨hlow, _⟩ := A_turn_ads_bounds hℓ hk hlam hb1
  have hD : 0 < -(A ^ 4) + 16 * k * A / lamAbs := Delta_turn_minus_pos hℓ hk hlam hb1
  have hrA : 0 < r_A_ads ℓ k lamAbs := by
    rw [r_A_ads_apply]
    have hlt : √(-(A ^ 4) + 16 * k * A / lamAbs) < A ^ 2 := by
      rw [← Real.sqrt_sq (sq_nonneg A)]; refine Real.sqrt_lt_sqrt hD.le ?_
      have h16 : 16 * k * A / lamAbs < 2 * A ^ 4 := by
        rw [div_lt_iff₀ hlam]
        nlinarith [show 2 * A ^ 4 * lamAbs = 2 * (lamAbs * A ^ 3) * A by ring]
      linarith
    have hdiv : √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A) < A / 4 := by
      rw [div_lt_iff₀ (by positivity)]; linarith [show A / 4 * (4 * A) = A ^ 2 by ring]
    linarith
  have hrAB : r_A_ads ℓ k lamAbs < r_B_ads ℓ k lamAbs := by
    rw [r_A_ads_apply, r_B_ads_apply]
    have : 0 < √(-(A ^ 4) + 16 * k * A / lamAbs) / (4 * A) := by positivity
    linarith
  have hmid_pos : 0 < (r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs) / 2 := by linarith
  have hVmid := (neg_V_eff_ads_pos_iff hℓ hk hlam hb1 hmid_pos).mpr ⟨by linarith, by linarith⟩
  have hVmin : 0 < -V_eff_ads ℓ k lamAbs (r_min_ads ℓ k lamAbs) := by
    linarith [V_eff_ads_min_le hℓ hk hlam hmid_pos]
  have hrmin_mem := (neg_V_eff_ads_pos_iff hℓ hk hlam hb1
    (r_min_neg_lt_zero_lt_r_min hℓ hk hlam).2).mp hVmin
  exact ⟨hrA, hrmin_mem.1, hrmin_mem.2⟩

/-- Non-vacuity witness (`k = 1, ℓ = 1, |λ| = 1/100`) satisfying `(bound1)` and all ordering,
factorization, and positivity conditions simultaneously. -/
theorem ads_roots_witness :
    let ℓ : ℝ := 1; let k : ℝ := 1; let lamAbs : ℝ := 1 / 100
    0 < ℓ ∧ 0 < k ∧ 0 < lamAbs ∧ lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6) ∧
      0 < r_A_ads ℓ k lamAbs ∧ r_A_ads ℓ k lamAbs < r_min_ads ℓ k lamAbs ∧
      r_min_ads ℓ k lamAbs < r_B_ads ℓ k lamAbs ∧
      V_eff_ads ℓ k lamAbs (r_min_ads ℓ k lamAbs) < 0 := by
  have hℓ : (0 : ℝ) < 1 := by norm_num
  have hk : (0 : ℝ) < 1 := by norm_num
  have hlam : (0 : ℝ) < 1 / 100 := by norm_num
  have hb1 : (1 : ℝ) / 100 < 27 * 1 ^ 4 / (32 * 1 ^ 6) := by norm_num
  obtain ⟨h1, h2, h3⟩ := r_A_pos_lt_r_min_lt_r_B hℓ hk hlam hb1
  have hneg := (neg_V_eff_ads_pos_iff hℓ hk hlam hb1 (h1.trans h2)).mpr ⟨h2, h3⟩
  exact ⟨hℓ, hk, hlam, hb1, h1, h2, h3, by linarith⟩

end Papers.arxiv_2305_04229
