module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Myeong-Su Lee, Seok-Bae
   Yun, "Relativistic BGK model for gas mixtures", arXiv:2306.05349,
   https://arxiv.org/abs/2306.05349. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2306_05349.Preliminaries

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Well-Definedness of the Multi-Species Relativistic Jüttner Attractor

This module formalizes the Jüttner moment integrals, modified Bessel representations, strict
monotonicity of the Jüttner moment ratio, and the existence and uniqueness of the equilibrium
parameters `(μ_i, U^μ, β)` determined by the conservation constraints of the multi-species
Marle-type relativistic BGK relaxation operator.

## Main declarations

* `juttnerM`, `juttnerMtilde`, `juttnerRatio`: rest-frame Jüttner moments `M_i(β)`, `M̃_i(β)`,
  and their ratio `M_i(β) / M̃_i(β)`, together with positivity, radial-coordinate formulas, exact
  Macdonald Bessel identities in `K_2` and `K_1`, derivatives with respect to `β`, strict
  antitonicity (via variance positivity), Bessel ratio monotonicity corollaries, lower bound
  `c * m < juttnerRatio c m β`, and limits as `β → 0⁺` and `β → ∞`.
* `juttnerAttractor`, `juttnerCanonical`, `marleRelaxationOp`, `ConservationConstraints`:
  multi-species Jüttner attractor, normalized canonical form, Marle-type relaxation operator, and
  particle-number / total energy-momentum conservation constraints, with integrability and
  equivalent macroscopic moment formulation.
* `prop_JF_head`, `prop_JF_beta_eq`, `prop_JF_U`: explicit expressions for the Jüttner head
  factor, the nonlinear scalar equation for `β`, and the normalized equilibrium four-velocity `U`.
* `equilibriumMomentumSum`, `equilibriumBetaLHS`, `equilibriumBetaRHS`,
  `existsUnique_equilibriumBeta`, `prop_JF2`, `equilibriumBeta`, `equilibriumU`, `equilibriumMu`,
  `equilibriumJuttner`: existence and uniqueness of the equilibrium inverse temperature `β` and
  derived equilibrium parameters.
* `conservationConstraints_equilibriumJuttner`, `juttnerAttractor_eq_equilibriumJuttner`,
  `existsUnique_juttner_equilibrium`, `singleSpeciesJuttner_eq_besselK`,
  `multiSpeciesJuttner_eq_quotient`: unique solvability of the conservation system, single-species
  `K_2` formula, and multi-species quotient formula.
* `gaussianMixture_witness`: concrete two-species Gaussian mixture witness verifying joint
  satisfiability of all standing hypotheses and conservation constraints.

## Source correspondence

Corresponds to Section 4 (Construction of a relaxation model for relativistic gas mixtures,
Propositions `\ref{JF}`, `\ref{JF2}`, Theorem `\ref{JF3}`, single-species formula
`\eqref{single J}`, and multi-species quotient expression) of Hwang, Lee, and Yun,
`arXiv:2306.05349`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2306_05349

/-! ### Jüttner Radial Moments and Bessel Representation -/

/-- Rest-frame zeroth Jüttner moment `M(β) = ∫ exp (-c * β * energy c m p) dp`. -/
def juttnerM (c m β : ℝ) : ℝ := ∫ p : Mom, Real.exp (-c * β * energy c m p)

/-- Unfolding identity for `juttnerM`. -/
theorem juttnerM_def (c m β : ℝ) :
    juttnerM c m β = ∫ p : Mom, Real.exp (-c * β * energy c m p) := rfl

/-- Rest-frame invariant Jüttner moment `M̃(β) = ∫ exp (-c * β * energy c m p) / p⁰ dp`. -/
def juttnerMtilde (c m β : ℝ) : ℝ :=
  ∫ p : Mom, Real.exp (-c * β * energy c m p) / energy c m p

/-- Unfolding identity for `juttnerMtilde`. -/
theorem juttnerMtilde_def (c m β : ℝ) :
    juttnerMtilde c m β = ∫ p : Mom, Real.exp (-c * β * energy c m p) / energy c m p := rfl

/-- Ratio `juttnerM c m β / juttnerMtilde c m β` appearing in the equilibrium equation for `β`. -/
def juttnerRatio (c m β : ℝ) : ℝ := juttnerM c m β / juttnerMtilde c m β

/-- Unfolding identity for `juttnerRatio`. -/
theorem juttnerRatio_def (c m β : ℝ) :
    juttnerRatio c m β = juttnerM c m β / juttnerMtilde c m β := rfl

/-- Integrability of the `juttnerM` integrand `p ↦ exp (-c * β * energy c m p)` for `0 < c` and
`0 < β`. -/
theorem integrable_juttnerM {c m β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Integrable (fun p : Mom ↦ Real.exp (-c * β * energy c m p)) := by
  simpa only [neg_mul] using integrable_exp_neg_mul_energy (mul_pos hc hβ) c m

/-- Integrability of the `juttnerMtilde` integrand `p ↦ exp (-c * β * energy c m p) / p⁰` for
`0 < c`, `0 < m`, and `0 < β`. -/
theorem integrable_juttnerMtilde {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun p : Mom ↦ Real.exp (-c * β * energy c m p) / energy c m p) := by
  simpa only [neg_mul] using integrable_exp_neg_mul_energy_div (mul_pos hc hβ) hc hm

/-- Strict positivity of `juttnerM c m β` for `0 < c` and `0 < β`. -/
theorem juttnerM_pos {c m β : ℝ} (hc : 0 < c) (hβ : 0 < β) : 0 < juttnerM c m β := by
  rw [juttnerM_def]
  refine integral_pos_of_nonneg_ae_ne_zero (integrable_juttnerM hc hβ)
    (Eventually.of_forall fun p ↦ (Real.exp_pos _).le) ?_
  intro hzero; rcases hzero.exists with ⟨p, hp⟩
  simp only [Pi.zero_apply] at hp
  linarith [Real.exp_pos (-c * β * energy c m p)]

/-- Strict positivity of `juttnerMtilde c m β` for `0 < c`, `0 < m`, and `0 < β`. -/
theorem juttnerMtilde_pos {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    0 < juttnerMtilde c m β :=
  integral_juttner_div_energy_pos hc hm hβ

/-- Strict positivity of `juttnerRatio c m β` for `0 < c`, `0 < m`, and `0 < β`. -/
theorem juttnerRatio_pos {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    0 < juttnerRatio c m β :=
  div_pos (juttnerM_pos hc hβ) (juttnerMtilde_pos hc hm hβ)

private lemma finrank_mom_smul_volumeReal_ball :
    Module.finrank ℝ Mom • (volume : Measure Mom).real (Metric.ball (0 : Mom) 1) = 4 * Real.pi := by
  have hdim : Module.finrank ℝ Mom = 3 := finrank_euclideanSpace_fin
  have hvol : (volume : Measure Mom).real (Metric.ball (0 : Mom) 1) = Real.pi * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hdim, hvol, nsmul_eq_mul]; norm_num; ring

private lemma integral_radial_eq_four_pi_mul (g : ℝ → ℝ) :
    ∫ p : Mom, g ‖p‖ = 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g r := by
  rw [integral_fun_norm_addHaar (μ := (volume : Measure Mom)) g, ← smul_assoc,
    finrank_mom_smul_volumeReal_ball, finrank_euclideanSpace_fin, show (3 - 1 : ℕ) = 2 by rfl]
  simp only [smul_eq_mul]

/-- Radial-coordinate identity for `juttnerM`. -/
theorem juttnerM_eq_radial (c m β : ℝ) :
    juttnerM c m β =
      4 * Real.pi *
        ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-c * β * Real.sqrt ((c * m) ^ 2 + r ^ 2)) := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-c * β * Real.sqrt ((c * m) ^ 2 + r ^ 2))
  have heq : (fun p : Mom ↦ Real.exp (-c * β * energy c m p)) = fun p : Mom ↦ g ‖p‖ :=
    funext fun p ↦ by simp [g, energy_def]
  rw [juttnerM_def, heq, integral_radial_eq_four_pi_mul g]

/-- Radial-coordinate identity for `juttnerMtilde`. -/
theorem juttnerMtilde_eq_radial (c m β : ℝ) :
    juttnerMtilde c m β =
      4 * Real.pi *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ 2 * Real.exp (-c * β * Real.sqrt ((c * m) ^ 2 + r ^ 2)) /
            Real.sqrt ((c * m) ^ 2 + r ^ 2) := by
  let g : ℝ → ℝ := fun r ↦
    Real.exp (-c * β * Real.sqrt ((c * m) ^ 2 + r ^ 2)) / Real.sqrt ((c * m) ^ 2 + r ^ 2)
  have heq : (fun p : Mom ↦ Real.exp (-c * β * energy c m p) / energy c m p) =
      fun p : Mom ↦ g ‖p‖ := funext fun p ↦ by simp [g, energy_def]
  rw [juttnerMtilde_def, heq, integral_radial_eq_four_pi_mul g]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by dsimp [g]; ring

private lemma mul_sinh_image_Ioi {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ a * Real.sinh t) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext r; simp only [Set.mem_image, Set.mem_Ioi]
  refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos ha (Real.sinh_pos_iff.mpr ht), fun hr ↦ ?_⟩
  set u : ℝ := r / a
  set s : ℝ := u + Real.sqrt (u ^ 2 + 1)
  have hs1 : 1 < s := by
    have hsq : 1 ≤ Real.sqrt (u ^ 2 + 1) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg u])
    dsimp [s]; linarith [div_pos hr ha]
  refine ⟨Real.log s, Real.log_pos hs1, ?_⟩
  have hinv : s⁻¹ = Real.sqrt (u ^ 2 + 1) - u := by
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [s]; linear_combination Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + 1)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (zero_lt_one.trans hs1), hinv]
  have hsub : (s - (Real.sqrt (u ^ 2 + 1) - u)) / 2 = u := by dsimp [s]; ring
  rw [hsub]
  exact mul_div_cancel₀ r ha.ne'

private lemma mul_sinh_injOn {a : ℝ} (ha : 0 < a) :
    Set.InjOn (fun t : ℝ ↦ a * Real.sinh t) (Set.Ioi 0) :=
  fun _ _ _ _ h ↦ Real.sinh_strictMono.injective (mul_left_cancel₀ ha.ne' h)

private lemma hasDerivWithinAt_mul_sinh (a t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ a * Real.sinh u) (a * Real.cosh t) (Set.Ioi 0) t :=
  ((Real.hasDerivAt_sinh t).const_mul a).hasDerivWithinAt

private lemma sqrt_sq_add_mul_sinh_sq {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Real.sqrt (a ^ 2 + (a * Real.sinh t) ^ 2) = a * Real.cosh t := by
  have hcosh : Real.cosh t ^ 2 = 1 + Real.sinh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  rw [show a ^ 2 + (a * Real.sinh t) ^ 2 = (a * Real.cosh t) ^ 2 by
    calc a ^ 2 + (a * Real.sinh t) ^ 2 = a ^ 2 * (1 + Real.sinh t ^ 2) := by ring
      _ = (a * Real.cosh t) ^ 2 := by rw [← hcosh]; ring,
    Real.sqrt_sq (mul_pos ha (Real.cosh_pos t)).le]

private lemma four_mul_sinh_sq_mul_cosh (t : ℝ) :
    4 * Real.sinh t ^ 2 * Real.cosh t = Real.cosh (3 * t) - Real.cosh (1 * t) := by
  rw [Real.sinh_eq, Real.cosh_eq, Real.cosh_eq, Real.cosh_eq, one_mul,
    show 3 * t = t + t + t by ring, Real.exp_neg, Real.exp_neg, Real.exp_add, Real.exp_add]
  field_simp [(Real.exp_pos t).ne']; ring

private lemma two_mul_sinh_sq (t : ℝ) :
    2 * Real.sinh t ^ 2 = Real.cosh (2 * t) - Real.cosh (0 * t) := by
  rw [Real.sinh_eq, Real.cosh_eq, Real.cosh_eq, zero_mul, neg_zero, Real.exp_zero,
    show -(2 * t) = -(t + t) by ring, show 2 * t = t + t by ring]
  simp only [Real.exp_neg, Real.exp_add]
  field_simp [(Real.exp_pos t).ne']; ring

/-- Exact modified Bessel representation of `juttnerM`:
`juttnerM c m β = (4 * π * c * m ^ 2 / β) * K_2(m * c ^ 2 * β)`. -/
theorem juttnerM_eq_besselK {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    juttnerM c m β = (4 * Real.pi * c * m ^ 2 / β) * Real.besselK 2 (m * c ^ 2 * β) := by
  let a : ℝ := c * m
  let x : ℝ := m * c ^ 2 * β
  have ha : 0 < a := mul_pos hc hm
  have hx : 0 < x := by positivity
  let g : ℝ → ℝ := fun r ↦ r ^ 2 * Real.exp (-c * β * Real.sqrt (a ^ 2 + r ^ 2))
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ hasDerivWithinAt_mul_sinh a t) (mul_sinh_injOn ha) g
  rw [mul_sinh_image_Ioi ha] at hsub
  have hint_t : ∫ t in Set.Ioi (0 : ℝ), |a * Real.cosh t| • g (a * Real.sinh t) =
      (a ^ 3 / 4) * ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-x * Real.cosh t) * Real.cosh (3 * t) -
          Real.exp (-x * Real.cosh t) * Real.cosh (1 * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [g]
    rw [smul_eq_mul, abs_of_pos (mul_pos ha (Real.cosh_pos t)), sqrt_sq_add_mul_sinh_sq ha t,
      show -c * β * (a * Real.cosh t) = -x * Real.cosh t by dsimp [a, x]; ring]
    calc a * Real.cosh t * ((a * Real.sinh t) ^ 2 * Real.exp (-x * Real.cosh t))
        = a ^ 3 / 4 * (Real.exp (-x * Real.cosh t) * (4 * Real.sinh t ^ 2 * Real.cosh t)) := by
          ring
      _ = _ := by rw [four_mul_sinh_sq_mul_cosh]; ring
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 2 hx
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at hrec
  rw [juttnerM_eq_radial, show ∫ r in Set.Ioi (0 : ℝ),
      r ^ 2 * Real.exp (-c * β * Real.sqrt ((c * m) ^ 2 + r ^ 2)) =
      ∫ r in Set.Ioi (0 : ℝ), g r from rfl, hsub, hint_t,
    integral_sub (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 3 hx)
      (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hx),
    ← Real.besselK_def, ← Real.besselK_def, hrec]
  dsimp [a, x]; field_simp [hc.ne', hm.ne', hβ.ne']; ring

/-- Exact modified Bessel representation of `juttnerMtilde`:
`juttnerMtilde c m β = (4 * π * m / β) * K_1(m * c ^ 2 * β)`. -/
theorem juttnerMtilde_eq_besselK {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    juttnerMtilde c m β = (4 * Real.pi * m / β) * Real.besselK 1 (m * c ^ 2 * β) := by
  let a : ℝ := c * m
  let x : ℝ := m * c ^ 2 * β
  have ha : 0 < a := mul_pos hc hm
  have hx : 0 < x := by positivity
  let g : ℝ → ℝ := fun r ↦
    r ^ 2 * Real.exp (-c * β * Real.sqrt (a ^ 2 + r ^ 2)) / Real.sqrt (a ^ 2 + r ^ 2)
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ hasDerivWithinAt_mul_sinh a t) (mul_sinh_injOn ha) g
  rw [mul_sinh_image_Ioi ha] at hsub
  have hint_t : ∫ t in Set.Ioi (0 : ℝ), |a * Real.cosh t| • g (a * Real.sinh t) =
      (a ^ 2 / 2) * ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-x * Real.cosh t) * Real.cosh (2 * t) -
          Real.exp (-x * Real.cosh t) * Real.cosh (0 * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [g]
    have hcosh_pos : a * Real.cosh t ≠ 0 := (mul_pos ha (Real.cosh_pos t)).ne'
    have htrig : Real.sinh t ^ 2 = (Real.cosh (2 * t) - Real.cosh (0 * t)) / 2 := by
      linarith [two_mul_sinh_sq t]
    rw [smul_eq_mul, abs_of_pos (mul_pos ha (Real.cosh_pos t)), sqrt_sq_add_mul_sinh_sq ha t,
      show -c * β * (a * Real.cosh t) = -x * Real.cosh t by dsimp [a, x]; ring,
      mul_pow, htrig]
    field_simp [hcosh_pos]
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hx
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num] at hrec
  rw [juttnerMtilde_eq_radial, show ∫ r in Set.Ioi (0 : ℝ),
      r ^ 2 * Real.exp (-c * β * Real.sqrt ((c * m) ^ 2 + r ^ 2)) /
        Real.sqrt ((c * m) ^ 2 + r ^ 2) =
      ∫ r in Set.Ioi (0 : ℝ), g r from rfl, hsub, hint_t,
    integral_sub (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 2 hx)
      (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx),
    ← Real.besselK_def, ← Real.besselK_def, hrec]
  dsimp [a, x]; field_simp [hc.ne', hm.ne', hβ.ne']

/-- Exact modified Bessel ratio identity:
`juttnerRatio c m β = c * m * (K_2(m * c ^ 2 * β) / K_1(m * c ^ 2 * β))`. -/
theorem juttnerRatio_eq_besselK {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    juttnerRatio c m β =
      c * m * (Real.besselK 2 (m * c ^ 2 * β) / Real.besselK 1 (m * c ^ 2 * β)) := by
  rw [juttnerRatio_def, juttnerM_eq_besselK hc hm hβ, juttnerMtilde_eq_besselK hc hm hβ]
  field_simp [hm.ne', hβ.ne', Real.pi_ne_zero, (Real.besselK_pos 1 (by positivity)).ne']

/-- Derivative of `juttnerM c m` with respect to `β > 0`. -/
theorem hasDerivAt_juttnerM {c m β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    HasDerivAt (juttnerM c m)
      (-c * ∫ p : Mom, energy c m p * Real.exp (-c * β * energy c m p)) β := by
  let F : ℝ → Mom → ℝ := fun y p ↦ Real.exp (-c * y * energy c m p)
  let F' : ℝ → Mom → ℝ := fun y p ↦ -(c * energy c m p * Real.exp (-c * y * energy c m p))
  let bound : Mom → ℝ := fun p ↦ c * (energy c m p ^ 1 * Real.exp (-(c * (β / 2)) * energy c m p))
  have hb_int : Integrable bound :=
    (integrable_energy_pow_mul_exp_neg (by positivity : 0 < c * (β / 2)) c m 1).const_mul c
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Mom)) (s := Set.Ioi (β / 2)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hβ))
    (Eventually.of_forall fun y ↦ (by fun_prop : Continuous (F y)).aestronglyMeasurable)
    (integrable_juttnerM hc hβ)
    (by fun_prop : Continuous (F' β)).aestronglyMeasurable
    (Eventually.of_forall fun p y (hy : β / 2 < y) ↦ ?_) hb_int
    (Eventually.of_forall fun p y _ ↦ ?_)).2
  · refine hd.congr_deriv ?_
    rw [show (fun p : Mom ↦ F' β p) =
      fun p : Mom ↦ (-c) * (energy c m p * Real.exp (-c * β * energy c m p)) from
        funext fun p ↦ by dsimp [F']; ring, integral_const_mul]
  · dsimp only [F', bound]
    rw [norm_eq_abs, abs_neg, abs_of_nonneg (by positivity [energy_nonneg c m p]), pow_one]
    have hle : -(c * y) ≤ -(c * (β / 2)) := by nlinarith
    have harg_le : -c * y * energy c m p ≤ -(c * (β / 2)) * energy c m p := by
      simpa only [neg_mul] using mul_le_mul_of_nonneg_right hle (energy_nonneg c m p)
    calc c * energy c m p * Real.exp (-c * y * energy c m p)
        ≤ c * energy c m p * Real.exp (-(c * (β / 2)) * energy c m p) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le)
            (mul_nonneg hc.le (energy_nonneg c m p))
      _ = c * (energy c m p * Real.exp (-(c * (β / 2)) * energy c m p)) := by ring
  · dsimp only [F, F']
    have harg : HasDerivAt (fun y : ℝ ↦ -c * y * energy c m p) (-c * energy c m p) y :=
      (((hasDerivAt_id' y).const_mul (-c)).mul_const (energy c m p)).congr_deriv (by ring)
    exact harg.exp.congr_deriv (by ring)

/-- Derivative of `juttnerMtilde c m` with respect to `β > 0`:
`HasDerivAt (juttnerMtilde c m) (-c * juttnerM c m β) β`. -/
theorem hasDerivAt_juttnerMtilde {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    HasDerivAt (juttnerMtilde c m) (-c * juttnerM c m β) β := by
  let F : ℝ → Mom → ℝ := fun y p ↦ Real.exp (-c * y * energy c m p) / energy c m p
  let F' : ℝ → Mom → ℝ := fun y p ↦ -(c * Real.exp (-c * y * energy c m p))
  let bound : Mom → ℝ := fun p ↦ c * Real.exp (-(c * (β / 2)) * energy c m p)
  have hb_int : Integrable bound :=
    (integrable_exp_neg_mul_energy (by positivity : 0 < c * (β / 2)) c m).const_mul c
  have hF_meas : ∀ᶠ y in 𝓝 β, AEStronglyMeasurable (F y) volume :=
    Eventually.of_forall fun y ↦
      ((by fun_prop : Continuous (fun p : Mom ↦ Real.exp (-c * y * energy c m p))).div
        (continuous_energy c m) fun p ↦ (energy_pos hc hm p).ne').aestronglyMeasurable
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Mom)) (s := Set.Ioi (β / 2)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hβ)) hF_meas (integrable_juttnerMtilde hc hm hβ)
    (by fun_prop : Continuous (F' β)).aestronglyMeasurable
    (Eventually.of_forall fun p y (hy : β / 2 < y) ↦ ?_) hb_int
    (Eventually.of_forall fun p y _ ↦ ?_)).2
  · refine hd.congr_deriv ?_
    rw [show (fun p : Mom ↦ F' β p) = fun p : Mom ↦ (-c) * Real.exp (-c * β * energy c m p) from
      funext fun p ↦ by dsimp [F']; ring, integral_const_mul, juttnerM_def]
  · dsimp only [F', bound]
    rw [norm_eq_abs, abs_neg, abs_of_pos (mul_pos hc (Real.exp_pos _))]
    have hle : -(c * y) ≤ -(c * (β / 2)) := by nlinarith
    have harg_le : -c * y * energy c m p ≤ -(c * (β / 2)) * energy c m p := by
      simpa only [neg_mul] using mul_le_mul_of_nonneg_right hle (energy_nonneg c m p)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le) hc.le
  · dsimp only [F, F']
    have harg : HasDerivAt (fun y : ℝ ↦ -c * y * energy c m p) (-c * energy c m p) y :=
      (((hasDerivAt_id' y).const_mul (-c)).mul_const (energy c m p)).congr_deriv (by ring)
    refine ((harg.exp).div_const (energy c m p)).congr_deriv ?_
    field_simp [(energy_pos hc hm p).ne']

private lemma integrable_energy_mul_exp_neg_juttner {c m β : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) :
    Integrable (fun p : Mom ↦
      energy c m p ^ 2 * (Real.exp (-c * β * energy c m p) / energy c m p)) := by
  refine (integrable_energy_pow_mul_exp_neg (mul_pos hc hβ) c m 1).congr
    (Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [pow_one, neg_mul]; field_simp [(energy_pos hc hm p).ne']

private lemma integrable_juttner_variance {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β)
    (R : ℝ) :
    Integrable (fun p : Mom ↦
      (energy c m p - R) ^ 2 * (Real.exp (-c * β * energy c m p) / energy c m p)) := by
  have h2 := integrable_energy_mul_exp_neg_juttner hc hm hβ
  have h1 : Integrable (fun p : Mom ↦
      (2 * R) * (energy c m p * (Real.exp (-c * β * energy c m p) / energy c m p))) := by
    refine ((integrable_juttnerM (m := m) hc hβ).congr
      (Eventually.of_forall fun p ↦ ?_)).const_mul _
    dsimp only; field_simp [(energy_pos hc hm p).ne']
  have h0 : Integrable (fun p : Mom ↦ R ^ 2 * (Real.exp (-c * β * energy c m p) / energy c m p)) :=
    (integrable_juttnerMtilde hc hm hβ).const_mul _
  refine ((h2.sub h1).add h0).congr (Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Variance-integral formula for the derivative of `juttnerRatio c m` at `β > 0`. -/
theorem hasDerivAt_juttnerRatio {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    HasDerivAt (juttnerRatio c m)
      (-c * (∫ p : Mom, (energy c m p - juttnerRatio c m β) ^ 2 *
          (Real.exp (-c * β * energy c m p) / energy c m p)) / juttnerMtilde c m β) β := by
  have hMt_pos := juttnerMtilde_pos hc hm hβ
  have hd_quot := (hasDerivAt_juttnerM (m := m) hc hβ).div
    (hasDerivAt_juttnerMtilde hc hm hβ) hMt_pos.ne'
  rw [show juttnerM c m / juttnerMtilde c m = juttnerRatio c m from
    funext fun y ↦ (juttnerRatio_def c m y).symm] at hd_quot
  refine hd_quot.congr_deriv ?_
  let R : ℝ := juttnerRatio c m β
  let w : Mom → ℝ := fun p ↦ Real.exp (-c * β * energy c m p) / energy c m p
  have hi2 : Integrable (fun p : Mom ↦ energy c m p ^ 2 * w p) :=
    integrable_energy_mul_exp_neg_juttner hc hm hβ
  have hi1 : Integrable (fun p : Mom ↦ (2 * R) * (energy c m p * w p)) := by
    refine ((integrable_juttnerM (m := m) hc hβ).congr
      (Eventually.of_forall fun p ↦ ?_)).const_mul _
    dsimp only [w]; field_simp [(energy_pos hc hm p).ne']
  have hi0 : Integrable (fun p : Mom ↦ R ^ 2 * w p) :=
    (integrable_juttnerMtilde hc hm hβ).const_mul (R ^ 2)
  have he2 : ∫ p : Mom, energy c m p ^ 2 * w p =
      ∫ p : Mom, energy c m p * Real.exp (-c * β * energy c m p) :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only [w]; field_simp [(energy_pos hc hm p).ne'])
  have he1 : ∫ p : Mom, (2 * R) * (energy c m p * w p) = 2 * R * juttnerM c m β := by
    rw [integral_const_mul, juttnerM_def]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only [w]; field_simp [(energy_pos hc hm p).ne'])
  have hvar :
      ∫ p : Mom, (energy c m p - R) ^ 2 * w p =
        (∫ p : Mom, energy c m p * Real.exp (-c * β * energy c m p)) -
          2 * R * juttnerM c m β + R ^ 2 * juttnerMtilde c m β := by
    calc ∫ p : Mom, (energy c m p - R) ^ 2 * w p
        = ∫ p : Mom, (energy c m p ^ 2 * w p - 2 * R * (energy c m p * w p)) + R ^ 2 * w p :=
          integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
      _ = (∫ p : Mom, energy c m p ^ 2 * w p - 2 * R * (energy c m p * w p)) +
            ∫ p : Mom, R ^ 2 * w p := integral_add (hi2.sub hi1) hi0
      _ = (∫ p : Mom, energy c m p ^ 2 * w p) - (∫ p : Mom, 2 * R * (energy c m p * w p)) +
            ∫ p : Mom, R ^ 2 * w p := by rw [integral_sub hi2 hi1]
      _ = _ := by rw [he2, he1, integral_const_mul, juttnerMtilde_def]
  change _ = (-c * ∫ p : Mom, (energy c m p - R) ^ 2 * w p) / juttnerMtilde c m β
  rw [hvar]; dsimp only [R]; rw [juttnerRatio_def]
  set M2 : ℝ := ∫ p : Mom, energy c m p * Real.exp (-c * β * energy c m p)
  field_simp [hMt_pos.ne']; ring

private lemma juttner_variance_pos {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    0 < ∫ p : Mom, (energy c m p - juttnerRatio c m β) ^ 2 *
      (Real.exp (-c * β * energy c m p) / energy c m p) := by
  let R : ℝ := juttnerRatio c m β
  let g : Mom → ℝ := fun p ↦
    (energy c m p - R) ^ 2 * (Real.exp (-c * β * energy c m p) / energy c m p)
  refine integral_pos_of_nonneg_ae_ne_zero (integrable_juttner_variance hc hm hβ R)
    (Eventually.of_forall fun p ↦ mul_nonneg (sq_nonneg _)
      (div_nonneg (Real.exp_pos _).le (energy_nonneg c m p))) ?_
  intro hzero
  let e₀ : Mom := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hne_energy : energy c m 0 ≠ energy c m e₀ := fun heq ↦ by
    have hsq := congrArg (· ^ 2) heq
    rw [energy_sq, energy_sq, norm_zero, he₀_norm] at hsq; linarith
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Mom, energy c m p₀ ≠ R :=
    if h0 : energy c m 0 = R then ⟨e₀, fun h1 ↦ hne_energy (h0.trans h1.symm)⟩ else ⟨0, h0⟩
  have hcont : Continuous g := ((continuous_energy c m).sub continuous_const).pow 2 |>.mul
    (((Real.continuous_exp.comp (by fun_prop)).div (continuous_energy c m))
      fun p ↦ (energy_pos hc hm p).ne')
  have hg_pos : 0 < g p₀ := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hp₀))
    (div_pos (Real.exp_pos _) (energy_pos hc hm p₀))
  have hU_pos : 0 < volume (g ⁻¹' Set.Ioi 0) :=
    (isOpen_Ioi.preimage hcont).measure_pos volume ⟨p₀, hg_pos⟩
  have hle : volume (g ⁻¹' Set.Ioi 0) ≤ volume {p : Mom | g p ≠ 0} :=
    measure_mono fun p (hp : 0 < g p) ↦ hp.ne'
  change volume {p : Mom | g p ≠ 0} = 0 at hzero
  rw [hzero] at hle
  exact (hU_pos.trans_le hle).false

/-- Strict negativity of the derivative `deriv (juttnerRatio c m) β` for `0 < β`. -/
theorem deriv_juttnerRatio_neg {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    deriv (juttnerRatio c m) β < 0 := by
  rw [(hasDerivAt_juttnerRatio hc hm hβ).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (juttner_variance_pos hc hm hβ))
    (juttnerMtilde_pos hc hm hβ)

/-- Continuity of `juttnerRatio c m` on `(0, ∞)`. -/
theorem continuousOn_juttnerRatio {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    ContinuousOn (juttnerRatio c m) (Set.Ioi 0) :=
  fun _ hβ ↦ (hasDerivAt_juttnerRatio hc hm hβ).continuousAt.continuousWithinAt

/-- Strict antitonicity of `juttnerRatio c m` on `(0, ∞)`. -/
theorem strictAntiOn_juttnerRatio {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    StrictAntiOn (juttnerRatio c m) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) (continuousOn_juttnerRatio hc hm)
    fun β hβ ↦ ?_
  rw [isOpen_Ioi.interior_eq] at hβ
  exact deriv_juttnerRatio_neg hc hm hβ

/-- Strict antitonicity of `x ↦ K_2(x) / K_1(x)` on `(0, ∞)`. -/
theorem strictAntiOn_besselK_two_div_one :
    StrictAntiOn (fun x : ℝ ↦ Real.besselK 2 x / Real.besselK 1 x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hlt := strictAntiOn_juttnerRatio zero_lt_one zero_lt_one hx hy hxy
  rw [juttnerRatio_eq_besselK zero_lt_one zero_lt_one hx,
    juttnerRatio_eq_besselK zero_lt_one zero_lt_one hy] at hlt
  simpa using hlt

/-- Strict monotonicity of `x ↦ K_1(x) / K_2(x)` on `(0, ∞)`. -/
theorem strictMonoOn_besselK_one_div_two :
    StrictMonoOn (fun x : ℝ ↦ Real.besselK 1 x / Real.besselK 2 x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hinv := inv_strictAntiOn
    (div_pos (Real.besselK_pos 2 hy) (Real.besselK_pos 1 hy))
    (div_pos (Real.besselK_pos 2 hx) (Real.besselK_pos 1 hx))
    (strictAntiOn_besselK_two_div_one hx hy hxy)
  simpa [inv_div] using hinv

/-- Strict lower bound `c * m < juttnerRatio c m β` for `0 < c`, `0 < m`, `0 < β`. -/
theorem mul_lt_juttnerRatio {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    c * m < juttnerRatio c m β := by
  rw [juttnerRatio_eq_besselK hc hm hβ]
  have hx : 0 < m * c ^ 2 * β := by positivity
  have hlt := Real.besselK_lt_besselK_left (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 2) hx
  have hratio : 1 < Real.besselK 2 (m * c ^ 2 * β) / Real.besselK 1 (m * c ^ 2 * β) :=
    (one_lt_div (Real.besselK_pos 1 hx)).mpr hlt
  nlinarith [mul_pos hc hm]

/-- Divergence `juttnerRatio c m β → +∞` as `β → 0⁺`. -/
theorem tendsto_juttnerRatio_nhdsGT_zero {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    Tendsto (juttnerRatio c m) (𝓝[>] 0) atTop := by
  have hbound : ∀ β ∈ Set.Ioi (0 : ℝ), 2 / (c * β) < juttnerRatio c m β := by
    intro β (hβ : 0 < β)
    have hx : 0 < m * c ^ 2 * β := by positivity
    have hlog := Real.abs_lt_besselKLogDeriv 1 hx
    rw [Real.besselKLogDeriv_eq_add_one 1 hx, abs_of_pos one_pos,
      show (1 : ℝ) + 1 = 2 by norm_num] at hlog
    have h2 : 2 < (m * c ^ 2 * β) * (Real.besselK 2 (m * c ^ 2 * β) /
        Real.besselK 1 (m * c ^ 2 * β)) := by rw [← mul_div_assoc]; linarith
    rw [juttnerRatio_eq_besselK hc hm hβ]
    calc 2 / (c * β) = (c * m) / (m * c ^ 2 * β) * 2 := by field_simp [hc.ne', hm.ne', hβ.ne']
      _ < (c * m) / (m * c ^ 2 * β) * ((m * c ^ 2 * β) *
            (Real.besselK 2 (m * c ^ 2 * β) / Real.besselK 1 (m * c ^ 2 * β))) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = _ := by field_simp [hc.ne', hm.ne', hβ.ne']
  have hlim_inv : Tendsto (fun β : ℝ ↦ (c * β)⁻¹) (𝓝[>] 0) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa only [mul_zero] using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ using mul_pos hc hβ
  have hlim : Tendsto (fun β : ℝ ↦ 2 / (c * β)) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using hlim_inv.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with β hβ using (hbound β hβ).le

/-- Asymptotic limit `juttnerRatio c m β → c * m` as `β → +∞`. -/
theorem tendsto_juttnerRatio_atTop {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    Tendsto (juttnerRatio c m) atTop (𝓝 (c * m)) := by
  have hdiv : Tendsto (fun x : ℝ ↦
      (Real.sqrt (2 * x / Real.pi) * Real.exp x * Real.besselK 2 x) /
        (Real.sqrt (2 * x / Real.pi) * Real.exp x * Real.besselK 1 x)) atTop (𝓝 1) := by
    simpa [Pi.div_def] using
      (Real.tendsto_sqrt_mul_exp_mul_besselK 2).div
        (Real.tendsto_sqrt_mul_exp_mul_besselK 1) one_ne_zero
  have hratio_x : Tendsto (fun x : ℝ ↦ Real.besselK 2 x / Real.besselK 1 x) atTop (𝓝 1) := by
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [mul_div_mul_left _ _ (by positivity : Real.sqrt (2 * x / Real.pi) * Real.exp x ≠ 0)]
  have hcomp :=
    (hratio_x.comp (tendsto_id.const_mul_atTop (by positivity : 0 < m * c ^ 2))).const_mul (c * m)
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (juttnerRatio_eq_besselK hc hm hβ).symm

/-! ### Relaxation Operator, Jüttner Attractor, and Conservation Constraints -/

/-- Jüttner distribution attractor
`J_i(p) = (g_s / h³) * exp (β * μ_tilde) * exp (-β * minkowskiInner U (fourMomentum c m p))`. -/
def juttnerAttractor (g_s h μ_tilde β : ℝ) (U : Vec4) (c m : ℝ) (p : Mom) : ℝ :=
  (g_s / h ^ 3) * Real.exp (β * μ_tilde) *
    Real.exp (-β * minkowskiInner U (fourMomentum c m p))

/-- Unfolding identity for `juttnerAttractor`. -/
theorem juttnerAttractor_def (g_s h μ_tilde β : ℝ) (U : Vec4) (c m : ℝ) (p : Mom) :
    juttnerAttractor g_s h μ_tilde β U c m p =
      (g_s / h ^ 3) * Real.exp (β * μ_tilde) *
        Real.exp (-β * minkowskiInner U (fourMomentum c m p)) := rfl

/-- Canonical normalized form of the Jüttner attractor with chemical potential eliminated. -/
def juttnerCanonical (c m β : ℝ) (U : Vec4) (f : Mom → ℝ) (p : Mom) : ℝ :=
  (∫ q : Mom, f q / energy c m q) / juttnerMtilde c m β *
    Real.exp (-β * minkowskiInner U (fourMomentum c m p))

/-- Unfolding identity for `juttnerCanonical`. -/
theorem juttnerCanonical_def (c m β : ℝ) (U : Vec4) (f : Mom → ℝ) (p : Mom) :
    juttnerCanonical c m β U f p =
      (∫ q : Mom, f q / energy c m q) / juttnerMtilde c m β *
        Real.exp (-β * minkowskiInner U (fourMomentum c m p)) := rfl

/-- Marle-type relativistic BGK relaxation operator `(c * m / (τ * p⁰)) * (J p - f p)`. -/
def marleRelaxationOp (c m τ : ℝ) (J f : Mom → ℝ) (p : Mom) : ℝ :=
  (c * m / (τ * energy c m p)) * (J p - f p)

/-- Unfolding identity for `marleRelaxationOp`. -/
theorem marleRelaxationOp_def (c m τ : ℝ) (J f : Mom → ℝ) (p : Mom) :
    marleRelaxationOp c m τ J f p = (c * m / (τ * energy c m p)) * (J p - f p) := rfl

/-- Conservation constraints on the relaxation operator enforcing species-wise particle
conservation and total four-momentum / energy conservation. -/
def ConservationConstraints {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ)
    (J f : Fin N → Mom → ℝ) : Prop :=
  (∀ i : Fin N, ∫ p : Mom, marleRelaxationOp c (m i) (τ i) (J i) (f i) p = 0) ∧
    (∀ μ : Fin 4, ∑ i : Fin N,
      ∫ p : Mom, vec4Coord (fourMomentum c (m i) p) μ *
        marleRelaxationOp c (m i) (τ i) (J i) (f i) p = 0)

/-- Unfolding identity for `ConservationConstraints`. -/
theorem conservationConstraints_def {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ)
    (J f : Fin N → Mom → ℝ) :
    ConservationConstraints c m τ J f ↔
      (∀ i : Fin N, ∫ p : Mom, marleRelaxationOp c (m i) (τ i) (J i) (f i) p = 0) ∧
        (∀ μ : Fin 4, ∑ i : Fin N,
          ∫ p : Mom, vec4Coord (fourMomentum c (m i) p) μ *
            marleRelaxationOp c (m i) (τ i) (J i) (f i) p = 0) := Iff.rfl

/-- Integrability of `juttnerAttractor ... p / energy c m p`. -/
theorem integrable_juttnerAttractor_div_energy {g_s h μ_tilde β c m : ℝ} {U : Vec4}
    (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUU : minkowskiInner U U = c ^ 2) :
    Integrable (fun p : Mom ↦ juttnerAttractor g_s h μ_tilde β U c m p / energy c m p) := by
  rw [show (fun p : Mom ↦ juttnerAttractor g_s h μ_tilde β U c m p / energy c m p) =
      fun p : Mom ↦ ((g_s / h ^ 3) * Real.exp (β * μ_tilde)) *
        (Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p) from
      funext fun p ↦ by rw [juttnerAttractor_def]; ring]
  exact (integrable_juttner_div_energy hc hm hβ hU0 hUU).const_mul _

/-- Integrability of `(juttnerAttractor ... p / energy c m p) • fourMomentum c m p`. -/
theorem integrable_juttnerAttractor_smul_fourMomentum_div_energy {g_s h μ_tilde β c m : ℝ}
    {U : Vec4} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUU : minkowskiInner U U = c ^ 2) :
    Integrable (fun p : Mom ↦
      (juttnerAttractor g_s h μ_tilde β U c m p / energy c m p) • fourMomentum c m p) := by
  rw [show (fun p : Mom ↦
      (juttnerAttractor g_s h μ_tilde β U c m p / energy c m p) • fourMomentum c m p) =
      fun p : Mom ↦ ((g_s / h ^ 3) * Real.exp (β * μ_tilde)) •
        ((Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p) •
          fourMomentum c m p) from
      funext fun p ↦ by rw [juttnerAttractor_def, smul_smul]; congr 1; ring]
  exact Integrable.smul ((g_s / h ^ 3) * Real.exp (β * μ_tilde))
    (integrable_juttner_smul_fourMomentum_div_energy hc hm hβ hU0 hUU)

/-- Integrability of `marleRelaxationOp` for a Jüttner attractor and an integrable distribution. -/
theorem integrable_marleRelaxationOp_juttnerAttractor {g_s h μ_tilde β c m τ : ℝ} {U : Vec4}
    {f : Mom → ℝ} (hc : 0 < c) (hm : 0 < m) (hf : Integrable f) (hβ : 0 < β)
    (hU0 : 0 < U.1) (hUU : minkowskiInner U U = c ^ 2) :
    Integrable (marleRelaxationOp c m τ (juttnerAttractor g_s h μ_tilde β U c m) f) := by
  rw [show marleRelaxationOp c m τ (juttnerAttractor g_s h μ_tilde β U c m) f =
      fun p : Mom ↦ (c * m / τ) *
        (juttnerAttractor g_s h μ_tilde β U c m p / energy c m p - f p / energy c m p) from
      funext fun p ↦ by rw [marleRelaxationOp_def]; ring]
  exact ((integrable_juttnerAttractor_div_energy hc hm hβ hU0 hUU).sub
    (integrable_div_energy hc hm hf)).const_mul _

/-- Integrability of `p^μ * marleRelaxationOp` for a Jüttner attractor and an integrable
distribution. -/
theorem integrable_vec4Coord_mul_marleRelaxationOp_juttnerAttractor
    {g_s h μ_tilde β c m τ : ℝ} {U : Vec4} {f : Mom → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf : Integrable f) (hβ : 0 < β) (hU0 : 0 < U.1) (hUU : minkowskiInner U U = c ^ 2)
    (μ : Fin 4) :
    Integrable (fun p : Mom ↦ vec4Coord (fourMomentum c m p) μ *
      marleRelaxationOp c m τ (juttnerAttractor g_s h μ_tilde β U c m) f p) := by
  let J := juttnerAttractor g_s h μ_tilde β U c m
  have hJ := (vec4CoordCLM μ).integrable_comp
    (integrable_juttnerAttractor_smul_fourMomentum_div_energy
      (g_s := g_s) (h := h) (μ_tilde := μ_tilde) hc hm hβ hU0 hUU)
  have hf4 := (vec4CoordCLM μ).integrable_comp ((integrable_fourMomentum_smul_iff hc hm).mpr hf)
  rw [show (fun p : Mom ↦ vec4Coord (fourMomentum c m p) μ * marleRelaxationOp c m τ J f p) =
      fun p : Mom ↦ (c * m / τ) *
        (vec4CoordCLM μ ((J p / energy c m p) • fourMomentum c m p) -
          vec4CoordCLM μ ((f p / energy c m p) • fourMomentum c m p)) from funext fun p ↦ by
      rw [marleRelaxationOp_def, vec4CoordCLM_apply, vec4CoordCLM_apply, vec4Coord_smul,
        vec4Coord_smul]; ring]
  exact (hJ.sub hf4).const_mul _

/-- Equivalence between `ConservationConstraints` for Jüttner attractors and the invariant
number/four-momentum moment balance equations. -/
theorem conservationConstraints_juttnerAttractor_iff {N : ℕ} {c h : ℝ}
    {g_s m τ μ_tilde : Fin N → ℝ} {f : Fin N → Mom → ℝ} {β : ℝ} {U : Vec4}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i))
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUU : minkowskiInner U U = c ^ 2) :
    ConservationConstraints c m τ
        (fun i ↦ juttnerAttractor (g_s i) h (μ_tilde i) β U c (m i)) f ↔
      (∀ i : Fin N,
        ∫ p : Mom, juttnerAttractor (g_s i) h (μ_tilde i) β U c (m i) p / energy c (m i) p =
          ∫ p : Mom, f i p / energy c (m i) p) ∧
      ((∑ i : Fin N, (m i / τ i) •
          ∫ p : Mom, (juttnerAttractor (g_s i) h (μ_tilde i) β U c (m i) p / energy c (m i) p) •
            fourMomentum c (m i) p) =
        ∑ i : Fin N, (m i / τ i) •
          ∫ p : Mom, (f i p / energy c (m i) p) • fourMomentum c (m i) p) := by
  let J : Fin N → Mom → ℝ := fun i ↦ juttnerAttractor (g_s i) h (μ_tilde i) β U c (m i)
  rw [conservationConstraints_def]
  refine and_congr (forall_congr' fun i ↦ ?_) ?_
  · have hJ_int := integrable_juttnerAttractor_div_energy
      (g_s := g_s i) (h := h) (μ_tilde := μ_tilde i) hc (hm i) hβ hU0 hUU
    have hf_div := integrable_div_energy hc (hm i) (hf_int i)
    rw [show (fun p : Mom ↦ marleRelaxationOp c (m i) (τ i) (J i) (f i) p) =
        fun p : Mom ↦ (c * m i / τ i) * (J i p / energy c (m i) p - f i p / energy c (m i) p) from
        funext fun p ↦ by rw [marleRelaxationOp_def]; ring,
      integral_const_mul, integral_sub hJ_int hf_div]
    simp [(div_pos (mul_pos hc (hm i)) (hτ i)).ne', sub_eq_zero]
  · have hcoord_eq : ∀ μ : Fin 4,
        (∑ i : Fin N, ∫ p : Mom, vec4Coord (fourMomentum c (m i) p) μ *
            marleRelaxationOp c (m i) (τ i) (J i) (f i) p) =
          c * vec4Coord
            ((∑ i : Fin N, (m i / τ i) •
                ∫ p : Mom, (J i p / energy c (m i) p) • fourMomentum c (m i) p) -
              ∑ i : Fin N, (m i / τ i) •
                ∫ p : Mom, (f i p / energy c (m i) p) • fourMomentum c (m i) p) μ := by
      intro μ
      rw [vec4Coord_sub, vec4Coord_sum, vec4Coord_sum, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hJ4 := integrable_juttnerAttractor_smul_fourMomentum_div_energy
        (g_s := g_s i) (h := h) (μ_tilde := μ_tilde i) hc (hm i) hβ hU0 hUU
      have hf4 := (integrable_fourMomentum_smul_iff hc (hm i)).mpr (hf_int i)
      rw [show (fun p : Mom ↦ vec4Coord (fourMomentum c (m i) p) μ *
          marleRelaxationOp c (m i) (τ i) (J i) (f i) p) =
          fun p : Mom ↦ (c * (m i / τ i)) *
            (vec4CoordCLM μ ((J i p / energy c (m i) p) • fourMomentum c (m i) p) -
              vec4CoordCLM μ ((f i p / energy c (m i) p) • fourMomentum c (m i) p)) from
          funext fun p ↦ by
            rw [marleRelaxationOp_def, vec4CoordCLM_apply, vec4CoordCLM_apply, vec4Coord_smul,
              vec4Coord_smul]; ring,
        integral_const_mul,
        integral_sub ((vec4CoordCLM μ).integrable_comp hJ4) ((vec4CoordCLM μ).integrable_comp hf4),
        show (∫ p : Mom, vec4CoordCLM μ ((J i p / energy c (m i) p) • fourMomentum c (m i) p)) =
          vec4Coord (∫ p : Mom, (J i p / energy c (m i) p) • fourMomentum c (m i) p) μ by
            simp only [vec4CoordCLM_apply]; rw [vec4Coord_integral hJ4 μ],
        show (∫ p : Mom, vec4CoordCLM μ ((f i p / energy c (m i) p) • fourMomentum c (m i) p)) =
          vec4Coord (∫ p : Mom, (f i p / energy c (m i) p) • fourMomentum c (m i) p) μ by
            simp only [vec4CoordCLM_apply]; rw [vec4Coord_integral hf4 μ],
        vec4Coord_smul, vec4Coord_smul]
      ring
    refine ⟨fun hμ ↦ sub_eq_zero.mp (vec4Coord_ext fun μ ↦ ?_), fun hsum μ ↦ ?_⟩
    · have h0 := hμ μ
      rw [hcoord_eq μ, mul_eq_zero] at h0
      rw [vec4Coord_zero_vec]; exact h0.resolve_left hc.ne'
    · rw [hcoord_eq μ, show (∑ i : Fin N, (m i / τ i) • ∫ p : Mom,
        (J i p / energy c (m i) p) • fourMomentum c (m i) p) = _ from hsum,
        sub_self, vec4Coord_zero_vec, mul_zero]

/-! ### Explicit Relations for Equilibrium Coefficients -/

private lemma prop_JF_head_aux {g_s h μ_tilde β c m : ℝ} {U : Vec4} {f : Mom → ℝ}
    (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUU : minkowskiInner U U = c ^ 2)
    (hpart : ∫ p : Mom, juttnerAttractor g_s h μ_tilde β U c m p / energy c m p =
      ∫ p : Mom, f p / energy c m p) :
    (g_s / h ^ 3) * Real.exp (β * μ_tilde) =
        (∫ p : Mom, f p / energy c m p) /
          ∫ p : Mom, Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p ∧
      (g_s / h ^ 3) * Real.exp (β * μ_tilde) =
        (∫ p : Mom, f p / energy c m p) / juttnerMtilde c m β := by
  have heq_int : (∫ p : Mom, juttnerAttractor g_s h μ_tilde β U c m p / energy c m p) =
      ((g_s / h ^ 3) * Real.exp (β * μ_tilde)) *
        ∫ p : Mom, Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only; rw [juttnerAttractor_def]; ring)
  have hL : ∫ p : Mom, Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p =
      juttnerMtilde c m β := by
    rw [integral_juttner_div_energy hc hm hU0 hUU β, juttnerMtilde_def]
  have hpos' : 0 < ∫ p : Mom, Real.exp (-β * minkowskiInner U (fourMomentum c m p)) /
      energy c m p := hL ▸ juttnerMtilde_pos hc hm hβ
  rw [heq_int] at hpart
  have h1 : (g_s / h ^ 3) * Real.exp (β * μ_tilde) =
      (∫ p : Mom, f p / energy c m p) /
        ∫ p : Mom, Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p :=
    (eq_div_iff hpos'.ne').mpr hpart
  exact ⟨h1, by rwa [hL] at h1⟩

/-- Presentation of the Jüttner attractor prefactor `(g_s / h³) * exp (β * μ_i)` in terms of the
invariant momentum moment of `f_i` and `juttnerMtilde`. -/
theorem prop_JF_head {N : ℕ} {c h : ℝ} {g_s m τ μ : Fin N → ℝ} {f : Fin N → Mom → ℝ}
    {β : ℝ} {U : Vec4} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUU : minkowskiInner U U = c ^ 2)
    (hcons : ConservationConstraints c m τ
      (fun i ↦ juttnerAttractor (g_s i) h (μ i) β U c (m i)) f) (i : Fin N) :
    (g_s i / h ^ 3) * Real.exp (β * μ i) =
        (∫ p : Mom, f i p / energy c (m i) p) /
          ∫ p : Mom, Real.exp (-β * minkowskiInner U (fourMomentum c (m i) p)) /
            energy c (m i) p ∧
      (g_s i / h ^ 3) * Real.exp (β * μ i) =
        (∫ p : Mom, f i p / energy c (m i) p) / juttnerMtilde c (m i) β :=
  prop_JF_head_aux hc (hm i) hβ hU0 hUU
    (((conservationConstraints_juttnerAttractor_iff hc hm hτ hf_int hβ hU0 hUU).mp hcons).1 i)

private lemma prop_JF_smul_eq {N : ℕ} {c h : ℝ} {g_s m τ μ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} {β : ℝ} {U : Vec4} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUU : minkowskiInner U U = c ^ 2)
    (hcons : ConservationConstraints c m τ
      (fun i ↦ juttnerAttractor (g_s i) h (μ i) β U c (m i)) f) :
    (∑ i : Fin N, (m i / τ i) * juttnerRatio c (m i) β *
        ∫ p : Mom, f i p / energy c (m i) p) • U =
      ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) •
        eckartFourVelocity c (m i) (f i) := by
  have hiff := (conservationConstraints_juttnerAttractor_iff hc hm hτ hf_int hβ hU0 hUU).mp hcons
  have hLHS : ∑ i : Fin N, (m i / τ i) •
      ∫ p : Mom, (juttnerAttractor (g_s i) h (μ i) β U c (m i) p / energy c (m i) p) •
        fourMomentum c (m i) p =
      c⁻¹ • (∑ i : Fin N, (m i / τ i) * juttnerRatio c (m i) β *
        ∫ p : Mom, f i p / energy c (m i) p) • U := by
    rw [Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hhead := (prop_JF_head_aux hc (hm i) hβ hU0 hUU (hiff.1 i)).2
    rw [show (fun p : Mom ↦ (juttnerAttractor (g_s i) h (μ i) β U c (m i) p /
        energy c (m i) p) • fourMomentum c (m i) p) =
        fun p : Mom ↦ ((g_s i / h ^ 3) * Real.exp (β * μ i)) •
          ((Real.exp (-β * minkowskiInner U (fourMomentum c (m i) p)) / energy c (m i) p) •
            fourMomentum c (m i) p) from
        funext fun p ↦ by rw [juttnerAttractor_def, smul_smul]; congr 1; ring,
      integral_smul, hhead, integral_juttner_smul_fourMomentum hc (hm i) hβ hU0 hUU,
      ← juttnerM_def, smul_smul, smul_smul, smul_smul, smul_smul, juttnerRatio_def]
    congr 1; ring
  have hRHS : ∑ i : Fin N, (m i / τ i) •
      ∫ p : Mom, (f i p / energy c (m i) p) • fourMomentum c (m i) p =
      c⁻¹ • ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) •
        eckartFourVelocity c (m i) (f i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint : ∫ p : Mom, (f i p / energy c (m i) p) • fourMomentum c (m i) p =
        c⁻¹ • (eckartDensity c (m i) (f i) • eckartFourVelocity c (m i) (f i)) := by
      rw [eckartDensity_smul_eckartFourVelocity hc (hm i) (hf_int i) (hf_nn i) (hf_ne i),
        particleFourFlow_eq_integral hc (hm i) (hf_int i), smul_smul, inv_mul_cancel₀ hc.ne',
        one_smul]
    rw [hint, smul_smul, smul_smul, smul_smul]; congr 1; ring
  have hvec := hiff.2
  rw [hLHS, hRHS] at hvec
  exact smul_right_injective Vec4 (inv_ne_zero hc.ne') hvec

/-- Nonlinear scalar equation satisfied by the equilibrium inverse temperature `β`. -/
theorem prop_JF_beta_eq {N : ℕ} {c h : ℝ} {g_s m τ μ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} {β : ℝ} {U : Vec4} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUU : minkowskiInner U U = c ^ 2)
    (hcons : ConservationConstraints c m τ
      (fun i ↦ juttnerAttractor (g_s i) h (μ i) β U c (m i)) f) :
    ∑ i : Fin N, (m i / τ i) * juttnerRatio c (m i) β *
        ∫ p : Mom, f i p / energy c (m i) p =
      c⁻¹ * Real.sqrt (minkowskiInner
        (∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) •
          eckartFourVelocity c (m i) (f i))
        (∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) •
          eckartFourVelocity c (m i) (f i))) := by
  let A : ℝ := ∑ i : Fin N, (m i / τ i) * juttnerRatio c (m i) β *
    ∫ p : Mom, f i p / energy c (m i) p
  let S : Vec4 := ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) •
    eckartFourVelocity c (m i) (f i)
  have hsmul : A • U = S := prop_JF_smul_eq hc hm hτ hf_int hf_nn hf_ne hβ hU0 hUU hcons
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (div_pos (hm i) (hτ i)).le (juttnerRatio_pos hc (hm i) hβ).le)
      (integral_nonneg_of_ae (by
        filter_upwards [hf_nn i] with p hp; exact div_nonneg hp (energy_nonneg c (m i) p)))
  have hinner : minkowskiInner S S = (A * c) ^ 2 := by
    rw [← hsmul, minkowskiInner_smul_left, minkowskiInner_smul_right, hUU]; ring
  have hgoal : c⁻¹ * Real.sqrt (minkowskiInner S S) = A := by
    rw [hinner, Real.sqrt_sq (mul_nonneg hA_nn hc.le)]; field_simp [hc.ne']
  exact hgoal.symm

/-- Explicit formula for the equilibrium four-velocity `U` in terms of species Eckart densities
and four-velocities. -/
theorem prop_JF_U {N : ℕ} [NeZero N] {c h : ℝ} {g_s m τ μ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} {β : ℝ} {U : Vec4} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUU : minkowskiInner U U = c ^ 2)
    (hcons : ConservationConstraints c m τ
      (fun i ↦ juttnerAttractor (g_s i) h (μ i) β U c (m i)) f) :
    let S : Vec4 := ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) •
      eckartFourVelocity c (m i) (f i)
    U = (c / Real.sqrt (minkowskiInner S S)) • S := by
  intro S
  let A : ℝ := ∑ i : Fin N, (m i / τ i) * juttnerRatio c (m i) β *
    ∫ p : Mom, f i p / energy c (m i) p
  have hA_pos : 0 < A := Finset.sum_pos (fun i _ ↦
    mul_pos (mul_pos (div_pos (hm i) (hτ i)) (juttnerRatio_pos hc (hm i) hβ))
      (integral_div_energy_pos hc (hm i) (hf_int i) (hf_nn i) (hf_ne i))) Finset.univ_nonempty
  have hsmul : A • U = S := prop_JF_smul_eq hc hm hτ hf_int hf_nn hf_ne hβ hU0 hUU hcons
  have hbeta := prop_JF_beta_eq hc hm hτ hf_int hf_nn hf_ne hβ hU0 hUU hcons
  change A = c⁻¹ * Real.sqrt (minkowskiInner S S) at hbeta
  have hsqrt : Real.sqrt (minkowskiInner S S) = c * A := by
    have h := congrArg (c * ·) hbeta; rw [mul_inv_cancel_left₀ hc.ne'] at h; exact h.symm
  rw [hsqrt, show c / (c * A) = A⁻¹ by field_simp [hc.ne', hA_pos.ne'], ← hsmul, smul_smul,
    inv_mul_cancel₀ hA_pos.ne', one_smul]

/-! ### Existence and Uniqueness of Equilibrium Parameters -/

/-- Relaxation-weighted Eckart momentum sum `S = ∑ i, (m_i / τ_i * n_i) • U_i`. -/
def equilibriumMomentumSum {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ) : Vec4 :=
  ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) • eckartFourVelocity c (m i) (f i)

/-- Unfolding identity for `equilibriumMomentumSum`. -/
theorem equilibriumMomentumSum_def {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ) :
    equilibriumMomentumSum c m τ f =
      ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) • eckartFourVelocity c (m i) (f i) :=
  rfl

/-- Representation of `equilibriumMomentumSum` via `particleFourFlow`. -/
theorem equilibriumMomentumSum_eq_sum_particleFourFlow {N : ℕ} {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hf_int : ∀ i, Integrable (f i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    equilibriumMomentumSum c m τ f = ∑ i : Fin N, (m i / τ i) • particleFourFlow c (m i) (f i) := by
  rw [equilibriumMomentumSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul, eckartDensity_smul_eckartFourVelocity hc (hm i) (hf_int i) (hf_nn i) (hf_ne i)]

/-- Positivity of the time component and Minkowski square of `equilibriumMomentumSum`. -/
theorem equilibriumMomentumSum_fst_pos_and_minkowskiInner_pos {N : ℕ} [NeZero N] {c : ℝ}
    {m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    0 < (equilibriumMomentumSum c m τ f).1 ∧
      0 < minkowskiInner (equilibriumMomentumSum c m τ f) (equilibriumMomentumSum c m τ f) := by
  rw [equilibriumMomentumSum_eq_sum_particleFourFlow hc hm hf_int hf_nn hf_ne]
  exact minkowskiInner_sum_pos Finset.univ_nonempty fun i _ ↦
    norm_smul_snd_lt_smul_fst (div_pos (hm i) (hτ i))
      (norm_particleFourFlow_snd_lt_fst hc (hm i) (hf_int i) (hf_nn i) (hf_ne i))

/-- Left-hand side of the nonlinear equilibrium equation for `β`. -/
def equilibriumBetaLHS {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ) (β : ℝ) : ℝ :=
  ∑ i : Fin N, (m i / τ i) * juttnerRatio c (m i) β * ∫ p : Mom, f i p / energy c (m i) p

/-- Unfolding identity for `equilibriumBetaLHS`. -/
theorem equilibriumBetaLHS_def {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ)
    (β : ℝ) :
    equilibriumBetaLHS c m τ f β =
      ∑ i : Fin N, (m i / τ i) * juttnerRatio c (m i) β *
        ∫ p : Mom, f i p / energy c (m i) p := rfl

/-- Right-hand side `c⁻¹ √(S^μ S_μ)` of the nonlinear equilibrium equation for `β`. -/
def equilibriumBetaRHS {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ) : ℝ :=
  c⁻¹ * Real.sqrt (minkowskiInner (equilibriumMomentumSum c m τ f) (equilibriumMomentumSum c m τ f))

/-- Unfolding identity for `equilibriumBetaRHS`. -/
theorem equilibriumBetaRHS_def {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ) :
    equilibriumBetaRHS c m τ f =
      c⁻¹ * Real.sqrt (minkowskiInner (equilibriumMomentumSum c m τ f)
        (equilibriumMomentumSum c m τ f)) := rfl

/-- Strict antitonicity of `equilibriumBetaLHS c m τ f` on `(0, ∞)`. -/
theorem strictAntiOn_equilibriumBetaLHS {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    StrictAntiOn (equilibriumBetaLHS c m τ f) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ h₁₂
  simp only [equilibriumBetaLHS_def]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have hw : 0 < (m i / τ i) * ∫ p : Mom, f i p / energy c (m i) p :=
    mul_pos (div_pos (hm i) (hτ i))
      (integral_div_energy_pos hc (hm i) (hf_int i) (hf_nn i) (hf_ne i))
  have hlt := mul_lt_mul_of_pos_left (strictAntiOn_juttnerRatio hc (hm i) hβ₁ hβ₂ h₁₂) hw
  linarith

/-- Continuity of `equilibriumBetaLHS c m τ f` on `(0, ∞)`. -/
theorem continuousOn_equilibriumBetaLHS {N : ℕ} {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) :
    ContinuousOn (equilibriumBetaLHS c m τ f) (Set.Ioi 0) :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuousOn_const.mul (continuousOn_juttnerRatio hc (hm i))).mul continuousOn_const

/-- Divergence `equilibriumBetaLHS c m τ f β → +∞` as `β → 0⁺`. -/
theorem tendsto_equilibriumBetaLHS_nhdsGT_zero {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    Tendsto (equilibriumBetaLHS c m τ f) (𝓝[>] 0) atTop := by
  let w0 : ℝ := (m 0 / τ 0) * ∫ p : Mom, f 0 p / energy c (m 0) p
  have hw0 : 0 < w0 := mul_pos (div_pos (hm 0) (hτ 0))
    (integral_div_energy_pos hc (hm 0) (hf_int 0) (hf_nn 0) (hf_ne 0))
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    ((tendsto_juttnerRatio_nhdsGT_zero hc (hm 0)).const_mul_atTop hw0)
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  have hle : (m 0 / τ 0) * juttnerRatio c (m 0) β * ∫ p : Mom, f 0 p / energy c (m 0) p ≤
      equilibriumBetaLHS c m τ f β := by
    rw [equilibriumBetaLHS_def]
    refine Finset.single_le_sum (f := fun i : Fin N ↦
        (m i / τ i) * juttnerRatio c (m i) β * ∫ p : Mom, f i p / energy c (m i) p)
      (fun i _ ↦ mul_nonneg (mul_nonneg (div_pos (hm i) (hτ i)).le
        (juttnerRatio_pos hc (hm i) hβ).le)
        (integral_nonneg_of_ae (by
          filter_upwards [hf_nn i] with p hp; exact div_nonneg hp (energy_nonneg c (m i) p))))
      (Finset.mem_univ (0 : Fin N))
  linarith [show w0 * juttnerRatio c (m 0) β =
    (m 0 / τ 0) * juttnerRatio c (m 0) β * ∫ p : Mom, f 0 p / energy c (m 0) p by dsimp [w0]; ring]

/-- Asymptotic limit `equilibriumBetaLHS c m τ f β → ∑ i, (c * m_i² / τ_i) * ∫ f_i / p_i⁰`
as `β → +∞`. -/
theorem tendsto_equilibriumBetaLHS_atTop {N : ℕ} {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) :
    Tendsto (equilibriumBetaLHS c m τ f) atTop
      (𝓝 (∑ i : Fin N, (c * m i ^ 2 / τ i) * ∫ p : Mom, f i p / energy c (m i) p)) := by
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have hterm := ((tendsto_juttnerRatio_atTop hc (hm i)).const_mul (m i / τ i)).mul_const
    (∫ p : Mom, f i p / energy c (m i) p)
  rw [show (m i / τ i) * (c * m i) * ∫ p : Mom, f i p / energy c (m i) p =
    (c * m i ^ 2 / τ i) * ∫ p : Mom, f i p / energy c (m i) p by ring] at hterm
  exact hterm

/-- Strict lower bound `∑ i, (c * m_i² / τ_i) * ∫ f_i / p_i⁰ < equilibriumBetaRHS c m τ f`. -/
theorem equilibriumBetaRHS_gt_limit {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    ∑ i : Fin N, (c * m i ^ 2 / τ i) * ∫ p : Mom, f i p / energy c (m i) p <
      equilibriumBetaRHS c m τ f := by
  have htri : c * ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) ≤
      Real.sqrt
        (minkowskiInner (equilibriumMomentumSum c m τ f) (equilibriumMomentumSum c m τ f)) :=
    c_mul_sum_le_sqrt_minkowskiInner_sum hc
      (fun i _ ↦ mul_nonneg (div_pos (hm i) (hτ i)).le (eckartDensity_nonneg c (m i) (f i)))
      (fun i _ ↦ ⟨eckartFourVelocity_fst_pos hc (hm i) (hf_int i) (hf_nn i) (hf_ne i),
        minkowskiInner_eckartFourVelocity_self hc (hm i) (hf_int i) (hf_nn i) (hf_ne i)⟩)
  have hsum_le : ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) ≤
      equilibriumBetaRHS c m τ f := by
    rw [equilibriumBetaRHS_def]
    calc ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i))
        = c⁻¹ * (c * ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i))) := by
          rw [inv_mul_cancel_left₀ hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hc.le)
  have hlt : ∑ i : Fin N, (c * m i ^ 2 / τ i) * ∫ p : Mom, f i p / energy c (m i) p <
      ∑ i : Fin N, (m i / τ i * eckartDensity c (m i) (f i)) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have hmul := mul_integral_div_energy_lt_eckartDensity hc (hm i) (hf_int i) (hf_nn i) (hf_ne i)
    calc (c * m i ^ 2 / τ i) * ∫ p : Mom, f i p / energy c (m i) p
        = (m i / τ i) * (c * m i * ∫ p : Mom, f i p / energy c (m i) p) := by ring
      _ < (m i / τ i) * eckartDensity c (m i) (f i) :=
          mul_lt_mul_of_pos_left hmul (div_pos (hm i) (hτ i))
  exact hlt.trans_le hsum_le

/-- Existence and uniqueness of a positive inverse temperature `β` solving
`equilibriumBetaLHS c m τ f β = equilibriumBetaRHS c m τ f`. -/
theorem existsUnique_equilibriumBeta {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    ∃! β : ℝ, 0 < β ∧ equilibriumBetaLHS c m τ f β = equilibriumBetaRHS c m τ f := by
  let R : ℝ := equilibriumBetaRHS c m τ f
  have hLR : ∑ i : Fin N, (c * m i ^ 2 / τ i) * ∫ p : Mom, f i p / energy c (m i) p < R :=
    equilibriumBetaRHS_gt_limit hc hm hτ hf_int hf_nn hf_ne
  obtain ⟨β₁, hβ₁_gt, hβ₁_mem⟩ :=
    ((tendsto_equilibriumBetaLHS_nhdsGT_zero hc hm hτ hf_int hf_nn hf_ne).eventually
      (eventually_gt_atTop R)).and self_mem_nhdsWithin |>.exists
  have hβ₁_pos : 0 < β₁ := hβ₁_mem
  obtain ⟨β₂, hβ₂_ge, hβ₂_lt⟩ :=
    (eventually_ge_atTop (max β₁ 1)).and
      ((tendsto_equilibriumBetaLHS_atTop hc hm).eventually (Iio_mem_nhds hLR)) |>.exists
  have hcont : ContinuousOn (equilibriumBetaLHS c m τ f) (Set.Icc β₁ β₂) :=
    (continuousOn_equilibriumBetaLHS hc hm).mono fun _ hx ↦ hβ₁_pos.trans_le hx.1
  obtain ⟨β, hβ_icc, hβ_eq⟩ := intermediate_value_Icc' ((le_max_left β₁ 1).trans hβ₂_ge) hcont
    ⟨hβ₂_lt.le, hβ₁_gt.le⟩
  refine ⟨β, ⟨hβ₁_pos.trans_le hβ_icc.1, hβ_eq⟩, fun β' ⟨hβ'_pos, hβ'_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_equilibriumBetaLHS hc hm hτ hf_int hf_nn hf_ne).injOn hβ'_pos
    (hβ₁_pos.trans_le hβ_icc.1) (hβ'_eq.trans hβ_eq.symm)

/-- The unique positive equilibrium inverse temperature `β` determined by the conservation
constraints. -/
def equilibriumBeta {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ) : ℝ :=
  Classical.epsilon (fun β : ℝ ↦ 0 < β ∧ equilibriumBetaLHS c m τ f β = equilibriumBetaRHS c m τ f)

/-- Unfolding identity for `equilibriumBeta`. -/
theorem equilibriumBeta_def {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ) :
    equilibriumBeta c m τ f =
      Classical.epsilon
        (fun β : ℝ ↦ 0 < β ∧ equilibriumBetaLHS c m τ f β = equilibriumBetaRHS c m τ f) := rfl

/-- Strict positivity of `equilibriumBeta c m τ f`. -/
theorem equilibriumBeta_pos {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    0 < equilibriumBeta c m τ f :=
  (Classical.epsilon_spec (existsUnique_equilibriumBeta hc hm hτ hf_int hf_nn hf_ne).exists).1

/-- Defining nonlinear equation satisfied by `equilibriumBeta c m τ f`. -/
theorem equilibriumBeta_spec {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    equilibriumBetaLHS c m τ f (equilibriumBeta c m τ f) = equilibriumBetaRHS c m τ f :=
  (Classical.epsilon_spec (existsUnique_equilibriumBeta hc hm hτ hf_int hf_nn hf_ne).exists).2

/-- Any positive solution of `equilibriumBetaLHS c m τ f β = equilibriumBetaRHS c m τ f` equals
`equilibriumBeta c m τ f`. -/
theorem equilibriumBeta_eq {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) {β : ℝ} (hβ : 0 < β)
    (heq : equilibriumBetaLHS c m τ f β = equilibriumBetaRHS c m τ f) :
    β = equilibriumBeta c m τ f := by
  obtain ⟨_, _, huniq⟩ := existsUnique_equilibriumBeta hc hm hτ hf_int hf_nn hf_ne
  exact (huniq β ⟨hβ, heq⟩).trans (huniq (equilibriumBeta c m τ f)
    ⟨equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne,
      equilibriumBeta_spec hc hm hτ hf_int hf_nn hf_ne⟩).symm

/-- Existence, positivity, defining equation, and uniqueness for `equilibriumBeta`. -/
theorem prop_JF2 {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    0 < equilibriumBeta c m τ f ∧
      equilibriumBetaLHS c m τ f (equilibriumBeta c m τ f) = equilibriumBetaRHS c m τ f ∧
      ∀ β : ℝ, 0 < β → equilibriumBetaLHS c m τ f β = equilibriumBetaRHS c m τ f →
        β = equilibriumBeta c m τ f :=
  ⟨equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne,
    equilibriumBeta_spec hc hm hτ hf_int hf_nn hf_ne,
    fun _ hβ heq ↦ equilibriumBeta_eq hc hm hτ hf_int hf_nn hf_ne hβ heq⟩

/-- Normalized common equilibrium four-velocity `Ũ = (c / √(S^μ S_μ)) • S`. -/
def equilibriumU {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ) : Vec4 :=
  (c / Real.sqrt
      (minkowskiInner (equilibriumMomentumSum c m τ f) (equilibriumMomentumSum c m τ f))) •
    equilibriumMomentumSum c m τ f

/-- Unfolding identity for `equilibriumU`. -/
theorem equilibriumU_def {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ) :
    equilibriumU c m τ f =
      (c / Real.sqrt
          (minkowskiInner (equilibriumMomentumSum c m τ f) (equilibriumMomentumSum c m τ f))) •
        equilibriumMomentumSum c m τ f := rfl

/-- Strict positivity of the time component `(equilibriumU c m τ f).1`. -/
theorem equilibriumU_fst_pos {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    0 < (equilibriumU c m τ f).1 := by
  obtain ⟨hS0, hSS⟩ :=
    equilibriumMomentumSum_fst_pos_and_minkowskiInner_pos hc hm hτ hf_int hf_nn hf_ne
  exact normalizeTimelike_fst_pos hc hS0 hSS

/-- Normalization `minkowskiInner (equilibriumU c m τ f) (equilibriumU c m τ f) = c ^ 2`. -/
theorem minkowskiInner_equilibriumU_self {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    minkowskiInner (equilibriumU c m τ f) (equilibriumU c m τ f) = c ^ 2 := by
  obtain ⟨_, hSS⟩ :=
    equilibriumMomentumSum_fst_pos_and_minkowskiInner_pos hc hm hτ hf_int hf_nn hf_ne
  exact minkowskiInner_normalizeTimelike c hSS

/-- Equilibrium chemical potential `μ̃_i` solved from the particle conservation relation. -/
def equilibriumMu {N : ℕ} (c h : ℝ) (g_s m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ)
    (i : Fin N) : ℝ :=
  (equilibriumBeta c m τ f)⁻¹ *
    Real.log ((h ^ 3 / g_s i) *
      ((∫ q : Mom, f i q / energy c (m i) q) /
        juttnerMtilde c (m i) (equilibriumBeta c m τ f)))

/-- Unfolding identity for `equilibriumMu`. -/
theorem equilibriumMu_def {N : ℕ} (c h : ℝ) (g_s m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ)
    (i : Fin N) :
    equilibriumMu c h g_s m τ f i =
      (equilibriumBeta c m τ f)⁻¹ *
        Real.log ((h ^ 3 / g_s i) *
          ((∫ q : Mom, f i q / energy c (m i) q) /
            juttnerMtilde c (m i) (equilibriumBeta c m τ f))) := rfl

/-- Canonical equilibrium Jüttner distribution `J_i` uniquely determined by the moments of
`f`. -/
def equilibriumJuttner {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ)
    (i : Fin N) (p : Mom) : ℝ :=
  juttnerCanonical c (m i) (equilibriumBeta c m τ f) (equilibriumU c m τ f) (f i) p

/-- Unfolding identity for `equilibriumJuttner`. -/
theorem equilibriumJuttner_def {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ) (f : Fin N → Mom → ℝ)
    (i : Fin N) (p : Mom) :
    equilibriumJuttner c m τ f i p =
      juttnerCanonical c (m i) (equilibriumBeta c m τ f) (equilibriumU c m τ f) (f i) p := rfl

/-! ### Unique Determination of the Jüttner Attractor and Bessel Representations -/

/-- Agreement between `juttnerAttractor` at `(equilibriumMu, equilibriumU, equilibriumBeta)` and
`equilibriumJuttner`. -/
theorem juttnerAttractor_equilibrium_eq {N : ℕ} [NeZero N] {c h : ℝ} {g_s m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hh : 0 < h) (hg : ∀ i, 0 < g_s i) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (i : Fin N) :
    juttnerAttractor (g_s i) h (equilibriumMu c h g_s m τ f i)
      (equilibriumBeta c m τ f) (equilibriumU c m τ f) c (m i) = equilibriumJuttner c m τ f i := by
  ext p
  rw [juttnerAttractor_def, equilibriumMu_def, equilibriumJuttner_def, juttnerCanonical_def]
  set β := equilibriumBeta c m τ f
  have hβ : 0 < β := equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne
  have hint_pos := integral_div_energy_pos hc (hm i) (hf_int i) (hf_nn i) (hf_ne i)
  have hMt_pos := juttnerMtilde_pos hc (hm i) hβ
  have harg_pos : 0 < (h ^ 3 / g_s i) * ((∫ q : Mom, f i q / energy c (m i) q) /
      juttnerMtilde c (m i) β) :=
    mul_pos (div_pos (pow_pos hh 3) (hg i)) (div_pos hint_pos hMt_pos)
  change (g_s i / h ^ 3) * Real.exp (β * (β⁻¹ * Real.log _)) * _ = _
  rw [mul_inv_cancel_left₀ hβ.ne', Real.exp_log harg_pos]
  field_simp [hh.ne', (hg i).ne', hMt_pos.ne']

/-- The canonical equilibrium Jüttner distribution satisfies `ConservationConstraints`. -/
theorem conservationConstraints_equilibriumJuttner {N : ℕ} [NeZero N] {c : ℝ}
    {m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    ConservationConstraints c m τ (equilibriumJuttner c m τ f) f := by
  set β := equilibriumBeta c m τ f
  set U := equilibriumU c m τ f
  have hβ : 0 < β := equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne
  have hU0 : 0 < U.1 := equilibriumU_fst_pos hc hm hτ hf_int hf_nn hf_ne
  have hUU : minkowskiInner U U = c ^ 2 :=
    minkowskiInner_equilibriumU_self hc hm hτ hf_int hf_nn hf_ne
  let g_s : Fin N → ℝ := fun _ ↦ 1
  have h_eq : ∀ i, juttnerAttractor (g_s i) 1 (equilibriumMu c 1 g_s m τ f i) β U c (m i) =
      equilibriumJuttner c m τ f i := fun i ↦
    juttnerAttractor_equilibrium_eq hc one_pos (fun _ ↦ one_pos) hm hτ hf_int hf_nn hf_ne i
  rw [← show (fun i ↦ juttnerAttractor (g_s i) 1 (equilibriumMu c 1 g_s m τ f i) β U c (m i)) =
      equilibriumJuttner c m τ f from funext h_eq,
    conservationConstraints_juttnerAttractor_iff hc hm hτ hf_int hβ hU0 hUU]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [h_eq i, show (fun p : Mom ↦ equilibriumJuttner c m τ f i p / energy c (m i) p) =
        fun p : Mom ↦ ((∫ q : Mom, f i q / energy c (m i) q) / juttnerMtilde c (m i) β) *
          (Real.exp (-β * minkowskiInner U (fourMomentum c (m i) p)) / energy c (m i) p) from
        funext fun p ↦ by rw [equilibriumJuttner_def, juttnerCanonical_def]; ring,
      integral_const_mul, integral_juttner_div_energy hc (hm i) hU0 hUU β, ← juttnerMtilde_def,
      div_mul_cancel₀ _ (juttnerMtilde_pos hc (hm i) hβ).ne']
  · have hL : ∑ i : Fin N, (m i / τ i) •
        ∫ p : Mom, (juttnerAttractor (g_s i) 1 (equilibriumMu c 1 g_s m τ f i) β U c (m i) p /
          energy c (m i) p) • fourMomentum c (m i) p =
        (c⁻¹ * equilibriumBetaLHS c m τ f β) • U := by
      rw [equilibriumBetaLHS_def, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h_eq i, show (fun p : Mom ↦ (equilibriumJuttner c m τ f i p / energy c (m i) p) •
          fourMomentum c (m i) p) =
          fun p : Mom ↦ ((∫ q : Mom, f i q / energy c (m i) q) / juttnerMtilde c (m i) β) •
            ((Real.exp (-β * minkowskiInner U (fourMomentum c (m i) p)) / energy c (m i) p) •
              fourMomentum c (m i) p) from funext fun p ↦ by
            rw [equilibriumJuttner_def, juttnerCanonical_def, smul_smul]; congr 1; ring,
        integral_smul, integral_juttner_smul_fourMomentum hc (hm i) hβ hU0 hUU, ← juttnerM_def,
        smul_smul, smul_smul, smul_smul, juttnerRatio_def]
      congr 1; ring
    have hR : ∑ i : Fin N, (m i / τ i) •
        ∫ p : Mom, (f i p / energy c (m i) p) • fourMomentum c (m i) p =
        c⁻¹ • equilibriumMomentumSum c m τ f := by
      rw [equilibriumMomentumSum_eq_sum_particleFourFlow hc hm hf_int hf_nn hf_ne, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [particleFourFlow_eq_integral hc (hm i) (hf_int i), smul_smul, smul_smul]
      congr 1; field_simp [hc.ne']
    rw [hL, hR, equilibriumBeta_spec hc hm hτ hf_int hf_nn hf_ne, equilibriumBetaRHS_def,
      show U = equilibriumU c m τ f from rfl, equilibriumU_def, smul_smul]
    obtain ⟨_, hSS⟩ :=
      equilibriumMomentumSum_fst_pos_and_minkowskiInner_pos hc hm hτ hf_int hf_nn hf_ne
    congr 1; field_simp [hc.ne', (Real.sqrt_pos.mpr hSS).ne']

/-- Any solution `(μ, U, β)` of the conservation constraints coincides with
`(equilibriumMu, equilibriumU, equilibriumBeta)`, and its attractor equals `equilibriumJuttner`. -/
theorem juttnerAttractor_eq_equilibriumJuttner {N : ℕ} [NeZero N] {c h : ℝ}
    {g_s m τ μ : Fin N → ℝ} {f : Fin N → Mom → ℝ} {β : ℝ} {U : Vec4}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (hβ : 0 < β)
    (hU0 : 0 < U.1) (hUU : minkowskiInner U U = c ^ 2)
    (hcons : ConservationConstraints c m τ
      (fun i ↦ juttnerAttractor (g_s i) h (μ i) β U c (m i)) f) :
    U = equilibriumU c m τ f ∧ β = equilibriumBeta c m τ f ∧
      ∀ i : Fin N, juttnerAttractor (g_s i) h (μ i) β U c (m i) = equilibriumJuttner c m τ f i := by
  have hU : U = equilibriumU c m τ f :=
    (prop_JF_U hc hm hτ hf_int hf_nn hf_ne hβ hU0 hUU hcons).trans
      (by rw [equilibriumU_def, equilibriumMomentumSum_def])
  have hβ_eq : β = equilibriumBeta c m τ f := equilibriumBeta_eq hc hm hτ hf_int hf_nn hf_ne hβ (by
    rw [equilibriumBetaLHS_def, equilibriumBetaRHS_def, equilibriumMomentumSum_def]
    exact prop_JF_beta_eq hc hm hτ hf_int hf_nn hf_ne hβ hU0 hUU hcons)
  refine ⟨hU, hβ_eq, fun i ↦ funext fun p ↦ ?_⟩
  have hhead := (prop_JF_head hc hm hτ hf_int hβ hU0 hUU hcons i).2
  rw [juttnerAttractor_def, hhead, equilibriumJuttner_def, juttnerCanonical_def, hU, hβ_eq]

/-- Unique existence of the equilibrium parameters `(μ, U, β)` satisfying `0 < β`, `0 < U⁰`,
`U^μ U_μ = c²`, and the conservation constraints. -/
theorem existsUnique_juttner_equilibrium {N : ℕ} [NeZero N] {c h : ℝ} {g_s m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hh : 0 < h) (hg : ∀ i, 0 < g_s i) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    ∃! p : (Fin N → ℝ) × Vec4 × ℝ,
      (0 < p.2.2 ∧ 0 < p.2.1.1 ∧ minkowskiInner p.2.1 p.2.1 = c ^ 2) ∧
        ConservationConstraints c m τ
          (fun i ↦ juttnerAttractor (g_s i) h (p.1 i) p.2.2 p.2.1 c (m i)) f := by
  let μ₀ := equilibriumMu c h g_s m τ f
  let U₀ := equilibriumU c m τ f
  let β₀ := equilibriumBeta c m τ f
  have hβ₀ := equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne
  have hU₀0 := equilibriumU_fst_pos hc hm hτ hf_int hf_nn hf_ne
  have hU₀U₀ := minkowskiInner_equilibriumU_self hc hm hτ hf_int hf_nn hf_ne
  have hcons₀ : ConservationConstraints c m τ
      (fun i ↦ juttnerAttractor (g_s i) h (μ₀ i) β₀ U₀ c (m i)) f := by
    rw [show (fun i ↦ juttnerAttractor (g_s i) h (μ₀ i) β₀ U₀ c (m i)) =
        equilibriumJuttner c m τ f from funext fun i ↦
        juttnerAttractor_equilibrium_eq hc hh hg hm hτ hf_int hf_nn hf_ne i]
    exact conservationConstraints_equilibriumJuttner hc hm hτ hf_int hf_nn hf_ne
  refine ⟨(μ₀, U₀, β₀), ⟨⟨hβ₀, hU₀0, hU₀U₀⟩, hcons₀⟩, ?_⟩
  rintro ⟨μ, U, β⟩ ⟨⟨hβ, hU0, hUU⟩, hcons⟩
  obtain ⟨rfl, rfl, _⟩ :=
    juttnerAttractor_eq_equilibriumJuttner hc hm hτ hf_int hf_nn hf_ne hβ hU0 hUU hcons
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext rfl rfl)
  have hhead := (prop_JF_head hc hm hτ hf_int hβ₀ hU₀0 hU₀U₀ hcons i).2
  have hexp : Real.exp (β₀ * μ i) =
      (h ^ 3 / g_s i) * ((∫ q : Mom, f i q / energy c (m i) q) / juttnerMtilde c (m i) β₀) := by
    calc Real.exp (β₀ * μ i) = (h ^ 3 / g_s i) * ((g_s i / h ^ 3) * Real.exp (β₀ * μ i)) := by
          field_simp [hh.ne', (hg i).ne']
      _ = _ := by rw [hhead]
  calc μ i = β₀⁻¹ * (β₀ * μ i) := (inv_mul_cancel_left₀ hβ₀.ne' (μ i)).symm
    _ = β₀⁻¹ * Real.log ((h ^ 3 / g_s i) *
          ((∫ q : Mom, f i q / energy c (m i) q) / juttnerMtilde c (m i) β₀)) := by
        rw [← hexp, Real.log_exp]

/-- Single-species (`N = 1`) modified Bessel representation of the equilibrium Jüttner
distribution. -/
theorem singleSpeciesJuttner_eq_besselK {c k : ℝ} {m τ : Fin 1 → ℝ} {f : Fin 1 → Mom → ℝ}
    {T β : ℝ} (hc : 0 < c) (hk : 0 < k) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0))
    (hT : T = (k * equilibriumBeta c m τ f)⁻¹) (hβ : β = m 0 * c ^ 2 / (k * T)) (p : Mom) :
    equilibriumJuttner c m τ f 0 p =
      eckartDensity c (m 0) (f 0) /
          (4 * Real.pi * m 0 ^ 2 * c * k * T * Real.besselK 2 β) *
        Real.exp (-(β / (m 0 * c ^ 2)) *
          minkowskiInner (eckartFourVelocity c (m 0) (f 0)) (fourMomentum c (m 0) p)) := by
  set βtilde : ℝ := equilibriumBeta c m τ f
  have hβtilde : 0 < βtilde := equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne
  have hkT : k * T = βtilde⁻¹ := by rw [hT]; field_simp [hk.ne', hβtilde.ne']
  have hβ_eq : β = m 0 * c ^ 2 * βtilde := by rw [hβ, hkT, div_inv_eq_mul]
  have hβ_div : β / (m 0 * c ^ 2) = βtilde := by
    rw [hβ_eq]; field_simp [hc.ne', (hm 0).ne']
  have hS : equilibriumMomentumSum c m τ f =
      (m 0 / τ 0 * eckartDensity c (m 0) (f 0)) • eckartFourVelocity c (m 0) (f 0) := by
    simp [equilibriumMomentumSum_def]
  have hn0 := eckartDensity_pos hc (hm 0) (hf_int 0) (hf_nn 0) (hf_ne 0)
  have hw_pos : 0 < m 0 / τ 0 * eckartDensity c (m 0) (f 0) :=
    mul_pos (div_pos (hm 0) (hτ 0)) hn0
  have hSS : Real.sqrt (minkowskiInner (equilibriumMomentumSum c m τ f)
      (equilibriumMomentumSum c m τ f)) =
      (m 0 / τ 0 * eckartDensity c (m 0) (f 0)) * c := by
    rw [hS, minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_eckartFourVelocity_self hc (hm 0) (hf_int 0) (hf_nn 0) (hf_ne 0),
      show (m 0 / τ 0 * eckartDensity c (m 0) (f 0)) *
          ((m 0 / τ 0 * eckartDensity c (m 0) (f 0)) * c ^ 2) =
        ((m 0 / τ 0 * eckartDensity c (m 0) (f 0)) * c) ^ 2 by ring,
      Real.sqrt_sq (mul_pos hw_pos hc).le]
  have hU : equilibriumU c m τ f = eckartFourVelocity c (m 0) (f 0) := by
    rw [equilibriumU_def, hSS, hS, smul_smul,
      show c / (m 0 / τ 0 * eckartDensity c (m 0) (f 0) * c) *
          (m 0 / τ 0 * eckartDensity c (m 0) (f 0)) = 1 by
        field_simp [hc.ne', hw_pos.ne', (hm 0).ne', (hτ 0).ne', hn0.ne'], one_smul]
  have hspec := equilibriumBeta_spec hc hm hτ hf_int hf_nn hf_ne
  rw [equilibriumBetaLHS_def, equilibriumBetaRHS_def, hSS, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at hspec
  have hM_eq : (∫ q : Mom, f 0 q / energy c (m 0) q) / juttnerMtilde c (m 0) βtilde =
      eckartDensity c (m 0) (f 0) / juttnerM c (m 0) βtilde := by
    have hmul : (m 0 / τ 0) * juttnerRatio c (m 0) βtilde *
        ∫ q : Mom, f 0 q / energy c (m 0) q = (m 0 / τ 0) * eckartDensity c (m 0) (f 0) := by
      calc (m 0 / τ 0) * juttnerRatio c (m 0) βtilde * ∫ q : Mom, f 0 q / energy c (m 0) q
          = c⁻¹ * (m 0 / τ 0 * eckartDensity c (m 0) (f 0) * c) := hspec
        _ = (m 0 / τ 0) * eckartDensity c (m 0) (f 0) := by field_simp [hc.ne']
    have hrat_n : juttnerRatio c (m 0) βtilde * ∫ q : Mom, f 0 q / energy c (m 0) q =
        eckartDensity c (m 0) (f 0) :=
      mul_left_cancel₀ (div_pos (hm 0) (hτ 0)).ne' (by linarith [hmul])
    rw [juttnerRatio_def] at hrat_n
    have hM_pos := juttnerM_pos (m := m 0) hc hβtilde
    have hMt_pos := juttnerMtilde_pos hc (hm 0) hβtilde
    field_simp [hM_pos.ne', hMt_pos.ne'] at hrat_n
    field_simp [hM_pos.ne', hMt_pos.ne']
    linarith [hrat_n]
  have hM_bessel : juttnerM c (m 0) βtilde =
      4 * Real.pi * m 0 ^ 2 * c * k * T * Real.besselK 2 β := by
    rw [juttnerM_eq_besselK hc (hm 0) hβtilde, ← hβ_eq, div_eq_mul_inv,
      show βtilde⁻¹ = k * T from hkT.symm]; ring
  rw [equilibriumJuttner_def, juttnerCanonical_def]
  change (∫ q : Mom, f 0 q / energy c (m 0) q) / juttnerMtilde c (m 0) βtilde *
      Real.exp (-βtilde * minkowskiInner (equilibriumU c m τ f) (fourMomentum c (m 0) p)) = _
  rw [hM_eq, hM_bessel, hU, hβ_div]

/-- Multi-species quotient representation of `equilibriumJuttner` isolating species `i` via the
remaining species `j ≠ i`. -/
theorem multiSpeciesJuttner_eq_quotient {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (i : Fin N) (p : Mom) :
    let βtilde := equilibriumBeta c m τ f
    equilibriumJuttner c m τ f i p =
      (τ i / m i) *
          ((equilibriumBetaRHS c m τ f -
              ∑ j with j ≠ i,
                (m j / τ j) * (juttnerM c (m j) βtilde / juttnerMtilde c (m j) βtilde) *
                  ∫ q : Mom, f j q / energy c (m j) q) /
            juttnerM c (m i) βtilde) *
        Real.exp (-βtilde * minkowskiInner (equilibriumU c m τ f) (fourMomentum c (m i) p)) := by
  intro βtilde
  have hβ : 0 < βtilde := equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne
  have hspec := equilibriumBeta_spec hc hm hτ hf_int hf_nn hf_ne
  rw [equilibriumBetaLHS_def] at hspec
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j ↦ (m j / τ j) * juttnerRatio c (m j) βtilde * ∫ q : Mom, f j q / energy c (m j) q)
    (Finset.mem_univ i)
  rw [show Finset.univ.erase i = Finset.univ.filter (fun j ↦ j ≠ i) by
    ext j; simp [ne_comm]] at hsplit
  have hiso : (m i / τ i) * juttnerRatio c (m i) βtilde * ∫ q : Mom, f i q / energy c (m i) q =
      equilibriumBetaRHS c m τ f -
        ∑ j with j ≠ i,
          (m j / τ j) * (juttnerM c (m j) βtilde / juttnerMtilde c (m j) βtilde) *
            ∫ q : Mom, f j q / energy c (m j) q := by
    have hcongr : ∑ j with j ≠ i,
        (m j / τ j) * juttnerRatio c (m j) βtilde * ∫ q : Mom, f j q / energy c (m j) q =
        ∑ j with j ≠ i,
          (m j / τ j) * (juttnerM c (m j) βtilde / juttnerMtilde c (m j) βtilde) *
            ∫ q : Mom, f j q / energy c (m j) q :=
      Finset.sum_congr rfl fun j _ ↦ by rw [juttnerRatio_def]
    linarith [hspec, hsplit, hcongr]
  have hhead : (∫ q : Mom, f i q / energy c (m i) q) / juttnerMtilde c (m i) βtilde =
      (τ i / m i) * ((equilibriumBetaRHS c m τ f -
          ∑ j with j ≠ i,
            (m j / τ j) * (juttnerM c (m j) βtilde / juttnerMtilde c (m j) βtilde) *
              ∫ q : Mom, f j q / energy c (m j) q) /
        juttnerM c (m i) βtilde) := by
    rw [← hiso, juttnerRatio_def]
    field_simp [(hm i).ne', (hτ i).ne', (juttnerM_pos hc hβ).ne',
      (juttnerMtilde_pos hc (hm i) hβ).ne']
  rw [equilibriumJuttner_def, juttnerCanonical_def]
  change (∫ q : Mom, f i q / energy c (m i) q) / juttnerMtilde c (m i) βtilde *
      Real.exp (-βtilde * minkowskiInner (equilibriumU c m τ f) (fourMomentum c (m i) p)) = _
  rw [hhead]

/-! ### Concrete Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for a two-species Gaussian mixture, verifying all standing
assumptions, equilibrium existence and uniqueness, and conservation constraints. -/
theorem gaussianMixture_witness :
    let m : Fin 2 → ℝ := ![1, 2]
    let τ : Fin 2 → ℝ := ![1, 3]
    let g_s : Fin 2 → ℝ := ![2, 3]
    let f : Fin 2 → Mom → ℝ := fun _ p ↦ Real.exp (-‖p‖ ^ 2)
    let c : ℝ := 2
    let h : ℝ := 1
    let β := equilibriumBeta c m τ f
    let U := equilibriumU c m τ f
    let μ := equilibriumMu c h g_s m τ f
    0 < β ∧
      0 < U.1 ∧
      minkowskiInner U U = c ^ 2 ∧
      equilibriumBetaLHS c m τ f β = equilibriumBetaRHS c m τ f ∧
      ConservationConstraints c m τ (equilibriumJuttner c m τ f) f ∧
      (∀ i, juttnerAttractor (g_s i) h (μ i) β U c (m i) = equilibriumJuttner c m τ f i) := by
  intro m τ g_s f c h β U μ
  have hc : 0 < c := by norm_num [c]
  have hh : 0 < h := by norm_num [h]
  have hg : ∀ i, 0 < g_s i := Fin.forall_fin_two.mpr ⟨by norm_num [g_s], by norm_num [g_s]⟩
  have hm : ∀ i, 0 < m i := Fin.forall_fin_two.mpr ⟨by norm_num [m], by norm_num [m]⟩
  have hτ : ∀ i, 0 < τ i := Fin.forall_fin_two.mpr ⟨by norm_num [τ], by norm_num [τ]⟩
  have hf_int : ∀ i, Integrable (f i) := fun _ ↦ by
    refine ((integrable_exp_neg_mul_norm one_pos).const_mul (Real.exp 1)).mono'
      (by fun_prop : Continuous fun p : Mom ↦ Real.exp (-‖p‖ ^ 2)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖p‖ - 1 / 2)])
  have hf_nn : ∀ i, 0 ≤ᵐ[volume] f i := fun _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  have hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0) := fun _ hzero ↦ by
    rcases hzero.exists with ⟨p, hp⟩
    simp only [Pi.zero_apply, f] at hp
    linarith [Real.exp_pos (-‖p‖ ^ 2)]
  exact ⟨equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne,
    equilibriumU_fst_pos hc hm hτ hf_int hf_nn hf_ne,
    minkowskiInner_equilibriumU_self hc hm hτ hf_int hf_nn hf_ne,
    equilibriumBeta_spec hc hm hτ hf_int hf_nn hf_ne,
    conservationConstraints_equilibriumJuttner hc hm hτ hf_int hf_nn hf_ne,
    juttnerAttractor_equilibrium_eq hc hh hg hm hτ hf_int hf_nn hf_ne⟩

end Papers.arxiv_2306_05349
