module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00497.WobblingKink
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Measure.Dirac.Def
import PaperLib.Analysis.SpecialFunctions.SechPowerFourier
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Shape–Radiation Interaction, Effective Lagrangian, Mathieu Instability, and Excitation

Formalizes Section 4 (`\label{Oscil_Radi}`, Eqs. `(4.1)–(4.18)`) of S. Navarro-Obregón,
L. M. Nieto, and J. M. Queiruga (`arXiv:2305.00497v1`), reusing `shapeSourceOverlap` and
`integral_kink_mul_etaShape_cube` `(4.2)` from `WobblingKink`: cubic overlap integrals `(4.3)–(4.4)`
(`couplingFS`, `couplingFSQ`), discrete/continuum effective Lagrangians `(4.5)` and reductions
`(4.1) -> (4.5)`, Euler–Lagrange variations `(4.6)–(4.7)`, monochromatic initial conditions
`(4.11)–(4.14)`, distributional solution `(4.15)`, profile `(4.16)` (+ `ω₀ = 0` counterexample),
Mathieu instability `(4.9)–(4.10)`, and non-resonant excitation `(4.17)–(4.18)`. Standard axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open Real (sech)
open scoped SchwartzMap Topology

/-! ## Section 1: Hyperbolic Secant Helpers and Cubic Mode-Overlap Integrals `(4.3)–(4.5)` -/

private noncomputable def sechC (n : ℕ) (k x : ℝ) : ℂ :=
  ((Real.cosh x)⁻¹ ^ n : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
private noncomputable def tanhSechC (n : ℕ) (k x : ℝ) : ℂ :=
  (Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
private noncomputable def sechPair (n : ℕ) (k : ℝ) (a b : ℂ) (x : ℝ) : ℂ :=
  a * sechC n k x + b * tanhSechC n k x
private lemma integrable_sechPair {n : ℕ} (hn : 1 ≤ n) (k : ℝ) (a b : ℂ) :
    Integrable (sechPair n k a b) :=
  ((Real.integrable_inv_cosh_pow_mul_cexp hn k).const_mul a).add
    ((Real.integrable_tanh_mul_inv_cosh_pow_mul_cexp hn k).const_mul b)
private lemma integral_sechPair {n : ℕ} (hn : 1 ≤ n) (k : ℝ) (a b : ℂ) :
    (∫ x : ℝ, sechPair n k a b x) =
      (a + b * (Complex.I * (k : ℂ) / (n : ℂ))) * (∫ x : ℝ, sechC n k x) := by
  dsimp only [sechPair, sechC, tanhSechC]
  rw [integral_add ((Real.integrable_inv_cosh_pow_mul_cexp hn k).const_mul a)
      ((Real.integrable_tanh_mul_inv_cosh_pow_mul_cexp hn k).const_mul b),
    integral_const_mul, integral_const_mul, Real.integral_tanh_mul_inv_cosh_pow_mul_cexp hn k]
  ring
private lemma integral_sechC_seven (k : ℝ) :
    (∫ x : ℝ, sechC 7 k x) = ((Real.pi * (k ^ 2 + 1) * (k ^ 2 + 9) * (k ^ 2 + 25) /
      (720 * Real.cosh (Real.pi * k / 2)) : ℝ) : ℂ) := by
  have hrec := Real.integral_inv_cosh_pow_add_two_mul_cexp (n := 5) (by decide) k
  change (∫ x : ℝ, sechC 7 k x) = _ * (∫ x : ℝ, sechC 5 k x) at hrec
  rw [hrec, show (∫ x : ℝ, sechC 5 k x) = _ from Real.integral_inv_cosh_pow_five_mul_cexp k]
  have hc := (Real.cosh_pos (Real.pi * k / 2)).ne'
  exact_mod_cast (show ((k ^ 2 + (5 : ℝ) ^ 2) / ((5 : ℝ) * ((5 : ℝ) + 1))) *
      (Real.pi * (k ^ 2 + 1) * (k ^ 2 + 9) / (24 * Real.cosh (Real.pi * k / 2))) =
      Real.pi * (k ^ 2 + 1) * (k ^ 2 + 9) * (k ^ 2 + 25) /
        (720 * Real.cosh (Real.pi * k / 2)) by field_simp [hc]; ring)
private lemma tanh_sq_C (x : ℝ) : (Real.tanh x : ℂ) ^ 2 = 1 - ((Real.cosh x)⁻¹ : ℂ) ^ 2 := by
  have h := Real.one_sub_tanh_sq_eq_sech_sq x; rw [Real.sech_def] at h
  exact_mod_cast (show Real.tanh x ^ 2 = 1 - (Real.cosh x)⁻¹ ^ 2 by linarith)
private lemma tanh_pows_C (x : ℝ) :
    let t : ℂ := Real.tanh x; let c : ℂ := (Real.cosh x)⁻¹
    t ^ 3 = t - t * c ^ 2 ∧ t ^ 4 = 1 - 2 * c ^ 2 + c ^ 4 ∧
    t ^ 5 = t - 2 * t * c ^ 2 + t * c ^ 4 ∧ t ^ 6 = 1 - 3 * c ^ 2 + 3 * c ^ 4 - c ^ 6 := by
  intro t c; have h : t ^ 2 = 1 - c ^ 2 := tanh_sq_C x
  exact ⟨by linear_combination t * h, by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h]; ring,
    by rw [show t ^ 5 = t * (t ^ 2) ^ 2 by ring, h]; ring,
    by rw [show t ^ 6 = (t ^ 2) ^ 3 by ring, h]; ring⟩

/-- Exact cubic overlap integral `(4.3)`:
`∫ x, ϕ_K(x) η_s^2(x) η_q(x) = (i π / 32) √((q^2 + 4)/(q^2 + 1)) q^2 (q^2 - 2) / sinh(π q / 2)`. -/
theorem integral_kink_mul_etaShape_sq_mul_etaRad {q : ℝ} (hq : q ≠ 0) :
    (∫ x : ℝ, (kink x : ℂ) * (etaShape x : ℂ) ^ 2 * etaRad q x) =
      Complex.I * (Real.pi : ℂ) / 32 * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
        ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by
  have heq : (fun x : ℝ ↦ (kink x : ℂ) * (etaShape x : ℂ) ^ 2 * etaRad q x) =
      fun x : ℝ ↦ starRingEnd ℂ (etaRad (-q) x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2 :=
    funext fun x ↦ by rw [etaRad_neg_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [heq, ← shapeSourceOverlap_apply (-q), shapeSourceOverlap_neg q, shapeSourceOverlap_eq hq]
  ring

/-- The cubic shape-shape-radiation coupling function `f_s(q)` from `(4.3)`, `(4.5)–(4.7)`,
extended continuously by `0` at `q = 0`. -/
noncomputable def couplingFS (q : ℝ) : ℂ :=
  if q = 0 then 0
  else -(3 * Complex.I * (Real.pi : ℂ) / 16) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
    ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ)
theorem couplingFS_def : couplingFS = fun (q : ℝ) ↦
    if q = 0 then 0
    else -(3 * Complex.I * (Real.pi : ℂ) / 16) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
      ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by rfl
@[simp] theorem couplingFS_apply (q : ℝ) : couplingFS q =
    if q = 0 then 0
    else -(3 * Complex.I * (Real.pi : ℂ) / 16) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
      ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by rfl
theorem couplingFS_apply_of_ne_zero {q : ℝ} (hq : q ≠ 0) : couplingFS q =
    -(3 * Complex.I * (Real.pi : ℂ) / 16) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
      ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by
  rw [couplingFS_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hq
theorem couplingFS_zero : couplingFS 0 = 0 := by simp
theorem couplingFS_eq_six_mul_shapeSourceOverlap (q : ℝ) :
    couplingFS q = 6 * shapeSourceOverlap q := by
  by_cases hq : q = 0
  · subst hq; rw [couplingFS_zero, shapeSourceOverlap_zero, mul_zero]
  · rw [couplingFS_apply_of_ne_zero hq, shapeSourceOverlap_eq hq]; ring
theorem couplingFS_neg (q : ℝ) : couplingFS (-q) = -couplingFS q := by
  rw [couplingFS_eq_six_mul_shapeSourceOverlap, couplingFS_eq_six_mul_shapeSourceOverlap,
    shapeSourceOverlap_neg]; ring
theorem conj_couplingFS (q : ℝ) : starRingEnd ℂ (couplingFS q) = -couplingFS q := by
  rw [couplingFS_eq_six_mul_shapeSourceOverlap, map_mul, map_ofNat, conj_shapeSourceOverlap]; ring
/-- Continuity of `couplingFS` on `ℝ` (including the removable singularity at `q = 0`). -/
theorem continuous_couplingFS : Continuous couplingFS := by
  rw [show couplingFS = fun q ↦ 6 * shapeSourceOverlap q from
    funext couplingFS_eq_six_mul_shapeSourceOverlap]
  exact continuous_const.mul continuous_shapeSourceOverlap

/-- Universal `(4.3)` overlap identity: `∫ x, ϕ_K(x) η_s^2(x) η_q(x) = -f_s(q) / 6`. -/
theorem integral_kink_mul_etaShape_sq_mul_etaRad_eq_couplingFS (q : ℝ) :
    (∫ x : ℝ, (kink x : ℂ) * (etaShape x : ℂ) ^ 2 * etaRad q x) = -couplingFS q / 6 := by
  have heq : (fun x : ℝ ↦ (kink x : ℂ) * (etaShape x : ℂ) ^ 2 * etaRad q x) =
      fun x : ℝ ↦ starRingEnd ℂ (etaRad (-q) x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2 :=
    funext fun x ↦ by rw [etaRad_neg_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [heq, ← shapeSourceOverlap_apply (-q), shapeSourceOverlap_neg q,
    couplingFS_eq_six_mul_shapeSourceOverlap q]; ring

/-- The cubic shape-radiation-radiation coupling `f_{sq}(q, q')` from `(4.4)–(4.7)`. -/
noncomputable def couplingFSQ (q q' : ℝ) : ℝ :=
  -(3 * Real.pi / 8) * Real.sqrt (3 / 2) *
    (17 + 17 * q ^ 2 + 17 * q' ^ 2 + 10 * q ^ 2 * q' ^ 2 - q ^ 4 - q' ^ 4 +
      q ^ 2 * q' ^ 4 + q ^ 4 * q' ^ 2 - q ^ 6 - q' ^ 6) /
    (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) *
      Real.cosh (Real.pi / 2 * (q + q')))
theorem couplingFSQ_def : couplingFSQ = fun (q q' : ℝ) ↦
  -(3 * Real.pi / 8) * Real.sqrt (3 / 2) *
    (17 + 17 * q ^ 2 + 17 * q' ^ 2 + 10 * q ^ 2 * q' ^ 2 - q ^ 4 - q' ^ 4 +
      q ^ 2 * q' ^ 4 + q ^ 4 * q' ^ 2 - q ^ 6 - q' ^ 6) /
    (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) *
      Real.cosh (Real.pi / 2 * (q + q'))) := by rfl
@[simp] theorem couplingFSQ_apply (q q' : ℝ) : couplingFSQ q q' =
  -(3 * Real.pi / 8) * Real.sqrt (3 / 2) *
    (17 + 17 * q ^ 2 + 17 * q' ^ 2 + 10 * q ^ 2 * q' ^ 2 - q ^ 4 - q' ^ 4 +
      q ^ 2 * q' ^ 4 + q ^ 4 * q' ^ 2 - q ^ 6 - q' ^ 6) /
    (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) *
      Real.cosh (Real.pi / 2 * (q + q'))) := by rfl
theorem couplingFSQ_symm (q q' : ℝ) : couplingFSQ q q' = couplingFSQ q' q := by
  rw [couplingFSQ_apply, couplingFSQ_apply]; congr 1
  · ring
  · rw [add_comm q q', mul_comm (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)))]
theorem couplingFSQ_neg_neg (q q' : ℝ) : couplingFSQ (-q) (-q') = couplingFSQ q q' := by
  rw [couplingFSQ_apply, couplingFSQ_apply]; simp only [neg_sq]; congr 2
  · ring
  · rw [show Real.pi / 2 * (-q + -q') = -(Real.pi / 2 * (q + q')) by ring, Real.cosh_neg]

/-- Exact cubic overlap integral `(4.4)`:
`∫ x, ϕ_K(x) η_s(x) η_q(x) η_{q'}(x) = -f_{sq}(q, q') / 6`. -/
theorem integral_kink_mul_etaShape_mul_etaRad_mul_etaRad (q q' : ℝ) :
    (∫ x : ℝ, (kink x : ℂ) * (etaShape x : ℂ) * etaRad q x * etaRad q' x) =
      -((couplingFSQ q q' / 6 : ℝ) : ℂ) := by
  set k : ℝ := q + q'
  set sq : ℂ := (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)
  set sq' : ℂ := (Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℂ)
  set c : ℂ := (Real.sqrt (3 / 2) : ℂ) / (sq * sq')
  let p₁ : ℂ := ((4 - 2 * (q ^ 2 + q' ^ 2) - 9 * (q * q') + (q * q') ^ 2 : ℝ) : ℂ)
  let p₃ : ℂ := ((-16 + 5 * (q ^ 2 + q' ^ 2) + 18 * (q * q') - (q * q') ^ 2 : ℝ) : ℂ)
  let p₅ : ℂ := ((21 - 3 * (q ^ 2 + q' ^ 2) - 9 * (q * q') : ℝ) : ℂ)
  let r₁ : ℂ := -3 * Complex.I * (k : ℂ) * ((2 - q * q' : ℝ) : ℂ)
  let r₃ : ℂ := -3 * Complex.I * (k : ℂ) * ((q * q' - 5 : ℝ) : ℂ)
  let r₅ : ℂ := -9 * Complex.I * (k : ℂ)
  have hpt : (fun x : ℝ ↦ (kink x : ℂ) * (etaShape x : ℂ) * etaRad q x * etaRad q' x) =
      fun x : ℝ ↦ c * (sechPair 1 k p₁ r₁ x + sechPair 3 k p₃ r₃ x +
        sechPair 5 k p₅ r₅ x - 9 * sechC 7 k x) := funext fun x ↦ by
    rw [kink_apply, etaShape_eq_tanh_mul_sech, etaRad_apply, etaRad_apply, Real.sech_def]
    have hexp : Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * (q' : ℂ) * (x : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [k]; push_cast; ring
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one, Complex.ofReal_inv]
    dsimp only [c, sq, sq', sechPair, sechC, tanhSechC, p₁, p₃, p₅, r₁, r₃, r₅, k]
    have ⟨h3, h4, h5, h6⟩ := tanh_pows_C x
    have hpoly : (3 * (Real.tanh x : ℂ) ^ 2 - (q : ℂ) ^ 2 - 1 -
          3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) *
        (3 * (Real.tanh x : ℂ) ^ 2 - (q' : ℂ) ^ 2 - 1 -
          3 * Complex.I * (q' : ℂ) * (Real.tanh x : ℂ)) =
        9 * (Real.tanh x : ℂ) ^ 4 - 3 * ((q : ℂ) ^ 2 + (q' : ℂ) ^ 2 + 2 +
          3 * (q : ℂ) * (q' : ℂ)) * (Real.tanh x : ℂ) ^ 2 +
          ((q : ℂ) ^ 2 + 1) * ((q' : ℂ) ^ 2 + 1) -
        3 * Complex.I * ((q : ℂ) + (q' : ℂ)) *
          (3 * (Real.tanh x : ℂ) ^ 2 - (q : ℂ) * (q' : ℂ) - 1) * (Real.tanh x : ℂ) := by
      linear_combination 9 * (q : ℂ) * (q' : ℂ) * (Real.tanh x : ℂ) ^ 2 * Complex.I_sq
    calc _ = (Real.sqrt (3 / 2) : ℂ) / (sq * sq') *
          (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
            Complex.exp (Complex.I * (q' : ℂ) * (x : ℂ))) * ((Real.cosh x)⁻¹ : ℂ) *
          (Real.tanh x : ℂ) ^ 2 * ((3 * (Real.tanh x : ℂ) ^ 2 - (q : ℂ) ^ 2 - 1 -
            3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) *
          (3 * (Real.tanh x : ℂ) ^ 2 - (q' : ℂ) ^ 2 - 1 -
            3 * Complex.I * (q' : ℂ) * (Real.tanh x : ℂ))) := by dsimp only [sq, sq']; ring
      _ = _ := by
          rw [hexp, hpoly]
          dsimp only [k]
          simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
            Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
          linear_combination (Real.sqrt (3 / 2) : ℂ) / (sq * sq') *
            Complex.exp (Complex.I * ((q : ℂ) + (q' : ℂ)) * (x : ℂ)) * ((Real.cosh x)⁻¹ : ℂ) *
            (9 * h6 - 3 * ((q : ℂ) ^ 2 + (q' : ℂ) ^ 2 + 2 + 3 * (q : ℂ) * (q' : ℂ)) * h4 +
              ((q : ℂ) ^ 2 + 1) * ((q' : ℂ) ^ 2 + 1) * tanh_sq_C x -
              3 * Complex.I * ((q : ℂ) + (q' : ℂ)) * (3 * h5 - ((q : ℂ) * (q' : ℂ) + 1) * h3))
  rw [hpt, integral_const_mul]
  have j1 := integrable_sechPair (n := 1) le_rfl k p₁ r₁
  have j3 := integrable_sechPair (n := 3) (by decide) k p₃ r₃
  have j5 := integrable_sechPair (n := 5) (by decide) k p₅ r₅
  have j7 : Integrable (fun x ↦ 9 * sechC 7 k x) :=
    (Real.integrable_inv_cosh_pow_mul_cexp (n := 7) (by decide) k).const_mul (9 : ℂ)
  rw [integral_sub (f := fun x ↦ sechPair 1 k p₁ r₁ x + sechPair 3 k p₃ r₃ x +
      sechPair 5 k p₅ r₅ x) (g := fun x ↦ 9 * sechC 7 k x) ((j1.add j3).add j5) j7,
    integral_add (f := fun x ↦ sechPair 1 k p₁ r₁ x + sechPair 3 k p₃ r₃ x)
      (g := sechPair 5 k p₅ r₅) (j1.add j3) j5,
    integral_add j1 j3,
    integral_const_mul, integral_sechPair le_rfl, integral_sechPair (by decide),
    integral_sechPair (by decide), show (∫ x : ℝ, sechC 1 k x) =
      ((Real.pi / Real.cosh (Real.pi * k / 2) : ℝ) : ℂ) from by
        rw [show (fun x : ℝ ↦ sechC 1 k x) = fun x : ℝ ↦ ((Real.cosh x : ℂ)⁻¹) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) from funext fun x ↦ by
          simp only [sechC, pow_one, Complex.ofReal_inv]]
        exact Real.integral_inv_cosh_mul_cexp k,
    show (∫ x : ℝ, sechC 3 k x) = _ from Real.integral_inv_cosh_cube_mul_cexp k,
    show (∫ x : ℝ, sechC 5 k x) = _ from Real.integral_inv_cosh_pow_five_mul_cexp k,
    integral_sechC_seven k]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  set I₀ : ℂ := ((Real.pi / Real.cosh (Real.pi * k / 2) : ℝ) : ℂ)
  have hI₀ (a b : ℝ) : ((Real.pi * a / (b * Real.cosh (Real.pi * k / 2)) : ℝ) : ℂ) =
      ((a / b : ℝ) : ℂ) * I₀ := by dsimp only [I₀]; push_cast; ring
  let num : ℝ := 17 + 17 * q ^ 2 + 17 * q' ^ 2 + 10 * q ^ 2 * q' ^ 2 - q ^ 4 - q' ^ 4 +
    q ^ 2 * q' ^ 4 + q ^ 4 * q' ^ 2 - q ^ 6 - q' ^ 6
  rw [show Real.pi * (k ^ 2 + 1) * (k ^ 2 + 9) = Real.pi * ((k ^ 2 + 1) * (k ^ 2 + 9)) by ring,
    show Real.pi * ((k ^ 2 + 1) * (k ^ 2 + 9)) * (k ^ 2 + 25) =
      Real.pi * ((k ^ 2 + 1) * (k ^ 2 + 9) * (k ^ 2 + 25)) by ring,
    hI₀ (k ^ 2 + 1) 2, hI₀ ((k ^ 2 + 1) * (k ^ 2 + 9)) 24,
    hI₀ ((k ^ 2 + 1) * (k ^ 2 + 9) * (k ^ 2 + 25)) 720, couplingFSQ_apply,
    show Real.pi / 2 * (q + q') = Real.pi * k / 2 by dsimp only [k]; ring,
    show -((-(3 * Real.pi / 8) * Real.sqrt (3 / 2) * num /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) *
          Real.cosh (Real.pi * k / 2)) / 6 : ℝ) : ℂ) =
      c * (((num / 16 : ℝ) : ℂ) * I₀) by dsimp only [c, sq, sq', I₀, num]; push_cast; ring]
  congr 1; dsimp only [p₁, p₃, p₅, r₁, r₃, r₅, k, num]; push_cast
  linear_combination -(3 * ((q : ℂ) + (q' : ℂ)) ^ 2 * (2 - (q : ℂ) * (q' : ℂ)) +
    ((q : ℂ) + (q' : ℂ)) ^ 2 * ((q : ℂ) * (q' : ℂ) - 5) * (((q : ℂ) + (q' : ℂ)) ^ 2 + 1) / 2 +
    3 * ((q : ℂ) + (q' : ℂ)) ^ 2 * (((q : ℂ) + (q' : ℂ)) ^ 2 + 1) *
      (((q : ℂ) + (q' : ℂ)) ^ 2 + 9) / 40) * I₀ * Complex.I_sq

/-! ## Section 2: Effective Shape–Radiation Lagrangian and Coupled ODEs `(4.1), (4.5)–(4.7)` -/

/-- Finite `N`-mode discretization of the effective shape–radiation Lagrangian `(4.5)`, with
involution `σ` satisfying `q (σ i) = -q i`. -/
noncomputable def shapeRadiationLagrangian {N : ℕ} (cs csDot : ℝ) (cq cqDot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℂ :=
  (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) +
    (Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) *
      (cqDot i * cqDot (σ i) - (omegaRad (q i) ^ 2 : ℂ) * cq i * cq (σ i)) -
    ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 +
    (cs : ℂ) ^ 2 * ∑ i : Fin N, (w i : ℂ) * couplingFS (q i) * cq i +
    (cs : ℂ) * ∑ i : Fin N, ∑ j : Fin N,
      (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j
theorem shapeRadiationLagrangian_def {N : ℕ} :
    shapeRadiationLagrangian (N := N) = fun (cs csDot : ℝ) (cq cqDot : Fin N → ℂ)
      (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) ↦
    (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) +
      (Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) *
        (cqDot i * cqDot (σ i) - (omegaRad (q i) ^ 2 : ℂ) * cq i * cq (σ i)) -
      ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 +
      (cs : ℂ) ^ 2 * ∑ i : Fin N, (w i : ℂ) * couplingFS (q i) * cq i +
      (cs : ℂ) * ∑ i : Fin N, ∑ j : Fin N,
        (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j := by rfl
@[simp] theorem shapeRadiationLagrangian_apply {N : ℕ} (cs csDot : ℝ) (cq cqDot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    shapeRadiationLagrangian cs csDot cq cqDot q w σ =
    (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) +
      (Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) *
        (cqDot i * cqDot (σ i) - (omegaRad (q i) ^ 2 : ℂ) * cq i * cq (σ i)) -
      ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 +
      (cs : ℂ) ^ 2 * ∑ i : Fin N, (w i : ℂ) * couplingFS (q i) * cq i +
      (cs : ℂ) * ∑ i : Fin N, ∑ j : Fin N,
        (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j := by rfl

/-- Continuum effective shape–radiation Lagrangian functional `(4.5)`. -/
noncomputable def shapeRadiationLagrangianCont (cs csDot : ℝ) (cq cqDot : ℝ → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) +
    (Real.pi : ℂ) * (∫ q : ℝ, (cqDot q * cqDot (-q) - (omegaRad q ^ 2 : ℂ) * cq q * cq (-q))) -
    ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 +
    (cs : ℂ) ^ 2 * (∫ q : ℝ, couplingFS q * cq q) +
    (cs : ℂ) * ∫ q : ℝ, ∫ q' : ℝ, (couplingFSQ q q' : ℂ) * cq q * cq q'
theorem shapeRadiationLagrangianCont_def :
    shapeRadiationLagrangianCont = fun (cs csDot : ℝ) (cq cqDot : ℝ → ℂ) ↦
  (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) +
    (Real.pi : ℂ) * (∫ q : ℝ, (cqDot q * cqDot (-q) - (omegaRad q ^ 2 : ℂ) * cq q * cq (-q))) -
    ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 +
    (cs : ℂ) ^ 2 * (∫ q : ℝ, couplingFS q * cq q) +
    (cs : ℂ) * ∫ q : ℝ, ∫ q' : ℝ, (couplingFSQ q q' : ℂ) * cq q * cq q' := by rfl
@[simp] theorem shapeRadiationLagrangianCont_apply (cs csDot : ℝ) (cq cqDot : ℝ → ℂ) :
    shapeRadiationLagrangianCont cs csDot cq cqDot =
  (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) +
    (Real.pi : ℂ) * (∫ q : ℝ, (cqDot q * cqDot (-q) - (omegaRad q ^ 2 : ℂ) * cq q * cq (-q))) -
    ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 +
    (cs : ℂ) ^ 2 * (∫ q : ℝ, couplingFS q * cq q) +
    (cs : ℂ) * ∫ q : ℝ, ∫ q' : ℝ, (couplingFSQ q q' : ℂ) * cq q * cq q' := by rfl

private lemma continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
private lemma continuous_kink_C : Continuous (fun x : ℝ ↦ (kink x : ℂ)) :=
  Complex.continuous_ofReal.comp (by rw [kink_def]; exact continuous_tanh)
private lemma continuous_etaShape_C : Continuous (fun x : ℝ ↦ (etaShape x : ℂ)) :=
  Complex.continuous_ofReal.comp (contDiff_etaShape (n := 0)).continuous
private lemma norm_etaRad_le_four (q x : ℝ) : ‖etaRad q x‖ ≤ 4 := by
  have hle : ‖etaRad q x‖ ≤ (4 + q ^ 2 + 3 * |q|) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) := by
    rw [etaRad_apply, norm_mul, norm_div, show Complex.I * (q : ℂ) * (x : ℂ) =
      ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
      (Real.sqrt_nonneg _)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (Real.tanh x), abs_le.mp (Real.abs_tanh_le_one x)]
    · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]; nlinarith [abs_nonneg q, Real.abs_tanh_le_one x]
  refine hle.trans (div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by norm_num) ?_)
  have hq : 4 + q ^ 2 + 3 * |q| ≤ 4 * (q ^ 2 + 2) := by
    nlinarith [sq_nonneg (|q| - 1 / 2), sq_abs q]
  linarith [Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg q] :
    (q ^ 2 + 2) ^ 2 ≤ (q ^ 2 + 1) * (q ^ 2 + 4))]
private lemma continuous_etaRad_prod : Continuous (fun p : ℝ × ℝ ↦ etaRad p.1 p.2) := by
  simp_rw [etaRad_apply]
  have ht : Continuous (fun p : ℝ × ℝ ↦ Real.tanh p.2) := continuous_tanh.comp continuous_snd
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      ((3 * Real.tanh p.2 ^ 2 - p.1 ^ 2 - 1 : ℝ) : ℂ) -
        3 * Complex.I * (p.1 : ℂ) * (Real.tanh p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp (((continuous_const.mul (ht.pow 2)).sub
      (continuous_fst.pow 2)).sub continuous_const)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp ht))
  have h2 : Continuous (fun p : ℝ × ℝ ↦ (Real.sqrt ((p.1 ^ 2 + 1) * (p.1 ^ 2 + 4)) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (((continuous_fst.pow 2).add continuous_const).mul
        ((continuous_fst.pow 2).add continuous_const)))
  exact (h1.div h2 fun p ↦ by exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne').mul
    (Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp continuous_snd)))
private lemma continuous_etaRad_x (q : ℝ) : Continuous (fun x : ℝ ↦ etaRad q x) :=
  continuous_etaRad_prod.comp (continuous_const.prodMk continuous_id)
private lemma integrable_sech : Integrable sech := by
  rw [show sech = fun x ↦ (Real.cosh x)⁻¹ from funext Real.sech_def]
  simpa using Real.integrable_abs_pow_mul_inv_cosh_pow 0 le_rfl
private lemma integrable_of_bound_sech {f : ℝ → ℂ} {C : ℝ} (hc : Continuous f)
    (hb : ∀ x : ℝ, ‖f x‖ ≤ C * sech x) : Integrable f :=
  (integrable_sech.const_mul C).mono' hc.aestronglyMeasurable (.of_forall hb)
private lemma norm_kink_etaShape_pow_le (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ‖(kink x : ℂ) * (etaShape x : ℂ) ^ n‖ ≤ Real.sqrt (3 / 2) ^ n * sech x := by
  have hs : ‖(etaShape x : ℂ)‖ ≤ Real.sqrt (3 / 2) * sech x := by
    rw [etaShape_eq_tanh_mul_sech, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.sech_pos x)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.abs_tanh_le_one x) (Real.sqrt_nonneg (3 / 2)),
      (Real.sech_pos x).le]
  have hs1 : ‖(etaShape x : ℂ)‖ ≤ Real.sqrt (3 / 2) :=
    hs.trans
      (by simpa using mul_le_mul_of_nonneg_left (Real.sech_le_one x) (Real.sqrt_nonneg (3 / 2)))
  have hk : ‖(kink x : ℂ)‖ ≤ 1 := by
    rw [kink_apply, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_tanh_le_one x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [norm_mul, norm_pow, pow_succ, pow_succ]
  calc ‖(kink x : ℂ)‖ * (‖(etaShape x : ℂ)‖ ^ m * ‖(etaShape x : ℂ)‖)
      ≤ 1 * (Real.sqrt (3 / 2) ^ m * (Real.sqrt (3 / 2) * sech x)) := by gcongr
    _ = Real.sqrt (3 / 2) ^ m * Real.sqrt (3 / 2) * sech x := by ring
private lemma integrable_kink_etaShape_cube_C :
    Integrable (fun x : ℝ ↦ (kink x : ℂ) * (etaShape x : ℂ) ^ 3) :=
  integrable_of_bound_sech (continuous_kink_C.mul (continuous_etaShape_C.pow 3))
    (norm_kink_etaShape_pow_le 3 (by decide))
private lemma integral_kink_etaShape_cube_complex :
    (∫ x : ℝ, (kink x : ℂ) * (etaShape x : ℂ) ^ 3) =
      ((3 * Real.sqrt (3 / 2) * Real.pi / 32 : ℝ) : ℂ) := by
  rw [← integral_kink_mul_etaShape_cube, ← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.integral_comp_comm]
  · exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.ofRealCLM_apply])
  · exact (Complex.reCLM.integrable_comp integrable_kink_etaShape_cube_C).congr
      (.of_forall fun x ↦ by
        simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re])

/-- Exact reduction of the `ϕ^4` field-Lagrangian expansion `(4.1)` into `-4 / 3` plus the
discrete `N`-mode effective
Lagrangian `(4.5)`. -/
theorem field_lagrangian_expansion_eq {N : ℕ} (cs csDot : ℝ) (cq cqDot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    -(phi4StaticEnergy kink : ℂ) +
      (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) +
      (Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) *
        (cqDot i * cqDot (σ i) - (omegaRad (q i) ^ 2 : ℂ) * cq i * cq (σ i)) -
      (∫ x : ℝ, (2 * (kink x : ℂ) * (cs : ℂ) ^ 3 * (etaShape x : ℂ) ^ 3 +
        6 * (kink x : ℂ) * (cs : ℂ) ^ 2 * (etaShape x : ℂ) ^ 2 *
          ∑ i : Fin N, (w i : ℂ) * cq i * etaRad (q i) x)) -
      (∫ x : ℝ, 6 * (kink x : ℂ) * (cs : ℂ) * (etaShape x : ℂ) *
        ∑ i : Fin N, ∑ j : Fin N,
          (w i : ℂ) * (w j : ℂ) * cq i * cq j * etaRad (q i) x * etaRad (q j) x) =
      -(4 / 3 : ℂ) + shapeRadiationLagrangian cs csDot cq cqDot q w σ := by
  have hi2 (i : Fin N) : Integrable (fun x : ℝ ↦
      (kink x : ℂ) * (etaShape x : ℂ) ^ 2 * etaRad (q i) x) :=
    integrable_of_bound_sech (C := Real.sqrt (3 / 2) ^ 2 * 4)
      ((continuous_kink_C.mul (continuous_etaShape_C.pow 2)).mul (continuous_etaRad_x (q i)))
      fun x ↦ by
        rw [norm_mul, mul_right_comm]
        exact mul_le_mul (norm_kink_etaShape_pow_le 2 (by decide) x) (norm_etaRad_le_four (q i) x)
          (norm_nonneg _) (mul_nonneg (by positivity) (Real.sech_pos x).le)
  have hi1 (i j : Fin N) : Integrable (fun x : ℝ ↦
      (kink x : ℂ) * (etaShape x : ℂ) * etaRad (q i) x * etaRad (q j) x) :=
    integrable_of_bound_sech (C := Real.sqrt (3 / 2) * 16)
      (((continuous_kink_C.mul continuous_etaShape_C).mul (continuous_etaRad_x (q i))).mul
        (continuous_etaRad_x (q j))) fun x ↦ by
        have h1 : ‖(kink x : ℂ) * (etaShape x : ℂ)‖ ≤ Real.sqrt (3 / 2) * sech x := by
          simpa using norm_kink_etaShape_pow_le 1 le_rfl x
        rw [norm_mul, norm_mul]
        calc _ ≤ Real.sqrt (3 / 2) * sech x * 4 * 4 :=
              mul_le_mul (mul_le_mul h1 (norm_etaRad_le_four (q i) x) (norm_nonneg _)
                (mul_nonneg (Real.sqrt_nonneg _) (Real.sech_pos x).le))
                (norm_etaRad_le_four (q j) x) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sech_pos x).le) (by norm_num))
          _ = _ := by ring
  have hI1 : (∫ x : ℝ, (2 * (kink x : ℂ) * (cs : ℂ) ^ 3 * (etaShape x : ℂ) ^ 3 +
        6 * (kink x : ℂ) * (cs : ℂ) ^ 2 * (etaShape x : ℂ) ^ 2 *
          ∑ i : Fin N, (w i : ℂ) * cq i * etaRad (q i) x)) =
      ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 -
        (cs : ℂ) ^ 2 * ∑ i : Fin N, (w i : ℂ) * couplingFS (q i) * cq i := by
    rw [show (fun x : ℝ ↦ 2 * (kink x : ℂ) * (cs : ℂ) ^ 3 * (etaShape x : ℂ) ^ 3 +
          6 * (kink x : ℂ) * (cs : ℂ) ^ 2 * (etaShape x : ℂ) ^ 2 *
            ∑ i : Fin N, (w i : ℂ) * cq i * etaRad (q i) x) =
        fun x : ℝ ↦ (2 * (cs : ℂ) ^ 3) * ((kink x : ℂ) * (etaShape x : ℂ) ^ 3) +
          ∑ i : Fin N, (6 * (cs : ℂ) ^ 2 * (w i : ℂ) * cq i) *
            ((kink x : ℂ) * (etaShape x : ℂ) ^ 2 * etaRad (q i) x) from funext fun x ↦ by
        rw [Finset.mul_sum]; exact congrArg₂ (· + ·) (by ring)
          (Finset.sum_congr rfl fun i _ ↦ by ring),
      integral_add (integrable_kink_etaShape_cube_C.const_mul _)
        (integrable_finsetSum _ fun i _ ↦ (hi2 i).const_mul _),
      integral_const_mul, integral_finsetSum _ fun i _ ↦ (hi2 i).const_mul _,
      integral_kink_etaShape_cube_complex]
    simp_rw [integral_const_mul, integral_kink_mul_etaShape_sq_mul_etaRad_eq_couplingFS]
    rw [Finset.mul_sum]; push_cast
    rw [show (∑ i : Fin N, 6 * (cs : ℂ) ^ 2 * (w i : ℂ) * cq i * (-couplingFS (q i) / 6)) =
        -(∑ i : Fin N, (cs : ℂ) ^ 2 * ((w i : ℂ) * couplingFS (q i) * cq i)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]; ring
  have hI2 : (∫ x : ℝ, 6 * (kink x : ℂ) * (cs : ℂ) * (etaShape x : ℂ) *
        ∑ i : Fin N, ∑ j : Fin N,
          (w i : ℂ) * (w j : ℂ) * cq i * cq j * etaRad (q i) x * etaRad (q j) x) =
      -((cs : ℂ) * ∑ i : Fin N, ∑ j : Fin N,
        (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j) := by
    rw [show (fun x : ℝ ↦ 6 * (kink x : ℂ) * (cs : ℂ) * (etaShape x : ℂ) *
          ∑ i : Fin N, ∑ j : Fin N,
            (w i : ℂ) * (w j : ℂ) * cq i * cq j * etaRad (q i) x * etaRad (q j) x) =
        fun x : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
          (6 * (cs : ℂ) * (w i : ℂ) * (w j : ℂ) * cq i * cq j) *
            ((kink x : ℂ) * (etaShape x : ℂ) * etaRad (q i) x * etaRad (q j) x) from
        funext fun x ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi1 i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hi1 _ j).const_mul _, integral_const_mul,
      integral_kink_mul_etaShape_mul_etaRad_mul_etaRad]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [phi4StaticEnergy_kink, hI1, hI2, shapeRadiationLagrangian_apply]; push_cast; ring

private lemma hasTemperateGrowth_omegaRad_sq :
    (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
  rw [show (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ)) = fun q : ℝ ↦ (q : ℂ) ^ 2 + 4 from
    funext fun q ↦ by rw [omegaRad_sq]; push_cast; ring]
  exact (Complex.hasTemperateGrowth_ofReal.pow 2).add (.const 4)
private noncomputable def mulOmegaSqS' (c : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ)) c
private lemma mulOmegaSqS'_apply (c : SchwartzMap ℝ ℂ) (q : ℝ) :
    mulOmegaSqS' c q = ((omegaRad q ^ 2 : ℝ) : ℂ) * c q :=
  SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_omegaRad_sq c q
private lemma integrable_schwartz_mul_neg (f g : SchwartzMap ℝ ℂ) :
    Integrable (fun q : ℝ ↦ f q * g (-q)) := by
  let M := SchwartzMap.seminorm ℂ 0 0 g
  refine (f.integrable.norm.const_mul M).mono'
    (f.continuous.mul (g.continuous.comp continuous_neg)).aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  rw [norm_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (by simpa using SchwartzMap.le_seminorm' ℂ 0 0 g (-q))
    (norm_nonneg _)

/-- Plancherel reduction of the quadratic radiation Lagrangian term for Schwartz wave packets
satisfying `c(-q) = c^*(q)`. -/
theorem radiationField_quadratic_lagrangian_eq (c_rad c_rad_dot : SchwartzMap ℝ ℂ)
    (hsymm : ∀ q : ℝ, c_rad (-q) = starRingEnd ℂ (c_rad q))
    (hsymm_dot : ∀ q : ℝ, c_rad_dot (-q) = starRingEnd ℂ (c_rad_dot q)) :
    (1 / 2 : ℂ) * ((∫ x : ℝ, radiationField (c_rad_dot : ℝ → ℂ) x ^ 2) -
        ∫ x : ℝ, radiationField (c_rad : ℝ → ℂ) x *
          kinkLinearOpC (radiationField (c_rad : ℝ → ℂ)) x) =
      (Real.pi : ℂ) * ∫ q : ℝ,
        (c_rad_dot q * c_rad_dot (-q) - (omegaRad q ^ 2 : ℂ) * c_rad q * c_rad (-q)) := by
  let mw : SchwartzMap ℝ ℂ := mulOmegaSqS' c_rad
  have hkin : (∫ x : ℝ, radiationField (c_rad_dot : ℝ → ℂ) x ^ 2) =
      (2 * Real.pi : ℂ) * ∫ q : ℝ, c_rad_dot q * c_rad_dot (-q) := by
    rw [show (fun x : ℝ ↦ radiationField (c_rad_dot : ℝ → ℂ) x ^ 2) =
        fun x ↦ radiationField c_rad_dot x * starRingEnd ℂ (radiationField c_rad_dot x) from
      funext fun x ↦ by rw [conj_radiationField_of_conj_symm hsymm_dot x, sq],
      integral_radiationField_mul_conj c_rad_dot c_rad_dot]
    congr 1; exact integral_congr_ae (.of_forall fun q ↦ by dsimp only; rw [hsymm_dot q])
  have hmw_symm : ∀ q : ℝ, mw (-q) = starRingEnd ℂ (mw q) := fun q ↦ by
    dsimp only [mw]; rw [mulOmegaSqS'_apply, mulOmegaSqS'_apply, omegaRad_neg, hsymm q, map_mul,
      Complex.conj_ofReal]
  have hpot : (∫ x : ℝ, radiationField (c_rad : ℝ → ℂ) x *
        kinkLinearOpC (radiationField (c_rad : ℝ → ℂ)) x) =
      (2 * Real.pi : ℂ) * ∫ q : ℝ, (omegaRad q ^ 2 : ℂ) * c_rad q * c_rad (-q) := by
    have hL : (fun x : ℝ ↦ radiationField (c_rad : ℝ → ℂ) x *
        kinkLinearOpC (radiationField (c_rad : ℝ → ℂ)) x) =
        fun x ↦ radiationField c_rad x * starRingEnd ℂ (radiationField mw x) := funext fun x ↦ by
      rw [kinkLinearOpC_radiationField c_rad x,
        show (fun q ↦ ((omegaRad q ^ 2 : ℝ) : ℂ) * c_rad q) = (mw : ℝ → ℂ) from
          funext fun q ↦ (mulOmegaSqS'_apply c_rad q).symm,
        conj_radiationField_of_conj_symm hmw_symm x]
    rw [hL, integral_radiationField_mul_conj c_rad mw]
    congr 1; refine integral_congr_ae (.of_forall fun q ↦ ?_); dsimp only [mw]
    rw [← hmw_symm q, mulOmegaSqS'_apply, omegaRad_neg]; push_cast; ring
  have hi_pot : Integrable (fun q : ℝ ↦ (omegaRad q ^ 2 : ℂ) * c_rad q * c_rad (-q)) :=
    (integrable_schwartz_mul_neg mw c_rad).congr (.of_forall fun q ↦ by
      dsimp only [mw]; rw [mulOmegaSqS'_apply]; push_cast; ring)
  rw [hkin, hpot, integral_sub (integrable_schwartz_mul_neg c_rad_dot c_rad_dot) hi_pot]; ring

private lemma integrable_schwartz_etaRad_prod (c : SchwartzMap ℝ ℂ) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ c p.1 * c p.2 * etaRad p.1 x * etaRad p.2 x)
      (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ c p.1 * c p.2 * etaRad p.1 x * etaRad p.2 x) :=
    (((c.continuous.comp continuous_fst).mul (c.continuous.comp continuous_snd)).mul
      (continuous_etaRad_prod.comp (continuous_fst.prodMk continuous_const))).mul
      (continuous_etaRad_prod.comp (continuous_snd.prodMk continuous_const))
  refine ((c.integrable.norm.const_mul 4).mul_prod
    (c.integrable.norm.const_mul 4)).mono' hc.aestronglyMeasurable (.of_forall ?_)
  rintro ⟨q, q'⟩; rw [norm_mul, norm_mul, norm_mul]
  calc ‖c q‖ * ‖c q'‖ * ‖etaRad q x‖ * ‖etaRad q' x‖
      = (‖etaRad q x‖ * ‖c q‖) * (‖etaRad q' x‖ * ‖c q'‖) := by ring
    _ ≤ 4 * ‖c q‖ * (4 * ‖c q'‖) := by
        gcongr <;> [exact norm_etaRad_le_four q x; exact norm_etaRad_le_four q' x]

/-- Schwartz-space continuum reduction `(4.1) -> -(4 / 3) + (4.5)` via Fubini's theorem. -/
theorem field_lagrangian_expansion_cont_eq (cs csDot : ℝ)
    (c_rad c_rad_dot : SchwartzMap ℝ ℂ) :
    -(phi4StaticEnergy kink : ℂ) +
      (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) +
      (Real.pi : ℂ) * (∫ q : ℝ,
        (c_rad_dot q * c_rad_dot (-q) - (omegaRad q ^ 2 : ℂ) * c_rad q * c_rad (-q))) -
      (∫ x : ℝ, (2 * (kink x : ℂ) * (cs : ℂ) ^ 3 * (etaShape x : ℂ) ^ 3 +
        6 * (kink x : ℂ) * (cs : ℂ) ^ 2 * (etaShape x : ℂ) ^ 2 *
          radiationField (c_rad : ℝ → ℂ) x)) -
      (∫ x : ℝ, 6 * (kink x : ℂ) * (cs : ℂ) * (etaShape x : ℂ) *
        (∫ q : ℝ, ∫ q' : ℝ, c_rad q * c_rad q' * etaRad q x * etaRad q' x)) =
      -(4 / 3 : ℂ) +
        shapeRadiationLagrangianCont cs csDot (c_rad : ℝ → ℂ) (c_rad_dot : ℝ → ℂ) := by
  let F1 : ℝ × ℝ → ℂ := fun p ↦
    (kink p.1 : ℂ) * (etaShape p.1 : ℂ) ^ 2 * (c_rad p.2 * etaRad p.2 p.1)
  have hF1_cont : Continuous F1 :=
    ((continuous_kink_C.comp continuous_fst).mul
      ((continuous_etaShape_C.comp continuous_fst).pow 2)).mul
      ((c_rad.continuous.comp continuous_snd).mul
        (continuous_etaRad_prod.comp (continuous_snd.prodMk continuous_fst)))
  have hF1_int : Integrable F1 (volume.prod volume) := by
    refine ((integrable_sech.const_mul (Real.sqrt (3 / 2) ^ 2)).mul_prod
      (c_rad.integrable.norm.const_mul 4)).mono' hF1_cont.aestronglyMeasurable (.of_forall ?_)
    rintro ⟨x, q⟩; dsimp only [F1]; rw [norm_mul]
    have hq : ‖c_rad q * etaRad q x‖ ≤ 4 * ‖c_rad q‖ := by
      rw [norm_mul, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (norm_etaRad_le_four q x) (norm_nonneg _)
    exact mul_le_mul (norm_kink_etaShape_pow_le 2 (by decide) x) hq (norm_nonneg _)
      (mul_nonneg (by positivity) (Real.sech_pos x).le)
  have hF1_eval : (∫ x : ℝ, (kink x : ℂ) * (etaShape x : ℂ) ^ 2 *
        radiationField (c_rad : ℝ → ℂ) x) =
      -(1 / 6 : ℂ) * ∫ q : ℝ, couplingFS q * c_rad q := by
    calc (∫ x : ℝ, (kink x : ℂ) * (etaShape x : ℂ) ^ 2 * radiationField (c_rad : ℝ → ℂ) x)
        = ∫ x : ℝ, ∫ q : ℝ, F1 (x, q) := integral_congr_ae (.of_forall fun x ↦ by
            dsimp only [F1]; rw [radiationField_apply, integral_const_mul])
      _ = ∫ q : ℝ, ∫ x : ℝ, F1 (x, q) :=
            MeasureTheory.integral_integral_swap (f := fun x q ↦ F1 (x, q)) hF1_int
      _ = ∫ q : ℝ, -(1 / 6 : ℂ) * (couplingFS q * c_rad q) :=
            integral_congr_ae (.of_forall fun q ↦ by
              dsimp only [F1]
              simp_rw [show ∀ x : ℝ, (kink x : ℂ) * (etaShape x : ℂ) ^ 2 *
                  (c_rad q * etaRad q x) =
                c_rad q * ((kink x : ℂ) * (etaShape x : ℂ) ^ 2 * etaRad q x) from fun x ↦ by ring]
              rw [integral_const_mul, integral_kink_mul_etaShape_sq_mul_etaRad_eq_couplingFS q]
              ring)
      _ = -(1 / 6 : ℂ) * ∫ q : ℝ, couplingFS q * c_rad q := integral_const_mul _ _
  have hF1_x_int : Integrable (fun x : ℝ ↦
      (kink x : ℂ) * (etaShape x : ℂ) ^ 2 * radiationField (c_rad : ℝ → ℂ) x) :=
    hF1_int.integral_prod_left.congr (.of_forall fun x ↦ by
      dsimp only [F1]; rw [radiationField_apply, integral_const_mul])
  have hI1 : (∫ x : ℝ, (2 * (kink x : ℂ) * (cs : ℂ) ^ 3 * (etaShape x : ℂ) ^ 3 +
        6 * (kink x : ℂ) * (cs : ℂ) ^ 2 * (etaShape x : ℂ) ^ 2 *
          radiationField (c_rad : ℝ → ℂ) x)) =
      ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 -
        (cs : ℂ) ^ 2 * ∫ q : ℝ, couplingFS q * c_rad q := by
    rw [show (fun x : ℝ ↦ 2 * (kink x : ℂ) * (cs : ℂ) ^ 3 * (etaShape x : ℂ) ^ 3 +
          6 * (kink x : ℂ) * (cs : ℂ) ^ 2 * (etaShape x : ℂ) ^ 2 *
            radiationField (c_rad : ℝ → ℂ) x) =
        fun x : ℝ ↦ (2 * (cs : ℂ) ^ 3) * ((kink x : ℂ) * (etaShape x : ℂ) ^ 3) +
          (6 * (cs : ℂ) ^ 2) *
            ((kink x : ℂ) * (etaShape x : ℂ) ^ 2 * radiationField (c_rad : ℝ → ℂ) x) from
        funext fun x ↦ by ring,
      integral_add (integrable_kink_etaShape_cube_C.const_mul _) (hF1_x_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_kink_etaShape_cube_complex, hF1_eval]
    push_cast; ring
  let G : ℝ × (ℝ × ℝ) → ℂ := fun xp ↦
    (kink xp.1 : ℂ) * (etaShape xp.1 : ℂ) *
      (c_rad xp.2.1 * c_rad xp.2.2 * etaRad xp.2.1 xp.1 * etaRad xp.2.2 xp.1)
  have hG_cont : Continuous G :=
    ((continuous_kink_C.comp continuous_fst).mul (continuous_etaShape_C.comp continuous_fst)).mul
      ((((c_rad.continuous.comp (continuous_fst.comp continuous_snd)).mul
          (c_rad.continuous.comp (continuous_snd.comp continuous_snd))).mul
        (continuous_etaRad_prod.comp
          ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).mul
        (continuous_etaRad_prod.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
  have hG_int : Integrable G (volume.prod (volume.prod volume)) := by
    refine ((integrable_sech.const_mul (Real.sqrt (3 / 2))).mul_prod
      ((c_rad.integrable.norm.const_mul 4).mul_prod (c_rad.integrable.norm.const_mul 4))).mono'
      hG_cont.aestronglyMeasurable (.of_forall ?_)
    rintro ⟨x, ⟨q, q'⟩⟩; dsimp only [G]
    have hk1 : ‖(kink x : ℂ) * (etaShape x : ℂ)‖ ≤ Real.sqrt (3 / 2) * sech x := by
      simpa using norm_kink_etaShape_pow_le 1 le_rfl x
    have hqq' : ‖c_rad q * c_rad q' * etaRad q x * etaRad q' x‖ ≤
        (4 * ‖c_rad q‖) * (4 * ‖c_rad q'‖) := by
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖c_rad q‖ * ‖c_rad q'‖ * ‖etaRad q x‖ * ‖etaRad q' x‖
          = (‖etaRad q x‖ * ‖c_rad q‖) * (‖etaRad q' x‖ * ‖c_rad q'‖) := by ring
        _ ≤ (4 * ‖c_rad q‖) * (4 * ‖c_rad q'‖) := by
            gcongr <;> [exact norm_etaRad_le_four q x; exact norm_etaRad_le_four q' x]
    rw [norm_mul]
    exact mul_le_mul hk1 hqq' (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sech_pos x).le)
  have hG_eval : (∫ x : ℝ, (kink x : ℂ) * (etaShape x : ℂ) *
        (∫ q : ℝ, ∫ q' : ℝ, c_rad q * c_rad q' * etaRad q x * etaRad q' x)) =
      -(1 / 6 : ℂ) * ∫ q : ℝ, ∫ q' : ℝ, (couplingFSQ q q' : ℂ) * c_rad q * c_rad q' := by
    have heq_in (x : ℝ) :
        (∫ q : ℝ, ∫ q' : ℝ, c_rad q * c_rad q' * etaRad q x * etaRad q' x) =
          ∫ p : ℝ × ℝ, c_rad p.1 * c_rad p.2 * etaRad p.1 x * etaRad p.2 x :=
      (MeasureTheory.integral_prod _ (integrable_schwartz_etaRad_prod c_rad x)).symm
    calc (∫ x : ℝ, (kink x : ℂ) * (etaShape x : ℂ) *
            (∫ q : ℝ, ∫ q' : ℝ, c_rad q * c_rad q' * etaRad q x * etaRad q' x))
        = ∫ x : ℝ, ∫ p : ℝ × ℝ, G (x, p) := integral_congr_ae (.of_forall fun x ↦ by
            dsimp only; rw [heq_in x, ← integral_const_mul])
      _ = ∫ p : ℝ × ℝ, ∫ x : ℝ, G (x, p) :=
            MeasureTheory.integral_integral_swap (f := fun x p ↦ G (x, p)) hG_int
      _ = ∫ q : ℝ, ∫ q' : ℝ, ∫ x : ℝ, G (x, (q, q')) :=
            MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ ∫ x : ℝ, G (x, p))
              hG_int.integral_prod_right
      _ = ∫ q : ℝ, ∫ q' : ℝ, -(1 / 6 : ℂ) * ((couplingFSQ q q' : ℂ) * c_rad q * c_rad q') := by
          refine integral_congr_ae (.of_forall fun q ↦ integral_congr_ae (.of_forall fun q' ↦ ?_))
          dsimp only [G]
          simp_rw [show ∀ x : ℝ, (kink x : ℂ) * (etaShape x : ℂ) *
              (c_rad q * c_rad q' * etaRad q x * etaRad q' x) =
            (c_rad q * c_rad q') * ((kink x : ℂ) * (etaShape x : ℂ) * etaRad q x * etaRad q' x)
            from fun x ↦ by ring]
          rw [integral_const_mul, integral_kink_mul_etaShape_mul_etaRad_mul_etaRad]; push_cast; ring
      _ = -(1 / 6 : ℂ) * ∫ q : ℝ, ∫ q' : ℝ, (couplingFSQ q q' : ℂ) * c_rad q * c_rad q' := by
          simp_rw [integral_const_mul]
  have hI2 : (∫ x : ℝ, 6 * (kink x : ℂ) * (cs : ℂ) * (etaShape x : ℂ) *
        (∫ q : ℝ, ∫ q' : ℝ, c_rad q * c_rad q' * etaRad q x * etaRad q' x)) =
      -((cs : ℂ) * ∫ q : ℝ, ∫ q' : ℝ, (couplingFSQ q q' : ℂ) * c_rad q * c_rad q') := by
    rw [show (fun x : ℝ ↦ 6 * (kink x : ℂ) * (cs : ℂ) * (etaShape x : ℂ) *
          (∫ q : ℝ, ∫ q' : ℝ, c_rad q * c_rad q' * etaRad q x * etaRad q' x)) =
        fun x : ℝ ↦ (6 * (cs : ℂ)) * ((kink x : ℂ) * (etaShape x : ℂ) *
          (∫ q : ℝ, ∫ q' : ℝ, c_rad q * c_rad q' * etaRad q x * etaRad q' x)) from
        funext fun x ↦ by ring,
      integral_const_mul, hG_eval]; ring
  rw [phi4StaticEnergy_kink, hI1, hI2, shapeRadiationLagrangianCont_apply]; push_cast; ring

/-- Variant of `field_lagrangian_expansion_cont_eq` expressing the double continuum radiation
integral in `(4.1)` directly as `radiationField (c_rad : ℝ → ℂ) x ^ 2`. -/
theorem field_lagrangian_expansion_cont_of_radiationField_sq (cs csDot : ℝ)
    (c_rad c_rad_dot : SchwartzMap ℝ ℂ) :
    -(phi4StaticEnergy kink : ℂ) +
      (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) +
      (Real.pi : ℂ) * (∫ q : ℝ,
        (c_rad_dot q * c_rad_dot (-q) - (omegaRad q ^ 2 : ℂ) * c_rad q * c_rad (-q))) -
      (∫ x : ℝ, (2 * (kink x : ℂ) * (cs : ℂ) ^ 3 * (etaShape x : ℂ) ^ 3 +
        6 * (kink x : ℂ) * (cs : ℂ) ^ 2 * (etaShape x : ℂ) ^ 2 *
          radiationField (c_rad : ℝ → ℂ) x)) -
      (∫ x : ℝ, 6 * (kink x : ℂ) * (cs : ℂ) * (etaShape x : ℂ) *
        radiationField (c_rad : ℝ → ℂ) x ^ 2) =
      -(4 / 3 : ℂ) +
        shapeRadiationLagrangianCont cs csDot (c_rad : ℝ → ℂ) (c_rad_dot : ℝ → ℂ) := by
  have hsq (x : ℝ) : radiationField (c_rad : ℝ → ℂ) x ^ 2 =
      ∫ q : ℝ, ∫ q' : ℝ, c_rad q * c_rad q' * etaRad q x * etaRad q' x := by
    rw [sq, radiationField_apply, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun q' ↦ by ring)
  simp_rw [hsq]; exact field_lagrangian_expansion_cont_eq cs csDot c_rad c_rad_dot

/-- Shape-mode Euler–Lagrange residual `(4.7)` for `N` modes. -/
noncomputable def eulerLagrangeShapeResidual {N : ℕ} (cs csDdot : ℝ) (cq : Fin N → ℂ)
    (q w : Fin N → ℝ) : ℂ :=
  (csDdot : ℂ) + (omegaShape ^ 2 : ℂ) * (cs : ℂ) +
    ((9 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 2 -
    2 * (cs : ℂ) * ∑ i : Fin N, (w i : ℂ) * couplingFS (q i) * cq i -
    ∑ i : Fin N, ∑ j : Fin N, (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j
theorem eulerLagrangeShapeResidual_def {N : ℕ} :
    eulerLagrangeShapeResidual (N := N) = fun (cs csDdot : ℝ) (cq : Fin N → ℂ) (q w : Fin N → ℝ) ↦
  (csDdot : ℂ) + (omegaShape ^ 2 : ℂ) * (cs : ℂ) +
    ((9 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 2 -
    2 * (cs : ℂ) * ∑ i : Fin N, (w i : ℂ) * couplingFS (q i) * cq i -
    ∑ i : Fin N, ∑ j : Fin N,
      (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j := by rfl
@[simp] theorem eulerLagrangeShapeResidual_apply {N : ℕ} (cs csDdot : ℝ) (cq : Fin N → ℂ)
    (q w : Fin N → ℝ) : eulerLagrangeShapeResidual cs csDdot cq q w =
  (csDdot : ℂ) + (omegaShape ^ 2 : ℂ) * (cs : ℂ) +
    ((9 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 2 -
    2 * (cs : ℂ) * ∑ i : Fin N, (w i : ℂ) * couplingFS (q i) * cq i -
    ∑ i : Fin N, ∑ j : Fin N,
      (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j := by rfl

/-- Radiation-mode Euler–Lagrange residual `(4.6)` for mode `k`. -/
noncomputable def eulerLagrangeRadResidual {N : ℕ} (cs : ℝ) (cq cqDdot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) : ℂ :=
  cqDdot (σ k) + (omegaRad (q k) ^ 2 : ℂ) * cq (σ k) -
    (1 / (2 * (Real.pi : ℂ))) * couplingFS (q k) * (cs : ℂ) ^ 2 -
    (1 / (Real.pi : ℂ)) * (cs : ℂ) *
      ∑ j : Fin N, (w j : ℂ) * (couplingFSQ (q k) (q j) : ℂ) * cq j
theorem eulerLagrangeRadResidual_def {N : ℕ} :
    eulerLagrangeRadResidual (N := N) = fun (cs : ℝ) (cq cqDdot : Fin N → ℂ) (q w : Fin N → ℝ)
      (σ : Equiv.Perm (Fin N)) (k : Fin N) ↦
  cqDdot (σ k) + (omegaRad (q k) ^ 2 : ℂ) * cq (σ k) -
    (1 / (2 * (Real.pi : ℂ))) * couplingFS (q k) * (cs : ℂ) ^ 2 -
    (1 / (Real.pi : ℂ)) * (cs : ℂ) *
      ∑ j : Fin N, (w j : ℂ) * (couplingFSQ (q k) (q j) : ℂ) * cq j := by rfl
@[simp] theorem eulerLagrangeRadResidual_apply {N : ℕ} (cs : ℝ) (cq cqDdot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    eulerLagrangeRadResidual cs cq cqDdot q w σ k =
  cqDdot (σ k) + (omegaRad (q k) ^ 2 : ℂ) * cq (σ k) -
    (1 / (2 * (Real.pi : ℂ))) * couplingFS (q k) * (cs : ℂ) ^ 2 -
    (1 / (Real.pi : ℂ)) * (cs : ℂ) *
      ∑ j : Fin N, (w j : ℂ) * (couplingFSQ (q k) (q j) : ℂ) * cq j := by rfl

/-- Exact shape-mode variational derivatives of `shapeRadiationLagrangian`, yielding `(4.7)`. -/
theorem eulerLagrange_shape_variation {N : ℕ} (cs csDot csDdot : ℝ) (cq cqDot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    HasDerivAt (fun v : ℝ ↦ shapeRadiationLagrangian cs v cq cqDot q w σ) (csDot : ℂ) csDot ∧
    HasDerivAt (fun u : ℝ ↦ shapeRadiationLagrangian u csDot cq cqDot q w σ)
      ((csDdot : ℂ) - eulerLagrangeShapeResidual cs csDdot cq q w) cs := by
  have hpow (n : ℕ) (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ n) ((n : ℂ) * (x : ℂ) ^ (n - 1)) x := by
    simpa [Function.comp_def] using (hasDerivAt_pow n x).ofReal_comp
  have hid2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 cs := by
    simpa [Function.comp_def] using (hasDerivAt_id cs).ofReal_comp
  constructor
  · simp_rw [shapeRadiationLagrangian_apply]
    refine (((((((hpow 2 csDot).sub (hasDerivAt_const csDot _)).const_mul (1 / 2 : ℂ)).add
      (hasDerivAt_const csDot _)).sub (hasDerivAt_const csDot _)).add
      (hasDerivAt_const csDot _)).add (hasDerivAt_const csDot _)).congr_deriv (by simp)
  · simp_rw [shapeRadiationLagrangian_apply]
    refine (((((((hasDerivAt_const cs _).sub ((hpow 2 cs).const_mul _)).const_mul (1 / 2 : ℂ)).add
      (hasDerivAt_const cs _)).sub ((hpow 3 cs).const_mul _)).add
      ((hpow 2 cs).mul_const _)).add (hid2.mul_const _)).congr_deriv ?_
    rw [eulerLagrangeShapeResidual_apply]; simp; ring

/-- Exact radiation-mode variational derivatives of `shapeRadiationLagrangian` under a symmetric
`N`-mode discretization, yielding `(4.6)`. -/
theorem eulerLagrange_rad_variation {N : ℕ} (cs csDot : ℝ) (cq cqDot cqDdot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, σ (σ i) = i)
    (hq : ∀ i, q (σ i) = -q i) (hw : ∀ i, w (σ i) = w i) (k : Fin N) :
    let e : Fin N → ℂ := fun i ↦ if i = k then 1 else 0
    HasDerivAt (fun v : ℂ ↦ shapeRadiationLagrangian cs csDot cq (fun i ↦ cqDot i + v * e i) q w σ)
      (2 * (Real.pi : ℂ) * (w k : ℂ) * cqDot (σ k)) 0 ∧
    HasDerivAt (fun u : ℂ ↦ shapeRadiationLagrangian cs csDot (fun i ↦ cq i + u * e i) cqDot q w σ)
      (2 * (Real.pi : ℂ) * (w k : ℂ) *
        (cqDdot (σ k) - eulerLagrangeRadResidual cs cq cqDdot q w σ k)) 0 := by
  intro e
  have heσ (i : Fin N) : e (σ i) = if i = σ k then 1 else 0 := by
    dsimp only [e]; by_cases h : σ i = k
    · simp [show i = σ k by rw [← h, hσ], hσ]
    · simp [h, show i ≠ σ k from fun h' ↦ h (by rw [h', hσ])]
  have hbilin (a x : Fin N → ℂ) (ha : ∀ i, a (σ i) = a i) (z : ℂ) :
      (∑ i : Fin N, a i * (x i + z * e i) * (x (σ i) + z * e (σ i))) =
        (∑ i : Fin N, a i * x i * x (σ i)) + (2 * a k * x (σ k)) * z +
          (∑ i : Fin N, a i * e i * e (σ i)) * z ^ 2 := by
    simp_rw [show ∀ i, a i * (x i + z * e i) * (x (σ i) + z * e (σ i)) =
      a i * x i * x (σ i) + (a i * e i * x (σ i) + a i * x i * e (σ i)) * z +
        (a i * e i * e (σ i)) * z ^ 2 from fun i ↦ by ring,
      Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 2; congr 1; rw [Finset.sum_add_distrib]
    have s1 : (∑ i : Fin N, a i * e i * x (σ i)) = a k * x (σ k) := by simp [e]
    have s2 : (∑ i : Fin N, a i * x i * e (σ i)) = a k * x (σ k) := by simp_rw [heσ]; simp [ha k]
    rw [s1, s2]; ring
  have hsplit (x y : Fin N → ℂ) : (∑ i : Fin N, (w i : ℂ) *
      (x i * x (σ i) - (omegaRad (q i) ^ 2 : ℂ) * y i * y (σ i))) =
      (∑ i : Fin N, (w i : ℂ) * x i * x (σ i)) -
      (∑ i : Fin N, ((w i : ℂ) * (omegaRad (q i) ^ 2 : ℂ)) * y i * y (σ i)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpoly_d (c₀ c₁ c₂ : ℂ) : HasDerivAt (fun z : ℂ ↦ c₀ + c₁ * z + c₂ * z ^ 2) c₁ 0 :=
    (((hasDerivAt_const (0 : ℂ) c₀).add ((hasDerivAt_id (0 : ℂ)).const_mul c₁)).add
      ((hasDerivAt_pow 2 (0 : ℂ)).const_mul c₂)).congr_deriv (by simp)
  constructor
  · rw [show (fun v : ℂ ↦
          shapeRadiationLagrangian cs csDot cq (fun i ↦ cqDot i + v * e i) q w σ) =
        fun v : ℂ ↦ shapeRadiationLagrangian cs csDot cq cqDot q w σ +
          (2 * (Real.pi : ℂ) * (w k : ℂ) * cqDot (σ k)) * v +
          ((Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) * e i * e (σ i)) * v ^ 2 from funext fun v ↦ by
      simp only [shapeRadiationLagrangian_apply]
      rw [hsplit (fun i ↦ cqDot i + v * e i) cq, hsplit cqDot cq,
        hbilin (fun i ↦ (w i : ℂ)) cqDot (fun i ↦ by rw [hw i]) v]; ring]
    exact hpoly_d _ _ _
  · let K (i j : Fin N) : ℂ := (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ)
    rw [show (fun u : ℂ ↦
          shapeRadiationLagrangian cs csDot (fun i ↦ cq i + u * e i) cqDot q w σ) =
        fun u : ℂ ↦ shapeRadiationLagrangian cs csDot cq cqDot q w σ +
          (2 * (Real.pi : ℂ) * (w k : ℂ) *
            (cqDdot (σ k) - eulerLagrangeRadResidual cs cq cqDdot q w σ k)) * u +
          (-(Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) * (omegaRad (q i) ^ 2 : ℂ) * e i * e (σ i) +
            (cs : ℂ) * ∑ i : Fin N, ∑ j : Fin N, K i j * e i * e j) * u ^ 2 from
        funext fun u ↦ by
          simp only [shapeRadiationLagrangian_apply, eulerLagrangeRadResidual_apply]
          have hlin : (∑ i : Fin N, (w i : ℂ) * couplingFS (q i) * (cq i + u * e i)) =
              (∑ i : Fin N, (w i : ℂ) * couplingFS (q i) * cq i) +
                ((w k : ℂ) * couplingFS (q k)) * u := by
            simp_rw [show ∀ i, (w i : ℂ) * couplingFS (q i) * (cq i + u * e i) =
              (w i : ℂ) * couplingFS (q i) * cq i + ((w i : ℂ) * couplingFS (q i) * e i) * u from
              fun i ↦ by ring, Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1; simp [e]
          have hdbl : (∑ i : Fin N, ∑ j : Fin N, K i j * (cq i + u * e i) * (cq j + u * e j)) =
              (∑ i : Fin N, ∑ j : Fin N, K i j * cq i * cq j) + (2 * (w k : ℂ) *
                ∑ j : Fin N, (w j : ℂ) * (couplingFSQ (q k) (q j) : ℂ) * cq j) * u +
              (∑ i : Fin N, ∑ j : Fin N, K i j * e i * e j) * u ^ 2 := by
            simp_rw [show ∀ i j, K i j * (cq i + u * e i) * (cq j + u * e j) =
              K i j * cq i * cq j + (K i j * e i * cq j + K i j * cq i * e j) * u +
                (K i j * e i * e j) * u ^ 2 from fun i j ↦ by ring,
              Finset.sum_add_distrib, ← Finset.sum_mul]
            congr 2; congr 1; simp_rw [Finset.sum_add_distrib]
            have s1 : (∑ i : Fin N, ∑ j : Fin N, K i j * e i * cq j) =
                (w k : ℂ) * ∑ j : Fin N, (w j : ℂ) * (couplingFSQ (q k) (q j) : ℂ) * cq j := by
              rw [Finset.mul_sum]; simp [e, K, mul_assoc]
            have s2 : (∑ i : Fin N, ∑ j : Fin N, K i j * cq i * e j) =
                (w k : ℂ) * ∑ j : Fin N, (w j : ℂ) * (couplingFSQ (q k) (q j) : ℂ) * cq j := by
              simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [K]; rw [couplingFSQ_symm]; ring
            rw [s1, s2]; ring
          have ha (i : Fin N) : (w (σ i) : ℂ) * (omegaRad (q (σ i)) ^ 2 : ℂ) =
              (w i : ℂ) * (omegaRad (q i) ^ 2 : ℂ) := by rw [hw i, hq i, omegaRad_neg]
          have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          change _ = _; rw [hsplit cqDot (fun i ↦ cq i + u * e i), hsplit cqDot cq,
            hbilin _ cq ha u, hlin]; dsimp only [K] at hdbl ⊢; rw [hdbl]; field_simp [hpi]; ring]
    exact hpoly_d _ _ _

/-! ## Section 3: Monochromatic Radiation, Mathieu Instability, and Excitation `(4.9)–(4.18)` -/

/-- Zero initial conditions `(4.11)` for `c_s`: `c_s(0) = 0, c_s'(0) = 0`. -/
def IsMonochromaticShapeIC (cs : ℝ → ℝ) : Prop := cs 0 = 0 ∧ deriv cs 0 = 0
theorem IsMonochromaticShapeIC_def :
    IsMonochromaticShapeIC = fun (cs : ℝ → ℝ) ↦ cs 0 = 0 ∧ deriv cs 0 = 0 := by rfl
@[simp] theorem isMonochromaticShapeIC_iff (cs : ℝ → ℝ) :
    IsMonochromaticShapeIC cs ↔ cs 0 = 0 ∧ deriv cs 0 = 0 := by rfl

/-- Monochromatic radiation initial conditions `(4.12)–(4.14)` (`\label{in_rad_2}`–
`\label{in_rad_4}`): zero outside `{q₀, -q₀}`, `c_{±q₀}(0) = A`, `c'_{±q₀}(0) = ±i A ω_{±q₀}`. -/
def IsMonochromaticRadModeIC (A q₀ : ℝ) (c_rad : ℝ → ℝ → ℂ) : Prop :=
  (∀ q : ℝ, q ≠ q₀ → q ≠ -q₀ → c_rad 0 q = 0 ∧ deriv (fun t ↦ c_rad t q) 0 = 0) ∧
    (c_rad 0 q₀ = (A : ℂ) ∧
      deriv (fun t ↦ c_rad t q₀) 0 = Complex.I * (A : ℂ) * (omegaRad q₀ : ℂ)) ∧
    (c_rad 0 (-q₀) = (A : ℂ) ∧
      deriv (fun t ↦ c_rad t (-q₀)) 0 = -(Complex.I * (A : ℂ) * (omegaRad (-q₀) : ℂ)))
theorem IsMonochromaticRadModeIC_def :
    IsMonochromaticRadModeIC = fun (A q₀ : ℝ) (c_rad : ℝ → ℝ → ℂ) ↦
  (∀ q : ℝ, q ≠ q₀ → q ≠ -q₀ → c_rad 0 q = 0 ∧ deriv (fun t ↦ c_rad t q) 0 = 0) ∧
    (c_rad 0 q₀ = (A : ℂ) ∧
      deriv (fun t ↦ c_rad t q₀) 0 = Complex.I * (A : ℂ) * (omegaRad q₀ : ℂ)) ∧
    (c_rad 0 (-q₀) = (A : ℂ) ∧
      deriv (fun t ↦ c_rad t (-q₀)) 0 = -(Complex.I * (A : ℂ) * (omegaRad (-q₀) : ℂ))) := by rfl
@[simp] theorem isMonochromaticRadModeIC_iff (A q₀ : ℝ) (c_rad : ℝ → ℝ → ℂ) :
    IsMonochromaticRadModeIC A q₀ c_rad ↔
  (∀ q : ℝ, q ≠ q₀ → q ≠ -q₀ → c_rad 0 q = 0 ∧ deriv (fun t ↦ c_rad t q) 0 = 0) ∧
    (c_rad 0 q₀ = (A : ℂ) ∧
      deriv (fun t ↦ c_rad t q₀) 0 = Complex.I * (A : ℂ) * (omegaRad q₀ : ℂ)) ∧
    (c_rad 0 (-q₀) = (A : ℂ) ∧
      deriv (fun t ↦ c_rad t (-q₀)) 0 = -(Complex.I * (A : ℂ) * (omegaRad (-q₀) : ℂ))) := by rfl

/-- Pointwise linear monochromatic radiation mode coefficient solving `(4.12)–(4.14)` for
`q₀ ≠ 0`. -/
noncomputable def monochromaticRadMode (A q₀ t q : ℝ) : ℂ :=
  if q = q₀ then (A : ℂ) * Complex.exp (Complex.I * (omegaRad q : ℂ) * (t : ℂ))
  else if q = -q₀ then (A : ℂ) * Complex.exp (-(Complex.I * (omegaRad q : ℂ) * (t : ℂ)))
  else 0
theorem monochromaticRadMode_def : monochromaticRadMode = fun (A q₀ t q : ℝ) ↦
  if q = q₀ then (A : ℂ) * Complex.exp (Complex.I * (omegaRad q : ℂ) * (t : ℂ))
  else if q = -q₀ then (A : ℂ) * Complex.exp (-(Complex.I * (omegaRad q : ℂ) * (t : ℂ)))
  else 0 := by rfl
@[simp] theorem monochromaticRadMode_apply (A q₀ t q : ℝ) : monochromaticRadMode A q₀ t q =
  if q = q₀ then (A : ℂ) * Complex.exp (Complex.I * (omegaRad q : ℂ) * (t : ℂ))
  else if q = -q₀ then (A : ℂ) * Complex.exp (-(Complex.I * (omegaRad q : ℂ) * (t : ℂ)))
  else 0 := by rfl

private lemma hasDerivAt_cexp_mul (a z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * Complex.exp (z * (s : ℂ)))
      (a * z * Complex.exp (z * (t : ℂ))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul z
  exact (h.cexp.const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_cexp_neg_mul (a z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * Complex.exp (-(z * (s : ℂ))))
      (-(a * z) * Complex.exp (-(z * (t : ℂ)))) t := by
  rw [show (fun s : ℝ ↦ a * Complex.exp (-(z * (s : ℂ)))) =
      fun s : ℝ ↦ a * Complex.exp ((-z) * (s : ℂ)) from funext fun s ↦ by congr 2; ring,
    show -(z * (t : ℂ)) = (-z) * (t : ℂ) by ring]
  exact (hasDerivAt_cexp_mul a (-z) t).congr_deriv (by ring)

/-- For `q₀ ≠ 0`, `monochromaticRadMode A q₀` satisfies the initial conditions `(4.12)–(4.14)`. -/
theorem isMonochromaticRadModeIC_monochromaticRadMode {A q₀ : ℝ} (hq₀ : q₀ ≠ 0) :
    IsMonochromaticRadModeIC A q₀ (monochromaticRadMode A q₀) := by
  have hneq : -q₀ ≠ q₀ := fun h ↦ hq₀ (by linarith)
  refine ⟨fun q h1 h2 ↦ ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [monochromaticRadMode_apply, h1, h2]
  · simp [monochromaticRadMode_apply]
  · simp_rw [show (fun t : ℝ ↦ monochromaticRadMode A q₀ t q₀) =
        fun t : ℝ ↦ (A : ℂ) * Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)) from
      funext fun t ↦ by simp [monochromaticRadMode_apply]]
    rw [(hasDerivAt_cexp_mul (A : ℂ) (Complex.I * (omegaRad q₀ : ℂ)) 0).deriv]; simp; ring
  · simp [monochromaticRadMode_apply, hneq]
  · simp_rw [show (fun t : ℝ ↦ monochromaticRadMode A q₀ t (-q₀)) =
        fun t : ℝ ↦ (A : ℂ) * Complex.exp (-(Complex.I * (omegaRad (-q₀) : ℂ) * (t : ℂ))) from
      funext fun t ↦ by simp [monochromaticRadMode_apply, hneq]]
    rw [(hasDerivAt_cexp_neg_mul (A : ℂ) (Complex.I * (omegaRad (-q₀) : ℂ)) 0).deriv]; simp; ring

/-- Pointwise linear harmonic oscillator ODE `c_q''(t) + ω_q^2 c_q(t) = 0` for
`monochromaticRadMode`. -/
theorem secondDeriv_monochromaticRadMode_ode (A q₀ t q : ℝ) :
    deriv (deriv (fun s ↦ monochromaticRadMode A q₀ s q)) t +
      (omegaRad q ^ 2 : ℂ) * monochromaticRadMode A q₀ t q = 0 := by
  by_cases h1 : q = q₀
  · subst h1
    have hd1 : deriv (fun s : ℝ ↦ monochromaticRadMode A q s q) = fun s : ℝ ↦
        (A : ℂ) * (Complex.I * (omegaRad q : ℂ)) *
          Complex.exp (Complex.I * (omegaRad q : ℂ) * (s : ℂ)) := funext fun s ↦ by
      simp only [monochromaticRadMode_apply, ↓reduceIte]
      exact (hasDerivAt_cexp_mul (A : ℂ) (Complex.I * (omegaRad q : ℂ)) s).deriv
    rw [hd1, (hasDerivAt_cexp_mul ((A : ℂ) * (Complex.I * (omegaRad q : ℂ)))
      (Complex.I * (omegaRad q : ℂ)) t).deriv]
    simp only [monochromaticRadMode_apply, ↓reduceIte]
    linear_combination (A : ℂ) * (omegaRad q : ℂ) ^ 2 *
      Complex.exp (Complex.I * (omegaRad q : ℂ) * (t : ℂ)) * Complex.I_sq
  · by_cases h2 : q = -q₀
    · subst h2
      have hd1 : deriv (fun s : ℝ ↦ monochromaticRadMode A q₀ s (-q₀)) = fun s : ℝ ↦
          -((A : ℂ) * (Complex.I * (omegaRad (-q₀) : ℂ))) *
            Complex.exp (-(Complex.I * (omegaRad (-q₀) : ℂ) * (s : ℂ))) := funext fun s ↦ by
        simp only [monochromaticRadMode_apply, h1, ↓reduceIte]
        exact (hasDerivAt_cexp_neg_mul (A : ℂ) (Complex.I * (omegaRad (-q₀) : ℂ)) s).deriv
      rw [hd1, (hasDerivAt_cexp_neg_mul (-((A : ℂ) * (Complex.I * (omegaRad (-q₀) : ℂ))))
        (Complex.I * (omegaRad (-q₀) : ℂ)) t).deriv]
      simp only [monochromaticRadMode_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ↓reduceIte]
      linear_combination (A : ℂ) * (omegaRad (-q₀) : ℂ) ^ 2 *
        Complex.exp (-(Complex.I * (omegaRad (-q₀) : ℂ) * (t : ℂ))) * Complex.I_sq
    · simp [monochromaticRadMode_apply, h1, h2]

/-- Hermitian reality symmetry `c_{-q}(t) = c_q^*(t)` of `monochromaticRadMode` for `q₀ ≠ 0`. -/
theorem monochromaticRadMode_neg_eq_conj {A q₀ t q : ℝ} (hq₀ : q₀ ≠ 0) :
    monochromaticRadMode A q₀ t (-q) = starRingEnd ℂ (monochromaticRadMode A q₀ t q) := by
  have hneq : -q₀ ≠ q₀ := fun h ↦ hq₀ (by linarith)
  by_cases h1 : q = q₀
  · subst h1
    simp only [monochromaticRadMode_apply, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h hneq),
      omegaRad_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; simp [mul_assoc]
  · by_cases h2 : q = -q₀
    · subst h2
      simp only [monochromaticRadMode_apply, neg_neg, ↓reduceIte,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1), omegaRad_neg, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj]
      congr 2; simp [mul_assoc]
    · have h1' : -q ≠ q₀ := fun h ↦ h2 (by linarith)
      have h2' : -q ≠ -q₀ := fun h ↦ h1 (by linarith)
      simp [monochromaticRadMode_apply, h1, h2, h1', h2']

/-- Tempered-distribution monochromatic radiation wave packet `(4.15)`:
`c_q(t) = A e^{i ω_{q₀} t} δ(q - q₀) + A e^{-i ω_{q₀} t} δ(q + q₀)`. -/
noncomputable def monochromaticRadDist (A q₀ t : ℝ) : TemperedDistribution ℝ ℂ :=
  ((A : ℂ) * Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) •
      TemperedDistribution.delta q₀ +
    ((A : ℂ) * Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)))) •
      TemperedDistribution.delta (-q₀)
theorem monochromaticRadDist_def : monochromaticRadDist = fun (A q₀ t : ℝ) ↦
  ((A : ℂ) * Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) •
      TemperedDistribution.delta q₀ +
    ((A : ℂ) * Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)))) •
      TemperedDistribution.delta (-q₀) := by rfl
@[simp] theorem monochromaticRadDist_apply (A q₀ t : ℝ) (f : SchwartzMap ℝ ℂ) :
    monochromaticRadDist A q₀ t f =
      (A : ℂ) * Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)) * f q₀ +
        (A : ℂ) * Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) * f (-q₀) := by
  simp only [monochromaticRadDist, add_apply, smul_apply, smul_eq_mul,
    TemperedDistribution.delta_apply, mul_assoc]
theorem monochromaticRadDist_zero (A q₀ : ℝ) (f : SchwartzMap ℝ ℂ) :
    monochromaticRadDist A q₀ 0 f = (A : ℂ) * f q₀ + (A : ℂ) * f (-q₀) := by simp
theorem hasDerivAt_monochromaticRadDist (A q₀ t : ℝ) (f : SchwartzMap ℝ ℂ) :
    HasDerivAt (fun s : ℝ ↦ monochromaticRadDist A q₀ s f)
      (Complex.I * (A : ℂ) * (omegaRad q₀ : ℂ) *
          Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)) * f q₀ -
        Complex.I * (A : ℂ) * (omegaRad q₀ : ℂ) *
          Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) * f (-q₀)) t := by
  simp_rw [monochromaticRadDist_apply]
  exact (((hasDerivAt_cexp_mul (A : ℂ) (Complex.I * (omegaRad q₀ : ℂ)) t).mul_const (f q₀)).add
    ((hasDerivAt_cexp_neg_mul (A : ℂ) (Complex.I * (omegaRad q₀ : ℂ)) t).mul_const
      (f (-q₀)))).congr_deriv (by ring)
theorem deriv_monochromaticRadDist_zero (A q₀ : ℝ) (f : SchwartzMap ℝ ℂ) :
    deriv (fun s : ℝ ↦ monochromaticRadDist A q₀ s f) 0 =
      Complex.I * (A : ℂ) * (omegaRad q₀ : ℂ) * f q₀ -
        Complex.I * (A : ℂ) * (omegaRad q₀ : ℂ) * f (-q₀) := by
  rw [(hasDerivAt_monochromaticRadDist A q₀ 0 f).deriv]; simp

/-- Distributional harmonic wave equation `∂_t^2 c(t) + ω_q^2 c(t) = 0` in `𝓢'(ℝ, ℂ)` for
`monochromaticRadDist`. -/
theorem secondDeriv_monochromaticRadDist_ode (A q₀ t : ℝ) (f : SchwartzMap ℝ ℂ) :
    deriv (deriv (fun s : ℝ ↦ monochromaticRadDist A q₀ s f)) t +
      TemperedDistribution.smulLeftCLM ℂ (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ))
        (monochromaticRadDist A q₀ t) f = 0 := by
  have hd1 : deriv (fun s : ℝ ↦ monochromaticRadDist A q₀ s f) = fun s : ℝ ↦
      ((A : ℂ) * (Complex.I * (omegaRad q₀ : ℂ)) * f q₀) *
          Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (s : ℂ)) +
        (-((A : ℂ) * (Complex.I * (omegaRad q₀ : ℂ)) * f (-q₀))) *
          Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (s : ℂ))) := funext fun s ↦ by
    rw [(hasDerivAt_monochromaticRadDist A q₀ s f).deriv]; ring
  have hd2 : HasDerivAt (deriv (fun s : ℝ ↦ monochromaticRadDist A q₀ s f))
      (-((omegaRad q₀ ^ 2 : ℝ) : ℂ) * monochromaticRadDist A q₀ t f) t := by
    rw [hd1]
    have h1 := hasDerivAt_cexp_mul ((A : ℂ) * (Complex.I * (omegaRad q₀ : ℂ)) * f q₀)
      (Complex.I * (omegaRad q₀ : ℂ)) t
    have h2 := hasDerivAt_cexp_neg_mul
      (-((A : ℂ) * (Complex.I * (omegaRad q₀ : ℂ)) * f (-q₀))) (Complex.I * (omegaRad q₀ : ℂ)) t
    refine (h1.add h2).congr_deriv ?_
    rw [monochromaticRadDist_apply]; push_cast
    linear_combination (A : ℂ) * (omegaRad q₀ : ℂ) ^ 2 *
      (Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)) * f q₀ +
        Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) * f (-q₀)) * Complex.I_sq
  rw [hd2.deriv, TemperedDistribution.smulLeftCLM_apply_apply]
  simp_rw [monochromaticRadDist_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_omegaRad_sq,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_omegaRad_sq, omegaRad_neg]
  push_cast; ring

/-- Real monochromatic distorted radiation profile `(4.16)` with physical
frequency `ω_{q₀}` (correcting the printed `ω₀` typo). -/
noncomputable def monochromaticRadiationProfile (A q₀ x t : ℝ) : ℝ :=
  A / Real.sqrt ((q₀ ^ 2 + 1) * (q₀ ^ 2 + 4)) *
    (6 * Real.tanh x * (Real.cos (omegaRad q₀ * t + q₀ * x) * Real.tanh x +
      q₀ * Real.sin (omegaRad q₀ * t + q₀ * x)) -
    2 * (1 + q₀ ^ 2) * Real.cos (omegaRad q₀ * t + q₀ * x))
theorem monochromaticRadiationProfile_def :
    monochromaticRadiationProfile = fun (A q₀ x t : ℝ) ↦
  A / Real.sqrt ((q₀ ^ 2 + 1) * (q₀ ^ 2 + 4)) *
    (6 * Real.tanh x * (Real.cos (omegaRad q₀ * t + q₀ * x) * Real.tanh x +
      q₀ * Real.sin (omegaRad q₀ * t + q₀ * x)) -
    2 * (1 + q₀ ^ 2) * Real.cos (omegaRad q₀ * t + q₀ * x)) := by rfl
@[simp] theorem monochromaticRadiationProfile_apply (A q₀ x t : ℝ) :
    monochromaticRadiationProfile A q₀ x t =
  A / Real.sqrt ((q₀ ^ 2 + 1) * (q₀ ^ 2 + 4)) *
    (6 * Real.tanh x * (Real.cos (omegaRad q₀ * t + q₀ * x) * Real.tanh x +
      q₀ * Real.sin (omegaRad q₀ * t + q₀ * x)) -
    2 * (1 + q₀ ^ 2) * Real.cos (omegaRad q₀ * t + q₀ * x)) := by rfl

/-- Exact trigonometric identity `(4.16)` for the monochromatic radiation
superposition `A e^{i ω_{q₀} t} η_{q₀}(x) + A e^{-i ω_{q₀} t} η_{-q₀}(x)`. -/
theorem monochromatic_radiation_eq (A q₀ x t : ℝ) :
    (A : ℂ) * Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)) * etaRad q₀ x +
      (A : ℂ) * Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) * etaRad (-q₀) x =
      (monochromaticRadiationProfile A q₀ x t : ℂ) := by
  set θ : ℝ := omegaRad q₀ * t + q₀ * x
  rw [etaRad_apply, etaRad_apply, monochromaticRadiationProfile_apply]
  have hp : Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (q₀ : ℂ) * (x : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [← Complex.exp_add, show Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ) +
      Complex.I * (q₀ : ℂ) * (x : ℂ) = (θ : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hm : Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) *
      Complex.exp (-(Complex.I * (q₀ : ℂ) * (x : ℂ))) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [← Complex.exp_add, show -(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)) +
      -(Complex.I * (q₀ : ℂ) * (x : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by
        dsimp only [θ]; push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  simp only [neg_sq, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  set s : ℂ := (Real.sqrt ((q₀ ^ 2 + 1) * (q₀ ^ 2 + 4)) : ℂ)
  rw [show Complex.exp (Complex.I * -(q₀ : ℂ) * (x : ℂ)) =
      Complex.exp (-(Complex.I * (q₀ : ℂ) * (x : ℂ))) by congr 1; ring]
  calc _ = (A : ℂ) / s * (((3 * (Real.tanh x : ℂ) ^ 2 - (q₀ : ℂ) ^ 2 - 1) -
            3 * Complex.I * (q₀ : ℂ) * (Real.tanh x : ℂ)) *
            (Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (q₀ : ℂ) * (x : ℂ))) +
          ((3 * (Real.tanh x : ℂ) ^ 2 - (q₀ : ℂ) ^ 2 - 1) +
            3 * Complex.I * (q₀ : ℂ) * (Real.tanh x : ℂ)) *
            (Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) *
              Complex.exp (-(Complex.I * (q₀ : ℂ) * (x : ℂ))))) := by ring
    _ = _ := by
      rw [hp, hm]; dsimp only [θ]
      linear_combination -6 * (A : ℂ) / s * (q₀ : ℂ) * (Real.tanh x : ℂ) *
        (Real.sin (omegaRad q₀ * t + q₀ * x) : ℂ) * Complex.I_sq

/-- Pairing the Dirac delta ansatz `(4.15)` with `etaRad · x` evaluates directly to `(4.16)`. -/
theorem integral_dirac_monochromatic_eq (A q₀ x t : ℝ) :
    (A : ℂ) * Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)) *
        (∫ q : ℝ, etaRad q x ∂Measure.dirac q₀) +
      (A : ℂ) * Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) *
        (∫ q : ℝ, etaRad q x ∂Measure.dirac (-q₀)) =
      (monochromaticRadiationProfile A q₀ x t : ℂ) := by
  rw [MeasureTheory.integral_dirac (fun q ↦ etaRad q x) q₀,
    MeasureTheory.integral_dirac (fun q ↦ etaRad q x) (-q₀)]
  exact monochromatic_radiation_eq A q₀ x t

/-- Counterexample showing that the literal `(4.16)` print using `ω₀ = 0` disagrees with the
monochromatic radiation superposition at `A = 1, q₀ = 1, x = 0, t = π / (2 ω₁)`. -/
theorem monochromatic_radiation_literal_omegaZero_ne :
    (1 : ℂ) * Complex.exp (Complex.I * (omegaRad 1 : ℂ) *
          ((Real.pi / (2 * omegaRad 1) : ℝ) : ℂ)) * etaRad 1 0 +
      (1 : ℂ) * Complex.exp (-(Complex.I * (omegaRad 1 : ℂ) *
          ((Real.pi / (2 * omegaRad 1) : ℝ) : ℂ))) * etaRad (-1) 0 ≠
      ((1 / Real.sqrt ((1 ^ 2 + 1) * (1 ^ 2 + 4)) *
        (6 * Real.tanh 0 * (Real.cos (omegaZero * (Real.pi / (2 * omegaRad 1)) + 1 * 0) *
          Real.tanh 0 + 1 * Real.sin (omegaZero * (Real.pi / (2 * omegaRad 1)) + 1 * 0)) -
        2 * (1 + 1 ^ 2) *
          Real.cos (omegaZero * (Real.pi / (2 * omegaRad 1)) + 1 * 0)) : ℝ) : ℂ) := by
  have hlhs := monochromatic_radiation_eq 1 1 0 (Real.pi / (2 * omegaRad 1))
  simp only [Complex.ofReal_one] at hlhs
  rw [hlhs, monochromaticRadiationProfile_apply, show omegaRad 1 * (Real.pi / (2 * omegaRad 1)) +
      1 * 0 = Real.pi / 2 by have hw := (omegaRad_pos 1).ne'; field_simp [hw]; ring,
    Real.cos_pi_div_two, Real.tanh_zero, omegaZero_def]
  simp only [mul_zero, zero_mul, add_zero, Real.cos_zero, sub_zero, zero_sub, Complex.ofReal_zero]
  intro h
  have hr : (0 : ℝ) = 1 / Real.sqrt ((1 ^ 2 + 1) * (1 ^ 2 + 4)) * -(2 * (1 + 1 ^ 2)) := by
    exact_mod_cast h
  have h1 : 0 < 1 / Real.sqrt ((1 ^ 2 + 1) * (1 ^ 2 + 4)) := by positivity
  linarith

/-- Mathieu parametric modulation amplitude `f(q₀)` from `(4.9)–(4.10)`,
extended continuously by `0` at `q₀ = 0`. -/
noncomputable def mathieuModulation (q₀ A : ℝ) : ℝ :=
  if q₀ = 0 then 0
  else -(3 * Real.pi * A / 4) * q₀ ^ 2 * (q₀ ^ 2 - 2) / Real.sinh (Real.pi * q₀ / 2) *
    Real.sqrt ((q₀ ^ 2 + 4) / (q₀ ^ 2 + 1))
theorem mathieuModulation_def : mathieuModulation = fun (q₀ A : ℝ) ↦
    if q₀ = 0 then 0
    else -(3 * Real.pi * A / 4) * q₀ ^ 2 * (q₀ ^ 2 - 2) / Real.sinh (Real.pi * q₀ / 2) *
      Real.sqrt ((q₀ ^ 2 + 4) / (q₀ ^ 2 + 1)) := by rfl
@[simp] theorem mathieuModulation_apply (q₀ A : ℝ) : mathieuModulation q₀ A =
    if q₀ = 0 then 0
    else -(3 * Real.pi * A / 4) * q₀ ^ 2 * (q₀ ^ 2 - 2) / Real.sinh (Real.pi * q₀ / 2) *
      Real.sqrt ((q₀ ^ 2 + 4) / (q₀ ^ 2 + 1)) := by rfl
theorem mathieuModulation_apply_of_ne_zero {q₀ : ℝ} (hq₀ : q₀ ≠ 0) (A : ℝ) :
    mathieuModulation q₀ A =
    -(3 * Real.pi * A / 4) * q₀ ^ 2 * (q₀ ^ 2 - 2) / Real.sinh (Real.pi * q₀ / 2) *
      Real.sqrt ((q₀ ^ 2 + 4) / (q₀ ^ 2 + 1)) := by
  rw [mathieuModulation_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hq₀
theorem mathieuModulation_zero (A : ℝ) : mathieuModulation 0 A = 0 := by simp

/-- Exact Mathieu reduction `(4.9)–(4.10)`: substituting `c_{±q₀}(t) = A e^{±i ω_{q₀} t}` into
the `f_s`-coupling of `(4.7)` yields `f(q₀) sin(ω_{q₀} t)`. -/
theorem mathieu_coupling_reduction (q₀ A t : ℝ) (hq₀ : q₀ ≠ 0) :
    -2 * (couplingFS q₀ * ((A : ℂ) * Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) +
      couplingFS (-q₀) * ((A : ℂ) * Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))))) =
      ((mathieuModulation q₀ A * Real.sin (omegaRad q₀ * t) : ℝ) : ℂ) := by
  have hsin : Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)) -
      Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) =
      2 * Complex.I * (Real.sin (omegaRad q₀ * t) : ℂ) := by
    rw [show Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ) = ((omegaRad q₀ * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, show -(((omegaRad q₀ * t : ℝ) : ℂ) * Complex.I) =
      ((-(omegaRad q₀ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [couplingFS_neg, show -2 * (couplingFS q₀ * ((A : ℂ) *
        Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))) +
      -couplingFS q₀ * ((A : ℂ) * Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ))))) =
      -2 * (A : ℂ) * couplingFS q₀ * (2 * Complex.I * (Real.sin (omegaRad q₀ * t) : ℂ)) by
        rw [← hsin]; ring, couplingFS_apply_of_ne_zero hq₀, mathieuModulation_apply_of_ne_zero hq₀]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination 3 * (Real.pi : ℂ) * (A : ℂ) / 4 *
    (Real.sqrt ((q₀ ^ 2 + 4) / (q₀ ^ 2 + 1)) : ℂ) *
    ((q₀ : ℂ) ^ 2 * ((q₀ : ℂ) ^ 2 - 2) / (Real.sinh (Real.pi * q₀ / 2) : ℂ)) *
    (Real.sin (omegaRad q₀ * t) : ℂ) * Complex.I_sq

/-- Principal Mathieu parametric resonance (`k = 1`): `ω_s / ω_{q₀} = 1 / 2 ↔ q₀^2 = 8`. -/
theorem principal_parametric_resonance_iff (q₀ : ℝ) :
    omegaShape / omegaRad q₀ = 1 / 2 ↔ q₀ ^ 2 = 8 := by
  rw [div_eq_iff (omegaRad_pos q₀).ne']; constructor
  · intro h; have hsq := congrArg (· ^ 2) h
    rw [omegaShape_sq, mul_pow, omegaRad_sq] at hsq; linarith
  · intro h
    rw [show omegaRad q₀ = 2 * omegaShape by
      rw [omegaRad_apply, omegaShape_def, h, show (8 : ℝ) + 4 = (2 * Real.sqrt 3) ^ 2 by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)], Real.sqrt_sq (by positivity)]]; ring

/-- General `k`-th Mathieu parametric instability band condition (`k ≠ 0`):
`ω_s / ω_{q₀} = k / 2 ↔ q₀^2 = 12 / k^2 - 4`. -/
theorem parametric_resonance_band_iff {k : ℕ} (hk : k ≠ 0) (q₀ : ℝ) :
    omegaShape / omegaRad q₀ = (k : ℝ) / 2 ↔ q₀ ^ 2 = 12 / (k : ℝ) ^ 2 - 4 := by
  have hk2_ne : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk)
  rw [div_eq_iff (omegaRad_pos q₀).ne']; constructor
  · intro h; have hsq := congrArg (· ^ 2) h
    rw [omegaShape_sq, mul_pow, div_pow, omegaRad_sq] at hsq
    field_simp [hk2_ne] at hsq ⊢; linarith
  · intro h
    have hsq : ((k : ℝ) / 2 * omegaRad q₀) ^ 2 = omegaShape ^ 2 := by
      rw [mul_pow, div_pow, omegaRad_sq, omegaShape_sq, h]; field_simp [hk2_ne]; ring
    exact ((sq_eq_sq₀ omegaShape_pos.le (mul_nonneg (by positivity) (omegaRad_pos q₀).le)).mp
      hsq.symm)

/-- Among all positive integers `k ≥ 1`, only `k = 1` lies in the real radiation continuum:
`0 ≤ 12 / k^2 - 4 ↔ k = 1`. -/
theorem parametric_resonance_band_nonneg_iff {k : ℕ} (hk : k ≠ 0) :
    0 ≤ 12 / (k : ℝ) ^ 2 - 4 ↔ k = 1 := by
  have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
  constructor
  · intro h
    have h1 : 4 * (k : ℝ) ^ 2 ≤ 12 := (le_div_iff₀ hk2_pos).mp (by linarith)
    have hk_le_R : (k : ℝ) ^ 2 ≤ 3 := by linarith
    have hk_le : k ^ 2 ≤ 3 := by exact_mod_cast (by simpa using hk_le_R : ((k ^ 2 : ℕ) : ℝ) ≤ 3)
    rcases Nat.lt_trichotomy k 1 with hlt | rfl | hgt
    · exact False.elim (hk (Nat.lt_one_iff.mp hlt))
    · rfl
    · have : 4 ≤ k ^ 2 := by nlinarith
      omega
  · rintro rfl; norm_num

/-- Non-resonant excitation prefactor `Ω(q₀)` from `(4.18)`. -/
noncomputable def omegaExcitation (q₀ : ℝ) : ℝ :=
  -(3 * Real.sqrt (3 / 2) * Real.pi * (8 * q₀ ^ 4 + 34 * q₀ ^ 2 + 17)) /
    (4 * (q₀ ^ 4 + 5 * q₀ ^ 2 + 4))
theorem omegaExcitation_def : omegaExcitation = fun (q₀ : ℝ) ↦
  -(3 * Real.sqrt (3 / 2) * Real.pi * (8 * q₀ ^ 4 + 34 * q₀ ^ 2 + 17)) /
    (4 * (q₀ ^ 4 + 5 * q₀ ^ 2 + 4)) := by rfl
@[simp] theorem omegaExcitation_apply (q₀ : ℝ) : omegaExcitation q₀ =
  -(3 * Real.sqrt (3 / 2) * Real.pi * (8 * q₀ ^ 4 + 34 * q₀ ^ 2 + 17)) /
    (4 * (q₀ ^ 4 + 5 * q₀ ^ 2 + 4)) := by rfl

/-- Approximate non-resonant shape-mode excitation `(4.17)`. -/
noncomputable def shapeExcitationApprox (A q₀ t : ℝ) : ℝ :=
  A ^ 2 * omegaExcitation q₀ *
    (1 / omegaShape ^ 2 +
      (4 * omegaRad q₀ ^ 2 - (sech (Real.pi * q₀) + 1) * omegaShape ^ 2) *
        Real.cos (omegaShape * t) / (omegaShape ^ 2 * (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2)) +
      sech (Real.pi * q₀) * Real.cos (2 * omegaRad q₀ * t) /
        (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2))
theorem shapeExcitationApprox_def : shapeExcitationApprox = fun (A q₀ t : ℝ) ↦
  A ^ 2 * omegaExcitation q₀ *
    (1 / omegaShape ^ 2 +
      (4 * omegaRad q₀ ^ 2 - (sech (Real.pi * q₀) + 1) * omegaShape ^ 2) *
        Real.cos (omegaShape * t) / (omegaShape ^ 2 * (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2)) +
      sech (Real.pi * q₀) * Real.cos (2 * omegaRad q₀ * t) /
        (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2)) := by rfl
@[simp] theorem shapeExcitationApprox_apply (A q₀ t : ℝ) : shapeExcitationApprox A q₀ t =
  A ^ 2 * omegaExcitation q₀ *
    (1 / omegaShape ^ 2 +
      (4 * omegaRad q₀ ^ 2 - (sech (Real.pi * q₀) + 1) * omegaShape ^ 2) *
        Real.cos (omegaShape * t) / (omegaShape ^ 2 * (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2)) +
      sech (Real.pi * q₀) * Real.cos (2 * omegaRad q₀ * t) /
        (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2)) := by rfl

theorem two_mul_couplingFSQ_neg (q₀ : ℝ) : 2 * couplingFSQ q₀ (-q₀) = omegaExcitation q₀ := by
  rw [couplingFSQ_apply, omegaExcitation_apply]
  have hpos : 0 < (q₀ ^ 2 + 1) * (q₀ ^ 2 + 4) := by positivity
  simp only [neg_sq, add_neg_cancel, mul_zero, Real.cosh_zero, mul_one, Real.mul_self_sqrt hpos.le]
  have hden : q₀ ^ 4 + 5 * q₀ ^ 2 + 4 ≠ 0 := by positivity
  field_simp [hpos.ne', hden]; ring

theorem two_mul_couplingFSQ_self (q₀ : ℝ) :
    2 * couplingFSQ q₀ q₀ = omegaExcitation q₀ * sech (Real.pi * q₀) := by
  rw [couplingFSQ_apply, omegaExcitation_apply, Real.sech_def]
  have hpos : 0 < (q₀ ^ 2 + 1) * (q₀ ^ 2 + 4) := by positivity
  rw [Real.mul_self_sqrt hpos.le, show Real.pi / 2 * (q₀ + q₀) = Real.pi * q₀ by ring]
  have hch : Real.cosh (Real.pi * q₀) ≠ 0 := (Real.cosh_pos _).ne'
  have hden : q₀ ^ 4 + 5 * q₀ ^ 2 + 4 ≠ 0 := by positivity
  field_simp [hpos.ne', hden, hch]; ring

theorem omegaShape_sq_sub_four_omegaRad_sq_neg (q₀ : ℝ) :
    omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2 < 0 := by
  rw [omegaShape_sq, omegaRad_sq]; nlinarith [sq_nonneg q₀]

theorem shapeExcitationApprox_zero (A q₀ : ℝ) : shapeExcitationApprox A q₀ 0 = 0 := by
  rw [shapeExcitationApprox_apply]
  have h1 : omegaShape ≠ 0 := omegaShape_pos.ne'
  have h2 : omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2 ≠ 0 :=
    (omegaShape_sq_sub_four_omegaRad_sq_neg q₀).ne
  simp only [mul_zero, Real.cos_zero, mul_one]
  rw [show 1 / omegaShape ^ 2 +
      (4 * omegaRad q₀ ^ 2 - (sech (Real.pi * q₀) + 1) * omegaShape ^ 2) /
        (omegaShape ^ 2 * (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2)) +
      sech (Real.pi * q₀) / (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2) = 0 by field_simp [h1, h2]; ring,
    mul_zero]

private lemma hasDerivAt_two_cos (a b c ω₁ ω₂ t : ℝ) :
    HasDerivAt (fun s ↦ a + b * Real.cos (ω₁ * s) + c * Real.cos (ω₂ * s))
      (-b * ω₁ * Real.sin (ω₁ * t) - c * ω₂ * Real.sin (ω₂ * t)) t ∧
    HasDerivAt (deriv fun s ↦ a + b * Real.cos (ω₁ * s) + c * Real.cos (ω₂ * s))
      (-b * ω₁ ^ 2 * Real.cos (ω₁ * t) - c * ω₂ ^ 2 * Real.cos (ω₂ * t)) t := by
  have hd1 (s : ℝ) : HasDerivAt (fun r ↦ a + b * Real.cos (ω₁ * r) + c * Real.cos (ω₂ * r))
      (-b * ω₁ * Real.sin (ω₁ * s) - c * ω₂ * Real.sin (ω₂ * s)) s :=
    (((hasDerivAt_const s a).add (((Real.hasDerivAt_cos (ω₁ * s)).scomp s
      ((hasDerivAt_id s).const_mul ω₁)).const_mul b)).add
      (((Real.hasDerivAt_cos (ω₂ * s)).scomp s
        ((hasDerivAt_id s).const_mul ω₂)).const_mul c)).congr_deriv (by ring)
  refine ⟨hd1 t, ?_⟩; rw [funext fun s ↦ (hd1 s).deriv]
  exact ((((Real.hasDerivAt_sin (ω₁ * t)).scomp t ((hasDerivAt_id t).const_mul ω₁)).const_mul
    (-b * ω₁)).sub (((Real.hasDerivAt_sin (ω₂ * t)).scomp t
    ((hasDerivAt_id t).const_mul ω₂)).const_mul (c * ω₂))).congr_deriv (by ring)

private lemma hasDerivAt_shapeExcitationApprox_pair (A q₀ t : ℝ) :
    let K := A ^ 2 * omegaExcitation q₀
    let b := K * (4 * omegaRad q₀ ^ 2 - (sech (Real.pi * q₀) + 1) * omegaShape ^ 2) /
      (omegaShape ^ 2 * (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2))
    let c := K * sech (Real.pi * q₀) / (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2)
    HasDerivAt (shapeExcitationApprox A q₀)
      (-b * omegaShape * Real.sin (omegaShape * t) -
        c * (2 * omegaRad q₀) * Real.sin (2 * omegaRad q₀ * t)) t ∧
    HasDerivAt (deriv (shapeExcitationApprox A q₀))
      (-b * omegaShape ^ 2 * Real.cos (omegaShape * t) -
        c * (2 * omegaRad q₀) ^ 2 * Real.cos (2 * omegaRad q₀ * t)) t := by
  intro K b c
  rw [show shapeExcitationApprox A q₀ = fun s ↦ K / omegaShape ^ 2 +
      b * Real.cos (omegaShape * s) + c * Real.cos (2 * omegaRad q₀ * s) from funext fun s ↦ by
    rw [shapeExcitationApprox_apply]; dsimp only [K, b, c]; ring]
  exact hasDerivAt_two_cos (K / omegaShape ^ 2) b c omegaShape (2 * omegaRad q₀) t

theorem deriv_shapeExcitationApprox_zero (A q₀ : ℝ) :
    deriv (shapeExcitationApprox A q₀) 0 = 0 := by
  rw [(hasDerivAt_shapeExcitationApprox_pair A q₀ 0).1.deriv]; simp

theorem isMonochromaticShapeIC_shapeExcitationApprox (A q₀ : ℝ) :
    IsMonochromaticShapeIC (shapeExcitationApprox A q₀) :=
  ⟨shapeExcitationApprox_zero A q₀, deriv_shapeExcitationApprox_zero A q₀⟩

/-- Exact non-resonant forced harmonic oscillator ODE `(4.17)` solved by
`shapeExcitationApprox A q₀` for all `A, q₀, t ∈ ℝ`. -/
theorem secondDeriv_shapeExcitationApprox_ode (A q₀ t : ℝ) :
    deriv (deriv (shapeExcitationApprox A q₀)) t +
      omegaShape ^ 2 * shapeExcitationApprox A q₀ t =
      2 * A ^ 2 * (couplingFSQ q₀ (-q₀) + couplingFSQ q₀ q₀ * Real.cos (2 * omegaRad q₀ * t)) := by
  rw [(hasDerivAt_shapeExcitationApprox_pair A q₀ t).2.deriv, shapeExcitationApprox_apply]
  have h1 : omegaShape ≠ 0 := omegaShape_pos.ne'
  have h2 : omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2 ≠ 0 :=
    (omegaShape_sq_sub_four_omegaRad_sq_neg q₀).ne
  rw [show 2 * A ^ 2 *
        (couplingFSQ q₀ (-q₀) + couplingFSQ q₀ q₀ * Real.cos (2 * omegaRad q₀ * t)) =
      A ^ 2 * omegaExcitation q₀ * (1 + sech (Real.pi * q₀) * Real.cos (2 * omegaRad q₀ * t)) by
    linear_combination A ^ 2 * two_mul_couplingFSQ_neg q₀ +
      A ^ 2 * Real.cos (2 * omegaRad q₀ * t) * two_mul_couplingFSQ_self q₀]
  field_simp [h1, h2]; ring

end Papers.arxiv_2305_00497
