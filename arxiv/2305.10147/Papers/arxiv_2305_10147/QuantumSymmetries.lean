module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_10147.QuantumAngular
public import Papers.arxiv_2305_10147.QuantumHO
public import Papers.arxiv_2305_10147.QuantumKC

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Full 3D Quantum Central-Potential Symmetries and Eigenfunction Towers

Formalization of the full three-dimensional spherical-coordinate quantum Hamiltonians, involutive
operator triples, radial-polar symmetry operators, and generated eigenfunction towers for central
potentials, the 3D isotropic harmonic oscillator, and the 3D Kepler–Coulomb system.

## Main declarations

* Full 3D central-potential operators and separation of variables:
  `Papers.arxiv_2305_10147.lz3DOp`, `Papers.arxiv_2305_10147.lzSq3DOp`,
  `Papers.arxiv_2305_10147.lSq3DOp`,
  `Papers.arxiv_2305_10147.centralHamiltonian3DOp`, `Papers.arxiv_2305_10147.angSymPlus3DOp`,
  `Papers.arxiv_2305_10147.angSymMinus3DOp`, `Papers.arxiv_2305_10147.sepWave`,
  `Papers.arxiv_2305_10147.lz3DOp_sepWave`, `Papers.arxiv_2305_10147.lzSq3DOp_sepWave`,
  `Papers.arxiv_2305_10147.lSq3DOp_sepWave`,
  `Papers.arxiv_2305_10147.centralHamiltonian3DOp_sepWave`,
  `Papers.arxiv_2305_10147.angSymPlus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.angSymMinus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.angSymPlus3DOp_eigen`,
  `Papers.arxiv_2305_10147.angSymMinus3DOp_eigen`,
  `Papers.arxiv_2305_10147.comm_centralHamiltonian3DOp_lSq3DOp_sepWave`,
  `Papers.arxiv_2305_10147.comm_centralHamiltonian3DOp_lzSq3DOp_sepWave`,
  `Papers.arxiv_2305_10147.comm_lSq3DOp_lzSq3DOp_sepWave`.
* Full 3D quantum harmonic oscillator symmetries and eigenfunction tower:
  `Papers.arxiv_2305_10147.hoHamiltonian3DOp`, `Papers.arxiv_2305_10147.hoSymPlus3DOp`,
  `Papers.arxiv_2305_10147.hoSymMinus3DOp`, `Papers.arxiv_2305_10147.hoLadderPlus3DOp`,
  `Papers.arxiv_2305_10147.hoLadderMinus3DOp`, `Papers.arxiv_2305_10147.hoSymPlus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.hoSymMinus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.hoLadderPlus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.hoLadderMinus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.hoSymPlus3DOp_eigen`,
  `Papers.arxiv_2305_10147.hoSymMinus3DOp_eigen`,
  `Papers.arxiv_2305_10147.hoSymMinus3DOp_comp_hoSymPlus3DOp_eigen`,
  `Papers.arxiv_2305_10147.hoEvenGround3D`, `Papers.arxiv_2305_10147.hoOddGround3D`,
  `Papers.arxiv_2305_10147.hoLadderMinus3DOp_hoEvenGround3D`,
  `Papers.arxiv_2305_10147.hoSymMinus3DOp_hoEvenGround3D`,
  `Papers.arxiv_2305_10147.hoHamiltonian3DOp_hoEvenGround3D`,
  `Papers.arxiv_2305_10147.lSq3DOp_hoEvenGround3D`,
  `Papers.arxiv_2305_10147.lz3DOp_hoEvenGround3D`,
  `Papers.arxiv_2305_10147.hoLadderMinus3DOp_hoOddGround3D`,
  `Papers.arxiv_2305_10147.hoSymMinus3DOp_hoOddGround3D`,
  `Papers.arxiv_2305_10147.hoHamiltonian3DOp_hoOddGround3D`,
  `Papers.arxiv_2305_10147.lSq3DOp_hoOddGround3D`,
  `Papers.arxiv_2305_10147.lz3DOp_hoOddGround3D`,
  `Papers.arxiv_2305_10147.hoOddGround3D_ne_zero`, `Papers.arxiv_2305_10147.hoEvenRadialAt`,
  `Papers.arxiv_2305_10147.contDiffAt_hoEvenRadialAt`,
  `Papers.arxiv_2305_10147.hoRadialOp_hoEvenRadialAt`,
  `Papers.arxiv_2305_10147.hoEvenState3D`,
  `Papers.arxiv_2305_10147.hoHamiltonian3DOp_hoEvenState3D`,
  `Papers.arxiv_2305_10147.lSq3DOp_hoEvenState3D`,
  `Papers.arxiv_2305_10147.lz3DOp_hoEvenState3D`,
  `Papers.arxiv_2305_10147.hoEvenState3D_zero_zero_zero_ne_zero`.
* Full 3D quantum Kepler–Coulomb symmetries and eigenfunction tower:
  `Papers.arxiv_2305_10147.kcHamiltonian3DOp`, `Papers.arxiv_2305_10147.kcSymPlus3DOp`,
  `Papers.arxiv_2305_10147.kcSymMinus3DOp`, `Papers.arxiv_2305_10147.kcSymPlus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.kcSymMinus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.kcSymPlus3DOp_eigen`,
  `Papers.arxiv_2305_10147.kcSymMinus3DOp_eigen`,
  `Papers.arxiv_2305_10147.kcSymMinus3DOp_comp_kcSymPlus3DOp_eigen`,
  `Papers.arxiv_2305_10147.kcGround3D`, `Papers.arxiv_2305_10147.kcHamiltonian3DOp_kcGround3D`,
  `Papers.arxiv_2305_10147.lSq3DOp_kcGround3D`, `Papers.arxiv_2305_10147.lz3DOp_kcGround3D`,
  `Papers.arxiv_2305_10147.angSymMinus3DOp_kcGround3D`,
  `Papers.arxiv_2305_10147.angSymPlus3DOp_kcGround3D`,
  `Papers.arxiv_2305_10147.thetaLadderMinusOp_zero_genLegendre_zero`,
  `Papers.arxiv_2305_10147.kcSymPlus3DOp_kcGround3D`, `Papers.arxiv_2305_10147.kcRadialAt`,
  `Papers.arxiv_2305_10147.contDiffAt_kcRadialAt`,
  `Papers.arxiv_2305_10147.kcRadialOp_kcRadialAt`,
  `Papers.arxiv_2305_10147.kcState3D`, `Papers.arxiv_2305_10147.kcHamiltonian3DOp_kcState3D`,
  `Papers.arxiv_2305_10147.lSq3DOp_kcState3D`, `Papers.arxiv_2305_10147.lz3DOp_kcState3D`,
  `Papers.arxiv_2305_10147.kcState3D_one_one_one_ne_zero`.

## Source correspondence

Formalizes the 3D spherical-coordinate central-potential separation, involutive triple, and
radial-polar symmetry constructions from `KC_HO_17may23.tex`
(`arXiv:2305.10147v1`):
* Section 2.1 (`\label{central}`, lines 163–215).
* Section 3 (`\label{eschemespm}` and surrounding displays, lines 573–635).
* Section 4.1–4.2 (lines 667–768).

## Formalization Notes

See `QuantumAngular`, `QuantumKC`, and `QuantumEigenstates` for detailed source discrepancies and
counterexample witnesses.
-/

namespace Papers.arxiv_2305_10147

open scoped Topology

/-! ### Private calculus, linearity, and local-congruence helpers -/

private lemma deriv_mul_const_right (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    deriv (fun t ↦ f t * c) x = deriv f x * c := by
  have hfun : (fun t ↦ f t * c) = fun t ↦ c * f t := funext fun t ↦ mul_comm _ _
  rw [hfun, deriv_const_mul_field, mul_comm]

private lemma lSqReducedOp_const_mul (m c : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    lSqReducedOp m (fun t ↦ c * P t) θ = c * lSqReducedOp m P θ := by
  have hd1 : deriv (fun t ↦ c * P t) = fun t ↦ c * deriv P t :=
    funext fun t ↦ deriv_const_mul_field c
  rw [lSqReducedOp_def, lSqReducedOp_def, hd1, deriv_const_mul_field]
  ring

private lemma lSqReducedOp_congr {m : ℂ} {f g : ℝ → ℂ} {θ : ℝ} (h : f =ᶠ[𝓝 θ] g) :
    lSqReducedOp m f θ = lSqReducedOp m g θ := by
  have hd : deriv f =ᶠ[𝓝 θ] deriv g := h.deriv
  rw [lSqReducedOp_def, lSqReducedOp_def, hd.deriv_eq, h.deriv_eq, h.eq_of_nhds]

private lemma thetaShiftPlusOp_const_mul (m c : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaShiftPlusOp m (fun t ↦ c * P t) θ = c * thetaShiftPlusOp m P θ := by
  rw [thetaShiftPlusOp_def, thetaShiftPlusOp_def, deriv_const_mul_field]
  ring

private lemma thetaShiftMinusOp_const_mul (m c : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaShiftMinusOp m (fun t ↦ c * P t) θ = c * thetaShiftMinusOp m P θ := by
  rw [thetaShiftMinusOp_def, thetaShiftMinusOp_def, deriv_const_mul_field]
  ring

private lemma thetaShiftPlusOp_congr {m : ℂ} {f g : ℝ → ℂ} {θ : ℝ} (h : f =ᶠ[𝓝 θ] g) :
    thetaShiftPlusOp m f θ = thetaShiftPlusOp m g θ := by
  rw [thetaShiftPlusOp_def, thetaShiftPlusOp_def, h.deriv_eq, h.eq_of_nhds]

private lemma thetaShiftMinusOp_congr {m : ℂ} {f g : ℝ → ℂ} {θ : ℝ} (h : f =ᶠ[𝓝 θ] g) :
    thetaShiftMinusOp m f θ = thetaShiftMinusOp m g θ := by
  rw [thetaShiftMinusOp_def, thetaShiftMinusOp_def, h.deriv_eq, h.eq_of_nhds]

private lemma thetaLadderPlusOp_const_mul (l c : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaLadderPlusOp l (fun t ↦ c * P t) θ = c * thetaLadderPlusOp l P θ := by
  rw [thetaLadderPlusOp_def, thetaLadderPlusOp_def, deriv_const_mul_field]
  ring

private lemma thetaLadderMinusOp_const_mul (l c : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaLadderMinusOp l (fun t ↦ c * P t) θ = c * thetaLadderMinusOp l P θ := by
  rw [thetaLadderMinusOp_def, thetaLadderMinusOp_def, deriv_const_mul_field]
  ring

private lemma thetaLadderMinusOp_congr {l : ℂ} {f g : ℝ → ℂ} {θ : ℝ} (h : f =ᶠ[𝓝 θ] g) :
    thetaLadderMinusOp l f θ = thetaLadderMinusOp l g θ := by
  rw [thetaLadderMinusOp_def, thetaLadderMinusOp_def, h.deriv_eq, h.eq_of_nhds]

private lemma contDiffAt_thetaLadderPlusOp (l : ℂ) {m n : WithTop ℕ∞} {P : ℝ → ℂ} {θ : ℝ}
    (hP : ContDiffAt ℝ n P θ) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (thetaLadderPlusOp l P) θ := by
  have hfun : thetaLadderPlusOp l P =
      fun t ↦ (Real.sin t : ℂ) * deriv P t + l * (Real.cos t : ℂ) * P t :=
    funext fun t ↦ thetaLadderPlusOp_def l P t
  rw [hfun]
  have hsin : ContDiffAt ℝ m (fun t : ℝ ↦ (Real.sin t : ℂ)) θ :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).contDiffAt
  have hcos : ContDiffAt ℝ m (fun t : ℝ ↦ (Real.cos t : ℂ)) θ :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).contDiffAt
  exact (hsin.mul (hP.derivWithin hmn)).add
    ((contDiffAt_const.mul hcos).mul (hP.of_le (le_trans le_self_add hmn)))

private lemma contDiffAt_thetaLadderMinusOp (l : ℂ) {m n : WithTop ℕ∞} {P : ℝ → ℂ} {θ : ℝ}
    (hP : ContDiffAt ℝ n P θ) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (thetaLadderMinusOp l P) θ := by
  have hfun : thetaLadderMinusOp l P =
      fun t ↦ -(Real.sin t : ℂ) * deriv P t + l * (Real.cos t : ℂ) * P t :=
    funext fun t ↦ thetaLadderMinusOp_def l P t
  rw [hfun]
  have hsin : ContDiffAt ℝ m (fun t : ℝ ↦ (Real.sin t : ℂ)) θ :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).contDiffAt
  have hcos : ContDiffAt ℝ m (fun t : ℝ ↦ (Real.cos t : ℂ)) θ :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).contDiffAt
  exact (hsin.neg.mul (hP.derivWithin hmn)).add
    ((contDiffAt_const.mul hcos).mul (hP.of_le (le_trans le_self_add hmn)))

private lemma thetaLadderMinusOp_one_cos (θ : ℝ) :
    thetaLadderMinusOp 1 (fun t ↦ (Real.cos t : ℂ)) θ = 1 := by
  have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
    simpa using (Real.hasDerivAt_cos θ).ofReal_comp
  have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  rw [thetaLadderMinusOp_def, hcos.deriv]
  linear_combination hpyth

private lemma hoAPlusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoAPlusOp ω l (fun u ↦ c * R u) r = c * hoAPlusOp ω l R r := by
  rw [hoAPlusOp_def, hoAPlusOp_def, deriv_const_mul_field]
  ring

private lemma hoAMinusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoAMinusOp ω l (fun u ↦ c * R u) r = c * hoAMinusOp ω l R r := by
  rw [hoAMinusOp_def, hoAMinusOp_def, deriv_const_mul_field]
  ring

private lemma hoBPlusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoBPlusOp ω l (fun u ↦ c * R u) r = c * hoBPlusOp ω l R r := by
  rw [hoBPlusOp_def, hoBPlusOp_def, deriv_const_mul_field]
  ring

private lemma hoBMinusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoBMinusOp ω l (fun u ↦ c * R u) r = c * hoBMinusOp ω l R r := by
  rw [hoBMinusOp_def, hoBMinusOp_def, deriv_const_mul_field]
  ring

private lemma hoShiftPlusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoShiftPlusOp ω l (fun u ↦ c * R u) r = c * hoShiftPlusOp ω l R r := by
  have hfun : hoAPlusOp ω (l - 1) (fun u ↦ c * R u) = fun u ↦ c * hoAPlusOp ω (l - 1) R u :=
    funext fun u ↦ hoAPlusOp_const_mul ω (l - 1) c R u
  rw [hoShiftPlusOp_apply, hfun, hoBPlusOp_const_mul, ← hoShiftPlusOp_apply]

private lemma hoShiftMinusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoShiftMinusOp ω l (fun u ↦ c * R u) r = c * hoShiftMinusOp ω l R r := by
  have hfun : hoAMinusOp ω l (fun u ↦ c * R u) = fun u ↦ c * hoAMinusOp ω l R u :=
    funext fun u ↦ hoAMinusOp_const_mul ω l c R u
  rw [hoShiftMinusOp_apply, hfun, hoBMinusOp_const_mul, ← hoShiftMinusOp_apply]

private lemma hoLadderPlusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoLadderPlusOp ω l (fun u ↦ c * R u) r = c * hoLadderPlusOp ω l R r := by
  have hfun : hoAPlusOp ω (l + 1) (fun u ↦ c * R u) = fun u ↦ c * hoAPlusOp ω (l + 1) R u :=
    funext fun u ↦ hoAPlusOp_const_mul ω (l + 1) c R u
  rw [hoLadderPlusOp_apply, hfun, hoBMinusOp_const_mul, ← hoLadderPlusOp_apply]

private lemma hoLadderMinusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoLadderMinusOp ω l (fun u ↦ c * R u) r = c * hoLadderMinusOp ω l R r := by
  have hfun : hoAMinusOp ω l (fun u ↦ c * R u) = fun u ↦ c * hoAMinusOp ω l R u :=
    funext fun u ↦ hoAMinusOp_const_mul ω l c R u
  rw [hoLadderMinusOp_apply, hfun, hoBPlusOp_const_mul, ← hoLadderMinusOp_apply]

private lemma hoShiftPlusOp_congr {ω : ℝ} {l : ℂ} {f g : ℝ → ℂ} {r : ℝ} (h : f =ᶠ[𝓝 r] g) :
    hoShiftPlusOp ω l f r = hoShiftPlusOp ω l g r := by
  have hA : hoAPlusOp ω (l - 1) f =ᶠ[𝓝 r] hoAPlusOp ω (l - 1) g := by
    filter_upwards [h.eventually_nhds] with u hu
    have hu' : f =ᶠ[𝓝 u] g := hu
    rw [hoAPlusOp_def, hoAPlusOp_def, hu'.deriv_eq, hu'.eq_of_nhds]
  rw [hoShiftPlusOp_apply, hoShiftPlusOp_apply, hoBPlusOp_def, hoBPlusOp_def,
    hA.deriv_eq, hA.eq_of_nhds]

private lemma hoShiftMinusOp_congr {ω : ℝ} {l : ℂ} {f g : ℝ → ℂ} {r : ℝ} (h : f =ᶠ[𝓝 r] g) :
    hoShiftMinusOp ω l f r = hoShiftMinusOp ω l g r := by
  have hA : hoAMinusOp ω l f =ᶠ[𝓝 r] hoAMinusOp ω l g := by
    filter_upwards [h.eventually_nhds] with u hu
    have hu' : f =ᶠ[𝓝 u] g := hu
    rw [hoAMinusOp_def, hoAMinusOp_def, hu'.deriv_eq, hu'.eq_of_nhds]
  rw [hoShiftMinusOp_apply, hoShiftMinusOp_apply, hoBMinusOp_def, hoBMinusOp_def,
    hA.deriv_eq, hA.eq_of_nhds]

private lemma hoRadialOp_congr {ω : ℝ} {l : ℂ} {f g : ℝ → ℂ} {r : ℝ} (h : f =ᶠ[𝓝 r] g) :
    hoRadialOp ω l f r = hoRadialOp ω l g r := by
  have hd : deriv f =ᶠ[𝓝 r] deriv g := h.deriv
  rw [hoRadialOp_eq, hoRadialOp_eq, hd.deriv_eq, h.deriv_eq, h.eq_of_nhds]

private lemma hoRadialOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoRadialOp ω l (fun u ↦ c * R u) r = c * hoRadialOp ω l R r := by
  have hd1 : deriv (fun u ↦ c * R u) = fun u ↦ c * deriv R u :=
    funext fun u ↦ deriv_const_mul_field c
  rw [hoRadialOp_eq, hoRadialOp_eq, hd1, deriv_const_mul_field]
  ring

private lemma contDiffAt_top_ofReal_div (c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ⊤ (fun x : ℝ ↦ c / (x : ℂ)) r := by
  have hinv : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (contDiffAt_id.inv hr)
  simpa [div_eq_mul_inv, Complex.ofReal_inv] using contDiffAt_const.mul hinv

private lemma contDiffAt_top_hoShiftPlusOp (ω : ℝ) (l : ℂ) {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ ⊤ R r) :
    ContDiffAt ℝ ⊤ (hoShiftPlusOp ω l R) r := by
  have hx : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (x : ℂ)) r := Complex.ofRealCLM.contDiff.contDiffAt
  have hA : ContDiffAt ℝ ⊤ (hoAPlusOp ω (l - 1) R) r := by
    have hfun : hoAPlusOp ω (l - 1) R =
        fun x ↦ -deriv R x + ((l - 1 - 1) / (x : ℂ) + (ω : ℂ) / 2 * (x : ℂ)) * R x :=
      funext fun x ↦ hoAPlusOp_def ω (l - 1) R x
    rw [hfun]
    exact (hR.derivWithin (by simp)).neg.add
      (((contDiffAt_top_ofReal_div _ hr).add (contDiffAt_const.mul hx)).mul hR)
  have hfun : hoShiftPlusOp ω l R =
      fun x ↦ -deriv (hoAPlusOp ω (l - 1) R) x +
        ((l - 1) / (x : ℂ) - (ω : ℂ) / 2 * (x : ℂ)) * hoAPlusOp ω (l - 1) R x :=
    funext fun x ↦ by rw [hoShiftPlusOp_apply, hoBPlusOp_def]
  rw [hfun]
  exact (hA.derivWithin (by simp)).neg.add
    (((contDiffAt_top_ofReal_div _ hr).sub (contDiffAt_const.mul hx)).mul hA)

private lemma kcShiftPlusOp_const_mul (k : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    kcShiftPlusOp k l (fun u ↦ c * R u) r = c * kcShiftPlusOp k l R r := by
  rw [kcShiftPlusOp_apply, kcShiftPlusOp_apply, deriv_const_mul_field]
  ring

private lemma kcShiftMinusOp_const_mul (k : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    kcShiftMinusOp k l (fun u ↦ c * R u) r = c * kcShiftMinusOp k l R r := by
  rw [kcShiftMinusOp_apply, kcShiftMinusOp_apply, deriv_const_mul_field]
  ring

private lemma kcShiftPlusOp_congr {k : ℝ} {l : ℂ} {f g : ℝ → ℂ} {r : ℝ} (h : f =ᶠ[𝓝 r] g) :
    kcShiftPlusOp k l f r = kcShiftPlusOp k l g r := by
  rw [kcShiftPlusOp_apply, kcShiftPlusOp_apply, h.deriv_eq, h.eq_of_nhds]

private lemma kcShiftMinusOp_congr {k : ℝ} {l : ℂ} {f g : ℝ → ℂ} {r : ℝ} (h : f =ᶠ[𝓝 r] g) :
    kcShiftMinusOp k l f r = kcShiftMinusOp k l g r := by
  rw [kcShiftMinusOp_apply, kcShiftMinusOp_apply, h.deriv_eq, h.eq_of_nhds]

private lemma contDiffAt_top_kcShiftPlusOp (k : ℝ) (l : ℂ) {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ ⊤ R r) :
    ContDiffAt ℝ ⊤ (kcShiftPlusOp k l R) r := by
  rw [kcShiftPlusOp_def]
  exact (hR.derivWithin (by simp)).neg.add
    (((contDiffAt_top_ofReal_div (l - 1) hr).sub contDiffAt_const).mul hR)

private lemma radialCentralOp_kc_eq_kcRadialOp (k : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    radialCentralOp (fun u ↦ -((k : ℂ) / (u : ℂ))) l R r = kcRadialOp k l R r := by
  rw [radialCentralOp_def, kcRadialOp_apply]
  ring

@[expose] public section

/-! ### 1. Full 3D spherical-coordinate quantum operators and separation of variables -/

/-- The 3D azimuthal angular momentum operator `L_z = -i ∂_φ` acting on spherical-coordinate
wavefunctions `Ψ(r, θ, φ)`. -/
noncomputable def lz3DOp (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  lzAngularOp (Ψ r) θ φ

/-- Definitional expansion of `lz3DOp`. -/
theorem lz3DOp_def (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    lz3DOp Ψ r θ φ = lzAngularOp (Ψ r) θ φ := rfl

/-- The 3D squared azimuthal angular momentum operator `L_z^2 = -∂_{φφ}` acting on
spherical-coordinate wavefunctions `Ψ(r, θ, φ)`. -/
noncomputable def lzSq3DOp (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  lzSqOp (Ψ r θ) φ

/-- Definitional expansion of `lzSq3DOp`. -/
theorem lzSq3DOp_def (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    lzSq3DOp Ψ r θ φ = lzSqOp (Ψ r θ) φ := rfl

/-- The 3D total angular momentum squared operator `L^2` acting on spherical-coordinate
wavefunctions `Ψ(r, θ, φ)`. -/
noncomputable def lSq3DOp (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  lSqAngularOp (Ψ r) θ φ

/-- Definitional expansion of `lSq3DOp`. -/
theorem lSq3DOp_def (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    lSq3DOp Ψ r θ φ = lSqAngularOp (Ψ r) θ φ := rfl

/-- The full 3D Schrödinger Hamiltonian in spherical coordinates for a central potential `V(r)`:
`H = -∂_{rr} - (2 / r) ∂_r + V(r) + (1 / r^2) L^2`. -/
noncomputable def centralHamiltonian3DOp (V : ℝ → ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  -deriv (fun t ↦ deriv (fun u ↦ Ψ u θ φ) t) r -
    (2 / (r : ℂ)) * deriv (fun t ↦ Ψ t θ φ) r +
    V r * Ψ r θ φ + (1 / (r : ℂ) ^ 2) * lSq3DOp Ψ r θ φ

/-- Definitional expansion of `centralHamiltonian3DOp`. -/
theorem centralHamiltonian3DOp_def (V : ℝ → ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    centralHamiltonian3DOp V Ψ r θ φ =
      -deriv (fun t ↦ deriv (fun u ↦ Ψ u θ φ) t) r -
        (2 / (r : ℂ)) * deriv (fun t ↦ Ψ t θ φ) r +
        V r * Ψ r θ φ + (1 / (r : ℂ) ^ 2) * lSq3DOp Ψ r θ φ := rfl

/-- The 3D raising angular symmetry operator `L^+_{θ,φ}` acting on spherical-coordinate
wavefunctions `Ψ(r, θ, φ)`. -/
noncomputable def angSymPlus3DOp (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  angSymPlusOp (Ψ r) θ φ

/-- Definitional expansion of `angSymPlus3DOp`. -/
theorem angSymPlus3DOp_def (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    angSymPlus3DOp Ψ r θ φ = angSymPlusOp (Ψ r) θ φ := rfl

/-- The 3D lowering angular symmetry operator `L^-_{θ,φ}` acting on spherical-coordinate
wavefunctions `Ψ(r, θ, φ)`. -/
noncomputable def angSymMinus3DOp (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  angSymMinusOp (Ψ r) θ φ

/-- Definitional expansion of `angSymMinus3DOp`. -/
theorem angSymMinus3DOp_def (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    angSymMinus3DOp Ψ r θ φ = angSymMinusOp (Ψ r) θ φ := rfl

/-- A separated spherical-coordinate wavefunction `Ψ(r, θ, φ) = R(r) P(θ) φ_m(φ)`. -/
noncomputable def sepWave (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) : ℂ :=
  R r * P θ * phiEigen m φ

/-- Definitional expansion of `sepWave`. -/
theorem sepWave_def (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    sepWave R P m r θ φ = R r * P θ * phiEigen m φ := rfl

/-- Pointwise evaluation of `sepWave`. -/
@[simp]
theorem sepWave_apply (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    sepWave R P m r θ φ = R r * P θ * phiEigen m φ := rfl

/-- Action of `lz3DOp` on a separated wavefunction: `L_z (R P φ_m) = m R P φ_m`. -/
theorem lz3DOp_sepWave (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    lz3DOp (sepWave R P m) r θ φ = (m : ℂ) * sepWave R P m r θ φ := by
  have hfun : sepWave R P m r = fun t p ↦ (R r * P t) * phiEigen m p := rfl
  rw [lz3DOp_def, hfun, lzAngularOp_sep]

/-- Action of `lzSq3DOp` on a separated wavefunction: `L_z^2 (R P φ_m) = m^2 R P φ_m`. -/
theorem lzSq3DOp_sepWave (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    lzSq3DOp (sepWave R P m) r θ φ = (m : ℂ) ^ 2 * sepWave R P m r θ φ := by
  have hd1 : deriv (sepWave R P m r θ) = fun p ↦ (R r * P θ) * deriv (phiEigen m) p := by
    funext p
    have hfun : sepWave R P m r θ = fun q ↦ (R r * P θ) * phiEigen m q := rfl
    rw [hfun, deriv_const_mul_field]
  have h2 : lzSqOp (sepWave R P m r θ) φ = (R r * P θ) * lzSqOp (phiEigen m) φ := by
    rw [lzSqOp_def, lzSqOp_def, hd1, deriv_const_mul_field]
    ring
  rw [lzSq3DOp_def, h2, lzSqOp_phiEigen, sepWave_def]
  ring

/-- Separation of `lSq3DOp` on `sepWave R P m`: `L^2 (R P φ_m) = R (L_m^2 P) φ_m`. -/
theorem lSq3DOp_sepWave (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    lSq3DOp (sepWave R P m) r θ φ = R r * lSqReducedOp (m : ℂ) P θ * phiEigen m φ := by
  have hfun : sepWave R P m r = fun t p ↦ (R r * P t) * phiEigen m p := rfl
  rw [lSq3DOp_def, hfun, lSqAngularOp_sep, lSqReducedOp_const_mul]

/-- Separation of `centralHamiltonian3DOp` on `sepWave R P m` when `P` satisfies the reduced
polar eigenvalue equation `L_m^2 P(θ) = l (l + 1) P(θ)`. -/
theorem centralHamiltonian3DOp_sepWave (V : ℝ → ℂ) (l : ℂ) (m : ℤ) (R P : ℝ → ℂ)
    {r θ : ℝ} (φ : ℝ) (hP : lSqReducedOp (m : ℂ) P θ = l * (l + 1) * P θ) :
    centralHamiltonian3DOp V (sepWave R P m) r θ φ =
      radialCentralOp V l R r * P θ * phiEigen m φ := by
  have hslice : (fun u ↦ sepWave R P m u θ φ) = fun u ↦ R u * (P θ * phiEigen m φ) := by
    funext u
    rw [sepWave_def]
    ring
  have hd1 : (fun t ↦ deriv (fun u ↦ sepWave R P m u θ φ) t) =
      fun t ↦ deriv R t * (P θ * phiEigen m φ) := by
    funext t
    rw [hslice, deriv_mul_const_right]
  have hd2 : deriv (fun t ↦ deriv (fun u ↦ sepWave R P m u θ φ) t) r =
      deriv (deriv R) r * (P θ * phiEigen m φ) := by
    rw [hd1, deriv_mul_const_right]
  rw [centralHamiltonian3DOp_def, hd2, hslice, deriv_mul_const_right, lSq3DOp_sepWave, hP,
    radialCentralOp_def, sepWave_def]
  ring

/-- Separation of `angSymPlus3DOp` on `sepWave R P m`: shifts `m ↦ m + 1` via `Σ^+_{θ,m+1}`. -/
theorem angSymPlus3DOp_sepWave (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    angSymPlus3DOp (sepWave R P m) r θ φ =
      sepWave R (thetaShiftPlusOp ((m : ℂ) + 1) P) (m + 1) r θ φ := by
  have hfun : sepWave R P m r = fun t p ↦ (R r * P t) * phiEigen ((m + 1) - 1) p := by
    funext t p
    simp
  rw [angSymPlus3DOp_def, hfun, angSymPlusOp_sep, thetaShiftPlusOp_const_mul, sepWave_def]
  push_cast
  rfl

/-- Separation of `angSymMinus3DOp` on `sepWave R P m`: shifts `m ↦ m - 1` via `Σ^-_{θ,m}`. -/
theorem angSymMinus3DOp_sepWave (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    angSymMinus3DOp (sepWave R P m) r θ φ =
      sepWave R (thetaShiftMinusOp (m : ℂ) P) (m - 1) r θ φ := by
  have hfun : sepWave R P m r = fun t p ↦ (R r * P t) * phiEigen m p := rfl
  rw [angSymMinus3DOp_def, hfun, angSymMinusOp_sep, thetaShiftMinusOp_const_mul, sepWave_def]

/-- `angSymPlus3DOp` preserves the `centralHamiltonian3DOp V` and `lSq3DOp` eigenvalues while
raising the `lz3DOp` eigenvalue from `m` to `m + 1`. -/
theorem angSymPlus3DOp_eigen (V : ℝ → ℂ) (E l : ℂ) (m : ℤ) {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ)
    (hReig : radialCentralOp V l R r = E * R r)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp (m : ℂ) P t = l * (l + 1) * P t) :
    let Ψ' := angSymPlus3DOp (sepWave R P m)
    centralHamiltonian3DOp V Ψ' r θ φ = E * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = l * (l + 1) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = ((m + 1 : ℤ) : ℂ) * Ψ' r θ φ := by
  have hΨ' : angSymPlus3DOp (sepWave R P m) =
      sepWave R (thetaShiftPlusOp ((m : ℂ) + 1) P) (m + 1) :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ angSymPlus3DOp_sepWave R P m u t p
  have hP' : lSqReducedOp (((m + 1 : ℤ) : ℂ)) (thetaShiftPlusOp ((m : ℂ) + 1) P) θ =
      l * (l + 1) * thetaShiftPlusOp ((m : ℂ) + 1) P θ := by
    have hint := intertwine_lSqReducedOp_thetaShiftPlusOp ((m : ℂ) + 1) hsin hP
    rw [add_sub_cancel_right] at hint
    have hcast : ((m + 1 : ℤ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
    rw [hcast, hint, thetaShiftPlusOp_congr hPeig, thetaShiftPlusOp_const_mul]
  dsimp only
  rw [hΨ']
  refine ⟨?_, ?_, lz3DOp_sepWave _ _ _ _ _ _⟩
  · rw [centralHamiltonian3DOp_sepWave V l (m + 1) R _ φ hP', hReig, sepWave_def]
    ring
  · rw [lSq3DOp_sepWave, hP', sepWave_def]
    ring

/-- `angSymMinus3DOp` preserves the `centralHamiltonian3DOp V` and `lSq3DOp` eigenvalues while
lowering the `lz3DOp` eigenvalue from `m` to `m - 1`. -/
theorem angSymMinus3DOp_eigen (V : ℝ → ℂ) (E l : ℂ) (m : ℤ) {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ)
    (hReig : radialCentralOp V l R r = E * R r)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp (m : ℂ) P t = l * (l + 1) * P t) :
    let Ψ' := angSymMinus3DOp (sepWave R P m)
    centralHamiltonian3DOp V Ψ' r θ φ = E * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = l * (l + 1) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = ((m - 1 : ℤ) : ℂ) * Ψ' r θ φ := by
  have hΨ' : angSymMinus3DOp (sepWave R P m) =
      sepWave R (thetaShiftMinusOp (m : ℂ) P) (m - 1) :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ angSymMinus3DOp_sepWave R P m u t p
  have hP' : lSqReducedOp (((m - 1 : ℤ) : ℂ)) (thetaShiftMinusOp (m : ℂ) P) θ =
      l * (l + 1) * thetaShiftMinusOp (m : ℂ) P θ := by
    have hint := intertwine_thetaShiftMinusOp_lSqReducedOp (m : ℂ) hsin hP
    have hcast : ((m - 1 : ℤ) : ℂ) = (m : ℂ) - 1 := by push_cast; ring
    rw [hcast, ← hint, thetaShiftMinusOp_congr hPeig, thetaShiftMinusOp_const_mul]
  dsimp only
  rw [hΨ']
  refine ⟨?_, ?_, lz3DOp_sepWave _ _ _ _ _ _⟩
  · rw [centralHamiltonian3DOp_sepWave V l (m - 1) R _ φ hP', hReig, sepWave_def]
    ring
  · rw [lSq3DOp_sepWave, hP', sepWave_def]
    ring

/-- Commutation `[H, L^2] = 0` on separated wavefunctions whose polar factor is locally an
eigenfunction of `L_m^2`. -/
theorem comm_centralHamiltonian3DOp_lSq3DOp_sepWave (V : ℝ → ℂ) (l : ℂ) (m : ℤ)
    {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp (m : ℂ) P t = l * (l + 1) * P t) :
    centralHamiltonian3DOp V (lSq3DOp (sepWave R P m)) r θ φ -
      lSq3DOp (centralHamiltonian3DOp V (sepWave R P m)) r θ φ = 0 := by
  have hL : lSq3DOp (sepWave R P m) = sepWave R (lSqReducedOp (m : ℂ) P) m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ lSq3DOp_sepWave R P m u t p
  have hPeig_at : lSqReducedOp (m : ℂ) P θ = l * (l + 1) * P θ := hPeig.self_of_nhds
  have hLP_eig : lSqReducedOp (m : ℂ) (lSqReducedOp (m : ℂ) P) θ =
      l * (l + 1) * lSqReducedOp (m : ℂ) P θ := by
    rw [lSqReducedOp_congr hPeig, lSqReducedOp_const_mul]
  have hHL : centralHamiltonian3DOp V (lSq3DOp (sepWave R P m)) r θ φ =
      l * (l + 1) * (radialCentralOp V l R r * P θ * phiEigen m φ) := by
    rw [hL, centralHamiltonian3DOp_sepWave V l m R _ φ hLP_eig, hPeig_at]
    ring
  have hH_ev : ∀ p : ℝ, (fun t ↦ centralHamiltonian3DOp V (sepWave R P m) r t p) =ᶠ[𝓝 θ]
      fun t ↦ radialCentralOp V l R r * P t * phiEigen m p := by
    intro p
    filter_upwards [hPeig] with t ht
    exact centralHamiltonian3DOp_sepWave V l m R P p ht
  have hH_phi : (fun q ↦ centralHamiltonian3DOp V (sepWave R P m) r θ q) =
      fun q ↦ radialCentralOp V l R r * P θ * phiEigen m q :=
    funext fun q ↦ centralHamiltonian3DOp_sepWave V l m R P q hPeig_at
  have hLH : lSq3DOp (centralHamiltonian3DOp V (sepWave R P m)) r θ φ =
      l * (l + 1) * (radialCentralOp V l R r * P θ * phiEigen m φ) := by
    have hdt : deriv (fun t ↦ centralHamiltonian3DOp V (sepWave R P m) r t φ) =ᶠ[𝓝 θ]
        deriv (fun t ↦ radialCentralOp V l R r * P t * phiEigen m φ) := (hH_ev φ).deriv
    have hsep_eq : lSqAngularOp (fun t p ↦ radialCentralOp V l R r * P t * phiEigen m p) θ φ =
        l * (l + 1) * (radialCentralOp V l R r * P θ * phiEigen m φ) := by
      have hsep := lSq3DOp_sepWave (radialCentralOp V l R) P m r θ φ
      rw [lSq3DOp_def] at hsep
      change lSqAngularOp (sepWave (radialCentralOp V l R) P m r) θ φ = _
      rw [hsep, hPeig_at]
      ring
    rw [lSq3DOp_def, lSqAngularOp_def, hdt.deriv_eq, (hH_ev φ).deriv_eq, hH_phi]
    rw [← lSqAngularOp_def (fun t p ↦ radialCentralOp V l R r * P t * phiEigen m p) θ φ]
    exact hsep_eq
  rw [hHL, hLH, sub_self]

/-- Commutation `[H, L_z^2] = 0` on any separated wavefunction `sepWave R P m`. -/
theorem comm_centralHamiltonian3DOp_lzSq3DOp_sepWave (V : ℝ → ℂ) (R P : ℝ → ℂ) (m : ℤ)
    (r θ φ : ℝ) :
    centralHamiltonian3DOp V (lzSq3DOp (sepWave R P m)) r θ φ -
      lzSq3DOp (centralHamiltonian3DOp V (sepWave R P m)) r θ φ = 0 := by
  have hLz : lzSq3DOp (sepWave R P m) = sepWave (fun u ↦ (m : ℂ) ^ 2 * R u) P m := by
    funext u t p
    rw [lzSq3DOp_sepWave, sepWave_def, sepWave_def]
    ring
  have hH_const : ∀ (c : ℂ) (R' : ℝ → ℂ),
      centralHamiltonian3DOp V (sepWave (fun u ↦ c * R' u) P m) r θ φ =
        c * centralHamiltonian3DOp V (sepWave R' P m) r θ φ := by
    intro c R'
    have hslice : (fun u ↦ sepWave (fun x ↦ c * R' x) P m u θ φ) =
        fun u ↦ c * sepWave R' P m u θ φ := funext fun u ↦ by simp; ring
    have hd1 : (fun t ↦ deriv (fun u ↦ sepWave (fun x ↦ c * R' x) P m u θ φ) t) =
        fun t ↦ c * deriv (fun u ↦ sepWave R' P m u θ φ) t :=
      funext fun t ↦ by rw [hslice, deriv_const_mul_field]
    rw [centralHamiltonian3DOp_def, centralHamiltonian3DOp_def, hd1, deriv_const_mul_field,
      hslice, deriv_const_mul_field, lSq3DOp_sepWave, lSq3DOp_sepWave]
    simp only [sepWave_def]
    ring
  have hH_phi : (fun p ↦ centralHamiltonian3DOp V (sepWave R P m) r θ p) =
      fun p ↦ ((-deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r + V r * R r) * P θ +
        (1 / (r : ℂ) ^ 2) * R r * lSqReducedOp (m : ℂ) P θ) * phiEigen m p := by
    funext p
    have hslice : (fun u ↦ sepWave R P m u θ p) = fun u ↦ R u * (P θ * phiEigen m p) :=
      funext fun u ↦ by rw [sepWave_def]; ring
    have hd1 : (fun t ↦ deriv (fun u ↦ sepWave R P m u θ p) t) =
        fun t ↦ deriv R t * (P θ * phiEigen m p) :=
      funext fun t ↦ by rw [hslice, deriv_mul_const_right]
    rw [centralHamiltonian3DOp_def, hd1, deriv_mul_const_right, hslice, deriv_mul_const_right,
      lSq3DOp_sepWave, sepWave_def]
    ring
  have hLH : lzSq3DOp (centralHamiltonian3DOp V (sepWave R P m)) r θ φ =
      (m : ℂ) ^ 2 * centralHamiltonian3DOp V (sepWave R P m) r θ φ := by
    set C : ℂ := (-deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r + V r * R r) * P θ +
      (1 / (r : ℂ) ^ 2) * R r * lSqReducedOp (m : ℂ) P θ
    have hd1 : deriv (fun p ↦ C * phiEigen m p) = fun p ↦ C * deriv (phiEigen m) p :=
      funext fun p ↦ deriv_const_mul_field C
    rw [lzSq3DOp_def, lzSqOp_def]
    change -deriv (deriv (fun p ↦ centralHamiltonian3DOp V (sepWave R P m) r θ p)) φ = _
    rw [hH_phi, hd1, deriv_const_mul_field]
    have hphi : -deriv (deriv (phiEigen m)) φ = (m : ℂ) ^ 2 * phiEigen m φ := by
      simpa [lzSqOp_def] using lzSqOp_phiEigen m φ
    have hval : centralHamiltonian3DOp V (sepWave R P m) r θ φ = C * phiEigen m φ :=
      congrFun hH_phi φ
    rw [hval]
    linear_combination C * hphi
  rw [hLz, hH_const, hLH, sub_self]

/-- Commutation `[L^2, L_z^2] = 0` on any separated wavefunction `sepWave R P m`. -/
theorem comm_lSq3DOp_lzSq3DOp_sepWave (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    lSq3DOp (lzSq3DOp (sepWave R P m)) r θ φ -
      lzSq3DOp (lSq3DOp (sepWave R P m)) r θ φ = 0 := by
  have hLz : lzSq3DOp (sepWave R P m) = sepWave (fun u ↦ (m : ℂ) ^ 2 * R u) P m := by
    funext u t p
    rw [lzSq3DOp_sepWave, sepWave_def, sepWave_def]
    ring
  have hL : lSq3DOp (sepWave R P m) = sepWave R (lSqReducedOp (m : ℂ) P) m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ lSq3DOp_sepWave R P m u t p
  rw [hLz, hL, lSq3DOp_sepWave, lzSq3DOp_sepWave, sepWave_def]
  ring

/-! ### 2. Full 3D Quantum Harmonic Oscillator symmetries and eigenfunction tower -/

/-- The full 3D isotropic harmonic oscillator Schrödinger Hamiltonian in spherical coordinates. -/
noncomputable def hoHamiltonian3DOp (ω : ℝ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  centralHamiltonian3DOp (hoPotential ω) Ψ r θ φ

/-- Definitional expansion of `hoHamiltonian3DOp`. -/
theorem hoHamiltonian3DOp_def (ω : ℝ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    hoHamiltonian3DOp ω Ψ r θ φ = centralHamiltonian3DOp (hoPotential ω) Ψ r θ φ := rfl

/-- The 3D harmonic oscillator raising radial-polar symmetry operator
`S^+_{r,l,θ} = Σ^+_{r,l} Λ^+_{l,θ} Λ^+_{l-1,θ}`. -/
noncomputable def hoSymPlus3DOp (ω : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  hoShiftPlusOp ω l
    (fun u ↦ thetaLadderPlusOp l (thetaLadderPlusOp (l - 1) (fun t ↦ Ψ u t φ)) θ) r

/-- Definitional expansion of `hoSymPlus3DOp`. -/
theorem hoSymPlus3DOp_def (ω : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    hoSymPlus3DOp ω l Ψ r θ φ =
      hoShiftPlusOp ω l
        (fun u ↦ thetaLadderPlusOp l (thetaLadderPlusOp (l - 1) (fun t ↦ Ψ u t φ)) θ) r := rfl

/-- The 3D harmonic oscillator lowering radial-polar symmetry operator
`S^-_{r,l,θ} = Σ^-_{r,l} Λ^-_{l-1,θ} Λ^-_{l,θ}`. -/
noncomputable def hoSymMinus3DOp (ω : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  hoShiftMinusOp ω l
    (fun u ↦ thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l (fun t ↦ Ψ u t φ)) θ) r

/-- Definitional expansion of `hoSymMinus3DOp`. -/
theorem hoSymMinus3DOp_def (ω : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    hoSymMinus3DOp ω l Ψ r θ φ =
      hoShiftMinusOp ω l
        (fun u ↦ thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l (fun t ↦ Ψ u t φ)) θ) r := rfl

/-- The 3D harmonic oscillator radial energy-raising ladder operator `Λ^+_{l,r}` acting on `Ψ`. -/
noncomputable def hoLadderPlus3DOp (ω : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  hoLadderPlusOp ω l (fun u ↦ Ψ u θ φ) r

/-- Definitional expansion of `hoLadderPlus3DOp`. -/
theorem hoLadderPlus3DOp_def (ω : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    hoLadderPlus3DOp ω l Ψ r θ φ = hoLadderPlusOp ω l (fun u ↦ Ψ u θ φ) r := rfl

/-- The 3D harmonic oscillator radial energy-lowering ladder operator `Λ^-_{l,r}` acting on `Ψ`. -/
noncomputable def hoLadderMinus3DOp (ω : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  hoLadderMinusOp ω l (fun u ↦ Ψ u θ φ) r

/-- Definitional expansion of `hoLadderMinus3DOp`. -/
theorem hoLadderMinus3DOp_def (ω : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    hoLadderMinus3DOp ω l Ψ r θ φ = hoLadderMinusOp ω l (fun u ↦ Ψ u θ φ) r := rfl

/-- Separation of `hoSymPlus3DOp` on `sepWave R P m`: shifts both radial and polar factors
by two angular-momentum units (`l ↦ l + 2`). -/
theorem hoSymPlus3DOp_sepWave (ω : ℝ) (l : ℂ) (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    hoSymPlus3DOp ω (l + 2) (sepWave R P m) r θ φ =
      sepWave (hoShiftPlusOp ω (l + 2) R)
        (thetaLadderPlusOp (l + 2) (thetaLadderPlusOp (l + 1) P)) m r θ φ := by
  have h1 : ∀ u : ℝ,
      thetaLadderPlusOp (l + 2)
          (thetaLadderPlusOp (l + 2 - 1) (fun t ↦ sepWave R P m u t φ)) θ =
        (thetaLadderPlusOp (l + 2) (thetaLadderPlusOp (l + 1) P) θ * phiEigen m φ) * R u := by
    intro u
    have hslice : (fun t ↦ sepWave R P m u t φ) = fun t ↦ (R u * phiEigen m φ) * P t :=
      funext fun t ↦ by rw [sepWave_def]; ring
    have hsub : l + 2 - 1 = l + 1 := by ring
    have hinner : thetaLadderPlusOp (l + 1) (fun t ↦ (R u * phiEigen m φ) * P t) =
        fun t ↦ (R u * phiEigen m φ) * thetaLadderPlusOp (l + 1) P t :=
      funext fun t ↦ thetaLadderPlusOp_const_mul (l + 1) (R u * phiEigen m φ) P t
    rw [hslice, hsub, hinner, thetaLadderPlusOp_const_mul]
    ring
  rw [hoSymPlus3DOp_def, show (fun u ↦ thetaLadderPlusOp (l + 2)
      (thetaLadderPlusOp (l + 2 - 1) (fun t ↦ sepWave R P m u t φ)) θ) =
      fun u ↦ (thetaLadderPlusOp (l + 2) (thetaLadderPlusOp (l + 1) P) θ * phiEigen m φ) * R u
      from funext h1, hoShiftPlusOp_const_mul, sepWave_def]
  ring

/-- Separation of `hoSymMinus3DOp` on `sepWave R P m`: shifts both radial and polar factors
down by two angular-momentum units (`l ↦ l - 2`). -/
theorem hoSymMinus3DOp_sepWave (ω : ℝ) (l : ℂ) (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    hoSymMinus3DOp ω l (sepWave R P m) r θ φ =
      sepWave (hoShiftMinusOp ω l R)
        (thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l P)) m r θ φ := by
  have h1 : ∀ u : ℝ,
      thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l (fun t ↦ sepWave R P m u t φ)) θ =
        (thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l P) θ * phiEigen m φ) * R u := by
    intro u
    have hslice : (fun t ↦ sepWave R P m u t φ) = fun t ↦ (R u * phiEigen m φ) * P t :=
      funext fun t ↦ by rw [sepWave_def]; ring
    have hinner : thetaLadderMinusOp l (fun t ↦ (R u * phiEigen m φ) * P t) =
        fun t ↦ (R u * phiEigen m φ) * thetaLadderMinusOp l P t :=
      funext fun t ↦ thetaLadderMinusOp_const_mul l (R u * phiEigen m φ) P t
    rw [hslice, hinner, thetaLadderMinusOp_const_mul]
    ring
  rw [hoSymMinus3DOp_def, show (fun u ↦ thetaLadderMinusOp (l - 1)
      (thetaLadderMinusOp l (fun t ↦ sepWave R P m u t φ)) θ) =
      fun u ↦ (thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l P) θ * phiEigen m φ) * R u
      from funext h1, hoShiftMinusOp_const_mul, sepWave_def]
  ring

/-- Separation of `hoLadderPlus3DOp` on `sepWave R P m`. -/
theorem hoLadderPlus3DOp_sepWave (ω : ℝ) (l : ℂ) (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    hoLadderPlus3DOp ω l (sepWave R P m) r θ φ =
      sepWave (hoLadderPlusOp ω l R) P m r θ φ := by
  have hslice : (fun u ↦ sepWave R P m u θ φ) = fun u ↦ (P θ * phiEigen m φ) * R u :=
    funext fun u ↦ by rw [sepWave_def]; ring
  rw [hoLadderPlus3DOp_def, hslice, hoLadderPlusOp_const_mul, sepWave_def]
  ring

/-- Separation of `hoLadderMinus3DOp` on `sepWave R P m`. -/
theorem hoLadderMinus3DOp_sepWave (ω : ℝ) (l : ℂ) (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    hoLadderMinus3DOp ω l (sepWave R P m) r θ φ =
      sepWave (hoLadderMinusOp ω l R) P m r θ φ := by
  have hslice : (fun u ↦ sepWave R P m u θ φ) = fun u ↦ (P θ * phiEigen m φ) * R u :=
    funext fun u ↦ by rw [sepWave_def]; ring
  rw [hoLadderMinus3DOp_def, hslice, hoLadderMinusOp_const_mul, sepWave_def]
  ring

private lemma lSqReducedOp_thetaLadderPlusOp_twice (l m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 4 P θ)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp m P t = l * (l + 1) * P t) :
    (∀ᶠ t in 𝓝 θ,
      lSqReducedOp m (thetaLadderPlusOp (l + 1) P) t =
        (l + 1) * (l + 2) * thetaLadderPlusOp (l + 1) P t) ∧
    lSqReducedOp m (thetaLadderPlusOp (l + 2) (thetaLadderPlusOp (l + 1) P)) θ =
      (l + 2) * (l + 3) * thetaLadderPlusOp (l + 2) (thetaLadderPlusOp (l + 1) P) θ := by
  have hsin_ev : ∀ᶠ t in 𝓝 θ, Real.sin t ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hsin
  have hP1_ev : ∀ᶠ t in 𝓝 θ,
      lSqReducedOp m (thetaLadderPlusOp (l + 1) P) t =
        (l + 1) * (l + 2) * thetaLadderPlusOp (l + 1) P t := by
    filter_upwards [hsin_ev, hP.eventually (by simp), hPeig.eventually_nhds] with t ht hPt hEt
    have hstep := (lSqReducedOp_thetaLadderPlusOp_of_eigen (l + 1) m ht
      (hPt.of_le (by norm_num)) (by simpa [add_sub_cancel_right] using hEt)).1
    simpa [add_assoc, one_add_one_eq_two] using hstep
  have hP1_C3 : ContDiffAt ℝ 3 (thetaLadderPlusOp (l + 1) P) θ :=
    contDiffAt_thetaLadderPlusOp (l + 1) hP (by norm_num)
  have hP2 := (lSqReducedOp_thetaLadderPlusOp_of_eigen (l + 2) m hsin hP1_C3
    (by
      filter_upwards [hP1_ev] with t ht
      rw [show l + 2 - 1 = l + 1 by ring]
      exact ht)).1
  exact ⟨hP1_ev, by simpa [show l + 2 + 1 = l + 3 by ring] using hP2⟩

private lemma lSqReducedOp_thetaLadderMinusOp_twice (l m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 4 P θ)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp m P t = l * (l + 1) * P t) :
    lSqReducedOp m (thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l P)) θ =
      (l - 2) * (l - 1) * thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l P) θ := by
  have hsin_ev : ∀ᶠ t in 𝓝 θ, Real.sin t ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hsin
  have hP1_ev : ∀ᶠ t in 𝓝 θ,
      lSqReducedOp m (thetaLadderMinusOp l P) t =
        (l - 1) * l * thetaLadderMinusOp l P t := by
    filter_upwards [hsin_ev, hP.eventually (by simp), hPeig.eventually_nhds] with t ht hPt hEt
    exact (lSqReducedOp_thetaLadderMinusOp_of_eigen l m ht (hPt.of_le (by norm_num)) hEt).1
  have hP1_C3 : ContDiffAt ℝ 3 (thetaLadderMinusOp l P) θ :=
    contDiffAt_thetaLadderMinusOp l hP (by norm_num)
  have hP2 := (lSqReducedOp_thetaLadderMinusOp_of_eigen (l - 1) m hsin hP1_C3
    (by simpa [sub_add_cancel] using hP1_ev)).1
  simpa [show l - 1 - 1 = l - 2 by ring] using hP2

/-- 3D harmonic oscillator raising symmetry theorem: `hoSymPlus3DOp ω (l + 2)` maps a local
joint `(H_HO, L^2, L_z)` eigenfunction with eigenvalues `(E, l(l+1), m)` to a joint eigenfunction
with eigenvalues `(E, (l+2)(l+3), m)`. -/
theorem hoSymPlus3DOp_eigen (ω : ℝ) (E l : ℂ) (m : ℤ) {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r)
    (hReig : ∀ᶠ u in 𝓝 r, hoRadialOp ω l R u = E * R u)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 4 P θ)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp (m : ℂ) P t = l * (l + 1) * P t) :
    let Ψ' := hoSymPlus3DOp ω (l + 2) (sepWave R P m)
    hoHamiltonian3DOp ω Ψ' r θ φ = E * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = (l + 2) * (l + 3) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = (m : ℂ) * Ψ' r θ φ := by
  have hΨ' : hoSymPlus3DOp ω (l + 2) (sepWave R P m) =
      sepWave (hoShiftPlusOp ω (l + 2) R)
        (thetaLadderPlusOp (l + 2) (thetaLadderPlusOp (l + 1) P)) m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ hoSymPlus3DOp_sepWave ω l R P m u t p
  have hR' : hoRadialOp ω (l + 2) (hoShiftPlusOp ω (l + 2) R) r =
      E * hoShiftPlusOp ω (l + 2) R r := by
    rw [← intertwine_hoShiftPlusOp_hoRadialOp hr hR, hoShiftPlusOp_congr hReig,
      hoShiftPlusOp_const_mul]
  have hP' := (lSqReducedOp_thetaLadderPlusOp_twice l (m : ℂ) hsin hP hPeig).2
  dsimp only
  rw [hΨ']
  refine ⟨?_, ?_, lz3DOp_sepWave _ _ _ _ _ _⟩
  · rw [hoHamiltonian3DOp_def,
      centralHamiltonian3DOp_sepWave (hoPotential ω) (l + 2) m _ _ φ
        (by simpa [show l + 2 + 1 = l + 3 by ring] using hP'),
      ← hoRadialOp_def, hR', sepWave_def]
    ring
  · rw [lSq3DOp_sepWave, hP', sepWave_def]
    ring

/-- 3D harmonic oscillator lowering symmetry theorem: `hoSymMinus3DOp ω l` maps a local joint
`(H_HO, L^2, L_z)` eigenfunction with eigenvalues `(E, l(l+1), m)` to a joint eigenfunction with
eigenvalues `(E, (l-2)(l-1), m)`. -/
theorem hoSymMinus3DOp_eigen (ω : ℝ) (E l : ℂ) (m : ℤ) {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r)
    (hReig : ∀ᶠ u in 𝓝 r, hoRadialOp ω l R u = E * R u)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 4 P θ)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp (m : ℂ) P t = l * (l + 1) * P t) :
    let Ψ' := hoSymMinus3DOp ω l (sepWave R P m)
    hoHamiltonian3DOp ω Ψ' r θ φ = E * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = (l - 2) * (l - 1) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = (m : ℂ) * Ψ' r θ φ := by
  have hΨ' : hoSymMinus3DOp ω l (sepWave R P m) =
      sepWave (hoShiftMinusOp ω l R)
        (thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l P)) m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ hoSymMinus3DOp_sepWave ω l R P m u t p
  have hR' : hoRadialOp ω (l - 2) (hoShiftMinusOp ω l R) r = E * hoShiftMinusOp ω l R r := by
    rw [← intertwine_hoShiftMinusOp_hoRadialOp hr hR, hoShiftMinusOp_congr hReig,
      hoShiftMinusOp_const_mul]
  have hP' := lSqReducedOp_thetaLadderMinusOp_twice l (m : ℂ) hsin hP hPeig
  dsimp only
  rw [hΨ']
  refine ⟨?_, ?_, lz3DOp_sepWave _ _ _ _ _ _⟩
  · rw [hoHamiltonian3DOp_def,
      centralHamiltonian3DOp_sepWave (hoPotential ω) (l - 2) m _ _ φ
        (by simpa [show l - 2 + 1 = l - 1 by ring] using hP'),
      ← hoRadialOp_def, hR', sepWave_def]
    ring
  · rw [lSq3DOp_sepWave, hP', sepWave_def]
    ring

/-- Algebraic dependence of the symmetry product `S^-_{r,l+2,θ} S^+_{r,l+2,θ}` on the involutive
eigenvalues `(E, l, m)` for the 3D harmonic oscillator. -/
theorem hoSymMinus3DOp_comp_hoSymPlus3DOp_eigen (ω : ℝ) (E l : ℂ) (m : ℤ)
    {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r)
    (hReig : ∀ᶠ u in 𝓝 r, hoRadialOp ω l R u = E * R u)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 4 P θ)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp (m : ℂ) P t = l * (l + 1) * P t) :
    hoSymMinus3DOp ω (l + 2) (hoSymPlus3DOp ω (l + 2) (sepWave R P m)) r θ φ =
      (E ^ 2 - ((ω : ℂ) / 2 * (2 * l + 3)) ^ 2) *
        (((l + 1) ^ 2 - (m : ℂ) ^ 2) * ((l + 2) ^ 2 - (m : ℂ) ^ 2)) *
        sepWave R P m r θ φ := by
  have hplus : hoSymPlus3DOp ω (l + 2) (sepWave R P m) =
      sepWave (hoShiftPlusOp ω (l + 2) R)
        (thetaLadderPlusOp (l + 2) (thetaLadderPlusOp (l + 1) P)) m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ hoSymPlus3DOp_sepWave ω l R P m u t p
  rw [hplus, hoSymMinus3DOp_sepWave, sepWave_def, sepWave_def]
  have hrad : hoShiftMinusOp ω (l + 2) (hoShiftPlusOp ω (l + 2) R) r =
      (E ^ 2 - ((ω : ℂ) / 2 * (2 * l + 3)) ^ 2) * R r := by
    rw [hoShiftMinusOp_comp_hoShiftPlusOp hr hR, hoRadialOp_congr hReig, hoRadialOp_const_mul,
      hReig.self_of_nhds]
    ring
  have hP1_eig := (lSqReducedOp_thetaLadderPlusOp_twice l (m : ℂ) hsin hP hPeig).1
  have hP1_C3 : ContDiffAt ℝ 3 (thetaLadderPlusOp (l + 1) P) θ :=
    contDiffAt_thetaLadderPlusOp (l + 1) hP (by norm_num)
  have hsin_ev : ∀ᶠ t in 𝓝 θ, Real.sin t ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hsin
  have hstep2_ev :
      thetaLadderMinusOp (l + 2) (thetaLadderPlusOp (l + 2) (thetaLadderPlusOp (l + 1) P)) =ᶠ[𝓝 θ]
        fun t ↦ ((l + 2) ^ 2 - (m : ℂ) ^ 2) * thetaLadderPlusOp (l + 1) P t := by
    filter_upwards [hsin_ev, hP1_C3.eventually (by simp), hP1_eig] with t ht hPt hEt
    have hfac := thetaLadderMinusOp_comp_thetaLadderPlusOp (l + 2) (hPt.of_le (by norm_num))
    rw [show l + 2 - 1 = l + 1 by ring] at hfac
    have haux := (thetaAuxOp_eq_iff_lSqReducedOp (l + 1) (m : ℂ)
      (thetaLadderPlusOp (l + 1) P) ht).mpr (by simpa [show l + 1 + 1 = l + 2 by ring] using hEt)
    linear_combination hfac + haux
  have hpol :
      thetaLadderMinusOp (l + 2 - 1)
          (thetaLadderMinusOp (l + 2)
            (thetaLadderPlusOp (l + 2) (thetaLadderPlusOp (l + 1) P))) θ =
        (((l + 1) ^ 2 - (m : ℂ) ^ 2) * ((l + 2) ^ 2 - (m : ℂ) ^ 2)) * P θ := by
    rw [show l + 2 - 1 = l + 1 by ring, thetaLadderMinusOp_congr hstep2_ev,
      thetaLadderMinusOp_const_mul]
    have hfac1 := thetaLadderMinusOp_comp_thetaLadderPlusOp (l + 1) (hP.of_le (by norm_num))
    rw [add_sub_cancel_right] at hfac1
    have haux1 := (thetaAuxOp_eq_iff_lSqReducedOp l (m : ℂ) P hsin).mpr hPeig.self_of_nhds
    have h1 : thetaLadderMinusOp (l + 1) (thetaLadderPlusOp (l + 1) P) θ =
        ((l + 1) ^ 2 - (m : ℂ) ^ 2) * P θ := by
      linear_combination hfac1 + haux1
    rw [h1]
    ring
  rw [hrad, hpol]
  ring

/-- The even-sector 3D harmonic oscillator ground state `Ψ^e_0 = Ψ_{0,0,0}`. -/
noncomputable def hoEvenGround3D (ω : ℝ) : ℝ → ℝ → ℝ → ℂ :=
  sepWave (hoMaxAngState ω 0) (genLegendre 0) 0

/-- Definitional expansion of `hoEvenGround3D`. -/
theorem hoEvenGround3D_def (ω : ℝ) (r θ φ : ℝ) :
    hoEvenGround3D ω r θ φ = sepWave (hoMaxAngState ω 0) (genLegendre 0) 0 r θ φ := rfl

/-- The odd-sector 3D harmonic oscillator ground state `Ψ^o_0 = Ψ_{1,1,0}`. -/
noncomputable def hoOddGround3D (ω : ℝ) : ℝ → ℝ → ℝ → ℂ :=
  sepWave (hoMaxAngState ω 1) (genLegendre 1) 0

/-- Definitional expansion of `hoOddGround3D`. -/
theorem hoOddGround3D_def (ω : ℝ) (r θ φ : ℝ) :
    hoOddGround3D ω r θ φ = sepWave (hoMaxAngState ω 1) (genLegendre 1) 0 r θ φ := rfl

/-- The even HO ground state is annihilated by `hoLadderMinus3DOp ω 0` for `r ≠ 0`. -/
theorem hoLadderMinus3DOp_hoEvenGround3D (ω : ℝ) {r : ℝ} (θ φ : ℝ) (hr : r ≠ 0) :
    hoLadderMinus3DOp ω 0 (hoEvenGround3D ω) r θ φ = 0 := by
  rw [hoEvenGround3D, hoLadderMinus3DOp_sepWave, sepWave_def,
    hoLadderMinusOp_hoMaxAngState_zero ω hr]
  ring

/-- The even HO ground state is annihilated by `hoSymMinus3DOp ω 0`. -/
theorem hoSymMinus3DOp_hoEvenGround3D (ω : ℝ) (r θ φ : ℝ) :
    hoSymMinus3DOp ω 0 (hoEvenGround3D ω) r θ φ = 0 := by
  have h0 : thetaLadderMinusOp 0 (genLegendre 0) = fun _ ↦ 0 := by
    funext t
    have hgen : genLegendre 0 = fun _ ↦ (1 : ℂ) := funext genLegendre_zero
    rw [hgen, thetaLadderMinusOp_one]
  rw [hoEvenGround3D, hoSymMinus3DOp_sepWave, sepWave_def, h0, thetaLadderMinusOp_def,
    deriv_const]
  ring

/-- The even HO ground state is an eigenfunction of `hoHamiltonian3DOp ω` with eigenvalue
`E_0 = 3 ω / 2`. -/
theorem hoHamiltonian3DOp_hoEvenGround3D (ω : ℝ) {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    hoHamiltonian3DOp ω (hoEvenGround3D ω) r θ φ =
      hoEnergy ω 0 * hoEvenGround3D ω r θ φ := by
  have hP : lSqReducedOp ((0 : ℤ) : ℂ) (genLegendre 0) θ = 0 * (0 + 1) * genLegendre 0 θ := by
    simpa using lSqReducedOp_genLegendre 0 hsin
  rw [hoEvenGround3D, hoHamiltonian3DOp_def,
    centralHamiltonian3DOp_sepWave (hoPotential ω) 0 0 _ _ φ hP, ← hoRadialOp_def]
  have hR := hoRadialOp_hoMaxAngState ω 0 hr
  simp only [Nat.cast_zero] at hR
  rw [hR, sepWave_def]
  ring

/-- The even HO ground state is an eigenfunction of `lSq3DOp` with eigenvalue `0`. -/
theorem lSq3DOp_hoEvenGround3D (ω : ℝ) (r : ℝ) {θ : ℝ} (φ : ℝ) (hsin : Real.sin θ ≠ 0) :
    lSq3DOp (hoEvenGround3D ω) r θ φ = 0 := by
  have hP := lSqReducedOp_genLegendre 0 hsin
  rw [hoEvenGround3D, lSq3DOp_sepWave]
  simp only [Int.cast_zero]
  rw [hP]
  ring

/-- The even HO ground state is an eigenfunction of `lz3DOp` with eigenvalue `0`. -/
theorem lz3DOp_hoEvenGround3D (ω : ℝ) (r θ φ : ℝ) :
    lz3DOp (hoEvenGround3D ω) r θ φ = 0 := by
  rw [hoEvenGround3D, lz3DOp_sepWave]
  simp

/-- The odd HO ground state is annihilated by `hoLadderMinus3DOp ω 1` for `r ≠ 0`. -/
theorem hoLadderMinus3DOp_hoOddGround3D (ω : ℝ) {r : ℝ} (θ φ : ℝ) (hr : r ≠ 0) :
    hoLadderMinus3DOp ω 1 (hoOddGround3D ω) r θ φ = 0 := by
  rw [hoOddGround3D, hoLadderMinus3DOp_sepWave, sepWave_def,
    hoLadderMinusOp_hoMaxAngState_one ω hr]
  ring

/-- The odd HO ground state is annihilated by `hoSymMinus3DOp ω 1`. -/
theorem hoSymMinus3DOp_hoOddGround3D (ω : ℝ) (r θ φ : ℝ) :
    hoSymMinus3DOp ω 1 (hoOddGround3D ω) r θ φ = 0 := by
  have h1 : thetaLadderMinusOp 1 (genLegendre 1) = fun _ ↦ 1 := by
    funext t
    rw [show genLegendre 1 = fun u ↦ (Real.cos u : ℂ) from funext genLegendre_one,
      thetaLadderMinusOp_one_cos]
  rw [hoOddGround3D, hoSymMinus3DOp_sepWave, sepWave_def, h1, sub_self,
    thetaLadderMinusOp_one]
  ring

/-- The odd HO ground state is an eigenfunction of `hoHamiltonian3DOp ω` with eigenvalue
`E_1 = 5 ω / 2`. -/
theorem hoHamiltonian3DOp_hoOddGround3D (ω : ℝ) {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    hoHamiltonian3DOp ω (hoOddGround3D ω) r θ φ =
      hoEnergy ω 1 * hoOddGround3D ω r θ φ := by
  have hP : lSqReducedOp ((0 : ℤ) : ℂ) (genLegendre 1) θ = 1 * (1 + 1) * genLegendre 1 θ := by
    simpa using lSqReducedOp_genLegendre 1 hsin
  rw [hoOddGround3D, hoHamiltonian3DOp_def,
    centralHamiltonian3DOp_sepWave (hoPotential ω) 1 0 _ _ φ hP, ← hoRadialOp_def]
  have hR := hoRadialOp_hoMaxAngState ω 1 hr
  simp only [Nat.cast_one] at hR
  rw [hR, sepWave_def]
  ring

/-- The odd HO ground state is an eigenfunction of `lSq3DOp` with eigenvalue `1 * (1 + 1) = 2`. -/
theorem lSq3DOp_hoOddGround3D (ω : ℝ) (r : ℝ) {θ : ℝ} (φ : ℝ) (hsin : Real.sin θ ≠ 0) :
    lSq3DOp (hoOddGround3D ω) r θ φ = 2 * hoOddGround3D ω r θ φ := by
  have hP := lSqReducedOp_genLegendre 1 hsin
  rw [hoOddGround3D, lSq3DOp_sepWave]
  simp only [Int.cast_zero]
  rw [hP, sepWave_def]
  norm_num
  ring

/-- The odd HO ground state is an eigenfunction of `lz3DOp` with eigenvalue `0`. -/
theorem lz3DOp_hoOddGround3D (ω : ℝ) (r θ φ : ℝ) :
    lz3DOp (hoOddGround3D ω) r θ φ = 0 := by
  rw [hoOddGround3D, lz3DOp_sepWave]
  simp

/-- Nonvanishing witness for the odd HO ground state at `(r, θ, φ) = (1, π / 4, 0)`. -/
theorem hoOddGround3D_ne_zero (ω : ℝ) :
    hoOddGround3D ω 1 (Real.pi / 4) 0 ≠ 0 := by
  rw [hoOddGround3D_def, sepWave_def, genLegendre_one, phiEigen_apply_zero, mul_one]
  have hcos : (Real.cos (Real.pi / 4) : ℂ) ≠ 0 := by
    rw [Real.cos_pi_div_four]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero (hoMaxAngState_ne_zero ω 1) hcos

/-- Even-sector radial HO eigenstates `R_{2n}^{2k}` generated from `hoEvenRadialState ω n` by
iterated application of the angular-momentum raising shift `hoShiftPlusOp ω (2 * (k + 1))`. -/
noncomputable def hoEvenRadialAt (ω : ℝ) (n : ℕ) : ℕ → ℝ → ℂ
  | 0 => hoEvenRadialState ω n
  | k + 1 => hoShiftPlusOp ω (2 * ((k : ℂ) + 1)) (hoEvenRadialAt ω n k)

/-- Base case `k = 0` of `hoEvenRadialAt`. -/
@[simp]
theorem hoEvenRadialAt_zero (ω : ℝ) (n : ℕ) :
    hoEvenRadialAt ω n 0 = hoEvenRadialState ω n := rfl

/-- Recursive step of `hoEvenRadialAt`. -/
@[simp]
theorem hoEvenRadialAt_succ (ω : ℝ) (n k : ℕ) :
    hoEvenRadialAt ω n (k + 1) =
      hoShiftPlusOp ω (2 * ((k : ℂ) + 1)) (hoEvenRadialAt ω n k) := rfl

/-- Every generated even-sector radial HO state `hoEvenRadialAt ω n k` is `C^⊤` at `r ≠ 0`. -/
theorem contDiffAt_hoEvenRadialAt (ω : ℝ) (n k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ⊤ (hoEvenRadialAt ω n k) r := by
  induction k with
  | zero => exact contDiffAt_hoEvenRadialState ω n hr
  | succ k ih => exact contDiffAt_top_hoShiftPlusOp ω (2 * ((k : ℂ) + 1)) hr ih

/-- Every generated even-sector radial HO state `hoEvenRadialAt ω n k` satisfies the reduced
radial HO eigenvalue equation with `l = 2 k` and energy `E_{2 n}` for `r ≠ 0`. -/
theorem hoRadialOp_hoEvenRadialAt (ω : ℝ) (n k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    hoRadialOp ω ((2 * k : ℕ) : ℂ) (hoEvenRadialAt ω n k) r =
      hoEnergy ω (2 * n) * hoEvenRadialAt ω n k r := by
  induction k generalizing r with
  | zero =>
    simpa using hoRadialOp_hoEvenRadialState ω n hr
  | succ k ih =>
    have hC4 : ContDiffAt ℝ 4 (hoEvenRadialAt ω n k) r :=
      (contDiffAt_hoEvenRadialAt ω n k hr).of_le (by simp)
    have hev : hoRadialOp ω ((2 * k : ℕ) : ℂ) (hoEvenRadialAt ω n k) =ᶠ[𝓝 r]
        fun u ↦ hoEnergy ω (2 * n) * hoEvenRadialAt ω n k u := by
      filter_upwards [isOpen_ne.mem_nhds hr] with u hu
      exact ih hu
    have hl : ((2 * (k + 1) : ℕ) : ℂ) = ((2 * k : ℕ) : ℂ) + 2 := by push_cast; ring
    have hshift : 2 * ((k : ℂ) + 1) = ((2 * k : ℕ) : ℂ) + 2 := by push_cast; ring
    rw [hoEvenRadialAt_succ, hl, hshift,
      ← intertwine_hoShiftPlusOp_hoRadialOp hr hC4,
      hoShiftPlusOp_congr hev, hoShiftPlusOp_const_mul]

/-- Generated even-sector 3D harmonic oscillator eigenstates `Ψ_{2n, 2k, m}`. -/
noncomputable def hoEvenState3D (ω : ℝ) (n k m : ℕ) : ℝ → ℝ → ℝ → ℂ :=
  sepWave (hoEvenRadialAt ω n k) (genAssocLegendre (2 * k) m) (m : ℤ)

/-- Definitional expansion of `hoEvenState3D`. -/
theorem hoEvenState3D_def (ω : ℝ) (n k m : ℕ) (r θ φ : ℝ) :
    hoEvenState3D ω n k m r θ φ =
      sepWave (hoEvenRadialAt ω n k) (genAssocLegendre (2 * k) m) (m : ℤ) r θ φ := rfl

/-- Every generated even-sector 3D HO state `hoEvenState3D ω n k m` is an eigenfunction of
`hoHamiltonian3DOp ω` with eigenvalue `hoEnergy ω (2 * n)`. -/
theorem hoHamiltonian3DOp_hoEvenState3D (ω : ℝ) (n k m : ℕ) {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    hoHamiltonian3DOp ω (hoEvenState3D ω n k m) r θ φ =
      hoEnergy ω (2 * n) * hoEvenState3D ω n k m r θ φ := by
  have hP : lSqReducedOp ((m : ℤ) : ℂ) (genAssocLegendre (2 * k) m) θ =
      ((2 * k : ℕ) : ℂ) * (((2 * k : ℕ) : ℂ) + 1) * genAssocLegendre (2 * k) m θ := by
    simpa using lSqReducedOp_genAssocLegendre (2 * k) m hsin
  rw [hoEvenState3D, hoHamiltonian3DOp_def,
    centralHamiltonian3DOp_sepWave (hoPotential ω) ((2 * k : ℕ) : ℂ) (m : ℤ) _ _ φ hP,
    ← hoRadialOp_def, hoRadialOp_hoEvenRadialAt ω n k hr, sepWave_def]
  ring

/-- Every generated even-sector 3D HO state `hoEvenState3D ω n k m` is an eigenfunction of
`lSq3DOp` with eigenvalue `(2 k)(2 k + 1)`. -/
theorem lSq3DOp_hoEvenState3D (ω : ℝ) (n k m : ℕ) (r : ℝ) {θ : ℝ} (φ : ℝ)
    (hsin : Real.sin θ ≠ 0) :
    lSq3DOp (hoEvenState3D ω n k m) r θ φ =
      ((2 * k : ℕ) : ℂ) * (((2 * k : ℕ) : ℂ) + 1) * hoEvenState3D ω n k m r θ φ := by
  have hP := lSqReducedOp_genAssocLegendre (2 * k) m hsin
  rw [hoEvenState3D, lSq3DOp_sepWave]
  simp only [Int.cast_natCast]
  rw [hP, sepWave_def]
  ring

/-- Every generated even-sector 3D HO state `hoEvenState3D ω n k m` is an eigenfunction of
`lz3DOp` with eigenvalue `m`. -/
theorem lz3DOp_hoEvenState3D (ω : ℝ) (n k m : ℕ) (r θ φ : ℝ) :
    lz3DOp (hoEvenState3D ω n k m) r θ φ = (m : ℂ) * hoEvenState3D ω n k m r θ φ := by
  rw [hoEvenState3D, lz3DOp_sepWave]
  simp

/-- Nonvanishing witness for `hoEvenState3D ω 0 0 0` at `(r, θ, φ) = (1, π / 2, 0)`. -/
theorem hoEvenState3D_zero_zero_zero_ne_zero (ω : ℝ) :
    hoEvenState3D ω 0 0 0 1 (Real.pi / 2) 0 ≠ 0 := by
  rw [hoEvenState3D_def, sepWave_def, hoEvenRadialAt_zero, hoEvenRadialState_zero,
    Nat.mul_zero, genAssocLegendre_zero, genLegendre_zero, phiEigen_apply_zero, mul_one, mul_one]
  exact hoMaxAngState_ne_zero ω 0

/-! ### 3. Full 3D Quantum Kepler–Coulomb symmetries and eigenfunction tower -/

/-- The full 3D quantum Kepler–Coulomb Schrödinger Hamiltonian in spherical coordinates with
attractive coupling `k : ℝ`: `V(r) = -k / r`. -/
noncomputable def kcHamiltonian3DOp (k : ℝ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  centralHamiltonian3DOp (fun u ↦ -((k : ℂ) / (u : ℂ))) Ψ r θ φ

/-- Definitional expansion of `kcHamiltonian3DOp`. -/
theorem kcHamiltonian3DOp_def (k : ℝ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    kcHamiltonian3DOp k Ψ r θ φ =
      centralHamiltonian3DOp (fun u ↦ -((k : ℂ) / (u : ℂ))) Ψ r θ φ := rfl

/-- The 3D Kepler–Coulomb raising radial-polar symmetry operator
`S^+_{r,l,θ} = Σ^+_{r,l} Λ^+_{l,θ}`. -/
noncomputable def kcSymPlus3DOp (k : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  kcShiftPlusOp k l (fun u ↦ thetaLadderPlusOp l (fun t ↦ Ψ u t φ) θ) r

/-- Definitional expansion of `kcSymPlus3DOp`. -/
theorem kcSymPlus3DOp_def (k : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    kcSymPlus3DOp k l Ψ r θ φ =
      kcShiftPlusOp k l (fun u ↦ thetaLadderPlusOp l (fun t ↦ Ψ u t φ) θ) r := rfl

/-- The 3D Kepler–Coulomb lowering radial-polar symmetry operator
`S^-_{r,l,θ} = Σ^-_{r,l} Λ^-_{l,θ}`. -/
noncomputable def kcSymMinus3DOp (k : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  kcShiftMinusOp k l (fun u ↦ thetaLadderMinusOp l (fun t ↦ Ψ u t φ) θ) r

/-- Definitional expansion of `kcSymMinus3DOp`. -/
theorem kcSymMinus3DOp_def (k : ℝ) (l : ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    kcSymMinus3DOp k l Ψ r θ φ =
      kcShiftMinusOp k l (fun u ↦ thetaLadderMinusOp l (fun t ↦ Ψ u t φ) θ) r := rfl

/-- Separation of `kcSymPlus3DOp` on `sepWave R P m`. -/
theorem kcSymPlus3DOp_sepWave (k : ℝ) (l : ℂ) (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    kcSymPlus3DOp k l (sepWave R P m) r θ φ =
      sepWave (kcShiftPlusOp k l R) (thetaLadderPlusOp l P) m r θ φ := by
  have h1 : ∀ u : ℝ,
      thetaLadderPlusOp l (fun t ↦ sepWave R P m u t φ) θ =
        (thetaLadderPlusOp l P θ * phiEigen m φ) * R u := by
    intro u
    have hslice : (fun t ↦ sepWave R P m u t φ) = fun t ↦ (R u * phiEigen m φ) * P t :=
      funext fun t ↦ by rw [sepWave_def]; ring
    rw [hslice, thetaLadderPlusOp_const_mul]
    ring
  rw [kcSymPlus3DOp_def, show (fun u ↦ thetaLadderPlusOp l (fun t ↦ sepWave R P m u t φ) θ) =
      fun u ↦ (thetaLadderPlusOp l P θ * phiEigen m φ) * R u from funext h1,
    kcShiftPlusOp_const_mul, sepWave_def]
  ring

/-- Separation of `kcSymMinus3DOp` on `sepWave R P m`. -/
theorem kcSymMinus3DOp_sepWave (k : ℝ) (l : ℂ) (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    kcSymMinus3DOp k l (sepWave R P m) r θ φ =
      sepWave (kcShiftMinusOp k l R) (thetaLadderMinusOp l P) m r θ φ := by
  have h1 : ∀ u : ℝ,
      thetaLadderMinusOp l (fun t ↦ sepWave R P m u t φ) θ =
        (thetaLadderMinusOp l P θ * phiEigen m φ) * R u := by
    intro u
    have hslice : (fun t ↦ sepWave R P m u t φ) = fun t ↦ (R u * phiEigen m φ) * P t :=
      funext fun t ↦ by rw [sepWave_def]; ring
    rw [hslice, thetaLadderMinusOp_const_mul]
    ring
  rw [kcSymMinus3DOp_def, show (fun u ↦ thetaLadderMinusOp l (fun t ↦ sepWave R P m u t φ) θ) =
      fun u ↦ (thetaLadderMinusOp l P θ * phiEigen m φ) * R u from funext h1,
    kcShiftMinusOp_const_mul, sepWave_def]
  ring

/-- 3D Kepler–Coulomb raising symmetry theorem: `kcSymPlus3DOp k (l + 1)` preserves the energy `E`
and azimuthal eigenvalue `m`, while shifting angular momentum `l ↦ l + 1`. -/
theorem kcSymPlus3DOp_eigen (k : ℝ) (E l : ℂ) (m : ℤ) {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hl : l + 1 ≠ 0) (hR : ContDiffAt ℝ 3 R r)
    (hReig : ∀ᶠ u in 𝓝 r, kcRadialOp k l R u = E * R u)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp (m : ℂ) P t = l * (l + 1) * P t) :
    let Ψ' := kcSymPlus3DOp k (l + 1) (sepWave R P m)
    kcHamiltonian3DOp k Ψ' r θ φ = E * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = (l + 1) * (l + 2) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = (m : ℂ) * Ψ' r θ φ := by
  have hΨ' : kcSymPlus3DOp k (l + 1) (sepWave R P m) =
      sepWave (kcShiftPlusOp k (l + 1) R) (thetaLadderPlusOp (l + 1) P) m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ kcSymPlus3DOp_sepWave k (l + 1) R P m u t p
  have hR' : kcRadialOp k (l + 1) (kcShiftPlusOp k (l + 1) R) r =
      E * kcShiftPlusOp k (l + 1) R r := by
    rw [← intertwine_kcShiftPlusOp_kcRadialOp k hr hl hR, kcShiftPlusOp_congr hReig,
      kcShiftPlusOp_const_mul]
  have hP' : lSqReducedOp (m : ℂ) (thetaLadderPlusOp (l + 1) P) θ =
      (l + 1) * (l + 2) * thetaLadderPlusOp (l + 1) P θ := by
    have hstep := (lSqReducedOp_thetaLadderPlusOp_of_eigen (l + 1) (m : ℂ) hsin hP
      (by simpa [add_sub_cancel_right] using hPeig)).1
    simpa [show l + 1 + 1 = l + 2 by ring] using hstep
  dsimp only
  rw [hΨ']
  refine ⟨?_, ?_, lz3DOp_sepWave _ _ _ _ _ _⟩
  · rw [kcHamiltonian3DOp_def,
      centralHamiltonian3DOp_sepWave _ (l + 1) m _ _ φ
        (by simpa [show l + 1 + 1 = l + 2 by ring] using hP'),
      radialCentralOp_kc_eq_kcRadialOp, hR', sepWave_def]
    ring
  · rw [lSq3DOp_sepWave, hP', sepWave_def]
    ring

/-- 3D Kepler–Coulomb lowering symmetry theorem: `kcSymMinus3DOp k l` preserves the energy `E`
and azimuthal eigenvalue `m`, while shifting angular momentum `l ↦ l - 1`. -/
theorem kcSymMinus3DOp_eigen (k : ℝ) (E l : ℂ) (m : ℤ) {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hl : l ≠ 0) (hR : ContDiffAt ℝ 3 R r)
    (hReig : ∀ᶠ u in 𝓝 r, kcRadialOp k l R u = E * R u)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp (m : ℂ) P t = l * (l + 1) * P t) :
    let Ψ' := kcSymMinus3DOp k l (sepWave R P m)
    kcHamiltonian3DOp k Ψ' r θ φ = E * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = (l - 1) * l * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = (m : ℂ) * Ψ' r θ φ := by
  have hΨ' : kcSymMinus3DOp k l (sepWave R P m) =
      sepWave (kcShiftMinusOp k l R) (thetaLadderMinusOp l P) m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ kcSymMinus3DOp_sepWave k l R P m u t p
  have hR' : kcRadialOp k (l - 1) (kcShiftMinusOp k l R) r = E * kcShiftMinusOp k l R r := by
    rw [← intertwine_kcShiftMinusOp_kcRadialOp k hr hl hR, kcShiftMinusOp_congr hReig,
      kcShiftMinusOp_const_mul]
  have hP' : lSqReducedOp (m : ℂ) (thetaLadderMinusOp l P) θ =
      (l - 1) * l * thetaLadderMinusOp l P θ :=
    (lSqReducedOp_thetaLadderMinusOp_of_eigen l (m : ℂ) hsin hP hPeig).1
  dsimp only
  rw [hΨ']
  refine ⟨?_, ?_, lz3DOp_sepWave _ _ _ _ _ _⟩
  · rw [kcHamiltonian3DOp_def,
      centralHamiltonian3DOp_sepWave _ (l - 1) m _ _ φ (by simpa [sub_add_cancel] using hP'),
      radialCentralOp_kc_eq_kcRadialOp, hR', sepWave_def]
    ring
  · rw [lSq3DOp_sepWave, hP', sepWave_def]
    ring

/-- Algebraic dependence of the symmetry product `S^-_{r,l+1,θ} S^+_{r,l+1,θ}` on the involutive
eigenvalues `(E, l, m)` for the 3D Kepler–Coulomb system. -/
theorem kcSymMinus3DOp_comp_kcSymPlus3DOp_eigen (k : ℝ) (E l : ℂ) (m : ℤ)
    {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hl : l + 1 ≠ 0) (hR : ContDiffAt ℝ 2 R r)
    (hReig : kcRadialOp k l R r = E * R r)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 2 P θ)
    (hPeig : lSqReducedOp (m : ℂ) P θ = l * (l + 1) * P θ) :
    kcSymMinus3DOp k (l + 1) (kcSymPlus3DOp k (l + 1) (sepWave R P m)) r θ φ =
      (E + (k : ℂ) ^ 2 / (4 * (l + 1) ^ 2)) * ((l + 1) ^ 2 - (m : ℂ) ^ 2) *
        sepWave R P m r θ φ := by
  have hplus : kcSymPlus3DOp k (l + 1) (sepWave R P m) =
      sepWave (kcShiftPlusOp k (l + 1) R) (thetaLadderPlusOp (l + 1) P) m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ kcSymPlus3DOp_sepWave k (l + 1) R P m u t p
  rw [hplus, kcSymMinus3DOp_sepWave, sepWave_def, sepWave_def]
  have hrad : kcShiftMinusOp k (l + 1) (kcShiftPlusOp k (l + 1) R) r =
      (E + (k : ℂ) ^ 2 / (4 * (l + 1) ^ 2)) * R r := by
    have hfac := kcShiftMinusOp_comp_kcShiftPlusOp k hr hl hR
    linear_combination hfac + hReig
  have hpol : thetaLadderMinusOp (l + 1) (thetaLadderPlusOp (l + 1) P) θ =
      ((l + 1) ^ 2 - (m : ℂ) ^ 2) * P θ := by
    have hfac := thetaLadderMinusOp_comp_thetaLadderPlusOp (l + 1) hP
    rw [add_sub_cancel_right] at hfac
    have haux := (thetaAuxOp_eq_iff_lSqReducedOp l (m : ℂ) P hsin).mpr hPeig
    linear_combination hfac + haux
  rw [hrad, hpol]
  ring

/-- The 3D Kepler–Coulomb ground state `Ψ_0 = Ψ_{0,0,0}`. -/
noncomputable def kcGround3D (k : ℝ) : ℝ → ℝ → ℝ → ℂ :=
  sepWave (kcCircularState k 0) (genLegendre 0) 0

/-- Definitional expansion of `kcGround3D`. -/
theorem kcGround3D_def (k : ℝ) (r θ φ : ℝ) :
    kcGround3D k r θ φ = sepWave (kcCircularState k 0) (genLegendre 0) 0 r θ φ := rfl

/-- The KC ground state is an eigenfunction of `kcHamiltonian3DOp k` with eigenvalue
`E_0 = -k^2 / 4`. -/
theorem kcHamiltonian3DOp_kcGround3D (k : ℝ) {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    kcHamiltonian3DOp k (kcGround3D k) r θ φ = kcEnergy k 0 * kcGround3D k r θ φ := by
  have hP : lSqReducedOp ((0 : ℤ) : ℂ) (genLegendre 0) θ = 0 * (0 + 1) * genLegendre 0 θ := by
    simpa using lSqReducedOp_genLegendre 0 hsin
  rw [kcGround3D, kcHamiltonian3DOp_def,
    centralHamiltonian3DOp_sepWave _ 0 0 _ _ φ hP, radialCentralOp_kc_eq_kcRadialOp]
  have hR := kcRadialOp_kcCircularState k 0 hr
  simp only [Nat.cast_zero] at hR
  rw [hR, sepWave_def]
  ring

/-- The KC ground state is an eigenfunction of `lSq3DOp` with eigenvalue `0`. -/
theorem lSq3DOp_kcGround3D (k : ℝ) (r : ℝ) {θ : ℝ} (φ : ℝ) (hsin : Real.sin θ ≠ 0) :
    lSq3DOp (kcGround3D k) r θ φ = 0 := by
  have hP := lSqReducedOp_genLegendre 0 hsin
  rw [kcGround3D, lSq3DOp_sepWave]
  simp only [Int.cast_zero]
  rw [hP]
  ring

/-- The KC ground state is an eigenfunction of `lz3DOp` with eigenvalue `0`. -/
theorem lz3DOp_kcGround3D (k : ℝ) (r θ φ : ℝ) :
    lz3DOp (kcGround3D k) r θ φ = 0 := by
  rw [kcGround3D, lz3DOp_sepWave]
  simp

/-- The lowering angular symmetry operator `L^-_{θ,φ}` annihilates `kcGround3D k`. -/
theorem angSymMinus3DOp_kcGround3D (k : ℝ) (r θ φ : ℝ) :
    angSymMinus3DOp (kcGround3D k) r θ φ = 0 := by
  have hgen : genLegendre 0 = fun _ ↦ (1 : ℂ) := funext genLegendre_zero
  rw [kcGround3D, angSymMinus3DOp_sepWave, sepWave_def, hgen, thetaShiftMinusOp_def, deriv_const]
  simp

/-- The raising angular symmetry operator `L^+_{θ,φ}` annihilates `kcGround3D k`. -/
theorem angSymPlus3DOp_kcGround3D (k : ℝ) (r θ φ : ℝ) :
    angSymPlus3DOp (kcGround3D k) r θ φ = 0 := by
  have hgen : genLegendre 0 = fun _ ↦ (1 : ℂ) := funext genLegendre_zero
  rw [kcGround3D, angSymPlus3DOp_sepWave, sepWave_def, hgen, thetaShiftPlusOp_def, deriv_const]
  simp

/-- The polar lowering ladder operator `Λ^-_{0,θ}` annihilates `genLegendre 0`. -/
theorem thetaLadderMinusOp_zero_genLegendre_zero (θ : ℝ) :
    thetaLadderMinusOp 0 (genLegendre 0) θ = 0 := by
  have hgen : genLegendre 0 = fun _ ↦ (1 : ℂ) := funext genLegendre_zero
  rw [hgen, thetaLadderMinusOp_one]

/-- The KC raising symmetry operator `S^+_{r,1,θ}` annihilates `kcGround3D k` for `r ≠ 0`. -/
theorem kcSymPlus3DOp_kcGround3D (k : ℝ) {r : ℝ} (θ φ : ℝ) (hr : r ≠ 0) :
    kcSymPlus3DOp k 1 (kcGround3D k) r θ φ = 0 := by
  have hrad : kcShiftPlusOp k 1 (kcCircularState k 0) r = 0 := by
    simpa using kcShiftPlusOp_kcCircularState k 0 hr
  rw [kcGround3D, kcSymPlus3DOp_sepWave, sepWave_def, hrad]
  ring

/-- Radial Kepler–Coulomb eigenstates `R_n^l` generated recursively from `kcZeroAngState k n` by
iterated application of `kcShiftPlusOp k (l + 1)`. -/
noncomputable def kcRadialAt (k : ℝ) (n : ℕ) : ℕ → ℝ → ℂ
  | 0 => kcZeroAngState k n
  | l + 1 => kcShiftPlusOp k ((l : ℂ) + 1) (kcRadialAt k n l)

/-- Base case `l = 0` of `kcRadialAt`. -/
@[simp]
theorem kcRadialAt_zero (k : ℝ) (n : ℕ) :
    kcRadialAt k n 0 = kcZeroAngState k n := rfl

/-- Recursive step of `kcRadialAt`. -/
@[simp]
theorem kcRadialAt_succ (k : ℝ) (n l : ℕ) :
    kcRadialAt k n (l + 1) = kcShiftPlusOp k ((l : ℂ) + 1) (kcRadialAt k n l) := rfl

/-- Every generated radial KC state `kcRadialAt k n l` is `C^⊤` at `r ≠ 0`. -/
theorem contDiffAt_kcRadialAt (k : ℝ) (n l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ⊤ (kcRadialAt k n l) r := by
  induction l with
  | zero => exact (contDiff_kcZeroAngState k n).contDiffAt
  | succ l ih => exact contDiffAt_top_kcShiftPlusOp k ((l : ℂ) + 1) hr ih

/-- Every generated radial KC state `kcRadialAt k n l` satisfies the reduced radial KC eigenvalue
equation with angular momentum `l` and energy `kcEnergy k n` for `r ≠ 0`. -/
theorem kcRadialOp_kcRadialAt (k : ℝ) (n l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    kcRadialOp k (l : ℂ) (kcRadialAt k n l) r = kcEnergy k n * kcRadialAt k n l r := by
  induction l generalizing r with
  | zero =>
    simpa using kcRadialOp_kcZeroAngState k n hr
  | succ l ih =>
    have hl : (l : ℂ) + 1 ≠ 0 := by
      have : (l : ℝ) + 1 ≠ 0 := by positivity
      exact_mod_cast this
    have hC3 : ContDiffAt ℝ 3 (kcRadialAt k n l) r :=
      (contDiffAt_kcRadialAt k n l hr).of_le (by simp)
    have hev : kcRadialOp k (l : ℂ) (kcRadialAt k n l) =ᶠ[𝓝 r]
        fun u ↦ kcEnergy k n * kcRadialAt k n l u := by
      filter_upwards [isOpen_ne.mem_nhds hr] with u hu
      exact ih hu
    rw [kcRadialAt_succ, Nat.cast_add, Nat.cast_one,
      ← intertwine_kcShiftPlusOp_kcRadialOp k hr hl hC3,
      kcShiftPlusOp_congr hev, kcShiftPlusOp_const_mul]

/-- Generated 3D Kepler–Coulomb eigenstates `Ψ_{n, l, m}`. -/
noncomputable def kcState3D (k : ℝ) (n l m : ℕ) : ℝ → ℝ → ℝ → ℂ :=
  sepWave (kcRadialAt k n l) (genAssocLegendre l m) (m : ℤ)

/-- Definitional expansion of `kcState3D`. -/
theorem kcState3D_def (k : ℝ) (n l m : ℕ) (r θ φ : ℝ) :
    kcState3D k n l m r θ φ =
      sepWave (kcRadialAt k n l) (genAssocLegendre l m) (m : ℤ) r θ φ := rfl

/-- Every generated 3D KC state `kcState3D k n l m` is an eigenfunction of `kcHamiltonian3DOp k`
with eigenvalue `kcEnergy k n`. -/
theorem kcHamiltonian3DOp_kcState3D (k : ℝ) (n l m : ℕ) {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    kcHamiltonian3DOp k (kcState3D k n l m) r θ φ =
      kcEnergy k n * kcState3D k n l m r θ φ := by
  have hP : lSqReducedOp ((m : ℤ) : ℂ) (genAssocLegendre l m) θ =
      (l : ℂ) * ((l : ℂ) + 1) * genAssocLegendre l m θ := by
    simpa using lSqReducedOp_genAssocLegendre l m hsin
  rw [kcState3D, kcHamiltonian3DOp_def,
    centralHamiltonian3DOp_sepWave _ (l : ℂ) (m : ℤ) _ _ φ hP,
    radialCentralOp_kc_eq_kcRadialOp, kcRadialOp_kcRadialAt k n l hr, sepWave_def]
  ring

/-- Every generated 3D KC state `kcState3D k n l m` is an eigenfunction of `lSq3DOp` with
eigenvalue `l (l + 1)`. -/
theorem lSq3DOp_kcState3D (k : ℝ) (n l m : ℕ) (r : ℝ) {θ : ℝ} (φ : ℝ)
    (hsin : Real.sin θ ≠ 0) :
    lSq3DOp (kcState3D k n l m) r θ φ =
      (l : ℂ) * ((l : ℂ) + 1) * kcState3D k n l m r θ φ := by
  have hP := lSqReducedOp_genAssocLegendre l m hsin
  rw [kcState3D, lSq3DOp_sepWave]
  simp only [Int.cast_natCast]
  rw [hP, sepWave_def]
  ring

/-- Every generated 3D KC state `kcState3D k n l m` is an eigenfunction of `lz3DOp` with
eigenvalue `m`. -/
theorem lz3DOp_kcState3D (k : ℝ) (n l m : ℕ) (r θ φ : ℝ) :
    lz3DOp (kcState3D k n l m) r θ φ = (m : ℂ) * kcState3D k n l m r θ φ := by
  rw [kcState3D, lz3DOp_sepWave]
  simp

/-- Explicit evaluation and nonvanishing witness for the excited 3D KC state `(n, l, m) = (1, 1, 1)`
at `k = 2, r = 1, θ = π / 2, φ = 0`: `Ψ_{1,1,1}(1, π/2, 0) = (1 / 2) exp(-1 / 2) ≠ 0`. -/
theorem kcState3D_one_one_one_ne_zero :
    kcState3D 2 1 1 1 1 (Real.pi / 2) 0 = (1 / 2 : ℂ) * Complex.exp (-((1 : ℂ) / 2)) ∧
      kcState3D 2 1 1 1 1 (Real.pi / 2) 0 ≠ 0 := by
  have hrad : kcRadialAt 2 1 1 1 = -(1 / 2 : ℂ) * Complex.exp (-((1 : ℂ) / 2)) := by
    have h1 : kcZeroAngState 2 1 =
        fun x : ℝ ↦ ((x : ℂ) - 2) * Complex.exp (-((1 : ℂ) / 2) * (x : ℂ)) := by
      funext x
      rw [kcZeroAngState_one]
      norm_num
    have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) 1 := (hasDerivAt_id (1 : ℝ)).ofReal_comp
    have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - 2) (1 : ℂ) 1 := hof.sub_const 2
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-((1 : ℂ) / 2) * (x : ℂ)))
        (Complex.exp (-((1 : ℂ) / 2) * (1 : ℂ)) * (-((1 : ℂ) / 2))) 1 := by
      have harg : HasDerivAt (fun x : ℝ ↦ -((1 : ℂ) / 2) * (x : ℂ)) (-((1 : ℂ) / 2)) 1 := by
        simpa using hof.const_mul (-((1 : ℂ) / 2))
      exact harg.cexp
    have hprod := hlin.fun_mul hexp
    rw [kcRadialAt_succ, kcRadialAt_zero, kcShiftPlusOp_apply, h1, hprod.deriv]
    norm_num
    ring
  have hpol : genAssocLegendre 1 1 (Real.pi / 2) = -1 := by
    have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin (Real.pi / 2) : ℂ))
        (Real.pi / 2) := by
      simpa using (Real.hasDerivAt_cos (Real.pi / 2)).ofReal_comp
    have h1 : genAssocLegendre 1 0 = fun t ↦ (Real.cos t : ℂ) :=
      funext fun t ↦ by rw [genAssocLegendre_zero, genLegendre_one]
    rw [genAssocLegendre_succ, thetaShiftPlusOp_def, h1, hcos.deriv, Real.sin_pi_div_two]
    norm_num
  have hval : kcState3D 2 1 1 1 1 (Real.pi / 2) 0 =
      (1 / 2 : ℂ) * Complex.exp (-((1 : ℂ) / 2)) := by
    rw [kcState3D_def, sepWave_def, hrad, hpol, phiEigen_apply_zero]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)

end

end Papers.arxiv_2305_10147
