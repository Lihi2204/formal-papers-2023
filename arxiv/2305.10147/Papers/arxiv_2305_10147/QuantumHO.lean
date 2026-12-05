module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Radial Quantum Harmonic Oscillator Factorization

This module formalizes the factorization method for the three-dimensional reduced radial quantum
harmonic oscillator Hamiltonian
`H_l(r) = -∂_r^2 - (2/r) ∂_r + l(l + 1)/r^2 + (ω^2 / 4) r^2`,
constructing the elementary factorization operators `a_l^±`, `b_l^±`, the pure angular-momentum
shift operators `Σ_{r,l}^±`, the pure energy ladder operators `Λ_{l,r}^±`, their intertwining and
commutation relations, and explicit radial eigenfunctions.

## Main declarations

- `Papers.arxiv_2305_10147.radialCentralOp`, `Papers.arxiv_2305_10147.hoPotential`,
  `Papers.arxiv_2305_10147.hoRadialOp`, `Papers.arxiv_2305_10147.hoEnergy`: reduced radial
  central-potential
  Hamiltonian, harmonic oscillator potential, reduced radial HO Hamiltonian, and energy levels.
- `Papers.arxiv_2305_10147.hoAPlusOp`, `Papers.arxiv_2305_10147.hoAMinusOp`,
  `Papers.arxiv_2305_10147.hoBPlusOp`, `Papers.arxiv_2305_10147.hoBMinusOp`: the two elementary
  first-order
  factorization operator families, their four exact factorizations
  (`hoAPlusOp_comp_hoAMinusOp`, `hoAMinusOp_comp_hoAPlusOp`, `hoBMinusOp_comp_hoBPlusOp`,
  `hoBPlusOp_comp_hoBMinusOp`), Heisenberg-type commutation relations (`hoA_comm`, `hoB_comm`),
  reflection symmetries, and intertwining relations with `hoRadialOp`.
- `Papers.arxiv_2305_10147.hoShiftMinusOp`, `Papers.arxiv_2305_10147.hoShiftPlusOp`,
  `Papers.arxiv_2305_10147.hoLadderMinusOp`, `Papers.arxiv_2305_10147.hoLadderPlusOp`:
  second-order pure shift
  and pure ladder operators, their intertwining and commutation relations, the explicit
  `l(l + 1)`-only form of the ladder operators (`hoLadderMinusOp_eq_explicit`,
  `hoLadderPlusOp_eq_explicit`), and the shift-operator product identities
  (`hoShiftMinusOp_comp_hoShiftPlusOp`, `hoShiftPlusOp_comp_hoShiftMinusOp`).
- `Papers.arxiv_2305_10147.hoMaxAngState`, `Papers.arxiv_2305_10147.hoEvenRadialState`: maximal
  angular-momentum
  radial eigenstates, annihilation by `hoBPlusOp` and (for `l = 0, 1`) by `hoLadderMinusOp`,
  smoothness, nonvanishing at `r = 1`, and eigenvalue equations for `hoRadialOp`.

## Source correspondence

Formalizes Section 3 (`\label{radial}`, and surrounding equations) of
`KC_HO_17may23.tex` (`arXiv:2305.10147v1`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_10147

open scoped Topology

/-! ### Private first-order differential operator infrastructure -/

/-- General first-order radial operator `s ∂_r + (c / r + a r)`. -/
private noncomputable def firstOrderHO (s c a : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  s * deriv R r + (c / (r : ℂ) + a * (r : ℂ)) * R r

private lemma firstOrderHO_congr_nhds {s c a : ℂ} {R₁ R₂ : ℝ → ℂ} {r : ℝ}
    (h : R₁ =ᶠ[𝓝 r] R₂) : firstOrderHO s c a R₁ r = firstOrderHO s c a R₂ r := by
  simp only [firstOrderHO, h.deriv_eq, h.eq_of_nhds]

private lemma firstOrderHO_zero (s c a : ℂ) (r : ℝ) :
    firstOrderHO s c a (fun _ ↦ 0) r = 0 := by
  simp [firstOrderHO]

private lemma firstOrderHO_add {s c a : ℂ} {R₁ R₂ : ℝ → ℂ} {r : ℝ}
    (h₁ : DifferentiableAt ℝ R₁ r) (h₂ : DifferentiableAt ℝ R₂ r) :
    firstOrderHO s c a (fun x ↦ R₁ x + R₂ x) r =
      firstOrderHO s c a R₁ r + firstOrderHO s c a R₂ r := by
  simp only [firstOrderHO, deriv_fun_add h₁ h₂]
  ring

private lemma firstOrderHO_sub {s c a : ℂ} {R₁ R₂ : ℝ → ℂ} {r : ℝ}
    (h₁ : DifferentiableAt ℝ R₁ r) (h₂ : DifferentiableAt ℝ R₂ r) :
    firstOrderHO s c a (fun x ↦ R₁ x - R₂ x) r =
      firstOrderHO s c a R₁ r - firstOrderHO s c a R₂ r := by
  simp only [firstOrderHO, deriv_fun_sub h₁ h₂]
  ring

private lemma firstOrderHO_const_mul {s c a k : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (h : DifferentiableAt ℝ R r) :
    firstOrderHO s c a (fun x ↦ k * R x) r = k * firstOrderHO s c a R r := by
  simp only [firstOrderHO, deriv_const_mul k h]
  ring

private lemma hasDerivAt_ofReal_id (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 r := by
  simpa using (hasDerivAt_id r).ofReal_comp

private lemma hasDerivAt_ofReal_pow (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ n) ((n : ℂ) * (r : ℂ) ^ (n - 1)) r := by
  have h : HasDerivAt (fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ)) ((((n : ℝ) * r ^ (n - 1) : ℝ) : ℂ)) r :=
    ((hasDerivAt_pow n r).ofReal_comp)
  simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using h

private lemma contDiffAt_ofReal_inv {r : ℝ} {n : WithTop ℕ∞} (hr : r ≠ 0) :
    ContDiffAt ℝ n (fun x : ℝ ↦ ((x : ℂ))⁻¹) r := by
  have h : ContDiffAt ℝ n (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (contDiffAt_id.inv hr)
  simpa [Complex.ofReal_inv] using h

private lemma contDiffAt_firstOrderHO {s c a : ℂ} {R : ℝ → ℂ} {r : ℝ} {m n : WithTop ℕ∞}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ n R r) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (firstOrderHO s c a R) r := by
  have hderiv : ContDiffAt ℝ m (deriv R) r := hR.derivWithin hmn
  have hRm : ContDiffAt ℝ m R r := hR.of_le (le_trans le_self_add hmn)
  have hofReal : ContDiffAt ℝ m (fun x : ℝ ↦ (x : ℂ)) r := Complex.ofRealCLM.contDiff.contDiffAt
  have hdiv : ContDiffAt ℝ m (fun x : ℝ ↦ c / (x : ℂ)) r := by
    simpa [div_eq_mul_inv] using contDiffAt_const.mul (contDiffAt_ofReal_inv (n := m) hr)
  exact (contDiffAt_const.mul hderiv).add
    ((hdiv.add (contDiffAt_const.mul hofReal)).mul hRm)

private lemma hasDerivAt_ofReal_div (c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ c / (x : ℂ)) (-c / (r : ℂ) ^ 2) r := by
  have hinv : HasDerivAt (fun x : ℝ ↦ ((x : ℂ))⁻¹) (-(r : ℂ) ^ 2)⁻¹ r := by
    have h := (hasDerivAt_inv hr).ofReal_comp
    simpa [Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_pow, inv_neg] using h
  have hmul := hinv.const_mul c
  convert hmul using 1
  · ext x; simp [div_eq_mul_inv]
  · ring

private lemma hasDerivAt_firstOrderHO {s c a : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    HasDerivAt (firstOrderHO s c a R)
      (s * deriv (deriv R) r + (c / (r : ℂ) + a * (r : ℂ)) * deriv R r +
        (-c / (r : ℂ) ^ 2 + a) * R r) r := by
  have hR_diff : DifferentiableAt ℝ R r :=
    hR.differentiableAt (by norm_num)
  have hR'_diff : DifferentiableAt ℝ (deriv R) r :=
    (hR.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun x : ℝ ↦ s * deriv R x) (s * deriv (deriv R) r) r :=
    (hR'_diff.hasDerivAt).const_mul s
  have hcoeff : HasDerivAt (fun x : ℝ ↦ c / (x : ℂ) + a * (x : ℂ))
      (-c / (r : ℂ) ^ 2 + a) r := by
    have hlin : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) a r := by
      simpa using (hasDerivAt_ofReal_id r).const_mul a
    exact (hasDerivAt_ofReal_div c hr).add hlin
  have h2 : HasDerivAt (fun x : ℝ ↦ (c / (x : ℂ) + a * (x : ℂ)) * R x)
      ((-c / (r : ℂ) ^ 2 + a) * R r + (c / (r : ℂ) + a * (r : ℂ)) * deriv R r) r :=
    hcoeff.mul hR_diff.hasDerivAt
  have hsum : HasDerivAt (firstOrderHO s c a R)
      (s * deriv (deriv R) r +
        ((-c / (r : ℂ) ^ 2 + a) * R r + (c / (r : ℂ) + a * (r : ℂ)) * deriv R r)) r :=
    h1.add h2
  convert hsum using 1
  ring

private lemma firstOrderHO_comp {s₁ c₁ a₁ s₂ c₂ a₂ : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    firstOrderHO s₂ c₂ a₂ (firstOrderHO s₁ c₁ a₁ R) r =
      (s₁ * s₂) * deriv (deriv R) r +
        ((s₂ * c₁ + s₁ * c₂) / (r : ℂ) + (s₂ * a₁ + s₁ * a₂) * (r : ℂ)) * deriv R r +
        ((-s₂ * c₁ + c₁ * c₂) / (r : ℂ) ^ 2 + (s₂ * a₁ + c₂ * a₁ + c₁ * a₂) +
          (a₁ * a₂) * (r : ℂ) ^ 2) * R r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hd : deriv (firstOrderHO s₁ c₁ a₁ R) r =
      s₁ * deriv (deriv R) r + (c₁ / (r : ℂ) + a₁ * (r : ℂ)) * deriv R r +
        (-c₁ / (r : ℂ) ^ 2 + a₁) * R r :=
    (hasDerivAt_firstOrderHO hr hR).deriv
  simp only [firstOrderHO, hd]
  field_simp [hrC]
  ring

@[expose] public section

/-! ### Radial central potential and harmonic oscillator Hamiltonian -/

/-- The three-dimensional reduced radial Hamiltonian
`H_l(r) = -∂_r^2 - (2/r) ∂_r + l(l + 1)/r^2 + V(r)` for a central potential `V` and angular
momentum parameter `l`, acting on a complex-valued radial function `R` at radius `r`. -/
noncomputable def radialCentralOp (V : ℝ → ℂ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r +
    (l * (l + 1) / (r : ℂ) ^ 2 + V r) * R r

/-- Unfolding lemma for `radialCentralOp`. -/
theorem radialCentralOp_def (V : ℝ → ℂ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    radialCentralOp V l R r =
      -deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r +
        (l * (l + 1) / (r : ℂ) ^ 2 + V r) * R r :=
  rfl

/-- The three-dimensional isotropic harmonic oscillator central potential
`V_HO(r) = (ω^2 / 4) r^2`. -/
noncomputable def hoPotential (ω : ℝ) (r : ℝ) : ℂ :=
  ((ω : ℂ) ^ 2 / 4) * (r : ℂ) ^ 2

/-- Unfolding lemma for `hoPotential`. -/
theorem hoPotential_def (ω : ℝ) (r : ℝ) :
    hoPotential ω r = ((ω : ℂ) ^ 2 / 4) * (r : ℂ) ^ 2 :=
  rfl

@[simp]
theorem hoPotential_zero (ω : ℝ) : hoPotential ω 0 = 0 := by
  simp [hoPotential_def]

/-- The reduced radial harmonic oscillator Hamiltonian `H_l(r)` with frequency parameter `ω` and
angular momentum parameter `l`. -/
noncomputable def hoRadialOp (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  radialCentralOp (hoPotential ω) l R r

/-- Unfolding lemma for `hoRadialOp`. -/
theorem hoRadialOp_def (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoRadialOp ω l R r = radialCentralOp (hoPotential ω) l R r :=
  rfl

/-- Explicit differential form of `hoRadialOp`. -/
theorem hoRadialOp_eq (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoRadialOp ω l R r =
      -deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r +
        (l * (l + 1) / (r : ℂ) ^ 2 + ((ω : ℂ) ^ 2 / 4) * (r : ℂ) ^ 2) * R r :=
  rfl

/-- The discrete energy eigenvalue `E_n = (ω / 2) (2 n + 3)` of the three-dimensional harmonic
oscillator. -/
noncomputable def hoEnergy (ω : ℝ) (n : ℕ) : ℂ :=
  ((ω : ℂ) / 2) * (2 * (n : ℂ) + 3)

/-- Unfolding lemma for `hoEnergy`. -/
theorem hoEnergy_def (ω : ℝ) (n : ℕ) :
    hoEnergy ω n = ((ω : ℂ) / 2) * (2 * (n : ℂ) + 3) :=
  rfl

@[simp]
theorem hoEnergy_zero (ω : ℝ) : hoEnergy ω 0 = ((ω : ℂ) / 2) * 3 := by
  simp [hoEnergy_def]

/-- The centrifugal reflection `l ↦ -l - 1` leaves `hoRadialOp` invariant. -/
@[simp]
theorem hoRadialOp_reflect (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoRadialOp ω (-l - 1) R r = hoRadialOp ω l R r := by
  simp only [hoRadialOp_eq]
  ring

/-! ### Basic factorization operators `a_l^±` and `b_l^±` -/

/-- Elementary harmonic oscillator factorization operator
`a_l^+ = -∂_r + (l - 1)/r + (ω / 2) r`. -/
noncomputable def hoAPlusOp (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv R r + ((l - 1) / (r : ℂ) + (ω : ℂ) / 2 * (r : ℂ)) * R r

/-- Unfolding lemma for `hoAPlusOp`. -/
theorem hoAPlusOp_def (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoAPlusOp ω l R r = -deriv R r + ((l - 1) / (r : ℂ) + (ω : ℂ) / 2 * (r : ℂ)) * R r :=
  rfl

/-- Elementary harmonic oscillator factorization operator
`a_l^- = ∂_r + (l + 1)/r + (ω / 2) r`. -/
noncomputable def hoAMinusOp (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv R r + ((l + 1) / (r : ℂ) + (ω : ℂ) / 2 * (r : ℂ)) * R r

/-- Unfolding lemma for `hoAMinusOp`. -/
theorem hoAMinusOp_def (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoAMinusOp ω l R r = deriv R r + ((l + 1) / (r : ℂ) + (ω : ℂ) / 2 * (r : ℂ)) * R r :=
  rfl

/-- Elementary harmonic oscillator factorization operator
`b_l^+ = -∂_r + (l - 1)/r - (ω / 2) r`. -/
noncomputable def hoBPlusOp (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv R r + ((l - 1) / (r : ℂ) - (ω : ℂ) / 2 * (r : ℂ)) * R r

/-- Unfolding lemma for `hoBPlusOp`. -/
theorem hoBPlusOp_def (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoBPlusOp ω l R r = -deriv R r + ((l - 1) / (r : ℂ) - (ω : ℂ) / 2 * (r : ℂ)) * R r :=
  rfl

/-- Elementary harmonic oscillator factorization operator
`b_l^- = ∂_r + (l + 1)/r - (ω / 2) r`. -/
noncomputable def hoBMinusOp (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv R r + ((l + 1) / (r : ℂ) - (ω : ℂ) / 2 * (r : ℂ)) * R r

/-- Unfolding lemma for `hoBMinusOp`. -/
theorem hoBMinusOp_def (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoBMinusOp ω l R r = deriv R r + ((l + 1) / (r : ℂ) - (ω : ℂ) / 2 * (r : ℂ)) * R r :=
  rfl

end

private lemma hoAPlusOp_eq_firstOrderHO (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    hoAPlusOp ω l R = firstOrderHO (-1) (l - 1) ((ω : ℂ) / 2) R := by
  ext r; simp only [hoAPlusOp_def, firstOrderHO]; ring

private lemma hoAMinusOp_eq_firstOrderHO (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    hoAMinusOp ω l R = firstOrderHO 1 (l + 1) ((ω : ℂ) / 2) R := by
  ext r; simp only [hoAMinusOp_def, firstOrderHO]; ring

private lemma hoBPlusOp_eq_firstOrderHO (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    hoBPlusOp ω l R = firstOrderHO (-1) (l - 1) (-((ω : ℂ) / 2)) R := by
  ext r; simp only [hoBPlusOp_def, firstOrderHO]; ring

private lemma hoBMinusOp_eq_firstOrderHO (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    hoBMinusOp ω l R = firstOrderHO 1 (l + 1) (-((ω : ℂ) / 2)) R := by
  ext r; simp only [hoBMinusOp_def, firstOrderHO]; ring

private lemma contDiffAt_hoRadialOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ} {m n : WithTop ℕ∞}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ n R r) (hmn : m + 2 ≤ n) :
    ContDiffAt ℝ m (hoRadialOp ω l R) r := by
  have h1 : ContDiffAt ℝ (m + 1) (deriv R) r := by
    refine hR.derivWithin ?_
    simpa [add_assoc, one_add_one_eq_two] using hmn
  have h2 : ContDiffAt ℝ m (deriv (deriv R)) r := h1.derivWithin le_rfl
  have h1m : ContDiffAt ℝ m (deriv R) r := h1.of_le le_self_add
  have hRm : ContDiffAt ℝ m R r := hR.of_le (le_trans le_self_add hmn)
  have hofReal : ContDiffAt ℝ m (fun x : ℝ ↦ (x : ℂ)) r := Complex.ofRealCLM.contDiff.contDiffAt
  have hinv : ContDiffAt ℝ m (fun x : ℝ ↦ ((x : ℂ))⁻¹) r := contDiffAt_ofReal_inv hr
  have hdiv1 : ContDiffAt ℝ m (fun x : ℝ ↦ (2 : ℂ) / (x : ℂ)) r := by
    simpa [div_eq_mul_inv] using contDiffAt_const.mul hinv
  have hdiv2 : ContDiffAt ℝ m (fun x : ℝ ↦ l * (l + 1) / (x : ℂ) ^ 2) r := by
    simpa [div_eq_mul_inv, inv_pow] using contDiffAt_const.mul (hinv.pow 2)
  have hpot : ContDiffAt ℝ m (hoPotential ω) r :=
    contDiffAt_const.mul (hofReal.pow 2)
  exact ((h2.neg).sub (hdiv1.mul h1m)).add ((hdiv2.add hpot).mul hRm)

@[expose] public section

/-- Reflection symmetry relating `hoAPlusOp` and `hoBMinusOp`: `a_l^+ = -b_{-l}^-`. -/
theorem hoAPlusOp_eq_neg_hoBMinusOp_neg (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoAPlusOp ω l R r = -hoBMinusOp ω (-l) R r := by
  simp only [hoAPlusOp_def, hoBMinusOp_def]
  ring

/-- Reflection symmetry relating `hoAMinusOp` and `hoBPlusOp`: `a_l^- = -b_{-l}^+`. -/
theorem hoAMinusOp_eq_neg_hoBPlusOp_neg (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoAMinusOp ω l R r = -hoBPlusOp ω (-l) R r := by
  simp only [hoAMinusOp_def, hoBPlusOp_def]
  ring

/-- First `a`-factorization of the radial harmonic oscillator Hamiltonian:
`a_l^+ a_l^- - (ω / 2)(2 l - 1) = H_l`. -/
theorem hoAPlusOp_comp_hoAMinusOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    hoAPlusOp ω l (hoAMinusOp ω l R) r - (ω : ℂ) / 2 * (2 * l - 1) * R r =
      hoRadialOp ω l R r := by
  rw [hoAMinusOp_eq_firstOrderHO, hoAPlusOp_eq_firstOrderHO, firstOrderHO_comp hr hR,
    hoRadialOp_eq]
  ring

/-- Second `a`-factorization of the radial harmonic oscillator Hamiltonian:
`a_{l + 1}^- a_{l + 1}^+ - (ω / 2)(2 l + 3) = H_l`. -/
theorem hoAMinusOp_comp_hoAPlusOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    hoAMinusOp ω (l + 1) (hoAPlusOp ω (l + 1) R) r - (ω : ℂ) / 2 * (2 * l + 3) * R r =
      hoRadialOp ω l R r := by
  rw [hoAPlusOp_eq_firstOrderHO, hoAMinusOp_eq_firstOrderHO, firstOrderHO_comp hr hR,
    hoRadialOp_eq]
  ring

/-- First `b`-factorization of the radial harmonic oscillator Hamiltonian:
`b_{l + 1}^- b_{l + 1}^+ + (ω / 2)(2 l + 3) = H_l`. -/
theorem hoBMinusOp_comp_hoBPlusOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    hoBMinusOp ω (l + 1) (hoBPlusOp ω (l + 1) R) r + (ω : ℂ) / 2 * (2 * l + 3) * R r =
      hoRadialOp ω l R r := by
  rw [hoBPlusOp_eq_firstOrderHO, hoBMinusOp_eq_firstOrderHO, firstOrderHO_comp hr hR,
    hoRadialOp_eq]
  ring

/-- Second `b`-factorization of the radial harmonic oscillator Hamiltonian:
`b_l^+ b_l^- + (ω / 2)(2 l - 1) = H_l`. -/
theorem hoBPlusOp_comp_hoBMinusOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    hoBPlusOp ω l (hoBMinusOp ω l R) r + (ω : ℂ) / 2 * (2 * l - 1) * R r =
      hoRadialOp ω l R r := by
  rw [hoBMinusOp_eq_firstOrderHO, hoBPlusOp_eq_firstOrderHO, firstOrderHO_comp hr hR,
    hoRadialOp_eq]
  ring

/-- Heisenberg-type commutation relation for the `a`-operators:
`a_{l + 1}^- a_{l + 1}^+ - a_l^+ a_l^- = 2 ω`. -/
theorem hoA_comm {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    hoAMinusOp ω (l + 1) (hoAPlusOp ω (l + 1) R) r - hoAPlusOp ω l (hoAMinusOp ω l R) r =
      2 * (ω : ℂ) * R r := by
  have h1 := hoAMinusOp_comp_hoAPlusOp (ω := ω) (l := l) hr hR
  have h2 := hoAPlusOp_comp_hoAMinusOp (ω := ω) (l := l) hr hR
  linear_combination h1 - h2

/-- Heisenberg-type commutation relation for the `b`-operators:
`b_{l + 1}^- b_{l + 1}^+ - b_l^+ b_l^- = -2 ω`. -/
theorem hoB_comm {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    hoBMinusOp ω (l + 1) (hoBPlusOp ω (l + 1) R) r - hoBPlusOp ω l (hoBMinusOp ω l R) r =
      -2 * (ω : ℂ) * R r := by
  have h1 := hoBMinusOp_comp_hoBPlusOp (ω := ω) (l := l) hr hR
  have h2 := hoBPlusOp_comp_hoBMinusOp (ω := ω) (l := l) hr hR
  linear_combination h1 - h2

/-- Intertwining relation `a_l^- H_l = (H_{l - 1} + ω) a_l^-`. -/
theorem intertwine_hoAMinusOp_hoRadialOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 3 R r) :
    hoAMinusOp ω l (hoRadialOp ω l R) r =
      hoRadialOp ω (l - 1) (hoAMinusOp ω l R) r + (ω : ℂ) * hoAMinusOp ω l R r := by
  have hev : hoRadialOp ω l R =ᶠ[𝓝 r]
      fun x ↦ hoAPlusOp ω l (hoAMinusOp ω l R) x - ((ω : ℂ) / 2 * (2 * l - 1)) * R x := by
    filter_upwards [isOpen_ne.mem_nhds hr, hR.eventually (by decide)] with x hx hRx
    exact (hoAPlusOp_comp_hoAMinusOp hx (hRx.of_le (by norm_num))).symm
  have hA : ContDiffAt ℝ 2 (hoAMinusOp ω l R) r := by
    rw [hoAMinusOp_eq_firstOrderHO]
    exact contDiffAt_firstOrderHO hr hR (by norm_num)
  have hAA : DifferentiableAt ℝ (hoAPlusOp ω l (hoAMinusOp ω l R)) r := by
    rw [hoAPlusOp_eq_firstOrderHO]
    exact (contDiffAt_firstOrderHO (m := 1) hr hA (by norm_num)).differentiableAt (by norm_num)
  have hRd : DifferentiableAt ℝ R r := hR.differentiableAt (by norm_num)
  have hfact := hoAMinusOp_comp_hoAPlusOp (ω := ω) (l := l - 1) hr hA
  rw [sub_add_cancel] at hfact
  rw [hoAMinusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hev,
    firstOrderHO_sub hAA (hRd.const_mul _), firstOrderHO_const_mul hRd]
  simp only [← hoAMinusOp_eq_firstOrderHO]
  linear_combination hfact

/-- Intertwining relation `a_{l + 1}^+ H_l = (H_{l + 1} - ω) a_{l + 1}^+`. -/
theorem intertwine_hoAPlusOp_hoRadialOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 3 R r) :
    hoAPlusOp ω (l + 1) (hoRadialOp ω l R) r =
      hoRadialOp ω (l + 1) (hoAPlusOp ω (l + 1) R) r - (ω : ℂ) * hoAPlusOp ω (l + 1) R r := by
  have hev : hoRadialOp ω l R =ᶠ[𝓝 r]
      fun x ↦ hoAMinusOp ω (l + 1) (hoAPlusOp ω (l + 1) R) x -
        ((ω : ℂ) / 2 * (2 * l + 3)) * R x := by
    filter_upwards [isOpen_ne.mem_nhds hr, hR.eventually (by decide)] with x hx hRx
    exact (hoAMinusOp_comp_hoAPlusOp hx (hRx.of_le (by norm_num))).symm
  have hA : ContDiffAt ℝ 2 (hoAPlusOp ω (l + 1) R) r := by
    rw [hoAPlusOp_eq_firstOrderHO]
    exact contDiffAt_firstOrderHO hr hR (by norm_num)
  have hAA : DifferentiableAt ℝ (hoAMinusOp ω (l + 1) (hoAPlusOp ω (l + 1) R)) r := by
    rw [hoAMinusOp_eq_firstOrderHO]
    exact (contDiffAt_firstOrderHO (m := 1) hr hA (by norm_num)).differentiableAt (by norm_num)
  have hRd : DifferentiableAt ℝ R r := hR.differentiableAt (by norm_num)
  have hfact := hoAPlusOp_comp_hoAMinusOp (ω := ω) (l := l + 1) hr hA
  rw [hoAPlusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hev,
    firstOrderHO_sub hAA (hRd.const_mul _), firstOrderHO_const_mul hRd]
  simp only [← hoAPlusOp_eq_firstOrderHO]
  linear_combination hfact

/-- Intertwining relation `b_l^- H_l = (H_{l - 1} - ω) b_l^-`. -/
theorem intertwine_hoBMinusOp_hoRadialOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 3 R r) :
    hoBMinusOp ω l (hoRadialOp ω l R) r =
      hoRadialOp ω (l - 1) (hoBMinusOp ω l R) r - (ω : ℂ) * hoBMinusOp ω l R r := by
  have hev : hoRadialOp ω l R =ᶠ[𝓝 r]
      fun x ↦ hoBPlusOp ω l (hoBMinusOp ω l R) x + ((ω : ℂ) / 2 * (2 * l - 1)) * R x := by
    filter_upwards [isOpen_ne.mem_nhds hr, hR.eventually (by decide)] with x hx hRx
    exact (hoBPlusOp_comp_hoBMinusOp hx (hRx.of_le (by norm_num))).symm
  have hB : ContDiffAt ℝ 2 (hoBMinusOp ω l R) r := by
    rw [hoBMinusOp_eq_firstOrderHO]
    exact contDiffAt_firstOrderHO hr hR (by norm_num)
  have hBB : DifferentiableAt ℝ (hoBPlusOp ω l (hoBMinusOp ω l R)) r := by
    rw [hoBPlusOp_eq_firstOrderHO]
    exact (contDiffAt_firstOrderHO (m := 1) hr hB (by norm_num)).differentiableAt (by norm_num)
  have hRd : DifferentiableAt ℝ R r := hR.differentiableAt (by norm_num)
  have hfact := hoBMinusOp_comp_hoBPlusOp (ω := ω) (l := l - 1) hr hB
  rw [sub_add_cancel] at hfact
  rw [hoBMinusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hev,
    firstOrderHO_add hBB (hRd.const_mul _), firstOrderHO_const_mul hRd]
  simp only [← hoBMinusOp_eq_firstOrderHO]
  linear_combination hfact

/-- Intertwining relation `b_{l + 1}^+ H_l = (H_{l + 1} + ω) b_{l + 1}^+`. -/
theorem intertwine_hoBPlusOp_hoRadialOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 3 R r) :
    hoBPlusOp ω (l + 1) (hoRadialOp ω l R) r =
      hoRadialOp ω (l + 1) (hoBPlusOp ω (l + 1) R) r + (ω : ℂ) * hoBPlusOp ω (l + 1) R r := by
  have hev : hoRadialOp ω l R =ᶠ[𝓝 r]
      fun x ↦ hoBMinusOp ω (l + 1) (hoBPlusOp ω (l + 1) R) x +
        ((ω : ℂ) / 2 * (2 * l + 3)) * R x := by
    filter_upwards [isOpen_ne.mem_nhds hr, hR.eventually (by decide)] with x hx hRx
    exact (hoBMinusOp_comp_hoBPlusOp hx (hRx.of_le (by norm_num))).symm
  have hB : ContDiffAt ℝ 2 (hoBPlusOp ω (l + 1) R) r := by
    rw [hoBPlusOp_eq_firstOrderHO]
    exact contDiffAt_firstOrderHO hr hR (by norm_num)
  have hBB : DifferentiableAt ℝ (hoBMinusOp ω (l + 1) (hoBPlusOp ω (l + 1) R)) r := by
    rw [hoBMinusOp_eq_firstOrderHO]
    exact (contDiffAt_firstOrderHO (m := 1) hr hB (by norm_num)).differentiableAt (by norm_num)
  have hRd : DifferentiableAt ℝ R r := hR.differentiableAt (by norm_num)
  have hfact := hoBPlusOp_comp_hoBMinusOp (ω := ω) (l := l + 1) hr hB
  rw [hoBPlusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hev,
    firstOrderHO_add hBB (hRd.const_mul _), firstOrderHO_const_mul hRd]
  simp only [← hoBPlusOp_eq_firstOrderHO]
  linear_combination hfact

/-! ### Pure radial shift `Σ_{r,l}^±` and pure ladder `Λ_{l,r}^±` operators -/

/-- Pure angular-momentum lowering shift operator `Σ_{r,l}^- = b_{l - 1}^- a_l^-`. -/
noncomputable def hoShiftMinusOp (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) : ℝ → ℂ :=
  hoBMinusOp ω (l - 1) (hoAMinusOp ω l R)

/-- Unfolding lemma for `hoShiftMinusOp`. -/
theorem hoShiftMinusOp_def (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    hoShiftMinusOp ω l R = hoBMinusOp ω (l - 1) (hoAMinusOp ω l R) :=
  rfl

@[simp]
theorem hoShiftMinusOp_apply (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoShiftMinusOp ω l R r = hoBMinusOp ω (l - 1) (hoAMinusOp ω l R) r :=
  rfl

/-- Pure angular-momentum raising shift operator `Σ_{r,l}^+ = b_l^+ a_{l - 1}^+`. -/
noncomputable def hoShiftPlusOp (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) : ℝ → ℂ :=
  hoBPlusOp ω l (hoAPlusOp ω (l - 1) R)

/-- Unfolding lemma for `hoShiftPlusOp`. -/
theorem hoShiftPlusOp_def (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    hoShiftPlusOp ω l R = hoBPlusOp ω l (hoAPlusOp ω (l - 1) R) :=
  rfl

@[simp]
theorem hoShiftPlusOp_apply (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoShiftPlusOp ω l R r = hoBPlusOp ω l (hoAPlusOp ω (l - 1) R) r :=
  rfl

/-- Pure energy-lowering ladder operator `Λ_{l,r}^- = b_l^+ a_l^-`. -/
noncomputable def hoLadderMinusOp (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) : ℝ → ℂ :=
  hoBPlusOp ω l (hoAMinusOp ω l R)

/-- Unfolding lemma for `hoLadderMinusOp`. -/
theorem hoLadderMinusOp_def (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    hoLadderMinusOp ω l R = hoBPlusOp ω l (hoAMinusOp ω l R) :=
  rfl

@[simp]
theorem hoLadderMinusOp_apply (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoLadderMinusOp ω l R r = hoBPlusOp ω l (hoAMinusOp ω l R) r :=
  rfl

/-- Pure energy-raising ladder operator `Λ_{l,r}^+ = b_{l + 1}^- a_{l + 1}^+`. -/
noncomputable def hoLadderPlusOp (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) : ℝ → ℂ :=
  hoBMinusOp ω (l + 1) (hoAPlusOp ω (l + 1) R)

/-- Unfolding lemma for `hoLadderPlusOp`. -/
theorem hoLadderPlusOp_def (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    hoLadderPlusOp ω l R = hoBMinusOp ω (l + 1) (hoAPlusOp ω (l + 1) R) :=
  rfl

@[simp]
theorem hoLadderPlusOp_apply (ω : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoLadderPlusOp ω l R r = hoBMinusOp ω (l + 1) (hoAPlusOp ω (l + 1) R) r :=
  rfl

/-- Intertwining relation `Σ_{r,l}^- H_l = H_{l - 2} Σ_{r,l}^-`. -/
theorem intertwine_hoShiftMinusOp_hoRadialOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r) :
    hoShiftMinusOp ω l (hoRadialOp ω l R) r =
      hoRadialOp ω (l - 2) (hoShiftMinusOp ω l R) r := by
  have hev : hoAMinusOp ω l (hoRadialOp ω l R) =ᶠ[𝓝 r]
      fun x ↦ hoRadialOp ω (l - 1) (hoAMinusOp ω l R) x + (ω : ℂ) * hoAMinusOp ω l R x := by
    filter_upwards [isOpen_ne.mem_nhds hr, hR.eventually (by decide)] with x hx hRx
    exact intertwine_hoAMinusOp_hoRadialOp hx (hRx.of_le (by norm_num))
  have hA : ContDiffAt ℝ 3 (hoAMinusOp ω l R) r := by
    rw [hoAMinusOp_eq_firstOrderHO]
    exact contDiffAt_firstOrderHO hr hR (by norm_num)
  have hHA : DifferentiableAt ℝ (hoRadialOp ω (l - 1) (hoAMinusOp ω l R)) r :=
    (contDiffAt_hoRadialOp (m := 1) hr hA (by norm_num)).differentiableAt (by norm_num)
  have hAd : DifferentiableAt ℝ (hoAMinusOp ω l R) r := hA.differentiableAt (by norm_num)
  have hint := intertwine_hoBMinusOp_hoRadialOp (ω := ω) (l := l - 1) hr hA
  rw [show l - 1 - 1 = l - 2 by ring] at hint
  rw [hoShiftMinusOp_apply, hoShiftMinusOp_def, hoBMinusOp_eq_firstOrderHO,
    firstOrderHO_congr_nhds hev, firstOrderHO_add hHA (hAd.const_mul _),
    firstOrderHO_const_mul hAd]
  simp only [← hoBMinusOp_eq_firstOrderHO]
  rw [hint]
  ring

/-- Intertwining relation `Σ_{r,l + 2}^+ H_l = H_{l + 2} Σ_{r,l + 2}^+`. -/
theorem intertwine_hoShiftPlusOp_hoRadialOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r) :
    hoShiftPlusOp ω (l + 2) (hoRadialOp ω l R) r =
      hoRadialOp ω (l + 2) (hoShiftPlusOp ω (l + 2) R) r := by
  have hev : hoAPlusOp ω (l + 1) (hoRadialOp ω l R) =ᶠ[𝓝 r]
      fun x ↦ hoRadialOp ω (l + 1) (hoAPlusOp ω (l + 1) R) x -
        (ω : ℂ) * hoAPlusOp ω (l + 1) R x := by
    filter_upwards [isOpen_ne.mem_nhds hr, hR.eventually (by decide)] with x hx hRx
    exact intertwine_hoAPlusOp_hoRadialOp hx (hRx.of_le (by norm_num))
  have hA : ContDiffAt ℝ 3 (hoAPlusOp ω (l + 1) R) r := by
    rw [hoAPlusOp_eq_firstOrderHO]
    exact contDiffAt_firstOrderHO hr hR (by norm_num)
  have hHA : DifferentiableAt ℝ (hoRadialOp ω (l + 1) (hoAPlusOp ω (l + 1) R)) r :=
    (contDiffAt_hoRadialOp (m := 1) hr hA (by norm_num)).differentiableAt (by norm_num)
  have hAd : DifferentiableAt ℝ (hoAPlusOp ω (l + 1) R) r := hA.differentiableAt (by norm_num)
  have hint := intertwine_hoBPlusOp_hoRadialOp (ω := ω) (l := l + 1) hr hA
  rw [show l + 1 + 1 = l + 2 by ring] at hint
  rw [hoShiftPlusOp_apply, hoShiftPlusOp_def, show l + 2 - 1 = l + 1 by ring,
    hoBPlusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hev,
    firstOrderHO_sub hHA (hAd.const_mul _), firstOrderHO_const_mul hAd]
  simp only [← hoBPlusOp_eq_firstOrderHO]
  rw [hint]
  ring

/-- Intertwining relation `Λ_{l,r}^- H_l = (H_l + 2 ω) Λ_{l,r}^-`. -/
theorem intertwine_hoLadderMinusOp_hoRadialOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r) :
    hoLadderMinusOp ω l (hoRadialOp ω l R) r =
      hoRadialOp ω l (hoLadderMinusOp ω l R) r + 2 * (ω : ℂ) * hoLadderMinusOp ω l R r := by
  have hev : hoAMinusOp ω l (hoRadialOp ω l R) =ᶠ[𝓝 r]
      fun x ↦ hoRadialOp ω (l - 1) (hoAMinusOp ω l R) x + (ω : ℂ) * hoAMinusOp ω l R x := by
    filter_upwards [isOpen_ne.mem_nhds hr, hR.eventually (by decide)] with x hx hRx
    exact intertwine_hoAMinusOp_hoRadialOp hx (hRx.of_le (by norm_num))
  have hA : ContDiffAt ℝ 3 (hoAMinusOp ω l R) r := by
    rw [hoAMinusOp_eq_firstOrderHO]
    exact contDiffAt_firstOrderHO hr hR (by norm_num)
  have hHA : DifferentiableAt ℝ (hoRadialOp ω (l - 1) (hoAMinusOp ω l R)) r :=
    (contDiffAt_hoRadialOp (m := 1) hr hA (by norm_num)).differentiableAt (by norm_num)
  have hAd : DifferentiableAt ℝ (hoAMinusOp ω l R) r := hA.differentiableAt (by norm_num)
  have hint := intertwine_hoBPlusOp_hoRadialOp (ω := ω) (l := l - 1) hr hA
  rw [sub_add_cancel] at hint
  rw [hoLadderMinusOp_apply, hoLadderMinusOp_def, hoBPlusOp_eq_firstOrderHO,
    firstOrderHO_congr_nhds hev, firstOrderHO_add hHA (hAd.const_mul _),
    firstOrderHO_const_mul hAd]
  simp only [← hoBPlusOp_eq_firstOrderHO]
  rw [hint]
  ring

/-- Intertwining relation `Λ_{l,r}^+ H_l = (H_l - 2 ω) Λ_{l,r}^+`. -/
theorem intertwine_hoLadderPlusOp_hoRadialOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r) :
    hoLadderPlusOp ω l (hoRadialOp ω l R) r =
      hoRadialOp ω l (hoLadderPlusOp ω l R) r - 2 * (ω : ℂ) * hoLadderPlusOp ω l R r := by
  have hev : hoAPlusOp ω (l + 1) (hoRadialOp ω l R) =ᶠ[𝓝 r]
      fun x ↦ hoRadialOp ω (l + 1) (hoAPlusOp ω (l + 1) R) x -
        (ω : ℂ) * hoAPlusOp ω (l + 1) R x := by
    filter_upwards [isOpen_ne.mem_nhds hr, hR.eventually (by decide)] with x hx hRx
    exact intertwine_hoAPlusOp_hoRadialOp hx (hRx.of_le (by norm_num))
  have hA : ContDiffAt ℝ 3 (hoAPlusOp ω (l + 1) R) r := by
    rw [hoAPlusOp_eq_firstOrderHO]
    exact contDiffAt_firstOrderHO hr hR (by norm_num)
  have hHA : DifferentiableAt ℝ (hoRadialOp ω (l + 1) (hoAPlusOp ω (l + 1) R)) r :=
    (contDiffAt_hoRadialOp (m := 1) hr hA (by norm_num)).differentiableAt (by norm_num)
  have hAd : DifferentiableAt ℝ (hoAPlusOp ω (l + 1) R) r := hA.differentiableAt (by norm_num)
  have hint := intertwine_hoBMinusOp_hoRadialOp (ω := ω) (l := l + 1) hr hA
  rw [add_sub_cancel_right] at hint
  rw [hoLadderPlusOp_apply, hoLadderPlusOp_def, hoBMinusOp_eq_firstOrderHO,
    firstOrderHO_congr_nhds hev, firstOrderHO_sub hHA (hAd.const_mul _),
    firstOrderHO_const_mul hAd]
  simp only [← hoBMinusOp_eq_firstOrderHO]
  rw [hint]
  ring

/-- Commutation relation `[H_l, Λ_{l,r}^+] = 2 ω Λ_{l,r}^+`. -/
theorem comm_hoRadialOp_hoLadderPlusOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r) :
    hoRadialOp ω l (hoLadderPlusOp ω l R) r - hoLadderPlusOp ω l (hoRadialOp ω l R) r =
      2 * (ω : ℂ) * hoLadderPlusOp ω l R r := by
  have h := intertwine_hoLadderPlusOp_hoRadialOp (ω := ω) (l := l) hr hR
  linear_combination -h

/-- Commutation relation `[H_l, Λ_{l,r}^-] = -2 ω Λ_{l,r}^-`. -/
theorem comm_hoRadialOp_hoLadderMinusOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r) :
    hoRadialOp ω l (hoLadderMinusOp ω l R) r - hoLadderMinusOp ω l (hoRadialOp ω l R) r =
      -2 * (ω : ℂ) * hoLadderMinusOp ω l R r := by
  have h := intertwine_hoLadderMinusOp_hoRadialOp (ω := ω) (l := l) hr hR
  linear_combination -h

/-- Explicit second-order expansion of `Λ_{l,r}^-`, showing that its dependence on `l` enters only
through the centrifugal invariant `l(l + 1)`. -/
theorem hoLadderMinusOp_eq_explicit {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    hoLadderMinusOp ω l R r =
      -deriv (deriv R) r - (2 / (r : ℂ) + (ω : ℂ) * (r : ℂ)) * deriv R r +
        (l * (l + 1) / (r : ℂ) ^ 2 - 3 * (ω : ℂ) / 2 -
          (ω : ℂ) ^ 2 / 4 * (r : ℂ) ^ 2) * R r := by
  rw [hoLadderMinusOp_apply, hoAMinusOp_eq_firstOrderHO, hoBPlusOp_eq_firstOrderHO,
    firstOrderHO_comp hr hR]
  ring

/-- Explicit second-order expansion of `Λ_{l,r}^+`, showing that its dependence on `l` enters only
through the centrifugal invariant `l(l + 1)`. -/
theorem hoLadderPlusOp_eq_explicit {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    hoLadderPlusOp ω l R r =
      -deriv (deriv R) r - (2 / (r : ℂ) - (ω : ℂ) * (r : ℂ)) * deriv R r +
        (l * (l + 1) / (r : ℂ) ^ 2 + 3 * (ω : ℂ) / 2 -
          (ω : ℂ) ^ 2 / 4 * (r : ℂ) ^ 2) * R r := by
  rw [hoLadderPlusOp_apply, hoAPlusOp_eq_firstOrderHO, hoBMinusOp_eq_firstOrderHO,
    firstOrderHO_comp hr hR]
  ring

end

private lemma hoAMinusOp_comp_hoBPlusOp_eq {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    hoAMinusOp ω (l + 2) (hoBPlusOp ω (l + 2) R) r =
      hoBPlusOp ω (l + 1) (hoAMinusOp ω (l + 1) R) r := by
  simp only [hoBPlusOp_eq_firstOrderHO, hoAMinusOp_eq_firstOrderHO]
  rw [firstOrderHO_comp hr hR, firstOrderHO_comp hr hR]
  ring

private lemma hoAPlusOp_comp_hoBMinusOp_eq {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    hoAPlusOp ω (l - 1) (hoBMinusOp ω (l - 1) R) r =
      hoBMinusOp ω l (hoAPlusOp ω l R) r := by
  simp only [hoBMinusOp_eq_firstOrderHO, hoAPlusOp_eq_firstOrderHO]
  rw [firstOrderHO_comp hr hR, firstOrderHO_comp hr hR]
  ring

@[expose] public section

/-- Shift-operator product identity
`Σ_{r,l + 2}^- Σ_{r,l + 2}^+ = H_l^2 - ((ω / 2)(2 l + 3))^2`. -/
theorem hoShiftMinusOp_comp_hoShiftPlusOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r) :
    hoShiftMinusOp ω (l + 2) (hoShiftPlusOp ω (l + 2) R) r =
      hoRadialOp ω l (hoRadialOp ω l R) r - ((ω : ℂ) / 2 * (2 * l + 3)) ^ 2 * R r := by
  have hA : ContDiffAt ℝ 3 (hoAPlusOp ω (l + 1) R) r := by
    rw [hoAPlusOp_eq_firstOrderHO]
    exact contDiffAt_firstOrderHO hr hR (by norm_num)
  have hev1 : hoAMinusOp ω (l + 2) (hoShiftPlusOp ω (l + 2) R) =ᶠ[𝓝 r]
      hoBPlusOp ω (l + 1) (hoAMinusOp ω (l + 1) (hoAPlusOp ω (l + 1) R)) := by
    filter_upwards [isOpen_ne.mem_nhds hr, hA.eventually (by decide)] with x hx hAx
    rw [hoShiftPlusOp_def, show l + 2 - 1 = l + 1 by ring]
    exact hoAMinusOp_comp_hoBPlusOp_eq hx (hAx.of_le (by norm_num))
  have hev2 : hoAMinusOp ω (l + 1) (hoAPlusOp ω (l + 1) R) =ᶠ[𝓝 r]
      fun x ↦ hoRadialOp ω l R x + ((ω : ℂ) / 2 * (2 * l + 3)) * R x := by
    filter_upwards [isOpen_ne.mem_nhds hr, hR.eventually (by decide)] with x hx hRx
    have h := hoAMinusOp_comp_hoAPlusOp (ω := ω) (l := l) hx (hRx.of_le (by norm_num))
    linear_combination h
  have hHR2 : ContDiffAt ℝ 2 (hoRadialOp ω l R) r := contDiffAt_hoRadialOp hr hR (by norm_num)
  have hR2 : ContDiffAt ℝ 2 R r := hR.of_le (by norm_num)
  have hev3 : hoBPlusOp ω (l + 1) (hoAMinusOp ω (l + 1) (hoAPlusOp ω (l + 1) R)) =ᶠ[𝓝 r]
      fun x ↦ hoBPlusOp ω (l + 1) (hoRadialOp ω l R) x +
        ((ω : ℂ) / 2 * (2 * l + 3)) * hoBPlusOp ω (l + 1) R x := by
    filter_upwards [hev2.eventually_nhds, hHR2.eventually (by decide),
      hR2.eventually (by decide)] with x hx hHRx hRx
    have hHRd : DifferentiableAt ℝ (hoRadialOp ω l R) x := hHRx.differentiableAt (by norm_num)
    have hRd : DifferentiableAt ℝ R x := hRx.differentiableAt (by norm_num)
    rw [hoBPlusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hx,
      firstOrderHO_add hHRd (hRd.const_mul _), firstOrderHO_const_mul hRd]
    simp only [← hoBPlusOp_eq_firstOrderHO]
  have hBHR : DifferentiableAt ℝ (hoBPlusOp ω (l + 1) (hoRadialOp ω l R)) r := by
    rw [hoBPlusOp_eq_firstOrderHO]
    exact (contDiffAt_firstOrderHO (m := 1) hr hHR2 (by norm_num)).differentiableAt (by norm_num)
  have hBR : DifferentiableAt ℝ (hoBPlusOp ω (l + 1) R) r := by
    rw [hoBPlusOp_eq_firstOrderHO]
    exact (contDiffAt_firstOrderHO (m := 1) hr hR2 (by norm_num)).differentiableAt (by norm_num)
  have hstep1 := hoBMinusOp_comp_hoBPlusOp (ω := ω) (l := l) hr hHR2
  have hstep2 := hoBMinusOp_comp_hoBPlusOp (ω := ω) (l := l) hr hR2
  rw [hoShiftMinusOp_apply, show l + 2 - 1 = l + 1 by ring, hoBMinusOp_eq_firstOrderHO,
    firstOrderHO_congr_nhds (hev1.trans hev3), firstOrderHO_add hBHR (hBR.const_mul _),
    firstOrderHO_const_mul hBR]
  simp only [← hoBMinusOp_eq_firstOrderHO]
  linear_combination hstep1 + ((ω : ℂ) / 2 * (2 * l + 3)) * hstep2

/-- Shift-operator product identity
`Σ_{r,l}^+ Σ_{r,l}^- = H_l^2 - ((ω / 2)(2 l - 1))^2`. -/
theorem hoShiftPlusOp_comp_hoShiftMinusOp {ω : ℝ} {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r) :
    hoShiftPlusOp ω l (hoShiftMinusOp ω l R) r =
      hoRadialOp ω l (hoRadialOp ω l R) r - ((ω : ℂ) / 2 * (2 * l - 1)) ^ 2 * R r := by
  have hA : ContDiffAt ℝ 3 (hoAMinusOp ω l R) r := by
    rw [hoAMinusOp_eq_firstOrderHO]
    exact contDiffAt_firstOrderHO hr hR (by norm_num)
  have hev1 : hoAPlusOp ω (l - 1) (hoShiftMinusOp ω l R) =ᶠ[𝓝 r]
      hoBMinusOp ω l (hoAPlusOp ω l (hoAMinusOp ω l R)) := by
    filter_upwards [isOpen_ne.mem_nhds hr, hA.eventually (by decide)] with x hx hAx
    rw [hoShiftMinusOp_def]
    exact hoAPlusOp_comp_hoBMinusOp_eq hx (hAx.of_le (by norm_num))
  have hev2 : hoAPlusOp ω l (hoAMinusOp ω l R) =ᶠ[𝓝 r]
      fun x ↦ hoRadialOp ω l R x + ((ω : ℂ) / 2 * (2 * l - 1)) * R x := by
    filter_upwards [isOpen_ne.mem_nhds hr, hR.eventually (by decide)] with x hx hRx
    have h := hoAPlusOp_comp_hoAMinusOp (ω := ω) (l := l) hx (hRx.of_le (by norm_num))
    linear_combination h
  have hHR2 : ContDiffAt ℝ 2 (hoRadialOp ω l R) r := contDiffAt_hoRadialOp hr hR (by norm_num)
  have hR2 : ContDiffAt ℝ 2 R r := hR.of_le (by norm_num)
  have hev3 : hoBMinusOp ω l (hoAPlusOp ω l (hoAMinusOp ω l R)) =ᶠ[𝓝 r]
      fun x ↦ hoBMinusOp ω l (hoRadialOp ω l R) x +
        ((ω : ℂ) / 2 * (2 * l - 1)) * hoBMinusOp ω l R x := by
    filter_upwards [hev2.eventually_nhds, hHR2.eventually (by decide),
      hR2.eventually (by decide)] with x hx hHRx hRx
    have hHRd : DifferentiableAt ℝ (hoRadialOp ω l R) x := hHRx.differentiableAt (by norm_num)
    have hRd : DifferentiableAt ℝ R x := hRx.differentiableAt (by norm_num)
    rw [hoBMinusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hx,
      firstOrderHO_add hHRd (hRd.const_mul _), firstOrderHO_const_mul hRd]
    simp only [← hoBMinusOp_eq_firstOrderHO]
  have hBHR : DifferentiableAt ℝ (hoBMinusOp ω l (hoRadialOp ω l R)) r := by
    rw [hoBMinusOp_eq_firstOrderHO]
    exact (contDiffAt_firstOrderHO (m := 1) hr hHR2 (by norm_num)).differentiableAt (by norm_num)
  have hBR : DifferentiableAt ℝ (hoBMinusOp ω l R) r := by
    rw [hoBMinusOp_eq_firstOrderHO]
    exact (contDiffAt_firstOrderHO (m := 1) hr hR2 (by norm_num)).differentiableAt (by norm_num)
  have hstep1 := hoBPlusOp_comp_hoBMinusOp (ω := ω) (l := l) hr hHR2
  have hstep2 := hoBPlusOp_comp_hoBMinusOp (ω := ω) (l := l) hr hR2
  rw [hoShiftPlusOp_apply, hoBPlusOp_eq_firstOrderHO,
    firstOrderHO_congr_nhds (hev1.trans hev3), firstOrderHO_add hBHR (hBR.const_mul _),
    firstOrderHO_const_mul hBR]
  simp only [← hoBPlusOp_eq_firstOrderHO]
  linear_combination hstep1 + ((ω : ℂ) / 2 * (2 * l - 1)) * hstep2

/-! ### Explicit radial eigenfunctions and even ground-state tower -/

/-- The maximal angular-momentum radial eigenfunction
`R_l^l(r) = r^l exp(-(ω / 4) r^2)` of the three-dimensional harmonic oscillator. -/
noncomputable def hoMaxAngState (ω : ℝ) (l : ℕ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ l * Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2)

/-- Unfolding lemma for `hoMaxAngState`. -/
theorem hoMaxAngState_def (ω : ℝ) (l : ℕ) (r : ℝ) :
    hoMaxAngState ω l r = (r : ℂ) ^ l * Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2) :=
  rfl

/-- `hoMaxAngState ω l` is real-analytic (`C^⊤`) on `ℝ`. -/
theorem contDiff_hoMaxAngState (ω : ℝ) (l : ℕ) :
    ContDiff ℝ ⊤ (hoMaxAngState ω l) := by
  have hofReal : ContDiff ℝ ⊤ (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
  exact (hofReal.pow l).mul ((contDiff_const.mul (hofReal.pow 2)).cexp)

/-- Nonvanishing witness: `hoMaxAngState ω l 1 ≠ 0`. -/
theorem hoMaxAngState_ne_zero (ω : ℝ) (l : ℕ) : hoMaxAngState ω l 1 ≠ 0 := by
  simp [hoMaxAngState_def, Complex.exp_ne_zero]

end

private lemma hasDerivAt_hoMaxAngState (ω : ℝ) (l : ℕ) (r : ℝ) :
    HasDerivAt (hoMaxAngState ω l)
      (((l : ℂ) * (r : ℂ) ^ (l - 1) - ((ω : ℂ) / 2) * (r : ℂ) ^ (l + 1)) *
        Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2)) r := by
  have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ l) ((l : ℂ) * (r : ℂ) ^ (l - 1)) r :=
    hasDerivAt_ofReal_pow l r
  have hexp_arg : HasDerivAt (fun x : ℝ ↦ -((ω : ℂ) / 4) * (x : ℂ) ^ 2)
      (-((ω : ℂ) / 2) * (r : ℂ)) r := by
    have hsq : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      simpa using hasDerivAt_ofReal_pow 2 r
    convert hsq.const_mul (-((ω : ℂ) / 4)) using 1
    ring
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-((ω : ℂ) / 4) * (x : ℂ) ^ 2))
      (Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2) * (-((ω : ℂ) / 2) * (r : ℂ))) r :=
    hexp_arg.cexp
  have hmul : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ l * Complex.exp (-((ω : ℂ) / 4) * (x : ℂ) ^ 2))
      (((l : ℂ) * (r : ℂ) ^ (l - 1)) * Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2) +
        (r : ℂ) ^ l * (Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2) *
          (-((ω : ℂ) / 2) * (r : ℂ)))) r :=
    hpow.mul hexp
  have heq : (((l : ℂ) * (r : ℂ) ^ (l - 1)) * Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2) +
      (r : ℂ) ^ l * (Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2) * (-((ω : ℂ) / 2) * (r : ℂ)))) =
      (((l : ℂ) * (r : ℂ) ^ (l - 1) - ((ω : ℂ) / 2) * (r : ℂ) ^ (l + 1)) *
        Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2)) := by
    rw [pow_succ]
    ring
  rw [heq] at hmul
  exact hmul

@[expose] public section

/-- The maximal angular-momentum state `R_l^l` is annihilated by `b_{l + 1}^+` for `r ≠ 0`. -/
theorem hoBPlusOp_hoMaxAngState (ω : ℝ) (l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    hoBPlusOp ω ((l : ℂ) + 1) (hoMaxAngState ω l) r = 0 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [hoBPlusOp_def, (hasDerivAt_hoMaxAngState ω l r).deriv, hoMaxAngState_def]
  cases l with
  | zero =>
    simp only [Nat.cast_zero, zero_add, sub_self, zero_div, zero_sub, zero_mul, pow_zero,
      pow_one, one_mul]
    ring
  | succ k =>
    simp only [Nat.add_sub_cancel, add_sub_cancel_right]
    field_simp [hrC]
    ring

/-- The maximal angular-momentum state `R_l^l` is an eigenfunction of `H_l` with energy
`E_l = (ω / 2)(2 l + 3)` for `r ≠ 0`. -/
theorem hoRadialOp_hoMaxAngState (ω : ℝ) (l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    hoRadialOp ω (l : ℂ) (hoMaxAngState ω l) r = hoEnergy ω l * hoMaxAngState ω l r := by
  have hR : ContDiffAt ℝ 2 (hoMaxAngState ω l) r :=
    ((contDiff_hoMaxAngState ω l).contDiffAt).of_le (by norm_num)
  have hfact := hoBMinusOp_comp_hoBPlusOp (ω := ω) (l := (l : ℂ)) hr hR
  have hev : hoBPlusOp ω ((l : ℂ) + 1) (hoMaxAngState ω l) =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    exact hoBPlusOp_hoMaxAngState ω l hx
  have hzero : hoBMinusOp ω ((l : ℂ) + 1) (hoBPlusOp ω ((l : ℂ) + 1) (hoMaxAngState ω l)) r =
      0 := by
    rw [hoBMinusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hev, firstOrderHO_zero]
  rw [← hfact, hzero, zero_add, hoEnergy_def]

/-- The even ground state `R_0^0` is annihilated by the lowering ladder operator `Λ_{0,r}^-`
for `r ≠ 0`. -/
theorem hoLadderMinusOp_hoMaxAngState_zero (ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    hoLadderMinusOp ω 0 (hoMaxAngState ω 0) r = 0 := by
  have hev : hoAMinusOp ω 0 (hoMaxAngState ω 0) =ᶠ[𝓝 r]
      fun x : ℝ ↦ ((x : ℂ))⁻¹ * Complex.exp (-((ω : ℂ) / 4) * (x : ℂ) ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    rw [hoAMinusOp_def, (hasDerivAt_hoMaxAngState ω 0 x).deriv, hoMaxAngState_def]
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, one_mul, zero_mul, zero_sub]
    field_simp [hxC]
    ring
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hinv : HasDerivAt (fun x : ℝ ↦ ((x : ℂ))⁻¹) (-1 / (r : ℂ) ^ 2) r := by
    simpa [one_div] using hasDerivAt_ofReal_div 1 hr
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-((ω : ℂ) / 4) * (x : ℂ) ^ 2))
      (Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2) * (-((ω : ℂ) / 2) * (r : ℂ))) r := by
    have hsq : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      simpa using hasDerivAt_ofReal_pow 2 r
    have harg : HasDerivAt (fun x : ℝ ↦ -((ω : ℂ) / 4) * (x : ℂ) ^ 2)
        (-((ω : ℂ) / 2) * (r : ℂ)) r := by
      convert hsq.const_mul (-((ω : ℂ) / 4)) using 1
      ring
    exact harg.cexp
  have hprod : HasDerivAt
      (fun x : ℝ ↦ ((x : ℂ))⁻¹ * Complex.exp (-((ω : ℂ) / 4) * (x : ℂ) ^ 2))
      ((-1 / (r : ℂ) ^ 2) * Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2) +
        ((r : ℂ))⁻¹ * (Complex.exp (-((ω : ℂ) / 4) * (r : ℂ) ^ 2) *
          (-((ω : ℂ) / 2) * (r : ℂ)))) r :=
    hinv.mul hexp
  rw [hoLadderMinusOp_apply, hoBPlusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hev,
    ← hoBPlusOp_eq_firstOrderHO, hoBPlusOp_def, hprod.deriv]
  field_simp [hrC]
  ring

/-- The odd ground state `R_1^1` is annihilated by the lowering ladder operator `Λ_{1,r}^-`
for `r ≠ 0`. -/
theorem hoLadderMinusOp_hoMaxAngState_one (ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    hoLadderMinusOp ω 1 (hoMaxAngState ω 1) r = 0 := by
  have hev : hoAMinusOp ω 1 (hoMaxAngState ω 1) =ᶠ[𝓝 r]
      fun x : ℝ ↦ 3 * hoMaxAngState ω 0 x := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    rw [hoAMinusOp_def, (hasDerivAt_hoMaxAngState ω 1 x).deriv, hoMaxAngState_def,
      hoMaxAngState_def]
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, pow_one, one_mul]
    field_simp [hxC]
    ring
  have hR0d : DifferentiableAt ℝ (hoMaxAngState ω 0) r :=
    ((contDiff_hoMaxAngState ω 0).contDiffAt).differentiableAt (by simp)
  rw [hoLadderMinusOp_apply, hoBPlusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hev,
    firstOrderHO_const_mul hR0d, ← hoBPlusOp_eq_firstOrderHO]
  have h0 := hoBPlusOp_hoMaxAngState ω 0 hr
  simp only [Nat.cast_zero, zero_add] at h0
  rw [h0, mul_zero]

/-- The even-sector `l = 0` radial eigenstate tower generated recursively by applying the raising
ladder operator `Λ_{0,r}^+` to the ground state `R_0^0`. -/
noncomputable def hoEvenRadialState (ω : ℝ) : ℕ → ℝ → ℂ
  | 0 => hoMaxAngState ω 0
  | k + 1 => hoLadderPlusOp ω 0 (hoEvenRadialState ω k)

/-- Unfolding lemma for `hoEvenRadialState` at `k = 0`. -/
@[simp]
theorem hoEvenRadialState_zero (ω : ℝ) :
    hoEvenRadialState ω 0 = hoMaxAngState ω 0 :=
  rfl

/-- Unfolding lemma for `hoEvenRadialState` at `k + 1`. -/
@[simp]
theorem hoEvenRadialState_succ (ω : ℝ) (k : ℕ) :
    hoEvenRadialState ω (k + 1) = hoLadderPlusOp ω 0 (hoEvenRadialState ω k) :=
  rfl

/-- Every even-sector radial state `hoEvenRadialState ω k` is real-analytic (`C^⊤`) at every
`r ≠ 0`. -/
theorem contDiffAt_hoEvenRadialState (ω : ℝ) (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ⊤ (hoEvenRadialState ω k) r := by
  induction k with
  | zero =>
    exact (contDiff_hoMaxAngState ω 0).contDiffAt
  | succ k ih =>
    rw [hoEvenRadialState_succ, hoLadderPlusOp_def, hoBMinusOp_eq_firstOrderHO]
    have hA : ContDiffAt ℝ ⊤ (hoAPlusOp ω (0 + 1) (hoEvenRadialState ω k)) r := by
      rw [hoAPlusOp_eq_firstOrderHO]
      exact contDiffAt_firstOrderHO (n := ⊤) hr ih (by simp)
    exact contDiffAt_firstOrderHO (n := ⊤) hr hA (by simp)

/-- Every even-sector radial state `hoEvenRadialState ω k` is real-analytic (`C^⊤`) on `{0}ᶜ`. -/
theorem contDiffOn_hoEvenRadialState (ω : ℝ) (k : ℕ) :
    ContDiffOn ℝ ⊤ (hoEvenRadialState ω k) {0}ᶜ :=
  fun _ hr ↦ (contDiffAt_hoEvenRadialState ω k hr).contDiffWithinAt

/-- Every even-sector radial state `hoEvenRadialState ω k` satisfies the `l = 0` radial harmonic
oscillator eigenvalue equation with energy `E_{2 k} = (ω / 2)(4 k + 3)` for `r ≠ 0`. -/
theorem hoRadialOp_hoEvenRadialState (ω : ℝ) (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    hoRadialOp ω 0 (hoEvenRadialState ω k) r = hoEnergy ω (2 * k) * hoEvenRadialState ω k r := by
  induction k generalizing r with
  | zero =>
    simpa using hoRadialOp_hoMaxAngState ω 0 hr
  | succ k ih =>
    have hCk : ContDiffAt ℝ 4 (hoEvenRadialState ω k) r :=
      (contDiffAt_hoEvenRadialState ω k hr).of_le (by simp)
    have hcomm := comm_hoRadialOp_hoLadderPlusOp (ω := ω) (l := 0) hr hCk
    have hev : hoRadialOp ω 0 (hoEvenRadialState ω k) =ᶠ[𝓝 r]
        fun x ↦ hoEnergy ω (2 * k) * hoEvenRadialState ω k x := by
      filter_upwards [isOpen_ne.mem_nhds hr] with x hx
      exact ih hx
    have hevA : hoAPlusOp ω (0 + 1) (hoRadialOp ω 0 (hoEvenRadialState ω k)) =ᶠ[𝓝 r]
        fun x ↦ hoEnergy ω (2 * k) * hoAPlusOp ω (0 + 1) (hoEvenRadialState ω k) x := by
      filter_upwards [hev.eventually_nhds,
        (contDiffAt_hoEvenRadialState ω k hr).eventually (by decide)] with x hx hCx
      have hxd : DifferentiableAt ℝ (hoEvenRadialState ω k) x := hCx.differentiableAt (by simp)
      rw [hoAPlusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hx,
        firstOrderHO_const_mul hxd, ← hoAPlusOp_eq_firstOrderHO]
    have hAd : DifferentiableAt ℝ (hoAPlusOp ω (0 + 1) (hoEvenRadialState ω k)) r := by
      rw [hoAPlusOp_eq_firstOrderHO]
      exact (contDiffAt_firstOrderHO (m := 1) hr (contDiffAt_hoEvenRadialState ω k hr)
        (by simp)).differentiableAt (by norm_num)
    have hmul : hoLadderPlusOp ω 0 (hoRadialOp ω 0 (hoEvenRadialState ω k)) r =
        hoEnergy ω (2 * k) * hoLadderPlusOp ω 0 (hoEvenRadialState ω k) r := by
      rw [hoLadderPlusOp_apply, hoBMinusOp_eq_firstOrderHO, firstOrderHO_congr_nhds hevA,
        firstOrderHO_const_mul hAd, ← hoBMinusOp_eq_firstOrderHO, ← hoLadderPlusOp_apply]
    have hE : hoEnergy ω (2 * (k + 1)) = hoEnergy ω (2 * k) + 2 * (ω : ℂ) := by
      simp only [hoEnergy_def, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [hoEvenRadialState_succ, hE]
    linear_combination hcomm + hmul

end

end Papers.arxiv_2305_10147
