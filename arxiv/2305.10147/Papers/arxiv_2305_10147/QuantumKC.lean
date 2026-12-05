module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quantum Radial Kepler–Coulomb Factorization, Shift Operators, and Dilation Ladders

Complete `sorry`-free formalization of Section 4 of Şengül Kuru, Javier Negro, and Sergio
Salamanca, *Quantum, classical symmetries and action-angle variables by factorization of
superintegrable systems* (`arXiv:2305.10147v1`, `KC_HO_17may23.tex`,
lines 637–768), using genuine differential calculus (`deriv` on `ℝ → ℂ`) in Lean with standard
axioms.

## Main declarations

- **Radial Kepler–Coulomb Hamiltonian and discrete energy levels**:
  `Papers.arxiv_2305_10147.kcRadialOp`, `Papers.arxiv_2305_10147.kcEnergy`.
- **Angular-momentum radial shift operators and Darboux factorizations**:
  `Papers.arxiv_2305_10147.kcShiftPlusOp`, `Papers.arxiv_2305_10147.kcShiftMinusOp`,
  `Papers.arxiv_2305_10147.kcShiftMinusOp_comp_kcShiftPlusOp`,
  `Papers.arxiv_2305_10147.kcShiftPlusOp_comp_kcShiftMinusOp`,
  `Papers.arxiv_2305_10147.intertwine_kcShiftPlusOp_kcRadialOp`,
  `Papers.arxiv_2305_10147.intertwine_kcShiftMinusOp_kcRadialOp`.
- **Rescaled auxiliary operator, dilation operators, and energy ladder operators**:
  `Papers.arxiv_2305_10147.kcAuxOp`, `Papers.arxiv_2305_10147.kcAuxConst`,
  `Papers.arxiv_2305_10147.dilationOp`,
  `Papers.arxiv_2305_10147.dilationOp_comp`, `Papers.arxiv_2305_10147.dilationOp_inv_comp`,
  `Papers.arxiv_2305_10147.dilationOp_comp_inv`, `Papers.arxiv_2305_10147.dilationOp_mul_r`,
  `Papers.arxiv_2305_10147.deriv_dilationOp`, `Papers.arxiv_2305_10147.r_mul_deriv_dilationOp`,
  `Papers.arxiv_2305_10147.kcLadderPlusOp`, `Papers.arxiv_2305_10147.kcLadderMinusOp`,
  `Papers.arxiv_2305_10147.kcAuxOp_eq_iff_kcRadialOp`,
  `Papers.arxiv_2305_10147.kcLadderPlusOp_comp_kcLadderMinusOp`,
  `Papers.arxiv_2305_10147.kcLadderMinusOp_comp_kcLadderPlusOp`,
  `Papers.arxiv_2305_10147.kcLadder_comm`,
  `Papers.arxiv_2305_10147.intertwine_kcLadderMinusOp_kcAuxOp`,
  `Papers.arxiv_2305_10147.intertwine_kcLadderPlusOp_kcAuxOp`,
  `Papers.arxiv_2305_10147.comm_kcRadialOp_kcLadderPlusOp_on_eigen`,
  `Papers.arxiv_2305_10147.not_comm_kcRadialOp_kcLadderPlusOp_paper_sign`,
  `Papers.arxiv_2305_10147.not_comm_kcRadialOp_kcLadderPlusOp_unrestricted`.
- **Extremal circular states and recursively generated zero-angular-momentum states**:
  `Papers.arxiv_2305_10147.kcCircularState`, `Papers.arxiv_2305_10147.contDiff_kcCircularState`,
  `Papers.arxiv_2305_10147.kcShiftPlusOp_kcCircularState`,
  `Papers.arxiv_2305_10147.kcRadialOp_kcCircularState`,
  `Papers.arxiv_2305_10147.kcLadderMinusOp_kcCircularState`,
  `Papers.arxiv_2305_10147.kcZeroAngState`, `Papers.arxiv_2305_10147.contDiff_kcZeroAngState`,
  `Papers.arxiv_2305_10147.kcAuxOp_kcZeroAngState`,
  `Papers.arxiv_2305_10147.kcRadialOp_kcZeroAngState`,
  `Papers.arxiv_2305_10147.kcZeroAngState_one`.

## Source correspondence

All references are to Section 4 of `KC_HO_17may23.tex` (`arXiv:2305.10147v1`, lines 637–768):
- `\label{c}` and `\label{schc}` (lines 641–665, 683–686): `kcRadialOp`, `kcEnergy`.
- Shift operators and factorizations (lines 648–661): `kcShiftPlusOp`, `kcShiftMinusOp`,
  `kcShiftMinusOp_comp_kcShiftPlusOp`, `kcShiftPlusOp_comp_kcShiftMinusOp`,
  `intertwine_kcShiftPlusOp_kcRadialOp`, `intertwine_kcShiftMinusOp_kcRadialOp`.
- `\label{sch1c}`,
  `\label{akc}` (lines 690–745): `kcAuxOp`, `kcAuxConst`, `dilationOp`, `dilationOp_comp`,
  `dilationOp_inv_comp`, `dilationOp_comp_inv`, `dilationOp_mul_r`, `deriv_dilationOp`,
  `r_mul_deriv_dilationOp`, `kcLadderPlusOp`, `kcLadderMinusOp`, `kcAuxOp_eq_iff_kcRadialOp`,
  `kcLadderPlusOp_comp_kcLadderMinusOp`, `kcLadderMinusOp_comp_kcLadderPlusOp`, `kcLadder_comm`,
  `intertwine_kcLadderMinusOp_kcAuxOp`, `intertwine_kcLadderPlusOp_kcAuxOp`,
  `comm_kcRadialOp_kcLadderPlusOp_on_eigen`.
- Extremal ground/circular states and ladder generation (lines 757–767): `kcCircularState`,
  `contDiff_kcCircularState`, `kcShiftPlusOp_kcCircularState`, `kcRadialOp_kcCircularState`,
  `kcLadderMinusOp_kcCircularState`, `kcZeroAngState`, `contDiff_kcZeroAngState`,
  `kcAuxOp_kcZeroAngState`, `kcRadialOp_kcZeroAngState`, `kcZeroAngState_one`.

## Formalization Notes

In `arXiv:2305.10147v1` (Section 4.2, line 743), the second relation writes
$[\hat{H}_\ell, \hat{\Lambda}^+_{r,n}] = \hat{\Lambda}^+_{r,n}(E_\ell^{n-1} - E_\ell^n)$. Two
statement discrepancies arise:
1. Because $\hat{\Lambda}^+_{r,n}$ intertwines the rescaled operators
   $\hat{h}_n = r^2(\hat{H}_\ell - E_n) - \ell(\ell + 1)$ rather than $\hat{H}_\ell$ directly on
   arbitrary functions, the commutator relation holds on $E_{n-1}$-eigenfunctions of $\hat{H}_\ell$
   rather than as an unrestricted differential-operator identity
   (`not_comm_kcRadialOp_kcLadderPlusOp_unrestricted`).
2. On an eigenfunction $R$ satisfying $\hat{H}_\ell R = E_{n-1} R$, one has
   $\hat{H}_\ell (\hat{\Lambda}^+_{r,n} R) = E_n (\hat{\Lambda}^+_{r,n} R)$, so the commutator
   evaluates to $(E_n - E_{n-1}) \hat{\Lambda}^+_{r,n} R$ with opposite sign to
   $E_{n-1} - E_n$ (`not_comm_kcRadialOp_kcLadderPlusOp_paper_sign`; repaired statement proved in
   `comm_kcRadialOp_kcLadderPlusOp_on_eigen`).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2305_10147

/-! ### Private calculus helpers on `ℝ → ℂ` -/

private lemma differentiableAt_of_contDiffAt_two {R : ℝ → ℂ} {r : ℝ}
    (hR : ContDiffAt ℝ 2 R r) : DifferentiableAt ℝ R r :=
  hR.differentiableAt (by simp)

private lemma differentiableAt_deriv_of_contDiffAt_two {R : ℝ → ℂ} {r : ℝ}
    (hR : ContDiffAt ℝ 2 R r) : DifferentiableAt ℝ (deriv R) r :=
  (hR.derivWithin (m := 1) (by decide)).differentiableAt (by simp)

private lemma hasDerivAt_ofReal (r : ℝ) : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 r :=
  (hasDerivAt_id (r : ℂ)).comp_ofReal

private lemma hasDerivAt_const_div_ofReal (c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ c / (x : ℂ)) (-c / (r : ℂ) ^ 2) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  convert (hasDerivAt_const r c).div (hasDerivAt_ofReal r) hrC using 1
  ring

private lemma contDiffAt_const_div_ofReal (c : ℂ) {m : WithTop ℕ∞} {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ m (fun x : ℝ ↦ c / (x : ℂ)) r := by
  have hinv : ContDiffAt ℝ m (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (contDiffAt_id.inv hr)
  simpa [div_eq_mul_inv] using contDiffAt_const.mul hinv

/-! ### 1. Radial Kepler–Coulomb Hamiltonian and energy spectrum -/

/-- The reduced radial Kepler–Coulomb Schrödinger operator
$\hat{H}_\ell = -\partial_{rr} - \frac{2}{r}\partial_r + \frac{\ell(\ell+1)}{r^2} - \frac{k}{r}$
acting on a radial wave function `R : ℝ → ℂ` at radius `r : ℝ`. -/
noncomputable def kcRadialOp (k : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r +
    (l * (l + 1) / (r : ℂ) ^ 2 - (k : ℂ) / (r : ℂ)) * R r

/-- Definitional unfolding of `kcRadialOp`. -/
theorem kcRadialOp_def (k : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    kcRadialOp k l R = fun (r : ℝ) ↦
      -deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r +
        (l * (l + 1) / (r : ℂ) ^ 2 - (k : ℂ) / (r : ℂ)) * R r := rfl

/-- Pointwise evaluation of `kcRadialOp`. -/
theorem kcRadialOp_apply (k : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    kcRadialOp k l R r =
      -deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r +
        (l * (l + 1) / (r : ℂ) ^ 2 - (k : ℂ) / (r : ℂ)) * R r := rfl

/-- The radial Kepler–Coulomb Hamiltonian maps the zero function to zero. -/
@[simp]
theorem kcRadialOp_zero (k : ℝ) (l : ℂ) (r : ℝ) :
    kcRadialOp k l (fun _ ↦ 0) r = 0 := by
  simp [kcRadialOp_apply]

/-- Bound-state energy eigenvalue $E_n = -\frac{k^2}{4(n+1)^2}$ of the quantum Kepler–Coulomb
system at principal index `n : ℕ`. -/
noncomputable def kcEnergy (k : ℝ) (n : ℕ) : ℂ :=
  -((k : ℂ) ^ 2 / (4 * ((n : ℂ) + 1) ^ 2))

/-- Definitional unfolding of `kcEnergy`. -/
theorem kcEnergy_def (k : ℝ) (n : ℕ) :
    kcEnergy k n = -((k : ℂ) ^ 2 / (4 * ((n : ℂ) + 1) ^ 2)) := rfl

/-- At zero coupling `k = 0`, all Kepler–Coulomb energy levels `kcEnergy 0 n` vanish. -/
@[simp]
theorem kcEnergy_zero_left (n : ℕ) : kcEnergy 0 n = 0 := by
  simp [kcEnergy_def]

/-! ### 2. Radial Kepler–Coulomb shift operators and factorizations -/

/-- The upward angular-momentum radial shift operator
$\hat{\Sigma}^+_{r,\ell} = -\partial_r + \frac{\ell - 1}{r} - \frac{k}{2\ell}$ of the radial
Kepler–Coulomb Hamiltonian. -/
noncomputable def kcShiftPlusOp (k : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv R r + ((l - 1) / (r : ℂ) - (k : ℂ) / (2 * l)) * R r

/-- Definitional unfolding of `kcShiftPlusOp`. -/
theorem kcShiftPlusOp_def (k : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    kcShiftPlusOp k l R = fun (r : ℝ) ↦
      -deriv R r + ((l - 1) / (r : ℂ) - (k : ℂ) / (2 * l)) * R r := rfl

/-- Pointwise evaluation of `kcShiftPlusOp`. -/
theorem kcShiftPlusOp_apply (k : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    kcShiftPlusOp k l R r =
      -deriv R r + ((l - 1) / (r : ℂ) - (k : ℂ) / (2 * l)) * R r := rfl

/-- The upward shift operator `kcShiftPlusOp` maps the zero function to zero. -/
@[simp]
theorem kcShiftPlusOp_zero (k : ℝ) (l : ℂ) (r : ℝ) :
    kcShiftPlusOp k l (fun _ ↦ 0) r = 0 := by
  simp [kcShiftPlusOp_apply]

/-- The downward angular-momentum radial shift operator
$\hat{\Sigma}^-_{r,\ell} = \partial_r + \frac{\ell + 1}{r} - \frac{k}{2\ell}$ of the radial
Kepler–Coulomb Hamiltonian. -/
noncomputable def kcShiftMinusOp (k : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv R r + ((l + 1) / (r : ℂ) - (k : ℂ) / (2 * l)) * R r

/-- Definitional unfolding of `kcShiftMinusOp`. -/
theorem kcShiftMinusOp_def (k : ℝ) (l : ℂ) (R : ℝ → ℂ) :
    kcShiftMinusOp k l R = fun (r : ℝ) ↦
      deriv R r + ((l + 1) / (r : ℂ) - (k : ℂ) / (2 * l)) * R r := rfl

/-- Pointwise evaluation of `kcShiftMinusOp`. -/
theorem kcShiftMinusOp_apply (k : ℝ) (l : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    kcShiftMinusOp k l R r =
      deriv R r + ((l + 1) / (r : ℂ) - (k : ℂ) / (2 * l)) * R r := rfl

/-- The downward shift operator `kcShiftMinusOp` maps the zero function to zero. -/
@[simp]
theorem kcShiftMinusOp_zero (k : ℝ) (l : ℂ) (r : ℝ) :
    kcShiftMinusOp k l (fun _ ↦ 0) r = 0 := by
  simp [kcShiftMinusOp_apply]

private lemma deriv_kcShiftPlusOp (k : ℝ) (m : ℂ) {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    deriv (kcShiftPlusOp k m R) r =
      -deriv (deriv R) r - (m - 1) / (r : ℂ) ^ 2 * R r +
        ((m - 1) / (r : ℂ) - (k : ℂ) / (2 * m)) * deriv R r := by
  have h1 : HasDerivAt (fun x ↦ -deriv R x) (-deriv (deriv R) r) r :=
    (differentiableAt_deriv_of_contDiffAt_two hR).hasDerivAt.neg
  have hcoef : HasDerivAt (fun x : ℝ ↦ (m - 1) / (x : ℂ) - (k : ℂ) / (2 * m))
      (-(m - 1) / (r : ℂ) ^ 2) r := by
    simpa using (hasDerivAt_const_div_ofReal (m - 1) hr).sub_const ((k : ℂ) / (2 * m))
  have h : HasDerivAt (kcShiftPlusOp k m R)
      (-deriv (deriv R) r + (-(m - 1) / (r : ℂ) ^ 2 * R r +
        ((m - 1) / (r : ℂ) - (k : ℂ) / (2 * m)) * deriv R r)) r :=
    h1.add (hcoef.mul (differentiableAt_of_contDiffAt_two hR).hasDerivAt)
  rw [h.deriv]
  ring

private lemma deriv_kcShiftMinusOp (k : ℝ) (m : ℂ) {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    deriv (kcShiftMinusOp k m R) r =
      deriv (deriv R) r - (m + 1) / (r : ℂ) ^ 2 * R r +
        ((m + 1) / (r : ℂ) - (k : ℂ) / (2 * m)) * deriv R r := by
  have h1 : HasDerivAt (deriv R) (deriv (deriv R) r) r :=
    (differentiableAt_deriv_of_contDiffAt_two hR).hasDerivAt
  have hcoef : HasDerivAt (fun x : ℝ ↦ (m + 1) / (x : ℂ) - (k : ℂ) / (2 * m))
      (-(m + 1) / (r : ℂ) ^ 2) r := by
    simpa using (hasDerivAt_const_div_ofReal (m + 1) hr).sub_const ((k : ℂ) / (2 * m))
  have h : HasDerivAt (kcShiftMinusOp k m R)
      (deriv (deriv R) r + (-(m + 1) / (r : ℂ) ^ 2 * R r +
        ((m + 1) / (r : ℂ) - (k : ℂ) / (2 * m)) * deriv R r)) r :=
    h1.add (hcoef.mul (differentiableAt_of_contDiffAt_two hR).hasDerivAt)
  rw [h.deriv]
  ring

private lemma contDiffAt_two_kcShiftPlusOp (k : ℝ) (m : ℂ) {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 3 R r) :
    ContDiffAt ℝ 2 (kcShiftPlusOp k m R) r := by
  rw [kcShiftPlusOp_def]
  have hd : ContDiffAt ℝ 2 (deriv R) r := hR.derivWithin (m := 2) (by decide)
  have hc : ContDiffAt ℝ 2 (fun x : ℝ ↦ (m - 1) / (x : ℂ) - (k : ℂ) / (2 * m)) r :=
    (contDiffAt_const_div_ofReal (m - 1) hr).sub contDiffAt_const
  exact hd.neg.add (hc.mul (hR.of_le (by decide)))

private lemma contDiffAt_two_kcShiftMinusOp (k : ℝ) (m : ℂ) {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 3 R r) :
    ContDiffAt ℝ 2 (kcShiftMinusOp k m R) r := by
  rw [kcShiftMinusOp_def]
  have hd : ContDiffAt ℝ 2 (deriv R) r := hR.derivWithin (m := 2) (by decide)
  have hc : ContDiffAt ℝ 2 (fun x : ℝ ↦ (m + 1) / (x : ℂ) - (k : ℂ) / (2 * m)) r :=
    (contDiffAt_const_div_ofReal (m + 1) hr).sub contDiffAt_const
  exact hd.add (hc.mul (hR.of_le (by decide)))

private lemma kcShiftPlusOp_congr_nhds (k : ℝ) (m : ℂ) {f g : ℝ → ℂ} {r : ℝ}
    (h : f =ᶠ[𝓝 r] g) : kcShiftPlusOp k m f r = kcShiftPlusOp k m g r := by
  simp only [kcShiftPlusOp_apply, h.deriv_eq, h.eq_of_nhds]

private lemma kcShiftMinusOp_congr_nhds (k : ℝ) (m : ℂ) {f g : ℝ → ℂ} {r : ℝ}
    (h : f =ᶠ[𝓝 r] g) : kcShiftMinusOp k m f r = kcShiftMinusOp k m g r := by
  simp only [kcShiftMinusOp_apply, h.deriv_eq, h.eq_of_nhds]

private lemma kcShiftPlusOp_sub_const_mul (k : ℝ) (m c : ℂ) {f g : ℝ → ℂ} {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    kcShiftPlusOp k m (fun x ↦ f x - c * g x) r =
      kcShiftPlusOp k m f r - c * kcShiftPlusOp k m g r := by
  have hd : deriv (fun x ↦ f x - c * g x) r = deriv f r - c * deriv g r :=
    (hf.hasDerivAt.sub (hg.hasDerivAt.const_mul c)).deriv
  rw [kcShiftPlusOp_apply, kcShiftPlusOp_apply, kcShiftPlusOp_apply, hd]
  ring

private lemma kcShiftMinusOp_sub_const_mul (k : ℝ) (m c : ℂ) {f g : ℝ → ℂ} {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    kcShiftMinusOp k m (fun x ↦ f x - c * g x) r =
      kcShiftMinusOp k m f r - c * kcShiftMinusOp k m g r := by
  have hd : deriv (fun x ↦ f x - c * g x) r = deriv f r - c * deriv g r :=
    (hf.hasDerivAt.sub (hg.hasDerivAt.const_mul c)).deriv
  rw [kcShiftMinusOp_apply, kcShiftMinusOp_apply, kcShiftMinusOp_apply, hd]
  ring

/-- Downward-after-upward Darboux factorization of the radial Kepler–Coulomb Hamiltonian:
$\hat{\Sigma}^-_{r,\ell+1}\hat{\Sigma}^+_{r,\ell+1} - \frac{k^2}{4(\ell+1)^2} = \hat{H}_\ell$
for $r \neq 0$, $\ell + 1 \neq 0$, and $C^2$ radial functions at $r$. -/
theorem kcShiftMinusOp_comp_kcShiftPlusOp (k : ℝ) {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hl : l + 1 ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    kcShiftMinusOp k (l + 1) (kcShiftPlusOp k (l + 1) R) r -
        (k : ℂ) ^ 2 / (4 * (l + 1) ^ 2) * R r =
      kcRadialOp k l R r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [kcShiftMinusOp_apply, deriv_kcShiftPlusOp k (l + 1) hr hR, kcShiftPlusOp_apply,
    kcRadialOp_apply]
  field_simp [hrC, hl]
  ring

/-- Upward-after-downward Darboux factorization of the radial Kepler–Coulomb Hamiltonian:
$\hat{\Sigma}^+_{r,\ell}\hat{\Sigma}^-_{r,\ell} - \frac{k^2}{4\ell^2} = \hat{H}_\ell$
for $r \neq 0$, $\ell \neq 0$, and $C^2$ radial functions at $r$. -/
theorem kcShiftPlusOp_comp_kcShiftMinusOp (k : ℝ) {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hl : l ≠ 0) (hR : ContDiffAt ℝ 2 R r) :
    kcShiftPlusOp k l (kcShiftMinusOp k l R) r - (k : ℂ) ^ 2 / (4 * l ^ 2) * R r =
      kcRadialOp k l R r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [kcShiftPlusOp_apply, deriv_kcShiftMinusOp k l hr hR, kcShiftMinusOp_apply, kcRadialOp_apply]
  field_simp [hrC, hl]
  ring

/-- Upward shift intertwining relation
$\hat{\Sigma}^+_{r,\ell+1}\hat{H}_\ell = \hat{H}_{\ell+1}\hat{\Sigma}^+_{r,\ell+1}$ for $r \neq 0$,
$\ell + 1 \neq 0$, and $C^3$ radial functions at $r$. -/
theorem intertwine_kcShiftPlusOp_kcRadialOp (k : ℝ) {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hl : l + 1 ≠ 0) (hR : ContDiffAt ℝ 3 R r) :
    kcShiftPlusOp k (l + 1) (kcRadialOp k l R) r =
      kcRadialOp k (l + 1) (kcShiftPlusOp k (l + 1) R) r := by
  have hev : kcRadialOp k l R =ᶠ[𝓝 r] fun x ↦
      kcShiftMinusOp k (l + 1) (kcShiftPlusOp k (l + 1) R) x -
        (k : ℂ) ^ 2 / (4 * (l + 1) ^ 2) * R x := by
    filter_upwards [eventually_ne_nhds hr, hR.eventually (by simp)] with x hx hRx
    exact (kcShiftMinusOp_comp_kcShiftPlusOp k hx hl (hRx.of_le (by decide))).symm
  have hS : ContDiffAt ℝ 2 (kcShiftPlusOp k (l + 1) R) r :=
    contDiffAt_two_kcShiftPlusOp k (l + 1) hr hR
  have hdf : DifferentiableAt ℝ (kcShiftMinusOp k (l + 1) (kcShiftPlusOp k (l + 1) R)) r := by
    have hS1 : ContDiffAt ℝ 1 (kcShiftMinusOp k (l + 1) (kcShiftPlusOp k (l + 1) R)) r := by
      rw [kcShiftMinusOp_def]
      exact (hS.derivWithin (m := 1) (by decide)).add
        (((contDiffAt_const_div_ofReal (l + 1 + 1) hr).sub contDiffAt_const).mul
          (hS.of_le (by decide)))
    exact hS1.differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ R r := hR.differentiableAt (by simp)
  rw [kcShiftPlusOp_congr_nhds k (l + 1) hev, kcShiftPlusOp_sub_const_mul k (l + 1) _ hdf hdg]
  exact kcShiftPlusOp_comp_kcShiftMinusOp k hr hl hS

/-- Downward shift intertwining relation
$\hat{\Sigma}^-_{r,\ell}\hat{H}_\ell = \hat{H}_{\ell-1}\hat{\Sigma}^-_{r,\ell}$ for $r \neq 0$,
$\ell \neq 0$, and $C^3$ radial functions at $r$. -/
theorem intertwine_kcShiftMinusOp_kcRadialOp (k : ℝ) {l : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hl : l ≠ 0) (hR : ContDiffAt ℝ 3 R r) :
    kcShiftMinusOp k l (kcRadialOp k l R) r =
      kcRadialOp k (l - 1) (kcShiftMinusOp k l R) r := by
  have hev : kcRadialOp k l R =ᶠ[𝓝 r] fun x ↦
      kcShiftPlusOp k l (kcShiftMinusOp k l R) x - (k : ℂ) ^ 2 / (4 * l ^ 2) * R x := by
    filter_upwards [eventually_ne_nhds hr, hR.eventually (by simp)] with x hx hRx
    exact (kcShiftPlusOp_comp_kcShiftMinusOp k hx hl (hRx.of_le (by decide))).symm
  have hS : ContDiffAt ℝ 2 (kcShiftMinusOp k l R) r :=
    contDiffAt_two_kcShiftMinusOp k l hr hR
  have hdf : DifferentiableAt ℝ (kcShiftPlusOp k l (kcShiftMinusOp k l R)) r := by
    have h1 : ContDiffAt ℝ 1 (kcShiftPlusOp k l (kcShiftMinusOp k l R)) r := by
      rw [kcShiftPlusOp_def]
      exact (hS.derivWithin (m := 1) (by decide)).neg.add
        (((contDiffAt_const_div_ofReal (l - 1) hr).sub contDiffAt_const).mul
          (hS.of_le (by decide)))
    exact h1.differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ R r := hR.differentiableAt (by simp)
  rw [kcShiftMinusOp_congr_nhds k l hev, kcShiftMinusOp_sub_const_mul k l _ hdf hdg]
  have hl' : (l - 1) + 1 ≠ 0 := by simpa using hl
  simpa [sub_add_cancel] using kcShiftMinusOp_comp_kcShiftPlusOp k hr hl' hS

/-! ### 3. Auxiliary rescaled operator, dilation operator, and energy ladder operators -/

/-- The rescaled auxiliary radial differential operator
$\hat{h}_n = -r^2\partial_{rr} - 2r\partial_r + \left(\frac{k^2}{4(n+1)^2}r^2 - kr\right)$
obtained by multiplying $\hat{H}_\ell - E_n$ by $r^2$ and moving the angular term. -/
noncomputable def kcAuxOp (k : ℝ) (n : ℕ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  -((r : ℂ) ^ 2) * deriv (deriv R) r - 2 * (r : ℂ) * deriv R r +
    ((k : ℂ) ^ 2 / (4 * ((n : ℂ) + 1) ^ 2) * (r : ℂ) ^ 2 - (k : ℂ) * (r : ℂ)) * R r

/-- Definitional unfolding of `kcAuxOp`. -/
theorem kcAuxOp_def (k : ℝ) (n : ℕ) (R : ℝ → ℂ) :
    kcAuxOp k n R = fun (r : ℝ) ↦
      -((r : ℂ) ^ 2) * deriv (deriv R) r - 2 * (r : ℂ) * deriv R r +
        ((k : ℂ) ^ 2 / (4 * ((n : ℂ) + 1) ^ 2) * (r : ℂ) ^ 2 - (k : ℂ) * (r : ℂ)) * R r := rfl

/-- Pointwise evaluation of `kcAuxOp`. -/
theorem kcAuxOp_apply (k : ℝ) (n : ℕ) (R : ℝ → ℂ) (r : ℝ) :
    kcAuxOp k n R r =
      -((r : ℂ) ^ 2) * deriv (deriv R) r - 2 * (r : ℂ) * deriv R r +
        ((k : ℂ) ^ 2 / (4 * ((n : ℂ) + 1) ^ 2) * (r : ℂ) ^ 2 - (k : ℂ) * (r : ℂ)) * R r := rfl

/-- The rescaled auxiliary operator `kcAuxOp` maps the zero function to zero. -/
@[simp]
theorem kcAuxOp_zero (k : ℝ) (n : ℕ) (r : ℝ) :
    kcAuxOp k n (fun _ ↦ 0) r = 0 := by
  simp [kcAuxOp_apply]

/-- At the origin `r = 0`, `kcAuxOp k n R 0` vanishes for every radial function `R`. -/
@[simp]
theorem kcAuxOp_eval_zero (k : ℝ) (n : ℕ) (R : ℝ → ℂ) :
    kcAuxOp k n R 0 = 0 := by
  simp [kcAuxOp_apply]

/-- Factorization constant $\omega_n = -n(n+1)$ for the rescaled auxiliary operator $\hat{h}_n$. -/
def kcAuxConst (n : ℕ) : ℂ :=
  -((n : ℂ) * ((n : ℂ) + 1))

/-- Definitional unfolding of `kcAuxConst`. -/
theorem kcAuxConst_def (n : ℕ) :
    kcAuxConst n = -((n : ℂ) * ((n : ℂ) + 1)) := rfl

/-- At `n = 0`, the auxiliary factorization constant `kcAuxConst 0` vanishes. -/
@[simp]
theorem kcAuxConst_zero : kcAuxConst 0 = 0 := by
  simp [kcAuxConst_def]

/-- Radial dilation operator $(\hat{D}_a R)(r) = R(a r)$ scaling the radial coordinate `r`
by `a : ℝ`. -/
def dilationOp (a : ℝ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  R (a * r)

/-- Definitional unfolding of `dilationOp`. -/
theorem dilationOp_def (a : ℝ) (R : ℝ → ℂ) :
    dilationOp a R = fun r ↦ R (a * r) := rfl

/-- Pointwise evaluation of `dilationOp`. -/
@[simp]
theorem dilationOp_apply (a : ℝ) (R : ℝ → ℂ) (r : ℝ) :
    dilationOp a R r = R (a * r) := rfl

/-- Unit radial dilation `dilationOp 1` is the identity operator on `ℝ → ℂ`. -/
@[simp]
theorem dilationOp_one (R : ℝ → ℂ) : dilationOp 1 R = R := by
  ext r
  simp

/-- Composition law for radial dilations: scaling by `b` followed by `a` scales by `a * b`. -/
theorem dilationOp_comp (a b : ℝ) (R : ℝ → ℂ) (r : ℝ) :
    dilationOp a (dilationOp b R) r = dilationOp (a * b) R r := by
  simp [mul_assoc, mul_left_comm]

/-- Left inverse law for nonzero radial dilations: `dilationOp a⁻¹ (dilationOp a R) r = R r`. -/
theorem dilationOp_inv_comp {a : ℝ} (ha : a ≠ 0) (R : ℝ → ℂ) (r : ℝ) :
    dilationOp a⁻¹ (dilationOp a R) r = R r := by
  rw [dilationOp_comp, inv_mul_cancel₀ ha, dilationOp_apply, one_mul]

/-- Right inverse law for nonzero radial dilations: `dilationOp a (dilationOp a⁻¹ R) r = R r`. -/
theorem dilationOp_comp_inv {a : ℝ} (ha : a ≠ 0) (R : ℝ → ℂ) (r : ℝ) :
    dilationOp a (dilationOp a⁻¹ R) r = R r := by
  rw [dilationOp_comp, mul_inv_cancel₀ ha, dilationOp_apply, one_mul]

/-- Intertwining of radial coordinate multiplication with `dilationOp`:
$\hat{D}_a(r R) = a r \hat{D}_a R$. -/
theorem dilationOp_mul_r (a : ℝ) (R : ℝ → ℂ) (r : ℝ) :
    dilationOp a (fun (x : ℝ) ↦ (x : ℂ) * R x) r = (a : ℂ) * (r : ℂ) * dilationOp a R r := by
  simp [mul_assoc]

/-- Chain rule for `dilationOp`: if `R` is differentiable at `a * r`, then
`deriv (dilationOp a R) r = a * deriv R (a * r)`. -/
theorem deriv_dilationOp (a : ℝ) {R : ℝ → ℂ} {r : ℝ}
    (hR : DifferentiableAt ℝ R (a * r)) :
    deriv (dilationOp a R) r = (a : ℂ) * deriv R (a * r) := by
  have hinner : HasDerivAt (fun x : ℝ ↦ a * x) a r := by
    simpa using (hasDerivAt_id r).const_mul a
  have hcomp : HasDerivAt (dilationOp a R) (a • deriv R (a * r)) r :=
    hR.hasDerivAt.scomp r hinner
  rw [hcomp.deriv, Complex.real_smul]

/-- Scale-invariance of the Euler operator $r \partial_r$ under `dilationOp` for `R` differentiable
at `a * r`: $r \partial_r(\hat{D}_a R)(r) = \hat{D}_a(x \mapsto x R'(x))(r)$. -/
theorem r_mul_deriv_dilationOp (a : ℝ) {R : ℝ → ℂ} {r : ℝ}
    (hR : DifferentiableAt ℝ R (a * r)) :
    (r : ℂ) * deriv (dilationOp a R) r =
      dilationOp a (fun (x : ℝ) ↦ (x : ℂ) * deriv R x) r := by
  rw [deriv_dilationOp a hR, dilationOp_apply]
  push_cast
  ring

private lemma contDiffAt_dilationOp (a : ℝ) {m : WithTop ℕ∞} {R : ℝ → ℂ} {r : ℝ}
    (hR : ContDiffAt ℝ m R (a * r)) : ContDiffAt ℝ m (dilationOp a R) r :=
  hR.comp r (contDiff_const.mul contDiff_id).contDiffAt

private lemma second_deriv_dilationOp (a : ℝ) {R : ℝ → ℂ} {r : ℝ}
    (hR : ContDiffAt ℝ 2 R (a * r)) :
    deriv (deriv (dilationOp a R)) r = (a : ℂ) ^ 2 * deriv (deriv R) (a * r) := by
  have hev : deriv (dilationOp a R) =ᶠ[𝓝 r] fun y ↦ (a : ℂ) * dilationOp a (deriv R) y := by
    have hnhds : ∀ᶠ y in 𝓝 r, ContDiffAt ℝ 2 R (a * y) :=
      ((continuous_const.mul continuous_id).tendsto r).eventually (hR.eventually (by simp))
    filter_upwards [hnhds] with y hy
    rw [deriv_dilationOp a (differentiableAt_of_contDiffAt_two hy), dilationOp_apply]
  rw [hev.deriv_eq]
  have hd : DifferentiableAt ℝ (dilationOp a (deriv R)) r :=
    (contDiffAt_dilationOp a (hR.derivWithin (m := 1) (by decide))).differentiableAt (by simp)
  rw [(hd.hasDerivAt.const_mul (a : ℂ)).deriv,
    deriv_dilationOp a (differentiableAt_deriv_of_contDiffAt_two hR)]
  ring

/-- The upward radial Kepler–Coulomb ladder operator
$\hat{\Lambda}^+_{r,n} = \left(-r\partial_r + \frac{k}{2(n+1)}r - (n+1)\right)\hat{D}_n^{-1}$,
where $\hat{D}_n^{-1}$ dilates by $\frac{n}{n+1}$. -/
noncomputable def kcLadderPlusOp (k : ℝ) (n : ℕ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  let g := dilationOp ((n : ℝ) / ((n : ℝ) + 1)) R;
  -(r : ℂ) * deriv g r + ((k : ℂ) / (2 * ((n : ℂ) + 1)) * (r : ℂ) - ((n : ℂ) + 1)) * g r

/-- Definitional unfolding of `kcLadderPlusOp`. -/
theorem kcLadderPlusOp_def (k : ℝ) (n : ℕ) (R : ℝ → ℂ) :
    kcLadderPlusOp k n R = fun (r : ℝ) ↦
      let g := dilationOp ((n : ℝ) / ((n : ℝ) + 1)) R;
      -(r : ℂ) * deriv g r +
        ((k : ℂ) / (2 * ((n : ℂ) + 1)) * (r : ℂ) - ((n : ℂ) + 1)) * g r := rfl

/-- Pointwise evaluation of `kcLadderPlusOp`. -/
theorem kcLadderPlusOp_apply (k : ℝ) (n : ℕ) (R : ℝ → ℂ) (r : ℝ) :
    kcLadderPlusOp k n R r =
      -(r : ℂ) * deriv (dilationOp ((n : ℝ) / ((n : ℝ) + 1)) R) r +
        ((k : ℂ) / (2 * ((n : ℂ) + 1)) * (r : ℂ) - ((n : ℂ) + 1)) *
          dilationOp ((n : ℝ) / ((n : ℝ) + 1)) R r := rfl

/-- The upward ladder operator `kcLadderPlusOp` maps the zero function to zero. -/
@[simp]
theorem kcLadderPlusOp_zero (k : ℝ) (n : ℕ) (r : ℝ) :
    kcLadderPlusOp k n (fun _ ↦ 0) r = 0 := by
  have hz : dilationOp ((n : ℝ) / ((n : ℝ) + 1)) (fun _ ↦ (0 : ℂ)) = fun _ ↦ 0 := rfl
  simp [kcLadderPlusOp_apply, hz]

/-- The downward radial Kepler–Coulomb ladder operator
$\hat{\Lambda}^-_{r,n} = \hat{D}_n\left(r\partial_r + \frac{k}{2(n+1)}r - n\right)$,
where $\hat{D}_n$ dilates by $\frac{n+1}{n}$. -/
noncomputable def kcLadderMinusOp (k : ℝ) (n : ℕ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  dilationOp (((n : ℝ) + 1) / (n : ℝ))
    (fun (x : ℝ) ↦ (x : ℂ) * deriv R x +
      ((k : ℂ) / (2 * ((n : ℂ) + 1)) * (x : ℂ) - (n : ℂ)) * R x) r

/-- Definitional unfolding of `kcLadderMinusOp`. -/
theorem kcLadderMinusOp_def (k : ℝ) (n : ℕ) (R : ℝ → ℂ) :
    kcLadderMinusOp k n R = fun (r : ℝ) ↦
      dilationOp (((n : ℝ) + 1) / (n : ℝ))
        (fun (x : ℝ) ↦ (x : ℂ) * deriv R x +
          ((k : ℂ) / (2 * ((n : ℂ) + 1)) * (x : ℂ) - (n : ℂ)) * R x) r := rfl

/-- Pointwise evaluation of `kcLadderMinusOp`. -/
theorem kcLadderMinusOp_apply (k : ℝ) (n : ℕ) (R : ℝ → ℂ) (r : ℝ) :
    kcLadderMinusOp k n R r =
      dilationOp (((n : ℝ) + 1) / (n : ℝ))
        (fun (x : ℝ) ↦ (x : ℂ) * deriv R x +
          ((k : ℂ) / (2 * ((n : ℂ) + 1)) * (x : ℂ) - (n : ℂ)) * R x) r := rfl

/-- The downward ladder operator `kcLadderMinusOp` maps the zero function to zero. -/
@[simp]
theorem kcLadderMinusOp_zero (k : ℝ) (n : ℕ) (r : ℝ) :
    kcLadderMinusOp k n (fun _ ↦ 0) r = 0 := by
  simp [kcLadderMinusOp_apply]

/-- Equivalence between the auxiliary eigenvalue equation $\hat{h}_n R = -\ell(\ell+1) R$ and the
radial Kepler–Coulomb Schrödinger equation $\hat{H}_\ell R = E_n R$ at any nonzero radius
`r ≠ 0`. -/
theorem kcAuxOp_eq_iff_kcRadialOp (k : ℝ) (l : ℂ) (n : ℕ) (R : ℝ → ℂ) {r : ℝ} (hr : r ≠ 0) :
    kcAuxOp k n R r = -(l * (l + 1)) * R r ↔ kcRadialOp k l R r = kcEnergy k n * R r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hr2 : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hrC
  have hmul : kcAuxOp k n R r - -(l * (l + 1)) * R r =
      (r : ℂ) ^ 2 * (kcRadialOp k l R r - kcEnergy k n * R r) := by
    rw [kcAuxOp_apply, kcRadialOp_apply, kcEnergy_def]
    field_simp [hrC]
    ring
  rw [← sub_eq_zero, hmul, mul_eq_zero, or_iff_right hr2, sub_eq_zero]

private lemma deriv_r_linear_combo (a b : ℂ) {g : ℝ → ℂ} {x : ℝ} (hg : ContDiffAt ℝ 2 g x) :
    deriv (fun (y : ℝ) ↦ (y : ℂ) * deriv g y + (a * (y : ℂ) - b) * g y) x =
      deriv g x + (x : ℂ) * deriv (deriv g) x + a * g x + (a * (x : ℂ) - b) * deriv g x := by
  have h1 := (hasDerivAt_ofReal x).mul (differentiableAt_deriv_of_contDiffAt_two hg).hasDerivAt
  have hlin : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ) - b) a x := by
    simpa using ((hasDerivAt_ofReal x).const_mul a).sub_const b
  have h : HasDerivAt (fun (y : ℝ) ↦ (y : ℂ) * deriv g y + (a * (y : ℂ) - b) * g y)
      ((1 * deriv g x + (x : ℂ) * deriv (deriv g) x) +
        (a * g x + (a * (x : ℂ) - b) * deriv g x)) x :=
    h1.add (hlin.mul (differentiableAt_of_contDiffAt_two hg).hasDerivAt)
  rw [h.deriv]
  ring

private lemma deriv_neg_r_linear_combo (a b : ℂ) {g : ℝ → ℂ} {x : ℝ} (hg : ContDiffAt ℝ 2 g x) :
    deriv (fun (y : ℝ) ↦ -(y : ℂ) * deriv g y + (a * (y : ℂ) - b) * g y) x =
      -deriv g x - (x : ℂ) * deriv (deriv g) x + a * g x + (a * (x : ℂ) - b) * deriv g x := by
  have hneg : HasDerivAt (fun y : ℝ ↦ -(y : ℂ)) (-1) x := (hasDerivAt_ofReal x).neg
  have h1 := hneg.mul (differentiableAt_deriv_of_contDiffAt_two hg).hasDerivAt
  have hlin : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ) - b) a x := by
    simpa using ((hasDerivAt_ofReal x).const_mul a).sub_const b
  have h : HasDerivAt (fun (y : ℝ) ↦ -(y : ℂ) * deriv g y + (a * (y : ℂ) - b) * g y)
      ((-1 * deriv g x + -(x : ℂ) * deriv (deriv g) x) +
        (a * g x + (a * (x : ℂ) - b) * deriv g x)) x :=
    h1.add (hlin.mul (differentiableAt_of_contDiffAt_two hg).hasDerivAt)
  rw [h.deriv]
  ring

/-- Factorization $\hat{\Lambda}^+_{r,n}\hat{\Lambda}^-_{r,n} + \omega_n = \hat{h}_n$ of the
rescaled auxiliary operator for $n \ge 1$ and $C^2$ radial functions at $r$. -/
theorem kcLadderPlusOp_comp_kcLadderMinusOp (k : ℝ) {n : ℕ} {R : ℝ → ℂ} {r : ℝ}
    (hn : 1 ≤ n) (hR : ContDiffAt ℝ 2 R r) :
    kcLadderPlusOp k n (kcLadderMinusOp k n R) r + kcAuxConst n * R r =
      kcAuxOp k n R r := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1R : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn1C : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast hn1R
  have hg_eq : dilationOp ((n : ℝ) / ((n : ℝ) + 1)) (kcLadderMinusOp k n R) =
      fun (x : ℝ) ↦ (x : ℂ) * deriv R x +
        ((k : ℂ) / (2 * ((n : ℂ) + 1)) * (x : ℂ) - (n : ℂ)) * R x := by
    ext x
    rw [kcLadderMinusOp_def, dilationOp_comp]
    have hmul : (n : ℝ) / ((n : ℝ) + 1) * (((n : ℝ) + 1) / (n : ℝ)) = 1 := by
      field_simp [hnR, hn1R]
    rw [hmul, dilationOp_apply, one_mul]
  rw [kcLadderPlusOp_apply, hg_eq, deriv_r_linear_combo _ _ hR, kcAuxConst_def, kcAuxOp_apply]
  field_simp [hn1C]
  ring

/-- Partner factorization
$\hat{\Lambda}^-_{r,n+1}\hat{\Lambda}^+_{r,n+1} + \omega_{n+1} = \hat{h}_n$ of the rescaled
auxiliary operator for $C^2$ radial functions at $r$. -/
theorem kcLadderMinusOp_comp_kcLadderPlusOp (k : ℝ) (n : ℕ) {R : ℝ → ℂ} {r : ℝ}
    (hR : ContDiffAt ℝ 2 R r) :
    kcLadderMinusOp k (n + 1) (kcLadderPlusOp k (n + 1) R) r + kcAuxConst (n + 1) * R r =
      kcAuxOp k n R r := by
  set b : ℝ := ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)
  set a : ℝ := (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)
  have hn1R : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2R : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hn1C : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast hn1R
  have hn2C : (n : ℂ) + 2 ≠ 0 := by
    have : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    exact_mod_cast this ▸ hn2R
  have hba : b * (a * r) = r := by
    dsimp [a, b]
    field_simp [hn1R, hn2R]
  have hRba : ContDiffAt ℝ 2 R (b * (a * r)) := by rwa [hba]
  have hg2 : ContDiffAt ℝ 2 (dilationOp b R) (a * r) := contDiffAt_dilationOp b hRba
  rw [kcLadderMinusOp_apply,
    show (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) = a from rfl, dilationOp_apply]
  have hLP_fn : kcLadderPlusOp k (n + 1) R = fun (y : ℝ) ↦
      -(y : ℂ) * deriv (dilationOp b R) y +
        ((k : ℂ) / (2 * (((n + 1 : ℕ) : ℂ) + 1)) * (y : ℂ) - (((n + 1 : ℕ) : ℂ) + 1)) *
          dilationOp b R y := rfl
  rw [hLP_fn]
  dsimp only
  rw [deriv_neg_r_linear_combo _ _ hg2, second_deriv_dilationOp b hRba,
    deriv_dilationOp b (differentiableAt_of_contDiffAt_two hRba),
    dilationOp_apply, hba, kcAuxConst_def, kcAuxOp_apply]
  have haC : (a : ℂ) = ((n : ℂ) + 2) / ((n : ℂ) + 1) := by
    dsimp [a]
    push_cast
    ring
  have hbC : (b : ℂ) = ((n : ℂ) + 1) / ((n : ℂ) + 2) := by
    dsimp [b]
    push_cast
    ring
  have hn2C' : (n : ℂ) + 1 + 1 ≠ 0 := fun h ↦ hn2C (by linear_combination h)
  push_cast
  rw [haC, hbC]
  field_simp [hn1C, hn2C, hn2C']
  ring

/-- Shifted commutation-type identity
$\hat{\Lambda}^-_{r,n+1}\hat{\Lambda}^+_{r,n+1} - \hat{\Lambda}^+_{r,n}\hat{\Lambda}^-_{r,n}
= 2(n+1)$ for $n \ge 1$ and $C^2$ radial functions at $r$. -/
theorem kcLadder_comm (k : ℝ) {n : ℕ} {R : ℝ → ℂ} {r : ℝ}
    (hn : 1 ≤ n) (hR : ContDiffAt ℝ 2 R r) :
    kcLadderMinusOp k (n + 1) (kcLadderPlusOp k (n + 1) R) r -
        kcLadderPlusOp k n (kcLadderMinusOp k n R) r =
      2 * ((n : ℂ) + 1) * R r := by
  have h1 := kcLadderMinusOp_comp_kcLadderPlusOp k n hR
  have h2 := kcLadderPlusOp_comp_kcLadderMinusOp k hn hR
  have hsub :
      (kcLadderMinusOp k (n + 1) (kcLadderPlusOp k (n + 1) R) r + kcAuxConst (n + 1) * R r) -
        (kcLadderPlusOp k n (kcLadderMinusOp k n R) r + kcAuxConst n * R r) = 0 := by
    rw [h1, h2, sub_self]
  rw [kcAuxConst_def, kcAuxConst_def] at hsub
  push_cast at hsub
  linear_combination hsub

private lemma kcLadderMinusOp_congr_nhds (k : ℝ) (n : ℕ) {f g : ℝ → ℂ} {r : ℝ}
    (h : f =ᶠ[𝓝 (((n : ℝ) + 1) / (n : ℝ) * r)] g) :
    kcLadderMinusOp k n f r = kcLadderMinusOp k n g r := by
  simp only [kcLadderMinusOp_apply, dilationOp_apply, h.deriv_eq, h.eq_of_nhds]

private lemma kcLadderPlusOp_congr_nhds (k : ℝ) (n : ℕ) {f g : ℝ → ℂ} {r : ℝ}
    (h : f =ᶠ[𝓝 ((n : ℝ) / ((n : ℝ) + 1) * r)] g) :
    kcLadderPlusOp k n f r = kcLadderPlusOp k n g r := by
  have h' : dilationOp ((n : ℝ) / ((n : ℝ) + 1)) f =ᶠ[𝓝 r]
      dilationOp ((n : ℝ) / ((n : ℝ) + 1)) g :=
    ((continuous_const.mul continuous_id).tendsto r).eventually h
  simp only [kcLadderPlusOp_apply, h'.deriv_eq, h'.eq_of_nhds]

private lemma kcLadderMinusOp_add_const_mul (k : ℝ) (n : ℕ) (c : ℂ) {f g : ℝ → ℂ} {r : ℝ}
    (hf : DifferentiableAt ℝ f (((n : ℝ) + 1) / (n : ℝ) * r))
    (hg : DifferentiableAt ℝ g (((n : ℝ) + 1) / (n : ℝ) * r)) :
    kcLadderMinusOp k n (fun x ↦ f x + c * g x) r =
      kcLadderMinusOp k n f r + c * kcLadderMinusOp k n g r := by
  set x₀ : ℝ := ((n : ℝ) + 1) / (n : ℝ) * r
  have hd : deriv (fun x ↦ f x + c * g x) x₀ = deriv f x₀ + c * deriv g x₀ :=
    (hf.hasDerivAt.add (hg.hasDerivAt.const_mul c)).deriv
  simp only [kcLadderMinusOp_apply, dilationOp_apply]
  change (x₀ : ℂ) * deriv (fun x ↦ f x + c * g x) x₀ + _ = _
  rw [hd]
  ring

private lemma kcLadderPlusOp_add_const_mul (k : ℝ) (n : ℕ) (c : ℂ) {f g : ℝ → ℂ} {r : ℝ}
    (hf : DifferentiableAt ℝ f ((n : ℝ) / ((n : ℝ) + 1) * r))
    (hg : DifferentiableAt ℝ g ((n : ℝ) / ((n : ℝ) + 1) * r)) :
    kcLadderPlusOp k n (fun x ↦ f x + c * g x) r =
      kcLadderPlusOp k n f r + c * kcLadderPlusOp k n g r := by
  set b : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hinner : HasDerivAt (fun y : ℝ ↦ b * y) b r := by
    simpa using (hasDerivAt_id r).const_mul b
  have hdf : HasDerivAt (dilationOp b f) (b • deriv f (b * r)) r :=
    hf.hasDerivAt.scomp r hinner
  have hdg : HasDerivAt (dilationOp b g) (b • deriv g (b * r)) r :=
    hg.hasDerivAt.scomp r hinner
  have hd : deriv (dilationOp b (fun x ↦ f x + c * g x)) r =
      deriv (dilationOp b f) r + c * deriv (dilationOp b g) r := by
    have hsum : HasDerivAt (dilationOp b (fun x ↦ f x + c * g x))
        (b • deriv f (b * r) + c * (b • deriv g (b * r))) r :=
      hdf.add (hdg.const_mul c)
    rw [hsum.deriv, hdf.deriv, hdg.deriv]
  simp only [kcLadderPlusOp_apply]
  rw [hd]
  simp only [dilationOp_apply]
  ring

private lemma kcLadderPlusOp_const_mul (k : ℝ) (n : ℕ) (c : ℂ) {g : ℝ → ℂ} {r : ℝ}
    (hg : DifferentiableAt ℝ g ((n : ℝ) / ((n : ℝ) + 1) * r)) :
    kcLadderPlusOp k n (fun x ↦ c * g x) r = c * kcLadderPlusOp k n g r := by
  simpa using kcLadderPlusOp_add_const_mul k n c (f := fun _ ↦ 0) (differentiableAt_const 0) hg

private lemma contDiffAt_kcLadderMinusOp (k : ℝ) (n : ℕ) {m : ℕ} {R : ℝ → ℂ} {r : ℝ}
    (hR : ContDiffAt ℝ (m + 1 : ℕ) R (((n : ℝ) + 1) / (n : ℝ) * r)) :
    ContDiffAt ℝ m (kcLadderMinusOp k n R) r := by
  have hinter : ContDiffAt ℝ m
      (fun (x : ℝ) ↦ (x : ℂ) * deriv R x +
        ((k : ℂ) / (2 * ((n : ℂ) + 1)) * (x : ℂ) - (n : ℂ)) * R x)
      (((n : ℝ) + 1) / (n : ℝ) * r) := by
    have hd : ContDiffAt ℝ m (deriv R) (((n : ℝ) + 1) / (n : ℝ) * r) :=
      hR.derivWithin (m := m) (by exact_mod_cast le_rfl)
    have hR' : ContDiffAt ℝ m R (((n : ℝ) + 1) / (n : ℝ) * r) :=
      hR.of_le (by exact_mod_cast Nat.le_succ m)
    have hx : ContDiffAt ℝ m (fun x : ℝ ↦ (x : ℂ)) (((n : ℝ) + 1) / (n : ℝ) * r) :=
      Complex.ofRealCLM.contDiff.contDiffAt
    exact (hx.mul hd).add (((contDiffAt_const.mul hx).sub contDiffAt_const).mul hR')
  exact contDiffAt_dilationOp _ hinter

private lemma contDiffAt_kcLadderPlusOp (k : ℝ) (n : ℕ) {m : ℕ} {R : ℝ → ℂ} {r : ℝ}
    (hR : ContDiffAt ℝ (m + 1 : ℕ) R ((n : ℝ) / ((n : ℝ) + 1) * r)) :
    ContDiffAt ℝ m (kcLadderPlusOp k n R) r := by
  set b : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hg : ContDiffAt ℝ (m + 1 : ℕ) (dilationOp b R) r := contDiffAt_dilationOp b hR
  have hgd : ContDiffAt ℝ m (deriv (dilationOp b R)) r :=
    hg.derivWithin (m := m) (by exact_mod_cast le_rfl)
  have hg' : ContDiffAt ℝ m (dilationOp b R) r :=
    hg.of_le (by exact_mod_cast Nat.le_succ m)
  have hx : ContDiffAt ℝ m (fun x : ℝ ↦ (x : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt
  have hfn : kcLadderPlusOp k n R = fun (x : ℝ) ↦
      -(x : ℂ) * deriv (dilationOp b R) x +
        ((k : ℂ) / (2 * ((n : ℂ) + 1)) * (x : ℂ) - ((n : ℂ) + 1)) * dilationOp b R x := rfl
  rw [hfn]
  exact (hx.neg.mul hgd).add (((contDiffAt_const.mul hx).sub contDiffAt_const).mul hg')

/-- Downward ladder intertwining relation
$\hat{\Lambda}^-_{r,n}\hat{h}_n = \hat{h}_{n-1}\hat{\Lambda}^-_{r,n}$ for $n \ge 1$ and $R$ of
class $C^3$ at $\frac{n+1}{n}r$. -/
theorem intertwine_kcLadderMinusOp_kcAuxOp (k : ℝ) {n : ℕ} {R : ℝ → ℂ} {r : ℝ}
    (hn : 1 ≤ n) (hR : ContDiffAt ℝ 3 R (((n : ℝ) + 1) / (n : ℝ) * r)) :
    kcLadderMinusOp k n (kcAuxOp k n R) r =
      kcAuxOp k (n - 1) (kcLadderMinusOp k n R) r := by
  set r₁ : ℝ := ((n : ℝ) + 1) / (n : ℝ) * r
  have hev : kcAuxOp k n R =ᶠ[𝓝 r₁] fun x ↦
      kcLadderPlusOp k n (kcLadderMinusOp k n R) x + kcAuxConst n * R x := by
    filter_upwards [hR.eventually (by simp)] with x hx
    exact (kcLadderPlusOp_comp_kcLadderMinusOp k hn (hx.of_le (by decide))).symm
  have hLM2 : ContDiffAt ℝ 2 (kcLadderMinusOp k n R) r :=
    contDiffAt_kcLadderMinusOp k n (m := 2) hR
  have hLP1 : DifferentiableAt ℝ (kcLadderPlusOp k n (kcLadderMinusOp k n R)) r₁ := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1R : (n : ℝ) + 1 ≠ 0 := by positivity
    have hmul : (n : ℝ) / ((n : ℝ) + 1) * r₁ = r := by
      dsimp [r₁]
      field_simp [hnR, hn1R]
    have hLM2' : ContDiffAt ℝ 2 (kcLadderMinusOp k n R) ((n : ℝ) / ((n : ℝ) + 1) * r₁) := by
      rwa [hmul]
    exact (contDiffAt_kcLadderPlusOp k n (m := 1) hLM2').differentiableAt one_ne_zero
  rw [kcLadderMinusOp_congr_nhds k n hev,
    kcLadderMinusOp_add_const_mul k n _ hLP1 (hR.differentiableAt (by simp))]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  simpa using kcLadderMinusOp_comp_kcLadderPlusOp k m hLM2

/-- Upward ladder intertwining relation
$\hat{\Lambda}^+_{r,n}\hat{h}_{n-1} = \hat{h}_n\hat{\Lambda}^+_{r,n}$ for $n \ge 1$ and $R$ of
class $C^3$ at $\frac{n}{n+1}r$. -/
theorem intertwine_kcLadderPlusOp_kcAuxOp (k : ℝ) {n : ℕ} {R : ℝ → ℂ} {r : ℝ}
    (hn : 1 ≤ n) (hR : ContDiffAt ℝ 3 R ((n : ℝ) / ((n : ℝ) + 1) * r)) :
    kcLadderPlusOp k n (kcAuxOp k (n - 1) R) r =
      kcAuxOp k n (kcLadderPlusOp k n R) r := by
  set r₀ : ℝ := (n : ℝ) / ((n : ℝ) + 1) * r
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hev : kcAuxOp k m R =ᶠ[𝓝 r₀] fun x ↦
      kcLadderMinusOp k (m + 1) (kcLadderPlusOp k (m + 1) R) x + kcAuxConst (m + 1) * R x := by
    filter_upwards [hR.eventually (by simp)] with x hx
    exact (kcLadderMinusOp_comp_kcLadderPlusOp k m (hx.of_le (by decide))).symm
  have hLP2 : ContDiffAt ℝ 2 (kcLadderPlusOp k (m + 1) R) r :=
    contDiffAt_kcLadderPlusOp k (m + 1) (m := 2) hR
  have hLM1 : DifferentiableAt ℝ
      (kcLadderMinusOp k (m + 1) (kcLadderPlusOp k (m + 1) R)) r₀ := by
    have hm1R : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm2R : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hmul : (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) * r₀ = r := by
      dsimp [r₀]
      field_simp [hm1R, hm2R]
    have hLP2' : ContDiffAt ℝ 2 (kcLadderPlusOp k (m + 1) R)
        ((((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) * r₀) := by
      rwa [hmul]
    exact (contDiffAt_kcLadderMinusOp k (m + 1) (m := 1) hLP2').differentiableAt one_ne_zero
  simpa using (kcLadderPlusOp_congr_nhds k (m + 1) hev).trans
    ((kcLadderPlusOp_add_const_mul k (m + 1) _ hLM1 (hR.differentiableAt (by simp))).trans
      (kcLadderPlusOp_comp_kcLadderMinusOp k (Nat.le_add_left 1 m) hLP2))

/-- Energy-raising action and eigenspace commutator of $\hat{\Lambda}^+_{r,n}$: if $n \ge 1$,
$r \neq 0$, $R$ is globally $C^3$, and $\hat{H}_\ell R(x) = E_{n-1} R(x)$ for all $x \neq 0$,
then $\hat{H}_\ell(\hat{\Lambda}^+_{r,n} R)(r) = E_n (\hat{\Lambda}^+_{r,n} R)(r)$ and
$[\hat{H}_\ell, \hat{\Lambda}^+_{r,n}] R(r) = (E_n - E_{n-1}) \hat{\Lambda}^+_{r,n} R(r)$. -/
theorem comm_kcRadialOp_kcLadderPlusOp_on_eigen (k : ℝ) (l : ℂ) {n : ℕ} {R : ℝ → ℂ} {r : ℝ}
    (hn : 1 ≤ n) (hr : r ≠ 0) (hR : ContDiff ℝ 3 R)
    (heig : ∀ x ≠ 0, kcRadialOp k l R x = kcEnergy k (n - 1) * R x) :
    kcRadialOp k l (kcLadderPlusOp k n R) r = kcEnergy k n * kcLadderPlusOp k n R r ∧
      kcRadialOp k l (kcLadderPlusOp k n R) r - kcLadderPlusOp k n (kcRadialOp k l R) r =
        (kcEnergy k n - kcEnergy k (n - 1)) * kcLadderPlusOp k n R r := by
  set r₀ : ℝ := (n : ℝ) / ((n : ℝ) + 1) * r
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1R : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr₀ : r₀ ≠ 0 := mul_ne_zero (div_ne_zero hnR hn1R) hr
  have hdR₀ : DifferentiableAt ℝ R r₀ := hR.contDiffAt.differentiableAt (by simp)
  have h1 : kcRadialOp k l (kcLadderPlusOp k n R) r = kcEnergy k n * kcLadderPlusOp k n R r := by
    rw [← kcAuxOp_eq_iff_kcRadialOp k l n _ hr,
      ← intertwine_kcLadderPlusOp_kcAuxOp k hn hR.contDiffAt]
    have hev_aux : kcAuxOp k (n - 1) R =ᶠ[𝓝 r₀] fun x ↦ -(l * (l + 1)) * R x := by
      filter_upwards [eventually_ne_nhds hr₀] with x hx
      exact (kcAuxOp_eq_iff_kcRadialOp k l (n - 1) R hx).mpr (heig x hx)
    rw [kcLadderPlusOp_congr_nhds k n hev_aux, kcLadderPlusOp_const_mul k n _ hdR₀]
  refine ⟨h1, ?_⟩
  have hev_rad : kcRadialOp k l R =ᶠ[𝓝 r₀] fun x ↦ kcEnergy k (n - 1) * R x := by
    filter_upwards [eventually_ne_nhds hr₀] with x hx
    exact heig x hx
  rw [h1, kcLadderPlusOp_congr_nhds k n hev_rad, kcLadderPlusOp_const_mul k n _ hdR₀]
  ring

/-! ### 4. Explicit circular states, zero-angular-momentum states, and counterexamples -/

/-- Extremal (circular) radial eigenstate
$R_n^n(r) = r^n \exp\!\left(-\frac{k}{2(n+1)}r\right)$ of the quantum Kepler–Coulomb system. -/
noncomputable def kcCircularState (k : ℝ) (n : ℕ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ n * Complex.exp (-((k : ℂ) / (2 * ((n : ℂ) + 1))) * (r : ℂ))

/-- Definitional unfolding of `kcCircularState`. -/
theorem kcCircularState_def (k : ℝ) (n : ℕ) :
    kcCircularState k n = fun (r : ℝ) ↦
      (r : ℂ) ^ n * Complex.exp (-((k : ℂ) / (2 * ((n : ℂ) + 1))) * (r : ℂ)) := rfl

/-- Pointwise evaluation of `kcCircularState`. -/
theorem kcCircularState_apply (k : ℝ) (n : ℕ) (r : ℝ) :
    kcCircularState k n r =
      (r : ℂ) ^ n * Complex.exp (-((k : ℂ) / (2 * ((n : ℂ) + 1))) * (r : ℂ)) := rfl

/-- Ground-state circular radial wave function $R_0^0(r) = \exp\!\left(-\frac{k}{2}r\right)$. -/
@[simp]
theorem kcCircularState_zero_index (k : ℝ) (r : ℝ) :
    kcCircularState k 0 r = Complex.exp (-((k : ℂ) / 2) * (r : ℂ)) := by
  simp [kcCircularState_apply]

/-- The extremal circular radial state `kcCircularState k n` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_kcCircularState (k : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (kcCircularState k n) := by
  rw [kcCircularState_def]
  have hr : ContDiff ℝ ⊤ (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
  exact (hr.pow n).mul (Complex.contDiff_exp.comp (contDiff_const.mul hr))

private lemma hasDerivAt_exp_linear (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)))
      (c * Complex.exp (c * (x : ℂ))) x := by
  have h := ((hasDerivAt_ofReal x).const_mul c).cexp
  simpa [mul_comm] using h

private lemma deriv_kcCircularState_of_ne_zero (k : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    deriv (kcCircularState k n) r =
      ((n : ℂ) / (r : ℂ) - (k : ℂ) / (2 * ((n : ℂ) + 1))) * kcCircularState k n r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  set c : ℂ := -((k : ℂ) / (2 * ((n : ℂ) + 1)))
  rcases n with _ | m
  · have hfn : kcCircularState k 0 = fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) := by
      ext y
      simp [kcCircularState_apply, c]
    rw [hfn, (hasDerivAt_exp_linear c r).deriv]
    simp [c]
  · have hpow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (r : ℂ) ^ m) r :=
      (hasDerivAt_pow (m + 1) (r : ℂ)).comp_ofReal
    have hd : HasDerivAt (kcCircularState k (m + 1))
        (((m + 1 : ℕ) : ℂ) * (r : ℂ) ^ m * Complex.exp (c * (r : ℂ)) +
          (r : ℂ) ^ (m + 1) * (c * Complex.exp (c * (r : ℂ)))) r :=
      hpow.mul (hasDerivAt_exp_linear c r)
    rw [hd.deriv, kcCircularState_apply]
    dsimp [c]
    push_cast
    field_simp [hrC]
    ring

/-- Annihilation of the circular state $R_n^n$ by the upward angular-momentum shift operator
$\hat{\Sigma}^+_{r,n+1}$ for $r \neq 0$. -/
theorem kcShiftPlusOp_kcCircularState (k : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    kcShiftPlusOp k ((n : ℂ) + 1) (kcCircularState k n) r = 0 := by
  rw [kcShiftPlusOp_apply, deriv_kcCircularState_of_ne_zero k n hr]
  ring

/-- Radial Schrödinger eigenvalue equation $\hat{H}_n R_n^n(r) = E_n R_n^n(r)$ for the circular
state at any nonzero radius $r \neq 0$. -/
theorem kcRadialOp_kcCircularState (k : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    kcRadialOp k (n : ℂ) (kcCircularState k n) r = kcEnergy k n * kcCircularState k n r := by
  have hn1C : (n : ℂ) + 1 ≠ 0 := by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    exact_mod_cast this
  have h2 : ContDiffAt ℝ 2 (kcCircularState k n) r :=
    (contDiff_kcCircularState k n).contDiffAt.of_le (by simp)
  rw [← kcShiftMinusOp_comp_kcShiftPlusOp k hr hn1C h2]
  have hev : kcShiftPlusOp k ((n : ℂ) + 1) (kcCircularState k n) =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [eventually_ne_nhds hr] with x hx
    exact kcShiftPlusOp_kcCircularState k n hx
  rw [kcShiftMinusOp_congr_nhds k ((n : ℂ) + 1) hev, kcShiftMinusOp_zero, kcEnergy_def]
  ring

/-- Annihilation of the circular state $R_n^n$ by the downward energy ladder operator
$\hat{\Lambda}^-_{r,n}$ for all $n \ge 1$ and $r \in \mathbb{R}$. -/
theorem kcLadderMinusOp_kcCircularState (k : ℝ) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    kcLadderMinusOp k n (kcCircularState k n) r = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [kcLadderMinusOp_apply, dilationOp_apply]
  set x : ℝ := (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) * r
  set c : ℂ := -((k : ℂ) / (2 * (((m + 1 : ℕ) : ℂ) + 1)))
  have hpow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (m + 1))
      (((m + 1 : ℕ) : ℂ) * (x : ℂ) ^ m) x :=
    (hasDerivAt_pow (m + 1) (x : ℂ)).comp_ofReal
  have hd : deriv (kcCircularState k (m + 1)) x =
      (((m + 1 : ℕ) : ℂ) * (x : ℂ) ^ m + c * (x : ℂ) ^ (m + 1)) *
        Complex.exp (c * (x : ℂ)) := by
    have h : HasDerivAt (kcCircularState k (m + 1))
        (((m + 1 : ℕ) : ℂ) * (x : ℂ) ^ m * Complex.exp (c * (x : ℂ)) +
          (x : ℂ) ^ (m + 1) * (c * Complex.exp (c * (x : ℂ)))) x :=
      hpow.mul (hasDerivAt_exp_linear c x)
    rw [h.deriv]
    ring
  rw [hd, kcCircularState_apply]
  dsimp [c]
  push_cast
  ring

/-- Zero-angular-momentum ($\ell = 0$) radial eigenstates $R_n^0$ generated recursively from the
ground state $R_0^0 = \mathrm{kcCircularState}\;k\;0$ by applying $\hat{\Lambda}^+_{r,n}$. -/
noncomputable def kcZeroAngState (k : ℝ) : ℕ → ℝ → ℂ
  | 0 => kcCircularState k 0
  | n + 1 => kcLadderPlusOp k (n + 1) (kcZeroAngState k n)

/-- Definitional characterization of `kcZeroAngState` by cases on `n : ℕ`. -/
theorem kcZeroAngState_def (k : ℝ) (n : ℕ) :
    kcZeroAngState k n =
      match n with
      | 0 => kcCircularState k 0
      | m + 1 => kcLadderPlusOp k (m + 1) (kcZeroAngState k m) := by
  cases n <;> rfl

/-- Base case `n = 0` of `kcZeroAngState`: the ground state coincides with `kcCircularState k 0`. -/
@[simp]
theorem kcZeroAngState_zero (k : ℝ) :
    kcZeroAngState k 0 = kcCircularState k 0 := rfl

/-- Recursive step of `kcZeroAngState` via `kcLadderPlusOp`. -/
@[simp]
theorem kcZeroAngState_succ (k : ℝ) (n : ℕ) :
    kcZeroAngState k (n + 1) = kcLadderPlusOp k (n + 1) (kcZeroAngState k n) := rfl

private lemma contDiff_top_kcLadderPlusOp (k : ℝ) (n : ℕ) {R : ℝ → ℂ} (hR : ContDiff ℝ ⊤ R) :
    ContDiff ℝ ⊤ (kcLadderPlusOp k n R) := by
  set b : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hg : ContDiff ℝ ⊤ (dilationOp b R) :=
    hR.comp (contDiff_const.mul contDiff_id)
  have hgd : ContDiff ℝ ⊤ (deriv (dilationOp b R)) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ hg.contDiffAt.derivWithin (m := ⊤) (by simp)
  have hx : ContDiff ℝ ⊤ (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hfn : kcLadderPlusOp k n R = fun (x : ℝ) ↦
      -(x : ℂ) * deriv (dilationOp b R) x +
        ((k : ℂ) / (2 * ((n : ℂ) + 1)) * (x : ℂ) - ((n : ℂ) + 1)) * dilationOp b R x := rfl
  rw [hfn]
  exact (hx.neg.mul hgd).add (((contDiff_const.mul hx).sub contDiff_const).mul hg)

/-- Every ladder-generated zero-angular-momentum state `kcZeroAngState k n` is real-analytic
(`ContDiff ℝ ⊤`). -/
theorem contDiff_kcZeroAngState (k : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (kcZeroAngState k n) := by
  induction n with
  | zero => exact contDiff_kcCircularState k 0
  | succ m ih => exact contDiff_top_kcLadderPlusOp k (m + 1) ih

/-- Every generated state `kcZeroAngState k n` lies in the kernel of the rescaled auxiliary
operator `kcAuxOp k n` at all $r \in \mathbb{R}$. -/
theorem kcAuxOp_kcZeroAngState (k : ℝ) (n : ℕ) (r : ℝ) :
    kcAuxOp k n (kcZeroAngState k n) r = 0 := by
  induction n generalizing r with
  | zero =>
    by_cases hr : r = 0
    · subst hr
      simp
    · have h0 := (kcAuxOp_eq_iff_kcRadialOp k 0 0 (kcCircularState k 0) hr).mpr
        (by simpa using kcRadialOp_kcCircularState k 0 hr)
      simpa using h0
  | succ m ih =>
    have h3 : ContDiffAt ℝ 3 (kcZeroAngState k m)
        (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) * r) :=
      (contDiff_kcZeroAngState k m).contDiffAt.of_le (by simp)
    rw [kcZeroAngState_succ,
      ← intertwine_kcLadderPlusOp_kcAuxOp k (Nat.le_add_left 1 m) h3]
    have hfun : kcAuxOp k m (kcZeroAngState k m) = fun _ ↦ 0 := funext ih
    simp [hfun]

/-- Every ladder-generated state `kcZeroAngState k n` satisfies the $\ell = 0$ radial
Kepler–Coulomb Schrödinger equation $\hat{H}_0 R_n^0(r) = E_n R_n^0(r)$ for $r \neq 0$. -/
theorem kcRadialOp_kcZeroAngState (k : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    kcRadialOp k 0 (kcZeroAngState k n) r = kcEnergy k n * kcZeroAngState k n r := by
  rw [← kcAuxOp_eq_iff_kcRadialOp k 0 n (kcZeroAngState k n) hr, kcAuxOp_kcZeroAngState]
  ring

/-- Explicit closed form of the first excited $\ell = 0$ radial state ($2s$-type state):
$\mathrm{kcZeroAngState}\;k\;1\;r =
\left(\frac{k}{2}r - 2\right)\exp\!\left(-\frac{k}{4}r\right)$. -/
theorem kcZeroAngState_one (k : ℝ) (r : ℝ) :
    kcZeroAngState k 1 r =
      ((k : ℂ) / 2 * (r : ℂ) - 2) * Complex.exp (-((k : ℂ) / 4) * (r : ℂ)) := by
  rw [kcZeroAngState_succ, kcZeroAngState_zero, kcLadderPlusOp_apply]
  have hg : dilationOp (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) (kcCircularState k 0) =
      fun y : ℝ ↦ Complex.exp (-((k : ℂ) / 4) * (y : ℂ)) := by
    ext y
    rw [dilationOp_apply, kcCircularState_zero_index]
    congr 1
    push_cast
    ring
  rw [hg, (hasDerivAt_exp_linear (-((k : ℂ) / 4)) r).deriv]
  push_cast
  ring

/-- Counterexample to the reversed eigenvalue-difference sign $E_{n-1} - E_n$ on the genuine
ground-state eigenfunction $R = \mathrm{kcCircularState}\;2\;0$ at $k = 2, \ell = 0, n = 1,
r = 1$. -/
theorem not_comm_kcRadialOp_kcLadderPlusOp_paper_sign :
    let R := kcCircularState 2 0
    kcRadialOp 2 0 (kcLadderPlusOp 2 1 R) 1 - kcLadderPlusOp 2 1 (kcRadialOp 2 0 R) 1 ≠
      (kcEnergy 2 0 - kcEnergy 2 1) * kcLadderPlusOp 2 1 R 1 := by
  dsimp only
  have h3 : ContDiff ℝ 3 (kcCircularState 2 0) :=
    (contDiff_kcCircularState 2 0).of_le (by simp)
  have heig : ∀ x ≠ 0, kcRadialOp 2 0 (kcCircularState 2 0) x =
      kcEnergy 2 0 * kcCircularState 2 0 x :=
    fun x hx ↦ by simpa using kcRadialOp_kcCircularState 2 0 hx
  have hcomm := (comm_kcRadialOp_kcLadderPlusOp_on_eigen 2 0 (le_refl 1) one_ne_zero h3 heig).2
  rw [hcomm]
  intro heq
  have hpsi : kcLadderPlusOp 2 1 (kcCircularState 2 0) 1 =
      -Complex.exp (-((1 : ℂ) / 2)) := by
    have h1 := kcZeroAngState_one 2 1
    simp only [kcZeroAngState_succ, kcZeroAngState_zero] at h1
    rw [h1]
    norm_num
  have hE : kcEnergy 2 1 - kcEnergy 2 0 - (kcEnergy 2 0 - kcEnergy 2 1) = (3 / 2 : ℂ) := by
    rw [kcEnergy_def, kcEnergy_def]
    norm_num
  have hzero : (kcEnergy 2 1 - kcEnergy 2 0 - (kcEnergy 2 0 - kcEnergy 2 1)) *
      kcLadderPlusOp 2 1 (kcCircularState 2 0) 1 = 0 := by
    linear_combination heq
  rw [hE, hpsi] at hzero
  rcases mul_eq_zero.mp hzero with h32 | hexp
  · norm_num at h32
  · exact Complex.exp_ne_zero _ (neg_eq_zero.mp hexp)

/-- Counterexample showing that $[\hat{H}_\ell, \hat{\Lambda}^+_{r,n}] =
(E_n - E_{n-1})\hat{\Lambda}^+_{r,n}$ does not hold as an unrestricted differential-operator
identity off the $E_{n-1}$-eigenspace: at $k = 2, \ell = 0, n = 1, R \equiv 1, r = 1$, the
commutator vanishes whereas $(E_1 - E_0)\hat{\Lambda}^+_{r,1} R(1) = -9/8 \neq 0$. -/
theorem not_comm_kcRadialOp_kcLadderPlusOp_unrestricted :
    let R : ℝ → ℂ := fun _ ↦ 1
    kcRadialOp 2 0 (kcLadderPlusOp 2 1 R) 1 - kcLadderPlusOp 2 1 (kcRadialOp 2 0 R) 1 ≠
      (kcEnergy 2 1 - kcEnergy 2 0) * kcLadderPlusOp 2 1 R 1 := by
  dsimp only
  have hc0 : deriv (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 :=
    funext fun _ ↦ deriv_const _ (1 : ℂ)
  have hLP : kcLadderPlusOp 2 1 (fun _ ↦ (1 : ℂ)) = fun x : ℝ ↦ (1 / 2 : ℂ) * (x : ℂ) - 2 := by
    ext x
    have hd : dilationOp (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) (fun _ ↦ (1 : ℂ)) =
        fun _ ↦ 1 := rfl
    rw [kcLadderPlusOp_apply, hd, hc0]
    push_cast
    ring
  have hd1 : deriv (fun x : ℝ ↦ (1 / 2 : ℂ) * (x : ℂ) - 2) = fun _ ↦ (1 / 2 : ℂ) := by
    ext x
    exact (((hasDerivAt_ofReal x).const_mul (1 / 2 : ℂ)).sub_const 2).deriv.trans (by ring)
  have hterm1 : kcRadialOp 2 0 (kcLadderPlusOp 2 1 (fun _ ↦ (1 : ℂ))) 1 = 2 := by
    rw [hLP, kcRadialOp_apply, hd1, deriv_const]
    norm_num
  have hrad_ev : dilationOp (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1))
      (kcRadialOp 2 0 (fun _ ↦ (1 : ℂ))) =ᶠ[𝓝 (1 : ℝ)] fun y : ℝ ↦ (-4 : ℂ) / (y : ℂ) := by
    have hpos : ∀ᶠ y : ℝ in 𝓝 (1 : ℝ), y ≠ 0 := eventually_ne_nhds one_ne_zero
    filter_upwards [hpos] with y hy
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    rw [dilationOp_apply, kcRadialOp_apply, hc0, deriv_const]
    push_cast
    field_simp [hyC]
    ring
  have hterm2 : kcLadderPlusOp 2 1 (kcRadialOp 2 0 (fun _ ↦ (1 : ℂ))) 1 = 2 := by
    rw [kcLadderPlusOp_apply, hrad_ev.deriv_eq, hrad_ev.eq_of_nhds,
      (hasDerivAt_const_div_ofReal (-4) one_ne_zero).deriv]
    norm_num
  rw [hterm1, hterm2, hLP, kcEnergy_def, kcEnergy_def]
  norm_num

end Papers.arxiv_2305_10147
