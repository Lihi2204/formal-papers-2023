module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Zhengdi
   Sun, "Root-$T \overline{T}$ Deformed Boundary Conditions in Holography", arXiv:2304.08723
   (v3), https://arxiv.org/abs/2304.08723, DOI: https://doi.org/10.1103/PhysRevD.107.126022.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08723.Consistency
public import Papers.arxiv_2304_08723.GeneratingFunctional
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Deformed Cylinder Energy Levels and Uniqueness PDE (Section 3.2)

This module formalizes Section 3.2 of Ebert, Ferko, and Sun (`arXiv:2304.08723v3`), covering:
- Closed-form $T\overline{T}$, root-$T\overline{T}$, and doubly-deformed CFT cylinder energy
  levels (`ttEnergyCFT`, `rootTTEnergyCFT`, `doublyDeformedEnergyCFT`) and verification of the
  inviscid Burgers' equation and root-$T\overline{T}$ energy flow equations (eqs. (1089)--(1137)),
  together with a counterexample witnessing the missing $1/R$ factor in literal eq. (1131).
- The Euclidean cylinder stress tensor (`cylinderStressTensor`, `fig:cylinder`, eq. (1180)),
  invariants (`x1Tilde`, `x2Tilde`, eqs. (1186), (1205)), mixed second-partial compatibility
  (`d2_mu_R`, `d2_lam_R`, `lambda_then_mu`, `mu_then_lambda`, `mixed_partials_eq_1245`,
  `mixed_partials_split_eqs`, eqs. (1219)--(1252)).
- Uniqueness of the marginal commuting flow equation on the cylinder via Euler weighted
  homogeneity (`uniqueness_pde_euler_reduction`, `uniqueness_pde_g_ode`,
  `uniqueness_pde_solve_g`, `uniqueness_pde_solve_f`, `uniqueness_pde_recover_rootTT`,
  eqs. (1255)--(1297)).

## Main declarations
- `Papers.arxiv_2304_08723.ttEnergyCFT`,
  `Papers.arxiv_2304_08723.rootTTEnergyCFT`,
  `Papers.arxiv_2304_08723.doublyDeformedEnergyCFT`,
  `Papers.arxiv_2304_08723.ttEnergyCFT_solves_burgers`,
  `Papers.arxiv_2304_08723.rootTTEnergyCFT_solves_pde`,
  `Papers.arxiv_2304_08723.doublyDeformedEnergyCFT_solves_both`,
  `Papers.arxiv_2304_08723.erratum_doublyDeformedEnergyCFT_literal_counterexample`.
- `Papers.arxiv_2304_08723.cylinderStressTensor`,
  `Papers.arxiv_2304_08723.x1Tilde`, `Papers.arxiv_2304_08723.x2Tilde`,
  `Papers.arxiv_2304_08723.mixed_partials_eq_1245`,
  `Papers.arxiv_2304_08723.mixed_partials_split_eqs`.
- `Papers.arxiv_2304_08723.uniqueness_pde_euler_reduction`,
  `Papers.arxiv_2304_08723.uniqueness_pde_g_ode`,
  `Papers.arxiv_2304_08723.uniqueness_pde_solve_g`,
  `Papers.arxiv_2304_08723.uniqueness_pde_solve_f`,
  `Papers.arxiv_2304_08723.uniqueness_pde_recover_rootTT`.

## Source correspondence
- `arxiv_v3.tex`: lines 1084--1300, figure `fig:cylinder`,
  equations (1089)--(1137) and (1180)--(1297).

## Formalization Notes
- Erratum 2: eq. (1131) omits a factor of $1/R$ multiplying $4 \lambda E_n(R, \mu)$, writing
  $1 + 4\lambda (\cdots) + 4\lambda^2 P_n^2 / R^2$ instead of
  $1 + 4\lambda E_n(R, \mu) / R + 4\lambda^2 P_n^2 / R^2$. At $R \ne 1$ (e.g. $R = 2, a = 1,
  p = 0, \mu = 0, \lambda = 1$) the literal expression fails the inviscid Burgers' equation
  (1137). See `erratum_doublyDeformedEnergyCFT_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2304_08723

open Matrix Real Filter
open scoped Topology ContDiff

noncomputable section

/-! ### 1. Deformed CFT Energy Levels (eqs. (1089)--(1137)) -/

/-- Closed-form $T\overline{T}$-deformed CFT energy level on a cylinder of radius $R$
(eq. (1095)): $E_n(R, \lambda) = \frac{R}{2\lambda} \left( \sqrt{1 + \frac{4\lambda E_n^{(0)}}{R}
+ \frac{4\lambda^2 P_n^2}{R^2}} - 1 \right)$. -/
def ttEnergyCFT (E0 P0 R lam : ℝ) : ℝ :=
  (R / (2 * lam)) * (Real.sqrt (1 + 4 * lam * E0 / R + 4 * lam ^ 2 * P0 ^ 2 / R ^ 2) - 1)

@[simp]
theorem ttEnergyCFT_def (E0 P0 R lam : ℝ) :
    ttEnergyCFT E0 P0 R lam =
      (R / (2 * lam)) *
        (Real.sqrt (1 + 4 * lam * E0 / R + 4 * lam ^ 2 * P0 ^ 2 / R ^ 2) - 1) := by
  rfl

/-- Closed-form root-$T\overline{T}$-deformed CFT energy level (eq. (1123)):
$E_n(R, \mu) = \cosh(\mu) E_n^{(0)} + \sinh(\mu) \sqrt{(E_n^{(0)})^2 - P_n^2}$. -/
def rootTTEnergyCFT (E0 P0 mu : ℝ) : ℝ :=
  Real.cosh mu * E0 + Real.sinh mu * Real.sqrt (E0 ^ 2 - P0 ^ 2)

@[simp]
theorem rootTTEnergyCFT_def (E0 P0 mu : ℝ) :
    rootTTEnergyCFT E0 P0 mu =
      Real.cosh mu * E0 + Real.sinh mu * Real.sqrt (E0 ^ 2 - P0 ^ 2) := by
  rfl

/-- Repaired doubly-deformed CFT energy level obtained by applying the $T\overline{T}$ spectrum
formula (1095) to the root-$T\overline{T}$-deformed CFT seed `rootTTEnergyCFT`. -/
def doublyDeformedEnergyCFT (E0 P0 R mu lam : ℝ) : ℝ :=
  ttEnergyCFT (rootTTEnergyCFT E0 P0 mu) P0 R lam

@[simp]
theorem doublyDeformedEnergyCFT_def (E0 P0 R mu lam : ℝ) :
    doublyDeformedEnergyCFT E0 P0 R mu lam = ttEnergyCFT (rootTTEnergyCFT E0 P0 mu) P0 R lam := by
  rfl

/-- Literal expression printed in eq. (1131), which omits the factor $1/R$ multiplying
$4 \lambda E_n(R, \mu)$. -/
def doublyDeformedEnergyCFTSourceLiteral (E0 P0 R mu lam : ℝ) : ℝ :=
  (R / (2 * lam)) *
    (Real.sqrt (1 + 4 * lam * rootTTEnergyCFT E0 P0 mu + 4 * lam ^ 2 / R ^ 2 * P0 ^ 2) - 1)

@[simp]
theorem doublyDeformedEnergyCFTSourceLiteral_def (E0 P0 R mu lam : ℝ) :
    doublyDeformedEnergyCFTSourceLiteral E0 P0 R mu lam =
      (R / (2 * lam)) *
        (Real.sqrt (1 + 4 * lam * rootTTEnergyCFT E0 P0 mu + 4 * lam ^ 2 / R ^ 2 * P0 ^ 2) -
          1) := by
  rfl

theorem doublyDeformedEnergyCFT_eq_literal_at_unit_radius (E0 P0 mu lam : ℝ) :
    doublyDeformedEnergyCFT E0 P0 1 mu lam =
      doublyDeformedEnergyCFTSourceLiteral E0 P0 1 mu lam := by
  simp only [doublyDeformedEnergyCFT_def, ttEnergyCFT_def,
    doublyDeformedEnergyCFTSourceLiteral_def]
  ring_nf

private theorem rootTTEnergyCFT_scale {a p R mu : ℝ} (hR : 0 < R) :
    rootTTEnergyCFT (a / R) (p / R) mu = rootTTEnergyCFT a p mu / R := by
  rw [rootTTEnergyCFT_def, rootTTEnergyCFT_def]
  have hdiff : (a / R) ^ 2 - (p / R) ^ 2 = (a ^ 2 - p ^ 2) / R ^ 2 := by ring
  rw [hdiff, Real.sqrt_div' _ (sq_nonneg R), Real.sqrt_sq hR.le]
  ring

private theorem rootTTEnergyCFT_deriv_sq {a p mu : ℝ} (hp : p ^ 2 ≤ a ^ 2) :
    let A : ℝ := rootTTEnergyCFT a p mu
    let A' : ℝ := Real.sinh mu * a + Real.cosh mu * Real.sqrt (a ^ 2 - p ^ 2)
    HasDerivAt (fun m ↦ rootTTEnergyCFT a p m) A' mu ∧ A' ^ 2 = A ^ 2 - p ^ 2 := by
  intro A A'
  have h1 := ((Real.hasDerivAt_cosh mu).mul_const a).add
    ((Real.hasDerivAt_sinh mu).mul_const (Real.sqrt (a ^ 2 - p ^ 2)))
  have hder : HasDerivAt (fun m ↦ rootTTEnergyCFT a p m) A' mu :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun m ↦ by
      dsimp only [Pi.add_apply]; rw [rootTTEnergyCFT_def])
  have hsq : Real.sqrt (a ^ 2 - p ^ 2) ^ 2 = a ^ 2 - p ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hp)
  have hch_sh : Real.cosh mu ^ 2 - Real.sinh mu ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq mu
  have h_alg :
      A' ^ 2 - A ^ 2 =
        (Real.cosh mu ^ 2 - Real.sinh mu ^ 2) * (Real.sqrt (a ^ 2 - p ^ 2) ^ 2 - a ^ 2) := by
    dsimp [A, A', rootTTEnergyCFT]
    ring
  have hid : A' ^ 2 = A ^ 2 - p ^ 2 := by
    rw [hch_sh, one_mul, hsq] at h_alg
    linarith
  exact ⟨hder, hid⟩

/-- Eq. (1089): the $T\overline{T}$-deformed CFT spectrum `ttEnergyCFT (a / R) (p / R) R lam`
satisfies the inviscid Burgers' equation
$\partial_\lambda E_n = E_n \partial_R E_n + P_n^2 / R$ on the positive-radicand locus. -/
theorem ttEnergyCFT_solves_burgers {a p R lam : ℝ} (hR : 0 < R) (hlam : lam ≠ 0)
    (hD : 0 < 1 + 4 * lam * a / R ^ 2 + 4 * lam ^ 2 * p ^ 2 / R ^ 4) :
    let D : ℝ := 1 + 4 * lam * a / R ^ 2 + 4 * lam ^ 2 * p ^ 2 / R ^ 4
    let S : ℝ := Real.sqrt D
    let dE_dlam : ℝ := (R / (2 * lam ^ 2 * S)) * (S - 1 - 2 * lam * a / R ^ 2)
    let dE_dR : ℝ := (1 / (2 * lam * S)) * (1 - S - 4 * lam ^ 2 * p ^ 2 / R ^ 4)
    HasDerivAt (fun l ↦ ttEnergyCFT (a / R) (p / R) R l) dE_dlam lam ∧
      HasDerivAt (fun r ↦ ttEnergyCFT (a / r) (p / r) r lam) dE_dR R ∧
      dE_dlam = ttEnergyCFT (a / R) (p / R) R lam * dE_dR + (p / R) ^ 2 / R := by
  intro D S dE_dlam dE_dR
  have hR_ne : R ≠ 0 := hR.ne'
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hD
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hS2 : S ^ 2 = D := Real.sq_sqrt hD.le
  have hS_def : Real.sqrt D = S := rfl
  have hlam_deriv : HasDerivAt (fun l ↦ ttEnergyCFT (a / R) (p / R) R l) dE_dlam lam := by
    have hD_l : HasDerivAt (fun l ↦ 1 + 4 * l * a / R ^ 2 + 4 * l ^ 2 * p ^ 2 / R ^ 4)
        (4 * a / R ^ 2 + 8 * lam * p ^ 2 / R ^ 4) lam := by
      have h0 := hasDerivAt_const lam (1 : ℝ)
      have h1 : HasDerivAt (fun l ↦ 4 * l * a / R ^ 2) (4 * a / R ^ 2) lam := by
        refine ((hasDerivAt_id lam).const_mul (4 * a / R ^ 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun l ↦ by dsimp only [id_eq]; ring) |>.congr_deriv (mul_one _)
      have h2 : HasDerivAt (fun l ↦ 4 * l ^ 2 * p ^ 2 / R ^ 4) (8 * lam * p ^ 2 / R ^ 4) lam := by
        have hp := ((hasDerivAt_pow 2 lam).const_mul (4 : ℝ)).mul_const (p ^ 2 / R ^ 4)
        refine hp.congr_of_eventuallyEq (Eventually.of_forall fun l ↦ by ring) |>.congr_deriv ?_
        ring
      exact ((h0.add h1).add h2).congr_of_eventuallyEq
        (Eventually.of_forall fun l ↦ rfl) |>.congr_deriv (by ring)
    have hS_l : HasDerivAt (fun l ↦ Real.sqrt (1 + 4 * l * a / R ^ 2 + 4 * l ^ 2 * p ^ 2 / R ^ 4))
        ((4 * a / R ^ 2 + 8 * lam * p ^ 2 / R ^ 4) / (2 * S)) lam := by
      refine (hD_l.sqrt hD.ne').congr_deriv ?_
      change (4 * a / R ^ 2 + 8 * lam * p ^ 2 / R ^ 4) / (2 * S) =
        (4 * a / R ^ 2 + 8 * lam * p ^ 2 / R ^ 4) / (2 * S)
      rfl
    have hinv_l : HasDerivAt (fun l : ℝ ↦ R / (2 * l)) (-R / (2 * lam ^ 2)) lam := by
      have hi := (hasDerivAt_inv hlam).const_mul (R / 2)
      refine hi.congr_of_eventuallyEq (Eventually.of_forall fun l ↦ by ring) |>.congr_deriv ?_
      field_simp [hlam]
    have hprod := hinv_l.mul (hS_l.sub_const 1)
    refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun l ↦ ?_) |>.congr_deriv ?_
    · dsimp only [Pi.mul_apply, Pi.sub_apply]
      rw [ttEnergyCFT_def]
      ring_nf
    · change (-R / (2 * lam ^ 2)) * (S - 1) +
          (R / (2 * lam)) * ((4 * a / R ^ 2 + 8 * lam * p ^ 2 / R ^ 4) / (2 * S)) = dE_dlam
      dsimp [dE_dlam]
      field_simp [hR_ne, hlam, hS_ne]
      ring_nf
      rw [hS2]
      dsimp [D]
      field_simp [hR_ne]
      ring
  have hR_deriv : HasDerivAt (fun r ↦ ttEnergyCFT (a / r) (p / r) r lam) dE_dR R := by
    have hD_eq : 1 + 4 * lam * (a / R) / R + 4 * lam ^ 2 * (p / R) ^ 2 / R ^ 2 = D := by
      dsimp [D]; ring
    have hD_r : HasDerivAt (fun r ↦ 1 + 4 * lam * (a / r) / r + 4 * lam ^ 2 * (p / r) ^ 2 / r ^ 2)
        (-(8 * lam * a / R ^ 3 + 16 * lam ^ 2 * p ^ 2 / R ^ 5)) R := by
      have h0 := hasDerivAt_const R (1 : ℝ)
      have hr2 : HasDerivAt (fun r : ℝ ↦ r ^ (-2 : ℤ)) ((-2 : ℤ) * R ^ (-3 : ℤ)) R :=
        hasDerivAt_zpow (-2) R (Or.inl hR_ne)
      have hr4 : HasDerivAt (fun r : ℝ ↦ r ^ (-4 : ℤ)) ((-4 : ℤ) * R ^ (-5 : ℤ)) R :=
        hasDerivAt_zpow (-4) R (Or.inl hR_ne)
      have h1 : HasDerivAt (fun r ↦ 4 * lam * (a / r) / r) (-(8 * lam * a / R ^ 3)) R := by
        have h := hr2.const_mul (4 * lam * a)
        refine h.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
        · dsimp only
          rw [show (r ^ (-2 : ℤ)) = (r ^ 2)⁻¹ from _root_.zpow_neg r 2]
          ring
        · rw [show (R ^ (-3 : ℤ)) = (R ^ 3)⁻¹ from _root_.zpow_neg R 3]
          norm_num
          ring
      have h2 : HasDerivAt (fun r ↦ 4 * lam ^ 2 * (p / r) ^ 2 / r ^ 2)
          (-(16 * lam ^ 2 * p ^ 2 / R ^ 5)) R := by
        have h := hr4.const_mul (4 * lam ^ 2 * p ^ 2)
        refine h.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
        · dsimp only
          rw [show (r ^ (-4 : ℤ)) = (r ^ 4)⁻¹ from _root_.zpow_neg r 4]
          ring
        · rw [show (R ^ (-5 : ℤ)) = (R ^ 5)⁻¹ from _root_.zpow_neg R 5]
          norm_num
          ring
      exact ((h0.add h1).add h2).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ rfl) |>.congr_deriv (by ring)
    have hS_r : HasDerivAt
        (fun r ↦ Real.sqrt (1 + 4 * lam * (a / r) / r + 4 * lam ^ 2 * (p / r) ^ 2 / r ^ 2))
        ((-(8 * lam * a / R ^ 3 + 16 * lam ^ 2 * p ^ 2 / R ^ 5)) / (2 * S)) R := by
      refine (hD_r.sqrt (by rw [hD_eq]; exact hD.ne')).congr_deriv ?_
      rw [hD_eq, hS_def]
    have hpref : HasDerivAt (fun r : ℝ ↦ r / (2 * lam)) (1 / (2 * lam)) R :=
      (hasDerivAt_id R).div_const (2 * lam)
    have hprod := hpref.mul (hS_r.sub_const 1)
    refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
    · dsimp only [Pi.mul_apply, Pi.sub_apply]
      rw [ttEnergyCFT_def]
    · rw [hD_eq, hS_def]
      dsimp [dE_dR]
      field_simp [hR_ne, hlam, hS_ne]
      ring_nf
      rw [hS2]
      dsimp [D]
      field_simp [hR_ne]
      ring
  have hpde : dE_dlam = ttEnergyCFT (a / R) (p / R) R lam * dE_dR + (p / R) ^ 2 / R := by
    rw [ttEnergyCFT_def]
    have hD_eq : 1 + 4 * lam * (a / R) / R + 4 * lam ^ 2 * (p / R) ^ 2 / R ^ 2 = D := by
      dsimp [D]; ring
    rw [hD_eq, hS_def]
    dsimp [dE_dlam, dE_dR]
    field_simp [hR_ne, hlam, hS_ne]
    ring_nf
    rw [hS2]
    dsimp [D]
    field_simp [hR_ne]
    ring
  exact ⟨hlam_deriv, hR_deriv, hpde⟩

/-- Eq. (1117) (and (1111)): the root-$T\overline{T}$-deformed CFT spectrum
`rootTTEnergyCFT (a / R) (p / R) mu` satisfies $(\partial_\mu E_n)^2 - \frac{1}{4}(E_n - R
\partial_R E_n)^2 + P_n^2 = 0$. -/
theorem rootTTEnergyCFT_solves_pde {a p R mu : ℝ} (hR : 0 < R) (hp : p ^ 2 ≤ a ^ 2) :
    let E : ℝ := rootTTEnergyCFT (a / R) (p / R) mu
    let dE_dmu : ℝ := Real.sinh mu * (a / R) + Real.cosh mu * Real.sqrt ((a / R) ^ 2 - (p / R) ^ 2)
    let dE_dR : ℝ := -rootTTEnergyCFT a p mu / R ^ 2
    HasDerivAt (fun m ↦ rootTTEnergyCFT (a / R) (p / R) m) dE_dmu mu ∧
      HasDerivAt (fun r ↦ rootTTEnergyCFT (a / r) (p / r) mu) dE_dR R ∧
      dE_dmu ^ 2 - (1 / 4 : ℝ) * (E - R * dE_dR) ^ 2 + (p / R) ^ 2 = 0 := by
  intro E dE_dmu dE_dR
  have hR_ne : R ≠ 0 := hR.ne'
  have hpR : (p / R) ^ 2 ≤ (a / R) ^ 2 := by
    have h1 : (p / R) ^ 2 = p ^ 2 / R ^ 2 := by ring
    have h2 : (a / R) ^ 2 = a ^ 2 / R ^ 2 := by ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hp (sq_nonneg R)
  obtain ⟨hmu_deriv, hsq⟩ := rootTTEnergyCFT_deriv_sq (mu := mu) hpR
  have hR_deriv : HasDerivAt (fun r ↦ rootTTEnergyCFT (a / r) (p / r) mu) dE_dR R := by
    have hinv := (hasDerivAt_inv hR_ne).const_mul (rootTTEnergyCFT a p mu)
    have hev : (fun r ↦ rootTTEnergyCFT a p mu * r⁻¹) =ᶠ[𝓝 R]
        (fun r ↦ rootTTEnergyCFT (a / r) (p / r) mu) := by
      filter_upwards [eventually_gt_nhds hR] with r hr
      rw [rootTTEnergyCFT_scale hr]
      ring
    refine hinv.congr_of_eventuallyEq hev.symm |>.congr_deriv ?_
    dsimp [dE_dR]
    ring
  have hpde : dE_dmu ^ 2 - (1 / 4 : ℝ) * (E - R * dE_dR) ^ 2 + (p / R) ^ 2 = 0 := by
    have hE_eq : E = rootTTEnergyCFT a p mu / R := rootTTEnergyCFT_scale hR
    have hER : E - R * dE_dR = 2 * E := by
      rw [hE_eq]
      dsimp [dE_dR]
      field_simp [hR_ne]
      ring
    rw [hER]
    dsimp [E] at hsq ⊢
    linarith [hsq]
  exact ⟨hmu_deriv, hR_deriv, hpde⟩

/-- Eq. (1137): the doubly-deformed CFT energy level `doublyDeformedEnergyCFT` solves both the
root-$T\overline{T}$ energy flow PDE and the inviscid Burgers' equation simultaneously. -/
theorem doublyDeformedEnergyCFT_solves_both {a p R mu lam : ℝ} (hR : 0 < R) (hlam : lam ≠ 0)
    (hp : p ^ 2 ≤ a ^ 2)
    (hD : 0 < 1 + 4 * lam * rootTTEnergyCFT a p mu / R ^ 2 + 4 * lam ^ 2 * p ^ 2 / R ^ 4) :
    let A : ℝ := rootTTEnergyCFT a p mu
    let A' : ℝ := Real.sinh mu * a + Real.cosh mu * Real.sqrt (a ^ 2 - p ^ 2)
    let D : ℝ := 1 + 4 * lam * A / R ^ 2 + 4 * lam ^ 2 * p ^ 2 / R ^ 4
    let S : ℝ := Real.sqrt D
    let dE_dmu : ℝ := A' / (R * S)
    let dE_dlam : ℝ := (R / (2 * lam ^ 2 * S)) * (S - 1 - 2 * lam * A / R ^ 2)
    let dE_dR : ℝ := (1 / (2 * lam * S)) * (1 - S - 4 * lam ^ 2 * p ^ 2 / R ^ 4)
    HasDerivAt (fun m ↦ doublyDeformedEnergyCFT (a / R) (p / R) R m lam) dE_dmu mu ∧
      HasDerivAt (fun l ↦ doublyDeformedEnergyCFT (a / R) (p / R) R mu l) dE_dlam lam ∧
      HasDerivAt (fun r ↦ doublyDeformedEnergyCFT (a / r) (p / r) r mu lam) dE_dR R ∧
      dE_dmu ^ 2 -
          (1 / 4 : ℝ) * (doublyDeformedEnergyCFT (a / R) (p / R) R mu lam - R * dE_dR) ^ 2 +
          (p / R) ^ 2 = 0 ∧
      dE_dlam - doublyDeformedEnergyCFT (a / R) (p / R) R mu lam * dE_dR - (p / R) ^ 2 / R = 0 := by
  intro A A' D S dE_dmu dE_dlam dE_dR
  have hR_ne : R ≠ 0 := hR.ne'
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hD
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hS2 : S ^ 2 = D := Real.sq_sqrt hD.le
  have hS_def : Real.sqrt D = S := rfl
  have hburg := ttEnergyCFT_solves_burgers (a := A) (p := p) hR hlam hD
  have hlam_deriv : HasDerivAt (fun l ↦ doublyDeformedEnergyCFT (a / R) (p / R) R mu l)
      dE_dlam lam := by
    refine hburg.1.congr_of_eventuallyEq (Eventually.of_forall fun l ↦ ?_)
    dsimp only
    rw [doublyDeformedEnergyCFT_def, rootTTEnergyCFT_scale hR]
  have hR_deriv : HasDerivAt (fun r ↦ doublyDeformedEnergyCFT (a / r) (p / r) r mu lam)
      dE_dR R := by
    have hev : (fun r ↦ ttEnergyCFT (A / r) (p / r) r lam) =ᶠ[𝓝 R]
        (fun r ↦ doublyDeformedEnergyCFT (a / r) (p / r) r mu lam) := by
      filter_upwards [eventually_gt_nhds hR] with r hr
      rw [doublyDeformedEnergyCFT_def, rootTTEnergyCFT_scale hr]
    exact hburg.2.1.congr_of_eventuallyEq hev.symm
  have hmu_deriv : HasDerivAt (fun m ↦ doublyDeformedEnergyCFT (a / R) (p / R) R m lam)
      dE_dmu mu := by
    obtain ⟨hA_deriv, _⟩ := rootTTEnergyCFT_deriv_sq (mu := mu) hp
    have hD_m : HasDerivAt
        (fun m ↦ 1 + 4 * lam * rootTTEnergyCFT a p m / R ^ 2 + 4 * lam ^ 2 * p ^ 2 / R ^ 4)
        (4 * lam * A' / R ^ 2) mu := by
      have h1 : HasDerivAt (fun m ↦ 4 * lam * rootTTEnergyCFT a p m / R ^ 2)
          (4 * lam * A' / R ^ 2) mu := by
        refine (hA_deriv.const_mul (4 * lam / R ^ 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun m ↦ by ring) |>.congr_deriv ?_
        dsimp [A']
        ring
      exact (((hasDerivAt_const mu (1 : ℝ)).add h1).add_const
        (4 * lam ^ 2 * p ^ 2 / R ^ 4)).congr_of_eventuallyEq
          (Eventually.of_forall fun m ↦ rfl) |>.congr_deriv (by ring)
    have hS_m : HasDerivAt
        (fun m ↦ Real.sqrt
          (1 + 4 * lam * rootTTEnergyCFT a p m / R ^ 2 + 4 * lam ^ 2 * p ^ 2 / R ^ 4))
        ((4 * lam * A' / R ^ 2) / (2 * S)) mu := by
      refine (hD_m.sqrt hD.ne').congr_deriv ?_
      rw [hS_def]
    have hE_m := (hS_m.sub_const 1).const_mul (R / (2 * lam))
    refine hE_m.congr_of_eventuallyEq (Eventually.of_forall fun m ↦ ?_) |>.congr_deriv ?_
    · rw [doublyDeformedEnergyCFT_def, ttEnergyCFT_def, rootTTEnergyCFT_scale hR]
      ring_nf
    · dsimp [dE_dmu]
      field_simp [hR_ne, hlam, hS_ne]
      ring
  have hpde1 : dE_dmu ^ 2 -
      (1 / 4 : ℝ) * (doublyDeformedEnergyCFT (a / R) (p / R) R mu lam - R * dE_dR) ^ 2 +
      (p / R) ^ 2 = 0 := by
    have hA_sq : A' ^ 2 = A ^ 2 - p ^ 2 := (rootTTEnergyCFT_deriv_sq (mu := mu) hp).2
    have hE_val : doublyDeformedEnergyCFT (a / R) (p / R) R mu lam = (R / (2 * lam)) * (S - 1) := by
      rw [doublyDeformedEnergyCFT_def, ttEnergyCFT_def, rootTTEnergyCFT_scale hR]
      have hD_eq : 1 + 4 * lam * (A / R) / R + 4 * lam ^ 2 * (p / R) ^ 2 / R ^ 2 = D := by
        dsimp [D]; ring
      rw [hD_eq, hS_def]
    have hdiff : doublyDeformedEnergyCFT (a / R) (p / R) R mu lam - R * dE_dR =
        2 * (A + 2 * lam * p ^ 2 / R ^ 2) / (R * S) := by
      rw [hE_val]
      dsimp [dE_dR]
      field_simp [hR_ne, hlam, hS_ne]
      ring_nf
      rw [hS2]
      dsimp [D]
      field_simp [hR_ne]
      ring
    rw [hdiff]
    dsimp [dE_dmu]
    field_simp [hR_ne, hS_ne]
    rw [hA_sq, hS2]
    dsimp [D]
    field_simp [hR_ne]
    ring
  have hpde2 : dE_dlam - doublyDeformedEnergyCFT (a / R) (p / R) R mu lam * dE_dR -
      (p / R) ^ 2 / R = 0 := by
    have hE_eq :
        doublyDeformedEnergyCFT (a / R) (p / R) R mu lam = ttEnergyCFT (A / R) (p / R) R lam := by
      rw [doublyDeformedEnergyCFT_def, rootTTEnergyCFT_scale hR]
    rw [hE_eq]
    linarith [hburg.2.2]
  exact ⟨hmu_deriv, hlam_deriv, hR_deriv, hpde1, hpde2⟩

/-- Counterexample showing that the literal expression printed in eq. (1131) (which omits $1/R$
multiplying $4 \lambda E_n(R, \mu)$) violates the inviscid Burgers' equation (1137) at
$R = 2, a = 1, p = 0, \mu = 0, \lambda = 1$. -/
theorem erratum_doublyDeformedEnergyCFT_literal_counterexample :
    ∀ {dE_dlam dE_dR : ℝ},
      HasDerivAt (fun l ↦ doublyDeformedEnergyCFTSourceLiteral (1 / 2) 0 2 0 l) dE_dlam 1 →
      HasDerivAt (fun r ↦ doublyDeformedEnergyCFTSourceLiteral (1 / r) 0 r 0 1) dE_dR 2 →
      dE_dlam ≠ doublyDeformedEnergyCFTSourceLiteral (1 / 2) 0 2 0 1 * dE_dR + 0 ^ 2 / 2 := by
  intro dE_dlam dE_dR hd_lam hd_R hEq
  have hlit_lam : (fun l ↦ doublyDeformedEnergyCFTSourceLiteral (1 / 2) 0 2 0 l) =
      (fun l ↦ (1 / l) * (Real.sqrt (1 + 2 * l) - 1)) := by
    ext l
    simp only [doublyDeformedEnergyCFTSourceLiteral_def, rootTTEnergyCFT_def, Real.cosh_zero,
      Real.sinh_zero, one_mul, zero_mul, add_zero, zero_pow two_ne_zero, mul_zero]
    rw [show 1 + 4 * l * (1 / 2 : ℝ) = 1 + 2 * l by ring]
    by_cases hl : l = 0
    · simp [hl]
    · field_simp [hl]
  have hlit_R : (fun r ↦ doublyDeformedEnergyCFTSourceLiteral (1 / r) 0 r 0 1) =
      (fun r ↦ (r / 2) * (Real.sqrt (1 + 4 / r) - 1)) := by
    ext r
    simp only [doublyDeformedEnergyCFTSourceLiteral_def, rootTTEnergyCFT_def, Real.cosh_zero,
      Real.sinh_zero, one_mul, zero_mul, add_zero, zero_pow two_ne_zero, mul_zero]
    rw [show 1 + 4 * 1 * (1 / r) = 1 + 4 / r by ring, show r / (2 * 1) = r / 2 by ring]
  have hd_lam_comp : HasDerivAt (fun l ↦ (1 / l) * (Real.sqrt (1 + 2 * l) - 1))
      ((-1 : ℝ) * (Real.sqrt 3 - 1) + 1 * (2 / (2 * Real.sqrt 3))) 1 := by
    have h1 : HasDerivAt (fun l : ℝ ↦ 1 / l) (-1 : ℝ) 1 := by
      refine (hasDerivAt_inv (one_ne_zero (α := ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun l ↦ one_div l) |>.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun l : ℝ ↦ 1 + 2 * l) 2 1 := by
      refine ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (1 : ℝ)).const_mul 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun l ↦ rfl) |>.congr_deriv (by norm_num)
    have h3 : HasDerivAt (fun l : ℝ ↦ Real.sqrt (1 + 2 * l)) (2 / (2 * Real.sqrt 3)) 1 := by
      refine (h2.sqrt (by norm_num : (1 + 2 * (1 : ℝ)) ≠ 0)).congr_deriv ?_
      rw [show (1 + 2 * (1 : ℝ)) = 3 by norm_num, div_eq_mul_inv]
    refine (h1.mul (h3.sub_const 1)).congr_of_eventuallyEq (Eventually.of_forall fun l ↦ rfl)
      |>.congr_deriv ?_
    norm_num
  have hd_R_comp : HasDerivAt (fun r ↦ (r / 2) * (Real.sqrt (1 + 4 / r) - 1))
      ((1 / 2 : ℝ) * (Real.sqrt 3 - 1) + (2 / 2 : ℝ) * ((-4 / 4 : ℝ) / (2 * Real.sqrt 3))) 2 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) 2 := (hasDerivAt_id (2 : ℝ)).div_const 2
    have h2 : HasDerivAt (fun r : ℝ ↦ 1 + 4 / r) (-4 / 4 : ℝ) 2 := by
      have hi := (hasDerivAt_inv (two_ne_zero (α := ℝ))).const_mul (4 : ℝ)
      refine ((hasDerivAt_const (2 : ℝ) (1 : ℝ)).add hi).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by dsimp only [Pi.add_apply]; rw [div_eq_mul_inv])
        |>.congr_deriv (by norm_num)
    have h3 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + 4 / r))
        ((-4 / 4 : ℝ) / (2 * Real.sqrt 3)) 2 := by
      refine (h2.sqrt (by norm_num : (1 + 4 / (2 : ℝ)) ≠ 0)).congr_deriv ?_
      rw [show (1 + 4 / (2 : ℝ)) = 3 by norm_num, div_eq_mul_inv]
    refine (h1.mul (h3.sub_const 1)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ rfl)
      |>.congr_deriv ?_
    norm_num
  have hval_lam : dE_dlam = (-1 : ℝ) * (Real.sqrt 3 - 1) + 1 * (2 / (2 * Real.sqrt 3)) :=
    hd_lam.unique (by rw [hlit_lam]; exact hd_lam_comp)
  have hval_R : dE_dR =
      (1 / 2 : ℝ) * (Real.sqrt 3 - 1) + (2 / 2 : ℝ) * ((-4 / 4 : ℝ) / (2 * Real.sqrt 3)) :=
    hd_R.unique (by rw [hlit_R]; exact hd_R_comp)
  have hval_E : doublyDeformedEnergyCFTSourceLiteral (1 / 2) 0 2 0 1 = Real.sqrt 3 - 1 := by
    rw [congrFun hlit_lam 1]
    norm_num
  have hS_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hS_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hval_lam, hval_R, hval_E] at hEq
  field_simp [hS_ne] at hEq
  have hS1 : Real.sqrt 3 = 1 := by
    nlinarith [hS_sq]
  rw [hS1] at hS_sq
  norm_num at hS_sq

/-! ### 2. Cylinder Stress Tensor & Mixed Partials (`fig:cylinder`, eqs. (1180)--(1252)) -/

/-- Euclidean cylinder stress tensor in coordinates $(x, y)$ with $x \sim x + R$
(`fig:cylinder`, eq. (1180)): $T_{xx} = -\partial_R E_n$, $T_{yy} = -E_n / R$, and
$T_{xy} = T_{yx} = i P_n / R$. -/
def cylinderStressTensor (E dE_dR P R : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![ ![-(dE_dR : ℂ), Complex.I * (P : ℂ) / (R : ℂ)],
    ![Complex.I * (P : ℂ) / (R : ℂ), -((E : ℂ) / (R : ℂ))] ]

@[simp]
theorem cylinderStressTensor_def (E dE_dR P R : ℝ) :
    cylinderStressTensor E dE_dR P R =
      Matrix.of ![ ![-(dE_dR : ℂ), Complex.I * (P : ℂ) / (R : ℂ)],
        ![Complex.I * (P : ℂ) / (R : ℂ), -((E : ℂ) / (R : ℂ))] ] := by
  rfl

theorem cylinderStressTensor_isSymm (E dE_dR P R : ℝ) :
    (cylinderStressTensor E dE_dR P R).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cylinderStressTensor]

/-- Actual trace of `cylinderStressTensor`: $\mathrm{tr}(T) = -E_n/R - \partial_R E_n$, so
$2\,\mathrm{Re}(\mathrm{tr}(T)) = -\frac{2 E_n}{R} - 2 \frac{\partial E_n}{\partial R}$ (the $x_1$
expression written in eq. (1186)). -/
theorem cylinderStressTensor_trace (E dE_dR P R : ℝ) :
    (cylinderStressTensor E dE_dR P R).trace = -(((E / R + dE_dR : ℝ)) : ℂ) ∧
      2 * ((cylinderStressTensor E dE_dR P R).trace).re = -2 * E / R - 2 * dE_dR := by
  have htr : (cylinderStressTensor E dE_dR P R).trace = -(((E / R + dE_dR : ℝ)) : ℂ) := by
    simp [cylinderStressTensor, Matrix.trace, Fin.sum_univ_two]
  refine ⟨htr, ?_⟩
  rw [htr]
  simp only [Complex.neg_re, Complex.ofReal_re]
  ring

/-- Second invariant of `cylinderStressTensor` (eq. (1186)):
$\mathrm{tr}(T^2) = (\partial_R E_n)^2 + E_n^2 / R^2 - 2 P_n^2 / R^2$. -/
theorem cylinderStressTensor_sq_trace (E dE_dR P R : ℝ) :
    (cylinderStressTensor E dE_dR P R * cylinderStressTensor E dE_dR P R).trace =
        (((dE_dR ^ 2 + E ^ 2 / R ^ 2 - 2 * P ^ 2 / R ^ 2 : ℝ)) : ℂ) ∧
      ((cylinderStressTensor E dE_dR P R * cylinderStressTensor E dE_dR P R).trace).re =
        dE_dR ^ 2 + E ^ 2 / R ^ 2 - 2 * P ^ 2 / R ^ 2 := by
  have hsq : (cylinderStressTensor E dE_dR P R * cylinderStressTensor E dE_dR P R).trace =
      (((dE_dR ^ 2 + E ^ 2 / R ^ 2 - 2 * P ^ 2 / R ^ 2 : ℝ)) : ℂ) := by
    simp only [cylinderStressTensor, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (2 * (P : ℂ) ^ 2 / (R : ℂ) ^ 2) * hI
  refine ⟨hsq, ?_⟩
  rw [hsq]
  simp only [Complex.ofReal_re]

/-- Rescaled cylinder invariant $\tilde{x}_1 = E_n + R \frac{\partial E_n}{\partial R}$
(eq. (1205)). -/
def x1Tilde (E dE_dR R : ℝ) : ℝ := E + R * dE_dR

@[simp]
theorem x1Tilde_def (E dE_dR R : ℝ) : x1Tilde E dE_dR R = E + R * dE_dR := by rfl

/-- Rescaled cylinder invariant
$\tilde{x}_2 = R^2 \left(\frac{\partial E_n}{\partial R}\right)^2 + E_n^2 - \frac{2 p_n^2}{R^2}$
(eq. (1205); the printed exponent $\partial R^2$ in eq. (1205) is a benign typo for
$\partial R$). -/
def x2Tilde (E dE_dR p R : ℝ) : ℝ := R ^ 2 * dE_dR ^ 2 + E ^ 2 - 2 * p ^ 2 / R ^ 2

@[simp]
theorem x2Tilde_def (E dE_dR p R : ℝ) :
    x2Tilde E dE_dR p R = R ^ 2 * dE_dR ^ 2 + E ^ 2 - 2 * p ^ 2 / R ^ 2 := by rfl

/-- Exact correspondence between `(x1Tilde, x2Tilde)` and the Euclidean cylinder stress invariants
(eqs. (1186)--(1205)), and the resulting root-$T\overline{T}$ integrand identity. -/
theorem x1Tilde_x2Tilde_cylinder_rel (E dE_dR p R : ℝ) (hR : R ≠ 0) :
    let T := cylinderStressTensor E dE_dR (p / R) R
    x1Tilde E dE_dR R = -(R / 2) * (2 * (T.trace).re) ∧
      x2Tilde E dE_dR p R = R ^ 2 * ((T * T).trace).re ∧
      Real.sqrt ((1 / 2 : ℝ) * x2Tilde E dE_dR p R - (1 / 4 : ℝ) * (x1Tilde E dE_dR R) ^ 2) =
        Real.sqrt ((1 / 4 : ℝ) * (E - R * dE_dR) ^ 2 - (p / R) ^ 2) := by
  intro T
  have htr := (cylinderStressTensor_trace E dE_dR (p / R) R).2
  have hsq := (cylinderStressTensor_sq_trace E dE_dR (p / R) R).2
  refine ⟨?_, ?_, ?_⟩
  · rw [x1Tilde_def, htr]
    field_simp [hR]
    ring
  · rw [x2Tilde_def, hsq]
    field_simp [hR]
  · congr 1
    rw [x1Tilde_def, x2Tilde_def]
    field_simp [hR]
    ring

/-- First partial derivative $\partial_R E$ on `(R, lam, mu) : ℝ × ℝ × ℝ`. -/
def cylPartialR (E : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ E q (1, 0, 0)

/-- First partial derivative $\partial_\lambda E$ on `(R, lam, mu) : ℝ × ℝ × ℝ`. -/
def cylPartialLam (E : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ E q (0, 1, 0)

/-- First partial derivative $\partial_\mu E$ on `(R, lam, mu) : ℝ × ℝ × ℝ`. -/
def cylPartialMu (E : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ E q (0, 0, 1)

/-- Second radial derivative $\partial_R^2 E$ on `(R, lam, mu) : ℝ × ℝ × ℝ`. -/
def cylPartialRR (E : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ (cylPartialR E) q (1, 0, 0)

@[simp]
theorem cylPartialR_def (E : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    cylPartialR E q = fderiv ℝ E q (1, 0, 0) := by rfl

@[simp]
theorem cylPartialLam_def (E : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    cylPartialLam E q = fderiv ℝ E q (0, 1, 0) := by rfl

@[simp]
theorem cylPartialMu_def (E : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    cylPartialMu E q = fderiv ℝ E q (0, 0, 1) := by rfl

@[simp]
theorem cylPartialRR_def (E : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    cylPartialRR E q = fderiv ℝ (cylPartialR E) q (1, 0, 0) := by rfl

private theorem fderiv_partial_apply {E : ℝ × ℝ × ℝ → ℝ} {q0 v w : ℝ × ℝ × ℝ}
    (hE : ContDiffAt ℝ 2 E q0) :
    fderiv ℝ (fun x ↦ fderiv ℝ E x v) q0 w = fderiv ℝ (fderiv ℝ E) q0 w v := by
  have hDF : DifferentiableAt ℝ (fderiv ℝ E) q0 :=
    (hE.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun x ↦ fderiv ℝ E x v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ E) q0)) q0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q0 hDF.hasFDerivAt
  simpa using congrArg (fun L ↦ L w) hcomp.fderiv

private theorem fderiv_partial_comm {E : ℝ × ℝ × ℝ → ℝ} {q0 v w : ℝ × ℝ × ℝ}
    (hE : ContDiffAt ℝ 2 E q0) :
    fderiv ℝ (fun x ↦ fderiv ℝ E x v) q0 w = fderiv ℝ (fun x ↦ fderiv ℝ E x w) q0 v := by
  rw [fderiv_partial_apply hE, fderiv_partial_apply hE, (hE.isSymmSndFDerivAt (by simp)).eq]

private theorem hasFDerivAt_coordR (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) |>.hasFDerivAt

private theorem hasFDerivAt_x1TildeFun {E : ℝ × ℝ × ℝ → ℝ} {q0 : ℝ × ℝ × ℝ}
    (hE : ContDiffAt ℝ 2 E q0) :
    let DE := fderiv ℝ E q0
    let DER := fderiv ℝ (cylPartialR E) q0
    HasFDerivAt (fun q ↦ x1Tilde (E q) (cylPartialR E q) q.1)
      (DE + q0.1 • DER + cylPartialR E q0 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q0 := by
  intro DE DER
  have hE1 : HasFDerivAt E DE q0 := (hE.differentiableAt (by simp)).hasFDerivAt
  have hDF : DifferentiableAt ℝ (fderiv ℝ E) q0 :=
    (hE.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hER : HasFDerivAt (cylPartialR E) DER q0 :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0, 0) : ℝ × ℝ × ℝ)).hasFDerivAt.comp q0
      hDF.hasFDerivAt).differentiableAt.hasFDerivAt
  have hmul := (hasFDerivAt_coordR q0).mul hER
  refine (hE1.add hmul).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
    |>.congr_fderiv ?_
  · rw [x1Tilde_def]; rfl
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [add_assoc]

private theorem hasFDerivAt_x2TildeFun {E : ℝ × ℝ × ℝ → ℝ} {p : ℝ} {q0 : ℝ × ℝ × ℝ}
    (hE : ContDiffAt ℝ 2 E q0) (hR : q0.1 ≠ 0) :
    let DE := fderiv ℝ E q0
    let DER := fderiv ℝ (cylPartialR E) q0
    let Dinv : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (-((q0.1 ^ 2) ^ 2)⁻¹ * (2 * q0.1)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    HasFDerivAt (fun q ↦ x2Tilde (E q) (cylPartialR E q) p q.1)
      ((q0.1 ^ 2) • ((2 * cylPartialR E q0) • DER) +
        (cylPartialR E q0 ^ 2) • ((2 * q0.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
        (2 * E q0) • DE - (2 * p ^ 2) • Dinv) q0 := by
  intro DE DER Dinv
  have hE1 : HasFDerivAt E DE q0 := (hE.differentiableAt (by simp)).hasFDerivAt
  have hDF : DifferentiableAt ℝ (fderiv ℝ E) q0 :=
    (hE.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hER : HasFDerivAt (cylPartialR E) DER q0 :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0, 0) : ℝ × ℝ × ℝ)).hasFDerivAt.comp q0
      hDF.hasFDerivAt).differentiableAt.hasFDerivAt
  have hr2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * q0.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q0 := by
    simpa [pow_one, nsmul_eq_mul] using (hasFDerivAt_coordR q0).pow 2
  have hER2 : HasFDerivAt (fun q ↦ cylPartialR E q ^ 2)
      ((2 * cylPartialR E q0) • DER) q0 := by
    simpa [pow_one, nsmul_eq_mul] using hER.pow 2
  have hE2 : HasFDerivAt (fun q ↦ E q ^ 2) ((2 * E q0) • DE) q0 := by
    simpa [pow_one, nsmul_eq_mul] using hE1.pow 2
  have hr2_inv : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (q.1 ^ 2)⁻¹) Dinv q0 := by
    have hi := (hasDerivAt_inv (pow_ne_zero 2 hR)).comp_hasFDerivAt q0 hr2
    refine hi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    dsimp [Dinv]
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have hterm1 := hr2.mul hER2
  have hterm3 := hr2_inv.const_mul (2 * p ^ 2)
  refine ((hterm1.add hE2).sub hterm3).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
    |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  · rw [x2Tilde_def, div_eq_mul_inv]; rfl
  · simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]

/-- Eq. (1219): differentiating $\partial_\mu E_n = f(\tilde{x}_1, \tilde{x}_2)$
with respect to $R$. -/
theorem d2_mu_R {E : ℝ × ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p df1 df2 : ℝ} {q0 : ℝ × ℝ × ℝ}
    (hR : q0.1 ≠ 0) (hE : ContDiffAt ℝ 2 E q0)
    (hf : HasFDerivAt f
      (df1 • ContinuousLinearMap.fst ℝ ℝ ℝ + df2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x1Tilde (E q0) (cylPartialR E q0) q0.1,
        x2Tilde (E q0) (cylPartialR E q0) p q0.1))
    (h_mu : ∀ᶠ q in 𝓝 q0,
      cylPartialMu E q = f (x1Tilde (E q) (cylPartialR E q) q.1,
        x2Tilde (E q) (cylPartialR E q) p q.1)) :
    let R := q0.1
    let En := E q0
    let ER := cylPartialR E q0
    let ERR := cylPartialRR E q0
    fderiv ℝ (cylPartialMu E) q0 (1, 0, 0) =
      df1 * (2 * ER + R * ERR) +
        (2 / R ^ 3) * df2 * (2 * p ^ 2 + R ^ 3 * ER * (En + R * ER + R ^ 2 * ERR)) := by
  have hx1 := hasFDerivAt_x1TildeFun hE
  have hx2 := hasFDerivAt_x2TildeFun (p := p) hE hR
  have hcomp := (hf.comp q0 (hx1.prodMk hx2)).congr_of_eventuallyEq h_mu
  have hval := congrArg (fun (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) ↦ L ((1, 0, 0) : ℝ × ℝ × ℝ)) hcomp.fderiv
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul] at hval
  rw [hval]
  dsimp only
  simp only [cylPartialR_def, cylPartialRR_def]
  field_simp [hR]
  ring

/-- Eq. (1225): differentiating $\partial_\lambda E_n = E_n \partial_R E_n + p_n^2 / R^3$
with respect to $R$. -/
theorem d2_lam_R {E : ℝ × ℝ × ℝ → ℝ} {p : ℝ} {q0 : ℝ × ℝ × ℝ}
    (hR : q0.1 ≠ 0) (hE : ContDiffAt ℝ 2 E q0)
    (h_lam : ∀ᶠ q in 𝓝 q0, cylPartialLam E q = E q * cylPartialR E q + p ^ 2 / q.1 ^ 3) :
    fderiv ℝ (cylPartialLam E) q0 (1, 0, 0) =
      E q0 * cylPartialRR E q0 + cylPartialR E q0 ^ 2 - 3 * p ^ 2 / q0.1 ^ 4 := by
  have hE1 : HasFDerivAt E (fderiv ℝ E q0) q0 := (hE.differentiableAt (by simp)).hasFDerivAt
  have hDF : DifferentiableAt ℝ (fderiv ℝ E) q0 :=
    (hE.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hER : HasFDerivAt (cylPartialR E) (fderiv ℝ (cylPartialR E) q0) q0 :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0, 0) : ℝ × ℝ × ℝ)).hasFDerivAt.comp q0
      hDF.hasFDerivAt).differentiableAt.hasFDerivAt
  have hr3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 3)
      ((3 * q0.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q0 := by
    simpa [nsmul_eq_mul] using (hasFDerivAt_coordR q0).pow 3
  have hr3_inv : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (q.1 ^ 3)⁻¹)
      ((-((q0.1 ^ 3) ^ 2)⁻¹ * (3 * q0.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q0 := by
    have hi := (hasDerivAt_inv (pow_ne_zero 3 hR)).comp_hasFDerivAt q0 hr3
    refine hi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have htot : HasFDerivAt (cylPartialLam E) _ q0 :=
    ((hE1.mul hER).add (hr3_inv.const_mul (p ^ 2))).congr_of_eventuallyEq
      (h_lam.mono fun q hq ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply]; rw [hq, div_eq_mul_inv])
  have hval := congrArg (fun (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) ↦ L ((1, 0, 0) : ℝ × ℝ × ℝ)) htot.fderiv
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul] at hval
  rw [hval]
  simp only [cylPartialR_def, cylPartialRR_def]
  field_simp [hR]
  ring

/-- Eq. (1231): computing $\partial_\mu \partial_\lambda E_n$ by
differentiating the $\lambda$-flow equation with respect to $\mu$ and substituting `d2_mu_R`. -/
theorem lambda_then_mu {E : ℝ × ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p df1 df2 : ℝ} {q0 : ℝ × ℝ × ℝ}
    (hR : q0.1 ≠ 0) (hE : ContDiffAt ℝ 2 E q0)
    (hf : HasFDerivAt f
      (df1 • ContinuousLinearMap.fst ℝ ℝ ℝ + df2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x1Tilde (E q0) (cylPartialR E q0) q0.1,
        x2Tilde (E q0) (cylPartialR E q0) p q0.1))
    (h_mu : ∀ᶠ q in 𝓝 q0,
      cylPartialMu E q = f (x1Tilde (E q) (cylPartialR E q) q.1,
        x2Tilde (E q) (cylPartialR E q) p q.1))
    (h_lam : ∀ᶠ q in 𝓝 q0, cylPartialLam E q = E q * cylPartialR E q + p ^ 2 / q.1 ^ 3) :
    let R := q0.1
    let En := E q0
    let ER := cylPartialR E q0
    let ERR := cylPartialRR E q0
    fderiv ℝ (cylPartialLam E) q0 (0, 0, 1) =
      f (x1Tilde En ER R, x2Tilde En ER p R) * ER +
        En * df1 * (2 * ER + R * ERR) +
        (2 * En / R ^ 3) * df2 * (2 * p ^ 2 + R ^ 3 * ER * (En + R * ER + R ^ 2 * ERR)) := by
  have hE1 : HasFDerivAt E (fderiv ℝ E q0) q0 := (hE.differentiableAt (by simp)).hasFDerivAt
  have hDF : DifferentiableAt ℝ (fderiv ℝ E) q0 :=
    (hE.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hER : HasFDerivAt (cylPartialR E) (fderiv ℝ (cylPartialR E) q0) q0 :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0, 0) : ℝ × ℝ × ℝ)).hasFDerivAt.comp q0
      hDF.hasFDerivAt).differentiableAt.hasFDerivAt
  have hr3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 3)
      ((3 * q0.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q0 := by
    simpa [nsmul_eq_mul] using (hasFDerivAt_coordR q0).pow 3
  have hr3_inv : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (q.1 ^ 3)⁻¹)
      ((-((q0.1 ^ 3) ^ 2)⁻¹ * (3 * q0.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q0 := by
    have hi := (hasDerivAt_inv (pow_ne_zero 3 hR)).comp_hasFDerivAt q0 hr3
    refine hi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have htot : HasFDerivAt (cylPartialLam E) _ q0 :=
    ((hE1.mul hER).add (hr3_inv.const_mul (p ^ 2))).congr_of_eventuallyEq
      (h_lam.mono fun q hq ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply]; rw [hq, div_eq_mul_inv])
  have hval := congrArg (fun (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) ↦ L ((0, 0, 1) : ℝ × ℝ × ℝ)) htot.fderiv
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_zero,
    add_zero] at hval
  have hsymm : fderiv ℝ (cylPartialR E) q0 (0, 0, 1) = fderiv ℝ (cylPartialMu E) q0 (1, 0, 0) :=
    fderiv_partial_comm hE
  have hd2 := d2_mu_R hR hE hf h_mu
  have hmu0 : fderiv ℝ E q0 (0, 0, 1) =
      f (x1Tilde (E q0) (cylPartialR E q0) q0.1, x2Tilde (E q0) (cylPartialR E q0) p q0.1) := by
    simpa [cylPartialMu_def] using h_mu.self_of_nhds
  rw [hval, hsymm, hd2, hmu0]
  dsimp only
  ring

/-- Eq. (1238): computing $\partial_\lambda \partial_\mu E_n$ by
differentiating the $\mu$-flow equation with respect to $\lambda$ and substituting `d2_lam_R`.
(Note that the printed coefficient $R^4 \partial^2 E_n / \partial R^2$ in eq. (1238) omits a
factor of $E_n$, which cancels in eq. (1245).) -/
theorem mu_then_lambda {E : ℝ × ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p df1 df2 : ℝ} {q0 : ℝ × ℝ × ℝ}
    (hR : q0.1 ≠ 0) (hE : ContDiffAt ℝ 2 E q0)
    (hf : HasFDerivAt f
      (df1 • ContinuousLinearMap.fst ℝ ℝ ℝ + df2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x1Tilde (E q0) (cylPartialR E q0) q0.1,
        x2Tilde (E q0) (cylPartialR E q0) p q0.1))
    (h_mu : ∀ᶠ q in 𝓝 q0,
      cylPartialMu E q = f (x1Tilde (E q) (cylPartialR E q) q.1,
        x2Tilde (E q) (cylPartialR E q) p q.1))
    (h_lam : ∀ᶠ q in 𝓝 q0, cylPartialLam E q = E q * cylPartialR E q + p ^ 2 / q.1 ^ 3) :
    let R := q0.1
    let En := E q0
    let ER := cylPartialR E q0
    let ERR := cylPartialRR E q0
    fderiv ℝ (cylPartialMu E) q0 (0, 1, 0) =
      (1 / R ^ 3) * df1 * (-2 * p ^ 2 + R ^ 4 * ER ^ 2 + R ^ 3 * En * ER + R ^ 4 * En * ERR) +
        df2 * (2 * En * (p ^ 2 / R ^ 3 + En * ER) +
          (2 / R ^ 2) * ER * (-3 * p ^ 2 + R ^ 4 * ER ^ 2 + R ^ 4 * En * ERR)) := by
  have hx1 := hasFDerivAt_x1TildeFun hE
  have hx2 := hasFDerivAt_x2TildeFun (p := p) hE hR
  have hcomp := (hf.comp q0 (hx1.prodMk hx2)).congr_of_eventuallyEq h_mu
  have hval := congrArg (fun (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) ↦ L ((0, 1, 0) : ℝ × ℝ × ℝ)) hcomp.fderiv
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_zero, sub_zero, add_zero] at hval
  have hsymm : fderiv ℝ (cylPartialR E) q0 (0, 1, 0) = fderiv ℝ (cylPartialLam E) q0 (1, 0, 0) :=
    fderiv_partial_comm hE
  have hd2 := d2_lam_R hR hE h_lam
  have hlam0 : fderiv ℝ E q0 (0, 1, 0) = E q0 * cylPartialR E q0 + p ^ 2 / q0.1 ^ 3 := by
    simpa [cylPartialLam_def] using h_lam.self_of_nhds
  rw [hval, hsymm, hd2, hlam0]
  field_simp [hR]
  ring

/-- Eq. (1245): equating `lambda_then_mu` and `mu_then_lambda` via
Clairaut's symmetry of mixed second partial derivatives yields the compatibility PDE for $f$. -/
theorem mixed_partials_eq_1245 {E : ℝ × ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p df1 df2 : ℝ}
    {q0 : ℝ × ℝ × ℝ} (hR : q0.1 ≠ 0) (hE : ContDiffAt ℝ 2 E q0)
    (hf : HasFDerivAt f
      (df1 • ContinuousLinearMap.fst ℝ ℝ ℝ + df2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x1Tilde (E q0) (cylPartialR E q0) q0.1,
        x2Tilde (E q0) (cylPartialR E q0) p q0.1))
    (h_mu : ∀ᶠ q in 𝓝 q0,
      cylPartialMu E q = f (x1Tilde (E q) (cylPartialR E q) q.1,
        x2Tilde (E q) (cylPartialR E q) p q.1))
    (h_lam : ∀ᶠ q in 𝓝 q0, cylPartialLam E q = E q * cylPartialR E q + p ^ 2 / q.1 ^ 3) :
    let x1t := x1Tilde (E q0) (cylPartialR E q0) q0.1
    let x2t := x2Tilde (E q0) (cylPartialR E q0) p q0.1
    x1t * f (x1t, x2t) + x1t ^ 3 * df2 - 3 * x1t * x2t * df2 - x2t * df1 +
      E q0 * (x1t * df1 + 2 * x2t * df2 - f (x1t, x2t)) = 0 := by
  intro x1t x2t
  have h1 := lambda_then_mu hR hE hf h_mu h_lam
  have h2 := mu_then_lambda hR hE hf h_mu h_lam
  have hsymm : fderiv ℝ (cylPartialLam E) q0 (0, 0, 1) =
      fderiv ℝ (cylPartialMu E) q0 (0, 1, 0) := fderiv_partial_comm hE
  have hdiff : q0.1 * (fderiv ℝ (cylPartialLam E) q0 (0, 0, 1) -
      fderiv ℝ (cylPartialMu E) q0 (0, 1, 0)) = 0 := by rw [hsymm, sub_self, mul_zero]
  dsimp only at h1 h2
  dsimp [x1t, x2t]
  generalize f (x1Tilde (E q0) (cylPartialR E q0) q0.1,
    x2Tilde (E q0) (cylPartialR E q0) p q0.1) = F at h1 ⊢
  rw [h1, h2] at hdiff
  rw [x1Tilde_def, x2Tilde_def]
  field_simp [hR] at hdiff ⊢
  linear_combination hdiff

/-- Eqs. (1251)--(1252): because $f(\tilde{x}_1, \tilde{x}_2)$ does
not depend on $E_n$ directly, realizing eq. (1245) at two distinct values $E_1 \ne E_2$ for the
same $(\tilde{x}_1, \tilde{x}_2)$ forces the $E_n$-dependent and $E_n$-independent parts to
vanish separately. -/
theorem mixed_partials_split_eqs {E1 E2 : ℝ × ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {p1 p2 df1 df2 x1t x2t : ℝ} {q1 q2 : ℝ × ℝ × ℝ}
    (hR1 : q1.1 ≠ 0) (hR2 : q2.1 ≠ 0)
    (hE1 : ContDiffAt ℝ 2 E1 q1) (hE2 : ContDiffAt ℝ 2 E2 q2)
    (hx1 : x1Tilde (E1 q1) (cylPartialR E1 q1) q1.1 = x1t ∧
      x2Tilde (E1 q1) (cylPartialR E1 q1) p1 q1.1 = x2t)
    (hx2 : x1Tilde (E2 q2) (cylPartialR E2 q2) q2.1 = x1t ∧
      x2Tilde (E2 q2) (cylPartialR E2 q2) p2 q2.1 = x2t)
    (hf : HasFDerivAt f
      (df1 • ContinuousLinearMap.fst ℝ ℝ ℝ + df2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (x1t, x2t))
    (h_mu1 : ∀ᶠ q in 𝓝 q1,
      cylPartialMu E1 q = f (x1Tilde (E1 q) (cylPartialR E1 q) q.1,
        x2Tilde (E1 q) (cylPartialR E1 q) p1 q.1))
    (h_mu2 : ∀ᶠ q in 𝓝 q2,
      cylPartialMu E2 q = f (x1Tilde (E2 q) (cylPartialR E2 q) q.1,
        x2Tilde (E2 q) (cylPartialR E2 q) p2 q.1))
    (h_lam1 : ∀ᶠ q in 𝓝 q1, cylPartialLam E1 q = E1 q * cylPartialR E1 q + p1 ^ 2 / q.1 ^ 3)
    (h_lam2 : ∀ᶠ q in 𝓝 q2, cylPartialLam E2 q = E2 q * cylPartialR E2 q + p2 ^ 2 / q.1 ^ 3)
    (hne : E1 q1 ≠ E2 q2) :
    x1t * df1 + 2 * x2t * df2 - f (x1t, x2t) = 0 ∧
      x1t * f (x1t, x2t) + x1t ^ 3 * df2 - 3 * x1t * x2t * df2 - x2t * df1 = 0 := by
  have hm1 := mixed_partials_eq_1245 hR1 hE1 (by simpa only [hx1.1, hx1.2] using hf) h_mu1 h_lam1
  have hm2 := mixed_partials_eq_1245 hR2 hE2 (by simpa only [hx2.1, hx2.2] using hf) h_mu2 h_lam2
  rw [hx1.1, hx1.2] at hm1
  rw [hx2.1, hx2.2] at hm2
  have hsub : (E1 q1 - E2 q2) * (x1t * df1 + 2 * x2t * df2 - f (x1t, x2t)) = 0 := by
    linear_combination hm1 - hm2
  have hB : x1t * df1 + 2 * x2t * df2 - f (x1t, x2t) = 0 :=
    (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hA : x1t * f (x1t, x2t) + x1t ^ 3 * df2 - 3 * x1t * x2t * df2 - x2t * df1 = 0 := by
    linear_combination hm1 - E1 q1 * hB
  exact ⟨hB, hA⟩

/-! ### 3. Uniqueness PDE Solution and Recovery of Root-$T\overline{T}$ (eqs. (1255)--(1297)) -/

private theorem const_on_Ioo {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ t ∈ Set.Ioo a b, HasDerivAt φ 0 t) {x y : ℝ}
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) : φ x = φ y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hφ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hφ t ht).deriv) hx hy

private theorem const_on_Ioi' {φ : ℝ → ℝ} {a : ℝ}
    (hφ : ∀ t ∈ Set.Ioi a, HasDerivAt φ 0 t) {x y : ℝ}
    (hx : x ∈ Set.Ioi a) (hy : y ∈ Set.Ioi a) : φ x = φ y :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht ↦ (hφ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hφ t ht).deriv) hx hy

/-- Weighted Euler reduction (eq. (1258)) on $\{x_1 > 0\}$ using
`euler_weighted_homogeneous_pos_x1`. -/
theorem uniqueness_pde_euler_reduction {f f1 f2 : ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, 0 < p.1 →
      HasFDerivAt f
        (f1 p • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hpde1 : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 * f1 p + 2 * p.2 * f2 p - f p = 0) :
    let g : ℝ → ℝ := fun X ↦ f (1, X)
    ∀ x1 x2 : ℝ, 0 < x1 → f (x1, x2) = x1 * g (x2 / x1 ^ 2) := by
  intro g x1 x2 hx1
  exact euler_weighted_homogeneous_pos_x1 hx1
    (fun t ht ↦ hf (t * x1, t ^ 2 * x2) (mul_pos ht hx1))
    (fun t ht ↦ sub_eq_zero.mp (hpde1 (t * x1, t ^ 2 * x2) (mul_pos ht hx1)))

/-- Weighted Euler reduction on the physical cone $\{x_1 > 0,\; x_1^2 < 2 x_2\}$, which avoids
requiring differentiability along the singular locus $2 x_2 = x_1^2$ of $\sqrt{2 x_2 - x_1^2}$. -/
theorem uniqueness_pde_euler_reduction_on_domain {f f1 f2 : ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
      HasFDerivAt f
        (f1 p • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hpde1 : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
      p.1 * f1 p + 2 * p.2 * f2 p - f p = 0) :
    let g : ℝ → ℝ := fun X ↦ f (1, X)
    ∀ x1 x2 : ℝ, 0 < x1 → x1 ^ 2 < 2 * x2 → f (x1, x2) = x1 * g (x2 / x1 ^ 2) := by
  intro g x1 x2 hx1 hx12
  let φ : ℝ → ℝ := fun t ↦ f (t * x1, t ^ 2 * x2) / t
  have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ 0 t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have htx1 : 0 < t * x1 := mul_pos ht_pos hx1
    have htx12 : (t * x1) ^ 2 < 2 * (t ^ 2 * x2) := by
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      calc
        (t * x1) ^ 2 = t ^ 2 * x1 ^ 2 := by ring
        _ < t ^ 2 * (2 * x2) := mul_lt_mul_of_pos_left hx12 ht2
        _ = 2 * (t ^ 2 * x2) := by ring
    let p : ℝ × ℝ := (t * x1, t ^ 2 * x2)
    have hray : HasDerivAt (fun s : ℝ ↦ (s * x1, s ^ 2 * x2)) (x1, 2 * t * x2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * x1) x1 t := by
        simpa using (hasDerivAt_id t).mul_const x1
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * x2) (2 * t * x2) t := by
        simpa [pow_one, mul_assoc] using (hasDerivAt_pow 2 t).mul_const x2
      exact h1.prodMk h2
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (s * x1, s ^ 2 * x2))
        (x1 * f1 p + 2 * t * x2 * f2 p) t := by
      have hc := (hf p htx1 htx12).comp_hasDerivAt t hray
      refine hc.congr_deriv ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, p]
      ring
    have hdiv := hcomp.div (hasDerivAt_id t) ht_pos.ne'
    refine hdiv.congr_deriv ?_
    have hpde_p := sub_eq_zero.mp (hpde1 p htx1 htx12)
    dsimp [p] at hpde_p
    rw [id_eq]
    have hnum : (x1 * f1 p + 2 * t * x2 * f2 p) * t - f (t * x1, t ^ 2 * x2) * 1 =
        (t * x1 * f1 p + 2 * (t ^ 2 * x2) * f2 p) - f p := by
      dsimp [p]; ring
    rw [hnum, hpde_p, sub_self, zero_div]
  have heq := const_on_Ioi' hφ_deriv one_pos (one_div_pos.mpr hx1)
  dsimp [φ] at heq
  have h1 : (1 / x1) * x1 = 1 := one_div_mul_cancel hx1.ne'
  have h2 : (1 / x1) ^ 2 * x2 = x2 / x1 ^ 2 := by ring
  rw [one_mul, one_pow, one_mul, div_one, h1, h2] at heq
  rw [heq, div_eq_mul_inv, inv_div, div_one, mul_comm]

/-- Eq. (1264): substituting $f(\tilde{x}_1, \tilde{x}_2) = \tilde{x}_1 g(\tilde{x}_2 /
\tilde{x}_1^2)$ into the second PDE (1252) yields $(X - 1)(g(X) + (1 - 2 X) g'(X)) = 0$ for
$g(X) = f(1, X)$. -/
theorem uniqueness_pde_g_ode {f f1 f2 : ℝ × ℝ → ℝ} {X : ℝ}
    (hf : HasFDerivAt f
      (f1 (1, X) • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 (1, X) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (1, X))
    (hpde1 : 1 * f1 (1, X) + 2 * X * f2 (1, X) - f (1, X) = 0)
    (hpde2 : 1 * f (1, X) + 1 ^ 3 * f2 (1, X) - 3 * 1 * X * f2 (1, X) - X * f1 (1, X) = 0) :
    let g : ℝ → ℝ := fun u ↦ f (1, u)
    let g' : ℝ → ℝ := fun u ↦ f2 (1, u)
    HasDerivAt g (g' X) X ∧ (X - 1) * (g X + (1 - 2 * X) * g' X) = 0 := by
  intro g g'
  have h_inc := (hasDerivAt_const X (1 : ℝ)).prodMk (hasDerivAt_id X)
  have hcomp : HasDerivAt g (g' X) X := by
    have hc := hf.comp_hasDerivAt X h_inc
    refine hc.congr_deriv ?_
    simp [g']
  have hode : (X - 1) * (g X + (1 - 2 * X) * g' X) = 0 := by
    dsimp [g, g']
    have hf1 : f1 (1, X) = f (1, X) - 2 * X * f2 (1, X) := by linarith
    rw [hf1] at hpde2
    linarith [hpde2]
  exact ⟨hcomp, hode⟩

/-- Eq. (1270): the degenerate branch $X = \tilde{x}_2 / \tilde{x}_1^2 = 1$ holds if and only if
$x_2 = \frac{1}{4} x_1^2$ (with $x_1 = -\frac{2 E_n}{R} - 2 \partial_R E_n$, i.e.,
$\mathrm{tr}(T^2) = (\mathrm{tr}(T))^2$ for the Euclidean cylinder stress tensor). -/
theorem cylinder_X_eq_one_iff (E dE_dR p R : ℝ) (hR : R ≠ 0) (hx1 : x1Tilde E dE_dR R ≠ 0) :
    let T := cylinderStressTensor E dE_dR (p / R) R
    let x1_1186 := -2 * E / R - 2 * dE_dR
    let x2 := ((T * T).trace).re
    x2Tilde E dE_dR p R / (x1Tilde E dE_dR R) ^ 2 = 1 ↔ x2 = (1 / 4 : ℝ) * x1_1186 ^ 2 := by
  intro T x1_1186 x2
  have hsq : x2 = dE_dR ^ 2 + E ^ 2 / R ^ 2 - 2 * (p / R) ^ 2 / R ^ 2 :=
    (cylinderStressTensor_sq_trace E dE_dR (p / R) R).2
  have hx1_sq : (x1Tilde E dE_dR R) ^ 2 ≠ 0 := pow_ne_zero 2 hx1
  rw [div_eq_one_iff_eq hx1_sq, x1Tilde_def, x2Tilde_def, hsq]
  dsimp [x1_1186]
  constructor
  · intro h
    field_simp [hR] at h ⊢
    linarith
  · intro h
    field_simp [hR] at h ⊢
    linarith

/-- Eq. (1276): away from the degenerate branch $X = 1$, solving
$(X - 1)(g(X) + (1 - 2 X) g'(X)) = 0$ on $(1/2, \infty)$ forces
$g(X) = g(1) \sqrt{2 X - 1}$ for every $X > 1/2$. -/
theorem uniqueness_pde_solve_g {g g' : ℝ → ℝ}
    (hg : ∀ X : ℝ, 1 / 2 < X → HasDerivAt g (g' X) X)
    (hode : ∀ X : ℝ, 1 / 2 < X → (X - 1) * (g X + (1 - 2 * X) * g' X) = 0) :
    ∀ X : ℝ, 1 / 2 < X → g X = g 1 * Real.sqrt (2 * X - 1) := by
  let φ : ℝ → ℝ := fun X ↦ g X / Real.sqrt (2 * X - 1)
  have hφ_deriv : ∀ X : ℝ, 1 / 2 < X → X ≠ 1 → HasDerivAt φ 0 X := by
    intro X hX hX1
    have hpos : 0 < 2 * X - 1 := by linarith
    have hS_pos : 0 < Real.sqrt (2 * X - 1) := Real.sqrt_pos.mpr hpos
    have hS_ne : Real.sqrt (2 * X - 1) ≠ 0 := hS_pos.ne'
    have hS2 : Real.sqrt (2 * X - 1) ^ 2 = 2 * X - 1 := Real.sq_sqrt hpos.le
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 X := by
      have h2 := ((hasDerivAt_id X).const_mul 2).congr_deriv (mul_one 2)
      exact h2.sub_const 1
    have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (2 * u - 1))
        (2 / (2 * Real.sqrt (2 * X - 1))) X := by
      refine (hlin.sqrt hpos.ne').congr_deriv ?_
      rw [div_eq_mul_inv]
    have hdiv := (hg X hX).div hsqrt hS_ne
    refine hdiv.congr_deriv ?_
    have hlin_ode : g X + (1 - 2 * X) * g' X = 0 :=
      (mul_eq_zero.mp (hode X hX)).resolve_left (sub_ne_zero.mpr hX1)
    field_simp [hS_ne]
    ring_nf
    rw [show (-1 + X * 2) = 2 * X - 1 by ring, hS2]
    linear_combination -hlin_ode
  have hconst_lo : ∀ X ∈ Set.Ioo (1 / 2 : ℝ) 1, φ X = φ (3 / 4) := by
    intro X hX
    exact const_on_Ioo (fun t ht ↦ hφ_deriv t ht.1 ht.2.ne) hX ⟨by norm_num, by norm_num⟩
  have hconst_hi : ∀ X ∈ Set.Ioi (1 : ℝ), φ X = φ 2 := by
    intro X hX
    exact const_on_Ioi' (fun t ht ↦
      hφ_deriv t (by linarith [show (1 : ℝ) < t from ht]) (ne_of_gt ht)) hX (by norm_num)
  have hcont : ContinuousAt φ 1 := by
    have hg1 : ContinuousAt g 1 := (hg 1 (by norm_num)).continuousAt
    have hS1 : ContinuousAt (fun u : ℝ ↦ Real.sqrt (2 * u - 1)) 1 :=
      ContinuousAt.sqrt (by fun_prop)
    exact hg1.div hS1 (by norm_num)
  have hlim_lo : Tendsto φ (𝓝[<] 1) (𝓝 (φ 1)) := hcont.continuousWithinAt
  have hlim_lo_const : Tendsto φ (𝓝[<] 1) (𝓝 (φ (3 / 4))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with X hX
    exact (hconst_lo X hX).symm
  have hφ_lo : φ (3 / 4) = φ 1 := tendsto_nhds_unique hlim_lo_const hlim_lo
  have hlim_hi : Tendsto φ (𝓝[>] 1) (𝓝 (φ 1)) := hcont.continuousWithinAt
  have hlim_hi_const : Tendsto φ (𝓝[>] 1) (𝓝 (φ 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with X hX
    exact (hconst_hi X hX).symm
  have hφ_hi : φ 2 = φ 1 := tendsto_nhds_unique hlim_hi_const hlim_hi
  have hφ_1 : φ 1 = g 1 := by
    dsimp [φ]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.sqrt_one, div_one]
  intro X hX
  have hS_ne : Real.sqrt (2 * X - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hφX : φ X = g 1 := by
    rcases lt_trichotomy X 1 with hlt | rfl | hgt
    · rw [hconst_lo X ⟨hX, hlt⟩, hφ_lo, hφ_1]
    · exact hφ_1
    · rw [hconst_hi X hgt, hφ_hi, hφ_1]
  exact (div_eq_iff hS_ne).mp hφX

/-- Eq. (1282): tracing back through the change of variables yields
$f(x_1, x_2) = c_1 \sqrt{2 x_2 - x_1^2}$ on $\{x_1 > 0,\; x_1^2 < 2 x_2\}$. -/
theorem uniqueness_pde_solve_f {f f1 f2 : ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
      HasFDerivAt f
        (f1 p • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hpde1 : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
      p.1 * f1 p + 2 * p.2 * f2 p - f p = 0)
    (hpde2 : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
      p.1 * f p + p.1 ^ 3 * f2 p - 3 * p.1 * p.2 * f2 p - p.2 * f1 p = 0) :
    ∀ x1 x2 : ℝ, 0 < x1 → x1 ^ 2 < 2 * x2 →
      f (x1, x2) = f (1, 1) * Real.sqrt (2 * x2 - x1 ^ 2) := by
  have hg_red := uniqueness_pde_euler_reduction_on_domain hf hpde1
  have hg_ode : ∀ X : ℝ, 1 / 2 < X →
      HasDerivAt (fun u ↦ f (1, u)) (f2 (1, X)) X ∧
        (X - 1) * (f (1, X) + (1 - 2 * X) * f2 (1, X)) = 0 := by
    intro X hX
    have hp1 : (0 : ℝ) < 1 := one_pos
    have hp2 : (1 : ℝ) ^ 2 < 2 * X := by linarith
    exact uniqueness_pde_g_ode (hf (1, X) hp1 hp2) (hpde1 (1, X) hp1 hp2)
      (hpde2 (1, X) hp1 hp2)
  have hg_sol := uniqueness_pde_solve_g (fun X hX ↦ (hg_ode X hX).1)
    (fun X hX ↦ (hg_ode X hX).2)
  intro x1 x2 hx1 hx12
  have hX : 1 / 2 < x2 / x1 ^ 2 := by
    have hx1_sq : 0 < x1 ^ 2 := sq_pos_of_pos hx1
    rw [lt_div_iff₀ hx1_sq]
    linarith
  have hred := hg_red x1 x2 hx1 hx12
  dsimp only at hred
  rw [hred, hg_sol (x2 / x1 ^ 2) hX]
  have hsqrt : x1 * Real.sqrt (2 * (x2 / x1 ^ 2) - 1) = Real.sqrt (2 * x2 - x1 ^ 2) := by
    have heq : 2 * (x2 / x1 ^ 2) - 1 = (2 * x2 - x1 ^ 2) / x1 ^ 2 := by
      field_simp [hx1.ne']
    rw [heq, Real.sqrt_div (by linarith), Real.sqrt_sq hx1.le]
    field_simp [hx1.ne']
  rw [mul_left_comm, hsqrt]

/-- Eqs. (1285)--(1297): choosing the normalization $c_1 = f(1, 1) = 1/2$ recovers
$f(x_1, x_2) = \sqrt{\frac{1}{2} x_2 - \frac{1}{4} x_1^2} = \mathcal{R}$ and the
root-$T\overline{T}$ energy flow equation (1117). -/
theorem uniqueness_pde_recover_rootTT {f f1 f2 : ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
      HasFDerivAt f
        (f1 p • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hpde1 : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
      p.1 * f1 p + 2 * p.2 * f2 p - f p = 0)
    (hpde2 : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
      p.1 * f p + p.1 ^ 3 * f2 p - 3 * p.1 * p.2 * f2 p - p.2 * f1 p = 0)
    (hnorm : f (1, 1) = 1 / 2) :
    (∀ x1 x2 : ℝ, 0 < x1 → x1 ^ 2 < 2 * x2 →
      f (x1, x2) = Real.sqrt ((1 / 2 : ℝ) * x2 - (1 / 4 : ℝ) * x1 ^ 2)) ∧
      (∀ E dE_dR P R : ℝ, 0 < R → 0 < x1Tilde E dE_dR R →
        (x1Tilde E dE_dR R) ^ 2 < 2 * x2Tilde E dE_dR (R * P) R →
        let dE_dmu := f (x1Tilde E dE_dR R, x2Tilde E dE_dR (R * P) R)
        dE_dmu = Real.sqrt ((1 / 4 : ℝ) * (E - R * dE_dR) ^ 2 - P ^ 2) ∧
          dE_dmu ^ 2 - (1 / 4 : ℝ) * (E - R * dE_dR) ^ 2 + P ^ 2 = 0) := by
  have hsol := uniqueness_pde_solve_f hf hpde1 hpde2
  have h1 : ∀ x1 x2 : ℝ, 0 < x1 → x1 ^ 2 < 2 * x2 →
      f (x1, x2) = Real.sqrt ((1 / 2 : ℝ) * x2 - (1 / 4 : ℝ) * x1 ^ 2) := by
    intro x1 x2 hx1 hx12
    rw [hsol x1 x2 hx1 hx12, hnorm]
    have h4 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nth_rw 1 [h4]
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  refine ⟨h1, ?_⟩
  intro E dE_dR P R hR hx1t hx12 dE_dmu
  have hf_val := h1 (x1Tilde E dE_dR R) (x2Tilde E dE_dR (R * P) R) hx1t hx12
  have hrel := (x1Tilde_x2Tilde_cylinder_rel E dE_dR (R * P) R hR.ne').2.2
  have hRP : R * P / R = P := by field_simp [hR.ne']
  rw [hRP] at hrel
  have hdmu_eq : dE_dmu = Real.sqrt ((1 / 4 : ℝ) * (E - R * dE_dR) ^ 2 - P ^ 2) := by
    dsimp [dE_dmu]
    exact hf_val.trans hrel
  have hpos : 0 ≤ (1 / 4 : ℝ) * (E - R * dE_dR) ^ 2 - P ^ 2 := by
    have h_eq : (1 / 4 : ℝ) * (E - R * dE_dR) ^ 2 - P ^ 2 =
        (1 / 2 : ℝ) * x2Tilde E dE_dR (R * P) R - (1 / 4 : ℝ) * (x1Tilde E dE_dR R) ^ 2 := by
      rw [x1Tilde_def, x2Tilde_def]
      field_simp [hR.ne']
      ring
    rw [h_eq]
    linarith
  refine ⟨hdmu_eq, ?_⟩
  rw [hdmu_eq, Real.sq_sqrt hpos]
  ring

/-- Non-vacuity witness for `uniqueness_pde_recover_rootTT`: the root-$T\overline{T}$ scalar
$f_{\mathcal{R}}(x_1, x_2) = \sqrt{\frac{1}{2} x_2 - \frac{1}{4} x_1^2}$ satisfies the domain
differentiability hypothesis, both PDEs (1251)--(1252) on $\{x_1 > 0,\; x_1^2 < 2 x_2\}$, and
$f_{\mathcal{R}}(1, 1) = 1/2$. -/
theorem rootTT_cylinder_satisfies_uniqueness_pde :
    let f : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt ((1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2)
    let f1 : ℝ × ℝ → ℝ := fun p ↦ -p.1 / (4 * f p)
    let f2 : ℝ × ℝ → ℝ := fun p ↦ 1 / (4 * f p)
    (∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
      HasFDerivAt f
        (f1 p • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) ∧
      (∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
        p.1 * f1 p + 2 * p.2 * f2 p - f p = 0) ∧
      (∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 < 2 * p.2 →
        p.1 * f p + p.1 ^ 3 * f2 p - 3 * p.1 * p.2 * f2 p - p.2 * f1 p = 0) ∧
      f (1, 1) = 1 / 2 := by
  intro f f1 f2
  have hrad_pos : ∀ p : ℝ × ℝ, p.1 ^ 2 < 2 * p.2 →
      0 < (1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2 := by
    intro p hp; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ hp
    have hrpos := hrad_pos p hp
    have hfpos : 0 < f p := Real.sqrt_pos.mpr hrpos
    have hfne : f p ≠ 0 := hfpos.ne'
    have hinner : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.2 - (1 / 4 : ℝ) * q.1 ^ 2)
        ((-(1 / 2 : ℝ) * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        ContinuousLinearMap.fst ℝ ℝ ℝ |>.hasFDerivAt
      have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ContinuousLinearMap.snd ℝ ℝ ℝ |>.hasFDerivAt
      have hpow : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
          ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        simpa [pow_one, nsmul_eq_mul] using hfst.pow 2
      have htot := (hsnd.const_mul (1 / 2 : ℝ)).sub (hpow.const_mul (1 / 4 : ℝ))
      refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    have hsq := ((hasDerivAt_sqrt hrpos.ne').comp_hasFDerivAt p hinner)
    refine hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    dsimp [f1, f2]
    simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    have hf_def : Real.sqrt ((1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2) = f p := rfl
    rw [hf_def]
    field_simp [hfne]
    ring
  · intro p _ hp
    have hrpos := hrad_pos p hp
    have hfne : f p ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
    have hf2 : f p ^ 2 = (1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2 := Real.sq_sqrt hrpos.le
    dsimp [f1, f2]
    field_simp [hfne]
    rw [hf2]
    ring
  · intro p _ hp
    have hrpos := hrad_pos p hp
    have hfne : f p ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
    have hf2 : f p ^ 2 = (1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2 := Real.sq_sqrt hrpos.le
    dsimp [f1, f2]
    field_simp [hfne]
    rw [hf2]
    ring
  · dsimp [f]
    rw [show (1 / 2 : ℝ) * 1 - (1 / 4 : ℝ) * 1 ^ 2 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

end

end Papers.arxiv_2304_08723
