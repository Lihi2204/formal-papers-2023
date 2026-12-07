module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga,
   Josep Sardanyés, Daniel Pérez-Palau, "Dispersal-enhanced resilience in two-patch
   metapopulations: origin's instability type matters", arXiv:2308.01364 (v2),
   https://arxiv.org/abs/2308.01364, DOI: https://doi.org/10.1007/s12064-023-00411-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2308_01364.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normal-Form Coordinates and Unstable-Manifold Jet (`arXiv:2308.01364v2`, Section 2.2)

This module formalizes Section 2.2 (`ssec:rhc`) of Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga, Josep
Sardanyés, and Daniel Pérez-Palau, *Optimal dispersal and diffusion-enhanced robustness in
two-patch metapopulations: origin's saddle-source nature matters* (`arXiv:2308.01364v2`). For
`r = 1`, we prove the eigenbasis conjugacy to difference and total-population coordinates
`(y₁, y₂) = (x₁ - x₂, x₁ + x₂)`, classify all equilibria and saddle Jacobians of the symmetric
`k = 1` system together with its pitchfork collision at `D = 1 / 2`, establish positive invariance
of `admissibleCone`, construct the explicit vertical-axis heteroclinic connection and prove its
horizontal repulsion for `y₂ < 1 - 2 D` versus global exponential attraction and heteroclinic
uniqueness for `D > 1 / 2`, and derive the second-order parameterization jet `(a, b)` for `k > 0`.

## Main declarations

- `Papers.arxiv_2308_01364.originJacobian_one_eigenpair_one`,
  `originJacobian_one_eigenpair_two`, `normalFormEquiv_mem_admissibleCone_iff`
- `Papers.arxiv_2308_01364.normalFormEquiv_conj_metapopField`, `hasDerivAt_normalFormEquiv_iff`,
  `normalFormField_one_eq_symmNormalFormField`
- `Papers.arxiv_2308_01364.symmEqP0`, `symmEqP1`, `symmEqP2`, `symmEqP3`,
  `symmNormalFormField_eq_zero_iff`, `symmNormalFormField_eq_zero_iff_of_half_lt`,
  `hasFDerivAt_symmNormalFormField`, `det_symmNormalFormJacobian_P1`,
  `det_symmNormalFormJacobian_P2`, `isPositivelyInvariant_admissibleCone`
- `Papers.arxiv_2308_01364.symmAxisHeteroclinic`,
  `isHeteroclinicConnection_symmAxisHeteroclinic`, `symmNormalFormField_fst_factored`,
  `abs_fst_le_exp_of_mem_admissibleCone`, `unique_heteroclinic_symmNormalForm`
- `Papers.arxiv_2308_01364.unstableQuadAnsatz`, `invarianceResidual`,
  `unstableQuadCoeff_iff_isBigO_cube`, `unstableQuadCoeffA_pos_iff`, `unstableQuadCoeffA_neg_iff`,
  `unstableQuadCoeffA_one`

## Source correspondence

- Origin eigenpairs and adapted coordinates (`def_arXive.tex:486-511`):
  `originJacobian_one_eigenpair_one`, `originJacobian_one_eigenpair_two`,
  `normalFormEquiv_mem_admissibleCone_iff`
- `eq:nf_wk`, `eq:nf` (`def_arXive.tex:512-526`): `normalFormEquiv_conj_metapopField`,
  `hasDerivAt_normalFormEquiv_iff`, `normalFormField_one_eq_symmNormalFormField`
- Symmetric equilibria, Jacobians, and cone invariance (`def_arXive.tex:527-595`): `symmEqP0`,
  `symmEqP1`, `symmEqP2`, `symmEqP3`, `symmNormalFormField_eq_zero_iff`,
  `symmNormalFormField_eq_zero_iff_of_half_lt`, `symmEqP1_half`, `symmEqP2_half`,
  `hasFDerivAt_symmNormalFormField`, `det_symmNormalFormJacobian_P1`,
  `det_symmNormalFormJacobian_P2`, `symmEqP1_notMem_admissibleCone`,
  `symmEqP2_notMem_admissibleCone`, `isPositivelyInvariant_admissibleCone`
- Vertical-axis heteroclinic connection and horizontal flow (`def_arXive.tex:597-607`, `fig:nf`):
  `symmAxisHeteroclinic`, `isHeteroclinicConnection_symmAxisHeteroclinic`,
  `symmNormalFormField_fst_factored`, `symmNormalFormField_fst_pos_of_lt`,
  `symmNormalFormField_fst_neg_of_lt`, `abs_fst_le_exp_of_mem_admissibleCone`,
  `unique_heteroclinic_symmNormalForm`
- Second-order parameterization jet (`def_arXive.tex:621-643`): `unstableQuadAnsatz`,
  `invarianceResidual`, `unstableQuadCoeff_iff_isBigO_cube`, `unstableQuadCoeffA_pos_iff`,
  `unstableQuadCoeffA_neg_iff`, `unstableQuadCoeffA_one`

## Formalization Notes

Minor typographical slips in prose/captions are resolved silently by matching the surrounding
derivations and phase-space figure: `def_arXive.tex:528` prints `-y₁ ≤ y₂ ≤ y₁` for the cone
`-y₂ ≤ y₁ ≤ y₂` (`x₁, x₂ ≥ 0`, shown in `fig:nf` at lines `551-552`), and the caption of `fig:nf`
(`def_arXive.tex:585`) prints `y₂ < 2 D - 1` for the repelling zone `y₂ < 1 - 2 D` derived in
lines `553` and `604-605`.
-/

public section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2308_01364

/-! ### 1. Origin Eigenstructure at `r = 1` and Ecologically Admissible Cone -/

/-- At `r = 1`, `v₁ = (1, 1)` is an eigenvector of `originJacobian 1 D` with eigenvalue `λ₁ = 1`. -/
theorem originJacobian_one_eigenpair_one (D : ℝ) :
    ODE.prodMatrixCLM (originJacobian 1 D) (1, 1) = (1 : ℝ) • ((1 : ℝ), 1) := by
  ext <;> simp [ODE.prodMatrixCLM_apply]

/-- At `r = 1`, `v₂ = (-1, 1)` is an eigenvector of `originJacobian 1 D` with eigenvalue
`λ₂ = 1 - 2 D`. -/
theorem originJacobian_one_eigenpair_two (D : ℝ) :
    ODE.prodMatrixCLM (originJacobian 1 D) (-1, 1) = (1 - 2 * D) • ((-1 : ℝ), 1) := by
  ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring

/-- Ecological characterization of `admissibleCone`: a state `p = (x₁, x₂)` maps into
`admissibleCone` under `normalFormEquiv` if and only if both patch populations are non-negative
and the total population `x₁ + x₂` is strictly positive. -/
theorem normalFormEquiv_mem_admissibleCone_iff (p : ℝ × ℝ) :
    normalFormEquiv p ∈ admissibleCone ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2 := by
  simp only [mem_admissibleCone_iff, normalFormEquiv_apply]
  exact ⟨fun ⟨hs, h1, h2⟩ ↦ ⟨by linarith, by linarith, hs⟩,
    fun ⟨hx1, hx2, hs⟩ ↦ ⟨hs, by linarith, by linarith⟩⟩

/-! ### 2. Conjugacy with `(y₁, y₂)` Normal-Form Vector Fields -/

/-- Exact linear conjugacy casting `metapopField 1 k D` (`r = 1`, `k ≠ 0`) into the adapted
difference/sum vector field `normalFormField k D` (`eq:nf_wk`). -/
theorem normalFormEquiv_conj_metapopField {k : ℝ} (hk : k ≠ 0) (D : ℝ) (y : ℝ × ℝ) :
    normalFormEquiv (metapopField 1 k D (normalFormEquiv.symm y)) = normalFormField k D y := by
  ext <;> simp only [normalFormEquiv_apply, normalFormEquiv_symm_apply, metapopField_fst,
    metapopField_snd, normalFormField_fst, normalFormField_snd] <;> field_simp [hk] <;> ring

/-- Trajectory-level equivalence between `metapopField 1 k D` and `normalFormField k D` under
`normalFormEquiv`. -/
theorem hasDerivAt_normalFormEquiv_iff {k : ℝ} (hk : k ≠ 0) (D : ℝ)
    (x : ℝ → ℝ × ℝ) (t : ℝ) :
    HasDerivAt x (metapopField 1 k D (x t)) t ↔
      HasDerivAt (fun s ↦ normalFormEquiv (x s))
        (normalFormField k D (normalFormEquiv (x t))) t := by
  constructor
  · intro hx
    have h := (normalFormEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hx
    have hval : normalFormEquiv (metapopField 1 k D (x t)) =
        normalFormField k D (normalFormEquiv (x t)) := by
      rw [← normalFormEquiv_conj_metapopField hk D (normalFormEquiv (x t)),
        normalFormEquiv.symm_apply_apply]
    exact h.congr_deriv hval
  · intro hy
    have h := (normalFormEquiv.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hy
    have hval : normalFormEquiv.symm (normalFormField k D (normalFormEquiv (x t))) =
        metapopField 1 k D (x t) := by
      rw [← normalFormEquiv_conj_metapopField hk D (normalFormEquiv (x t)),
        normalFormEquiv.symm_apply_apply, normalFormEquiv.symm_apply_apply]
    exact (h.congr_deriv hval).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (normalFormEquiv.symm_apply_apply (x s)).symm)

/-- At `k = 1`, `normalFormField 1 D` simplifies to `symmNormalFormField D` (`eq:nf`). -/
theorem normalFormField_one_eq_symmNormalFormField (D : ℝ) :
    normalFormField 1 D = symmNormalFormField D := by
  ext y <;> simp only [normalFormField_fst, normalFormField_snd, symmNormalFormField_fst,
    symmNormalFormField_snd] <;> ring

/-! ### 3. Symmetric System Equilibria, Jacobians, and Admissible-Cone Invariance -/

/-- Full-extinction equilibrium `P₀ = (0, 0)` of `symmNormalFormField D`. -/
def symmEqP0 : ℝ × ℝ := (0, 0)

theorem symmEqP0_def : symmEqP0 = ((0 : ℝ), (0 : ℝ)) := by rfl
@[simp] theorem symmEqP0_fst : symmEqP0.1 = 0 := by rfl
@[simp] theorem symmEqP0_snd : symmEqP0.2 = 0 := by rfl

/-- First off-axis equilibrium `P₁ = (√(1 - 4 D²), 1 - 2 D)` of `symmNormalFormField D`. -/
noncomputable def symmEqP1 (D : ℝ) : ℝ × ℝ :=
  (Real.sqrt (1 - 4 * D ^ 2), 1 - 2 * D)

theorem symmEqP1_def (D : ℝ) : symmEqP1 D = (Real.sqrt (1 - 4 * D ^ 2), 1 - 2 * D) := by rfl
@[simp] theorem symmEqP1_fst (D : ℝ) : (symmEqP1 D).1 = Real.sqrt (1 - 4 * D ^ 2) := by rfl
@[simp] theorem symmEqP1_snd (D : ℝ) : (symmEqP1 D).2 = 1 - 2 * D := by rfl

/-- Second off-axis equilibrium `P₂ = (-√(1 - 4 D²), 1 - 2 D)` of `symmNormalFormField D`. -/
noncomputable def symmEqP2 (D : ℝ) : ℝ × ℝ :=
  (-Real.sqrt (1 - 4 * D ^ 2), 1 - 2 * D)

theorem symmEqP2_def (D : ℝ) : symmEqP2 D = (-Real.sqrt (1 - 4 * D ^ 2), 1 - 2 * D) := by rfl
@[simp] theorem symmEqP2_fst (D : ℝ) : (symmEqP2 D).1 = -Real.sqrt (1 - 4 * D ^ 2) := by rfl
@[simp] theorem symmEqP2_snd (D : ℝ) : (symmEqP2 D).2 = 1 - 2 * D := by rfl

/-- Coexistence equilibrium `P₃ = (0, 2)` of `symmNormalFormField D`. -/
def symmEqP3 : ℝ × ℝ := (0, 2)

theorem symmEqP3_def : symmEqP3 = ((0 : ℝ), (2 : ℝ)) := by rfl
@[simp] theorem symmEqP3_fst : symmEqP3.1 = 0 := by rfl
@[simp] theorem symmEqP3_snd : symmEqP3.2 = 2 := by rfl

/-- At the pitchfork bifurcation value `D = 1 / 2`, `P₁` collides with the origin `P₀`. -/
theorem symmEqP1_half : symmEqP1 (1 / 2) = symmEqP0 := by
  ext <;> norm_num [symmEqP1_def, symmEqP0_def]

/-- At the pitchfork bifurcation value `D = 1 / 2`, `P₂` collides with the origin `P₀`. -/
theorem symmEqP2_half : symmEqP2 (1 / 2) = symmEqP0 := by
  ext <;> norm_num [symmEqP2_def, symmEqP0_def]

/-- Complete equilibrium classification of `symmNormalFormField D` for `-1 / 2 ≤ D ≤ 1 / 2`:
the equilibria are precisely `P₀`, `P₁(D)`, `P₂(D)`, and `P₃`. -/
theorem symmNormalFormField_eq_zero_iff {D : ℝ} (hD_lo : -1 / 2 ≤ D) (hD_hi : D ≤ 1 / 2)
    (y : ℝ × ℝ) :
    symmNormalFormField D y = (0, 0) ↔
      y = symmEqP0 ∨ y = symmEqP1 D ∨ y = symmEqP2 D ∨ y = symmEqP3 := by
  have hdisc : 0 ≤ 1 - 4 * D ^ 2 := by nlinarith [hD_lo, hD_hi]
  rw [Prod.ext_iff]
  simp only [symmNormalFormField_fst, symmNormalFormField_snd]
  constructor
  · rintro ⟨h1, h2⟩
    have hfac : y.1 * ((1 - 2 * D) - y.2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hy1 | hy2
    · have hy2_fac : y.2 * (2 - y.2) = 0 := by nlinarith [hy1, h2]
      rcases mul_eq_zero.mp hy2_fac with hy20 | hy22
      · left; exact Prod.ext (by rw [symmEqP0_fst]; exact hy1) (by rw [symmEqP0_snd]; exact hy20)
      · right; right; right
        exact Prod.ext (by rw [symmEqP3_fst]; exact hy1) (by rw [symmEqP3_snd]; linarith)
    · have hy2_eq : y.2 = 1 - 2 * D := by linarith
      have hsq : y.1 ^ 2 = (Real.sqrt (1 - 4 * D ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt hdisc]; nlinarith [h2, hy2_eq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy1_pos | hy1_neg
      · right; left; exact Prod.ext hy1_pos hy2_eq
      · right; right; left; exact Prod.ext hy1_neg hy2_eq
  · rintro (rfl | rfl | rfl | rfl)
    · simp [symmEqP0_def]
    · simp only [symmEqP1_fst, symmEqP1_snd, Real.sq_sqrt hdisc]; constructor <;> ring
    · simp only [symmEqP2_fst, symmEqP2_snd, neg_sq, Real.sq_sqrt hdisc]; constructor <;> ring
    · norm_num [symmEqP3_def]

/-- Complete equilibrium classification of `symmNormalFormField D` for `1 / 2 < D`: the off-axis
equilibria disappear and only `P₀ = (0, 0)` and `P₃ = (0, 2)` remain. -/
theorem symmNormalFormField_eq_zero_iff_of_half_lt {D : ℝ} (hD : 1 / 2 < D) (y : ℝ × ℝ) :
    symmNormalFormField D y = (0, 0) ↔ y = symmEqP0 ∨ y = symmEqP3 := by
  rw [Prod.ext_iff]
  simp only [symmNormalFormField_fst, symmNormalFormField_snd]
  constructor
  · rintro ⟨h1, h2⟩
    have hfac : y.1 * ((1 - 2 * D) - y.2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hy1 | hy2
    · have hy2_fac : y.2 * (2 - y.2) = 0 := by nlinarith [hy1, h2]
      rcases mul_eq_zero.mp hy2_fac with hy20 | hy22
      · left; exact Prod.ext (by rw [symmEqP0_fst]; exact hy1) (by rw [symmEqP0_snd]; exact hy20)
      · right; exact Prod.ext (by rw [symmEqP3_fst]; exact hy1) (by rw [symmEqP3_snd]; linarith)
    · exfalso
      have hy2_eq : y.2 = 1 - 2 * D := by linarith
      nlinarith [sq_nonneg y.1, hD, h2, hy2_eq]
  · rintro (rfl | rfl) <;> norm_num [symmEqP0_def, symmEqP3_def]

/-- The Fréchet derivative of `symmNormalFormField D` at `y` is given by
`symmNormalFormJacobian D y`. -/
theorem hasFDerivAt_symmNormalFormField (D : ℝ) (y : ℝ × ℝ) :
    HasFDerivAt (symmNormalFormField D)
      (ODE.prodMatrixCLM (symmNormalFormJacobian D y)) y := by
  have hfst := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ) (x := y)
  have hsnd := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ) (x := y)
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 - 2 * D) * q.1 - q.1 * q.2)
      ((1 - 2 * D - y.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-y.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    refine ((hfst.const_mul (1 - 2 * D)).sub (hfst.mul hsnd)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp; ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 - (q.1 ^ 2 + q.2 ^ 2) / 2)
      ((-y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    have hdiv : (fun q : ℝ × ℝ ↦ q.2 - (q.1 ^ 2 + q.2 ^ 2) / 2) =
        fun q : ℝ × ℝ ↦ q.2 - (q.1 * q.1 + q.2 * q.2) * (1 / 2 : ℝ) := by
      ext q; ring
    rw [hdiv]
    refine (hsnd.sub (((hfst.mul hfst).add (hsnd.mul hsnd)).mul_const (1 / 2 : ℝ))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp; ring
  rw [symmNormalFormField_def, symmNormalFormJacobian_def, ODE.prodMatrixCLM_def]
  simpa using h1.prodMk h2

/-- Determinant of `symmNormalFormJacobian D` at `P₁(D)` equals `4 D² - 1` for
`-1 / 2 ≤ D ≤ 1 / 2`. -/
theorem det_symmNormalFormJacobian_P1 {D : ℝ} (hD_lo : -1 / 2 ≤ D) (hD_hi : D ≤ 1 / 2) :
    (symmNormalFormJacobian D (symmEqP1 D)).det = 4 * D ^ 2 - 1 := by
  have hdisc : 0 ≤ 1 - 4 * D ^ 2 := by nlinarith [hD_lo, hD_hi]
  rw [symmNormalFormJacobian_def, Matrix.det_fin_two_of]
  simp only [symmEqP1_fst, symmEqP1_snd]
  nlinarith [Real.sq_sqrt hdisc]

/-- Determinant of `symmNormalFormJacobian D` at `P₂(D)` equals `4 D² - 1` for
`-1 / 2 ≤ D ≤ 1 / 2`. -/
theorem det_symmNormalFormJacobian_P2 {D : ℝ} (hD_lo : -1 / 2 ≤ D) (hD_hi : D ≤ 1 / 2) :
    (symmNormalFormJacobian D (symmEqP2 D)).det = 4 * D ^ 2 - 1 := by
  have hdisc : 0 ≤ 1 - 4 * D ^ 2 := by nlinarith [hD_lo, hD_hi]
  rw [symmNormalFormJacobian_def, Matrix.det_fin_two_of]
  simp only [symmEqP2_fst, symmEqP2_snd]
  nlinarith [Real.sq_sqrt hdisc]

/-- For `|D| < 1 / 2`, the Jacobian determinant at `P₁(D)` is strictly negative (`4 D² - 1 < 0`). -/
theorem det_symmNormalFormJacobian_P1_neg {D : ℝ} (hD_lo : -1 / 2 < D) (hD_hi : D < 1 / 2) :
    (symmNormalFormJacobian D (symmEqP1 D)).det < 0 := by
  rw [det_symmNormalFormJacobian_P1 hD_lo.le hD_hi.le]
  nlinarith [hD_lo, hD_hi]

/-- For `|D| < 1 / 2`, the Jacobian determinant at `P₂(D)` is strictly negative (`4 D² - 1 < 0`). -/
theorem det_symmNormalFormJacobian_P2_neg {D : ℝ} (hD_lo : -1 / 2 < D) (hD_hi : D < 1 / 2) :
    (symmNormalFormJacobian D (symmEqP2 D)).det < 0 := by
  rw [det_symmNormalFormJacobian_P2 hD_lo.le hD_hi.le]
  nlinarith [hD_lo, hD_hi]

/-- For `|D| < 1 / 2`, the hyperbolic saddle `P₁(D)` is Lyapunov unstable. -/
theorem not_isLyapunovStable_symmEqP1 {D : ℝ} (hD_lo : -1 / 2 < D) (hD_hi : D < 1 / 2) :
    ¬ ODE.IsLyapunovStable (symmNormalFormField D) (symmEqP1 D) := by
  have hf0 : symmNormalFormField D (symmEqP1 D) = 0 :=
    (symmNormalFormField_eq_zero_iff hD_lo.le hD_hi.le (symmEqP1 D)).mpr (Or.inr (Or.inl rfl))
  have hc1 : ContDiffAt ℝ 1 (symmNormalFormField D) (symmEqP1 D) := by
    rw [symmNormalFormField_def]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg hf0 hc1
    (hasFDerivAt_symmNormalFormField D (symmEqP1 D))
    (det_symmNormalFormJacobian_P1_neg hD_lo hD_hi)

/-- For `|D| < 1 / 2`, the hyperbolic saddle `P₂(D)` is Lyapunov unstable. -/
theorem not_isLyapunovStable_symmEqP2 {D : ℝ} (hD_lo : -1 / 2 < D) (hD_hi : D < 1 / 2) :
    ¬ ODE.IsLyapunovStable (symmNormalFormField D) (symmEqP2 D) := by
  have hf0 : symmNormalFormField D (symmEqP2 D) = 0 :=
    (symmNormalFormField_eq_zero_iff hD_lo.le hD_hi.le (symmEqP2 D)).mpr
      (Or.inr (Or.inr (Or.inl rfl)))
  have hc1 : ContDiffAt ℝ 1 (symmNormalFormField D) (symmEqP2 D) := by
    rw [symmNormalFormField_def]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg hf0 hc1
    (hasFDerivAt_symmNormalFormField D (symmEqP2 D))
    (det_symmNormalFormJacobian_P2_neg hD_lo hD_hi)

/-- For all `D > 0` (in particular `0 < D < 1 / 2`), `P₁(D)` lies outside `admissibleCone`. -/
theorem symmEqP1_notMem_admissibleCone {D : ℝ} (hD : 0 < D) :
    symmEqP1 D ∉ admissibleCone := by
  rw [mem_admissibleCone_iff]
  rintro ⟨hy2, _, hle⟩
  simp only [symmEqP1_fst, symmEqP1_snd] at hy2 hle
  have hdisc : 0 ≤ 1 - 4 * D ^ 2 := by nlinarith [hD, hy2]
  have hsq : 1 - 4 * D ^ 2 ≤ (1 - 2 * D) ^ 2 :=
    (Real.sq_sqrt hdisc).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - 4 * D ^ 2)]) hle)
  nlinarith [hD, hy2, hsq]

/-- For all `D > 0` (in particular `0 < D < 1 / 2`), `P₂(D)` lies outside `admissibleCone`. -/
theorem symmEqP2_notMem_admissibleCone {D : ℝ} (hD : 0 < D) :
    symmEqP2 D ∉ admissibleCone := by
  rw [mem_admissibleCone_iff]
  rintro ⟨hy2, hge, _⟩
  simp only [symmEqP2_fst, symmEqP2_snd] at hy2 hge
  have hdisc : 0 ≤ 1 - 4 * D ^ 2 := by nlinarith [hD, hy2]
  have hsq : 1 - 4 * D ^ 2 ≤ (1 - 2 * D) ^ 2 :=
    (Real.sq_sqrt hdisc).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - 4 * D ^ 2)]) (by linarith))
  nlinarith [hD, hy2, hsq]

private lemma hasDerivAt_fst {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (γ s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_snd {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (γ s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_exp_const_mul (c s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * s)) s :=
  (((hasDerivAt_id' s).const_mul c).exp).congr_deriv (by ring)

private lemma hasDerivAt_sq_min_zero (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (min z 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun z : ℝ ↦ (min z 0) ^ 2) =ᶠ[𝓝 x] fun z : ℝ ↦ z ^ 2 := by
      filter_upwards [Iio_mem_nhds hx] with z hz; rw [min_eq_left hz.le]
    exact ((hasDerivAt_pow 2 x).congr_deriv (by rw [min_eq_left hx.le]; ring)).congr_of_eventuallyEq
      hev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (fun t ↦ ?_)
      (by simpa only [norm_zero] using
        (continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    simp only [min_self, zero_pow two_ne_zero, sub_zero, zero_add, smul_eq_mul, norm_mul,
      norm_inv, Real.norm_eq_abs]
    rcases le_or_gt t 0 with ht | ht
    · rw [min_eq_left ht, abs_pow]
      by_cases ht0 : t = 0
      · simp [ht0]
      · rw [sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht0), one_mul]
    · simp [min_eq_right ht.le]
  · have hev : (fun z : ℝ ↦ (min z 0) ^ 2) =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with z hz; rw [min_eq_right hz.le, zero_pow two_ne_zero]
    exact ((hasDerivAt_const x (0 : ℝ)).congr_deriv
      (by rw [min_eq_right hx.le, mul_zero])).congr_of_eventuallyEq hev

private lemma eq_zero_on_Icc_of_deriv_le_mul {a b K : ℝ} {E E' : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Icc a b))
    (hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hEa : E a = 0) (hE_nonneg : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hE_bound : ∀ t ∈ Ioo a b, E' t ≤ K * E t) :
    ∀ t ∈ Icc a b, E t = 0 := by
  intro t ht
  let G : ℝ → ℝ := fun s ↦ E s * Real.exp (-K * s)
  have hG_cont : ContinuousOn G (Icc a b) :=
    hE_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hG_deriv : ∀ s ∈ interior (Icc a b),
      HasDerivWithinAt G ((E' s - K * E s) * Real.exp (-K * s)) (interior (Icc a b)) s := by
    intro s hs; rw [interior_Icc] at hs
    exact (((hE_deriv s hs).mul (hasDerivAt_exp_const_mul (-K) s)).congr_deriv
      (by ring)).hasDerivWithinAt
  have hG_nonpos : ∀ s ∈ interior (Icc a b), (E' s - K * E s) * Real.exp (-K * s) ≤ 0 := by
    intro s hs; rw [interior_Icc] at hs
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hE_bound s hs)) (Real.exp_pos _).le
  have hle : G t ≤ G a := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hG_cont hG_deriv
    hG_nonpos ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  change E t * Real.exp (-K * t) ≤ E a * Real.exp (-K * a) at hle
  rw [hEa, zero_mul] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_left hle (Real.exp_pos _)) (hE_nonneg t ht)

/-- Positive invariance of `admissibleCone` under `symmNormalFormField D` for all `D ≥ 0`. -/
theorem isPositivelyInvariant_admissibleCone {D : ℝ} (hD : 0 ≤ D) :
    ODE.IsPositivelyInvariant (symmNormalFormField D) admissibleCone := by
  rw [ODE.isPositivelyInvariant_iff]
  intro y hy hy0 T hT
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact hy0
  · obtain ⟨hy0_pos, hy0_lo, hy0_hi⟩ := mem_admissibleCone_iff.mp hy0
    have hy_cont : ContinuousOn y (Icc 0 T) := hy.continuousOn.mono Icc_subset_Ici_self
    have hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (symmNormalFormField D (y t)) t :=
      fun t ht ↦ hy.hasDerivAt ht.1
    let u : ℝ → ℝ := fun t ↦ (y t).2 + (y t).1
    let v : ℝ → ℝ := fun t ↦ (y t).2 - (y t).1
    have hu_cont : ContinuousOn u (Icc 0 T) := hy_cont.snd.add hy_cont.fst
    have hv_cont : ContinuousOn v (Icc 0 T) := hy_cont.snd.sub hy_cont.fst
    obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_const.sub (hu_cont.mul continuousOn_const) :
        ContinuousOn (fun t ↦ (1 - D) - u t * (1 / 2)) (Icc 0 T))
    obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_const.sub (hv_cont.mul continuousOn_const) :
        ContinuousOn (fun t ↦ (1 - D) - v t * (1 / 2)) (Icc 0 T))
    let M : ℝ := max (max Mu Mv) 0
    let E : ℝ → ℝ := ((fun z : ℝ ↦ (min z 0) ^ 2) ∘ u) + ((fun z : ℝ ↦ (min z 0) ^ 2) ∘ v)
    let u' : ℝ → ℝ := fun t ↦ u t * ((1 - D) - u t * (1 / 2)) + D * v t
    let v' : ℝ → ℝ := fun t ↦ v t * ((1 - D) - v t * (1 / 2)) + D * u t
    have hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t := fun t ht ↦
      ((hasDerivAt_snd (hy_deriv t ht)).add (hasDerivAt_fst (hy_deriv t ht))).congr_deriv
        (by simp only [u, v, u', symmNormalFormField_fst, symmNormalFormField_snd]; ring)
    have hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (v' t) t := fun t ht ↦
      ((hasDerivAt_snd (hy_deriv t ht)).sub (hasDerivAt_fst (hy_deriv t ht))).congr_deriv
        (by simp only [u, v, v', symmNormalFormField_fst, symmNormalFormField_snd]; ring)
    have hE_cont : ContinuousOn E (Icc 0 T) :=
      ((continuous_min.comp_continuousOn (hu_cont.prodMk continuousOn_const)).pow 2).add
        ((continuous_min.comp_continuousOn (hv_cont.prodMk continuousOn_const)).pow 2)
    have hE_deriv : ∀ t ∈ Ioo 0 T,
        HasDerivAt E (2 * min (u t) 0 * u' t + 2 * min (v t) 0 * v' t) t := fun t ht ↦
      (((hasDerivAt_sq_min_zero (u t)).comp t (hu_deriv t ht)).add
        ((hasDerivAt_sq_min_zero (v t)).comp t (hv_deriv t ht))).congr_deriv (by ring)
    have hE0 : E 0 = 0 := by
      change (min (u 0) 0) ^ 2 + (min (v 0) 0) ^ 2 = 0
      rw [min_eq_right (by dsimp [u]; linarith), min_eq_right (by dsimp [v]; linarith)]; norm_num
    have hE_bound : ∀ t ∈ Ioo 0 T,
        2 * min (u t) 0 * u' t + 2 * min (v t) 0 * v' t ≤ (2 * M + 2 * D) * E t := by
      intro t ht
      have ht_mem : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hbu : (1 - D) - u t * (1 / 2) ≤ M :=
        (le_abs_self _).trans ((hMu t ht_mem).trans (le_max_of_le_left (le_max_left _ _)))
      have hbv : (1 - D) - v t * (1 / 2) ≤ M :=
        (le_abs_self _).trans ((hMv t ht_mem).trans (le_max_of_le_left (le_max_right _ _)))
      have hmu_sq : min (u t) 0 * u t = (min (u t) 0) ^ 2 := by
        rcases le_or_gt (u t) 0 with h | h
        · rw [min_eq_left h, sq]
        · rw [min_eq_right h.le, zero_mul, zero_pow two_ne_zero]
      have hmv_sq : min (v t) 0 * v t = (min (v t) 0) ^ 2 := by
        rcases le_or_gt (v t) 0 with h | h
        · rw [min_eq_left h, sq]
        · rw [min_eq_right h.le, zero_mul, zero_pow two_ne_zero]
      have hcross_u : min (u t) 0 * v t ≤ min (u t) 0 * min (v t) 0 :=
        mul_le_mul_of_nonpos_left (min_le_left _ _) (min_le_right _ _)
      have hcross_v : min (v t) 0 * u t ≤ min (v t) 0 * min (u t) 0 :=
        mul_le_mul_of_nonpos_left (min_le_left _ _) (min_le_right _ _)
      have h1 :
          2 * min (u t) 0 * (u t * ((1 - D) - u t * (1 / 2))) ≤ 2 * M * (min (u t) 0) ^ 2 := by
        rw [show 2 * min (u t) 0 * (u t * ((1 - D) - u t * (1 / 2))) =
          2 * (min (u t) 0 * u t) * ((1 - D) - u t * (1 / 2)) by ring, hmu_sq]
        nlinarith [sq_nonneg (min (u t) 0), hbu]
      have h2 :
          2 * min (v t) 0 * (v t * ((1 - D) - v t * (1 / 2))) ≤ 2 * M * (min (v t) 0) ^ 2 := by
        rw [show 2 * min (v t) 0 * (v t * ((1 - D) - v t * (1 / 2))) =
          2 * (min (v t) 0 * v t) * ((1 - D) - v t * (1 / 2)) by ring, hmv_sq]
        nlinarith [sq_nonneg (min (v t) 0), hbv]
      change 2 * min (u t) 0 * (u t * ((1 - D) - u t * (1 / 2)) + D * v t) +
          2 * min (v t) 0 * (v t * ((1 - D) - v t * (1 / 2)) + D * u t) ≤
        (2 * M + 2 * D) * ((min (u t) 0) ^ 2 + (min (v t) 0) ^ 2)
      nlinarith [hD, h1, h2, hcross_u, hcross_v, sq_nonneg (min (u t) 0 - min (v t) 0)]
    have hE_zero := eq_zero_on_Icc_of_deriv_le_mul hE_cont hE_deriv hE0
      (fun t _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hE_bound
    have huv_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t ∧ 0 ≤ v t := by
      intro t ht
      have h0 : (min (u t) 0) ^ 2 + (min (v t) 0) ^ 2 = 0 := hE_zero t ht
      exact ⟨min_eq_right_iff.mp (sq_eq_zero_iff.mp
          (by nlinarith [sq_nonneg (min (u t) 0), sq_nonneg (min (v t) 0)])),
        min_eq_right_iff.mp (sq_eq_zero_iff.mp
          (by nlinarith [sq_nonneg (min (u t) 0), sq_nonneg (min (v t) 0)]))⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont.snd
    let K2 : ℝ := max C 1
    let F : ℝ → ℝ := fun t ↦ (y t).2 * Real.exp (K2 * t)
    have hF_cont : ContinuousOn F (Icc 0 T) :=
      hy_cont.snd.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hF_deriv : ∀ t ∈ interior (Icc 0 T), HasDerivWithinAt F
        (((symmNormalFormField D (y t)).2 + K2 * (y t).2) * Real.exp (K2 * t))
        (interior (Icc 0 T)) t := by
      intro t ht; rw [interior_Icc] at ht
      exact (((hasDerivAt_snd (hy_deriv t ht)).mul (hasDerivAt_exp_const_mul K2 t)).congr_deriv
        (by ring)).hasDerivWithinAt
    have hF_nonneg : ∀ t ∈ interior (Icc 0 T),
        0 ≤ ((symmNormalFormField D (y t)).2 + K2 * (y t).2) * Real.exp (K2 * t) := by
      intro t ht; rw [interior_Icc] at ht
      obtain ⟨hut, hvt⟩ := huv_nonneg t (Ioo_subset_Icc_self ht)
      have hy2_nonneg : 0 ≤ (y t).2 := by change 0 ≤ (y t).2 + (y t).1 at hut; linarith
      have hy1_sq : (y t).1 ^ 2 ≤ (y t).2 ^ 2 := by
        change 0 ≤ (y t).2 + (y t).1 at hut; change 0 ≤ (y t).2 - (y t).1 at hvt; nlinarith
      have hy2_le : (y t).2 ≤ K2 :=
        (le_abs_self _).trans ((hC t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
      have hsum : 0 ≤ (symmNormalFormField D (y t)).2 + K2 * (y t).2 := by
        rw [symmNormalFormField_snd]; nlinarith [hy2_nonneg, hy1_sq, hy2_le]
      exact mul_nonneg hsum (Real.exp_pos _).le
    have hFT : F 0 ≤ F T := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hF_cont
      hF_deriv hF_nonneg ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    change (y 0).2 * Real.exp (K2 * 0) ≤ (y T).2 * Real.exp (K2 * T) at hFT
    rw [mul_zero, Real.exp_zero, mul_one] at hFT
    have hyT2_pos : 0 < (y T).2 := pos_of_mul_pos_left (hy0_pos.trans_le hFT) (Real.exp_pos _).le
    obtain ⟨huT, hvT⟩ := huv_nonneg T ⟨hT_pos.le, le_rfl⟩
    change 0 ≤ (y T).2 + (y T).1 at huT; change 0 ≤ (y T).2 - (y T).1 at hvT
    exact mem_admissibleCone_iff.mpr ⟨hyT2_pos, by linarith, by linarith⟩

/-! ### 4. Vertical-Axis Heteroclinic Connection and Horizontal Attraction / Repulsion -/

/-- Explicit heteroclinic trajectory `(0, 2 / (1 + e^{-t}))` along `{y₁ = 0}` connecting
`P₀ = (0, 0)` to `P₃ = (0, 2)` for every `D : ℝ`. -/
noncomputable def symmAxisHeteroclinic (t : ℝ) : ℝ × ℝ :=
  (0, 2 / (1 + Real.exp (-t)))

theorem symmAxisHeteroclinic_def (t : ℝ) :
    symmAxisHeteroclinic t = (0, 2 / (1 + Real.exp (-t))) := by rfl
@[simp] theorem symmAxisHeteroclinic_fst (t : ℝ) : (symmAxisHeteroclinic t).1 = 0 := by rfl
@[simp] theorem symmAxisHeteroclinic_snd (t : ℝ) :
    (symmAxisHeteroclinic t).2 = 2 / (1 + Real.exp (-t)) := by rfl

/-- Every point on `symmAxisHeteroclinic` lies in `admissibleCone` along `{y₁ = 0}`. -/
theorem symmAxisHeteroclinic_mem_admissibleCone (t : ℝ) :
    symmAxisHeteroclinic t ∈ admissibleCone := by
  rw [mem_admissibleCone_iff]
  have hpos : 0 < 2 / (1 + Real.exp (-t)) := div_pos two_pos (by positivity)
  simp only [symmAxisHeteroclinic_fst, symmAxisHeteroclinic_snd]
  exact ⟨hpos, by linarith, by linarith⟩

/-- For every `D : ℝ`, `symmAxisHeteroclinic` is a heteroclinic connection of
`symmNormalFormField D` from `P₀ = (0, 0)` to `P₃ = (0, 2)`. -/
theorem isHeteroclinicConnection_symmAxisHeteroclinic (D : ℝ) :
    IsHeteroclinicConnection (symmNormalFormField D) symmEqP0 symmEqP3 symmAxisHeteroclinic := by
  rw [isHeteroclinicConnection_iff]
  refine ⟨fun h ↦ by have := congr_arg Prod.snd h; norm_num [symmEqP0_snd, symmEqP3_snd] at this,
    ?_, ?_, ?_⟩
  · rw [isCompleteSol_iff]
    intro t
    have hden : 1 + Real.exp (-t) ≠ 0 := by positivity
    have hd_den : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t).neg.exp).congr_deriv (by dsimp; ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 / (1 + Real.exp (-s)))
        ((symmNormalFormField D (symmAxisHeteroclinic t)).2) t := by
      refine ((hasDerivAt_const t (2 : ℝ)).div hd_den hden).congr_deriv ?_
      simp only [symmNormalFormField_snd, symmAxisHeteroclinic_fst, symmAxisHeteroclinic_snd]
      field_simp [hden]; ring
    have hd1 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
        ((symmNormalFormField D (symmAxisHeteroclinic t)).1) t :=
      (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [symmNormalFormField_fst])
    rw [show symmAxisHeteroclinic = fun s ↦ (0, 2 / (1 + Real.exp (-s))) by ext s <;> rfl]
    exact hd1.prodMk hd2
  · rw [Prod.tendsto_iff]
    refine ⟨tendsto_const_nhds, ?_⟩
    simp only [symmAxisHeteroclinic_snd, symmEqP0_snd, div_eq_mul_inv]
    have hexp : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t)) atBot atTop :=
      tendsto_atTop_add_const_left atBot 1 (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hexp)
  · rw [Prod.tendsto_iff]
    refine ⟨tendsto_const_nhds, ?_⟩
    simp only [symmAxisHeteroclinic_snd, symmEqP3_snd]
    have hexp : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simpa only [Pi.div_def, div_one] using (tendsto_const_nhds (x := (2 : ℝ))).div hexp one_ne_zero

/-- Factored horizontal flow equation `ẏ₁ = y₁ ((1 - 2 D) - y₂)` of `symmNormalFormField D`. -/
theorem symmNormalFormField_fst_factored (D : ℝ) (y : ℝ × ℝ) :
    (symmNormalFormField D y).1 = y.1 * ((1 - 2 * D) - y.2) := by
  simp only [symmNormalFormField_fst]; ring

/-- Below `y₂ < 1 - 2 D`, the horizontal flow is strictly positive on `{y₁ > 0}`. -/
theorem symmNormalFormField_fst_pos_of_lt {D : ℝ} {y : ℝ × ℝ}
    (hy2 : y.2 < 1 - 2 * D) (hy1 : 0 < y.1) :
    0 < (symmNormalFormField D y).1 := by
  rw [symmNormalFormField_fst_factored]; exact mul_pos hy1 (sub_pos.mpr hy2)

/-- Below `y₂ < 1 - 2 D`, the horizontal flow is strictly negative on `{y₁ < 0}`. -/
theorem symmNormalFormField_fst_neg_of_lt {D : ℝ} {y : ℝ × ℝ}
    (hy2 : y.2 < 1 - 2 * D) (hy1 : y.1 < 0) :
    (symmNormalFormField D y).1 < 0 := by
  rw [symmNormalFormField_fst_factored]; exact mul_neg_of_neg_of_pos hy1 (sub_pos.mpr hy2)

/-- Away from `{y₁ = 0}` in the zone `y₂ < 1 - 2 D`, `y₁ ẏ₁ > 0` (repelling `{y₁ = 0}`). -/
theorem mul_symmNormalFormField_fst_pos_of_lt {D : ℝ} {y : ℝ × ℝ}
    (hy2 : y.2 < 1 - 2 * D) (hy1 : y.1 ≠ 0) :
    0 < y.1 * (symmNormalFormField D y).1 := by
  rw [symmNormalFormField_fst_factored]
  nlinarith [sub_pos.mpr hy2, sq_pos_of_ne_zero hy1]

/-- Throughout `admissibleCone`, `y₁ ẏ₁ ≤ -(2 D - 1) y₁²`, which is strictly negative for
`1 / 2 < D` and `y₁ ≠ 0`. -/
theorem mul_symmNormalFormField_fst_le_of_mem_admissibleCone {D : ℝ} {y : ℝ × ℝ}
    (hy : y ∈ admissibleCone) :
    y.1 * (symmNormalFormField D y).1 ≤ -(2 * D - 1) * y.1 ^ 2 := by
  obtain ⟨hy2, _, _⟩ := mem_admissibleCone_iff.mp hy
  rw [symmNormalFormField_fst_factored]
  nlinarith [sq_nonneg y.1, hy2]

/-- When `1 / 2 < D`, `y₁ ẏ₁ < 0` for all `y ∈ admissibleCone` with `y₁ ≠ 0`. -/
theorem mul_symmNormalFormField_fst_neg_of_mem_admissibleCone {D : ℝ} (hD : 1 / 2 < D)
    {y : ℝ × ℝ} (hy : y ∈ admissibleCone) (hy1 : y.1 ≠ 0) :
    y.1 * (symmNormalFormField D y).1 < 0 := by
  nlinarith [hD, sq_pos_of_ne_zero hy1,
    mul_symmNormalFormField_fst_le_of_mem_admissibleCone (D := D) hy]

private lemma abs_fst_le_exp_on_Icc {D a b : ℝ} (hab : a ≤ b) {γ : ℝ → ℝ × ℝ}
    (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_deriv : ∀ s ∈ Ioo a b, HasDerivAt γ (symmNormalFormField D (γ s)) s)
    (hγ2 : ∀ s ∈ Ioo a b, 0 ≤ (γ s).2) :
    |(γ b).1| ≤ |(γ a).1| * Real.exp (-(2 * D - 1) * (b - a)) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · let F : ℝ → ℝ := fun s ↦ ((γ s).1 * (γ s).1) * Real.exp ((2 * (2 * D - 1)) * s)
    have hF_cont : ContinuousOn F (Icc a b) :=
      (hγ_cont.fst.mul hγ_cont.fst).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hF_deriv : ∀ s ∈ interior (Icc a b),
        HasDerivWithinAt F (-2 * (γ s).2 * (γ s).1 ^ 2 * Real.exp ((2 * (2 * D - 1)) * s))
          (interior (Icc a b)) s := by
      intro s hs; rw [interior_Icc] at hs
      have hd1 := hasDerivAt_fst (hγ_deriv s hs)
      refine (((hd1.mul hd1).mul (hasDerivAt_exp_const_mul (2 * (2 * D - 1)) s)).congr_deriv
        ?_).hasDerivWithinAt
      dsimp; rw [symmNormalFormField_fst_factored]; ring
    have hF_nonpos : ∀ s ∈ interior (Icc a b),
        -2 * (γ s).2 * (γ s).1 ^ 2 * Real.exp ((2 * (2 * D - 1)) * s) ≤ 0 := by
      intro s hs; rw [interior_Icc] at hs
      have hnonneg : 0 ≤ 2 * (γ s).2 * (γ s).1 ^ 2 * Real.exp ((2 * (2 * D - 1)) * s) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hγ2 s hs)) (sq_nonneg _))
          (Real.exp_pos _).le
      linarith
    have hFb : F b ≤ F a := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hF_cont hF_deriv
      hF_nonpos ⟨le_rfl, hab_lt.le⟩ ⟨hab_lt.le, le_rfl⟩ hab_lt.le
    change ((γ b).1 * (γ b).1) * Real.exp ((2 * (2 * D - 1)) * b) ≤
      ((γ a).1 * (γ a).1) * Real.exp ((2 * (2 * D - 1)) * a) at hFb
    have hsq : (γ b).1 ^ 2 ≤ (|(γ a).1| * Real.exp (-(2 * D - 1) * (b - a))) ^ 2 := by
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
      have hexp_eq : (γ a).1 ^ 2 * Real.exp ((2 : ℕ) * (-(2 * D - 1) * (b - a))) =
          ((γ a).1 * (γ a).1) * Real.exp ((2 * (2 * D - 1)) * a) *
            Real.exp (-((2 * (2 * D - 1)) * b)) := by
        rw [sq, mul_assoc _ (Real.exp _), ← Real.exp_add]; congr 2; push_cast; ring
      rw [hexp_eq, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), sq]
      exact hFb
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

/-- Global exponential horizontal decay for `1 / 2 < D`: every global forward trajectory of
`symmNormalFormField D` starting in `admissibleCone` satisfies
`|y₁(t)| ≤ |y₁(0)| e^{-(2 D - 1) t}` for all `t ≥ 0`. -/
theorem abs_fst_le_exp_of_mem_admissibleCone {D : ℝ} (hD : 1 / 2 < D) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (symmNormalFormField D) univ (γ 0) γ)
    (hγ0 : γ 0 ∈ admissibleCone) {t : ℝ} (ht : 0 ≤ t) :
    |(γ t).1| ≤ |(γ 0).1| * Real.exp (-(2 * D - 1) * t) := by
  have hmem := ODE.isPositivelyInvariant_iff.mp
    (isPositivelyInvariant_admissibleCone (by linarith [hD])) γ hγ hγ0
  simpa [sub_zero] using abs_fst_le_exp_on_Icc ht (hγ.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ hγ.hasDerivAt hs.1)
    (fun s hs ↦ (mem_admissibleCone_iff.mp (hmem s hs.1.le)).1.le)

private lemma logistic_eq_on_nonneg {f g : ℝ → ℝ} (c : ℝ) (hf0 : f 0 = g 0)
    (hf : ∀ s : ℝ, HasDerivAt f (c * (f s - f s ^ 2 / 2)) s)
    (hg : ∀ s : ℝ, HasDerivAt g (c * (g s - g s ^ 2 / 2)) s) {T : ℝ} (hT : 0 ≤ T) :
    f T = g T := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
  let d : ℝ → ℝ := f - g
  let E : ℝ → ℝ := d * d
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_const.mul (continuous_const.sub ((hf_cont.add hg_cont).mul continuous_const)))
      |>.continuousOn : ContinuousOn (fun s ↦ c * (1 - (f s + g s) * (1 / 2))) (Icc 0 T))
  have hE_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt E (2 * (c * (1 - (f s + g s) * (1 / 2))) * E s) s := by
    intro s _
    have hd : HasDerivAt d (c * (f s - f s ^ 2 / 2) - c * (g s - g s ^ 2 / 2)) s :=
      (hf s).sub (hg s)
    exact (hd.mul hd).congr_deriv (by dsimp [E, d]; ring)
  have hE_bound : ∀ s ∈ Ioo 0 T,
      2 * (c * (1 - (f s + g s) * (1 / 2))) * E s ≤ (2 * max M 0) * E s := by
    intro s hs
    have hle : c * (1 - (f s + g s) * (1 / 2)) ≤ max M 0 :=
      (le_abs_self _).trans ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
    have hEnn : 0 ≤ E s := mul_self_nonneg (f s - g s)
    nlinarith [hle, hEnn]
  have h0 : (f T - g T) * (f T - g T) = 0 := eq_zero_on_Icc_of_deriv_le_mul
    ((hf_cont.sub hg_cont).mul (hf_cont.sub hg_cont)).continuousOn hE_deriv
    (by change (f 0 - g 0) * (f 0 - g 0) = 0; rw [hf0, sub_self, mul_zero])
    (fun s _ ↦ mul_self_nonneg (f s - g s)) hE_bound T ⟨hT, le_rfl⟩
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h0)

/-- Uniqueness of the heteroclinic connection for `1 / 2 < D`: every heteroclinic connection `γ` of
`symmNormalFormField D` from `P₀ = (0, 0)` to `P₃ = (0, 2)` in `{y₂ ≥ 0}` lies on `{y₁ = 0}` and
is a time translation of `symmAxisHeteroclinic`. -/
theorem unique_heteroclinic_symmNormalForm {D : ℝ} (hD : 1 / 2 < D) {γ : ℝ → ℝ × ℝ}
    (hγ : IsHeteroclinicConnection (symmNormalFormField D) symmEqP0 symmEqP3 γ)
    (hγ2 : ∀ t : ℝ, 0 ≤ (γ t).2) :
    (∀ t : ℝ, (γ t).1 = 0) ∧ SameOrbit γ symmAxisHeteroclinic := by
  obtain ⟨_, hsol, hbot, htop⟩ := isHeteroclinicConnection_iff.mp hγ
  rw [isCompleteSol_iff] at hsol
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt
  have hfst_zero : ∀ t : ℝ, (γ t).1 = 0 := by
    intro t
    have hlim_fst : Tendsto (fun s : ℝ ↦ |(γ s).1|) atBot (𝓝 0) := by
      simpa only [Function.comp_def, symmEqP0_fst, abs_zero] using
        ((continuous_fst.tendsto symmEqP0).comp hbot).abs
    have hlim_exp : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * D - 1) * (t - s))) atBot (𝓝 0) := by
      have hsub : Tendsto (fun s : ℝ ↦ t + -s) atBot atTop :=
        tendsto_atTop_add_const_left atBot t tendsto_neg_atBot_atTop
      have hmul : Tendsto (fun s : ℝ ↦ -((2 * D - 1) * (t + -s))) atBot atBot :=
        tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop (by linarith [hD] : 0 < 2 * D - 1) hsub)
      have heq : (fun s : ℝ ↦ Real.exp (-(2 * D - 1) * (t - s))) =
          fun s : ℝ ↦ Real.exp (-((2 * D - 1) * (t + -s))) := by ext s; congr 1; ring
      rw [heq]; exact Real.tendsto_exp_atBot.comp hmul
    have hprod : Tendsto (fun s : ℝ ↦ |(γ s).1| * Real.exp (-(2 * D - 1) * (t - s)))
        atBot (𝓝 0) := by simpa using hlim_fst.mul hlim_exp
    have hev : ∀ᶠ s in atBot, |(γ t).1| ≤ |(γ s).1| * Real.exp (-(2 * D - 1) * (t - s)) := by
      filter_upwards [Iic_mem_atBot t] with s hs
      exact abs_fst_le_exp_on_Icc hs hγ_cont.continuousOn (fun u _ ↦ hsol u) (fun u _ ↦ hγ2 u)
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hprod hev)
  refine ⟨hfst_zero, ?_⟩
  have hbot2 : Tendsto (fun t ↦ (γ t).2) atBot (𝓝 0) := by
    simpa only [Function.comp_def, symmEqP0_snd] using
      (continuous_snd.tendsto symmEqP0).comp hbot
  have htop2 : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 2) := by
    simpa only [Function.comp_def, symmEqP3_snd] using
      (continuous_snd.tendsto symmEqP3).comp htop
  obtain ⟨a, ha⟩ := (hbot2.eventually (Iio_mem_nhds one_pos)).exists_forall_of_atBot
  obtain ⟨b, hb⟩ :=
    (htop2.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))).exists_forall_of_atTop
  have hab : a ≤ b := by
    by_contra hlt; push Not at hlt; linarith [ha b hlt.le, hb b le_rfl]
  obtain ⟨t₁, _, ht₁⟩ := intermediate_value_Icc hab hγ_cont.snd.continuousOn
    ⟨(ha a le_rfl).le, (hb b le_rfl).le⟩
  rw [sameOrbit_iff]
  refine ⟨-t₁, fun t ↦ ?_⟩
  have hw_sol := isCompleteSol_iff.mp
    (isHeteroclinicConnection_iff.mp (isHeteroclinicConnection_symmAxisHeteroclinic D)).2.1
  have hy2_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ (γ u).2) ((γ s).2 - (γ s).2 ^ 2 / 2) s :=
    fun s ↦ (hasDerivAt_snd (hsol s)).congr_deriv (by simp [symmNormalFormField_snd, hfst_zero s])
  have hw_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ (symmAxisHeteroclinic u).2)
      ((symmAxisHeteroclinic s).2 - (symmAxisHeteroclinic s).2 ^ 2 / 2) s :=
    fun s ↦ (hasDerivAt_snd (hw_sol s)).congr_deriv (by simp [symmNormalFormField_snd])
  have hEq : (γ t).2 = (symmAxisHeteroclinic (t + -t₁)).2 := by
    rcases le_or_gt t₁ t with ht_ge | ht_lt
    · have h := logistic_eq_on_nonneg 1
        (f := fun s ↦ (γ (t₁ + s)).2) (g := fun s ↦ (symmAxisHeteroclinic s).2)
        (by simp [ht₁, symmAxisHeteroclinic_snd]; norm_num)
        (fun s ↦ ((hy2_deriv (t₁ + s)).comp s
          (((hasDerivAt_const s t₁).add (hasDerivAt_id s)).congr_deriv (zero_add 1))).congr_deriv
          (by ring))
        (fun s ↦ (hw_deriv s).congr_deriv (by ring)) (sub_nonneg.mpr ht_ge)
      simpa [add_sub_cancel, sub_eq_add_neg, add_comm] using h
    · have h := logistic_eq_on_nonneg (-1)
        (f := fun s ↦ (γ (t₁ - s)).2) (g := fun s ↦ (symmAxisHeteroclinic (-s)).2)
        (by simp [ht₁, symmAxisHeteroclinic_snd]; norm_num)
        (fun s ↦ ((hy2_deriv (t₁ - s)).comp s
          (((hasDerivAt_const s t₁).sub (hasDerivAt_id s)).congr_deriv (zero_sub 1))).congr_deriv
          (by ring))
        (fun s ↦ ((hw_deriv (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring))
        (sub_nonneg.mpr ht_lt.le)
      have h1 : (γ (t₁ - (t₁ - t))).2 = (symmAxisHeteroclinic (-(t₁ - t))).2 := h
      rw [sub_sub_cancel] at h1
      exact h1.trans (congrArg (fun u ↦ (symmAxisHeteroclinic u).2) (by ring))
  exact Prod.ext (hfst_zero t) hEq

/-! ### 5. Second-Order Parameterization Method for the Origin's Unstable Manifold -/

/-- Second-order polynomial ansatz `U(s) = (a s², s + b s²)` parameterizing the unstable manifold
of the origin at `r = 1` tangent to `(0, 1)` in `(y₁, y₂)` coordinates. -/
def unstableQuadAnsatz (a b s : ℝ) : ℝ × ℝ :=
  (a * s ^ 2, s + b * s ^ 2)

theorem unstableQuadAnsatz_def (a b s : ℝ) :
    unstableQuadAnsatz a b s = (a * s ^ 2, s + b * s ^ 2) := by rfl
@[simp] theorem unstableQuadAnsatz_fst (a b s : ℝ) :
    (unstableQuadAnsatz a b s).1 = a * s ^ 2 := by rfl
@[simp] theorem unstableQuadAnsatz_snd (a b s : ℝ) :
    (unstableQuadAnsatz a b s).2 = s + b * s ^ 2 := by rfl

/-- Derivative of `unstableQuadAnsatz a b` with respect to the manifold parameter `s`. -/
theorem deriv_unstableQuadAnsatz (a b s : ℝ) :
    deriv (unstableQuadAnsatz a b) s = (2 * a * s, 1 + 2 * b * s) := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ a * u ^ 2) (2 * a * s) s :=
    ((hasDerivAt_pow 2 s).const_mul a).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u : ℝ ↦ u + b * u ^ 2) (1 + 2 * b * s) s :=
    ((hasDerivAt_id s).add ((hasDerivAt_pow 2 s).const_mul b)).congr_deriv (by ring)
  have hd : HasDerivAt (unstableQuadAnsatz a b) (2 * a * s, 1 + 2 * b * s) s := by
    rw [show unstableQuadAnsatz a b = fun u ↦ (a * u ^ 2, u + b * u ^ 2) by ext u <;> rfl]
    exact hd1.prodMk hd2
  exact hd.deriv

/-- Parameterization invariance residual `Y(U(s)) - s U'(s)` for `normalFormField k D` (`λ = 1`). -/
noncomputable def invarianceResidual (k D a b s : ℝ) : ℝ × ℝ :=
  normalFormField k D (unstableQuadAnsatz a b s) - s • deriv (unstableQuadAnsatz a b) s

theorem invarianceResidual_def (k D a b s : ℝ) :
    invarianceResidual k D a b s =
      normalFormField k D (unstableQuadAnsatz a b s) - s • deriv (unstableQuadAnsatz a b) s := by
  rfl

private lemma isBigO_cube_quad_add_cube_iff (c : ℝ) (P : ℝ → ℝ) (hP : Continuous P) :
    ((fun s : ℝ ↦ c * s ^ 2 + s ^ 3 * P s) =O[𝓝 0] fun s : ℝ ↦ s ^ 3) ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := isBigO_iff.mp h
    have hP_ev : ∀ᶠ s in 𝓝 (0 : ℝ), |P s| < |P 0| + 1 :=
      (hP.continuousAt.norm).eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hC.and hP_ev)
    by_contra hc
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    let B : ℝ := max C 0 + |P 0| + 1
    have hB_pos : 0 < B := by positivity
    let s : ℝ := min (δ / 2) (|c| / (2 * B))
    have hs_pos : 0 < s := lt_min (half_pos hδ_pos) (div_pos hc_pos (by positivity))
    have hs_lt_δ : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    obtain ⟨h1, h2⟩ := hball hs_lt_δ
    simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hs_pos] at h1
    have htri : |c| * s ^ 2 ≤ |c * s ^ 2 + s ^ 3 * P s| + |s ^ 3 * P s| := by
      calc |c| * s ^ 2 = |c * s ^ 2| := by rw [abs_mul, abs_of_pos (sq_pos_of_pos hs_pos)]
        _ = |(c * s ^ 2 + s ^ 3 * P s) - s ^ 3 * P s| := by ring_nf
        _ ≤ |c * s ^ 2 + s ^ 3 * P s| + |s ^ 3 * P s| := abs_sub _ _
    have hrem : |s ^ 3 * P s| ≤ (|P 0| + 1) * s ^ 3 := by
      rw [abs_mul, abs_pow, abs_of_pos hs_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right h2.le (by positivity)
    have hC_le : C * s ^ 3 ≤ max C 0 * s ^ 3 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hBs : B * s ≤ |c| / 2 := by
      calc B * s ≤ B * (|c| / (2 * B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB_pos.le
        _ = |c| / 2 := by field_simp [hB_pos.ne']
    have htot : |c| * s ^ 2 ≤ B * s * s ^ 2 := by
      change |c| * s ^ 2 ≤ (max C 0 + |P 0| + 1) * s * s ^ 2
      nlinarith [htri, h1, hrem, hC_le]
    nlinarith [htot, hBs, hc_pos, sq_pos_of_pos hs_pos]
  · rintro rfl
    refine IsBigO.of_bound (‖P 0‖ + 1) ?_
    filter_upwards [(hP.continuousAt.norm).eventually (ge_mem_nhds (lt_add_one _))] with s hs
    simp only [zero_mul, zero_add, norm_mul, mul_comm (‖P 0‖ + 1)]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

/-- Unique second-order parameterization jet (`Haro et al. 2016`): for `k ≠ 0` and `1 + 2 D ≠ 0`
(in particular for all `k > 0` and `D ≥ 0`), `Y(U(s)) - s U'(s) = O(s³)` as `s → 0` if and only if
`a = unstableQuadCoeffA k D` and `b = unstableQuadCoeffB k`. -/
theorem unstableQuadCoeff_iff_isBigO_cube {k D a b : ℝ} (hk : k ≠ 0) (hD : 1 + 2 * D ≠ 0) :
    (invarianceResidual k D a b =O[𝓝 0] fun s : ℝ ↦ s ^ 3) ↔
      a = unstableQuadCoeffA k D ∧ b = unstableQuadCoeffB k := by
  let c₁ : ℝ := -(1 + 2 * D) * a + (1 / (4 * k) - 1 / 4)
  let c₂ : ℝ := -b - (1 / (4 * k) + 1 / 4)
  let P₁ : ℝ → ℝ := fun s ↦
    (1 / (4 * k) - 1 / 4) * (2 * b + (a ^ 2 + b ^ 2) * s) -
      (1 / 2 + 1 / (2 * k)) * (a + a * b * s)
  let P₂ : ℝ → ℝ := fun s ↦
    -(1 / (4 * k) + 1 / 4) * (2 * b + (a ^ 2 + b ^ 2) * s) -
      (1 / 2 - 1 / (2 * k)) * (a + a * b * s)
  have hR1 : ∀ s : ℝ, (invarianceResidual k D a b s).1 = c₁ * s ^ 2 + s ^ 3 * P₁ s := fun s ↦ by
    rw [invarianceResidual_def, deriv_unstableQuadAnsatz]
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, normalFormField_fst,
      unstableQuadAnsatz_fst, unstableQuadAnsatz_snd, c₁, P₁]; ring
  have hR2 : ∀ s : ℝ, (invarianceResidual k D a b s).2 = c₂ * s ^ 2 + s ^ 3 * P₂ s := fun s ↦ by
    rw [invarianceResidual_def, deriv_unstableQuadAnsatz]
    simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, normalFormField_snd,
      unstableQuadAnsatz_fst, unstableQuadAnsatz_snd, c₂, P₂]; ring
  have hprod : (invarianceResidual k D a b =O[𝓝 0] fun s : ℝ ↦ s ^ 3) ↔
      ((fun s ↦ (invarianceResidual k D a b s).1) =O[𝓝 0] fun s : ℝ ↦ s ^ 3) ∧
      ((fun s ↦ (invarianceResidual k D a b s).2) =O[𝓝 0] fun s : ℝ ↦ s ^ 3) := by
    simp only [isBigO_iff]
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨⟨C, ?_⟩, ⟨C, ?_⟩⟩
      · filter_upwards [hC] with s hs
        exact (le_max_left _ _).trans hs
      · filter_upwards [hC] with s hs
        exact (le_max_right _ _).trans hs
    · rintro ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
      refine ⟨max C₁ C₂, ?_⟩
      filter_upwards [hC₁, hC₂] with s hs1 hs2
      rw [Prod.norm_def]
      exact max_le (hs1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        (hs2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  rw [hprod, show (fun s ↦ (invarianceResidual k D a b s).1) = fun s ↦ c₁ * s ^ 2 + s ^ 3 * P₁ s
      from funext hR1,
    show (fun s ↦ (invarianceResidual k D a b s).2) = fun s ↦ c₂ * s ^ 2 + s ^ 3 * P₂ s
      from funext hR2,
    isBigO_cube_quad_add_cube_iff c₁ P₁ (by fun_prop),
    isBigO_cube_quad_add_cube_iff c₂ P₂ (by fun_prop)]
  have hc1_iff : c₁ = 0 ↔ a = unstableQuadCoeffA k D := by
    have hid : c₁ = -(1 + 2 * D) * (a - unstableQuadCoeffA k D) := by
      change -(1 + 2 * D) * a + (1 / (4 * k) - 1 / 4) = _; rw [unstableQuadCoeffA_def]
      field_simp [hk, hD]; ring
    rw [hid, mul_eq_zero, neg_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hD, fun h ↦ Or.inr h⟩
  have hc2_iff : c₂ = 0 ↔ b = unstableQuadCoeffB k := by
    have hid : c₂ = -(b - unstableQuadCoeffB k) := by
      change -b - (1 / (4 * k) + 1 / 4) = _; rw [unstableQuadCoeffB_def]
      field_simp [hk]; ring
    rw [hid, neg_eq_zero, sub_eq_zero]
  rw [hc1_iff, hc2_iff]

/-- For `k > 0` and `D ≥ 0`, `unstableQuadCoeffA k D > 0` iff `k < 1` (bending toward `y₁ > 0`). -/
theorem unstableQuadCoeffA_pos_iff {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) :
    0 < unstableQuadCoeffA k D ↔ k < 1 := by
  rw [unstableQuadCoeffA_def]
  have hden : 0 < 4 * k * (1 + 2 * D) := mul_pos (mul_pos (by norm_num) hk) (by linarith [hD])
  rw [div_pos_iff_of_pos_right hden, sub_pos]

/-- For `k > 0` and `D ≥ 0`, `unstableQuadCoeffA k D < 0` iff `1 < k` (bending toward `y₁ < 0`). -/
theorem unstableQuadCoeffA_neg_iff {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) :
    unstableQuadCoeffA k D < 0 ↔ 1 < k := by
  rw [unstableQuadCoeffA_def]
  have hden : 0 < 4 * k * (1 + 2 * D) := mul_pos (mul_pos (by norm_num) hk) (by linarith [hD])
  rw [div_neg_iff, sub_neg]
  exact ⟨fun h ↦ (h.resolve_left (by rintro ⟨_, hd⟩; linarith)).1,
    fun hk1 ↦ Or.inr ⟨hk1, hden⟩⟩

/-- At symmetric carrying capacity `k = 1`, `unstableQuadCoeffA 1 D = 0`. -/
@[simp] theorem unstableQuadCoeffA_one (D : ℝ) : unstableQuadCoeffA 1 D = 0 := by
  rw [unstableQuadCoeffA_def]; simp

end Papers.arxiv_2308_01364
