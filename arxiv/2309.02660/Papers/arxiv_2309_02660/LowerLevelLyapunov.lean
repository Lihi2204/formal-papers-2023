module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Jingzhe Wang, Xiaohua Zhou, Yijie
   Mao, "A Bi-level Globalization Strategy for Non-convex Consensus ADMM and ALADIN",
   arXiv:2309.02660, https://arxiv.org/abs/2309.02660. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_02660/README.md.
-/

public import Papers.arxiv_2309_02660.Algorithms
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bi-level Consensus ADMM and ALADIN: Lower-Level Lyapunov Analysis

Formalization of Theorem 3 and Appendix E of Xu Du,
Jingzhe Wang, Xiaohua Zhou, and Yijie Mao, *"A Bi-level Globalization Strategy for Non-convex
Consensus ADMM and ALADIN"* (`arXiv:2309.02660`):

1. **Lyapunov function & positive definiteness (`\eqref{eq: lya}`)**: `lyapunovFun`, inverse
   positive definiteness `posDef_inv_of_posDef`, nonnegativity `lyapunovFun_nonneg`, definiteness
   characterization `lyapunovFun_eq_zero_iff`, and scalar-identity specialization
   `lyapunovFun_smul_one`.
2. **Step-2/Step-3 midpoint identity**: `caladin_midpoint_eq`, relating the
   local primal iterate $x_i^+$ to the primal and dual midpoints $\frac{1}{2}(y + y^+)$ and
   $\frac{1}{2} B_i^{-1}(\lambda_i^+ - \lambda_i)$.
3. **Exact unconditional Lyapunov identity (`\eqref{eq: equivalent}`–`\eqref{eq: middle2}`)**:
   `lyapunovFun_sub_eq`, expressing $\mathcal{L}(y^+, \lambda^+) - \mathcal{L}(y, \lambda)$ in
   terms of the inner-product sum
   $4 \sum_i \langle \lambda_i - \lambda_i^* + B_i(x_i^+ - y), x_i^+ - y^* \rangle$ and the two
   dual-balance boundary terms $-2 \langle \sum_i \lambda_i^+, y^+ - y^* \rangle$ and
   $-2 \langle \sum_i \lambda_i, y - y^* \rangle$.
4. **Repaired Theorem 3**: gradient monotonicity lemmas `convexOn_grad_mono`
   and `strongConvexOn_grad_mono`, inductive dual-balance preservation
   `sum_consensusDualCaladin_zero_beta` for $\beta = 0$, monotone Lyapunov decrease
   `theorem_lyapunov_nonincreasing` for convex proximal subproblems, and strict descent
   `theorem_lyapunov_strict_decrease_of_strongConvex` for strongly convex subproblems.

## Main declarations

- `lyapunovFun`, `posDef_inv_of_posDef`, `lyapunovFun_nonneg`, `lyapunovFun_eq_zero_iff`,
  `lyapunovFun_smul_one`.
- `caladin_midpoint_eq`, `lyapunovFun_sub_eq`.
- `convexOn_grad_mono`, `strongConvexOn_grad_mono`, `sum_consensusDualCaladin_zero_beta`,
  `theorem_lyapunov_nonincreasing`, `theorem_lyapunov_strict_decrease_of_strongConvex`.

## Source correspondence

- `\label{the: lya}`, `\eqref{eq: lya}`: `lyapunovFun`, `lyapunovFun_nonneg`,
  `lyapunovFun_eq_zero_iff`, `theorem_lyapunov_nonincreasing`,
  `theorem_lyapunov_strict_decrease_of_strongConvex`.
- `\label{app: lya}`, `\eqref{eq: equivalent}`, `\eqref{eq: middle}`, `\eqref{eq: middle2}`:
  `caladin_midpoint_eq`, `lyapunovFun_sub_eq`.

## Formalization Notes

Theorem 3 and Appendix E omit the explicit hypotheses
$\beta = 0$, $\sum_{i=1}^N \lambda_i = 0$, and exact local subproblem stationarity
$\nabla F_i^z(x_i^+) + \lambda_i + B_i(x_i^+ - y) = 0$ (whereas Algorithm 1 Step 1 uses the
linearized update at $y$). `lyapunovFun_sub_eq` isolates the exact unconditional identity, and
`theorem_lyapunov_nonincreasing` / `theorem_lyapunov_strict_decrease_of_strongConvex` prove the
repaired statements under these explicit hypotheses (see `Errata.lean` for counterexamples when
these hypotheses are omitted).
-/

@[expose] public section

namespace Papers.arxiv_2309_02660

open Filter Matrix Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. Positive Definite Inverses and the Lower-Level Lyapunov Function -/

section LyapunovDef

section SymmQuadDiff

variable {κ : Type*} [Fintype κ]

/-- Difference of symmetric quadratic forms `quadForm M u - quadForm M v`. -/
lemma quadForm_sub_quadForm_eq {M : Matrix κ κ ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ κ) :
    quadForm M u - quadForm M v = ⟪u + v, mulVecLp M (u - v)⟫_ℝ := by
  rw [quadForm_eq_inner, quadForm_eq_inner, mulVecLp_sub, inner_add_left, inner_sub_right,
    inner_sub_right, inner_mulVecLp_comm hM v u]
  ring

end SymmQuadDiff

section InvPosDef

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The inverse of a real symmetric positive definite matrix is symmetric positive definite. -/
theorem posDef_inv_of_posDef {B : Matrix κ κ ℝ} (hB : B.PosDef) : B⁻¹.PosDef := by
  have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB.isUnit
  have hherm : B⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hB.isHermitian.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  let w : κ → ℝ := B⁻¹ *ᵥ v
  have hBw : B *ᵥ w = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv B hdet, one_mulVec]
  have hw : w ≠ 0 := fun h ↦ hv (by rw [← hBw, h, mulVec_zero])
  have hpos : 0 < star w ⬝ᵥ (B *ᵥ w) := hB.dotProduct_mulVec_pos hw
  have heq : star v ⬝ᵥ (B⁻¹ *ᵥ v) = star w ⬝ᵥ (B *ᵥ w) := by
    simp only [star_trivial]
    rw [hBw, dotProduct_comm]
  rwa [heq]

end InvPosDef

section LyapunovProps

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Lower-level Lyapunov function `\eqref{eq: lya}`:
$\mathcal{L}(y, \lambda) = \sum_{i \in \iota} \|y - y^*\|_{B_i}^2 +
\sum_{i \in \iota} \|\lambda_i - \lambda_i^*\|_{B_i^{-1}}^2$. -/
noncomputable def lyapunovFun (B : ι → Matrix κ κ ℝ) (yStar : EuclideanSpace ℝ κ)
    (lamStar : ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) : ℝ :=
  ∑ i : ι, quadForm (B i) (y - yStar) + ∑ i : ι, quadForm (B i)⁻¹ (lam i - lamStar i)

lemma lyapunovFun_def (B : ι → Matrix κ κ ℝ) (yStar : EuclideanSpace ℝ κ)
    (lamStar : ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) :
    lyapunovFun B yStar lamStar y lam =
      ∑ i : ι, quadForm (B i) (y - yStar) + ∑ i : ι, quadForm (B i)⁻¹ (lam i - lamStar i) := rfl

@[simp, grind =] lemma lyapunovFun_self (B : ι → Matrix κ κ ℝ) (yStar : EuclideanSpace ℝ κ)
    (lamStar : ι → EuclideanSpace ℝ κ) :
    lyapunovFun B yStar lamStar yStar lamStar = 0 := by
  simp [lyapunovFun_def]

/-- Nonnegativity of `lyapunovFun` when each `B i` is positive definite. -/
theorem lyapunovFun_nonneg {B : ι → Matrix κ κ ℝ} (hB : ∀ i, (B i).PosDef)
    (yStar : EuclideanSpace ℝ κ) (lamStar : ι → EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    0 ≤ lyapunovFun B yStar lamStar y lam := by
  rw [lyapunovFun_def]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ quadForm_nonneg_of_posSemidef (hB i).posSemidef _)
    (Finset.sum_nonneg fun i _ ↦
      quadForm_nonneg_of_posSemidef (posDef_inv_of_posDef (hB i)).posSemidef _)

/-- Positive definiteness of `lyapunovFun`: when `Nonempty ι` and `∀ i, (B i).PosDef`,
`lyapunovFun B yStar lamStar y lam = 0` holds if and only if `y = yStar` and `lam = lamStar`. -/
theorem lyapunovFun_eq_zero_iff [Nonempty ι] {B : ι → Matrix κ κ ℝ} (hB : ∀ i, (B i).PosDef)
    (yStar : EuclideanSpace ℝ κ) (lamStar : ι → EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    lyapunovFun B yStar lamStar y lam = 0 ↔ y = yStar ∧ lam = lamStar := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [lyapunovFun_def, add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ quadForm_nonneg_of_posSemidef (hB i).posSemidef _)
      (Finset.sum_nonneg fun i _ ↦
        quadForm_nonneg_of_posSemidef (posDef_inv_of_posDef (hB i)).posSemidef _)] at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      quadForm_nonneg_of_posSemidef (hB i).posSemidef _] at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      quadForm_nonneg_of_posSemidef (posDef_inv_of_posDef (hB i)).posSemidef _] at h
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    have hy : y = yStar := by
      by_contra hne
      have hpos := quadForm_pos_of_posDef (hB i₀) (sub_ne_zero.mpr hne)
      have hzero := h.1 i₀ (Finset.mem_univ i₀)
      linarith
    have hlam : lam = lamStar := by
      funext i
      by_contra hne
      have hpos := quadForm_pos_of_posDef (posDef_inv_of_posDef (hB i)) (sub_ne_zero.mpr hne)
      have hzero := h.2 i (Finset.mem_univ i)
      linarith
    exact ⟨hy, hlam⟩
  · rintro ⟨hy, hlam⟩
    rw [hy, hlam]
    exact lyapunovFun_self B yStar lamStar

/-- Specialization of `lyapunovFun` to isotropic matrices $B_i = \rho I$ ($\rho \ne 0$). -/
theorem lyapunovFun_smul_one {ρ : ℝ} (hρ : ρ ≠ 0) (yStar : EuclideanSpace ℝ κ)
    (lamStar : ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) :
    lyapunovFun (fun _ ↦ ρ • (1 : Matrix κ κ ℝ)) yStar lamStar y lam =
      (Fintype.card ι : ℝ) * ρ * ‖y - yStar‖ ^ 2 +
        ρ⁻¹ * ∑ i : ι, ‖lam i - lamStar i‖ ^ 2 := by
  simp only [lyapunovFun_def, quadForm_smul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, inv_smul_one_eq hρ, ← Finset.mul_sum]
  ring

end LyapunovProps

end LyapunovDef

/-! ### 2. Step-2/Step-3 Midpoint Identity and Exact Lyapunov Difference Identity -/

section LyapunovIdentity

section Midpoint

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Step-2/Step-3 midpoint identity from Appendix E (`\label{app: lya}`, line 1194): when
`g = approxSubgrad B y xPlus lam`, `lamPlus = consensusDualCaladin B g xPlus yPlus`, and
`(B i).PosDef`, we have $2 x_i^+ = B_i^{-1}(\lambda_i^+ - \lambda_i) + (y + y^+)$ and
$\lambda_i + B_i(x_i^+ - y) = \frac{1}{2}(\lambda_i + \lambda_i^+) + \frac{1}{2} B_i(y^+ - y)$.
-/
theorem caladin_midpoint_eq {B : ι → Matrix κ κ ℝ} {i : ι} (hB : (B i).PosDef)
    {y yPlus : EuclideanSpace ℝ κ} {xPlus lam g lamPlus : ι → EuclideanSpace ℝ κ}
    (hg : g = approxSubgrad B y xPlus lam)
    (hlamPlus : lamPlus = consensusDualCaladin B g xPlus yPlus) :
    2 • xPlus i = mulVecLp (B i)⁻¹ (lamPlus i - lam i) + (y + yPlus) ∧
      lam i + mulVecLp (B i) (xPlus i - y) =
        (1 / 2 : ℝ) • (lam i + lamPlus i) + (1 / 2 : ℝ) • mulVecLp (B i) (yPlus - y) := by
  have hdiff_lam : lamPlus i - lam i = mulVecLp (B i) (2 • xPlus i - (y + yPlus)) := by
    rw [hlamPlus, consensusDualCaladin_apply, hg, approxSubgrad_apply]
    have h1 : mulVecLp (B i) (xPlus i - yPlus) - (mulVecLp (B i) (y - xPlus i) - lam i) - lam i =
        mulVecLp (B i) (xPlus i - yPlus) - mulVecLp (B i) (y - xPlus i) := by abel
    rw [h1, ← mulVecLp_sub]
    congr 1
    module
  have hmid : 2 • xPlus i = mulVecLp (B i)⁻¹ (lamPlus i - lam i) + (y + yPlus) := by
    rw [hdiff_lam, mulVecLp_inv_mulVecLp hB]
    module
  refine ⟨hmid, ?_⟩
  have h2 : 2 • (lam i + mulVecLp (B i) (xPlus i - y)) =
      (lam i + lamPlus i) + mulVecLp (B i) (yPlus - y) := by
    have hvec : 2 • (xPlus i - y) = mulVecLp (B i)⁻¹ (lamPlus i - lam i) + (yPlus - y) := by
      calc 2 • (xPlus i - y) = 2 • xPlus i - 2 • y := smul_sub 2 (xPlus i) y
        _ = (mulVecLp (B i)⁻¹ (lamPlus i - lam i) + (y + yPlus)) - 2 • y := by rw [hmid]
        _ = mulVecLp (B i)⁻¹ (lamPlus i - lam i) + (yPlus - y) := by module
    have hmul2 : mulVecLp (B i) (2 • (xPlus i - y)) = 2 • mulVecLp (B i) (xPlus i - y) := by
      simp only [two_smul, mulVecLp_add]
    calc 2 • (lam i + mulVecLp (B i) (xPlus i - y))
        = 2 • lam i + mulVecLp (B i) (2 • (xPlus i - y)) := by
            rw [smul_add, hmul2]
      _ = 2 • lam i + mulVecLp (B i) (mulVecLp (B i)⁻¹ (lamPlus i - lam i) + (yPlus - y)) := by
            rw [hvec]
      _ = 2 • lam i + (lamPlus i - lam i) + mulVecLp (B i) (yPlus - y) := by
            rw [mulVecLp_add, mulVecLp_mulVecLp_inv hB, add_assoc]
      _ = (lam i + lamPlus i) + mulVecLp (B i) (yPlus - y) := by
            congr 1; module
  have hhalf : (1 / 2 : ℝ) • (2 • (lam i + mulVecLp (B i) (xPlus i - y))) =
      lam i + mulVecLp (B i) (xPlus i - y) := by
    simp only [two_smul, smul_add]
    module
  calc lam i + mulVecLp (B i) (xPlus i - y)
      = (1 / 2 : ℝ) • (2 • (lam i + mulVecLp (B i) (xPlus i - y))) := hhalf.symm
    _ = (1 / 2 : ℝ) • ((lam i + lamPlus i) + mulVecLp (B i) (yPlus - y)) := by rw [h2]
    _ = (1 / 2 : ℝ) • (lam i + lamPlus i) + (1 / 2 : ℝ) • mulVecLp (B i) (yPlus - y) :=
          smul_add _ _ _

end Midpoint

section ExactDiff

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Exact unconditional one-step Lyapunov difference identity (Appendix E,
`\eqref{eq: equivalent}`–`\eqref{eq: middle2}`): for positive definite $B_i$,
$g = \mathrm{approxSubgrad}(B, y, x^+, \lambda)$,
$\lambda^+ = \mathrm{consensusDualCaladin}(B, g, x^+, y^+)$, and $\sum_i \lambda_i^* = 0$,
$$\mathcal{L}(y^+, \lambda^+) - \mathcal{L}(y, \lambda) =
4 \sum_i \langle \lambda_i - \lambda_i^* + B_i(x_i^+ - y), x_i^+ - y^* \rangle
- 2 \langle \sum_i \lambda_i^+, y^+ - y^* \rangle - 2 \langle \sum_i \lambda_i, y - y^* \rangle.$$
-/
theorem lyapunovFun_sub_eq {B : ι → Matrix κ κ ℝ} (hB : ∀ i, (B i).PosDef)
    (yStar : EuclideanSpace ℝ κ) {y yPlus : EuclideanSpace ℝ κ}
    {lamStar lam xPlus g lamPlus : ι → EuclideanSpace ℝ κ}
    (hlamStar : ∑ i : ι, lamStar i = 0)
    (hg : g = approxSubgrad B y xPlus lam)
    (hlamPlus : lamPlus = consensusDualCaladin B g xPlus yPlus) :
    lyapunovFun B yStar lamStar yPlus lamPlus - lyapunovFun B yStar lamStar y lam =
      4 * ∑ i : ι, ⟪lam i - lamStar i + mulVecLp (B i) (xPlus i - y), xPlus i - yStar⟫_ℝ -
        2 * ⟪∑ i : ι, lamPlus i, yPlus - yStar⟫_ℝ -
        2 * ⟪∑ i : ι, lam i, y - yStar⟫_ℝ := by
  have hterm : ∀ i : ι,
      (quadForm (B i) (yPlus - yStar) - quadForm (B i) (y - yStar)) +
        (quadForm (B i)⁻¹ (lamPlus i - lamStar i) - quadForm (B i)⁻¹ (lam i - lamStar i)) =
      4 * ⟪lam i - lamStar i + mulVecLp (B i) (xPlus i - y), xPlus i - yStar⟫_ℝ -
        2 * ⟪lamPlus i, yPlus - yStar⟫_ℝ - 2 * ⟪lam i, y - yStar⟫_ℝ +
        2 * ⟪lamStar i, (y - yStar) + (yPlus - yStar)⟫_ℝ := fun i ↦ by
    obtain ⟨hmid1, hmid2⟩ := caladin_midpoint_eq (hB i) hg hlamPlus
    have hsym : (B i).IsSymm := (hB i).isHermitian.isSymm
    have hsym_inv : (B i)⁻¹.IsSymm := (posDef_inv_of_posDef (hB i)).isHermitian.isSymm
    have hq1 : quadForm (B i) (yPlus - yStar) - quadForm (B i) (y - yStar) =
        ⟪(y - yStar) + (yPlus - yStar), mulVecLp (B i) (yPlus - y)⟫_ℝ := by
      rw [quadForm_sub_quadForm_eq hsym]
      congr 1
      · module
      · congr 1; module
    have hq2 : quadForm (B i)⁻¹ (lamPlus i - lamStar i) - quadForm (B i)⁻¹ (lam i - lamStar i) =
        ⟪lam i + lamPlus i - 2 • lamStar i, mulVecLp (B i)⁻¹ (lamPlus i - lam i)⟫_ℝ := by
      rw [quadForm_sub_quadForm_eq hsym_inv]
      congr 1
      · module
      · congr 1; module
    have hBy : mulVecLp (B i) (yPlus - y) =
        (lam i - lamPlus i) + 2 • mulVecLp (B i) (xPlus i - y) := by
      have h2 := congrArg (fun v ↦ (2 : ℝ) • v) hmid2
      simp only [smul_add, smul_smul] at h2
      norm_num at h2
      calc mulVecLp (B i) (yPlus - y)
          = (lam i + lamPlus i + mulVecLp (B i) (yPlus - y)) - (lam i + lamPlus i) := by module
        _ = ((2 : ℝ) • lam i + (2 : ℝ) • mulVecLp (B i) (xPlus i - y)) -
              (lam i + lamPlus i) := by simp only [mulVecLp_sub, ← h2]
        _ = (lam i - lamPlus i) + 2 • mulVecLp (B i) (xPlus i - y) := by module
    have hBinv : mulVecLp (B i)⁻¹ (lamPlus i - lam i) =
        2 • (xPlus i - yStar) - ((y - yStar) + (yPlus - yStar)) := by
      have h1 : mulVecLp (B i)⁻¹ (lamPlus i - lam i) = 2 • xPlus i - (y + yPlus) :=
        eq_of_sub_eq_zero (by rw [hmid1]; module)
      rw [h1]
      module
    have hlamPlus_eq : lamPlus i =
        lam i + 2 • mulVecLp (B i) (xPlus i - y) - mulVecLp (B i) (yPlus - y) := by
      rw [hBy]; module
    set A := y - yStar
    set C := yPlus - yStar
    set D := xPlus i - yStar
    set W := mulVecLp (B i) (xPlus i - y)
    have hcross : ⟪A + C, W⟫_ℝ - ⟪mulVecLp (B i) (yPlus - y), D⟫_ℝ =
        ⟪A, lamPlus i⟫_ℝ - ⟪A, lam i⟫_ℝ := by
      have hvec_eq : 2 • D - (A + C) = 2 • xPlus i - (y + yPlus) := by
        dsimp only [A, C, D]; module
      have hB_mid : mulVecLp (B i) (2 • xPlus i - (y + yPlus)) = lamPlus i - lam i := by
        rw [hmid1, add_sub_cancel_right, mulVecLp_mulVecLp_inv (hB i)]
      have h1 : ⟪A + C, W⟫_ℝ =
          ⟪A + C, mulVecLp (B i) D⟫_ℝ - ⟪A + C, mulVecLp (B i) A⟫_ℝ := by
        have hsub : xPlus i - y = D - A := by dsimp only [A, D]; module
        dsimp only [W]
        rw [hsub, mulVecLp_sub, inner_sub_right]
      have h2 : ⟪mulVecLp (B i) (yPlus - y), D⟫_ℝ =
          ⟪yPlus - y, mulVecLp (B i) D⟫_ℝ := by
        rw [real_inner_comm D (mulVecLp (B i) (yPlus - y)), inner_mulVecLp_comm hsym]
      have h3 : ⟪A + C, mulVecLp (B i) A⟫_ℝ =
          ⟪A, mulVecLp (B i) (A + C)⟫_ℝ :=
        inner_mulVecLp_comm hsym _ _
      have h4 : ⟪A + C, mulVecLp (B i) D⟫_ℝ - ⟪yPlus - y, mulVecLp (B i) D⟫_ℝ =
          ⟪A, mulVecLp (B i) (2 • D)⟫_ℝ := by
        have hdiffAC : A + C - (yPlus - y) = 2 • A := by dsimp only [A, C]; module
        rw [← inner_sub_left, hdiffAC]
        simp only [two_smul, inner_add_left, inner_add_right, mulVecLp_add,
          inner_mulVecLp_comm hsym A D]
      have h5 : ⟪A + C, W⟫_ℝ - ⟪mulVecLp (B i) (yPlus - y), D⟫_ℝ =
          ⟪A, mulVecLp (B i) (2 • D)⟫_ℝ - ⟪A, mulVecLp (B i) (A + C)⟫_ℝ := by
        linarith
      rw [h5, ← inner_sub_right, ← mulVecLp_sub, hvec_eq, hB_mid, inner_sub_right]
    have hinner1 : ⟪A + C, (lam i - lamPlus i) + 2 • W⟫_ℝ =
        ⟪A, lam i⟫_ℝ - ⟪A, lamPlus i⟫_ℝ + ⟪C, lam i⟫_ℝ - ⟪C, lamPlus i⟫_ℝ +
          2 * ⟪A + C, W⟫_ℝ := by
      simp only [two_smul, inner_add_right, inner_sub_right, inner_add_left]
      ring
    have hinner2 : ⟪lam i + lamPlus i - 2 • lamStar i, 2 • D - (A + C)⟫_ℝ =
        2 * ⟪lam i + lamPlus i - 2 • lamStar i, D⟫_ℝ -
          (⟪lam i, A⟫_ℝ + ⟪lam i, C⟫_ℝ + ⟪lamPlus i, A⟫_ℝ + ⟪lamPlus i, C⟫_ℝ) +
          2 * ⟪lamStar i, A + C⟫_ℝ := by
      simp only [two_smul, inner_sub_right, inner_sub_left, inner_add_left, inner_add_right]
      ring
    have hinner3 : 2 * ⟪lam i + lamPlus i - 2 • lamStar i, D⟫_ℝ =
        4 * ⟪lam i - lamStar i + W, D⟫_ℝ - 2 * ⟪mulVecLp (B i) (yPlus - y), D⟫_ℝ := by
      have hdecomp : lam i + lamPlus i - 2 • lamStar i =
          2 • (lam i - lamStar i + W) - mulVecLp (B i) (yPlus - y) := by
        rw [hlamPlus_eq]; module
      rw [hdecomp]
      simp only [two_smul, inner_sub_left, inner_add_left]
      ring
    rw [hq1, hq2, hBy, hBinv, hinner1, hinner2, hinner3,
      real_inner_comm A (lam i), real_inner_comm C (lam i),
      real_inner_comm A (lamPlus i), real_inner_comm C (lamPlus i)]
    linarith [hcross]
  rw [lyapunovFun_def, lyapunovFun_def]
  have hsum : (∑ i : ι, quadForm (B i) (yPlus - yStar) +
        ∑ i : ι, quadForm (B i)⁻¹ (lamPlus i - lamStar i)) -
      (∑ i : ι, quadForm (B i) (y - yStar) +
        ∑ i : ι, quadForm (B i)⁻¹ (lam i - lamStar i)) =
      ∑ i : ι, ((quadForm (B i) (yPlus - yStar) - quadForm (B i) (y - yStar)) +
        (quadForm (B i)⁻¹ (lamPlus i - lamStar i) - quadForm (B i)⁻¹ (lam i - lamStar i))) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
    hlamStar, inner_zero_left, mul_zero, add_zero]

end ExactDiff

end LyapunovIdentity

/-! ### 3. Convex Gradient Monotonicity and Repaired Theorem 3 -/

section Theorem3

section GradMono

variable {κ : Type*} [Fintype κ]

/-- Tangent lower bound for a convex function on `Set.univ` at a differentiable point. -/
lemma convexOn_tangent_le {φ : EuclideanSpace ℝ κ → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (a b : EuclideanSpace ℝ κ) (ha : DifferentiableAt ℝ φ a) :
    φ a + ⟪∇ φ a, b - a⟫_ℝ ≤ φ b := by
  let ψ : ℝ → ℝ := fun t ↦ φ (a + t • (b - a))
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun s _ t _ u v hu hv huv ↦ ?_⟩
    simp only [ψ, smul_eq_mul]
    have hpt : a + (u * s + v * t) • (b - a) =
        u • (a + s • (b - a)) + v • (a + t • (b - a)) := by
      have h1 : a = (u + v) • a := by rw [huv, one_smul]
      calc a + (u * s + v * t) • (b - a)
          = (u + v) • a + (u * s + v * t) • (b - a) := by rw [← h1]
        _ = u • (a + s • (b - a)) + v • (a + t • (b - a)) := by module
    rw [hpt]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv
  have hline : HasDerivAt (fun t : ℝ ↦ a + t • (b - a)) (b - a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ) |>.smul_const (b - a)).const_add a
  have ha0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (∇ φ a))
      (a + (0 : ℝ) • (b - a)) := by
    simpa using ha.hasGradientAt.hasFDerivAt
  have hψ_deriv : HasDerivAt ψ ⟪∇ φ a, b - a⟫_ℝ 0 := by
    change HasDerivAt (φ ∘ fun t : ℝ ↦ a + t • (b - a))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (∇ φ a)) (b - a)) 0
    exact ha0.comp_hasDerivAt 0 hline
  have hsl : deriv ψ 0 ≤ slope ψ 0 1 :=
    hψ_conv.deriv_le_slope (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
      hψ_deriv.differentiableAt
  rw [hψ_deriv.deriv, slope_def_field] at hsl
  have hψ0 : ψ 0 = φ a := by simp [ψ]
  have hψ1 : ψ 1 = φ b := by simp [ψ]
  rw [hψ0, hψ1, sub_zero, div_one] at hsl
  linarith

/-- Gradient monotonicity for convex functions on `Set.univ`:
$0 \le \langle \nabla \varphi(a) - \nabla \varphi(b), a - b \rangle$. -/
theorem convexOn_grad_mono {φ : EuclideanSpace ℝ κ → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (a b : EuclideanSpace ℝ κ) (ha : DifferentiableAt ℝ φ a) (hb : DifferentiableAt ℝ φ b) :
    0 ≤ ⟪∇ φ a - ∇ φ b, a - b⟫_ℝ := by
  have h1 := convexOn_tangent_le hconv a b ha
  have h2 := convexOn_tangent_le hconv b a hb
  have hneg : ⟪∇ φ a, b - a⟫_ℝ = -⟪∇ φ a, a - b⟫_ℝ := by
    rw [show b - a = -(a - b) by abel, inner_neg_right]
  rw [inner_sub_left]
  linarith

/-- Strong gradient monotonicity for `μ`-strongly convex functions on `Set.univ`:
$\mu \|a - b\|^2 \le \langle \nabla \varphi(a) - \nabla \varphi(b), a - b \rangle$. -/
theorem strongConvexOn_grad_mono {φ : EuclideanSpace ℝ κ → ℝ} {μ : ℝ}
    (hsc : StrongConvexOn Set.univ μ φ) (a b : EuclideanSpace ℝ κ)
    (ha : DifferentiableAt ℝ φ a) (hb : DifferentiableAt ℝ φ b) :
    μ * ‖a - b‖ ^ 2 ≤ ⟪∇ φ a - ∇ φ b, a - b⟫_ℝ := by
  have hconv : ConvexOn ℝ Set.univ (proxObj φ 0 (-μ)) := by
    have h := strongConvexOn_iff_convex.mp hsc
    convert h using 1
    ext x
    rw [proxObj_def, sub_zero]
    ring
  have hmono := convexOn_grad_mono hconv a b (differentiableAt_proxObj (-μ) ha)
    (differentiableAt_proxObj (-μ) hb)
  rw [gradient_proxObj (-μ) ha, gradient_proxObj (-μ) hb, sub_zero, sub_zero] at hmono
  have heq : (∇ φ a + (-μ) • a) - (∇ φ b + (-μ) • b) = (∇ φ a - ∇ φ b) - μ • (a - b) := by
    module
  rw [heq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hmono
  linarith

end GradMono

section MainTheorem3

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]

/-- Inductive preservation of dual balance $\sum_{i \in \iota} \lambda_i^+ = 0$ in the consensus
QP step (`\eqref{eq: y_ALADIN}`) when $\beta = 0$. -/
theorem sum_consensusDualCaladin_zero_beta {B : ι → Matrix κ κ ℝ} (hB : ∀ i, (B i).PosDef)
    (g : ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (xPlus : ι → EuclideanSpace ℝ κ) :
    ∑ i : ι, consensusDualCaladin B g xPlus (consensusStepCaladin B g 0 y xPlus) i = 0 := by
  have hstat := (consensusStepCaladin_stationarity hB g (le_refl 0) y xPlus).2
  simpa using hstat

/-- **Repaired Theorem 3 (convex case)**: under positive definite $B_i$,
$\beta = 0$, dual balance $\sum_i \lambda_i = 0$, lower-level KKT optimality
`IsLowerLevelKKT f z γ yStar lamStar`, exact local subproblem stationarity
$\nabla F_i^z(x_i^+) + \lambda_i + B_i(x_i^+ - y) = 0$, and convexity of each $F_i^z$:
1. Dual balance is preserved inductively: $\sum_i \lambda_i^+ = 0$.
2. The Lyapunov function `\eqref{eq: lya}` is nonincreasing:
   $\mathcal{L}(y^+, \lambda^+) \le \mathcal{L}(y, \lambda)$. -/
theorem theorem_lyapunov_nonincreasing {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z : EuclideanSpace ℝ κ} {γ : ℝ} {B : ι → Matrix κ κ ℝ}
    {yStar y yPlus : EuclideanSpace ℝ κ} {lamStar lam xPlus g lamPlus : ι → EuclideanSpace ℝ κ}
    (hB : ∀ i, (B i).PosDef)
    (hlam : ∑ i : ι, lam i = 0)
    (hkkt : IsLowerLevelKKT f z γ yStar lamStar)
    (hg : g = approxSubgrad B y xPlus lam)
    (hyPlus : yPlus = consensusStepCaladin B g 0 y xPlus)
    (hlamPlus : lamPlus = consensusDualCaladin B g xPlus yPlus)
    (hdiff : ∀ i, DifferentiableAt ℝ (f i) (xPlus i))
    (hstat : ∀ i, ∇ (proxObj (f i) z γ) (xPlus i) + lam i + mulVecLp (B i) (xPlus i - y) = 0)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (proxObj (f i) z γ)) :
    ∑ i : ι, lamPlus i = 0 ∧
      lyapunovFun B yStar lamStar yPlus lamPlus ≤ lyapunovFun B yStar lamStar y lam := by
  have hlamPlus_sum : ∑ i : ι, lamPlus i = 0 := by
    rw [hlamPlus, hyPlus]
    exact sum_consensusDualCaladin_zero_beta hB g y xPlus
  refine ⟨hlamPlus_sum, ?_⟩
  have hlyap := lyapunovFun_sub_eq hB yStar hkkt.2.2 hg hlamPlus
  simp only [hlamPlus_sum, hlam, inner_zero_left, mul_zero, sub_zero] at hlyap
  have hnonpos : 4 * ∑ i : ι,
      ⟪lam i - lamStar i + mulVecLp (B i) (xPlus i - y), xPlus i - yStar⟫_ℝ ≤ 0 := by
    have hsum_nonpos : ∑ i : ι,
        ⟪lam i - lamStar i + mulVecLp (B i) (xPlus i - y), xPlus i - yStar⟫_ℝ ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hvec : lam i - lamStar i + mulVecLp (B i) (xPlus i - y) =
          -(∇ (proxObj (f i) z γ) (xPlus i) - ∇ (proxObj (f i) z γ) yStar) := by
        apply eq_of_sub_eq_zero
        rw [show lam i - lamStar i + mulVecLp (B i) (xPlus i - y) -
              -(∇ (proxObj (f i) z γ) (xPlus i) - ∇ (proxObj (f i) z γ) yStar) =
            (∇ (proxObj (f i) z γ) (xPlus i) + lam i + mulVecLp (B i) (xPlus i - y)) -
              (∇ (proxObj (f i) z γ) yStar + lamStar i) by module,
          hstat i, hkkt.2.1 i, sub_self]
      rw [hvec, inner_neg_left, neg_nonpos]
      exact convexOn_grad_mono (hconv i) (xPlus i) yStar (differentiableAt_proxObj γ (hdiff i))
        (differentiableAt_proxObj γ (hkkt.1 i))
    linarith
  linarith

/-- **Repaired Theorem 3 (strongly convex case)**: when each $F_i^z$ is
$\mu_i$-strongly convex ($\mu_i \ge 0$), under the same hypotheses as
`theorem_lyapunov_nonincreasing`, the Lyapunov function `\eqref{eq: lya}` satisfies the
quantitative decrease bound
$$\mathcal{L}(y^+, \lambda^+) - \mathcal{L}(y, \lambda) \le
-4 \sum_{i \in \iota} \mu_i \|x_i^+ - y^*\|^2.$$ -/
theorem theorem_lyapunov_strict_decrease_of_strongConvex {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z : EuclideanSpace ℝ κ} {γ : ℝ} {B : ι → Matrix κ κ ℝ} {μ : ι → ℝ}
    {yStar y yPlus : EuclideanSpace ℝ κ} {lamStar lam xPlus g lamPlus : ι → EuclideanSpace ℝ κ}
    (hB : ∀ i, (B i).PosDef)
    (hlam : ∑ i : ι, lam i = 0)
    (hkkt : IsLowerLevelKKT f z γ yStar lamStar)
    (hg : g = approxSubgrad B y xPlus lam)
    (hyPlus : yPlus = consensusStepCaladin B g 0 y xPlus)
    (hlamPlus : lamPlus = consensusDualCaladin B g xPlus yPlus)
    (hdiff : ∀ i, DifferentiableAt ℝ (f i) (xPlus i))
    (hstat : ∀ i, ∇ (proxObj (f i) z γ) (xPlus i) + lam i + mulVecLp (B i) (xPlus i - y) = 0)
    (hsc : ∀ i, StrongConvexOn Set.univ (μ i) (proxObj (f i) z γ))
    (hμ : ∀ i, 0 ≤ μ i) :
    ∑ i : ι, lamPlus i = 0 ∧
      lyapunovFun B yStar lamStar yPlus lamPlus - lyapunovFun B yStar lamStar y lam ≤
        -4 * ∑ i : ι, μ i * ‖xPlus i - yStar‖ ^ 2 ∧
      lyapunovFun B yStar lamStar yPlus lamPlus ≤ lyapunovFun B yStar lamStar y lam := by
  have hlamPlus_sum : ∑ i : ι, lamPlus i = 0 := by
    rw [hlamPlus, hyPlus]
    exact sum_consensusDualCaladin_zero_beta hB g y xPlus
  have hlyap := lyapunovFun_sub_eq hB yStar hkkt.2.2 hg hlamPlus
  simp only [hlamPlus_sum, hlam, inner_zero_left, mul_zero, sub_zero] at hlyap
  have hbound : ∑ i : ι, μ i * ‖xPlus i - yStar‖ ^ 2 ≤
      -∑ i : ι, ⟪lam i - lamStar i + mulVecLp (B i) (xPlus i - y), xPlus i - yStar⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hvec : lam i - lamStar i + mulVecLp (B i) (xPlus i - y) =
        -(∇ (proxObj (f i) z γ) (xPlus i) - ∇ (proxObj (f i) z γ) yStar) := by
      apply eq_of_sub_eq_zero
      rw [show lam i - lamStar i + mulVecLp (B i) (xPlus i - y) -
            -(∇ (proxObj (f i) z γ) (xPlus i) - ∇ (proxObj (f i) z γ) yStar) =
          (∇ (proxObj (f i) z γ) (xPlus i) + lam i + mulVecLp (B i) (xPlus i - y)) -
            (∇ (proxObj (f i) z γ) yStar + lamStar i) by module,
        hstat i, hkkt.2.1 i, sub_self]
    rw [hvec, inner_neg_left, neg_neg]
    exact strongConvexOn_grad_mono (hsc i) (xPlus i) yStar
      (differentiableAt_proxObj γ (hdiff i)) (differentiableAt_proxObj γ (hkkt.1 i))
  have hdec : lyapunovFun B yStar lamStar yPlus lamPlus - lyapunovFun B yStar lamStar y lam ≤
      -4 * ∑ i : ι, μ i * ‖xPlus i - yStar‖ ^ 2 := by
    linarith
  have hnn : 0 ≤ ∑ i : ι, μ i * ‖xPlus i - yStar‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (sq_nonneg _)
  exact ⟨hlamPlus_sum, hdec, by linarith⟩

end MainTheorem3

end Theorem3

end Papers.arxiv_2309_02660
