module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Jingzhe Wang, Xiaohua Zhou, Yijie
   Mao, "A Bi-level Globalization Strategy for Non-convex Consensus ADMM and ALADIN",
   arXiv:2309.02660v1, https://arxiv.org/abs/2309.02660. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bi-level Consensus ADMM and ALADIN: Problem Formulation and Merit Functions

Foundational definitions and structural lemmas for Section 2 of
Xu Du, Jingzhe Wang, Xiaohua Zhou, and Yijie Mao, *"A Bi-level Globalization Strategy for
Non-convex Consensus ADMM and ALADIN"* (`arXiv:2309.02660v1`):

1. **Euclidean vector norms and symmetric quadratic forms**: $\ell_1$ norm `l1Norm`, $\ell_\infty$
   norm `lInfNorm`, matrix action `mulVecLp`, and quadratic form `quadForm` on
   `EuclideanSpace ℝ κ`, including Hölder bounds `abs_inner_le_lInfNorm_mul_l1Norm` and Rayleigh
   coercivity for `Matrix.PosDef` matrices.
2. **Distributed consensus problem & standard algorithms**: consensus objective `consensusObj`,
   feasibility `IsConsensusFeasible`, global/local optimality (`IsConsensusGlobalMin`,
   `IsConsensusLocalMin`), criticality (`IsConsensusCritical`), augmented Lagrangian
   `augLagrangian`, classical C-ADMM step `IsCadmmStep`, and classical C-ALADIN step predicate
   `IsCaladinStep`.
3. **Bi-level proximal regularization & lower-level problem**: proximal objective `proxObj`,
   strong convexity `strongConvexOn_proxObj_of_isWeaklyConvex` and
   `strongConvexOn_proxObj_of_lipschitz_grad`, lower-level objective `lowerLevelObj`, KKT
   predicate `IsLowerLevelKKT`, equivalence with unconstrained consensus minimization, and
   existence/uniqueness of the global minimizer.
4. **$\ell_1$ merit functions & increments**: sub-problem merit `subMerit`, lower-level merit
   `meritFun`, consensus evaluation identity `meritFun_self_const`, and increments `localIncrement`
   and `consensusIncrement`.

## Main declarations

- `l1Norm`, `lInfNorm`, `mulVecLp`, `quadForm`, `abs_inner_le_lInfNorm_mul_l1Norm`.
- `consensusObj`, `IsConsensusFeasible`, `IsConsensusGlobalMin`, `IsConsensusLocalMin`,
  `IsConsensusCritical`, `IsConsensusClarkeCritical`, `augLagrangian`, `IsCadmmStep`,
  `IsCaladinStep`.
- `proxObj`, `strongConvexOn_proxObj_of_isWeaklyConvex`,
  `strongConvexOn_proxObj_of_lipschitz_grad`, `lowerLevelObj`, `IsLowerLevelKKT`,
  `IsLowerLevelKKTClarke`, `existsUnique_isMinOn_lowerLevel`.
- `subMerit`, `meritFun`, `meritFun_self_const`, `localIncrement`, `consensusIncrement`.

## Source correspondence

- Eq. (1): `consensusObj`, `IsConsensusFeasible`, `IsConsensusGlobalMin`,
  `IsConsensusLocalMin`, `IsConsensusCritical`, `IsConsensusClarkeCritical`.
- Eq. (2)–Eq. (4):
  `augLagrangian`, `IsCadmmStep`, `IsCaladinStep`.
- Eq. (5)–Eq. (7):
  `proxObj`, `strongConvexOn_proxObj_of_isWeaklyConvex`, `lowerLevelObj`, `IsLowerLevelKKT`,
  `IsLowerLevelKKTClarke`, `existsUnique_isMinOn_lowerLevel`.
- Eq. (8)–Eq. (11):
  `subMerit`, `meritFun`, `meritFun_self_const`, `localIncrement`, `consensusIncrement`.

## Formalization Notes

Section 2 (`TAC.tex:185, 216, 223`) describes $f_i$ as potentially non-smooth and writes
$\partial f_i$, whereas the Section 2 footnote (`TAC.tex:178`) assumes SOSC/LICQ and Lemma 1 plus
Appendices B–E (`TAC.tex:626, 1057, 1099, 1131`) use single-valued gradients $\nabla F_i^z$.
This module provides both smooth Fréchet-gradient predicates (`IsConsensusCritical`,
`IsLowerLevelKKT`) and non-smooth Clarke subdifferential companions (`IsConsensusClarkeCritical`,
`IsLowerLevelKKTClarke`) via `NonsmoothOptimization.clarkeGradSet`, together with equivalence
theorems under strict differentiability (see `Errata.lean` and `README.md ## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2309_02660

open Filter Matrix Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. Euclidean Norms and Positive Definite Quadratic Forms -/

section NormsAndQuadForms

variable {κ : Type*} [Fintype κ]

/-- The coordinatewise $\ell_1$ norm $\sum_j |x_j|$ on `EuclideanSpace ℝ κ`. -/
def l1Norm (x : EuclideanSpace ℝ κ) : ℝ := ∑ j : κ, |x j|

lemma l1Norm_def (x : EuclideanSpace ℝ κ) : l1Norm x = ∑ j : κ, |x j| := by rfl

@[simp, grind =] lemma l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ κ) = 0 := by
  simp [l1Norm_def]

@[simp, grind =] lemma l1Norm_neg (x : EuclideanSpace ℝ κ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def, abs_neg]

lemma l1Norm_nonneg (x : EuclideanSpace ℝ κ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l1Norm_smul (c : ℝ) (x : EuclideanSpace ℝ κ) : l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

@[simp] lemma l1Norm_eq_zero_iff {x : EuclideanSpace ℝ κ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [PiLp.ext_iff]

lemma l1Norm_add_le (x y : EuclideanSpace ℝ κ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_add_le (x j) (y j)

/-- The coordinatewise $\ell_\infty$ norm $\max_j |x_j|$ on `EuclideanSpace ℝ κ`. -/
noncomputable def lInfNorm (x : EuclideanSpace ℝ κ) : ℝ := ‖WithLp.ofLp x‖

lemma lInfNorm_def (x : EuclideanSpace ℝ κ) : lInfNorm x = ‖WithLp.ofLp x‖ := by rfl

@[simp, grind =] lemma lInfNorm_zero : lInfNorm (0 : EuclideanSpace ℝ κ) = 0 := by
  simp [lInfNorm_def]

@[simp, grind =] lemma lInfNorm_neg (x : EuclideanSpace ℝ κ) : lInfNorm (-x) = lInfNorm x := by
  simp [lInfNorm_def]

lemma lInfNorm_nonneg (x : EuclideanSpace ℝ κ) : 0 ≤ lInfNorm x := norm_nonneg _

lemma abs_apply_le_lInfNorm (x : EuclideanSpace ℝ κ) (j : κ) : |x j| ≤ lInfNorm x := by
  simpa [lInfNorm_def, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) j

/-- Hölder inequality $|\langle u, v \rangle| \le \|u\|_\infty \|v\|_1$ on `EuclideanSpace ℝ κ`. -/
theorem abs_inner_le_lInfNorm_mul_l1Norm (u v : EuclideanSpace ℝ κ) :
    |⟪u, v⟫_ℝ| ≤ lInfNorm u * l1Norm v := by
  rw [PiLp.inner_apply, l1Norm_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [RCLike.inner_apply, conj_trivial, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_apply_le_lInfNorm u j) (abs_nonneg _)

/-- Action of a matrix `B : Matrix κ κ ℝ` on `EuclideanSpace ℝ κ`. -/
def mulVecLp (B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (B *ᵥ x.ofLp)

lemma mulVecLp_def (B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecLp B x = WithLp.toLp 2 (B *ᵥ x.ofLp) := by rfl

@[simp, grind =] lemma ofLp_mulVecLp (B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    (mulVecLp B x).ofLp = B *ᵥ x.ofLp := by rfl

@[simp, grind =] lemma mulVecLp_zero (B : Matrix κ κ ℝ) : mulVecLp B 0 = 0 := by
  ext j; simp [mulVecLp_def]

@[simp, grind =] lemma mulVecLp_add (B : Matrix κ κ ℝ) (x y : EuclideanSpace ℝ κ) :
    mulVecLp B (x + y) = mulVecLp B x + mulVecLp B y := by
  ext j; simp [mulVecLp_def, mulVec_add]

@[simp, grind =] lemma mulVecLp_sub (B : Matrix κ κ ℝ) (x y : EuclideanSpace ℝ κ) :
    mulVecLp B (x - y) = mulVecLp B x - mulVecLp B y := by
  ext j; simp [mulVecLp_def, mulVec_sub]

@[simp, grind =] lemma mulVecLp_smul (B : Matrix κ κ ℝ) (c : ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecLp B (c • x) = c • mulVecLp B x := by
  ext j; simp [mulVecLp_def, mulVec_smul]

lemma mulVecLp_one [DecidableEq κ] (x : EuclideanSpace ℝ κ) :
    mulVecLp (1 : Matrix κ κ ℝ) x = x := by
  ext j; simp [mulVecLp_def]

lemma mulVecLp_mul (A B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecLp A (mulVecLp B x) = mulVecLp (A * B) x := by
  ext j; simp [mulVecLp_def, mulVec_mulVec]

lemma mulVecLp_inv_mulVecLp [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.PosDef)
    (x : EuclideanSpace ℝ κ) : mulVecLp B⁻¹ (mulVecLp B x) = x := by
  have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB.isUnit
  rw [mulVecLp_mul, Matrix.nonsing_inv_mul B hdet, mulVecLp_one]

lemma mulVecLp_mulVecLp_inv [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.PosDef)
    (x : EuclideanSpace ℝ κ) : mulVecLp B (mulVecLp B⁻¹ x) = x := by
  have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB.isUnit
  rw [mulVecLp_mul, Matrix.mul_nonsing_inv B hdet, mulVecLp_one]

lemma mulVecLp_add_matrix (A B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecLp (A + B) x = mulVecLp A x + mulVecLp B x := by
  ext j; simp [mulVecLp_def, add_mulVec]

lemma mulVecLp_smul_matrix (c : ℝ) (B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecLp (c • B) x = c • mulVecLp B x := by
  ext j; simp [mulVecLp_def, smul_mulVec]

lemma mulVecLp_sum {ι : Type*} (s : Finset ι) (B : ι → Matrix κ κ ℝ)
    (x : EuclideanSpace ℝ κ) :
    mulVecLp (∑ i ∈ s, B i) x = ∑ i ∈ s, mulVecLp (B i) x := by
  ext j; simp [mulVecLp_def, sum_mulVec]

/-- The matrix quadratic form $\|x\|_B^2 = x^\top B x$ on `EuclideanSpace ℝ κ`. -/
def quadForm (B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) : ℝ :=
  x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)

lemma quadForm_def (B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    quadForm B x = x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) := by rfl

lemma quadForm_eq_inner (B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    quadForm B x = ⟪x, mulVecLp B x⟫_ℝ := by
  rw [quadForm_def, EuclideanSpace.inner_eq_star_dotProduct, ofLp_mulVecLp]
  simp only [star_trivial, dotProduct_comm]

@[simp, grind =] lemma quadForm_zero (B : Matrix κ κ ℝ) : quadForm B 0 = 0 := by
  simp [quadForm_def]

@[simp, grind =] lemma quadForm_neg (B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    quadForm B (-x) = quadForm B x := by
  rw [quadForm_def, WithLp.ofLp_neg, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg,
    quadForm_def]

lemma quadForm_one [DecidableEq κ] (x : EuclideanSpace ℝ κ) :
    quadForm (1 : Matrix κ κ ℝ) x = ‖x‖ ^ 2 := by
  rw [quadForm_eq_inner, mulVecLp_one, real_inner_self_eq_norm_sq]

lemma quadForm_smul_one [DecidableEq κ] (ρ : ℝ) (x : EuclideanSpace ℝ κ) :
    quadForm (ρ • (1 : Matrix κ κ ℝ)) x = ρ * ‖x‖ ^ 2 := by
  rw [quadForm_eq_inner, mulVecLp_smul_matrix, mulVecLp_one, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

lemma quadForm_nonneg_of_posSemidef {B : Matrix κ κ ℝ} (hB : B.PosSemidef)
    (x : EuclideanSpace ℝ κ) : 0 ≤ quadForm B x := by
  simpa [quadForm_def] using hB.dotProduct_mulVec_nonneg x.ofLp

lemma quadForm_pos_of_posDef {B : Matrix κ κ ℝ} (hB : B.PosDef) {x : EuclideanSpace ℝ κ}
    (hx : x ≠ 0) : 0 < quadForm B x := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  simpa [quadForm_def] using hB.dotProduct_mulVec_pos hx'

lemma inner_mulVecLp_comm {B : Matrix κ κ ℝ} (hB : B.IsSymm) (x y : EuclideanSpace ℝ κ) :
    ⟪x, mulVecLp B y⟫_ℝ = ⟪y, mulVecLp B x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_mulVecLp, star_trivial]
  rw [dotProduct_comm, ← hB.dotProduct_mulVec_comm, dotProduct_comm]

/-- Uniform Rayleigh lower bound `μ * ‖x‖ ^ 2 ≤ quadForm B x` for positive definite `B`. -/
theorem exists_pos_le_quadForm_of_posDef {B : Matrix κ κ ℝ} (hB : B.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : EuclideanSpace ℝ κ, μ * ‖x‖ ^ 2 ≤ quadForm B x := by
  obtain ⟨μ, hμ, hray⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hB
  refine ⟨μ, hμ, fun x ↦ ?_⟩
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    quadForm_def]
  exact hray x.ofLp

/-- Exact quadratic expansion of `quadForm B (a - b)` for symmetric `B`. -/
lemma quadForm_sub_eq {B : Matrix κ κ ℝ} (hB : B.IsSymm) (a b : EuclideanSpace ℝ κ) :
    quadForm B (a - b) = quadForm B a - 2 * ⟪a, mulVecLp B b⟫_ℝ + quadForm B b := by
  rw [quadForm_eq_inner, quadForm_eq_inner, quadForm_eq_inner, mulVecLp_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, inner_mulVecLp_comm hB b a]
  ring

end NormsAndQuadForms

/-! ### 2. Distributed Consensus Optimization, Augmented Lagrangian, and Classical Updates -/

section ConsensusProblem

section ConsensusDefs

variable {ι κ : Type*}

/-- Consensus feasibility predicate: $x_i = y$ for all $i \in \iota$. -/
def IsConsensusFeasible (x : ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) : Prop :=
  ∀ i : ι, x i = y

lemma isConsensusFeasible_def (x : ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) :
    IsConsensusFeasible x y = ∀ i : ι, x i = y := by rfl

@[grind =] lemma isConsensusFeasible_iff {x : ι → EuclideanSpace ℝ κ}
    {y : EuclideanSpace ℝ κ} : IsConsensusFeasible x y ↔ ∀ i : ι, x i = y := by exact Iff.rfl

lemma isConsensusFeasible_const (y : EuclideanSpace ℝ κ) :
    IsConsensusFeasible (fun _ : ι ↦ y) y := fun _ ↦ rfl

variable [Fintype ι]

/-- Distributed consensus objective $\sum_{i \in \iota} f_i(x_i)$ in Problem Eq. (1).
-/
def consensusObj (f : ι → EuclideanSpace ℝ κ → ℝ) (x : ι → EuclideanSpace ℝ κ) : ℝ :=
  ∑ i : ι, f i (x i)

lemma consensusObj_def (f : ι → EuclideanSpace ℝ κ → ℝ) (x : ι → EuclideanSpace ℝ κ) :
    consensusObj f x = ∑ i : ι, f i (x i) := by rfl

@[simp] lemma consensusObj_const (f : ι → EuclideanSpace ℝ κ → ℝ)
    (y : EuclideanSpace ℝ κ) :
    consensusObj f (fun _ ↦ y) = ∑ i : ι, f i y := by rfl

/-- Global optimality for the consensus problem Eq. (1). -/
def IsConsensusGlobalMin (f : ι → EuclideanSpace ℝ κ → ℝ) (yStar : EuclideanSpace ℝ κ) : Prop :=
  ∀ y : EuclideanSpace ℝ κ, consensusObj f (fun _ ↦ yStar) ≤ consensusObj f (fun _ ↦ y)

lemma isConsensusGlobalMin_def (f : ι → EuclideanSpace ℝ κ → ℝ) (yStar : EuclideanSpace ℝ κ) :
    IsConsensusGlobalMin f yStar =
      ∀ y : EuclideanSpace ℝ κ,
        consensusObj f (fun _ ↦ yStar) ≤ consensusObj f (fun _ ↦ y) := by rfl

@[grind =] lemma isConsensusGlobalMin_iff {f : ι → EuclideanSpace ℝ κ → ℝ}
    {yStar : EuclideanSpace ℝ κ} :
    IsConsensusGlobalMin f yStar ↔
      ∀ y : EuclideanSpace ℝ κ, ∑ i : ι, f i yStar ≤ ∑ i : ι, f i y := by exact Iff.rfl

/-- Local optimality for the consensus problem Eq. (1). -/
def IsConsensusLocalMin (f : ι → EuclideanSpace ℝ κ → ℝ) (yStar : EuclideanSpace ℝ κ) : Prop :=
  IsLocalMin (fun y : EuclideanSpace ℝ κ ↦ consensusObj f (fun _ ↦ y)) yStar

lemma isConsensusLocalMin_def (f : ι → EuclideanSpace ℝ κ → ℝ) (yStar : EuclideanSpace ℝ κ) :
    IsConsensusLocalMin f yStar =
      IsLocalMin (fun y : EuclideanSpace ℝ κ ↦ consensusObj f (fun _ ↦ y)) yStar := by rfl

@[simp, grind =] lemma isConsensusLocalMin_iff {f : ι → EuclideanSpace ℝ κ → ℝ}
    {yStar : EuclideanSpace ℝ κ} :
    IsConsensusLocalMin f yStar ↔
      IsLocalMin (fun y : EuclideanSpace ℝ κ ↦ ∑ i : ι, f i y) yStar := by exact Iff.rfl

end ConsensusDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- First-order criticality $\sum_{i \in \iota} \nabla f_i(z^*) = 0$ for Problem
Eq. (1). -/
noncomputable def IsConsensusCritical (f : ι → EuclideanSpace ℝ κ → ℝ)
    (zStar : EuclideanSpace ℝ κ) : Prop :=
  (∀ i : ι, DifferentiableAt ℝ (f i) zStar) ∧ ∑ i : ι, ∇ (f i) zStar = 0

lemma isConsensusCritical_def (f : ι → EuclideanSpace ℝ κ → ℝ) (zStar : EuclideanSpace ℝ κ) :
    IsConsensusCritical f zStar =
      ((∀ i : ι, DifferentiableAt ℝ (f i) zStar) ∧ ∑ i : ι, ∇ (f i) zStar = 0) := by rfl

@[grind =] lemma isConsensusCritical_iff {f : ι → EuclideanSpace ℝ κ → ℝ}
    {zStar : EuclideanSpace ℝ κ} :
    IsConsensusCritical f zStar ↔
      (∀ i : ι, DifferentiableAt ℝ (f i) zStar) ∧ ∑ i : ι, ∇ (f i) zStar = 0 := by exact Iff.rfl

lemma isConsensusCritical_of_isConsensusLocalMin {f : ι → EuclideanSpace ℝ κ → ℝ}
    {zStar : EuclideanSpace ℝ κ} (hmin : IsConsensusLocalMin f zStar)
    (hdiff : ∀ i : ι, DifferentiableAt ℝ (f i) zStar) :
    IsConsensusCritical f zStar := by
  refine ⟨hdiff, ?_⟩
  have hloc : IsLocalMin (fun y : EuclideanSpace ℝ κ ↦ ∑ i : ι, f i y) zStar :=
    isConsensusLocalMin_iff.mp hmin
  have hfderiv : fderiv ℝ (fun y ↦ ∑ i : ι, f i y) zStar = 0 :=
    IsLocalMin.fderiv_eq_zero hloc
  have hgrad_sum : ∇ (fun y ↦ ∑ i : ι, f i y) zStar = ∑ i : ι, ∇ (f i) zStar := by
    have hhas : HasGradientAt (fun y ↦ ∑ i : ι, f i y) (∑ i : ι, ∇ (f i) zStar) zStar := by
      have hsum : ∀ (s : Finset ι),
          HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, ∇ (f i) zStar) zStar := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hasGradientAt_const zStar (0 : ℝ)
        | insert a s ha ih =>
          have hfn : (fun y ↦ ∑ i ∈ insert a s, f i y) =
              fun y ↦ f a y + ∑ i ∈ s, f i y := by
            ext y; exact Finset.sum_insert ha
          rw [hfn, Finset.sum_insert ha, hasGradientAt_iff_hasFDerivAt, map_add]
          exact (hdiff a).hasGradientAt.hasFDerivAt.add ih.hasFDerivAt
      exact hsum Finset.univ
    exact hhas.gradient
  rw [← hgrad_sum, gradient, hfderiv, map_zero]

/-- Non-smooth Clarke first-order criticality $0 \in \partial_C\bigl(\sum_{i \in \iota} f_i\bigr)
(z^*)$ for Problem Eq. (1), matching Section 2's potentially non-smooth formulation
(`TAC.tex:185`). -/
noncomputable def IsConsensusClarkeCritical (f : ι → EuclideanSpace ℝ κ → ℝ)
    (zStar : EuclideanSpace ℝ κ) : Prop :=
  0 ∈ NonsmoothOptimization.clarkeGradSet (fun y ↦ ∑ i : ι, f i y) zStar

lemma isConsensusClarkeCritical_def (f : ι → EuclideanSpace ℝ κ → ℝ)
    (zStar : EuclideanSpace ℝ κ) :
    IsConsensusClarkeCritical f zStar =
      (0 ∈ NonsmoothOptimization.clarkeGradSet (fun y ↦ ∑ i : ι, f i y) zStar) := by rfl

@[grind =] lemma isConsensusClarkeCritical_iff {f : ι → EuclideanSpace ℝ κ → ℝ}
    {zStar : EuclideanSpace ℝ κ} :
    IsConsensusClarkeCritical f zStar ↔
      0 ∈ NonsmoothOptimization.clarkeGradSet (fun y ↦ ∑ i : ι, f i y) zStar := by exact Iff.rfl

private lemma hasStrictFDerivAt_sum {α : Type*} (s : Finset α)
    {g : α → EuclideanSpace ℝ κ → ℝ} {v : α → EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ κ}
    (h : ∀ i ∈ s,
      HasStrictFDerivAt (g i) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (v i)) x) :
    HasStrictFDerivAt (fun y ↦ ∑ i ∈ s, g i y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (∑ i ∈ s, v i)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasStrictFDerivAt_const (0 : ℝ) x
  | insert a s ha ih =>
    have hfn : (fun y ↦ ∑ i ∈ insert a s, g i y) = fun y ↦ g a y + ∑ i ∈ s, g i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha, map_add]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- When each $f_i$ is strictly Fréchet differentiable at $z^*$, non-smooth Clarke criticality
`IsConsensusClarkeCritical` coincides with smooth criticality `IsConsensusCritical`. -/
theorem isConsensusClarkeCritical_iff_isConsensusCritical_of_hasStrictFDerivAt
    {f : ι → EuclideanSpace ℝ κ → ℝ} {zStar : EuclideanSpace ℝ κ}
    (hf : ∀ i : ι, HasStrictFDerivAt (f i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (∇ (f i) zStar)) zStar) :
    IsConsensusClarkeCritical f zStar ↔ IsConsensusCritical f zStar := by
  have hsum := hasStrictFDerivAt_sum Finset.univ fun i _ ↦ hf i
  have hset := hsum.clarkeGradSet_eq_singleton
  have hdiff : ∀ i : ι, DifferentiableAt ℝ (f i) zStar :=
    fun i ↦ (hf i).hasFDerivAt.differentiableAt
  rw [isConsensusClarkeCritical_iff, hset, Set.mem_singleton_iff, isConsensusCritical_iff]
  exact ⟨fun h ↦ ⟨hdiff, h.symm⟩, fun h ↦ h.2.symm⟩

/-- The augmented Lagrangian Eq. (2):
$\mathscr{L}_\rho(x, y, \lambda) = \sum_i f_i(x_i) + \sum_i \langle \lambda_i, x_i - y \rangle
+ \frac{\rho}{2} \sum_i \|x_i - y\|^2$. -/
noncomputable def augLagrangian (f : ι → EuclideanSpace ℝ κ → ℝ) (ρ : ℝ)
    (x : ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) : ℝ :=
  ∑ i : ι, f i (x i) + ∑ i : ι, ⟪lam i, x i - y⟫_ℝ + (ρ / 2) * ∑ i : ι, ‖x i - y‖ ^ 2

lemma augLagrangian_def (f : ι → EuclideanSpace ℝ κ → ℝ) (ρ : ℝ)
    (x : ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    augLagrangian f ρ x y lam =
      ∑ i : ι, f i (x i) + ∑ i : ι, ⟪lam i, x i - y⟫_ℝ + (ρ / 2) * ∑ i : ι, ‖x i - y‖ ^ 2 := by rfl

@[simp, grind =] lemma augLagrangian_const (f : ι → EuclideanSpace ℝ κ → ℝ) (ρ : ℝ)
    (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    augLagrangian f ρ (fun _ ↦ y) y lam = ∑ i : ι, f i y := by
  simp [augLagrangian_def]

/-- Classical C-ADMM iteration step Eq. (3). -/
noncomputable def IsCadmmStep (f : ι → EuclideanSpace ℝ κ → ℝ) (ρ : ℝ)
    (y : EuclideanSpace ℝ κ) (lam xPlus : ι → EuclideanSpace ℝ κ)
    (yPlus : EuclideanSpace ℝ κ) (lamPlus : ι → EuclideanSpace ℝ κ) : Prop :=
  (∀ i : ι, IsMinOn (fun xᵢ ↦ f i xᵢ + ⟪lam i, xᵢ - y⟫_ℝ + (ρ / 2) * ‖xᵢ - y‖ ^ 2)
      Set.univ (xPlus i)) ∧
    yPlus = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (xPlus i + ρ⁻¹ • lam i) ∧
    ∀ i : ι, lamPlus i = lam i + ρ • (xPlus i - yPlus)

lemma isCadmmStep_def (f : ι → EuclideanSpace ℝ κ → ℝ) (ρ : ℝ)
    (y : EuclideanSpace ℝ κ) (lam xPlus : ι → EuclideanSpace ℝ κ)
    (yPlus : EuclideanSpace ℝ κ) (lamPlus : ι → EuclideanSpace ℝ κ) :
    IsCadmmStep f ρ y lam xPlus yPlus lamPlus =
      ((∀ i : ι, IsMinOn (fun xᵢ ↦ f i xᵢ + ⟪lam i, xᵢ - y⟫_ℝ + (ρ / 2) * ‖xᵢ - y‖ ^ 2)
          Set.univ (xPlus i)) ∧
        yPlus = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (xPlus i + ρ⁻¹ • lam i) ∧
        ∀ i : ι, lamPlus i = lam i + ρ • (xPlus i - yPlus)) := by rfl

/-- Classical C-ALADIN iteration step Eq. (4). -/
noncomputable def IsCaladinStep (f : ι → EuclideanSpace ℝ κ → ℝ) (ρ : ℝ)
    (B : ι → Matrix κ κ ℝ) (g : ι → EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (lam xPlus : ι → EuclideanSpace ℝ κ)
    (yPlus : EuclideanSpace ℝ κ) (lamPlus : ι → EuclideanSpace ℝ κ) : Prop :=
  (∀ i : ι, IsMinOn (fun xᵢ ↦ f i xᵢ + ⟪lam i, xᵢ - y⟫_ℝ + (ρ / 2) * ‖xᵢ - y‖ ^ 2)
      Set.univ (xPlus i)) ∧
    IsMinOn (fun p : (ι → EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ ↦
        ∑ i : ι, ((1 / 2 : ℝ) * quadForm (B i) (p.1 i) + ⟪g i, p.1 i⟫_ℝ))
      {p | ∀ i : ι, p.1 i + xPlus i = p.2} (fun i ↦ yPlus - xPlus i, yPlus) ∧
    ∀ i : ι, mulVecLp (B i) (yPlus - xPlus i) + g i + lamPlus i = 0

lemma isCaladinStep_def (f : ι → EuclideanSpace ℝ κ → ℝ) (ρ : ℝ)
    (B : ι → Matrix κ κ ℝ) (g : ι → EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (lam xPlus : ι → EuclideanSpace ℝ κ)
    (yPlus : EuclideanSpace ℝ κ) (lamPlus : ι → EuclideanSpace ℝ κ) :
    IsCaladinStep f ρ B g y lam xPlus yPlus lamPlus =
      ((∀ i : ι, IsMinOn (fun xᵢ ↦ f i xᵢ + ⟪lam i, xᵢ - y⟫_ℝ + (ρ / 2) * ‖xᵢ - y‖ ^ 2)
          Set.univ (xPlus i)) ∧
        IsMinOn (fun p : (ι → EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ ↦
            ∑ i : ι, ((1 / 2 : ℝ) * quadForm (B i) (p.1 i) + ⟪g i, p.1 i⟫_ℝ))
          {p | ∀ i : ι, p.1 i + xPlus i = p.2} (fun i ↦ yPlus - xPlus i, yPlus) ∧
        ∀ i : ι, mulVecLp (B i) (yPlus - xPlus i) + g i + lamPlus i = 0) := by rfl

end ConsensusProblem

/-! ### 3. Bi-level Proximal Objective, Lower-Level Problem, and KKT Theory -/

section ProximalLowerLevel

private lemma hasGradientAt_sum {α κ : Type*} [Fintype κ] (s : Finset α)
    {g : α → EuclideanSpace ℝ κ → ℝ} {v : α → EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ κ}
    (h : ∀ i ∈ s, HasGradientAt (g i) (v i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, g i y) (∑ i ∈ s, v i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_const x (0 : ℝ)
  | insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, g i y) =
        fun y ↦ g a y + ∑ i ∈ s, g i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha, hasGradientAt_iff_hasFDerivAt, map_add]
    exact (h a (Finset.mem_insert_self a s)).hasFDerivAt.add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)).hasFDerivAt

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The $L_2$-proximal local objective Eq. (6):
$F_i^z(x_i) = f_i(x_i) + \frac{\gamma}{2} \|x_i - z\|^2$. -/
noncomputable def proxObj (f : EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (x : EuclideanSpace ℝ κ) : ℝ :=
  f x + (γ / 2) * ‖x - z‖ ^ 2

lemma proxObj_def (f : EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (x : EuclideanSpace ℝ κ) : proxObj f z γ x = f x + (γ / 2) * ‖x - z‖ ^ 2 := by rfl

@[simp, grind =] lemma proxObj_self (f : EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ : ℝ) :
    proxObj f z γ z = f z := by
  simp [proxObj_def]

@[simp, grind =] lemma proxObj_zero_gamma (f : EuclideanSpace ℝ κ → ℝ) (z x : EuclideanSpace ℝ κ) :
    proxObj f z 0 x = f x := by
  simp [proxObj_def]

lemma hasGradientAt_proxObj {f : EuclideanSpace ℝ κ → ℝ} {z x g : EuclideanSpace ℝ κ}
    (γ : ℝ) (hf : HasGradientAt f g x) :
    HasGradientAt (proxObj f z γ) (g + γ • (x - z)) x := by
  have hnorm : HasGradientAt (fun w : EuclideanSpace ℝ κ ↦ (γ / 2) * ‖w - z‖ ^ 2)
      (γ • (x - z)) x := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hC1 : (0 : ℝ) < |γ / 2| + 1 := by positivity
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ κ)
      (div_pos hε hC1)) fun h hh ↦ ?_
    have hh_lt : ‖h‖ < ε / (|γ / 2| + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hrem : (γ / 2) * ‖x + h - z‖ ^ 2 - (γ / 2) * ‖x - z‖ ^ 2 - ⟪γ • (x - z), h⟫_ℝ =
        (γ / 2) * ‖h‖ ^ 2 := by
      rw [show x + h - z = (x - z) + h by abel, norm_add_sq_real, real_inner_smul_left]
      ring
    rw [Set.mem_ofPred_eq, hrem, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm, sq]
    have hle : |γ / 2| * ‖h‖ ≤ ε := by
      have h1 := mul_le_mul_of_nonneg_left hh_lt.le (abs_nonneg (γ / 2))
      have h2 : |γ / 2| * (ε / (|γ / 2| + 1)) ≤ ε := by
        rw [mul_div_assoc']; exact (div_le_iff₀ hC1).2 (by nlinarith)
      exact h1.trans h2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg h)
  rw [show proxObj f z γ = fun w ↦ f w + (γ / 2) * ‖w - z‖ ^ 2 from rfl,
    hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hnorm.hasFDerivAt

lemma differentiableAt_proxObj {f : EuclideanSpace ℝ κ → ℝ} {z x : EuclideanSpace ℝ κ}
    (γ : ℝ) (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (proxObj f z γ) x :=
  (hasGradientAt_proxObj γ hf.hasGradientAt).differentiableAt

lemma gradient_proxObj {f : EuclideanSpace ℝ κ → ℝ} {z x : EuclideanSpace ℝ κ}
    (γ : ℝ) (hf : DifferentiableAt ℝ f x) :
    ∇ (proxObj f z γ) x = ∇ f x + γ • (x - z) :=
  (hasGradientAt_proxObj γ hf.hasGradientAt).gradient

/-- Adding the proximal term $\frac{\gamma}{2}\|x - z\|^2$ to a $\mu_0$-weakly convex function
yields a $(\gamma - \mu_0)$-strongly convex function (`StrongConvexOn`). -/
theorem strongConvexOn_proxObj_of_isWeaklyConvex {f : EuclideanSpace ℝ κ → ℝ}
    {μ₀ γ : ℝ} (hf : NonsmoothOptimization.IsWeaklyConvex μ₀ f) (z : EuclideanSpace ℝ κ) :
    StrongConvexOn Set.univ (γ - μ₀) (proxObj f z γ) := by
  rw [strongConvexOn_iff_convex]
  have hconv_base : ConvexOn ℝ Set.univ (fun x ↦ f x + (μ₀ / 2) * ‖x‖ ^ 2) :=
    NonsmoothOptimization.isWeaklyConvex_iff.mp hf
  have haff : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ κ ↦ (γ / 2) * ‖z‖ ^ 2 - γ * ⟪x, z⟫_ℝ) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
    have h1 : (γ / 2) * ‖z‖ ^ 2 = (a + b) * ((γ / 2) * ‖z‖ ^ 2) := by rw [hab, one_mul]
    linarith
  have heq : (fun x ↦ proxObj f z γ x - (γ - μ₀) / 2 * ‖x‖ ^ 2) =
      (fun x ↦ (f x + (μ₀ / 2) * ‖x‖ ^ 2) + ((γ / 2) * ‖z‖ ^ 2 - γ * ⟪x, z⟫_ℝ)) := by
    ext x
    rw [proxObj_def, norm_sub_sq_real]
    ring
  rw [heq]
  exact hconv_base.add haff

/-- A $C^1$ function with $L$-Lipschitz gradient becomes $(\gamma - L)$-strongly convex upon
adding the proximal term $\frac{\gamma}{2}\|x - z\|^2$. -/
theorem strongConvexOn_proxObj_of_lipschitz_grad {f : EuclideanSpace ℝ κ → ℝ} {L γ : ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f x)
    (hlip : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) (z : EuclideanSpace ℝ κ) :
    StrongConvexOn Set.univ (γ - L) (proxObj f z γ) := by
  have hwc : NonsmoothOptimization.IsWeaklyConvex L f :=
    NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad (fun x ↦ (hf x).hasGradientAt) hlip
  exact strongConvexOn_proxObj_of_isWeaklyConvex hwc z

/-- Lower-level consensus objective $\sum_{i \in \iota} F_i^z(y)$ in Eq. (7). -/
noncomputable def lowerLevelObj (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (y : EuclideanSpace ℝ κ) : ℝ :=
  ∑ i : ι, proxObj (f i) z γ y

lemma lowerLevelObj_def (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (y : EuclideanSpace ℝ κ) : lowerLevelObj f z γ y = ∑ i : ι, proxObj (f i) z γ y := by rfl

@[simp, grind =] lemma lowerLevelObj_self (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ : ℝ) : lowerLevelObj f z γ z = ∑ i : ι, f i z := by
  simp [lowerLevelObj_def]

lemma lowerLevelObj_eq_add_half_mul (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z y : EuclideanSpace ℝ κ) (γ : ℝ) :
    lowerLevelObj f z γ y =
      ∑ i : ι, f i y + (γ * (Fintype.card ι : ℝ) / 2) * ‖y - z‖ ^ 2 := by
  simp only [lowerLevelObj_def, proxObj_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- First-order KKT predicate Eq. (47) for Problem Eq. (7) at `(yStar,
lamStar)`: primal differentiability, stationarity $\nabla F_i^z(y^*) + \lambda_i^* = 0$, and
dual balance $\sum_{i \in \iota} \lambda_i^* = 0$. -/
noncomputable def IsLowerLevelKKT (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (yStar : EuclideanSpace ℝ κ) (lamStar : ι → EuclideanSpace ℝ κ) : Prop :=
  (∀ i : ι, DifferentiableAt ℝ (f i) yStar) ∧
    (∀ i : ι, ∇ (proxObj (f i) z γ) yStar + lamStar i = 0) ∧
    ∑ i : ι, lamStar i = 0

lemma isLowerLevelKKT_def (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (yStar : EuclideanSpace ℝ κ) (lamStar : ι → EuclideanSpace ℝ κ) :
    IsLowerLevelKKT f z γ yStar lamStar =
      ((∀ i : ι, DifferentiableAt ℝ (f i) yStar) ∧
        (∀ i : ι, ∇ (proxObj (f i) z γ) yStar + lamStar i = 0) ∧
        ∑ i : ι, lamStar i = 0) := by rfl

@[grind =] lemma isLowerLevelKKT_iff {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z : EuclideanSpace ℝ κ} {γ : ℝ} {yStar : EuclideanSpace ℝ κ}
    {lamStar : ι → EuclideanSpace ℝ κ} :
    IsLowerLevelKKT f z γ yStar lamStar ↔
      (∀ i : ι, DifferentiableAt ℝ (f i) yStar) ∧
        (∀ i : ι, ∇ (proxObj (f i) z γ) yStar + lamStar i = 0) ∧
        ∑ i : ι, lamStar i = 0 := by exact Iff.rfl

lemma isLowerLevelKKT_sum_gradient_eq_zero {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z yStar : EuclideanSpace ℝ κ} {γ : ℝ} {lamStar : ι → EuclideanSpace ℝ κ}
    (hkkt : IsLowerLevelKKT f z γ yStar lamStar) :
    ∑ i : ι, ∇ (proxObj (f i) z γ) yStar = 0 := by
  have h1 : ∑ i : ι, (∇ (proxObj (f i) z γ) yStar + lamStar i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hkkt.2.1 i
  rw [Finset.sum_add_distrib, hkkt.2.2, add_zero] at h1
  exact h1

lemma exists_isLowerLevelKKT_of_isMinOn {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z yStar : EuclideanSpace ℝ κ} {γ : ℝ}
    (hmin : IsMinOn (lowerLevelObj f z γ) Set.univ yStar)
    (hdiff : ∀ i : ι, DifferentiableAt ℝ (f i) yStar) :
    ∃ lamStar : ι → EuclideanSpace ℝ κ, IsLowerLevelKKT f z γ yStar lamStar := by
  refine ⟨fun i ↦ -∇ (proxObj (f i) z γ) yStar, hdiff, fun i ↦ add_neg_cancel _, ?_⟩
  have hloc : IsLocalMin (lowerLevelObj f z γ) yStar :=
    Filter.Eventually.of_forall fun y ↦ hmin (Set.mem_univ y)
  have hfderiv : fderiv ℝ (lowerLevelObj f z γ) yStar = 0 := IsLocalMin.fderiv_eq_zero hloc
  have hgrad : ∇ (lowerLevelObj f z γ) yStar = ∑ i : ι, ∇ (proxObj (f i) z γ) yStar := by
    have hhas : HasGradientAt (lowerLevelObj f z γ) (∑ i : ι, ∇ (proxObj (f i) z γ) yStar)
        yStar := by
      rw [show lowerLevelObj f z γ = fun y ↦ ∑ i : ι, proxObj (f i) z γ y from rfl]
      exact hasGradientAt_sum Finset.univ fun i _ ↦
        (differentiableAt_proxObj γ (hdiff i)).hasGradientAt
    exact hhas.gradient
  rw [Finset.sum_neg_distrib, ← hgrad, gradient, hfderiv, map_zero, neg_zero]

/-- Non-smooth Clarke KKT predicate for Problem Eq. (7) at `(yStar, lamStar)`:
$-\lambda_i^* \in \partial_C F_i^z(y^*)$ for all $i \in \iota$ and dual balance
$\sum_{i \in \iota} \lambda_i^* = 0$. -/
noncomputable def IsLowerLevelKKTClarke (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ : ℝ) (yStar : EuclideanSpace ℝ κ)
    (lamStar : ι → EuclideanSpace ℝ κ) : Prop :=
  (∀ i : ι, -lamStar i ∈ NonsmoothOptimization.clarkeGradSet (proxObj (f i) z γ) yStar) ∧
    ∑ i : ι, lamStar i = 0

lemma isLowerLevelKKTClarke_def (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (yStar : EuclideanSpace ℝ κ) (lamStar : ι → EuclideanSpace ℝ κ) :
    IsLowerLevelKKTClarke f z γ yStar lamStar =
      ((∀ i : ι, -lamStar i ∈ NonsmoothOptimization.clarkeGradSet (proxObj (f i) z γ) yStar) ∧
        ∑ i : ι, lamStar i = 0) := by rfl

@[grind =] lemma isLowerLevelKKTClarke_iff {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z : EuclideanSpace ℝ κ} {γ : ℝ} {yStar : EuclideanSpace ℝ κ}
    {lamStar : ι → EuclideanSpace ℝ κ} :
    IsLowerLevelKKTClarke f z γ yStar lamStar ↔
      (∀ i : ι, -lamStar i ∈ NonsmoothOptimization.clarkeGradSet (proxObj (f i) z γ) yStar) ∧
        ∑ i : ι, lamStar i = 0 := by exact Iff.rfl

private lemma hasStrictFDerivAt_proxObj {f : EuclideanSpace ℝ κ → ℝ} {z x g : EuclideanSpace ℝ κ}
    (γ : ℝ) (hf : HasStrictFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) g) x) :
    HasStrictFDerivAt (proxObj f z γ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (g + γ • (x - z))) x := by
  have hsub : HasStrictFDerivAt (fun w : EuclideanSpace ℝ κ ↦ w - z)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) x :=
    (hasStrictFDerivAt_id (𝕜 := ℝ) x).sub_const z
  have hinner : HasStrictFDerivAt (fun w : EuclideanSpace ℝ κ ↦ ‖w - z‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (x - z)) x := by
    have h1 := hsub.inner ℝ hsub
    have hfn : (fun w : EuclideanSpace ℝ κ ↦ ⟪w - z, w - z⟫_ℝ) = fun w ↦ ‖w - z‖ ^ 2 := by
      ext w; exact real_inner_self_eq_norm_sq (w - z)
    rw [hfn] at h1
    convert h1 using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      real_inner_comm]
    ring
  have hquad : HasStrictFDerivAt (fun w : EuclideanSpace ℝ κ ↦ (γ / 2) * ‖w - z‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (γ • (x - z))) x := by
    convert hinner.const_mul (γ / 2) using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  rw [show proxObj f z γ = fun w ↦ f w + (γ / 2) * ‖w - z‖ ^ 2 from rfl, map_add]
  exact hf.add hquad

/-- When each $f_i$ is strictly Fréchet differentiable at $y^*$, non-smooth Clarke KKT
`IsLowerLevelKKTClarke` coincides with smooth KKT `IsLowerLevelKKT`. -/
theorem isLowerLevelKKTClarke_iff_isLowerLevelKKT_of_hasStrictFDerivAt
    {f : ι → EuclideanSpace ℝ κ → ℝ} {z yStar : EuclideanSpace ℝ κ} {γ : ℝ}
    {lamStar : ι → EuclideanSpace ℝ κ}
    (hf : ∀ i : ι, HasStrictFDerivAt (f i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (∇ (f i) yStar)) yStar) :
    IsLowerLevelKKTClarke f z γ yStar lamStar ↔ IsLowerLevelKKT f z γ yStar lamStar := by
  have hdiff : ∀ i : ι, DifferentiableAt ℝ (f i) yStar :=
    fun i ↦ (hf i).hasFDerivAt.differentiableAt
  have hset : ∀ i : ι, NonsmoothOptimization.clarkeGradSet (proxObj (f i) z γ) yStar =
      {∇ (proxObj (f i) z γ) yStar} := fun i ↦ by
    rw [gradient_proxObj γ (hdiff i)]
    exact (hasStrictFDerivAt_proxObj γ (hf i)).clarkeGradSet_eq_singleton
  rw [isLowerLevelKKTClarke_iff, isLowerLevelKKT_iff]
  constructor
  · rintro ⟨hsub, hsum⟩
    refine ⟨hdiff, fun i ↦ ?_, hsum⟩
    have hi := hsub i
    rw [hset i, Set.mem_singleton_iff] at hi
    rw [← hi, neg_add_cancel]
  · rintro ⟨_, hstat, hsum⟩
    refine ⟨fun i ↦ ?_, hsum⟩
    rw [hset i, Set.mem_singleton_iff]
    rw [eq_neg_of_add_eq_zero_right (hstat i), neg_neg]

/-- For convex, continuous proximal objectives $F_i^z$, any non-smooth Clarke KKT point
`(yStar, lamStar)` is a global minimizer of Problem Eq. (7) (`lowerLevelObj f z γ`). -/
theorem isMinOn_lowerLevel_of_isLowerLevelKKTClarke {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z yStar : EuclideanSpace ℝ κ} {γ : ℝ} {lamStar : ι → EuclideanSpace ℝ κ}
    (hconv : ∀ i : ι, ConvexOn ℝ Set.univ (proxObj (f i) z γ))
    (hcont : ∀ i : ι, ContinuousAt (f i) yStar)
    (hkkt : IsLowerLevelKKTClarke f z γ yStar lamStar) :
    IsMinOn (lowerLevelObj f z γ) Set.univ yStar := by
  intro w _
  have hcont_prox : ∀ i : ι, ContinuousAt (proxObj (f i) z γ) yStar := fun i ↦
    (hcont i).add (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.pow 2))
  have hle : ∀ i : ι,
      proxObj (f i) z γ yStar + ⟪-lamStar i, w - yStar⟫_ℝ ≤ proxObj (f i) z γ w := fun i ↦ by
    have hmem := (isLowerLevelKKTClarke_iff.mp hkkt).1 i
    rw [NonsmoothOptimization.clarkeGradSet_eq_subdifferential_of_convexOn (hconv i) (hcont_prox i),
      ← TauCeti.strongSubdifferential_zero] at hmem
    have hreal := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential hmem (y := w)
      (EReal.coe_ne_top _)
    simpa only [EReal.toReal_coe, zero_div, zero_mul, add_zero] using hreal
  have hsum_le : ∑ i : ι, (proxObj (f i) z γ yStar + ⟪-lamStar i, w - yStar⟫_ℝ) ≤
      ∑ i : ι, proxObj (f i) z γ w := Finset.sum_le_sum fun i _ ↦ hle i
  have hsum_inner : ∑ i : ι, ⟪-lamStar i, w - yStar⟫_ℝ = 0 := by
    rw [← sum_inner, Finset.sum_neg_distrib, (isLowerLevelKKTClarke_iff.mp hkkt).2, neg_zero,
      inner_zero_left]
  rw [Finset.sum_add_distrib, hsum_inner, add_zero] at hsum_le
  exact hsum_le

private lemma strongConvexOn_sum {α : Type*} [Fintype α]
    {g : α → EuclideanSpace ℝ κ → ℝ} {m : α → ℝ}
    (hg : ∀ i, StrongConvexOn Set.univ (m i) (g i)) :
    StrongConvexOn Set.univ (∑ i : α, m i) (fun y ↦ ∑ i : α, g i y) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  calc ∑ i : α, g i (a • x + b • y)
      ≤ ∑ i : α, (a * g i x + b * g i y - a * b * (m i / 2 * ‖x - y‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ (hg i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    _ = a * (∑ i : α, g i x) + b * (∑ i : α, g i y) -
        a * b * ((∑ i : α, m i) / 2 * ‖x - y‖ ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.sum_mul]

/-- Under strong convexity of each $F_i^z$ (for example with $\gamma > \mu_0$ for $\mu_0$-weakly
convex $f_i$), the lower-level problem Eq. (7) admits a unique global minimizer. -/
theorem existsUnique_isMinOn_lowerLevel {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z : EuclideanSpace ℝ κ} {γ : ℝ} {μ : ι → ℝ} (hμ : 0 < ∑ i : ι, μ i)
    (hsc : ∀ i : ι, StrongConvexOn Set.univ (μ i) (proxObj (f i) z γ))
    (hcont : ∀ i : ι, Continuous (f i)) :
    ∃! yStar : EuclideanSpace ℝ κ, IsMinOn (lowerLevelObj f z γ) Set.univ yStar := by
  have hsc_sum : StrongConvexOn Set.univ (∑ i : ι, μ i) (lowerLevelObj f z γ) :=
    strongConvexOn_sum hsc
  have hcont_sum : Continuous (lowerLevelObj f z γ) :=
    continuous_finsetSum _ fun i _ ↦ (hcont i).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  let M : ℝ := ∑ i : ι, μ i
  let φ : EuclideanSpace ℝ κ → ℝ := fun y ↦ lowerLevelObj f z γ y - (M / 2) * ‖y‖ ^ 2
  have hφ_conv : ConvexOn ℝ Set.univ φ := strongConvexOn_iff_convex.mp hsc_sum
  have hφ_cont : Continuous φ := hcont_sum.sub (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨u, _, hu⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ κ) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hφ_cont.continuousOn
  let c₀ : ℝ := φ u
  let c₁ : ℝ := φ 0
  let R : ℝ := max (max 1 ‖z‖) ((2 / M) * (|c₀ - c₁| + |c₁| + |lowerLevelObj f z γ z| + 1))
  have hR_ge_one : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_z : ‖z‖ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR_ge_z
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ κ) R).exists_isMinOn ⟨z, hz_mem⟩
      hcont_sum.continuousOn
  have hcoer : ∀ y : EuclideanSpace ℝ κ, R < ‖y‖ → lowerLevelObj f z γ z < lowerLevelObj f z γ y :=
    fun y hy ↦ by
      have hy_ge_one : 1 ≤ ‖y‖ := hR_ge_one.trans hy.le
      have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy_ge_one
      have hu_mem : (‖y‖⁻¹ • y) ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) 1 := by
        simp [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hy_pos.ne']
      have hu_le : c₀ ≤ φ (‖y‖⁻¹ • y) := hu hu_mem
      have hconv_step := hφ_conv.2 (Set.mem_univ (0 : EuclideanSpace ℝ κ)) (Set.mem_univ y)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy_ge_one)) (inv_nonneg.mpr hy_pos.le)
        (sub_add_cancel 1 _)
      have hpt : (1 - ‖y‖⁻¹) • (0 : EuclideanSpace ℝ κ) + ‖y‖⁻¹ • y = ‖y‖⁻¹ • y := by simp
      rw [hpt, smul_eq_mul, smul_eq_mul] at hconv_step
      have hle' : c₀ ≤ (1 - ‖y‖⁻¹) * c₁ + ‖y‖⁻¹ * φ y := hconv_step.trans' hu_le
      have hmul : (c₀ - c₁) * ‖y‖ ≤ φ y - c₁ := by
        have hm := mul_le_mul_of_nonneg_right (by linarith : c₀ - c₁ ≤ ‖y‖⁻¹ * (φ y - c₁))
          hy_pos.le
        rw [mul_comm (‖y‖⁻¹), mul_assoc, inv_mul_cancel₀ hy_pos.ne', mul_one] at hm
        exact hm
      have hlb : c₁ - |c₀ - c₁| * ‖y‖ + (M / 2) * ‖y‖ ^ 2 ≤ lowerLevelObj f z γ y := by
        have habs : -|c₀ - c₁| * ‖y‖ ≤ (c₀ - c₁) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (neg_abs_le (c₀ - c₁)) hy_pos.le
        have hphi : lowerLevelObj f z γ y = φ y + (M / 2) * ‖y‖ ^ 2 := by
          simp only [φ]; ring
        linarith [habs, hmul, hphi]
      have hR_bound : (2 / M) * (|c₀ - c₁| + |c₁| + |lowerLevelObj f z γ z| + 1) < ‖y‖ :=
        lt_of_le_of_lt (le_max_right _ _) hy
      have hM2_pos : 0 < M / 2 := by positivity
      have hlin_gap : |c₀ - c₁| + |c₁| + |lowerLevelObj f z γ z| + 1 < (M / 2) * ‖y‖ := by
        have := mul_lt_mul_of_pos_left hR_bound hM2_pos
        have hM_ne : M ≠ 0 := hμ.ne'
        have hcancel : (M / 2) * (2 / M) = 1 := by field_simp
        rwa [← mul_assoc, hcancel, one_mul] at this
      have hquad_gap : |c₁| + |lowerLevelObj f z γ z| + 1 <
          ((M / 2) * ‖y‖ - |c₀ - c₁|) * ‖y‖ := by
        have hpos1 : 1 < (M / 2) * ‖y‖ - |c₀ - c₁| - (|c₁| + |lowerLevelObj f z γ z|) := by
          linarith
        have hpos2 : |c₁| + |lowerLevelObj f z γ z| + 1 < (M / 2) * ‖y‖ - |c₀ - c₁| := by linarith
        have hnonneg : 0 ≤ |c₁| + |lowerLevelObj f z γ z| + 1 := by positivity
        nlinarith [hy_ge_one]
      have hz_abs := le_abs_self (lowerLevelObj f z γ z)
      have hc1_abs := neg_abs_le c₁
      linarith
  have hyStar_univ : IsMinOn (lowerLevelObj f z γ) Set.univ yStar := fun y _ ↦ by
    by_cases hy : ‖y‖ ≤ R
    · exact hyStar_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    · push Not at hy
      exact (hyStar_min hz_mem).trans (hcoer y hy).le
  refine ⟨yStar, hyStar_univ, fun y' hy' ↦ ?_⟩
  by_contra hne
  have hstrict := hsc_sum.strictConvexOn hμ
  have hlt := hstrict.2 (Set.mem_univ yStar) (Set.mem_univ y') (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : lowerLevelObj f z γ yStar = lowerLevelObj f z γ y' :=
    le_antisymm (hyStar_univ (Set.mem_univ _)) (hy' (Set.mem_univ _))
  have hmid : lowerLevelObj f z γ yStar ≤
      lowerLevelObj f z γ ((1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • y') :=
    hyStar_univ (Set.mem_univ _)
  simp only [smul_eq_mul] at hlt
  linarith

end ProximalLowerLevel

/-! ### 4. $\ell_1$-Norm Merit Functions and Increments -/

section MeritFunctions

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Local sub-problem $\ell_1$-norm merit function Eq. (8):
$\Phi_i^{(z, y)}(x_i) = F_i^z(x_i) + \sigma_i \|x_i - y\|_1$. -/
noncomputable def subMerit (f : EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ σ : ℝ)
    (y x : EuclideanSpace ℝ κ) : ℝ :=
  proxObj f z γ x + σ * l1Norm (x - y)

lemma subMerit_def (f : EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ σ : ℝ)
    (y x : EuclideanSpace ℝ κ) :
    subMerit f z γ σ y x = proxObj f z γ x + σ * l1Norm (x - y) := by rfl

@[simp, grind =] lemma subMerit_self (f : EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ σ : ℝ) (y : EuclideanSpace ℝ κ) :
    subMerit f z γ σ y y = proxObj f z γ y := by
  simp [subMerit_def]

/-- Lower-level $\ell_1$-norm merit function Eq. (9):
$\Phi^{(z, y)}(x) = \sum_{i \in \iota} F_i^z(x_i) + \sum_{i \in \iota} \sigma_i \|x_i - y\|_1$. -/
noncomputable def meritFun (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (σ : ι → ℝ) (y : EuclideanSpace ℝ κ) (x : ι → EuclideanSpace ℝ κ) : ℝ :=
  ∑ i : ι, proxObj (f i) z γ (x i) + ∑ i : ι, σ i * l1Norm (x i - y)

lemma meritFun_def (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (σ : ι → ℝ) (y : EuclideanSpace ℝ κ) (x : ι → EuclideanSpace ℝ κ) :
    meritFun f z γ σ y x =
      ∑ i : ι, proxObj (f i) z γ (x i) + ∑ i : ι, σ i * l1Norm (x i - y) := by rfl

lemma meritFun_eq_sum_subMerit (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (σ : ι → ℝ) (y : EuclideanSpace ℝ κ) (x : ι → EuclideanSpace ℝ κ) :
    meritFun f z γ σ y x = ∑ i : ι, subMerit (f i) z γ (σ i) y (x i) := by
  simp only [meritFun_def, subMerit_def, Finset.sum_add_distrib]

@[simp, grind =] lemma meritFun_const (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (σ : ι → ℝ) (y : EuclideanSpace ℝ κ) :
    meritFun f z γ σ y (fun _ ↦ y) = lowerLevelObj f z γ y := by
  simp [meritFun_def, lowerLevelObj_def]

/-- Fundamental merit-objective identity Eq. (10):
$\Phi^{(z, z)}(z, \dots, z) = \sum_{i \in \iota} f_i(z)$. -/
theorem meritFun_self_const (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (σ : ι → ℝ) :
    meritFun f z γ σ z (fun _ ↦ z) = ∑ i : ι, f i z := by
  simp [meritFun_const]

end MeritFunctions

section Increments

variable {ι κ : Type*}

/-- Local primal update increment $\Delta x_i = x_i^+ - y$ in Eq. (11). -/
def localIncrement (xPlus : ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) :
    ι → EuclideanSpace ℝ κ :=
  fun i ↦ xPlus i - y

lemma localIncrement_def (xPlus : ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) :
    localIncrement xPlus y = fun i ↦ xPlus i - y := by rfl

@[simp, grind =] lemma localIncrement_apply (xPlus : ι → EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (i : ι) :
    localIncrement xPlus y i = xPlus i - y := by rfl

/-- Consensus step increment $\Delta \tilde{x}_i = y^+ - x_i^+$ in Eq. (11). -/
def consensusIncrement (yPlus : EuclideanSpace ℝ κ) (xPlus : ι → EuclideanSpace ℝ κ) :
    ι → EuclideanSpace ℝ κ :=
  fun i ↦ yPlus - xPlus i

lemma consensusIncrement_def (yPlus : EuclideanSpace ℝ κ) (xPlus : ι → EuclideanSpace ℝ κ) :
    consensusIncrement yPlus xPlus = fun i ↦ yPlus - xPlus i := by rfl

@[simp, grind =] lemma consensusIncrement_apply (yPlus : EuclideanSpace ℝ κ)
    (xPlus : ι → EuclideanSpace ℝ κ) (i : ι) :
    consensusIncrement yPlus xPlus i = yPlus - xPlus i := by rfl

end Increments

end Papers.arxiv_2309_02660
