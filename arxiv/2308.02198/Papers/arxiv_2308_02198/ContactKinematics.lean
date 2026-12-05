module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Franceschini, Claudia Zoccarato,
   Selena Baldan, Matteo Frigo, Massimiliano Ferronato, Carlo Janna, Giovanni Isotton, Pietro
   Teatini, "Unexpected fault activation due to underground gas storage in produced reservoirs.
   Part I: Mathematical model and mechanisms", arXiv:2308.02198,
   https://arxiv.org/abs/2308.02198. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.Poromechanics
public import PaperLib.Optimization.Complementarity.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Strong Contact Kinematics, Signorini–Coulomb Conditions, and Terzaghi–Biot Equilibrium

Formalization under standard Lean axioms of the strong poromechanical frictional contact model
for a faulted porous medium on `EuclideanSpace ℝ (Fin d)` (with three-dimensional specializations
and non-degenerate poroelastic witnesses on `Fin 3`):

1. **Fracture normal–tangential kinematics and displacement jumps**: scalar normal projection
   `Papers.arxiv_2308_02198.normalComp`, tangential vector projection
   `Papers.arxiv_2308_02198.tangentialComp`,
   the continuous linear tangential projector `Papers.arxiv_2308_02198.tangentialProj`
   representing
   $\mathbf{1} - \vec{n}_f \otimes \vec{n}_f$, opposite fracture-wall normals
   `Papers.arxiv_2308_02198.fractureTopNormal` and `Papers.arxiv_2308_02198.fractureBotNormal`,
   and the
   displacement jump `Papers.arxiv_2308_02198.dispJump` decomposed into normal gap
   `Papers.arxiv_2308_02198.normalGap` and tangential slip
   `Papers.arxiv_2308_02198.tangentialSlip`.
2. **Signorini unilateral normal contact conditions**:
`Papers.arxiv_2308_02198.IsSignoriniNormal`,
   equivalence with `Complementarity.IsNCPSolution` on `Fin 1 → ℝ` and
   `Elasticity.IsKuhnTuckerPlastic`, strict-compression gap vanishing, strict-opening traction
   vanishing, and the unilateral variational inequality characterization
   `Papers.arxiv_2308_02198.isSignoriniNormal_iff_variational`.
3. **Coulomb frictional yield and sliding complementarity**:
`Papers.arxiv_2308_02198.coulombFrictionYield`
   and `Papers.arxiv_2308_02198.coulombYield`, positivity and monotonicity in normal traction,
   friction
   coefficient, and friction angle on $[0, \pi / 2)$, the frictional contact predicate
   `Papers.arxiv_2308_02198.IsCoulombFriction`, sliding traction
   `Papers.arxiv_2308_02198.slidingTraction`,
   sub-critical stick (`Papers.arxiv_2308_02198.dgT_eq_zero_of_norm_lt`), exact sliding alignment
   equivalence (`Papers.arxiv_2308_02198.isCoulombFriction_iff_eq_slidingTraction`), and the
   maximum
   plastic dissipation variational inequality
   (`Papers.arxiv_2308_02198.isCoulombFriction_iff_max_dissipation`).
4. **Stick, slip, and open fault operating modes**: `Papers.arxiv_2308_02198.IsStickState`,
   `Papers.arxiv_2308_02198.IsIncrementalStickState`, `Papers.arxiv_2308_02198.IsSlipState`, and
   `Papers.arxiv_2308_02198.IsOpenState`, pairwise disjointness, soundness with respect to
   Signorini and
   Coulomb contact laws, and exhaustive mode trichotomy.
5. **Terzaghi–Biot effective stress principle and strong momentum balance**: boundary effective-to-
   total stress `Papers.arxiv_2308_02198.terzaghiBoundaryStress`, bulk poroelastic stress
   `Papers.arxiv_2308_02198.biotDomainStress`, continuum infinitesimal strain
   `Papers.arxiv_2308_02198.symmGradField`, strong boundary-value equilibrium
   `Papers.arxiv_2308_02198.IsStrongMomentumBalance` with its weak virtual-work integral identity,
   and
   non-degenerate three-dimensional lithostatic poroelastic stick and slip witnesses.

## Main declarations

- `Papers.arxiv_2308_02198.normalComp`, `Papers.arxiv_2308_02198.tangentialComp`,
  `Papers.arxiv_2308_02198.tangentialProj`, `Papers.arxiv_2308_02198.fractureTopNormal`,
  `Papers.arxiv_2308_02198.fractureBotNormal`, `Papers.arxiv_2308_02198.dispJump`,
  `Papers.arxiv_2308_02198.normalGap`, `Papers.arxiv_2308_02198.tangentialSlip`,
  `Papers.arxiv_2308_02198.normalComp_smul_add_tangentialComp`,
  `Papers.arxiv_2308_02198.norm_sq_eq_normalComp_sq_add_tangentialComp_sq`,
  `Papers.arxiv_2308_02198.dispJump_decomp`.
- `Papers.arxiv_2308_02198.IsSignoriniNormal`,
`Papers.arxiv_2308_02198.isSignoriniNormal_iff_isNCPSolution`,
  `Papers.arxiv_2308_02198.gN_eq_zero_of_tN_neg`,
  `Papers.arxiv_2308_02198.tN_eq_zero_of_gN_pos`,
  `Papers.arxiv_2308_02198.isSignoriniNormal_iff_variational`.
- `Papers.arxiv_2308_02198.coulombFrictionYield`, `Papers.arxiv_2308_02198.coulombYield`,
  `Papers.arxiv_2308_02198.IsCoulombFriction`, `Papers.arxiv_2308_02198.slidingTraction`,
  `Papers.arxiv_2308_02198.dgT_eq_zero_of_norm_lt`,
  `Papers.arxiv_2308_02198.norm_eq_of_isCoulombFriction_of_ne_zero`,
  `Papers.arxiv_2308_02198.isCoulombFriction_iff_eq_slidingTraction`,
  `Papers.arxiv_2308_02198.isCoulombFriction_iff_max_dissipation`.
- `Papers.arxiv_2308_02198.IsStickState`, `Papers.arxiv_2308_02198.IsIncrementalStickState`,
  `Papers.arxiv_2308_02198.IsSlipState`, `Papers.arxiv_2308_02198.IsOpenState`,
  `Papers.arxiv_2308_02198.operatingMode_trichotomy_of_open_zero`,
  `Papers.arxiv_2308_02198.operatingMode_trichotomy_cohesionless`,
  `Papers.arxiv_2308_02198.operatingMode_trichotomy_cohesionless_angle`.
- `Papers.arxiv_2308_02198.terzaghiBoundaryStress`, `Papers.arxiv_2308_02198.biotDomainStress`,
  `Papers.arxiv_2308_02198.biotDomainStress_one`,
  `Papers.arxiv_2308_02198.toEuclideanLin_terzaghiBoundaryStress`,
  `Papers.arxiv_2308_02198.symmGradField`, `Papers.arxiv_2308_02198.IsStrongMomentumBalance`,
  `Papers.arxiv_2308_02198.IsStrongMomentumBalance.integral_symmGradField_eq`,
  `Papers.arxiv_2308_02198.exists_fin_three_lithostatic_stick_witness`,
  `Papers.arxiv_2308_02198.exists_fin_three_lithostatic_slip_witness`.

## Source correspondence

- `02_Model.tex`, Subsection "Strong formulation for the contact
  problem" (lines 20–150):
  - Fracture orientation and normal–tangential decomposition (lines 29–35, 85–89):
    `Papers.arxiv_2308_02198.normalComp`, `Papers.arxiv_2308_02198.tangentialComp`,
    `Papers.arxiv_2308_02198.tangentialProj`, `Papers.arxiv_2308_02198.fractureTopNormal`,
    `Papers.arxiv_2308_02198.fractureBotNormal`, `Papers.arxiv_2308_02198.dispJump`,
    `Papers.arxiv_2308_02198.normalGap`, `Papers.arxiv_2308_02198.tangentialSlip`,
    `Papers.arxiv_2308_02198.dispJump_decomp`.
  - Strong linear momentum balance `\label{eq:governing_eqs}` and `\label{eq:mom_bal}` (lines
    45–62): `Papers.arxiv_2308_02198.IsStrongMomentumBalance`,
    `Papers.arxiv_2308_02198.IsStrongMomentumBalance.integral_symmGradField_eq`.
  - Normal contact conditions `\label{eq:contact_cond_N}` (lines 64–73):
    `Papers.arxiv_2308_02198.IsSignoriniNormal`,
    `Papers.arxiv_2308_02198.isSignoriniNormal_iff_isNCPSolution`,
    `Papers.arxiv_2308_02198.gN_eq_zero_of_tN_neg`,
    `Papers.arxiv_2308_02198.tN_eq_zero_of_gN_pos`,
    `Papers.arxiv_2308_02198.isSignoriniNormal_iff_variational`.
  - Frictional contact conditions `\label{eq:contact_cond_T}`, and
    Coulomb yield `\label{eq:Coulomb}` (lines 74–105):
    `Papers.arxiv_2308_02198.coulombFrictionYield`, `Papers.arxiv_2308_02198.coulombYield`,
    `Papers.arxiv_2308_02198.IsCoulombFriction`, `Papers.arxiv_2308_02198.slidingTraction`,
    `Papers.arxiv_2308_02198.dgT_eq_zero_of_norm_lt`,
    `Papers.arxiv_2308_02198.isCoulombFriction_iff_eq_slidingTraction`,
    `Papers.arxiv_2308_02198.isCoulombFriction_iff_max_dissipation`.
  - Stick, slip, and open operating modes and sliding traction law (lines 106–123):
    `Papers.arxiv_2308_02198.IsStickState`, `Papers.arxiv_2308_02198.IsIncrementalStickState`,
    `Papers.arxiv_2308_02198.IsSlipState`, `Papers.arxiv_2308_02198.IsOpenState`,
    `Papers.arxiv_2308_02198.operatingMode_trichotomy_of_open_zero`,
    `Papers.arxiv_2308_02198.operatingMode_trichotomy_cohesionless`.
  - Terzaghi–Biot effective stress principle `\label{eq:terz_princ}` and symmetric gradient strain
    (lines 128–150): `Papers.arxiv_2308_02198.terzaghiBoundaryStress`,
    `Papers.arxiv_2308_02198.biotDomainStress`, `Papers.arxiv_2308_02198.symmGradField`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_02198

noncomputable section

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Fracture Normal–Tangential Decomposition and Jump Kinematics -/

section NormalTangentialDecomposition

variable {d : ℕ}

/-- Scalar normal component $v_N = \langle n_f, v \rangle$ of a Euclidean vector $v$ along a
fracture normal direction $n_f$. -/
def normalComp (nf v : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪nf, v⟫_ℝ

theorem normalComp_def (nf v : EuclideanSpace ℝ (Fin d)) : normalComp nf v = ⟪nf, v⟫_ℝ := rfl

@[simp, grind =]
theorem normalComp_zero_right (nf : EuclideanSpace ℝ (Fin d)) : normalComp nf 0 = 0 :=
  inner_zero_right nf

@[simp, grind =]
theorem normalComp_zero_left (v : EuclideanSpace ℝ (Fin d)) : normalComp 0 v = 0 :=
  inner_zero_left v

@[simp, grind =]
theorem normalComp_add (nf u v : EuclideanSpace ℝ (Fin d)) :
    normalComp nf (u + v) = normalComp nf u + normalComp nf v :=
  inner_add_right nf u v

@[simp, grind =]
theorem normalComp_neg (nf v : EuclideanSpace ℝ (Fin d)) :
    normalComp nf (-v) = -normalComp nf v :=
  inner_neg_right nf v

@[simp, grind =]
theorem normalComp_neg_left (nf v : EuclideanSpace ℝ (Fin d)) :
    normalComp (-nf) v = -normalComp nf v :=
  inner_neg_left nf v

@[simp, grind =]
theorem normalComp_sub (nf u v : EuclideanSpace ℝ (Fin d)) :
    normalComp nf (u - v) = normalComp nf u - normalComp nf v :=
  inner_sub_right nf u v

@[simp, grind =]
theorem normalComp_smul (nf : EuclideanSpace ℝ (Fin d)) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    normalComp nf (c • v) = c * normalComp nf v :=
  real_inner_smul_right nf v c

/-- Symmetry of the Euclidean normal pairing `normalComp u v = normalComp v u`. -/
theorem normalComp_comm (u v : EuclideanSpace ℝ (Fin d)) : normalComp u v = normalComp v u :=
  real_inner_comm v u

/-- Pairing a direction `nf` with itself gives `‖nf‖ ^ 2`. -/
theorem normalComp_self_eq_norm_sq (nf : EuclideanSpace ℝ (Fin d)) : normalComp nf nf = ‖nf‖ ^ 2 :=
  real_inner_self_eq_norm_sq nf

/-- For a unit normal `‖nf‖ = 1`, the normal component of `nf` along itself equals `1`. -/
@[simp]
theorem normalComp_self_of_norm_eq_one {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1) :
    normalComp nf nf = 1 := by
  rw [normalComp_self_eq_norm_sq, hnf, one_pow]

/-- Cauchy–Schwarz bound `|normalComp nf v| ≤ ‖v‖` when `‖nf‖ = 1`. -/
theorem abs_normalComp_le {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) : |normalComp nf v| ≤ ‖v‖ := by
  rw [normalComp_def]
  simpa only [hnf, one_mul] using abs_real_inner_le_norm nf v

/-- Tangential component $v_T = v - v_N n_f$ of a Euclidean vector $v$ relative to $n_f$. -/
def tangentialComp (nf v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  v - normalComp nf v • nf

theorem tangentialComp_def (nf v : EuclideanSpace ℝ (Fin d)) :
    tangentialComp nf v = v - normalComp nf v • nf := rfl

@[simp, grind =]
theorem tangentialComp_zero_right (nf : EuclideanSpace ℝ (Fin d)) : tangentialComp nf 0 = 0 := by
  simp [tangentialComp_def]

@[simp, grind =]
theorem tangentialComp_zero_left (v : EuclideanSpace ℝ (Fin d)) : tangentialComp 0 v = v := by
  simp [tangentialComp_def]

theorem tangentialComp_add (nf u v : EuclideanSpace ℝ (Fin d)) :
    tangentialComp nf (u + v) = tangentialComp nf u + tangentialComp nf v := by
  rw [tangentialComp_def, tangentialComp_def, tangentialComp_def, normalComp_add, add_smul]; abel

@[simp, grind =]
theorem tangentialComp_neg (nf v : EuclideanSpace ℝ (Fin d)) :
    tangentialComp nf (-v) = -tangentialComp nf v := by
  rw [tangentialComp_def, tangentialComp_def, normalComp_neg, neg_smul]; abel

/-- Reversing the orientation of `nf` leaves `tangentialComp` unchanged. -/
@[simp, grind =]
theorem tangentialComp_neg_left (nf v : EuclideanSpace ℝ (Fin d)) :
    tangentialComp (-nf) v = tangentialComp nf v := by
  rw [tangentialComp_def, tangentialComp_def, normalComp_neg_left, neg_smul_neg]

theorem tangentialComp_sub (nf u v : EuclideanSpace ℝ (Fin d)) :
    tangentialComp nf (u - v) = tangentialComp nf u - tangentialComp nf v := by
  rw [sub_eq_add_neg, tangentialComp_add, tangentialComp_neg, ← sub_eq_add_neg]

theorem tangentialComp_smul (nf : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : tangentialComp nf (c • v) = c • tangentialComp nf v := by
  rw [tangentialComp_def, tangentialComp_def, normalComp_smul, mul_smul, smul_sub]

/-- Additive normal–tangential reconstruction `normalComp nf v • nf + tangentialComp nf v = v`. -/
@[simp, grind =]
theorem normalComp_smul_add_tangentialComp (nf v : EuclideanSpace ℝ (Fin d)) :
    normalComp nf v • nf + tangentialComp nf v = v :=
  add_sub_cancel _ _

/-- A vector vanishes iff both its normal and tangential components relative to `nf` vanish. -/
theorem eq_zero_iff_normalComp_and_tangentialComp_eq_zero (nf v : EuclideanSpace ℝ (Fin d)) :
    v = 0 ↔ normalComp nf v = 0 ∧ tangentialComp nf v = 0 := by
  refine ⟨fun hv ↦ by subst hv; simp, fun ⟨hN, hT⟩ ↦ ?_⟩
  rw [← normalComp_smul_add_tangentialComp nf v, hN, hT, zero_smul, add_zero]

/-- For a unit normal `‖nf‖ = 1`, the tangential component of `nf` vanishes. -/
@[simp]
theorem tangentialComp_self {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1) :
    tangentialComp nf nf = 0 := by
  rw [tangentialComp_def, normalComp_self_of_norm_eq_one hnf, one_smul, sub_self]

/-- Any scalar multiple of a unit normal `nf` has zero tangential component. -/
@[simp]
theorem tangentialComp_smul_normal {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1) (c : ℝ) :
    tangentialComp nf (c • nf) = 0 := by
  rw [tangentialComp_smul, tangentialComp_self hnf, smul_zero]

/-- For a unit normal `‖nf‖ = 1`, `tangentialComp nf v` is orthogonal to `nf`. -/
theorem inner_tangentialComp_normal_eq_zero {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) : ⟪tangentialComp nf v, nf⟫_ℝ = 0 := by
  rw [tangentialComp_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnf,
    one_pow, mul_one, real_inner_comm nf v, normalComp_def, sub_self]

/-- Normal component of `tangentialComp nf v` vanishes when `‖nf‖ = 1`. -/
@[simp]
theorem normalComp_tangentialComp {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) : normalComp nf (tangentialComp nf v) = 0 := by
  rw [normalComp_def, real_inner_comm (tangentialComp nf v) nf,
    inner_tangentialComp_normal_eq_zero hnf]

/-- Idempotence of `tangentialComp` when `‖nf‖ = 1`. -/
@[simp]
theorem tangentialComp_idem {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    tangentialComp nf (tangentialComp nf v) = tangentialComp nf v := by
  rw [tangentialComp_def, normalComp_tangentialComp hnf, zero_smul, sub_zero]

/-- Orthogonal inner-product splitting into normal and tangential parts for `‖nf‖ = 1`. -/
theorem inner_eq_normalComp_mul_add_tangentialComp {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ =
      normalComp nf u * normalComp nf v + ⟪tangentialComp nf u, tangentialComp nf v⟫_ℝ := by
  rw [tangentialComp_def, tangentialComp_def, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hnf, one_pow, mul_one, real_inner_comm nf u, normalComp_def,
    normalComp_def]
  ring

/-- Pythagorean Euclidean norm decomposition into normal and tangential squares when `‖nf‖ = 1`. -/
theorem norm_sq_eq_normalComp_sq_add_tangentialComp_sq {nf : EuclideanSpace ℝ (Fin d)}
    (hnf : ‖nf‖ = 1) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = normalComp nf v ^ 2 + ‖tangentialComp nf v‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using
    inner_eq_normalComp_mul_add_tangentialComp hnf v v

/-- Contractive norm bound `‖tangentialComp nf v‖ ≤ ‖v‖` when `‖nf‖ = 1`. -/
theorem norm_tangentialComp_le {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) : ‖tangentialComp nf v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_normalComp_sq_add_tangentialComp_sq hnf v]
  linarith [sq_nonneg (normalComp nf v)]

/-- Continuous linear tangential projection operator $(\mathbf{1} - n_f \otimes n_f)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def tangentialProj (nf : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) nf).smulRight nf

theorem tangentialProj_def (nf : EuclideanSpace ℝ (Fin d)) :
    tangentialProj nf =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) nf).smulRight nf := rfl

@[simp, grind =]
theorem tangentialProj_apply (nf v : EuclideanSpace ℝ (Fin d)) :
    tangentialProj nf v = tangentialComp nf v := by
  rw [tangentialProj_def, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, ← normalComp_def,
    ← tangentialComp_def]

/-- Self-adjointness of `tangentialProj nf` with respect to the Euclidean inner product. -/
theorem inner_tangentialProj_left (nf u v : EuclideanSpace ℝ (Fin d)) :
    ⟪tangentialProj nf u, v⟫_ℝ = ⟪u, tangentialProj nf v⟫_ℝ := by
  rw [tangentialProj_apply, tangentialProj_apply, tangentialComp_def, tangentialComp_def,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, normalComp_def,
    normalComp_def, real_inner_comm nf u]
  ring

/-- Pointwise idempotence of `tangentialProj nf` when `‖nf‖ = 1`. -/
theorem tangentialProj_idem {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    tangentialProj nf (tangentialProj nf v) = tangentialProj nf v := by
  rw [tangentialProj_apply, tangentialProj_apply, tangentialComp_idem hnf]

/-- Operator-level idempotence `(tangentialProj nf).comp (tangentialProj nf) = tangentialProj nf`
when `‖nf‖ = 1`. -/
theorem tangentialProj_comp_self {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1) :
    (tangentialProj nf).comp (tangentialProj nf) = tangentialProj nf := by
  ext v i; exact congrArg (fun w ↦ w i) (tangentialProj_idem hnf v)

/-- Operator norm bound `‖tangentialProj nf‖ ≤ 1` when `‖nf‖ = 1`. -/
theorem opNorm_tangentialProj_le_one {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1) :
    ‖tangentialProj nf‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simpa only [tangentialProj_apply, one_mul] using norm_tangentialComp_le hnf v

/-- Outer unit normal $\vec{n}_f^+ = -\vec{n}_f$ to the top fracture surface $\Gamma_f^+$. -/
def fractureTopNormal (nf : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := -nf

theorem fractureTopNormal_def (nf : EuclideanSpace ℝ (Fin d)) : fractureTopNormal nf = -nf := rfl

/-- Outer unit normal $\vec{n}_f^- = \vec{n}_f$ to the bottom fracture surface $\Gamma_f^-$. -/
def fractureBotNormal (nf : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := nf

theorem fractureBotNormal_def (nf : EuclideanSpace ℝ (Fin d)) : fractureBotNormal nf = nf := rfl

@[simp, grind =]
theorem fractureTopNormal_add_fractureBotNormal (nf : EuclideanSpace ℝ (Fin d)) :
    fractureTopNormal nf + fractureBotNormal nf = 0 := neg_add_cancel nf

@[simp, grind =]
theorem norm_fractureTopNormal (nf : EuclideanSpace ℝ (Fin d)) : ‖fractureTopNormal nf‖ = ‖nf‖ :=
  norm_neg nf

@[simp, grind =]
theorem norm_fractureBotNormal (nf : EuclideanSpace ℝ (Fin d)) : ‖fractureBotNormal nf‖ = ‖nf‖ :=
  rfl

@[simp, grind =]
theorem normalComp_fractureTopNormal (nf v : EuclideanSpace ℝ (Fin d)) :
    normalComp (fractureTopNormal nf) v = -normalComp nf v := normalComp_neg_left nf v

@[simp, grind =]
theorem tangentialComp_fractureTopNormal (nf v : EuclideanSpace ℝ (Fin d)) :
    tangentialComp (fractureTopNormal nf) v = tangentialComp nf v := tangentialComp_neg_left nf v

/-- Displacement jump $\llbracket u \rrbracket = u_{\mathrm{top}} - u_{\mathrm{bottom}}$ across the
fracture interface. -/
def dispJump (uTop uBot : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := uTop - uBot

theorem dispJump_def (uTop uBot : EuclideanSpace ℝ (Fin d)) :
    dispJump uTop uBot = uTop - uBot := rfl

@[simp, grind =]
theorem dispJump_self (u : EuclideanSpace ℝ (Fin d)) : dispJump u u = 0 := sub_self u

theorem dispJump_eq_zero_iff (uTop uBot : EuclideanSpace ℝ (Fin d)) :
    dispJump uTop uBot = 0 ↔ uTop = uBot := sub_eq_zero

theorem dispJump_swap (uTop uBot : EuclideanSpace ℝ (Fin d)) :
    dispJump uBot uTop = -dispJump uTop uBot := (neg_sub uTop uBot).symm

/-- Scalar normal gap $g_N = \llbracket u \rrbracket \cdot n_f$ across the fracture. -/
def normalGap (nf uTop uBot : EuclideanSpace ℝ (Fin d)) : ℝ := normalComp nf (dispJump uTop uBot)

theorem normalGap_def (nf uTop uBot : EuclideanSpace ℝ (Fin d)) :
    normalGap nf uTop uBot = normalComp nf (dispJump uTop uBot) := rfl

@[simp, grind =]
theorem normalGap_self (nf u : EuclideanSpace ℝ (Fin d)) : normalGap nf u u = 0 := by
  rw [normalGap_def, dispJump_self, normalComp_zero_right]

theorem normalGap_eq_sub (nf uTop uBot : EuclideanSpace ℝ (Fin d)) :
    normalGap nf uTop uBot = normalComp nf uTop - normalComp nf uBot :=
  normalComp_sub nf uTop uBot

theorem normalGap_swap (nf uTop uBot : EuclideanSpace ℝ (Fin d)) :
    normalGap nf uBot uTop = -normalGap nf uTop uBot := by
  rw [normalGap_def, dispJump_swap, normalComp_neg, ← normalGap_def]

/-- Tangential slip vector $g_T = (\mathbf{1} - n_f \otimes n_f)\llbracket u \rrbracket$ across the
fracture. -/
def tangentialSlip (nf uTop uBot : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  tangentialComp nf (dispJump uTop uBot)

theorem tangentialSlip_def (nf uTop uBot : EuclideanSpace ℝ (Fin d)) :
    tangentialSlip nf uTop uBot = tangentialComp nf (dispJump uTop uBot) := rfl

@[simp, grind =]
theorem tangentialSlip_self (nf u : EuclideanSpace ℝ (Fin d)) : tangentialSlip nf u u = 0 := by
  rw [tangentialSlip_def, dispJump_self, tangentialComp_zero_right]

theorem tangentialSlip_eq_sub (nf uTop uBot : EuclideanSpace ℝ (Fin d)) :
    tangentialSlip nf uTop uBot = tangentialComp nf uTop - tangentialComp nf uBot :=
  tangentialComp_sub nf uTop uBot

theorem tangentialSlip_swap (nf uTop uBot : EuclideanSpace ℝ (Fin d)) :
    tangentialSlip nf uBot uTop = -tangentialSlip nf uTop uBot := by
  rw [tangentialSlip_def, dispJump_swap, tangentialComp_neg, ← tangentialSlip_def]

/-- Orthogonal decomposition of the displacement jump into normal gap and tangential slip:
$\llbracket u \rrbracket = g_N n_f + g_T$. -/
theorem dispJump_decomp (nf uTop uBot : EuclideanSpace ℝ (Fin d)) :
    dispJump uTop uBot = normalGap nf uTop uBot • nf + tangentialSlip nf uTop uBot :=
  (normalComp_smul_add_tangentialComp nf (dispJump uTop uBot)).symm

/-- Pythagorean decomposition of the squared jump norm when `‖nf‖ = 1`. -/
theorem norm_dispJump_sq {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1)
    (uTop uBot : EuclideanSpace ℝ (Fin d)) :
    ‖dispJump uTop uBot‖ ^ 2 =
      normalGap nf uTop uBot ^ 2 + ‖tangentialSlip nf uTop uBot‖ ^ 2 :=
  norm_sq_eq_normalComp_sq_add_tangentialComp_sq hnf (dispJump uTop uBot)

/-- The displacement jump vanishes iff both the normal gap and the tangential slip vanish. -/
theorem dispJump_eq_zero_iff_normalGap_and_tangentialSlip
    (nf uTop uBot : EuclideanSpace ℝ (Fin d)) :
    dispJump uTop uBot = 0 ↔ normalGap nf uTop uBot = 0 ∧ tangentialSlip nf uTop uBot = 0 :=
  eq_zero_iff_normalComp_and_tangentialComp_eq_zero nf (dispJump uTop uBot)

end NormalTangentialDecomposition

/-! ### 2. Signorini Unilateral Normal Contact Conditions -/

section SignoriniContact

/-- Signorini unilateral normal contact complementarity conditions: compressive traction
$t_N \le 0$, non-interpenetration $g_N \ge 0$, and complementarity $t_N g_N = 0$. -/
def IsSignoriniNormal (tN gN : ℝ) : Prop := tN ≤ 0 ∧ 0 ≤ gN ∧ tN * gN = 0

theorem isSignoriniNormal_def (tN gN : ℝ) :
    IsSignoriniNormal tN gN ↔ tN ≤ 0 ∧ 0 ≤ gN ∧ tN * gN = 0 := Iff.rfl

@[simp, grind =]
theorem isSignoriniNormal_iff {tN gN : ℝ} :
    IsSignoriniNormal tN gN ↔ tN ≤ 0 ∧ 0 ≤ gN ∧ tN * gN = 0 := Iff.rfl

theorem IsSignoriniNormal.tN_nonpos {tN gN : ℝ} (h : IsSignoriniNormal tN gN) : tN ≤ 0 := h.1

theorem IsSignoriniNormal.gN_nonneg {tN gN : ℝ} (h : IsSignoriniNormal tN gN) : 0 ≤ gN := h.2.1

theorem IsSignoriniNormal.mul_eq_zero {tN gN : ℝ} (h : IsSignoriniNormal tN gN) : tN * gN = 0 :=
  h.2.2

/-- Exact equivalence between `IsSignoriniNormal` and one-dimensional nonlinear complementarity
`Complementarity.IsNCPSolution` on `Fin 1 → ℝ` with primal variable `x := fun _ ↦ gN` and dual
map `F := fun _ _ ↦ -tN`. -/
theorem isSignoriniNormal_iff_isNCPSolution (tN gN : ℝ) :
    IsSignoriniNormal tN gN ↔
      Complementarity.IsNCPSolution (fun _ : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ -tN)
        (fun _ : Fin 1 ↦ gN) := by
  rw [isSignoriniNormal_iff, Complementarity.isNCPSolution_iff]
  refine ⟨fun ⟨htN, hgN, hmul⟩ ↦ ⟨fun _ ↦ hgN, fun _ ↦ neg_nonneg.mpr htN, fun _ ↦ ?_⟩,
    fun ⟨hgN, htN, hmul⟩ ↦ ⟨neg_nonneg.mp (htN 0), hgN 0, ?_⟩⟩
  · rw [mul_neg, mul_comm, hmul, neg_zero]
  · linarith [hmul 0]

/-- Equivalence between `IsSignoriniNormal tN gN` and Karush–Kuhn–Tucker complementarity
`Elasticity.IsKuhnTuckerPlastic gN tN`. -/
theorem isSignoriniNormal_iff_isKuhnTuckerPlastic (tN gN : ℝ) :
    IsSignoriniNormal tN gN ↔ Elasticity.IsKuhnTuckerPlastic gN tN := by
  rw [isSignoriniNormal_iff, Elasticity.isKuhnTuckerPlastic_iff, mul_comm]; tauto

/-- Under strictly compressive normal traction $t_N < 0$, Signorini contact forces the normal gap
to vanish ($g_N = 0$). -/
theorem gN_eq_zero_of_tN_neg {tN gN : ℝ} (htN : tN < 0) (h : IsSignoriniNormal tN gN) : gN = 0 :=
  (mul_eq_zero.mp h.mul_eq_zero).resolve_left htN.ne

/-- Under strictly positive fracture opening $g_N > 0$, Signorini contact forces the normal
traction to vanish ($t_N = 0$). -/
theorem tN_eq_zero_of_gN_pos {tN gN : ℝ} (hgN : 0 < gN) (h : IsSignoriniNormal tN gN) : tN = 0 :=
  (mul_eq_zero.mp h.mul_eq_zero).resolve_right hgN.ne'

/-- Unilateral variational inequality characterization of Signorini normal contact over the
compressive cone $\{\mu_N \in \mathbb{R} \mid \mu_N \le 0\}$:
`IsSignoriniNormal tN gN ↔ tN ≤ 0 ∧ ∀ μN ≤ 0, 0 ≤ (tN - μN) * gN`. -/
theorem isSignoriniNormal_iff_variational {tN gN : ℝ} :
    IsSignoriniNormal tN gN ↔ tN ≤ 0 ∧ ∀ μN : ℝ, μN ≤ 0 → 0 ≤ (tN - μN) * gN := by
  rw [isSignoriniNormal_iff]
  constructor
  · rintro ⟨htN, hgN, hmul⟩
    refine ⟨htN, fun μN hμN ↦ ?_⟩
    rw [sub_mul, hmul, zero_sub, neg_mul_eq_neg_mul]
    exact mul_nonneg (neg_nonneg.mpr hμN) hgN
  · rintro ⟨htN, hvar⟩
    have hgN : 0 ≤ gN := by linarith [hvar (tN - 1) (by linarith)]
    have hmul_nonneg : 0 ≤ tN * gN := by simpa only [sub_zero] using hvar 0 le_rfl
    exact ⟨htN, hgN, le_antisymm (mul_nonpos_of_nonpos_of_nonneg htN hgN) hmul_nonneg⟩

end SignoriniContact

/-! ### 3. Coulomb Yield Criterion and Frictional Contact Conditions -/

section CoulombFriction

/-- Coulomb shear strength $\tau_{\max} = c - t_N \mu$ in terms of cohesion $c$, normal traction
$t_N$, and friction coefficient $\mu$. -/
def coulombFrictionYield (c tN μ : ℝ) : ℝ := c - tN * μ

theorem coulombFrictionYield_def (c tN μ : ℝ) : coulombFrictionYield c tN μ = c - tN * μ := rfl

@[simp, grind =]
theorem coulombFrictionYield_zero_traction (c μ : ℝ) : coulombFrictionYield c 0 μ = c := by
  simp [coulombFrictionYield_def]

@[simp, grind =]
theorem coulombFrictionYield_zero_friction (c tN : ℝ) : coulombFrictionYield c tN 0 = c := by
  simp [coulombFrictionYield_def]

@[simp, grind =]
theorem coulombFrictionYield_zero_cohesion (tN μ : ℝ) :
    coulombFrictionYield 0 tN μ = -(tN * μ) := by simp [coulombFrictionYield_def]

/-- Coulomb shear strength $\tau_{\max} = c - t_N \tan\varphi$ in terms of cohesion $c$, normal
traction $t_N$, and friction angle $\varphi$. -/
def coulombYield (c tN φ : ℝ) : ℝ := c - tN * Real.tan φ

theorem coulombYield_def (c tN φ : ℝ) : coulombYield c tN φ = c - tN * Real.tan φ := rfl

/-- `coulombYield` coincides with `coulombFrictionYield` evaluated at $\mu = \tan\varphi$. -/
theorem coulombYield_eq_coulombFrictionYield (c tN φ : ℝ) :
    coulombYield c tN φ = coulombFrictionYield c tN (Real.tan φ) := rfl

@[simp, grind =]
theorem coulombYield_zero_traction (c φ : ℝ) : coulombYield c 0 φ = c := by simp [coulombYield_def]

@[simp, grind =]
theorem coulombYield_zero_angle (c tN : ℝ) : coulombYield c tN 0 = c := by simp [coulombYield_def]

@[simp, grind =]
theorem coulombYield_zero_cohesion (tN φ : ℝ) :
    coulombYield 0 tN φ = -(tN * Real.tan φ) := by simp [coulombYield_def]

/-- Nonnegativity of `coulombFrictionYield c tN μ` for $c \ge 0$, $t_N \le 0$, and $\mu \ge 0$. -/
theorem coulombFrictionYield_nonneg {c tN μ : ℝ} (hc : 0 ≤ c) (htN : tN ≤ 0) (hμ : 0 ≤ μ) :
    0 ≤ coulombFrictionYield c tN μ := by
  rw [coulombFrictionYield_def]; linarith [mul_nonpos_of_nonpos_of_nonneg htN hμ]

/-- Strict positivity of `coulombFrictionYield c tN μ` when $c > 0$, $t_N \le 0$, and $\mu \ge 0$.
-/
theorem coulombFrictionYield_pos {c tN μ : ℝ} (hc : 0 < c) (htN : tN ≤ 0) (hμ : 0 ≤ μ) :
    0 < coulombFrictionYield c tN μ := by
  rw [coulombFrictionYield_def]; linarith [mul_nonpos_of_nonpos_of_nonneg htN hμ]

/-- `coulombFrictionYield c tN μ` is antitone in normal traction $t_N$ when $\mu \ge 0$. -/
theorem antitone_coulombFrictionYield_tN (c : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    Antitone (fun tN ↦ coulombFrictionYield c tN μ) := by
  intro t₁ t₂ ht; dsimp only
  rw [coulombFrictionYield_def, coulombFrictionYield_def]
  linarith [mul_le_mul_of_nonneg_right ht hμ]

/-- `coulombFrictionYield c tN μ` is monotone in $\mu$ under compression $t_N \le 0$. -/
theorem monotone_coulombFrictionYield_mu (c : ℝ) {tN : ℝ} (htN : tN ≤ 0) :
    Monotone (fun μ ↦ coulombFrictionYield c tN μ) := by
  intro μ₁ μ₂ hμ; dsimp only
  rw [coulombFrictionYield_def, coulombFrictionYield_def]
  linarith [mul_le_mul_of_nonpos_left hμ htN]

private lemma tan_nonneg_of_mem_Ico_pi_div_two {φ : ℝ} (hφ : φ ∈ Set.Ico 0 (Real.pi / 2)) :
    0 ≤ Real.tan φ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩).le

/-- Nonnegativity of `coulombYield c tN φ` for $c \ge 0$, $t_N \le 0$, and
$\varphi \in [0, \pi / 2)$. -/
theorem coulombYield_nonneg {c tN φ : ℝ} (hc : 0 ≤ c) (htN : tN ≤ 0)
    (hφ : φ ∈ Set.Ico 0 (Real.pi / 2)) : 0 ≤ coulombYield c tN φ :=
  coulombFrictionYield_nonneg hc htN (tan_nonneg_of_mem_Ico_pi_div_two hφ)

/-- Strict positivity of `coulombYield c tN φ` for $c > 0$, $t_N \le 0$, and
$\varphi \in [0, \pi / 2)$. -/
theorem coulombYield_pos {c tN φ : ℝ} (hc : 0 < c) (htN : tN ≤ 0)
    (hφ : φ ∈ Set.Ico 0 (Real.pi / 2)) : 0 < coulombYield c tN φ :=
  coulombFrictionYield_pos hc htN (tan_nonneg_of_mem_Ico_pi_div_two hφ)

/-- `coulombYield c tN φ` is antitone in normal traction $t_N$ for $\varphi \in [0, \pi / 2)$. -/
theorem antitone_coulombYield_tN (c : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Ico 0 (Real.pi / 2)) :
    Antitone (fun tN ↦ coulombYield c tN φ) :=
  antitone_coulombFrictionYield_tN c (tan_nonneg_of_mem_Ico_pi_div_two hφ)

/-- `coulombYield c tN φ` is monotone in the friction angle $\varphi$ on $[0, \pi / 2)$ under
compression $t_N \le 0$. -/
theorem monotoneOn_coulombYield_angle (c : ℝ) {tN : ℝ} (htN : tN ≤ 0) :
    MonotoneOn (fun φ ↦ coulombYield c tN φ) (Set.Ico 0 (Real.pi / 2)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hle
  have hsub : Set.Ico (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun x hx ↦ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  exact monotone_coulombFrictionYield_mu c htN
    ((Real.strictMonoOn_tan.mono hsub).monotoneOn hφ₁ hφ₂ hle)

variable {d : ℕ}

/-- Coulomb frictional contact conditions pairing tangential traction $t_T$, incremental tangential
slip $\Delta g_T$, and shear yield threshold $\tau_{\max}$: $\|t_T\|_2 \le \tau_{\max}$ and
$\langle \Delta g_T, t_T \rangle - \tau_{\max} \|\Delta g_T\|_2 = 0$. -/
def IsCoulombFriction (tT dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) : Prop :=
  ‖tT‖ ≤ τMax ∧ ⟪dgT, tT⟫_ℝ - τMax * ‖dgT‖ = 0

theorem isCoulombFriction_def (tT dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    IsCoulombFriction tT dgT τMax ↔ ‖tT‖ ≤ τMax ∧ ⟪dgT, tT⟫_ℝ - τMax * ‖dgT‖ = 0 := Iff.rfl

@[simp, grind =]
theorem isCoulombFriction_iff {tT dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ} :
    IsCoulombFriction tT dgT τMax ↔ ‖tT‖ ≤ τMax ∧ ⟪dgT, tT⟫_ℝ - τMax * ‖dgT‖ = 0 := Iff.rfl

theorem IsCoulombFriction.norm_le {tT dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (h : IsCoulombFriction tT dgT τMax) : ‖tT‖ ≤ τMax := h.1

/-- Any admissible Coulomb state forces $\tau_{\max} \ge 0$. -/
theorem IsCoulombFriction.tauMax_nonneg {tT dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (h : IsCoulombFriction tT dgT τMax) : 0 ≤ τMax := (norm_nonneg tT).trans h.1

theorem IsCoulombFriction.inner_eq {tT dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (h : IsCoulombFriction tT dgT τMax) : ⟪dgT, tT⟫_ℝ = τMax * ‖dgT‖ := sub_eq_zero.mp h.2

/-- Nonnegativity of frictional dissipation $\langle \Delta g_T, t_T \rangle \ge 0$ under
`IsCoulombFriction`. -/
theorem IsCoulombFriction.dissipation_nonneg {tT dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (h : IsCoulombFriction tT dgT τMax) : 0 ≤ ⟪dgT, tT⟫_ℝ := by
  rw [h.inner_eq]; exact mul_nonneg h.tauMax_nonneg (norm_nonneg dgT)

/-- Coulomb sliding traction vector $t_T^* = (\tau_{\max} / \|\Delta g_T\|_2) \Delta g_T$ aligned
with nonzero incremental tangential slip $\Delta g_T$. -/
def slidingTraction (τMax : ℝ) (dgT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (τMax / ‖dgT‖) • dgT

theorem slidingTraction_def (τMax : ℝ) (dgT : EuclideanSpace ℝ (Fin d)) :
    slidingTraction τMax dgT = (τMax / ‖dgT‖) • dgT := rfl

@[simp, grind =]
theorem slidingTraction_zero_left (dgT : EuclideanSpace ℝ (Fin d)) : slidingTraction 0 dgT = 0 := by
  simp [slidingTraction_def]

@[simp, grind =]
theorem slidingTraction_zero_right (τMax : ℝ) :
    slidingTraction τMax (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [slidingTraction_def]

/-- For $\tau_{\max} \ge 0$ and $\Delta g_T \ne 0$, the sliding traction has norm $\tau_{\max}$. -/
theorem norm_slidingTraction {τMax : ℝ} {dgT : EuclideanSpace ℝ (Fin d)} (hτ : 0 ≤ τMax)
    (hdg : dgT ≠ 0) : ‖slidingTraction τMax dgT‖ = τMax := by
  have hnorm_pos : 0 < ‖dgT‖ := norm_pos_iff.mpr hdg
  rw [slidingTraction_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hτ hnorm_pos.le),
    div_mul_cancel₀ _ hnorm_pos.ne']

/-- Strictly sub-critical shear traction $\|t_T\|_2 < \tau_{\max}$ forces zero incremental slip
$\Delta g_T = 0$. -/
theorem dgT_eq_zero_of_norm_lt {tT dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (hlt : ‖tT‖ < τMax) (h : IsCoulombFriction tT dgT τMax) : dgT = 0 := by
  by_contra hne
  have hpos : 0 < ‖dgT‖ := norm_pos_iff.mpr hne
  have hstrict : ‖dgT‖ * ‖tT‖ < τMax * ‖dgT‖ := by
    simpa only [mul_comm] using mul_lt_mul_of_pos_left hlt hpos
  linarith [real_inner_le_norm dgT tT, h.inner_eq]

/-- Active tangential sliding $\Delta g_T \ne 0$ under `IsCoulombFriction` saturates the yield
bound $\|t_T\|_2 = \tau_{\max}$. -/
theorem norm_eq_of_isCoulombFriction_of_ne_zero {tT dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (hdg : dgT ≠ 0) (h : IsCoulombFriction tT dgT τMax) : ‖tT‖ = τMax :=
  h.norm_le.lt_or_eq.resolve_left fun hlt ↦ hdg (dgT_eq_zero_of_norm_lt hlt h)

/-- For nonzero incremental slip $\Delta g_T \ne 0$ and $\tau_{\max} \ge 0$, `IsCoulombFriction` is
equivalent to the sliding alignment equality $t_T = (\tau_{\max} / \|\Delta g_T\|_2) \Delta g_T$. -/
theorem isCoulombFriction_iff_eq_slidingTraction {tT dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (hdg : dgT ≠ 0) (hτ : 0 ≤ τMax) :
    IsCoulombFriction tT dgT τMax ↔ tT = slidingTraction τMax dgT := by
  have hpos : 0 < ‖dgT‖ := norm_pos_iff.mpr hdg
  constructor
  · intro h
    have hinner_s : ⟪tT, slidingTraction τMax dgT⟫_ℝ = τMax ^ 2 := by
      rw [slidingTraction_def, real_inner_smul_right, real_inner_comm dgT tT, h.inner_eq]
      field_simp [hpos.ne']
    have hnorm_t : ‖tT‖ ^ 2 ≤ τMax ^ 2 := pow_le_pow_left₀ (norm_nonneg tT) h.norm_le 2
    have hsub_sq : ‖tT - slidingTraction τMax dgT‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hinner_s, norm_slidingTraction hτ hdg]; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsub_sq (sq_nonneg _))))
  · rintro rfl
    rw [isCoulombFriction_iff, norm_slidingTraction hτ hdg]
    refine ⟨le_rfl, ?_⟩
    rw [slidingTraction_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hpos.ne']; ring

/-- Maximum plastic dissipation characterization of Coulomb friction for $\tau_{\max} \ge 0$:
`IsCoulombFriction tT dgT τMax` holds iff $\|t_T\|_2 \le \tau_{\max}$ and
$\langle t_T - \mu_T, \Delta g_T \rangle \ge 0$ for every admissible shear traction
$\|\mu_T\|_2 \le \tau_{\max}$. -/
theorem isCoulombFriction_iff_max_dissipation {tT dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (hτ : 0 ≤ τMax) :
    IsCoulombFriction tT dgT τMax ↔
      ‖tT‖ ≤ τMax ∧ ∀ μT : EuclideanSpace ℝ (Fin d), ‖μT‖ ≤ τMax → 0 ≤ ⟪tT - μT, dgT⟫_ℝ := by
  constructor
  · intro h
    refine ⟨h.norm_le, fun μT hμT ↦ ?_⟩
    have hcs : ⟪μT, dgT⟫_ℝ ≤ τMax * ‖dgT‖ :=
      (real_inner_le_norm μT dgT).trans (mul_le_mul_of_nonneg_right hμT (norm_nonneg dgT))
    rw [inner_sub_left, real_inner_comm dgT tT, h.inner_eq]; linarith
  · rintro ⟨htT, hmax⟩
    rw [isCoulombFriction_iff]
    refine ⟨htT, ?_⟩
    by_cases hdg : dgT = 0
    · subst hdg; simp
    · have hpos : 0 < ‖dgT‖ := norm_pos_iff.mpr hdg
      have hupper : ⟪dgT, tT⟫_ℝ ≤ τMax * ‖dgT‖ := by
        calc ⟪dgT, tT⟫_ℝ ≤ ‖dgT‖ * ‖tT‖ := real_inner_le_norm dgT tT
          _ ≤ ‖dgT‖ * τMax := mul_le_mul_of_nonneg_left htT hpos.le
          _ = τMax * ‖dgT‖ := mul_comm _ _
      have htest := hmax (slidingTraction τMax dgT) (norm_slidingTraction hτ hdg).le
      rw [inner_sub_left, real_inner_comm dgT tT, slidingTraction_def, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at htest
      have hsimpl : (τMax / ‖dgT‖) * ‖dgT‖ ^ 2 = τMax * ‖dgT‖ := by field_simp [hpos.ne']
      linarith

end CoulombFriction

/-! ### 4. Stick, Slip, and Open Operating Modes -/

section OperatingModes

variable {d : ℕ}

/-- Full stick operating mode on a fracture point: compressive normal traction ($t_N < 0$),
admissible shear traction ($\|t_T\|_2 \le \tau_{\max}$), continuous displacement
($\llbracket u \rrbracket = 0$), and zero incremental tangential slip ($\Delta g_T = 0$). -/
def IsStickState (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) : Prop :=
  normalComp nf t < 0 ∧ ‖tangentialComp nf t‖ ≤ τMax ∧ dispJump uTop uBot = 0 ∧ dgT = 0

theorem isStickState_def (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    IsStickState nf t uTop uBot dgT τMax ↔
      normalComp nf t < 0 ∧ ‖tangentialComp nf t‖ ≤ τMax ∧ dispJump uTop uBot = 0 ∧ dgT = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isStickState_iff {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ} :
    IsStickState nf t uTop uBot dgT τMax ↔
      normalComp nf t < 0 ∧ ‖tangentialComp nf t‖ ≤ τMax ∧ dispJump uTop uBot = 0 ∧ dgT = 0 :=
  Iff.rfl

/-- Incremental stick operating mode in a quasi-static time step: compressive normal traction
($t_N < 0$), admissible shear traction ($\|t_T\|_2 \le \tau_{\max}$), closed normal gap
($g_N = 0$), and zero incremental tangential slip ($\Delta g_T = 0$). -/
def IsIncrementalStickState (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) : Prop :=
  normalComp nf t < 0 ∧ ‖tangentialComp nf t‖ ≤ τMax ∧ normalGap nf uTop uBot = 0 ∧ dgT = 0

theorem isIncrementalStickState_def (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    IsIncrementalStickState nf t uTop uBot dgT τMax ↔
      normalComp nf t < 0 ∧ ‖tangentialComp nf t‖ ≤ τMax ∧ normalGap nf uTop uBot = 0 ∧ dgT = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isIncrementalStickState_iff {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ} :
    IsIncrementalStickState nf t uTop uBot dgT τMax ↔
      normalComp nf t < 0 ∧ ‖tangentialComp nf t‖ ≤ τMax ∧ normalGap nf uTop uBot = 0 ∧ dgT = 0 :=
  Iff.rfl

/-- Slip operating mode on a fracture point: compressive normal traction ($t_N < 0$), closed normal
gap ($g_N = 0$), nonzero incremental tangential slip ($\Delta g_T \ne 0$), and tangential traction
aligned with sliding via `slidingTraction`. -/
def IsSlipState (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) : Prop :=
  normalComp nf t < 0 ∧ normalGap nf uTop uBot = 0 ∧ dgT ≠ 0 ∧
    tangentialComp nf t = slidingTraction τMax dgT

theorem isSlipState_def (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    IsSlipState nf t uTop uBot dgT τMax ↔
      normalComp nf t < 0 ∧ normalGap nf uTop uBot = 0 ∧ dgT ≠ 0 ∧
        tangentialComp nf t = slidingTraction τMax dgT := Iff.rfl

@[simp, grind =]
theorem isSlipState_iff {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ} :
    IsSlipState nf t uTop uBot dgT τMax ↔
      normalComp nf t < 0 ∧ normalGap nf uTop uBot = 0 ∧ dgT ≠ 0 ∧
        tangentialComp nf t = slidingTraction τMax dgT := Iff.rfl

/-- Open operating mode on a fracture point: vanishing normal traction ($t_N = 0$),
non-interpenetrating gap ($g_N \ge 0$), and zero total fault traction ($t = 0$). -/
def IsOpenState (nf t uTop uBot : EuclideanSpace ℝ (Fin d)) : Prop :=
  normalComp nf t = 0 ∧ 0 ≤ normalGap nf uTop uBot ∧ t = 0

theorem isOpenState_def (nf t uTop uBot : EuclideanSpace ℝ (Fin d)) :
    IsOpenState nf t uTop uBot ↔ normalComp nf t = 0 ∧ 0 ≤ normalGap nf uTop uBot ∧ t = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isOpenState_iff {nf t uTop uBot : EuclideanSpace ℝ (Fin d)} :
    IsOpenState nf t uTop uBot ↔ normalComp nf t = 0 ∧ 0 ≤ normalGap nf uTop uBot ∧ t = 0 :=
  Iff.rfl

/-- Every full stick state is an incremental stick state. -/
theorem IsStickState.toIncrementalStickState {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)}
    {τMax : ℝ} (h : IsStickState nf t uTop uBot dgT τMax) :
    IsIncrementalStickState nf t uTop uBot dgT τMax := by
  rcases h with ⟨htN, htT, hjump, hdg⟩
  exact ⟨htN, htT, by rw [normalGap_def, hjump, normalComp_zero_right], hdg⟩

/-- With zero accumulated tangential slip, `IsStickState` and `IsIncrementalStickState` coincide. -/
theorem isStickState_iff_isIncrementalStickState_of_tangentialSlip_eq_zero
    {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (hsl : tangentialSlip nf uTop uBot = 0) :
    IsStickState nf t uTop uBot dgT τMax ↔ IsIncrementalStickState nf t uTop uBot dgT τMax :=
  ⟨IsStickState.toIncrementalStickState, fun ⟨htN, htT, hgN, hdg⟩ ↦
    ⟨htN, htT, (dispJump_eq_zero_iff_normalGap_and_tangentialSlip nf uTop uBot).mpr ⟨hgN, hsl⟩,
      hdg⟩⟩

/-- Incremental stick and slip operating modes are mutually exclusive. -/
theorem not_isIncrementalStickState_and_isSlipState
    (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    ¬ (IsIncrementalStickState nf t uTop uBot dgT τMax ∧ IsSlipState nf t uTop uBot dgT τMax) :=
  fun ⟨hstick, hslip⟩ ↦ hslip.2.2.1 hstick.2.2.2

/-- Full stick and slip operating modes are mutually exclusive. -/
theorem not_isStickState_and_isSlipState
    (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    ¬ (IsStickState nf t uTop uBot dgT τMax ∧ IsSlipState nf t uTop uBot dgT τMax) :=
  fun ⟨hstick, hslip⟩ ↦
    not_isIncrementalStickState_and_isSlipState nf t uTop uBot dgT τMax
      ⟨hstick.toIncrementalStickState, hslip⟩

/-- Incremental stick and open operating modes are mutually exclusive. -/
theorem not_isIncrementalStickState_and_isOpenState
    (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    ¬ (IsIncrementalStickState nf t uTop uBot dgT τMax ∧ IsOpenState nf t uTop uBot) :=
  fun ⟨hstick, hopen⟩ ↦ hstick.1.ne hopen.1

/-- Full stick and open operating modes are mutually exclusive. -/
theorem not_isStickState_and_isOpenState
    (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    ¬ (IsStickState nf t uTop uBot dgT τMax ∧ IsOpenState nf t uTop uBot) :=
  fun ⟨hstick, hopen⟩ ↦
    not_isIncrementalStickState_and_isOpenState nf t uTop uBot dgT τMax
      ⟨hstick.toIncrementalStickState, hopen⟩

/-- Slip and open operating modes are mutually exclusive. -/
theorem not_isSlipState_and_isOpenState
    (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    ¬ (IsSlipState nf t uTop uBot dgT τMax ∧ IsOpenState nf t uTop uBot) :=
  fun ⟨hslip, hopen⟩ ↦ hslip.1.ne hopen.1

/-- Every incremental stick state satisfies both `IsSignoriniNormal` and `IsCoulombFriction`. -/
theorem IsIncrementalStickState.toSignoriniAndCoulomb
    {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (h : IsIncrementalStickState nf t uTop uBot dgT τMax) :
    IsSignoriniNormal (normalComp nf t) (normalGap nf uTop uBot) ∧
      IsCoulombFriction (tangentialComp nf t) dgT τMax := by
  rcases h with ⟨htN, htT, hgN, rfl⟩
  exact ⟨⟨htN.le, hgN.symm.le, by rw [hgN, mul_zero]⟩, ⟨htT, by simp⟩⟩

/-- Every full stick state satisfies both `IsSignoriniNormal` and `IsCoulombFriction`. -/
theorem IsStickState.toSignoriniAndCoulomb
    {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (h : IsStickState nf t uTop uBot dgT τMax) :
    IsSignoriniNormal (normalComp nf t) (normalGap nf uTop uBot) ∧
      IsCoulombFriction (tangentialComp nf t) dgT τMax :=
  h.toIncrementalStickState.toSignoriniAndCoulomb

/-- Every slip state with $\tau_{\max} \ge 0$ satisfies both `IsSignoriniNormal` and
`IsCoulombFriction`. -/
theorem IsSlipState.toSignoriniAndCoulomb
    {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ} (hτ : 0 ≤ τMax)
    (h : IsSlipState nf t uTop uBot dgT τMax) :
    IsSignoriniNormal (normalComp nf t) (normalGap nf uTop uBot) ∧
      IsCoulombFriction (tangentialComp nf t) dgT τMax := by
  rcases h with ⟨htN, hgN, hdg, hslide⟩
  exact ⟨⟨htN.le, hgN.symm.le, by rw [hgN, mul_zero]⟩,
    (isCoulombFriction_iff_eq_slidingTraction hdg hτ).mpr hslide⟩

/-- Every open state satisfies `IsSignoriniNormal`, and satisfies `IsCoulombFriction` whenever
$\tau_{\max} \ge 0$ and either $\tau_{\max} = 0$ or $\Delta g_T = 0$. -/
theorem IsOpenState.toSignoriniAndCoulomb
    {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ} (hτ : 0 ≤ τMax)
    (hopen_slip : τMax = 0 ∨ dgT = 0) (h : IsOpenState nf t uTop uBot) :
    IsSignoriniNormal (normalComp nf t) (normalGap nf uTop uBot) ∧
      IsCoulombFriction (tangentialComp nf t) dgT τMax := by
  rcases h with ⟨htN, hgN, rfl⟩
  refine ⟨⟨htN.le, hgN, by rw [htN, zero_mul]⟩, ?_⟩
  rw [isCoulombFriction_iff, tangentialComp_zero_right, norm_zero, inner_zero_right]
  exact ⟨hτ, by rcases hopen_slip with rfl | rfl <;> simp⟩

/-- Exhaustive trichotomy into incremental stick, slip, or open operating modes for any contact
state satisfying `IsSignoriniNormal`, `IsCoulombFriction`, and the open-fault zero-traction rule
`normalComp nf t = 0 → t = 0`. -/
theorem operatingMode_trichotomy_of_open_zero
    {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (hSig : IsSignoriniNormal (normalComp nf t) (normalGap nf uTop uBot))
    (hCoul : IsCoulombFriction (tangentialComp nf t) dgT τMax)
    (hOpen : normalComp nf t = 0 → t = 0) :
    IsIncrementalStickState nf t uTop uBot dgT τMax ∨
      IsSlipState nf t uTop uBot dgT τMax ∨ IsOpenState nf t uTop uBot := by
  rcases hSig.tN_nonpos.lt_or_eq with htN_neg | htN_zero
  · have hgN : normalGap nf uTop uBot = 0 := gN_eq_zero_of_tN_neg htN_neg hSig
    by_cases hdg : dgT = 0
    · exact Or.inl ⟨htN_neg, hCoul.norm_le, hgN, hdg⟩
    · exact Or.inr (Or.inl ⟨htN_neg, hgN, hdg,
        (isCoulombFriction_iff_eq_slidingTraction hdg hCoul.tauMax_nonneg).mp hCoul⟩)
  · exact Or.inr (Or.inr ⟨htN_zero, hSig.gN_nonneg, hOpen htN_zero⟩)

/-- Unconditional exhaustive operating-mode trichotomy for cohesionless (`c = 0`) Coulomb friction
with coefficient $\mu$: when $t_N = 0$, $\tau_{\max} = 0$ forces $t_T = 0$ and hence $t = 0$. -/
theorem operatingMode_trichotomy_cohesionless
    {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hSig : IsSignoriniNormal (normalComp nf t) (normalGap nf uTop uBot))
    (hCoul :
      IsCoulombFriction (tangentialComp nf t) dgT (coulombFrictionYield 0 (normalComp nf t) μ)) :
    IsIncrementalStickState nf t uTop uBot dgT (coulombFrictionYield 0 (normalComp nf t) μ) ∨
      IsSlipState nf t uTop uBot dgT (coulombFrictionYield 0 (normalComp nf t) μ) ∨
      IsOpenState nf t uTop uBot := by
  refine operatingMode_trichotomy_of_open_zero hSig hCoul fun htN0 ↦ ?_
  have hnorm0 : ‖tangentialComp nf t‖ ≤ 0 := by
    simpa only [htN0, coulombFrictionYield_zero_traction] using hCoul.norm_le
  exact (eq_zero_iff_normalComp_and_tangentialComp_eq_zero nf t).mpr
    ⟨htN0, norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))⟩

/-- Unconditional exhaustive operating-mode trichotomy for cohesionless (`c = 0`) Coulomb friction
parameterized by friction angle $\varphi$. -/
theorem operatingMode_trichotomy_cohesionless_angle
    {nf t uTop uBot dgT : EuclideanSpace ℝ (Fin d)} {φ : ℝ}
    (hSig : IsSignoriniNormal (normalComp nf t) (normalGap nf uTop uBot))
    (hCoul : IsCoulombFriction (tangentialComp nf t) dgT (coulombYield 0 (normalComp nf t) φ)) :
    IsIncrementalStickState nf t uTop uBot dgT (coulombYield 0 (normalComp nf t) φ) ∨
      IsSlipState nf t uTop uBot dgT (coulombYield 0 (normalComp nf t) φ) ∨
      IsOpenState nf t uTop uBot :=
  operatingMode_trichotomy_cohesionless hSig hCoul

end OperatingModes

/-! ### 5. Terzaghi–Biot Principle, Continuum Strain, and Strong Momentum Balance -/

section TerzaghiBiotAndMomentum

variable {d : ℕ}

private lemma toEuclideanLin_single_apply (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
  change (A.mulVec (EuclideanSpace.single j (1 : ℝ))) i = A i j
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro k _ hkj; simp [EuclideanSpace.single, hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Terzaghi total stress tensor $\hat{\sigma} = \sigma - p \mathbf{1}$ on external Neumann and
internal fracture boundaries from effective Terzaghi stress $\sigma$ and fluid pressure $p$. -/
def terzaghiBoundaryStress (σ : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  σ - p • 1

theorem terzaghiBoundaryStress_def (σ : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    terzaghiBoundaryStress σ p = σ - p • 1 := rfl

@[simp, grind =]
theorem terzaghiBoundaryStress_apply (σ : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) (i j : Fin d) :
    terzaghiBoundaryStress σ p i j = σ i j - p * (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl

@[simp, grind =]
theorem terzaghiBoundaryStress_zero_pressure (σ : Matrix (Fin d) (Fin d) ℝ) :
    terzaghiBoundaryStress σ 0 = σ := by rw [terzaghiBoundaryStress_def, zero_smul, sub_zero]

/-- Biot total stress tensor $\hat{\sigma} = \sigma - \alpha p \mathbf{1}$ inside the porous matrix
from effective Biot stress $\sigma$, Biot coefficient $\alpha$, and fluid pressure $p$. -/
def biotDomainStress (σ : Matrix (Fin d) (Fin d) ℝ) (α p : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  σ - (α * p) • 1

theorem biotDomainStress_def (σ : Matrix (Fin d) (Fin d) ℝ) (α p : ℝ) :
    biotDomainStress σ α p = σ - (α * p) • 1 := rfl

@[simp, grind =]
theorem biotDomainStress_apply (σ : Matrix (Fin d) (Fin d) ℝ) (α p : ℝ) (i j : Fin d) :
    biotDomainStress σ α p i j = σ i j - (α * p) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl

@[simp, grind =]
theorem biotDomainStress_zero_pressure (σ : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    biotDomainStress σ α 0 = σ := by rw [biotDomainStress_def, mul_zero, zero_smul, sub_zero]

@[simp, grind =]
theorem biotDomainStress_zero_biot (σ : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    biotDomainStress σ 0 p = σ := by rw [biotDomainStress_def, zero_mul, zero_smul, sub_zero]

/-- At Biot coefficient $\alpha = 1$ (incompressible solid grains / open fracture interface),
`biotDomainStress` reduces to `terzaghiBoundaryStress`. -/
@[simp, grind =]
theorem biotDomainStress_one (σ : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    biotDomainStress σ 1 p = terzaghiBoundaryStress σ p := by
  rw [biotDomainStress_def, terzaghiBoundaryStress_def, one_mul]

/-- Consistency of `biotDomainStress` with isotropic Hooke effective stress and
`Elasticity.biotStress`. -/
theorem biotDomainStress_hookeStress (lam μs α : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    biotDomainStress (Elasticity.hookeStress lam μs ε) α p =
      Elasticity.biotStress lam μs α ε p := rfl

/-- Consistency of `biotDomainStress` with general fourth-order stiffness `D` and
`Elasticity.poroelasticStress` for isotropic Biot tensor $\alpha \mathbf{1}$. -/
theorem biotDomainStress_eq_poroelasticStress
    (D : Matrix (Fin d) (Fin d) ℝ ≃ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (ε : Matrix (Fin d) (Fin d) ℝ) (α p : ℝ) :
    biotDomainStress (D ε) α p = Elasticity.poroelasticStress D (α • 1) ε p := by
  rw [biotDomainStress_def, Elasticity.poroelasticStress_def, smul_smul, mul_comm]

/-- `terzaghiBoundaryStress` preserves symmetry of the effective stress tensor. -/
theorem isSymm_terzaghiBoundaryStress {σ : Matrix (Fin d) (Fin d) ℝ} (hσ : σ.IsSymm) (p : ℝ) :
    (terzaghiBoundaryStress σ p).IsSymm := hσ.sub (isSymm_one.smul p)

/-- `biotDomainStress` preserves symmetry of the effective stress tensor. -/
theorem isSymm_biotDomainStress {σ : Matrix (Fin d) (Fin d) ℝ} (hσ : σ.IsSymm) (α p : ℝ) :
    (biotDomainStress σ α p).IsSymm := hσ.sub (isSymm_one.smul (α * p))

/-- Trace of `terzaghiBoundaryStress`:
$\mathrm{tr}(\sigma - p \mathbf{1}) = \mathrm{tr}(\sigma) - d p$. -/
@[simp, grind =]
theorem trace_terzaghiBoundaryStress (σ : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    (terzaghiBoundaryStress σ p).trace = σ.trace - (d : ℝ) * p := by
  rw [terzaghiBoundaryStress_def, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
    mul_comm]

/-- Trace of `biotDomainStress`:
$\mathrm{tr}(\sigma - \alpha p \mathbf{1}) = \mathrm{tr}(\sigma) - d \alpha p$. -/
@[simp, grind =]
theorem trace_biotDomainStress (σ : Matrix (Fin d) (Fin d) ℝ) (α p : ℝ) :
    (biotDomainStress σ α p).trace = σ.trace - (d : ℝ) * (α * p) := by
  rw [biotDomainStress_def, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
    mul_comm]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  ext i
  change ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp) i = v i
  simp [Matrix.one_mulVec]

/-- Total-to-effective boundary traction decomposition:
$(\sigma - p \mathbf{1}) n_f = \sigma n_f - p n_f$. -/
theorem toEuclideanLin_terzaghiBoundaryStress (σ : Matrix (Fin d) (Fin d) ℝ) (p : ℝ)
    (nf : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (terzaghiBoundaryStress σ p) nf =
      Matrix.toEuclideanLin σ nf - p • nf := by
  rw [terzaghiBoundaryStress_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply]

/-- Total-to-effective bulk traction identity:
$(\sigma - \alpha p \mathbf{1}) n_f = \sigma n_f - (\alpha p) n_f$. -/
theorem toEuclideanLin_biotDomainStress (σ : Matrix (Fin d) (Fin d) ℝ) (α p : ℝ)
    (nf : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (biotDomainStress σ α p) nf =
      Matrix.toEuclideanLin σ nf - (α * p) • nf := by
  rw [biotDomainStress_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply]

/-- For a unit fracture normal `‖nf‖ = 1`, fluid pressure shifts the normal traction component by
$-p$: $\hat{t}_N = t_N - p$. -/
theorem normalComp_terzaghiBoundaryStress (σ : Matrix (Fin d) (Fin d) ℝ) (p : ℝ)
    {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1) :
    normalComp nf (Matrix.toEuclideanLin (terzaghiBoundaryStress σ p) nf) =
      normalComp nf (Matrix.toEuclideanLin σ nf) - p := by
  rw [toEuclideanLin_terzaghiBoundaryStress, normalComp_sub, normalComp_smul,
    normalComp_self_of_norm_eq_one hnf, mul_one]

/-- For a unit fracture normal `‖nf‖ = 1`, isotropic fluid pressure $p$ leaves the tangential
shear traction completely unchanged. -/
theorem tangentialComp_terzaghiBoundaryStress (σ : Matrix (Fin d) (Fin d) ℝ) (p : ℝ)
    {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1) :
    tangentialComp nf (Matrix.toEuclideanLin (terzaghiBoundaryStress σ p) nf) =
      tangentialComp nf (Matrix.toEuclideanLin σ nf) := by
  rw [toEuclideanLin_terzaghiBoundaryStress, tangentialComp_sub, tangentialComp_smul_normal hnf,
    sub_zero]

/-- Continuum infinitesimal strain field defined as `Matrix.infinitesimalStrain` of the Euclidean
Jacobian matrix `Matrix.deformationMatrix u x`. -/
def symmGradField (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

theorem symmGradField_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    symmGradField u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := rfl

/-- `symmGradField u x` is symmetric at every point `x`. -/
theorem isSymm_symmGradField (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (symmGradField u x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain (Matrix.deformationMatrix u x)

/-- The trace of `symmGradField u x` equals the volumetric strain `Elasticity.vectorDiv u x`. -/
@[simp, grind =]
theorem trace_symmGradField (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (symmGradField u x).trace = Elasticity.vectorDiv u x := by
  rw [symmGradField_def, Matrix.trace_infinitesimalStrain, Elasticity.vectorDiv_def]

/-- Rigid translation has zero infinitesimal strain everywhere. -/
@[simp]
theorem symmGradField_const (c x : EuclideanSpace ℝ (Fin d)) :
    symmGradField (fun _ ↦ c) x = 0 := by
  have h0 : Matrix.deformationMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 :=
    Matrix.deformationMatrix_eq_of_hasFDerivAt (F := 0)
      (by simpa only [map_zero] using hasFDerivAt_const c x)
  rw [symmGradField_def, h0, Matrix.infinitesimalStrain_zero]

/-- For an affine displacement field $y \mapsto A y + c$, `symmGradField` equals
`Matrix.infinitesimalStrain A`. -/
theorem symmGradField_affine (A : Matrix (Fin d) (Fin d) ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    symmGradField (fun y ↦ A.toEuclideanLin y + c) x = Matrix.infinitesimalStrain A := by
  rw [symmGradField_def, Matrix.deformationMatrix_affine]

/-- Pairing any symmetric matrix `S` with `Matrix.deformationMatrix u x` equals its pairing with
`symmGradField u x`. -/
theorem frobenius_inner_eq_symmGradField {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪S, Matrix.deformationMatrix u x⟫_ℝ = ⟪S, symmGradField u x⟫_ℝ :=
  Elasticity.frobenius_inner_eq_infinitesimalStrain hS

local notation "TauCeti.PDE.symmGrad" => PaperLib.Analysis.PDE.symmGrad

/-- At any differentiability point of `u`, `symmGradField u x` coincides with coordinate-derivative
symmetric gradient `TauCeti.PDE.symmGrad u x`. -/
theorem symmGradField_eq_symmGrad {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    symmGradField u x = TauCeti.PDE.symmGrad u x := by
  rw [symmGradField_def, PaperLib.Analysis.PDE.symmGrad_def]
  congr 1; ext i j
  have hproj : HasFDerivAt (fun y ↦ u y i)
      ((EuclideanSpace.proj i).comp (fderiv ℝ u x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt
  rw [PaperLib.Analysis.PDE.gradMatrix_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
    hproj.fderiv, ContinuousLinearMap.comp_apply,
    ← toEuclideanLin_single_apply (Matrix.deformationMatrix u x) i j,
    Matrix.deformationMatrix_mulVec]
  rfl

/-- Strong form of quasi-static linear momentum balance on a domain $\Omega \subset \mathbb{R}^d$
with disjoint Dirichlet boundary $\Gamma_u$ and Neumann boundary $\Gamma_\sigma$:
$\nabla \cdot \hat{\sigma} + b = 0$ in $\Omega$, $u = \bar{u}$ on $\Gamma_u$, and
$\hat{\sigma} n = \bar{t}$ on $\Gamma_\sigma$. -/
def IsStrongMomentumBalance (Ω Γu Γσ : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σHat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b uBar n tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Γu ∩ Γσ = ∅ ∧
    (∀ x ∈ Ω, Elasticity.tensorDiv σHat x + b x = 0) ∧
    (∀ x ∈ Γu, u x = uBar x) ∧
    (∀ x ∈ Γσ, Matrix.toEuclideanLin (σHat x) (n x) = tBar x)

section StrongMomentumBalanceAPI

variable {Ω Γu Γσ : Set (EuclideanSpace ℝ (Fin d))}
  {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σHat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {b uBar n tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem isStrongMomentumBalance_def (Ω Γu Γσ : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σHat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b uBar n tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsStrongMomentumBalance Ω Γu Γσ u σHat b uBar n tBar ↔
      Γu ∩ Γσ = ∅ ∧ (∀ x ∈ Ω, Elasticity.tensorDiv σHat x + b x = 0) ∧
        (∀ x ∈ Γu, u x = uBar x) ∧
        (∀ x ∈ Γσ, Matrix.toEuclideanLin (σHat x) (n x) = tBar x) := Iff.rfl

@[simp, grind =]
theorem isStrongMomentumBalance_iff :
    IsStrongMomentumBalance Ω Γu Γσ u σHat b uBar n tBar ↔
      Γu ∩ Γσ = ∅ ∧ (∀ x ∈ Ω, Elasticity.tensorDiv σHat x + b x = 0) ∧
        (∀ x ∈ Γu, u x = uBar x) ∧
        (∀ x ∈ Γσ, Matrix.toEuclideanLin (σHat x) (n x) = tBar x) := Iff.rfl

theorem IsStrongMomentumBalance.disjoint_bdy
    (h : IsStrongMomentumBalance Ω Γu Γσ u σHat b uBar n tBar) : Γu ∩ Γσ = ∅ := h.1

theorem IsStrongMomentumBalance.momentum_eq
    (h : IsStrongMomentumBalance Ω Γu Γσ u σHat b uBar n tBar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : Elasticity.tensorDiv σHat x + b x = 0 :=
  h.2.1 x hx

theorem IsStrongMomentumBalance.tensorDiv_eq_neg
    (h : IsStrongMomentumBalance Ω Γu Γσ u σHat b uBar n tBar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : Elasticity.tensorDiv σHat x = -b x :=
  eq_neg_of_add_eq_zero_left (h.momentum_eq hx)

theorem IsStrongMomentumBalance.dirichlet_eq
    (h : IsStrongMomentumBalance Ω Γu Γσ u σHat b uBar n tBar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γu) : u x = uBar x := h.2.2.1 x hx

theorem IsStrongMomentumBalance.neumann_eq
    (h : IsStrongMomentumBalance Ω Γu Γσ u σHat b uBar n tBar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γσ) :
    Matrix.toEuclideanLin (σHat x) (n x) = tBar x := h.2.2.2 x hx

/-- Continuum virtual-work identity deduced from `IsStrongMomentumBalance` via
`Elasticity.integral_tensorDiv_inner_eq_infinitesimalStrain`: for any symmetric differentiable
stress field $\hat{\sigma}$ satisfying strong momentum balance on a measurable set $\Omega$ and any
differentiable test displacement $q$,
$\int_\Omega \langle \hat{\sigma}, \varepsilon(q) \rangle = \int_\Omega \mathrm{div}(\hat{\sigma} q)
+ \int_\Omega \langle b, q \rangle$. -/
theorem IsStrongMomentumBalance.integral_symmGradField_eq
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsStrongMomentumBalance Ω Γu Γσ u σHat b uBar n tBar)
    (hΩ : MeasurableSet Ω)
    (hσ : ∀ x ∈ Ω, ∀ i j, DifferentiableAt ℝ (fun y ↦ σHat y i j) x)
    (hq : ∀ x ∈ Ω, DifferentiableAt ℝ q x)
    (hσ_symm : ∀ y, (σHat y).IsSymm)
    (h_load : IntegrableOn (fun x ↦ ⟪b x, q x⟫_ℝ) Ω μ)
    (h_pair : IntegrableOn (fun x ↦ ⟪σHat x, symmGradField q x⟫_ℝ) Ω μ) :
    ∫ x in Ω, ⟪σHat x, symmGradField q x⟫_ℝ ∂μ =
      (∫ x in Ω, Elasticity.vectorDiv (fun y ↦ (σHat y).toEuclideanLin (q y)) x ∂μ) +
        ∫ x in Ω, ⟪b x, q x⟫_ℝ ∂μ := by
  have hdiv_congr :
      Set.EqOn (fun x ↦ ⟪Elasticity.tensorDiv σHat x, q x⟫_ℝ) (fun x ↦ -⟪b x, q x⟫_ℝ) Ω :=
    fun x hx ↦ by dsimp only; rw [h.tensorDiv_eq_neg hx, inner_neg_left]
  have h_div : IntegrableOn (fun x ↦ ⟪Elasticity.tensorDiv σHat x, q x⟫_ℝ) Ω μ :=
    h_load.neg.congr_fun hdiv_congr.symm hΩ
  have hibp := Elasticity.integral_tensorDiv_inner_eq_infinitesimalStrain hΩ hσ hq hσ_symm h_div
    h_pair
  have hint_neg :
      ∫ x in Ω, ⟪Elasticity.tensorDiv σHat x, q x⟫_ℝ ∂μ = -∫ x in Ω, ⟪b x, q x⟫_ℝ ∂μ := by
    rw [setIntegral_congr_fun hΩ hdiv_congr, integral_neg]
  change ∫ x in Ω, ⟪σHat x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ ∂μ = _
  linarith

end StrongMomentumBalanceAPI

end TerzaghiBiotAndMomentum

/-! ### 6. Three-Dimensional Lithostatic Poroelastic Contact Witnesses -/

section FinThreeWitnesses

private def lithoStrainMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1
    else if i = 1 ∧ j = 1 then -1
    else if i = 2 ∧ j = 2 then -2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 2
    else 0

private lemma isSymm_lithoStrainMatrix : lithoStrainMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lithoStrainMatrix]

private def lithoDisp (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  lithoStrainMatrix.toEuclideanLin x

private def lithoEffStress (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.hookeStress 1 1 (symmGradField lithoDisp x)

private def lithoTotalStress (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  biotDomainStress (lithoEffStress x) (1 / 2) (2 - x 2)

private def lithoBodyForce (_ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, -(1 / 2 : ℝ)]

private def lithoCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1}

private def lithoDirichletBdy : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0}

private def lithoNeumannBdy : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 1}

private def lithoFaultNormal : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private def lithoFaultPoint : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]

private def lithoFaultTraction : EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin (lithoEffStress lithoFaultPoint) lithoFaultNormal

private lemma symmGradField_lithoDisp (x : EuclideanSpace ℝ (Fin 3)) :
    symmGradField lithoDisp x = lithoStrainMatrix := by
  have hfun : lithoDisp = fun y ↦ lithoStrainMatrix.toEuclideanLin y + 0 := by
    funext y; simp [lithoDisp]
  rw [hfun, symmGradField_affine,
    Matrix.infinitesimalStrain_eq_self_of_isSymm isSymm_lithoStrainMatrix]

private lemma trace_lithoStrainMatrix : lithoStrainMatrix.trace = -4 := by
  simp [Matrix.trace, Fin.sum_univ_three, lithoStrainMatrix]; norm_num

private lemma tensorDiv_lithoTotalStress (x : EuclideanSpace ℝ (Fin 3)) :
    Elasticity.tensorDiv lithoTotalStress x = WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] := by
  let σ₀ : Matrix (Fin 3) (Fin 3) ℝ := Elasticity.hookeStress 1 1 lithoStrainMatrix
  have hfderiv : ∀ i j k : Fin 3,
      fderiv ℝ (fun y ↦ lithoTotalStress y i j) x (EuclideanSpace.single k (1 : ℝ)) =
        ((1 / 2 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) *
          (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 := by
    intro i j k
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      ((1 / 2 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    have hEntry : (fun y : EuclideanSpace ℝ (Fin 3) ↦ lithoTotalStress y i j) =
        fun y ↦ (σ₀ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) + L y := by
      funext y
      change Elasticity.hookeStress 1 1 (symmGradField lithoDisp y) i j -
        ((1 / 2 : ℝ) * (2 - y 2)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j =
        (σ₀ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) +
          ((1 / 2 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) * y 2
      rw [symmGradField_lithoDisp]; ring
    rw [hEntry, (L.hasFDerivAt.const_add (σ₀ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).fderiv]
    rfl
  ext i
  rw [Elasticity.tensorDiv_apply]
  simp_rw [hfderiv i]
  fin_cases i <;> simp [EuclideanSpace.single, Matrix.one_apply]

private lemma isStrongMomentumBalance_litho :
    IsStrongMomentumBalance lithoCube lithoDirichletBdy lithoNeumannBdy lithoDisp lithoTotalStress
      lithoBodyForce lithoDisp (fun _ ↦ lithoFaultNormal)
      (fun x ↦ Matrix.toEuclideanLin (lithoTotalStress x) lithoFaultNormal) := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx0, hx1⟩ ↦ ?_,
    fun x _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · change x 2 = 0 at hx0; change x 2 = 1 at hx1; linarith
  · ext i
    rw [PiLp.add_apply, tensorDiv_lithoTotalStress, lithoBodyForce]
    fin_cases i <;> simp

private lemma lithoFaultTraction_eq : lithoFaultTraction = WithLp.toLp 2 ![(1 : ℝ), 0, -8] := by
  ext i
  change Matrix.toEuclideanLin
    (Elasticity.hookeStress 1 1 (symmGradField lithoDisp lithoFaultPoint))
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) i = _
  rw [symmGradField_lithoDisp, toEuclideanLin_single_apply, Elasticity.hookeStress_apply,
    trace_lithoStrainMatrix]
  fin_cases i <;> simp [lithoStrainMatrix, Matrix.one_apply]; norm_num

private lemma normalComp_lithoFaultTraction :
    normalComp lithoFaultNormal lithoFaultTraction = -8 := by
  rw [normalComp_def, lithoFaultTraction_eq, PiLp.inner_apply, Fin.sum_univ_three]
  simp [lithoFaultNormal, EuclideanSpace.single]

private lemma tangentialComp_lithoFaultTraction :
    tangentialComp lithoFaultNormal lithoFaultTraction =
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  ext i
  rw [tangentialComp_def, normalComp_lithoFaultTraction, lithoFaultTraction_eq]
  fin_cases i <;> simp [lithoFaultNormal, EuclideanSpace.single]

/-- Non-degenerate three-dimensional (`d = 3`) lithostatic poroelastic contact witness in stick
mode: on the open unit cube $\Omega = (0, 1)^3$ with disjoint nonempty bottom Dirichlet boundary
$\Gamma_u$, top Neumann boundary $\Gamma_\sigma$, Hooke–Biot constitutive law
($\lambda = \mu_s = 1$, $\alpha = 1/2$), hydrostatic pressure $p(x) = 2 - x_2 > 0$, and nonzero
gravity body load
$b = (0, 0, -1/2)$, the displacement and stress fields satisfy `IsStrongMomentumBalance`, while an
internal horizontal fault with unit normal $n_f = e_2$ carries strictly compressive normal traction
$t_N = -8 < 0$, nonzero shear traction $\|t_T\|_2 = 1 < \tau_{\max} = 9$ (for $c = 1$,
$\varphi = \pi / 4$), and satisfies `IsStickState`, `IsSignoriniNormal`, and `IsCoulombFriction`. -/
theorem exists_fin_three_lithostatic_stick_witness :
    ∃ (Ω Γu Γσ : Set (EuclideanSpace ℝ (Fin 3)))
      (u b uBar n tBar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (σHat : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (nf t uTop uBot : EuclideanSpace ℝ (Fin 3)) (τMax : ℝ),
      Ω.Nonempty ∧ Γu.Nonempty ∧ Γσ.Nonempty ∧
      ‖nf‖ = 1 ∧ (∀ x ∈ Ω, b x ≠ 0) ∧
      IsStrongMomentumBalance Ω Γu Γσ u σHat b uBar n tBar ∧
      normalComp nf t < 0 ∧ 0 < ‖tangentialComp nf t‖ ∧ ‖tangentialComp nf t‖ < τMax ∧
      IsStickState nf t uTop uBot 0 τMax ∧
      IsSignoriniNormal (normalComp nf t) (normalGap nf uTop uBot) ∧
      IsCoulombFriction (tangentialComp nf t) 0 τMax := by
  let τMax : ℝ := coulombYield 1 (normalComp lithoFaultNormal lithoFaultTraction) (Real.pi / 4)
  have hnf_norm : ‖lithoFaultNormal‖ = 1 := by simp [lithoFaultNormal, EuclideanSpace.single]
  have htT_norm : ‖tangentialComp lithoFaultNormal lithoFaultTraction‖ = 1 := by
    rw [tangentialComp_lithoFaultTraction]; simp [EuclideanSpace.single]
  have hτMax : τMax = 9 := by
    change coulombYield 1 (normalComp lithoFaultNormal lithoFaultTraction) (Real.pi / 4) = 9
    rw [coulombYield_def, normalComp_lithoFaultTraction, Real.tan_pi_div_four]; norm_num
  have hstick : IsStickState lithoFaultNormal lithoFaultTraction (lithoDisp lithoFaultPoint)
      (lithoDisp lithoFaultPoint) 0 τMax :=
    ⟨by linarith [normalComp_lithoFaultTraction], by linarith, dispJump_self _, rfl⟩
  refine ⟨lithoCube, lithoDirichletBdy, lithoNeumannBdy, lithoDisp, lithoBodyForce, lithoDisp,
    fun _ ↦ lithoFaultNormal,
    fun x ↦ Matrix.toEuclideanLin (lithoTotalStress x) lithoFaultNormal, lithoTotalStress,
    lithoFaultNormal, lithoFaultTraction, lithoDisp lithoFaultPoint, lithoDisp lithoFaultPoint,
    τMax, ⟨lithoFaultPoint, fun i ↦ by fin_cases i <;> simp [lithoFaultPoint] <;> norm_num⟩,
    ⟨0, rfl⟩,
    ⟨lithoFaultNormal, by simp [lithoNeumannBdy, lithoFaultNormal, EuclideanSpace.single]⟩,
    hnf_norm, fun _ _ h0 ↦ by
      have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h0
      simp [lithoBodyForce] at h2,
    isStrongMomentumBalance_litho, by linarith [normalComp_lithoFaultTraction], by linarith,
    by linarith, hstick, hstick.toSignoriniAndCoulomb.1, hstick.toSignoriniAndCoulomb.2⟩

/-- Non-degenerate three-dimensional (`d = 3`) lithostatic poroelastic contact witness in active
slip mode: under the same 3D Hooke–Biot equilibrium (`IsStrongMomentumBalance`) with reduced
cohesionless friction $\mu = 1 / 8$ ($\tau_{\max} = 1$) and tangential shear slip
$\Delta g_T = (1 / 10) e_0 \ne 0$, the fault satisfies `IsSlipState`, `IsSignoriniNormal`
($t_N = -8 < 0$), and `IsCoulombFriction`. -/
theorem exists_fin_three_lithostatic_slip_witness :
    ∃ (Ω Γu Γσ : Set (EuclideanSpace ℝ (Fin 3)))
      (u b uBar n tBar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (σHat : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (nf t uTop uBot dgT : EuclideanSpace ℝ (Fin 3)) (τMax : ℝ),
      ‖nf‖ = 1 ∧ dgT ≠ 0 ∧
      IsStrongMomentumBalance Ω Γu Γσ u σHat b uBar n tBar ∧
      normalComp nf t < 0 ∧
      IsSlipState nf t uTop uBot dgT τMax ∧
      IsSignoriniNormal (normalComp nf t) (normalGap nf uTop uBot) ∧
      IsCoulombFriction (tangentialComp nf t) dgT τMax := by
  let dgT : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 / 10 : ℝ)
  let uBot : EuclideanSpace ℝ (Fin 3) := lithoDisp lithoFaultPoint
  let uTop : EuclideanSpace ℝ (Fin 3) := uBot + dgT
  let τMax : ℝ :=
    coulombFrictionYield 0 (normalComp lithoFaultNormal lithoFaultTraction) (1 / 8)
  have hnf_norm : ‖lithoFaultNormal‖ = 1 := by simp [lithoFaultNormal, EuclideanSpace.single]
  have hτMax : τMax = 1 := by
    change coulombFrictionYield 0 (normalComp lithoFaultNormal lithoFaultTraction) (1 / 8) = 1
    rw [coulombFrictionYield_def, normalComp_lithoFaultTraction]; norm_num
  have hdg_norm : ‖dgT‖ = 1 / 10 := by simp [dgT, EuclideanSpace.single]
  have hdg_ne : dgT ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm h0; rw [hdg_norm, norm_zero] at hn; norm_num at hn
  have hgN : normalGap lithoFaultNormal uTop uBot = 0 := by
    have hjump : dispJump uTop uBot = dgT := add_sub_cancel_left uBot dgT
    rw [normalGap_def, hjump, normalComp_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp [lithoFaultNormal, dgT, EuclideanSpace.single]
  have hslide : tangentialComp lithoFaultNormal lithoFaultTraction = slidingTraction τMax dgT := by
    ext i
    rw [tangentialComp_lithoFaultTraction, slidingTraction_def, hτMax, hdg_norm]
    fin_cases i <;> simp [dgT, EuclideanSpace.single]
  have hslip : IsSlipState lithoFaultNormal lithoFaultTraction uTop uBot dgT τMax :=
    ⟨by linarith [normalComp_lithoFaultTraction], hgN, hdg_ne, hslide⟩
  have hτ_nonneg : 0 ≤ τMax := by linarith
  exact ⟨lithoCube, lithoDirichletBdy, lithoNeumannBdy, lithoDisp, lithoBodyForce, lithoDisp,
    fun _ ↦ lithoFaultNormal,
    fun x ↦ Matrix.toEuclideanLin (lithoTotalStress x) lithoFaultNormal, lithoTotalStress,
    lithoFaultNormal, lithoFaultTraction, uTop, uBot, dgT, τMax, hnf_norm, hdg_ne,
    isStrongMomentumBalance_litho, by linarith [normalComp_lithoFaultTraction], hslip,
    (hslip.toSignoriniAndCoulomb hτ_nonneg).1, (hslip.toSignoriniAndCoulomb hτ_nonneg).2⟩

end FinThreeWitnesses

end

end Papers.arxiv_2308_02198
