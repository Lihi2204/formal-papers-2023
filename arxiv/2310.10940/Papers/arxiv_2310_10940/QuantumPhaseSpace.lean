module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Joshua Burby, "A BBGKY-like
   Hierarchy for Quantum Field Theories", arXiv:2310.10940 (v1),
   https://arxiv.org/abs/2310.10940v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.Propagator
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Lie.Exponential.Unitary

/-!
# Quantum Lie-Poisson Phase Space and von Neumann Equations of Motion

This module formalizes the infinite-dimensional quantum phase-space geometry in the first half of
Section 3 (`\label{sec:3}`, lines 95-116, Equations 1-4) of Michael H. Updike and Joshua W. Burby,
*A BBGKY-like Hierarchy for Quantum Field Theories*, `arXiv:2310.10940v1`, under standard Lean
axioms over an arbitrary complete complex Hilbert space `H`.

## Main declarations

- `Papers.arxiv_2310_10940.HermitianOp`: real Banach space `𝔤` of bounded self-adjoint operators
  on `H`, equipped with `LieRing` and `LieAlgebra ℝ` structure via `-i [A, B]`
  (`hermitianCommutator`, `hermitianCommutatorCLM`, `HermitianOp.equivSelfAdjointSubmodule`).
- `Papers.arxiv_2310_10940.HermitianTraceClass`, `Papers.arxiv_2310_10940.phaseSpaceCone`,
  `Papers.arxiv_2310_10940.normalizeDensityState`: real Banach space of self-adjoint trace-class
  operators on `TauCeti.TraceClassEnd H`, positive-semidefinite quantum phase-space cone `𝔡`,
  trace normalization to `TauCeti.IsDensityState`, and unitary conjugation invariance
  (`HermitianTraceClass.unitaryConj`).
- `Papers.arxiv_2310_10940.tracePairing`,
  `Papers.arxiv_2310_10940.tracePairing_separatingLeft`,
  `Papers.arxiv_2310_10940.tracePairing_separatingRight`: real-valued trace duality
  `⟨ρ, A⟩ = Tr(A ρ)` with real-valuedness, cyclicity, norm bound, and separating duality on both
  factors (including separation on `phaseSpaceCone H` and `TauCeti.IsDensityState`).
- `Papers.arxiv_2310_10940.HasFunctionalDerivAt`,
  `Papers.arxiv_2310_10940.functionalDeriv`,
  `Papers.arxiv_2310_10940.quantumPoissonBracket`,
  `Papers.arxiv_2310_10940.poissonBracket`: Fréchet / directional functional derivative
  `δF / δρ ∈ 𝔤` (uniqueness from separating duality) and quantum Lie-Poisson bracket `{F, G}(ρ)`
  with skew-symmetry, bilinearity, Leibniz rule, linear-observable homomorphism, and Jacobi
  identity.
- `Papers.arxiv_2310_10940.liouvilleVectorField`,
  `Papers.arxiv_2310_10940.unitaryFlow`,
  `Papers.arxiv_2310_10940.tracePairing_commutator_eq_liouvilleVectorField`,
  `Papers.arxiv_2310_10940.observable_evolution_chain_of_vonNeumann`,
  `Papers.arxiv_2310_10940.vonNeumann_iff_forall_smooth_observable`: quantum Liouville vector
  field `i [ρ, H]`, global unitary Schrödinger flow preserving `𝔡` and `TauCeti.IsDensityState`,
  cyclic coadjoint trace identity, chain rule, and equivalence between observable Lie-Poisson
  dynamics and the von Neumann equation `dρ/dt = i [ρ, H]`.
- `Papers.arxiv_2310_10940.exists_qubit_quantumPhaseSpace_witness`: concrete non-degenerate
  witness on `EuclideanSpace ℂ (Fin 2)` with pure density state and non-commuting observables.

## Source correspondence

In `Arxiv_Draft.tex` (`arXiv:2310.10940v1`, Section 3, lines
95-116):

- Line 96 (`𝔤`, `-i [·, ·]`, `𝔡`, `⟨ρ, A⟩ = Tr(A ρ)`, density normalization, unitary invariance):
  `HermitianOp`, `hermitianCommutator`, `HermitianTraceClass`, `phaseSpaceCone`,
  `isDensityState_normalizeDensityState`, `HermitianTraceClass.unitaryConj`, `tracePairing`.
- Lines 98-105 (Eqs. 1-2, functional derivative `δF / δρ` and Lie-Poisson bracket `{F, G}`):
  `HasFunctionalDerivAt`, `HasFunctionalDerivAt.hasDerivAt_directional`,
  `HasFunctionalDerivAt.unique`, `functionalDeriv`, `quantumPoissonBracket`, `poissonBracket`.
- Lines 106-115 (Eqs. 3-4, Hamiltonian observable flow, cyclic trace identity, and von Neumann
  equivalence): `hasFunctionalDerivAt_linearObservable`, `liouvilleVectorField`, `unitaryFlow`,
  `tracePairing_commutator_eq_liouvilleVectorField`, `observable_evolution_chain_of_vonNeumann`,
  `vonNeumann_iff_forall_smooth_observable`, `vonNeumann_iff_forall_linearObservable`.

## Formalization Notes

None in lines 95-116 of Section 3 (`arXiv:2310.10940v1`).
-/

public section
noncomputable section

namespace Papers.arxiv_2310_10940

open ContinuousLinearMap (adjoint)
open InnerProductSpace PaperLib.OperatorIdeal TauCeti
open scoped ComplexOrder InnerProductSpace

universe u

/-! ### 1. Hermitian Operator Space `𝔤` and `-i [·, ·]` Lie Algebra -/

/-- The real Banach and Lie algebra space `𝔤` of bounded Hermitian (self-adjoint) linear operators
on a complete complex Hilbert space `H`. -/
@[ext]
structure HermitianOp (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying bounded `ℂ`-linear endomorphism of `H`. -/
  op : H →L[ℂ] H
  /-- Self-adjointness `star op = op` (`op† = op`). -/
  isSelfAdjoint : IsSelfAdjoint op

section HermitianOp

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp, grind =]
theorem HermitianOp.star_op (A : HermitianOp H) : star A.op = A.op :=
  A.isSelfAdjoint.star_eq

@[simp, grind =]
theorem HermitianOp.adjoint_op (A : HermitianOp H) : adjoint A.op = A.op :=
  A.isSelfAdjoint

/-- The zero Hermitian operator on `H`. -/
instance instZeroHermitianOp : Zero (HermitianOp H) :=
  ⟨⟨0, IsSelfAdjoint.zero _⟩⟩

/-- The identity Hermitian operator on `H`. -/
instance instOneHermitianOp : One (HermitianOp H) :=
  ⟨⟨1, IsSelfAdjoint.one _⟩⟩

/-- Addition of Hermitian operators on `H`. -/
instance instAddHermitianOp : Add (HermitianOp H) :=
  ⟨fun A B ↦ ⟨A.op + B.op, A.isSelfAdjoint.add B.isSelfAdjoint⟩⟩

/-- Negation of a Hermitian operator on `H`. -/
instance instNegHermitianOp : Neg (HermitianOp H) :=
  ⟨fun A ↦ ⟨-A.op, A.isSelfAdjoint.neg⟩⟩

/-- Subtraction of Hermitian operators on `H`. -/
instance instSubHermitianOp : Sub (HermitianOp H) :=
  ⟨fun A B ↦ ⟨A.op - B.op, A.isSelfAdjoint.sub B.isSelfAdjoint⟩⟩

/-- Natural-number scalar multiplication on `HermitianOp H`. -/
instance instSMulNatHermitianOp : SMul ℕ (HermitianOp H) :=
  ⟨fun n A ↦ ⟨n • A.op, by rw [isSelfAdjoint_iff, star_nsmul, A.star_op]⟩⟩

/-- Integer scalar multiplication on `HermitianOp H`. -/
instance instSMulIntHermitianOp : SMul ℤ (HermitianOp H) :=
  ⟨fun z A ↦ ⟨z • A.op, by rw [isSelfAdjoint_iff, star_zsmul, A.star_op]⟩⟩

/-- Real scalar multiplication on `HermitianOp H`. -/
instance instSMulRealHermitianOp : SMul ℝ (HermitianOp H) :=
  ⟨fun r A ↦ ⟨r • A.op, (selfAdjoint.submodule ℝ (H →L[ℂ] H)).smul_mem r A.isSelfAdjoint⟩⟩

/-- Operator norm on `HermitianOp H` induced from `H →L[ℂ] H`. -/
instance instNormHermitianOp : Norm (HermitianOp H) :=
  ⟨fun A ↦ ‖A.op‖⟩

/-- Operator-norm distance on `HermitianOp H`. -/
instance instDistHermitianOp : Dist (HermitianOp H) :=
  ⟨fun A B ↦ dist A.op B.op⟩

@[simp, grind =] theorem HermitianOp.op_zero : (0 : HermitianOp H).op = 0 := (rfl)
@[simp, grind =] theorem HermitianOp.op_one : (1 : HermitianOp H).op = 1 := (rfl)
@[simp, grind =] theorem HermitianOp.op_add (A B : HermitianOp H) : (A + B).op = A.op + B.op :=
  (rfl)
@[simp, grind =] theorem HermitianOp.op_neg (A : HermitianOp H) : (-A).op = -A.op := (rfl)
@[simp, grind =] theorem HermitianOp.op_sub (A B : HermitianOp H) : (A - B).op = A.op - B.op :=
  (rfl)
@[simp, grind =] theorem HermitianOp.op_nsmul (n : ℕ) (A : HermitianOp H) :
    (n • A).op = n • A.op := (rfl)
@[simp, grind =] theorem HermitianOp.op_zsmul (z : ℤ) (A : HermitianOp H) :
    (z • A).op = z • A.op := (rfl)
@[simp, grind =] theorem HermitianOp.op_smul (r : ℝ) (A : HermitianOp H) :
    (r • A).op = r • A.op := (rfl)
@[simp, grind =] theorem HermitianOp.norm_def (A : HermitianOp H) : ‖A‖ = ‖A.op‖ := (rfl)
@[simp, grind =] theorem HermitianOp.dist_def (A B : HermitianOp H) : dist A B = dist A.op B.op :=
  (rfl)

/-- Normed additive commutative group structure on `HermitianOp H` with operator norm `‖A.op‖`. -/
instance instNormedAddCommGroupHermitianOp : NormedAddCommGroup (HermitianOp H) where
  add_assoc A B C := HermitianOp.ext (add_assoc A.op B.op C.op)
  zero_add A := HermitianOp.ext (zero_add A.op)
  add_zero A := HermitianOp.ext (add_zero A.op)
  nsmul n A := n • A
  nsmul_zero A := HermitianOp.ext (zero_nsmul A.op)
  nsmul_succ n A := HermitianOp.ext (succ_nsmul A.op n)
  zsmul z A := z • A
  zsmul_zero' A := HermitianOp.ext (zero_zsmul A.op)
  zsmul_succ' n A := HermitianOp.ext (SubNegMonoid.zsmul_succ' n A.op)
  zsmul_neg' n A := HermitianOp.ext (SubNegMonoid.zsmul_neg' n A.op)
  neg_add_cancel A := HermitianOp.ext (neg_add_cancel A.op)
  add_comm A B := HermitianOp.ext (add_comm A.op B.op)
  sub_eq_add_neg A B := HermitianOp.ext (sub_eq_add_neg A.op B.op)
  dist_self A := dist_self A.op
  dist_comm A B := dist_comm A.op B.op
  dist_triangle A B C := dist_triangle A.op B.op C.op
  eq_of_dist_eq_zero h := HermitianOp.ext (eq_of_dist_eq_zero h)
  dist_eq A B := by
    change dist A.op B.op = ‖-A.op + B.op‖
    rw [dist_eq_norm, neg_add_eq_sub, norm_sub_rev]

/-- Real normed space structure on `HermitianOp H`. -/
instance instNormedSpaceRealHermitianOp : NormedSpace ℝ (HermitianOp H) where
  one_smul A := HermitianOp.ext (one_smul ℝ A.op)
  mul_smul r s A := HermitianOp.ext (mul_smul r s A.op)
  smul_zero r := HermitianOp.ext (smul_zero r)
  smul_add r A B := HermitianOp.ext (smul_add r A.op B.op)
  add_smul r s A := HermitianOp.ext (add_smul r s A.op)
  zero_smul A := HermitianOp.ext (zero_smul ℝ A.op)
  norm_smul_le r A := norm_smul_le r A.op

/-- Isometric `ℝ`-linear inclusion of `HermitianOp H` into `H →L[ℂ] H`. -/
def HermitianOp.opLI : HermitianOp H →ₗᵢ[ℝ] (H →L[ℂ] H) where
  toFun := HermitianOp.op
  map_add' := HermitianOp.op_add
  map_smul' := HermitianOp.op_smul
  norm_map' := HermitianOp.norm_def

/-- Continuous `ℝ`-linear inclusion of `HermitianOp H` into `H →L[ℂ] H`. -/
def HermitianOp.opCLM : HermitianOp H →L[ℝ] (H →L[ℂ] H) :=
  HermitianOp.opLI.toContinuousLinearMap

@[simp, grind =]
theorem HermitianOp.opCLM_apply (A : HermitianOp H) : HermitianOp.opCLM A = A.op := (rfl)

/-- Isometric `ℝ`-linear equivalence between `HermitianOp H` and Mathlib's
`selfAdjoint.submodule ℝ (H →L[ℂ] H)`. -/
def HermitianOp.equivSelfAdjointSubmodule :
    HermitianOp H ≃ₗᵢ[ℝ] ↥(selfAdjoint.submodule ℝ (H →L[ℂ] H)) where
  toFun A := ⟨A.op, A.isSelfAdjoint⟩
  invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem HermitianOp.coe_equivSelfAdjointSubmodule (A : HermitianOp H) :
    (A.equivSelfAdjointSubmodule : H →L[ℂ] H) = A.op := (rfl)

@[simp, grind =]
theorem HermitianOp.op_equivSelfAdjointSubmodule_symm
    (x : ↥(selfAdjoint.submodule ℝ (H →L[ℂ] H))) :
    (HermitianOp.equivSelfAdjointSubmodule.symm x).op = (x : H →L[ℂ] H) := (rfl)

/-- `HermitianOp H` is a complete real Banach space. -/
instance instCompleteSpaceHermitianOp : CompleteSpace (HermitianOp H) := by
  let S : Set (H →L[ℂ] H) := {T | star T = T}
  have hS : IsClosed S := isClosed_eq continuous_star continuous_id
  have hrange : Set.range (HermitianOp.opLI (H := H)) = S := by
    ext T
    exact ⟨fun ⟨A, hA⟩ ↦ hA ▸ A.star_op, fun hT ↦ ⟨⟨T, isSelfAdjoint_iff.2 hT⟩, rfl⟩⟩
  rw [completeSpace_iff_isComplete_range (HermitianOp.opLI (H := H)).isometry.isUniformInducing,
    hrange]
  exact hS.isComplete

/-- Symmetric rank-one operator `|u⟩⟨u|` bundled in `HermitianOp H`. -/
def HermitianOp.rankOneSelf (u : H) : HermitianOp H :=
  ⟨rankOne ℂ u u, (isPositive_rankOne_self u).isSelfAdjoint⟩

/-- Definitional characterization of `HermitianOp.rankOneSelf`. -/
theorem HermitianOp.rankOneSelf_def (u : H) :
    HermitianOp.rankOneSelf u = ⟨rankOne ℂ u u, (isPositive_rankOne_self u).isSelfAdjoint⟩ :=
  (rfl)

@[simp, grind =]
theorem HermitianOp.op_rankOneSelf (u : H) : (HermitianOp.rankOneSelf u).op = rankOne ℂ u u :=
  (rfl)

/-- The quantum commutator `-i [A, B] = (-i) • (A B - B A)` on `HermitianOp H`. -/
def hermitianCommutator (A B : HermitianOp H) : HermitianOp H where
  op := (-Complex.I) • (A.op * B.op - B.op * A.op)
  isSelfAdjoint := by
    rw [isSelfAdjoint_iff, star_smul, star_sub, star_mul, star_mul, A.star_op, B.star_op,
      star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← neg_sub, smul_neg, neg_smul]

/-- Definitional characterization of `hermitianCommutator`. -/
theorem hermitianCommutator_def (A B : HermitianOp H) :
    (hermitianCommutator A B).op = (-Complex.I) • (A.op * B.op - B.op * A.op) := (rfl)

/-- Lie bracket `⁅A, B⁆ = -i (A B - B A)` on `HermitianOp H`. -/
instance instBracketHermitianOp : Bracket (HermitianOp H) (HermitianOp H) :=
  ⟨hermitianCommutator⟩

/-- Definitional characterization of `⁅A, B⁆` on `HermitianOp H`. -/
theorem HermitianOp.lie_def (A B : HermitianOp H) : ⁅A, B⁆ = hermitianCommutator A B := (rfl)

@[simp, grind =]
theorem HermitianOp.op_lie (A B : HermitianOp H) :
    ⁅A, B⁆.op = (-Complex.I) • (A.op * B.op - B.op * A.op) := (rfl)

omit [CompleteSpace H] in
private theorem real_smul_clm_complex (r : ℝ) (T : H →L[ℂ] H) : r • T = (r : ℂ) • T := by
  rw [← algebraMap_smul ℂ r T, Complex.coe_algebraMap]

/-- `HermitianOp H` forms a `LieRing` under the quantum commutator `-i [A, B]`. -/
instance instLieRingHermitianOp : LieRing (HermitianOp H) where
  add_lie A B C := by
    apply HermitianOp.ext; ext x
    simp only [HermitianOp.op_lie, HermitianOp.op_add, add_mul, mul_add, smul_sub, sub_apply,
      add_apply, smul_apply]
    module
  lie_add A B C := by
    apply HermitianOp.ext; ext x
    simp only [HermitianOp.op_lie, HermitianOp.op_add, add_mul, mul_add, smul_sub, sub_apply,
      add_apply, smul_apply]
    module
  lie_self A := by
    apply HermitianOp.ext
    rw [HermitianOp.op_lie, sub_self, smul_zero, HermitianOp.op_zero]
  leibniz_lie A B C := by
    apply HermitianOp.ext
    simp only [HermitianOp.op_lie, HermitianOp.op_add, mul_smul_comm, smul_mul_assoc, ← smul_sub,
      smul_smul, ← smul_add]
    congr 1
    noncomm_ring

/-- `HermitianOp H` forms a real Lie algebra (`LieAlgebra ℝ`) under `-i [A, B]`. -/
instance instLieAlgebraRealHermitianOp : LieAlgebra ℝ (HermitianOp H) where
  lie_smul r A B := by
    apply HermitianOp.ext
    rw [HermitianOp.op_lie, HermitianOp.op_smul, HermitianOp.op_smul, HermitianOp.op_lie,
      real_smul_clm_complex r B.op, real_smul_clm_complex r, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, smul_comm]

/-- Operator-norm bound `‖⁅A, B⁆‖ ≤ 2 * ‖A‖ * ‖B‖` on `HermitianOp H`. -/
theorem HermitianOp.norm_lie_le (A B : HermitianOp H) : ‖⁅A, B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [HermitianOp.norm_def, HermitianOp.op_lie, norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc ‖A.op * B.op - B.op * A.op‖
      ≤ ‖A.op * B.op‖ + ‖B.op * A.op‖ := norm_sub_le _ _
    _ ≤ ‖A.op‖ * ‖B.op‖ + ‖B.op‖ * ‖A.op‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖B‖ := by rw [HermitianOp.norm_def, HermitianOp.norm_def]; ring

/-- The quantum commutator `-i [·, ·]` bundled as a continuous `ℝ`-bilinear map on
`HermitianOp H`. -/
def hermitianCommutatorCLM : HermitianOp H →L[ℝ] HermitianOp H →L[ℝ] HermitianOp H :=
  LinearMap.mkContinuous₂
    { toFun A :=
        { toFun B := ⁅A, B⁆
          map_add' B₁ B₂ := lie_add A B₁ B₂
          map_smul' r B := lie_smul r A B }
      map_add' A₁ A₂ := LinearMap.ext fun B ↦ add_lie A₁ A₂ B
      map_smul' r A := LinearMap.ext fun B ↦ smul_lie r A B }
    2 fun A B ↦ HermitianOp.norm_lie_le A B

@[simp, grind =]
theorem hermitianCommutatorCLM_apply (A B : HermitianOp H) :
    hermitianCommutatorCLM A B = ⁅A, B⁆ := (rfl)

/-! ### 2. Trace-Class Hermitian Space, Phase-Space Cone `𝔡`, and Density Normalization -/

end HermitianOp

/-- The real Banach space of Hermitian (self-adjoint) trace-class operators on `H`, consisting of
elements `ρ : TauCeti.TraceClassEnd H` invariant under `TauCeti.traceClassAdjointLIE`. -/
@[ext]
structure HermitianTraceClass (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying trace-class endomorphism of `H`. -/
  toTraceClassEnd : TraceClassEnd H
  /-- Self-adjointness in the trace-class ideal (`ρ† = ρ`). -/
  adjoint_eq : traceClassAdjointLIE toTraceClassEnd = toTraceClassEnd

section HermitianOp

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every `ρ : HermitianTraceClass H` has self-adjoint underlying bounded operator on `H`. -/
theorem HermitianTraceClass.isSelfAdjoint_toContinuousLinearMap (ρ : HermitianTraceClass H) :
    IsSelfAdjoint ρ.toTraceClassEnd.toContinuousLinearMap := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← toContinuousLinearMap_traceClassAdjointLIE,
    ρ.adjoint_eq]

/-- Construct an element of `HermitianTraceClass H` from `σ : TraceClassEnd H` whose underlying
bounded operator is self-adjoint. -/
def HermitianTraceClass.ofIsSelfAdjoint (σ : TraceClassEnd H)
    (hσ : IsSelfAdjoint σ.toContinuousLinearMap) : HermitianTraceClass H where
  toTraceClassEnd := σ
  adjoint_eq := OperatorGauge.Carrier.ext ((toContinuousLinearMap_traceClassAdjointLIE σ).trans hσ)

@[simp, grind =]
theorem HermitianTraceClass.toTraceClassEnd_ofIsSelfAdjoint (σ : TraceClassEnd H)
    (hσ : IsSelfAdjoint σ.toContinuousLinearMap) :
    (HermitianTraceClass.ofIsSelfAdjoint σ hσ).toTraceClassEnd = σ := (rfl)

/-- Embed a Hermitian trace-class operator into `HermitianOp H`. -/
def HermitianTraceClass.toHermitianOp (ρ : HermitianTraceClass H) : HermitianOp H :=
  ⟨ρ.toTraceClassEnd.toContinuousLinearMap, ρ.isSelfAdjoint_toContinuousLinearMap⟩

@[simp, grind =]
theorem HermitianTraceClass.op_toHermitianOp (ρ : HermitianTraceClass H) :
    ρ.toHermitianOp.op = ρ.toTraceClassEnd.toContinuousLinearMap := (rfl)

private theorem real_smul_traceClassEnd (r : ℝ) (σ : TraceClassEnd H) :
    r • σ = (r : ℂ) • σ := by
  rw [← algebraMap_smul ℂ r σ, Complex.coe_algebraMap]

private theorem traceClassAdjointLIE_real_smul (r : ℝ) (σ : TraceClassEnd H) :
    traceClassAdjointLIE (r • σ) = r • traceClassAdjointLIE σ := by
  rw [real_smul_traceClassEnd, real_smul_traceClassEnd, traceClassAdjointLIE.map_smulₛₗ,
    Complex.conj_ofReal]

/-- The zero Hermitian trace-class operator on `H`. -/
instance instZeroHermitianTraceClass : Zero (HermitianTraceClass H) :=
  ⟨⟨0, map_zero traceClassAdjointLIE⟩⟩

/-- Addition on `HermitianTraceClass H`. -/
instance instAddHermitianTraceClass : Add (HermitianTraceClass H) :=
  ⟨fun ρ σ ↦ ⟨ρ.toTraceClassEnd + σ.toTraceClassEnd, by
    rw [map_add, ρ.adjoint_eq, σ.adjoint_eq]⟩⟩

/-- Negation on `HermitianTraceClass H`. -/
instance instNegHermitianTraceClass : Neg (HermitianTraceClass H) :=
  ⟨fun ρ ↦ ⟨-ρ.toTraceClassEnd, by rw [map_neg, ρ.adjoint_eq]⟩⟩

/-- Subtraction on `HermitianTraceClass H`. -/
instance instSubHermitianTraceClass : Sub (HermitianTraceClass H) :=
  ⟨fun ρ σ ↦ ⟨ρ.toTraceClassEnd - σ.toTraceClassEnd, by
    rw [map_sub, ρ.adjoint_eq, σ.adjoint_eq]⟩⟩

/-- Natural-number scalar multiplication on `HermitianTraceClass H`. -/
instance instSMulNatHermitianTraceClass : SMul ℕ (HermitianTraceClass H) :=
  ⟨fun n ρ ↦ ⟨n • ρ.toTraceClassEnd, by rw [map_nsmul, ρ.adjoint_eq]⟩⟩

/-- Integer scalar multiplication on `HermitianTraceClass H`. -/
instance instSMulIntHermitianTraceClass : SMul ℤ (HermitianTraceClass H) :=
  ⟨fun z ρ ↦ ⟨z • ρ.toTraceClassEnd, by rw [map_zsmul, ρ.adjoint_eq]⟩⟩

/-- Real scalar multiplication on `HermitianTraceClass H`. -/
instance instSMulRealHermitianTraceClass : SMul ℝ (HermitianTraceClass H) :=
  ⟨fun r ρ ↦ ⟨r • ρ.toTraceClassEnd, by rw [traceClassAdjointLIE_real_smul, ρ.adjoint_eq]⟩⟩

/-- Trace norm on `HermitianTraceClass H` induced from `TauCeti.TraceClassEnd H`. -/
instance instNormHermitianTraceClass : Norm (HermitianTraceClass H) :=
  ⟨fun ρ ↦ ‖ρ.toTraceClassEnd‖⟩

/-- Trace-norm distance on `HermitianTraceClass H`. -/
instance instDistHermitianTraceClass : Dist (HermitianTraceClass H) :=
  ⟨fun ρ σ ↦ dist ρ.toTraceClassEnd σ.toTraceClassEnd⟩

@[simp, grind =] theorem HermitianTraceClass.toTraceClassEnd_zero :
    (0 : HermitianTraceClass H).toTraceClassEnd = 0 := (rfl)
@[simp, grind =] theorem HermitianTraceClass.toTraceClassEnd_add (ρ σ : HermitianTraceClass H) :
    (ρ + σ).toTraceClassEnd = ρ.toTraceClassEnd + σ.toTraceClassEnd := (rfl)
@[simp, grind =] theorem HermitianTraceClass.toTraceClassEnd_neg (ρ : HermitianTraceClass H) :
    (-ρ).toTraceClassEnd = -ρ.toTraceClassEnd := (rfl)
@[simp, grind =] theorem HermitianTraceClass.toTraceClassEnd_sub (ρ σ : HermitianTraceClass H) :
    (ρ - σ).toTraceClassEnd = ρ.toTraceClassEnd - σ.toTraceClassEnd := (rfl)
@[simp, grind =] theorem HermitianTraceClass.toTraceClassEnd_nsmul (n : ℕ)
    (ρ : HermitianTraceClass H) : (n • ρ).toTraceClassEnd = n • ρ.toTraceClassEnd := (rfl)
@[simp, grind =] theorem HermitianTraceClass.toTraceClassEnd_zsmul (z : ℤ)
    (ρ : HermitianTraceClass H) : (z • ρ).toTraceClassEnd = z • ρ.toTraceClassEnd := (rfl)
@[simp, grind =] theorem HermitianTraceClass.toTraceClassEnd_smul (r : ℝ)
    (ρ : HermitianTraceClass H) : (r • ρ).toTraceClassEnd = r • ρ.toTraceClassEnd := (rfl)
@[simp, grind =] theorem HermitianTraceClass.norm_def (ρ : HermitianTraceClass H) :
    ‖ρ‖ = ‖ρ.toTraceClassEnd‖ := (rfl)
@[simp, grind =] theorem HermitianTraceClass.dist_def (ρ σ : HermitianTraceClass H) :
    dist ρ σ = dist ρ.toTraceClassEnd σ.toTraceClassEnd := (rfl)

/-- Normed additive commutative group structure on `HermitianTraceClass H`. -/
instance instNormedAddCommGroupHermitianTraceClass :
    NormedAddCommGroup (HermitianTraceClass H) where
  add_assoc ρ σ τ := HermitianTraceClass.ext (add_assoc ρ.toTraceClassEnd σ.toTraceClassEnd
    τ.toTraceClassEnd)
  zero_add ρ := HermitianTraceClass.ext (zero_add ρ.toTraceClassEnd)
  add_zero ρ := HermitianTraceClass.ext (add_zero ρ.toTraceClassEnd)
  nsmul n ρ := n • ρ
  nsmul_zero ρ := HermitianTraceClass.ext (zero_nsmul ρ.toTraceClassEnd)
  nsmul_succ n ρ := HermitianTraceClass.ext (succ_nsmul ρ.toTraceClassEnd n)
  zsmul z ρ := z • ρ
  zsmul_zero' ρ := HermitianTraceClass.ext (zero_zsmul ρ.toTraceClassEnd)
  zsmul_succ' n ρ := HermitianTraceClass.ext (SubNegMonoid.zsmul_succ' n ρ.toTraceClassEnd)
  zsmul_neg' n ρ := HermitianTraceClass.ext (SubNegMonoid.zsmul_neg' n ρ.toTraceClassEnd)
  neg_add_cancel ρ := HermitianTraceClass.ext (neg_add_cancel ρ.toTraceClassEnd)
  add_comm ρ σ := HermitianTraceClass.ext (add_comm ρ.toTraceClassEnd σ.toTraceClassEnd)
  sub_eq_add_neg ρ σ := HermitianTraceClass.ext (sub_eq_add_neg ρ.toTraceClassEnd σ.toTraceClassEnd)
  dist_self ρ := dist_self ρ.toTraceClassEnd
  dist_comm ρ σ := dist_comm ρ.toTraceClassEnd σ.toTraceClassEnd
  dist_triangle ρ σ τ := dist_triangle ρ.toTraceClassEnd σ.toTraceClassEnd τ.toTraceClassEnd
  eq_of_dist_eq_zero h := HermitianTraceClass.ext (eq_of_dist_eq_zero h)
  dist_eq ρ σ := by
    change dist ρ.toTraceClassEnd σ.toTraceClassEnd = ‖-ρ.toTraceClassEnd + σ.toTraceClassEnd‖
    rw [dist_eq_norm, neg_add_eq_sub, norm_sub_rev]

/-- Real normed space structure on `HermitianTraceClass H`. -/
instance instNormedSpaceRealHermitianTraceClass : NormedSpace ℝ (HermitianTraceClass H) where
  one_smul ρ := HermitianTraceClass.ext (one_smul ℝ ρ.toTraceClassEnd)
  mul_smul r s ρ := HermitianTraceClass.ext (mul_smul r s ρ.toTraceClassEnd)
  smul_zero r := HermitianTraceClass.ext (smul_zero r)
  smul_add r ρ σ := HermitianTraceClass.ext (smul_add r ρ.toTraceClassEnd σ.toTraceClassEnd)
  add_smul r s ρ := HermitianTraceClass.ext (add_smul r s ρ.toTraceClassEnd)
  zero_smul ρ := HermitianTraceClass.ext (zero_smul ℝ ρ.toTraceClassEnd)
  norm_smul_le r ρ := norm_smul_le r ρ.toTraceClassEnd

/-- Isometric `ℝ`-linear inclusion of `HermitianTraceClass H` into `TauCeti.TraceClassEnd H`. -/
def HermitianTraceClass.toTraceClassEndLI : HermitianTraceClass H →ₗᵢ[ℝ] TraceClassEnd H where
  toFun := HermitianTraceClass.toTraceClassEnd
  map_add' := HermitianTraceClass.toTraceClassEnd_add
  map_smul' := HermitianTraceClass.toTraceClassEnd_smul
  norm_map' := HermitianTraceClass.norm_def

/-- Continuous `ℝ`-linear inclusion of `HermitianTraceClass H` into `TauCeti.TraceClassEnd H`. -/
def HermitianTraceClass.toTraceClassEndCLM : HermitianTraceClass H →L[ℝ] TraceClassEnd H :=
  HermitianTraceClass.toTraceClassEndLI.toContinuousLinearMap

@[simp, grind =]
theorem HermitianTraceClass.toTraceClassEndCLM_apply (ρ : HermitianTraceClass H) :
    HermitianTraceClass.toTraceClassEndCLM ρ = ρ.toTraceClassEnd := (rfl)

/-- `HermitianTraceClass H` is a complete real Banach space. -/
instance instCompleteSpaceHermitianTraceClass : CompleteSpace (HermitianTraceClass H) := by
  let S : Set (TraceClassEnd H) := {σ | traceClassAdjointLIE σ = σ}
  have hS : IsClosed S := isClosed_eq traceClassAdjointLIE.continuous continuous_id
  have hrange : Set.range (HermitianTraceClass.toTraceClassEndLI (H := H)) = S := by
    ext σ
    exact ⟨fun ⟨ρ, hρ⟩ ↦ hρ ▸ ρ.adjoint_eq, fun hσ ↦ ⟨⟨σ, hσ⟩, rfl⟩⟩
  rw [completeSpace_iff_isComplete_range
    (HermitianTraceClass.toTraceClassEndLI (H := H)).isometry.isUniformInducing, hrange]
  exact hS.isComplete

/-- Symmetric rank-one trace-class operator `|u⟩⟨u|` bundled in `HermitianTraceClass H`. -/
def HermitianTraceClass.rankOneSelf (u : H) : HermitianTraceClass H :=
  ⟨traceClassRankOne u u, (isTraceClassPositive_traceClassRankOne_self u).adjoint_eq⟩

/-- Definitional characterization of `HermitianTraceClass.rankOneSelf`. -/
theorem HermitianTraceClass.rankOneSelf_def (u : H) :
    HermitianTraceClass.rankOneSelf u =
      ⟨traceClassRankOne u u, (isTraceClassPositive_traceClassRankOne_self u).adjoint_eq⟩ := (rfl)

@[simp, grind =]
theorem HermitianTraceClass.toTraceClassEnd_rankOneSelf (u : H) :
    (HermitianTraceClass.rankOneSelf u).toTraceClassEnd = traceClassRankOne u u := (rfl)

/-- Real-valued trace continuous linear functional `ρ ↦ Re (Tr ρ)` on `HermitianTraceClass H`. -/
def HermitianTraceClass.trace : HermitianTraceClass H →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (((traceClassTraceCLM ℂ H).restrictScalars ℝ).comp HermitianTraceClass.toTraceClassEndCLM)

@[simp, grind =]
theorem HermitianTraceClass.trace_apply (ρ : HermitianTraceClass H) :
    HermitianTraceClass.trace ρ = (traceClassTraceCLM ℂ H ρ.toTraceClassEnd).re := (rfl)

/-- For any `ρ : HermitianTraceClass H`, the complex trace `Tr ρ` is real and equals
`(HermitianTraceClass.trace ρ : ℂ)`. -/
theorem HermitianTraceClass.ofReal_trace (ρ : HermitianTraceClass H) :
    (HermitianTraceClass.trace ρ : ℂ) = traceClassTraceCLM ℂ H ρ.toTraceClassEnd := by
  have hconj : star (traceClassTraceCLM ℂ H ρ.toTraceClassEnd) =
      traceClassTraceCLM ℂ H ρ.toTraceClassEnd := by
    rw [← traceClassTraceCLM_adjoint, ρ.adjoint_eq]
  exact RCLike.conj_eq_iff_re.1 hconj

variable (H) in
/-- The positive-semidefinite cone `𝔡` inside `HermitianTraceClass H`, representing the unnormalized
quantum phase space. -/
def phaseSpaceCone : Set (HermitianTraceClass H) :=
  {ρ | IsTraceClassPositive ρ.toTraceClassEnd}

@[simp, grind =]
theorem mem_phaseSpaceCone_iff {ρ : HermitianTraceClass H} :
    ρ ∈ phaseSpaceCone H ↔ IsTraceClassPositive ρ.toTraceClassEnd := Iff.rfl

/-- Every positive trace-class operator `σ : TauCeti.TraceClassEnd H` is automatically Hermitian and
lifts canonically into `phaseSpaceCone H`. -/
def HermitianTraceClass.ofIsTraceClassPositive (σ : TraceClassEnd H)
    (hσ : IsTraceClassPositive σ) : HermitianTraceClass H :=
  ⟨σ, hσ.adjoint_eq⟩

@[simp, grind =]
theorem HermitianTraceClass.toTraceClassEnd_ofIsTraceClassPositive (σ : TraceClassEnd H)
    (hσ : IsTraceClassPositive σ) :
    (HermitianTraceClass.ofIsTraceClassPositive σ hσ).toTraceClassEnd = σ := (rfl)

theorem HermitianTraceClass.mem_phaseSpaceCone_ofIsTraceClassPositive (σ : TraceClassEnd H)
    (hσ : IsTraceClassPositive σ) :
    HermitianTraceClass.ofIsTraceClassPositive σ hσ ∈ phaseSpaceCone H := hσ

theorem zero_mem_phaseSpaceCone : (0 : HermitianTraceClass H) ∈ phaseSpaceCone H :=
  isTraceClassPositive_zero

theorem rankOneSelf_mem_phaseSpaceCone (u : H) :
    HermitianTraceClass.rankOneSelf u ∈ phaseSpaceCone H :=
  isTraceClassPositive_traceClassRankOne_self u

theorem add_mem_phaseSpaceCone {ρ σ : HermitianTraceClass H}
    (hρ : ρ ∈ phaseSpaceCone H) (hσ : σ ∈ phaseSpaceCone H) :
    ρ + σ ∈ phaseSpaceCone H :=
  IsTraceClassPositive.add hρ hσ

theorem smul_mem_phaseSpaceCone {ρ : HermitianTraceClass H} (hρ : ρ ∈ phaseSpaceCone H)
    {c : ℝ} (hc : 0 ≤ c) : c • ρ ∈ phaseSpaceCone H :=
  IsTraceClassPositive.smul_of_nonneg hρ hc

/-- On `phaseSpaceCone H`, the trace norm equals the real trace `HermitianTraceClass.trace ρ`. -/
theorem norm_eq_trace_of_mem_phaseSpaceCone {ρ : HermitianTraceClass H}
    (hρ : ρ ∈ phaseSpaceCone H) : ‖ρ‖ = HermitianTraceClass.trace ρ :=
  IsTraceClassPositive.norm_eq_re_traceClassTraceCLM hρ

/-- Every nonzero element `ρ ∈ phaseSpaceCone H` has strictly positive trace. -/
theorem trace_pos_of_mem_phaseSpaceCone_ne_zero {ρ : HermitianTraceClass H}
    (hρ : ρ ∈ phaseSpaceCone H) (hne : ρ ≠ 0) : 0 < HermitianTraceClass.trace ρ := by
  rw [← norm_eq_trace_of_mem_phaseSpaceCone hρ]
  exact norm_pos_iff.2 hne

/-- Trace normalization `ρ ↦ (Tr ρ)⁻¹ • ρ` identifying nonzero elements of `phaseSpaceCone H` with
density matrices. -/
def normalizeDensityState (ρ : HermitianTraceClass H) : HermitianTraceClass H :=
  (HermitianTraceClass.trace ρ)⁻¹ • ρ

/-- Definitional characterization of `normalizeDensityState`. -/
theorem normalizeDensityState_def (ρ : HermitianTraceClass H) :
    normalizeDensityState ρ = (HermitianTraceClass.trace ρ)⁻¹ • ρ := (rfl)

/-- Every nonzero element `ρ ∈ phaseSpaceCone H` normalizes via `normalizeDensityState ρ` to a
genuine density state (`TauCeti.IsDensityState`) lying in `phaseSpaceCone H` with unit trace and
exact positive-scalar recovery `ρ = (Tr ρ) • normalizeDensityState ρ`. -/
theorem isDensityState_normalizeDensityState {ρ : HermitianTraceClass H}
    (hρ : ρ ∈ phaseSpaceCone H) (hne : ρ ≠ 0) :
    IsDensityState (normalizeDensityState ρ).toTraceClassEnd ∧
      normalizeDensityState ρ ∈ phaseSpaceCone H ∧
      HermitianTraceClass.trace (normalizeDensityState ρ) = 1 ∧
      ρ = HermitianTraceClass.trace ρ • normalizeDensityState ρ := by
  have htr_pos : 0 < HermitianTraceClass.trace ρ := trace_pos_of_mem_phaseSpaceCone_ne_zero hρ hne
  have htr_ne : HermitianTraceClass.trace ρ ≠ 0 := htr_pos.ne'
  have hcone : normalizeDensityState ρ ∈ phaseSpaceCone H :=
    smul_mem_phaseSpaceCone hρ (inv_nonneg.2 htr_pos.le)
  have htr_one : HermitianTraceClass.trace (normalizeDensityState ρ) = 1 := by
    rw [normalizeDensityState_def, map_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]
  have htr_c : traceClassTraceCLM ℂ H (normalizeDensityState ρ).toTraceClassEnd = 1 := by
    rw [← HermitianTraceClass.ofReal_trace, htr_one, Complex.ofReal_one]
  refine ⟨isDensityState_iff.2 ⟨hcone, htr_c⟩, hcone, htr_one, ?_⟩
  rw [normalizeDensityState_def, smul_smul, mul_inv_cancel₀ htr_ne, one_smul]

/-- Kraus / unitary conjugation `ρ ↦ U ρ U†` as a continuous `ℝ`-linear map on
`HermitianTraceClass H`. -/
def HermitianTraceClass.unitaryConj (U : H →L[ℂ] H) :
    HermitianTraceClass H →L[ℝ] HermitianTraceClass H :=
  LinearMap.mkContinuous
    { toFun ρ :=
        { toTraceClassEnd := unitaryConjCLM U ρ.toTraceClassEnd
          adjoint_eq := by
            apply OperatorGauge.Carrier.ext
            rw [toContinuousLinearMap_traceClassAdjointLIE, toContinuousLinearMap_unitaryConjCLM,
              ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
              ContinuousLinearMap.adjoint_adjoint, ρ.isSelfAdjoint_toContinuousLinearMap.adjoint_eq,
              ContinuousLinearMap.comp_assoc] }
      map_add' ρ σ := HermitianTraceClass.ext (map_add (unitaryConjCLM U) _ _)
      map_smul' r ρ := HermitianTraceClass.ext <| by
        change unitaryConjCLM U (r • ρ.toTraceClassEnd) = r • unitaryConjCLM U ρ.toTraceClassEnd
        rw [real_smul_traceClassEnd, real_smul_traceClassEnd, map_smul] }
    ‖unitaryConjCLM U‖ fun ρ ↦ (unitaryConjCLM U).le_opNorm ρ.toTraceClassEnd

@[simp, grind =]
theorem HermitianTraceClass.toTraceClassEnd_unitaryConj (U : H →L[ℂ] H)
    (ρ : HermitianTraceClass H) :
    (HermitianTraceClass.unitaryConj U ρ).toTraceClassEnd = unitaryConjCLM U ρ.toTraceClassEnd :=
  (rfl)

/-- Conjugation `ρ ↦ U ρ U†` preserves `phaseSpaceCone H` for every bounded operator `U`. -/
theorem HermitianTraceClass.unitaryConj_mem_phaseSpaceCone (U : H →L[ℂ] H)
    {ρ : HermitianTraceClass H} (hρ : ρ ∈ phaseSpaceCone H) :
    HermitianTraceClass.unitaryConj U ρ ∈ phaseSpaceCone H := by
  rw [mem_phaseSpaceCone_iff, HermitianTraceClass.toTraceClassEnd_unitaryConj,
    isTraceClassPositive_iff, toContinuousLinearMap_unitaryConjCLM]
  simpa only [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc] using
    (isTraceClassPositive_iff.1 hρ).adjoint_conj (adjoint U)

/-- For unitary `U ∈ unitary (H →L[ℂ] H)`, conjugation preserves `phaseSpaceCone H`, trace, trace
norm, `TauCeti.IsDensityState`, and `normalizeDensityState`. -/
theorem HermitianTraceClass.unitaryConj_preserves_phaseSpace {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (ρ : HermitianTraceClass H) :
    HermitianTraceClass.trace (HermitianTraceClass.unitaryConj U ρ) =
        HermitianTraceClass.trace ρ ∧
      ‖HermitianTraceClass.unitaryConj U ρ‖ = ‖ρ‖ ∧
      (ρ ∈ phaseSpaceCone H → HermitianTraceClass.unitaryConj U ρ ∈ phaseSpaceCone H) ∧
      (IsDensityState ρ.toTraceClassEnd →
        IsDensityState (HermitianTraceClass.unitaryConj U ρ).toTraceClassEnd) ∧
      normalizeDensityState (HermitianTraceClass.unitaryConj U ρ) =
        HermitianTraceClass.unitaryConj U (normalizeDensityState ρ) := by
  have htr : HermitianTraceClass.trace (HermitianTraceClass.unitaryConj U ρ) =
      HermitianTraceClass.trace ρ := by
    simp [HermitianTraceClass.trace_apply, traceClassTraceCLM_unitaryConjCLM_of_mem_unitary hU]
  refine ⟨htr, norm_unitaryConjCLM_apply_of_mem_unitary hU ρ.toTraceClassEnd,
    HermitianTraceClass.unitaryConj_mem_phaseSpaceCone U,
    (isTraceClassCPTP_unitaryConjCLM hU).map_isDensityState, ?_⟩
  rw [normalizeDensityState_def, normalizeDensityState_def, htr, map_smul]

/-! ### 3. Real Trace Pairing `⟨ρ, A⟩ = Tr(A ρ)` and Separating Duality -/

private theorem traceClassAdjointLIE_mulLeft_hermitian (ρ : HermitianTraceClass H)
    (A : HermitianOp H) :
    traceClassAdjointLIE (mulLeftCLM A.op ρ.toTraceClassEnd) =
      mulRightCLM A.op ρ.toTraceClassEnd := by
  apply OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_traceClassAdjointLIE, toContinuousLinearMap_mulLeftCLM,
    toContinuousLinearMap_mulRightCLM, ContinuousLinearMap.adjoint_comp, A.adjoint_op,
    ρ.isSelfAdjoint_toContinuousLinearMap.adjoint_eq]

/-- For `ρ : HermitianTraceClass H` and `A : HermitianOp H`, the complex trace `Tr(A ρ)` equals its
own conjugate (`Im Tr(A ρ) = 0`). -/
theorem star_traceClassTraceCLM_mulLeft_eq (ρ : HermitianTraceClass H) (A : HermitianOp H) :
    star (traceClassTraceCLM ℂ H (mulLeftCLM A.op ρ.toTraceClassEnd)) =
      traceClassTraceCLM ℂ H (mulLeftCLM A.op ρ.toTraceClassEnd) := by
  rw [← traceClassTraceCLM_adjoint, traceClassAdjointLIE_mulLeft_hermitian,
    traceClassTraceCLM_mulLeft_eq_mulRight]

/-- For `ρ : HermitianTraceClass H` and `A : HermitianOp H`, `Tr(A ρ)` has zero imaginary part. -/
theorem im_traceClassTraceCLM_mulLeft_eq_zero (ρ : HermitianTraceClass H) (A : HermitianOp H) :
    (traceClassTraceCLM ℂ H (mulLeftCLM A.op ρ.toTraceClassEnd)).im = 0 := by
  have h := congrArg Complex.im (star_traceClassTraceCLM_mulLeft_eq ρ A)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-- Real-valued trace duality pairing `⟨ρ, A⟩ = Re Tr(A ρ) = Tr(A ρ)` between
`HermitianTraceClass H` and `HermitianOp H`. -/
def tracePairing : HermitianTraceClass H →ₗ[ℝ] HermitianOp H →ₗ[ℝ] ℝ where
  toFun ρ :=
    { toFun A := (traceClassTraceCLM ℂ H (mulLeftCLM A.op ρ.toTraceClassEnd)).re
      map_add' A B := by
        have hadd : mulLeftCLM (A + B).op ρ.toTraceClassEnd =
            mulLeftCLM A.op ρ.toTraceClassEnd + mulLeftCLM B.op ρ.toTraceClassEnd := by
          apply OperatorGauge.Carrier.ext; simp [ContinuousLinearMap.add_comp]
        rw [hadd, map_add, Complex.add_re]
      map_smul' r A := by
        have hsmul : mulLeftCLM (r • A).op ρ.toTraceClassEnd =
            (r : ℂ) • mulLeftCLM A.op ρ.toTraceClassEnd := by
          apply OperatorGauge.Carrier.ext
          rw [toContinuousLinearMap_mulLeftCLM, HermitianOp.op_smul, real_smul_clm_complex,
            OperatorGauge.Carrier.toContinuousLinearMap_smul, toContinuousLinearMap_mulLeftCLM,
            ContinuousLinearMap.smul_comp]
        rw [hsmul, map_smul, smul_eq_mul, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
  map_add' ρ σ := LinearMap.ext fun A ↦ by
    change (traceClassTraceCLM ℂ H (mulLeftCLM A.op (ρ.toTraceClassEnd + σ.toTraceClassEnd))).re =
      (traceClassTraceCLM ℂ H (mulLeftCLM A.op ρ.toTraceClassEnd)).re +
        (traceClassTraceCLM ℂ H (mulLeftCLM A.op σ.toTraceClassEnd)).re
    rw [map_add, map_add, Complex.add_re]
  map_smul' r ρ := LinearMap.ext fun A ↦ by
    change (traceClassTraceCLM ℂ H (mulLeftCLM A.op (r • ρ.toTraceClassEnd))).re =
      r * (traceClassTraceCLM ℂ H (mulLeftCLM A.op ρ.toTraceClassEnd)).re
    rw [real_smul_traceClassEnd, map_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Definitional evaluation of `tracePairing`. -/
theorem tracePairing_def (ρ : HermitianTraceClass H) (A : HermitianOp H) :
    tracePairing ρ A = (traceClassTraceCLM ℂ H (mulLeftCLM A.op ρ.toTraceClassEnd)).re := (rfl)

/-- Complex cast of `tracePairing ρ A` recovers the exact trace `Tr(A ρ)`. -/
theorem ofReal_tracePairing (ρ : HermitianTraceClass H) (A : HermitianOp H) :
    (tracePairing ρ A : ℂ) = traceClassTraceCLM ℂ H (mulLeftCLM A.op ρ.toTraceClassEnd) :=
  RCLike.conj_eq_iff_re.1 (star_traceClassTraceCLM_mulLeft_eq ρ A)

/-- Cyclic trace form `(tracePairing ρ A : ℂ) = Tr(ρ A)`. -/
theorem ofReal_tracePairing_eq_mulRight (ρ : HermitianTraceClass H) (A : HermitianOp H) :
    (tracePairing ρ A : ℂ) = traceClassTraceCLM ℂ H (mulRightCLM A.op ρ.toTraceClassEnd) :=
  (ofReal_tracePairing ρ A).trans (traceClassTraceCLM_mulLeft_eq_mulRight A.op ρ.toTraceClassEnd)

/-- Pairing with the identity operator `1 : HermitianOp H` equals `HermitianTraceClass.trace ρ`. -/
@[simp]
theorem tracePairing_one (ρ : HermitianTraceClass H) :
    tracePairing ρ 1 = HermitianTraceClass.trace ρ := by
  simp [tracePairing_def, HermitianTraceClass.trace_apply]

/-- Norm estimate `|tracePairing ρ A| ≤ ‖ρ‖ * ‖A‖`. -/
theorem abs_tracePairing_le (ρ : HermitianTraceClass H) (A : HermitianOp H) :
    |tracePairing ρ A| ≤ ‖ρ‖ * ‖A‖ := by
  calc |tracePairing ρ A|
      ≤ ‖traceClassTraceCLM ℂ H (mulLeftCLM A.op ρ.toTraceClassEnd)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖mulLeftCLM A.op ρ.toTraceClassEnd‖ := norm_traceClassTraceCLM_apply_le _
    _ ≤ ‖mulLeftCLM A.op‖ * ‖ρ.toTraceClassEnd‖ := (mulLeftCLM A.op).le_opNorm _
    _ ≤ ‖A.op‖ * ‖ρ.toTraceClassEnd‖ :=
        mul_le_mul_of_nonneg_right (norm_mulLeftCLM_le A.op) (norm_nonneg _)
    _ = ‖ρ‖ * ‖A‖ := by rw [HermitianTraceClass.norm_def, HermitianOp.norm_def, mul_comm]

/-- Pairing a symmetric rank-one trace-class state `|u⟩⟨u|` against `A : HermitianOp H` yields
`Re ⟪u, A u⟫_ℂ`. -/
@[simp]
theorem tracePairing_rankOneSelf_left (u : H) (A : HermitianOp H) :
    tracePairing (HermitianTraceClass.rankOneSelf u) A = (⟪u, A.op u⟫_ℂ).re := by
  have hmul : mulLeftCLM A.op (traceClassRankOne u u) = traceClassRankOne (A.op u) u := by
    ext x; simp [rankOne_apply]
  rw [tracePairing_def, HermitianTraceClass.toTraceClassEnd_rankOneSelf, hmul,
    traceClassTraceCLM_traceClassRankOne]

/-- Pairing `ρ : HermitianTraceClass H` against a symmetric rank-one observable `|u⟩⟨u|` yields
`Re ⟪u, ρ u⟫_ℂ`. -/
@[simp]
theorem tracePairing_rankOneSelf_right (ρ : HermitianTraceClass H) (u : H) :
    tracePairing ρ (HermitianOp.rankOneSelf u) =
      (⟪u, ρ.toTraceClassEnd.toContinuousLinearMap u⟫_ℂ).re := by
  have hmul : mulRightCLM (rankOne ℂ u u) ρ.toTraceClassEnd =
      traceClassRankOne (ρ.toTraceClassEnd.toContinuousLinearMap u) u := by
    ext x; simp [rankOne_apply]
  have hc := ofReal_tracePairing_eq_mulRight ρ (HermitianOp.rankOneSelf u)
  rw [HermitianOp.op_rankOneSelf, hmul, traceClassTraceCLM_traceClassRankOne] at hc
  simpa only [Complex.ofReal_re] using congrArg Complex.re hc

private theorem eq_zero_of_forall_re_inner_self_eq_zero {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (h0 : ∀ u : H, (⟪u, T u⟫_ℂ).re = 0) : T = 0 := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT
  have hall : ∀ u : H, ⟪(T : H →ₗ[ℂ] H) u, u⟫_ℂ = 0 := fun u ↦ by
    have hconj : star ⟪u, T u⟫_ℂ = ⟪u, T u⟫_ℂ := by
      rw [Complex.star_def, inner_conj_symm]
      exact hsym u u
    have hre : ((⟪u, T u⟫_ℂ).re : ℂ) = ⟪u, T u⟫_ℂ := RCLike.conj_eq_iff_re.1 hconj
    exact (hsym u u).trans (hre.symm.trans (by rw [h0 u, Complex.ofReal_zero]))
  exact ContinuousLinearMap.coe_inj.1 ((inner_map_self_eq_zero (T : H →ₗ[ℂ] H)).1 hall)

/-- Left non-degeneracy of `tracePairing`: if `⟨ρ, A⟩ = 0` for all `A : HermitianOp H`, then
`ρ = 0`. -/
theorem tracePairing_separatingLeft {ρ : HermitianTraceClass H}
    (h : ∀ A : HermitianOp H, tracePairing ρ A = 0) : ρ = 0 := by
  have h0 : ρ.toTraceClassEnd.toContinuousLinearMap = 0 :=
    eq_zero_of_forall_re_inner_self_eq_zero ρ.isSelfAdjoint_toContinuousLinearMap fun u ↦ by
      simpa only [tracePairing_rankOneSelf_right] using h (HermitianOp.rankOneSelf u)
  exact HermitianTraceClass.ext (OperatorGauge.Carrier.ext h0)

/-- Right non-degeneracy of `tracePairing` on `phaseSpaceCone H`: if `⟨ρ, A⟩ = 0` for all
`ρ ∈ phaseSpaceCone H`, then `A = 0`. -/
theorem tracePairing_separatingRight_phaseSpaceCone {A : HermitianOp H}
    (h : ∀ ρ ∈ phaseSpaceCone H, tracePairing ρ A = 0) : A = 0 := by
  refine HermitianOp.ext (eq_zero_of_forall_re_inner_self_eq_zero A.isSelfAdjoint fun u ↦ ?_)
  simpa only [tracePairing_rankOneSelf_left] using
    h (HermitianTraceClass.rankOneSelf u) (rankOneSelf_mem_phaseSpaceCone u)

/-- Right non-degeneracy of `tracePairing`: if `⟨ρ, A⟩ = 0` for all `ρ : HermitianTraceClass H`,
then `A = 0`. -/
theorem tracePairing_separatingRight {A : HermitianOp H}
    (h : ∀ ρ : HermitianTraceClass H, tracePairing ρ A = 0) : A = 0 :=
  tracePairing_separatingRight_phaseSpaceCone fun ρ _ ↦ h ρ

/-- Right non-degeneracy of `tracePairing` even when restricted to normalized density states
(`TauCeti.IsDensityState`). -/
theorem tracePairing_separatingRight_densityState {A : HermitianOp H}
    (h : ∀ ρ : HermitianTraceClass H, IsDensityState ρ.toTraceClassEnd → tracePairing ρ A = 0) :
    A = 0 := by
  refine HermitianOp.ext (eq_zero_of_forall_re_inner_self_eq_zero A.isSelfAdjoint fun u ↦ ?_)
  by_cases hu : u = 0
  · simp [hu]
  · let u₁ : H := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hu₁ : ‖u₁‖ = 1 := by simp [u₁, norm_smul, norm_ne_zero_iff.2 hu]
    have hdens : IsDensityState (HermitianTraceClass.rankOneSelf u₁).toTraceClassEnd :=
      isDensityState_traceClassRankOne hu₁
    have hpair := h (HermitianTraceClass.rankOneSelf u₁) hdens
    rw [tracePairing_rankOneSelf_left] at hpair
    have hscale : ⟪u₁, A.op u₁⟫_ℂ = ((‖u‖⁻¹ ^ 2 : ℝ) : ℂ) * ⟪u, A.op u⟫_ℂ := by
      simp only [u₁, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast
      ring
    rw [hscale, Complex.re_ofReal_mul] at hpair
    have hpos : 0 < ‖u‖⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.2 (norm_pos_iff.2 hu))
    exact (mul_eq_zero.1 hpair).resolve_left hpos.ne'

/-! ### 4. Functional Derivative `δF / δρ` and Quantum Lie-Poisson Bracket `{F, G}` -/

/-- The continuous `ℝ`-linear observable functional `ρ ↦ ⟨ρ, A⟩` associated with `A : HermitianOp H`
(viewing `A ∈ 𝔤` as a linear function on `𝔡`). -/
def linearObservable (A : HermitianOp H) : HermitianTraceClass H →L[ℝ] ℝ :=
  LinearMap.mkContinuous (tracePairing.flip A) ‖A‖ fun ρ ↦ by
    simpa only [LinearMap.flip_apply, Real.norm_eq_abs, mul_comm] using abs_tracePairing_le ρ A

@[simp, grind =]
theorem linearObservable_apply (A : HermitianOp H) (ρ : HermitianTraceClass H) :
    linearObservable A ρ = tracePairing ρ A := (rfl)

@[simp]
theorem linearObservable_zero :
    linearObservable (0 : HermitianOp H) = 0 := by
  ext ρ; simp

@[simp]
theorem linearObservable_add (A B : HermitianOp H) :
    linearObservable (A + B) = linearObservable A + linearObservable B := by
  ext ρ; simp

@[simp]
theorem linearObservable_smul (r : ℝ) (A : HermitianOp H) :
    linearObservable (r • A) = r • linearObservable A := by
  ext ρ; simp

/-- `linearObservable` is injective (`linearObservable A = linearObservable B → A = B`). -/
theorem linearObservable_injective : Function.Injective (linearObservable (H := H)) := by
  intro A B hAB
  have hsub : ∀ ρ : HermitianTraceClass H, tracePairing ρ (A - B) = 0 := fun ρ ↦ by
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hAB ρ
  exact sub_eq_zero.1 (tracePairing_separatingRight hsub)

/-- An observable `F : HermitianTraceClass H → ℝ` has functional derivative `dF : HermitianOp H` at
`ρ` (`δF / δρ = dF`) if `F` is Fréchet differentiable at `ρ` with continuous linear derivative
`δρ ↦ ⟨δρ, dF⟩`. -/
def HasFunctionalDerivAt (F : HermitianTraceClass H → ℝ) (dF : HermitianOp H)
    (ρ : HermitianTraceClass H) : Prop :=
  HasFDerivAt F (linearObservable dF) ρ

/-- Definitional characterization of `HasFunctionalDerivAt`. -/
theorem hasFunctionalDerivAt_def (F : HermitianTraceClass H → ℝ) (dF : HermitianOp H)
    (ρ : HermitianTraceClass H) :
    HasFunctionalDerivAt F dF ρ ↔ HasFDerivAt F (linearObservable dF) ρ := Iff.rfl

/-- Characterization of `HasFunctionalDerivAt` via an explicit Fréchet derivative represented by
`tracePairing · dF`. -/
theorem hasFunctionalDerivAt_iff_exists_fderiv {F : HermitianTraceClass H → ℝ} {dF : HermitianOp H}
    {ρ : HermitianTraceClass H} :
    HasFunctionalDerivAt F dF ρ ↔
      ∃ L : HermitianTraceClass H →L[ℝ] ℝ,
        HasFDerivAt F L ρ ∧ ∀ δρ : HermitianTraceClass H, L δρ = tracePairing δρ dF := by
  constructor
  · intro h
    exact ⟨linearObservable dF, h, fun δρ ↦ rfl⟩
  · rintro ⟨L, hL, hpair⟩
    have hLeq : L = linearObservable dF := ContinuousLinearMap.ext hpair
    rw [hasFunctionalDerivAt_def, ← hLeq]
    exact hL

/-- Directional `ε`-derivative formula (Eq. 2):
`d/dε |_{ε=0} F(ρ + ε • δρ) = ⟨δρ, dF⟩` whenever `HasFunctionalDerivAt F dF ρ`. -/
theorem HasFunctionalDerivAt.hasDerivAt_directional {F : HermitianTraceClass H → ℝ}
    {dF : HermitianOp H} {ρ : HermitianTraceClass H} (hF : HasFunctionalDerivAt F dF ρ)
    (δρ : HermitianTraceClass H) :
    HasDerivAt (fun ε : ℝ ↦ F (ρ + ε • δρ)) (tracePairing δρ dF) 0 := by
  have hline : HasDerivAt (fun ε : ℝ ↦ ρ + ε • δρ) δρ 0 := by
    simpa only [id_eq, zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const δρ).const_add ρ
  have hF' : HasFDerivAt F (linearObservable dF) (ρ + (0 : ℝ) • δρ) := by
    rw [zero_smul, add_zero]
    exact hF
  exact hF'.comp_hasDerivAt 0 hline

/-- Uniqueness of the element `dF ∈ 𝔤` satisfying the directional derivative identity (Eq. 2), even
when variations `δρ` are restricted to `phaseSpaceCone H`. -/
theorem eq_of_forall_hasDerivAt_directional_phaseSpaceCone {F : HermitianTraceClass H → ℝ}
    {dF₁ dF₂ : HermitianOp H} {ρ : HermitianTraceClass H}
    (h₁ : ∀ δρ ∈ phaseSpaceCone H,
      HasDerivAt (fun ε : ℝ ↦ F (ρ + ε • δρ)) (tracePairing δρ dF₁) 0)
    (h₂ : ∀ δρ ∈ phaseSpaceCone H,
      HasDerivAt (fun ε : ℝ ↦ F (ρ + ε • δρ)) (tracePairing δρ dF₂) 0) :
    dF₁ = dF₂ := by
  refine sub_eq_zero.1 (tracePairing_separatingRight_phaseSpaceCone fun δρ hδρ ↦ ?_)
  rw [map_sub, sub_eq_zero]
  exact (h₁ δρ hδρ).unique (h₂ δρ hδρ)

/-- Uniqueness of the functional derivative `δF / δρ` at `ρ`. -/
theorem HasFunctionalDerivAt.unique {F : HermitianTraceClass H → ℝ} {dF₁ dF₂ : HermitianOp H}
    {ρ : HermitianTraceClass H} (h₁ : HasFunctionalDerivAt F dF₁ ρ)
    (h₂ : HasFunctionalDerivAt F dF₂ ρ) : dF₁ = dF₂ :=
  linearObservable_injective (HasFDerivAt.unique h₁ h₂)

/-- Every linear observable `ρ ↦ ⟨ρ, A⟩` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_linearObservable (A : HermitianOp H) :
    ContDiff ℝ ⊤ (linearObservable A) :=
  (linearObservable A).contDiff

/-- Every linear observable `ρ ↦ ⟨ρ, A⟩` has constant functional derivative `A` (`δH / δρ = H`). -/
theorem hasFunctionalDerivAt_linearObservable (A : HermitianOp H) (ρ : HermitianTraceClass H) :
    HasFunctionalDerivAt (linearObservable A) A ρ :=
  (linearObservable A).hasFDerivAt

/-- A constant functional has functional derivative `0`. -/
theorem hasFunctionalDerivAt_const (c : ℝ) (ρ : HermitianTraceClass H) :
    HasFunctionalDerivAt (fun _ ↦ c) 0 ρ := by
  simpa only [hasFunctionalDerivAt_def, linearObservable_zero] using hasFDerivAt_const c ρ

/-- Sum rule for `HasFunctionalDerivAt`. -/
theorem HasFunctionalDerivAt.add {F G : HermitianTraceClass H → ℝ} {dF dG : HermitianOp H}
    {ρ : HermitianTraceClass H} (hF : HasFunctionalDerivAt F dF ρ)
    (hG : HasFunctionalDerivAt G dG ρ) :
    HasFunctionalDerivAt (fun σ ↦ F σ + G σ) (dF + dG) ρ := by
  rw [hasFunctionalDerivAt_def, linearObservable_add]
  exact HasFDerivAt.add hF hG

/-- Real scalar multiplication rule for `HasFunctionalDerivAt`. -/
theorem HasFunctionalDerivAt.const_smul {F : HermitianTraceClass H → ℝ} {dF : HermitianOp H}
    {ρ : HermitianTraceClass H} (r : ℝ) (hF : HasFunctionalDerivAt F dF ρ) :
    HasFunctionalDerivAt (fun σ ↦ r * F σ) (r • dF) ρ := by
  rw [hasFunctionalDerivAt_def, linearObservable_smul]
  exact HasFDerivAt.const_smul hF r

/-- Leibniz product rule for `HasFunctionalDerivAt`. -/
theorem HasFunctionalDerivAt.mul {F G : HermitianTraceClass H → ℝ} {dF dG : HermitianOp H}
    {ρ : HermitianTraceClass H} (hF : HasFunctionalDerivAt F dF ρ)
    (hG : HasFunctionalDerivAt G dG ρ) :
    HasFunctionalDerivAt (fun σ ↦ F σ * G σ) (F ρ • dG + G ρ • dF) ρ := by
  rw [hasFunctionalDerivAt_def, linearObservable_add, linearObservable_smul, linearObservable_smul]
  exact HasFDerivAt.mul hF hG

/-- The functional derivative `δF / δρ` of `F` at `ρ` (equal to the unique `dF` satisfying
`HasFunctionalDerivAt F dF ρ` when it exists, and `0` otherwise). -/
def functionalDeriv (F : HermitianTraceClass H → ℝ) (ρ : HermitianTraceClass H) : HermitianOp H :=
  by
    classical
    exact if h : ∃ dF : HermitianOp H, HasFunctionalDerivAt F dF ρ then h.choose else 0

/-- If `HasFunctionalDerivAt F dF ρ`, then `functionalDeriv F ρ = dF`. -/
theorem HasFunctionalDerivAt.functionalDeriv_eq {F : HermitianTraceClass H → ℝ}
    {dF : HermitianOp H} {ρ : HermitianTraceClass H} (h : HasFunctionalDerivAt F dF ρ) :
    functionalDeriv F ρ = dF := by
  classical
  change (if hex : ∃ B : HermitianOp H, HasFunctionalDerivAt F B ρ then hex.choose else 0) = dF
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact False.elim (hex ⟨dF, h⟩)

@[simp]
theorem functionalDeriv_linearObservable (A : HermitianOp H) (ρ : HermitianTraceClass H) :
    functionalDeriv (linearObservable A) ρ = A :=
  (hasFunctionalDerivAt_linearObservable A ρ).functionalDeriv_eq

/-- Covector-field form of the quantum Lie-Poisson bracket `⟨ρ, -i [dF(ρ), dG(ρ)]⟩`. -/
def quantumPoissonBracket (dF dG : HermitianTraceClass H → HermitianOp H)
    (ρ : HermitianTraceClass H) : ℝ :=
  tracePairing ρ ⁅dF ρ, dG ρ⁆

/-- Definitional characterization of `quantumPoissonBracket`. -/
theorem quantumPoissonBracket_def (dF dG : HermitianTraceClass H → HermitianOp H)
    (ρ : HermitianTraceClass H) :
    quantumPoissonBracket dF dG ρ = tracePairing ρ ⁅dF ρ, dG ρ⁆ := (rfl)

/-- Quantum Lie-Poisson bracket `{F, G}(ρ) = ⟨ρ, -i [δF/δρ, δG/δρ]⟩` (Eq. 1). -/
def poissonBracket (F G : HermitianTraceClass H → ℝ) (ρ : HermitianTraceClass H) : ℝ :=
  tracePairing ρ ⁅functionalDeriv F ρ, functionalDeriv G ρ⁆

/-- Definitional characterization of `poissonBracket`. -/
theorem poissonBracket_def (F G : HermitianTraceClass H → ℝ) (ρ : HermitianTraceClass H) :
    poissonBracket F G ρ = tracePairing ρ ⁅functionalDeriv F ρ, functionalDeriv G ρ⁆ := (rfl)

theorem poissonBracket_eq_quantumPoissonBracket (F G : HermitianTraceClass H → ℝ)
    (ρ : HermitianTraceClass H) :
    poissonBracket F G ρ = quantumPoissonBracket (functionalDeriv F) (functionalDeriv G) ρ := (rfl)

/-- Evaluation of `poissonBracket F G ρ` given explicit functional derivatives `dF` and `dG`. -/
theorem poissonBracket_eq_of_hasFunctionalDerivAt {F G : HermitianTraceClass H → ℝ}
    {dF dG : HermitianOp H} {ρ : HermitianTraceClass H}
    (hF : HasFunctionalDerivAt F dF ρ) (hG : HasFunctionalDerivAt G dG ρ) :
    poissonBracket F G ρ = tracePairing ρ ⁅dF, dG⁆ := by
  rw [poissonBracket_def, hF.functionalDeriv_eq, hG.functionalDeriv_eq]

/-- Skew-symmetry `{F, G}(ρ) = -{G, F}(ρ)` of the quantum Lie-Poisson bracket. -/
theorem poissonBracket_skew (F G : HermitianTraceClass H → ℝ) (ρ : HermitianTraceClass H) :
    poissonBracket F G ρ = -poissonBracket G F ρ := by
  rw [poissonBracket_def, poissonBracket_def, ← lie_skew, map_neg]

/-- Alternating property `{F, F}(ρ) = 0` of the quantum Lie-Poisson bracket. -/
@[simp]
theorem poissonBracket_self (F : HermitianTraceClass H → ℝ) (ρ : HermitianTraceClass H) :
    poissonBracket F F ρ = 0 := by
  rw [poissonBracket_def, lie_self, map_zero]

/-- Left linearity of `poissonBracket` for observables with functional derivatives at `ρ`. -/
theorem poissonBracket_linear_left {F G K : HermitianTraceClass H → ℝ}
    {dF dG dK : HermitianOp H} {ρ : HermitianTraceClass H} (a b : ℝ)
    (hF : HasFunctionalDerivAt F dF ρ) (hG : HasFunctionalDerivAt G dG ρ)
    (hK : HasFunctionalDerivAt K dK ρ) :
    poissonBracket (fun σ ↦ a * F σ + b * G σ) K ρ =
      a * poissonBracket F K ρ + b * poissonBracket G K ρ := by
  have hFG : HasFunctionalDerivAt (fun σ ↦ a * F σ + b * G σ) (a • dF + b • dG) ρ :=
    (hF.const_smul a).add (hG.const_smul b)
  rw [poissonBracket_eq_of_hasFunctionalDerivAt hFG hK,
    poissonBracket_eq_of_hasFunctionalDerivAt hF hK,
    poissonBracket_eq_of_hasFunctionalDerivAt hG hK,
    add_lie, smul_lie, smul_lie, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Leibniz derivation rule `{F * G, K}(ρ) = F(ρ) {G, K}(ρ) + {F, K}(ρ) G(ρ)` for observables with
functional derivatives at `ρ`. -/
theorem poissonBracket_mul_left {F G K : HermitianTraceClass H → ℝ}
    {dF dG dK : HermitianOp H} {ρ : HermitianTraceClass H}
    (hF : HasFunctionalDerivAt F dF ρ) (hG : HasFunctionalDerivAt G dG ρ)
    (hK : HasFunctionalDerivAt K dK ρ) :
    poissonBracket (fun σ ↦ F σ * G σ) K ρ =
      F ρ * poissonBracket G K ρ + poissonBracket F K ρ * G ρ := by
  rw [poissonBracket_eq_of_hasFunctionalDerivAt (hF.mul hG) hK,
    poissonBracket_eq_of_hasFunctionalDerivAt hG hK,
    poissonBracket_eq_of_hasFunctionalDerivAt hF hK,
    add_lie, smul_lie, smul_lie, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_comm (G ρ)]

/-- Lie-Poisson comomentum identity
`{linearObservable A, linearObservable B} = linearObservable ⁅A, B⁆`. -/
@[simp]
theorem poissonBracket_linearObservable (A B : HermitianOp H) :
    poissonBracket (linearObservable A) (linearObservable B) = linearObservable ⁅A, B⁆ := by
  ext ρ
  rw [poissonBracket_def, functionalDeriv_linearObservable, functionalDeriv_linearObservable,
    linearObservable_apply]

/-- Jacobi identity for the quantum Lie-Poisson bracket on linear observables. -/
theorem poissonBracket_jacobi_linearObservable (A B C : HermitianOp H)
    (ρ : HermitianTraceClass H) :
    poissonBracket (linearObservable A) (poissonBracket (linearObservable B) (linearObservable C)) ρ
      + poissonBracket (linearObservable B)
          (poissonBracket (linearObservable C) (linearObservable A)) ρ
      + poissonBracket (linearObservable C)
          (poissonBracket (linearObservable A) (linearObservable B)) ρ = 0 := by
  simp only [poissonBracket_linearObservable, linearObservable_apply, ← map_add,
    lie_jacobi, map_zero]

/-! ### 5. Quantum Liouville Vector Field, Cyclic Trace Identity, and von Neumann Equivalence -/

/-- The quantum Liouville / von Neumann vector field `ρ ↦ i [ρ, H] = -i [H, ρ]` on
`HermitianTraceClass H` generated by `H_op : HermitianOp H` (Eq. 4). -/
def liouvilleVectorField (H_op : HermitianOp H) :
    HermitianTraceClass H →L[ℝ] HermitianTraceClass H :=
  LinearMap.mkContinuous
    { toFun ρ :=
        { toTraceClassEnd := hamiltonianLiouvillianCLM H_op.op ρ.toTraceClassEnd
          adjoint_eq := by
            rw [hamiltonianLiouvillianCLM_adjoint H_op.isSelfAdjoint, ρ.adjoint_eq] }
      map_add' ρ σ := HermitianTraceClass.ext (map_add (hamiltonianLiouvillianCLM H_op.op) _ _)
      map_smul' r ρ := HermitianTraceClass.ext <| by
        change hamiltonianLiouvillianCLM H_op.op (r • ρ.toTraceClassEnd) =
          r • hamiltonianLiouvillianCLM H_op.op ρ.toTraceClassEnd
        rw [real_smul_traceClassEnd, real_smul_traceClassEnd, map_smul] }
    (2 * ‖H_op‖) fun ρ ↦ by
      calc ‖hamiltonianLiouvillianCLM H_op.op ρ.toTraceClassEnd‖
          ≤ ‖hamiltonianLiouvillianCLM H_op.op‖ * ‖ρ.toTraceClassEnd‖ :=
            (hamiltonianLiouvillianCLM H_op.op).le_opNorm _
        _ ≤ (2 * ‖H_op.op‖) * ‖ρ.toTraceClassEnd‖ :=
            mul_le_mul_of_nonneg_right (norm_hamiltonianLiouvillianCLM_le H_op.op) (norm_nonneg _)
        _ = (2 * ‖H_op‖) * ‖ρ‖ := rfl

@[simp, grind =]
theorem toTraceClassEnd_liouvilleVectorField (H_op : HermitianOp H) (ρ : HermitianTraceClass H) :
    (liouvilleVectorField H_op ρ).toTraceClassEnd =
      hamiltonianLiouvillianCLM H_op.op ρ.toTraceClassEnd := (rfl)

/-- Explicit commutator representation `(liouvilleVectorField H_op ρ) = i (ρ H_op - H_op ρ)`
matching `i [ρ, H]` in Eq. (4). -/
theorem toTraceClassEnd_liouvilleVectorField_eq_commutator (H_op : HermitianOp H)
    (ρ : HermitianTraceClass H) :
    (liouvilleVectorField H_op ρ).toTraceClassEnd =
      Complex.I •
        (mulRightCLM H_op.op ρ.toTraceClassEnd - mulLeftCLM H_op.op ρ.toTraceClassEnd) := by
  apply OperatorGauge.Carrier.ext
  ext x
  simp only [toTraceClassEnd_liouvilleVectorField, toContinuousLinearMap_hamiltonianLiouvillianCLM,
    OperatorGauge.Carrier.toContinuousLinearMap_smul,
    OperatorGauge.Carrier.toContinuousLinearMap_sub, toContinuousLinearMap_mulRightCLM,
    toContinuousLinearMap_mulLeftCLM, smul_apply, sub_apply]
  module

/-- `liouvilleVectorField H_op` annihilates `HermitianTraceClass.trace` (trace conservation). -/
theorem trace_liouvilleVectorField (H_op : HermitianOp H) (ρ : HermitianTraceClass H) :
    HermitianTraceClass.trace (liouvilleVectorField H_op ρ) = 0 := by
  rw [HermitianTraceClass.trace_apply, toTraceClassEnd_liouvilleVectorField,
    traceClassTraceCLM_hamiltonianLiouvillianCLM, Complex.zero_re]

/-- **Cyclic trace coadjoint identity** (last equality in Eq. 3, line 109):
`⟨ρ, -i [A, H]⟩ = ⟨i [ρ, H], A⟩`, i.e., `tracePairing ρ ⁅A, H_op⁆ =
tracePairing (liouvilleVectorField H_op ρ) A`. -/
theorem tracePairing_commutator_eq_liouvilleVectorField (ρ : HermitianTraceClass H)
    (A H_op : HermitianOp H) :
    tracePairing ρ ⁅A, H_op⁆ = tracePairing (liouvilleVectorField H_op ρ) A := by
  apply Complex.ofReal_injective
  rw [ofReal_tracePairing, ofReal_tracePairing, toTraceClassEnd_liouvilleVectorField]
  have h1 : mulLeftCLM ⁅A, H_op⁆.op ρ.toTraceClassEnd =
      (-Complex.I) • (mulLeftCLM (A.op ∘L H_op.op) ρ.toTraceClassEnd -
        mulLeftCLM (H_op.op ∘L A.op) ρ.toTraceClassEnd) := by
    apply OperatorGauge.Carrier.ext; ext x
    rw [toContinuousLinearMap_mulLeftCLM, HermitianOp.op_lie,
      OperatorGauge.Carrier.toContinuousLinearMap_smul,
      OperatorGauge.Carrier.toContinuousLinearMap_sub, toContinuousLinearMap_mulLeftCLM,
      toContinuousLinearMap_mulLeftCLM]
    simp only [smul_apply, sub_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
  have h2 : mulLeftCLM A.op (hamiltonianLiouvillianCLM H_op.op ρ.toTraceClassEnd) =
      (-Complex.I) • (mulLeftCLM (A.op ∘L H_op.op) ρ.toTraceClassEnd -
        sandwichCLM A.op H_op.op ρ.toTraceClassEnd) := by
    apply OperatorGauge.Carrier.ext; ext x
    rw [toContinuousLinearMap_mulLeftCLM, toContinuousLinearMap_hamiltonianLiouvillianCLM,
      OperatorGauge.Carrier.toContinuousLinearMap_smul,
      OperatorGauge.Carrier.toContinuousLinearMap_sub, toContinuousLinearMap_mulLeftCLM,
      toContinuousLinearMap_sandwichCLM]
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul]
  rw [h1, h2, map_smul, map_smul, map_sub, map_sub, traceClassTraceCLM_sandwichCLM]

/-- Global unitary Schrödinger flow `ρ₀ ↦ exp(-i t H) ρ₀ exp(i t H)` on `HermitianTraceClass H`
generated by `H_op : HermitianOp H`. -/
def unitaryFlow (H_op : HermitianOp H) (t : ℝ) :
    HermitianTraceClass H →L[ℝ] HermitianTraceClass H :=
  HermitianTraceClass.unitaryConj (NormedSpace.exp (t • ((-Complex.I) • H_op.op)))

/-- Definitional characterization of `unitaryFlow`. -/
theorem unitaryFlow_def (H_op : HermitianOp H) (t : ℝ) :
    unitaryFlow H_op t =
      HermitianTraceClass.unitaryConj (NormedSpace.exp (t • ((-Complex.I) • H_op.op))) := (rfl)

/-- The Schrödinger propagator `exp(-i t H)` belongs to `unitary (H →L[ℂ] H)` for all `t : ℝ`. -/
theorem exp_neg_I_smul_mem_unitary (H_op : HermitianOp H) (t : ℝ) :
    NormedSpace.exp (t • ((-Complex.I) • H_op.op)) ∈ unitary (H →L[ℂ] H) := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := TauCeti.normedAlgebraRatOfReal
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, real_smul_clm_complex, star_smul, star_smul, Complex.star_def,
    Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg, H_op.star_op,
    ← real_smul_clm_complex]
  ext x
  simp only [smul_apply, neg_apply]
  module

/-- For all `t : ℝ`, `unitaryFlow H_op t` preserves `phaseSpaceCone H`, `HermitianTraceClass.trace`,
trace norm, and `TauCeti.IsDensityState`. -/
theorem unitaryFlow_preserves_phaseSpace (H_op : HermitianOp H) (t : ℝ)
    (ρ : HermitianTraceClass H) :
    HermitianTraceClass.trace (unitaryFlow H_op t ρ) = HermitianTraceClass.trace ρ ∧
      ‖unitaryFlow H_op t ρ‖ = ‖ρ‖ ∧
      (ρ ∈ phaseSpaceCone H → unitaryFlow H_op t ρ ∈ phaseSpaceCone H) ∧
      (IsDensityState ρ.toTraceClassEnd →
        IsDensityState (unitaryFlow H_op t ρ).toTraceClassEnd) := by
  have h := HermitianTraceClass.unitaryConj_preserves_phaseSpace
    (exp_neg_I_smul_mem_unitary H_op t) ρ
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

@[simp]
theorem unitaryFlow_zero (H_op : HermitianOp H) (ρ : HermitianTraceClass H) :
    unitaryFlow H_op 0 ρ = ρ := by
  apply HermitianTraceClass.ext
  rw [unitaryFlow_def, zero_smul, NormedSpace.exp_zero,
    HermitianTraceClass.toTraceClassEnd_unitaryConj, unitaryConjCLM_def,
    ContinuousLinearMap.adjoint_one, sandwichCLM_one_one, ContinuousLinearMap.id_apply]

/-- `t ↦ unitaryFlow H_op t ρ₀` integrates the quantum Liouville / von Neumann equation
`dρ/dt = i [ρ, H]` (`HasDerivAt (fun t ↦ unitaryFlow H_op t ρ₀)
(liouvilleVectorField H_op (unitaryFlow H_op t ρ₀)) t`) for all `t : ℝ`. -/
theorem hasDerivAt_unitaryFlow (H_op : HermitianOp H) (ρ₀ : HermitianTraceClass H) (t : ℝ) :
    HasDerivAt (fun τ ↦ unitaryFlow H_op τ ρ₀)
      (liouvilleVectorField H_op (unitaryFlow H_op t ρ₀)) t := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := TauCeti.normedAlgebraRatOfReal
  let X : H →L[ℂ] H := (-Complex.I) • H_op.op
  let mulL : (H →L[ℂ] H) →L[ℝ] TraceClassEnd H :=
    LinearMap.mkContinuous
      { toFun A := mulLeftCLM A ρ₀.toTraceClassEnd
        map_add' A B := by apply OperatorGauge.Carrier.ext; simp [ContinuousLinearMap.add_comp]
        map_smul' r A := by
          apply OperatorGauge.Carrier.ext
          rw [RingHom.id_apply, real_smul_traceClassEnd, toContinuousLinearMap_mulLeftCLM,
            real_smul_clm_complex, OperatorGauge.Carrier.toContinuousLinearMap_smul,
            toContinuousLinearMap_mulLeftCLM, ContinuousLinearMap.smul_comp] }
      ‖ρ₀.toTraceClassEnd‖ fun A ↦
        (((mulLeftCLM A).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_mulLeftCLM_le A) (norm_nonneg _))).trans_eq
          (mul_comm _ _)
  let bil : (TraceClassEnd H) →L[ℝ] (H →L[ℂ] H) →L[ℝ] TraceClassEnd H :=
    LinearMap.mkContinuous₂
      { toFun σ :=
          { toFun B := mulRightCLM B σ
            map_add' B₁ B₂ := by
              apply OperatorGauge.Carrier.ext; simp [ContinuousLinearMap.comp_add]
            map_smul' r B := by
              apply OperatorGauge.Carrier.ext
              rw [RingHom.id_apply, real_smul_traceClassEnd, toContinuousLinearMap_mulRightCLM,
                real_smul_clm_complex, OperatorGauge.Carrier.toContinuousLinearMap_smul,
                toContinuousLinearMap_mulRightCLM, ContinuousLinearMap.comp_smul] }
        map_add' σ₁ σ₂ := LinearMap.ext fun B ↦ map_add (mulRightCLM B) σ₁ σ₂
        map_smul' r σ := LinearMap.ext fun B ↦ by
          change mulRightCLM B (r • σ) = r • mulRightCLM B σ
          rw [real_smul_traceClassEnd, real_smul_traceClassEnd, map_smul] }
      1 fun σ B ↦ by
        change ‖mulRightCLM B σ‖ ≤ 1 * ‖σ‖ * ‖B‖
        calc ‖mulRightCLM B σ‖
            ≤ ‖mulRightCLM B‖ * ‖σ‖ := (mulRightCLM B).le_opNorm σ
          _ ≤ ‖B‖ * ‖σ‖ := mul_le_mul_of_nonneg_right (norm_mulRightCLM_le B) (norm_nonneg σ)
          _ = 1 * ‖σ‖ * ‖B‖ := by ring
  have hU : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • X))
      (X * NormedSpace.exp (t • X)) t := hasDerivAt_exp_smul_const' X t
  have hU_adj_eq : (fun τ : ℝ ↦ adjoint (NormedSpace.exp (τ • X))) =
      fun τ : ℝ ↦ NormedSpace.exp (τ • (-X)) := by
    ext τ x
    have hu := exp_neg_I_smul_mem_unitary H_op τ
    have hstar : adjoint (NormedSpace.exp (τ • X)) = star (NormedSpace.exp (τ • X)) := rfl
    rw [hstar, star_exp_eq_exp_neg_of_exp_mem_unitary hu, smul_neg]
  have hU_adj : HasDerivAt (fun τ : ℝ ↦ adjoint (NormedSpace.exp (τ • X)))
      (adjoint (NormedSpace.exp (t • X)) * (-X)) t := by
    rw [hU_adj_eq]
    simpa only [congrFun hU_adj_eq t] using hasDerivAt_exp_smul_const (-X) t
  have hL : HasDerivAt (fun τ : ℝ ↦ mulL (NormedSpace.exp (τ • X)))
      (mulL (X * NormedSpace.exp (t • X))) t :=
    mulL.hasFDerivAt.comp_hasDerivAt t hU
  have hTC : HasDerivAt (fun τ : ℝ ↦ (unitaryFlow H_op τ ρ₀).toTraceClassEnd)
      ((liouvilleVectorField H_op (unitaryFlow H_op t ρ₀)).toTraceClassEnd) t := by
    have hbil := (bil.hasFDerivAt_of_bilinear hL.hasFDerivAt hU_adj.hasFDerivAt).hasDerivAt
    have hfun : (fun τ : ℝ ↦ bil (mulL (NormedSpace.exp (τ • X)))
        (adjoint (NormedSpace.exp (τ • X)))) =
        fun τ : ℝ ↦ (unitaryFlow H_op τ ρ₀).toTraceClassEnd := by
      ext τ x
      simp [bil, mulL, unitaryFlow_def, X, ContinuousLinearMap.comp_assoc]
    rw [hfun] at hbil
    refine hbil.congr_deriv ?_
    apply OperatorGauge.Carrier.ext; ext x
    simp only [bil, mulL, LinearMap.mkContinuous₂_apply, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      OperatorGauge.Carrier.toContinuousLinearMap_add,
      toContinuousLinearMap_mulRightCLM, toContinuousLinearMap_mulLeftCLM,
      toTraceClassEnd_liouvilleVectorField, toContinuousLinearMap_hamiltonianLiouvillianCLM,
      unitaryFlow_def, HermitianTraceClass.toTraceClassEnd_unitaryConj,
      toContinuousLinearMap_unitaryConjCLM, add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, mul_apply_eq_comp, neg_apply,
      map_neg, map_smul, X]
    module
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hTC ⊢
  exact hTC

/-- **Observable chain rule** along a differentiable trajectory `ρ : ℝ → HermitianTraceClass H`:
`d/dt F(ρ(t)) = ⟨ρ'(t), δF/δρ⟩`. -/
theorem hasDerivAt_observable_comp {ρ : ℝ → HermitianTraceClass H} {ρ' : HermitianTraceClass H}
    {F : HermitianTraceClass H → ℝ} {dF : HermitianOp H} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hF : HasFunctionalDerivAt F dF (ρ t)) :
    HasDerivAt (F ∘ ρ) (tracePairing ρ' dF) t := by
  rw [hasFunctionalDerivAt_def] at hF
  exact hF.comp_hasDerivAt t hρ

/-- **Forward Hamiltonian observable evolution (Eq. 3, lines 107-110)**:
if `ρ` satisfies the von Neumann equation `ρ' = liouvilleVectorField H_op (ρ t)` at `t`, then any
observable `F` with functional derivative `dF` at `ρ t` satisfies the full identity chain of Eq. 3:
`d/dt F(ρ(t)) = ⟨ρ', dF⟩ = {F, H}(ρ(t)) = ⟨ρ(t), ⁅dF, H⁆⟩ = ⟨i [ρ(t), H], dF⟩`. -/
theorem observable_evolution_chain_of_vonNeumann {ρ : ℝ → HermitianTraceClass H}
    {ρ' : HermitianTraceClass H} {H_op : HermitianOp H} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (heom : ρ' = liouvilleVectorField H_op (ρ t))
    {F : HermitianTraceClass H → ℝ} {dF : HermitianOp H}
    (hF : HasFunctionalDerivAt F dF (ρ t)) :
    HasDerivAt (F ∘ ρ) (poissonBracket F (linearObservable H_op) (ρ t)) t ∧
      deriv (F ∘ ρ) t = tracePairing ρ' dF ∧
      tracePairing ρ' dF = poissonBracket F (linearObservable H_op) (ρ t) ∧
      poissonBracket F (linearObservable H_op) (ρ t) = tracePairing (ρ t) ⁅dF, H_op⁆ ∧
      tracePairing (ρ t) ⁅dF, H_op⁆ = tracePairing (liouvilleVectorField H_op (ρ t)) dF := by
  have hpB : poissonBracket F (linearObservable H_op) (ρ t) = tracePairing (ρ t) ⁅dF, H_op⁆ :=
    poissonBracket_eq_of_hasFunctionalDerivAt hF (hasFunctionalDerivAt_linearObservable H_op (ρ t))
  have hcyc : tracePairing (ρ t) ⁅dF, H_op⁆ = tracePairing (liouvilleVectorField H_op (ρ t)) dF :=
    tracePairing_commutator_eq_liouvilleVectorField (ρ t) dF H_op
  have hpair_eq : tracePairing ρ' dF = poissonBracket F (linearObservable H_op) (ρ t) := by
    rw [heom, hpB, hcyc]
  have hd : HasDerivAt (F ∘ ρ) (poissonBracket F (linearObservable H_op) (ρ t)) t :=
    hpair_eq ▸ hasDerivAt_observable_comp hρ hF
  exact ⟨hd, hd.deriv.trans hpair_eq.symm, hpair_eq, hpB, hcyc⟩

/-- **Linear-observable characterization of the von Neumann equation**:
`d/dt ⟨ρ(t), A⟩ = ⟨ρ(t), ⁅A, H_op⁆⟩` holds for all `A : HermitianOp H` if and only if
`ρ' = liouvilleVectorField H_op (ρ t)`. -/
theorem vonNeumann_iff_forall_linearObservable {ρ : ℝ → HermitianTraceClass H}
    {ρ' : HermitianTraceClass H} {H_op : HermitianOp H} {t : ℝ} (hρ : HasDerivAt ρ ρ' t) :
    (∀ A : HermitianOp H, deriv (linearObservable A ∘ ρ) t = tracePairing (ρ t) ⁅A, H_op⁆) ↔
      ρ' = liouvilleVectorField H_op (ρ t) := by
  constructor
  · intro hall
    refine sub_eq_zero.1 (tracePairing_separatingLeft fun A ↦ ?_)
    have hdA : deriv (linearObservable A ∘ ρ) t = tracePairing ρ' A :=
      (hasDerivAt_observable_comp hρ (hasFunctionalDerivAt_linearObservable A (ρ t))).deriv
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ← hdA, hall A,
      tracePairing_commutator_eq_liouvilleVectorField]
  · intro heom A
    have hchain := observable_evolution_chain_of_vonNeumann hρ heom
      (hasFunctionalDerivAt_linearObservable A (ρ t))
    exact hchain.2.1.trans (hchain.2.2.1.trans hchain.2.2.2.1)

/-- **Smooth-observable characterization of the von Neumann equation (Eqs. 3-4, lines 111-115)**:
for any curve `ρ` with derivative `ρ'` at `t`, the Lie-Poisson evolution law
`d/dt F(ρ(t)) = {F, H}(ρ(t)) = ⟨ρ(t), ⁅dF, H_op⁆⟩` holds for all smooth observables
`F` (`ContDiff ℝ ⊤ F`) admitting a functional derivative `dF` at `ρ t` if and only if
`ρ' = liouvilleVectorField H_op (ρ t)` (`dρ/dt = i [ρ, H]`). -/
theorem vonNeumann_iff_forall_smooth_observable {ρ : ℝ → HermitianTraceClass H}
    {ρ' : HermitianTraceClass H} {H_op : HermitianOp H} {t : ℝ} (hρ : HasDerivAt ρ ρ' t) :
    (∀ (F : HermitianTraceClass H → ℝ) (dF : HermitianOp H),
      ContDiff ℝ ⊤ F → HasFunctionalDerivAt F dF (ρ t) →
        deriv (F ∘ ρ) t = tracePairing (ρ t) ⁅dF, H_op⁆) ↔
      ρ' = liouvilleVectorField H_op (ρ t) := by
  constructor
  · intro hall
    exact (vonNeumann_iff_forall_linearObservable hρ).1 fun A ↦
      hall (linearObservable A) A (contDiff_linearObservable A)
        (hasFunctionalDerivAt_linearObservable A (ρ t))
  · intro heom F dF _ hF
    have hchain := observable_evolution_chain_of_vonNeumann hρ heom hF
    exact hchain.2.1.trans (hchain.2.2.1.trans hchain.2.2.2.1)

/-- Differentiable-observable characterization of the von Neumann equation (without requiring
`ContDiff ℝ ⊤ F`). -/
theorem vonNeumann_iff_forall_hasFunctionalDerivAt {ρ : ℝ → HermitianTraceClass H}
    {ρ' : HermitianTraceClass H} {H_op : HermitianOp H} {t : ℝ} (hρ : HasDerivAt ρ ρ' t) :
    (∀ (F : HermitianTraceClass H → ℝ) (dF : HermitianOp H),
      HasFunctionalDerivAt F dF (ρ t) →
        deriv (F ∘ ρ) t = tracePairing (ρ t) ⁅dF, H_op⁆) ↔
      ρ' = liouvilleVectorField H_op (ρ t) := by
  constructor
  · intro hall
    exact (vonNeumann_iff_forall_smooth_observable hρ).1 fun F dF _ hF ↦ hall F dF hF
  · intro heom F dF hF
    have hchain := observable_evolution_chain_of_vonNeumann hρ heom hF
    exact hchain.2.1.trans (hchain.2.2.1.trans hchain.2.2.2.1)

/-! ### 6. Concrete Non-Degenerate Qubit Phase-Space Witness -/

/-- Concrete non-degenerate witness on `EuclideanSpace ℂ (Fin 2)` exhibiting a pure density state
`ρ₀ ∈ phaseSpaceCone` (`TauCeti.IsDensityState ρ₀.toTraceClassEnd`) and non-commuting Hermitian
observables `A_op, H_op` (Pauli-`y` and Pauli-`x`) for which `⁅A_op, H_op⁆ ≠ 0`,
`liouvilleVectorField H_op ρ₀ ≠ 0`, `{linearObservable A_op, linearObservable H_op}(ρ₀) = -2 ≠ 0`,
and the integrated unitary Schrödinger trajectory has nonzero initial observable velocity `-2`. -/
theorem exists_qubit_quantumPhaseSpace_witness :
    ∃ (ρ₀ : HermitianTraceClass (EuclideanSpace ℂ (Fin 2)))
      (A_op H_op : HermitianOp (EuclideanSpace ℂ (Fin 2))),
      ρ₀ ∈ phaseSpaceCone (EuclideanSpace ℂ (Fin 2)) ∧
      IsDensityState ρ₀.toTraceClassEnd ∧
      ⁅A_op, H_op⁆ ≠ 0 ∧
      liouvilleVectorField H_op ρ₀ ≠ 0 ∧
      poissonBracket (linearObservable A_op) (linearObservable H_op) ρ₀ = -2 ∧
      deriv (linearObservable A_op ∘ fun t ↦ unitaryFlow H_op t ρ₀) 0 = -2 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀_norm : ‖e₀‖ = 1 := hon.1 0
  have he₁_norm : ‖e₁‖ = 1 := hon.1 1
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := hon.2 (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := hon.2 (by decide : (1 : Fin 2) ≠ 0)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀_norm]; norm_num
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁_norm]; norm_num
  let ρ₀ : HermitianTraceClass (EuclideanSpace ℂ (Fin 2)) := HermitianTraceClass.rankOneSelf e₀
  have hρ₀_cone : ρ₀ ∈ phaseSpaceCone (EuclideanSpace ℂ (Fin 2)) :=
    rankOneSelf_mem_phaseSpaceCone e₀
  have hρ₀_dens : IsDensityState ρ₀.toTraceClassEnd := isDensityState_traceClassRankOne he₀_norm
  let H_op : HermitianOp (EuclideanSpace ℂ (Fin 2)) :=
    { op := rankOne ℂ e₀ e₁ + rankOne ℂ e₁ e₀
      isSelfAdjoint := by
        rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, adjoint_rankOne, adjoint_rankOne,
          add_comm] }
  let A_op : HermitianOp (EuclideanSpace ℂ (Fin 2)) :=
    { op := (-Complex.I) • (rankOne ℂ e₀ e₁ - rankOne ℂ e₁ e₀)
      isSelfAdjoint := by
        rw [isSelfAdjoint_iff, star_smul, star_sub, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne, adjoint_rankOne, star_neg,
          Complex.star_def, Complex.conj_I, neg_neg, ← neg_sub, smul_neg, neg_smul] }
  have hHe₀ : H_op.op e₀ = e₁ := by
    simp only [H_op, add_apply, rankOne_apply, h10, h00, zero_smul, one_smul, zero_add]
  have hHe₁ : H_op.op e₁ = e₀ := by
    simp only [H_op, add_apply, rankOne_apply, h11, h01, one_smul, zero_smul, add_zero]
  have hAe₀ : A_op.op e₀ = Complex.I • e₁ := by
    change ((-Complex.I) • (rankOne ℂ e₀ e₁ - rankOne ℂ e₁ e₀)) e₀ = Complex.I • e₁
    rw [smul_apply, sub_apply, rankOne_apply, rankOne_apply, h10, h00, zero_smul, one_smul,
      zero_sub, smul_neg, neg_smul, neg_neg]
  have hAe₁ : A_op.op e₁ = (-Complex.I) • e₀ := by
    change ((-Complex.I) • (rankOne ℂ e₀ e₁ - rankOne ℂ e₁ e₀)) e₁ = (-Complex.I) • e₀
    rw [smul_apply, sub_apply, rankOne_apply, rankOne_apply, h11, h01, one_smul, zero_smul,
      sub_zero]
  have hcomm_e₀ : ⁅A_op, H_op⁆.op e₀ = (-2 : ℂ) • e₀ := by
    rw [HermitianOp.op_lie, smul_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      hHe₀, hAe₁, hAe₀, map_smul, hHe₁, ← sub_smul, smul_smul]
    congr 1
    linear_combination 2 * Complex.I_sq
  have hpB : poissonBracket (linearObservable A_op) (linearObservable H_op) ρ₀ = -2 := by
    rw [poissonBracket_linearObservable, linearObservable_apply]
    change tracePairing (HermitianTraceClass.rankOneSelf e₀) ⁅A_op, H_op⁆ = -2
    rw [tracePairing_rankOneSelf_left, hcomm_e₀, inner_smul_right, h00]
    norm_num
  have hbr_ne : ⁅A_op, H_op⁆ ≠ 0 := fun h0 ↦ by
    have h1 : poissonBracket (linearObservable A_op) (linearObservable H_op) ρ₀ = 0 := by
      rw [poissonBracket_linearObservable, h0, linearObservable_zero, zero_apply]
    linarith
  have hliouv_ne : liouvilleVectorField H_op ρ₀ ≠ 0 := fun h0 ↦ by
    have h1 : tracePairing ρ₀ ⁅A_op, H_op⁆ = 0 := by
      rw [tracePairing_commutator_eq_liouvilleVectorField, h0, map_zero, LinearMap.zero_apply]
    rw [poissonBracket_linearObservable, linearObservable_apply] at hpB
    linarith
  have hderiv0 : deriv (linearObservable A_op ∘ fun t ↦ unitaryFlow H_op t ρ₀) 0 = -2 := by
    have hflow := hasDerivAt_unitaryFlow H_op ρ₀ 0
    have hchain := observable_evolution_chain_of_vonNeumann hflow rfl
      (hasFunctionalDerivAt_linearObservable A_op (unitaryFlow H_op 0 ρ₀))
    rw [hchain.2.1, hchain.2.2.1, unitaryFlow_zero, hpB]
  exact ⟨ρ₀, A_op, H_op, hρ₀_cone, hρ₀_dens, hbr_ne, hliouv_ne, hpB, hderiv0⟩

end HermitianOp

end Papers.arxiv_2310_10940
